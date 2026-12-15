import Init
import EthLib.Cryptography.Proofs.Hash.Keccak.Permutation
import EthLib.Cryptography.Proofs.Hash.Keccak.Rounds
import EthLib.Cryptography.Proofs.Hash.Keccak.State
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Eval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace B_2b0dc66b18349e6cb2ef7f83b05b6b6930574be222e17942af03b2832e39e0ad
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
/- Full-round Keccak-f[1600] in the chronological XOR-AND model.
A suffix of at most 1599 gates disappears under some nonzero mask of
the 1600 outputs. A 21-gate prefix then has degree at most 22. A rank
test on high coefficients of a 26-dimensional restriction excludes it.

We specialize the filtration of PR 826, building on PRs 10, 404, 476, 511
and 519. PR 257 motivates the 26-variable certificate. PR 855 studies
the minimum support for degree certificates. Here the permutation,
coefficient extraction, witness bits and rank are all checked in Lean.
The affine restriction keeps three rounds affine by direct verification of
disjointness on both operands at every nonlinear site. The evaluator applies
the remaining rounds to packed states. Each support has at least 23 active
coordinates. The high-order coefficient matrix has full rank.

The local commands produce ordinary def and theorem declarations.
Every computed table is untrusted until its equality proof is checked.
-/

set_option Elab.async false
set_option linter.all false

set_option maxHeartbeats 2000000

-- Core
section
open List renaming finRange→ fins,range→ rangeL,foldl_cons→ foldCons,map_cons→ mapCons
open Vector renaming getElem_ofFn→ getFn,ofFn→ mkVec,ext→ vecExtn
open Bool renaming and_true→ andT,true_and→ tAnd,and_false→ andF,false_and→ fAnd,xor_false→ xorF,false_eq_true→ neFT,false_or→ fOr
open Nat renaming div_add_mod→ divMod,shiftLeft_shiftRight→ shlShr,shiftRight_and_distrib→ shrAnd,shiftRight_xor_distrib→ shrXor,shiftRight_add→ shrAdd,sub_lt→ subLt,mod_lt→ modLt,and_assoc→ andAssoc,zero_testBit→ zeroBit,mod_eq_of_lt→ modEq
local notation "full64" => 18446744073709551615
local notation "decT" => decide_eq_true
local notation "decF" => decide_eq_false
local notation "N" => Nat
set_option maxRecDepth 131072
set_option exponentiation.threshold 16384
open Nat renaming testBit_two_pow_sub_one→bitMask,testBit_and→bitAnd,testBit_xor→bitXor,testBit_or→bitOr,testBit_shiftLeft→bitShl,testBit_shiftRight→bitShr,testBit_lt_two_pow→bitLt,eq_of_testBit_eq→eqBits,one_shiftLeft→pow2,two_pow_pos→pos2,pow_le_pow_right→monoPow,shiftLeft_eq→shlEq,shiftLeft→shl,shiftRight→shr,land→bandN,lor→borN,xor→bxorN
-- Found
section
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
namespace Degree
abbrev F:=ZMod 2
abbrev Sig (X:Type):=X→F
variable {X:Type} (A: Submodule F (Sig X)) (g:N→Sig X)
/-- All affine combinations available after the first m AND gates. -/
def Wire (m:N) (f: Sig X): Prop :=
 ∀ P: Sig X→Prop,(∀ a∈A,P a)→(∀ i<m,P (g i)) →
  (∀ a b,P a→P b→P (a+b))→P f
theorem wireBase {a: Sig X} (ha: a∈A) (m:N): Wire A g m a :=
 fun _ base _ _=> base a ha
theorem wireGate {i m:N} (h: i<m): Wire A g m (g i) :=
 fun _ _ gate _=> gate i h
theorem wireAdd {m:N} {a b: Sig X} (ha: Wire A g m a) (hb: Wire A g m b) :
  Wire A g m (a+b):= fun P base gate add=> add a b (ha P base gate add) (hb P base gate add)
theorem twice (a: Sig X): a+a=0:= by
 funext x
 change a x+a x=0
 have h: (2:F)=0:= by decide
 rw [←two_mul,h,zero_mul]
/-- A wire either omits the last gate or has coefficient one at it. -/
theorem splitWire {m:N} {f: Sig X} (h: Wire A g (m+1) f) :
  Wire A g m f ∨ ∃ a,Wire A g m a ∧ f=g m+a:= by
 apply h
 ·intro a ha; exact Or.inl (wireBase A g ha m)
 ·intro i hi
  by_cases e: i=m
  ·subst i
   exact Or.inr ⟨0,wireBase A g A.zero_mem m,(add_zero _).symm⟩
  ·exact Or.inl (wireGate A g (by omega))
 ·intro a b ha hb
  rcases ha with ha|⟨u,hu,rfl⟩<;>rcases hb with hb|⟨v,hv,rfl⟩
  ·exact Or.inl (wireAdd A g ha hb)
  ·exact Or.inr ⟨a+v,wireAdd A g ha hv,by ac_rfl⟩
  ·exact Or.inr ⟨u+b,wireAdd A g hu hb,by ac_rfl⟩
  ·have e: (g m+u)+(g m+v)=u+v:= by
    calc _=(g m+g m)+(u+v):= by ac_rfl
       _=_:= by rw [twice,zero_add]
   rw [e]; exact Or.inl (wireAdd A g hu hv)
end Degree
end
-- Layer
section
open Degree Module
namespace WeightedPrefix
variable {X:Type} {L B: Submodule F (Sig X)} {d: ℕ} {x y z: Sig X}
/-- Products of at most d available wires and sums of such products. -/
inductive Tier (L: Submodule F (Sig X)): ℕ→Sig X→Prop where
 | zero (d: ℕ): Tier L d 0
 | one: Tier L 0 1
 | weaken {d e: ℕ} {f: Sig X}: Tier L d f→d≤e→Tier L e f
 | add {d: ℕ} {f g: Sig X}: Tier L d f→Tier L d g→Tier L d (f+g)
 | light {d: ℕ} {a f: Sig X}: a∈L→Tier L d f→Tier L (d+1) (a*f)
theorem light (h: x∈L): Tier L 1 x:= by simpa using Tier.light h Tier.one
theorem idem (z: Sig X): z*z=z:= by
 funext j
 exact (by decide: ∀ a:F,a*a=a) (z j)
theorem mark_mul (z a f: Sig X) :
  z*((z+a)*f)=z*f+a*(z*f):= by
 rw [add_mul,mul_add,←mul_assoc,idem,mul_left_comm z a]
/-- Substitution charges one unit even if arbitrarily many factors contain
the same pivot. The second estimate handles that pivot in advance. -/
theorem transport (hz: Tier B 2 z) (small: ∀ f∈L,f∈B ∨ ∃ u∈B,f=z+u)
  (h: Tier L d x): Tier B (d+1) x ∧ Tier B (d+2) (z*x):= by
 induction h with
 | zero d=> exact ⟨.zero _,by rw [mul_zero]; exact .zero _⟩
 | one =>
  refine ⟨.weaken .one (by omega),?_⟩
  rw [mul_one]
  exact hz
 | weaken h he ih=> exact ⟨ih.1.weaken (by omega),ih.2.weaken (by omega)⟩
 | add _ _ ih ig=> exact ⟨ih.1.add ig.1,by rw [mul_add]; exact ih.2.add ig.2⟩
 | @light j a f ha _ ih =>
  rcases small a ha with ha | ⟨u,hu,rfl⟩
  ·refine ⟨.light ha ih.1,?_⟩
   rw [mul_left_comm]
   exact (Tier.light ha ih.2).weaken (by omega)
  ·rw [mark_mul,add_mul]
   exact ⟨.add (ih.2.weaken (by omega)) (.light hu ih.1),
    .add (ih.2.weaken (by omega)) ((Tier.light hu ih.2).weaken (by omega))⟩
end WeightedPrefix
end
-- Wire
section
namespace Degree
open Module
open scoped BigOperators
variable {X:Type} (A: Submodule F (Sig X)) (g:N→Sig X)
def available (m:N): Submodule F (Sig X) where
 carrier:= {f | Wire A g m f}
 zero_mem':= wireBase A g A.zero_mem m
 add_mem':= wireAdd A g
 smul_mem':= by
  intro c f hf
  have cases: ∀ v:F,v=0 ∨ v=1:= by decide
  rcases cases c with rfl|rfl
  ·simpa using wireBase A g A.zero_mem m
  ·simpa using hf
def combo {r:N} (Y:Fin r→Sig X): (Fin r→F) →ₗ[F] Sig X where
 toFun b:= ∑ i,b i • Y i
 map_add' a b:= by simp [add_smul,Finset.sum_add_distrib]
 map_smul' a b:= by simp [Finset.smul_sum,mul_smul]
theorem cheap_component {r k m:N} (Y:Fin r→Sig X)
  (out: ∀ j,Wire A g k (Y j)) (short: k-m<r) :
  ∃ b:Fin r→F,b≠0 ∧ Wire A g m (combo Y b):= by
 classical
 let W:=available A g m
 let U:=available A g k
 let J:= fun i:Fin (k-m)=> g (m+i.val)
 have represent (b:Fin r→F): ∃ c:Fin (k-m)→F,combo Y b - combo J c∈W:= by
  have inU: combo Y b∈U:= by
   change (∑ i,b i • Y i)∈U
   exact U.sum_mem (fun i _=> U.smul_mem _ (out i))
  refine (show Wire A g k _ from inU) (fun f=> ∃ c,f - combo J c∈W) ?_ ?_ ?_
  ·intro a ha
   exact ⟨0,by simpa using (show a∈W from wireBase A g ha m)⟩
  ·intro i hi
   by_cases e: i<m
   ·exact ⟨0,by simpa using (show g i∈W from wireGate A g e)⟩
   ·let j:Fin (k-m):= ⟨i-m,by omega⟩
    have h: J j=g i:= by simp [J,j,show m+(i-m)=i by omega]
    refine ⟨fun x=> if x=j then 1 else 0,?_⟩
    simp [combo,h]
  ·rintro u v ⟨a,ha⟩ ⟨b,hb⟩
   exact ⟨a+b,by rw [map_add,add_sub_add_comm]; exact W.add_mem ha hb⟩
 choose c hc using represent
 have lt: Fintype.card (Fin (k-m)→F)<Fintype.card (Fin r→F):= by
  simp only [Fintype.card_fun,Fintype.card_fin,F,ZMod.card]
  exact Nat.pow_lt_pow_right (by decide) short
 obtain ⟨x,y,h,e⟩:=Fintype.exists_ne_map_eq_of_card_lt c lt
 refine ⟨x-y,sub_ne_zero.mpr h,?_⟩
 have a:=W.sub_mem (hc x) (hc y)
 rw [e,sub_sub_sub_cancel_right] at a
 rw [map_sub]
 exact a
end Degree
end
-- Reduction
section
open Degree Module Submodule
namespace WeightedPrefix
variable {X:Type} {d: ℕ} {x: Sig X}
theorem progress (A: Submodule F (Sig X)) (g: ℕ→Sig X) (m: ℕ)
  (gates: ∀ i<m,∃ a b,Wire A g i a ∧ Wire A g i b ∧ g i=a*b)
  (h: Tier (available A g m) d x): Tier A (d+m) x:= by
 induction m generalizing d with
 | zero =>
  have base: available A g 0=A:= by
   apply le_antisymm
   ·intro f hf
    exact (show Wire A g 0 f from hf) (fun z=>z∈A)
     (fun _ ha=>ha) (fun _ e=>by omega) (fun _ _ ha hb=>A.add_mem ha hb)
   ·exact fun _ ha=>wireBase A g ha 0
  rw [base] at h
  exact h
 | succ m ih =>
  let W:=available A g m
  obtain ⟨a,b,ha,hb,hg⟩:=gates m (by omega)
  have hz: Tier W 2 (g m):= by
   rw [hg]
   exact Tier.light ha (light hb)
  have step:=(transport hz (fun _ he=> splitWire A g he) h).1
  exact (ih (fun i hi=>gates i (by omega)) step).weaken (by omega)
theorem flag (A: Submodule F (Sig X)) (g: ℕ→Sig X) (m: ℕ)
  (gates: ∀ i<m,∃ a b,Wire A g i a ∧ Wire A g i b ∧ g i=a*b)
  (h: Wire A g m x): Tier A (m+1) x:= by
 exact (progress A g m gates (light h)).weaken (by omega)
end WeightedPrefix
end
-- Lanes
section
namespace Bound24
abbrev Lane:=BitVec 64
abbrev State:=Vector Lane 25
/-- Round constants `RC[0..23]` (FIPS 202 §3.2.5 / XKCP). -/
def RC:List Lane:=([
 0x0000000000000001,0x0000000000008082,0x800000000000808A,0x8000000080008000,
 0x000000000000808B,0x0000000080000001,0x8000000080008081,0x8000000000008009,
 0x000000000000008A,0x0000000000000088,0x0000000080008009,0x000000008000000A,
 0x000000008000808B,0x800000000000008B,0x8000000000008089,0x8000000000008003,
 0x8000000000008002,0x8000000000000080,0x000000000000800A,0x800000008000000A,
 0x8000000080008081,0x8000000000008080,0x0000000080000001,0x8000000080008008
]:List ℕ).map (BitVec.ofNat 64)
/-- `rho` rotation offsets by lane index `x + 5 * y` (FIPS 202 Table 2, mod 64). -/
def rhoOff (i: ℕ): ℕ :=
 [0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,
  14].getD i 0
/-- Total lane accessor `(x mod 5, y mod 5)`. -/
def ln (a:State) (x y: ℕ): Lane :=
 a[(x % 5+5*(y % 5)) % 25]'(modLt _ (Nat.zero_lt_succ 24))
def lx (a b: Lane): Lane:=a^^^b
def col (a:State) (x: ℕ): Lane :=
 lx (lx (lx (lx (ln a x 0) (ln a x 1)) (ln a x 2)) (ln a x 3)) (ln a x 4)
def theta (a:State):State :=
 mkVec fun i:Fin 25 =>
  lx (lx a[i] (col a (i.val+4))) ((col a (i.val+1)).rotateLeft 1)
def rhoPi (a:State):State :=
 mkVec fun d:Fin 25 =>
  let s:=(d.val % 5+3*(d.val / 5)) % 5+5*(d.val % 5)
  (ln a s (s / 5)).rotateLeft (rhoOff s)
def chi (a:State):State :=
 mkVec fun i:Fin 25 =>
  lx a[i] ((~~~ (ln a (i.val+1) (i.val / 5)))&&&ln a (i.val+2) (i.val / 5))
def iota (rc: Lane) (a:State):State :=
 a.set 0 (lx (a[0]'(Nat.zero_lt_succ 24)) rc) (Nat.zero_lt_succ 24)
def round (rc: Lane) (a:State):State:=iota rc (chi (rhoPi (theta a)))
def rounds (rcs:List Lane) (a:State):State:=rcs.foldl (fun s rc=> round rc s) a
/-- Full 24-round `Keccak-f[1600] = Keccak-p[1600, 24]`. -/
def keccakF (a:State):State:=rounds RC a
def bit (s:State) (j:Fin 1600):Bool :=
 (s[j.val / 64]'(Nat.div_lt_of_lt_mul j.isLt)).getLsbD (j.val % 64)
def bitsZ (s:State):Fin 1600→ZMod 2:= fun j=> if bit s j then 1 else 0
abbrev BF (n: ℕ):=(Fin n→ZMod 2)→ZMod 2
abbrev F:=ZMod 2
abbrev Input:=Fin 1600→F
abbrev Signal:=BF 1600
abbrev Wires:=Fin 25→Fin 64→Signal
def scalar (b:Bool):F:= if b then 1 else 0
theorem sxor (a b:Bool): scalar (a^^b)=scalar a+scalar b:= by
 cases a<;>cases b<;>decide
theorem sand (a b:Bool): scalar (a&&b)=scalar a*scalar b:= by
 cases a<;>cases b<;>decide
theorem snot (a:Bool): scalar (!a)=1+scalar a:= by cases a<;>decide
def idx (x y: ℕ):Fin 25:= ⟨(x%5+5*(y%5))%25,by omega⟩
def wire (i:Fin 25) (z:Fin 64):Fin 1600:= ⟨64*i.val+z.val,by omega⟩
def laneOf (j:Fin 1600):Fin 25:= ⟨j.val/64,by omega⟩
def bitOf (j:Fin 1600):Fin 64:= ⟨j.val%64,by omega⟩
theorem unpack (j:Fin 1600): wire (laneOf j) (bitOf j)=j:= by
 apply Fin.ext; simp [wire,laneOf,bitOf,divMod]
def reindex (r:N) (z:Fin 64):Fin 64 :=
 ⟨if z.val<r%64 then 64-r%64+z.val else z.val-r%64,by split<;>omega⟩
theorem rotated (a: Lane) (r: ℕ) (z:Fin 64) :
  (a.rotateLeft r).getLsbD z.val=a.getLsbD (reindex r z).val:= by
 simp [reindex,z.isLt]; split<;>rfl
def baseW: Wires:= fun i z x=> x (wire i z)
def colW (w: Wires) (x:N) (z:Fin 64): Signal :=
 w (idx x 0) z+w (idx x 1) z+w (idx x 2) z+w (idx x 3) z+w (idx x 4) z
def thetaW (w: Wires): Wires:= fun i z =>
 w i z+colW w (i.val+4) z+colW w (i.val+1) (reindex 1 z)
def src (d:Fin 25): ℕ:=(d.val%5+3*(d.val/5))%5+5*(d.val%5)
def rhoW (w: Wires): Wires:= fun i z =>
 w (idx (src i) (src i/5)) (reindex (rhoOff (src i)) z)
def near (i:Fin 25) (n: ℕ):=idx (i.val+n) (i.val/5)
def chiGate (w: Wires) (i:Fin 25) (z:Fin 64): Signal :=
 (1+w (near i 1) z)*w (near i 2) z
def chiW (w: Wires): Wires:= fun i z=> w i z+chiGate w i z
def iotaW (rc: Lane) (w: Wires): Wires:= fun i z =>
 if i.val=0 then w i z+(fun _=> scalar (rc.getLsbD z.val)) else w i z
def roundW (rc: Lane) (w: Wires): Wires:=iotaW rc (chiW (rhoW (thetaW w)))
def Matches (w: Wires) (s:State) (x: Input): Prop :=
 ∀ i z,w i z x=scalar ((s[i.val]'i.isLt).getLsbD z.val)
theorem initValid (s:State): Matches baseW s (bitsZ s):= by
 intro i z
 have d: (64*i.val+z.val)/64=i.val:= by omega
 have m: (64*i.val+z.val)%64=z.val:= by omega
 simp [baseW,bitsZ,bit,wire,d,m,scalar]
theorem matches_col {w: Wires} {s:State} {x: Input} (hw: Matches w s x)
  (n: ℕ) (z:Fin 64): colW w n z x=scalar ((col s n).getLsbD z.val):= by
 unfold Matches at hw
 simp only [colW,Pi.add_apply,hw,col,lx,BitVec.getLsbD_xor,sxor]
 rfl
theorem thetaValid {w: Wires} {s:State} {x: Input} (hw: Matches w s x) :
  Matches (thetaW w) (theta s) x:= by
 unfold Matches at hw
 intro i z
 simp only [thetaW,Pi.add_apply,hw,matches_col hw,theta,lx,getFn,
  BitVec.getLsbD_xor,sxor,rotated]
 rfl
theorem matches_rho {w: Wires} {s:State} {x: Input} (hw: Matches w s x) :
  Matches (rhoW w) (rhoPi s) x:= by
 unfold Matches at hw
 intro i z
 simp only [rhoW,hw,rhoPi,getFn,rotated]; rfl
theorem matches_chi {w: Wires} {s:State} {x: Input} (hw: Matches w s x) :
  Matches (chiW w) (chi s) x:= by
 unfold Matches at hw
 intro i z
 simp only [chiW,chiGate,Pi.add_apply,Pi.mul_apply,Pi.one_apply,hw,chi,lx,getFn,
  BitVec.getLsbD_xor,sxor,BitVec.getLsbD_and,sand,BitVec.getLsbD_not,z.isLt,
  decide_true,tAnd,snot]
 rfl
theorem matches_iota (rc: Lane) {w: Wires} {s:State} {x: Input} (hw: Matches w s x) :
  Matches (iotaW rc w) (iota rc s) x:= by
 unfold Matches at hw
 intro i z
 by_cases e: i.val=0
 ·have eq: i=0:=Fin.ext e
  subst i
  simp only [iotaW,Fin.val_zero,ite_true,Pi.add_apply,hw,iota,lx,Vector.getElem_set_self,
   BitVec.getLsbD_xor,sxor]
 ·simp only [iotaW,if_neg e,iota,Vector.getElem_set,if_neg (Ne.symm e),hw]
theorem matches_round (rc: Lane) {w: Wires} {s:State} {x: Input} (hw: Matches w s x) :
  Matches (roundW rc w) (round rc s) x :=
 matches_iota rc (matches_chi (matches_rho (thetaValid hw)))
def runW (cs:List Lane) (w: Wires):=cs.foldl (fun u c=> roundW c u) w
theorem fold_relation {A B C:Type} (p: A→B→Prop) (f: A→C→A)
  (g: B→C→B) (step: ∀ a b c,p a b→p (f a c) (g b c)) (cs:List C)
  (a: A) (b: B) (h: p a b): p (cs.foldl f a) (cs.foldl g b):= by
 induction cs generalizing a b with
 | nil=> exact h
 | cons c cs ih=> exact ih (f a c) (g b c) (step a b c h)
theorem matches_run (cs:List Lane) (w: Wires) (s:State) (x: Input)
  (h: Matches w s x): Matches (runW cs w) (rounds cs s) x :=
 fold_relation (fun u a=> Matches u a x) (fun u c=> roundW c u) (fun a c=> round c a)
  (fun u a c hu=> matches_round (w:=u) (s:=a) (x:=x) c hu) cs w s h
end Bound24
end
-- Front
section
namespace Plane
def make (i:N):N→N
 | 0=> 0
 | k+1=> let d:=2^k; let w:=make i k
     if i=k then (2^d-1)<<<d else (w&&&(2^d-1))|||(w<<<d)
theorem bit {i k q:N} (hi: i<k) (hq: q<2^k): (make i k).testBit q=q.testBit i:= by
 induction k generalizing q with
 | zero=> omega
 | succ k ih =>
  have fit: q<2^k+2^k:= by simpa only [Nat.pow_succ,Nat.mul_two] using hq
  by_cases same: i=k
  ·subst i
   rw [make,if_pos rfl,bitShl,bitMask]
   by_cases h: 2^k≤q
   ·simp [h,show q-2^k<2^k by omega,Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h hq]
   ·simp [h,bitLt (Nat.lt_of_not_ge h)]
  ·have lt: i<k:= by omega
   rw [make,if_neg same,bitOr,bitAnd,bitMask,bitShl]
   by_cases h: q<2^k
   ·simp [h,not_le.mpr h,ih lt h]
   ·have ge: 2^k≤q:= by omega
    simp only [h,decide_false,andF,decT ge,tAnd,fOr,ih lt (by omega: q-2^k<2^k)]
    conv_rhs=> rw [show q=2^k+(q-2^k) by omega]
    exact (Nat.testBit_two_pow_add_gt lt _).symm
end Plane
open Bound24
namespace FullCube
namespace Boolean
open Finset Submodule
abbrev Cube (n: ℕ):=Finset (Fin n)
abbrev Value (n: ℕ):=Cube n→F
variable {n: ℕ}
def mon (a t: Cube n):F:= if a⊆t then 1 else 0
def low (n d: ℕ): Submodule F (Value n):=span F (Set.range fun a: {t: Cube n // t.card≤d}=> mon a.val)
theorem basis {a: Cube n} {d: ℕ} (size: a.card≤d): mon a∈low n d:=subset_span ⟨⟨a,size⟩,rfl⟩
theorem mono {d e: ℕ} (le: d≤e): low n d≤low n e:= by
 apply span_le.mpr; rintro _ ⟨a,rfl⟩; exact basis (a.property.trans le)
theorem monMul (a b: Cube n): mon a*mon b=mon (a∪b):= by
 funext t
 by_cases ha: a⊆t<;>by_cases hb: b⊆t<;>simp [mon,Finset.union_subset_iff,ha,hb]
theorem one (n d: ℕ): (1:Value n)∈low n d:= by
 rw [←show mon ∅=(1:Value n) from funext fun x=> by simp [mon]]
 exact basis (by simp)
theorem product {f g: Value n} {a b: ℕ} (hf: f∈low n a) (hg: g∈low n b): f*g∈low n (a+b):= by
 induction hf using span_induction with
 | mem x hx =>
  obtain ⟨p,rfl⟩:=hx
  induction hg using span_induction with
  | mem y hy =>
   obtain ⟨q,rfl⟩:=hy; rw [monMul]
   exact basis ((Finset.card_union_le ..).trans (Nat.add_le_add p.property q.property))
  | zero=> simp
  | add _ _ _ _ hx hy=> simpa [mul_add] using (low n _).add_mem hx hy
  | smul _ _ _ hx=> simpa [mul_smul_comm] using (low n _).smul_mem _ hx
 | zero=> simp
 | add _ _ _ _ hx hy=> simpa [add_mul] using (low n _).add_mem hx hy
 | smul _ _ _ hx=> simpa [smul_mul_assoc] using (low n _).smul_mem _ hx
def changeAt {n: ℕ} (i:Fin n) (f: Value n) (x: Cube n):F:= if i∈x then f x+f (x.erase i) else f x
def diff (i:Fin n): Value n →ₗ[F] Value n where
 toFun:=changeAt i
 map_add' f g:= by funext x; by_cases h: i∈x<;>simp [changeAt,h]; ac_rfl
 map_smul' c f:= by funext x; by_cases h: i∈x<;>simp [changeAt,h,mul_add]
def scanF:List (Fin n)→Value n →ₗ[F] Value n
 | []=> LinearMap.id
 | i::js=> (diff i).comp (scanF js)
def agrees (a S x: Cube n):=a⊆x ∧ x∩S⊆a
instance (a S x: Cube n): Decidable (agrees a S x):=inferInstanceAs (Decidable (_ ∧ _))
theorem diffMon (a S: Cube n) (i:Fin n) (fresh: i∉S) (x: Cube n) :
  changeAt i (fun t=> if agrees a S t then 1 else 0) x=if agrees a (insert i S) x then 1 else 0:= by
 have add: agrees a (insert i S) x ↔ agrees a S x ∧ (i∈x→i∈a):= by
  simp only [agrees,Finset.subset_iff,Finset.mem_inter,Finset.mem_insert]; grind
 have rem: agrees a S (x.erase i) ↔ agrees a S x ∧ i∉a:= by
  simp only [agrees,Finset.subset_iff,Finset.mem_inter,Finset.mem_erase]; grind
 rw [changeAt]; simp only [add,rem]
 by_cases hx: i∈x<;>by_cases ha: i∈a<;>by_cases h: agrees a S x<;>simp [hx,ha,h]; decide
theorem onMon (a: Cube n) (js:List (Fin n)) (h: js.Nodup) :
  scanF js (mon a)=fun x=> if agrees a js.toFinset x then 1 else 0:= by
 induction js with
 | nil=> funext x; simp [scanF,agrees,mon]
 | cons i js ih =>
  rw [List.nodup_cons] at h
  funext x; change changeAt i (scanF js (mon a)) x=_
  rw [ih h.2,diffMon a _ i (by simpa using h.1),List.toFinset_cons]
end Boolean
open Boolean Module LinearMap Finset
def number {n: ℕ} (x: Cube n): ℕ:= ∑ i∈x,2^i.val
theorem indexBit {n: ℕ} (x: Cube n) (i:Fin n): (number x).testBit i.val=true ↔ i∈x:= by
 let keys:=x.map Fin.valEmbedding
 have num: number x = ∑ j∈keys,2^j:= by simp [keys,number]
 rw [num,← Nat.mem_bitIndices,← List.mem_toFinset,Finset.toFinset_bitIndices_sum_two_pow]
 simpa [keys,Fin.val_inj]
def packN (src:N→N) (w:N):N→N
 | 0=> 0
 | k+1=> src 0|||(packN (fun i=> src (i+1)) w k<<<w)
theorem fieldBit (src:N→N) (w:N) (bound: ∀ i,src i<2^w) (k i j:N)
  (hi: i<k) (hj: j<w): (packN src w k).testBit (w*i+j)=(src i).testBit j:= by
 induction k generalizing i src with
 | zero=> omega
 | succ k ih =>
  rw [packN,bitOr,bitShl]
  cases i with
  | zero=> simp [not_le.mpr hj]
  | succ i =>
   have ge: w≤w*(i+1)+j:= by rw [Nat.mul_succ]; omega
   have z:=bitLt ((bound 0).trans_le (monoPow (by decide) ge))
   rw [z,fOr,decT ge,tAnd,show w*(i+1)+j-w=w*i+j by rw [Nat.mul_succ]; omega]
   exact ih _ (fun n=> bound (n+1)) i (by omega)
end FullCube
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
namespace Split
open FullCube
def rangeF (f:N→N) (w a n:N):=packN (fun j=> f (a+j)) w n
theorem zeroR (f w a): rangeF f w a 0=0:=rfl
theorem succR (f w a n): rangeF f w a (n+1)= f a|||(rangeF f w (a+1) n<<<w):= by
 simp only [rangeF,packN,Nat.add_zero,show (fun i=> f (a+(i+1)))=(fun i=> f ((a+1)+i)) by funext i; congr 1; omega]
theorem appendR (f w a n m): rangeF f w a (n+m)=rangeF f w a n|||(rangeF f w (a+n) m<<<(w*n)):= by
 induction n generalizing a with
 | zero=> simp [zeroR]
 | succ n ih =>
  rw [show n+1+m=(n+m)+1 by omega,succR,succR,ih,Nat.shiftLeft_or_distrib,← Nat.shiftLeft_add,Nat.mul_succ,Nat.or_assoc,show a+1+n=a+(n+1) by omega]
def subtree (f:N→N) (w a:N):N→N
 | 0=> f a
 | h+1=> subtree f w a h|||(subtree f w (a+2^h) h<<<(w*2^h))
theorem subtree_ok (f w a h): subtree f w a h=rangeF f w a (2^h):= by
 induction h generalizing a with
 | zero=> simp [subtree,rangeF,packN]
 | succ h ih=> rw [subtree,ih,ih,show 2^(h+1)=2^h+2^h by rw [Nat.pow_succ]; omega,appendR]
def pieces (f:N→N) (w a:N):List N→N
 | []=> 0
 | h::hs=> subtree f w a h|||(pieces f w (a+2^h) hs<<<(w*2^h))
def count:List N→N | []=> 0 | h::hs=> 2^h+count hs
theorem pieces_ok (f w a hs): pieces f w a hs=rangeF f w a (count hs):= by
 induction hs generalizing a with
 | nil=> rfl
 | cons h hs ih=> simp only [pieces,subtree_ok,ih,count,appendR]
def packF (f:N→N) (w:N) (hs:List N):=pieces f w 0 hs
theorem pack_ok (f w hs n) (width: count hs=n): packF f w hs=packN f w n:= by simp only [packF,pieces_ok,width,rangeF,Nat.zero_add]
end Split
namespace Chart
open Bound24 FullCube FullCube.Boolean
def plus (a b:State):State:=mkVec fun i:Fin 25=> a[i]^^^b[i]
def zero:State:=Vector.replicate 25 0
def sumd:List State→N→State
 | [],_=> zero
 | d::ds,t=> if t.testBit 0 then plus d (sumd ds (t>>>1)) else sumd ds (t>>>1)
structure Grid where
 base:State
 ds:List State
def run (g: Grid) (n:N):=plus g.base (sumd g.ds n)
def word (n:N):State:=mkVec fun l:Fin 25=> BitVec.ofNat 64 (n>>>(64*l.val))
end Chart
namespace Chart
macro:max "row%" n:num : term => do
 let mut x:=n.getNat
 let mut w:=(x % (1<<<320))*(((1<<<1600)-1)/((1<<<320)-1))
 x:=x>>>320
 for _ in [:21] do
  let p:=x % 2048
  if p != 0 then w:=w^^^(1<<<(p-1))
  x:=x>>>11
 let v:=Lean.Syntax.mkNumLit (toString w)
 `($v:num)
def seedBase:N:=0x71a9d4ee2402b9a38ad5fb5967e9acc0cd2f7918c26c3ed330d999546cfc8614e6b02f40f4df36ce1868cd1cb1b4d35c02ea7f8d24741ce273793a9925272eab1418b3a4c2004df955728d06666b711980a1046d86f5e2da6e0c05b5986cc7854c9a53c1483125bd74184d155b6fd11b3b1a2a66b0e7dadf984423b27a71a2ef25e25b40854e2824021c8c183098a566ec9cfa9fbc21786887d1cf2ac2768aab4830e82b68e91acba37d31203fa27dbba1762c33cbdb8c9457200b695065278fcb756339fe769807
def seedAxes:List N:=[
 row% 0x2efd05a010ba0db6f50a744e11732803fc76047c6bc0abc6826ebdc989b349abf7809bb15e321e26f34de00a4d5f8d795c4cd378f17bb134baf7133,
 row% 0x31460cb3b21616ba465ec2d4427748c850d70ef1702341b01a89c8a138d2c0409f5e65862b1aa6fabb4df4854aaf267fc4f13f391c9a7b8a926bf6b389e6375d9a,
 row% 0x62ea5531a53ca58ff1adbab63622b10fb1c8320638b515623e1ec1e03ac303e22fe00334d83501ae58200cff5bf3262e07600b962a9d05721f2012c894f1092611e027e5c1,
 row% 0x62bc0b70680cbe8d4d65741ec39a69caa81379af1595e2f95b4dae26b9a4d6b2444d5d78908f1340e2f74135e306bc246a6efbc4d6189ab18f81,
 row% 0x619b155166fc927b4e81be2925086ec7c8eb1122142a0030580024da8a4bcb6098004f13ef89b4a0280006bedb1e13607800189904cd7b20280015e492d13f2,
 row% 0xc0f776764c088ce2d953075968ed1b1e7352618b893a2322bc398153113e44263ccd2adaf2690b79a771251c9010a735feebfeb9f082a1c4b009f690d0bba7af4cde07e,
 row% 0x5eab254f663c5386b0896c27b49c760e497a20e40c6305d9f9cd6afd1b43496e4e711261647bfa7d3debc79b5a997821a009a3789a6e88dafbde2c4e3f9c588,
 row% 0x5fd9db36e46466694ce0db95120c1881182193f79a6184f12a88f1f35f9a806bad25d69c4b798189f874153af44e815eb63fb90262f8824c46d6,
 row% 0x31d5d09a930a3cc4d6e2c7d691d63885e0b212d20212405008dc0457139c4ee39fcdee2ebf7ae3b10970e6a098024e6638eb38fde6f78a052b0875bcde7356ebcb,
 row% 0x63ec3563ebdd6696f07dffb96702cf590aba5129e134a3140c68055028a54b561bb8ae335793289259025d5c0888be3e6f77417aa5aa6d1afdb3fbc2f4d91162a15d79b6bf,
 row% 0x17267cce78e4da1ab3043f660cae9121001b81782daba61806bdf2780acbf9a8989cf034db9ab79815e710c4c68d44e824deb0af75b02f880f009126e8,
 row% 0x2b44b9842e6191abc5169e8d10e31582041500e55b5e0d0eb5af2009144d3fa09a266003e2f1a5fde1782011ea6bd20cd534e006af89b97717c6e00,
 row% 0x24fc83856f2dd12863102d8458345e2c9b7ac6bc4c7d4d69e335989af2d2f110d5c415e26e286bc317afa4d78b0489aabc278f135b75,
 row% 0x30bda8b0d2421c36a5809bcef1b81ce3242102540004e3b5498d3c7c00004c45f157d6340001832d6a4dacdc000153a688f2208c000244f85c697d2,
 row% 0x95b056033ca718c5d5fab04dc658730d716a2800f0027e23e7011d43cd0c2d718e9b8151af0ad12600993b9625128bc53dee39857b2669a9bcdd6e293301,
 row% 0xbed7beb2d1c994fa5e02dd46050c4a05149bd15febabe91261e01e4b09c9e3c798d7bcf4de9eb1a34b139863cc0d662c6abce19a71b1056ab,
 row% 0x178aedd089ecf55d62c94385bc6007d0b79a04c58f09a9e344e3ef3406de20da2fd6e6bf18cd731da6113896957122b9f9b8f5e8a5ebcc9,
 row% 0x304dafaab29a073ee786e15882b8552960c78d015c2641d817d7ef0f1bc41ecbde12e686f9af905271bd38f8ce27ad47ec98f5f57d789c830ee604e5e135870cd3,
 row% 0xbbd536824f27ccea162a183e82f048879e0b5262127c051a9d340789be3c096201a2635d9ac413573bda6c4ee2ac0092299faaf7d724063cc,
 row% 0x2f055696d2523e400704cf9902c12602ac1480bc85f8c3c2f1b89c656d6b31a26bf5fafee68af62f8884c264385c957b5c6f3794f549e9344d66f34,
 row% 0x255c87827011c52ae3603544f01cd7899f35e845c688135e05c4c6e3af6bbc4d3baf3668267a9af1b826bb8b7824e26bef789f5b34d1,
 row% 0x5dcaed40a663e474cded652c32722e847877bf87898849e277019f235e26f8d7ad01e02c4d766b131302d60af13b8abc4b0512526bdf5c9aed02,
 row% 0x187afa4978bad316da00380668a4045ebc04d78b969ab8209a6f135e9be2f6a5e266bc4cb6d786fcd7b89af1e9136ab71375e26a84bc6f4,
 row% 0x313db8b53592a7cbc941021f43bf5469852922f34a624498118f75c6ad84d4ad2ba0049838ef1151493e6f14e1e6b80b1e6e66a489389ae80d13b88fcef5e3fe31,
 row% 0x317dd2b8b522544868dcfc9da3a3660c00c895925e2744601be6b5bb898ca7fa0c389ab93156fab167f5e16e2a5fb54d7e04d41d48f2452f50ef15811c682fa5ad,
 row% 0x608b9b552a1ca39031a5f6baf73ccad86afb5dc87cd512a23a2604381663e22a825dc9eeac56d78184bc90cd51911355806783014938bc74819eaabbed1a9ac581508c99fe]
def seed: Grid:= ⟨word seedBase,seedAxes.map word⟩
end Chart
namespace Chart
def core:N:=0x4005094400048008806253a18c0f15491a24008426a8d500740f0c6024615041ae6a56218ec21744102c800000140c99311000431408276c7764040a88b6840004084000000148b55310444b94bbe2a10f08f4ab0070c408081502c890401381863127866845e4aa0300a53c04300102843550d3ec5572c42a788b234465100190008041022020b107215423f88792c0295881411648003590015e00a882a64b271a64e71058900010000a40a9202749248470061d04040a231e42a1ac00990010805c02207c8
def dirs:List N:=[
 row% 0x18ef00dc1b035ee9dcfc9792c23e4304586b04600c00000000000000000000000000000000000000000000000000000000000000000000000000000000,
 row% 0x309dafb275be97cda8b7069eda5c3384d87b03600000000000000000000000000000000000000000000000000000000000000000000000000000000,
 row% 0x625bcb4966dc9b8b6e318623f2fe3e84903a00000000000000000000000000000000000000000000000000000000000000000000000000000000,
 row% 0x30ddfdbb76f6bed1b9590b18d1d72ae3584b05600000000000000000000000000000000000000000000000000000000000000000000000000000000,
 row% 0x5feb794fa9e4e796119613bf07ca41c618ab08e0ac0380300000000000000000000000000000000000000000000000000000000000000000000000000000000,
 row% 0x2ecd599ab2564345577ae099b3025fabd95eab648660c9e8bd00000000000000000000000000000000000000000000000000000000000000000000000000000000,
 row% 0x304602b91622a14c396f20e3bc374666cc4981300000000000000000000000000000000000000000000000000000000000000000000000000000000,
 row% 0x5cca1930a41442766ccd131661c22e41c82100000000000000000000000000000000000000000000000000000000000000000000000000000000,
 row% 0x633be74ce74ca98d2e698d20d29a2801000800000000000000000000000000000000000000000000000000000000000000000000000000000000,
 row% 0x605b434866644d818f35e624e31c4a07402800000000000000000000000000000000000000000000000000000000000000000000000000000000,
 row% 0x5d8a3133a273bf4e48c8b912d1da2141680500000000000000000000000000000000000000000000000000000000000000000000000000000000,
 row% 0xc0f68e91cce89f039e7a503205407502a00000000000000000000000000000000000000000000000000000000000000000000000000000000,
 row% 0x611b5b64696cd88b3061ecbd84b46687a03400000000000000000000000000000000000000000000000000000000000000000000000000000000,
 row% 0xbd94b25ec7d8a70f5e9a363d06d87282500000000000000000000000000000000000000000000000000000000000000000000000000000000,
 row% 0x63bb7765e8bc43807009e1a443085106f01e00000000000000000000000000000000000000000000000000000000000000000000000000000000,
 row% 0x58ba9742d87adb59ea3d3c2523a46e06588b00000000000000000000000000000000000000000000000000000000000000000000000000000000,
 row% 0x5b7a6ee1d9dac7576a1d3f2643fc6907b87700000000000000000000000000000000000000000000000000000000000000000000000000000000,
 row% 0xc697d2da590a213ee3e43b7f89f4de81700000000000000000000000000000000000000000000000000000000000000000000000000000000,
 row% 0x16cd9bac356e9e9301fa3405807987300000000000000000000000000000000000000000000000000000000000000000000000000000000,
 row% 0x99720605bc1772ae53e27a4786e8be17a00000000000000000000000000000000000000000000000000000000000000000000000000000000,
 row% 0x18e6dcd95a2b106203c13044706e01c00000000000000000000000000000000000000000000000000000000000000000000000000000000,
 row% 0x16c59aac156a9e12f1f833c5787887100000000000000000000000000000000000000000000000000000000000000000000000000000000,
 row% 0x2f85cea1d27d86a8d3946286488900000000000000000000000000000000000000000000000000000000000000000000000000000000,
 row% 0x3175aeb151da1abf64ee6dcbb81100000000000000000000000000000000000000000000000000000000000000000000000000000000,
 row% 0x4fd9670f5f9bab5569b0d616e00000000000000000000000000000000000000000000000000000000000000000000000000000000,
 row% 0x12ba1c3f87dce99532694ce8a4d396900000000000000000000000000000000000000000000000000000000000000000000000000000000]
def third: Grid:= ⟨word core,dirs.map word⟩
end Chart
namespace Chart
open Bound24 FullCube FullCube.Boolean
def lin (a:State):=rhoPi (theta a)
theorem plus_zero (a): plus a zero=a:= by
 apply vecExtn; intro i h; simp [plus,zero]
theorem rotX (a b: Lane) (r:N) :
  (a^^^b).rotateLeft r=a.rotateLeft r^^^b.rotateLeft r:= by
 apply BitVec.eq_of_getLsbD_eq
 intro i h
 let z:Fin 64:= ⟨i,h⟩
 change BitVec.getLsbD _ z.val=BitVec.getLsbD _ z.val
 rw [BitVec.getLsbD_xor,rotated,rotated,rotated,BitVec.getLsbD_xor]
theorem cross (a b c d: Lane): (a^^^b)^^^(c^^^d)=(a^^^c)^^^(b^^^d):= by
 rw [BitVec.xor_assoc,← BitVec.xor_assoc b,BitVec.xor_comm b c,BitVec.xor_assoc,BitVec.xor_assoc]
theorem elm (a:State) (i:Fin 25): a[i]=a[i.val]:=rfl
theorem colX (a b:State) (x:N): col (plus a b) x=col a x^^^col b x:= by
 simp only [col,lx,ln,plus,elm,getFn]
 symm
 rw [cross,cross (a[_]^^^_^^^_),cross (a[_]^^^_),cross (a[_])]
theorem linX (a b:State): lin (plus a b)=plus (lin a) (lin b):= by
 have th: theta (plus a b)=plus (theta a) (theta b):= by
  apply vecExtn; intro i h
  simp only [theta,getFn,lx,colX,rotX]
  simp only [plus,elm,getFn]
  rw [cross (a[i]),cross]
 rw [lin,th]
 apply vecExtn; intro i h
 simp only [lin,rhoPi,ln,plus,elm,getFn,rotX]
theorem sum_lin (ds:List State) (t:N): lin (sumd ds t)=sumd (ds.map lin) t:= by
 induction ds generalizing t with
 | nil =>
  have h:=linX zero zero
  rw [plus_zero] at h
  have hh: plus (lin zero) (lin zero)=zero:= by
   apply vecExtn;intro i hi;simp [plus,zero]
  exact h.trans hh
 | cons d ds ih =>
  simp only [mapCons,sumd]; split<;>simp only [linX,ih]
def adj (v:State) (i:Fin 25) :=
 ln v (i.val+1) (i.val/5)|||ln v (i.val+2) (i.val/5)
def cover:List State→Fin 25→Lane
 | [],_=> 0
 | d::ds,i=> adj d i|||cover ds i
def good:List State→Bool
 | []=> true
 | d::ds=> (fins 25).all (fun i=> (adj d i&&&cover ds i) == 0)&&good ds
theorem cover_ok (ds:List State) (t:N) (i:Fin 25) (z:N)
  (h: (adj (sumd ds t) i).getLsbD z=true): (cover ds i).getLsbD z=true:= by
 induction ds generalizing t with
 | nil=> simp [sumd,adj,ln,zero] at h
 | cons d ds ih =>
  rw [cover,BitVec.getLsbD_or]
  rw [sumd] at h
  split at h
  ·by_cases ha: (adj d i).getLsbD z=true
   ·simp [ha]
   ·apply Bool.or_eq_true_iff.mpr; right; apply ih (t>>>1)
    simp only [adj,ln,plus,elm,getFn,BitVec.getLsbD_or,BitVec.getLsbD_xor] at *
    simp at ha
    simp [ha] at h
    exact Bool.or_eq_true_iff.mpr h
  ·exact Bool.or_eq_true_iff.mpr (.inr (ih _ h))
theorem bit_split (a b c d e f u v w:Bool)
  (h: ((e||f)&&(v||w))=false) :
 ((a^^(d^^u))^^(!(b^^(e^^v))&&(c^^(f^^w)))) =
  ((((a^^d)^^(!(b^^e)&&(c^^f)))^^(a^^((!b)&&c)))^^((a^^u)^^(!(b^^v)&&(c^^w)))):= by
 revert a b c d e f u v w
 decide +kernel
theorem chi_split (p d y:State) (h: ∀ i,adj d i&&&adj y i=0) :
  chi (plus p (plus d y))=plus (plus (chi (plus p d)) (chi p)) (chi (plus p y)):= by
 apply vecExtn; intro i hi
 apply BitVec.eq_of_getLsbD_eq; intro z hz
 have t:=congrArg (fun x: Lane=> x.getLsbD z) (h ⟨i,hi⟩)
 simp only [adj,ln,BitVec.getLsbD_and,BitVec.getLsbD_or,show (0: Lane).getLsbD z=false from by simp] at t
 simp only [chi,plus,elm,getFn,ln,lx,BitVec.getLsbD_xor,BitVec.getLsbD_and,
  BitVec.getLsbD_not,decT hz,tAnd]
 exact bit_split _ _ _ _ _ _ _ _ _ t
theorem triple (a b c k: Lane): (a^^^b^^^c)^^^k =
  ((a^^^k)^^^(b^^^k))^^^(c^^^k):= by
 rw [cross a k,BitVec.xor_self,BitVec.xor_zero,BitVec.xor_assoc]
theorem iota_split (a b c:State) (k: Lane) :
  iota k (plus (plus a b) c)=plus (plus (iota k a) (iota k b)) (iota k c):= by
 apply vecExtn; intro i hi
 simp only [iota,plus,lx,elm,getFn,Vector.getElem_set]
 split
 ·exact triple _ _ _ _
 ·rfl
def step (k: Lane) (g: Grid): Grid :=
 ⟨round k g.base,g.ds.map fun d=> plus (round k (plus g.base d)) (round k g.base)⟩
theorem step_ok (k: Lane) (p:State) (ds:List State) (t:N) (h: good (ds.map lin)=true) :
  round k (run ⟨p,ds⟩ t)=run (step k ⟨p,ds⟩) t:= by
 induction ds generalizing t with
 | nil=> simp [run,step,sumd,plus_zero]
 | cons d ds ih =>
  rw [mapCons,good,Bool.and_eq_true] at h
  have c:=ih (t>>>1) h.2
  simp only [run,step,mapCons,sumd] at c ⊢
  split
  ·have sep (i): adj (lin d) i&&&adj (lin (sumd ds (t>>>1))) i=0:= by
    rw [sum_lin]
    have v:=beq_iff_eq.mp (List.all_eq_true.mp h.1 i (List.mem_finRange i))
    apply BitVec.eq_of_getLsbD_eq; intro z hz
    have u:=congrArg (fun w: Lane=> w.getLsbD z) v
    simp only [BitVec.getLsbD_and,show (0: Lane).getLsbD z=false from by simp] at u ⊢
    by_cases f: (adj (sumd (ds.map lin) (t>>>1)) i).getLsbD z=true
    ·have g:=cover_ok _ _ _ _ f
     rw [f,← g]; exact u
    ·simp [f]
   have changeStep: round k (plus p (plus d (sumd ds (t>>>1)))) =
     plus (plus (round k (plus p d)) (round k p)) (round k (plus p (sumd ds (t>>>1)))):= by
    simp only [round,← show ∀ a,lin a=rhoPi (theta a) from fun _=> rfl,linX]
    rw [chi_split _ _ _ sep,iota_split]
   rw [changeStep,c]
   apply vecExtn; intro i hi
   simp only [plus,elm,getFn,BitVec.xor_assoc]
   rw [← BitVec.xor_assoc,BitVec.xor_comm _ (round k p)[i],BitVec.xor_assoc]
  ·exact c
abbrev Vec := Fin 25 → Nat
local infixl:34 " +^+ " => Nat.xor
local infixl:33 " +|+ " => Nat.lor
local infixl:35 " +&+ " => Nat.land
def vword (n : Nat) : Vec := fun i => Nat.mod (Nat.shiftRight n (64*i.val)) (2^64)
def addV (a b : Vec) : Vec := fun i => a i +^+ b i
def colV (a : Vec) (i : Nat) :=
  a (idx i 0) +^+ a (idx i 1) +^+ a (idx i 2) +^+ a (idx i 3) +^+ a (idx i 4)
def rotV (x n:Nat) :=
  let r := Nat.mod n 64
  let y := Nat.mod x (2^64)
  Nat.lor (Nat.mod (Nat.shiftLeft y r) (2^64)) (Nat.shiftRight y (64-r))
def mixV (a : Vec) : Vec := fun i =>
  let k := idx (src i) (src i/5)
  rotV (a k +^+ colV a (k.val+4) +^+ rotV (colV a (k.val+1)) 1) (rhoOff (src i))
def outV (x : Vec) (k : Lane) : Vec := fun i =>
  let z := x i +^+ (18446744073709551615 +^+ x (near i 1)) +&+ x (near i 2)
  if i.val=0 then z +^+ k.toNat else z
def pairV (v : Vec) (i : Fin 25) := v (near i 1) +|+ v (near i 2)
def coverV : List Vec → Fin 25 → Nat
  | [], _ => 0
  | d::ds, i => pairV d i +|+ coverV ds i
def goodV : List Vec → Bool
  | [] => true
  | d::ds => (List.finRange 25).all (fun i => Nat.beq (pairV d i +&+ coverV ds i) 0) && goodV ds
structure Small where
  b : Vec
  xs : List Vec
def via (k : Lane) (g : Small) : Small :=
  let a := mixV g.b
  let b := outV a k
  ⟨b, g.xs.map fun d => addV (outV (addV a (mixV d)) k) b⟩
def sameV (s t : Vec) := (List.finRange 25).all (fun i => s i == t i)
def sameL : List Vec → List Vec → Bool
  | a::as',b::bs => sameV a b && sameL as' bs
  | [],[] => true
  | _,_ => false
def validate (k : Lane) (a b : Small) :=
  let g := via k a
  goodV (a.xs.map mixV) && sameV g.b b.b && sameL g.xs b.xs
theorem rotV_ok (x n:Nat) : BitVec.ofNat 64 (rotV x n) = (BitVec.ofNat 64 x).rotateLeft n := by
  change BitVec.ofNat 64 ((BitVec.ofNat 64 x).rotateLeft n).toNat = _
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
def full (a : Vec) : State := Vector.ofFn fun i => BitVec.ofNat 64 (a i)
def loadGrid (g : Small) : Grid := ⟨full g.b,g.xs.map full⟩
theorem full_mix (a : Vec) : full (mixV a) = lin (full a) := by
  apply Vector.ext; intro i hi
  simp only [full,mixV,lin,rhoPi,theta,ln,elm,Vector.getElem_ofFn,col,colV,lx,rotV_ok,Nat.xor_eq,BitVec.ofNat_xor]
  rfl
theorem full_add (a b : Vec) : full (addV a b) = plus (full a) (full b) := by
  apply Vector.ext; intro i hi
  simp only [full,addV,plus,elm,Vector.getElem_ofFn,Nat.xor_eq,BitVec.ofNat_xor]
theorem full_out (a : Vec) (k : Lane) : full (outV a k) = iota k (chi (full a)) := by
  apply Vector.ext; intro i hi
  simp only [full,outV,iota,chi,Vector.getElem_set,ln,elm,Vector.getElem_ofFn,lx,Nat.land_eq,Nat.xor_eq,BitVec.ofNat_and,BitVec.ofNat_xor]
  by_cases h : i = 0
  · subst i; simp only [ite_true,BitVec.ofNat_xor,BitVec.ofNat_and,BitVec.ofNat_toNat,BitVec.setWidth_eq]; rfl
  · rw [if_neg h,if_neg (Ne.symm h)]; simp only [BitVec.ofNat_xor,BitVec.ofNat_and]; rfl
theorem via_step (k : Lane) (g : Small) : loadGrid (via k g) = step k (loadGrid g) := by
  simp only [via,loadGrid,step,List.map_map,Function.comp_def,full_add,full_out,full_mix,
    round,← show ∀ a,lin a = rhoPi (theta a) from fun _ => rfl,linX]
theorem full_pair (a : Vec) (i : Fin 25) : BitVec.ofNat 64 (pairV a i) = adj (full a) i := by
  simp only [pairV,adj,ln,full,Vector.getElem_ofFn,Nat.lor_eq,BitVec.ofNat_or]
  rfl
theorem full_cover (l : List Vec) (i : Fin 25) : BitVec.ofNat 64 (coverV l i) = cover (l.map full) i := by
  induction l with
  | nil => rfl
  | cons d ds ih => rw [coverV,cover.eq_def _ _] <;> simp only [List.map_cons,Nat.lor_eq,BitVec.ofNat_or,full_pair,ih]
theorem full_good (l : List Vec) (ok:goodV l=true) : good (l.map full)=true := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    rw [goodV,Bool.and_eq_true] at ok
    rw [List.map_cons,good,Bool.and_eq_true]
    refine ⟨List.all_eq_true.mpr ?_,ih ok.2⟩
    intro i h
    have a := List.all_eq_true.mp ok.1 i h
    change (pairV d i &&& coverV ds i == 0) = true at a
    rw [← full_pair, ← full_cover, ← BitVec.ofNat_and, beq_iff_eq.mp a]
    rfl
theorem same_eq (p q : Vec) (h : sameV p q = true) : p = q := by
  funext i
  exact beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_finRange i))
theorem same_list (p q : List Vec) (h : sameL p q = true) : p = q := by
  induction p generalizing q with
  | nil => cases q <;> simp [sameL] at *
  | cons a p ih =>
    cases q with
    | nil => simp [sameL] at h
    | cons b q =>
      rw [sameL,Bool.and_eq_true] at h
      rw [same_eq _ _ h.1,ih _ h.2]
theorem apply_step (k : Lane) (a b : Small) (h : validate k a b = true) (t : Nat) :
    round k (run (loadGrid a) t) = run (loadGrid b) t := by
  simp only [validate,Bool.and_eq_true] at h
  have v : via k a = b := by
    have eq : ((via k a).b,(via k a).xs) = (b.b,b.xs) :=
      Prod.ext (same_eq _ _ h.1.2) (same_list _ _ h.2)
    exact congrArg (fun r : Vec × List Vec => Small.mk r.1 r.2) eq
  have u := full_good _ h.1.1
  have e : good ((loadGrid a).ds.map lin) = true := by
    simp only [loadGrid,List.map_map,Function.comp_def,full_mix] at u ⊢
    exact u
  rw [←v,via_step]
  exact step_ok _ _ _ _ e


def start: Small:= ⟨vword seedBase,seedAxes.map vword⟩
def hold (v:Vec):N:=((fins 25).reverse.foldl (fun a j=> (a<<<64)|||(v j)) 0)
def cache (g: Small):=(hold g.b,g.xs.map hold)
def small (p:N × List N): Small:= ⟨vword p.1,p.2.map vword⟩
def firstP:N × List N:=eval% cache (via 1 start)
def secondP:N × List N:=eval% cache (via 0x8082 (small firstP))
def vfinal: Small:= ⟨vword core,dirs.map vword⟩
theorem p1: validate 1 start (small firstP)=true:= by decide +kernel
theorem p2: validate 0x8082 (small firstP) (small secondP)=true:= by decide +kernel
theorem p3: validate 0x800000000000808A (small secondP) vfinal=true:= by decide +kernel
def sourceState (x: Cube 26):=run seed (number x)
def restRC:=RC.drop 3
theorem first3 (s:State): keccakF s =
  rounds restRC (round 0x800000000000808A (round 0x8082 (round 1 s))):= by
 unfold keccakF
 rw [show RC=1 :: 0x8082 :: 0x800000000000808A :: restRC from rfl]
 simp only [rounds,foldCons]
theorem load_ok (n:Nat) (l:List Nat) :
    loadGrid ⟨vword n,l.map vword⟩=⟨word n,l.map word⟩:= by
  have same (x:Nat) : full (vword x) = word x := by
    unfold full word
    congr 1
    funext i
    change BitVec.ofNat 64 ((BitVec.ofNat 64 (x>>>(64*i.val))).toNat) = _
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  simp only [loadGrid,List.map_map,Function.comp_def,same]
theorem agree (x: Cube 26): keccakF (sourceState x)=rounds restRC (run third (number x)):= by
 have a:=apply_step 1 start _ p1 (number x)
 have b:=apply_step 0x8082 _ _ p2 (number x)
 have c:=apply_step 0x800000000000808A _ vfinal p3 (number x)
 have s: loadGrid start=seed:= by unfold start seed; apply load_ok
 have e: loadGrid vfinal=third:=load_ok core dirs
 rw [first3,sourceState,←s,a,b,c,e]
theorem bit_add (a b:State) (j:Fin 1600) :
  scalar (bit (plus a b) j)=scalar (bit a j)+scalar (bit b j):= by
 simp only [bit,plus,elm,getFn,BitVec.getLsbD_xor,sxor]
theorem affineDs (ds:List State) (j:Fin 1600) (k:N) (h: ds.length+k≤26) :
  (fun x: Cube 26=> scalar (bit (sumd ds (number x>>>k)) j))∈low 26 1:= by
 induction ds generalizing k with
 | nil =>
  have z: scalar (bit zero j)=0:= by simp [scalar,bit,zero]
  simp only [sumd,z]; exact (low 26 1).zero_mem
 | cons d ds ih =>
  rw [List.length_cons] at h
  let z:Fin 26:= ⟨k,by omega⟩
  have e: (fun x: Cube 26=> scalar (bit (sumd (d::ds) (number x>>>k)) j)) =
    scalar (bit d j) • mon {z} +
    (fun x: Cube 26=> scalar (bit (sumd ds (number x>>>(k+1))) j)):= by
   funext x
   rw [sumd,bitShr,Nat.add_zero,←shrAdd,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
   change scalar (bit (if (number x).testBit z.val then _ else _) j)=_
   by_cases hz: z∈x<;>simp [indexBit,hz,bit_add,mon]
  rw [e]
  exact (low 26 1).add_mem ((low 26 1).smul_mem _ (basis (a:={z}) (d:=1) (by simp)))
   (ih (k+1) (by omega))
theorem inputLow (j:Fin 1600): (fun x=> bitsZ (sourceState x) j)∈low 26 1:= by
 have const: (fun _: Cube 26=> scalar (bit seed.base j))∈low 26 1:= by
  unfold scalar
  split
  ·exact one 26 1
  ·exact (low 26 1).zero_mem
 change (fun x: Cube 26=> scalar (bit (plus seed.base (sumd seed.ds (number x))) j))∈_
 simp_rw [bit_add]
 exact (low 26 1).add_mem const (affineDs seed.ds j 0 (by decide))
def mixed: Small:= ⟨mixV vfinal.b,vfinal.xs.map mixV⟩
def cached:N × List N:=eval% cache mixed
def atChi: Grid:= ⟨word cached.1,cached.2.map word⟩
theorem mix_check: sameV mixed.b (small cached).b&&sameL mixed.xs (small cached).xs:= by decide +kernel
theorem frontWire (n:N): run atChi n=lin (run third n):= by
 have m:=mix_check
 rw [Bool.and_eq_true] at m
 have t: mixed=small cached:= by
  have v: (mixed.b,mixed.xs)=((small cached).b,(small cached).xs) :=
   Prod.ext (same_eq _ _ m.1) (same_list _ _ m.2)
  exact congrArg (fun r:Vec × List Vec=> Small.mk r.1 r.2) v
 have eq: loadGrid (small cached)=atChi:=load_ok _ _
 have h: loadGrid vfinal=third:=load_ok core dirs
 rw [←eq,←t,←h,run,run,linX,sum_lin]
 simp only [mixed,loadGrid,full_mix,List.map_map,Function.comp_def]
def firstK: Lane:=0x8000000080008000
def tailRC:=RC.drop 4
theorem startRC: restRC=firstK :: tailRC:=rfl
end Chart
namespace Direct
open FullCube FullCube.Boolean
def state (x: Cube 26):State:=Chart.run Chart.third (number x)
def point (x: Cube 26):=bitsZ (state x)
inductive Rows where
 | leaf (w:N)
 | fork (left right: Rows)
 deriving Lean.ToExpr,DecidableEq
def buildRows (f:N→N) (i:N):N→Rows
 | 0=> .leaf (f i)
 | h+1=> .fork (buildRows f i h) (buildRows f (i+2^h) h)
def atRow: Rows→N→N→N
 | .leaf w,_,_=> w
 | .fork a b,d,i=> if i<d then atRow a (d/2) i else atRow b (d/2) (i-d)
end Direct
namespace GridW
open FullCube FullCube.Boolean
open Direct (state point Rows buildRows atRow)
def X (t:N):= {x: Cube 26 // number x / 8192=t}
variable {t:N}
def pos (x: X t):=number x.val % 8192
theorem posLt (x: X t): pos x<8192:=modLt _ (by decide)
abbrev Table:=Vector N 25
def loc (z:Fin 64) (x: X t):=64*pos x+z.val
def spread (x:N):N→N
 | 0=> x
 | k+1=> let y:=spread x k; borN y (shl y (64*2^k))
theorem spread_eq (x k:N): spread x k=packN (fun _=> x) 64 (2^k):= by
 induction k with
 | zero=> simp [spread,packN]
 | succ k ih =>
  change spread x k|||(spread x k<<<(64*2^k))=_
  rw [ih,show 2^(k+1)=2^k+2^k by rw [Nat.pow_succ]; omega]
  exact (Split.appendR (fun _=> x) 64 0 _ _).symm
def copy64 (w:N):=spread w 13
theorem copyRead (a:N) (h: a<2^64) (z:Fin 64) (x: X t) :
  (copy64 a).testBit (loc z x)=a.testBit z.val:= by
 rw [copy64,spread_eq]; exact fieldBit _ 64 (fun _=> h) _ _ _ (posLt x) z.isLt
def mask (n:N):=copy64 ((1<<<n)-1)
theorem mask_bit {n:N} (h: n≤64) (z:Fin 64) (x: X t) :
  (mask n).testBit (loc z x)=decide (z.val<n):= by
 rw [mask,pow2,copyRead _ _ z x,bitMask]
 exact (subLt (pos2 _) (by decide: 0<1)).trans_le (monoPow (by decide) h)
def rol (a r:N) :=
 let b:=Nat.mod r 64
 let c:=Nat.sub 64 b
 borN (shl (bandN a (mask c)) b)
   (bandN (shr a c) (mask b))
theorem rotBit (a r:N) (z:Fin 64) (x: X t) :
  (rol a r).testBit (loc z x)=a.testBit (loc (reindex r z) x):= by
 have hr: r%64<64:=modLt r (by decide)
 have hz:=z.isLt
 change (((a&&&mask (64-r%64))<<<(r%64)) |||
  ((a>>>(64-r%64))&&&mask (r%64))).testBit (loc z x)=_
 rw [bitOr,bitShl,bitAnd,bitAnd,
  bitShr,mask_bit (by omega) z x]
 by_cases h: z.val<r%64
 ·have unknown: (decide (r%64≤loc z x) &&
    (a.testBit (loc z x-r%64)&&(mask (64-r%64)).testBit (loc z x-r%64)))=false:= by
   by_cases g: r%64≤loc z x
   ·let u:Fin 64:= ⟨64-r%64+z.val,by omega⟩
    have e: loc z x-r%64=64*(pos x-1)+u.val:= by
     dsimp [loc,u] at *; omega
    have le: pos x-1<2^13:= by have:=posLt x;omega
    have bound: 2^(64-r%64)-1<2^64 :=
     (subLt (pos2 _) (by decide: 0<1)).trans_le
      (monoPow (by decide) (by omega))
    rw [e,mask,copy64,pow2,spread_eq,fieldBit _ _ (fun _=> bound) _ _ _ le u.isLt,
     bitMask,decF (by dsimp [u];omega: ¬u.val<64-r%64)]
    simp
   ·simp [g]
  rw [unknown,fOr,decT h,andT]
  congr 1; simp only [loc,reindex,if_pos h]; omega
 ·let u:Fin 64:= ⟨z.val-r%64,by omega⟩
  have eq: loc z x-r%64=loc u x:= by dsimp [loc,u];omega
  rw [eq,mask_bit (by omega) u x,decT (by dsimp [u];omega: u.val<64-r%64),
   decT (by dsimp [loc];omega: r%64≤loc z x),decF h]
  simp [loc,reindex,h,u]
def ev (a:N) (z:Fin 64) (x: X t):=scalar (a.testBit (loc z x))
theorem vx (a b:N) (z:Fin 64) (x: X t): ev (a^^^b) z x=ev a z x+ev b z x:= by simp only [ev,bitXor,sxor]
theorem va (a b:N) (z:Fin 64) (x: X t): ev (a&&&b) z x=ev a z x*ev b z x:= by simp only [ev,bitAnd,sand]
theorem vr (a r:N) (z:Fin 64) (x: X t): ev (rol a r) z x=ev a (reindex r z) x:=congrArg scalar (rotBit a r z x)
def rampStep (k m a:N):=a|||((a^^^spread m k)<<<(64*2^k))
def rampRev (j:Fin 25):List State→N
 | []=> 0
 | d::ds=> rampStep ds.length (d[j.val]).toNat (rampRev j ds)
def ramp (m:List State) (j:Fin 25):=rampRev j m.reverse
def high (t:N):=Chart.run ⟨Chart.atChi.base,Chart.atChi.ds.drop 13⟩ t
def entry (t:N) (j:Fin 25) :=
 ramp (Chart.atChi.ds.take 13) j^^^copy64 ((high t)[j.val]).toNat
def initial (t:N): Table:=mkVec (entry t)
def Rel (t:N) (g: Table) (w: Wires):= ∀ l z (x: X t),ev g[l] z x=w l z (point x.val)
def cell (j:Fin 25) (z:Fin 64) (s:State):=(s[j.val]).getLsbD z.val
theorem cell0 (j z): cell j z Chart.zero=false:= by
 simp [cell,Chart.zero]
theorem cellX (j z) (a b:State) :
  cell j z (Chart.plus a b)=(cell j z a^^cell j z b):= by
 simp only [cell,Chart.plus,getFn,BitVec.getLsbD_xor]
 rfl
theorem cells (a b:List State) (j z) (n:N) :
  cell j z (Chart.sumd (a ++ b) n) =
   (cell j z (Chart.sumd a (n % 2^a.length)) ^^
    cell j z (Chart.sumd b (n>>>a.length))):= by
 induction a generalizing n with
 | nil=> simp [Chart.sumd,cell0]
 | cons d a ih =>
  have p: (n%2^(a.length+1)).testBit 0=n.testBit 0:= by
   simp [Nat.testBit_mod_two_pow]
  have q: (n%2^(a.length+1))>>>1=(n>>>1) % 2^a.length:= by
   simp only [Nat.shiftRight_eq_div_pow,Nat.pow_one,Nat.pow_succ',Nat.mod_mul_right_div_self]
  rw [List.cons_append,List.length_cons,Chart.sumd,Chart.sumd,p,q,
   Nat.add_comm a.length 1,shrAdd]
  split<;>simp only [cellX,ih,Bool.xor_assoc]
theorem double_lt {x y n:N} (a: x<2^n) (b: y<2^n) :
  x|||(y<<<n)<2^(n+n):= by
 apply Nat.or_lt_two_pow
 ·exact a.trans_le (monoPow (by decide) (by omega))
 ·rw [shlEq,Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right b (pos2 n)
theorem spread_lt {x:N} (a: x<2^64) (k:N): spread x k<2^(64*2^k):= by
 induction k with
 | zero=> simpa [spread] using a
 | succ k ih =>
  rw [spread,Nat.pow_succ,Nat.mul_two,Nat.left_distrib]
  exact double_lt ih ih
theorem ramp_lt (j:Fin 25) (ds:List State): rampRev j ds<2^(64*2^ds.length):= by
 induction ds with
 | nil=> exact pos2 _
 | cons d ds ih =>
  rw [rampRev,rampStep,List.length_cons,Nat.pow_succ,Nat.mul_two,Nat.left_distrib]
  exact double_lt ih (Nat.xor_lt_two_pow ih (spread_lt d[j.val].isLt _))
theorem lowLength: (Chart.atChi.ds.take 13).length=13:= by decide +kernel
theorem entry_lt (t:N) (j:Fin 25): entry t j<2^524288:= by
 have h:=ramp_lt j (Chart.atChi.ds.take 13).reverse
 rw [List.length_reverse,lowLength] at h
 exact Nat.xor_lt_two_pow h (spread_lt (high t)[j.val].isLt 13)
theorem cell1 (j z) (d:State) (n:N) :
  cell j z (Chart.sumd [d] n)=(n.testBit 0&&cell j z d):= by
 simp only [Chart.sumd]
 split<;>simp_all only [cellX,cell0,xorF,tAnd,
  fAnd,Bool.not_eq_true]
theorem ramp_read (ds:List State) (j:Fin 25) (z:Fin 64) (n:N) (hn: n<2^ds.length) :
  (rampRev j ds).testBit (64*n+z.val)=cell j z (Chart.sumd ds.reverse n):= by
 induction ds generalizing n with
 | nil=> simp [rampRev,Chart.sumd,cell0]
 | cons d ds ih =>
  have hz:=z.isLt
  rw [List.length_cons] at hn
  have h2: n<2^ds.length+2^ds.length:= by simpa only [Nat.pow_succ,Nat.mul_two] using hn
  rw [rampRev,rampStep,List.reverse_cons,cells,List.length_reverse,cell1,
   bitShr,Nat.add_zero,bitOr,bitShl]
  by_cases h: n<2^ds.length
  ·rw [modEq h,bitLt h,
    decF (by omega: ¬64*2^ds.length≤64*n+z.val),ih n h]
   simp
  ·have ge: 2^ds.length≤n:=Nat.le_of_not_lt h
   have s: n-2^ds.length<2^ds.length:= by omega
   have w: 64*2^ds.length≤64*n+z.val:= by omega
   have cut:=bitLt ((ramp_lt j ds).trans_le
    (monoPow (by decide: 0<2) w))
   rw [Nat.mod_eq_sub_mod ge,modEq s,
    Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ge hn,
    cut,fOr,decT w,tAnd,
    show 64*n+z.val-64*2^ds.length=64*(n-2^ds.length)+z.val by omega,
    bitXor,ih _ s,spread_eq,
    fieldBit _ _ (fun _=> d[j.val].isLt) _ _ _ s hz,tAnd]
   rfl
theorem init (t:N): Rel t (initial t) (rhoW (thetaW baseW)):= by
 intro j z x
 have u:=ramp_read (Chart.atChi.ds.take 13).reverse j z (pos x)
 rw [List.length_reverse,lowLength,List.reverse_reverse] at u
 have v:=cells (Chart.atChi.ds.take 13) (Chart.atChi.ds.drop 13) j z (number x.val)
 rw [List.take_append_drop,lowLength,Nat.shiftRight_eq_div_pow] at v
 change cell j z _=(cell j z (Chart.sumd (Chart.atChi.ds.take 13) (pos x)) ^^
  cell j z (Chart.sumd (Chart.atChi.ds.drop 13) (number x.val / 8192))) at v
 rw [x.property] at v
 change ev ((initial t)[j.val]) z x=_
 rw [initial,getFn,ev]
 refine Eq.trans ?_ (matches_rho (thetaValid (initValid (state x.val))) j z).symm
 apply congrArg scalar
 change (entry t j).testBit (loc z x)=cell j z (Chart.lin (state x.val))
 rw [entry,bitXor,copyRead _ (high t)[j.val].isLt z x,
   loc,ramp,u (posLt x),Direct.state,←Chart.frontWire,Chart.run,cellX,v]
 change (_^^cell j z (high t))=_
 rw [high,Chart.run,cellX]
 exact Bool.xor_left_comm _ _ _
end GridW
end
-- Rounds
section
open Bound24
namespace GridW
open Direct
variable {t:N}
def col (g: Table) (n:N):=g[idx n 0]^^^g[idx n 1]^^^g[idx n 2]^^^g[idx n 3]^^^g[idx n 4]
def linear (g: Table): Table:=mkVec fun i:Fin 25 =>
 let j:=idx (src i) (src i/5)
 rol (g[j]^^^(col g (j.val+4)^^^rol (col g (j.val+1)) 1)) (rhoOff (src i))
def rcWord (c: Lane):=copy64 c.toNat
def rest (rc: Lane) (s: Table): Table :=
 mkVec fun i:Fin 25=> let c:=s[near i 2]
  let v:=s[i]^^^(c^^^(s[near i 1]&&&c))
  if i.val=0 then v^^^rcWord rc else v
def step (rc: Lane) (g: Table):=rest rc (linear g)
def beginTable (t:N):=rest Chart.firstK (initial t)
theorem linearRel {g w} (h: Rel t g w): Rel t (linear g) (rhoW (thetaW w)):= by
 unfold Rel at h; intro i z x
 change ev ((linear g)[i.val]) z x=_
 simp only [linear,getFn,vr,vx,col,h,rhoW,thetaW,colW,Pi.add_apply,add_assoc]
theorem restRel (rc: Lane) {g w} (h: Rel t g w): Rel t (rest rc g) (iotaW rc (chiW w)):= by
 unfold Rel at h
 have C (z:Fin 64) (x: X t): ev (rcWord rc) z x=scalar (rc.getLsbD z.val):= by rw [rcWord,ev,copyRead _ rc.isLt z x];rfl
 intro i z x; change ev ((rest rc g)[i.val]) z x=_
 by_cases a: i.val=0
 all_goals try (have hi: i=0:=Fin.ext a; subst i)
 all_goals simp only [rest,getFn,iotaW,chiW,chiGate,Fin.val_zero,a,ite_true,ite_false,vx,va,C,h,add_mul,one_mul,Pi.add_apply,Pi.mul_apply,Pi.one_apply]<;>rfl
theorem stepRel (rc: Lane) {g w} (h: Rel t g w): Rel t (step rc g) (roundW rc w):=restRel rc (linearRel h)
namespace Wiring
section
variable {α:Type} (xx aa: α→α→α) (rr: α→N→α)
local infixl:33 " +++ " => xx
local infixl:35 " *** " => aa
def col (g: Vector α 25) (n:N):=g[idx n 0]+++g[idx n 1]+++g[idx n 2]+++g[idx n 3]+++g[idx n 4]
def linear (g: Vector α 25): Vector α 25:=mkVec fun i:Fin 25 =>
 let j:=idx (src i) (src i/5)
 rr (g[j]+++(col xx g (j.val+4)+++rr (col xx g (j.val+1)) 1)) (rhoOff (src i))
def step (rc: α) (g: Vector α 25):=let s:=linear xx rr g
 mkVec fun i:Fin 25=> let c:=s[near i 2]
  let v:=s[i]+++(c+++(s[near i 1]***c))
  if i.val=0 then v+++rc else v
def slim (rc: α) (g: Vector α 25): Vector α 25 :=
 let g0:=g[0]
 let g1:=g[1]
 let g2:=g[2]
 let g3:=g[3]
 let g4:=g[4]
 let g5:=g[5]
 let g6:=g[6]
 let g7:=g[7]
 let g8:=g[8]
 let g9:=g[9]
 let g10:=g[10]
 let g11:=g[11]
 let g12:=g[12]
 let g13:=g[13]
 let g14:=g[14]
 let g15:=g[15]
 let g16:=g[16]
 let g17:=g[17]
 let g18:=g[18]
 let g19:=g[19]
 let g20:=g[20]
 let g21:=g[21]
 let g22:=g[22]
 let g23:=g[23]
 let g24:=g[24]
 let c0:=g0+++g5+++g10+++g15+++g20
 let c1:=g1+++g6+++g11+++g16+++g21
 let c2:=g2+++g7+++g12+++g17+++g22
 let c3:=g3+++g8+++g13+++g18+++g23
 let c4:=g4+++g9+++g14+++g19+++g24
 let d0:=c4+++rr c1 1
 let d1:=c0+++rr c2 1
 let d2:=c1+++rr c3 1
 let d3:=c2+++rr c4 1
 let d4:=c3+++rr c0 1
 let s0:=rr (g0+++d0) 0
 let s1:=rr (g6+++d1) 44
 let s2:=rr (g12+++d2) 43
 let s3:=rr (g18+++d3) 21
 let s4:=rr (g24+++d4) 14
 let s5:=rr (g3+++d3) 28
 let s6:=rr (g9+++d4) 20
 let s7:=rr (g10+++d0) 3
 let s8:=rr (g16+++d1) 45
 let s9:=rr (g22+++d2) 61
 let s10:=rr (g1+++d1) 1
 let s11:=rr (g7+++d2) 6
 let s12:=rr (g13+++d3) 25
 let s13:=rr (g19+++d4) 8
 let s14:=rr (g20+++d0) 18
 let s15:=rr (g4+++d4) 27
 let s16:=rr (g5+++d0) 36
 let s17:=rr (g11+++d1) 10
 let s18:=rr (g17+++d2) 15
 let s19:=rr (g23+++d3) 56
 let s20:=rr (g2+++d2) 62
 let s21:=rr (g8+++d3) 55
 let s22:=rr (g14+++d4) 39
 let s23:=rr (g15+++d0) 41
 let s24:=rr (g21+++d1) 2
 let v0:=s0+++(s2+++(s1***s2))+++rc
 let v1:=s1+++(s3+++(s2***s3))
 let v2:=s2+++(s4+++(s3***s4))
 let v3:=s3+++(s0+++(s4***s0))
 let v4:=s4+++(s1+++(s0***s1))
 let v5:=s5+++(s7+++(s6***s7))
 let v6:=s6+++(s8+++(s7***s8))
 let v7:=s7+++(s9+++(s8***s9))
 let v8:=s8+++(s5+++(s9***s5))
 let v9:=s9+++(s6+++(s5***s6))
 let v10:=s10+++(s12+++(s11***s12))
 let v11:=s11+++(s13+++(s12***s13))
 let v12:=s12+++(s14+++(s13***s14))
 let v13:=s13+++(s10+++(s14***s10))
 let v14:=s14+++(s11+++(s10***s11))
 let v15:=s15+++(s17+++(s16***s17))
 let v16:=s16+++(s18+++(s17***s18))
 let v17:=s17+++(s19+++(s18***s19))
 let v18:=s18+++(s15+++(s19***s15))
 let v19:=s19+++(s16+++(s15***s16))
 let v20:=s20+++(s22+++(s21***s22))
 let v21:=s21+++(s23+++(s22***s23))
 let v22:=s22+++(s24+++(s23***s24))
 let v23:=s23+++(s20+++(s24***s20))
 let v24:=s24+++(s21+++(s20***s21))
 #v[v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22,v23,v24]
theorem getFin (f:Fin 25→α) (j:Fin 25): (mkVec f)[j]=f j:=getFn j.isLt
def pick (g: Vector α 25) (i:Fin 25) :=
 let j:=idx (src i) (src i/5)
 rr (g[j]+++(col xx g (j.val+4)+++rr (col xx g (j.val+1)) 1)) (rhoOff (src i))
def lane (rc: α) (g: Vector α 25) (i:Fin 25) :=
 let s:=pick xx rr g
 let c:=s (near i 2)
 let v:=s i+++(c+++(s (near i 1)***c))
 if i.val=0 then v+++rc else v
theorem projection (rc: α) (g: Vector α 25) (i:Fin 25) :
  (step xx aa rr rc g)[i.val]=lane xx aa rr rc g i:= by
 simp only [step,linear,getFn,getFin,lane,pick]
theorem agrees (rc: α) (g: Vector α 25): slim xx aa rr rc g=step xx aa rr rc g:= by
 have eq (j:Fin 25): (slim xx aa rr rc g)[j.val]=(step xx aa rr rc g)[j.val]:= by
  rw [projection]
  fin_cases j<;>rfl
 exact vecExtn fun i hi=> eq ⟨i,hi⟩
end
end Wiring
def slim (rc: Lane) (g: Table):=Wiring.slim (· ^^^ ·) (· &&& ·) rol (rcWord rc) g
theorem slim_eq (rc: Lane) (g: Table): slim rc g=step rc g:=Wiring.agrees _ _ _ _ _
end GridW
end
-- Shape
section
open Bound24
namespace GridW
open FullCube
def fast (t:N):=Chart.tailRC.foldl (fun g rc=> slim rc g) (beginTable t)
def final (t:N):=Chart.tailRC.foldl (fun g rc=> step rc g) (beginTable t)
theorem fast_eq (t:N): fast t=final t:= by simp only [fast,slim_eq,final]
def project (w z:N):N :=
 packN (fun i=> if w.testBit (64*i+z) then 1 else 0) 1 8192
theorem project_read (w z j:N) (h: j<8192) :
  (project w z).testBit j=w.testBit (64*j+z):= by
 have b (i:N): (if w.testBit (64*i+z) then 1 else 0)<2^1:= by split<;>decide
 have e:=fieldBit _ _ b _ _ 0 h (by decide)
 simp only [Nat.one_mul,Nat.add_zero] at e
 rw [project,e]
 cases a: w.testBit (64*j+z)<;>simp [a]
def loStep (w i:N):=w^^^((w<<<(1<<<i))&&&Plane.make i 13)
def loMob (w:N):=(rangeL 13).foldl loStep w
def lowMasks:List N:=[2047,3839,4095,6143,7167,7679,7935,8063,8127,8159,8175,8183,8187,8189,8190,8191]
def lowRouteChunks:List (List N × N):=eval% (rangeL 13).map fun q=> Id.run do
 let mut mask:=0
 for (m,j) in lowMasks.zipIdx do
  let d:=m-j
  if d.testBit q then mask:=mask|||(1<<<(j+((d>>>(q+1))<<<(q+1))))
 return ([mask],1<<<q)
def lowRoutes:List (N × N) :=
 lowRouteChunks.map (fun p=> (p.1.headD 0,p.2))
def moveBit (w:N) (r:N × N):=w^^^((w^^^(w>>>r.2))&&&r.1)
def retain (w:N):=lowRoutes.foldl moveBit w&&&((1<<<16)-1)
def outWord (g: Table) (i:N) :=
 project (g.toArray[i/64]?.getD 0) (i%64)
end GridW
namespace Moments
open Finset
open FullCube FullCube.Boolean
open Bound24
abbrev C26:=Cube 26
abbrev Values:=Value 26
def loAxis (i:Fin 13):Fin 26:=Fin.castLE (by decide) i
def hiAxis (i:Fin 13):Fin 26:=Fin.natAdd 13 i
def lowAxes:List (Fin 26):=(fins 13).map loAxis
def highAxes:List (Fin 26):=(fins 13).map hiAxis
def loPart (x: C26):=number x % 8192
def hiPart (x: C26):=number x / 8192
private theorem scalarBit (i:Fin 13) (x: C26) :
  (loPart x).testBit i.val=true ↔ loAxis i∈x:= by
 have h:=i.isLt
 rw [loPart,show 8192=2^13 by decide,Nat.testBit_mod_two_pow,
  decT h,tAnd]
 exact indexBit x (loAxis i)
private theorem highBit (i:Fin 13) (x: C26) :
  (hiPart x).testBit i.val=true ↔ hiAxis i∈x:= by
 simpa only [hiPart,show 8192=2^13 by decide,Nat.testBit_div_two_pow,
  hiAxis,Fin.val_natAdd,Nat.add_comm] using indexBit x (hiAxis i)
private theorem bitBound {n i:N} (h: n.testBit i=true): 2^i≤n:= by
 by_contra! hlt
 rw [bitLt hlt] at h
 contradiction
private theorem eraseLo (i:Fin 13) (x: C26) (hi: loAxis i∈x) :
  loPart (x.erase (loAxis i))=loPart x - 2^i.val ∧
   hiPart (x.erase (loAxis i))=hiPart x:= by
 have sum: number (x.erase (loAxis i))+2^i.val=number x:=sum_erase_add _ _ hi
 have lowGe:=bitBound ((scalarBit i x).mpr hi)
 have undo:=Nat.sub_add_cancel lowGe
 have lowLt: loPart x<8192:=modLt _ (by decide)
 have loweredLt: loPart x - 2^i.val<8192:=(Nat.sub_le ..).trans_lt lowLt
 have eraseLt: loPart (x.erase (loAxis i))<8192:=modLt _ (by decide)
 have e1:=divMod (number x) 8192
 have e2:=divMod (number (x.erase (loAxis i))) 8192
 simp only [loPart,hiPart] at *
 omega
private theorem eraseHi (i:Fin 13) (x: C26) (hi: hiAxis i∈x) :
  loPart (x.erase (hiAxis i))=loPart x ∧
   hiPart (x.erase (hiAxis i))=hiPart x - 2^i.val:= by
 have sum: number (x.erase (hiAxis i))+8192*2^i.val=number x:= by
  change number (x.erase (hiAxis i))+2^13*2^i.val=number x
  rw [← Nat.pow_add]
  exact sum_erase_add _ _ hi
 have e1:=divMod (number x) 8192
 have e2:=divMod (number (x.erase (hiAxis i))) 8192
 have lowLt: loPart x<8192:=modLt _ (by decide)
 have eraseLt: loPart (x.erase (hiAxis i))<8192:=modLt _ (by decide)
 simp only [loPart,hiPart] at *
 omega
def tileAt (tables:N→N) (x: C26):F :=
 scalar ((tables (hiPart x)).testBit (loPart x))
theorem loReadStep (i:Fin 13) (tables:N→N) :
  tileAt (fun t=> GridW.loStep (tables t) i.val) =
   changeAt (loAxis i) (tileAt tables):= by
 funext x
 have bound: loPart x<8192:=modLt _ (by decide)
 have loc:=Plane.bit i.isLt bound
 simp only [tileAt,GridW.loStep,changeAt,pow2,bitXor,
  bitAnd,loc]
 by_cases hi: loAxis i∈x
 ·have bit:=(scalarBit i x).mpr hi
  have ge:=bitBound bit
  have erase:=eraseLo i x hi
  rw [if_pos hi,bit,andT,bitShl,decT ge,
   tAnd,erase.1,erase.2,sxor]
 ·have bit: (loPart x).testBit i.val=false:= by
   simpa using mt (scalarBit i x).mp hi
  simp [if_neg hi,bit]
def hiStep (i:Fin 13) (tables:N→N) (t:N):N :=
 if t.testBit i.val then tables t^^^tables (t-2^i.val) else tables t
def readHigh (loc:N→N) (tables:N→N) (x: C26):F :=
 scalar ((tables (hiPart x)).testBit (loc (loPart x)))
theorem hiReadStep (i:Fin 13) (loc:N→N) (tables:N→N) :
  readHigh loc (hiStep i tables) =
   changeAt (hiAxis i) (readHigh loc tables):= by
 funext x
 simp only [readHigh,hiStep,changeAt]
 by_cases hi: hiAxis i∈x
 ·have bit:=(highBit i x).mpr hi
  have erase:=eraseHi i x hi
  simp only [hi,bit,if_true,bitXor,sxor,erase.1,erase.2]
 ·have bit: (hiPart x).testBit i.val=false:= by
   simpa using mt (highBit i x).mp hi
  simp [hi,bit]
def highMap (is:List (Fin 13)) (tables:N→N):N→N :=
 is.foldr hiStep tables
theorem hiMapRead (is:List (Fin 13)) (loc:N→N) (tables:N→N) :
  readHigh loc (highMap is tables) =
   scanF (is.map hiAxis) (readHigh loc tables):= by
 induction is with
 | nil=> rfl
 | cons i is ih =>
   change readHigh loc (hiStep i (highMap is tables)) =
    changeAt (hiAxis i) (scanF (is.map hiAxis) (readHigh loc tables))
   rw [hiReadStep,ih]
theorem lowFoldReads (is:List (Fin 13)) (tables:N→N) :
  tileAt (fun t=> is.foldr (fun i w=> GridW.loStep w i.val) (tables t)) =
   scanF (is.map loAxis) (tileAt tables):= by
 induction is with
 | nil=> rfl
 | cons i is ih =>
   change tileAt (fun t=> GridW.loStep
    (is.foldr (fun j w=> GridW.loStep w j.val) (tables t)) i.val) =
    changeAt (loAxis i) (scanF (is.map loAxis) (tileAt tables))
   rw [loReadStep,ih]
theorem lowMobius_reads (tables:N→N) :
  tileAt (fun t=> GridW.loMob (tables t)) =
   scanF lowAxes.reverse (tileAt tables):= by
 unfold GridW.loMob lowAxes
 rw [← List.map_reverse]
 rw [← lowFoldReads]
 congr
private theorem hiRead (i:Fin 13) (x: C26) (hi: hiAxis i∈x) :
  loPart (x.erase (hiAxis i))=loPart x ∧
   hiPart (x.erase (hiAxis i))≤hiPart x :=
 ⟨(eraseHi i x hi).1,(eraseHi i x hi).2 ▸ Nat.sub_le ..⟩
theorem highLocal (is:List (Fin 13)) (f g: Values) (x: C26)
  (same: ∀ y,loPart y=loPart x→hiPart y≤hiPart x→f y=g y) :
  scanF (is.map hiAxis) f x=scanF (is.map hiAxis) g x:= by
 induction is generalizing x with
 | nil=> exact same x rfl le_rfl
 | cons i is ih =>
   change changeAt (hiAxis i) (scanF (is.map hiAxis) f) x =
    changeAt (hiAxis i) (scanF (is.map hiAxis) g) x
   by_cases hi: hiAxis i∈x
   ·have preserve:=hiRead i x hi
    rw [changeAt,changeAt,ite_eq_left hi,ite_eq_left hi,
     ih x same,ih (x.erase (hiAxis i))
      (fun y lo high=> same y (lo.trans preserve.1) (high.trans preserve.2))]
   ·unfold changeAt
    rw [ite_eq_right hi,ite_eq_right hi,ih x same]
def allAxes:=highAxes ++ lowAxes.reverse
def mixCoeff (x: C26): Values →ₗ[F] F :=
 (LinearMap.proj x).comp (scanF allAxes)
theorem mixKills (x: C26) {d:N} (large: d<x.card)
  {f: Values} (hf: f∈low 26 d): mixCoeff x f=0:= by
 have h: low 26 d≤LinearMap.ker (mixCoeff x):= by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  change scanF allAxes (mon a.val) x=0
  rw [onMon _ _ (by decide +kernel: allAxes.Nodup)]
  have all: allAxes.toFinset=univ:= by decide
  have ne: a.val≠x:= fun eq=> (not_lt_of_ge (eq ▸ a.property)) large
  simp [all,agrees,← Finset.Subset.antisymm_iff,ne]
 exact h hf
theorem changeApp (xs ys:List (Fin 26)) (f: Values) :
  scanF (xs ++ ys) f=scanF xs (scanF ys f):= by
 induction xs with
 | nil=> rfl
 | cons i xs ih =>
   change changeAt i (scanF (xs ++ ys) f)=changeAt i (scanF xs (scanF ys f))
   rw [ih]
set_option maxRecDepth 131072 in
theorem outputRaw_exact (i:Fin 1600) (x: C26) :
  tileAt (fun t=> GridW.outWord (GridW.fast t) i.val) x =
   bitsZ (Bound24.rounds Chart.restRC (Direct.state x)) i:= by
 let t:=hiPart x
 let u: GridW.X t:= ⟨x,rfl⟩
 have link: runW Chart.restRC baseW=runW Chart.tailRC (roundW Chart.firstK baseW):= by
  rw [Chart.startRC,runW,foldCons];rfl
 have relation: GridW.Rel t (GridW.final t) (runW Chart.tailRC (roundW Chart.firstK baseW)) :=
  fold_relation (GridW.Rel t) (fun g c=> GridW.step c g) (fun w c=> roundW c w) (fun g w c hw=> GridW.stepRel c hw)
   Chart.tailRC (GridW.beginTable t) (roundW Chart.firstK baseW) (GridW.restRel _ (GridW.init _))
 rw [←link] at relation
 have e:=relation (laneOf i) (bitOf i) u
 have exactWord: tileAt (fun t=> GridW.outWord (GridW.fast t) i.val) x =
   GridW.ev (GridW.final t)[(laneOf i).val] (bitOf i) u:= by
  rw [← GridW.fast_eq]
  have pos: loPart x<8192:=modLt _ (by decide)
  have lane: i.val/64<(GridW.fast t).toArray.size:= by
   rw [Vector.size_toArray]
   have:=i.isLt
   omega
  unfold tileAt GridW.outWord
  rw [GridW.project_read _ _ _ pos]
  change scalar ((((GridW.fast t).toArray[i.val/64]?).getD 0).testBit
   (64*loPart x+i.val%64)) =
   scalar ((GridW.fast t)[(laneOf i).val].testBit (GridW.loc (bitOf i) u))
  rw [getElem?_pos (GridW.fast t).toArray (i.val/64) lane,Option.getD_some]
  rfl
 exact exactWord.trans (e.trans
  (matches_run Chart.restRC baseW (Direct.state x) (Direct.point x)
   (initValid _) (laneOf i) (bitOf i)))
def routeId (rs:List (N × N)) (j:N):N :=
 rs.foldr (fun r k=> Nat.add (Nat.mul r.2 (Nat.land 1 (Nat.shiftRight r.1 k))) k) j
theorem routeBit (rs:List (N × N)) (w j:N) :
  (rs.foldl GridW.moveBit w).testBit j=w.testBit (routeId rs j):= by
 induction rs generalizing w j with
 | nil=> rfl
 | cons r rs ih =>
   rw [foldCons,ih]
   let p:=routeId rs j
   change (GridW.moveBit w r).testBit p =
    w.testBit (r.2*(1 &&& (r.1 >>> p))+p)
   have he : r.2*(1 &&& (r.1 >>> p))+p=(if r.1.testBit p then r.2+p else p) := by
    unfold Nat.testBit
    rw [Nat.one_and_eq_mod_two]
    rcases Nat.mod_two_eq_zero_or_one (r.1 >>> p) with e|e <;> simp [e]
   rw [he]
   simp only [GridW.moveBit,bitXor,bitAnd,bitShr]
   cases h: r.1.testBit p<;>simp [h]
theorem retainedBit (w j:N) (fit: j<16) :
  (GridW.retain w).testBit j=w.testBit (routeId GridW.lowRoutes j):= by
 rw [GridW.retain]
 change ((GridW.lowRoutes.foldl GridW.moveBit w)&&&(2^16-1)).testBit j=_
 rw [bitAnd,bitMask,decT fit,andT,routeBit]
theorem readsMixed (words cache loc:N→N) (x: C26)
  (fit: loc (loPart x)<16)
  (exactLoc: routeId GridW.lowRoutes (loc (loPart x))=loPart x)
  (cacheExact: ∀ t≤hiPart x,cache t=GridW.retain
   (GridW.loMob (words t))) :
  readHigh loc (highMap (fins 13) cache) x =
   mixCoeff x (tileAt words):= by
 rw [hiMapRead]
 change scanF highAxes (readHigh loc cache) x=scanF allAxes (tileAt words) x
 rw [allAxes,changeApp,← lowMobius_reads]
 apply highLocal
 intro y low high
 change scalar ((cache (hiPart y)).testBit (loc (loPart y))) =
  scalar ((GridW.loMob (words (hiPart y))).testBit (loPart y))
 rw [cacheExact _ high,low,retainedBit _ _ fit,exactLoc]
end Moments
namespace PackedHigh
open FullCube Moments
def pack (source:N→N):N:=Split.packF source 16 [13]
theorem packBit (source:N→N) (bound: ∀ t,source t<2^16)
  (t:Fin 8192) (b:Fin 16) :
  (pack source).testBit (16*t.val+b.val)=(source t.val).testBit b.val:= by
 have eq: pack source=packN source 16 8192:=Split.pack_ok _ _ _ _ rfl
 rw [eq,fieldBit _ _ bound _ _ _ t.isLt b.isLt]
def packedProjection (is:List (Fin 13)) (source:N→N):N :=
 pack fun t=> highMap is source t&&&(2^16-1)
theorem mapRead (is:List (Fin 13)) (source:N→N)
  (_bound: ∀ t,source t<2^16) (t:Fin 8192) (b:Fin 16) :
  (packedProjection is source).testBit (16*t.val+b.val) =
   (highMap is source t.val).testBit b.val:= by
 have h (i:N): (highMap is source i&&&(2^16-1))<2^16 :=
  Nat.and_le_right.trans_lt (subLt (pos2 _) (by decide: 0<1))
 rw [packedProjection,packBit _ h t b,bitAnd,bitMask,
  decT b.isLt,andT]
end PackedHigh
end
-- Slabs
section
namespace Slabs
open GridW FullCube Moments
def gather (w d:N) (f:N→N):=Split.subtree f w 0 d
theorem read (w d:N) (f:N→N) (bound: ∀ i,f i<2^w)
  {t j:N} (ht: t<2^d) (hj: j<w) :
  (gather w d f).testBit (w*t+j)=(f t).testBit j:= by
 simp only [gather,Split.subtree_ok,Split.rangeF,Nat.zero_add]
 exact fieldBit _ _ bound _ _ _ ht hj
def lanes (w d i:N) :=
 gather w d fun t=> if t.testBit i then (1<<<w)-1 else 0
theorem readLanes (w d i:N) {t j:N} (ht: t<2^d) (hj: j<w) :
  (lanes w d i).testBit (w*t+j)=t.testBit i:= by
 have bw (u:N): (if u.testBit i then (1<<<w)-1 else 0)<2^w:= by
  rw [pow2]; split
  ·exact subLt (pos2 _) (by decide)
  ·exact pos2 _
 rw [lanes,read _ _ _ bw ht hj]
 split<;>simp_all [pow2]
def step (w d i value:N) :=
 value^^^((value<<<(w*2^i))&&&lanes w d i)
theorem readStep (w d i value:N) {t j:N} (ht: t<2^d) (hj: j<w) :
  (step w d i value).testBit (w*t+j) =
    if t.testBit i then value.testBit (w*t+j)^^value.testBit (w*(t-2^i)+j)
    else value.testBit (w*t+j):= by
 rw [step,bitXor,bitAnd,readLanes w d i ht hj]
 cases yes: t.testBit i with
 | false=> simp
 | true =>
  have le: 2^i≤t:= by
   by_contra! small
   rw [bitLt small] at yes
   contradiction
  have lew:=Nat.mul_le_mul_left w le
  have e: w*t+j-w*2^i=w*(t-2^i)+j:= by rw [Nat.mul_sub_left_distrib];omega
  rw [bitShl,decT (by omega),e]
  simp
def select (routes:List (N × N)) (n w:N) :=
 routes.foldl moveBit w&&&((1<<<n)-1)
theorem selRead (rs:List (N × N)) (n x j:N) (hj: j<n) :
  (select rs n x).testBit j=x.testBit (routeId rs j):= by
 rw [select,bitAnd,pow2,bitMask,
  decT hj,andT,routeBit]
def blow (x:N) (w:N):N→N
| 0=> x
| k+1=> let y:=blow x w k
     y|||(y<<<(w<<<k))
def maskQ (w d i:N) :=
 let n:=w<<<i
 blow (((1<<<n)-1)<<<n) (2*n) (d-1-i)
def stepQ (w d i x:N) :=
 x^^^((x<<<(w<<<i))&&&maskQ w d i)
theorem same {w d i:N} (mask: lanes w d i=maskQ w d i) :
  stepQ w d i=step w d i:= by
 funext x
 simp only [stepQ,step,mask,shlEq]
end Slabs
end
-- Crunch
section
namespace Blocks
open FullCube GridW Moments
def transform (w:N):=(fins 13).foldl
 (fun v i=> Slabs.stepQ 64 13 i.val v) w
theorem maskEq (i:Fin 13): Slabs.lanes 64 13 i.val=Slabs.maskQ 64 13 i.val:= by
 fin_cases i<;>decide +kernel
theorem projected (w:N) (z:Fin 64) (n:N) (hn: n<8192) :
  (transform w).testBit (64*n+z.val) =
  (loMob (project w z.val)).testBit n:= by
 have g (l:List (Fin 13)) (w u:N)
   (e: ∀ x<8192,w.testBit (64*x+z.val)=u.testBit x)
   (m:N) (b: m<8192) :
   (l.foldl (fun v i=> Slabs.stepQ 64 13 i.val v) w).testBit (64*m+z.val) =
   (l.foldl (fun v i=> loStep v i.val) u).testBit m:= by
  induction l generalizing w u with
  | nil=> exact e _ b
  | cons i l ih =>
   rw [foldCons,foldCons]
   apply ih
   intro x hx
   rw [Slabs.same (maskEq i),Slabs.readStep _ _ _ _ hx z.isLt,loStep,bitXor,
    bitAnd,Plane.bit i.isLt hx,bitShl,pow2,e x hx]
   by_cases h: x.testBit i.val=true
   ·have le: 2^i.val≤x:= by
     by_contra! ht; rw [bitLt ht] at h; contradiction
    simp [h,le,e _ ((Nat.sub_le ..).trans_lt hx)]
   ·simp [h,Bool.eq_false_iff.mpr h]
 exact g (fins 13) w _ (fun _ b=> (project_read _ _ _ b).symm) _ hn
theorem routeSafe (j:Fin 16): routeId lowRoutes j.val≤8176+j.val:= by
 exact (by decide +kernel: ∀ a:Fin 16,routeId lowRoutes a.val≤8176+a.val) j
end Blocks
namespace Ripple
open Blocks GridW Moments
def maskIn (w:N) :=
 let w:=bxorN w (shl (bandN w (Slabs.blow (Nat.sub (shl 1 64) 1) 128 12)) 64)
 let w:=bxorN w (shl (bandN w (Slabs.blow (Nat.sub (shl 1 128) 1) 256 11)) 128)
 let w:=bxorN w (shl (bandN w (Slabs.blow (Nat.sub (shl 1 256) 1) 512 10)) 256)
 let w:=bxorN w (shl (bandN w (Slabs.blow (Nat.sub (shl 1 512) 1) 1024 9)) 512)
 let w:=bxorN w (shl (bandN w (Slabs.blow (Nat.sub (shl 1 1024) 1) 2048 8)) 1024)
 let w:=bxorN w (shl (bandN w (Slabs.blow (Nat.sub (shl 1 2048) 1) 4096 7)) 2048)
 let w:=bxorN w (shl (bandN w (Slabs.blow (Nat.sub (shl 1 4096) 1) 8192 6)) 4096)
 let w:=bxorN w (shl (bandN w (Slabs.blow (Nat.sub (shl 1 8192) 1) 16384 5)) 8192)
 let w:=bxorN w (shl (bandN w (Slabs.blow (Nat.sub (shl 1 16384) 1) 32768 4)) 16384)
 let w:=bxorN w (shl (bandN w (Slabs.blow (Nat.sub (shl 1 32768) 1) 65536 3)) 32768)
 let w:=bxorN w (shl (bandN w (Slabs.blow (Nat.sub (shl 1 65536) 1) 131072 2)) 65536)
 let w:=bxorN w (shl (bandN w (Slabs.blow (Nat.sub (shl 1 131072) 1) 262144 1)) 131072)
 let w:=bxorN w (shl (bandN w (Slabs.blow (Nat.sub (shl 1 262144) 1) 524288 0)) 262144)
 w
def leftMask (i:N) :=
 let n:=64<<<i
 Slabs.blow ((1<<<n)-1) (2*n) (12-i)
theorem bits: ∀ i:Fin 13,
  leftMask i.val<<<(64<<<i.val)=Slabs.maskQ 64 13 i.val:= by decide +kernel
theorem mask_eq (w:N): maskIn w=transform w:= by
 have e (x:N) (i:Fin 13) :
   Slabs.stepQ 64 13 i.val x =
   bxorN x (shl (bandN x (leftMask i.val)) (64<<<i.val)):= by
  change x^^^((x<<<(64<<<i.val))&&&Slabs.maskQ 64 13 i.val) =
      x^^^((x&&&leftMask i.val)<<<(64<<<i.val))
  rw [Nat.shiftLeft_and_distrib,bits]
 have ef: (fun (x:N) (i:Fin 13)=> Slabs.stepQ 64 13 i.val x) =
   (fun x i=> bxorN x (shl (bandN x (leftMask i.val)) (64<<<i.val))) :=
  funext fun x=> funext (e x)
 rw [transform,ef]
 rfl
open Blocks GridW Moments FullCube
def rowAt (j:N):=lowMasks[j]?.getD 0
theorem routes: ∀ j:Fin 16,rowAt j=routeId lowRoutes j:= by decide +kernel
def clipField (w a n:N) :=
 shr (bandN w (shl (Nat.sub (shl 1 (64*n)) 1) (64*a))) (64*a)
theorem clipBit (w a n z:N) :
  (clipField w a n).testBit z=(w.testBit (64*a+z)&&decide (z<64*n)):= by
 change (((w&&&(((1<<<(64*n))-1)<<<(64*a)))>>>(64*a))).testBit z=_
 rw [bitShr,bitAnd,bitShl,pow2,
  bitMask,decT (Nat.le_add_right ..),tAnd,Nat.add_sub_cancel_left]
def grab (w j:N):=clipField (maskIn w) (rowAt j) 1
def packet (w:N):=packN (grab w) 64 16
theorem readPacket (w j z:N) (hj: j<16) (hz: z<64) :
  (packet w).testBit (64*j+z)=(loMob (project w z)).testBit (routeId lowRoutes j):= by
 have bound (k): grab w k<2^64:= by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [grab,clipBit,decF (by omega: ¬ i<64*1),andF]
 have a: routeId lowRoutes j<8192:= by have:=routeSafe ⟨j,hj⟩; dsimp at this; omega
 rw [packet,fieldBit _ _ bound _ _ _ hj hz,grab,clipBit,
  decT (by omega: z<64*1),andT,mask_eq,routes ⟨j,hj⟩]
 exact projected w ⟨z,hz⟩ _ a
end Ripple
end
-- Packed
section
namespace Blocks
open FullCube GridW Moments
def twist (w:N) (r:N × N) :=
 let x:=(w^^^(w>>>r.2))&&&r.1
 (w^^^x)^^^(x<<<r.2)
def navigate (r:N × N) (j:N) :=
 if r.1.testBit j then r.2+j else
  if r.2≤j ∧ r.1.testBit (j-r.2) then j-r.2 else j
def safe (r:N × N):=(r.1&&&(r.1<<<r.2))=0
theorem twistBit (r:N × N) (h: safe r) (w j:N) :
  (twist w r).testBit j=w.testBit (navigate r j):= by
 have a:=congrArg (fun n:N=> n.testBit j) h
 simp only [bitAnd,bitShl,zeroBit] at a
 simp only [twist,navigate,bitXor,bitAnd,bitShr,
  bitShl]
 by_cases le: r.2≤j
 ·rw [Nat.add_sub_of_le le]
  cases x: r.1.testBit j<;>cases y: r.1.testBit (j-r.2) <;>
   simp [le,x,y] at a ⊢
  cases w.testBit j<;>cases w.testBit (j-r.2)<;>rfl
 ·cases x: r.1.testBit j<;>simp [le,x]
theorem wired (l:List (N × N)) (h: ∀ r∈l,safe r) (w j:N) :
  (l.foldl twist w).testBit j=w.testBit (l.foldr navigate j):= by
 induction l generalizing w with
 | nil=> rfl
 | cons r l ih =>
  simp only [foldCons,List.foldr_cons,ih (by simpa using (List.forall_mem_cons.mp h).2),
   twistBit r ((List.forall_mem_cons.mp h).1)]
def keep (w:N):=Ripple.packet w&&&((1<<<1024)-1)
theorem keepBound (w:N): keep w<2^1024:= by
 unfold keep
 rw [pow2];exact Nat.and_le_right.trans_lt (subLt (pos2 _) (by decide))
theorem keepRead (w:N) (z:Fin 64) (b:Fin 16) :
  (keep w).testBit (64*b.val+z.val)=
  (retain (loMob (project w z.val))).testBit b.val:= by
 rw [keep,bitAnd,pow2,bitMask,
   decT (by omega: 64*b.val+z.val<1024),andT,
   Ripple.readPacket _ _ _ b.isLt z.isLt,retainedBit _ _ b.isLt]
def chunk (g: Table) (n:N) :=
 packN (fun j=> keep (g.toArray[13*n+j]?.getD 0)) 1024 13
def compress (tile:N):List N :=
 let g:=fast tile
 List.ofFn fun n:Fin 2=> chunk g n.val
def offset (i b:N):=1024*(i/64%13)+(64*b+i%64)
def viewBit (v:List N) (i:Fin 1600) (b:N):N :=
 if (v[i.val/832]?.getD 0).testBit (offset i.val b) then 1 else 0
def piece (cache:List N) (i:Fin 1600):N :=
 (packN (viewBit cache i) 1 16)&&&(2^16-1)
theorem piece_bound (cache:List N) (i:Fin 1600): piece cache i<2^16 :=
 Nat.and_le_right.trans_lt (subLt (pos2 _) (by decide: 0<1))
theorem piece_bit (v:List N) (i:Fin 1600) {b:N} (hb: b<16) :
  (piece v i).testBit b=(v[i.val/832]?.getD 0).testBit (offset i.val b):= by
 have bound (j:N): viewBit v i j<2^1:= by unfold viewBit;split<;>decide
 rw [piece,bitAnd,bitMask,decT hb,andT]
 have e:=fieldBit (viewBit v i) 1 bound 16 b 0 hb (by decide)
 simp only [Nat.one_mul,Nat.add_zero] at e
 rw [e,viewBit]
 cases h: (v[i.val/832]?.getD 0).testBit (offset i.val b)<;>rfl
theorem read_piece (t:N) (i:Fin 1600) :
  piece (compress t) i=retain (loMob (outWord (fast t) i.val)):= by
 apply eqBits
 intro j
 have h: i.val/832<2:= by omega
 by_cases hj: j<16
 ·rw [piece_bit _ _ hj,compress,List.getElem?_ofFn,dif_pos h,Option.getD_some]
  let l:=i.val/64%13
  have lt: l<13:= by dsimp [l];omega
  change (chunk (fast t) (i.val/832)).testBit (1024*l+(64*j+i.val%64))=_
  rw [chunk,fieldBit _ _ (fun _=> keepBound _) _ _ _ lt (by omega),
    show 13*(i.val/832)+l=i.val/64 by dsimp [l];omega]
  exact keepRead _ ⟨_,by omega⟩ ⟨_,hj⟩
 ·rw [piece,retain,bitAnd,bitMask,
   decF hj,andF,bitAnd,pow2,
   bitMask,decF hj,andF]
def moments (archive:N→List N) (i:Fin 1600) :=
 PackedHigh.packedProjection (fins 13) (fun t=> piece (archive t) i)
theorem read_moment (archive:N→List N)
  (cached: ∀ t<8192,archive t=compress t)
  (i:Fin 1600) (s: C26) (b: ℕ)
  (bound: hiPart s<8192) (fit: b<16)
  (pos: routeId lowRoutes b=loPart s) :
  Bound24.scalar ((moments archive i).testBit (16*hiPart s+b)) =
  mixCoeff s (fun x=> Bound24.bitsZ (Bound24.rounds Chart.restRC (Direct.state x)) i):= by
 let words:= fun t=> outWord (fast t) i.val
 let data:= fun t=> piece (archive t) i
 have hh:=PackedHigh.mapRead (fins 13) data
  (fun _=> piece_bound _ _) ⟨_,bound⟩ ⟨_,fit⟩
 change (moments archive i).testBit (16*hiPart s+b)=_ at hh
 rw [hh]
 have mat:=readsMixed words data (fun _=> b) s fit pos (by
  intro t ht
  dsimp only [data,words]
  rw [cached t (by omega),read_piece])
 have word_eq: tileAt words=_:=funext (outputRaw_exact i)
 exact mat.trans (congrArg (mixCoeff s) word_eq)
end Blocks
end
-- Archive
section
namespace Blocks
abbrev Store:=N→List N
def Valid (a w: ℕ) (f: Store): Prop:= ∀ t<w,f t=compress (a+t)
def join (w: ℕ) (f g: Store): Store :=
 fun t=> if t<w then f t else g (t-w)
theorem validJoin {a w: ℕ} {f g: Store} (hf: Valid a w f)
  (hg: Valid (a+w) w g): Valid a (w+w) (join w f g):= by
 intro t ht
 rw [join]
 split
 ·exact hf _ (by omega)
 ·rw [hg _ (by omega),show a+w+(t-w)=a+t by omega]
theorem validLeaf {a: ℕ} {x:List N} (h: compress a=x) :
  Valid a 1 (fun _=> x):= by
 intro t ht
 rw [show t=0 by omega,Nat.add_zero,h]
end Blocks
end
-- FastDef
section
macro:max "l%" v:ident i:num : term => do
 let mut z: Lean.Term:= ⟨v.raw⟩
 for _ in [:i.getNat] do
  z ← `(($z).2)
 if i.getNat == 24 then return z
 `(($z).1)
namespace Dense
open GridW Blocks
abbrev Vec:=N × N × N × N × N × N × N × N × N × N × N × N × N × N × N × N × N × N × N × N × N × N × N × N × N
local infixl:33 " +++ " => bxorN
local infixl:35 " *** " => bandN
def fromVec (x:Vec): Table:= #v[(x.1),(x.2.1),(x.2.2.1),l% x 3,l% x 4,l% x 5,l% x 6,l% x 7,l% x 8,l% x 9,l% x 10,l% x 11,l% x 12,l% x 13,l% x 14,l% x 15,l% x 16,l% x 17,l% x 18,l% x 19,l% x 20,l% x 21,l% x 22,l% x 23,l% x 24]
end Dense
namespace Tint
open Dense GridW
def front (g:Vec):Vec :=
 let g0:=(g.1)
 let g1:=(g.2.1)
 let g2:=(g.2.2.1)
 let g3:=l% g 3
 let g4:=l% g 4
 let g5:=l% g 5
 let g6:=l% g 6
 let g7:=l% g 7
 let g8:=l% g 8
 let g9:=l% g 9
 let g10:=l% g 10
 let g11:=l% g 11
 let g12:=l% g 12
 let g13:=l% g 13
 let g14:=l% g 14
 let g15:=l% g 15
 let g16:=l% g 16
 let g17:=l% g 17
 let g18:=l% g 18
 let g19:=l% g 19
 let g20:=l% g 20
 let g21:=l% g 21
 let g22:=l% g 22
 let g23:=l% g 23
 let g24:=l% g 24
 let c0:=g0^^^g5^^^g10^^^g15^^^g20
 let c1:=g1^^^g6^^^g11^^^g16^^^g21
 let c2:=g2^^^g7^^^g12^^^g17^^^g22
 let c3:=g3^^^g8^^^g13^^^g18^^^g23
 let c4:=g4^^^g9^^^g14^^^g19^^^g24
 let d0:=c4^^^rol c1 1
 let d1:=c0^^^rol c2 1
 let d2:=c1^^^rol c3 1
 let d3:=c2^^^rol c4 1
 let d4:=c3^^^rol c0 1
 let s0:=rol (g0^^^d0) 0
 let s1:=rol (g6^^^d1) 44
 let s2:=rol (g12^^^d2) 43
 let s3:=rol (g18^^^d3) 21
 let s4:=rol (g24^^^d4) 14
 let s5:=rol (g3^^^d3) 28
 let s6:=rol (g9^^^d4) 20
 let s7:=rol (g10^^^d0) 3
 let s8:=rol (g16^^^d1) 45
 let s9:=rol (g22^^^d2) 61
 let s10:=rol (g1^^^d1) 1
 let s11:=rol (g7^^^d2) 6
 let s12:=rol (g13^^^d3) 25
 let s13:=rol (g19^^^d4) 8
 let s14:=rol (g20^^^d0) 18
 let s15:=rol (g4^^^d4) 27
 let s16:=rol (g5^^^d0) 36
 let s17:=rol (g11^^^d1) 10
 let s18:=rol (g17^^^d2) 15
 let s19:=rol (g23^^^d3) 56
 let s20:=rol (g2^^^d2) 62
 let s21:=rol (g8^^^d3) 55
 let s22:=rol (g14^^^d4) 39
 let s23:=rol (g15^^^d0) 41
 let s24:=rol (g21^^^d1) 2
 (s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24)
def chi0 (u:Vec) (rc:N):Vec :=
 (((u.1)^^^((u.2.2.1)^^^((u.2.1)&&&(u.2.2.1))))^^^rc,((u.2.1)^^^(l% u 3^^^((u.2.2.1)&&&l% u 3))),((u.2.2.1)^^^(l% u 4^^^(l% u 3&&&l% u 4))),(l% u 3^^^((u.1)^^^(l% u 4&&&(u.1)))),(l% u 4^^^((u.2.1)^^^((u.1)&&&(u.2.1)))),(l% u 5^^^(l% u 7^^^(l% u 6&&&l% u 7))),(l% u 6^^^(l% u 8^^^(l% u 7&&&l% u 8))),(l% u 7^^^(l% u 9^^^(l% u 8&&&l% u 9))),(l% u 8^^^(l% u 5^^^(l% u 9&&&l% u 5))),(l% u 9^^^(l% u 6^^^(l% u 5&&&l% u 6))),(l% u 10^^^(l% u 12^^^(l% u 11&&&l% u 12))),(l% u 11^^^(l% u 13^^^(l% u 12&&&l% u 13))),(l% u 12^^^(l% u 14^^^(l% u 13&&&l% u 14))),(l% u 13^^^(l% u 10^^^(l% u 14&&&l% u 10))),(l% u 14^^^(l% u 11^^^(l% u 10&&&l% u 11))),(l% u 15^^^(l% u 17^^^(l% u 16&&&l% u 17))),(l% u 16^^^(l% u 18^^^(l% u 17&&&l% u 18))),(l% u 17^^^(l% u 19^^^(l% u 18&&&l% u 19))),(l% u 18^^^(l% u 15^^^(l% u 19&&&l% u 15))),(l% u 19^^^(l% u 16^^^(l% u 15&&&l% u 16))),(l% u 20^^^(l% u 22^^^(l% u 21&&&l% u 22))),(l% u 21^^^(l% u 23^^^(l% u 22&&&l% u 23))),(l% u 22^^^(l% u 24^^^(l% u 23&&&l% u 24))),(l% u 23^^^(l% u 20^^^(l% u 24&&&l% u 20))),(l% u 24^^^(l% u 21^^^(l% u 20&&&l% u 21))))
end Tint
namespace Dense
open GridW Blocks
def step (g:Vec) (rc:N):=Tint.chi0 (Tint.front g) rc
def start (t:N):Vec:=(entry t 0,entry t 1,entry t 2,entry t 3,entry t 4,entry t 5,entry t 6,entry t 7,entry t 8,entry t 9,entry t 10,entry t 11,entry t 12,entry t 13,entry t 14,entry t 15,entry t 16,entry t 17,entry t 18,entry t 19,entry t 20,entry t 21,entry t 22,entry t 23,entry t 24)
def first (t:N):=Tint.chi0 (start t) (rcWord Chart.firstK)
def loop (t:N) :=
 (Chart.tailRC.map rcWord).foldl step (first t)
end Dense
end
-- StepOnly
section
namespace Dense
open GridW Blocks
open Bound24 (RC Lane)
open Lean Elab Command in
elab "lane_lemmas" : command => do
 for i in [:25] do
  let id := mkIdent (.mkSimple ("extract" ++ toString i))
  let n:=Syntax.mkNumLit (toString i)
  elabCommand (← `(theorem $id (g : Vec) : (fromVec g)[$n] = (l% g $n) := rfl))
lane_lemmas
theorem sameStep (v:Vec) (r:N) :
  fromVec (step v r)=Wiring.slim (· ^^^ ·) (· &&& ·) rol r (fromVec v):= by
 simp only [step,Tint.front,Tint.chi0,Wiring.slim,extract0,extract1,extract2,extract3,extract4,extract5,extract6,extract7,extract8,extract9,extract10,extract11,extract12,extract13,extract14,extract15,extract16,extract17,extract18,extract19,extract20,extract21,extract22,extract23,extract24]
 rfl
end Dense
end
-- Startup
section
namespace Dense
open GridW Blocks
open Bound24 (RC Lane)
theorem sameStart (t:N): fromVec (start t)=initial t:= by
 have h (i:Fin 25): (fromVec (start t))[i.val]=entry t i:= by
  fin_cases i<;>rfl
 apply vecExtn
 intro i hi
 rw [initial,getFn]
 exact h ⟨_,hi⟩
theorem unwrapFirst (v:Vec) (c: Lane): fromVec (Tint.chi0 v (rcWord c))=rest c (fromVec v):= by
 have h (j:Fin 25): (fromVec (Tint.chi0 v (rcWord c)))[j.val]=(rest c (fromVec v))[j.val]:= by
  simp only [rest,getFn]
  fin_cases j<;>simp [Bound24.near,Bound24.idx,Tint.chi0,fromVec]<;>rfl
 exact vecExtn fun i hi=> h ⟨i,hi⟩
theorem sameFirst (t:N): fromVec (first t)=beginTable t :=
 (unwrapFirst (start t) Chart.firstK).trans (congrArg (rest Chart.firstK) (sameStart t))
theorem sameFast (t:N): fromVec (loop t)=fast t:= by
 have e (v:Vec) (l:List Lane) :
   fromVec ((l.map rcWord).foldl step v)=l.foldl (fun g c=> slim c g) (fromVec v):= by
  induction l generalizing v with
  | nil=> rfl
  | cons r l ih =>
   simp only [mapCons,foldCons,ih,sameStep,slim]
 rw [loop,e,sameFirst];rfl
end Dense
end
-- Brisk
section
set_option maxRecDepth 8192
namespace Brisk
open Ripple
open Blocks GridW FullCube Moments Dense
def read16:=keep
def layout (read16:N→N) (x:Vec):List N :=
 [(read16 (x.1)|||((read16 (x.2.1)|||((read16 (x.2.2.1)|||((read16 l% x 3|||((read16 l% x 4|||((read16 l% x 5|||((read16 l% x 6|||((read16 l% x 7|||((read16 l% x 8|||((read16 l% x 9|||((read16 l% x 10|||((read16 l% x 11|||((read16 l% x 12|||(0<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024)),
  (read16 l% x 13|||((read16 l% x 14|||((read16 l% x 15|||((read16 l% x 16|||((read16 l% x 17|||((read16 l% x 18|||((read16 l% x 19|||((read16 l% x 20|||((read16 l% x 21|||((read16 l% x 22|||((read16 l% x 23|||((read16 l% x 24|||((read16 0|||(0<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))]
def squash:=layout read16
def emitValues (t:N):=squash (loop t)
theorem sameKeep (w:N): read16 w=keep w:= by rfl
theorem transfer (h:N→N) (x:Vec): layout h x =
  List.ofFn (fun n:Fin 2=> packN (fun j=> h ((fromVec x).toArray[13*n.val+j]?.getD 0)) 1024 13):= by
 rfl
theorem samePack (x:Vec): squash x =
  List.ofFn (fun n:Fin 2=> chunk (fromVec x) n.val):= by
 have hh: read16=keep:=funext sameKeep
 rw [squash,hh]
 exact transfer keep x
theorem same (t:N): emitValues t=compress t:= by rw [emitValues,samePack,sameFast]; rfl
end Brisk
end
-- Spins
section
set_option maxHeartbeats 300000
namespace Tint
open GridW FullCube
def ones:N:=Nat.sub (shl 1 524288) 1
def flip (b:Bool) (w:N):= if b then w^^^ones else w
theorem plus (a b:Bool) (x y:N) :
  flip a x^^^flip b y=flip (a^^b) (x^^^y):= by
 cases a<;>cases b<;>simp only [flip,neFT,ite_true,ite_false,
  Bool.false_xor,xorF,Bool.xor_self]
 ·rw [Nat.xor_assoc]
 ·rw [Nat.xor_assoc,Nat.xor_comm ones,Nat.xor_assoc]
 ·rw [Nat.xor_assoc,Nat.xor_left_comm ones,Nat.xor_self,Nat.xor_zero]
theorem cancel (a b:Bool) (x:N) :
  flip a (flip b x)=flip (a^^b) x:= by
 cases a<;>cases b<;>simp [flip,Nat.xor_assoc]
theorem high (f:N→N) (h: ∀ i,f i<2^64) (k p:N)
  (hp: 64*k≤p): (packN f 64 k).testBit p=false:= by
 induction k generalizing p f with
 | zero=> simp [packN]
 | succ k ih =>
  rw [packN,bitOr,bitShl,
   bitLt ((h 0).trans_le (monoPow (by decide) (by omega: 64≤p))),
   ih _ (fun i=> h (i+1)) (p-64) (by omega)]
  simp
theorem rawmask (n i:N) (h: n≤64) :
  (mask n).testBit i=(decide (i<524288)&&decide (i%64<n)):= by
 have lim: (1<<<n)-1<2^64:= by
  rw [pow2]
  exact (subLt (pos2 _) (by decide: 0<1)).trans_le (monoPow (by decide) h)
 rw [mask,copy64,spread_eq]
 by_cases lt: i<524288
 ·have hh:=fieldBit (fun _=> (1<<<n)-1) 64 (fun _=> lim) (2^13) (i/64) (i%64)
   (by omega) (by omega)
  rw [divMod] at hh
  rw [hh,pow2,bitMask,decT lt,tAnd]
 ·rw [high _ (fun _=> lim) _ _ (by omega),decF lt,fAnd]
theorem turnBit (w r i:N) :
  (rol w r).testBit i =
  (decide (i<524288)&&w.testBit (if i%64<r%64 then (64-r%64)+i else i-r%64)):= by
 change (((w&&&mask (64-r%64))<<<(r%64)) |||
  ((w>>>(64-r%64))&&&mask (r%64))).testBit i=_
 rw [bitOr,bitAnd,bitShl,bitShr,bitAnd,
  rawmask _ _ (by omega),rawmask _ _ (by omega)]
 by_cases large: i<524288
 ·by_cases h: i%64<r%64
  ·rw [if_pos h,decT h,decT large]
   by_cases q: r%64≤ i
   ·have u: (i-r%64)%64≥64-r%64:= by omega
    rw [decF (not_lt_of_ge u)]
    simp
   ·rw [decF q]
    simp
  ·rw [if_neg h,decF h,decT large,
     decT (by omega: i-r%64<524288),
     decT (by omega: (i-r%64)%64<64-r%64),
     decT (by omega: i≥r%64)]
   simp
 ·rw [decF large]
  by_cases t: i-r%64<524288
  ·have no: ¬ ((i-r%64)%64<64-r%64):= by omega
   rw [decF no]
   simp
  ·rw [decF t]
   simp
theorem full (i:N): ones.testBit i=decide (i<524288):= by
 change ((1<<<524288)-1:N).testBit i=_
 generalize 524288=m
 rw [pow2,bitMask]
theorem propTurn (M:N) (top: ∀ i,M.testBit i=decide (i<524288))
  (x r i:N): (rol (x^^^M) r).testBit i=(rol x r^^^M).testBit i:= by
 simp only [turnBit,bitXor,top]
 by_cases h: i<524288
 ·have ht: (if i%64<r%64 then (64-r%64)+i else i-r%64)<524288:= by split<;>omega
  simp only [decT h,decT ht,tAnd]
 ·simp only [decF h,fAnd,xorF]
theorem turn (b:Bool) (x r:N) :
  rol (flip b x) r=flip b (rol x r):= by
 cases b
 ·exact rfl
 ·exact eqBits (propTurn ones full x r)
theorem short (x r i:N) (h: ones.testBit i=false) :
  (rol x r).testBit i=false:= by
 have f:=(full i).symm.trans h
 exact (turnBit x r i).trans (by rw [f];rfl)
end Tint
end
-- Twist2
section
open Bool renaming true→tt,false→ff
namespace Tint
open Dense GridW
def tint (v:Vec):Vec :=
 (flip tt (v.1),flip tt (v.2.1),flip tt (v.2.2.1),flip ff l% v 3,flip ff l% v 4,flip tt l% v 5,flip ff l% v 6,flip ff l% v 7,flip tt l% v 8,flip ff l% v 9,flip tt l% v 10,flip ff l% v 11,flip ff l% v 12,flip ff l% v 13,flip ff l% v 14,flip ff l% v 15,flip ff l% v 16,flip ff l% v 17,flip tt l% v 18,flip tt l% v 19,flip ff l% v 20,flip tt l% v 21,flip tt l% v 22,flip ff l% v 23,flip ff l% v 24)
def pre (v:Vec):Vec :=
 (flip ff (v.1),flip tt (v.2.1),flip ff (v.2.2.1),flip ff l% v 3,flip tt l% v 4,flip tt l% v 5,flip tt l% v 6,flip ff l% v 7,flip tt l% v 8,flip tt l% v 9,flip ff l% v 10,flip ff l% v 11,flip tt l% v 12,flip ff l% v 13,flip tt l% v 14,flip tt l% v 15,flip ff l% v 16,flip tt l% v 17,flip ff l% v 18,flip tt l% v 19,flip tt l% v 20,flip ff l% v 21,flip tt l% v 22,flip tt l% v 23,flip ff l% v 24)
theorem untint (v:Vec): tint (tint v)=v:= by
 simp only [tint,cancel,Bool.xor_self]
 rfl
theorem pre_eq (v:Vec): front (tint v)=pre (front v):= by
 simp only [front,tint,pre,plus,turn,Bool.xor_true,xorF,Bool.false_xor,Bool.true_xor,
  Bool.not_false,Bool.not_true,Bool.not_not]
def pair (b:Bool) (u w:N):= if b then u|||w else u&&&w
theorem chi_bits (a b c d x y z:Bool) :
  let o:=a^^d
  let l:=(!b)^^o
  let r:=c^^o
  ((a^^x)^^if o then ((l^^(b^^y))||(r^^(c^^z)))
         else ((l^^(b^^y))&&(r^^(c^^z)))) =
     (d^^(x^^(z^^(y&&z)))):= by
 revert a b c d x y z
 decide +kernel
def bitF (m:N) (a:Bool) (v:N):= if a then v^^^m else v
theorem bitRead (m:N) (a:Bool) (v i:N) :
  (bitF m a v).testBit i=((m.testBit i&&a)^^v.testBit i):= by
 cases a<;>simp [bitF,bitXor,Bool.xor_comm]
theorem pairRead (b:Bool) (u w i:N) :
  (pair b u w).testBit i=if b then (u.testBit i||w.testBit i)
   else (u.testBit i&&w.testBit i):= by
 cases b<;>simp [pair,bitAnd,bitOr]
theorem mixBits (M:N) (a b c d:Bool) (x y z:N)
  (hy: ∀ i,M.testBit i=ff→y.testBit i=ff)
  (hz: ∀ i,M.testBit i=ff→z.testBit i=ff) :
  let o:=a^^d
  let l:=(!b)^^o
  let r:=c^^o
  bitF M a x^^^pair o (bitF M l (bitF M b y)) (bitF M r (bitF M c z)) =
    bitF M d (x^^^(z^^^(y&&&z))):= by
 apply eqBits
 intro i
 simp only [bitRead,pairRead,bitXor,bitAnd]
 cases h: M.testBit i with
 | true =>
  simp only [tAnd]
  exact chi_bits a b c d _ _ _
 | false =>
  simp only [fAnd,Bool.false_xor,hy i h,hz i h,Bool.or_false,
   andF,ite_self]
theorem mix (a b c d:Bool) (x y z s t:N) :
  let o:=a^^d
  let l:=(!b)^^o
  let r:=c^^o
  flip a x^^^pair o (flip l (flip b (rol y s))) (flip r (flip c (rol z t))) =
    flip d (x^^^(rol z t^^^(rol y s&&&rol z t))) :=
 mixBits ones a b c d x _ _ (short y s) (short z t)
def back (u:Vec) (rc:N):Vec :=
 (((u.1)^^^pair ff (flip ff (u.2.1)) (flip ff (u.2.2.1)))^^^flip tt rc,((u.2.1)^^^pair ff (flip tt (u.2.2.1)) (flip ff l% u 3)),((u.2.2.1)^^^pair tt (flip ff l% u 3) (flip ff l% u 4)),(l% u 3^^^pair ff (flip ff l% u 4) (flip ff (u.1))),(l% u 4^^^pair tt (flip ff (u.1)) (flip ff (u.2.1))),(l% u 5^^^pair ff (flip ff l% u 6) (flip ff l% u 7)),(l% u 6^^^pair tt (flip ff l% u 7) (flip ff l% u 8)),(l% u 7^^^pair ff (flip ff l% u 8) (flip tt l% u 9)),(l% u 8^^^pair ff (flip ff l% u 9) (flip tt l% u 5)),(l% u 9^^^pair tt (flip tt l% u 5) (flip ff l% u 6)),(l% u 10^^^pair tt (flip ff l% u 11) (flip ff l% u 12)),(l% u 11^^^pair ff (flip ff l% u 12) (flip ff l% u 13)),(l% u 12^^^pair tt (flip ff l% u 13) (flip ff l% u 14)),(l% u 13^^^pair ff (flip ff l% u 14) (flip ff l% u 10)),(l% u 14^^^pair tt (flip ff l% u 10) (flip tt l% u 11)),(l% u 15^^^pair tt (flip ff l% u 16) (flip ff l% u 17)),(l% u 16^^^pair ff (flip ff l% u 17) (flip ff l% u 18)),(l% u 17^^^pair tt (flip ff l% u 18) (flip ff l% u 19)),(l% u 18^^^pair tt (flip tt l% u 19) (flip ff l% u 15)),(l% u 19^^^pair ff (flip ff l% u 15) (flip ff l% u 16)),(l% u 20^^^pair tt (flip ff l% u 21) (flip ff l% u 22)),(l% u 21^^^pair tt (flip tt l% u 22) (flip ff l% u 23)),(l% u 22^^^pair ff (flip ff l% u 23) (flip ff l% u 24)),(l% u 23^^^pair tt (flip ff l% u 24) (flip ff l% u 20)),(l% u 24^^^pair ff (flip ff l% u 20) (flip ff l% u 21)))
theorem chi_eq (v:Vec) (rc:N) :
  back (pre (front v)) rc=tint (chi0 (front v) rc):= by
 repeat' apply Prod.ext
 ·exact (congrArg (fun z=> z^^^flip tt rc) (mix ff tt ff ff _ _ _ _ _)).trans (plus ff tt _ rc)
 ·exact mix tt ff ff tt _ _ _ _ _
 ·exact mix ff ff tt tt _ _ _ _ _
 ·exact mix ff tt ff ff _ _ _ _ _
 ·exact mix tt ff tt ff _ _ _ _ _
 ·exact mix tt tt ff tt _ _ _ _ _
 ·exact mix tt ff tt ff _ _ _ _ _
 ·exact mix ff tt tt ff _ _ _ _ _
 ·exact mix tt tt tt tt _ _ _ _ _
 ·exact mix tt tt tt ff _ _ _ _ _
 ·exact mix ff ff tt tt _ _ _ _ _
 ·exact mix ff tt ff ff _ _ _ _ _
 ·exact mix tt ff tt ff _ _ _ _ _
 ·exact mix ff tt ff ff _ _ _ _ _
 ·exact mix tt ff ff ff _ _ _ _ _
 ·exact mix tt ff tt ff _ _ _ _ _
 ·exact mix ff tt ff ff _ _ _ _ _
 ·exact mix tt ff tt ff _ _ _ _ _
 ·exact mix ff tt tt tt _ _ _ _ _
 ·exact mix tt tt ff tt _ _ _ _ _
 ·exact mix tt ff tt ff _ _ _ _ _
 ·exact mix ff tt tt tt _ _ _ _ _
 ·exact mix tt tt ff tt _ _ _ _ _
 ·exact mix tt ff tt ff _ _ _ _ _
 ·exact mix ff tt ff ff _ _ _ _ _
theorem sameChi (v:Vec) (rc:N) :
  chi0 (front v) rc=Dense.step v rc:=rfl
def jump (v:Vec) (rc:N):=back (front v) rc
theorem jump_eq (v:Vec) (rc:N) :
  jump (tint v) rc=tint (Dense.step v rc):= by
 rw [jump,pre_eq,chi_eq,sameChi]
def run (t:N) :=
 tint ((Chart.tailRC.map rcWord).foldl jump (tint (Dense.first t)))
theorem same (t:N): run t=Dense.loop t:= by
 have e (v:Vec) (zs:List N) :
   zs.foldl jump (tint v)=tint (zs.foldl Dense.step v):= by
  induction zs generalizing v with
  | nil=> rfl
  | cons q zs ih=> rw [foldCons,jump_eq,ih,foldCons]
 rw [run,e,untint]
 rfl
end Tint
end
-- Emit3
section
namespace Tint
open Dense GridW Blocks
local infixl:33 " +++ " => bxorN
def active (g:Vec) (rc:N):Vec :=
 let g0:=(g.1)
 let g1:=(g.2.1)
 let g2:=(g.2.2.1)
 let g3:=l% g 3
 let g4:=l% g 4
 let g5:=l% g 5
 let g6:=l% g 6
 let g7:=l% g 7
 let g8:=l% g 8
 let g9:=l% g 9
 let g10:=l% g 10
 let g11:=l% g 11
 let g12:=l% g 12
 let g13:=l% g 13
 let g14:=l% g 14
 let g15:=l% g 15
 let g16:=l% g 16
 let g17:=l% g 17
 let g18:=l% g 18
 let g19:=l% g 19
 let g20:=l% g 20
 let g21:=l% g 21
 let g22:=l% g 22
 let g23:=l% g 23
 let g24:=l% g 24
 let c0:=g0+++g5+++g10+++g15+++g20
 let c1:=g1+++g6+++g11+++g16+++g21
 let c2:=g2+++g7+++g12+++g17+++g22
 let c3:=g3+++g8+++g13+++g18+++g23
 let c4:=g4+++g9+++g14+++g19+++g24
 let d0:=c4+++rol c1 1
 let d1:=c0+++rol c2 1
 let d2:=c1+++rol c3 1
 let d3:=c2+++rol c4 1
 let d4:=c3+++rol c0 1
 let s0:=rol (g0+++d0) 0
 let s1:=rol (g6+++d1) 44
 let s2:=rol (g12+++d2) 43
 let s3:=rol (g18+++d3) 21
 let s4:=rol (g24+++d4) 14
 let s5:=rol (g3+++d3) 28
 let s6:=rol (g9+++d4) 20
 let s7:=rol (g10+++d0) 3
 let s8:=rol (g16+++d1) 45
 let s9:=rol (g22+++d2) 61
 let s10:=rol (g1+++d1) 1
 let s11:=rol (g7+++d2) 6
 let s12:=rol (g13+++d3) 25
 let s13:=rol (g19+++d4) 8
 let s14:=rol (g20+++d0) 18
 let s15:=rol (g4+++d4) 27
 let s16:=rol (g5+++d0) 36
 let s17:=rol (g11+++d1) 10
 let s18:=rol (g17+++d2) 15
 let s19:=rol (g23+++d3) 56
 let s20:=rol (g2+++d2) 62
 let s21:=rol (g8+++d3) 55
 let s22:=rol (g14+++d4) 39
 let s23:=rol (g15+++d0) 41
 let s24:=rol (g21+++d1) 2
 let i2:=bxorN s2 ones
 let i5:=bxorN s5 ones
 let i9:=bxorN s9 ones
 let i11:=bxorN s11 ones
 let i19:=bxorN s19 ones
 let i22:=bxorN s22 ones
 let v0:=s0+++(bandN s1 s2)+++rc
 let v1:=s1+++(bandN i2 s3)
 let v2:=s2+++(borN s3 s4)
 let v3:=s3+++(bandN s4 s0)
 let v4:=s4+++(borN s0 s1)
 let v5:=s5+++(bandN s6 s7)
 let v6:=s6+++(borN s7 s8)
 let v7:=s7+++(bandN s8 i9)
 let v8:=s8+++(bandN s9 i5)
 let v9:=s9+++(borN i5 s6)
 let v10:=s10+++(borN s11 s12)
 let v11:=s11+++(bandN s12 s13)
 let v12:=s12+++(borN s13 s14)
 let v13:=s13+++(bandN s14 s10)
 let v14:=s14+++(borN s10 i11)
 let v15:=s15+++(borN s16 s17)
 let v16:=s16+++(bandN s17 s18)
 let v17:=s17+++(borN s18 s19)
 let v18:=s18+++(borN i19 s15)
 let v19:=s19+++(bandN s15 s16)
 let v20:=s20+++(borN s21 s22)
 let v21:=s21+++(borN i22 s23)
 let v22:=s22+++(bandN s23 s24)
 let v23:=s23+++(borN s24 s20)
 let v24:=s24+++(bandN s20 s21)
 (v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22,v23,v24)
theorem emitStepEq (v:Vec) (rc:N) :
  active v (flip true rc)=jump v rc:= by
 simp only [active,jump,back,front,flip,pair,neFT,ite_true,ite_false]
<;>rfl
def speed (t:N) :=
  tint ((Chart.tailRC.map (fun rc=> flip true (rcWord rc))).foldl active (tint (Dense.first t)))
theorem speedEq (t:N): speed t=Dense.loop t:= by
 have tr (v:Vec) (l:List Bound24.Lane) :
   (l.map (fun c=> flip true (rcWord c))).foldl active v =
   (l.map rcWord).foldl jump v:= by
  induction l generalizing v with
  | nil=> rfl
  | cons c cs ih=> simp only [mapCons,foldCons,emitStepEq,ih]
 rw [speed,tr]
 exact same t
def squeezed (t:N):=Brisk.squash (speed t)
theorem squeezed_eq (t:N): squeezed t=compress t:= by
 rw [squeezed,speedEq]
 exact Brisk.same t
end Tint
end
-- Tile
section
namespace Tile
open GridW Dense Blocks Tint
local infixl:33 " +++ " => bxorN
def unit64:N:=Nat.div ones full64
def filled (v:N):=Nat.mul v unit64
def tiled (v:N):=filled (Nat.sub (shl 1 v) 1)
def quickRC (c: Bound24.Lane):=filled (bxorN c.toNat 0xffffffffffffffff)
end Tile
end
-- TileProof
section
open Bool renaming true→tt,false→ff
namespace Tile
open GridW Dense FullCube Blocks Tint
theorem copies (x k:N) (hx: x<2^64): x*spread 1 k=spread x k:= by
 have f (i:N): packN (fun _=> 1) 64 i*x=packN (fun _=> x) 64 i:= by
  induction i with
  | zero=> simp [packN]
  | succ k ih =>
   rw [packN,packN,Nat.or_comm 1,Nat.or_comm x,
    ←Nat.shiftLeft_add_eq_or_of_lt (by decide: 1<2^64),
    ←Nat.shiftLeft_add_eq_or_of_lt hx,Nat.add_mul,Nat.one_mul,
    shlEq,shlEq,mul_right_comm _ (2^64) x,ih]
 rw [Nat.mul_comm,spread_eq,spread_eq]
 exact f _
theorem fill_ok (x:N) (hx: x<2^64): filled x=copy64 x:= by
 have u: unit64=copy64 1:= by decide +kernel
 change x*unit64=copy64 x
 rw [u]
 exact copies _ _ hx
theorem tiled_ok (v:N) (h: v≤64): tiled v=mask v:= by
 apply fill_ok
 change (1<<<v)-1<2^64
 rw [pow2]
 exact (subLt (pos2 _) (by decide: 0<1)).trans_le (monoPow (by decide) h)
theorem checkRC: Chart.tailRC.map quickRC=Chart.tailRC.map (fun rc=> flip tt (rcWord rc)):= by
 decide +kernel
end Tile
namespace Turbo
local infixl:33 " +++ " => bxorN
open GridW Dense Blocks Tint Tile
def clean (a:N): Prop:= ∀ i,ones.testBit i=ff→a.testBit i=ff
theorem high_zero {x:N} (h: clean x) {i:N} (b: 524288≤ i): x.testBit i=ff :=
 h i ((full i).trans (decF (Nat.not_lt.mpr b)))
theorem separate (a b:N) (nd: a&&&b=0): a|||b=a+b:= by
 induction b using Nat.div2Induction generalizing a with
 | ind b hb =>
  obtain rfl|h:=Nat.eq_zero_or_pos b
  ·simp
  have z:=congrArg (fun n:N=> n / 2) nd
  change (a&&&b)/2=0 at z
  rw [Nat.and_div_two] at z
  have e:=hb h (a:=a/2) z
  have d: ¬ (a%2=1 ∧ b%2=1):= by rw [← Nat.and_mod_two_eq_one,nd];decide
  have m: (a|||b)%2=a%2+b%2:= by
   rw [Nat.or_mod_two]
   obtain ha|ha:=Nat.mod_two_eq_zero_or_one a <;>
    obtain hb|hb:=Nat.mod_two_eq_zero_or_one b<;>simp_all
  have u:=Nat.mod_add_div (a|||b) 2
  rw [m,Nat.or_div_two,e] at u
  omega
theorem rotate (x r:N) (h: clean x) :
  (rol x r<<<(64-r%64)) =
  full64*(x&&&mask (64-r%64))+x:= by
 let b:=r%64
 let c:=64-b
 have small: b<64:=modLt r (by decide)
 let lo:=x&&&mask c
 let hi:=(x>>>c)&&&mask b
 have lit (i:N): lo.testBit i=(x.testBit i&&decide (i % 64<c)):= by
  rw [show lo=x&&&mask c from rfl,bitAnd,rawmask c i (by omega)]
  by_cases t: i<524288
  ·simp [t]
  ·simp [high_zero h (Nat.le_of_not_lt t)]
 have hit (i:N): hi.testBit i=(x.testBit (i+c)&&decide (i%64<b)):= by
  dsimp only [hi]
  rw [bitAnd,bitShr,rawmask b i (by omega)]
  by_cases t: i<524288
  ·simp [t,Nat.add_comm i c]
  ·rw [high_zero h (by omega),high_zero h (by omega)];rfl
 have upper (i:N): (hi<<<c).testBit i=(x.testBit i&&decide (c≤ i%64)):= by
  rw [bitShl,hit]
  by_cases t: c≤ i
  ·rw [Nat.sub_add_cancel t,decT t,tAnd]
   simp only [show (i-c)%64<b ↔ c≤ i%64 by omega]
  ·simp [t,show ¬ c≤ i%64 by omega]
 have eq: x=lo+(hi<<<c):= by
  rw [← separate]
  ·apply eqBits
   intro i
   rw [bitOr,lit,upper]
   by_cases q: i%64<c<;>simp [q,Nat.not_le,← Nat.not_lt]
  ·apply eqBits
   intro i
   rw [bitAnd,lit,upper,zeroBit]
   by_cases q: i%64<c<;>simp [q,Nat.not_le,← Nat.not_lt]
 have dis: (lo<<<b)&&&hi=0:= by
  apply eqBits
  intro i
  rw [bitAnd,bitShl,lit,hit,zeroBit]
  by_cases q: i % 64<b
  ·by_cases w: b≤ i
   ·simp only [decF (show ¬ (i-b)%64<c by omega),andF,fAnd]
   ·rw [decF w];rfl
  ·simp [q]
 have ev: ((lo<<<b)+hi)<<<c=x+lo*full64:= by
  rw [shlEq,Nat.add_mul,shlEq,Nat.mul_assoc,← Nat.pow_add,
   show b+c=64 by omega]
  rw [shlEq] at eq
  omega
 change (((lo<<<b)|||hi)<<<c)=full64*lo+x
 rw [separate _ _ dis,Nat.mul_comm full64,Nat.add_comm _ x]
 exact ev
theorem clean_x {x y:N} (hx: clean x) (hy: clean y): clean (bxorN x y):= by
 intro i h; exact (bitXor x y i).trans (by rw [hx i h,hy i h]; rfl)
theorem clean_o {x y:N} (hx: clean x) (hy: clean y): clean (borN x y):= by
 intro i h; exact (bitOr x y i).trans (by rw [hx i h,hy i h]; rfl)
theorem clean_a {x y:N} (hx: clean x) (hy: clean y): clean (bandN x y):= by
 intro i h; exact (bitAnd x y i).trans (by rw [hx i h,hy i h]; rfl)
theorem clean_1: clean ones:= fun _ h=> h
theorem clean_z: clean 0:= fun _ _=> zeroBit _
theorem clean_lt {x:N} (hx: x<2^524288): clean x:= by
 intro i h
 rw [full,decide_eq_false_iff_not] at h
 exact bitLt (hx.trans_le (monoPow (by decide: 0<2) (Nat.le_of_not_lt h)))
theorem clean_r {x r:N}: clean (rol x r):=short x r
def tight (g:Vec):=clean g.1 ∧
 clean g.2.1 ∧
 clean g.2.2.1 ∧
 clean l% g 3 ∧
 clean l% g 4 ∧
 clean l% g 5 ∧
 clean l% g 6 ∧
 clean l% g 7 ∧
 clean l% g 8 ∧
 clean l% g 9 ∧
 clean l% g 10 ∧
 clean l% g 11 ∧
 clean l% g 12 ∧
 clean l% g 13 ∧
 clean l% g 14 ∧
 clean l% g 15 ∧
 clean l% g 16 ∧
 clean l% g 17 ∧
 clean l% g 18 ∧
 clean l% g 19 ∧
 clean l% g 20 ∧
 clean l% g 21 ∧
 clean l% g 22 ∧
 clean l% g 23 ∧
 clean l% g 24
def frame (v:Fin 25→N):Vec:=(v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24)
theorem mixC (a b c d:Bool) (x y z:N) (hy: clean y) (hz: clean z) :
  let o:=a^^d
  let l:=(!b)^^o
  let r:=c^^o
  Tint.flip a x^^^Tint.pair o (Tint.flip l (Tint.flip b y)) (Tint.flip r (Tint.flip c z)) =
    Tint.flip d (x^^^(z^^^(y&&&z))) :=
 mixBits ones a b c d x _ _ hy hz
theorem chiFrame (v:Fin 25→N) (rc:N) (h: ∀ i,clean (v i)) :
  back (pre (frame v)) rc=tint (chi0 (frame v) rc):= by
 repeat' apply Prod.ext
 ·exact (congrArg (fun z=> z^^^Tint.flip tt rc) (mixC ff tt ff ff (v 0) _ _ (h 1) (h 2))).trans (plus ff tt _ rc)
 ·exact mixC tt ff ff tt (v 1) _ _ (h 2) (h 3)
 ·exact mixC ff ff tt tt (v 2) _ _ (h 3) (h 4)
 ·exact mixC ff tt ff ff (v 3) _ _ (h 4) (h 0)
 ·exact mixC tt ff tt ff (v 4) _ _ (h 0) (h 1)
 ·exact mixC tt tt ff tt (v 5) _ _ (h 6) (h 7)
 ·exact mixC tt ff tt ff (v 6) _ _ (h 7) (h 8)
 ·exact mixC ff tt tt ff (v 7) _ _ (h 8) (h 9)
 ·exact mixC tt tt tt tt (v 8) _ _ (h 9) (h 5)
 ·exact mixC tt tt tt ff (v 9) _ _ (h 5) (h 6)
 ·exact mixC ff ff tt tt (v 10) _ _ (h 11) (h 12)
 ·exact mixC ff tt ff ff (v 11) _ _ (h 12) (h 13)
 ·exact mixC tt ff tt ff (v 12) _ _ (h 13) (h 14)
 ·exact mixC ff tt ff ff (v 13) _ _ (h 14) (h 10)
 ·exact mixC tt ff ff ff (v 14) _ _ (h 10) (h 11)
 ·exact mixC tt ff tt ff (v 15) _ _ (h 16) (h 17)
 ·exact mixC ff tt ff ff (v 16) _ _ (h 17) (h 18)
 ·exact mixC tt ff tt ff (v 17) _ _ (h 18) (h 19)
 ·exact mixC ff tt tt tt (v 18) _ _ (h 19) (h 15)
 ·exact mixC tt tt ff tt (v 19) _ _ (h 15) (h 16)
 ·exact mixC tt ff tt ff (v 20) _ _ (h 21) (h 22)
 ·exact mixC ff tt tt tt (v 21) _ _ (h 22) (h 23)
 ·exact mixC tt tt ff tt (v 22) _ _ (h 23) (h 24)
 ·exact mixC tt ff tt ff (v 23) _ _ (h 24) (h 20)
 ·exact mixC ff tt ff ff (v 24) _ _ (h 20) (h 21)
theorem chiFirst (t:N) :
  back (pre (Dense.start t)) (rcWord Chart.firstK)=tint (Dense.first t) :=
 chiFrame (entry t) _ (fun j=> clean_lt (entry_lt t j))
theorem tightFrame (v:Fin 25→N) (rc:N) (h: ∀ i,clean (v i)) (x: clean rc) :
  tight (tint (chi0 (frame v) rc)):= by
 simp only [tight,tint,chi0,frame,Tint.flip,ite_true,ite_false,neFT]
 repeat' first | apply And.intro | apply h | exact clean_1 | apply clean_x | apply clean_a | exact x
theorem tight0 (t:N): tight (tint (Dense.first t)) :=
 tightFrame (entry t) _ (fun j=> clean_lt (entry_lt t j)) (clean_lt (spread_lt Chart.firstK.isLt 13))
def upW (k x:N):=shl x (64*k)
def wide (v:N):=borN (filled v) (shl (filled v) 1536)
def rise (x m r:N) :=
 Nat.mul (shl 1 r) (Nat.add (Nat.mul full64 (bandN x m)) x)
def turn (x m c:N) :=
 shr (Nat.add (Nat.mul full64 (bandN x m)) x) c
theorem slide_x {k x y:N} :
  bxorN (upW k x) (upW k y)=upW k (bxorN x y):=Nat.shiftLeft_xor_distrib.symm
theorem slide_o {k x y:N} :
  borN (upW k x) (upW k y)=upW k (borN x y):=Nat.shiftLeft_or_distrib.symm
theorem slide_a {k x y:N} :
  bandN (upW k x) (upW k y)=upW k (bandN x y):=Nat.shiftLeft_and_distrib.symm
theorem wider (c i:N) (h: c≤64) :
  (wide ((1<<<c)-1)).testBit i=(decide (i<525824)&&decide (i%64<c)):= by
 change (tiled c|||(tiled c<<<1536)).testBit i=_
 rw [tiled_ok c h,bitOr,bitShl,rawmask _ _ h,rawmask _ _ h]
 by_cases a: 1536≤ i
 ·rw [decT a,tAnd,show (i-1536)%64=i%64 by omega]
  by_cases b: i<524288
  ·simp [b,show i-1536<524288 by omega,show i<525824 by omega]
  ·simp [b,show i-1536<524288 ↔ i<525824 by omega]
 ·simp [a,show i<524288 by omega,show i<525824 by omega]
theorem product {x:N} (hx: clean x) (k r:N) (hk: k≤24) (hr: r<64) :
  let c:=64-r
  Nat.add (Nat.mul full64 (bandN (upW k x) (wide ((1<<<c)-1)))) (upW k x)
   = upW k (rol x r<<<c):= by
 let c:=64-r
 have mask_ok: upW k x&&&wide ((1<<<c)-1)=upW k (x&&&mask c):= by
  apply eqBits
  intro i
  change ((x<<<(64*k))&&&wide ((1<<<c)-1)).testBit i=((x&&&mask c)<<<(64*k)).testBit i
  rw [bitAnd,bitShl,bitShl,bitAnd,wider _ _ (by omega),rawmask _ _ (by omega)]
  by_cases h: 64*k≤ i
  ·by_cases b: i-64*k<524288
   ·simp [h,b,show i<525824 by omega,show (i-64*k)%64=i%64 by omega]
   ·simp [high_zero hx (Nat.le_of_not_lt b)]
  ·simp [h]
 have eq:=rotate x r hx
 rw [modEq hr] at eq
 change full64*(upW k x&&&wide ((1<<<c)-1))+upW k x =
  upW k (rol x r<<<c)
 rw [mask_ok,eq]
 change full64*((x&&&mask c)<<<(64*k))+(x<<<(64*k))=_<<<(64*k)
 rw [shlEq,shlEq,shlEq,Nat.add_mul,Nat.mul_assoc]
theorem rise_ok {x:N} (k v r:N) (hk: k≤24) (hr: r<64)
  (hv: v=(1<<<(64-r))-1) (hx: clean x) :
  rise (upW k x) (wide v) r=upW (k+1) (rol x r):= by
 subst v
 have e (n:N):Nat.mul (shl 1 r) n=shl n r:= by
  change (1<<<r)*n=n<<<r
  rw [pow2,shlEq,Nat.mul_comm]
 rw [rise,e,product hx k r hk hr]
 change ((rol x r<<<(64-r))<<<(64*k))<<<r=rol x r<<<(64*(k+1))
 rw [←Nat.shiftLeft_add,←Nat.shiftLeft_add,show 64-r+(64*k+r)=64*(k+1) by omega]
theorem turn_ok {x:N} (k:N) (hk: k≤24) (hx: clean x) :
  turn (upW k x) (wide 9223372036854775807) 63=upW k (rol x 1):= by
 have e:=product hx k 1 hk (by decide)
 change Nat.add (Nat.mul full64 (bandN (upW k x) (wide 9223372036854775807)))
  (upW k x)=upW k (rol x 1<<<63) at e
 rw [turn,e]
 change ((rol x 1<<<63)<<<(64*k))>>>63=(rol x 1<<<(64*k))
 rw [←Nat.shiftLeft_add,Nat.add_comm 63,Nat.shiftLeft_add,shlShr]
theorem plain_ok {x:N} (k:N) (hx: clean x) :
  shl (upW k x) 64=upW (k+1) (rol x 0):= by
 have e: rol x 0=x:= by
  apply eqBits
  intro i
  rw [turnBit]
  by_cases b: i<524288
  ·simp [b]
  ·simp [b,high_zero hx (Nat.le_of_not_lt b)]
 change x<<<(64*k)<<<64=rol x 0<<<(64*(k+1))
 rw [e,←Nat.shiftLeft_add,Nat.mul_succ]
end Turbo
end
-- Travel
section
section
set_option exponentiation.threshold 531456
namespace Axis
open Bound24 Finset FullCube Ripple
def dot (w m z:N):= ∑ i∈range 8304,scalar ((w&&&m).testBit (64*i+z))
def cap:=(1<<<531456)-1
theorem slide (w m d z:N) (hz: z<64) :
  dot (w<<<(64*d)) m z=dot w ((m&&&cap)>>>(64*d)) z:= by
 let f (i:N):=scalar (((w<<<(64*d))&&&(m&&&cap)).testBit (64*i+z))
 have h:=sum_range_add f 8304 d
 rw [Nat.add_comm 8304,sum_range_add] at h
 have z0: ∑ i∈range d,f i=0:= by
  apply sum_eq_zero
  intro i hi
  rw [mem_range] at hi
  simp [f,bitShl,show ¬64*i+z≥64*d by omega,scalar]
 have z1: ∑ i∈range d,f (8304+i)=0:= by
  apply sum_eq_zero
  intro i _
  simp only [f,cap,bitAnd,pow2,bitMask,
   decF (show ¬64*(8304+i)+z<531456 by omega),andF]
  rfl
 rw [z0,z1,zero_add,add_zero] at h
 unfold dot
 refine Eq.trans ?_ (Eq.trans h.symm ?_)
 ·apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  simp only [f,cap,bitAnd,pow2,bitMask,
   decT (by omega: 64*i+z<531456),andT]
 ·apply sum_congr rfl
  intro i _
  simp only [f,bitAnd,bitShl,bitShr,
   show 64*(d+i)+z=64*d+(64*i+z) by omega,decT (Nat.le_add_right ..),
   tAnd,Nat.add_sub_cancel_left]
def cut (m w:N):= if m=0 then w else w&&&m
def up (w:N) (p:N × N):=w^^^(cut p.2 w<<<(64*p.1))
def back (p:N × N) (m:N):=m^^^cut p.2 ((m&&&cap)>>>(64*p.1))
theorem ax (w a b z:N): dot (a^^^b) w z=dot a w z+dot b w z:= by
 simp only [dot,bitAnd,bitXor,sand,sxor,add_mul,sum_add_distrib]
theorem ay (w a b z:N): dot w (a^^^b) z=dot w a z+dot w b z:= by
 simp only [dot,bitAnd,bitXor,sand,sxor,mul_add,sum_add_distrib]
theorem pull (l:List (N × N)) (w m z:N) (hz: z<64) :
  dot (l.foldl up w) m z=dot w (l.foldr back m) z:= by
 induction l generalizing w with
 | nil=> rfl
 | cons p l ih =>
  rw [foldCons,List.foldr_cons,ih,up,back,ax,ay,slide _ _ _ _ hz]
  simp only [cut]; split
  ·rfl
  ·simp only [dot,andAssoc,Nat.and_comm p.2]
def row (j:N):=((1<<<64)-1)<<<(64*rowAt j)
def patch (j:N):=[5,8,10,12,14].contains j
def adjusted (j:N):= if patch j then row j^^^row (j-1) else row j
def base:=(rangeL 13).map fun i=> (1<<<i,leftMask i)
def both:=(rangeL 13).map fun i =>
 (1<<<i,if [0,2,4,6,9].contains i then 0 else if [1,3,5,7,10].contains i then
  Slabs.blow (((1<<<(32<<<i))-1)<<<(32<<<i)) (128<<<i) (12-i) else leftMask i)
abbrev Mark:=N × N
def get (x: Mark):=x.2>>>x.1
def clean (x: Mark): Mark:=(x.1,x.2^^^(x.2&&&((1<<<x.1)-1)))
theorem clean_ok (x: Mark): get (clean x)=get x:= by
 have e: ((1<<<x.1)-1)>>>x.1=0:= by
  rw [pow2,Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (subLt (pos2 _) (by decide))
 simp only [get,clean,shrXor,shrAnd,
  e,Nat.and_zero,Nat.xor_zero]
def high (x: Mark):=x.2&&&(cap<<<x.1)
def jump (p x: Mark): Mark :=
 let n:=64*p.1
 (x.1+n,(x.2<<<n)^^^(if p.2=0 then high x else high x&&&(p.2<<<(x.1+n))))
theorem low (x: Mark) (n:N): high x>>>(x.1+n)=(get x&&&cap)>>>n:= by
 rw [high,shrAdd,shrAnd,shlShr,get]
theorem down (x: Mark) (n:N): (x.2<<<n)>>>(x.1+n)=get x:= by
 rw [Nat.add_comm,shrAdd,shlShr,get]
def lift (l:List Mark) (m:N):=l.foldr jump (0,m)
theorem lift_ok (l:List Mark) (m:N): get (lift l m)=l.foldr back m:= by
 induction l with
 | nil=> rfl
 | cons p l ih =>
  change get (jump p (lift l m))=back p (l.foldr back m)
  rw [←ih]
  generalize lift l m=x
  simp only [jump,back,cut,get,shrXor]
  split
  ·rw [down,low]<;>rfl
  ·rw [down,shrAnd,shlShr,low]<;>rfl
theorem check: ∀ j:Fin 16,both.foldr back (adjusted j)=base.foldr back (row j):= by
 intro j
 have e:=(by decide +kernel: ∀ i:Fin 16,
   clean (lift both (adjusted i))=clean (lift base (row i))) j
 simpa only [clean_ok,lift_ok] using congrArg get e
theorem project (w j z:N) (hi: j<8304) (hz: z<64) :
  dot w (((1<<<64)-1)<<<(64*j)) z=scalar (w.testBit (64*j+z)):= by
 unfold dot
 rw [sum_eq_single_of_mem j (mem_range.mpr hi)]
 ·simp only [bitAnd,bitShl,pow2,
   bitMask,decT (Nat.le_add_right ..),Nat.add_sub_cancel_left,
   decT hz,tAnd,andT]
 ·intro i _ ne
  simp only [bitAnd,bitShl,pow2,
   bitMask]
  rcases lt_or_gt_of_ne ne with h|h
  ·rw [decF (by omega: ¬64*i+z≥64*j),fAnd,andF]; rfl
  ·rw [decF (by omega: ¬64*i+z-64*j<64),andF,andF]; rfl
theorem select (w j z:N) (hj: j<16) (hz: z<64) :
  dot w (row j) z=scalar (w.testBit (64*rowAt j+z)) :=
 project _ _ _ ((by decide +kernel: ∀ k:Fin 16,rowAt k<8304) ⟨j,hj⟩) hz
def pair (w:N):=both.foldl up w
def signal (w j:N):=clipField w (rowAt j) 1
def pile (w:N):=packN (signal w) 64 16
def guard:=packN (fun j=> if patch (j+1) then (1<<<64)-1 else 0) 64 16
def fix (w:N):=bxorN w (shl (bandN w guard) 64)
theorem lim (w j:N): signal w j<2^64:= by
 apply Nat.lt_pow_two_of_testBit
 intro i hi
 rw [signal,clipBit,decF (by omega: ¬i<64*1),andF]
theorem read (w j z:N) (hj: j<16) (hz: z<64) :
  scalar ((pile w).testBit (64*j+z))=dot w (row j) z:= by
 rw [pile,fieldBit _ _ (lim w) _ _ _ hj hz,signal,clipBit,decT (by omega: z<64*1),
  andT,select _ _ _ hj hz]
theorem same (w:N): base.foldl up w=maskIn w:= by rfl
theorem readFix (w j z:N) (hj: j<16) (hz: z<64) :
  scalar ((fix (pile w)).testBit (64*j+z))=dot w (adjusted j) z:= by
 change scalar (((pile w)^^^(((pile w)&&&guard)<<<64)).testBit (64*j+z))=_
 rw [bitXor,bitShl]
 cases j with
 | zero =>
  rw [decF (by omega: ¬64*0+z≥64),fAnd,xorF]
  exact read w 0 z hj hz
 | succ j =>
  have b (i:N): (if patch (i+1) then (1<<<64)-1 else 0)<2^64:= by split<;>decide
  rw [decT (by omega: 64*(j+1)+z≥64),tAnd,
   show 64*(j+1)+z-64=64*j+z by omega,bitAnd,guard,fieldBit _ _ b _ _ _ (by omega: j<16) hz]
  unfold adjusted
  split
  ·rw [pow2,bitMask,decT hz,andT,
     sxor,read _ _ _ hj hz,read _ _ _ (by omega) hz,ay,Nat.add_sub_cancel]
  ·rw [zeroBit,andF,xorF,read _ _ _ hj hz]
theorem fixed (w:N) :
  fix (packN (fun j=> clipField (pair w) (rowAt j) 1) 64 16)=packet w:= by
 change fix (pile (pair w))=pile (maskIn w)
 apply eqBits
 intro i
 by_cases h: i<1024
 ·have eq (a b:Bool) (e: scalar a=scalar b): a=b:= by revert e;cases a<;>cases b<;>decide
  obtain ⟨j,z,hj,hz,rfl⟩: ∃ j z:N,j<16 ∧ z<64 ∧ i=64*j+z :=
   ⟨i/64,i%64,by omega,by omega,(divMod i 64).symm⟩
  apply eq
  rw [readFix _ _ _ hj hz,read _ _ _ hj hz,← same,pair,pull _ _ _ _ hz,pull _ _ _ _ hz,check ⟨j,hj⟩]
 have small: guard<2^960:= by decide +kernel
 change (((pile (pair w))^^^(((pile (pair w))&&&guard)<<<64)).testBit i)=_
 rw [bitXor,bitShl,bitAnd,bitLt
  (small.trans_le (monoPow (by decide) (by omega: 960≤ i-64))),
  andF,andF,xorF,pile,pile,
  Tint.high _ (lim _) _ i (by omega),Tint.high _ (lim _) _ i (by omega)]
def lowNet:=both.take 6
def highNet:=(both.drop 6).map (fun p=> (p.1,p.2<<<1728))
def tag (k:N):=([0,5,22,27]:List N)[k]?.getD 0
def needed:=Slabs.blow (([31,47,55,59,61,62,63]:List N).foldl
 (fun m i=> m|||(((1<<<64)-1)<<<(64*i))) 0) 4096 7
def piece (w k:N):=((lowNet.foldl up w&&&needed)<<<(64*tag k))
def collect (f:N→N):=highNet.foldl up
  ((piece (f 0) 0^^^piece (f 1) 1)^^^(piece (f 2) 2^^^piece (f 3) 3))
def undo (m k:N):=needed&&&((m&&&cap)>>>(64*tag k))
def target (k j:N):=((1<<<64)-1)<<<(64*(rowAt j+tag k))
def raised (k j a:N): Mark :=
 let x:=lift highNet (target k j)
 let n:=x.1+64*tag a
 (n,(needed<<<n)&&&high x)
def expected (k j a:N): Mark :=
 let y:=lift (both.drop 6) (row j)
 (y.1+64*tag a,if k=a then y.2<<<(64*tag a) else 0)
theorem sep: ∀ k:Fin 4,∀ j:Fin 16,∀ a:Fin 4,
  undo (highNet.foldr back (target k j)) a =
   if k.val=a.val then (both.drop 6).foldr back (row j) else 0:= by
 intro k j a
 have e:=(by decide +kernel: ∀ k:Fin 4,∀ j:Fin 16,∀ a:Fin 4,
   clean (raised k j a)=clean (expected k j a)) k j a
 have h:=congrArg get e
 rw [clean_ok,clean_ok] at h
 have q (x: Mark) (n:N) :
   get (x.1+n,(needed<<<(x.1+n))&&&high x)=needed&&&((get x&&&cap)>>>n):= by
  change ((needed<<<(x.1+n))&&&high x)>>>(x.1+n)=_
  rw [shrAnd,shlShr,low]
 simp only [raised,expected,q,lift_ok] at h
 by_cases e: k.val=a.val
 ·rw [if_pos e] at h ⊢
  have r (x: Mark) (n:N): get (x.1+n,x.2<<<n)=get x:=down x n
  rw [r,lift_ok] at h
  exact h
 ·rw [if_neg e] at h ⊢
  simpa only [get,Nat.zero_shiftRight,undo] using h
theorem bump (w k m z:N) (hz: z<64) :
  dot (piece w k) m z=dot (lowNet.foldl up w) (undo m k) z:= by
 rw [piece,slide _ _ _ _ hz]
 simp only [dot,undo,andAssoc]
theorem no (w z:N): dot w 0 z=0:= by simp [dot,scalar]
theorem matchRow (f:N→N) (k j z:N) (hk: k<4) (hj: j<16) (hz: z<64) :
  dot (collect f) (target k j) z=dot (pair (f k)) (row j) z:= by
 have walk (x): pair x=(both.drop 6).foldl up (lowNet.foldl up x):= by
  rw [pair,lowNet,← List.foldl_append,List.take_append_drop]
 rw [collect,walk,pull _ _ _ _ hz,pull _ _ _ _ hz,ax,ax,ax]
 have q (a:N) (ha: a<4):=sep ⟨k,hk⟩ ⟨j,hj⟩ ⟨a,ha⟩
 dsimp only at q
 simp only [bump _ _ _ _ hz,q 0 (by decide),q 1 (by decide),q 2 (by decide),q 3 (by decide)]
 have aux: k=0 ∨ k=1 ∨ k=2 ∨ k=3:= by omega
 rcases aux with rfl|rfl|rfl|rfl<;>simp [no]
def shift (i:N):=(both[i]?.getD (0,0)).2
def early (w:N) :=
 let w:=bxorN w (shl w 64)
 let w:=bxorN w (shl (bandN w (shift 1)) 128)
 let w:=bxorN w (shl w 256)
 let w:=bxorN w (shl (bandN w (shift 3)) 512)
 let w:=bxorN w (shl w 1024)
 bandN (bxorN w (shl (bandN w (shift 5)) 2048)) needed
def post (i:N):=shl (shift i) 1728
def whole (f:N→N) :=
 let w:=bxorN (bxorN (early (f 0)) (shl (early (f 1)) 320))
  (bxorN (shl (early (f 2)) 1408) (shl (early (f 3)) 1728))
 let w:=bxorN w (shl w 4096)
 let w:=bxorN w (shl (bandN w (post 7)) 8192)
 let w:=bxorN w (shl (bandN w (post 8)) 16384)
 let w:=bxorN w (shl w 32768)
 let w:=bxorN w (shl (bandN w (post 10)) 65536)
 let w:=bxorN w (shl (bandN w (post 11)) 131072)
 bxorN w (shl (bandN w (post 12)) 262144)
theorem whole_eq (f:N→N): whole f=collect f:= by
 unfold collect piece
 rw [show 64*tag 0=0 by decide,Nat.shiftLeft_zero]
 rfl
open Turbo
def upEarly (w:N) :=
 let w:=bxorN w (shl w 64)
 let w:=bxorN w (shl (bandN w (upW 24 (shift 1))) 128)
 let w:=bxorN w (shl w 256)
 let w:=bxorN w (shl (bandN w (upW 24 (shift 3))) 512)
 let w:=bxorN w (shl w 1024)
 bandN (bxorN w (shl (bandN w (upW 24 (shift 5))) 2048)) (upW 24 needed)
theorem commuteLift {x n:N} :
  shl (upW 24 x) n=upW 24 (shl x n):= by
 change ((x<<<1536)<<<n)=(x<<<n)<<<1536
 rw [← Nat.shiftLeft_add,Nat.add_comm,Nat.shiftLeft_add]
abbrev W:=N × N × N
def wk (p: W):=p.2.2<<<(64*p.1)
def stepPass (p: W) (x:N) :=
 shl (shr (bandN x (wk p)) (64*p.1)) (64*p.2.1)
def pass:List W→N→N
 | [],_=> 0
 | p::ps,x=> bxorN (stepPass p x) (pass ps x)
def tr (l:List W) (m:N):=l.foldr (fun p y =>
 (((m&&&cap)>>>(64*p.2.1)<<<(64*p.1))&&&wk p)^^^y) 0
def ok (l:List W):=l.all fun p=> wk p&&&cap == wk p
theorem meet (w n m z:N): dot (w&&&n) m z=dot w (n&&&m) z:= by
 simp only [dot,andAssoc]
theorem via (l:List W) (x m z:N) (hz: z<64) (ho: ok l) :
  dot (pass l x) m z=dot x (tr l m) z:= by
 induction l with
 | nil=> simp [pass,tr,dot,scalar]
 | cons p l ih =>
  rw [ok,List.all_cons,Bool.and_eq_true,beq_iff_eq] at ho
  change dot ((((x&&&wk p)>>>(64*p.1))<<<(64*p.2.1))^^^pass l x) m z=dot x (_^^^tr l m) z
  rw [ax,ay,ih ho.2,slide _ _ _ _ hz]
  let b:=64*p.1
  let v:=(x&&&wk p)>>>b
  let r:=(m&&&cap)>>>(64*p.2.1)
  have e: v<<<b=x&&&wk p:= by
   apply eqBits
   intro i
   simp only [v,wk,bitShl,bitShr,bitAnd]
   by_cases h: i≥b
   ·simp [b] at h ⊢
    simp [h,Nat.add_sub_of_le h]
   ·simp [b] at h ⊢
    simp [Nat.not_le.mpr h]
  have d: v&&&p.2.2=v:= by
   simp only [v,wk,b,shrAnd,shlShr,andAssoc,Nat.and_self]
  have q:=slide v ((r<<<b)&&&wk p) p.1 z hz
  change dot (v<<<b) _ _=dot v (((_&&&wk p)&&&cap)>>>b) _ at q
  rw [e,andAssoc _ (wk p) cap,ho.1,shrAnd,shlShr,
   show wk p>>>b=p.2.2 from shlShr ..,Nat.and_comm r,← meet v,d,
   meet,Nat.and_left_comm (wk p),Nat.and_self] at q
  exact congrArg (· + dot x (tr l m) z) q.symm
def band (n:N):=(1<<<(64*n))-1
def marks (v:List N):=v.foldl (fun w i=> w|||(band 1<<<(64*i))) 0
def keep4:=upW 24 (Slabs.blow (marks [7,11,13,14,15]) 1024 9)
def keep6:=upW 24 (needed|||(needed<<<320))
def lo4 (w:N) :=
 let w:=bxorN w (shl w 64)
 let w:=bxorN w (shl (bandN w (upW 24 (shift 1))) 128)
 let w:=bxorN w (shl w 256)
 bxorN w (shl (bandN w (upW 24 (shift 3))) 512)
def lo6 (w m k:N) :=
 let w:=w^^^(w<<<1024)
 (w^^^((w&&&m)<<<2048))&&&k
def duo (x y:N):=lo6 ((lo4 x&&&keep4)^^^((lo4 y&&&keep4)<<<320)) (upW 29 (shift 5)) keep6
theorem duo_eq (a b:N): duo a b=upEarly a^^^(upEarly b<<<320):= by
 let m:=upW 24 (shift 5)
 let k:=upW 24 needed
 change duo a b=lo6 (lo4 a) m k^^^(lo6 (lo4 b) m k<<<320)
 unfold duo
 generalize lo4 a=x
 generalize lo4 b=y
 simp only [lo6,Nat.shiftLeft_xor_distrib,Nat.and_xor_distrib_right,Nat.shiftLeft_and_distrib,
  andAssoc,← Nat.shiftLeft_add]
 have e (a b c d i j l p:N) :
   (a^^^b^^^(c^^^d))^^^(i^^^j^^^(l^^^p)) =
   (a^^^c^^^(i^^^l))^^^(b^^^d^^^(j^^^p)):= by ac_rfl
 rw [e]
 have q (x y z t:N) (a: x=z) (b: y=t): x^^^y=z^^^t:= by rw [a,b]
 have h (x y z:N) (b: y=z): x&&&y=x&&&z:= by rw [b]
 apply q<;>apply q<;>apply q<;>apply h<;>dsimp only [m,k]<;>decide +kernel
def tags:=[5,27,49,71,0,22,44,66,88]
def mark8:=(([255,254,253,251,247,239,223,191,127]:List N).flatMap fun i=> [i,i+5,i+22,i+27])
def keep8:=upW 24 (Slabs.blow (marks mark8) 16384 5)
def half (a b c d:N) :=
 let w:=duo a b^^^((duo c d)<<<1408)
 let w:=w^^^(w<<<4096)
 w^^^((w&&&upW 24 (post 7))<<<8192)
def mix8 (a b c:N):=(a&&&keep8)^^^((b&&&keep8)<<<2816)^^^((c&&&keep8)<<<5632)
def high5 (o v:N) :=
 let w:=v^^^((v&&&upW o (post 8))<<<16384)
 let w:=w^^^(w<<<32768)
 let w:=w^^^((w&&&upW o (post 10))<<<65536)
 let w:=w^^^((w&&&upW o (post 11))<<<131072)
 w^^^((w&&&upW o (post 12))<<<262144)
theorem half_ok (f:N→N) :
  high5 24 (half (upW 24 (f 0)) (upW 24 (f 1)) (upW 24 (f 2)) (upW 24 (f 3))) =
   upW 24 (collect f):= by
 rw [← whole_eq]
 unfold half
 rw [duo_eq,duo_eq,Nat.shiftLeft_xor_distrib,← Nat.shiftLeft_add]
 have X (a b:N): upW 24 a^^^upW 24 b=upW 24 (a^^^b):=slide_x
 have A (a b:N): upW 24 a&&&upW 24 b=upW 24 (a&&&b):=slide_a
 have S (a n:N): upW 24 a<<<n=upW 24 (a<<<n):=commuteLift
 simp only [high5,upEarly,whole,early,slide_x,slide_a,commuteLift,X,A,S,Nat.reduceAdd]
 rfl
def to5 (o:N):List Mark :=
 [(256,upW o (post 8)),(512,0),(1024,upW o (post 10)),(2048,upW o (post 11)),(4096,upW o (post 12))]
theorem to5_eq (v:N): (to5 24).foldl up v=high5 24 v ∧ (to5 112).foldl up v=high5 112 v :=
 ⟨rfl,rfl⟩
def cell (j:N):=band 1<<<(64*j)
def at8 (k j:N):=cell (rowAt j+24+(tags[k]?.getD 0))
def at4 (k j:N):=cell (rowAt j+24+tag k)
def bank (n:N):=if n<8 then n%4/2 else 2
def track (n:N):=if n<8 then 2*(n%2)+(1-n/4) else 0
def choose (a b c k:N):=if k=0 then a else if k=1 then b else c
def from8 (n j i:N): Mark :=
 let x:=lift (to5 112) (at8 n j)
 let n:=x.1+2816*i
 (n,(keep8<<<n)&&&high x)
def from4 (n j i:N): Mark :=
 let v:=lift (to5 24) (at4 (track n) j)
 (v.1+2816*i,if bank n=i then v.2<<<(2816*i) else 0)
set_option maxHeartbeats 0 in
theorem portOK: ∀ n:Fin 9,∀ j:Fin 16,∀ i:Fin 3,
  clean (from8 n j i)=clean (from4 n j i):= by
 intro n
 fin_cases n<;>decide +kernel
theorem mergeOK (a b c n j z:N) (hn: n<9) (hj: j<16) (hz: z<64) :
  dot (high5 112 (mix8 a b c)) (at8 n j) z =
  dot (high5 24 (choose a b c (bank n))) (at4 (track n) j) z:= by
 rw [← (to5_eq _).2,← (to5_eq (choose a b c (bank n))).1,pull _ _ _ _ hz,pull _ _ _ _ hz]
 let m:=(to5 112).foldr back (at8 n j)
 let r:=(to5 24).foldr back (at4 (track n) j)
 have e (i:N) (hi: i<3) :
   keep8&&&((m&&&cap)>>>(2816*i))=if bank n=i then r else 0:= by
  have h:=congrArg get (portOK ⟨n,hn⟩ ⟨j,hj⟩ ⟨i,hi⟩)
  have q (x: Mark) (n:N) :
    get (x.1+n,(keep8<<<(x.1+n))&&&high x)=keep8&&&((get x&&&cap)>>>n):= by
   change ((keep8<<<(x.1+n))&&&high x)>>>(x.1+n)=_
   rw [shrAnd,shlShr,low]
  simp only [clean_ok,from8,from4,q,lift_ok] at h
  split
  ·rename_i u
   rw [if_pos u] at h
   exact h.trans ((down _ _).trans (lift_ok ..))
  ·rename_i u
   rw [if_neg u] at h
   exact h.trans (Nat.zero_shiftRight _)
 have t (x:N) (i:N) (hi: i<3) :
   dot ((x&&&keep8)<<<(2816*i)) m z =
   dot x (if bank n=i then r else 0) z:= by
  rw [← e _ hi,show 2816*i=64*(44*i) by omega,slide _ _ _ _ hz,meet]
 change dot (_^^^_) m z=dot _ r z
 rw [ax,ax,show a&&&keep8=(a&&&keep8)<<<(2816*0) by rfl,t a 0 (by decide),t b 1 (by decide),t c 2 (by decide)]
 rcases (show bank n=0 ∨ bank n=1 ∨ bank n=2 by unfold bank;split<;>omega) with h|h|h<;>simp [h,choose,dot,scalar]
def flap (a r x:N) :=
 let t:=(x^^^(x>>>(64*r)))&&&a
 x^^^t^^^(t<<<(64*r))
def backFlap (a r p:N) :=
 let t:=a&&&(p^^^((p&&&cap)>>>(64*r)))
 p^^^(t^^^tr [(r,0,a)] t)
theorem traced (x a r p z:N) (hz: z<64) (h: ok [(r,0,a)]) :
  dot (flap a r x) p z=dot x (backFlap a r p) z:= by
 let q:=a&&&(p^^^((p&&&cap)>>>(64*r)))
 have e: dot (x>>>(64*r)) q z=dot (pass [(r,0,a)] x) q z:= by
  change _=dot ((((x&&&(a<<<(64*r)))>>>(64*r))<<<0)^^^0) q z
  simp only [shrAnd,shlShr,Nat.shiftLeft_zero,
   Nat.mul_zero,Nat.xor_eq,Nat.xor_zero,meet,q,← andAssoc,Nat.and_self]
 unfold flap backFlap
 rw [ax,ax,slide _ _ _ _ hz,add_assoc,← ay,meet,ax,e,via _ _ _ _ hz h,ay,ay x q]
def tileM (i:N):=marks ((rangeL 128).filter fun j=> j.testBit i && !j.testBit (i+4))
def loc8:=(rangeL 8).map rowAt
def mask8x:=loc8.foldl (fun v i=> v|||(marks tags<<<(64*(i+24)))) 0
def frontNet:=(loc8.zipIdx.map fun p=> (p.1+176,16*p.2,band 9))++[(8239,98,marks [0,1,4,5])]
def tailNet:List W:=[(0,3,marks [5,27,49,71]),(0,96,marks [0,22,44,66,88]),(28,0,marks [9,31,53,75]),(0,65,marks [32,54,76,98,120]),(43,0,marks [10,32,54,76]),(0,50,marks [48,70,92,114,136]),(50,0,marks [11,33,55,77]),(0,43,marks [56,78,100,122,144]),(53,0,marks [12,34,56,78]),(0,40,marks [60,82,104,126,148]),(54,0,marks [13,35,57,79,14,36,58,80,15,37,59,81]),(0,39,marks [62,84,106,128,150,63,85,107,129,151,64,86,108,130,152])]
def cropNet:List W:=[(8151,0,band 153)]
def rise8:List Mark:=[(9,0),(21,0),(42,0),(84,0)]
def head8 (x:N) :=
 let w:=x&&&mask8x
 let w:=w^^^(w<<<576)
 let w:=w^^^(w<<<1344)
 let w:=w^^^(w<<<2688)
 let w:=w^^^(w<<<5376)
 flap (tileM 3) 120 (flap (tileM 2) 60 (flap (tileM 1) 30 (flap (tileM 0) 15 (pass frontNet w))))
def foot8 (x:N):=pass tailNet (pass cropNet x)
def back8 (m n:N) :=
 (mask8x&&&rise8.foldr back (tr frontNet (backFlap (tileM 0) 15
  (backFlap (tileM 1) 30 (backFlap (tileM 2) 60 (backFlap (tileM 3) 120 m))))))^^^tr cropNet (tr tailNet n)
theorem audited: ∀ k:Fin 9,∀ j:Fin 16,
  back8 (cell (16*k.val+j)) (cell (22*k.val+j))=at8 k j:= by decide +kernel
def bundle8 (x k:N) :=
 ((head8 x>>>(1024*k))^^^(foot8 x>>>(1408*k)))&&&(band 16)
theorem expose (w k j z:N) (hk: k<9) (hj: j<16) (hz: z<64) :
  scalar ((bundle8 w k).testBit (64*j+z)) =
  dot w (back8 (cell (16*k+j)) (cell (22*k+j))) z:= by
 rw [bundle8,bitAnd,band,pow2,bitMask,
  decT (by omega: 64*j+z<64*16),andT,bitXor,sxor,
  bitShr,bitShr,
  show 1024*k+(64*j+z)=64*(16*k+j)+z by omega,show 1408*k+(64*j+z)=64*(22*k+j)+z by omega,
  ← project _ (16*k+j) z (by omega) hz,← project _ (22*k+j) z (by omega) hz]
 let f:=rise8.foldl up (w&&&mask8x)
 change dot (flap (tileM 3) 120 (flap (tileM 2) 60 (flap (tileM 1) 30 (flap (tileM 0) 15 (pass frontNet f))))) _ _+dot _ _ _=_
 rw [traced _ _ _ _ _ hz (by decide +kernel),traced _ _ _ _ _ hz (by decide +kernel),traced _ _ _ _ _ hz (by decide +kernel),
  traced _ _ _ _ _ hz (by decide +kernel),via _ _ _ _ hz (by decide +kernel),foot8,
  via _ _ _ _ hz (by decide +kernel),via _ _ _ _ hz (by decide +kernel),back8,ay]
 dsimp only [f]
 rw [pull _ _ _ _ hz,meet]
 rfl
def take8 (x k:N):=fix (bundle8 x k)
def h4 (f:N→N) :=
 half (upW 24 (f 0)) (upW 24 (f 1)) (upW 24 (f 2)) (upW 24 (f 3))
theorem packedEq (f:N→N) (a b c n:N) (hn: n<9) (hc: choose a b c (bank n)=h4 f) :
  take8 (high5 112 (mix8 a b c)) n=packet (f (track n)):= by
 let y:=high5 112 (mix8 a b c)
 let k:=track n
 have hk: k<4:=by unfold k track;split<;>omega
 rw [take8,← fixed]
 congr 1
 apply eqBits
 intro i
 by_cases h: i<1024
 ·obtain ⟨j,z,hj,hz,rfl⟩: ∃ j z:N,j<16 ∧ z<64 ∧ i=64*j+z :=
   ⟨i/64,i%64,by omega,by omega,(divMod i 64).symm⟩
  have L:=(by decide +kernel: ∀ k:Fin 4,∀ j:Fin 16,rowAt j+24+tag k<8304)
   ⟨k,hk⟩ ⟨j,hj⟩
  have r:=audited ⟨n,hn⟩ ⟨j,hj⟩
  dsimp only at r L
  apply (by decide: ∀ a b:Bool,scalar a=scalar b→a=b)
  have e:=mergeOK a b c n j z hn hj hz
  rw [hc] at e
  change scalar ((bundle8 y n).testBit _)=scalar ((pile (pair (f k))).testBit _)
  rw [expose _ _ _ _ hn hj hz,r,e,h4,half_ok,at4,cell,band,
   show 64*1=64 by decide,project _ _ _ L hz,read _ _ _ hj hz,← matchRow _ _ _ _ hk hj hz,
   target,project _ _ _ (by omega) hz]
  change scalar (((collect f)<<<1536).testBit _)=_
  rw [bitShl,decT (by omega: 64*(rowAt j+24+tag k)+z≥1536),
   tAnd,show 64*(rowAt j+24+tag k)+z-1536=64*(rowAt j+tag k)+z by omega]
 ·change (bundle8 y n).testBit i=(pile (pair (f k))).testBit i
  rw [bundle8,bitAnd,band,pow2,bitMask,
   decF (by omega: ¬i<64*16),andF,pile,Tint.high _ (lim _) _ _ (by omega)]
end Axis
end
section
namespace Tint
open Dense GridW
open FullCube Blocks Ripple Slabs
theorem linearTransform (x y:N) :
  transform (x^^^y)=transform x^^^transform y:= by
 unfold transform
 generalize fins 13=t
 induction t generalizing x y with
 | nil=> rfl
 | cons a t ih =>
  have e: stepQ 64 13 a.val (x^^^y) =
    stepQ 64 13 a.val x^^^stepQ 64 13 a.val y:= by
   simp only [stepQ,Nat.shiftLeft_xor_distrib,Nat.and_xor_distrib_right]
   ac_rfl
  rw [foldCons,foldCons,foldCons,e,ih]
theorem keep_flip (w:N): Brisk.read16 (flip true w)=Brisk.read16 w:= by
 have z: ∀ i:Fin 16,grab ones i.val=0:= by decide +kernel
 have v (i:N) (hi: i<16): grab (w^^^ones) i=grab w i:= by
  have h:=z ⟨i,hi⟩
  change grab ones i=0 at h
  rw [grab,clipField,mask_eq] at h
  rw [grab,grab,clipField,clipField,mask_eq,mask_eq,linearTransform]
  let m:=shl (Nat.sub (shl 1 (64*1)) 1) (64*rowAt i)
  change (((transform w^^^transform ones)&&&m)>>>(64*rowAt i))=_
  change (transform ones&&&m)>>>(64*rowAt i)=0 at h
  rw [Nat.and_xor_distrib_right,shrXor]
  rw [h,Nat.xor_zero]
  rfl
 have v' (f g:N→N) (d:N) (e: ∀ i<d,f i=g i) :
   packN f 64 d=packN g 64 d:= by
  induction d generalizing f g with
  | zero=> rfl
  | succ d ih =>
   rw [packN,packN,e 0 (by omega)]
   rw [ih (fun i=>f (i+1)) (fun i=>g (i+1)) (fun i hi=>e (i+1) (by omega))]
 rw [Brisk.read16,keep,keep,packet,packet]
 rw [show flip true w=w^^^ones from rfl,v' _ _ 16 v]
theorem skipTint (x:Vec): Brisk.squash x=Brisk.squash (tint x):= by
 simp only [Brisk.squash,Brisk.layout,tint,keep_flip]
 rfl
end Tint
end
namespace Bundle
open Dense Blocks Axis Turbo
def pick (a b c d:N):N→N
 | 0=> a
 | 1=> b
 | 2=> c
 | _=> d
def take (x k:N):=take8 x k&&&((1<<<1024)-1)
def oct (a b c d e f g h i:N) :=
 let x:=high5 112 (mix8 (half e a f b) (half g c h d) (half i (upW 24 0) (upW 24 0) (upW 24 0)))
 (take x 0,take x 1,take x 2,take x 3,take x 4,take x 5,take x 6,take x 7,take x 8)
theorem oct_eq (a b c d e f g h i:N) :
  oct (upW 24 a) (upW 24 b) (upW 24 c) (upW 24 d) (upW 24 e) (upW 24 f) (upW 24 g) (upW 24 h) (upW 24 i)=(keep a,keep b,keep c,keep d,keep e,keep f,keep g,keep h,keep i):= by
 let u:=pick e a f b
 let v:=pick g c h d
 let w:=pick i 0 0 0
 let x:=high5 112 (mix8 (h4 u) (h4 v) (h4 w))
 have q:=fun f=>packedEq f (h4 u) (h4 v) (h4 w)
 have t: take8 x 0=Ripple.packet a ∧ take8 x 1=Ripple.packet b ∧
   take8 x 2=Ripple.packet c ∧ take8 x 3=Ripple.packet d ∧
   take8 x 4=Ripple.packet e ∧ take8 x 5=Ripple.packet f ∧
   take8 x 6=Ripple.packet g ∧ take8 x 7=Ripple.packet h ∧ take8 x 8=Ripple.packet i :=
  ⟨q u 0 (by decide) rfl,q u 1 (by decide) rfl,q v 2 (by decide) rfl,q v 3 (by decide) rfl,q u 4 (by decide) rfl,q u 5 (by decide) rfl,q v 6 (by decide) rfl,q v 7 (by decide) rfl,q w 8 (by decide) rfl⟩
 change (take x 0,take x 1,take x 2,take x 3,take x 4,take x 5,take x 6,take x 7,take x 8)=_
 obtain ⟨q0,q1,q2,q3,q4,q5,q6,q7,q8⟩:=t
 simp only [take,q0,q1,q2,q3,q4,q5,q6,q7,q8,keep]
def upPack (x:Vec) :=
 let r0:=oct l% x 0 l% x 1 l% x 2 l% x 3 l% x 4 l% x 5 l% x 6 l% x 7 l% x 24
 let r1:=oct l% x 8 l% x 9 l% x 10 l% x 11 l% x 12 l% x 13 l% x 14 l% x 15 (upW 24 0)
 let r2:=oct l% x 16 l% x 17 l% x 18 l% x 19 l% x 20 l% x 21 l% x 22 l% x 23 (upW 24 0)
 [(r0.1|||((r0.2.1|||((r0.2.2.1|||((r0.2.2.2.1|||((r0.2.2.2.2.1|||((r0.2.2.2.2.2.1|||((r0.2.2.2.2.2.2.1|||((r0.2.2.2.2.2.2.2.1|||((r1.1|||((r1.2.1|||((r1.2.2.1|||((r1.2.2.2.1|||((r1.2.2.2.2.1|||(0<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024)),
  (r1.2.2.2.2.2.1|||((r1.2.2.2.2.2.2.1|||((r1.2.2.2.2.2.2.2.1|||((r2.1|||((r2.2.1|||((r2.2.2.1|||((r2.2.2.2.1|||((r2.2.2.2.2.1|||((r2.2.2.2.2.2.1|||((r2.2.2.2.2.2.2.1|||((r2.2.2.2.2.2.2.2.1|||((r0.2.2.2.2.2.2.2.2|||((0|||(0<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))<<<1024))]
end Bundle
namespace Travel
open GridW Dense Blocks Tint Tile Turbo
local infixl:33 " +++ " => bxorN
abbrev K (α:Type):=N→N→N→N→N→N→N→N→N→N→N→N→N→N→N→N→N→N→N→N→N→N→N→N→N→α
def send {α:Type} (v:Vec) (f: K α):=f (v.1) (v.2.1) (v.2.2.1) l% v 3 l% v 4 l% v 5 l% v 6 l% v 7 l% v 8 l% v 9 l% v 10 l% v 11 l% v 12 l% v 13 l% v 14 l% v 15 l% v 16 l% v 17 l% v 18 l% v 19 l% v 20 l% v 21 l% v 22 l% v 23 l% v 24
def upVec (k:N) (v:Vec):Vec :=
 (upW k (v.1),upW k (v.2.1),upW k (v.2.2.1),upW k l% v 3,upW k l% v 4,upW k l% v 5,upW k l% v 6,upW k l% v 7,upW k l% v 8,upW k l% v 9,upW k l% v 10,upW k l% v 11,upW k l% v 12,upW k l% v 13,upW k l% v 14,upW k l% v 15,upW k l% v 16,upW k l% v 17,upW k l% v 18,upW k l% v 19,upW k l% v 20,upW k l% v 21,upW k l% v 22,upW k l% v 23,upW k l% v 24)
def finish: K (List N):= fun g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24=> Bundle.upPack (g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23,g24)
def advance {α:Type} (k rc:N) (f: K α): K α:= fun g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 =>
 let c0:=g0+++g5+++g10+++g15+++g20
 let c1:=g1+++g6+++g11+++g16+++g21
 let c2:=g2+++g7+++g12+++g17+++g22
 let c3:=g3+++g8+++g13+++g18+++g23
 let c4:=g4+++g9+++g14+++g19+++g24
 let d0:=c4+++turn c1 (wide 9223372036854775807) 63
 let d1:=c0+++turn c2 (wide 9223372036854775807) 63
 let d2:=c1+++turn c3 (wide 9223372036854775807) 63
 let d3:=c2+++turn c4 (wide 9223372036854775807) 63
 let d4:=c3+++turn c0 (wide 9223372036854775807) 63
 let s0:=shl (g0+++d0) 64
 let s1:=rise (g6+++d1) (wide 1048575) 44
 let s2:=rise (g12+++d2) (wide 2097151) 43
 let s3:=rise (g18+++d3) (wide 8796093022207) 21
 let s4:=rise (g24+++d4) (wide 1125899906842623) 14
 let s5:=rise (g3+++d3) (wide 68719476735) 28
 let s6:=rise (g9+++d4) (wide 17592186044415) 20
 let s7:=rise (g10+++d0) (wide 2305843009213693951) 3
 let s8:=rise (g16+++d1) (wide 524287) 45
 let s9:=rise (g22+++d2) (wide 7) 61
 let s10:=rise (g1+++d1) (wide 9223372036854775807) 1
 let s11:=rise (g7+++d2) (wide 288230376151711743) 6
 let s12:=rise (g13+++d3) (wide 549755813887) 25
 let s13:=rise (g19+++d4) (wide 72057594037927935) 8
 let s14:=rise (g20+++d0) (wide 70368744177663) 18
 let s15:=rise (g4+++d4) (wide 137438953471) 27
 let s16:=rise (g5+++d0) (wide 268435455) 36
 let s17:=rise (g11+++d1) (wide 18014398509481983) 10
 let s18:=rise (g17+++d2) (wide 562949953421311) 15
 let s19:=rise (g23+++d3) (wide 255) 56
 let s20:=rise (g2+++d2) (wide 3) 62
 let s21:=rise (g8+++d3) (wide 511) 55
 let s22:=rise (g14+++d4) (wide 33554431) 39
 let s23:=rise (g15+++d0) (wide 8388607) 41
 let s24:=rise (g21+++d1) (wide 4611686018427387903) 2
 f (s0+++(bandN s1 s2)+++(upW (k+1) rc)) (s1+++(bandN (bxorN s2 (upW (k+1) ones)) s3)) (s2+++(borN s3 s4)) (s3+++(bandN s4 s0)) (s4+++(borN s0 s1)) (s5+++(bandN s6 s7)) (s6+++(borN s7 s8)) (s7+++(bandN s8 (bxorN s9 (upW (k+1) ones)))) (s8+++(bandN s9 (bxorN s5 (upW (k+1) ones)))) (s9+++(borN (bxorN s5 (upW (k+1) ones)) s6)) (s10+++(borN s11 s12)) (s11+++(bandN s12 s13)) (s12+++(borN s13 s14)) (s13+++(bandN s14 s10)) (s14+++(borN s10 (bxorN s11 (upW (k+1) ones)))) (s15+++(borN s16 s17)) (s16+++(bandN s17 s18)) (s17+++(borN s18 s19)) (s18+++(borN (bxorN s19 (upW (k+1) ones)) s15)) (s19+++(bandN s15 s16)) (s20+++(borN s21 s22)) (s21+++(borN (bxorN s22 (upW (k+1) ones)) s23)) (s22+++(bandN s23 s24)) (s23+++(borN s24 s20)) (s24+++(bandN s20 s21))
def collect: K Vec:= fun g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24=> (g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23,g24)
def jobs (k:N) (g:Vec) (rc:N):Vec:=send g (advance k rc collect)
theorem handoff (k:N) (v:Vec) (rc:N) (f: K (List N)) :
  send v (advance k rc f)=send (jobs k v rc) f:= by rfl
def walk:N→List N→K (List N)
 | _,[]=> finish
 | k,rc::l=> advance k rc (walk (k+1) l)
def r3:=filled 9223372034707259391
def r4:=filled 18446744073709518708
def r5:=filled 18446744071562067966
def r6:=filled 9223372034707259262
def r7:=filled 9223372036854743030
def r8:=filled 18446744073709551477
def r9:=filled 18446744073709551479
def r10:=filled 18446744071562035190
def r11:=filled 18446744071562067957
def r12:=filled 18446744071562035060
def r13:=filled 9223372036854775668
def r14:=filled 9223372036854742902
def r15:=filled 9223372036854743036
def r16:=filled 9223372036854743037
def r17:=filled 9223372036854775679
def r18:=filled 18446744073709518837
def r19:=filled 9223372034707292149
def r20:=filled 9223372034707259262
def r21:=filled 9223372036854742911
def r22:=filled 18446744071562067966
def r23:=filled 9223372034707259383
def chartLast {α:Type} (k rc:N) (f: K α): K α:= fun s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 =>
 f (s0+++(bandN s1 s2)+++(upW (k+1) rc)) (s1+++(bandN (bxorN s2 (upW (k+1) ones)) s3)) (s2+++(borN s3 s4)) (s3+++(bandN s4 s0)) (s4+++(borN s0 s1)) (s5+++(bandN s6 s7)) (s6+++(borN s7 s8)) (s7+++(bandN s8 (bxorN s9 (upW (k+1) ones)))) (s8+++(bandN s9 (bxorN s5 (upW (k+1) ones)))) (s9+++(borN (bxorN s5 (upW (k+1) ones)) s6)) (s10+++(borN s11 s12)) (s11+++(bandN s12 s13)) (s12+++(borN s13 s14)) (s13+++(bandN s14 s10)) (s14+++(borN s10 (bxorN s11 (upW (k+1) ones)))) (s15+++(borN s16 s17)) (s16+++(bandN s17 s18)) (s17+++(borN s18 s19)) (s18+++(borN (bxorN s19 (upW (k+1) ones)) s15)) (s19+++(bandN s15 s16)) (s20+++(borN s21 s22)) (s21+++(borN (bxorN s22 (upW (k+1) ones)) s23)) (s22+++(bandN s23 s24)) (s23+++(borN s24 s20)) (s24+++(bandN s20 s21))
def seq:=[r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23]
abbrev Tail:=K (List N)
def flow (advance:N→N→Tail→Tail) (finish: Tail):=(chartLast 3 r3 (advance 4 r4 (advance 5 r5 (advance 6 r6 (advance 7 r7 (advance 8 r8 (advance 9 r9 (advance 10 r10 (advance 11 r11 (advance 12 r12 (advance 13 r13 (advance 14 r14 (advance 15 r15 (advance 16 r16 (advance 17 r17 (advance 18 r18 (advance 19 r19 (advance 20 r20 (advance 21 r21 (advance 22 r22 (advance 23 r23 finish)))))))))))))))))))))
def chain:=flow advance finish
set_option exponentiation.threshold 525824
theorem word_add (a b:N) :
  Chart.word (a^^^b)=Chart.plus (Chart.word a) (Chart.word b):= by
 ext j hj
 simp [Chart.word,Chart.plus,shrXor,BitVec.ofNat_xor]
def stripe (t:N):List N→N→N
 | [],_=> 0
 | d::ds,k=> bxorN (Nat.mul d (bandN 1 (shr t k))) (stripe t ds (k+1))
theorem stripe_ok (t:N) (l:List N) (k:N) :
  Chart.word (stripe t l k)=Chart.sumd (l.map Chart.word) (t>>>k):= by
 induction l generalizing k with
 | nil =>
  rw [List.map_nil,Chart.sumd,stripe]
  ext j hj
  simp [Chart.word,Chart.zero]
 | cons d ds ih =>
  rw [stripe,mapCons,Chart.sumd,Nat.xor_eq,Nat.mul_eq,Nat.land_eq,
   Nat.shiftRight_eq,Nat.and_comm,Nat.and_one_is_mod,Nat.testBit_zero,
   ←shrAdd]
  by_cases h: (t>>>k) % 2=1
  ·rw [if_pos (decT h),h,Nat.mul_one,word_add,ih]
  ·rw [if_neg (by simp [h]),Nat.mod_two_not_eq_one.mp h,Nat.mul_zero,Nat.zero_xor,ih]
def wideHigh (t:N):=bxorN Chart.cached.1 (stripe t (Chart.cached.2.drop 13) 0)
theorem upper_ok (t:N): Chart.word (wideHigh t)=GridW.high t:= by
 rw [wideHigh,Nat.xor_eq,word_add,stripe_ok]
 rfl
open Bound24
theorem sl (a b:N): shl a b=a<<<b:=rfl
theorem push (a b c e k:N) (h: a < 2^k) (j: b < 2^k):
 (a|||c<<<k)^^^(b|||e<<<k)=(a^^^b)|||(c^^^e)<<<k:= by
 apply eqBits
 intro i
 simp only [bitXor,bitOr,bitShl]
 by_cases g: k ≤ i
 ·simp [g,bitLt (h.trans_le (monoPow (by decide: 0<2) g)),bitLt (j.trans_le (monoPow (by decide: 0<2) g))]
 ·simp [g]
def ex (w m a:N) :=
 borN a (shl (bxorN a (Nat.mul m (shl (Nat.div (Nat.sub (shl 1 w) 1) full64) 256))) w)
def jr (s:N) (i: Fin 25) (lo: List State): List State→N
 | []=>upW 4 (rampRev i lo ^^^ s*spread 1 lo.length)
 | d::ds=>
   let a:=jr s i lo ds
   let k:=ds.length+lo.length
   a|||((a^^^upW 4 (spread d[i.val].toNat k))<<<(64*2^k))
theorem jr_eq (s:N) (h: s<2^64) (i: Fin 25) (lo ds: List State):
 jr s i lo ds=upW 4 (rampRev i (ds++lo)^^^spread s (ds++lo).length):= by
 induction ds with
 | nil=>simp only [jr,copies s _ h,List.nil_append]
 | cons d ds ih=>
  simp only [jr,List.cons_append,List.length_cons,ih,rampRev,rampStep,spread,Nat.lor_eq,List.length_append,sl]
  have g:=ramp_lt i (ds++lo)
  rw [List.length_append] at g
  rw [push _ _ _ _ _ g (spread_lt h _),Nat.xor_right_comm _ (spread _ _) (spread s _)]
  simp only [upW,sl,← Nat.shiftLeft_add,Nat.add_comm (64*4),Nat.shiftLeft_or_distrib,Nat.shiftLeft_xor_distrib]
def feed (t:N) (i:Fin 25) (b:Bool):=
 let s:=bandN full64 (shr (wideHigh t) (64*i.val))
 jr (bxorN s (if b then full64 else 0)) i ((Chart.atChi.ds.take 13).reverse.drop 7) ((Chart.atChi.ds.take 13).reverse.take 7)
theorem feed_eq (t:N) (i:Fin 25) (b:Bool):
 feed t i b=upW 4 (Tint.flip b (entry t i)):= by
 let h:=(GridW.high t)[i.val].toNat
 have a: full64&&&(wideHigh t>>>(64*i.val))=h:= by
  dsimp [h]
  rw [←upper_ok,Nat.and_comm,show full64=2^64-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  simp only [Chart.word,getFn,BitVec.toNat_ofNat]
 have lt: h < 2^64:=(GridW.high t)[i.val].isLt
 have e (x y:N) (hx: x<2^64) (hy: y<2^64) (n:N):
     spread (x^^^y) n=spread x n^^^spread y n:= by
  induction n with
  | zero=>rfl
  | succ n ih=>
   simp only [spread,Nat.lor_eq,sl,ih]
   rw [push _ _ _ _ _ (spread_lt hx _) (spread_lt hy _)]
 unfold feed
 change jr ((full64&&&(wideHigh t>>>(64*i.val)))^^^(if b then full64 else 0)) i _ _=_
 rw [a]
 cases b
 ·rw [if_neg (by decide: false≠true),Nat.xor_zero,jr_eq h lt,List.take_append_drop,List.length_reverse,lowLength]
  rfl
 ·rw [if_pos rfl,jr_eq _ (Nat.xor_lt_two_pow lt (by decide)),List.take_append_drop,List.length_reverse,lowLength,
     e _ _ lt (by decide),show spread full64 13=ones by decide +kernel,←Nat.xor_assoc]
  rfl
def emitTo (f: Tail) (t:N):List N:=f
  (feed t 0 false) (feed t 1 true) (feed t 2 false) (feed t 3 false) (feed t 4 true) (feed t 5 true) (feed t 6 true) (feed t 7 false) (feed t 8 true) (feed t 9 true) (feed t 10 false) (feed t 11 false) (feed t 12 true) (feed t 13 false) (feed t 14 true) (feed t 15 true) (feed t 16 false) (feed t 17 true) (feed t 18 false) (feed t 19 true) (feed t 20 true) (feed t 21 false) (feed t 22 true) (feed t 23 true) (feed t 24 false)
def emit:=emitTo chain
theorem to_eq (f: Tail) (t:N): emitTo f t=send (upVec 4 (pre (Dense.start t))) f:= by
 simp only [emitTo,feed_eq,send,upVec,pre,Dense.start]
theorem emit_eq (t:N): emit t=send (upVec 4 (pre (Dense.start t))) chain:=to_eq chain t
theorem order: seq=Chart.tailRC.map quickRC:= by decide +kernel
theorem chain_eq: chain=chartLast 3 r3 (walk 4 seq):= by
 simp only [walk,seq,chain,flow,Nat.reduceAdd]
theorem firstShift (u:Vec) (rc:N) (f: K (List N)) :
  send (upVec 4 u) (chartLast 3 (Tint.flip true rc) f) =
  send (upVec 4 (back u rc)) f:= by
 simp only [send,upVec,chartLast,back,Tint.flip,pair,slide_x,slide_a,slide_o,
  ite_true,ite_false,neFT,Nat.reduceAdd]
 rfl
theorem begin_eq (t:N) (f: K (List N)) :
  send (upVec 4 (pre (Dense.start t))) (chartLast 3 r3 f) =
  send (upVec 4 (tint (Dense.first t))) f:= by
 have e: r3=Tint.flip true (rcWord Chart.firstK):= by decide +kernel
 rw [e,firstShift,chiFirst]
theorem intact {g:Vec} (hg: tight g) (k:N) (hk: k<24) (rc:N) :
  jobs k (upVec k g) rc=upVec (k+1) (active g rc):= by
 rcases hg with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
 have h: k≤24:=Nat.le_of_lt hk
 simp (disch:=repeat first | assumption | apply clean_x | apply clean_r | decide) only
  [jobs,send,advance,collect,upVec,active,slide_x,slide_a,slide_o,plain_ok,turn_ok,rise_ok]
theorem bounded (g:Vec) (rc:N) (h: clean rc): tight (active g rc):= by
 simp only [tight,active]
 repeat' first | exact h | apply And.intro | apply clean_r | exact clean_1 | apply clean_x | apply clean_o | apply clean_a
def lim (rc:N):=decide (rc<2^524288)
theorem limit (rc:N) (h: lim rc): clean rc :=
 clean_lt (of_decide_eq_true h)
theorem endLift (v:Vec): send (upVec 24 v) finish=Brisk.squash (tint v):= by
 have e (w:Vec): send w finish=Bundle.upPack w:=rfl
 rw [e]
 rw [← Tint.skipTint]
 have z: Blocks.keep 0=0:= by decide +kernel
 simp only [upVec,Bundle.upPack,Bundle.oct_eq,Brisk.squash,Brisk.layout,Brisk.read16,id_eq,z]
theorem matchFold (l:List N) (ok: l.all lim) (k:N) (n: k+l.length=24)
  (v:Vec) (hv: tight v) :
  send (upVec k v) (walk k l)=Brisk.squash (tint (l.foldl active v)):= by
 induction l generalizing k v with
 | nil =>
  simp only [List.length_nil,Nat.add_zero] at n
  subst k
  rw [walk,endLift,List.foldl_nil]
 | cons rc l ih =>
  simp only [List.all_cons,Bool.and_eq_true] at ok
  rw [List.length_cons] at n
  rw [walk,handoff,intact hv k (by omega),foldCons]
  exact ih ok.2 (k+1) (by omega) _ (bounded _ _ (limit _ ok.1))
theorem correct (t:N): emit t=compress t:= by
 have ok: seq.all lim:= by decide +kernel
 rw [emit_eq,chain_eq,begin_eq,matchFold _ ok 4 (by decide) _ (tight0 t),order,checkRC]
 exact squeezed_eq t
end Travel
end
-- Forge
section
set_option exponentiation.threshold 525824
namespace Staged
open Travel
def mask1:N:=(Slabs.blow (shl (Nat.sub (shl 1 64) 1) 64) 256 11)
def mask3:N:=(Slabs.blow (shl (Nat.sub (shl 1 256) 1) 256) 1024 9)
def mask5:N:=(Slabs.blow (shl (Nat.sub (shl 1 1024) 1) 1024) 4096 7)
def mask7:N:=(shl (Slabs.blow (shl (Nat.sub (shl 1 4096) 1) 4096) 16384 5) 1728)
def mask8:N:=(shl (Slabs.blow (Nat.sub (shl 1 16384) 1) 32768 4) 1728)
def mask10:N:=(shl (Slabs.blow (shl (Nat.sub (shl 1 32768) 1) 32768) 131072 2) 1728)
def mask11:N:=(shl (Slabs.blow (Nat.sub (shl 1 131072) 1) 262144 1) 1728)
def mask12:N:=(shl (Slabs.blow (Nat.sub (shl 1 262144) 1) 524288 0) 1728)
def lastFlip:N:=(let w:N:=full64; (w<<<256)|||(w<<<448)|||(w<<<576)|||(w<<<704)|||(w<<<832))
def lowKeep:N:=Slabs.blow (let w:N:=full64; (w<<<1984)|||(w<<<3008)|||(w<<<3520)|||(w<<<3776)|||(w<<<3904)|||(w<<<3968)|||(w<<<4032)) 4096 7
def spread:=borN Tile.unit64 (shl Tile.unit64 1536)
open Lean Elab Command Meta
elab "compact_rounds" : command => do
  let ns ← getCurrNamespace
  let inlineNames:List Name:=[``Turbo.turn,``Turbo.rise,``Turbo.upW,``Bundle.upPack,``Bundle.oct,``Bundle.take,
    ``Axis.take8,``Axis.bundle8,``Axis.high5,``Axis.mix8,``Axis.half,``Axis.duo,``Axis.lo6,``Axis.lo4,``Axis.head8,
    ``Axis.foot8,``Axis.flap,``Axis.fix,``Ripple.clipField]
  for (fromN,toN) in [(``emitTo,`input),(``Travel.advance,`jump),(``Travel.finish,`out)] do
   liftTermElabM do
    let src ← getConstInfo fromN
    let f ← lambdaTelescope src.value! fun vs body=>do
     let f ← Lean.Core.transform body (pre:= fun t=> do
      if t.isAppOfArity ``Axis.shift 1 then
        if let some i ← getNatValue? t.appArg! then
          if i == 1 then return .done (mkConst ``mask1)
          if i == 3 then return .done (mkConst ``mask3)
          if i == 5 then return .done (mkConst ``mask5)
      if t.isAppOfArity ``Axis.post 1 then
        if let some i ← getNatValue? t.appArg! then
          if i == 7 then return .done (mkConst ``mask7)
          if i == 8 then return .done (mkConst ``mask8)
          if i == 10 then return .done (mkConst ``mask10)
          if i == 11 then return .done (mkConst ``mask11)
          if i == 12 then return .done (mkConst ``mask12)
      let bx (n: Name):=mkApp2 (mkConst n)
      let rec integer (m:N) (fuel:N): Expr :=
        match fuel with
        | 0=> mkRawNatLit m
        | n+1=> if m<(1<<<3840) then mkRawNatLit m else
          bx ``borN (mkRawNatLit (m % (1<<<3840))) (bx ``Nat.shiftLeft (integer (m>>>3840) n) (mkRawNatLit 3840))
      let r8 (i:N):=mkRawNatLit i
      let pack8 (i:N):=integer i 5
      let blow8 (m n j:N):=bx ``Nat.shiftLeft
        (mkApp3 (mkConst ``Slabs.blow) (pack8 m) (r8 n) (r8 j)) (r8 1536)
      if t.isConstOf ``Axis.keep4 then return .done (blow8 (Axis.marks [7,11,13,14,15]) 1024 9)
      if t.isConstOf ``Axis.keep6 then return .done (blow8 (Axis.marks [31,47,55,59,61,62,63,36,52,60,64,66,67,68]) 4096 7)
      if t.isConstOf ``Axis.keep8 then return .done (blow8 (Axis.marks Axis.mark8) 16384 5)
      if t.isConstOf ``Axis.mask8x then
        let block:=pack8 (Axis.marks Axis.tags)
        let mut m:=r8 0
        for i in Axis.loc8 do
          m:=bx ``borN m (bx ``Nat.shiftLeft block (r8 (64*(i+24))))
        return .done m
      if t.isAppOfArity ``Axis.tileM 1 then
        if let some i ← getNatValue? t.appArg! then return .done (pack8 (Axis.tileM i))
      if t.isAppOfArity ``Axis.band 1 then
        if let some i ← getNatValue? t.appArg! then return .done (pack8 (Axis.band i))
      if t.isAppOfArity ``Axis.pass 2 then
        let some l:=[(``Axis.frontNet,Axis.frontNet),
          (``Axis.tailNet,Axis.tailNet),(``Axis.cropNet,Axis.cropNet)].lookup (t.appFn!.appArg!.constName?.getD .anonymous)
          | throwError "unknown pass"
        let b:=bx
        let sh (n: Name) (x: Expr) (i:N):=b n x (mkRawNatLit (64*i))
        let mut v:=mkRawNatLit 0
        for (i,j,m) in l.reverse do
          let r:=b ``bandN t.appArg! (sh ``Nat.shiftLeft (integer m 4) i)
          v:=b ``bxorN (sh ``Nat.shiftLeft (sh ``Nat.shiftRight r i) j) v
        return .visit v
      if t.isConstOf ``Axis.guard then return .done (mkConst ``lastFlip)
      if t.isConstOf ``Axis.needed then return .done (mkConst ``lowKeep)
      if t.isAppOfArity ``Travel.feed 3 then
        let a:=t.getAppArgs
        let some i := (← Meta.whnf (mkApp2 (mkConst ``Fin.val) (mkRawNatLit 25) a[1]!)).rawNatLit? | throwError "index"
        let b (n: Name):=mkApp2 (mkConst n)
        let u:=full64
        let r:=mkRawNatLit
        let mut h:=r 0
        for (z,j) in (Chart.cached.2.drop 13).zipIdx.reverse do
          h:=b ``bxorN (b ``Nat.mul (r z) (b ``bandN (r 1) (b ``Nat.shiftRight a[0]! (r j)))) h
        let k:=b ``bxorN (r Chart.cached.1) h
        h:=b ``bandN (r u) (b ``Nat.shiftRight k (r (64*i)))
        h:=b ``bxorN h (r (if a[2]!.isConstOf ``Bool.true then u else 0))
        let mut y:=0
        let mut x:=r 0
        let mut w:=64
        for z in Chart.cached.2.take 13 do
          let m:=(z>>>(64*i))&&&u
          if w<4096 then
            y:=y|||((y^^^(m*(((1<<<w)-1)/u)))<<<w)
          else
            if w==4096 then
              x:=b ``Nat.shiftLeft (b ``bxorN (r y) (b ``Nat.mul h (r (((1<<<w)-1)/u)))) (r 256)
            x:=mkApp3 (mkConst ``Travel.ex) (r w) (r m) x
          w:=2*w
        return .done x
      if t.isAppOfArity ``Nat.shiftLeft 2 && !t.hasFVar && !t.hasLooseBVars then
        if (← Meta.whnf t.appFn!.appArg!).rawNatLit? == some 1 then
          if let some n:=(← Meta.whnf t.appArg!).rawNatLit? then
            if n<64 then return .done (mkRawNatLit (1<<<n))
      if t.isAppOfArity ``Turbo.wide 1 then
        return .done (mkApp2 (mkConst ``Nat.mul) t.appArg! (mkConst ``spread))
      if t.isAppOfArity ``OfNat.ofNat 3&&t.getAppArgs[0]!.isConstOf ``Nat then
        return .done t.getAppArgs[1]!
      if !t.hasFVar && !t.hasLooseBVars&&t.isApp && [``HMul.hMul,``HAdd.hAdd,``HSub.hSub,``Nat.mul,``Nat.add,``Nat.sub].contains (t.getAppFn.constName?.getD .anonymous) then
        if let some i:=(← Meta.whnf t).rawNatLit? then
          if i<1000000 then return .done (mkRawNatLit i)
      if t.isApp then
        for (n,k) in [(``HXor.hXor,``bxorN),(``HOr.hOr,``borN),(``HAnd.hAnd,``bandN),(``HShiftLeft.hShiftLeft,``Nat.shiftLeft),(``HShiftRight.hShiftRight,``Nat.shiftRight)] do
          if t.isAppOfArity n 6&&t.getAppArgs[0]!.isConstOf ``Nat then
            return .visit (mkApp2 (mkConst k) t.appFn!.appArg! t.appArg!)
      if t.isLet then return .visit (t.letBody!.instantiate1 t.letValue!)
      if t.isHeadBetaTarget true then return .visit (t.getAppFn.betaRev t.getAppRevArgs (useZeta:=true))
      if inlineNames.contains (t.getAppFn.constName?.getD .anonymous) then
        if let some e ← Meta.unfoldDefinition? t then return .visit e
      if t.isProj then
        if let some v ← Meta.reduceProj? t then return .visit v
      return .continue)
     mkLambdaFVars vs f
    addDecl <| .defnDecl {
      name:=ns ++ toN,levelParams:=[],type:=src.type
      value:=ShareCommon.shareCommon' f,hints:= .regular 10,safety:= .safe }
compact_rounds
theorem inputOk: input=emitTo:=rfl
theorem jumpOk: @jump= @Travel.advance:=rfl
theorem outOk: out=Travel.finish:=rfl
noncomputable def faster:=input (flow (@jump (List N)) out)
theorem fast_eq: faster=Travel.emit:= by
  unfold faster
  rw [inputOk,jumpOk,outOk]
  rfl
end Staged
namespace Dense
open Blocks
theorem leaf {a:N} {x:List N} (e: Staged.faster a=x) :
    Valid a 1 (fun _=> x):=validLeaf ((Travel.correct a).symm.trans ((congrFun Staged.fast_eq a).symm.trans e))
end Dense
end
-- SlabRoutes
section
namespace Slabs
open GridW
def countBits (v n:N):=((rangeL n).filter (fun j=> v.testBit j)).length
def firstOrder:List N:=(rangeL 2048).filter fun k =>
 (countBits (k/16) 7+countBits (lowMasks[k%16]?.getD 0) 13)≥17
def lastOrder:List N :=
 let addr:=firstOrder.toArray
 ((rangeL (457*64)).filter fun k =>
  let b:=addr[k%457]?.getD 0
  (countBits (k/457) 6+countBits (b/16) 7+countBits (lowMasks[b%16]?.getD 0) 13)≥23).take 1600
def moves (xs:List N) (m:N):List (List N × N) :=
 (rangeL m).map fun q=> Id.run do
  let mut mask:=0
  for (v,j) in xs.zipIdx do
   let d:=v-j
   if d.testBit q then mask:=mask|||(1<<<(j+((d>>>(q+1))<<<(q+1))))
  let words:=(rangeL 3).map fun a=> (mask>>>(10000*a))&&&((1<<<10000)-1)
  return (words,1<<<q)
def expandMoves (ds:List (List N × N)):List (N × N) :=
 ds.map fun p=> (p.1.foldr (fun v w=> v|||(w<<<10000)) 0,p.2)
def shortChunks:List (List N × N):=eval% moves firstOrder 11
def lastChunks:List (List N × N):=eval% moves lastOrder 15
def shortRoutes:=expandMoves shortChunks
def finalRoutes:=expandMoves lastChunks
def blockStep (i:Fin 7):=stepQ 16 7 i.val
def panelStep (i:Fin 6):=stepQ 457 6 i.val
def slab (f: Blocks.Store) (i:Fin 1600):N :=
 let start:=gather 16 7 fun t=> Blocks.piece (f t) i
 select shortRoutes 457 ((fins 7).foldr blockStep start)
def result (f:N→N):N :=
 let start:=gather 457 6 f
 select finalRoutes 1600 ((fins 6).foldr panelStep start)
def Fits (f: Blocks.Store) (data:N→N) (a n:N) :=
 ∀ u:Fin n,if h: a+u.val<1600 then slab f ⟨a+u.val,h⟩=data (a+u.val) else True
end Slabs
end
-- Exchange
section
namespace Slabs
open FullCube FullCube.Boolean Moments Blocks
def first (i:Fin 7):Fin 13:=i.castLE (by decide)
def last (i:Fin 6):Fin 13:=Fin.natAdd 7 i
def lower:=(fins 7).map first
def upper:=(fins 6).map last
theorem exchange {n: ℕ} (i j:Fin n) (f: Value n) :
  changeAt i (changeAt j f)=changeAt j (changeAt i f):= by
 by_cases h: i=j
 ·rw [h]
 funext x
 by_cases a: i∈x<;>by_cases b: j∈x <;>
  simp [changeAt,a,b,h,Ne.symm h,Finset.erase_right_comm]
 ac_rfl
theorem movePast {n: ℕ} (i:Fin n) (l:List (Fin n)) (f: Value n) :
  changeAt i (scanF l f)=scanF l (changeAt i f):= by
 induction l with
 | nil=> rfl
 | cons j l ih =>
  change changeAt i (changeAt j (scanF l f))=changeAt j (scanF l (changeAt i f))
  rw [exchange,ih]
theorem commute {n: ℕ} (a b:List (Fin n)) (f: Value n) :
  scanF a (scanF b f)=scanF b (scanF a f):= by
 induction a with
 | nil=> rfl
 | cons i a ih =>
  change changeAt i (scanF a (scanF b f))=scanF b (changeAt i (scanF a f))
  rw [ih,movePast]
theorem shuffle (src:N→N) (t b:N) (ht: t<8192) :
  (highMap upper (highMap lower src) t).testBit b =
    (highMap (fins 13) src t).testBit b:= by
 let v: C26:=Finset.univ.filter (fun i:Fin 26=> (8192*t).testBit i.val)
 have hv: number v=8192*t:= by
  apply eqBits
  intro k
  by_cases hk: k<26
  ·let i:Fin 26:= ⟨k,hk⟩
   have e:=indexBit v i
   simp only [v,Finset.mem_filter,Finset.mem_univ,true_and] at e
   exact Bool.eq_iff_iff.mpr e
  ·have bound: 2^26≤2^k:=monoPow (by decide) (by omega)
   have h: number v≤number (Finset.univ: C26) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ v) (by simp)
   have small: number (Finset.univ: C26)<2^26:= by decide +kernel
   have ht' : 8192*t<2^26:= by omega
   rw [bitLt ((h.trans_lt small).trans_le bound),
    bitLt (ht'.trans_le bound)]
 have part: hiPart v=t:= by simp [hiPart,hv]
 have e: readHigh (fun _=> b) (highMap upper (highMap lower src)) =
   readHigh (fun _=> b) (highMap (fins 13) src):= by
  rw [hiMapRead,hiMapRead,hiMapRead,
    show fins 13=lower++upper by decide +kernel,
    List.map_append,changeApp,commute]
 have x:=congrFun e v
 simp only [readHigh,part] at x
 revert x
 generalize (highMap upper (highMap lower src) t).testBit b=l
 generalize (highMap (fins 13) src t).testBit b=r
 cases l<;>cases r<;>decide
end Slabs
end
-- ReadSlab
section
namespace Slabs
open GridW FullCube Moments Blocks
theorem mask7 (i:Fin 7): lanes 16 7 i.val=maskQ 16 7 i.val:= by
 fin_cases i<;>decide +kernel
theorem mask6 (i:Fin 6): lanes 457 6 i.val=maskQ 457 6 i.val:= by
 fin_cases i<;>decide +kernel
theorem smallBit (i:Fin 7) (a t:N) (ht: t<128) :
  (128*a+t).testBit (first i).val=t.testBit i.val:= by
 change (128*a+t).testBit i.val=_
 have e: (128*a+t)%128=t:= by rw [Nat.add_comm,Nat.add_mul_mod_self_left,modEq ht]
 have b:=Nat.testBit_mod_two_pow (128*a+t) 7 i.val
 rw [show 2^7=128 by decide,e,decT i.isLt,tAnd] at b
 exact b.symm
theorem bigBit (i:Fin 6) (a t:N) (ht: t<128) :
  (128*a+t).testBit (last i).val=a.testBit i.val:= by
 have e: (128*a+t)/128=a:= by rw [Nat.mul_add_div (by decide),Nat.div_eq_of_lt ht,Nat.add_zero]
 have b:=Nat.testBit_div_two_pow (n:=7) (128*a+t) i.val
 rw [show 2^7=128 by decide,e,Nat.add_comm i.val] at b
 exact b.symm
theorem atLeast {t i:N} (h: t.testBit i=true): 2^i≤t:= by
 by_contra! e
 rw [bitLt e] at h
 contradiction
theorem readBlock (src:N→N) (bound: ∀ t,src t<2^16)
  (a:N) (is:List (Fin 7)) {t b:N} (ht: t<128) (hb: b<16) :
  (is.foldr blockStep (gather 16 7 fun u=>src (128*a+u))).testBit (16*t+b) =
   (highMap (is.map first) src (128*a+t)).testBit b:= by
 induction is generalizing t with
 | nil=> exact read _ _ _ (fun u=>bound (128*a+u)) ht hb
 | cons i is ih =>
  simp only [List.foldr_cons,mapCons,blockStep,same (mask7 i)]
  change _=(hiStep (first i) (highMap (is.map first) src) (128*a+t)).testBit b
  rw [readStep _ _ _ _ ht hb,hiStep,smallBit i a t ht]
  cases h: t.testBit i.val with
  | false=> simpa only [neFT,if_false] using ih ht
  | true =>
   have low:=atLeast h
   rw [if_pos rfl,if_pos rfl,bitXor,ih ht,
     ih ((Nat.sub_le t (2^i.val)).trans_lt ht)]
   rw [show (first i).val=i.val by rfl,Nat.add_sub_assoc low]
theorem readPanel (src:N→N) (f:N→N) (bound: ∀ t,f t<2^457)
  {r j b:N} (hr: r<128) (hj: j<457)
  (matchRow: ∀ a<64,(f a).testBit j=(src (128*a+r)).testBit b)
  (is:List (Fin 6)) {a:N} (ha: a<64) :
  (is.foldr panelStep (gather 457 6 f)).testBit (457*a+j) =
   (highMap (is.map last) src (128*a+r)).testBit b:= by
 induction is generalizing a with
 | nil =>
  rw [List.foldr_nil,read _ _ _ bound ha hj]
  exact matchRow a ha
 | cons i is ih =>
  simp only [List.foldr_cons,mapCons,panelStep,same (mask6 i)]
  change _=(hiStep (last i) (highMap (is.map last) src) (128*a+r)).testBit b
  rw [readStep _ _ _ _ ha hj,hiStep,bigBit i a r hr]
  cases h: a.testBit i.val with
  | false=> simpa only [neFT,if_false] using ih ha
  | true =>
   rw [if_pos rfl,if_pos rfl,bitXor,ih ha,
     ih ((Nat.sub_le a (2^i.val)).trans_lt ha)]
   have low:=Nat.mul_le_mul_left 128 (atLeast h)
   have d: 2^(last i).val=128*2^i.val:= by
    change 2^(7+i.val)=_
    rw [Nat.pow_add]
   rw [d,Nat.mul_sub_left_distrib]
   have e: 128*a+r-128*2^i.val=128*a-128*2^i.val+r:= by omega
   rw [e]
end Slabs
end
-- StripeDefs
section
namespace Stripe
open Slabs Blocks GridW Moments
def unpair (k:N) (v:List N):= if k<13 then v.headD 0 else v.tail.headD 0
def strip (v:List N) (k:N) :=
 ((unpair k v)>>>(1024*(k%13)))&&&((1<<<1024)-1)
def source (f: Store) (k:N):=Slabs.gather 1024 7 fun t=> strip (f t) k
def bend (i:Fin 7):=stepQ 1024 7 i.val
def right (j: ℕ):=lanes 1 17 j
def gates (l r: ℕ): ℕ × ℕ :=
 (maskQ 1 17 l&&&(maskQ 1 17 r^^^((1<<<131072)-1)),(1<<<r)-(1<<<l))
def swaps:List (ℕ × ℕ):=[gates 0 6,gates 1 7,gates 2 8,gates 3 9,gates 4 10,gates 5 11,gates 6 12,gates 7 13,gates 8 14,gates 9 15,gates 10 16,gates 11 12,gates 12 13,gates 13 14,gates 14 15,gates 15 16]
def rearrange (w:N):=swaps.foldl twist w
/-- Gather the 457 retained lanes before transposing their 64 bit columns.
The lane selection,swaps,and final 512-to-457 compaction are all audited
together on the 17 coordinate planes below. -/
def gates2 (l r:N):N × N :=
 (maskQ 1 15 l&&&(maskQ 1 15 r^^^((1<<<32768)-1)),(1<<<r)-(1<<<l))
def swaps2:=[gates2 0 6,gates2 1 7,gates2 2 8,gates2 3 9,gates2 4 10,gates2 5 11,
 gates2 6 12,gates2 7 13,gates2 8 14,gates2 9 12,gates2 10 13,gates2 11 14]
def steps2:=(rangeL 6).map fun k =>
 (blow (((1<<<(457*(1<<<k)))-1)<<<(457*(1<<<k))) (1024*(1<<<k)) (5-k),55*(1<<<k))
def stretch (a:N):=Id.run do
 let mut x:=a
 for i in [:11] do
  let b:=1<<<(10-i)
  x:=(x|||(x<<<(63*b)))&&&blow ((1<<<b)-1) (64*b) (i+1)
 return x*((1<<<64)-1)
def parts:List (List N × N):=eval% (rangeL 11).map fun q=> Id.run do
 let mut mask:=0
 for (v,j) in firstOrder.zipIdx do
  let d:=1591+j-v
  if d.testBit q then mask:=mask|||(1<<<(1591+j-((d>>>(q+1))<<<(q+1))))
 let m:=stretch mask
 return ((rangeL 32).map (fun j=> (m>>>(4096*j))&&&((1<<<4096)-1)),64*(1<<<q))
def wires:=parts.map fun p=> (p.1.foldr (fun v w=> v|||(w<<<4096)) 0,p.2)
def rise (w:N) (p:N × N):=w^^^((w^^^(w<<<p.2))&&&p.1)
def slim (w:N):=(wires.foldl rise w>>>101824)&&&((1<<<29248)-1)
def transit (w:N):=steps2.foldl moveBit (swaps2.foldl twist (slim w))&&&((1<<<29248)-1)
def bit (f: Store) (k i:N):=bandN (shr (unpair k (f i)) (Nat.mul 1024 (Nat.mod k 13))) (Nat.sub (shl 1 1024) 1)
def p1 (f: Store) (k i:N):=borN (bit f k i) (shl (bit f k (Nat.add i 1)) 1024)
def p2 (f: Store) (k i:N):=borN (p1 f k i) (shl (p1 f k (Nat.add i 2)) 2048)
def p3 (f: Store) (k i:N):=borN (p2 f k i) (shl (p2 f k (Nat.add i 4)) 4096)
def p4 (f: Store) (k i:N):=borN (p3 f k i) (shl (p3 f k (Nat.add i 8)) 8192)
def p5 (f: Store) (k i:N):=borN (p4 f k i) (shl (p4 f k (Nat.add i 16)) 16384)
def p6 (f: Store) (k i:N):=borN (p5 f k i) (shl (p5 f k (Nat.add i 32)) 32768)
def p7 (f: Store) (k i:N):=borN (p6 f k i) (shl (p6 f k (Nat.add i 64)) 65536)
def pick (f: Store) (k:N):=p7 f k 0
def bundle (f: Store) (k:N) :=
 (transit (stepQ 1024 7 0 (stepQ 1024 7 1 (stepQ 1024 7 2 (stepQ 1024 7 3 (stepQ 1024 7 4 (stepQ 1024 7 5 (stepQ 1024 7 6 (pick f k)))))))))
def answer (w i:N):=(w>>>(457*i))&&&((1<<<457)-1)
def Result (f: Store) (data:N→N) (a w:N) :=
 ∀ j:Fin w,bundle f (a+j.val)=data (a+j.val)
end Stripe
end
-- PlaneNet
section
namespace Stripe
open Slabs Blocks GridW Moments FullCube
theorem safeNet: ∀ r∈swaps,Blocks.safe r:= by
 unfold swaps
 simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
 unfold Blocks.safe
 decide +kernel
def permutation (k:N):= if k<6 then k+11 else k-6
theorem order (k:Fin 17): rearrange (Plane.make k.val 17) =
  Plane.make (permutation k.val) 17:= by
 fin_cases k<;>decide +kernel
theorem indexBound (p:N) (hp: p<131072): swaps.foldr navigate p<131072:= by
 have ones: rearrange (2^131072-1)=2^131072-1:= by decide +kernel
 have e:=congrArg (fun x: ℕ=> x.testBit p) ones
 rw [rearrange,wired _ safeNet,bitMask,bitMask,
  decT hp] at e
 exact of_decide_eq_true e
theorem permBit (z:Fin 64) (j:Fin 2048) (k:Fin 17) :
  (2048*z.val+j.val).testBit (permutation k.val)=
  (64*j.val+z.val).testBit k.val:= by
 change (2^11*z.val+j.val).testBit _=(2^6*j.val+z.val).testBit _
 rw [
  Nat.testBit_two_pow_mul_add _ j.isLt,Nat.testBit_two_pow_mul_add _ z.isLt,permutation]
 split
 ·rw [if_neg (by omega),Nat.add_sub_cancel]
 ·rw [if_pos (by omega)]
theorem switch (z:Fin 64) (j:Fin 2048): swaps.foldr navigate (2048*z.val+j.val) =
  64*j.val+z.val:= by
 have hp: 2048*z.val+j.val<131072:= by omega
 have hs:=indexBound _ hp
 apply eqBits
 intro k
 by_cases h: k<17
 ·let i:Fin 17:= ⟨_,h⟩
  have b: permutation k<17:= by unfold permutation;split<;>omega
  have e:=congrArg (fun w: ℕ=> w.testBit (2048*z.val+j.val)) (order i)
  rw [rearrange,wired _ safeNet,Plane.bit i.isLt hs,
    Plane.bit (show permutation i.val<17 from b) hp] at e
  exact e.trans (permBit z j i)
 ·have bound: 131072≤2^k:=monoPow (by decide: 0<2) (by omega: 17≤k)
  rw [bitLt (hs.trans_le bound),bitLt (by omega)]
end Stripe
namespace Stripe
open Slabs Blocks GridW Moments FullCube
theorem sampleRise (l:List (N × N)) (j:N) (h: (l.foldl rise (2^131072-1)).testBit j=true) :
  ∃ i<131072,∀ w,(l.foldl rise w).testBit j=w.testBit i:= by
 induction l using List.reverseRecOn generalizing j with
 | nil =>
  rw [List.foldl_nil,bitMask] at h
  exact ⟨_,of_decide_eq_true h,fun _=>rfl⟩
 | append_singleton l p ih =>
  simp only [List.foldl_append,foldCons,List.foldl_nil,rise,bitXor,
   bitAnd,bitShl] at h ⊢
  cases b: p.1.testBit j<;>simp [b] at h ⊢
  ·exact ih j h
  ·simp only [decT h.1,tAnd]
   exact ih _ h.2
theorem swapSafe: ∀ r∈swaps2,Blocks.safe r:= by
 unfold swaps2
 simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
 unfold Blocks.safe
 decide +kernel
theorem sampleAny (j:N) (hj: j<29248) :
  ∃ i<131072,∀ w,(transit w).testBit j=w.testBit i:= by
 have o:=congrArg (fun w:N=> w.testBit j)
  (by decide +kernel: transit (2^131072-1)=2^29248-1)
 simp only [transit,bitAnd,pow2,bitMask,
  decT hj,andT,routeBit,wired _ swapSafe,slim,bitShr] at o ⊢
 obtain ⟨e,y⟩:=Bool.and_eq_true_iff.mp o
 simp only [y,andT]
 exact sampleRise _ _ e
def sheet (k z:N) :=
 if k<6 then if z.testBit k then 2^457-1 else 0
 else select shortRoutes 457 (Plane.make (k-6) 11)
theorem keepsIndex (j:N) (h:j<457):routeId shortRoutes j<2048:=by
 have e:=congrArg (fun w:N=>w.testBit j)
   (by decide +kernel:select shortRoutes 457 (2^2048-1)=2^457-1)
 rw [selRead _ _ _ _ h,bitMask,bitMask,decT h] at e
 exact of_decide_eq_true e
theorem sheetBit (k z j:N) (hk: k<17) (hz: z<64) (hj: j<457) :
  (sheet k z).testBit j=(64*routeId shortRoutes j+z).testBit k:= by
 rw [show (64:N)=2^6 by decide,Nat.testBit_two_pow_mul_add _ hz,sheet]
 split
 ·split
  ·rw [bitMask,decT hj];symm;assumption
  ·simp_all only [zeroBit,Bool.not_eq_true]
 ·rw [selRead _ _ _ _ hj,Plane.bit (by omega: k-6<11) (keepsIndex _ hj)]
theorem orderFine (k:Fin 17) :
  transit (Plane.make k.val 17)=gather 457 6 (sheet k.val):= by
 fin_cases k<;>decide +kernel
theorem compactRead (w z j:N) (hz: z<64) (hj: j<457) :
  (transit w).testBit (457*z+j)=w.testBit (64*routeId shortRoutes j+z):= by
 obtain ⟨i,hi,readback⟩:=sampleAny (457*z+j) (by omega)
 rw [readback]
 congr 1
 apply eqBits
 intro k
 by_cases h: k<17
 ·have bound (u:N): sheet k u<2^457:= by
   unfold sheet
   split
   ·split
    ·exact subLt (pos2 _) (by decide)
    ·exact pos2 _
   ·unfold select
    rw [pow2]
    exact Nat.and_le_right.trans_lt (subLt (pos2 _) (by decide))
  have e:=congrArg (fun v:N=>v.testBit (457*z+j)) (orderFine ⟨k,h⟩)
  rw [readback,Plane.bit h hi,Slabs.read _ _ _ bound hz hj,sheetBit _ _ _ h hz hj] at e
  exact e
 ·have lim: 131072≤2^k:=monoPow (by decide: 0<2) (by omega: 17≤k)
  have t: routeId shortRoutes j<2048 :=
   keepsIndex _ hj
  rw [bitLt (hi.trans_le lim),bitLt (by omega)]
end Stripe
end
-- StripeRead
section
namespace Stripe
open Slabs Blocks GridW Moments FullCube
theorem stripBound (v:List N) (k:N): strip v k<2^1024:= by
 unfold strip; rw [pow2]
 exact Nat.and_le_right.trans_lt (subLt (pos2 _) (by decide: 0<1))
theorem unpair_eq (k:N) (v:List N) (h: k<25) :
  unpair k v=v[k/13]?.getD 0:= by
 unfold unpair
 split
 ·rw [show k/13=0 by omega]
  cases v<;>rfl
 ·rw [show k/13=1 by omega]
  match v with
  | []=> rfl
  | [_]=> rfl
  | _::_::_=> rfl
theorem stripRead (v:List N) (i:Fin 1600) {b:N} (hb: b<16) :
  (strip v (i.val/64)).testBit (64*b+i.val%64)=(piece v i).testBit b:= by
 rw [piece_bit _ _ hb,strip,unpair_eq _ _ (by omega),bitAnd,pow2,
   bitMask,decT (by omega: 64*b+i.val%64<1024),andT,
   bitShr,show i.val/64/13=i.val/832 by omega]
 rfl
theorem stripesMask (i:Fin 7): lanes 1024 7 i.val=maskQ 1024 7 i.val:= by
 fin_cases i<;>decide +kernel
theorem compare (f: Store) (i:Fin 1600) (l:List (Fin 7)) {t b:N} (ht: t<128) (hb: b<16) :
  (l.foldr bend (source f (i.val/64))).testBit (1024*t+(64*b+i.val%64)) =
  (l.foldr blockStep (Slabs.gather 16 7 fun u=>piece (f u) i)).testBit (16*t+b):= by
 induction l generalizing t with
 | nil =>
  rw [List.foldr_nil,List.foldr_nil,source,
    read _ _ _ (fun _=>stripBound _ _) ht (by omega),read _ _ _ (fun _=>piece_bound _ _) ht hb]
  exact stripRead _ _ hb
 | cons j l ih =>
  simp only [List.foldr_cons,bend,blockStep,Slabs.same (stripesMask j),Slabs.same (mask7 j)]
  rw [readStep _ _ _ _ ht (by omega),readStep 16 _ _ _ ht hb,ih ht,
    ih ((Nat.sub_le ..).trans_lt ht)]
theorem reordered (f: Store) (i:Fin 1600) (j:N) (h: j<2048) :
  ((fins 7).foldr bend (source f (i.val/64))).testBit (64*j+i.val%64) =
  ((fins 7).foldr blockStep (Slabs.gather 16 7 fun u=>piece (f u) i)).testBit j:= by
 have c:=compare f i (fins 7) (by omega: j/16<128) (by omega: j%16<16)
 rw [divMod] at c
 rw [show 64*j+i.val%64=1024*(j/16)+(64*(j%16)+i.val%64) by omega]
 exact c
end Stripe
end
-- StripeCollect
section

end
-- StripeEnd
section
namespace Stripe
open Slabs Blocks GridW Moments FullCube
theorem same (f: Store) (i:Fin 1600) :
  answer (bundle f (i.val/64)) (i.val%64)=slab f i:= by
 let z:Fin 64:= ⟨i.val%64,by omega⟩
 let v:=(fins 7).foldr bend (source f (i.val/64))
 apply eqBits
 intro j
 by_cases h: j<457
 ·rw [answer,bitAnd,pow2,bitMask,
   decT h,andT,bitShr]
  change (transit v).testBit (457*z.val+j)=_
  rw [compactRead _ _ _ z.isLt h]
  rw [slab]
  rw [selRead _ _ _ _ h]
  exact reordered f i _ (keepsIndex j h)
 ·simp only [answer,slab,Slabs.select,bitAnd,pow2,bitMask,
   decF h,andF]
def lookup (data:N→N) (i:N):=answer (data (i/64)) (i%64)
theorem lift {f: Store} {d:N→N} (h: Result f d 0 25) :
  Fits f (lookup d) 0 1600:= by
 intro i
 simp only [Nat.zero_add,dif_pos i.isLt,lookup]
 have e:=h ⟨i.val/64,by omega⟩
 simp only [Nat.zero_add] at e
 rw [←e]
 exact (same f i).symm
def paint (f:N→N) (k:N):=(transit (stepQ 1024 7 0 (stepQ 1024 7 1 (stepQ 1024 7 2 (stepQ 1024 7 3 (stepQ 1024 7 4 (stepQ 1024 7 5 (stepQ 1024 7 6 (f k)))))))))
end Stripe
end
-- MacroStripe
section
namespace Dense
open Stripe Blocks Direct
def blockData (f: Store): Rows :=
  buildRows (fun k=>if k<25 then Stripe.bundle f k else 0) 0 5
open Lean Elab Command in
elab "record_rows " off:num " width " width:num : command => do
  let make (key: String) (i:N):=mkIdent (.mkSimple (key ++ toString i))
  let digits (v:N): Expr:=Id.run do
    let mut x:=mkRawNatLit (v>>>9984)
    for j in [:3] do
      let b:=(v>>>(3328*(2 - j))) % (1<<<3328)
      x:=mkApp2 (mkConst ``borN) (mkRawNatLit b)
        (mkApp2 (mkConst ``Nat.shiftLeft) x (mkRawNatLit 3328))
    return x
  let endAt:=off.getNat+width.getNat
  let stage:= fun j=> Task.spawn (fun _=> Travel.emit j)
  let ahead ← IO.mkRef (stage off.getNat)
  let cells ← IO.mkRef (#[]: Array (List N))
  let rec tree (a n:N): CommandElabM (Term × Term):= do
    let ai:=Syntax.mkNumLit (toString a)
    if n≤1 then
      let data := make "saved" a
      let hit := make "tile" a
      let value:=(← ahead.get).get
      if a+1<endAt then ahead.set (stage (a+1))
      cells.modify (·.push value)
      let dataName:=(← getCurrNamespace) ++ data.getId
      liftCoreM do
        addDecl <| .defnDecl {
          name:=dataName,levelParams:=[],type:=mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
          value:=value.foldr (fun v w=> mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (digits v) w)
            (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)),hints:= .abbrev,safety:= .safe }
      let thmName:=(← getCurrNamespace) ++ hit.getId
      liftCoreM do
        let ty:=mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
        let v:=mkConst dataName
        let lhs:=mkApp (mkConst ``Staged.faster) (mkRawNatLit a)
        let claim:=mkApp3 (mkConst ``Eq [.succ .zero]) ty lhs v
        let pf:=mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty v
        addDecl <| .thmDecl {name:=thmName,levelParams:=[],type:=claim,value:=pf }
      return (← `((fun _ => $data)), ← `((@leaf $ai $data $hit)))
    else
      let m:=n/2
      let mi:=Syntax.mkNumLit (toString m)
      let (l,p) ← tree a m
      let (r,q) ← tree (a+m) m
      return (← `((join $mi $l $r)), ← `((@validJoin $ai $mi _ _ $p $q)))
    termination_by n
    decreasing_by all_goals omega
  let (values,proof) ← tree off.getNat width.getNat
  let name := make "data" off.getNat
  let thm := make "cert" off.getNat
  elabCommand (← `(noncomputable def $name : Store := $values))
  elabCommand (← `(theorem $thm : Valid $off $width $name := $proof))
  let rows ← cells.get
  let table := make "table" off.getNat
  let dest:=(← getCurrNamespace) ++ table.getId
  let raw:=blockData (fun j=> rows[j]?.getD [])
  liftCoreM do
    addAndCompile <| .defnDecl {
      name:=dest,levelParams:=[],type:=mkConst ``Direct.Rows
      value:=toExpr raw,hints:= .regular 2,safety:= .safe }
open Lean Elab Command in
elab "join_columns " off:num : command => do
  let make (key: String) (i:N):=mkIdent (.mkSimple (key ++ toString i))
  let a:=off.getNat
  let name := make "data" a
  let table := make "table" a
  let raw := make "rawCols" a
  let paint := make "painted" a
  let columns := make "columns" a
  let checked := make "checked" a
  elabCommand (← `(def $raw := Stripe.lookup (atRow $table 16)))
  let reader := make "reader" a
  let exactRead := make "readerEq" a
  let rec inputs (i n:N) (k: Term): CommandElabM Term:= do
    if n≤1 then
      let datum := make "saved" (a+i)
      `(bandN (shr (Stripe.unpair $k $datum) (Nat.mul 1024 (Nat.mod $k 13))) (Nat.sub (shl 1 1024) 1))
    else
      let r:=n/2
      let x ← inputs i r k
      let y ← inputs (i+r) r k
      let d:=Syntax.mkNumLit (toString (1024*r))
      `(borN $x (shl $y $d))
    termination_by n
    decreasing_by all_goals omega
  let arg := mkIdent (.mkSimple "slot")
  let input ← inputs 0 128 arg
  elabCommand (← `(noncomputable def $reader ($arg : Nat) := $input))
  elabCommand (← `(theorem $exactRead : Stripe.pick $name = $reader := by rfl))
  elabCommand (← `(noncomputable def $paint := Stripe.paint $reader))
  elabCommand (← `(noncomputable def $columns := Stripe.lookup $paint))
  elabCommand (← `(theorem $checked : Slabs.Fits $name $columns 0 1600 := by
    refine Stripe.lift (d:=$paint) ?_
    unfold Stripe.Result Stripe.bundle
    rw [($exactRead:ident)]
    intro j; rfl))
end Dense
end
end

-- FinalCells
section
set_option maxRecDepth 131072
set_option exponentiation.threshold 16384
namespace Dense
record_rows 0 width 128
join_columns 0
open Lean Elab Command in
elab "stripe_at " off:num : command => do
 elabCommand (← `(record_rows $off width 128))
 elabCommand (← `(join_columns $off))
stripe_at 128
stripe_at 256
stripe_at 384
stripe_at 512
stripe_at 640
stripe_at 768
stripe_at 896
stripe_at 1024
stripe_at 1152
stripe_at 1280
stripe_at 1408
stripe_at 1536
stripe_at 1664
stripe_at 1792
stripe_at 1920
stripe_at 2048
stripe_at 2176
stripe_at 2304
stripe_at 2432
stripe_at 2560
stripe_at 2688
stripe_at 2816
stripe_at 2944
stripe_at 3072
stripe_at 3200
stripe_at 3328
stripe_at 3456
stripe_at 3584
stripe_at 3712
stripe_at 3840
stripe_at 3968
stripe_at 4096
stripe_at 4224
stripe_at 4352
stripe_at 4480
stripe_at 4608
stripe_at 4736
stripe_at 4864
stripe_at 4992
stripe_at 5120
stripe_at 5248
stripe_at 5376
stripe_at 5504
stripe_at 5632
stripe_at 5760
stripe_at 5888
stripe_at 6016
stripe_at 6144
stripe_at 6272
stripe_at 6400
stripe_at 6528
stripe_at 6656
stripe_at 6784
stripe_at 6912
stripe_at 7040
stripe_at 7168
stripe_at 7296
stripe_at 7424
stripe_at 7552
stripe_at 7680
stripe_at 7808
stripe_at 7936
stripe_at 8064
end Dense
end

-- Rest
section
open List renaming finRange→ fins
open Vector renaming getElem_ofFn→ getFn
open Bool renaming and_true→ andT,and_eq_true_iff→ andIff
open Nat renaming div_add_mod→ divMod,mod_lt→ modLt,mod_eq_of_lt→ modEq
set_option maxRecDepth 131072
set_option exponentiation.threshold 16384
open Nat renaming testBit_two_pow_sub_one→bitMask,testBit_and→bitAnd,testBit_lt_two_pow→bitLt,eq_of_testBit_eq→eqBits,one_shiftLeft→pow2,two_pow_pos→pos2,pow_le_pow_right→monoPow
-- Middle
section
namespace Slabs
abbrev Data:=Nat→Nat→Nat
def combine (w:Nat) (l r: Data): Data:= fun t=>if t<w then l t else r (t-w)
def finalRead (d: Data) (n:Nat) :=
 result (fun a=>if a<64 then d a n else 0)
open Lean Elab Command in
elab "assemble_groups" : command => do
 let op:=mkIdent `transform
 let rec build (key:String) (a d:Nat): CommandElabM Term:= do
  match d with
  | 0 =>
   let col := mkIdent (`Dense ++ .mkSimple (key ++ toString (128*a)))
   if key=="reader" then `((fun _ => Stripe.lookup ($op $col))) else `((fun _ => $col))
  | j+1 =>
   let m:=2^j
   let w:=Syntax.mkNumLit (toString m)
   let l ← build key a j
   let r ← build key (a+m) j
   `(combine $w $l $r)
 let f ← build "reader" 0 6
 let g ← build "rawCols" 0 6
 let id:=mkIdent `liftedData
 let raw:=mkIdent `rawData
 elabCommand (← `(noncomputable def $id ($op : (Nat→Nat)→Nat→Nat) : Data := $f))
 elabCommand (← `(def $raw : Data := $g))
assemble_groups
noncomputable def allData:=liftedData Stripe.paint
end Slabs
end
-- Witness
section
set_option maxHeartbeats 0
namespace Window
open Direct (Rows atRow)
def cache: Rows:=eval%
 let r:=(Array.range 1600).map (Slabs.finalRead Slabs.rawData)
 Direct.buildRows (fun j=> r[j]?.getD 0) 0 11
def sample (i:Nat):=atRow cache 1024 i&&&((1<<<1600)-1)
end Window
end
-- PivotTest
section
set_option maxHeartbeats 0
namespace Trial
open Direct (Rows buildRows atRow)
open Window
def inv (xs: Array Nat) (n p:Nat): Array Nat:=Id.run do
 let mut m:=(Array.range n).map (fun i=> ((xs[i]?.getD 0)&&&((1<<<p)-1))|||(1<<<(p+i)))
 for j in [:p] do
  let mut pivot:=j
  for i in [j:n] do
   if (m[i]?.getD 0).testBit j then
    pivot:=i
    break
  let u:=m[pivot]?.getD 0
  m:=m.swapIfInBounds j pivot
  for i in [j+1:n] do
   let r:=m[i]?.getD 0
   if r.testBit j then m:=m.setIfInBounds i (r^^^u)
 return m.map (fun v=> v>>>p)
def marker (m g:Nat):=((1<<<(m*g))-1)/((1<<<m)-1)
def prelim: Rows:=eval%
 let x:=inv ((Array.range 1600).map sample) 1600 1600
 buildRows (fun i=> Id.run do
  let mut c:=0
  for j in [:800] do
   let v:=((x[800*(i/100)+j]?.getD 0)>>>(16*(i%100)))&&&65535
   c:=c|||(((v*marker 799 16)&&&marker 800 16)<<<(799-j))
  return c) 0 8
def sel (m g c:Nat):=(c*marker (m-1) g)&&&marker m g
def term (m g:Nat) (coeff val:Nat→Nat) (k:Nat) :=
 let c:=coeff k
 if c=0 then 0 else (val k&&&((1<<<m)-1))*sel m g c
def acc (m g:Nat) (coeff val:Nat→Nat):Nat→Nat
 | 0=> 0
 | k+1=> acc m g coeff val k^^^term m g coeff val k
def coeff (t: Rows) (split start g columnWidth k:Nat) :=
 (atRow t split (start+k/columnWidth)>>>(g*(k%columnWidth)))&&&((1<<<g)-1)
def u (b:Nat):=acc 1600 800 (coeff prelim 128 (100*b) 800 16) sample 1600
def diag (m offset:Nat) (l:List Nat):=Split.packF (fun j=> 1<<<(offset+(Split.count l-1-j))) m l
def mask (m offset:Nat) (l:List Nat):=Split.packF (fun j=> (1<<<(offset+(Split.count l-1-j)+1))-1) m l
def ok (m offset:Nat) (l:List Nat) (a:Nat):=(a&&&mask m offset l) == diag m offset l
def checkU (b:Nat):=ok 1600 (800*b) [9,8,5] (u b)
theorem U (b:Fin 2): checkU b.val=true:= by fin_cases b<;>decide +kernel
end Trial
end
-- Digits
section
namespace Trial
open FullCube Bound24
/-- Use one base-2^m digit per independent combination. Adapted from
the fixed-width isolation and triangular arguments of PR 476. -/
def digit (m w j:Nat):=(w>>>(m*j))&&&((2^m)-1)
theorem digit_mod {m:Nat} (w j:Nat): digit m w j=w / (2^m)^j % (2^m):= by
 simp only [digit,Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod,Nat.pow_mul]
theorem digit_zero {m:Nat} (w:Nat): digit m w 0=w % (2^m):= by simp [digit_mod]
theorem digit_succ {m:Nat} (w j:Nat): digit m w (j+1)=digit m (w/(2^m)) j:= by
 simp only [digit_mod,Nat.div_div_eq_div_mul,pow_succ']
theorem digit_xor {m:Nat} (a b j:Nat): digit m (a^^^b) j=digit m a j^^^digit m b j:= by
 simp only [digit,Nat.shiftRight_xor_distrib,Nat.and_xor_distrib_right]
theorem digit_and {m:Nat} (a b j:Nat): digit m (a&&&b) j=digit m a j&&&digit m b j:= by
 apply eqBits; intro k; simp [digit,bitAnd,Nat.testBit_shiftRight,Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]
theorem isolated {m:Nat} (x:Nat) (hx: x<(2^m)) (j s:Nat) (small: ∀ k,k≤j→digit m s k≤1) :
  digit m (x*s) j=x*digit m s j:= by
 induction j generalizing s with
 | zero =>
  have h:=small 0 (by omega); rw [digit_zero] at h ⊢; rw [digit_zero,Nat.mul_mod,modEq hx]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with e|e<;>simp [e,modEq hx]
 | succ j ih =>
  have h:=small 0 (by omega); rw [digit_zero] at h
  have little: x*(s%(2^m))<(2^m):= by rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with e|e<;>simp [e,hx]
  have parted: x*s=x*(s%(2^m))+(2^m)*(x*(s/(2^m))):= by
   calc x*s=x*(s%(2^m)+(2^m)*(s/(2^m))):=congrArg (x*·) (Nat.mod_add_div _ _).symm
      _=_:= by ring
  have divi: x*s/(2^m)=x*(s/(2^m)):= by rw [parted,Nat.add_mul_div_left _ _ (pos2 m: 0<(2^m)),Nat.div_eq_of_lt little,Nat.zero_add]
  rw [digit_succ,digit_succ,divi]; exact ih _ fun k hk=> by rw [← digit_succ]; exact small _ (by omega)
def cut (m w:Nat):=w&&&((1<<<m)-1)
theorem cut_small (m w:Nat): cut m w<2^m:= by
 unfold cut
 rw [pow2]
 exact Nat.and_le_right.trans_lt (Nat.sub_lt (pos2 _) (by decide))
theorem digitPack {m g:Nat} (f:Nat→Nat) (hs:List Nat) (size: Split.count hs=g)
  (bound: ∀ j<g,f j<2^m) (j:Fin g) :
  digit m (Split.packF f m hs) j.val=f j.val:= by
 rw [Split.pack_ok _ _ _ _ size]
 let f':= fun i=> if i<g then f i else 0
 have ok (i): f' i<2^m:= by
  dsimp only [f'];split
  ·apply bound;assumption
  ·exact pos2 _
 have agrees (a b:Nat→Nat) (k:Nat) (h: ∀ i<k,a i=b i): packN a m k=packN b m k:= by
  induction k generalizing a b with
  | zero=> rfl
  | succ k ih =>
   rw [packN,packN,h 0 (by omega),ih (fun i=> a (i+1)) (fun i=> b (i+1))
    (fun i hi=> h (i+1) (by omega))]
 rw [agrees f f' g (fun i hi=> by simp [f',hi])]
 apply eqBits
 intro l
 by_cases hl: l<m
 ·simp only [digit,bitAnd,Nat.testBit_shiftRight,bitMask,
   decide_eq_true hl,andT,fieldBit f' m ok g j.val l j.isLt hl]
  simp [f',j.isLt]
 ·have z:=bitLt ((bound j.val j.isLt).trans_le
   (monoPow (by decide) (by omega: m≤l)))
  simp [digit,bitAnd,bitMask,hl,z]
/-- The proposed coefficients need not be trusted. Each isolated digit
is zero or one copy of the indicated vector. -/
theorem inSpan {m g:Nat} (marks: ∀ j:Fin g,digit m (marker m g) j.val=1)
  {E:Type} [AddCommGroup E] [Module F E] (W: Submodule F E)
  (r:Nat→E) (add: ∀ x y,r (x^^^y)=r x+r y) (zero: r 0=0)
  (coeff val:Nat→Nat) (n:Nat) (j:Fin g)
  (h: ∀ k<n,r (cut m (val k))∈W) :
  r (digit m (acc m g coeff val n) j.val)∈W:= by
 induction n with
 | zero=> simpa [acc,digit,zero] using W.zero_mem
 | succ k ih =>
  rw [acc,digit_xor,add]
  apply W.add_mem (ih fun i hi=> h i (by omega))
  have small (l:Nat) (hl: l≤j.val): digit m (sel m g (coeff k)) l≤1:= by
   rw [sel,digit_and,marks ⟨l,by omega⟩]
   exact Nat.and_le_right
  rw [term]
  split
  ·simpa [digit,zero] using W.zero_mem
  ·change r (digit m (cut m (val k)*sel m g (coeff k)) j.val)∈W
   rw [isolated _ (cut_small m (val k)) _ _ small]
   rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (small _ le_rfl) with e|e
   ·rw [e,Nat.mul_zero,zero];exact W.zero_mem
   ·rw [e,Nat.mul_one];exact h _ (by omega)
theorem pivot {g m off: ℕ} (l:List Nat) (a: ℕ) (length: Split.count l=g)
  (hg: off+g≤m) (h: ok m off l a=true) (j:Fin g) :
  (digit m a (g-1-j.val)&&&(2^(off+j.val+1)-1))=1<<<(off+j.val):= by
 let t:Fin g:= ⟨g-1-j.val,by omega⟩
 have e:=congrArg (fun w=> digit m w t.val) (beq_iff_eq.mp h)
 have lb (q) (hq: q<g): (1<<<(off+(Split.count l-1-q)+1))-1<2^m:= by
  rw [pow2]
  exact (Nat.sub_lt (pos2 _) (by decide: 0<1)).trans_le
   (monoPow (by decide) (by omega))
 have db (q) (hq: q<g): 1<<<(off+(Split.count l-1-q))<2^m:= by
  rw [pow2]
  exact Nat.pow_lt_pow_right (by decide) (by omega)
 change digit m (a&&&mask m off l) t.val=digit m (diag m off l) t.val at e
 rw [digit_and,mask,diag,digitPack _ _ length lb t,digitPack _ _ length db t,
  show Split.count l-1-t.val=j.val by unfold t;dsimp;omega,
  pow2 (off+j.val+1)] at e
 exact e
def observed {n: ℕ} (w: ℕ):Fin n→F:= fun j=> scalar (w.testBit j.val)
theorem obsXor {n} (x y): observed (n:=n) (x^^^y)=observed x+observed y:= by
 funext i;simp only [observed,Pi.add_apply,Nat.testBit_xor,sxor]
theorem obsZero {n}: observed (n:=n) 0=0:= by funext i;simp [observed,scalar]
theorem obsCut {n m: ℕ} (ge: n≤m) (w:Nat): observed (n:=n) (cut m w)=observed w:= by
 funext i
 rw [observed,cut,bitAnd,pow2,bitMask,
  decide_eq_true (by omega: i.val<m),andT];rfl
theorem triangular {n:Nat} (v:Fin n→Nat) (ok: ∀ i,v i&&&(2^(i.val+1)-1)=1<<<i.val)
 (W: Submodule F (Fin n→F)) (mem: ∀ i,observed (v i)∈W): W=⊤:= by
 classical
 have pivot (i j:Fin n) (le: j≤ i): observed (v i) j=if i=j then 1 else 0:= by
  have e: (v i&&&_).testBit j.val=(1<<<i.val).testBit j.val:=congrArg (fun z:Nat=> z.testBit j.val) (ok i)
  rw [bitAnd,bitMask,decide_eq_true (by omega: j.val< i.val+1),andT,pow2,Nat.testBit_two_pow] at e
  simp [observed,scalar,e,Fin.ext_iff]
 let axis (i j:Fin n):F:= if i=j then 1 else 0
 have expand (u: (Fin n→F)): (∑ j,u j • axis j)=u:= by funext j; simp [axis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
 have units (i:Fin n): axis i∈W:= by
  induction h: n-i.val using Nat.strong_induction_on generalizing i with
  | ind len ih =>
   let u:Fin n→F:=observed (v i)
   have rest: (∑ j∈Finset.univ.erase i,u j • axis j)∈W:= by
    apply W.sum_mem; intro j hj
    have ne:=Finset.ne_of_mem_erase hj
    by_cases lt: i<j
    ·exact W.smul_mem _ (ih _ (by omega: n-j.val<len) j rfl)
    ·have e: u j=0:= by simpa [Ne.symm ne] using pivot i j (le_of_not_gt lt)
     simp [e]
   have e:=Finset.sum_erase_add _ (fun j=> u j • axis j) (Finset.mem_univ i)
   rw [expand,show u i=1 by simpa using pivot i i le_rfl,one_smul] at e
   have sub: axis i=u-∑ j∈Finset.univ.erase i,u j • axis j:=eq_sub_of_add_eq (by rwa [add_comm])
   rw [sub]; exact W.sub_mem (mem i) rest
 apply top_unique; intro u _
 rw [← expand u]; exact W.sum_mem fun i _=> W.smul_mem _ (units i)
end Trial
end
-- RankProof
section
set_option exponentiation.threshold 16320
namespace Trial
open Bound24 Window Module
abbrev Top:=Fin 1600→F
theorem marksU (j:Fin 800): digit 1600 (marker 1600 800) j.val=1:= by
 have h: marker 1600 800=Split.packF (fun _=> 1) 1600 [9,8,5]:= by decide +kernel
 rw [h]
 exact digitPack (m:=1600) (g:=800) (fun _=> 1) [9,8,5] rfl (fun _ _=> by decide) j
def frontRow (i:Fin 1600):=digit 1600 (u (i.val/800)) (799-i.val%800)
theorem frontSpans (W: Submodule F Top) (h: ∀ i:Fin 1600,observed (sample i.val)∈W) :
  W=⊤:= by
 apply triangular frontRow
 ·intro i
  let b:Fin 2:= ⟨i.val/800,by omega⟩
  let j:Fin 800:= ⟨i.val%800,by omega⟩
  have e:=pivot [9,8,5] (u b.val) (off:=800*b.val) (m:=1600) (g:=800)
   rfl (by omega) (U b) j
  rw [show 800*b.val+j.val=i.val from divMod _ _] at e
  exact e
 ·intro i
  exact inSpan marksU W observed obsXor obsZero _ sample 1600 ⟨799-i.val%800,by omega⟩
   (fun k hk=>by rw [obsCut le_rfl];exact h ⟨k,hk⟩)
def matrix: Top →ₗ[F] Top where
 toFun x:= ∑ i,x i • observed (sample i.val)
 map_add' x y:= by simp [add_smul,Finset.sum_add_distrib]
 map_smul' a x:= by simp [Finset.smul_sum,mul_smul]
theorem invertible: Function.Injective matrix:= by
 let W:=LinearMap.range matrix
 have h (i:Fin 1600): observed (n:=1600) (sample i.val)∈W:= by
  refine ⟨fun j=>if j=i then 1 else 0,?_⟩
  simp [matrix]
 have top:=frontSpans W h
 exact Finite.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp top)
end Trial
end
-- Link
section
namespace Slabs
open GridW FullCube Moments
def dest (j:Nat):=routeId finalRoutes j
def src (j:Nat):=routeId shortRoutes (dest j % 457)
end Slabs
namespace Window
open FullCube FullCube.Boolean Moments GridW Bound24 Finset
open Trial (observed)
/-- Follow the wired route backwards. The resulting mask determines
the support. We verify that mask itself, independently of its generator. -/
def support (m:Nat): C26:=univ.filter (fun i:Fin 26=> m.testBit i.val)
def address (p:Nat):=routeId lowRoutes (p%16)+8192*(p/16)
def regular (p:Nat) :=
 decide (p/16<8192 ∧ routeId lowRoutes (p%16)<8192)
def large (m:Nat) :=
 decide (m<67108864 ∧ 23≤((fins 26).filter (fun i=> m.testBit i.val)).length)
open Slabs (dest src)
def headPos (j:Nat):=16*(128*(dest j/457)+Slabs.src j/16)+Slabs.src j%16
def headSet (j:Nat):=support (address (headPos j))
def checkHead (j:Nat):=regular (headPos j)&&large (address (headPos j)) &&
 decide (dest j/457<64 ∧ Slabs.src j/16<128)
section
open Slabs Blocks
def addr (j:Nat):=address (headPos j)
theorem selectLt (rs:List (Nat × Nat)) (n x:Nat):select rs n x<2^n:=by
 unfold select
 rw [pow2]
 exact Nat.and_le_right.trans_lt (Nat.sub_lt (pos2 _) (by decide))
def level (k:Nat) :=
 if k<13 then gather 16 7 fun _=> select lowRoutes 16 (Plane.make k 13)
 else lanes 16 7 (k-13)
def plane (k:Nat) := select Slabs.finalRoutes 1600
 (if k<20 then gather 457 6 fun _=> select shortRoutes 457 (level k)
 else lanes 457 6 (k-20))
theorem bound (j:Fin 1600):dest j.val/457<64:= by
 have h:=congrArg (fun w:Nat=> w.testBit j.val)
   (by decide +kernel:select Slabs.finalRoutes 1600 (2^29248-1)=2^1600-1)
 rw [selRead _ _ _ _ j.isLt,bitMask,bitMask,decide_eq_true j.isLt] at h
 have e:dest j.val<29248:=of_decide_eq_true h
 omega
theorem lev (k u:Nat) (hk:k<20) (hu:u<2048) :
 (level k).testBit u=(address u).testBit k:= by
 have h:routeId lowRoutes (u%16)<2^13:=by
  have e:=routeSafe ⟨u%16,by omega⟩
  dsimp at e;omega
 unfold address
 rw [show (8192:Nat)=2^13 by decide,Nat.add_comm,Nat.testBit_two_pow_mul_add _ h,level]
 have e:16*(u/16)+u%16=u:=divMod _ _
 split
 ·rename_i a
  have t:=read 16 7 (fun _=>select lowRoutes 16 (Plane.make k 13))
   (fun _=>selectLt _ _ _) (t:=u/16) (j:=u%16) (by omega) (by omega)
  rw [e,selRead _ _ _ _ (by omega),Plane.bit a h] at t
  exact t
 ·simpa only [e] using readLanes 16 7 (k-13) (t:=u/16) (j:=u%16) (by omega) (by omega)
theorem srcLt (j:Nat):src j<2048:=Stripe.keepsIndex _ (modLt _ (by decide))
theorem mapBit (j:Fin 1600) (k:Fin 26) :
 (plane k.val).testBit j.val = (addr j.val).testBit k.val:=by
 let u:=src j.val
 let w:=dest j.val/457
 have hu:u<2048:=srcLt _
 have hw:w<64:=bound _
 have l:routeId lowRoutes (u%16)<8192:=by
  have e:=routeSafe ⟨u%16,by omega⟩;dsimp at e;omega
 have a:addr j.val=2^20*w+address u:=by
  have r:headPos j.val=16*(128*w+u/16)+u%16:=rfl
  have r1:headPos j.val%16=u%16:=by rw [r];omega
  have r2:headPos j.val/16=128*w+u/16:=by rw [r];omega
  rw [addr,address,r1,r2,address];omega
 rw [plane,selRead _ _ _ _ j.isLt,a,Nat.testBit_two_pow_mul_add _ (by unfold address;omega)]
 have e:457*w+dest j.val%457=dest j.val:=divMod _ _
 split
 ·rename_i h
  have t:=read 457 6 (fun _=>select shortRoutes 457 (level k.val))
   (fun _=>selectLt _ _ _) (t:=w) (j:=dest j.val%457) (by omega) (by omega)
  rw [e,selRead _ _ _ _ (by omega)] at t
  exact t.trans (lev _ _ h hu)
 ·have t:=readLanes 457 6 (k.val-20) (t:=w) (j:=dest j.val%457) (by omega) (by omega)
  rw [e] at t
  exact t
def need : Nat→Nat→Nat
 | 0,_=>2^1600-1
 | n+1,d=>(plane n&&&need n d)|||(if d=0 then 0 else need n (d-1))
theorem know (j:Fin 1600) (n:Nat) (hn:n≤26) (d:Nat) (h:(need n d).testBit j.val=true):
 n≤((fins n).filter (fun i=>(addr j.val).testBit i.val)).length+d:=by
 induction n generalizing d with
 | zero=>omega
 | succ n ih=>
  rw [need,Nat.testBit_or,bitAnd,Bool.or_eq_true,andIff] at h
  rw [List.finRange_succ_last,List.filter_append,List.filter_map,List.length_append,List.length_map]
  simp only [Function.comp_def,Fin.coe_castSucc,Fin.val_last]
  rcases h with ⟨a,b⟩|a
  ·have k:=(mapBit j ⟨n,by omega⟩).symm.trans a
   have:=ih (by omega) d b
   simp [k];omega
  ·split at a
   ·simp at a
   ·have:=ih (by omega) (d-1) a
    omega
theorem head_ok (j:Fin 1600):checkHead j.val=true:=by
 have a:=bound j
 have b:=srcLt j.val
 have c:=routeSafe ⟨headPos j.val%16,by omega⟩
 dsimp at c
 have l:headPos j.val/16<8192:=by unfold headPos;omega
 have h:=know j 26 le_rfl 3 (by rw [show need 26 3=2^1600-1 by decide +kernel,bitMask,decide_eq_true j.isLt])
 simp only [checkHead,regular,large,andIff,decide_eq_true_eq]
 unfold addr at h
 refine ⟨⟨⟨l,by omega⟩,?_,by omega⟩,a,by omega⟩
 unfold address;omega
end
theorem numLt (x: C26): number x<67108864:= by
 have h: number x≤number (univ: C26) :=
  Finset.sum_le_sum_of_subset_of_nonneg (subset_univ x) (by simp)
 exact h.trans_lt (by decide +kernel)
theorem number_support {m:Nat} (mlt: m<67108864): number (support m)=m:= by
 apply eqBits
 intro k
 by_cases hk: k<26
 ·let i:Fin 26:= ⟨k,hk⟩
  have e:=indexBit (support m) i
  simp only [support,Finset.mem_filter,Finset.mem_univ,true_and] at e
  exact Bool.eq_iff_iff.mpr e
 ·have bound: 2^26≤2^k:=monoPow (by decide) (by omega)
  rw [bitLt ((numLt _).trans_le bound),
    bitLt (mlt.trans_le bound)]
theorem support_large {m:Nat} (h: large m=true): 22<(support m).card:= by
 have ge:=(of_decide_eq_true h).2
 let xs:=(fins 26).filter (fun i=> m.testBit i.val)
 have eq: xs.toFinset=support m:= by ext; simp [xs,support]
 rw [←eq,List.toFinset_card_of_nodup ((List.nodup_finRange 26).filter _)]
 exact ge
def Y (i:Fin 1600) (x: C26):=bitsZ (Bound24.rounds Chart.restRC (Direct.state x)) i
variable (store:Nat→List Nat) (cached: ∀ t<8192,store t=Blocks.compress t)
include cached in
theorem readAddress (i:Fin 1600) {p:Nat} (h: regular p=true) :
  scalar ((Blocks.moments store i).testBit p) =
   mixCoeff (support (address p)) (Y i):= by
 obtain ⟨a,b⟩:=of_decide_eq_true h
 let s:=support (address p)
 have e: number s=address p:=number_support (by unfold address;omega)
 have low: loPart s=routeId lowRoutes (p%16):= by
  rw [loPart,e,address,Nat.add_mul_mod_self_left,modEq b]
 have high: hiPart s=p/16:= by
  rw [hiPart,e,address,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt b,zero_add]
 have r:=Blocks.read_moment _ cached i s (p%16)
  (by omega) (by omega) low.symm
 rw [high,divMod] at r
 exact r
def Matches:= ∀ i j:Fin 1600,(sample i.val).testBit j.val =
 (Blocks.moments Blocks.compress i).testBit (headPos j.val)
theorem head_read (sample_ok: Matches) (i:Fin 1600) (j:Fin 1600) :
  observed (sample i.val) j=mixCoeff (headSet j.val) (Y i):= by
 rw [observed,sample_ok]
 exact readAddress _ (fun _ _=> rfl) i
  (andIff.mp (andIff.mp (head_ok j)).1).1
end Window
end
-- Conditional
section
namespace Window
open FullCube FullCube.Boolean Moments Module Degree Finset
abbrev A:=low 26 1
def probe: Values →ₗ[F] Trial.Top :=
 LinearMap.pi fun j:Fin 1600=> mixCoeff (headSet j.val)
theorem probe_zero {f: Values} (hf: f∈low 26 22): probe f=0:= by
 funext j
 exact mixKills (headSet j.val)
   (support_large (andIff.mp (andIff.mp (head_ok j)).1).2) hf
theorem separation (hits: Matches) (b:Fin 1600→F)
  (hf: combo Y b∈low 26 22): b=0:= by
 have test (i:Fin 1600): probe (Y i)=Trial.observed (sample i.val):= by
  funext j
  exact (head_read hits i j).symm
 apply Trial.invertible
 rw [map_zero]
 have e:=probe_zero hf
 simp only [combo,LinearMap.coe_mk,AddHom.coe_mk] at e
 simp only [map_sum,map_smul,test] at e
 simp only [Trial.matrix,LinearMap.coe_mk,AddHom.coe_mk]
 exact e
theorem forget
  {m: ℕ} {f: Values} (t: WeightedPrefix.Tier A m f): f∈low 26 m:= by
 induction t with
 | zero d=> exact (low 26 d).zero_mem
 | one=> exact one _ _
 | weaken t e ih=> exact mono e ih
 | add _ _ ih g=> exact (low _ _).add_mem ih g
 | @light d a u ha _ ih=> rw [Nat.add_comm];exact product ha ih
theorem hard (hits: Matches) (k:Nat) (g:Nat→Values)
  (gates: ∀ i<k,∃ a b,Wire A g i a ∧ Wire A g i b ∧ g i=a*b)
  (out: ∀ i,Wire A g k (Y i)): 1621≤k:= by
 by_contra! h
 let z:= fun i=> if i<k then g i else 0
 have equal (i:Nat) (hi: i<k): z i=g i:=if_pos hi
 have push (m:Nat) (hm: m≤k) {u: Values} (hu: Wire A g m u): Wire A z m u:= by
  apply hu _ (fun _ ha=>wireBase _ _ ha _) _ (fun _ _=>wireAdd _ _)
  intro i hi;rw [←equal i (by omega)];exact wireGate _ _ hi
 obtain ⟨b,hn,cheap⟩:=cheap_component A z (m:=21) Y
  (fun i=>push k le_rfl (out i)) (by omega)
 have first (i:Nat) (_: i<21): ∃ a b,Wire A z i a ∧ Wire A z i b ∧ z i=a*b:= by
  by_cases hi: i<k
  ·obtain ⟨a,b,ha,hb,hg⟩:=gates i hi
   exact ⟨a,b,push _ hi.le ha,push _ hi.le hb,(equal i hi).trans hg⟩
  ·exact ⟨0,0,wireBase _ _ A.zero_mem _,wireBase _ _ A.zero_mem _,by simp [z,hi]⟩
 have t:=WeightedPrefix.flag A z 21 first cheap
 exact hn (separation hits b (forget t))
end Window
end
-- Adapt
section
set_option maxRecDepth 4096
namespace Official
open EthLib.Cryptography.Hash.Keccak
private abbrev laneOf:=State.get
private def toB (A:State): Bound24.State:=Vector.ofFn fun i=> (laneOf A i).toBitVec
private theorem rmRot: (List.range 64).all (fun n=> n == 0 ||
  ((((UInt64.ofNat n).toBitVec % 64).toNat == n) &&
   (((64 - UInt64.ofNat n).toBitVec % 64).toNat == 64 - n)))=true:= by decide
private theorem rolBits (u: UInt64) (n:Nat) (hn: n<64) :
  (rotl u (UInt64.ofNat n)).toBitVec=u.toBitVec.rotateLeft n:= by
 apply BitVec.eq_of_getLsbD_eq
 intro z hz
 unfold rotl
 rw [UInt64.toBitVec_or,UInt64.toBitVec_shiftLeft,UInt64.toBitVec_shiftRight,
  BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft',BitVec.ushiftRight_eq',
  BitVec.getLsbD_ushiftRight,BitVec.getLsbD_rotateLeft,modEq hn]
 by_cases h0: n=0
 ·subst h0
  have z0: ((UInt64.ofNat 0).toBitVec % 64).toNat=0:= by decide
  have z64: ((64 - UInt64.ofNat 0: UInt64).toBitVec % 64).toNat=0:= by decide
  rw [z0,z64]
  simp [hz]
 ·have hm:=List.all_eq_true.mp rmRot n (List.mem_range.mpr hn)
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,h0,false_or] at hm
  rw [hm.1,hm.2,decide_eq_true hz,Bool.true_and]
  by_cases d: z<n
  ·simp [d]
  ·have hge: 64≤64 - n+z:= by omega
   simp [d,BitVec.getLsbD_of_ge _ _ hge]
private theorem toB_idx (A:State) (i:Nat) (hi: i<25) :
  (toB A)[i]=(laneOf A ⟨i,hi⟩).toBitVec:= by simp [toB]
private theorem toB_fin (A:State) (i:Fin 25) :
  (toB A)[i]=(laneOf A i).toBitVec:= by simp [toB]
private theorem vecExt {u v: Bound24.State} (h: ∀ j:Fin 25,u[j.val]=v[j.val]): u=v :=
 Vector.ext fun i hi=> h ⟨i,hi⟩
private theorem ln_toB (A:State) (x y:Nat) :
  Bound24.ln (toB A) x y =
   (laneOf A ⟨(x % 5+5*(y % 5)) % 25,modLt _ (by decide)⟩).toBitVec:= by
 unfold Bound24.ln
 exact toB_idx A _ _
private def colL (A:State) (x:Nat): UInt64 :=
 match x % 5 with
 | 0=> A.a0^^^A.a5^^^A.a10^^^A.a15^^^A.a20
 | 1=> A.a1^^^A.a6^^^A.a11^^^A.a16^^^A.a21
 | 2=> A.a2^^^A.a7^^^A.a12^^^A.a17^^^A.a22
 | 3=> A.a3^^^A.a8^^^A.a13^^^A.a18^^^A.a23
 | _=> A.a4^^^A.a9^^^A.a14^^^A.a19^^^A.a24
private theorem toB_col (A:State) (x:Nat) :
  Bound24.col (toB A) x=(colL A x).toBitVec:= by
 unfold Bound24.col Bound24.lx
 rw [ln_toB,ln_toB,ln_toB,ln_toB,ln_toB]
 refine (fun (k:Fin 5) (hk: x % 5=k.val)=> ?_) ⟨x % 5,modLt _ (by decide)⟩ rfl
 unfold colL
 rw [hk]
 fin_cases k<;>rfl
private theorem toB_theta (A:State): toB (theta A)=Bound24.theta (toB A):= by
 apply vecExt
 intro j
 rw [toB_idx (theta A) j.val j.isLt]
 unfold Bound24.theta
 simp only [getFn]
 change _=Bound24.lx (Bound24.lx (toB A)[j] (Bound24.col (toB A) (j.val+4)))
  ((Bound24.col (toB A) (j.val+1)).rotateLeft 1)
 rw [toB_fin,toB_col,toB_col,← rolBits _ 1 (by decide)]
 unfold Bound24.lx
 rw [BitVec.xor_assoc]
 fin_cases j<;>rfl
private theorem toB_rhoPi (A:State): toB (pi (rho A))=Bound24.rhoPi (toB A):= by
 apply vecExt
 intro j
 rw [toB_idx _ j.val j.isLt]
 unfold Bound24.rhoPi
 simp only [getFn]
 rw [ln_toB]
 fin_cases j <;>
  ·dsimp [laneOf,pi,rho,Bound24.rhoOff]
   exact rolBits _ _ (by decide)
private theorem toB_chi (A:State): toB (chi A)=Bound24.chi (toB A):= by
 apply vecExt
 intro j
 rw [toB_idx _ j.val j.isLt]
 unfold Bound24.chi Bound24.lx
 simp only [getFn]
 change _=(toB A)[j]^^^(~~~Bound24.ln (toB A) (j.val+1) (j.val / 5) &&&
  Bound24.ln (toB A) (j.val+2) (j.val / 5))
 rw [toB_fin,ln_toB,ln_toB]
 fin_cases j<;>rfl
private theorem toB_iota (ir:Fin ROUNDS) (A:State) :
  toB (iota ir A)=Bound24.iota (RC[ir]).toBitVec (toB A):= by
 apply vecExt
 intro j
 unfold Bound24.iota
 rw [toB_idx _ j.val j.isLt,Vector.getElem_set (Nat.zero_lt_succ 24) j.isLt]
 simp only [toB_idx]
 fin_cases j<;>rfl
private theorem toB_round (ir:Fin ROUNDS) (A:State) :
  toB (round ir A)=Bound24.round (RC[ir]).toBitVec (toB A):= by
 unfold round Bound24.round
 rw [toB_iota,toB_chi,toB_rhoPi,toB_theta]
private theorem toB_foldl (is:List (Fin ROUNDS)) (S:State) :
  toB (is.foldl (fun s i=> round i s) S) =
   (is.map fun i=> (RC[i]).toBitVec).foldl (fun s c=> Bound24.round c s) (toB S):= by
 induction is generalizing S with
 | nil=> rfl
 | cons i is ih =>
  simp only [List.foldl_cons,List.map_cons]
  rw [ih,toB_round]
theorem perm (S:State): toB (keccakF S)=Bound24.keccakF (toB S):= by
 rw [keccakF_eq_rounds,rounds,List.drop_zero,List.take_of_length_le (by simp),
  toB_foldl]
 have h: (fins ROUNDS).map (fun i:Fin ROUNDS=> (RC[i]).toBitVec)=Bound24.RC:= by decide +kernel
 rw [h]
 rfl
theorem bit (A:State) (i:Fin 1600) :
  Bound24.scalar (A.bit i)=Bound24.bitsZ (toB A) i:= by
 have eq (j:Fin 25): A.get j=laneOf A j:=rfl
 rw [State.bit,eq,Bound24.bitsZ,Bound24.bit,toB_idx]
 rfl
def input (x: Moments.C26) :=
 State.ofFn fun j=> UInt64.ofBitVec ((Chart.sourceState x)[j])
theorem input_ok (x): toB (input x)=Chart.sourceState x:= by
 apply vecExt
 intro j
 rw [toB_idx]
 have e (A:State) (j:Fin 25): laneOf A j=A.get j:=rfl
 rw [e,input,State.get_ofFn]
 rfl
theorem read_output (x) (i:Fin 1600) :
  Bound24.scalar ((keccakF (input x)).bit i)=Window.Y i x:= by
 rw [bit,perm,input_ok,Chart.agree]; rfl
open Bound24 (baseW bitOf scalar unpack)
open FullCube FullCube.Boolean
theorem inputAffine (i:Fin 1600) :
  (fun x=> scalar ((input x).bit i))∈Window.A:= by
 have eq: (fun x=> scalar ((input x).bit i)) =
   (fun x=> Bound24.bitsZ (Chart.sourceState x) i):= by
  funext x; rw [bit,input_ok]
 rw [eq]; exact Chart.inputLow i
end Official
end
-- FromMatrix
section
set_option maxRecDepth 2000
namespace Official
open Degree Moments FullCube.Boolean
open Bound24 (scalar sxor sand)
open Window (A)
variable {g:Nat}
abbrev Signals (g: ℕ):=C26→Fin (1600+g)→Bool
def trace (w: Signals g) (n:Nat): Values :=
 if h: n<g then fun x=> scalar (w x ⟨1600+n,by omega⟩) else 0
def output (w: Signals g) (v:Fin (1600+g)→Bool) (start:Bool) (x: C26) :=
 scalar ((fins (1600+g)).foldl (fun s i=> xor s (v i&&w x i)) start)
theorem linear_read (w: Signals g)
  (base: ∀ x (i:Fin (1600+g)) (h: i.val<1600),w x i=(input x).bit ⟨i.val,h⟩)
  (k:Nat) (v:Fin (1600+g)→Bool)
  (early: ∀ i,v i=true→i.val<1600+k) (start:Bool) :
  Wire A (trace w) k (output w v start):= by
 have single (i:Fin (1600+g)) (hi: v i=true) :
   Wire A (trace w) k (fun x=>scalar (w x i)):= by
  by_cases h: i.val<1600
  ·simp_rw [base _ i h]
   exact wireBase _ _ (inputAffine _) _
  ·let j:=i.val-1600
   have fit: j<g:= by unfold j;omega
   have eq: trace w j=(fun x=>scalar (w x i)):= by
    rw [trace,dif_pos fit]
    funext x
    rw [show (⟨1600+j,by omega⟩:Fin (1600+g))=i from Fin.ext (by change 1600+(i.val-1600)=i.val;omega)]
   rw [←eq]
   exact wireGate _ _ (by have:=early i hi;unfold j;omega)
 unfold output
 generalize fins (1600+g)=l
 induction l using List.reverseRecOn with
 | nil =>
  apply wireBase
  cases start
  ·exact A.zero_mem
  ·exact one 26 1
 | append_singleton l i ih =>
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,sxor]
  cases e: v i
  ·simpa [show scalar false=0 by rfl] using ih
  ·simp only [Bool.true_and]
   exact wireAdd _ _ ih (single i e)
end Official
open Degree Moments Official
open Bound24 (scalar sand)
open EthLib.Cryptography.Hash.Keccak
theorem sufficient (hits: Window.Matches)
  (g:Nat)
  (a0 b0:Fin g→Bool)
  (a b:Fin g→Fin (1600+g)→Bool)
  (c0:Fin 1600→Bool)
  (c:Fin 1600→Fin (1600+g)→Bool)
  (hcirc: ∀ state:State,
   ∃ w:Fin (1600+g)→Bool,
    (∀ j:Fin (1600+g),
     (∀ h: j.val<1600,w j=state.bit ⟨j.val,h⟩) ∧
     (∀ i:Fin g,j.val=1600+i.val →
      w j =
       ((fins (1600+g)).foldl
        (fun acc u=> xor acc (decide (u.val<1600+i.val)&&a i u&&w u)) (a0 i) &&
        (fins (1600+g)).foldl
        (fun acc u=> xor acc (decide (u.val<1600+i.val)&&b i u&&w u)) (b0 i)))) ∧
    (∀ k:Fin 1600,
     (fins (1600+g)).foldl (fun acc u=> xor acc (c k u&&w u)) (c0 k) =
      (keccakF state).bit k)) :
  1621≤g:= by
 classical
 choose w hw ho using fun x=> hcirc (input x)
 have base (x) (i:Fin (1600+g)) (h: i.val<1600):=(hw x i).1 h
 apply Window.hard hits g (trace w)
 ·intro i hi
  let p:Fin g:= ⟨i,hi⟩
  let earlier (r:Fin (1600+g)→Bool) (j:Fin (1600+g)) :=
   decide (j.val<1600+i)&&r j
  have fit (r:Fin (1600+g)→Bool) (j:Fin (1600+g)) (h: earlier r j=true) :
    j.val<1600+i:=of_decide_eq_true (andIff.mp h).1
  refine ⟨_,_,linear_read w base i _ (fit (a p)) (a0 p),
   linear_read w base i _ (fit (b p)) (b0 p),?_⟩
  funext x
  rw [trace,dif_pos hi,(hw x _).2 p rfl,sand]
  rfl
 ·intro i
  have e: Window.Y i=output w (c i) (c0 i):= by
   funext x
   rw [output,ho x i,read_output]
  rw [e]
  exact linear_read w base g _ (fun j _=>j.isLt) _
end
-- Remap
section
namespace Slabs
open GridW FullCube Moments Blocks
theorem route (j:Fin 1600): dest j.val/457<64 ∧ src j.val/16<128 :=
 of_decide_eq_true (andIff.mp (Window.head_ok j)).2
theorem narrow (rs n w): select rs n w<2^n:= by
 unfold select
 rw [pow2]
 exact Nat.and_le_right.trans_lt (Nat.sub_lt (pos2 _) (by decide: 0<1))
def panels (store: Store) (a:Nat) (i:Fin 1600) :=
 slab (fun u=>store (128*a+u)) i
theorem panel (store: Store) (a:Nat) (i:Fin 1600) (j:Fin 1600) :
  (panels store a i).testBit (dest j.val%457) =
   (highMap lower (fun t=> piece (store t) i)
    (128*a+src j.val/16)).testBit (src j.val%16):= by
 obtain ⟨_,h⟩:=route j
 unfold panels slab
 dsimp only
 rw [selRead _ _ _ _ (modLt _ (by decide))]
 have e:=readBlock (fun t=> piece (store t) i) (fun _=>piece_bound _ _)
  a (fins 7) h (modLt (src j.val) (by decide: 0<16))
 rw [divMod] at e
 exact e
theorem allBits (store: Store) (i:Fin 1600) (f:Nat→Nat)
  (fit: ∀ a<64,f a=panels store a i) (bound: ∀ a,f a<2^457) (j:Fin 1600) :
  (result f).testBit j.val=(moments store i).testBit (Window.headPos j.val):= by
 obtain ⟨ha,hr⟩:=route j
 let z:= fun t=> piece (store t) i
 let t:=128*(dest j.val/457)+src j.val/16
 let b:=src j.val%16
 have N: t<8192:= by unfold t;omega
 have e:=readPanel (highMap lower z) f bound hr
  (modLt (dest j.val) (by decide: 0<457)) (b:=b)
  (fun a h=>by rw [fit a h];exact panel store a i j) (fins 6) ha
 rw [divMod] at e
 have r: (moments store i).testBit (16*t+b)=
   (highMap (fins 13) z t).testBit b :=
  PackedHigh.mapRead _ z (fun _ =>piece_bound _ _) ⟨t,N⟩ ⟨b,modLt _ (by decide)⟩
 unfold result
 dsimp only
 rw [selRead _ _ _ _ j.isLt]
 change _=(moments store i).testBit (Window.headPos j.val)
 exact e.trans ((shuffle z t b N).trans r.symm)
end Slabs
end
-- Stitch
section
namespace Slabs
open FullCube Moments Blocks
theorem congrFields (f g:Nat→Nat) (d w:Nat) (same: ∀ t<d,f t=g t) :
  packN f w d=packN g w d:= by
 induction d generalizing f g with
 | zero=> rfl
 | succ d ih =>
  rw [packN,packN,same 0 (by omega)]
  rw [ih (fun t=>f (t+1)) (fun t=>g (t+1)) (fun t ht=>same (t+1) (by omega))]
theorem congrSlab (f g: Store) (same: ∀ t<128,f t=g t) (i:Fin 1600) :
  slab f i=slab g i:= by
 have e: gather 16 7 (fun u=>piece (f u) i)=gather 16 7 (fun u=>piece (g u) i):= by
  simp only [gather,Split.subtree_ok,Split.rangeF,Nat.zero_add]
  apply congrFields
  intro t ht
  rw [same t ht]
 simp only [slab,e]
def Good (p n:Nat) (data: Data): Prop :=
 ∀ a<n,∀ i:Fin 1600,data a i.val=panels compress (p+a) i
theorem fromBlock {p:Nat} {store: Store} {row:Nat→Nat}
  (valid: Valid (128*p) 128 store) (fits: Fits store row 0 1600) :
  Good p 1 (fun _=>row):= by
 intro a ha i
 rw [show a=0 by omega,Nat.add_zero]
 have same:=fits i
 simp only [Nat.zero_add,dif_pos i.isLt] at same
 exact same.symm.trans (congrSlab _ _ valid i)
theorem glue {p n:Nat} {l r: Data} (lhs: Good p n l) (rhs: Good (p+n) n r) :
  Good p (n+n) (combine n l r):= by
 intro a ha i
 rw [combine]
 split
 ·exact lhs _ (by omega) _
 ·rw [rhs _ (by omega),show p+n+(a-n)=p+a by omega]
def EndCheck (d: Data) (a w:Nat) :=
 ∀ j:Fin w,Window.sample (a+j.val)=finalRead d (a+j.val)
theorem append {d: Data} {a w u:Nat}
  (lo: EndCheck d a w) (hi: EndCheck d (a+w) u): EndCheck d a (w+u):= by
 intro j
 by_cases h: j.val<w
 ·exact lo ⟨j.val,h⟩
 ·have h':= hi ⟨j.val-w,by omega⟩
  simpa only [show a+w+(j.val-w)=a+j.val by omega] using h'
theorem finish (d: Data) (valid: Good 0 64 d) (h: EndCheck d 0 1600): Window.Matches:= by
 intro i j
 have hi: Window.sample i.val=finalRead d i.val:= by simpa only [Nat.zero_add] using h i
 rw [hi,finalRead]
 refine allBits compress i _ ?_ ?_ j
 ·intro a ha
  rw [if_pos ha,valid _ ha,Nat.zero_add]
 ·intro a
  split
  ·rename_i ha
   rw [valid _ ha]
   exact narrow _ _ _
  ·exact pos2 _
end Slabs
end
-- AllPanels
section
namespace Slabs
open Blocks
open Lean Elab Command in
elab "certify_groups" : command => do
 let rec build (a d:Nat): CommandElabM Term:= do
  let i:=Syntax.mkNumLit (toString a)
  match d with
  | 0 =>
   let ref:= fun (s: String)=> mkIdent (`Dense ++ .mkSimple (s ++ toString (128*a)))
   let v := ref "cert"
   let h := ref "checked"
   `((@fromBlock $i _ _ $v $h))
  | j+1 =>
   let m:=2^j
   let w:=Syntax.mkNumLit (toString m)
   let l ← build a j
   let r ← build (a+m) j
   `((@glue $i $w _ _ $l $r))
 let f ← build 0 6
 let id:=mkIdent `good
 elabCommand (← `(theorem $id : Good 0 64 allData := $f))
certify_groups
end Slabs
end
-- Compare
section
set_option maxHeartbeats 0
namespace Slabs
open Blocks
def link (k a b:Nat):=Nat.lor a (Nat.shiftLeft b k)
open Lean Elab Command in
elab "join_slices" : command => do
 let op:=mkIdent `transform
 let i:=mkIdent `index
 let k:=mkIdent `offset
 let rec build (a d:Nat): CommandElabM Term:= do
  match d with
  | 0 =>
   let f := mkIdent (`Dense ++ .mkSimple ("reader" ++ toString (128*a)))
   `(Stripe.answer ($op $f $i) $k)
  | j+1 =>
   let m:=2^j
   let w:=Syntax.mkNumLit (toString (457*m))
   let l ← build a j
   let r ← build (a+m) j
   `(link $w $l $r)
 let f ← build 0 6
 let id:=mkIdent `groupInputs
 elabCommand (← `(noncomputable def $id ($op : (Nat→Nat)→Nat→Nat) ($i $k : Nat) := $f))
join_slices
noncomputable def grouped (op:(Nat→Nat)→Nat→Nat) (index offset:Nat):=select finalRoutes 1600 (stepQ 457 6 0 (stepQ 457 6 1 (stepQ 457 6 2 (stepQ 457 6 3 (stepQ 457 6 4 (stepQ 457 6 5 (groupInputs op index offset)))))))
theorem readVia (op:(Nat→Nat)→Nat→Nat) (n:Nat): finalRead (liftedData op) n=grouped op (n/64) (n%64):= by rfl
def PanelCheck (k:Nat) :=
 ∀ j:Fin 64,Window.sample (64*k+j.val)=grouped Stripe.paint k j.val
theorem bridge {k:Nat} (a: PanelCheck k): EndCheck allData (64*k) 64:= by
 intro j
 rw [allData,readVia,show (64*k+j.val)/64=k by omega,show (64*k+j.val)%64=j.val by omega]
 exact a j
open Lean Elab Command in
elab "check_slices" : command => do
 let num:= fun (a:Nat)=> Syntax.mkNumLit (toString a)
 let rec build (a n:Nat): CommandElabM Term:= do
  if n≤1 then
   let id := mkIdent (.mkSimple ("leaf" ++ toString a))
   let i:=num a
   elabCommand (← `(theorem $id : PanelCheck $i := by unfold PanelCheck; decide +kernel))
   `(bridge $id)
  else
   let m:=n/2
   let l ← build a m
   let r ← build (a+m) (n-m)
   let i:=num (64*a)
   let w:=num (64*m)
   let u:=num (64*(n-m))
   `((@Slabs.append allData $i $w $u $l $r))
  termination_by n
  decreasing_by all_goals omega
 let f ← build 0 25
 let id:=mkIdent `compared
 elabCommand (← `(theorem $id : EndCheck allData 0 1600 := $f))
check_slices
end Slabs
end
-- Complete
section
namespace Window
theorem complete: Matches:=Slabs.finish Slabs.allData Slabs.good Slabs.compared
end Window
end
end

-- Main
section
open EthLib.Cryptography.Hash.Keccak

theorem keccakF_xor_and_circuit_ge_1621
    (g : Nat)
    (a0 b0 : Fin g → Bool)
    (a b : Fin g → Fin (1600 + g) → Bool)
    (c0 : Fin 1600 → Bool)
    (c : Fin 1600 → Fin (1600 + g) → Bool)
    (hcirc : ∀ state : State,
      ∃ w : Fin (1600 + g) → Bool,
        (∀ j : Fin (1600 + g),
          (∀ h : j.val < 1600, w j = state.bit ⟨j.val, h⟩) ∧
          (∀ i : Fin g, j.val = 1600 + i.val →
            w j =
              ((List.finRange (1600 + g)).foldl
                (fun acc u => xor acc (decide (u.val < 1600 + i.val) && a i u && w u)) (a0 i) &&
               (List.finRange (1600 + g)).foldl
                (fun acc u => xor acc (decide (u.val < 1600 + i.val) && b i u && w u)) (b0 i)))) ∧
        (∀ k : Fin 1600,
          (List.finRange (1600 + g)).foldl (fun acc u => xor acc (c k u && w u)) (c0 k) =
            (keccakF state).bit k)) :
    1621 ≤ g := by
  exact sufficient Window.complete g a0 b0 a b c0 c hcirc
end

end B_2b0dc66b18349e6cb2ef7f83b05b6b6930574be222e17942af03b2832e39e0ad
