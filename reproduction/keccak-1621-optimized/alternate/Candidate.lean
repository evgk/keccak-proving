import Init
import EthLib.Cryptography.Proofs.Hash.Keccak.Permutation
import EthLib.Cryptography.Proofs.Hash.Keccak.Rounds
import EthLib.Cryptography.Proofs.Hash.Keccak.State
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Eval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace B_eb7c7490137ee3e9c94380df8f6576cc7133b6ba6b85977a138ff87256d03ab8
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
/- Full-round Keccak-f[1600] in the chronological XOR-AND model.
A suffix of at most 1599 gates disappears under some nonzero mask of
the 1600 outputs. A 21-gate prefix then has degree at most 22. A rank
test on high coefficients of a 26-dimensional restriction excludes it.

We specialize the filtration of PR 826, building on PRs 10, 404, 476, 511
and 519. PR 257 motivates the 26-variable certificate. PR 855 studies
the minimum support for degree certificates. Here the permutation,
coefficient extraction, witness bits and rank are all checked in Lean.
The local commands produce ordinary def and theorem declarations.
Every computed table is untrusted until its equality proof is checked.
-/

set_option Elab.async false
set_option linter.all false

set_option maxHeartbeats 2000000

-- Found
section
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
-- The prefix saturation and affine-product dimension arguments reuse PR 511.
-- The Boolean monomial representation adapts the work of using-system in PR 476.
namespace SaturatedDegree
abbrev F := ZMod 2
abbrev Sig (X : Type) := X → F

variable {X : Type} (A : Submodule F (Sig X)) (g : Nat → Sig X)

/-- All affine combinations available after the first m AND gates. -/
def Wire (m : Nat) (f : Sig X) : Prop :=
  ∀ P : Sig X → Prop, (∀ a ∈ A, P a) → (∀ i < m, P (g i)) →
    (∀ a b, P a → P b → P (a+b)) → P f

theorem wireBase {a : Sig X} (ha : a ∈ A) (m : Nat) : Wire A g m a :=
  fun _ base _ _ => base a ha

theorem wireGate {i m : Nat} (h : i < m) : Wire A g m (g i) :=
  fun _ _ gate _ => gate i h

theorem wireAdd {m : Nat} {a b : Sig X} (ha : Wire A g m a) (hb : Wire A g m b) :
    Wire A g m (a+b) := fun P base gate add => add a b (ha P base gate add) (hb P base gate add)

theorem twice (a : Sig X) : a+a = 0 := by
  funext x
  change a x + a x = 0
  have h : (2:F)=0 := by decide
  rw [←two_mul,h,zero_mul]

/-- A wire either omits the last gate or has coefficient one at it. -/
theorem splitWire {m : Nat} {f : Sig X} (h : Wire A g (m+1) f) :
    Wire A g m f ∨ ∃ a, Wire A g m a ∧ f=g m+a := by
  apply h
  · intro a ha; exact Or.inl (wireBase A g ha m)
  · intro i hi
    by_cases e : i=m
    · subst i
      exact Or.inr ⟨0,wireBase A g A.zero_mem m,(add_zero _).symm⟩
    · exact Or.inl (wireGate A g (by omega))
  · intro a b ha hb
    rcases ha with ha|⟨u,hu,rfl⟩ <;> rcases hb with hb|⟨v,hv,rfl⟩
    · exact Or.inl (wireAdd A g ha hb)
    · exact Or.inr ⟨a+v,wireAdd A g ha hv,by ac_rfl⟩
    · exact Or.inr ⟨u+b,wireAdd A g hu hb,by ac_rfl⟩
    · have e : (g m+u)+(g m+v)=u+v := by
        calc _ = (g m+g m)+(u+v) := by ac_rfl
             _ = _ := by rw [twice,zero_add]
      rw [e]; exact Or.inl (wireAdd A g hu hv)

end SaturatedDegree
end

-- Layer
section
open SaturatedDegree Module
namespace WeightedPrefix
variable {X : Type} {L B : Submodule F (Sig X)} {d : ℕ} {x y z : Sig X}

/-- Products of at most d available wires and sums of such products. -/
inductive Tier (L : Submodule F (Sig X)) : ℕ → Sig X → Prop where
  | zero (d : ℕ) : Tier L d 0
  | one : Tier L 0 1
  | weaken {d e : ℕ} {f : Sig X} : Tier L d f → d ≤ e → Tier L e f
  | add {d : ℕ} {f g : Sig X} : Tier L d f → Tier L d g → Tier L d (f+g)
  | light {d : ℕ} {a f : Sig X} : a ∈ L → Tier L d f → Tier L (d+1) (a*f)

theorem light (h : x∈L) : Tier L 1 x := by simpa using Tier.light h Tier.one

theorem idem (z : Sig X) : z*z=z := by
  funext j
  exact (by decide : ∀ a : F, a*a=a) (z j)

theorem mark_mul (z a f : Sig X) :
    z*((z+a)*f)=z*f+a*(z*f) := by
  rw [add_mul,mul_add,←mul_assoc,idem,mul_left_comm z a]

/-- Substitution charges one unit even if arbitrarily many factors contain
the same pivot. The second estimate handles that pivot in advance. -/
theorem transport (hz : Tier B 2 z) (small : ∀ f∈L, f∈B ∨ ∃ u∈B, f=z+u)
    (h : Tier L d x) : Tier B (d+1) x ∧ Tier B (d+2) (z*x) := by
  induction h with
  | zero d => exact ⟨.zero _, by rw [mul_zero]; exact .zero _⟩
  | one =>
    refine ⟨.weaken .one (by omega),?_⟩
    rw [mul_one]
    exact hz
  | weaken h he ih => exact ⟨ih.1.weaken (by omega),ih.2.weaken (by omega)⟩
  | add _ _ ih ig => exact ⟨ih.1.add ig.1,by rw [mul_add]; exact ih.2.add ig.2⟩
  | @light j a f ha _ ih =>
    rcases small a ha with ha | ⟨u,hu,rfl⟩
    · refine ⟨.light ha ih.1,?_⟩
      rw [mul_left_comm]
      exact (Tier.light ha ih.2).weaken (by omega)
    · rw [mark_mul,add_mul]
      exact ⟨.add (ih.2.weaken (by omega)) (.light hu ih.1),
        .add (ih.2.weaken (by omega)) ((Tier.light hu ih.2).weaken (by omega))⟩
end WeightedPrefix
end

-- Wire
section
namespace SaturatedDegree
open Module
open scoped BigOperators
variable {X : Type} (A : Submodule F (Sig X)) (g : Nat → Sig X)

def available (m : Nat) : Submodule F (Sig X) where
  carrier := {f | Wire A g m f}
  zero_mem' := wireBase A g A.zero_mem m
  add_mem' := wireAdd A g
  smul_mem' := by
    intro c f hf
    have cases : ∀ v : F,v=0 ∨ v=1 := by decide
    rcases cases c with rfl|rfl
    · simpa using wireBase A g A.zero_mem m
    · simpa using hf

def component {r : Nat} (Y : Fin r → Sig X) : (Fin r → F) →ₗ[F] Sig X where
  toFun b := ∑ i,b i • Y i
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a b := by simp [Finset.smul_sum,mul_smul]

-- There are more output masks than sets of suffix wires. If two masks
-- give the same suffix, their difference is a nonzero mask on the prefix.
theorem cheap_component {r k m : Nat} (Y : Fin r → Sig X)
    (out : ∀ j, Wire A g k (Y j)) (short : k-m<r) :
    ∃ b : Fin r→F, b≠0 ∧ Wire A g m (component Y b) := by
  classical
  let W := available A g m
  let U := available A g k
  let J := fun i : Fin (k-m) => g (m+i.val)
  have represent (b : Fin r → F) : ∃ c : Fin (k-m) → F, component Y b - component J c ∈ W := by
    have inU : component Y b ∈ U := by
      change (∑ i, b i • Y i) ∈ U
      exact U.sum_mem (fun i _ => U.smul_mem _ (out i))
    refine (show Wire A g k _ from inU) (fun f => ∃ c, f - component J c ∈ W) ?_ ?_ ?_
    · intro a ha
      exact ⟨0, by simpa using (show a∈W from wireBase A g ha m)⟩
    · intro i hi
      by_cases e : i<m
      · exact ⟨0, by simpa using (show g i∈W from wireGate A g e)⟩
      · let j : Fin (k-m) := ⟨i-m,by omega⟩
        have h : J j=g i := by simp [J,j,show m+(i-m)=i by omega]
        refine ⟨fun x => if x=j then 1 else 0,?_⟩
        simp [component,h]
    · rintro u v ⟨a,ha⟩ ⟨b,hb⟩
      exact ⟨a+b,by rw [map_add,add_sub_add_comm]; exact W.add_mem ha hb⟩
  choose c hc using represent
  have lt : Fintype.card (Fin (k-m) → F) < Fintype.card (Fin r → F) := by
    simp only [Fintype.card_fun,Fintype.card_fin,F,ZMod.card]
    exact Nat.pow_lt_pow_right (by decide) short
  obtain ⟨x,y,h,e⟩ := Fintype.exists_ne_map_eq_of_card_lt c lt
  refine ⟨x-y, sub_ne_zero.mpr h, ?_⟩
  have a := W.sub_mem (hc x) (hc y)
  rw [e,sub_sub_sub_cancel_right] at a
  rw [map_sub]
  exact a
end SaturatedDegree
end

-- Reduction
section
open SaturatedDegree Module Submodule

namespace WeightedPrefix
variable {X : Type} {d : ℕ} {x : Sig X}

-- Eliminate the final product, then repeat on the shorter prefix.
-- A single extra unit of degree suffices for each substitution.
theorem progress (A : Submodule F (Sig X)) (g : ℕ → Sig X) (m : ℕ)
    (gates : ∀ i<m, ∃ a b, Wire A g i a ∧ Wire A g i b ∧ g i=a*b)
    (h : Tier (available A g m) d x) : Tier A (d+m) x := by
  induction m generalizing d with
  | zero =>
    have base : available A g 0=A := by
      apply le_antisymm
      · intro f hf
        exact (show Wire A g 0 f from hf) (fun z=>z∈A)
          (fun _ ha=>ha) (fun _ e=>by omega) (fun _ _ ha hb=>A.add_mem ha hb)
      · exact fun _ ha=>wireBase A g ha 0
    rw [base] at h
    exact h
  | succ m ih =>
    let W := available A g m
    obtain ⟨a,b,ha,hb,hg⟩ := gates m (by omega)
    have hz : Tier W 2 (g m) := by
      rw [hg]
      exact Tier.light ha (light hb)
    have step := (transport hz (fun _ he => splitWire A g he) h).1
    exact (ih (fun i hi=>gates i (by omega)) step).weaken (by omega)

theorem flag (A : Submodule F (Sig X)) (g : ℕ → Sig X) (m : ℕ)
    (gates : ∀ i<m, ∃ a b, Wire A g i a ∧ Wire A g i b ∧ g i=a*b)
    (h : Wire A g m x) : Tier A (m+1) x := by
  exact (progress A g m gates (light h)).weaken (by omega)
end WeightedPrefix
end

-- Lanes
section
set_option maxRecDepth 131072
namespace Bound24

abbrev Lane := BitVec 64
abbrev State := Vector Lane 25

/-- Round constants `RC[0..23]` (FIPS 202 §3.2.5 / XKCP). -/
def RC : List Lane := ([
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
  0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008
] : List ℕ).map (BitVec.ofNat 64)

/-- `rho` rotation offsets by lane index `x + 5 * y` (FIPS 202 Table 2, mod 64). -/
def rhoOff (i : ℕ) : ℕ :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56,
    14].getD i 0

/-- Total lane accessor `(x mod 5, y mod 5)`. -/
def ln (a : State) (x y : ℕ) : Lane :=
  a[(x % 5 + 5 * (y % 5)) % 25]'(Nat.mod_lt _ (Nat.zero_lt_succ 24))

def lx (a b : Lane) : Lane := a ^^^ b

def col (a : State) (x : ℕ) : Lane :=
  lx (lx (lx (lx (ln a x 0) (ln a x 1)) (ln a x 2)) (ln a x 3)) (ln a x 4)

def theta (a : State) : State :=
  Vector.ofFn fun i : Fin 25 =>
    lx (lx a[i] (col a (i.val + 4))) ((col a (i.val + 1)).rotateLeft 1)

def rhoPi (a : State) : State :=
  Vector.ofFn fun d : Fin 25 =>
    let s := (d.val % 5 + 3 * (d.val / 5)) % 5 + 5 * (d.val % 5)
    (ln a s (s / 5)).rotateLeft (rhoOff s)

def chi (a : State) : State :=
  Vector.ofFn fun i : Fin 25 =>
    lx a[i] ((~~~ (ln a (i.val + 1) (i.val / 5))) &&& ln a (i.val + 2) (i.val / 5))

def iota (rc : Lane) (a : State) : State :=
  a.set 0 (lx (a[0]'(Nat.zero_lt_succ 24)) rc) (Nat.zero_lt_succ 24)

def round (rc : Lane) (a : State) : State := iota rc (chi (rhoPi (theta a)))

def rounds (rcs : List Lane) (a : State) : State := rcs.foldl (fun s rc => round rc s) a

/-- Full 24-round `Keccak-f[1600] = Keccak-p[1600, 24]`. -/
def keccakF (a : State) : State := rounds RC a

def bit (s : State) (j : Fin 1600) : Bool :=
  (s[j.val / 64]'(Nat.div_lt_of_lt_mul j.isLt)).getLsbD (j.val % 64)

def bitsZ (s : State) : Fin 1600 → ZMod 2 := fun j => if bit s j then 1 else 0
abbrev BF (n : ℕ) := (Fin n → ZMod 2) → ZMod 2

abbrev F := ZMod 2
abbrev Input := Fin 1600 → F
abbrev Signal := BF 1600
abbrev Wires := Fin 25 → Fin 64 → Signal

def scalar (b : Bool) : F := if b then 1 else 0
theorem sxor (a b : Bool) : scalar (a ^^ b) = scalar a + scalar b := by
  cases a <;> cases b <;> decide
theorem sand (a b : Bool) : scalar (a && b) = scalar a * scalar b := by
  cases a <;> cases b <;> decide
theorem snot (a : Bool) : scalar (!a) = 1 + scalar a := by cases a <;> decide

def idx (x y : ℕ) : Fin 25 := ⟨(x%5+5*(y%5))%25,by omega⟩
def wire (i : Fin 25) (z : Fin 64) : Fin 1600 := ⟨64*i.val+z.val,by omega⟩
def laneOf (j : Fin 1600) : Fin 25 := ⟨j.val/64,by omega⟩
def bitOf (j : Fin 1600) : Fin 64 := ⟨j.val%64,by omega⟩
theorem unpack (j : Fin 1600) : wire (laneOf j) (bitOf j) = j := by
  apply Fin.ext; simp [wire,laneOf,bitOf,Nat.div_add_mod]

def reindex (r : Nat) (z : Fin 64) : Fin 64 :=
  ⟨if z.val < r%64 then 64-r%64+z.val else z.val-r%64,by split <;> omega⟩
theorem rotated (a : Lane) (r : ℕ) (z : Fin 64) :
    (a.rotateLeft r).getLsbD z.val = a.getLsbD (reindex r z).val := by
  simp [reindex, z.isLt]; split <;> rfl

def zeroWire : Wires := fun i z x => x (wire i z)
def colW (w : Wires) (x : Nat) (z : Fin 64) : Signal :=
  w (idx x 0) z + w (idx x 1) z + w (idx x 2) z + w (idx x 3) z + w (idx x 4) z
def thetaW (w : Wires) : Wires := fun i z =>
  w i z + colW w (i.val+4) z + colW w (i.val+1) (reindex 1 z)
def src (d : Fin 25) : ℕ := (d.val%5+3*(d.val/5))%5+5*(d.val%5)
def rhoW (w : Wires) : Wires := fun i z =>
  w (idx (src i) (src i/5)) (reindex (rhoOff (src i)) z)
def near (i : Fin 25) (n : ℕ) := idx (i.val+n) (i.val/5)
def chiGate (w : Wires) (i : Fin 25) (z : Fin 64) : Signal :=
  (1 + w (near i 1) z) * w (near i 2) z
def chiW (w : Wires) : Wires := fun i z => w i z + chiGate w i z
def iotaW (rc : Lane) (w : Wires) : Wires := fun i z =>
  if i.val=0 then w i z + (fun _ => scalar (rc.getLsbD z.val)) else w i z
def roundW (rc : Lane) (w : Wires) : Wires := iotaW rc (chiW (rhoW (thetaW w)))

def Matches (w : Wires) (s : State) (x : Input) : Prop :=
  ∀ i z, w i z x = scalar ((s[i.val]'i.isLt).getLsbD z.val)

theorem matches_initial (s : State) : Matches zeroWire s (bitsZ s) := by
  intro i z
  have d : (64*i.val+z.val)/64=i.val := by omega
  have m : (64*i.val+z.val)%64=z.val := by omega
  simp [zeroWire,bitsZ,bit,wire,d,m,scalar]

theorem matches_col {w : Wires} {s : State} {x : Input} (hw : Matches w s x)
    (n : ℕ) (z : Fin 64) : colW w n z x = scalar ((col s n).getLsbD z.val) := by
  unfold Matches at hw
  simp only [colW,Pi.add_apply,hw,col,lx,BitVec.getLsbD_xor,sxor]
  rfl

theorem matches_theta {w : Wires} {s : State} {x : Input} (hw : Matches w s x) :
    Matches (thetaW w) (theta s) x := by
  unfold Matches at hw
  intro i z
  simp only [thetaW,Pi.add_apply,hw,matches_col hw,theta,lx,Vector.getElem_ofFn,
    BitVec.getLsbD_xor,sxor,rotated]
  rfl

theorem matches_rho {w : Wires} {s : State} {x : Input} (hw : Matches w s x) :
    Matches (rhoW w) (rhoPi s) x := by
  unfold Matches at hw
  intro i z
  simp only [rhoW,hw,rhoPi,Vector.getElem_ofFn,rotated]; rfl

theorem matches_chi {w : Wires} {s : State} {x : Input} (hw : Matches w s x) :
    Matches (chiW w) (chi s) x := by
  unfold Matches at hw
  intro i z
  simp only [chiW,chiGate,Pi.add_apply,Pi.mul_apply,Pi.one_apply,hw,chi,lx,Vector.getElem_ofFn,
    BitVec.getLsbD_xor,sxor,BitVec.getLsbD_and,sand,BitVec.getLsbD_not,z.isLt,
    decide_true,Bool.true_and,snot]
  rfl

theorem matches_iota (rc : Lane) {w : Wires} {s : State} {x : Input} (hw : Matches w s x) :
    Matches (iotaW rc w) (iota rc s) x := by
  unfold Matches at hw
  intro i z
  by_cases e : i.val=0
  · have eq : i=0 := Fin.ext e
    subst i
    simp only [iotaW,Fin.val_zero,ite_true,Pi.add_apply,hw,iota,lx,Vector.getElem_set_self,
      BitVec.getLsbD_xor,sxor]
  · simp only [iotaW,if_neg e,iota,Vector.getElem_set,if_neg (Ne.symm e),hw]

theorem matches_round (rc : Lane) {w : Wires} {s : State} {x : Input} (hw : Matches w s x) :
    Matches (roundW rc w) (round rc s) x :=
  matches_iota rc (matches_chi (matches_rho (matches_theta hw)))

def runW (cs : List Lane) (w : Wires) := cs.foldl (fun u c => roundW c u) w
theorem fold_relation {A B C : Type} (p : A → B → Prop) (f : A → C → A)
    (g : B → C → B) (step : ∀ a b c, p a b → p (f a c) (g b c)) (cs : List C)
    (a : A) (b : B) (h : p a b) : p (cs.foldl f a) (cs.foldl g b) := by
  induction cs generalizing a b with
  | nil => exact h
  | cons c cs ih => exact ih (f a c) (g b c) (step a b c h)

theorem matches_run (cs : List Lane) (w : Wires) (s : State) (x : Input)
    (h : Matches w s x) : Matches (runW cs w) (rounds cs s) x :=
  fold_relation (fun u a => Matches u a x) (fun u c => roundW c u) (fun a c => round c a)
    (fun u a c hu => matches_round (w := u) (s := a) (x := x) c hu) cs w s h
end Bound24
end

-- Front
section
set_option maxRecDepth 131072
namespace SinglePlane
def make (i : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => let d := 2^k; let w := make i k
          if i=k then (2^d-1) <<< d else (w &&& (2^d-1)) ||| (w <<< d)
theorem bit {i k q : Nat} (hi : i<k) (hq : q<2^k) : (make i k).testBit q=q.testBit i := by
  induction k generalizing q with
  | zero => omega
  | succ k ih =>
    have fit : q<2^k+2^k := by simpa only [Nat.pow_succ,Nat.mul_two] using hq
    by_cases same : i=k
    · subst i
      rw [make,if_pos rfl,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
      by_cases h : 2^k≤q
      · simp [h,show q-2^k<2^k by omega,Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h hq]
      · simp [h,Nat.testBit_lt_two_pow (Nat.lt_of_not_ge h)]
    · have lt : i<k := by omega
      rw [make,if_neg same,Nat.testBit_or,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft]
      by_cases h : q<2^k
      · simp [h,not_le.mpr h,ih lt h]
      · have ge : 2^k≤q := by omega
        simp only [h,decide_false,Bool.and_false,decide_eq_true ge,Bool.true_and,Bool.false_or,ih lt (by omega : q-2^k<2^k)]
        conv_rhs => rw [show q=2^k+(q-2^k) by omega]
        exact (Nat.testBit_two_pow_add_gt lt _).symm
end SinglePlane
open Bound24
namespace FullCube
namespace BooleanDegree
open Finset Submodule
abbrev Cube (n : ℕ) := Finset (Fin n)
abbrev Value (n : ℕ) := Cube n → F
variable {n : ℕ}
def mon (a t : Cube n) : F := if a⊆t then 1 else 0
def low (n d : ℕ) : Submodule F (Value n) := span F (Set.range fun a : {t : Cube n // t.card≤d} => mon a.val)
theorem basis {a : Cube n} {d : ℕ} (size : a.card≤d) : mon a∈low n d := subset_span ⟨⟨a,size⟩,rfl⟩
theorem mono {d e : ℕ} (le : d≤e) : low n d≤low n e := by
  apply span_le.mpr; rintro _ ⟨a,rfl⟩; exact basis (a.property.trans le)
theorem monMul (a b : Cube n) : mon a*mon b=mon (a∪b) := by
  funext t
  by_cases ha : a⊆t <;> by_cases hb : b⊆t <;> simp [mon,Finset.union_subset_iff,ha,hb]
theorem one (n d : ℕ) : (1:Value n)∈low n d := by
  rw [←show mon ∅=(1:Value n) from funext fun x => by simp [mon]]
  exact basis (by simp)
theorem product {f g : Value n} {a b : ℕ} (hf : f∈low n a) (hg : g∈low n b) : f*g∈low n (a+b) := by
  induction hf using span_induction with
  | mem x hx =>
    obtain ⟨p,rfl⟩ := hx
    induction hg using span_induction with
    | mem y hy =>
      obtain ⟨q,rfl⟩ := hy; rw [monMul]
      exact basis ((Finset.card_union_le ..).trans (Nat.add_le_add p.property q.property))
    | zero => simp
    | add _ _ _ _ hx hy => simpa [mul_add] using (low n _).add_mem hx hy
    | smul _ _ _ hx => simpa [mul_smul_comm] using (low n _).smul_mem _ hx
  | zero => simp
  | add _ _ _ _ hx hy => simpa [add_mul] using (low n _).add_mem hx hy
  | smul _ _ _ hx => simpa [smul_mul_assoc] using (low n _).smul_mem _ hx
def changeAt {n : ℕ} (i : Fin n) (f : Value n) (x : Cube n) : F := if i∈x then f x+f (x.erase i) else f x
def diff (i : Fin n) : Value n →ₗ[F] Value n where
  toFun := changeAt i
  map_add' f g := by funext x; by_cases h : i∈x <;> simp [changeAt,h]; ac_rfl
  map_smul' c f := by funext x; by_cases h : i∈x <;> simp [changeAt,h,mul_add]
def changes : List (Fin n) → Value n →ₗ[F] Value n
  | [] => LinearMap.id
  | i::js => (diff i).comp (changes js)
def agrees (a S x : Cube n) := a⊆x ∧ x∩S⊆a
instance (a S x : Cube n) : Decidable (agrees a S x) := inferInstanceAs (Decidable (_ ∧ _))
theorem diffMon (a S : Cube n) (i : Fin n) (fresh : i∉S) (x : Cube n) :
    changeAt i (fun t => if agrees a S t then 1 else 0) x = if agrees a (insert i S) x then 1 else 0 := by
  have add : agrees a (insert i S) x ↔ agrees a S x ∧ (i∈x → i∈a) := by
    simp only [agrees,Finset.subset_iff,Finset.mem_inter,Finset.mem_insert]; grind
  have rem : agrees a S (x.erase i) ↔ agrees a S x ∧ i∉a := by
    simp only [agrees,Finset.subset_iff,Finset.mem_inter,Finset.mem_erase]; grind
  rw [changeAt]; simp only [add,rem]
  by_cases hx : i∈x <;> by_cases ha : i∈a <;> by_cases h : agrees a S x <;> simp [hx,ha,h]; decide
theorem onMon (a : Cube n) (js : List (Fin n)) (h : js.Nodup) :
    changes js (mon a) = fun x => if agrees a js.toFinset x then 1 else 0 := by
  induction js with
  | nil => funext x; simp [changes,agrees,mon]
  | cons i js ih =>
    rw [List.nodup_cons] at h
    funext x; change changeAt i (changes js (mon a)) x=_
    rw [ih h.2,diffMon a _ i (by simpa using h.1),List.toFinset_cons]
def coefficient (u : Cube n) := (LinearMap.proj u (R:=F) (φ:=fun _ : Cube n => F)).comp (changes (List.finRange n))
theorem kills (u : Cube n) (d : ℕ) (large : d<u.card) {f : Value n} (hf : f∈low n d) : coefficient u f=0 := by
  have h : low n d≤LinearMap.ker (coefficient u) := by
    apply Submodule.span_le.mpr; rintro _ ⟨a,rfl⟩
    change changes (List.finRange n) (mon a.val) u=0
    rw [onMon _ _ (List.nodup_finRange n)]
    have all : (List.finRange n).toFinset=univ := by ext; simp
    have ne : a.val ≠ u := by intro e; have := a.property; rw [e] at this; omega
    simp [all,agrees,← Finset.Subset.antisymm_iff,ne]
  exact h hf
end BooleanDegree
open BooleanDegree Module LinearMap Finset
set_option maxRecDepth 131072
def number {n : ℕ} (x : Cube n) : ℕ := ∑ i ∈ x, 2^i.val
theorem indexBit {n : ℕ} (x : Cube n) (i : Fin n) : (number x).testBit i.val = true ↔ i∈x := by
  let keys := x.map Fin.valEmbedding
  have num : number x = ∑ j ∈ keys, 2^j := by simp [keys,number]
  rw [num, ← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
  simpa [keys, Fin.val_inj]
def fields (src : Nat → Nat) (w : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => src 0 ||| (fields (fun i => src (i+1)) w k <<< w)
theorem fieldsBit (src : Nat → Nat) (w : Nat) (bound : ∀ i,src i<2^w) (k i j : Nat)
    (hi : i<k) (hj : j<w) : (fields src w k).testBit (w*i+j)=(src i).testBit j := by
  induction k generalizing i src with
  | zero => omega
  | succ k ih =>
    rw [fields,Nat.testBit_or,Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [not_le.mpr hj]
    | succ i =>
      have ge : w≤w*(i+1)+j := by rw [Nat.mul_succ]; omega
      have z := Nat.testBit_lt_two_pow ((bound 0).trans_le (Nat.pow_le_pow_right (by decide) ge))
      rw [z,Bool.false_or,decide_eq_true ge,Bool.true_and,show w*(i+1)+j-w=w*i+j by rw [Nat.mul_succ]; omega]
      exact ih _ (fun n => bound (n+1)) i (by omega)
end FullCube
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
namespace Balanced
open FullCube
def rangeF (f : Nat → Nat) (w a n : Nat) := fields (fun j => f (a+j)) w n
theorem zeroR (f w a) : rangeF f w a 0=0 := rfl
theorem succR (f w a n) : rangeF f w a (n+1)= f a ||| (rangeF f w (a+1) n <<< w) := by
  simp only [rangeF,fields,Nat.add_zero,show (fun i => f (a+(i+1))) = (fun i => f ((a+1)+i)) by funext i; congr 1; omega]
theorem appendR (f w a n m) : rangeF f w a (n+m)=rangeF f w a n ||| (rangeF f w (a+n) m <<< (w*n)) := by
  induction n generalizing a with
  | zero => simp [zeroR]
  | succ n ih =>
    rw [show n+1+m=(n+m)+1 by omega,succR,succR,ih,Nat.shiftLeft_or_distrib,← Nat.shiftLeft_add,Nat.mul_succ,Nat.or_assoc,show a+1+n=a+(n+1) by omega]
def subtree (f : Nat → Nat) (w a : Nat) : Nat → Nat
  | 0 => f a
  | h+1 => subtree f w a h ||| (subtree f w (a+2^h) h <<< (w*2^h))
theorem subtree_ok (f w a h) : subtree f w a h = rangeF f w a (2^h) := by
  induction h generalizing a with
  | zero => simp [subtree,rangeF,fields]
  | succ h ih => rw [subtree,ih,ih,show 2^(h+1)=2^h+2^h by rw [Nat.pow_succ]; omega,appendR]
def pieces (f : Nat → Nat) (w a : Nat) : List Nat → Nat
  | [] => 0
  | h::hs => subtree f w a h ||| (pieces f w (a+2^h) hs <<< (w*2^h))
def count : List Nat → Nat | [] => 0 | h::hs => 2^h + count hs
theorem pieces_ok (f w a hs) : pieces f w a hs = rangeF f w a (count hs) := by
  induction hs generalizing a with
  | nil => rfl
  | cons h hs ih => simp only [pieces,subtree_ok,ih,count,appendR]
def packF (f : Nat → Nat) (w : Nat) (hs : List Nat) := pieces f w 0 hs
theorem pack_ok (f w hs n) (width : count hs=n) : packF f w hs=fields f w n := by simp only [packF,pieces_ok,width,rangeF,Nat.zero_add]
end Balanced

namespace Direct24
open FullCube FullCube.BooleanDegree
set_option maxRecDepth 131072
def state (x : Cube 26) : State := Vector.ofFn fun l : Fin 25 =>
  (BitVec.ofBoolListLE (List.ofFn fun z : Fin 64 => if l.val=0 ∧ z.val<26 then (number x).testBit z.val else decide (l.val=1 ∧ z.val=1))).cast List.length_ofFn
def point (x : Cube 26) := bitsZ (state x)
theorem inputBit (x : Cube 26) (l : Fin 25) (z : Fin 64) : zeroWire l z (point x) =
    if l.val=0 ∧ z.val<26 then scalar ((number x).testBit z.val) else if l.val=1 ∧ z.val=1 then 1 else 0 := by
  rw [show zeroWire l z (point x)=scalar (((state x)[l.val]).getLsbD z.val) from matches_initial (state x) l z]
  simp only [state,Vector.getElem_ofFn,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,z.isLt,↓reduceDIte,Option.getD_some]
  split <;> simp [scalar]
inductive Rows where
  | leaf (w : Nat)
  | fork (left right : Rows)
  deriving Lean.ToExpr, DecidableEq
def buildRows (f : Nat → Nat) (i : Nat) : Nat → Rows
  | 0 => .leaf (f i)
  | h+1 => .fork (buildRows f i h) (buildRows f (i+2^h) h)
def atRow : Rows → Nat → Nat → Nat
  | .leaf w,_,_ => w
  | .fork a b,d,i => if i<d then atRow a (d/2) i else atRow b (d/2) (i-d)
end Direct24
namespace WireGrid
open FullCube FullCube.BooleanDegree
open Direct24 (state point inputBit Rows buildRows atRow)
def X (t : Nat) := {x : Cube 26 // number x / 8192 = t}
variable {t : Nat}
def pos (x : X t) := number x.val % 8192
theorem posLt (x : X t) : pos x < 8192 := Nat.mod_lt _ (by decide)
abbrev Table := Vector Nat 25
def loc (z : Fin 64) (x : X t) := 64*pos x+z.val
def spread (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => let y := spread x k; Nat.lor y (Nat.shiftLeft y (64*2^k))

theorem spread_eq (x k : Nat) : spread x k=fields (fun _ => x) 64 (2^k) := by
  induction k with
  | zero => simp [spread,fields]
  | succ k ih =>
    change spread x k ||| (spread x k <<< (64*2^k)) = _
    rw [ih,show 2^(k+1)=2^k+2^k by rw [Nat.pow_succ]; omega]
    exact (Balanced.appendR (fun _ => x) 64 0 _ _).symm
def broadcast (w : Nat) := spread w 13
theorem broadcast_read (a : Nat) (h : a<2^64) (z : Fin 64) (x : X t) :
    (broadcast a).testBit (loc z x) = a.testBit z.val := by
  rw [broadcast,spread_eq]; exact fieldsBit _ 64 (fun _ => h) _ _ _ (posLt x) z.isLt
def mask (n : Nat) := broadcast ((1 <<< n)-1)
theorem mask_bit {n : Nat} (h : n≤64) (z : Fin 64) (x : X t) :
    (mask n).testBit (loc z x) = decide (z.val<n) := by
  rw [mask,Nat.one_shiftLeft,broadcast_read _ _ z x,Nat.testBit_two_pow_sub_one]
  exact (Nat.sub_lt (Nat.two_pow_pos _) (by decide : 0<1)).trans_le (Nat.pow_le_pow_right (by decide) h)

def rol (a r : Nat) :=
  let b := Nat.mod r 64
  let c := Nat.sub 64 b
  Nat.lor (Nat.shiftLeft (Nat.land a (mask c)) b)
     (Nat.land (Nat.shiftRight a c) (mask b))

theorem rotBit (a r : Nat) (z : Fin 64) (x : X t) :
    (rol a r).testBit (loc z x)=a.testBit (loc (reindex r z) x) := by
  have hr : r%64<64 := Nat.mod_lt r (by decide)
  have hz := z.isLt
  change (((a &&& mask (64-r%64)) <<< (r%64)) |||
    ((a >>> (64-r%64)) &&& mask (r%64))).testBit (loc z x)=_
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_and,
    Nat.testBit_shiftRight,mask_bit (by omega) z x]
  by_cases h : z.val<r%64
  · have unknown : (decide (r%64≤loc z x) &&
        (a.testBit (loc z x-r%64) && (mask (64-r%64)).testBit (loc z x-r%64)))=false := by
      by_cases g : r%64≤loc z x
      · let u : Fin 64 := ⟨64-r%64+z.val,by omega⟩
        have e : loc z x-r%64=64*(pos x-1)+u.val := by
          dsimp [loc,u] at *; omega
        have le : pos x-1<2^13 := by have := posLt x;omega
        have bound : 2^(64-r%64)-1 < 2^64 :=
          (Nat.sub_lt (Nat.two_pow_pos _) (by decide : 0<1)).trans_le
            (Nat.pow_le_pow_right (by decide) (by omega))
        rw [e,mask,broadcast,Nat.one_shiftLeft,spread_eq,fieldsBit _ _ (fun _ => bound) _ _ _ le u.isLt,
          Nat.testBit_two_pow_sub_one,decide_eq_false (by dsimp [u];omega : ¬u.val<64-r%64)]
        simp
      · simp [g]
    rw [unknown,Bool.false_or,decide_eq_true h,Bool.and_true]
    congr 1; simp only [loc,reindex,if_pos h]; omega
  · let u : Fin 64 := ⟨z.val-r%64,by omega⟩
    have eq : loc z x-r%64=loc u x := by dsimp [loc,u];omega
    rw [eq,mask_bit (by omega) u x,decide_eq_true (by dsimp [u];omega : u.val<64-r%64),
      decide_eq_true (by dsimp [loc];omega : r%64≤loc z x),decide_eq_false h]
    simp [loc,reindex,h,u]
def ev (a : Nat) (z : Fin 64) (x : X t) := scalar (a.testBit (loc z x))
theorem vx (a b : Nat) (z : Fin 64) (x : X t) : ev (a ^^^ b) z x=ev a z x+ev b z x := by simp only [ev,Nat.testBit_xor,sxor]
theorem va (a b : Nat) (z : Fin 64) (x : X t) : ev (a &&& b) z x=ev a z x*ev b z x := by simp only [ev,Nat.testBit_and,sand]
theorem vr (a r : Nat) (z : Fin 64) (x : X t) : ev (rol a r) z x=ev a (reindex r z) x := congrArg scalar (rotBit a r z x)
def dup (v w : Nat) := Nat.lor v (Nat.shiftLeft v w)
def low : Nat := (Nat.lor (Nat.shiftLeft (dup (dup (dup (dup (dup (dup (dup (dup (dup (dup (dup (dup (Nat.shiftLeft 1 12) 64) 128) 256) 512) 1024) 2048) 4096) 8192) 16384) 32768) 65536) 131072) 262144) (Nat.lor (dup (Nat.shiftLeft (dup (dup (dup (dup (dup (dup (dup (dup (dup (dup (dup (Nat.shiftLeft 1 11) 64) 128) 256) 512) 1024) 2048) 4096) 8192) 16384) 32768) 65536) 131072) 262144) (Nat.lor (dup (dup (Nat.shiftLeft (dup (dup (dup (dup (dup (dup (dup (dup (dup (dup (Nat.shiftLeft 1 10) 64) 128) 256) 512) 1024) 2048) 4096) 8192) 16384) 32768) 65536) 131072) 262144) (Nat.lor (dup (dup (dup (Nat.shiftLeft (dup (dup (dup (dup (dup (dup (dup (dup (dup (Nat.shiftLeft 1 9) 64) 128) 256) 512) 1024) 2048) 4096) 8192) 16384) 32768) 65536) 131072) 262144) (Nat.lor (dup (dup (dup (dup (Nat.shiftLeft (dup (dup (dup (dup (dup (dup (dup (dup (Nat.shiftLeft 1 8) 64) 128) 256) 512) 1024) 2048) 4096) 8192) 16384) 32768) 65536) 131072) 262144) (Nat.lor (dup (dup (dup (dup (dup (Nat.shiftLeft (dup (dup (dup (dup (dup (dup (dup (Nat.shiftLeft 1 7) 64) 128) 256) 512) 1024) 2048) 4096) 8192) 16384) 32768) 65536) 131072) 262144) (Nat.lor (dup (dup (dup (dup (dup (dup (Nat.shiftLeft (dup (dup (dup (dup (dup (dup (Nat.shiftLeft 1 6) 64) 128) 256) 512) 1024) 2048) 4096) 8192) 16384) 32768) 65536) 131072) 262144) (Nat.lor (dup (dup (dup (dup (dup (dup (dup (Nat.shiftLeft (dup (dup (dup (dup (dup (Nat.shiftLeft 1 5) 64) 128) 256) 512) 1024) 2048) 4096) 8192) 16384) 32768) 65536) 131072) 262144) (Nat.lor (dup (dup (dup (dup (dup (dup (dup (dup (Nat.shiftLeft (dup (dup (dup (dup (Nat.shiftLeft 1 4) 64) 128) 256) 512) 1024) 2048) 4096) 8192) 16384) 32768) 65536) 131072) 262144) (Nat.lor (dup (dup (dup (dup (dup (dup (dup (dup (dup (Nat.shiftLeft (dup (dup (dup (Nat.shiftLeft 1 3) 64) 128) 256) 512) 1024) 2048) 4096) 8192) 16384) 32768) 65536) 131072) 262144) (Nat.lor (dup (dup (dup (dup (dup (dup (dup (dup (dup (dup (Nat.shiftLeft (dup (dup (Nat.shiftLeft 1 2) 64) 128) 256) 512) 1024) 2048) 4096) 8192) 16384) 32768) 65536) 131072) 262144) (Nat.lor (dup (dup (dup (dup (dup (dup (dup (dup (dup (dup (dup (Nat.shiftLeft (dup (Nat.shiftLeft 1 1) 64) 128) 256) 512) 1024) 2048) 4096) 8192) 16384) 32768) 65536) 131072) 262144) (Nat.lor (dup (dup (dup (dup (dup (dup (dup (dup (dup (dup (dup (dup (Nat.shiftLeft (Nat.shiftLeft 1 0) 64) 128) 256) 512) 1024) 2048) 4096) 8192) 16384) 32768) 65536) 131072) 262144) 0)))))))))))))
set_option maxHeartbeats 0 in
theorem ramp : low = Balanced.packF (fun n => n%8192) 64 [13] := by decide +kernel

theorem low_bit (x : X t) (z : Fin 64) : low.testBit (loc z x) = (pos x).testBit z.val := by
  have B (j : Nat) : j%8192<2^64 := (Nat.mod_lt j (by decide : 0<8192)).trans_le (by decide)
  rw [ramp,Balanced.pack_ok _ _ _ 8192 rfl,loc,fieldsBit _ _ B _ _ _ (posLt x) z.isLt,
      Nat.mod_eq_of_lt (posLt x)]
def first (t : Nat) := low ||| broadcast ((t%8192) <<< 13)
def initial (t : Nat) : Table := Vector.ofFn fun j : Fin 25 =>
    if j.val=0 then first t else if j.val=1 then broadcast 2 else 0
def Rel (t : Nat) (g : Table) (w : Wires) := ∀ l z (x : X t),ev g[l] z x = w l z (point x.val)
theorem first_bit (x : X t) (z : Fin 64) : (first t).testBit (loc z x)=
    (decide (z.val<26) && (number x.val).testBit z.val) := by
  have B : (t % 8192) <<< 13 < 2^64 := by
    rw [Nat.shiftLeft_eq]; have := Nat.mod_lt t (by decide : 0<8192); omega
  change (low ||| broadcast ((t%8192) <<< 13)).testBit _ = _
  rw [Nat.testBit_or,low_bit,broadcast_read _ B z x,Nat.testBit_shiftLeft]
  change (((number x.val % 2^13).testBit z.val) ||
    (decide (13≤z.val) && (t % 2^13).testBit (z.val-13)))=_
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,congrArg (fun n : Nat => n.testBit (z.val-13)) x.property.symm]
  change (_ || (_ && (_ && (number x.val / 2^13).testBit (z.val-13))))=_
  rw [Nat.testBit_div_two_pow]
  by_cases h : 13 ≤ z.val
  · simp [h,show ¬ z.val<13 by omega,Nat.sub_add_cancel h,show z.val-13<13 ↔ z.val<26 by omega]
  · simp [h,show z.val<13 by omega,show z.val<26 by omega]

theorem init (t : Nat) : Rel t (initial t) zeroWire := by
  intro l z x; change ev ((initial t)[l.val]) z x=_
  rw [initial,Vector.getElem_ofFn,inputBit,ev]
  by_cases a : l.val=0
  · rw [if_pos a,first_bit]
    by_cases h : z.val<26 <;> simp [h,a,scalar]
  · rw [if_neg a]
    by_cases b : l.val=1
    · rw [if_pos b,broadcast_read _ (by decide) z x]
      have u : (2:Nat).testBit z.val=decide (z.val=1) := by
        change ((2:Nat)^1).testBit z.val = _
        rw [Nat.testBit_two_pow]; simp only [eq_comm]
      simp [a,b,u,scalar]
    · simp [a,b,scalar]

end WireGrid
end

-- Rounds
section
set_option maxRecDepth 131072
open Bound24
namespace WireGrid
open Direct24
variable {t : Nat}
def col (g : Table) (n : Nat) := g[idx n 0] ^^^ g[idx n 1] ^^^ g[idx n 2] ^^^ g[idx n 3] ^^^ g[idx n 4]
def linear (g : Table) : Table := Vector.ofFn fun i : Fin 25 =>
  let j := idx (src i) (src i/5)
  rol (g[j] ^^^ (col g (j.val+4) ^^^ rol (col g (j.val+1)) 1)) (rhoOff (src i))
def rcWord (c : Lane) := broadcast c.toNat
def step (rc : Lane) (g : Table) := let s := linear g
  Vector.ofFn fun i : Fin 25 => let c := s[near i 2]
    let v := s[i] ^^^ (c ^^^ (s[near i 1] &&& c))
    if i.val=0 then v ^^^ rcWord rc else v
theorem linearRel {g w} (h : Rel t g w) : Rel t (linear g) (rhoW (thetaW w)) := by
  unfold Rel at h; intro i z x
  change ev ((linear g)[i.val]) z x=_
  simp only [linear,Vector.getElem_ofFn,vr,vx,col,h,rhoW,thetaW,colW,Pi.add_apply,add_assoc]
theorem stepRel (rc : Lane) {g w} (h : Rel t g w) : Rel t (step rc g) (roundW rc w) := by
  have hr := linearRel h; unfold Rel at hr
  have C (z : Fin 64) (x : X t) : ev (rcWord rc) z x=scalar (rc.getLsbD z.val) := by rw [rcWord,ev,broadcast_read _ rc.isLt z x];rfl
  intro i z x; change ev ((step rc g)[i.val]) z x=_
  by_cases a : i.val=0
  all_goals try (have hi : i=0 := Fin.ext a; subst i)
  all_goals simp only [step,Vector.getElem_ofFn,roundW,iotaW,chiW,chiGate,Fin.val_zero,a,ite_true,ite_false,vx,va,C,hr,add_mul,one_mul,Pi.add_apply,Pi.mul_apply,Pi.one_apply] <;> rfl
namespace Wiring
section
variable {α : Type} (xx aa : α → α → α) (rr : α → Nat → α)
local infixl:33 " +++ " => xx
local infixl:35 " *** " => aa
def col (g : Vector α 25) (n : Nat) := g[idx n 0] +++ g[idx n 1] +++ g[idx n 2] +++ g[idx n 3] +++ g[idx n 4]
def linear (g : Vector α 25) : Vector α 25 := Vector.ofFn fun i : Fin 25 =>
  let j := idx (src i) (src i/5)
  rr (g[j] +++ (col xx g (j.val+4) +++ rr (col xx g (j.val+1)) 1)) (rhoOff (src i))
def step (rc : α) (g : Vector α 25) := let s := linear xx rr g
  Vector.ofFn fun i : Fin 25 => let c := s[near i 2]
    let v := s[i] +++ (c +++ (s[near i 1] *** c))
    if i.val=0 then v +++ rc else v
def slim (rc : α) (g : Vector α 25) : Vector α 25 :=
  let g0 := g[0]
  let g1 := g[1]
  let g2 := g[2]
  let g3 := g[3]
  let g4 := g[4]
  let g5 := g[5]
  let g6 := g[6]
  let g7 := g[7]
  let g8 := g[8]
  let g9 := g[9]
  let g10 := g[10]
  let g11 := g[11]
  let g12 := g[12]
  let g13 := g[13]
  let g14 := g[14]
  let g15 := g[15]
  let g16 := g[16]
  let g17 := g[17]
  let g18 := g[18]
  let g19 := g[19]
  let g20 := g[20]
  let g21 := g[21]
  let g22 := g[22]
  let g23 := g[23]
  let g24 := g[24]
  let c0 := g0 +++ g5 +++ g10 +++ g15 +++ g20
  let c1 := g1 +++ g6 +++ g11 +++ g16 +++ g21
  let c2 := g2 +++ g7 +++ g12 +++ g17 +++ g22
  let c3 := g3 +++ g8 +++ g13 +++ g18 +++ g23
  let c4 := g4 +++ g9 +++ g14 +++ g19 +++ g24
  let d0 := c4 +++ rr c1 1
  let d1 := c0 +++ rr c2 1
  let d2 := c1 +++ rr c3 1
  let d3 := c2 +++ rr c4 1
  let d4 := c3 +++ rr c0 1
  let s0 := rr (g0 +++ d0) 0
  let s1 := rr (g6 +++ d1) 44
  let s2 := rr (g12 +++ d2) 43
  let s3 := rr (g18 +++ d3) 21
  let s4 := rr (g24 +++ d4) 14
  let s5 := rr (g3 +++ d3) 28
  let s6 := rr (g9 +++ d4) 20
  let s7 := rr (g10 +++ d0) 3
  let s8 := rr (g16 +++ d1) 45
  let s9 := rr (g22 +++ d2) 61
  let s10 := rr (g1 +++ d1) 1
  let s11 := rr (g7 +++ d2) 6
  let s12 := rr (g13 +++ d3) 25
  let s13 := rr (g19 +++ d4) 8
  let s14 := rr (g20 +++ d0) 18
  let s15 := rr (g4 +++ d4) 27
  let s16 := rr (g5 +++ d0) 36
  let s17 := rr (g11 +++ d1) 10
  let s18 := rr (g17 +++ d2) 15
  let s19 := rr (g23 +++ d3) 56
  let s20 := rr (g2 +++ d2) 62
  let s21 := rr (g8 +++ d3) 55
  let s22 := rr (g14 +++ d4) 39
  let s23 := rr (g15 +++ d0) 41
  let s24 := rr (g21 +++ d1) 2
  let v0 := s0 +++ (s2 +++ (s1 *** s2)) +++ rc
  let v1 := s1 +++ (s3 +++ (s2 *** s3))
  let v2 := s2 +++ (s4 +++ (s3 *** s4))
  let v3 := s3 +++ (s0 +++ (s4 *** s0))
  let v4 := s4 +++ (s1 +++ (s0 *** s1))
  let v5 := s5 +++ (s7 +++ (s6 *** s7))
  let v6 := s6 +++ (s8 +++ (s7 *** s8))
  let v7 := s7 +++ (s9 +++ (s8 *** s9))
  let v8 := s8 +++ (s5 +++ (s9 *** s5))
  let v9 := s9 +++ (s6 +++ (s5 *** s6))
  let v10 := s10 +++ (s12 +++ (s11 *** s12))
  let v11 := s11 +++ (s13 +++ (s12 *** s13))
  let v12 := s12 +++ (s14 +++ (s13 *** s14))
  let v13 := s13 +++ (s10 +++ (s14 *** s10))
  let v14 := s14 +++ (s11 +++ (s10 *** s11))
  let v15 := s15 +++ (s17 +++ (s16 *** s17))
  let v16 := s16 +++ (s18 +++ (s17 *** s18))
  let v17 := s17 +++ (s19 +++ (s18 *** s19))
  let v18 := s18 +++ (s15 +++ (s19 *** s15))
  let v19 := s19 +++ (s16 +++ (s15 *** s16))
  let v20 := s20 +++ (s22 +++ (s21 *** s22))
  let v21 := s21 +++ (s23 +++ (s22 *** s23))
  let v22 := s22 +++ (s24 +++ (s23 *** s24))
  let v23 := s23 +++ (s20 +++ (s24 *** s20))
  let v24 := s24 +++ (s21 +++ (s20 *** s21))
  #v[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24]
theorem getFin (f : Fin 25 → α) (j : Fin 25) : (Vector.ofFn f)[j] = f j := Vector.getElem_ofFn j.isLt
private theorem proj0 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : α) : (#v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])[0] = a0 := rfl
private theorem lane0 (rc : α) (g : Vector α 25) : (slim xx aa rr rc g)[0] = (step xx aa rr rc g)[0] := by
  simp only [slim,proj0,step,linear,Vector.getElem_ofFn,getFin,col]
  simp [idx,src,near,rhoOff]
private theorem proj1 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : α) : (#v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])[1] = a1 := rfl
private theorem lane1 (rc : α) (g : Vector α 25) : (slim xx aa rr rc g)[1] = (step xx aa rr rc g)[1] := by
  simp only [slim,proj1,step,linear,Vector.getElem_ofFn,getFin,col]
  simp [idx,src,near,rhoOff]
private theorem proj2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : α) : (#v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])[2] = a2 := rfl
private theorem lane2 (rc : α) (g : Vector α 25) : (slim xx aa rr rc g)[2] = (step xx aa rr rc g)[2] := by
  simp only [slim,proj2,step,linear,Vector.getElem_ofFn,getFin,col]
  simp [idx,src,near,rhoOff]
private theorem proj3 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : α) : (#v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])[3] = a3 := rfl
private theorem lane3 (rc : α) (g : Vector α 25) : (slim xx aa rr rc g)[3] = (step xx aa rr rc g)[3] := by
  simp only [slim,proj3,step,linear,Vector.getElem_ofFn,getFin,col]
  simp [idx,src,near,rhoOff]
private theorem proj4 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : α) : (#v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])[4] = a4 := rfl
private theorem lane4 (rc : α) (g : Vector α 25) : (slim xx aa rr rc g)[4] = (step xx aa rr rc g)[4] := by
  simp only [slim,proj4,step,linear,Vector.getElem_ofFn,getFin,col]
  simp [idx,src,near,rhoOff]
private theorem proj5 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : α) : (#v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])[5] = a5 := rfl
private theorem lane5 (rc : α) (g : Vector α 25) : (slim xx aa rr rc g)[5] = (step xx aa rr rc g)[5] := by
  simp only [slim,proj5,step,linear,Vector.getElem_ofFn,getFin,col]
  simp [idx,src,near,rhoOff]
private theorem proj6 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : α) : (#v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])[6] = a6 := rfl
private theorem lane6 (rc : α) (g : Vector α 25) : (slim xx aa rr rc g)[6] = (step xx aa rr rc g)[6] := by
  simp only [slim,proj6,step,linear,Vector.getElem_ofFn,getFin,col]
  simp [idx,src,near,rhoOff]
private theorem proj7 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : α) : (#v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])[7] = a7 := rfl
private theorem lane7 (rc : α) (g : Vector α 25) : (slim xx aa rr rc g)[7] = (step xx aa rr rc g)[7] := by
  simp only [slim,proj7,step,linear,Vector.getElem_ofFn,getFin,col]
  simp [idx,src,near,rhoOff]
private theorem proj8 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : α) : (#v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])[8] = a8 := rfl
private theorem lane8 (rc : α) (g : Vector α 25) : (slim xx aa rr rc g)[8] = (step xx aa rr rc g)[8] := by
  simp only [slim,proj8,step,linear,Vector.getElem_ofFn,getFin,col]
  simp [idx,src,near,rhoOff]
private theorem proj9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : α) : (#v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])[9] = a9 := rfl
private theorem lane9 (rc : α) (g : Vector α 25) : (slim xx aa rr rc g)[9] = (step xx aa rr rc g)[9] := by
  simp only [slim,proj9,step,linear,Vector.getElem_ofFn,getFin,col]
  simp [idx,src,near,rhoOff]
private theorem proj10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : α) : (#v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])[10] = a10 := rfl
private theorem lane10 (rc : α) (g : Vector α 25) : (slim xx aa rr rc g)[10] = (step xx aa rr rc g)[10] := by
  simp only [slim,proj10,step,linear,Vector.getElem_ofFn,getFin,col]
  simp [idx,src,near,rhoOff]
private theorem proj11 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : α) : (#v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])[11] = a11 := rfl
private theorem lane11 (rc : α) (g : Vector α 25) : (slim xx aa rr rc g)[11] = (step xx aa rr rc g)[11] := by
  simp only [slim,proj11,step,linear,Vector.getElem_ofFn,getFin,col]
  simp [idx,src,near,rhoOff]
private theorem proj12 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : α) : (#v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])[12] = a12 := rfl
private theorem lane12 (rc : α) (g : Vector α 25) : (slim xx aa rr rc g)[12] = (step xx aa rr rc g)[12] := by
  simp only [slim,proj12,step,linear,Vector.getElem_ofFn,getFin,col]
  simp [idx,src,near,rhoOff]
private theorem proj13 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : α) : (#v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])[13] = a13 := rfl
private theorem lane13 (rc : α) (g : Vector α 25) : (slim xx aa rr rc g)[13] = (step xx aa rr rc g)[13] := by
  simp only [slim,proj13,step,linear,Vector.getElem_ofFn,getFin,col]
  simp [idx,src,near,rhoOff]
private theorem proj14 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : α) : (#v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])[14] = a14 := rfl
private theorem lane14 (rc : α) (g : Vector α 25) : (slim xx aa rr rc g)[14] = (step xx aa rr rc g)[14] := by
  simp only [slim,proj14,step,linear,Vector.getElem_ofFn,getFin,col]
  simp [idx,src,near,rhoOff]
private theorem proj15 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : α) : (#v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])[15] = a15 := rfl
private theorem lane15 (rc : α) (g : Vector α 25) : (slim xx aa rr rc g)[15] = (step xx aa rr rc g)[15] := by
  simp only [slim,proj15,step,linear,Vector.getElem_ofFn,getFin,col]
  simp [idx,src,near,rhoOff]
private theorem proj16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : α) : (#v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])[16] = a16 := rfl
private theorem lane16 (rc : α) (g : Vector α 25) : (slim xx aa rr rc g)[16] = (step xx aa rr rc g)[16] := by
  simp only [slim,proj16,step,linear,Vector.getElem_ofFn,getFin,col]
  simp [idx,src,near,rhoOff]
private theorem proj17 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : α) : (#v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])[17] = a17 := rfl
private theorem lane17 (rc : α) (g : Vector α 25) : (slim xx aa rr rc g)[17] = (step xx aa rr rc g)[17] := by
  simp only [slim,proj17,step,linear,Vector.getElem_ofFn,getFin,col]
  simp [idx,src,near,rhoOff]
private theorem proj18 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : α) : (#v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])[18] = a18 := rfl
private theorem lane18 (rc : α) (g : Vector α 25) : (slim xx aa rr rc g)[18] = (step xx aa rr rc g)[18] := by
  simp only [slim,proj18,step,linear,Vector.getElem_ofFn,getFin,col]
  simp [idx,src,near,rhoOff]
private theorem proj19 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : α) : (#v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])[19] = a19 := rfl
private theorem lane19 (rc : α) (g : Vector α 25) : (slim xx aa rr rc g)[19] = (step xx aa rr rc g)[19] := by
  simp only [slim,proj19,step,linear,Vector.getElem_ofFn,getFin,col]
  simp [idx,src,near,rhoOff]
private theorem proj20 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : α) : (#v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])[20] = a20 := rfl
private theorem lane20 (rc : α) (g : Vector α 25) : (slim xx aa rr rc g)[20] = (step xx aa rr rc g)[20] := by
  simp only [slim,proj20,step,linear,Vector.getElem_ofFn,getFin,col]
  simp [idx,src,near,rhoOff]
private theorem proj21 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : α) : (#v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])[21] = a21 := rfl
private theorem lane21 (rc : α) (g : Vector α 25) : (slim xx aa rr rc g)[21] = (step xx aa rr rc g)[21] := by
  simp only [slim,proj21,step,linear,Vector.getElem_ofFn,getFin,col]
  simp [idx,src,near,rhoOff]
private theorem proj22 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : α) : (#v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])[22] = a22 := rfl
private theorem lane22 (rc : α) (g : Vector α 25) : (slim xx aa rr rc g)[22] = (step xx aa rr rc g)[22] := by
  simp only [slim,proj22,step,linear,Vector.getElem_ofFn,getFin,col]
  simp [idx,src,near,rhoOff]
private theorem proj23 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : α) : (#v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])[23] = a23 := rfl
private theorem lane23 (rc : α) (g : Vector α 25) : (slim xx aa rr rc g)[23] = (step xx aa rr rc g)[23] := by
  simp only [slim,proj23,step,linear,Vector.getElem_ofFn,getFin,col]
  simp [idx,src,near,rhoOff]
private theorem proj24 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : α) : (#v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24])[24] = a24 := rfl
private theorem lane24 (rc : α) (g : Vector α 25) : (slim xx aa rr rc g)[24] = (step xx aa rr rc g)[24] := by
  simp only [slim,proj24,step,linear,Vector.getElem_ofFn,getFin,col]
  simp [idx,src,near,rhoOff]
theorem agrees (rc : α) (g : Vector α 25) : slim xx aa rr rc g = step xx aa rr rc g := by
  have eq (j : Fin 25) : (slim xx aa rr rc g)[j.val] = (step xx aa rr rc g)[j.val] := by
    fin_cases j
    · exact lane0 _ _ _ _ _
    · exact lane1 _ _ _ _ _
    · exact lane2 _ _ _ _ _
    · exact lane3 _ _ _ _ _
    · exact lane4 _ _ _ _ _
    · exact lane5 _ _ _ _ _
    · exact lane6 _ _ _ _ _
    · exact lane7 _ _ _ _ _
    · exact lane8 _ _ _ _ _
    · exact lane9 _ _ _ _ _
    · exact lane10 _ _ _ _ _
    · exact lane11 _ _ _ _ _
    · exact lane12 _ _ _ _ _
    · exact lane13 _ _ _ _ _
    · exact lane14 _ _ _ _ _
    · exact lane15 _ _ _ _ _
    · exact lane16 _ _ _ _ _
    · exact lane17 _ _ _ _ _
    · exact lane18 _ _ _ _ _
    · exact lane19 _ _ _ _ _
    · exact lane20 _ _ _ _ _
    · exact lane21 _ _ _ _ _
    · exact lane22 _ _ _ _ _
    · exact lane23 _ _ _ _ _
    · exact lane24 _ _ _ _ _
  exact Vector.ext fun i hi => eq ⟨i,hi⟩
end
end Wiring
def slim (rc : Lane) (g : Table) := Wiring.slim (· ^^^ ·) (· &&& ·) rol (rcWord rc) g
theorem slim_eq (rc : Lane) (g : Table) : slim rc g = step rc g := Wiring.agrees _ _ _ _ _

end WireGrid
end

-- Shape
section
set_option maxRecDepth 131072
set_option exponentiation.threshold 16384
open Bound24
namespace WireGrid
open FullCube
def fast (t : Nat) := RC.foldl (fun g rc => slim rc g) (initial t)
def final (t : Nat) := RC.foldl (fun g rc => step rc g) (initial t)
theorem fast_eq (t : Nat) : fast t = final t := by simp only [fast,slim_eq,final]

def project (w z : Nat) : Nat :=
  fields (fun i => if w.testBit (64*i+z) then 1 else 0) 1 8192
theorem project_read (w z j : Nat) (h : j<8192) :
    (project w z).testBit j=w.testBit (64*j+z) := by
  have b (i : Nat) : (if w.testBit (64*i+z) then 1 else 0)<2^1 := by split <;> decide
  have e := fieldsBit _ _ b _ _ 0 h (by decide)
  simp only [Nat.one_mul,Nat.add_zero] at e
  rw [project,e]
  cases a : w.testBit (64*j+z) <;> simp [a]
def smallMask : Nat := (1 <<< 8192) - 1
def lowStep (w i : Nat) := w ^^^ ((w <<< (1 <<< i)) &&& SinglePlane.make i 13)
def lowMobius (w : Nat) := (List.range 13).foldl lowStep w
def lowMasks : List Nat := [2047, 3839, 4095, 6143, 7167, 7679, 7935, 8063, 8127, 8159, 8175, 8183, 8187, 8189, 8190, 8191]

def lowRouteChunks : List (List Nat × Nat) := eval% (List.range 13).map fun q => Id.run do
  let mut mask := 0
  for (m,j) in lowMasks.zipIdx do
    let d := m-j
    if d.testBit q then mask := mask ||| (1 <<< (j+((d>>>(q+1))<<<(q+1))))
  return ([mask], 1 <<< q)
def lowRoutes : List (Nat × Nat) :=
  lowRouteChunks.map (fun p => (p.1.headD 0,p.2))
def moveMoment (w : Nat) (r : Nat × Nat) := w ^^^ ((w ^^^ (w >>> r.2)) &&& r.1)
def retainMoments (w : Nat) := lowRoutes.foldl moveMoment w &&& ((1 <<< 16)-1)
def outputWord (g : Table) (i : Nat) :=
  project (g.toArray[i/64]?.getD 0) (i%64)
end WireGrid
namespace MomentComposition

open Finset
open FullCube FullCube.BooleanDegree
open Bound24

abbrev Cube26 := Cube 26
abbrev Values := Value 26

def lowAxis (i : Fin 13) : Fin 26 := Fin.castLE (by decide) i
def highAxis (i : Fin 13) : Fin 26 := Fin.natAdd 13 i
def lowAxes : List (Fin 26) := (List.finRange 13).map lowAxis
def highAxes : List (Fin 26) := (List.finRange 13).map highAxis

def lowPart (x : Cube26) := number x % 8192
def highPart (x : Cube26) := number x / 8192

private theorem scalarBit (i : Fin 13) (x : Cube26) :
    (lowPart x).testBit i.val = true ↔ lowAxis i ∈ x := by
  have h := i.isLt
  rw [lowPart, show 8192 = 2^13 by decide, Nat.testBit_mod_two_pow,
    decide_eq_true h, Bool.true_and]
  exact indexBit x (lowAxis i)

private theorem highBit (i : Fin 13) (x : Cube26) :
    (highPart x).testBit i.val = true ↔ highAxis i ∈ x := by
  simpa only [highPart, show 8192 = 2^13 by decide, Nat.testBit_div_two_pow,
    highAxis, Fin.val_natAdd, Nat.add_comm] using indexBit x (highAxis i)

private theorem bitLowerBound {n i : Nat} (h : n.testBit i = true) : 2^i ≤ n := by
  by_contra! hlt
  rw [Nat.testBit_lt_two_pow hlt] at h
  contradiction

private theorem eraseSplitLow (i : Fin 13) (x : Cube26) (hi : lowAxis i ∈ x) :
    lowPart (x.erase (lowAxis i)) = lowPart x - 2^i.val ∧
      highPart (x.erase (lowAxis i)) = highPart x := by
  have sum : number (x.erase (lowAxis i)) + 2^i.val = number x := sum_erase_add _ _ hi
  have lowGe := bitLowerBound ((scalarBit i x).mpr hi)
  have undo := Nat.sub_add_cancel lowGe
  have lowLt : lowPart x < 8192 := Nat.mod_lt _ (by decide)
  have loweredLt : lowPart x - 2^i.val < 8192 := (Nat.sub_le ..).trans_lt lowLt
  have eraseLt : lowPart (x.erase (lowAxis i)) < 8192 := Nat.mod_lt _ (by decide)
  have e1 := Nat.div_add_mod (number x) 8192
  have e2 := Nat.div_add_mod (number (x.erase (lowAxis i))) 8192
  simp only [lowPart, highPart] at *
  omega

private theorem eraseSplitHigh (i : Fin 13) (x : Cube26) (hi : highAxis i ∈ x) :
    lowPart (x.erase (highAxis i)) = lowPart x ∧
      highPart (x.erase (highAxis i)) = highPart x - 2^i.val := by
  have sum : number (x.erase (highAxis i)) + 8192 * 2^i.val = number x := by
    change number (x.erase (highAxis i)) + 2^13 * 2^i.val = number x
    rw [← Nat.pow_add]
    exact sum_erase_add _ _ hi
  have e1 := Nat.div_add_mod (number x) 8192
  have e2 := Nat.div_add_mod (number (x.erase (highAxis i))) 8192
  have lowLt : lowPart x < 8192 := Nat.mod_lt _ (by decide)
  have eraseLt : lowPart (x.erase (highAxis i)) < 8192 := Nat.mod_lt _ (by decide)
  simp only [lowPart, highPart] at *
  omega

def readTile (tables : Nat → Nat) (x : Cube26) : F :=
  scalar ((tables (highPart x)).testBit (lowPart x))

theorem lowStep_read (i : Fin 13) (tables : Nat → Nat) :
    readTile (fun t => WireGrid.lowStep (tables t) i.val) =
      changeAt (lowAxis i) (readTile tables) := by
  funext x
  have bound : lowPart x < 8192 := Nat.mod_lt _ (by decide)
  have loc := SinglePlane.bit i.isLt bound
  simp only [readTile, WireGrid.lowStep, changeAt, Nat.one_shiftLeft, Nat.testBit_xor,
    Nat.testBit_and, loc]
  by_cases hi : lowAxis i ∈ x
  · have bit := (scalarBit i x).mpr hi
    have ge := bitLowerBound bit
    have erase := eraseSplitLow i x hi
    rw [if_pos hi, bit, Bool.and_true, Nat.testBit_shiftLeft, decide_eq_true ge,
      Bool.true_and, erase.1, erase.2, sxor]
  · have bit : (lowPart x).testBit i.val = false := by
      simpa using mt (scalarBit i x).mp hi
    simp [if_neg hi,bit]

def highStep (i : Fin 13) (tables : Nat → Nat) (t : Nat) : Nat :=
  if t.testBit i.val then tables t ^^^ tables (t-2^i.val) else tables t

def readCompressed (loc : Nat → Nat) (tables : Nat → Nat) (x : Cube26) : F :=
  scalar ((tables (highPart x)).testBit (loc (lowPart x)))

theorem highStep_read (i : Fin 13) (loc : Nat → Nat) (tables : Nat → Nat) :
    readCompressed loc (highStep i tables) =
      changeAt (highAxis i) (readCompressed loc tables) := by
  funext x
  simp only [readCompressed, highStep, changeAt]
  by_cases hi : highAxis i ∈ x
  · have bit := (highBit i x).mpr hi
    have erase := eraseSplitHigh i x hi
    simp only [hi,bit,if_true,Nat.testBit_xor,sxor,erase.1,erase.2]
  · have bit : (highPart x).testBit i.val = false := by
      simpa using mt (highBit i x).mp hi
    simp [hi,bit]

def highProjection (is : List (Fin 13)) (tables : Nat → Nat) : Nat → Nat :=
  is.foldr highStep tables

theorem readsProjection (is : List (Fin 13)) (loc : Nat → Nat) (tables : Nat → Nat) :
    readCompressed loc (highProjection is tables) =
      changes (is.map highAxis) (readCompressed loc tables) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
      change readCompressed loc (highStep i (highProjection is tables)) =
        changeAt (highAxis i) (changes (is.map highAxis) (readCompressed loc tables))
      rw [highStep_read, ih]

theorem lowFoldReads (is : List (Fin 13)) (tables : Nat → Nat) :
    readTile (fun t => is.foldr (fun i w => WireGrid.lowStep w i.val) (tables t)) =
      changes (is.map lowAxis) (readTile tables) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
      change readTile (fun t => WireGrid.lowStep
        (is.foldr (fun j w => WireGrid.lowStep w j.val) (tables t)) i.val) =
        changeAt (lowAxis i) (changes (is.map lowAxis) (readTile tables))
      rw [lowStep_read, ih]

theorem lowMobius_reads (tables : Nat → Nat) :
    readTile (fun t => WireGrid.lowMobius (tables t)) =
      changes lowAxes.reverse (readTile tables) := by
  unfold WireGrid.lowMobius lowAxes
  rw [← List.map_reverse]
  rw [← lowFoldReads]
  congr

private theorem retainHigh (i : Fin 13) (x : Cube26) (hi : highAxis i ∈ x) :
    lowPart (x.erase (highAxis i)) = lowPart x ∧
      highPart (x.erase (highAxis i)) ≤ highPart x :=
  ⟨(eraseSplitHigh i x hi).1, (eraseSplitHigh i x hi).2 ▸ Nat.sub_le ..⟩

theorem highLocal (is : List (Fin 13)) (f g : Values) (x : Cube26)
    (same : ∀ y, lowPart y = lowPart x → highPart y ≤ highPart x → f y = g y) :
    changes (is.map highAxis) f x = changes (is.map highAxis) g x := by
  induction is generalizing x with
  | nil => exact same x rfl le_rfl
  | cons i is ih =>
      change changeAt (highAxis i) (changes (is.map highAxis) f) x =
        changeAt (highAxis i) (changes (is.map highAxis) g) x
      by_cases hi : highAxis i ∈ x
      · have preserve := retainHigh i x hi
        rw [changeAt, changeAt, ite_eq_left hi, ite_eq_left hi,
          ih x same, ih (x.erase (highAxis i))
            (fun y lo high => same y (lo.trans preserve.1) (high.trans preserve.2))]
      · unfold changeAt
        rw [ite_eq_right hi, ite_eq_right hi, ih x same]

def mixedAxes := highAxes ++ lowAxes.reverse

def mixedCoefficient (x : Cube26) : Values →ₗ[F] F :=
  (LinearMap.proj x).comp (changes mixedAxes)

theorem mixedCoefficient_kills (x : Cube26) {d : Nat} (large : d < x.card)
    {f : Values} (hf : f ∈ low 26 d) : mixedCoefficient x f = 0 := by
  have h : low 26 d≤LinearMap.ker (mixedCoefficient x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change changes mixedAxes (mon a.val) x = 0
    rw [onMon _ _ (by decide +kernel : mixedAxes.Nodup)]
    have all : mixedAxes.toFinset = univ := by decide
    have ne : a.val ≠ x := fun eq => (not_lt_of_ge (eq ▸ a.property)) large
    simp [all, agrees, ← Finset.Subset.antisymm_iff, ne]
  exact h hf

theorem changesAppend (xs ys : List (Fin 26)) (f : Values) :
    changes (xs ++ ys) f = changes xs (changes ys f) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
      change changeAt i (changes (xs ++ ys) f) = changeAt i (changes xs (changes ys f))
      rw [ih]

set_option maxRecDepth 131072 in
theorem outputRaw_exact (i : Fin 1600) (x : Cube26) :
    readTile (fun t => WireGrid.outputWord (WireGrid.fast t) i.val) x =
      bitsZ (keccakF (Direct24.state x)) i := by
  let t := highPart x
  let u : WireGrid.X t := ⟨x,rfl⟩
  have relation : WireGrid.Rel t (WireGrid.final t) (runW RC zeroWire) :=
    fold_relation (WireGrid.Rel t) _ _ (fun g w c hw => WireGrid.stepRel c hw)
      RC (WireGrid.initial t) zeroWire (WireGrid.init _)
  have e := relation (laneOf i) (bitOf i) u
  have exactWord : readTile (fun t => WireGrid.outputWord (WireGrid.fast t) i.val) x =
      WireGrid.ev (WireGrid.final t)[(laneOf i).val] (bitOf i) u := by
    rw [← WireGrid.fast_eq]
    have pos : lowPart x < 8192 := Nat.mod_lt _ (by decide)
    have lane : i.val/64<(WireGrid.fast t).toArray.size := by
      rw [Vector.size_toArray]
      have := i.isLt
      omega
    unfold readTile WireGrid.outputWord
    rw [WireGrid.project_read _ _ _ pos]
    change scalar ((((WireGrid.fast t).toArray[i.val/64]?).getD 0).testBit
      (64 * lowPart x + i.val%64)) =
      scalar ((WireGrid.fast t)[(laneOf i).val].testBit (WireGrid.loc (bitOf i) u))
    rw [getElem?_pos (WireGrid.fast t).toArray (i.val/64) lane, Option.getD_some]
    rfl
  exact exactWord.trans (e.trans
    (matches_run RC zeroWire (Direct24.state x) (Direct24.point x)
      (matches_initial _) (laneOf i) (bitOf i)))

def routeIndex (rs : List (Nat × Nat)) (j : Nat) : Nat :=
  rs.foldr (fun r k => if r.1.testBit k then r.2+k else k) j

theorem momentRoute (rs : List (Nat × Nat)) (w j : Nat) :
    (rs.foldl WireGrid.moveMoment w).testBit j = w.testBit (routeIndex rs j) := by
  induction rs generalizing w j with
  | nil => rfl
  | cons r rs ih =>
      rw [List.foldl_cons, ih]
      let p := routeIndex rs j
      change (WireGrid.moveMoment w r).testBit p =
        w.testBit (if r.1.testBit p then r.2+p else p)
      simp only [WireGrid.moveMoment, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight]
      cases h : r.1.testBit p <;> simp [h]

theorem retainedBit (w j : Nat) (fit : j < 16) :
    (WireGrid.retainMoments w).testBit j = w.testBit (routeIndex WireGrid.lowRoutes j) := by
  rw [WireGrid.retainMoments]
  change ((WireGrid.lowRoutes.foldl WireGrid.moveMoment w) &&& (2^16-1)).testBit j = _
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true fit, Bool.and_true, momentRoute]

theorem readsMixed (words cache loc : Nat → Nat) (x : Cube26)
    (fit : loc (lowPart x) < 16)
    (exactLoc : routeIndex WireGrid.lowRoutes (loc (lowPart x)) = lowPart x)
    (cacheExact : ∀ t ≤ highPart x, cache t = WireGrid.retainMoments
      (WireGrid.lowMobius (words t))) :
    readCompressed loc (highProjection (List.finRange 13) cache) x =
      mixedCoefficient x (readTile words) := by
  rw [readsProjection]
  change changes highAxes (readCompressed loc cache) x = changes mixedAxes (readTile words) x
  rw [mixedAxes, changesAppend, ← lowMobius_reads]
  apply highLocal
  intro y low high
  change scalar ((cache (highPart y)).testBit (loc (lowPart y))) =
    scalar ((WireGrid.lowMobius (words (highPart y))).testBit (lowPart y))
  rw [cacheExact _ high, low, retainedBit _ _ fit, exactLoc]

end MomentComposition

namespace PackedHigh
open FullCube MomentComposition

set_option maxRecDepth 131072

def pack (source : Nat → Nat) : Nat := Balanced.packF source 16 [13]

theorem packBit (source : Nat → Nat) (bound : ∀ t, source t < 2^16)
    (t : Fin 8192) (b : Fin 16) :
    (pack source).testBit (16*t.val+b.val) = (source t.val).testBit b.val := by
  have eq : pack source = fields source 16 8192 := Balanced.pack_ok _ _ _ _ rfl
  rw [eq,fieldsBit _ _ bound _ _ _ t.isLt b.isLt]

def digitMask (x : Bool) : Nat := if x then 2^16-1 else 0

private theorem maskBound (x : Bool) : digitMask x < 2^16 := by
  cases x <;> decide

private theorem maskBit (x : Bool) (b : Fin 16) : (digitMask x).testBit b.val = x := by
  exact (by decide +kernel : ∀ (u : Bool) (v : Fin 16), (digitMask u).testBit v.val = u) x b

def highMask (i : Fin 13) := pack fun t => digitMask (t.testBit i.val)

theorem highMaskBit (i : Fin 13) (t : Fin 8192) (b : Fin 16) :
    (highMask i).testBit (16*t.val+b.val) = t.val.testBit i.val := by
  rw [highMask, packBit _ (fun t => maskBound _) t b, maskBit]

def step (i : Fin 13) (w : Nat) : Nat :=
    w ^^^ ((w <<< (16*2^i.val)) &&& highMask i)

def readBits (w : Nat) (t b : Nat) := w.testBit (16*t+b)

private theorem smallOfHighBit (i : Fin 13) {t : Nat} (yes : t.testBit i.val = true) :
    2^i.val ≤ t := by
  by_contra! h
  rw [Nat.testBit_lt_two_pow h] at yes
  contradiction

theorem stepBit (i : Fin 13) (w : Nat) (t : Fin 8192) (b : Fin 16) :
    readBits (step i w) t.val b.val =
      if t.val.testBit i.val then readBits w t.val b.val ^^ readBits w (t.val-2^i.val) b.val
      else readBits w t.val b.val := by
  simp only [readBits,step,Nat.testBit_xor,Nat.testBit_and,highMaskBit i t b]
  by_cases yes : t.val.testBit i.val = true
  · have ge := smallOfHighBit i yes
    have big := Nat.mul_le_mul_left 16 ge
    have ge' : 16*2^i.val ≤ 16*t.val+b.val := big.trans (Nat.le_add_right ..)
    have address : 16*t.val+b.val-16*2^i.val = 16*(t.val-2^i.val)+b.val := by
      rw [Nat.mul_sub_left_distrib, Nat.add_comm (16*t.val), Nat.add_sub_assoc big, Nat.add_comm b.val]
    rw [yes,ite_eq_left rfl,Bool.and_true,Nat.testBit_shiftLeft,decide_eq_true ge',Bool.true_and,address]
  · have no : t.val.testBit i.val = false := Bool.eq_false_iff.mpr yes
    simp [no]

def packedProjection (is : List (Fin 13)) (source : Nat → Nat) : Nat :=
  is.foldr step (pack source)

theorem readProjection (is : List (Fin 13)) (source : Nat → Nat)
    (bound : ∀ t, source t < 2^16) (t : Fin 8192) (b : Fin 16) :
    readBits (packedProjection is source) t.val b.val =
      (highProjection is source t.val).testBit b.val := by
  induction is generalizing t with
  | nil => exact packBit source bound t b
  | cons i is ih =>
      change readBits (step i (packedProjection is source)) t.val b.val =
        (highStep i (highProjection is source) t.val).testBit b.val
      rw [stepBit]
      by_cases yes : t.val.testBit i.val = true
      · let prev : Fin 8192 := ⟨t.val-2^i.val,(Nat.sub_le ..).trans_lt t.isLt⟩
        have other := ih prev
        change readBits (packedProjection is source) (t.val-2^i.val) b.val =
          (highProjection is source (t.val-2^i.val)).testBit b.val at other
        simp only [highStep, yes, ite_true, Nat.testBit_xor, ih t, other]
      · have no : t.val.testBit i.val = false := Bool.eq_false_iff.mpr yes
        simp [highStep,no,ih t]

end PackedHigh
end

-- Slabs
section
set_option maxRecDepth 131072
namespace Slabs
open WireGrid FullCube MomentComposition

def gather (w d : Nat) (f : Nat → Nat) := Balanced.subtree f w 0 d

theorem read (w d : Nat) (f : Nat → Nat) (bound : ∀ i, f i < 2^w)
    {t j : Nat} (ht : t<2^d) (hj : j<w) :
    (gather w d f).testBit (w*t+j) = (f t).testBit j := by
  simp only [gather,Balanced.subtree_ok,Balanced.rangeF,Nat.zero_add]
  exact fieldsBit _ _ bound _ _ _ ht hj

def lanes (w d i : Nat) :=
  gather w d fun t => if t.testBit i then (1 <<< w)-1 else 0

theorem readLanes (w d i : Nat) {t j : Nat} (ht : t<2^d) (hj : j<w) :
    (lanes w d i).testBit (w*t+j)=t.testBit i := by
  have bw (u : Nat) : (if u.testBit i then (1 <<< w)-1 else 0)<2^w := by
    rw [Nat.one_shiftLeft]; split
    · exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
    · exact Nat.two_pow_pos _
  rw [lanes,read _ _ _ bw ht hj]
  split <;> simp_all [Nat.one_shiftLeft]

def step (w d i value : Nat) :=
  value ^^^ ((value <<< (w*2^i)) &&& lanes w d i)

theorem readStep (w d i value : Nat) {t j : Nat} (ht : t<2^d) (hj : j<w) :
    (step w d i value).testBit (w*t+j) =
       if t.testBit i then value.testBit (w*t+j) ^^ value.testBit (w*(t-2^i)+j)
       else value.testBit (w*t+j) := by
  rw [step,Nat.testBit_xor,Nat.testBit_and,readLanes w d i ht hj]
  cases yes : t.testBit i with
  | false => simp
  | true =>
    have le : 2^i≤t := by
      by_contra! small
      rw [Nat.testBit_lt_two_pow small] at yes
      contradiction
    have lew := Nat.mul_le_mul_left w le
    have e : w*t+j-w*2^i=w*(t-2^i)+j := by rw [Nat.mul_sub_left_distrib];omega
    rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),e]
    simp
def select (routes : List (Nat × Nat)) (n w : Nat) :=
  routes.foldl moveMoment w &&& ((1 <<< n)-1)

theorem readSelect (rs : List (Nat × Nat)) (n x j : Nat) (hj : j<n) :
    (select rs n x).testBit j=x.testBit (routeIndex rs j) := by
  rw [select,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
    decide_eq_true hj,Bool.and_true,momentRoute]

def blow (x : Nat) (w : Nat) : Nat → Nat
| 0 => x
| k+1 => let y := blow x w k
         y ||| (y <<< (w <<< k))

def quickMask (w d i : Nat) :=
  let n := w <<< i
  blow (((1 <<< n)-1) <<< n) (2*n) (d-1-i)

def quickStep (w d i x : Nat) :=
  x ^^^ ((x <<< (w <<< i)) &&& quickMask w d i)
theorem same {w d i : Nat} (mask : lanes w d i=quickMask w d i) :
    quickStep w d i=step w d i := by
  funext x
  simp only [quickStep,step,mask,Nat.shiftLeft_eq]

end Slabs
end

-- Crunch
section
set_option maxRecDepth 131072
set_option exponentiation.threshold 16384
namespace ParallelStream
open FullCube WireGrid MomentComposition

theorem routeSafe (j : Fin 16) : routeIndex lowRoutes j.val≤8176+j.val := by
  exact (by decide +kernel : ∀ a : Fin 16, routeIndex lowRoutes a.val≤8176+a.val) j

end ParallelStream

namespace Ripple
open ParallelStream WireGrid MomentComposition
def spanBits (d : Nat) := 64 <<< d
def bottom (d w : Nat) := Nat.land w (Nat.sub (Nat.shiftLeft 1 (spanBits d)) 1)
def merge (d w : Nat) := Nat.xor (bottom d w) (Nat.shiftRight w (spanBits d))
def val (v i z : Nat) := v.testBit (64*i+z)
-- Read a coefficient recursively, taking the XOR of the two subcubes when the axis is set.
def cell (v z : Nat) : Nat → Nat → Bool
| 0,i => val v i z
| k+1,i => if i.testBit k then cell v z k i ^^ cell v z k (i-2^k) else cell v z k i
theorem lower (k w z i : Nat) (hi : i<2^k) (hz : z<64) :
    cell w z (k+1) i = cell (bottom k w) z k i := by
  rw [cell,Nat.testBit_lt_two_pow hi,if_neg (by decide)]
  suffices ∀ a n, n<2^k → cell w z a n = cell (bottom k w) z a n from this k i hi
  intro a
  induction a with
  | zero =>
    intro n hn
    change val w n z = ((w &&& ((1 <<< spanBits k)-1))).testBit _
    rw [val,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,spanBits,Nat.shiftLeft_eq,
      decide_eq_true (by omega : 64*n+z < 64*2^k),Bool.and_true]
  | succ a ih =>
    intro n hn
    rw [cell,cell,ih n hn,ih _ ((Nat.sub_le ..).trans_lt hn)]
theorem upper (k w z i : Nat) (hi : i<2^k) (hz : z<64) :
    cell w z (k+1) (2^k+i) = cell (merge k w) z k i := by
  have aux (a : Nat) (ha : a≤k) (n : Nat) (hn : n<2^k) :
       cell (merge k w) z a n = (cell w z a (2^k+n) ^^ cell w z a n) := by
    induction a generalizing n with
    | zero =>
      change (((w &&& ((1 <<< spanBits k)-1)) ^^^ (w >>> spanBits k))).testBit (64*n+z) =
           (w.testBit (64*(2^k+n)+z) ^^ w.testBit (64*n+z))
      rw [Nat.testBit_xor,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
        Nat.testBit_shiftRight,spanBits,Nat.shiftLeft_eq,decide_eq_true (by omega : 64*n+z < 64*2^k),
        Bool.and_true,Nat.mul_add,Nat.add_assoc,Bool.xor_comm]
    | succ a ih =>
      rw [cell,cell,cell,Nat.testBit_two_pow_add_gt ha]
      by_cases e : n.testBit a = true
      · have b : 2^a ≤ n := by
          by_contra! h
          rw [Nat.testBit_lt_two_pow h] at e
          contradiction
        rw [if_pos e,if_pos e,if_pos e,ih (by omega) n hn, ih (by omega) _ ((Nat.sub_le ..).trans_lt hn),
          show 2^k+n-2^a=2^k+(n-2^a) by omega]
        exact (by decide : ∀ x y u v : Bool, ((x ^^ y) ^^ (u ^^ v)) = ((x ^^ u) ^^ (y ^^ v))) _ _ _ _
      · rw [if_neg e,if_neg e,if_neg e,ih (by omega) n hn]
  rw [aux k le_rfl i hi, cell,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hi,
    Nat.add_sub_cancel_left]
  rfl
open ParallelStream WireGrid MomentComposition
def part (d i x : Nat) :=
  let s := spanBits i
  Nat.xor x (Nat.shiftLeft (Nat.land x (Slabs.blow ((1 <<< s)-1) (2*s) (d-1-i))) s)
def run (d w : Nat) : Nat → Nat
  | 0 => w
  | i+1 => part d i (run d w i)
def good (d : Nat) := ∀ i : Fin d,
    Slabs.blow ((1 <<< spanBits i.val)-1) (2*spanBits i.val) (d-1-i.val) <<< spanBits i.val =
      Slabs.lanes 64 d i.val
theorem run_ok (d w z i n : Nat) (h : good d) (hz : z<64) (hi : i<2^d) (hn : n≤d) :
    val (run d w n) i z = cell w z n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have key (u : Nat) : part d n u = Slabs.step 64 d n u := by
      change u ^^^ ((u &&& _) <<< spanBits n) = _
      rw [Nat.shiftLeft_and_distrib,h ⟨n,hn⟩,show spanBits n=64*2^n from Nat.shiftLeft_eq .. ]
      rfl
    rw [run,key,val,Slabs.readStep _ _ _ _ hi hz,cell]
    simp only [val] at ih
    rw [ih i hi (by omega),ih _ ((Nat.sub_le ..).trans_lt hi) (by omega)]
theorem good10 : good 10 := by
  intro i
  fin_cases i <;> decide +kernel
def total : Nat → Nat → Nat
  | 0,w => w
  | k+1,w => total k (merge k w)
theorem total_ok (k w z : Nat) (hz : z<64) :
    (total k w).testBit z = cell w z k (2^k-1) := by
  induction k generalizing w with
  | zero => simp [total,cell,val]
  | succ k ih =>
    have e : 0 < 2^k := Nat.two_pow_pos _
    rw [total,ih,show 2^(k+1)-1=2^k+(2^k-1) by rw [Nat.pow_succ];omega,upper _ _ _ _ (by omega) hz]
theorem full_ok (w z i : Nat) (hz : z<64) (hi : i<8192) :
    (lowMobius (project w z)).testBit i = cell w z 13 i := by
  have aux (n : Nat) (hn : n≤13) (j : Nat) (hj : j<8192) :
      ((List.range n).foldl lowStep (project w z)).testBit j = cell w z n j := by
    induction n generalizing j with
    | zero => exact project_read _ _ _ hj
    | succ n ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,lowStep,
        Nat.testBit_xor,Nat.testBit_and,SinglePlane.bit hn hj,Nat.testBit_shiftLeft,Nat.one_shiftLeft,cell]
      by_cases h : j.testBit n=true
      · have le : 2^n≤j := by
          by_contra! ht
          rw [Nat.testBit_lt_two_pow ht] at h
          contradiction
        rw [if_pos h,decide_eq_true le,Bool.true_and,h,Bool.and_true,ih (by omega) _ hj,ih (by omega) _ ((Nat.sub_le ..).trans_lt hj)]
      · simp [h,Bool.eq_false_iff.mpr h,ih (by omega) j hj]
  exact aux 13 le_rfl i hi
open ParallelStream WireGrid MomentComposition FullCube
def chooseRow (j : Nat) := lowMasks[j]?.getD 0
theorem routes : ∀ j : Fin 16, chooseRow j = routeIndex lowRoutes j := by decide +kernel
-- The low half contributes two totals and one block with coordinate eight fixed.
def priority (r j : Nat) :=
  if j=0 then total 11 (bottom 11 r)
  else if j=1 then total 8 (bottom 8 (merge 9 (merge 10 (merge 11 r))))
  else total 12 r
theorem priority_ok (r j z : Nat) (hj : j<3) (hz : z<64) :
    (priority r j).testBit z = cell r z 12 (chooseRow j) := by
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with e|e|e
  · subst j
    rw [priority,if_pos rfl,show chooseRow 0 = 2047 by decide,total_ok _ _ _ hz,
      lower 11 _ _ _ (by decide) hz]
    rfl
  · subst j
    rw [priority,if_neg (by decide),if_pos rfl,
      show chooseRow 1 = 2^11+(2^10+(2^9+255)) by decide,total_ok _ _ _ hz,
      upper 11 _ _ _ (by decide) hz,upper 10 _ _ _ (by decide) hz,
      upper 9 _ _ _ (by decide) hz,lower 8 _ _ _ (by decide) hz]
    rfl
  · subst j
    rw [priority,if_neg (by decide),if_neg (by decide),show chooseRow 2 = 2^12-1 by decide]
    exact total_ok 12 r z hz
-- The next two columns use one total each. Eleven more share a ten-axis transform.
def selectAt (w j : Nat) :=
  let a := chooseRow j
  let x := merge 12 w
  let y := merge 11 x
  let u := merge 10 y
  if j < 3 then priority (bottom 12 w) j
  else if j = 3 then total 11 (bottom 11 x)
  else if j = 4 then total 10 (bottom 10 y)
  else Nat.shiftRight (run 10 u 10) (64*(a-7168))
def grab (w j : Nat) := Nat.land (selectAt w j) 18446744073709551615
def packet (w : Nat) := fields (grab w) 64 16
theorem select_ok (w j z : Nat) (hj : j<16) (hz : z<64) :
    (selectAt w j).testBit z = cell w z 13 (chooseRow j) := by
  unfold selectAt
  dsimp only
  by_cases l : j<3
  · have b : chooseRow j < 4096 :=
      (by decide +kernel : ∀ i : Fin 3, chooseRow i < 4096) ⟨j,l⟩
    rw [if_pos l,lower 12 w z _ b hz,priority_ok _ _ _ l hz]
  rw [if_neg l]
  have b : 4096 ≤ chooseRow j ∧ chooseRow j < 8192 :=
    (by decide +kernel : ∀ i : Fin 16, ¬i.val<3 → 4096 ≤ chooseRow i ∧ chooseRow i <8192) ⟨j,hj⟩ l
  conv_rhs => rw [show chooseRow j=2^12+(chooseRow j-4096) by omega]
  rw [upper 12 _ _ _ (by omega) hz]
  split
  · subst j
    rw [total_ok _ _ _ hz,lower 11 _ _ _ (by decide) hz]
    rfl
  next h =>
    have c : 6144 ≤ chooseRow j :=
      (by decide +kernel : ∀ i : Fin 16, 3 < i.val → 6144 ≤ chooseRow i) ⟨j,hj⟩ (by dsimp; omega)
    rw [show chooseRow j-4096=2^11+(chooseRow j-6144) by omega,upper 11 _ _ _ (by omega) hz]
    split
    · subst j
      rw [total_ok _ _ _ hz,lower 10 _ _ _ (by decide) hz]
      rfl
    next h' =>
      have d : 7168 ≤ chooseRow j :=
        (by decide +kernel : ∀ i : Fin 16, 4 < i.val → 7168 ≤ chooseRow i) ⟨j,hj⟩ (by dsimp; omega)
      rw [show chooseRow j-6144=2^10+(chooseRow j-7168) by omega,upper 10 _ _ _ (by omega) hz,Nat.shiftRight_eq,Nat.testBit_shiftRight]
      exact run_ok 10 _ _ _ 10 good10 hz (by omega) le_rfl
theorem readPacket (w j z : Nat) (hj : j<16) (hz : z<64) :
    (packet w).testBit (64*j+z)=(lowMobius (project w z)).testBit (routeIndex lowRoutes j) := by
  have bound (k) : grab w k < 2^64 := Nat.and_le_right.trans_lt (by decide : 18446744073709551615 < 2^64)
  have a : routeIndex lowRoutes j < 8192 := by have := routeSafe ⟨j,hj⟩; dsimp at this; omega
  rw [packet,fieldsBit _ _ bound _ _ _ hj hz,grab,Nat.land_eq,Nat.testBit_and,
    show (18446744073709551615:Nat)=2^64-1 from rfl,Nat.testBit_two_pow_sub_one,decide_eq_true hz,
    Bool.and_true,select_ok _ _ _ hj hz,full_ok _ _ _ hz a, routes ⟨j,hj⟩]
end Ripple
end

-- Packed
section
set_option maxRecDepth 131072
set_option exponentiation.threshold 16384
namespace ParallelStream
open FullCube WireGrid MomentComposition

def twist (w : Nat) (r : Nat × Nat) :=
  let x := (w ^^^ (w >>> r.2)) &&& r.1
  (w ^^^ x) ^^^ (x <<< r.2)
def navigate (r : Nat × Nat) (j : Nat) :=
  if r.1.testBit j then r.2+j else
    if r.2≤j ∧ r.1.testBit (j-r.2) then j-r.2 else j
def safe (r : Nat × Nat) := (r.1 &&& (r.1 <<< r.2))=0

theorem twistBit (r : Nat × Nat) (h : safe r) (w j : Nat) :
    (twist w r).testBit j=w.testBit (navigate r j) := by
  have a := congrArg (fun n : Nat => n.testBit j) h
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.zero_testBit] at a
  simp only [twist,navigate,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft]
  by_cases le : r.2≤j
  · rw [Nat.add_sub_of_le le]
    cases x : r.1.testBit j <;> cases y : r.1.testBit (j-r.2) <;>
      simp [le,x,y] at a ⊢
    cases w.testBit j <;> cases w.testBit (j-r.2) <;> rfl
  · cases x : r.1.testBit j <;> simp [le,x]

theorem wired (l : List (Nat × Nat)) (h : ∀ r∈l,safe r) (w j : Nat) :
    (l.foldl twist w).testBit j=w.testBit (l.foldr navigate j) := by
  induction l generalizing w with
  | nil => rfl
  | cons r l ih =>
    simp only [List.foldl_cons,List.foldr_cons,ih (by simpa using (List.forall_mem_cons.mp h).2),
      twistBit r ((List.forall_mem_cons.mp h).1)]

-- The sixteen fields stay in their original order until the high transform.
def keep (w : Nat) := Ripple.packet w &&& ((1 <<< 1024)-1)
theorem keepBound (w : Nat) : keep w < 2^1024 := by
  unfold keep
  rw [Nat.one_shiftLeft];exact Nat.and_le_right.trans_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
theorem keepRead (w : Nat) (z : Fin 64) (b : Fin 16) :
    (keep w).testBit (64*b.val+z.val)=
    (retainMoments (lowMobius (project w z.val))).testBit b.val := by
  rw [keep,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
      decide_eq_true (by omega : 64*b.val+z.val<1024),Bool.and_true,
      Ripple.readPacket _ _ _ b.isLt z.isLt,retainedBit _ _ b.isLt]

def chunk (g : Table) (n : Nat) :=
  fields (fun j => keep (g.toArray[13*n+j]?.getD 0)) 1024 13
def compress (tile : Nat) : List Nat :=
  let g := fast tile
  List.ofFn fun n : Fin 2 => chunk g n.val
def offset (i b : Nat) := 1024*(i/64%13)+(64*b+i%64)
def viewBit (v : List Nat) (i : Fin 1600) (b : Nat) : Nat :=
  if (v[i.val/832]?.getD 0).testBit (offset i.val b) then 1 else 0
def piece (cache : List Nat) (i : Fin 1600) : Nat :=
  (fields (viewBit cache i) 1 16) &&& (2^16-1)
theorem piece_bound (cache : List Nat) (i : Fin 1600) : piece cache i<2^16 :=
  Nat.and_le_right.trans_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide : 0<1))
theorem piece_bit (v : List Nat) (i : Fin 1600) {b : Nat} (hb : b<16) :
    (piece v i).testBit b=(v[i.val/832]?.getD 0).testBit (offset i.val b) := by
  have bound (j : Nat) : viewBit v i j < 2^1 := by unfold viewBit;split <;> decide
  rw [piece,Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true hb,Bool.and_true]
  have e := fieldsBit (viewBit v i) 1 bound 16 b 0 hb (by decide)
  simp only [Nat.one_mul,Nat.add_zero] at e
  rw [e,viewBit]
  cases h : (v[i.val/832]?.getD 0).testBit (offset i.val b) <;> rfl

theorem read_piece (t : Nat) (i : Fin 1600) :
    piece (compress t) i = retainMoments (lowMobius (outputWord (fast t) i.val)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have h : i.val/832<2 := by omega
  by_cases hj : j<16
  · rw [piece_bit _ _ hj,compress,List.getElem?_ofFn,dif_pos h,Option.getD_some]
    let l := i.val/64%13
    have lt : l<13 := by dsimp [l];omega
    change (chunk (fast t) (i.val/832)).testBit (1024*l+(64*j+i.val%64)) = _
    rw [chunk,fieldsBit _ _ (fun _ => keepBound _) _ _ _ lt (by omega),
        show 13*(i.val/832)+l=i.val/64 by dsimp [l];omega]
    exact keepRead _ ⟨_,by omega⟩ ⟨_,hj⟩
  · rw [piece,retainMoments,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
      decide_eq_false hj,Bool.and_false,Nat.testBit_and,Nat.one_shiftLeft,
      Nat.testBit_two_pow_sub_one,decide_eq_false hj,Bool.and_false]

def moments (archive : Nat → List Nat) (i : Fin 1600) :=
  PackedHigh.packedProjection (List.finRange 13) (fun t => piece (archive t) i)

theorem read_moment (archive : Nat → List Nat)
    (cached : ∀ t<8192,archive t=compress t)
    (i : Fin 1600) (s : Cube26) (b : ℕ)
    (bound : highPart s < 8192) (fit : b<16)
    (pos : routeIndex lowRoutes b = lowPart s) :
    Bound24.scalar ((moments archive i).testBit (16*highPart s+b)) =
    mixedCoefficient s (fun x => Bound24.bitsZ (Bound24.keccakF (Direct24.state x)) i) := by
  let words := fun t => outputWord (fast t) i.val
  let data := fun t => piece (archive t) i
  have hh := PackedHigh.readProjection (List.finRange 13) data
    (fun _ => piece_bound _ _) ⟨_,bound⟩ ⟨_,fit⟩
  change (moments archive i).testBit (16*highPart s+b)=_ at hh
  rw [hh]
  have mat := readsMixed words data (fun _ => b) s fit pos (by
    intro t ht
    dsimp only [data,words]
    rw [cached t (by omega),read_piece])
  have word_eq : readTile words = _ := funext (outputRaw_exact i)
  exact mat.trans (congrArg (mixedCoefficient s) word_eq)
end ParallelStream
end

-- Archive
section
set_option maxRecDepth 131072
namespace ParallelStream

abbrev Store := Nat → List Nat
def Valid (a w : ℕ) (f : Store) : Prop := ∀ t<w, f t = compress (a+t)
def join (w : ℕ) (f g : Store) : Store :=
  fun t => if t<w then f t else g (t-w)
theorem validJoin {a w : ℕ} {f g : Store} (hf : Valid a w f)
    (hg : Valid (a+w) w g) : Valid a (w+w) (join w f g) := by
  intro t ht
  rw [join]
  split
  · exact hf _ (by omega)
  · rw [hg _ (by omega),show a+w+(t-w)=a+t by omega]
theorem validLeaf {a : ℕ} {x : List Nat} (h : compress a=x) :
    Valid a 1 (fun _ => x) := by
  intro t ht
  rw [show t=0 by omega,Nat.add_zero,h]
end ParallelStream
end

-- FastDef
section
set_option maxRecDepth 131072
set_option exponentiation.threshold 16384
namespace Dense
open WireGrid ParallelStream
abbrev Vec := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
local infixl:33 " +++ " => Nat.xor
local infixl:35 " *** " => Nat.land
def fromVec (x : Vec) : Table := #v[(x.1), (x.2.1), (x.2.2.1), (x.2.2.2.1), (x.2.2.2.2.1), (x.2.2.2.2.2.1), (x.2.2.2.2.2.2.1), (x.2.2.2.2.2.2.2.1), (x.2.2.2.2.2.2.2.2.1), (x.2.2.2.2.2.2.2.2.2.1), (x.2.2.2.2.2.2.2.2.2.2.1), (x.2.2.2.2.2.2.2.2.2.2.2.1), (x.2.2.2.2.2.2.2.2.2.2.2.2.1), (x.2.2.2.2.2.2.2.2.2.2.2.2.2.1), (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)]
def step (g : Vec) (rc : Nat) : Vec :=
  let g0 := (g.1)
  let g1 := (g.2.1)
  let g2 := (g.2.2.1)
  let g3 := (g.2.2.2.1)
  let g4 := (g.2.2.2.2.1)
  let g5 := (g.2.2.2.2.2.1)
  let g6 := (g.2.2.2.2.2.2.1)
  let g7 := (g.2.2.2.2.2.2.2.1)
  let g8 := (g.2.2.2.2.2.2.2.2.1)
  let g9 := (g.2.2.2.2.2.2.2.2.2.1)
  let g10 := (g.2.2.2.2.2.2.2.2.2.2.1)
  let g11 := (g.2.2.2.2.2.2.2.2.2.2.2.1)
  let g12 := (g.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g13 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g14 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g15 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g16 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g17 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g18 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g19 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g20 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g21 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g22 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g23 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g24 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  let c0 := g0 +++ g5 +++ g10 +++ g15 +++ g20
  let c1 := g1 +++ g6 +++ g11 +++ g16 +++ g21
  let c2 := g2 +++ g7 +++ g12 +++ g17 +++ g22
  let c3 := g3 +++ g8 +++ g13 +++ g18 +++ g23
  let c4 := g4 +++ g9 +++ g14 +++ g19 +++ g24
  let d0 := c4 +++ rol c1 1
  let d1 := c0 +++ rol c2 1
  let d2 := c1 +++ rol c3 1
  let d3 := c2 +++ rol c4 1
  let d4 := c3 +++ rol c0 1
  let s0 := rol (g0 +++ d0) 0
  let s1 := rol (g6 +++ d1) 44
  let s2 := rol (g12 +++ d2) 43
  let s3 := rol (g18 +++ d3) 21
  let s4 := rol (g24 +++ d4) 14
  let s5 := rol (g3 +++ d3) 28
  let s6 := rol (g9 +++ d4) 20
  let s7 := rol (g10 +++ d0) 3
  let s8 := rol (g16 +++ d1) 45
  let s9 := rol (g22 +++ d2) 61
  let s10 := rol (g1 +++ d1) 1
  let s11 := rol (g7 +++ d2) 6
  let s12 := rol (g13 +++ d3) 25
  let s13 := rol (g19 +++ d4) 8
  let s14 := rol (g20 +++ d0) 18
  let s15 := rol (g4 +++ d4) 27
  let s16 := rol (g5 +++ d0) 36
  let s17 := rol (g11 +++ d1) 10
  let s18 := rol (g17 +++ d2) 15
  let s19 := rol (g23 +++ d3) 56
  let s20 := rol (g2 +++ d2) 62
  let s21 := rol (g8 +++ d3) 55
  let s22 := rol (g14 +++ d4) 39
  let s23 := rol (g15 +++ d0) 41
  let s24 := rol (g21 +++ d1) 2
  let v0 := s0 +++ (s2 +++ (s1 *** s2)) +++ rc
  let v1 := s1 +++ (s3 +++ (s2 *** s3))
  let v2 := s2 +++ (s4 +++ (s3 *** s4))
  let v3 := s3 +++ (s0 +++ (s4 *** s0))
  let v4 := s4 +++ (s1 +++ (s0 *** s1))
  let v5 := s5 +++ (s7 +++ (s6 *** s7))
  let v6 := s6 +++ (s8 +++ (s7 *** s8))
  let v7 := s7 +++ (s9 +++ (s8 *** s9))
  let v8 := s8 +++ (s5 +++ (s9 *** s5))
  let v9 := s9 +++ (s6 +++ (s5 *** s6))
  let v10 := s10 +++ (s12 +++ (s11 *** s12))
  let v11 := s11 +++ (s13 +++ (s12 *** s13))
  let v12 := s12 +++ (s14 +++ (s13 *** s14))
  let v13 := s13 +++ (s10 +++ (s14 *** s10))
  let v14 := s14 +++ (s11 +++ (s10 *** s11))
  let v15 := s15 +++ (s17 +++ (s16 *** s17))
  let v16 := s16 +++ (s18 +++ (s17 *** s18))
  let v17 := s17 +++ (s19 +++ (s18 *** s19))
  let v18 := s18 +++ (s15 +++ (s19 *** s15))
  let v19 := s19 +++ (s16 +++ (s15 *** s16))
  let v20 := s20 +++ (s22 +++ (s21 *** s22))
  let v21 := s21 +++ (s23 +++ (s22 *** s23))
  let v22 := s22 +++ (s24 +++ (s23 *** s24))
  let v23 := s23 +++ (s20 +++ (s24 *** s20))
  let v24 := s24 +++ (s21 +++ (s20 *** s21))
  (v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24)
def start (t : Nat) : Vec := (first t, broadcast 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
def loop (t : Nat) :=
  (Bound24.RC.map rcWord).foldl step (start t)
end Dense
end

-- StepOnly
section
set_option maxRecDepth 131072
namespace Dense
open WireGrid ParallelStream
open Bound24 (RC Lane)
theorem extract0 (g : Vec) : (fromVec g)[0]=(g.1) := rfl
theorem extract1 (g : Vec) : (fromVec g)[1]=(g.2.1) := rfl
theorem extract2 (g : Vec) : (fromVec g)[2]=(g.2.2.1) := rfl
theorem extract3 (g : Vec) : (fromVec g)[3]=(g.2.2.2.1) := rfl
theorem extract4 (g : Vec) : (fromVec g)[4]=(g.2.2.2.2.1) := rfl
theorem extract5 (g : Vec) : (fromVec g)[5]=(g.2.2.2.2.2.1) := rfl
theorem extract6 (g : Vec) : (fromVec g)[6]=(g.2.2.2.2.2.2.1) := rfl
theorem extract7 (g : Vec) : (fromVec g)[7]=(g.2.2.2.2.2.2.2.1) := rfl
theorem extract8 (g : Vec) : (fromVec g)[8]=(g.2.2.2.2.2.2.2.2.1) := rfl
theorem extract9 (g : Vec) : (fromVec g)[9]=(g.2.2.2.2.2.2.2.2.2.1) := rfl
theorem extract10 (g : Vec) : (fromVec g)[10]=(g.2.2.2.2.2.2.2.2.2.2.1) := rfl
theorem extract11 (g : Vec) : (fromVec g)[11]=(g.2.2.2.2.2.2.2.2.2.2.2.1) := rfl
theorem extract12 (g : Vec) : (fromVec g)[12]=(g.2.2.2.2.2.2.2.2.2.2.2.2.1) := rfl
theorem extract13 (g : Vec) : (fromVec g)[13]=(g.2.2.2.2.2.2.2.2.2.2.2.2.2.1) := rfl
theorem extract14 (g : Vec) : (fromVec g)[14]=(g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) := rfl
theorem extract15 (g : Vec) : (fromVec g)[15]=(g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) := rfl
theorem extract16 (g : Vec) : (fromVec g)[16]=(g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) := rfl
theorem extract17 (g : Vec) : (fromVec g)[17]=(g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) := rfl
theorem extract18 (g : Vec) : (fromVec g)[18]=(g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) := rfl
theorem extract19 (g : Vec) : (fromVec g)[19]=(g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) := rfl
theorem extract20 (g : Vec) : (fromVec g)[20]=(g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) := rfl
theorem extract21 (g : Vec) : (fromVec g)[21]=(g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) := rfl
theorem extract22 (g : Vec) : (fromVec g)[22]=(g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) := rfl
theorem extract23 (g : Vec) : (fromVec g)[23]=(g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) := rfl
theorem extract24 (g : Vec) : (fromVec g)[24]=(g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) := rfl
theorem sameStep (v : Vec) (r : Nat) :
    fromVec (step v r) = Wiring.slim (· ^^^ ·) (· &&& ·) rol r (fromVec v) := by
  simp only [Wiring.slim,extract0,extract1,extract2,extract3,extract4,extract5,extract6,extract7,extract8,extract9,extract10,extract11,extract12,extract13,extract14,extract15,extract16,extract17,extract18,extract19,extract20,extract21,extract22,extract23,extract24]
  rfl
end Dense
end

-- Startup
section
set_option maxRecDepth 131072
namespace Dense
open WireGrid ParallelStream
open Bound24 (RC Lane)

theorem seed (a b : Nat) : fromVec (a,b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0) =
    Vector.ofFn (fun i : Fin 25 => if i.val=0 then a else if i.val=1 then b else 0) := by
  let v : Vec := (a,b,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0)
  have h (i : Fin 25) : (fromVec v)[i.val] = (if i.val=0 then a else if i.val=1 then b else 0) := by
    fin_cases i <;> rfl
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  exact h ⟨_,hi⟩
theorem sameStart (t : Nat) : fromVec (start t)=initial t := seed _ _
theorem sameFast (t : Nat) : fromVec (loop t)=fast t := by
  have e (v : Vec) (l : List Lane) :
      fromVec ((l.map rcWord).foldl step v) = l.foldl (fun g c => slim c g) (fromVec v) := by
    induction l generalizing v with
    | nil => rfl
    | cons r l ih =>
      simp only [List.map_cons,List.foldl_cons,ih,sameStep,slim]
  rw [loop,e,sameStart];rfl
end Dense
end

-- Brisk
section
set_option maxRecDepth 8192
set_option exponentiation.threshold 16384
namespace Brisk
open Ripple
open ParallelStream WireGrid FullCube MomentComposition Dense
-- Abstract the shift in the last eleven fields while checking the layout by conversion.
def byRow (f : Nat → Nat → Nat) (a b c u v t j : Nat) :=
  let index := chooseRow j
  Nat.land (if j<3 then (if j=0 then a else if j=1 then b else c) else if j=3 then u else if j=4 then v
            else f t (64*(index-7168))) 18446744073709551615
def byColumns (f : Nat → Nat → Nat) (a b c u v t : Nat) :=
  Nat.lor (Nat.land a 18446744073709551615)
    (Nat.shiftLeft (Nat.lor (Nat.land b 18446744073709551615)
    (Nat.shiftLeft (Nat.lor (Nat.land c 18446744073709551615)
    (Nat.shiftLeft (Nat.lor (Nat.land u 18446744073709551615)
    (Nat.shiftLeft (Nat.lor (Nat.land v 18446744073709551615)
    (Nat.shiftLeft (Nat.lor (Nat.land (f t 32704) 18446744073709551615)
    (Nat.shiftLeft (Nat.lor (Nat.land (f t 49088) 18446744073709551615)
    (Nat.shiftLeft (Nat.lor (Nat.land (f t 57280) 18446744073709551615)
    (Nat.shiftLeft (Nat.lor (Nat.land (f t 61376) 18446744073709551615)
    (Nat.shiftLeft (Nat.lor (Nat.land (f t 63424) 18446744073709551615)
    (Nat.shiftLeft (Nat.lor (Nat.land (f t 64448) 18446744073709551615)
    (Nat.shiftLeft (Nat.lor (Nat.land (f t 64960) 18446744073709551615)
    (Nat.shiftLeft (Nat.lor (Nat.land (f t 65216) 18446744073709551615)
    (Nat.shiftLeft (Nat.lor (Nat.land (f t 65344) 18446744073709551615)
    (Nat.shiftLeft (Nat.lor (Nat.land (f t 65408) 18446744073709551615)
    (Nat.shiftLeft (Nat.lor (Nat.land (f t 65472) 18446744073709551615)
    (Nat.shiftLeft (0) 64)) 64)) 64)) 64)) 64)) 64)) 64)) 64)) 64)) 64)) 64)) 64)) 64)) 64)) 64)) 64)
theorem readers (f : Nat → Nat → Nat) (a b c u v t : Nat) : byColumns f a b c u v t = FullCube.fields (byRow f a b c u v t) 64 16 := by rfl
def directRead (w : Nat) :=
  let x := merge 12 w
  let y := merge 11 x
  let r := bottom 12 w
  let a := (merge 0 (merge 1 (merge 2 (merge 3 (merge 4 (merge 5 (merge 6 (merge 7 (merge 8 (merge 9 (merge 10 (bottom 11 r))))))))))))
  let b := (merge 0 (merge 1 (merge 2 (merge 3 (merge 4 (merge 5 (merge 6 (merge 7 (bottom 8 (merge 9 (merge 10 (merge 11 r))))))))))))
  let c := (merge 0 (merge 1 (merge 2 (merge 3 (merge 4 (merge 5 (merge 6 (merge 7 (merge 8 (merge 9 (merge 10 (merge 11 r))))))))))))
  let t := (part 10 9 (part 10 8 (part 10 7 (part 10 6 (part 10 5 (part 10 4 (part 10 3 (part 10 2 (part 10 1 (part 10 0 (merge 10 y)))))))))))
  let u := (merge 0 (merge 1 (merge 2 (merge 3 (merge 4 (merge 5 (merge 6 (merge 7 (merge 8 (merge 9 (merge 10 (bottom 11 x))))))))))))
  let v := (merge 0 (merge 1 (merge 2 (merge 3 (merge 4 (merge 5 (merge 6 (merge 7 (merge 8 (merge 9 (bottom 10 y)))))))))))
  byColumns Nat.shiftRight a b c u v t
theorem directRead_eq (w : Nat) : directRead w = packet w :=
  readers Nat.shiftRight (total 11 (bottom 11 (bottom 12 w)))
    (total 8 (bottom 8 (merge 9 (merge 10 (merge 11 (bottom 12 w)))))) (total 12 (bottom 12 w)) (total 11 (bottom 11 (merge 12 w)))
    (total 10 (bottom 10 (merge 11 (merge 12 w)))) (Ripple.run 10 (merge 10 (merge 11 (merge 12 w))) 10)
def takeWord (w : Nat) := directRead w &&& ((1 <<< 1024)-1)
def squash (x : Vec) : List Nat :=
  [(takeWord (x.1) ||| ((takeWord (x.2.1) ||| ((takeWord (x.2.2.1) ||| ((takeWord (x.2.2.2.1) ||| ((takeWord (x.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| (0 <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)),
   (takeWord (x.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) ||| ((takeWord 0 ||| (0 <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024))]
def emitValues (t : Nat) := squash (loop t)
theorem sameKeep (w : Nat) : takeWord w = keep w := by rw [takeWord,directRead_eq]; rfl

theorem transfer (h : Nat → Nat) (x : Vec) :
    [(h (x.1) ||| ((h (x.2.1) ||| ((h (x.2.2.1) ||| ((h (x.2.2.2.1) ||| ((h (x.2.2.2.2.1) ||| ((h (x.2.2.2.2.2.1) ||| ((h (x.2.2.2.2.2.2.1) ||| ((h (x.2.2.2.2.2.2.2.1) ||| ((h (x.2.2.2.2.2.2.2.2.1) ||| ((h (x.2.2.2.2.2.2.2.2.2.1) ||| ((h (x.2.2.2.2.2.2.2.2.2.2.1) ||| ((h (x.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((h (x.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| (0 <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)),
   (h (x.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((h (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((h (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((h (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((h (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((h (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((h (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((h (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((h (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((h (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((h (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((h (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) ||| ((h 0 ||| (0 <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024))] =
    List.ofFn (fun n : Fin 2 => fields (fun j => h ((fromVec x).toArray[13*n.val+j]?.getD 0)) 1024 13) := by
  rfl
theorem samePack (x : Vec) : squash x =
    List.ofFn (fun n : Fin 2 => chunk (fromVec x) n.val) := by
  have hh : takeWord=keep := funext sameKeep
  rw [squash,hh]
  exact transfer keep x
theorem same (t : Nat) : emitValues t = compress t := by rw [emitValues,samePack,sameFast]; rfl
end Brisk
end

-- Spins
section
set_option maxHeartbeats 300000
set_option maxRecDepth 131072
namespace Tint
open WireGrid FullCube
def ones : Nat := Nat.sub (Nat.shiftLeft 1 524288) 1
def flip (b : Bool) (w : Nat) := if b then w ^^^ ones else w

theorem plus (a b : Bool) (x y : Nat) :
    flip a x ^^^ flip b y = flip (a ^^ b) (x ^^^ y) := by
  cases a <;> cases b <;> simp only [flip,Bool.false_eq_true,ite_true,ite_false,
    Bool.false_xor,Bool.xor_false,Bool.xor_self]
  · rw [Nat.xor_assoc]
  · rw [Nat.xor_assoc,Nat.xor_comm ones,Nat.xor_assoc]
  · rw [Nat.xor_assoc,Nat.xor_left_comm ones,Nat.xor_self,Nat.xor_zero]
theorem cancel (a b : Bool) (x : Nat) :
    flip a (flip b x) = flip (a ^^ b) x := by
  cases a <;> cases b <;> simp [flip,Nat.xor_assoc]
theorem high (f : Nat → Nat) (h : ∀ i, f i < 2^64) (k p : Nat)
    (hp : 64*k ≤ p) : (fields f 64 k).testBit p = false := by
  induction k generalizing p f with
  | zero => simp [fields]
  | succ k ih =>
    rw [fields,Nat.testBit_or,Nat.testBit_shiftLeft,
      Nat.testBit_lt_two_pow ((h 0).trans_le (Nat.pow_le_pow_right (by decide) (by omega : 64≤p))),
      ih _ (fun i => h (i+1)) (p-64) (by omega)]
    simp

theorem rawmask (n i : Nat) (h : n ≤ 64) :
    (mask n).testBit i = (decide (i < 524288) && decide (i%64<n)) := by
  have lim : (1 <<< n)-1 < 2^64 := by
    rw [Nat.one_shiftLeft]
    exact (Nat.sub_lt (Nat.two_pow_pos _) (by decide : 0<1)).trans_le (Nat.pow_le_pow_right (by decide) h)
  rw [mask,broadcast,spread_eq]
  by_cases lt : i<524288
  · have hh := fieldsBit (fun _ => (1 <<< n)-1) 64 (fun _ => lim) (2^13) (i/64) (i%64)
      (by omega) (by omega)
    rw [Nat.div_add_mod] at hh
    rw [hh,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true lt,Bool.true_and]
  · rw [high _ (fun _ => lim) _ _ (by omega),decide_eq_false lt,Bool.false_and]

theorem turnBit (w r i : Nat) :
    (rol w r).testBit i =
    (decide (i < 524288) && w.testBit (if i%64<r%64 then (64-r%64)+i else i-r%64)) := by
  change (((w &&& mask (64-r%64)) <<< (r%64)) |||
    ((w >>> (64-r%64)) &&& mask (r%64))).testBit i = _
  rw [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_and,
    rawmask _ _ (by omega),rawmask _ _ (by omega)]
  by_cases large : i<524288
  · by_cases h : i%64<r%64
    · rw [if_pos h,decide_eq_true h,decide_eq_true large]
      by_cases q : r%64 ≤ i
      · have u : (i-r%64)%64 ≥ 64-r%64 := by omega
        rw [decide_eq_false (not_lt_of_ge u)]
        simp
      · rw [decide_eq_false q]
        simp
    · rw [if_neg h,decide_eq_false h,decide_eq_true large,
          decide_eq_true (by omega : i-r%64<524288),
          decide_eq_true (by omega : (i-r%64)%64<64-r%64),
          decide_eq_true (by omega : i≥r%64)]
      simp
  · rw [decide_eq_false large]
    by_cases t : i-r%64<524288
    · have no : ¬ ((i-r%64)%64<64-r%64) := by omega
      rw [decide_eq_false no]
      simp
    · rw [decide_eq_false t]
      simp

theorem full (i : Nat) : ones.testBit i = decide (i<524288) := by
  change ((1 <<< 524288)-1 : Nat).testBit i = _
  generalize 524288 = m
  rw [Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]

theorem propTurn (M : Nat) (top : ∀ i, M.testBit i = decide (i<524288))
    (x r i : Nat) : (rol (x ^^^ M) r).testBit i = (rol x r ^^^ M).testBit i := by
  simp only [turnBit,Nat.testBit_xor,top]
  by_cases h : i < 524288
  · have ht : (if i%64<r%64 then (64-r%64)+i else i-r%64)<524288 := by split <;> omega
    simp only [decide_eq_true h,decide_eq_true ht,Bool.true_and]
  · simp only [decide_eq_false h,Bool.false_and,Bool.xor_false]

theorem turn (b : Bool) (x r : Nat) :
    rol (flip b x) r = flip b (rol x r) := by
  cases b
  · exact rfl
  · exact Nat.eq_of_testBit_eq (propTurn ones full x r)

theorem short (x r i : Nat) (h : ones.testBit i = false) :
    (rol x r).testBit i = false := by
  have f := (full i).symm.trans h
  exact (turnBit x r i).trans (by rw [f];rfl)

end Tint
end

-- Twist2
section
set_option maxRecDepth 131072
namespace Tint
open Dense WireGrid
def tint (v : Vec) : Vec :=
  (flip true (v.1), flip true (v.2.1), flip true (v.2.2.1), flip false (v.2.2.2.1), flip false (v.2.2.2.2.1), flip true (v.2.2.2.2.2.1), flip false (v.2.2.2.2.2.2.1), flip false (v.2.2.2.2.2.2.2.1), flip true (v.2.2.2.2.2.2.2.2.1), flip false (v.2.2.2.2.2.2.2.2.2.1), flip true (v.2.2.2.2.2.2.2.2.2.2.1), flip false (v.2.2.2.2.2.2.2.2.2.2.2.1), flip false (v.2.2.2.2.2.2.2.2.2.2.2.2.1), flip false (v.2.2.2.2.2.2.2.2.2.2.2.2.2.1), flip false (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), flip false (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), flip false (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), flip false (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), flip true (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), flip true (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), flip false (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), flip true (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), flip true (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), flip false (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), flip false (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2))
def pre (v : Vec) : Vec :=
  (flip false (v.1), flip true (v.2.1), flip false (v.2.2.1), flip false (v.2.2.2.1), flip true (v.2.2.2.2.1), flip true (v.2.2.2.2.2.1), flip true (v.2.2.2.2.2.2.1), flip false (v.2.2.2.2.2.2.2.1), flip true (v.2.2.2.2.2.2.2.2.1), flip true (v.2.2.2.2.2.2.2.2.2.1), flip false (v.2.2.2.2.2.2.2.2.2.2.1), flip false (v.2.2.2.2.2.2.2.2.2.2.2.1), flip true (v.2.2.2.2.2.2.2.2.2.2.2.2.1), flip false (v.2.2.2.2.2.2.2.2.2.2.2.2.2.1), flip true (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), flip true (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), flip false (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), flip true (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), flip false (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), flip true (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), flip true (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), flip false (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), flip true (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), flip true (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), flip false (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2))
theorem untint (v : Vec) : tint (tint v) = v := by
  simp only [tint,cancel,Bool.xor_self]
  rfl

def front (g : Vec) : Vec :=
  let g0 := (g.1)
  let g1 := (g.2.1)
  let g2 := (g.2.2.1)
  let g3 := (g.2.2.2.1)
  let g4 := (g.2.2.2.2.1)
  let g5 := (g.2.2.2.2.2.1)
  let g6 := (g.2.2.2.2.2.2.1)
  let g7 := (g.2.2.2.2.2.2.2.1)
  let g8 := (g.2.2.2.2.2.2.2.2.1)
  let g9 := (g.2.2.2.2.2.2.2.2.2.1)
  let g10 := (g.2.2.2.2.2.2.2.2.2.2.1)
  let g11 := (g.2.2.2.2.2.2.2.2.2.2.2.1)
  let g12 := (g.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g13 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g14 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g15 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g16 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g17 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g18 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g19 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g20 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g21 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g22 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g23 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g24 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  let c0 := g0 ^^^ g5 ^^^ g10 ^^^ g15 ^^^ g20
  let c1 := g1 ^^^ g6 ^^^ g11 ^^^ g16 ^^^ g21
  let c2 := g2 ^^^ g7 ^^^ g12 ^^^ g17 ^^^ g22
  let c3 := g3 ^^^ g8 ^^^ g13 ^^^ g18 ^^^ g23
  let c4 := g4 ^^^ g9 ^^^ g14 ^^^ g19 ^^^ g24
  let d0 := c4 ^^^ rol c1 1
  let d1 := c0 ^^^ rol c2 1
  let d2 := c1 ^^^ rol c3 1
  let d3 := c2 ^^^ rol c4 1
  let d4 := c3 ^^^ rol c0 1
  let s0 := rol (g0 ^^^ d0) 0
  let s1 := rol (g6 ^^^ d1) 44
  let s2 := rol (g12 ^^^ d2) 43
  let s3 := rol (g18 ^^^ d3) 21
  let s4 := rol (g24 ^^^ d4) 14
  let s5 := rol (g3 ^^^ d3) 28
  let s6 := rol (g9 ^^^ d4) 20
  let s7 := rol (g10 ^^^ d0) 3
  let s8 := rol (g16 ^^^ d1) 45
  let s9 := rol (g22 ^^^ d2) 61
  let s10 := rol (g1 ^^^ d1) 1
  let s11 := rol (g7 ^^^ d2) 6
  let s12 := rol (g13 ^^^ d3) 25
  let s13 := rol (g19 ^^^ d4) 8
  let s14 := rol (g20 ^^^ d0) 18
  let s15 := rol (g4 ^^^ d4) 27
  let s16 := rol (g5 ^^^ d0) 36
  let s17 := rol (g11 ^^^ d1) 10
  let s18 := rol (g17 ^^^ d2) 15
  let s19 := rol (g23 ^^^ d3) 56
  let s20 := rol (g2 ^^^ d2) 62
  let s21 := rol (g8 ^^^ d3) 55
  let s22 := rol (g14 ^^^ d4) 39
  let s23 := rol (g15 ^^^ d0) 41
  let s24 := rol (g21 ^^^ d1) 2
  (s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24)

theorem pre_eq (v : Vec) : front (tint v) = pre (front v) := by
  simp only [front,tint,pre,plus,turn,Bool.xor_true,Bool.xor_false,Bool.false_xor,Bool.true_xor,
    Bool.not_false,Bool.not_true,Bool.not_not]

def pair (b : Bool) (u w : Nat) := if b then u ||| w else u &&& w
theorem chi_bits (a b c d x y z : Bool) :
    let o := a ^^ d
    let l := (!b) ^^ o
    let r := c ^^ o
    ((a ^^ x) ^^ if o then ((l ^^ (b ^^ y)) || (r ^^ (c ^^ z)))
                 else ((l ^^ (b ^^ y)) && (r ^^ (c ^^ z)))) =
         (d ^^ (x ^^ (z ^^ (y && z)))) := by
  revert a b c d x y z
  decide +kernel

def bitF (m : Nat) (a : Bool) (v : Nat) := if a then v ^^^ m else v
theorem bitRead (m : Nat) (a : Bool) (v i : Nat) :
    (bitF m a v).testBit i = ((m.testBit i && a) ^^ v.testBit i) := by
  cases a <;> simp [bitF,Nat.testBit_xor,Bool.xor_comm]
theorem pairRead (b : Bool) (u w i : Nat) :
    (pair b u w).testBit i = if b then (u.testBit i || w.testBit i)
      else (u.testBit i && w.testBit i) := by
  cases b <;> simp [pair,Nat.testBit_and,Nat.testBit_or]
theorem mixBits (M : Nat) (a b c d : Bool) (x y z : Nat)
    (hy : ∀ i, M.testBit i=false → y.testBit i=false)
    (hz : ∀ i, M.testBit i=false → z.testBit i=false) :
    let o := a ^^ d
    let l := (!b) ^^ o
    let r := c ^^ o
    bitF M a x ^^^ pair o (bitF M l (bitF M b y)) (bitF M r (bitF M c z)) =
       bitF M d (x ^^^ (z ^^^ (y &&& z))) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [bitRead,pairRead,Nat.testBit_xor,Nat.testBit_and]
  cases h : M.testBit i with
  | true =>
    simp only [Bool.true_and]
    exact chi_bits a b c d _ _ _
  | false =>
    simp only [Bool.false_and,Bool.false_xor,hy i h,hz i h,Bool.or_false,
      Bool.and_false,ite_self]
theorem mix (a b c d : Bool) (x y z s t : Nat) :
    let o := a ^^ d
    let l := (!b) ^^ o
    let r := c ^^ o
    flip a x ^^^ pair o (flip l (flip b (rol y s))) (flip r (flip c (rol z t))) =
       flip d (x ^^^ (rol z t ^^^ (rol y s &&& rol z t))) :=
  mixBits ones a b c d x _ _ (short y s) (short z t)
def back (u : Vec) (rc : Nat) : Vec :=
  (((u.1) ^^^ pair false (flip false (u.2.1)) (flip false (u.2.2.1))) ^^^ flip true rc, ((u.2.1) ^^^ pair false (flip true (u.2.2.1)) (flip false (u.2.2.2.1))), ((u.2.2.1) ^^^ pair true (flip false (u.2.2.2.1)) (flip false (u.2.2.2.2.1))), ((u.2.2.2.1) ^^^ pair false (flip false (u.2.2.2.2.1)) (flip false (u.1))), ((u.2.2.2.2.1) ^^^ pair true (flip false (u.1)) (flip false (u.2.1))), ((u.2.2.2.2.2.1) ^^^ pair false (flip false (u.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.1) ^^^ pair true (flip false (u.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.1) ^^^ pair false (flip false (u.2.2.2.2.2.2.2.2.1)) (flip true (u.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.1) ^^^ pair false (flip false (u.2.2.2.2.2.2.2.2.2.1)) (flip true (u.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.1) ^^^ pair true (flip true (u.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair true (flip false (u.2.2.2.2.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair false (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair true (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair false (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair true (flip false (u.2.2.2.2.2.2.2.2.2.2.1)) (flip true (u.2.2.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair true (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair false (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair true (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair true (flip true (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair false (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair true (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair true (flip true (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair false (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair true (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)) (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) ^^^ pair false (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))))
def nativeChi (u : Vec) (rc : Nat) : Vec :=
  (((u.1) ^^^ ((u.2.2.1) ^^^ ((u.2.1) &&& (u.2.2.1)))) ^^^ rc, ((u.2.1) ^^^ ((u.2.2.2.1) ^^^ ((u.2.2.1) &&& (u.2.2.2.1)))), ((u.2.2.1) ^^^ ((u.2.2.2.2.1) ^^^ ((u.2.2.2.1) &&& (u.2.2.2.2.1)))), ((u.2.2.2.1) ^^^ ((u.1) ^^^ ((u.2.2.2.2.1) &&& (u.1)))), ((u.2.2.2.2.1) ^^^ ((u.2.1) ^^^ ((u.1) &&& (u.2.1)))), ((u.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) &&& (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))))
theorem chi_eq (v : Vec) (rc : Nat) :
    back (pre (front v)) rc = tint (nativeChi (front v) rc) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (?_))))))))))))))))))))))))
  · exact (congrArg (fun z => z ^^^ flip true rc) (mix false true false false _ _ _ _ _)).trans (plus false true _ rc)
  · exact mix true false false true _ _ _ _ _
  · exact mix false false true true _ _ _ _ _
  · exact mix false true false false _ _ _ _ _
  · exact mix true false true false _ _ _ _ _
  · exact mix true true false true _ _ _ _ _
  · exact mix true false true false _ _ _ _ _
  · exact mix false true true false _ _ _ _ _
  · exact mix true true true true _ _ _ _ _
  · exact mix true true true false _ _ _ _ _
  · exact mix false false true true _ _ _ _ _
  · exact mix false true false false _ _ _ _ _
  · exact mix true false true false _ _ _ _ _
  · exact mix false true false false _ _ _ _ _
  · exact mix true false false false _ _ _ _ _
  · exact mix true false true false _ _ _ _ _
  · exact mix false true false false _ _ _ _ _
  · exact mix true false true false _ _ _ _ _
  · exact mix false true true true _ _ _ _ _
  · exact mix true true false true _ _ _ _ _
  · exact mix true false true false _ _ _ _ _
  · exact mix false true true true _ _ _ _ _
  · exact mix true true false true _ _ _ _ _
  · exact mix true false true false _ _ _ _ _
  · exact mix false true false false _ _ _ _ _

theorem sameNative (v : Vec) (rc : Nat) :
    nativeChi (front v) rc = Dense.step v rc := rfl
def jump (v : Vec) (rc : Nat) := back (front v) rc
theorem jump_eq (v : Vec) (rc : Nat) :
    jump (tint v) rc = tint (Dense.step v rc) := by
  rw [jump,pre_eq,chi_eq,sameNative]

def run (t : Nat) :=
  tint ((Bound24.RC.map rcWord).foldl jump (tint (Dense.start t)))
theorem same (t : Nat) : run t = Dense.loop t := by
  have e (v : Vec) (zs : List Nat) :
      zs.foldl jump (tint v) = tint (zs.foldl Dense.step v) := by
    induction zs generalizing v with
    | nil => rfl
    | cons q zs ih => rw [List.foldl_cons,jump_eq,ih,List.foldl_cons]
  rw [run,e,untint]
  rfl
end Tint
end

-- Emit3
section
set_option maxRecDepth 131072
namespace Tint
open Dense WireGrid ParallelStream
def emitStep (g : Vec) (rc : Nat) : Vec :=
  let g0 := (g.1)
  let g1 := (g.2.1)
  let g2 := (g.2.2.1)
  let g3 := (g.2.2.2.1)
  let g4 := (g.2.2.2.2.1)
  let g5 := (g.2.2.2.2.2.1)
  let g6 := (g.2.2.2.2.2.2.1)
  let g7 := (g.2.2.2.2.2.2.2.1)
  let g8 := (g.2.2.2.2.2.2.2.2.1)
  let g9 := (g.2.2.2.2.2.2.2.2.2.1)
  let g10 := (g.2.2.2.2.2.2.2.2.2.2.1)
  let g11 := (g.2.2.2.2.2.2.2.2.2.2.2.1)
  let g12 := (g.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g13 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g14 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g15 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g16 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g17 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g18 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g19 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g20 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g21 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g22 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g23 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g24 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  let c0 := g0 ^^^ g5 ^^^ g10 ^^^ g15 ^^^ g20
  let c1 := g1 ^^^ g6 ^^^ g11 ^^^ g16 ^^^ g21
  let c2 := g2 ^^^ g7 ^^^ g12 ^^^ g17 ^^^ g22
  let c3 := g3 ^^^ g8 ^^^ g13 ^^^ g18 ^^^ g23
  let c4 := g4 ^^^ g9 ^^^ g14 ^^^ g19 ^^^ g24
  let d0 := c4 ^^^ rol c1 1
  let d1 := c0 ^^^ rol c2 1
  let d2 := c1 ^^^ rol c3 1
  let d3 := c2 ^^^ rol c4 1
  let d4 := c3 ^^^ rol c0 1
  let s0 := rol (g0 ^^^ d0) 0
  let s1 := rol (g6 ^^^ d1) 44
  let s2 := rol (g12 ^^^ d2) 43
  let s3 := rol (g18 ^^^ d3) 21
  let s4 := rol (g24 ^^^ d4) 14
  let s5 := rol (g3 ^^^ d3) 28
  let s6 := rol (g9 ^^^ d4) 20
  let s7 := rol (g10 ^^^ d0) 3
  let s8 := rol (g16 ^^^ d1) 45
  let s9 := rol (g22 ^^^ d2) 61
  let s10 := rol (g1 ^^^ d1) 1
  let s11 := rol (g7 ^^^ d2) 6
  let s12 := rol (g13 ^^^ d3) 25
  let s13 := rol (g19 ^^^ d4) 8
  let s14 := rol (g20 ^^^ d0) 18
  let s15 := rol (g4 ^^^ d4) 27
  let s16 := rol (g5 ^^^ d0) 36
  let s17 := rol (g11 ^^^ d1) 10
  let s18 := rol (g17 ^^^ d2) 15
  let s19 := rol (g23 ^^^ d3) 56
  let s20 := rol (g2 ^^^ d2) 62
  let s21 := rol (g8 ^^^ d3) 55
  let s22 := rol (g14 ^^^ d4) 39
  let s23 := rol (g15 ^^^ d0) 41
  let s24 := rol (g21 ^^^ d1) 2
  let i2 := flip true s2
  let i5 := flip true s5
  let i9 := flip true s9
  let i11 := flip true s11
  let i19 := flip true s19
  let i22 := flip true s22
  let v0 := s0 ^^^ (pair false (flip false s1) (flip false s2)) ^^^ rc
  let v1 := s1 ^^^ (pair false i2 (flip false s3))
  let v2 := s2 ^^^ (pair true (flip false s3) (flip false s4))
  let v3 := s3 ^^^ (pair false (flip false s4) (flip false s0))
  let v4 := s4 ^^^ (pair true (flip false s0) (flip false s1))
  let v5 := s5 ^^^ (pair false (flip false s6) (flip false s7))
  let v6 := s6 ^^^ (pair true (flip false s7) (flip false s8))
  let v7 := s7 ^^^ (pair false (flip false s8) i9)
  let v8 := s8 ^^^ (pair false (flip false s9) i5)
  let v9 := s9 ^^^ (pair true i5 (flip false s6))
  let v10 := s10 ^^^ (pair true (flip false s11) (flip false s12))
  let v11 := s11 ^^^ (pair false (flip false s12) (flip false s13))
  let v12 := s12 ^^^ (pair true (flip false s13) (flip false s14))
  let v13 := s13 ^^^ (pair false (flip false s14) (flip false s10))
  let v14 := s14 ^^^ (pair true (flip false s10) i11)
  let v15 := s15 ^^^ (pair true (flip false s16) (flip false s17))
  let v16 := s16 ^^^ (pair false (flip false s17) (flip false s18))
  let v17 := s17 ^^^ (pair true (flip false s18) (flip false s19))
  let v18 := s18 ^^^ (pair true i19 (flip false s15))
  let v19 := s19 ^^^ (pair false (flip false s15) (flip false s16))
  let v20 := s20 ^^^ (pair true (flip false s21) (flip false s22))
  let v21 := s21 ^^^ (pair true i22 (flip false s23))
  let v22 := s22 ^^^ (pair false (flip false s23) (flip false s24))
  let v23 := s23 ^^^ (pair true (flip false s24) (flip false s20))
  let v24 := s24 ^^^ (pair false (flip false s20) (flip false s21))
  (v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24)

local infixl:33 " +++ " => Nat.xor
def active (g : Vec) (rc : Nat) : Vec :=
  let g0 := (g.1)
  let g1 := (g.2.1)
  let g2 := (g.2.2.1)
  let g3 := (g.2.2.2.1)
  let g4 := (g.2.2.2.2.1)
  let g5 := (g.2.2.2.2.2.1)
  let g6 := (g.2.2.2.2.2.2.1)
  let g7 := (g.2.2.2.2.2.2.2.1)
  let g8 := (g.2.2.2.2.2.2.2.2.1)
  let g9 := (g.2.2.2.2.2.2.2.2.2.1)
  let g10 := (g.2.2.2.2.2.2.2.2.2.2.1)
  let g11 := (g.2.2.2.2.2.2.2.2.2.2.2.1)
  let g12 := (g.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g13 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g14 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g15 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g16 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g17 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g18 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g19 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g20 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g21 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g22 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g23 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g24 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  let c0 := g0 +++ g5 +++ g10 +++ g15 +++ g20
  let c1 := g1 +++ g6 +++ g11 +++ g16 +++ g21
  let c2 := g2 +++ g7 +++ g12 +++ g17 +++ g22
  let c3 := g3 +++ g8 +++ g13 +++ g18 +++ g23
  let c4 := g4 +++ g9 +++ g14 +++ g19 +++ g24
  let d0 := c4 +++ rol c1 1
  let d1 := c0 +++ rol c2 1
  let d2 := c1 +++ rol c3 1
  let d3 := c2 +++ rol c4 1
  let d4 := c3 +++ rol c0 1
  let s0 := rol (g0 +++ d0) 0
  let s1 := rol (g6 +++ d1) 44
  let s2 := rol (g12 +++ d2) 43
  let s3 := rol (g18 +++ d3) 21
  let s4 := rol (g24 +++ d4) 14
  let s5 := rol (g3 +++ d3) 28
  let s6 := rol (g9 +++ d4) 20
  let s7 := rol (g10 +++ d0) 3
  let s8 := rol (g16 +++ d1) 45
  let s9 := rol (g22 +++ d2) 61
  let s10 := rol (g1 +++ d1) 1
  let s11 := rol (g7 +++ d2) 6
  let s12 := rol (g13 +++ d3) 25
  let s13 := rol (g19 +++ d4) 8
  let s14 := rol (g20 +++ d0) 18
  let s15 := rol (g4 +++ d4) 27
  let s16 := rol (g5 +++ d0) 36
  let s17 := rol (g11 +++ d1) 10
  let s18 := rol (g17 +++ d2) 15
  let s19 := rol (g23 +++ d3) 56
  let s20 := rol (g2 +++ d2) 62
  let s21 := rol (g8 +++ d3) 55
  let s22 := rol (g14 +++ d4) 39
  let s23 := rol (g15 +++ d0) 41
  let s24 := rol (g21 +++ d1) 2
  let i2 := Nat.xor s2 ones
  let i5 := Nat.xor s5 ones
  let i9 := Nat.xor s9 ones
  let i11 := Nat.xor s11 ones
  let i19 := Nat.xor s19 ones
  let i22 := Nat.xor s22 ones
  let v0 := s0 +++ (Nat.land s1 s2) +++ rc
  let v1 := s1 +++ (Nat.land i2 s3)
  let v2 := s2 +++ (Nat.lor s3 s4)
  let v3 := s3 +++ (Nat.land s4 s0)
  let v4 := s4 +++ (Nat.lor s0 s1)
  let v5 := s5 +++ (Nat.land s6 s7)
  let v6 := s6 +++ (Nat.lor s7 s8)
  let v7 := s7 +++ (Nat.land s8 i9)
  let v8 := s8 +++ (Nat.land s9 i5)
  let v9 := s9 +++ (Nat.lor i5 s6)
  let v10 := s10 +++ (Nat.lor s11 s12)
  let v11 := s11 +++ (Nat.land s12 s13)
  let v12 := s12 +++ (Nat.lor s13 s14)
  let v13 := s13 +++ (Nat.land s14 s10)
  let v14 := s14 +++ (Nat.lor s10 i11)
  let v15 := s15 +++ (Nat.lor s16 s17)
  let v16 := s16 +++ (Nat.land s17 s18)
  let v17 := s17 +++ (Nat.lor s18 s19)
  let v18 := s18 +++ (Nat.lor i19 s15)
  let v19 := s19 +++ (Nat.land s15 s16)
  let v20 := s20 +++ (Nat.lor s21 s22)
  let v21 := s21 +++ (Nat.lor i22 s23)
  let v22 := s22 +++ (Nat.land s23 s24)
  let v23 := s23 +++ (Nat.lor s24 s20)
  let v24 := s24 +++ (Nat.land s20 s21)
  (v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24)

theorem activeEq (v : Vec) (rc : Nat) : active v rc = emitStep v rc := by
  simp only [active,emitStep,flip,pair,Bool.false_eq_true,ite_true,ite_false]
  <;> rfl

theorem emitStepEq (v : Vec) (rc : Nat) :
    active v (flip true rc) = jump v rc := by
  rw [activeEq]
  simp only [jump,back,front,emitStep]
  <;> rfl

def speed (t : Nat) :=
    tint ((Bound24.RC.map (fun rc => flip true (rcWord rc))).foldl active (tint (Dense.start t)))
theorem speedEq (t : Nat) : speed t = Dense.loop t := by
  have tr (v : Vec) (l : List Bound24.Lane) :
      (l.map (fun c => flip true (rcWord c))).foldl active v =
      (l.map rcWord).foldl jump v := by
    induction l generalizing v with
    | nil => rfl
    | cons c cs ih => simp only [List.map_cons,List.foldl_cons,emitStepEq,ih]
  rw [speed,tr]
  exact same t

def squeezed (t : Nat) := Brisk.squash (speed t)
theorem squeezed_eq (t : Nat) : squeezed t = compress t := by
  rw [squeezed,speedEq]
  exact Brisk.same t
end Tint
end

-- Tile
section
set_option maxRecDepth 131072
namespace Tile
open WireGrid Dense ParallelStream Tint
local infixl:33 " +++ " => Nat.xor
def unit64 : Nat := Nat.div ones 18446744073709551615
def filled (v : Nat) := Nat.mul v unit64
def tiled (v : Nat) := filled (Nat.sub (Nat.shiftLeft 1 v) 1)
def quickRC (c : Bound24.Lane) := filled (Nat.xor c.toNat 0xffffffffffffffff)
end Tile
end

-- TileProof
section
set_option maxRecDepth 131072
namespace Tile
open WireGrid Dense FullCube ParallelStream Tint
theorem fill_ok (x : Nat) (hx : x < 2^64) : filled x = broadcast x := by
  have f (i : Nat) : fields (fun _ => 1) 64 i * x = fields (fun _ => x) 64 i := by
    induction i with
    | zero => simp [fields]
    | succ k ih =>
      rw [fields, fields,Nat.or_comm 1,Nat.or_comm x,
        ←Nat.shiftLeft_add_eq_or_of_lt (by decide : 1 < 2^64),
        ←Nat.shiftLeft_add_eq_or_of_lt hx,Nat.add_mul,Nat.one_mul,
        Nat.shiftLeft_eq,Nat.shiftLeft_eq,mul_right_comm _ (2^64) x,ih]
  have u : unit64 = broadcast 1 := by decide +kernel
  change x * unit64 = broadcast x
  rw [Nat.mul_comm,u]
  unfold broadcast
  rw [spread_eq,spread_eq]
  exact f _
theorem tiled_ok (v : Nat) (h : v ≤ 64) : tiled v = mask v := by
  apply fill_ok
  change (1 <<< v)-1 < 2^64
  rw [Nat.one_shiftLeft]
  exact (Nat.sub_lt (Nat.two_pow_pos _) (by decide : 0<1)).trans_le (Nat.pow_le_pow_right (by decide) h)
theorem checkRC : Bound24.RC.map quickRC = Bound24.RC.map (fun rc => flip true (rcWord rc)) := by
  decide +kernel
end Tile
namespace Turbo
local infixl:33 " +++ " => Nat.xor
open WireGrid Dense ParallelStream Tint Tile
def clean (a : Nat) : Prop := ∀ i, ones.testBit i = false → a.testBit i = false
theorem high_zero {x : Nat} (h : clean x) {i : Nat} (b : 524288 ≤ i) : x.testBit i = false :=
  h i ((full i).trans (decide_eq_false (Nat.not_lt.mpr b)))
theorem separate (a b : Nat) (nd : a &&& b = 0) : a ||| b = a+b := by
  induction b using Nat.div2Induction generalizing a with
  | ind b hb =>
    obtain rfl|h := Nat.eq_zero_or_pos b
    · simp
    have z := congrArg (fun n : Nat => n / 2) nd
    change (a &&& b)/2=0 at z
    rw [Nat.and_div_two] at z
    have e := hb h (a := a/2) z
    have d : ¬ (a%2 = 1 ∧ b%2 = 1) := by rw [← Nat.and_mod_two_eq_one,nd];decide
    have m : (a ||| b)%2 = a%2 + b%2 := by
      rw [Nat.or_mod_two]
      obtain ha|ha := Nat.mod_two_eq_zero_or_one a <;>
        obtain hb|hb := Nat.mod_two_eq_zero_or_one b <;> simp_all
    have u := Nat.mod_add_div (a ||| b) 2
    rw [m,Nat.or_div_two,e] at u
    omega
-- Moving the low c bits up one cell leaves c empty bits below every high part.
-- The final shift closes the gaps without a carry between neighboring cells.
def turn (x m c : Nat) :=
  Nat.shiftRight (Nat.add (Nat.mul 18446744073709551615 (Nat.land x m)) x) c
def fast (x r : Nat) :=
  let c := Nat.sub 64 (Nat.mod r 64)
  turn x (tiled c) c
theorem rotate (x r : Nat) (h : clean x) : fast x r = rol x r := by
  let b := r%64
  let c := 64-b
  have small : b < 64 := Nat.mod_lt r (by decide)
  let lo := x &&& mask c
  let hi := (x >>> c) &&& mask b
  have lit (i : Nat) : lo.testBit i = (x.testBit i && decide (i % 64 < c)) := by
    rw [show lo = x &&& mask c from rfl,Nat.testBit_and,rawmask c i (by omega)]
    by_cases t : i<524288
    · simp [t]
    · simp [high_zero h (Nat.le_of_not_lt t)]
  have hit (i : Nat) : hi.testBit i = (x.testBit (i+c) && decide (i%64 < b)) := by
    dsimp only [hi]
    rw [Nat.testBit_and,Nat.testBit_shiftRight,rawmask b i (by omega)]
    by_cases t : i<524288
    · simp [t,Nat.add_comm i c]
    · rw [high_zero h (by omega),high_zero h (by omega)];rfl
  have upper (i : Nat) : (hi <<< c).testBit i = (x.testBit i && decide (c ≤ i%64)) := by
    rw [Nat.testBit_shiftLeft,hit]
    by_cases t : c ≤ i
    · rw [Nat.sub_add_cancel t,decide_eq_true t, Bool.true_and]
      simp only [show (i-c)%64 < b ↔ c ≤ i%64 by omega]
    · simp [t,show ¬ c ≤ i%64 by omega]
  have eq : x = lo + (hi <<< c) := by
    rw [← separate]
    · apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_or,lit,upper]
      by_cases q : i%64 < c <;> simp [q, Nat.not_le,← Nat.not_lt]
    · apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and,lit,upper,Nat.zero_testBit]
      by_cases q : i%64 < c <;> simp [q,Nat.not_le,← Nat.not_lt]
  have dis : (lo <<< b) &&& hi = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_shiftLeft,lit,hit,Nat.zero_testBit]
    by_cases q : i % 64 < b
    · by_cases w : b ≤ i
      · simp only [decide_eq_false (show ¬ (i-b)%64 < c by omega),Bool.and_false,Bool.false_and]
      · rw [decide_eq_false w];rfl
    · simp [q]
  have ev : ((lo <<< b)+hi) <<< c = x + lo*18446744073709551615 := by
    rw [Nat.shiftLeft_eq,Nat.add_mul,Nat.shiftLeft_eq,Nat.mul_assoc,← Nat.pow_add,
      show b+c=64 by omega]
    rw [Nat.shiftLeft_eq] at eq
    omega
  have un (v : Nat) : (v <<< c) >>> c = v := by
    rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  change Nat.shiftRight (18446744073709551615*(x &&& tiled c) + x) c = (lo <<< b) ||| hi
  rw [tiled_ok c (by omega),separate _ _ dis,Nat.mul_comm 18446744073709551615,Nat.add_comm _ x]
  exact (congrArg (fun n : Nat => n >>> c) ev.symm).trans (un _)
theorem clean_x {x y : Nat} (hx : clean x) (hy : clean y) : clean (Nat.xor x y) := by
  intro i h; exact (Nat.testBit_xor x y i).trans (by rw [hx i h,hy i h]; rfl)
theorem clean_o {x y : Nat} (hx : clean x) (hy : clean y) : clean (Nat.lor x y) := by
  intro i h; exact (Nat.testBit_or x y i).trans (by rw [hx i h,hy i h]; rfl)
theorem clean_a {x y : Nat} (hx : clean x) (hy : clean y) : clean (Nat.land x y) := by
  intro i h; exact (Nat.testBit_and x y i).trans (by rw [hx i h,hy i h]; rfl)
theorem clean_1 : clean ones := fun _ h => h
theorem clean_z : clean 0 := fun _ _ => Nat.zero_testBit _
theorem clean_lt {x : Nat} (hx : x < 2^524288) : clean x := by
  intro i h
  rw [full,decide_eq_false_iff_not] at h
  exact Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_lt h)))

theorem clean_r {x r : Nat} : clean (rol x r) := short x r
theorem clean_broad {x : Nat} (h : x < 2^64) : clean (broadcast x) := by
  intro i u
  rw [full,decide_eq_false_iff_not] at u
  rw [broadcast,spread_eq]
  exact high _ (fun _ => h) _ _ (Nat.le_of_not_lt u)
theorem clean_seed (t : Nat) : clean (first t) := by
  have l : (t%8192) <<< 13 < 2^64 := by
    rw [Nat.shiftLeft_eq]
    have := Nat.mod_lt t (by decide : 0<8192)
    omega
  exact clean_o (clean_lt (by decide +kernel : WireGrid.low < 2^524288)) (clean_broad l)
def spin (x r : Nat) := if r=0 then x else fast x r
theorem spin_eq {x : Nat} (r : Nat) (h : clean x) : spin x r = rol x r := by
  by_cases z : r = 0
  · subst r
    simp only [spin,ite_true]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [turnBit]
    by_cases b : i < 524288
    · simp [b]
    · simp [b,high_zero h (Nat.le_of_not_lt b)]
  · simp only [spin,z,ite_false,rotate x r h]
def tight (g : Vec) := clean g.1 ∧
  clean g.2.1 ∧
  clean g.2.2.1 ∧
  clean g.2.2.2.1 ∧
  clean g.2.2.2.2.1 ∧
  clean g.2.2.2.2.2.1 ∧
  clean g.2.2.2.2.2.2.1 ∧
  clean g.2.2.2.2.2.2.2.1 ∧
  clean g.2.2.2.2.2.2.2.2.1 ∧
  clean g.2.2.2.2.2.2.2.2.2.1 ∧
  clean g.2.2.2.2.2.2.2.2.2.2.1 ∧
  clean g.2.2.2.2.2.2.2.2.2.2.2.1 ∧
  clean g.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
  clean g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
  clean g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
  clean g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
  clean g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
  clean g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
  clean g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
  clean g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
  clean g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
  clean g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
  clean g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
  clean g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
  clean g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem tight0 (t : Nat) : tight (tint (Dense.start t)) := by
  have hs := clean_seed t
  have hp : clean (broadcast 2) := clean_broad (by decide)
  simp only [tight,tint,Dense.start,Tint.flip,ite_true,ite_false,Bool.false_eq_true]
  repeat' first | apply And.intro | exact hs | exact hp | exact clean_1 | exact clean_z | apply clean_x

theorem turn_eq {x : Nat} (v c : Nat) (hc : 0<c ∧ c≤64)
    (hv : v = (1 <<< c) - 1) (hx : clean x) : turn x (filled v) c = rol x (64-c) := by
  subst v
  have e := rotate x (64-c) hx
  unfold fast at e
  change turn x (tiled (64 - ((64-c)%64))) (64 - ((64-c)%64)) = _ at e
  rw [Nat.mod_eq_of_lt (by omega : 64-c<64),show 64-(64-c)=c by omega] at e
  exact e
def sweep (g : Vec) (rc : Nat) : Vec :=
  let g0 := (g.1)
  let g1 := (g.2.1)
  let g2 := (g.2.2.1)
  let g3 := (g.2.2.2.1)
  let g4 := (g.2.2.2.2.1)
  let g5 := (g.2.2.2.2.2.1)
  let g6 := (g.2.2.2.2.2.2.1)
  let g7 := (g.2.2.2.2.2.2.2.1)
  let g8 := (g.2.2.2.2.2.2.2.2.1)
  let g9 := (g.2.2.2.2.2.2.2.2.2.1)
  let g10 := (g.2.2.2.2.2.2.2.2.2.2.1)
  let g11 := (g.2.2.2.2.2.2.2.2.2.2.2.1)
  let g12 := (g.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g13 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g14 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g15 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g16 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g17 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g18 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g19 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g20 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g21 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g22 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g23 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let g24 := (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  let c0 := g0 +++ g5 +++ g10 +++ g15 +++ g20
  let c1 := g1 +++ g6 +++ g11 +++ g16 +++ g21
  let c2 := g2 +++ g7 +++ g12 +++ g17 +++ g22
  let c3 := g3 +++ g8 +++ g13 +++ g18 +++ g23
  let c4 := g4 +++ g9 +++ g14 +++ g19 +++ g24
  let d0 := c4 +++ turn c1 (filled 9223372036854775807) 63
  let d1 := c0 +++ turn c2 (filled 9223372036854775807) 63
  let d2 := c1 +++ turn c3 (filled 9223372036854775807) 63
  let d3 := c2 +++ turn c4 (filled 9223372036854775807) 63
  let d4 := c3 +++ turn c0 (filled 9223372036854775807) 63
  let s0 := spin (g0 +++ d0) 0
  let s1 := turn (g6 +++ d1) (filled 1048575) 20
  let s2 := turn (g12 +++ d2) (filled 2097151) 21
  let s3 := turn (g18 +++ d3) (filled 8796093022207) 43
  let s4 := turn (g24 +++ d4) (filled 1125899906842623) 50
  let s5 := turn (g3 +++ d3) (filled 68719476735) 36
  let s6 := turn (g9 +++ d4) (filled 17592186044415) 44
  let s7 := turn (g10 +++ d0) (filled 2305843009213693951) 61
  let s8 := turn (g16 +++ d1) (filled 524287) 19
  let s9 := turn (g22 +++ d2) (filled 7) 3
  let s10 := turn (g1 +++ d1) (filled 9223372036854775807) 63
  let s11 := turn (g7 +++ d2) (filled 288230376151711743) 58
  let s12 := turn (g13 +++ d3) (filled 549755813887) 39
  let s13 := turn (g19 +++ d4) (filled 72057594037927935) 56
  let s14 := turn (g20 +++ d0) (filled 70368744177663) 46
  let s15 := turn (g4 +++ d4) (filled 137438953471) 37
  let s16 := turn (g5 +++ d0) (filled 268435455) 28
  let s17 := turn (g11 +++ d1) (filled 18014398509481983) 54
  let s18 := turn (g17 +++ d2) (filled 562949953421311) 49
  let s19 := turn (g23 +++ d3) (filled 255) 8
  let s20 := turn (g2 +++ d2) (filled 3) 2
  let s21 := turn (g8 +++ d3) (filled 511) 9
  let s22 := turn (g14 +++ d4) (filled 33554431) 25
  let s23 := turn (g15 +++ d0) (filled 8388607) 23
  let s24 := turn (g21 +++ d1) (filled 4611686018427387903) 62
  let i2 := Nat.xor s2 ones
  let i5 := Nat.xor s5 ones
  let i9 := Nat.xor s9 ones
  let i11 := Nat.xor s11 ones
  let i19 := Nat.xor s19 ones
  let i22 := Nat.xor s22 ones
  let v0 := s0 +++ (Nat.land s1 s2) +++ rc
  let v1 := s1 +++ (Nat.land i2 s3)
  let v2 := s2 +++ (Nat.lor s3 s4)
  let v3 := s3 +++ (Nat.land s4 s0)
  let v4 := s4 +++ (Nat.lor s0 s1)
  let v5 := s5 +++ (Nat.land s6 s7)
  let v6 := s6 +++ (Nat.lor s7 s8)
  let v7 := s7 +++ (Nat.land s8 i9)
  let v8 := s8 +++ (Nat.land s9 i5)
  let v9 := s9 +++ (Nat.lor i5 s6)
  let v10 := s10 +++ (Nat.lor s11 s12)
  let v11 := s11 +++ (Nat.land s12 s13)
  let v12 := s12 +++ (Nat.lor s13 s14)
  let v13 := s13 +++ (Nat.land s14 s10)
  let v14 := s14 +++ (Nat.lor s10 i11)
  let v15 := s15 +++ (Nat.lor s16 s17)
  let v16 := s16 +++ (Nat.land s17 s18)
  let v17 := s17 +++ (Nat.lor s18 s19)
  let v18 := s18 +++ (Nat.lor i19 s15)
  let v19 := s19 +++ (Nat.land s15 s16)
  let v20 := s20 +++ (Nat.lor s21 s22)
  let v21 := s21 +++ (Nat.lor i22 s23)
  let v22 := s22 +++ (Nat.land s23 s24)
  let v23 := s23 +++ (Nat.lor s24 s20)
  let v24 := s24 +++ (Nat.land s20 s21)
  (v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24)

end Turbo
end

-- Travel
section
set_option maxRecDepth 131072
set_option exponentiation.threshold 16384
namespace Travel
open WireGrid Dense ParallelStream Tint Tile Turbo
local infixl:33 " +++ " => Nat.xor

abbrev K (α : Type) := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α
def send {α : Type} (v : Vec) (f : K α) := f (v.1) (v.2.1) (v.2.2.1) (v.2.2.2.1) (v.2.2.2.2.1) (v.2.2.2.2.2.1) (v.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
def finish : K (List Nat) := fun g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 => Brisk.squash (tint (g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24))
-- The concrete masks and distances below are checked against the general round in intact.
def advance {α : Type} (rc : Nat) (f : K α) : K α := fun g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 =>
  let c0 := g0 +++ g5 +++ g10 +++ g15 +++ g20
  let c1 := g1 +++ g6 +++ g11 +++ g16 +++ g21
  let c2 := g2 +++ g7 +++ g12 +++ g17 +++ g22
  let c3 := g3 +++ g8 +++ g13 +++ g18 +++ g23
  let c4 := g4 +++ g9 +++ g14 +++ g19 +++ g24
  let d0 := c4 +++ turn c1 (filled 9223372036854775807) 63
  let d1 := c0 +++ turn c2 (filled 9223372036854775807) 63
  let d2 := c1 +++ turn c3 (filled 9223372036854775807) 63
  let d3 := c2 +++ turn c4 (filled 9223372036854775807) 63
  let d4 := c3 +++ turn c0 (filled 9223372036854775807) 63
  let s0 := g0 +++ d0
  let s1 := turn (g6 +++ d1) (filled 1048575) 20
  let s2 := turn (g12 +++ d2) (filled 2097151) 21
  let s3 := turn (g18 +++ d3) (filled 8796093022207) 43
  let s4 := turn (g24 +++ d4) (filled 1125899906842623) 50
  let s5 := turn (g3 +++ d3) (filled 68719476735) 36
  let s6 := turn (g9 +++ d4) (filled 17592186044415) 44
  let s7 := turn (g10 +++ d0) (filled 2305843009213693951) 61
  let s8 := turn (g16 +++ d1) (filled 524287) 19
  let s9 := turn (g22 +++ d2) (filled 7) 3
  let s10 := turn (g1 +++ d1) (filled 9223372036854775807) 63
  let s11 := turn (g7 +++ d2) (filled 288230376151711743) 58
  let s12 := turn (g13 +++ d3) (filled 549755813887) 39
  let s13 := turn (g19 +++ d4) (filled 72057594037927935) 56
  let s14 := turn (g20 +++ d0) (filled 70368744177663) 46
  let s15 := turn (g4 +++ d4) (filled 137438953471) 37
  let s16 := turn (g5 +++ d0) (filled 268435455) 28
  let s17 := turn (g11 +++ d1) (filled 18014398509481983) 54
  let s18 := turn (g17 +++ d2) (filled 562949953421311) 49
  let s19 := turn (g23 +++ d3) (filled 255) 8
  let s20 := turn (g2 +++ d2) (filled 3) 2
  let s21 := turn (g8 +++ d3) (filled 511) 9
  let s22 := turn (g14 +++ d4) (filled 33554431) 25
  let s23 := turn (g15 +++ d0) (filled 8388607) 23
  let s24 := turn (g21 +++ d1) (filled 4611686018427387903) 62
  f (s0 +++ (Nat.land s1 s2) +++ rc) (s1 +++ (Nat.land (Nat.xor s2 ones) s3)) (s2 +++ (Nat.lor s3 s4)) (s3 +++ (Nat.land s4 s0)) (s4 +++ (Nat.lor s0 s1)) (s5 +++ (Nat.land s6 s7)) (s6 +++ (Nat.lor s7 s8)) (s7 +++ (Nat.land s8 (Nat.xor s9 ones))) (s8 +++ (Nat.land s9 (Nat.xor s5 ones))) (s9 +++ (Nat.lor (Nat.xor s5 ones) s6)) (s10 +++ (Nat.lor s11 s12)) (s11 +++ (Nat.land s12 s13)) (s12 +++ (Nat.lor s13 s14)) (s13 +++ (Nat.land s14 s10)) (s14 +++ (Nat.lor s10 (Nat.xor s11 ones))) (s15 +++ (Nat.lor s16 s17)) (s16 +++ (Nat.land s17 s18)) (s17 +++ (Nat.lor s18 s19)) (s18 +++ (Nat.lor (Nat.xor s19 ones) s15)) (s19 +++ (Nat.land s15 s16)) (s20 +++ (Nat.lor s21 s22)) (s21 +++ (Nat.lor (Nat.xor s22 ones) s23)) (s22 +++ (Nat.land s23 s24)) (s23 +++ (Nat.lor s24 s20)) (s24 +++ (Nat.land s20 s21))
def collect : K Vec := fun g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 => (g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24)
def jobs (g : Vec) (rc : Nat) : Vec := send g (advance rc collect)
theorem handoff (v : Vec) (rc : Nat) (f : K (List Nat)) :
    send v (advance rc f) = send (jobs v rc) f := by rfl
theorem matchFold (v : Vec) (l : List Nat) :
    send v (l.foldr advance finish) = Brisk.squash (tint (l.foldl jobs v)) := by
  induction l generalizing v with
  | nil => rfl
  | cons rc rs ih =>
    rw [List.foldr_cons,List.foldl_cons,handoff,ih]
def r0 := filled 18446744073709551614
def r1 := filled 18446744073709518717
def r2 := filled 9223372036854742901
def r3 := filled 9223372034707259391
def r4 := filled 18446744073709518708
def r5 := filled 18446744071562067966
def r6 := filled 9223372034707259262
def r7 := filled 9223372036854743030
def r8 := filled 18446744073709551477
def r9 := filled 18446744073709551479
def r10 := filled 18446744071562035190
def r11 := filled 18446744071562067957
def r12 := filled 18446744071562035060
def r13 := filled 9223372036854775668
def r14 := filled 9223372036854742902
def r15 := filled 9223372036854743036
def r16 := filled 9223372036854743037
def r17 := filled 9223372036854775679
def r18 := filled 18446744073709518837
def r19 := filled 9223372034707292149
def r20 := filled 9223372034707259262
def r21 := filled 9223372036854742911
def r22 := filled 18446744071562067966
def r23 := filled 9223372034707259383
def seq := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23]
def chain := (advance r0 (advance r1 (advance r2 (advance r3 (advance r4 (advance r5 (advance r6 (advance r7 (advance r8 (advance r9 (advance r10 (advance r11 (advance r12 (advance r13 (advance r14 (advance r15 (advance r16 (advance r17 (advance r18 (advance r19 (advance r20 (advance r21 (advance r22 (advance r23 finish))))))))))))))))))))))))
def rampStart :=
  Nat.div (Nat.sub (Nat.add (Nat.shiftLeft 8191 524288) 1) unit64) 18446744073709551615
theorem start_eq : rampStart = WireGrid.low := by decide +kernel
def emit (t : Nat) := chain (Nat.xor (Nat.lor rampStart (filled ((t%8192) <<< 13))) ones) (Nat.xor (filled 2) ones) ones 0 0 ones 0 0 ones 0 ones 0 0 0 0 0 0 0 ones ones 0 ones ones 0 0
theorem emit_eq (t : Nat) : emit t = send (tint (Dense.start t)) chain := by
  have e : (t%8192) <<< 13 < 2^64 := by
    rw [Nat.shiftLeft_eq]
    have := Nat.mod_lt t (by decide : 0<8192)
    omega
  unfold emit
  rw [start_eq,fill_ok _ e,fill_ok 2 (by decide)]
  simp only [send,tint,Dense.start,Tint.flip,ite_true,ite_false,Bool.false_eq_true,Nat.zero_xor]
  rfl

theorem order : seq = Bound24.RC.map quickRC := by decide +kernel
theorem chain_eq : chain = seq.foldr advance finish := by
  simp only [seq,chain,List.foldr_cons,List.foldr_nil]
theorem job_eq (g : Vec) (rc : Nat) : jobs g rc = sweep g rc := by rfl
theorem intact {g : Vec} (hg : tight g) (rc : Nat) : jobs g rc = active g rc := by
  rw [job_eq]
  rcases hg with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  simp (disch := repeat first | assumption | apply clean_x | apply clean_r | decide) only [sweep,active,spin_eq,turn_eq,Nat.reduceSub]
theorem bounded (g : Vec) (rc : Nat) (h : clean rc) : tight (active g rc) := by
  simp only [tight,active]
  repeat' first | exact h | apply And.intro | apply clean_r | exact clean_1 | apply clean_x | apply clean_o | apply clean_a
theorem eqFold {α β : Type} (f k : α → β → α) (p : α → Prop) (q : β → Bool)
    (agree : ∀ v, p v → ∀ b, f v b = k v b)
    (next : ∀ v b, q b → p (k v b))
    (xs : List β) (hxs : xs.all q) (v : α) (h : p v) :
    xs.foldl f v = xs.foldl k v := by
  induction xs generalizing v with
  | nil => rfl
  | cons rc xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hxs
    rw [List.foldl_cons, List.foldl_cons, agree v h rc]
    exact ih hxs.2 _ (next v rc hxs.1)
def lim (rc : Nat) := decide (rc<2^524288)
theorem limit (rc : Nat) (h : lim rc) : clean rc :=
  clean_lt (of_decide_eq_true h)
theorem over : ∀ xs : List Nat, xs.all lim → ∀ v : Vec, tight v → xs.foldl jobs v = xs.foldl active v :=
  eqFold jobs active tight lim (fun _ h rc => intact h rc)
    (fun v b h => bounded v b (limit b h))

theorem correct (t : Nat) : emit t = compress t := by
  have ok : seq.all lim := by decide +kernel
  rw [emit_eq,chain_eq,matchFold,over _ ok _ (tight0 t),order,checkRC]
  exact squeezed_eq t
end Travel
end

-- Forge
section
set_option maxRecDepth 131072

namespace Staged
-- Compress the chain into a shared expression. Lean checks the equality below.
open Lean Elab Command Meta
elab "compact_rounds" : command => do
  let ns ← getCurrNamespace
  let inlineNames : List Name := [``Travel.emit, ``Travel.chain, ``Travel.advance, ``Turbo.turn, ``Travel.finish, ``Brisk.squash, ``Tint.tint, ``Tint.flip, ``Brisk.takeWord, ``Brisk.directRead, ``Brisk.byColumns, ``Ripple.part, ``Ripple.merge, ``Ripple.bottom, ``Ripple.spanBits]
  liftTermElabM do
    let src ← getConstInfo ``Travel.emit
    let f ← withLocalDeclD `t (mkConst ``Nat) fun v => do
     let body := src.value!.bindingBody!.instantiate1 v
     let f ← Lean.Core.transform body (pre := fun t => do
      if t.isLet then return .visit (t.letBody!.instantiate1 t.letValue!)
      if t.isHeadBetaTarget true then return .visit (t.getAppFn.betaRev t.getAppRevArgs (useZeta := true))
      if inlineNames.contains (t.getAppFn.constName?.getD .anonymous) then
        if let some e ← Meta.unfoldDefinition? t then return .visit e
      if t.isProj then
        if let some v ← Meta.reduceProj? t then return .visit v
      return .continue)
     mkLambdaFVars #[v] f
    let f := ShareCommon.shareCommon' f
    addDecl <| .defnDecl {
      name := ns ++ `faster, levelParams := [], type := src.type
      value := f, hints := .regular 10, safety := .safe }
compact_rounds
theorem fast_eq : faster = Travel.emit := by rfl
end Staged

namespace Dense
open ParallelStream
theorem leaf {a : Nat} {x : List Nat} (e : Staged.faster a = x) :
    Valid a 1 (fun _ => x) := validLeaf ((Travel.correct a).symm.trans ((congrFun Staged.fast_eq a).symm.trans e))

end Dense
end

-- SlabRoutes
section
set_option maxRecDepth 131072
set_option exponentiation.threshold 16384
namespace Slabs
open WireGrid
def countBits (v n : Nat) := ((List.range n).filter (fun j => v.testBit j)).length
def firstOrder : List Nat := (List.range 2048).filter fun k =>
  (countBits (k/16) 7 + countBits (lowMasks[k%16]?.getD 0) 13) ≥ 17
def lastOrder : List Nat :=
  let addr := firstOrder.toArray
  ((List.range (457*64)).filter fun k =>
    let b := addr[k%457]?.getD 0
    (countBits (k/457) 6 + countBits (b/16) 7 + countBits (lowMasks[b%16]?.getD 0) 13) ≥ 23).take 1600
def moves (xs : List Nat) (m : Nat) : List (List Nat × Nat) :=
  (List.range m).map fun q => Id.run do
    let mut mask := 0
    for (v,j) in xs.zipIdx do
      let d := v-j
      if d.testBit q then mask := mask ||| (1 <<< (j+((d>>>(q+1))<<<(q+1))))
    let words := (List.range 3).map fun a => (mask >>> (10000*a)) &&& ((1 <<< 10000)-1)
    return (words,1 <<< q)
def expandMoves (ds : List (List Nat × Nat)) : List (Nat × Nat) :=
  ds.map fun p => (p.1.foldr (fun v w => v ||| (w <<< 10000)) 0,p.2)
def shortChunks : List (List Nat × Nat) := eval% moves firstOrder 11
def lastChunks : List (List Nat × Nat) := eval% moves lastOrder 15
def shortRoutes := expandMoves shortChunks
def finalRoutes := expandMoves lastChunks
def blockStep (i : Fin 7) := quickStep 16 7 i.val
def panelStep (i : Fin 6) := quickStep 457 6 i.val

def slab (f : ParallelStream.Store) (i : Fin 1600) : Nat :=
  let start := gather 16 7 fun t => ParallelStream.piece (f t) i
  select shortRoutes 457 ((List.finRange 7).foldr blockStep start)
def result (f : Nat → Nat) : Nat :=
  let start := gather 457 6 f
  select finalRoutes 1600 ((List.finRange 6).foldr panelStep start)
def Fits (f : ParallelStream.Store) (data : Nat → Nat) (a n : Nat) :=
  ∀ u : Fin n, if h : a+u.val<1600 then slab f ⟨a+u.val,h⟩=data (a+u.val) else True
theorem fuse {f : ParallelStream.Store} {data : Nat → Nat} {a m n : Nat}
    (lo : Fits f data a m) (hi : Fits f data (a+m) n) : Fits f data a (m+n) := by
  intro u
  by_cases h : u.val<m
  · exact lo ⟨u.val,h⟩
  · have e:=hi ⟨u.val-m,by omega⟩
    simpa only [show a+m+(u.val-m)=a+u.val by omega] using e
end Slabs
end

-- Exchange
section
set_option maxRecDepth 131072

namespace Slabs
open FullCube FullCube.BooleanDegree MomentComposition ParallelStream

def first (i : Fin 7) : Fin 13 := i.castLE (by decide)
def last (i : Fin 6) : Fin 13 := Fin.natAdd 7 i
def lower := (List.finRange 7).map first
def upper := (List.finRange 6).map last

theorem exchange {n : ℕ} (i j : Fin n) (f : Value n) :
    changeAt i (changeAt j f)=changeAt j (changeAt i f) := by
  by_cases h : i=j
  · rw [h]
  funext x
  by_cases a : i∈x <;> by_cases b : j∈x <;>
    simp [changeAt,a,b,h,Ne.symm h,Finset.erase_right_comm]
  ac_rfl

theorem movePast {n : ℕ} (i : Fin n) (l : List (Fin n)) (f : Value n) :
    changeAt i (changes l f)=changes l (changeAt i f) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change changeAt i (changeAt j (changes l f))=changeAt j (changes l (changeAt i f))
    rw [exchange,ih]

theorem commute {n : ℕ} (a b : List (Fin n)) (f : Value n) :
    changes a (changes b f)=changes b (changes a f) := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    change changeAt i (changes a (changes b f))=changes b (changeAt i (changes a f))
    rw [ih,movePast]

theorem shuffle (src : Nat → Nat) (t b : Nat) (ht : t<8192) :
    (highProjection upper (highProjection lower src) t).testBit b =
       (highProjection (List.finRange 13) src t).testBit b := by
  let v : Cube26 := Finset.univ.filter (fun i : Fin 26 => (8192*t).testBit i.val)
  have hv : number v=8192*t := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k<26
    · let i : Fin 26 := ⟨k,hk⟩
      have e := indexBit v i
      simp only [v,Finset.mem_filter,Finset.mem_univ,true_and] at e
      exact Bool.eq_iff_iff.mpr e
    · have bound : 2^26≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
      have h : number v≤number (Finset.univ : Cube26) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ v) (by simp)
      have small : number (Finset.univ : Cube26) < 2^26 := by decide +kernel
      have ht' : 8192*t < 2^26 := by omega
      rw [Nat.testBit_lt_two_pow ((h.trans_lt small).trans_le bound),
        Nat.testBit_lt_two_pow (ht'.trans_le bound)]
  have part : highPart v=t := by simp [highPart,hv]
  have e : readCompressed (fun _ => b) (highProjection upper (highProjection lower src)) =
      readCompressed (fun _ => b) (highProjection (List.finRange 13) src) := by
    rw [readsProjection,readsProjection,readsProjection,
        show List.finRange 13 = lower++upper by decide +kernel,
        List.map_append,changesAppend,commute]
  have x := congrFun e v
  simp only [readCompressed,part] at x
  revert x
  generalize (highProjection upper (highProjection lower src) t).testBit b = l
  generalize (highProjection (List.finRange 13) src t).testBit b = r
  cases l <;> cases r <;> decide
end Slabs
end

-- ReadSlab
section
set_option maxRecDepth 131072
namespace Slabs
open WireGrid FullCube MomentComposition ParallelStream
theorem mask7 (i : Fin 7) : lanes 16 7 i.val=quickMask 16 7 i.val := by
  fin_cases i <;> decide +kernel
theorem mask6 (i : Fin 6) : lanes 457 6 i.val=quickMask 457 6 i.val := by
  fin_cases i <;> decide +kernel

theorem smallBit (i : Fin 7) (a t : Nat) (ht : t<128) :
    (128*a+t).testBit (first i).val=t.testBit i.val := by
  change (128*a+t).testBit i.val=_
  have e : (128*a+t)%128=t := by rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]
  have b := Nat.testBit_mod_two_pow (128*a+t) 7 i.val
  rw [show 2^7=128 by decide,e,decide_eq_true i.isLt,Bool.true_and] at b
  exact b.symm

theorem bigBit (i : Fin 6) (a t : Nat) (ht : t<128) :
    (128*a+t).testBit (last i).val=a.testBit i.val := by
  have e : (128*a+t)/128=a := by rw [Nat.mul_add_div (by decide),Nat.div_eq_of_lt ht,Nat.add_zero]
  have b := Nat.testBit_div_two_pow (n:=7) (128*a+t) i.val
  rw [show 2^7=128 by decide,e,Nat.add_comm i.val] at b
  exact b.symm

theorem atLeast {t i : Nat} (h : t.testBit i=true) : 2^i≤t := by
  by_contra! e
  rw [Nat.testBit_lt_two_pow e] at h
  contradiction

theorem readBlock (src : Nat → Nat) (bound : ∀ t,src t < 2^16)
    (a : Nat) (is : List (Fin 7)) {t b : Nat} (ht : t<128) (hb : b<16) :
    (is.foldr blockStep (gather 16 7 fun u=>src (128*a+u))).testBit (16*t+b) =
      (highProjection (is.map first) src (128*a+t)).testBit b := by
  induction is generalizing t with
  | nil => exact read _ _ _ (fun u=>bound (128*a+u)) ht hb
  | cons i is ih =>
    simp only [List.foldr_cons,List.map_cons,blockStep,same (mask7 i)]
    change _ = (highStep (first i) (highProjection (is.map first) src) (128*a+t)).testBit b
    rw [readStep _ _ _ _ ht hb,highStep,smallBit i a t ht]
    cases h : t.testBit i.val with
    | false => simpa only [Bool.false_eq_true,if_false] using ih ht
    | true =>
      have low := atLeast h
      rw [if_pos rfl,if_pos rfl,Nat.testBit_xor,ih ht,
          ih ((Nat.sub_le t (2^i.val)).trans_lt ht)]
      rw [show (first i).val=i.val by rfl,Nat.add_sub_assoc low]

theorem readPanel (src : Nat → Nat) (f : Nat → Nat) (bound : ∀ t,f t < 2^457)
    {r j b : Nat} (hr : r<128) (hj : j<457)
    (matchRow : ∀ a<64, (f a).testBit j=(src (128*a+r)).testBit b)
    (is : List (Fin 6)) {a : Nat} (ha : a<64) :
    (is.foldr panelStep (gather 457 6 f)).testBit (457*a+j) =
      (highProjection (is.map last) src (128*a+r)).testBit b := by
  induction is generalizing a with
  | nil =>
    rw [List.foldr_nil,read _ _ _ bound ha hj]
    exact matchRow a ha
  | cons i is ih =>
    simp only [List.foldr_cons,List.map_cons,panelStep,same (mask6 i)]
    change _ = (highStep (last i) (highProjection (is.map last) src) (128*a+r)).testBit b
    rw [readStep _ _ _ _ ha hj,highStep,bigBit i a r hr]
    cases h : a.testBit i.val with
    | false => simpa only [Bool.false_eq_true,if_false] using ih ha
    | true =>
      rw [if_pos rfl,if_pos rfl,Nat.testBit_xor,ih ha,
          ih ((Nat.sub_le a (2^i.val)).trans_lt ha)]
      have low := Nat.mul_le_mul_left 128 (atLeast h)
      have d : 2^(last i).val=128*2^i.val := by
        change 2^(7+i.val)=_
        rw [Nat.pow_add]
      rw [d,Nat.mul_sub_left_distrib]
      have e : 128*a+r-128*2^i.val=128*a-128*2^i.val+r := by omega
      rw [e]
end Slabs
end

-- StripeDefs
section
set_option maxRecDepth 131072
set_option exponentiation.threshold 16384
namespace Stripe
open Slabs ParallelStream WireGrid MomentComposition
-- A row holds two words of up to 13 pieces each. Only indices below 25 are read.
def unpair (k : Nat) (v : List Nat) := if k<13 then v.headD 0 else v.tail.headD 0
def strip (v : List Nat) (k : Nat) :=
  ((unpair k v) >>> (1024*(k%13))) &&& ((1 <<< 1024)-1)
def source (f : Store) (k : Nat) := Slabs.gather 1024 7 fun t => strip (f t) k
def bend (i : Fin 7) := quickStep 1024 7 i.val

def right (j : ℕ) := lanes 1 17 j
def gates (l r : ℕ) : ℕ × ℕ :=
  (quickMask 1 17 l &&& (quickMask 1 17 r ^^^ ((1 <<< 131072)-1)), (1 <<< r)-(1 <<< l))

def swaps : List (ℕ × ℕ) := [gates 0 6, gates 1 7, gates 2 8, gates 3 9, gates 4 10, gates 5 11, gates 6 12, gates 7 13, gates 8 14, gates 9 15, gates 10 16, gates 11 12, gates 12 13, gates 13 14, gates 14 15, gates 15 16]

def rearrange (w : Nat) := swaps.foldl twist w

def extend (x : Nat) := blow x 2048 6
def routes := shortRoutes.map fun r => (extend r.1,r.2)
def short (w : Nat) := routes.foldl moveMoment w &&& extend ((1 <<< 457)-1)

def bands (k : Nat) :=
  blow ((1 <<< (457*(1 <<< k)))-1) (2048*(1 <<< k)) (6-k)
def liftBand (w k : Nat) :=
  (w ||| (w >>> (1591*(1 <<< k)))) &&& bands (k+1)
def collect (w : Nat) := (List.range 6).foldl liftBand (w &&& bands 0)
def bit (f : Store) (k i : Nat) := Nat.land (Nat.shiftRight (unpair k (f i)) (Nat.mul 1024 (Nat.mod k 13))) (Nat.sub (Nat.shiftLeft 1 1024) 1)
def p1 (f : Store) (k i : Nat) := Nat.lor (bit f k i) (Nat.shiftLeft (bit f k (Nat.add i 1)) 1024)
def p2 (f : Store) (k i : Nat) := Nat.lor (p1 f k i) (Nat.shiftLeft (p1 f k (Nat.add i 2)) 2048)
def p3 (f : Store) (k i : Nat) := Nat.lor (p2 f k i) (Nat.shiftLeft (p2 f k (Nat.add i 4)) 4096)
def p4 (f : Store) (k i : Nat) := Nat.lor (p3 f k i) (Nat.shiftLeft (p3 f k (Nat.add i 8)) 8192)
def p5 (f : Store) (k i : Nat) := Nat.lor (p4 f k i) (Nat.shiftLeft (p4 f k (Nat.add i 16)) 16384)
def p6 (f : Store) (k i : Nat) := Nat.lor (p5 f k i) (Nat.shiftLeft (p5 f k (Nat.add i 32)) 32768)
def p7 (f : Store) (k i : Nat) := Nat.lor (p6 f k i) (Nat.shiftLeft (p6 f k (Nat.add i 64)) 65536)
def pick (f : Store) (k : Nat) := p7 f k 0

def bundle (f : Store) (k : Nat) :=
  collect (short (rearrange (quickStep 1024 7 0 (quickStep 1024 7 1 (quickStep 1024 7 2 (quickStep 1024 7 3 (quickStep 1024 7 4 (quickStep 1024 7 5 (quickStep 1024 7 6 (pick f k))))))))))
def answer (w i : Nat) := (w >>> (457*i)) &&& ((1 <<< 457)-1)
def Result (f : Store) (data : Nat → Nat) (a w : Nat) :=
  ∀ j : Fin w, bundle f (a+j.val)=data (a+j.val)
end Stripe
end

-- PlaneNet
section
set_option maxRecDepth 131072
set_option exponentiation.threshold 16384
namespace Stripe
open Slabs ParallelStream WireGrid MomentComposition FullCube
theorem safeNet : ∀ r∈swaps,ParallelStream.safe r := by
  unfold swaps
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  unfold ParallelStream.safe
  decide +kernel

def permutation (k : Nat) := if k<6 then k+11 else k-6
theorem order (k : Fin 17) : rearrange (SinglePlane.make k.val 17) =
    SinglePlane.make (permutation k.val) 17 := by
  fin_cases k <;> decide +kernel

theorem indexBound (p : Nat) (hp : p<131072) : swaps.foldr navigate p<131072 := by
  have ones : rearrange (2^131072-1)=2^131072-1 := by decide +kernel
  have e := congrArg (fun x : ℕ => x.testBit p) ones
  rw [rearrange,wired _ safeNet,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one,
    decide_eq_true hp] at e
  exact of_decide_eq_true e

theorem permBit (z : Fin 64) (j : Fin 2048) (k : Fin 17) :
    (2048*z.val+j.val).testBit (permutation k.val)=
    (64*j.val+z.val).testBit k.val := by
  have h1 : (2048*z.val+j.val)%2048=j.val := by omega
  have h2 : (2048*z.val+j.val)/2048=z.val := by omega
  let v := 64*j.val+z.val
  have h3 : v%64=z.val := by dsimp [v];omega
  have h4 : v/64=j.val := by dsimp [v];omega
  have lo (w n i : Nat) (hi : i<n) : w.testBit i=(w%2^n).testBit i := by
    rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  have up (w n i : Nat) (hi : n ≤ i) : w.testBit i=(w/2^n).testBit (i-n) := by
    rw [Nat.testBit_div_two_pow,Nat.sub_add_cancel hi]
  change _ = v.testBit k.val
  unfold permutation
  split
  · rename_i a
    rw [up _ 11 _ (by omega),lo v 6 _ a,show (2:Nat)^11=2048 by decide,h2,
        show (2:Nat)^6=64 by decide,h3,show k.val+11-11=k.val by omega]
  · rename_i a
    rw [lo _ 11 _ (by omega),up v 6 _ (by omega),show (2:Nat)^11=2048 by decide,h1,
        show (2:Nat)^6=64 by decide,h4]

theorem switch (z : Fin 64) (j : Fin 2048) : swaps.foldr navigate (2048*z.val+j.val) =
    64*j.val+z.val := by
  have hp : 2048*z.val+j.val<131072 := by omega
  have hs := indexBound _ hp
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases h : k<17
  · let i : Fin 17 := ⟨_,h⟩
    have b : permutation k<17 := by unfold permutation;split <;> omega
    have e := congrArg (fun w : ℕ => w.testBit (2048*z.val+j.val)) (order i)
    rw [rearrange,wired _ safeNet,SinglePlane.bit i.isLt hs,
        SinglePlane.bit (show permutation i.val<17 from b) hp] at e
    exact e.trans (permBit z j i)
  · have bound : 131072≤2^k := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 17≤k)
    rw [Nat.testBit_lt_two_pow (hs.trans_le bound),Nat.testBit_lt_two_pow (by omega)]
end Stripe
end

-- StripeRead
section
set_option maxRecDepth 131072
set_option exponentiation.threshold 16384
namespace Stripe
open Slabs ParallelStream WireGrid MomentComposition FullCube

theorem stripBound (v : List Nat) (k : Nat) : strip v k<2^1024 := by
  unfold strip; rw [Nat.one_shiftLeft]
  exact Nat.and_le_right.trans_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide : 0<1))
theorem unpair_eq (k : Nat) (v : List Nat) (h : k<25) :
    unpair k v = v[k/13]?.getD 0 := by
  unfold unpair
  split
  · rw [show k/13=0 by omega]
    cases v <;> rfl
  · rw [show k/13=1 by omega]
    match v with
    | [] => rfl
    | [_] => rfl
    | _::_::_ => rfl
theorem stripRead (v : List Nat) (i : Fin 1600) {b : Nat} (hb : b<16) :
    (strip v (i.val/64)).testBit (64*b+i.val%64)=(piece v i).testBit b := by
  rw [piece_bit _ _ hb,strip,unpair_eq _ _ (by omega),Nat.testBit_and,Nat.one_shiftLeft,
      Nat.testBit_two_pow_sub_one,decide_eq_true (by omega : 64*b+i.val%64<1024),Bool.and_true,
      Nat.testBit_shiftRight,show i.val/64/13=i.val/832 by omega]
  rfl

theorem stripesMask (i : Fin 7) : lanes 1024 7 i.val=quickMask 1024 7 i.val := by
  fin_cases i <;> decide +kernel
theorem compare (f : Store) (i : Fin 1600) (l : List (Fin 7)) {t b : Nat} (ht : t<128) (hb : b<16) :
    (l.foldr bend (source f (i.val/64))).testBit (1024*t+(64*b+i.val%64)) =
    (l.foldr blockStep (Slabs.gather 16 7 fun u=>piece (f u) i)).testBit (16*t+b) := by
  induction l generalizing t with
  | nil =>
    rw [List.foldr_nil,List.foldr_nil,source,
        read _ _ _ (fun _=>stripBound _ _) ht (by omega),read _ _ _ (fun _=>piece_bound _ _) ht hb]
    exact stripRead _ _ hb
  | cons j l ih =>
    simp only [List.foldr_cons,bend,blockStep,Slabs.same (stripesMask j),Slabs.same (mask7 j)]
    rw [readStep _ _ _ _ ht (by omega),readStep 16 _ _ _ ht hb,ih ht,
        ih ((Nat.sub_le ..).trans_lt ht)]
theorem reordered (f : Store) (i : Fin 1600) (j : Nat) (h : j<2048) :
    (rearrange ((List.finRange 7).foldr bend (source f (i.val/64)))).testBit
      (2048*(i.val%64)+j)=
    ((List.finRange 7).foldr blockStep (Slabs.gather 16 7 fun u=>piece (f u) i)).testBit j := by
  let s : Fin 64 := ⟨i.val%64,by omega⟩
  have route := switch s ⟨j,h⟩
  rw [rearrange,wired _ safeNet]
  change (swaps.foldr navigate (2048*(i.val%64)+j)) = _ at route
  rw [route]
  have c := compare f i (List.finRange 7) (by omega : j/16 < 128) (by omega : j%16<16)
  rw [Nat.div_add_mod] at c
  rw [show 64*j+i.val%64=1024*(j/16)+(64*(j%16)+i.val%64) by omega]
  exact c

end Stripe
end

-- StripeCollect
section
set_option maxRecDepth 131072
set_option exponentiation.threshold 16384
namespace Stripe
open Slabs ParallelStream WireGrid MomentComposition FullCube

theorem blow_eq (x w k : Nat) : blow x w k = fields (fun _ => x) w (2^k) := by
  induction k with
  | zero => simp [blow,fields]
  | succ k ih =>
    rw [blow,ih,Nat.shiftLeft_eq w k, show 2^(k+1)=2^k+2^k by rw [Nat.pow_succ];omega]
    exact (Balanced.appendR (fun _ => x) w 0 _ _).symm

def stack (w k : Nat) := (List.range k).foldl liftBand (w &&& bands 0)
theorem bands_eq (b : Nat) (hb : b≤6) :
    bands b=Balanced.packF (fun _ => (1 <<< (457*(1 <<< b)))-1) (2048*(1 <<< b)) [6-b] := by
  rw [bands,blow_eq,Balanced.pack_ok _ _ _ (2^(6-b)) (by simp [Balanced.count])]
theorem count (b : Nat) (hb : b≤6) : Balanced.count [6-b] = 64/(1 <<< b) := by
  exact (by decide +kernel : ∀ i : Fin 7, Balanced.count [6-i.val]=64/(1 <<< i.val)) ⟨b,by omega⟩

theorem bands_bit (b i j : Nat) (hb : b≤6) (hi : i<64/(1 <<< b)) (hj : j<2048*(1 <<< b)) :
    (bands b).testBit (2048*(1 <<< b)*i+j) = decide (j<457*(1 <<< b)) := by
  have p : 0<1 <<< b := by rw [Nat.one_shiftLeft];exact Nat.two_pow_pos _
  have less : 457*(1 <<< b)≤2048*(1 <<< b) := by omega
  have small : (1 <<< (457*(1 <<< b)))-1 < 2^(2048*(1 <<< b)) := by
    rw [Nat.one_shiftLeft  (457*(1 <<< b))]
    exact (Nat.sub_lt (Nat.two_pow_pos _) (by decide : 0<1)).trans_le
      (Nat.pow_le_pow_right (by decide) less)
  rw [bands_eq b hb,Balanced.pack_ok _ _ _ _ (count b hb),fieldsBit _ _ (fun _ => small) _ _ _ hi hj,
    Nat.one_shiftLeft (457*(1 <<< b)),Nat.testBit_two_pow_sub_one]

theorem stack_zero (w b i j : Nat) (hb : b≤6) (hi : i<64/(1 <<< b))
    (hl : 457*(1 <<< b) ≤ j) (hj : j<2048*(1 <<< b)) :
    (stack w b).testBit (2048*(1 <<< b)*i+j) = false := by
  cases b with
  | zero =>
    change (_ &&& bands 0).testBit _ = _
    rw [Nat.testBit_and,bands_bit _ _ _ hb hi hj,decide_eq_false (by omega),Bool.and_false]
  | succ b =>
    rw [stack,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,liftBand,
        Nat.testBit_and,bands_bit _ _ _ hb hi hj,decide_eq_false (by omega),Bool.and_false]

theorem stepRead (w b i j : Nat) (hb : b+1≤6) (hi : i<64/(1 <<< (b+1)))
    (hj : j<457*(1 <<< (b+1))) :
    (stack w (b+1)).testBit (2048*(1 <<< (b+1))*i+j) =
    if j < 457*(1 <<< b) then (stack w b).testBit (2048*(1 <<< b)*(2*i)+j)
    else (stack w b).testBit (2048*(1 <<< b)*(2*i+1)+(j-457*(1 <<< b))) := by
  have val : 1 <<< (b+1)=2*(1 <<< b) := by simp [Nat.one_shiftLeft,pow_succ']
  have hi' : 2*i+1<64/(1 <<< b) := by
    have e : 64/(1 <<< (b+1))=64/(1 <<< b)/2 := by
      rw [Nat.div_div_eq_div_mul,val,Nat.mul_comm 2]
    omega
  have e : 2048*(1 <<< (b+1))*i=2048*(1 <<< b)*(2*i) := by rw [val];ring
  have o : 2048*(1 <<< b)*(2*i+1)=2048*(1 <<< b)*(2*i)+2048*(1 <<< b) := by ring
  have E : stack w (b+1) = liftBand (stack w b) b := by
    rw [stack,List.range_succ,List.foldl_append];rfl
  rw [E,liftBand,Nat.testBit_and,bands_bit _ _ _ hb hi (by omega),decide_eq_true hj,Bool.and_true,
      Nat.testBit_or,Nat.testBit_shiftRight,e]
  split
  · have h := stack_zero w b (2*i) (1591*(1 <<< b)+j) (by omega) (by omega) (by omega) (by omega)
    rw [show 1591*(1 <<< b)+(2048*(1 <<< b)*(2*i)+j)=2048*(1 <<< b)*(2*i)+(1591*(1 <<< b)+j)
      by omega,h,Bool.or_false]
  · rw [stack_zero _ b (2*i) j (by omega) (by omega) (by omega) (by omega),Bool.false_or]
    rw [o,show 1591*(1 <<< b)+(2048*(1 <<< b)*(2*i)+j)=
      2048*(1 <<< b)*(2*i)+2048*(1 <<< b)+(j-457*(1 <<< b)) by omega]

theorem whole (w b i t j : Nat) (hb : b≤6) (hi : i<64/(1 <<< b))
    (ht : t < (1 <<< b)) (hj : j<457) :
    (stack w b).testBit (2048*(1 <<< b)*i+(457*t+j)) =
      w.testBit (2048*((1 <<< b)*i+t)+j) := by
  induction b generalizing i t with
  | zero =>
    have t0 : t=0 := by change t<1 at ht; omega
    subst t
    rw [Nat.mul_zero,Nat.zero_add]
    change (w &&& bands 0).testBit (2048*(1 <<< 0)*i+j)=_
    rw [Nat.testBit_and,bands_bit _ _ _ (by decide) hi (by change j<2048;omega)]
    simp [hj]
  | succ b ih =>
    have val : 1 <<< (b+1)=2*(1 <<< b) := by simp [Nat.one_shiftLeft,pow_succ']
    have hi' : 2*i+1<64/(1 <<< b) := by
      have e : 64/(1 <<< (b+1))=64/(1 <<< b)/2 := by
        rw [Nat.div_div_eq_div_mul,val,Nat.mul_comm 2]
      omega
    rw [stepRead _ b i _ hb hi (by omega)]
    by_cases first : t < (1 <<< b)
    · rw [if_pos (by omega),ih (2*i) t (by omega) (by omega) first]
      congr 1
      rw [val]; ring
    · have eq : 457*t+j-457*(1 <<< b)=457*(t-(1 <<< b))+j := by omega
      rw [if_neg (by omega),eq,ih (2*i+1) (t-(1 <<< b)) (by omega) hi' (by omega)]
      rw [val, Nat.mul_add (1 <<< b),Nat.mul_one,←Nat.mul_assoc (1 <<< b),Nat.mul_comm (1 <<< b) 2]
      congr 1
      omega

def safe (r : Nat × Nat) :=
  decide (r.2 ≤ 2048 ∧ r.1 < (1 <<< (2048-r.2)))

theorem safeShort : shortRoutes.all safe=true := by decide +kernel

theorem repBit (w : Nat) (hw : w<2^2048) (z : Fin 64) {j : Nat} (hj : j < 2048) :
    (extend w).testBit (2048*z.val+j) = w.testBit j := by
  unfold extend
  rw [blow_eq, show (2:Nat)^6=64 by decide, fieldsBit _ _ (fun _ => hw) _ _ _ z.isLt hj]

def smallBand : Nat := (1 <<< 2048)-1
def limb (w z : Nat) := (w >>> (2048*z)) &&& smallBand

theorem limbBit (w z j : Nat) :
    (limb w z).testBit j = (w.testBit (2048*z+j) && decide (j<2048)) := by
  rw [limb,smallBand,Nat.one_shiftLeft,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one]

theorem move_limb (r : Nat × Nat) (hr : safe r=true) (w : Nat) (z : Fin 64) :
    limb (moveMoment w (extend r.1,r.2)) z.val = moveMoment (limb w z.val) r := by
  have h : r.2≤2048 ∧ r.1<2^(2048-r.2) := by
    simpa only [safe,Nat.one_shiftLeft,decide_eq_true_eq] using hr
  have sm : r.1<2^2048 := lt_of_lt_of_le h.2 (Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [moveMoment,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,limbBit]
  by_cases left : j<2048
  · rw [repBit _ sm z left]
    by_cases m : r.1.testBit j=true
    · have le : r.2+j<2048 := by
        by_contra! g
        rw [Nat.testBit_lt_two_pow (h.2.trans_le (Nat.pow_le_pow_right (by decide)
          (by omega : 2048-r.2 ≤ j)))] at m
        contradiction
      simp only [show r.2+(2048*z.val+j)=2048*z.val+(r.2+j) by omega,
        le, left, decide_true, Bool.and_true]
    · simp [m,left]
  · have e := Nat.testBit_lt_two_pow (sm.trans_le (Nat.pow_le_pow_right (by decide)
      (by omega : 2048 ≤ j)))
    simp [e,left]

theorem limb_fold (l : List (Nat × Nat)) (h : l.all safe=true) (w : Nat) (z : Fin 64) :
    limb (l.foldl (fun u r => moveMoment u (extend r.1,r.2)) w) z.val =
      l.foldl moveMoment (limb w z.val) := by
  induction l generalizing w with
  | nil => rfl
  | cons r l ih =>
    have e := Bool.and_eq_true_iff.mp h
    rw [List.foldl_cons, List.foldl_cons, ih e.2, move_limb r e.1]

end Stripe
end

-- StripeEnd
section
set_option maxRecDepth 131072
set_option exponentiation.threshold 16384
namespace Stripe
open Slabs ParallelStream WireGrid MomentComposition FullCube
theorem lane (w : ℕ) (z : Fin 64) {j : ℕ} (h : j<457) :
    (short w).testBit (2048*z.val+j)=
    (select shortRoutes 457 (limb w z.val)).testBit j := by
  have e := congrArg (fun u : ℕ => u.testBit j) (limb_fold _ safeShort w z)
  rw [limbBit,decide_eq_true (by omega : j<2048),Bool.and_true] at e
  have bound : (1 <<< 457)-1 < 2^2048 :=
    by rw [Nat.one_shiftLeft];exact (Nat.sub_lt (Nat.two_pow_pos 457) (by decide : 0<1)).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  rw [short,Nat.testBit_and,repBit _ bound z (by omega),Nat.one_shiftLeft,
      Nat.testBit_two_pow_sub_one,decide_eq_true h,Bool.and_true,
      Slabs.select,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
      decide_eq_true h,Bool.and_true,routes,List.foldl_map]
  exact e

theorem keepsIndex (j : Nat) (h : j<457) : routeIndex shortRoutes j<2048 := by
  exact (by decide +kernel : ∀ b : Fin 457, routeIndex shortRoutes b.val < 2048) ⟨_,h⟩

theorem same (f : Store) (i : Fin 1600) :
    answer (bundle f (i.val/64)) (i.val%64) = slab f i := by
  let z : Fin 64 := ⟨i.val%64,by omega⟩
  let v := rearrange ((List.finRange 7).foldr bend (source f (i.val/64)))
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j<457
  · rw [answer,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
      decide_eq_true h,Bool.and_true,Nat.testBit_shiftRight]
    change (stack (short v) 6).testBit (457*z.val+j)=_
    have t := whole (short v) 6 0 z.val j (by decide) (by decide) z.isLt h
    simp only [Nat.mul_zero,Nat.zero_add] at t
    rw [t,lane _ z h,readSelect _ _ _ _ h,limbBit,decide_eq_true (keepsIndex j h),Bool.and_true]
    rw [slab]
    rw [readSelect _ _ _ _ h]
    exact reordered f i _ (keepsIndex j h)
  · simp only [answer,slab,Slabs.select,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
      decide_eq_false h,Bool.and_false]

def lookup (data : Nat → Nat) (i : Nat) := answer (data (i/64)) (i%64)
theorem lift {f : Store} {d : Nat → Nat} (h : Result f d 0 25) :
    Fits f (lookup d) 0 1600 := by
  intro i
  simp only [Nat.zero_add,dif_pos i.isLt,lookup]
  have e := h ⟨i.val/64, by omega⟩
  simp only [Nat.zero_add] at e
  rw [←e]
  exact (same f i).symm
-- Join 64 outputs at a time during the transform, then read just one of
-- the four sixteen-output pieces when assembling a final matrix row.
def clip (n : Nat) := n &&& ((1 <<< 7312)-1)
def joined (d : Nat → Nat) (k : Nat) :=
  fields (fun i => clip (d (4*k+i))) 7312 4
def narrow (d : Nat → Nat) (i : Nat) := answer (d (i/16)) (i%16)
theorem narrow_eq (d : Nat → Nat) : lookup (joined d)=narrow d := by
  funext i
  have bound (j : Nat) : clip (d (4*(i/64)+j)) < 2^7312 := by
    unfold clip
    rw [Nat.one_shiftLeft]
    exact Nat.and_le_right.trans_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide : 0<1))
  apply Nat.eq_of_testBit_eq
  intro p
  simp only [lookup,narrow,answer,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
      Nat.testBit_shiftRight]
  by_cases h : p < 457
  · have r : i/16%4 < 4 := by omega
    have s : 457*(i%16)+p<7312 := by omega
    rw [joined,show 457*(i%64)+p=7312*(i/16%4)+(457*(i%16)+p) by omega,
        fieldsBit _ _ bound _ _ _ r s,clip,Nat.testBit_and,Nat.one_shiftLeft,
        Nat.testBit_two_pow_sub_one,decide_eq_true s,Bool.and_true,show 4*(i/64)+i/16%4=i/16 by omega]
  · simp [h]

theorem shortLift {f : Store} {d : Nat → Nat} (h : Result f (joined d) 0 25) :
    Fits f (narrow d) 0 1600 := by
  rw [←narrow_eq]
  exact lift h
end Stripe
end

-- MacroStripe
section
set_option maxRecDepth 131072
set_option exponentiation.threshold 16384

namespace Dense
open Stripe ParallelStream Direct24
def blockData (f : Store) : Rows :=
  let r := (Array.range 25).map (fun i => Stripe.bundle f i)
  buildRows (fun j => (r[j/4]?.getD 0 >>> (7312*(j%4))) &&& ((1 <<< 7312)-1)) 0 7

open Lean Elab Command in
elab "record_rows " off:num " width " width:num : command => do
  let make (key : String) (i : Nat) := mkIdent (.mkSimple (key ++ toString i))
  let digits (v : Nat) : Expr := Id.run do
    let mut x := mkRawNatLit (v >>> 9984)
    for j in [:3] do
      let b := (v >>> (3328 * (2 - j))) % (1 <<< 3328)
      x := mkApp2 (mkConst ``Nat.lor) (mkRawNatLit b)
        (mkApp2 (mkConst ``Nat.shiftLeft) x (mkRawNatLit 3328))
    return x
  let endAt := off.getNat + width.getNat
  let stage := fun j => Task.spawn (fun _ => Travel.emit j)
  let ahead ← IO.mkRef (stage off.getNat)
  let cells ← IO.mkRef (#[] : Array (List Nat))
  let rec tree (a n : Nat) : CommandElabM (Term × Term) := do
    let ai := Syntax.mkNumLit (toString a)
    if n ≤ 1 then
      let data := make "saved" a
      let hit := make "tile" a
      let value := (← ahead.get).get
      if a+1 < endAt then ahead.set (stage (a+1))
      cells.modify (·.push value)
      let dataName := (← getCurrNamespace) ++ data.getId
      liftCoreM do
        addDecl <| .defnDecl {
          name := dataName, levelParams := [], type := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
          value := value.foldr (fun v w => mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (digits v) w)
            (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)), hints := .abbrev, safety := .safe }
      let thmName := (← getCurrNamespace) ++ hit.getId
      liftCoreM do
        let ty := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
        let v := mkConst dataName
        let lhs := mkApp (mkConst ``Staged.faster) (mkRawNatLit a)
        let claim := mkApp3 (mkConst ``Eq [.succ .zero]) ty lhs v
        let pf := mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty v
        addDecl <| .thmDecl {name := thmName, levelParams := [], type := claim, value := pf }
      return (← `((fun _ => $data)), ← `((@leaf $ai $data $hit)))
    else
      let m := n/2
      let mi := Syntax.mkNumLit (toString m)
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
  let dest := (← getCurrNamespace) ++ table.getId
  let raw := blockData (fun j => rows[j]?.getD [])
  liftCoreM do
    addAndCompile <| .defnDecl {
      name := dest, levelParams := [], type := mkConst ``Direct24.Rows
      value := toExpr raw, hints := .regular 2, safety := .safe }

open Lean Elab Command in
elab "join_columns " off:num : command => do
  let make (key : String) (i : Nat) := mkIdent (.mkSimple (key ++ toString i))
  let a := off.getNat
  let name := make "data" a
  let table := make "table" a
  let atPos := make "atPos" a
  let columns := make "columns" a
  let checked := make "checked" a
  elabCommand (← `(def $atPos (j : Nat) := atRow $table 64 j))
  elabCommand (← `(def $columns := Stripe.narrow $atPos))
  let reader := make "reader" a
  let exactRead := make "reader_eq" a
  let rec inputs (i n : Nat) (k : Term) : CommandElabM Term := do
    if n ≤ 1 then
      let datum := make "saved" (a+i)
      `(Nat.land (Nat.shiftRight (Stripe.unpair $k $datum) (Nat.mul 1024 (Nat.mod $k 13))) (Nat.sub (Nat.shiftLeft 1 1024) 1))
    else
      let r := n/2
      let x ← inputs i r k
      let y ← inputs (i+r) r k
      let d := Syntax.mkNumLit (toString (1024*r))
      `(Nat.lor $x (Nat.shiftLeft $y $d))
    termination_by n
    decreasing_by all_goals omega
  let arg := mkIdent (.mkSimple "slot")
  let input ← inputs 0 128 arg
  elabCommand (← `(noncomputable def $reader ($arg : Nat) := $input))
  elabCommand (← `(theorem $exactRead : Stripe.pick $name = $reader := by rfl))
  let proof := make "wholePanel" a
  elabCommand (← `(theorem $proof : Stripe.Result $name (Stripe.joined $atPos) 0 25 := by
    unfold Stripe.Result Stripe.bundle
    rw [($exactRead:ident)]
    decide +kernel))
  elabCommand (← `(theorem $checked : Slabs.Fits $name $columns 0 1600 := Stripe.shortLift $proof))
end Dense
end

-- FinalCells
section
set_option maxRecDepth 131072
set_option exponentiation.threshold 16384
namespace Dense
record_rows 0 width 128
join_columns 0
record_rows 128 width 128
join_columns 128
record_rows 256 width 128
join_columns 256
record_rows 384 width 128
join_columns 384
record_rows 512 width 128
join_columns 512
record_rows 640 width 128
join_columns 640
record_rows 768 width 128
join_columns 768
record_rows 896 width 128
join_columns 896
record_rows 1024 width 128
join_columns 1024
record_rows 1152 width 128
join_columns 1152
record_rows 1280 width 128
join_columns 1280
record_rows 1408 width 128
join_columns 1408
record_rows 1536 width 128
join_columns 1536
record_rows 1664 width 128
join_columns 1664
record_rows 1792 width 128
join_columns 1792
record_rows 1920 width 128
join_columns 1920
record_rows 2048 width 128
join_columns 2048
record_rows 2176 width 128
join_columns 2176
record_rows 2304 width 128
join_columns 2304
record_rows 2432 width 128
join_columns 2432
record_rows 2560 width 128
join_columns 2560
record_rows 2688 width 128
join_columns 2688
record_rows 2816 width 128
join_columns 2816
record_rows 2944 width 128
join_columns 2944
record_rows 3072 width 128
join_columns 3072
record_rows 3200 width 128
join_columns 3200
record_rows 3328 width 128
join_columns 3328
record_rows 3456 width 128
join_columns 3456
record_rows 3584 width 128
join_columns 3584
record_rows 3712 width 128
join_columns 3712
record_rows 3840 width 128
join_columns 3840
record_rows 3968 width 128
join_columns 3968
record_rows 4096 width 128
join_columns 4096
record_rows 4224 width 128
join_columns 4224
record_rows 4352 width 128
join_columns 4352
record_rows 4480 width 128
join_columns 4480
record_rows 4608 width 128
join_columns 4608
record_rows 4736 width 128
join_columns 4736
record_rows 4864 width 128
join_columns 4864
record_rows 4992 width 128
join_columns 4992
record_rows 5120 width 128
join_columns 5120
record_rows 5248 width 128
join_columns 5248
record_rows 5376 width 128
join_columns 5376
record_rows 5504 width 128
join_columns 5504
record_rows 5632 width 128
join_columns 5632
record_rows 5760 width 128
join_columns 5760
record_rows 5888 width 128
join_columns 5888
record_rows 6016 width 128
join_columns 6016
record_rows 6144 width 128
join_columns 6144
record_rows 6272 width 128
join_columns 6272
record_rows 6400 width 128
join_columns 6400
record_rows 6528 width 128
join_columns 6528
record_rows 6656 width 128
join_columns 6656
record_rows 6784 width 128
join_columns 6784
record_rows 6912 width 128
join_columns 6912
record_rows 7040 width 128
join_columns 7040
record_rows 7168 width 128
join_columns 7168
record_rows 7296 width 128
join_columns 7296
record_rows 7424 width 128
join_columns 7424
record_rows 7552 width 128
join_columns 7552
record_rows 7680 width 128
join_columns 7680
record_rows 7808 width 128
join_columns 7808
record_rows 7936 width 128
join_columns 7936
record_rows 8064 width 128
join_columns 8064
end Dense
end

-- Middle
section
set_option maxRecDepth 131072
set_option exponentiation.threshold 16384
namespace Slabs
abbrev Data := Nat → Nat → Nat
def combine (w : Nat) (l r : Data) : Data := fun t=>if t<w then l t else r (t-w)
def finalRead (d : Data) (n : Nat) :=
  result (fun a=>if a<64 then d a n else 0)
def allData : Data := (combine 32 (combine 16 (combine 8 (combine 4 (combine 2 (combine 1 (fun _ => Dense.columns0) (fun _ => Dense.columns128)) (combine 1 (fun _ => Dense.columns256) (fun _ => Dense.columns384))) (combine 2 (combine 1 (fun _ => Dense.columns512) (fun _ => Dense.columns640)) (combine 1 (fun _ => Dense.columns768) (fun _ => Dense.columns896)))) (combine 4 (combine 2 (combine 1 (fun _ => Dense.columns1024) (fun _ => Dense.columns1152)) (combine 1 (fun _ => Dense.columns1280) (fun _ => Dense.columns1408))) (combine 2 (combine 1 (fun _ => Dense.columns1536) (fun _ => Dense.columns1664)) (combine 1 (fun _ => Dense.columns1792) (fun _ => Dense.columns1920))))) (combine 8 (combine 4 (combine 2 (combine 1 (fun _ => Dense.columns2048) (fun _ => Dense.columns2176)) (combine 1 (fun _ => Dense.columns2304) (fun _ => Dense.columns2432))) (combine 2 (combine 1 (fun _ => Dense.columns2560) (fun _ => Dense.columns2688)) (combine 1 (fun _ => Dense.columns2816) (fun _ => Dense.columns2944)))) (combine 4 (combine 2 (combine 1 (fun _ => Dense.columns3072) (fun _ => Dense.columns3200)) (combine 1 (fun _ => Dense.columns3328) (fun _ => Dense.columns3456))) (combine 2 (combine 1 (fun _ => Dense.columns3584) (fun _ => Dense.columns3712)) (combine 1 (fun _ => Dense.columns3840) (fun _ => Dense.columns3968)))))) (combine 16 (combine 8 (combine 4 (combine 2 (combine 1 (fun _ => Dense.columns4096) (fun _ => Dense.columns4224)) (combine 1 (fun _ => Dense.columns4352) (fun _ => Dense.columns4480))) (combine 2 (combine 1 (fun _ => Dense.columns4608) (fun _ => Dense.columns4736)) (combine 1 (fun _ => Dense.columns4864) (fun _ => Dense.columns4992)))) (combine 4 (combine 2 (combine 1 (fun _ => Dense.columns5120) (fun _ => Dense.columns5248)) (combine 1 (fun _ => Dense.columns5376) (fun _ => Dense.columns5504))) (combine 2 (combine 1 (fun _ => Dense.columns5632) (fun _ => Dense.columns5760)) (combine 1 (fun _ => Dense.columns5888) (fun _ => Dense.columns6016))))) (combine 8 (combine 4 (combine 2 (combine 1 (fun _ => Dense.columns6144) (fun _ => Dense.columns6272)) (combine 1 (fun _ => Dense.columns6400) (fun _ => Dense.columns6528))) (combine 2 (combine 1 (fun _ => Dense.columns6656) (fun _ => Dense.columns6784)) (combine 1 (fun _ => Dense.columns6912) (fun _ => Dense.columns7040)))) (combine 4 (combine 2 (combine 1 (fun _ => Dense.columns7168) (fun _ => Dense.columns7296)) (combine 1 (fun _ => Dense.columns7424) (fun _ => Dense.columns7552))) (combine 2 (combine 1 (fun _ => Dense.columns7680) (fun _ => Dense.columns7808)) (combine 1 (fun _ => Dense.columns7936) (fun _ => Dense.columns8064)))))))
end Slabs
end

-- Witness
section
set_option maxRecDepth 131072
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384
namespace Window
open Direct24 (Rows atRow)
-- This lookup table is a witness. Its entire contents are checked against
-- the transformed Keccak outputs below, independent of their construction.
def cache : Rows := eval%
  let r := (Array.range 1600).map (Slabs.finalRead Slabs.allData)
  Direct24.buildRows (fun j => r[j]?.getD 0) 0 11
def sample (i : Nat) := atRow cache 1024 i &&& ((1 <<< 1600)-1)
end Window
end

-- PivotTest
section
set_option maxRecDepth 131072
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384
namespace Trial
open Direct24 (Rows buildRows atRow)
open Window
def inv (xs : Array Nat) (n p : Nat) : Array Nat := Id.run do
  let mut m := (Array.range n).map (fun i => ((xs[i]?.getD 0) &&& ((1<<<p)-1)) ||| (1 <<< (p+i)))
  for j in [:p] do
    let mut pivot := j
    for i in [j:n] do
      if (m[i]?.getD 0).testBit j then
        pivot := i
        break
    let u := m[pivot]?.getD 0
    m := m.swapIfInBounds j pivot
    for i in [j+1:n] do
      let r := m[i]?.getD 0
      if r.testBit j then m := m.setIfInBounds i (r ^^^ u)
  return m.map (fun v => v >>> p)

def transpose (xs : Array Nat) (start n group count columnWidth : Nat) := Id.run do
  let mut dst := #[]
  for b in [:count] do
    for k in [:n/columnWidth] do
      let mut leaf := 0
      for a in [:columnWidth] do
        let mut col := 0
        for j in [:group] do
          if (xs[start+b*group+j]?.getD 0).testBit (k*columnWidth+a) then col := col ||| (1 <<< j)
        leaf := leaf ||| (col <<< (group*a))
      dst := dst.push leaf
  return dst

def mkTree (xs : Array Nat) (h : Nat) : Rows :=
  buildRows (fun i => xs[i]?.getD 0) 0 h

def prelim : Rows := eval%
  let x := inv ((Array.range 1600).map sample) 1600 1600
  mkTree (transpose x 0 1600 320 5 32) 8

def marker (m g : Nat) := ((1 <<< (m*g))-1)/((1 <<< m)-1)
def sel (m g c : Nat) := (c*marker (m-1) g) &&& marker m g
def term (m g : Nat) (coeff val : Nat → Nat) (k : Nat) :=
  let c := coeff k
  if c=0 then 0 else (val k &&& ((1<<<m)-1)) * sel m g c
def acc (m g : Nat) (coeff val : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => acc m g coeff val k ^^^ term m g coeff val k
def coeff (t : Rows) (split start g columnWidth k : Nat) :=
  (atRow t split (start+k/columnWidth) >>> (g*(k%columnWidth))) &&& ((1<<<g)-1)
def u (b : Nat) := acc 1600 320 (coeff prelim 128 (50*b) 320 32) sample 1600
def diag (m offset : Nat) (l : List Nat) := Balanced.packF (fun j => 1 <<< (offset+j)) m l
def mask (m offset : Nat) (l : List Nat) := Balanced.packF (fun j => (1 <<< (offset+j+1))-1) m l
def ok (m offset : Nat) (l : List Nat) (a : Nat) := (a &&& mask m offset l) == diag m offset l
def checkU (b : Nat) := ok 1600 (320*b) [8,6] (u b)
theorem U (b : Fin 5) : checkU b.val=true := by fin_cases b <;> decide +kernel
end Trial
end

-- Digits
section
set_option maxRecDepth 131072
namespace Trial
open FullCube Bound24

/-- Use one base-2^m digit per independent combination. Adapted from
the fixed-width isolation and triangular arguments of PR 476. -/
def digit (m w j : Nat) := (w >>> (m*j)) &&& ((2^m)-1)
theorem digit_mod {m : Nat} (w j : Nat) : digit m w j = w / (2^m)^j % (2^m) := by
  simp only [digit, Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod,Nat.pow_mul]
theorem digit_zero {m : Nat} (w : Nat) : digit m w 0 = w % (2^m) := by simp [digit_mod]
theorem digit_succ {m : Nat} (w j : Nat) : digit m w (j+1)=digit m (w/(2^m)) j := by
  simp only [digit_mod,Nat.div_div_eq_div_mul,pow_succ']
theorem digit_xor {m : Nat} (a b j : Nat) : digit m (a ^^^ b) j = digit m a j ^^^ digit m b j := by
  simp only [digit,Nat.shiftRight_xor_distrib,Nat.and_xor_distrib_right]
theorem digit_and {m : Nat} (a b j : Nat) : digit m (a &&& b) j = digit m a j &&& digit m b j := by
  apply Nat.eq_of_testBit_eq; intro k; simp [digit,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]
theorem isolated {m : Nat} (x : Nat) (hx : x < (2^m)) (j s : Nat) (small : ∀ k, k ≤ j → digit m s k ≤ 1) :
    digit m (x*s) j = x*digit m s j := by
  induction j generalizing s with
  | zero =>
    have h := small 0 (by omega); rw [digit_zero] at h ⊢; rw [digit_zero,Nat.mul_mod,Nat.mod_eq_of_lt hx]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with e|e <;> simp [e,Nat.mod_eq_of_lt hx]
  | succ j ih =>
    have h := small 0 (by omega); rw [digit_zero] at h
    have little : x*(s%(2^m)) < (2^m) := by rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with e|e <;> simp [e,hx]
    have parted : x*s = x*(s%(2^m))+(2^m)*(x*(s/(2^m))) := by
      calc x*s = x*(s%(2^m)+(2^m)*(s/(2^m))) := congrArg (x*·) (Nat.mod_add_div _ _).symm
           _ = _ := by ring
    have divi : x*s/(2^m) = x*(s/(2^m)) := by rw [parted,Nat.add_mul_div_left _ _ (Nat.two_pow_pos m : 0<(2^m)),Nat.div_eq_of_lt little,Nat.zero_add]
    rw [digit_succ,digit_succ,divi]; exact ih _ fun k hk => by rw [← digit_succ]; exact small _ (by omega)

def cut (m w : Nat) := w &&& ((1 <<< m)-1)
theorem cut_small (m w : Nat) : cut m w < 2^m := by
  unfold cut
  rw [Nat.one_shiftLeft]
  exact Nat.and_le_right.trans_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide))

theorem digitPack {m g : Nat} (f : Nat → Nat) (hs : List Nat) (size : Balanced.count hs=g)
    (bound : ∀ j<g, f j<2^m) (j : Fin g) :
    digit m (Balanced.packF f m hs) j.val=f j.val := by
  rw [Balanced.pack_ok _ _ _ _ size]
  let f' := fun i => if i<g then f i else 0
  have ok (i) : f' i < 2^m := by
    dsimp only [f'];split
    · apply bound;assumption
    · exact Nat.two_pow_pos _
  have agrees (a b : Nat → Nat) (k : Nat) (h : ∀ i<k,a i=b i) : fields a m k=fields b m k := by
    induction k generalizing a b with
    | zero => rfl
    | succ k ih =>
      rw [fields,fields,h 0 (by omega),ih (fun i => a (i+1)) (fun i => b (i+1))
        (fun i hi => h (i+1) (by omega))]
  rw [agrees f f' g (fun i hi=> by simp [f',hi])]
  apply Nat.eq_of_testBit_eq
  intro l
  by_cases hl : l<m
  · simp only [digit,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
      decide_eq_true hl,Bool.and_true,fieldsBit f' m ok g j.val l j.isLt hl]
    simp [f',j.isLt]
  · have z := Nat.testBit_lt_two_pow ((bound j.val j.isLt).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : m≤l)))
    simp [digit,Nat.testBit_and,Nat.testBit_two_pow_sub_one,hl,z]

/-- The proposed coefficients need not be trusted. Each isolated digit
is zero or one copy of the indicated vector. -/
theorem inSpan {m g : Nat} (marks : ∀ j : Fin g, digit m (marker m g) j.val = 1)
    {E : Type} [AddCommGroup E] [Module F E] (W : Submodule F E)
    (r : Nat → E) (add : ∀ x y, r (x ^^^ y) = r x+r y) (zero : r 0=0)
    (coeff val : Nat → Nat) (n : Nat) (j : Fin g)
    (h : ∀ k<n, r (cut m (val k))∈W) :
    r (digit m (acc m g coeff val n) j.val) ∈ W := by
  induction n with
  | zero => simpa [acc,digit,zero] using W.zero_mem
  | succ k ih =>
    rw [acc,digit_xor,add]
    apply W.add_mem (ih fun i hi => h i (by omega))
    have small (l : Nat) (hl : l≤j.val) : digit m (sel m g (coeff k)) l ≤ 1 := by
      rw [sel,digit_and,marks ⟨l,by omega⟩]
      exact Nat.and_le_right
    rw [term]
    split
    · simpa [digit,zero] using W.zero_mem
    · change r (digit m (cut m (val k) * sel m g (coeff k)) j.val)∈W
      rw [isolated _ (cut_small m (val k)) _ _ small]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (small _ le_rfl) with e|e
      · rw [e,Nat.mul_zero,zero];exact W.zero_mem
      · rw [e,Nat.mul_one];exact h _ (by omega)

theorem pivot {g m off : ℕ} (l : List Nat) (a : ℕ) (length : Balanced.count l=g)
    (hg : off + g ≤ m) (h : ok m off l a = true) (j : Fin g) :
    (digit m a j.val &&& (2^(off+j.val+1)-1)) = 1 <<< (off+j.val) := by
  have e := congrArg (fun w => digit m w j.val) (beq_iff_eq.mp h)
  have lb (q) (hq : q<g) : (1 <<< (off+q+1))-1 < 2^m := by
    rw [Nat.one_shiftLeft]
    exact (Nat.sub_lt (Nat.two_pow_pos _) (by decide : 0<1)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  have db (q) (hq : q<g) : 1 <<< (off+q) < 2^m := by
    rw [Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  change digit m (a &&& mask m off l) j.val=digit m (diag m off l) j.val at e
  rw [digit_and,mask,diag,digitPack _ _ length lb j,digitPack _ _ length db j,
    Nat.one_shiftLeft (off+j.val+1)] at e
  exact e

def observed {n : ℕ} (w : ℕ) : Fin n → F := fun j => scalar (w.testBit j.val)
theorem obsXor {n} (x y) : observed (n:=n) (x ^^^ y)=observed x+observed y := by
  funext i;simp only [observed,Pi.add_apply,Nat.testBit_xor,sxor]
theorem obsZero {n} : observed (n:=n) 0=0 := by funext i;simp [observed,scalar]
theorem obsCut {n m : ℕ} (ge : n≤m) (w : Nat) : observed (n:=n) (cut m w)=observed w := by
  funext i
  rw [observed,cut,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
    decide_eq_true (by omega : i.val<m),Bool.and_true];rfl

theorem triangular {n : Nat} (v : Fin n → Nat) (ok : ∀ i,v i &&& (2^(i.val+1)-1)=1 <<< i.val)
 (W : Submodule F (Fin n → F)) (mem : ∀ i,observed (v i)∈W) : W=⊤ := by
  classical
  have pivot (i j : Fin n) (le : j ≤ i) : observed (v i) j=if i=j then 1 else 0 := by
    have e : (v i &&& _).testBit j.val=(1 <<< i.val).testBit j.val := congrArg (fun z : Nat => z.testBit j.val) (ok i)
    rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true (by omega : j.val < i.val+1),Bool.and_true,Nat.one_shiftLeft,Nat.testBit_two_pow] at e
    simp [observed,scalar,e,Fin.ext_iff]
  let axis (i j : Fin n) : F := if i=j then 1 else 0
  have expand (u : (Fin n → F)) : (∑ j, u j • axis j)=u := by funext j; simp [axis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have units (i : Fin n) : axis i ∈ W := by
    induction h : n-i.val using Nat.strong_induction_on generalizing i with
    | ind len ih =>
      let u : Fin n → F := observed (v i)
      have rest : (∑ j ∈ Finset.univ.erase i, u j • axis j)∈W := by
        apply W.sum_mem; intro j hj
        have ne := Finset.ne_of_mem_erase hj
        by_cases lt : i<j
        · exact W.smul_mem _ (ih _ (by omega : n-j.val<len) j rfl)
        · have e : u j=0 := by simpa [Ne.symm ne] using pivot i j (le_of_not_gt lt)
          simp [e]
      have e := Finset.sum_erase_add _ (fun j => u j • axis j) (Finset.mem_univ i)
      rw [expand,show u i=1 by simpa using pivot i i le_rfl,one_smul] at e
      have sub : axis i=u-∑ j ∈ Finset.univ.erase i, u j • axis j := eq_sub_of_add_eq (by rwa [add_comm])
      rw [sub]; exact W.sub_mem (mem i) rest
  apply top_unique; intro u _
  rw [← expand u]; exact W.sum_mem fun i _ => W.smul_mem _ (units i)
end Trial
end

-- RankProof
section
set_option maxRecDepth 131072
set_option exponentiation.threshold 16320

namespace Trial
open Bound24 Window Module

abbrev Top := Fin 1600 → F
theorem marksU (j : Fin 320) : digit 1600 (marker 1600 320) j.val = 1 := by
  exact (by decide +kernel : ∀ i : Fin 320,digit 1600 (marker 1600 320) i.val = 1) j
def frontRow (i : Fin 1600) := digit 1600 (u (i.val/320)) (i.val%320)
theorem frontSpans (W : Submodule F Top) (h : ∀ i : Fin 1600,observed (sample i.val)∈W) :
    W=⊤ := by
  apply triangular frontRow
  · intro i
    let b : Fin 5 := ⟨i.val/320,by omega⟩
    let j : Fin 320 := ⟨i.val%320,by omega⟩
    have e := pivot [8,6] (u b.val) (off:=320*b.val) (m:=1600) (g:=320)
      rfl (by omega) (U b) j
    rw [show 320*b.val+j.val=i.val from Nat.div_add_mod _ _] at e
    exact e
  · intro i
    exact inSpan marksU W observed obsXor obsZero _ sample 1600 ⟨i.val%320,by omega⟩
      (fun k hk=>by rw [obsCut le_rfl];exact h ⟨k,hk⟩)

def matrix : Top →ₗ[F] Top where
  toFun x := ∑ i, x i • observed (sample i.val)
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum,mul_smul]

theorem invertible : Function.Injective matrix := by
  let W := LinearMap.range matrix
  have h (i : Fin 1600) : observed (n:=1600) (sample i.val) ∈ W := by
    refine ⟨fun j=>if j=i then 1 else 0,?_⟩
    simp [matrix]
  have top := frontSpans W h
  exact Finite.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp top)
end Trial
end

-- Link
section
set_option maxRecDepth 131072
set_option exponentiation.threshold 16384
namespace Slabs
open WireGrid FullCube MomentComposition
def dest (j : Nat) := routeIndex finalRoutes j
def src (j : Nat) := routeIndex shortRoutes (dest j % 457)
end Slabs

namespace Window
open FullCube FullCube.BooleanDegree MomentComposition WireGrid Bound24 Finset
open Trial (observed)

/-- Follow the wired route backwards. The resulting mask determines
the support. We verify that mask itself, independently of its generator. -/
def support (m : Nat) : Cube26 := univ.filter (fun i : Fin 26 => m.testBit i.val)
def address (p : Nat) := routeIndex lowRoutes (p%16)+8192*(p/16)
def regular (p : Nat) :=
  decide (p/16 < 8192 ∧ routeIndex lowRoutes (p%16) < 8192)
def large (m : Nat) :=
  decide (m < 67108864 ∧ 23 ≤ ((List.finRange 26).filter (fun i => m.testBit i.val)).length)
open Slabs (dest src)
def headPos (j : Nat) := 16*(128*(dest j/457)+Slabs.src j/16)+Slabs.src j%16
def headSet (j : Nat) := support (address (headPos j))
def checkHead (j : Nat) := regular (headPos j) && large (address (headPos j)) &&
  decide (dest j/457<64 ∧ Slabs.src j/16<128)
set_option maxHeartbeats 0 in
theorem heads (b : Fin 100) : ∀ j : Fin 16, checkHead (16*b.val+j.val)=true := by
  fin_cases b <;> decide +kernel
theorem head_ok (j : Fin 1600) : checkHead j.val=true := by
  simpa only [Nat.div_add_mod] using heads ⟨j.val/16,by omega⟩ ⟨j.val%16,by omega⟩
theorem numLt (x : Cube26) : number x < 67108864 := by
  have h : number x ≤ number (univ : Cube26) :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ x) (by simp)
  exact h.trans_lt (by decide +kernel)

theorem number_support {m : Nat} (mlt : m<67108864) : number (support m)=m := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k<26
  · let i : Fin 26 := ⟨k,hk⟩
    have e := indexBit (support m) i
    simp only [support,Finset.mem_filter,Finset.mem_univ,true_and] at e
    exact Bool.eq_iff_iff.mpr e
  · have bound : 2^26 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((numLt _).trans_le bound),
        Nat.testBit_lt_two_pow (mlt.trans_le bound)]

theorem support_large {m : Nat} (h : large m=true) : 22 < (support m).card := by
  have ge := (of_decide_eq_true h).2
  let xs := (List.finRange 26).filter (fun i => m.testBit i.val)
  have eq : xs.toFinset = support m := by ext; simp [xs,support]
  rw [←eq, List.toFinset_card_of_nodup ((List.nodup_finRange 26).filter _)]
  exact ge

def Y (i : Fin 1600) (x : Cube26) := bitsZ (keccakF (Direct24.state x)) i

variable (store : Nat → List Nat) (cached : ∀ t<8192, store t=ParallelStream.compress t)
include cached in
theorem readAddress (i : Fin 1600) {p : Nat} (h : regular p=true) :
    scalar ((ParallelStream.moments store i).testBit p) =
      mixedCoefficient (support (address p)) (Y i) := by
  obtain ⟨a,b⟩ := of_decide_eq_true h
  let s := support (address p)
  have e : number s=address p := number_support (by unfold address;omega)
  have low : lowPart s = routeIndex lowRoutes (p%16) := by
    rw [lowPart,e,address,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b]
  have high : highPart s=p/16 := by
    rw [highPart,e,address,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt b,zero_add]
  have r := ParallelStream.read_moment _ cached i s (p%16)
    (by omega) (by omega) low.symm
  rw [high,Nat.div_add_mod] at r
  exact r

def Matches := ∀ i j : Fin 1600, (sample i.val).testBit j.val =
  (ParallelStream.moments ParallelStream.compress i).testBit (headPos j.val)

theorem head_read (sample_ok : Matches) (i : Fin 1600) (j : Fin 1600) :
    observed (sample i.val) j = mixedCoefficient (headSet j.val) (Y i) := by
  rw [observed,sample_ok]
  exact readAddress _ (fun _ _ => rfl) i
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (head_ok j)).1).1
end Window
end

-- Conditional
section
set_option maxRecDepth 131072
namespace Window
open FullCube FullCube.BooleanDegree MomentComposition Module SaturatedDegree Finset
abbrev A := low 26 1

def probe : Values →ₗ[F] Trial.Top :=
  LinearMap.pi fun j : Fin 1600 => mixedCoefficient (headSet j.val)
theorem probe_zero {f : Values} (hf : f ∈ low 26 22) : probe f=0 := by
  funext j
  exact mixedCoefficient_kills (headSet j.val)
      (support_large (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (head_ok j)).1).2) hf

theorem separation (hits : Matches) (b : Fin 1600 → F)
    (hf : component Y b ∈ low 26 22) : b=0 := by
  have test (i : Fin 1600) : probe (Y i)=Trial.observed (sample i.val) := by
    funext j
    exact (head_read hits i j).symm
  apply Trial.invertible
  rw [map_zero]
  have e := probe_zero hf
  simp only [component,LinearMap.coe_mk,AddHom.coe_mk] at e
  simp only [map_sum,map_smul,test] at e
  simp only [Trial.matrix,LinearMap.coe_mk,AddHom.coe_mk]
  exact e

theorem forget 
    {m : ℕ} {f : Values} (t : WeightedPrefix.Tier A m f) : f∈low 26 m := by
  induction t with
  | zero d => exact (low 26 d).zero_mem
  | one => exact one _ _
  | weaken t e ih => exact mono e ih
  | add _ _ ih g => exact (low _ _).add_mem ih g
  | @light d a u ha _ ih => rw [Nat.add_comm];exact product ha ih

theorem hard (hits : Matches) (k : Nat) (g : Nat → Values)
    (gates : ∀ i<k, ∃ a b, Wire A g i a ∧ Wire A g i b ∧ g i=a*b)
    (out : ∀ i, Wire A g k (Y i)) : 1621≤k := by
  by_contra! h
  let z := fun i => if i<k then g i else 0
  have equal (i : Nat) (hi : i<k) : z i=g i := if_pos hi
  have push (m : Nat) (hm : m≤k) {u : Values} (hu : Wire A g m u) : Wire A z m u := by
    apply hu _ (fun _ ha=>wireBase _ _ ha _) _ (fun _ _=>wireAdd _ _)
    intro i hi;rw [←equal i (by omega)];exact wireGate _ _ hi
  obtain ⟨b,hn,cheap⟩ := cheap_component A z (m:=21) Y
    (fun i=>push k le_rfl (out i)) (by omega)
  have first (i : Nat) (_ : i<21) : ∃ a b, Wire A z i a ∧ Wire A z i b ∧ z i=a*b := by
    by_cases hi : i<k
    · obtain ⟨a,b,ha,hb,hg⟩ := gates i hi
      exact ⟨a,b,push _ hi.le ha,push _ hi.le hb,(equal i hi).trans hg⟩
    · exact ⟨0,0,wireBase _ _ A.zero_mem _,wireBase _ _ A.zero_mem _,by simp [z,hi]⟩
  have t := WeightedPrefix.flag A z 21 first cheap
  exact hn (separation hits b (forget t))
end Window
end

-- Adapt
section
set_option maxRecDepth 4096
namespace Official
open EthLib.Cryptography.Hash.Keccak
-- The round correspondence adapts Part A of PR 404.
private def laneOf (A : State) (i : Fin 25) : UInt64 :=
  match i.val with
  | 0 => A.a0 | 1 => A.a1 | 2 => A.a2 | 3 => A.a3 | 4 => A.a4
  | 5 => A.a5 | 6 => A.a6 | 7 => A.a7 | 8 => A.a8 | 9 => A.a9
  | 10 => A.a10 | 11 => A.a11 | 12 => A.a12 | 13 => A.a13 | 14 => A.a14
  | 15 => A.a15 | 16 => A.a16 | 17 => A.a17 | 18 => A.a18 | 19 => A.a19
  | 20 => A.a20 | 21 => A.a21 | 22 => A.a22 | 23 => A.a23 | _ => A.a24

private def toB (A : State) : Bound24.State := Vector.ofFn fun i => (laneOf A i).toBitVec

private theorem rmRot : (List.range 64).all (fun n => n == 0 ||
    ((((UInt64.ofNat n).toBitVec % 64).toNat == n) &&
     (((64 - UInt64.ofNat n).toBitVec % 64).toNat == 64 - n))) = true := by decide

private theorem rotl_toBitVec (u : UInt64) (n : Nat) (hn : n < 64) :
    (rotl u (UInt64.ofNat n)).toBitVec = u.toBitVec.rotateLeft n := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  unfold rotl
  rw [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft', BitVec.ushiftRight_eq',
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hn]
  by_cases h0 : n = 0
  · subst h0
    have z0 : ((UInt64.ofNat 0).toBitVec % 64).toNat = 0 := by decide
    have z64 : ((64 - UInt64.ofNat 0 : UInt64).toBitVec % 64).toNat = 0 := by decide
    rw [z0, z64]
    simp [hz]
  · have hm := List.all_eq_true.mp rmRot n (List.mem_range.mpr hn)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, h0, false_or] at hm
    rw [hm.1, hm.2, decide_eq_true hz, Bool.true_and]
    by_cases d : z < n
    · simp [d]
    · have hge : 64 ≤ 64 - n + z := by omega
      simp [d, BitVec.getLsbD_of_ge _ _ hge]

private theorem toB_idx (A : State) (i : Nat) (hi : i < 25) :
    (toB A)[i] = (laneOf A ⟨i, hi⟩).toBitVec := by simp [toB]

private theorem toB_fin (A : State) (i : Fin 25) :
    (toB A)[i] = (laneOf A i).toBitVec := by simp [toB]

private theorem vec25_ext {u v : Bound24.State} (h : ∀ j : Fin 25, u[j.val] = v[j.val]) : u = v :=
  Vector.ext fun i hi => h ⟨i, hi⟩

private theorem ln_toB (A : State) (x y : Nat) :
    Bound24.ln (toB A) x y =
      (laneOf A ⟨(x % 5 + 5 * (y % 5)) % 25, Nat.mod_lt _ (by decide)⟩).toBitVec := by
  unfold Bound24.ln
  exact toB_idx A _ _

private def colL (A : State) (x : Nat) : UInt64 :=
  match x % 5 with
  | 0 => A.a0 ^^^ A.a5 ^^^ A.a10 ^^^ A.a15 ^^^ A.a20
  | 1 => A.a1 ^^^ A.a6 ^^^ A.a11 ^^^ A.a16 ^^^ A.a21
  | 2 => A.a2 ^^^ A.a7 ^^^ A.a12 ^^^ A.a17 ^^^ A.a22
  | 3 => A.a3 ^^^ A.a8 ^^^ A.a13 ^^^ A.a18 ^^^ A.a23
  | _ => A.a4 ^^^ A.a9 ^^^ A.a14 ^^^ A.a19 ^^^ A.a24

private theorem toB_col (A : State) (x : Nat) :
    Bound24.col (toB A) x = (colL A x).toBitVec := by
  unfold Bound24.col Bound24.lx
  rw [ln_toB, ln_toB, ln_toB, ln_toB, ln_toB]
  refine (fun (k : Fin 5) (hk : x % 5 = k.val) => ?_) ⟨x % 5, Nat.mod_lt _ (by decide)⟩ rfl
  unfold colL
  rw [hk]
  fin_cases k <;> simp [laneOf, UInt64.toBitVec_xor]

private theorem toB_theta (A : State) : toB (theta A) = Bound24.theta (toB A) := by
  apply vec25_ext
  intro j
  rw [toB_idx (theta A) j.val j.isLt]
  unfold Bound24.theta
  simp only [Vector.getElem_ofFn]
  change _ = Bound24.lx (Bound24.lx (toB A)[j] (Bound24.col (toB A) (j.val + 4)))
    ((Bound24.col (toB A) (j.val + 1)).rotateLeft 1)
  rw [toB_fin, toB_col, toB_col, ← rotl_toBitVec _ 1 (by decide)]
  fin_cases j <;> simp [Bound24.lx, theta, colL, laneOf, BitVec.xor_assoc]

private theorem toB_rhoPi (A : State) : toB (pi (rho A)) = Bound24.rhoPi (toB A) := by
  apply vec25_ext
  intro j
  rw [toB_idx _ j.val j.isLt]
  unfold Bound24.rhoPi
  simp only [Vector.getElem_ofFn]
  rw [ln_toB]
  fin_cases j <;>
    · dsimp [laneOf, pi, rho, Bound24.rhoOff]
      exact rotl_toBitVec _ _ (by decide)

private theorem toB_chi (A : State) : toB (chi A) = Bound24.chi (toB A) := by
  apply vec25_ext
  intro j
  rw [toB_idx _ j.val j.isLt]
  unfold Bound24.chi Bound24.lx
  simp only [Vector.getElem_ofFn]
  change _ = (toB A)[j] ^^^ (~~~Bound24.ln (toB A) (j.val + 1) (j.val / 5) &&&
    Bound24.ln (toB A) (j.val + 2) (j.val / 5))
  rw [toB_fin, ln_toB, ln_toB]
  fin_cases j <;> simp [laneOf, chi]

private theorem toB_iota (ir : Fin ROUNDS) (A : State) :
    toB (iota ir A) = Bound24.iota (RC[ir]).toBitVec (toB A) := by
  apply vec25_ext
  intro j
  unfold Bound24.iota
  rw [toB_idx _ j.val j.isLt, Vector.getElem_set (Nat.zero_lt_succ 24) j.isLt]
  by_cases h0 : j.val = 0
  · have hj : j = 0 := Fin.ext h0
    subst hj
    simp [Bound24.lx, toB_idx, laneOf, iota, UInt64.toBitVec_xor]
  · simp only [show ¬(0 = j.val) from fun h => h0 h.symm, ↓reduceIte, toB_idx]
    fin_cases j <;> simp_all [laneOf, iota]

private theorem toB_round (ir : Fin ROUNDS) (A : State) :
    toB (round ir A) = Bound24.round (RC[ir]).toBitVec (toB A) := by
  unfold round Bound24.round
  rw [toB_iota, toB_chi, toB_rhoPi, toB_theta]

private theorem toB_foldl (is : List (Fin ROUNDS)) (S : State) :
    toB (is.foldl (fun s i => round i s) S) =
      (is.map fun i => (RC[i]).toBitVec).foldl (fun s c => Bound24.round c s) (toB S) := by
  induction is generalizing S with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih, toB_round]

theorem perm (S : State) : toB (keccakF S) = Bound24.keccakF (toB S) := by
  rw [keccakF_eq_rounds,rounds,List.drop_zero,List.take_of_length_le (by simp),
    toB_foldl]
  have h : (List.finRange ROUNDS).map (fun i : Fin ROUNDS => (RC[i]).toBitVec) = Bound24.RC := by decide +kernel
  rw [h]
  rfl

theorem bit (A : State) (i : Fin 1600) :
    Bound24.scalar (A.bit i) = Bound24.bitsZ (toB A) i := by
  have eq (j : Fin 25) : A.get j=laneOf A j := by fin_cases j <;> rfl
  rw [State.bit,eq,Bound24.bitsZ,Bound24.bit,toB_idx]
  rfl
def input (x : MomentComposition.Cube26) :=
  State.ofFn fun j => UInt64.ofBitVec ((Direct24.state x)[j])
theorem input_ok (x) : toB (input x) = Direct24.state x := by
  apply vec25_ext
  intro j
  rw [toB_idx]
  have e (A : State) (j : Fin 25) : laneOf A j=A.get j := by fin_cases j <;> rfl
  rw [e,input,State.get_ofFn]
  rfl

theorem read_output (x) (i : Fin 1600) :
    Bound24.scalar ((keccakF (input x)).bit i) = Window.Y i x := by
  rw [bit,perm,input_ok]; rfl

open Bound24 (zeroWire bitOf scalar unpack)
open FullCube FullCube.BooleanDegree
theorem inputAffine (i : Fin 1600) :
    (fun x => scalar ((input x).bit i)) ∈ Window.A := by
  have q : (fun x => scalar ((input x).bit i)) = (fun x => Direct24.point x i) := by
    funext x;rw [bit,input_ok];rfl
  rw [q]
  have e (x : Cube 26) := Direct24.inputBit x (Bound24.laneOf i) (bitOf i)
  simp only [zeroWire,unpack] at e
  simp_rw [e]; split
  · rename_i h; let z : Fin 26 := ⟨(bitOf i).val,h.2⟩
    have eq : (fun x : Cube 26 => scalar ((number x).testBit z.val))=mon {z} := by
      funext x; simp [scalar,mon,indexBit]
    exact eq.symm ▸ basis (a:={z}) (d:=1) (by simp)
  · split; exact one 26 1; exact (low 26 1).zero_mem
end Official
end

-- FromMatrix
section
set_option maxRecDepth 2000
namespace Official
open SaturatedDegree MomentComposition FullCube.BooleanDegree
open Bound24 (scalar sxor sand)
open Window (A)
variable {g : Nat}
abbrev Signals (g : ℕ) := Cube26 → Fin (1600+g) → Bool
def trace (w : Signals g) (n : Nat) : Values :=
  if h : n<g then fun x => scalar (w x ⟨1600+n,by omega⟩) else 0

def output (w : Signals g) (v : Fin (1600+g) → Bool) (start : Bool) (x : Cube26) :=
  scalar ((List.finRange (1600+g)).foldl (fun s i => xor s (v i && w x i)) start)

theorem linear_read (w : Signals g)
    (base : ∀ x (i : Fin (1600+g)) (h : i.val<1600), w x i=(input x).bit ⟨i.val,h⟩)
    (k : Nat) (v : Fin (1600+g) → Bool)
    (early : ∀ i, v i=true → i.val < 1600+k) (start : Bool) :
    Wire A (trace w) k (output w v start) := by
  have single (i : Fin (1600+g)) (hi : v i=true) :
      Wire A (trace w) k (fun x=>scalar (w x i)) := by
    by_cases h : i.val<1600
    · simp_rw [base _ i h]
      exact wireBase _ _ (inputAffine _) _
    · let j := i.val-1600
      have fit : j<g := by unfold j;omega
      have eq : trace w j=(fun x=>scalar (w x i)) := by
        rw [trace,dif_pos fit]
        funext x
        rw [show (⟨1600+j,by omega⟩ : Fin (1600+g))=i from Fin.ext (by change 1600 + (i.val-1600) = i.val;omega)]
      rw [←eq]
      exact wireGate _ _ (by have := early i hi;unfold j;omega)
  unfold output
  generalize List.finRange (1600+g) = l
  induction l using List.reverseRecOn with
  | nil =>
    apply wireBase
    cases start
    · exact A.zero_mem
    · exact one 26 1
  | append_singleton l i ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,sxor]
    cases e : v i
    · simpa [show scalar false=0 by rfl] using ih
    · simp only [Bool.true_and]
      exact wireAdd _ _ ih (single i e)
end Official

open SaturatedDegree MomentComposition Official
open Bound24 (scalar sand)

open EthLib.Cryptography.Hash.Keccak

theorem sufficient (hits : Window.Matches)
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
  classical
  choose w hw ho using fun x => hcirc (input x)
  have base (x) (i : Fin (1600+g)) (h : i.val<1600) := (hw x i).1 h
  apply Window.hard hits g (trace w)
  · intro i hi
    let p : Fin g := ⟨i,hi⟩
    let earlier (r : Fin (1600+g)→Bool) (j : Fin (1600+g)) :=
      decide (j.val<1600+i) && r j
    have fit (r : Fin (1600+g)→Bool) (j : Fin (1600+g)) (h : earlier r j=true) :
        j.val<1600+i := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    refine ⟨_,_,linear_read w base i _ (fit (a p)) (a0 p),
      linear_read w base i _ (fit (b p)) (b0 p),?_⟩
    funext x
    rw [trace,dif_pos hi,(hw x _).2 p rfl,sand]
    rfl
  · intro i
    have e : Window.Y i = output w (c i) (c0 i) := by
      funext x
      rw [output,ho x i,read_output]
    rw [e]
    exact linear_read w base g _ (fun j _=>j.isLt) _
end

-- Remap
section
set_option maxRecDepth 131072

namespace Slabs
open WireGrid FullCube MomentComposition ParallelStream
theorem route (j : Fin 1600) : dest j.val/457<64 ∧ src j.val/16<128 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Window.head_ok j)).2

theorem narrow (rs n w) : select rs n w < 2^n := by
  unfold select
  rw [Nat.one_shiftLeft]
  exact Nat.and_le_right.trans_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide : 0<1))

def panels (store : Store) (a : Nat) (i : Fin 1600) :=
  slab (fun u=>store (128*a+u)) i

theorem panel (store : Store) (a : Nat) (i : Fin 1600) (j : Fin 1600) :
    (panels store a i).testBit (dest j.val%457) =
      (highProjection lower (fun t => piece (store t) i)
        (128*a+src j.val/16)).testBit (src j.val%16) := by
  obtain ⟨_,h⟩ := route j
  unfold panels slab
  dsimp only
  rw [readSelect _ _ _ _ (Nat.mod_lt _ (by decide))]
  have e := readBlock (fun t => piece (store t) i) (fun _=>piece_bound _ _)
    a (List.finRange 7) h (Nat.mod_lt (src j.val) (by decide : 0<16))
  rw [Nat.div_add_mod] at e
  exact e

theorem allBits (store : Store) (i : Fin 1600) (f : Nat → Nat)
    (fit : ∀ a<64, f a=panels store a i) (bound : ∀ a, f a < 2^457) (j : Fin 1600) :
    (result f).testBit j.val=(moments store i).testBit (Window.headPos j.val) := by
  obtain ⟨ha,hr⟩ := route j
  let z := fun t => piece (store t) i
  let t := 128*(dest j.val/457)+src j.val/16
  let b := src j.val%16
  have N : t<8192 := by unfold t;omega
  have e := readPanel (highProjection lower z) f bound hr
    (Nat.mod_lt (dest j.val) (by decide : 0<457)) (b:=b)
    (fun a h=>by rw [fit a h];exact panel store a i j) (List.finRange 6) ha
  rw [Nat.div_add_mod] at e
  have r : (moments store i).testBit (16*t+b)=
      (highProjection (List.finRange 13) z t).testBit b :=
    PackedHigh.readProjection _ z (fun _ =>piece_bound _ _) ⟨t,N⟩ ⟨b,Nat.mod_lt _ (by decide)⟩
  unfold result
  dsimp only
  rw [readSelect _ _ _ _ j.isLt]
  change _=(moments store i).testBit (Window.headPos j.val)
  exact e.trans ((shuffle z t b N).trans r.symm)

end Slabs
end

-- Stitch
section
set_option maxRecDepth 131072
set_option exponentiation.threshold 16384
namespace Slabs
open FullCube MomentComposition ParallelStream

theorem congrFields (f g : Nat → Nat) (d w : Nat) (same : ∀ t<d, f t=g t) :
    fields f w d=fields g w d := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih =>
    rw [fields,fields,same 0 (by omega)]
    rw [ih (fun t=>f (t+1)) (fun t=>g (t+1)) (fun t ht=>same (t+1) (by omega))]

theorem congrSlab (f g : Store) (same : ∀ t<128, f t=g t) (i : Fin 1600) :
    slab f i=slab g i := by
  have e : gather 16 7 (fun u=>piece (f u) i)=gather 16 7 (fun u=>piece (g u) i) := by
    simp only [gather,Balanced.subtree_ok,Balanced.rangeF,Nat.zero_add]
    apply congrFields
    intro t ht
    rw [same t ht]
  simp only [slab,e]

def Good (p n : Nat) (data : Data) : Prop :=
  ∀ a<n, ∀ i : Fin 1600, data a i.val=panels compress (p+a) i

theorem fromBlock {p : Nat} {store : Store} {row : Nat → Nat}
    (valid : Valid (128*p) 128 store) (fits : Fits store row 0 1600) :
    Good p 1 (fun _=>row) := by
  intro a ha i
  rw [show a=0 by omega,Nat.add_zero]
  have same := fits i
  simp only [Nat.zero_add,dif_pos i.isLt] at same
  exact same.symm.trans (congrSlab _ _ valid i)

theorem glue {p n : Nat} {l r : Data} (lhs : Good p n l) (rhs : Good (p+n) n r) :
    Good p (n+n) (combine n l r) := by
  intro a ha i
  rw [combine]
  split
  · exact lhs _ (by omega) _
  · rw [rhs _ (by omega),show p+n+(a-n)=p+a by omega]

def EndCheck (d : Data) (a w : Nat) :=
  ∀ j : Fin w, Window.sample (a+j.val)=finalRead d (a+j.val)

theorem append {d : Data} {a w u : Nat}
    (lo : EndCheck d a w) (hi : EndCheck d (a+w) u) : EndCheck d a (w+u) := by
  intro j
  by_cases h : j.val < w
  · exact lo ⟨j.val,h⟩
  · have h' := hi ⟨j.val-w, by omega⟩
    simpa only [show a+w+(j.val-w)=a+j.val by omega] using h'

theorem finish (d : Data) (valid : Good 0 64 d) (h : EndCheck d 0 1600) : Window.Matches := by
  intro i j
  have hi : Window.sample i.val=finalRead d i.val := by simpa only [Nat.zero_add] using h i
  rw [hi,finalRead]
  refine allBits compress i _ ?_ ?_ j
  · intro a ha
    rw [if_pos ha,valid _ ha,Nat.zero_add]
  · intro a
    split
    · rename_i ha
      rw [valid _ ha]
      exact narrow _ _ _
    · exact Nat.two_pow_pos _
end Slabs
end

-- AllPanels
section
set_option maxRecDepth 131072
set_option exponentiation.threshold 16384
namespace Slabs
open ParallelStream
theorem good : Good 0 64 allData :=
  (@glue 0 32 _ _ (@glue 0 16 _ _ (@glue 0 8 _ _ (@glue 0 4 _ _ (@glue 0 2 _ _ (@glue 0 1 _ _ (@fromBlock 0 _ _ Dense.cert0 Dense.checked0) (@fromBlock 1 _ _ Dense.cert128 Dense.checked128)) (@glue 2 1 _ _ (@fromBlock 2 _ _ Dense.cert256 Dense.checked256) (@fromBlock 3 _ _ Dense.cert384 Dense.checked384))) (@glue 4 2 _ _ (@glue 4 1 _ _ (@fromBlock 4 _ _ Dense.cert512 Dense.checked512) (@fromBlock 5 _ _ Dense.cert640 Dense.checked640)) (@glue 6 1 _ _ (@fromBlock 6 _ _ Dense.cert768 Dense.checked768) (@fromBlock 7 _ _ Dense.cert896 Dense.checked896)))) (@glue 8 4 _ _ (@glue 8 2 _ _ (@glue 8 1 _ _ (@fromBlock 8 _ _ Dense.cert1024 Dense.checked1024) (@fromBlock 9 _ _ Dense.cert1152 Dense.checked1152)) (@glue 10 1 _ _ (@fromBlock 10 _ _ Dense.cert1280 Dense.checked1280) (@fromBlock 11 _ _ Dense.cert1408 Dense.checked1408))) (@glue 12 2 _ _ (@glue 12 1 _ _ (@fromBlock 12 _ _ Dense.cert1536 Dense.checked1536) (@fromBlock 13 _ _ Dense.cert1664 Dense.checked1664)) (@glue 14 1 _ _ (@fromBlock 14 _ _ Dense.cert1792 Dense.checked1792) (@fromBlock 15 _ _ Dense.cert1920 Dense.checked1920))))) (@glue 16 8 _ _ (@glue 16 4 _ _ (@glue 16 2 _ _ (@glue 16 1 _ _ (@fromBlock 16 _ _ Dense.cert2048 Dense.checked2048) (@fromBlock 17 _ _ Dense.cert2176 Dense.checked2176)) (@glue 18 1 _ _ (@fromBlock 18 _ _ Dense.cert2304 Dense.checked2304) (@fromBlock 19 _ _ Dense.cert2432 Dense.checked2432))) (@glue 20 2 _ _ (@glue 20 1 _ _ (@fromBlock 20 _ _ Dense.cert2560 Dense.checked2560) (@fromBlock 21 _ _ Dense.cert2688 Dense.checked2688)) (@glue 22 1 _ _ (@fromBlock 22 _ _ Dense.cert2816 Dense.checked2816) (@fromBlock 23 _ _ Dense.cert2944 Dense.checked2944)))) (@glue 24 4 _ _ (@glue 24 2 _ _ (@glue 24 1 _ _ (@fromBlock 24 _ _ Dense.cert3072 Dense.checked3072) (@fromBlock 25 _ _ Dense.cert3200 Dense.checked3200)) (@glue 26 1 _ _ (@fromBlock 26 _ _ Dense.cert3328 Dense.checked3328) (@fromBlock 27 _ _ Dense.cert3456 Dense.checked3456))) (@glue 28 2 _ _ (@glue 28 1 _ _ (@fromBlock 28 _ _ Dense.cert3584 Dense.checked3584) (@fromBlock 29 _ _ Dense.cert3712 Dense.checked3712)) (@glue 30 1 _ _ (@fromBlock 30 _ _ Dense.cert3840 Dense.checked3840) (@fromBlock 31 _ _ Dense.cert3968 Dense.checked3968)))))) (@glue 32 16 _ _ (@glue 32 8 _ _ (@glue 32 4 _ _ (@glue 32 2 _ _ (@glue 32 1 _ _ (@fromBlock 32 _ _ Dense.cert4096 Dense.checked4096) (@fromBlock 33 _ _ Dense.cert4224 Dense.checked4224)) (@glue 34 1 _ _ (@fromBlock 34 _ _ Dense.cert4352 Dense.checked4352) (@fromBlock 35 _ _ Dense.cert4480 Dense.checked4480))) (@glue 36 2 _ _ (@glue 36 1 _ _ (@fromBlock 36 _ _ Dense.cert4608 Dense.checked4608) (@fromBlock 37 _ _ Dense.cert4736 Dense.checked4736)) (@glue 38 1 _ _ (@fromBlock 38 _ _ Dense.cert4864 Dense.checked4864) (@fromBlock 39 _ _ Dense.cert4992 Dense.checked4992)))) (@glue 40 4 _ _ (@glue 40 2 _ _ (@glue 40 1 _ _ (@fromBlock 40 _ _ Dense.cert5120 Dense.checked5120) (@fromBlock 41 _ _ Dense.cert5248 Dense.checked5248)) (@glue 42 1 _ _ (@fromBlock 42 _ _ Dense.cert5376 Dense.checked5376) (@fromBlock 43 _ _ Dense.cert5504 Dense.checked5504))) (@glue 44 2 _ _ (@glue 44 1 _ _ (@fromBlock 44 _ _ Dense.cert5632 Dense.checked5632) (@fromBlock 45 _ _ Dense.cert5760 Dense.checked5760)) (@glue 46 1 _ _ (@fromBlock 46 _ _ Dense.cert5888 Dense.checked5888) (@fromBlock 47 _ _ Dense.cert6016 Dense.checked6016))))) (@glue 48 8 _ _ (@glue 48 4 _ _ (@glue 48 2 _ _ (@glue 48 1 _ _ (@fromBlock 48 _ _ Dense.cert6144 Dense.checked6144) (@fromBlock 49 _ _ Dense.cert6272 Dense.checked6272)) (@glue 50 1 _ _ (@fromBlock 50 _ _ Dense.cert6400 Dense.checked6400) (@fromBlock 51 _ _ Dense.cert6528 Dense.checked6528))) (@glue 52 2 _ _ (@glue 52 1 _ _ (@fromBlock 52 _ _ Dense.cert6656 Dense.checked6656) (@fromBlock 53 _ _ Dense.cert6784 Dense.checked6784)) (@glue 54 1 _ _ (@fromBlock 54 _ _ Dense.cert6912 Dense.checked6912) (@fromBlock 55 _ _ Dense.cert7040 Dense.checked7040)))) (@glue 56 4 _ _ (@glue 56 2 _ _ (@glue 56 1 _ _ (@fromBlock 56 _ _ Dense.cert7168 Dense.checked7168) (@fromBlock 57 _ _ Dense.cert7296 Dense.checked7296)) (@glue 58 1 _ _ (@fromBlock 58 _ _ Dense.cert7424 Dense.checked7424) (@fromBlock 59 _ _ Dense.cert7552 Dense.checked7552))) (@glue 60 2 _ _ (@glue 60 1 _ _ (@fromBlock 60 _ _ Dense.cert7680 Dense.checked7680) (@fromBlock 61 _ _ Dense.cert7808 Dense.checked7808)) (@glue 62 1 _ _ (@fromBlock 62 _ _ Dense.cert7936 Dense.checked7936) (@fromBlock 63 _ _ Dense.cert8064 Dense.checked8064)))))))
end Slabs
end

-- Compare
section
set_option maxRecDepth 131072
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384
namespace Slabs
open ParallelStream
def link (k a b : Nat) := Nat.lor a (Nat.shiftLeft b k)
def groupInputs (index offset : Nat) :=
  (link 14624 (link 7312 (link 3656 (link 1828 (link 914
    (link 457 (Stripe.answer (Dense.atPos0 index) offset) (Stripe.answer (Dense.atPos128 index) offset))
    (link 457 (Stripe.answer (Dense.atPos256 index) offset) (Stripe.answer (Dense.atPos384 index) offset))) (link 914
    (link 457 (Stripe.answer (Dense.atPos512 index) offset) (Stripe.answer (Dense.atPos640 index) offset))
    (link 457 (Stripe.answer (Dense.atPos768 index) offset) (Stripe.answer (Dense.atPos896 index) offset)))) (link 1828 (link 914
    (link 457 (Stripe.answer (Dense.atPos1024 index) offset) (Stripe.answer (Dense.atPos1152 index) offset))
    (link 457 (Stripe.answer (Dense.atPos1280 index) offset) (Stripe.answer (Dense.atPos1408 index) offset))) (link 914
    (link 457 (Stripe.answer (Dense.atPos1536 index) offset) (Stripe.answer (Dense.atPos1664 index) offset))
    (link 457 (Stripe.answer (Dense.atPos1792 index) offset) (Stripe.answer (Dense.atPos1920 index) offset))))) (link 3656 (link 1828 (link 914
    (link 457 (Stripe.answer (Dense.atPos2048 index) offset) (Stripe.answer (Dense.atPos2176 index) offset))
    (link 457 (Stripe.answer (Dense.atPos2304 index) offset) (Stripe.answer (Dense.atPos2432 index) offset))) (link 914
    (link 457 (Stripe.answer (Dense.atPos2560 index) offset) (Stripe.answer (Dense.atPos2688 index) offset))
    (link 457 (Stripe.answer (Dense.atPos2816 index) offset) (Stripe.answer (Dense.atPos2944 index) offset)))) (link 1828 (link 914
    (link 457 (Stripe.answer (Dense.atPos3072 index) offset) (Stripe.answer (Dense.atPos3200 index) offset))
    (link 457 (Stripe.answer (Dense.atPos3328 index) offset) (Stripe.answer (Dense.atPos3456 index) offset))) (link 914
    (link 457 (Stripe.answer (Dense.atPos3584 index) offset) (Stripe.answer (Dense.atPos3712 index) offset))
    (link 457 (Stripe.answer (Dense.atPos3840 index) offset) (Stripe.answer (Dense.atPos3968 index) offset)))))) (link 7312 (link 3656 (link 1828 (link 914
    (link 457 (Stripe.answer (Dense.atPos4096 index) offset) (Stripe.answer (Dense.atPos4224 index) offset))
    (link 457 (Stripe.answer (Dense.atPos4352 index) offset) (Stripe.answer (Dense.atPos4480 index) offset))) (link 914
    (link 457 (Stripe.answer (Dense.atPos4608 index) offset) (Stripe.answer (Dense.atPos4736 index) offset))
    (link 457 (Stripe.answer (Dense.atPos4864 index) offset) (Stripe.answer (Dense.atPos4992 index) offset)))) (link 1828 (link 914
    (link 457 (Stripe.answer (Dense.atPos5120 index) offset) (Stripe.answer (Dense.atPos5248 index) offset))
    (link 457 (Stripe.answer (Dense.atPos5376 index) offset) (Stripe.answer (Dense.atPos5504 index) offset))) (link 914
    (link 457 (Stripe.answer (Dense.atPos5632 index) offset) (Stripe.answer (Dense.atPos5760 index) offset))
    (link 457 (Stripe.answer (Dense.atPos5888 index) offset) (Stripe.answer (Dense.atPos6016 index) offset))))) (link 3656 (link 1828 (link 914
    (link 457 (Stripe.answer (Dense.atPos6144 index) offset) (Stripe.answer (Dense.atPos6272 index) offset))
    (link 457 (Stripe.answer (Dense.atPos6400 index) offset) (Stripe.answer (Dense.atPos6528 index) offset))) (link 914
    (link 457 (Stripe.answer (Dense.atPos6656 index) offset) (Stripe.answer (Dense.atPos6784 index) offset))
    (link 457 (Stripe.answer (Dense.atPos6912 index) offset) (Stripe.answer (Dense.atPos7040 index) offset)))) (link 1828 (link 914
    (link 457 (Stripe.answer (Dense.atPos7168 index) offset) (Stripe.answer (Dense.atPos7296 index) offset))
    (link 457 (Stripe.answer (Dense.atPos7424 index) offset) (Stripe.answer (Dense.atPos7552 index) offset))) (link 914
    (link 457 (Stripe.answer (Dense.atPos7680 index) offset) (Stripe.answer (Dense.atPos7808 index) offset))
    (link 457 (Stripe.answer (Dense.atPos7936 index) offset) (Stripe.answer (Dense.atPos8064 index) offset)))))))
def grouped (index offset : Nat) := select finalRoutes 1600 (quickStep 457 6 0 (quickStep 457 6 1 (quickStep 457 6 2 (quickStep 457 6 3 (quickStep 457 6 4 (quickStep 457 6 5 (groupInputs index offset)))))))
theorem read_eq (n : Nat) : finalRead allData n = grouped (n/16) (n%16) := by rfl
def PanelCheck (k : Nat) :=
  ∀ j : Fin 16, Window.sample (16*k+j.val) = grouped k j.val
theorem bridge {k : Nat} (a : PanelCheck k) : EndCheck allData (16*k) 16 := by
  intro j
  rw [read_eq,show (16*k+j.val)/16=k by omega,show (16*k+j.val)%16=j.val by omega]
  exact a j
theorem leaf0 : PanelCheck 0 := by unfold PanelCheck; decide +kernel
theorem leaf1 : PanelCheck 1 := by unfold PanelCheck; decide +kernel
theorem leaf2 : PanelCheck 2 := by unfold PanelCheck; decide +kernel
theorem leaf3 : PanelCheck 3 := by unfold PanelCheck; decide +kernel
theorem leaf4 : PanelCheck 4 := by unfold PanelCheck; decide +kernel
theorem leaf5 : PanelCheck 5 := by unfold PanelCheck; decide +kernel
theorem leaf6 : PanelCheck 6 := by unfold PanelCheck; decide +kernel
theorem leaf7 : PanelCheck 7 := by unfold PanelCheck; decide +kernel
theorem leaf8 : PanelCheck 8 := by unfold PanelCheck; decide +kernel
theorem leaf9 : PanelCheck 9 := by unfold PanelCheck; decide +kernel
theorem leaf10 : PanelCheck 10 := by unfold PanelCheck; decide +kernel
theorem leaf11 : PanelCheck 11 := by unfold PanelCheck; decide +kernel
theorem leaf12 : PanelCheck 12 := by unfold PanelCheck; decide +kernel
theorem leaf13 : PanelCheck 13 := by unfold PanelCheck; decide +kernel
theorem leaf14 : PanelCheck 14 := by unfold PanelCheck; decide +kernel
theorem leaf15 : PanelCheck 15 := by unfold PanelCheck; decide +kernel
theorem leaf16 : PanelCheck 16 := by unfold PanelCheck; decide +kernel
theorem leaf17 : PanelCheck 17 := by unfold PanelCheck; decide +kernel
theorem leaf18 : PanelCheck 18 := by unfold PanelCheck; decide +kernel
theorem leaf19 : PanelCheck 19 := by unfold PanelCheck; decide +kernel
theorem leaf20 : PanelCheck 20 := by unfold PanelCheck; decide +kernel
theorem leaf21 : PanelCheck 21 := by unfold PanelCheck; decide +kernel
theorem leaf22 : PanelCheck 22 := by unfold PanelCheck; decide +kernel
theorem leaf23 : PanelCheck 23 := by unfold PanelCheck; decide +kernel
theorem leaf24 : PanelCheck 24 := by unfold PanelCheck; decide +kernel
theorem leaf25 : PanelCheck 25 := by unfold PanelCheck; decide +kernel
theorem leaf26 : PanelCheck 26 := by unfold PanelCheck; decide +kernel
theorem leaf27 : PanelCheck 27 := by unfold PanelCheck; decide +kernel
theorem leaf28 : PanelCheck 28 := by unfold PanelCheck; decide +kernel
theorem leaf29 : PanelCheck 29 := by unfold PanelCheck; decide +kernel
theorem leaf30 : PanelCheck 30 := by unfold PanelCheck; decide +kernel
theorem leaf31 : PanelCheck 31 := by unfold PanelCheck; decide +kernel
theorem leaf32 : PanelCheck 32 := by unfold PanelCheck; decide +kernel
theorem leaf33 : PanelCheck 33 := by unfold PanelCheck; decide +kernel
theorem leaf34 : PanelCheck 34 := by unfold PanelCheck; decide +kernel
theorem leaf35 : PanelCheck 35 := by unfold PanelCheck; decide +kernel
theorem leaf36 : PanelCheck 36 := by unfold PanelCheck; decide +kernel
theorem leaf37 : PanelCheck 37 := by unfold PanelCheck; decide +kernel
theorem leaf38 : PanelCheck 38 := by unfold PanelCheck; decide +kernel
theorem leaf39 : PanelCheck 39 := by unfold PanelCheck; decide +kernel
theorem leaf40 : PanelCheck 40 := by unfold PanelCheck; decide +kernel
theorem leaf41 : PanelCheck 41 := by unfold PanelCheck; decide +kernel
theorem leaf42 : PanelCheck 42 := by unfold PanelCheck; decide +kernel
theorem leaf43 : PanelCheck 43 := by unfold PanelCheck; decide +kernel
theorem leaf44 : PanelCheck 44 := by unfold PanelCheck; decide +kernel
theorem leaf45 : PanelCheck 45 := by unfold PanelCheck; decide +kernel
theorem leaf46 : PanelCheck 46 := by unfold PanelCheck; decide +kernel
theorem leaf47 : PanelCheck 47 := by unfold PanelCheck; decide +kernel
theorem leaf48 : PanelCheck 48 := by unfold PanelCheck; decide +kernel
theorem leaf49 : PanelCheck 49 := by unfold PanelCheck; decide +kernel
theorem leaf50 : PanelCheck 50 := by unfold PanelCheck; decide +kernel
theorem leaf51 : PanelCheck 51 := by unfold PanelCheck; decide +kernel
theorem leaf52 : PanelCheck 52 := by unfold PanelCheck; decide +kernel
theorem leaf53 : PanelCheck 53 := by unfold PanelCheck; decide +kernel
theorem leaf54 : PanelCheck 54 := by unfold PanelCheck; decide +kernel
theorem leaf55 : PanelCheck 55 := by unfold PanelCheck; decide +kernel
theorem leaf56 : PanelCheck 56 := by unfold PanelCheck; decide +kernel
theorem leaf57 : PanelCheck 57 := by unfold PanelCheck; decide +kernel
theorem leaf58 : PanelCheck 58 := by unfold PanelCheck; decide +kernel
theorem leaf59 : PanelCheck 59 := by unfold PanelCheck; decide +kernel
theorem leaf60 : PanelCheck 60 := by unfold PanelCheck; decide +kernel
theorem leaf61 : PanelCheck 61 := by unfold PanelCheck; decide +kernel
theorem leaf62 : PanelCheck 62 := by unfold PanelCheck; decide +kernel
theorem leaf63 : PanelCheck 63 := by unfold PanelCheck; decide +kernel
theorem leaf64 : PanelCheck 64 := by unfold PanelCheck; decide +kernel
theorem leaf65 : PanelCheck 65 := by unfold PanelCheck; decide +kernel
theorem leaf66 : PanelCheck 66 := by unfold PanelCheck; decide +kernel
theorem leaf67 : PanelCheck 67 := by unfold PanelCheck; decide +kernel
theorem leaf68 : PanelCheck 68 := by unfold PanelCheck; decide +kernel
theorem leaf69 : PanelCheck 69 := by unfold PanelCheck; decide +kernel
theorem leaf70 : PanelCheck 70 := by unfold PanelCheck; decide +kernel
theorem leaf71 : PanelCheck 71 := by unfold PanelCheck; decide +kernel
theorem leaf72 : PanelCheck 72 := by unfold PanelCheck; decide +kernel
theorem leaf73 : PanelCheck 73 := by unfold PanelCheck; decide +kernel
theorem leaf74 : PanelCheck 74 := by unfold PanelCheck; decide +kernel
theorem leaf75 : PanelCheck 75 := by unfold PanelCheck; decide +kernel
theorem leaf76 : PanelCheck 76 := by unfold PanelCheck; decide +kernel
theorem leaf77 : PanelCheck 77 := by unfold PanelCheck; decide +kernel
theorem leaf78 : PanelCheck 78 := by unfold PanelCheck; decide +kernel
theorem leaf79 : PanelCheck 79 := by unfold PanelCheck; decide +kernel
theorem leaf80 : PanelCheck 80 := by unfold PanelCheck; decide +kernel
theorem leaf81 : PanelCheck 81 := by unfold PanelCheck; decide +kernel
theorem leaf82 : PanelCheck 82 := by unfold PanelCheck; decide +kernel
theorem leaf83 : PanelCheck 83 := by unfold PanelCheck; decide +kernel
theorem leaf84 : PanelCheck 84 := by unfold PanelCheck; decide +kernel
theorem leaf85 : PanelCheck 85 := by unfold PanelCheck; decide +kernel
theorem leaf86 : PanelCheck 86 := by unfold PanelCheck; decide +kernel
theorem leaf87 : PanelCheck 87 := by unfold PanelCheck; decide +kernel
theorem leaf88 : PanelCheck 88 := by unfold PanelCheck; decide +kernel
theorem leaf89 : PanelCheck 89 := by unfold PanelCheck; decide +kernel
theorem leaf90 : PanelCheck 90 := by unfold PanelCheck; decide +kernel
theorem leaf91 : PanelCheck 91 := by unfold PanelCheck; decide +kernel
theorem leaf92 : PanelCheck 92 := by unfold PanelCheck; decide +kernel
theorem leaf93 : PanelCheck 93 := by unfold PanelCheck; decide +kernel
theorem leaf94 : PanelCheck 94 := by unfold PanelCheck; decide +kernel
theorem leaf95 : PanelCheck 95 := by unfold PanelCheck; decide +kernel
theorem leaf96 : PanelCheck 96 := by unfold PanelCheck; decide +kernel
theorem leaf97 : PanelCheck 97 := by unfold PanelCheck; decide +kernel
theorem leaf98 : PanelCheck 98 := by unfold PanelCheck; decide +kernel
theorem leaf99 : PanelCheck 99 := by unfold PanelCheck; decide +kernel
theorem compared : EndCheck allData 0 1600 :=
  (@Slabs.append allData 0 800 800 (@Slabs.append allData 0 400 400 (@Slabs.append allData 0 192 208 (@Slabs.append allData 0 96 96 (@Slabs.append allData 0 48 48 (@Slabs.append allData 0 16 32 (bridge leaf0) (@Slabs.append allData 16 16 16 (bridge leaf1) (bridge leaf2))) (@Slabs.append allData 48 16 32 (bridge leaf3) (@Slabs.append allData 64 16 16 (bridge leaf4) (bridge leaf5)))) (@Slabs.append allData 96 48 48 (@Slabs.append allData 96 16 32 (bridge leaf6) (@Slabs.append allData 112 16 16 (bridge leaf7) (bridge leaf8))) (@Slabs.append allData 144 16 32 (bridge leaf9) (@Slabs.append allData 160 16 16 (bridge leaf10) (bridge leaf11))))) (@Slabs.append allData 192 96 112 (@Slabs.append allData 192 48 48 (@Slabs.append allData 192 16 32 (bridge leaf12) (@Slabs.append allData 208 16 16 (bridge leaf13) (bridge leaf14))) (@Slabs.append allData 240 16 32 (bridge leaf15) (@Slabs.append allData 256 16 16 (bridge leaf16) (bridge leaf17)))) (@Slabs.append allData 288 48 64 (@Slabs.append allData 288 16 32 (bridge leaf18) (@Slabs.append allData 304 16 16 (bridge leaf19) (bridge leaf20))) (@Slabs.append allData 336 32 32 (@Slabs.append allData 336 16 16 (bridge leaf21) (bridge leaf22)) (@Slabs.append allData 368 16 16 (bridge leaf23) (bridge leaf24)))))) (@Slabs.append allData 400 192 208 (@Slabs.append allData 400 96 96 (@Slabs.append allData 400 48 48 (@Slabs.append allData 400 16 32 (bridge leaf25) (@Slabs.append allData 416 16 16 (bridge leaf26) (bridge leaf27))) (@Slabs.append allData 448 16 32 (bridge leaf28) (@Slabs.append allData 464 16 16 (bridge leaf29) (bridge leaf30)))) (@Slabs.append allData 496 48 48 (@Slabs.append allData 496 16 32 (bridge leaf31) (@Slabs.append allData 512 16 16 (bridge leaf32) (bridge leaf33))) (@Slabs.append allData 544 16 32 (bridge leaf34) (@Slabs.append allData 560 16 16 (bridge leaf35) (bridge leaf36))))) (@Slabs.append allData 592 96 112 (@Slabs.append allData 592 48 48 (@Slabs.append allData 592 16 32 (bridge leaf37) (@Slabs.append allData 608 16 16 (bridge leaf38) (bridge leaf39))) (@Slabs.append allData 640 16 32 (bridge leaf40) (@Slabs.append allData 656 16 16 (bridge leaf41) (bridge leaf42)))) (@Slabs.append allData 688 48 64 (@Slabs.append allData 688 16 32 (bridge leaf43) (@Slabs.append allData 704 16 16 (bridge leaf44) (bridge leaf45))) (@Slabs.append allData 736 32 32 (@Slabs.append allData 736 16 16 (bridge leaf46) (bridge leaf47)) (@Slabs.append allData 768 16 16 (bridge leaf48) (bridge leaf49))))))) (@Slabs.append allData 800 400 400 (@Slabs.append allData 800 192 208 (@Slabs.append allData 800 96 96 (@Slabs.append allData 800 48 48 (@Slabs.append allData 800 16 32 (bridge leaf50) (@Slabs.append allData 816 16 16 (bridge leaf51) (bridge leaf52))) (@Slabs.append allData 848 16 32 (bridge leaf53) (@Slabs.append allData 864 16 16 (bridge leaf54) (bridge leaf55)))) (@Slabs.append allData 896 48 48 (@Slabs.append allData 896 16 32 (bridge leaf56) (@Slabs.append allData 912 16 16 (bridge leaf57) (bridge leaf58))) (@Slabs.append allData 944 16 32 (bridge leaf59) (@Slabs.append allData 960 16 16 (bridge leaf60) (bridge leaf61))))) (@Slabs.append allData 992 96 112 (@Slabs.append allData 992 48 48 (@Slabs.append allData 992 16 32 (bridge leaf62) (@Slabs.append allData 1008 16 16 (bridge leaf63) (bridge leaf64))) (@Slabs.append allData 1040 16 32 (bridge leaf65) (@Slabs.append allData 1056 16 16 (bridge leaf66) (bridge leaf67)))) (@Slabs.append allData 1088 48 64 (@Slabs.append allData 1088 16 32 (bridge leaf68) (@Slabs.append allData 1104 16 16 (bridge leaf69) (bridge leaf70))) (@Slabs.append allData 1136 32 32 (@Slabs.append allData 1136 16 16 (bridge leaf71) (bridge leaf72)) (@Slabs.append allData 1168 16 16 (bridge leaf73) (bridge leaf74)))))) (@Slabs.append allData 1200 192 208 (@Slabs.append allData 1200 96 96 (@Slabs.append allData 1200 48 48 (@Slabs.append allData 1200 16 32 (bridge leaf75) (@Slabs.append allData 1216 16 16 (bridge leaf76) (bridge leaf77))) (@Slabs.append allData 1248 16 32 (bridge leaf78) (@Slabs.append allData 1264 16 16 (bridge leaf79) (bridge leaf80)))) (@Slabs.append allData 1296 48 48 (@Slabs.append allData 1296 16 32 (bridge leaf81) (@Slabs.append allData 1312 16 16 (bridge leaf82) (bridge leaf83))) (@Slabs.append allData 1344 16 32 (bridge leaf84) (@Slabs.append allData 1360 16 16 (bridge leaf85) (bridge leaf86))))) (@Slabs.append allData 1392 96 112 (@Slabs.append allData 1392 48 48 (@Slabs.append allData 1392 16 32 (bridge leaf87) (@Slabs.append allData 1408 16 16 (bridge leaf88) (bridge leaf89))) (@Slabs.append allData 1440 16 32 (bridge leaf90) (@Slabs.append allData 1456 16 16 (bridge leaf91) (bridge leaf92)))) (@Slabs.append allData 1488 48 64 (@Slabs.append allData 1488 16 32 (bridge leaf93) (@Slabs.append allData 1504 16 16 (bridge leaf94) (bridge leaf95))) (@Slabs.append allData 1536 32 32 (@Slabs.append allData 1536 16 16 (bridge leaf96) (bridge leaf97)) (@Slabs.append allData 1568 16 16 (bridge leaf98) (bridge leaf99))))))))
end Slabs
end

-- Complete
section
namespace Window
theorem complete : Matches := Slabs.finish Slabs.allData Slabs.good Slabs.compared
end Window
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

end B_eb7c7490137ee3e9c94380df8f6576cc7133b6ba6b85977a138ff87256d03ab8
