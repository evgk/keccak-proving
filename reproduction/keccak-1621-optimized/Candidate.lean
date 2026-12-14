import Init
import EthLib.Cryptography.Proofs.Hash.Keccak.Permutation
import EthLib.Cryptography.Proofs.Hash.Keccak.Rounds
import EthLib.Cryptography.Proofs.Hash.Keccak.State
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Eval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace B_2f56a8e05b707be46157aacfd492e19bf0b0f9621e385576ce130e2f411a9263
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
/- Full-round Keccak-f[1600] in the chronological XOR-AND model.
A suffix of at most 1599 gates disappears under some nonzero mask of
the 1600 outputs. A 21-gate prefix then has degree at most 22. A rank
test on high coefficients of a 26-dimensional restriction excludes it.

We reuse the filtration of PR 826, building on PRs 10, 404, 476, 511
and 519. PR 257 motivates the 26-variable certificate. PR 855 studies
the minimum support for degree certificates. Here the permutation,
coefficient extraction, witness bits and rank are all checked in Lean.
The two local commands produce ordinary def and theorem declarations.
Every computed table is untrusted until its equality proof is checked.
-/

-- Found
section
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
-- The prefix saturation and affine-product dimension arguments reuse PR 511.
-- The Boolean monomial representation adapts the work of using-system in PR 476.
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2000000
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
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2000000
open SaturatedDegree Module
namespace WeightedPrefix
variable {X : Type} {L V B W : Submodule F (Sig X)} {d : ℕ} {x y z : Sig X}

/-- The filtration with weight one on L and weight two on V. -/
inductive Tier (L V : Submodule F (Sig X)) : ℕ → Sig X → Prop where
  | zero (d : ℕ) : Tier L V d 0
  | one : Tier L V 0 1
  | weaken {d e : ℕ} {f : Sig X} : Tier L V d f → d ≤ e → Tier L V e f
  | add {d : ℕ} {f g : Sig X} : Tier L V d f → Tier L V d g → Tier L V d (f+g)
  | light {d : ℕ} {a f : Sig X} : a ∈ L → Tier L V d f → Tier L V (d+1) (a*f)
  | heavy {d : ℕ} {a f : Sig X} : a ∈ V → Tier L V d f → Tier L V (d+2) (a*f)

theorem light (h : x∈L) : Tier L V 1 x := by simpa using Tier.light h (Tier.one (V:=V))
theorem heavy (h : x∈V) : Tier L V 2 x := by simpa using Tier.heavy h (Tier.one (L:=L))

theorem idem (z : Sig X) : z*z=z := by
  funext j
  exact (by decide : ∀ a : F, a*a=a) (z j)

theorem mark_mul (z a f : Sig X) :
    z*((z+a)*f)=z*f+a*(z*f) := by
  rw [add_mul,mul_add,←mul_assoc,idem,mul_left_comm z a]

/-- Substitution charges one unit even if arbitrarily many factors contain
the same pivot. The second estimate handles that pivot in advance. -/
theorem transport (w : ℕ) (hw : w≤2) (hz : Tier B W (w+1) z)
    (small : ∀ f∈L, f∈B ∨ (w≤1 ∧ ∃ u∈B, f=z+u))
    (big : ∀ f∈V, f∈W ∨ ∃ u∈W, f=z+u)
    (h : Tier L V d x) :
    Tier B W (d+1) x ∧ Tier B W (d+1+w) (z*x) := by
  induction h with
  | zero d => exact ⟨.zero _, by rw [mul_zero]; exact .zero _⟩
  | one =>
    refine ⟨.weaken .one (by omega),?_⟩
    rw [mul_one]
    exact hz.weaken (by omega)
  | weaken h he ih => exact ⟨ih.1.weaken (by omega),ih.2.weaken (by omega)⟩
  | add _ _ ih ig => exact ⟨ih.1.add ig.1,by rw [mul_add]; exact ih.2.add ig.2⟩
  | @light j a f ha _ ih =>
    rcases small a ha with ha | ⟨h1,u,hu,rfl⟩
    · refine ⟨.light ha ih.1,?_⟩
      rw [mul_left_comm]
      exact (Tier.light ha ih.2).weaken (by omega)
    · rw [mark_mul,add_mul]
      exact ⟨.add (ih.2.weaken (by omega)) (.light hu ih.1),
        .add (ih.2.weaken (by omega)) ((Tier.light hu ih.2).weaken (by omega))⟩
  | @heavy j a f ha _ ih =>
    rcases big a ha with ha | ⟨u,hu,rfl⟩
    · refine ⟨(Tier.heavy ha ih.1).weaken (by omega),?_⟩
      rw [mul_left_comm]
      exact (Tier.heavy ha ih.2).weaken (by omega)
    · rw [mark_mul,add_mul]
      exact ⟨.add (ih.2.weaken (by omega)) ((Tier.heavy hu ih.1).weaken (by omega)),
        .add (ih.2.weaken (by omega)) ((Tier.heavy hu ih.2).weaken (by omega))⟩

end WeightedPrefix
end

-- Wire
section
namespace SaturatedDegree
open Module
open scoped BigOperators
variable {X : Type} [Fintype X] (A : Submodule F (Sig X)) (g : Nat → Sig X)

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

/-- Killing the suffix of a vector circuit leaves a nonzero scalar output
combination in the first m gates whenever the suffix has fewer gates than outputs. -/
theorem cheap_component {r k m : Nat} (Y : Fin r → Sig X)
    (out : ∀ j, Wire A g k (Y j)) (short : k-m<r) :
    ∃ b : Fin r→F, b≠0 ∧ Wire A g m (component Y b) := by
  classical
  let W := available A g m
  let later (j : Fin (k-m)) := W.mkQ (g (m+j.val))
  let S := Submodule.span F (Set.range later)
  have inS (f : Sig X) (hf : Wire A g k f) : W.mkQ f∈S := by
    apply hf (fun u=>W.mkQ u∈S)
    · intro u hu
      rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero W).mpr (wireBase A g hu m)]
      exact S.zero_mem
    · intro i hi
      by_cases small : i<m
      · rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero W).mpr (wireGate A g small)]
        exact S.zero_mem
      · exact Submodule.subset_span ⟨⟨i-m,by omega⟩,by simp [later,show m+(i-m)=i by omega]⟩
    · intro u v hu hv; rw [map_add];exact S.add_mem hu hv
  let φ := W.mkQ.comp (component Y)
  have bound (b : Fin r→F) : φ b ∈ S := by
    change W.mkQ (∑ j,b j • Y j)∈S
    rw [map_sum]; apply S.sum_mem; intro j _
    rw [map_smul];exact S.smul_mem _ (inS _ (out j))
  let T := φ.codRestrict S bound
  have rank := T.finrank_range_add_finrank_ker
  have cap := finrank_range_le_card (R:=F) later
  change finrank F S≤Fintype.card (Fin (k-m)) at cap
  simp only [Fintype.card_fin] at cap
  have bound' := Submodule.finrank_le (LinearMap.range T)
  simp only [finrank_fin_fun] at rank
  have positive : 0 < finrank F (LinearMap.ker T) := by omega
  by_contra! no
  have eq : LinearMap.ker T=⊥ := by
    apply le_antisymm _ bot_le
    intro b hb
    have e : W.mkQ (component Y b)=0 := congrArg Subtype.val (LinearMap.mem_ker.mp hb)
    have inside := (Submodule.Quotient.mk_eq_zero W).mp e
    by_contra ne
    exact no b (by simpa using ne) inside
  rw [eq] at positive
  simp at positive
end SaturatedDegree
end

-- Reduction
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2000000
open SaturatedDegree Module Submodule

namespace WeightedPrefix
variable {X : Type} [Fintype X] [Nonempty X] {L V B W : Submodule F (Sig X)} {d : ℕ} {x y z : Sig X}

def enlarge (M : Submodule F (Sig X)) (u : Sig X) := M ⊔ span F {u}

theorem enlarge_contains (u : Sig X) : u∈enlarge L u :=
  (le_sup_right : span F {u} ≤ L ⊔ span F {u}) (subset_span (Set.mem_singleton u))

theorem enlarge_le (h : L≤B) (hx : x∈B) : enlarge L x ≤ B :=
  sup_le h ((span_singleton_le_iff_mem _ _).mpr hx)

theorem enlarge_price (M : Submodule F (Sig X)) (u : Sig X) :
    finrank F (enlarge M u) ≤ finrank F M+1 := by
  by_cases h : u=0
  · subst u
    exact (Submodule.finrank_mono (enlarge_le le_rfl M.zero_mem)).trans (by omega)
  · have e := finrank_sup_add_finrank_inf_eq M (span F {u})
    rw [finrank_span_singleton h] at e
    unfold enlarge
    omega

/-- If some light form reaches the top gate, remove one of them before
adjoining both operands. Otherwise just one operand needs weight one. -/
theorem eliminate (hLV : L≤V) (hWV : W≤V)
    (top : ∀ f ∈ V, f∈W ∨ ∃ u ∈ W, f=z+u)
    (hx : x∈W) (hy : y∈W) (hz : z=x*y)
    {f : Sig X} (h : Tier L V d f) :
    ∃ B : Submodule F (Sig X), B≤W ∧ finrank F B ≤ finrank F L+1 ∧ Tier B W (d+1) f := by
  classical
  by_cases old : L≤W
  · let B := enlarge L x
    have xB : x∈B := enlarge_contains _
    have hw : Tier B W 3 z := by
      rw [hz]
      exact Tier.light xB (heavy hy)
    refine ⟨B,enlarge_le old hx,enlarge_price _ _,?_⟩
    exact (transport 2 (by decide) hw (fun a ha=>.inl ((show L ≤ B from le_sup_left) ha)) top h).1
  · obtain ⟨p,hp,miss⟩ : ∃ p∈L, p∉W := by
      by_contra! no
      exact old (fun _ a=>no _ a)
    obtain ⟨u,hu,hpu⟩ := (top p (hLV hp)).resolve_left miss
    let C := L ⊓ W
    have loss : finrank F C < finrank F L := by
      apply finrank_lt_finrank_of_lt
      exact (inf_le_left : C ≤ L).lt_of_not_ge (fun bad=>miss (bad hp).2)
    let B := enlarge (enlarge C x) y
    have Cx : C ≤ enlarge C x := le_sup_left
    have xy : enlarge C x ≤ B := le_sup_left
    have Cb := Cx.trans xy
    have xB : x∈B := xy (enlarge_contains _)
    have yB : y∈B := enlarge_contains _
    have bw : B≤W := enlarge_le (enlarge_le inf_le_right hx) hy
    have hw : Tier B W 2 p := by
      rw [hpu,hz]
      exact .add (.light xB (light yB)) (heavy hu)
    have rank : finrank F B ≤ finrank F L+1 := by
      have first := enlarge_price C x
      have second : finrank F B ≤ _ := enlarge_price (enlarge C x) y
      omega
    have others (v) (hv : v∈V) : v∈W ∨ ∃ a∈W, v=p+a := by
      rcases top v hv with a|⟨a,ha,rfl⟩
      · exact .inl a
      · refine .inr ⟨u+a,W.add_mem hu ha,?_⟩
        rw [hpu,add_assoc,← add_assoc u,twice,zero_add]
    refine ⟨B,bw,rank,?_⟩
    have lights (v) (hv : v∈L) : v∈B ∨ (1≤1 ∧ ∃ a∈B,v=p+a) := by
      rcases others v (hLV hv) with e|⟨a,ha,rfl⟩
      · exact .inl (Cb ⟨hv,e⟩)
      · have ha' := L.add_mem hp hv
        rw [←add_assoc,twice,zero_add] at ha'
        exact .inr ⟨le_rfl,a,Cb ⟨ha',ha⟩,rfl⟩
    exact (transport 1 (by decide) hw lights others h).1

variable (A : Submodule F (Sig X)) (g : ℕ → Sig X)

theorem progress (m : ℕ)
    (gates : ∀ i<m, ∃ a b, Wire A g i a ∧ Wire A g i b ∧ g i=a*b)
    (inside : L≤available A g m)
    (h : Tier L (available A g m) d x) :
    ∃ B : Submodule F (Sig X), B≤A ∧ finrank F B ≤ finrank F L+m ∧ Tier B A (d+m) x := by
  induction m generalizing L d with
  | zero =>
    have base : available A g 0=A := by
      apply le_antisymm
      · intro f hf
        exact (show Wire A g 0 f from hf) (fun z=>z∈A)
          (fun _ ha=>ha) (fun _ e=>by omega) (fun _ _ ha hb=>A.add_mem ha hb)
      · exact fun _ ha=>wireBase A g ha 0
    rw [base] at inside h
    exact ⟨L,inside,le_rfl,h⟩
  | succ m ih =>
    obtain ⟨a,b,ha,hb,hg⟩ := gates m (by omega)
    have sub : available A g m ≤ available A g (m+1) := by
      intro f hf
      exact fun P bas gate add=>(show Wire A g m f from hf) P bas (fun i hi=>gate i (by omega)) add
    obtain ⟨B,hb,price,hf⟩ := eliminate inside sub (fun _ he=>splitWire A g he) ha hb hg h
    obtain ⟨C,hc,pc,e⟩ := ih (fun i hi=>gates i (by omega)) hb hf
    exact ⟨C,hc,by omega,e.weaken (by omega)⟩

/-- A scalar readout of a prefix of length m has weighted degree at most
m+1, giving weight one to at most m+1 affine forms and two to all others. -/
theorem flag (m : ℕ)
    (gates : ∀ i<m, ∃ a b, Wire A g i a ∧ Wire A g i b ∧ g i=a*b)
    (h : Wire A g m x) :
    ∃ B : Submodule F (Sig X), B≤A ∧ finrank F B ≤ m+1 ∧ Tier B A (m+1) x := by
  let L := enlarge ⊥ x
  have xl : x∈L := enlarge_contains _
  have cap : finrank F L ≤ 1 := by simpa [L] using enlarge_price ⊥ x
  obtain ⟨B,hb,rank,degree⟩ := progress A g m gates
    (enlarge_le (L:=⊥) bot_le h) (light xl)
  exact ⟨B,hb,by change finrank F B ≤ finrank F L+m at rank; omega,degree.weaken (by omega)⟩
end WeightedPrefix
end

-- Lanes
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2000000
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
set_option Elab.async false
set_option linter.all false
set_option exponentiation.threshold 16384
set_option maxHeartbeats 2000000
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
set_option maxHeartbeats 2000000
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
def loc (z : Fin 64) (x : X t) := 8192*z.val+pos x

def stripe : Nat := (1 <<< 8192)-1
theorem stripe_lt : stripe < 2^8192 := by
  rw [stripe,Nat.one_shiftLeft]
  exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
def broad (a z : Nat) := if a.testBit z then stripe else 0
def broadcast (w : Nat) := Balanced.subtree (broad w) 8192 0 6
theorem broadcast_read (a : Nat) (_ : a<2^64) (z : Fin 64) (x : X t) :
    (broadcast a).testBit (loc z x) = a.testBit z.val := by
  have b (i : Nat) : broad a i<2^8192 := by
    unfold broad; split
    · exact stripe_lt
    · exact Nat.two_pow_pos _
  simp only [broadcast,loc,Balanced.subtree_ok,Balanced.rangeF,Nat.zero_add]
  rw [fieldsBit _ _ b (2^6) z.val (pos x) (by exact z.isLt) (posLt x)]
  unfold broad
  cases h : a.testBit z.val with
  | false => simp
  | true => rw [if_pos rfl,stripe,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true (posLt x)]

def rol (a r : Nat) :=
  let d := 8192*(r%64)
  let c := 524288-d
  ((a &&& ((1 <<< c)-1)) <<< d) ||| ((a >>> c) &&& ((1 <<< d)-1))

theorem rol_all (a r j : Nat) :
    (rol a r).testBit j = (decide (j<524288) &&
      a.testBit (if j<8192*(r%64) then j+(524288-8192*(r%64)) else j-8192*(r%64))) := by
  simp only [rol,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
  by_cases sm : j<8192*(r%64)
  · simp [sm,Nat.not_le.mpr sm,show j<524288 by omega,Nat.add_comm]
  · have e : (j-8192*(r%64)<524288-8192*(r%64)) ↔ j<524288 := by omega
    simp [sm,Nat.le_of_not_lt sm,e,Bool.and_comm]

theorem rotBit (a r : Nat) (z : Fin 64) (x : X t) :
    (rol a r).testBit (loc z x)=a.testBit (loc (reindex r z) x) := by
  have := posLt x
  rw [rol_all,decide_eq_true (show loc z x<524288 by unfold loc;omega),Bool.true_and]
  congr 1
  by_cases h : z.val < r%64
  · rw [if_pos (show loc z x < 8192*(r%64) by unfold loc;omega)]
    simp only [loc,reindex,if_pos h];omega
  · rw [if_neg (show ¬loc z x < 8192*(r%64) by unfold loc;omega)]
    simp only [loc,reindex,if_neg h];omega
def ev (a : Nat) (z : Fin 64) (x : X t) := scalar (a.testBit (loc z x))
theorem vx (a b : Nat) (z : Fin 64) (x : X t) : ev (a ^^^ b) z x=ev a z x+ev b z x := by simp only [ev,Nat.testBit_xor,sxor]
theorem va (a b : Nat) (z : Fin 64) (x : X t) : ev (a &&& b) z x=ev a z x*ev b z x := by simp only [ev,Nat.testBit_and,sand]
theorem vr (a r : Nat) (z : Fin 64) (x : X t) : ev (rol a r) z x=ev a (reindex r z) x := congrArg scalar (rotBit a r z x)

def digits (z : Nat) := if z<13 then SinglePlane.make z 13 else 0
def low : Nat := Balanced.subtree digits 8192 0 6
theorem low_bit (x : X t) (z : Fin 64) : low.testBit (loc z x) = (pos x).testBit z.val := by
  have b (i : Nat) : digits i<2^8192 := by
    by_cases h : i < 13
    · exact (show ∀ j : Fin 13, digits j.val < 2^8192 by decide +kernel) ⟨i,h⟩
    · rw [digits,if_neg h];exact Nat.two_pow_pos _
  simp only [low,loc,Balanced.subtree_ok,Balanced.rangeF,Nat.zero_add]
  rw [fieldsBit _ _ b (2^6) z.val (pos x) (by exact z.isLt) (posLt x),digits]
  split
  · exact SinglePlane.bit (by assumption) (posLt x)
  · rw [Nat.testBit_lt_two_pow ((posLt x).trans_le (Nat.pow_le_pow_right (by decide : 0<2) (show 13 ≤ z.val by omega)))]
    simp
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
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2000000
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
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 2000000
set_option linter.all false
set_option exponentiation.threshold 16384
open Bound24
namespace WireGrid
open FullCube
def fast (t : Nat) := RC.foldl (fun g rc => slim rc g) (initial t)
def final (t : Nat) := RC.foldl (fun g rc => step rc g) (initial t)
theorem fast_eq (t : Nat) : fast t = final t := by simp only [fast,slim_eq,final]

def project (w z : Nat) : Nat :=
  fields (fun i => if w.testBit (8192*z+i) then 1 else 0) 1 8192
theorem project_read (w z j : Nat) (h : j<8192) :
    (project w z).testBit j=w.testBit (8192*z+j) := by
  have b (i : Nat) : (if w.testBit (8192*z+i) then 1 else 0)<2^1 := by split <;> decide
  have e := fieldsBit _ _ b _ _ 0 h (by decide)
  simp only [Nat.one_mul,Nat.add_zero] at e
  rw [project,e]
  cases a : w.testBit (8192*z+j) <;> simp [a]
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
      (8192*(i.val%64) + lowPart x)) =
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
set_option maxHeartbeats 2000000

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
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 131072
set_option maxHeartbeats 2000000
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
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 2000000
set_option linter.all false
set_option exponentiation.threshold 16384
namespace ParallelStream
open FullCube WireGrid MomentComposition


theorem repeat_eq (v w n : Nat) : Slabs.blow v w n = fields (fun _ => v) w (2^n) := by
  induction n with
  | zero => simp [Slabs.blow,fields]
  | succ k ih =>
    rw [Slabs.blow,ih,Nat.shiftLeft_eq w,show 2^(k+1)=2^k+2^k by rw [Nat.pow_succ];omega]
    exact (Balanced.appendR (fun _ => v) w 0 _ _).symm

theorem repeatBit (v w n t j : Nat) (hv : v < 2^w) (ht : t < 2^n) (hj : j < w) :
    (Slabs.blow v w n).testBit (w*t+j) = v.testBit j := by
  rw [repeat_eq,fieldsBit _ _ (fun _ => hv) _ _ _ ht hj]

def tiles (i : Nat) := Slabs.blow (SinglePlane.make i 13) 8192 6
theorem validPlane (i : Fin 13) : SinglePlane.make i.val 13 < 2^8192 := by
  exact (by decide +kernel : ∀ j : Fin 13, SinglePlane.make j.val 13 < 2^8192) i
theorem readTiles (i : Fin 13) (z : Fin 64) (x : Nat) (hx : x<8192) :
    (tiles i.val).testBit (8192*z.val+x) = x.testBit i.val := by
  rw [tiles,repeatBit _ _ _ _ _ (validPlane i) (show z.val < 2^6 from z.isLt) hx]
  exact SinglePlane.bit i.isLt hx

def adjust (w i : Nat) := w ^^^ ((w <<< (1 <<< i)) &&& tiles i)
def transform (w : Nat) := (List.finRange 13).foldl
  (fun v i => adjust v i.val) w
theorem projected (w : Nat) (z : Fin 64) (n : Nat) (hn : n<8192) :
    (transform w).testBit (8192*z.val+n) =
    (lowMobius (project w z.val)).testBit n := by
  have g (l : List (Fin 13)) (w u : Nat)
      (e : ∀ x<8192, w.testBit (8192*z.val+x)=u.testBit x)
      (m : Nat) (b : m<8192) :
      (l.foldl (fun v i => adjust v i.val) w).testBit (8192*z.val+m) =
      (l.foldl (fun v i => lowStep v i.val) u).testBit m := by
    induction l generalizing w u with
    | nil => exact e _ b
    | cons i l ih =>
      rw [List.foldl_cons,List.foldl_cons]
      apply ih
      intro x hx
      simp only [adjust,lowStep,Nat.testBit_xor,Nat.testBit_and,readTiles i z x hx,
        SinglePlane.bit i.isLt hx,Nat.testBit_shiftLeft,Nat.one_shiftLeft,e x hx]
      by_cases h : x.testBit i.val=true
      · have le : 2^i.val≤x := by
          by_contra! ht; rw [Nat.testBit_lt_two_pow ht] at h; contradiction
        rw [show 8192*z.val+x-2^i.val=8192*z.val+(x-2^i.val) by omega,
          e _ ((Nat.sub_le ..).trans_lt hx)]
        simp [le,show 2^i.val≤8192*z.val+x by omega]
      · simp [Bool.eq_false_iff.mpr h]
  exact g (List.finRange 13) w _ (fun _ b => (project_read _ _ _ b).symm) _ hn

theorem routeSafe (j : Fin 16) : routeIndex lowRoutes j.val≤8176+j.val := by
  exact (by decide +kernel : ∀ a : Fin 16, routeIndex lowRoutes a.val≤8176+a.val) j

end ParallelStream
end

-- WeaveCore
section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.all false
set_option exponentiation.threshold 16384
namespace Scatter
open WireGrid FullCube ParallelStream MomentComposition
def tags : List Nat := [2047,3839,4095,6143,7167,7679,7935,8063,8127,8159,8175,8183,8187,8189,8190,8191]
def loc (b : Nat) := tags[b]?.getD 0
theorem key : ∀ b : Fin 16, routeIndex lowRoutes b.val = loc b.val := by decide +kernel
def start : Nat := (Slabs.blow (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 2047) (Nat.shiftLeft 1 3839)) (Nat.lor (Nat.shiftLeft 1 4095) (Nat.shiftLeft 1 6143))) (Nat.lor (Nat.lor (Nat.shiftLeft 1 7167) (Nat.shiftLeft 1 7679)) (Nat.lor (Nat.shiftLeft 1 7935) (Nat.shiftLeft 1 8063)))) (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 8127) (Nat.shiftLeft 1 8159)) (Nat.lor (Nat.shiftLeft 1 8175) (Nat.shiftLeft 1 8183))) (Nat.lor (Nat.lor (Nat.shiftLeft 1 8187) (Nat.shiftLeft 1 8189)) (Nat.lor (Nat.shiftLeft 1 8190) (Nat.shiftLeft 1 8191))))) 8192 6)
def slide (w n : Nat) :=
  (w &&& ((1 <<< (8192*n+2047))-1)) ||| (w >>> (8173*n))
def fold (w : Nat) :=
  [32,16,8,4,2,1].foldl slide (w &&& start)
def selected (w : Nat) :=
  let unit := (Slabs.blow 1 19 6)
  let w := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.land (Nat.shiftRight w 2047) unit) (Nat.land (Nat.shiftRight w 3838) (Nat.shiftLeft unit 1))) (Nat.lor (Nat.land (Nat.shiftRight w 4093) (Nat.shiftLeft unit 2)) (Nat.land (Nat.shiftRight w 6140) (Nat.shiftLeft unit 3)))) (Nat.lor (Nat.lor (Nat.land (Nat.shiftRight w 7163) (Nat.shiftLeft unit 4)) (Nat.land (Nat.shiftRight w 7674) (Nat.shiftLeft unit 5))) (Nat.lor (Nat.land (Nat.shiftRight w 7929) (Nat.shiftLeft unit 6)) (Nat.land (Nat.shiftRight w 8056) (Nat.shiftLeft unit 7))))) (Nat.lor (Nat.lor (Nat.lor (Nat.land (Nat.shiftRight w 8119) (Nat.shiftLeft unit 8)) (Nat.land (Nat.shiftRight w 8150) (Nat.shiftLeft unit 9))) (Nat.lor (Nat.land (Nat.shiftRight w 8165) (Nat.shiftLeft unit 10)) (Nat.land (Nat.shiftRight w 8172) (Nat.shiftLeft unit 11)))) (Nat.lor (Nat.lor (Nat.land (Nat.shiftRight w 8175) (Nat.shiftLeft unit 12)) (Nat.land (Nat.shiftRight w 8176) (Nat.shiftLeft unit 13))) (Nat.lor (Nat.land (Nat.shiftRight w 8176) (Nat.shiftLeft unit 14)) (Nat.land (Nat.shiftRight w 8176) (Nat.shiftLeft unit 15))))))
  w
def f0 (w : Nat) :=
  (Nat.lor (Nat.land w (Slabs.blow (Nat.sub (Nat.shiftLeft 1 16) 1) 38 5)) (Nat.shiftRight (Nat.land w (Nat.shiftLeft (Slabs.blow (Nat.sub (Nat.shiftLeft 1 16) 1) 38 5) 19)) 3))
def f1 (w : Nat) :=
  (Nat.lor (Nat.land w (Slabs.blow (Nat.sub (Nat.shiftLeft 1 32) 1) 76 4)) (Nat.shiftRight (Nat.land w (Nat.shiftLeft (Slabs.blow (Nat.sub (Nat.shiftLeft 1 32) 1) 76 4) 38)) 6))
def f2 (w : Nat) :=
  (Nat.lor (Nat.land w (Slabs.blow (Nat.sub (Nat.shiftLeft 1 64) 1) 152 3)) (Nat.shiftRight (Nat.land w (Nat.shiftLeft (Slabs.blow (Nat.sub (Nat.shiftLeft 1 64) 1) 152 3) 76)) 12))
def f3 (w : Nat) :=
  (Nat.lor (Nat.land w (Slabs.blow (Nat.sub (Nat.shiftLeft 1 128) 1) 304 2)) (Nat.shiftRight (Nat.land w (Nat.shiftLeft (Slabs.blow (Nat.sub (Nat.shiftLeft 1 128) 1) 304 2) 152)) 24))
def f4 (w : Nat) :=
  (Nat.lor (Nat.land w (Slabs.blow (Nat.sub (Nat.shiftLeft 1 256) 1) 608 1)) (Nat.shiftRight (Nat.land w (Nat.shiftLeft (Slabs.blow (Nat.sub (Nat.shiftLeft 1 256) 1) 608 1) 304)) 48))
def f5 (w : Nat) :=
  (Nat.lor (Nat.land w (Nat.sub (Nat.shiftLeft 1 512) 1)) (Nat.shiftRight (Nat.land w (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 512) 1) 608)) 96))
def compact (w : Nat) := f5 (f4 (f3 (f2 (f1 (f0 w)))))
def gather (w : Nat) :=
  let w := (Nat.land w (Slabs.blow (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 2047) (Nat.shiftLeft 1 3839)) (Nat.lor (Nat.shiftLeft 1 4095) (Nat.shiftLeft 1 6143))) (Nat.lor (Nat.lor (Nat.shiftLeft 1 7167) (Nat.shiftLeft 1 7679)) (Nat.lor (Nat.shiftLeft 1 7935) (Nat.shiftLeft 1 8063)))) (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 8127) (Nat.shiftLeft 1 8159)) (Nat.lor (Nat.shiftLeft 1 8175) (Nat.shiftLeft 1 8183))) (Nat.lor (Nat.lor (Nat.shiftLeft 1 8187) (Nat.shiftLeft 1 8189)) (Nat.lor (Nat.shiftLeft 1 8190) (Nat.shiftLeft 1 8191))))) 8192 6))
  let w := (Nat.lor (Nat.land w (Nat.sub (Nat.shiftLeft 1 264191) 1)) (Nat.shiftRight w 261536))
  let w := (Nat.lor (Nat.land w (Nat.sub (Nat.shiftLeft 1 133119) 1)) (Nat.shiftRight w 130768))
  let w := (Nat.lor (Nat.land w (Nat.sub (Nat.shiftLeft 1 67583) 1)) (Nat.shiftRight w 65384))
  let w := (Nat.lor (Nat.land w (Nat.sub (Nat.shiftLeft 1 34815) 1)) (Nat.shiftRight w 32692))
  let w := (Nat.lor (Nat.land w (Nat.sub (Nat.shiftLeft 1 18431) 1)) (Nat.shiftRight w 16346))
  let w := (Nat.lor (Nat.land w (Nat.sub (Nat.shiftLeft 1 10239) 1)) (Nat.shiftRight w 8173))
  let unit := (Slabs.blow 1 19 6)
  let w := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.land (Nat.shiftRight w 2047) unit) (Nat.land (Nat.shiftRight w 3838) (Nat.shiftLeft unit 1))) (Nat.lor (Nat.land (Nat.shiftRight w 4093) (Nat.shiftLeft unit 2)) (Nat.land (Nat.shiftRight w 6140) (Nat.shiftLeft unit 3)))) (Nat.lor (Nat.lor (Nat.land (Nat.shiftRight w 7163) (Nat.shiftLeft unit 4)) (Nat.land (Nat.shiftRight w 7674) (Nat.shiftLeft unit 5))) (Nat.lor (Nat.land (Nat.shiftRight w 7929) (Nat.shiftLeft unit 6)) (Nat.land (Nat.shiftRight w 8056) (Nat.shiftLeft unit 7))))) (Nat.lor (Nat.lor (Nat.lor (Nat.land (Nat.shiftRight w 8119) (Nat.shiftLeft unit 8)) (Nat.land (Nat.shiftRight w 8150) (Nat.shiftLeft unit 9))) (Nat.lor (Nat.land (Nat.shiftRight w 8165) (Nat.shiftLeft unit 10)) (Nat.land (Nat.shiftRight w 8172) (Nat.shiftLeft unit 11)))) (Nat.lor (Nat.lor (Nat.land (Nat.shiftRight w 8175) (Nat.shiftLeft unit 12)) (Nat.land (Nat.shiftRight w 8176) (Nat.shiftLeft unit 13))) (Nat.lor (Nat.land (Nat.shiftRight w 8176) (Nat.shiftLeft unit 14)) (Nat.land (Nat.shiftRight w 8176) (Nat.shiftLeft unit 15))))))
  let w := (Nat.lor (Nat.land w (Slabs.blow (Nat.sub (Nat.shiftLeft 1 16) 1) 38 5)) (Nat.shiftRight (Nat.land w (Nat.shiftLeft (Slabs.blow (Nat.sub (Nat.shiftLeft 1 16) 1) 38 5) 19)) 3))
  let w := (Nat.lor (Nat.land w (Slabs.blow (Nat.sub (Nat.shiftLeft 1 32) 1) 76 4)) (Nat.shiftRight (Nat.land w (Nat.shiftLeft (Slabs.blow (Nat.sub (Nat.shiftLeft 1 32) 1) 76 4) 38)) 6))
  let w := (Nat.lor (Nat.land w (Slabs.blow (Nat.sub (Nat.shiftLeft 1 64) 1) 152 3)) (Nat.shiftRight (Nat.land w (Nat.shiftLeft (Slabs.blow (Nat.sub (Nat.shiftLeft 1 64) 1) 152 3) 76)) 12))
  let w := (Nat.lor (Nat.land w (Slabs.blow (Nat.sub (Nat.shiftLeft 1 128) 1) 304 2)) (Nat.shiftRight (Nat.land w (Nat.shiftLeft (Slabs.blow (Nat.sub (Nat.shiftLeft 1 128) 1) 304 2) 152)) 24))
  let w := (Nat.lor (Nat.land w (Slabs.blow (Nat.sub (Nat.shiftLeft 1 256) 1) 608 1)) (Nat.shiftRight (Nat.land w (Nat.shiftLeft (Slabs.blow (Nat.sub (Nat.shiftLeft 1 256) 1) 608 1) 304)) 48))
  let w := (Nat.lor (Nat.land w (Nat.sub (Nat.shiftLeft 1 512) 1)) (Nat.shiftRight (Nat.land w (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 512) 1) 608)) 96))
  w
theorem gather_eq (w : Nat) : gather w = compact (selected (fold w)) := by rfl
def Gate (f : Nat → Nat) : Prop :=
  f 0=0 ∧ ∀ x y, f (Nat.lor x y)=Nat.lor (f x) (f y)
theorem gate_id : Gate (fun x => x) := ⟨rfl,fun _ _=>rfl⟩
theorem gate_a {f : Nat → Nat} {n : Nat} (hf : Gate f) : Gate (fun w => Nat.land (f w) n) :=
  ⟨by simp only [hf.1];exact Nat.zero_and _,by intro x y;simp only [hf.2];exact Nat.and_or_distrib_right ..⟩
theorem gate_r {f : Nat → Nat} {n : Nat} (hf : Gate f) : Gate (fun w => Nat.shiftRight (f w) n) :=
  ⟨by simp only [hf.1];exact Nat.zero_shiftRight _,by intro x y;simp only [hf.2];exact Nat.shiftRight_or_distrib⟩
theorem gate_o {f g : Nat → Nat} (hf : Gate f) (hg : Gate g) : Gate (fun w => Nat.lor (f w) (g w)) :=
  ⟨by simp only [hf.1,hg.1];rfl,by
    intro x y
    simp only [hf.2,hg.2]
    change (f x ||| f y) ||| (g x ||| g y) = (f x ||| g x) ||| (f y ||| g y)
    ac_rfl⟩
theorem bind {f g : Nat → Nat} (hf : Gate f) (hg : Gate g) : Gate (fun x=>g (f x)) :=
  ⟨by simp only [hf.1,hg.1],by intros;simp only [hf.2,hg.2]⟩
theorem pair {n r m : Nat} : Gate (fun x => Nat.lor (Nat.land x n) (Nat.shiftRight (Nat.land x m) r)) :=
  gate_o (gate_a gate_id) (gate_r (gate_a gate_id))
theorem merge {n r : Nat} : Gate (fun x => Nat.lor (Nat.land x n) (Nat.shiftRight x r)) :=
  gate_o (gate_a gate_id) (gate_r gate_id)
theorem sel : Gate selected := by
  unfold selected
  exact gate_o (gate_o (gate_o (gate_o (gate_a (gate_r gate_id)) (gate_a (gate_r gate_id))) (gate_o (gate_a (gate_r gate_id)) (gate_a (gate_r gate_id)))) (gate_o (gate_o (gate_a (gate_r gate_id)) (gate_a (gate_r gate_id))) (gate_o (gate_a (gate_r gate_id)) (gate_a (gate_r gate_id))))) (gate_o (gate_o (gate_o (gate_a (gate_r gate_id)) (gate_a (gate_r gate_id))) (gate_o (gate_a (gate_r gate_id)) (gate_a (gate_r gate_id)))) (gate_o (gate_o (gate_a (gate_r gate_id)) (gate_a (gate_r gate_id))) (gate_o (gate_a (gate_r gate_id)) (gate_a (gate_r gate_id)))))
theorem slide_g (n : Nat) : Gate (fun w => slide w n) := merge
theorem fold_g : Gate fold := by
  have h : Gate (fun w => w &&& start) := gate_a gate_id
  have h' := bind (bind (bind (bind (bind (bind h (slide_g 32)) (slide_g 16)) (slide_g 8)) (slide_g 4)) (slide_g 2)) (slide_g 1)
  exact h'
theorem h0 : Gate f0 := by unfold f0;exact pair
theorem h1 : Gate f1 := by unfold f1;exact pair
theorem h2 : Gate f2 := by unfold f2;exact pair
theorem h3 : Gate f3 := by unfold f3;exact pair
theorem h4 : Gate f4 := by unfold f4;exact pair
theorem h5 : Gate f5 := by unfold f5;exact pair
theorem comp_g : Gate compact := by
  have h := bind (bind (bind (bind (bind h0 h1) h2) h3) h4) h5
  exact h
theorem gate : Gate gather := by
  have h := bind (bind fold_g sel) comp_g
  exact h
theorem gate_mask (w : Nat) : gather w=gather (w &&& start) := by
  rw [gather_eq,gather_eq]
  simp only [fold,Nat.and_assoc,Nat.and_self]
end Scatter
end

-- WeaveBasis
section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.all false
namespace Scatter
def addr (k : Nat) := 8192*(k/16)+loc (k%16)
def one (k : Nat) := gather (1 <<< addr k) == 1 <<< k
theorem test3 : (List.range 1024).all one := by decide +kernel
def total (l : List Nat) := l.foldr (fun k t => (1 <<< addr k) ||| t) 0
theorem all : total (List.range 1024) = start := by decide +kernel

theorem basis (i : Nat) (hi : i<1024) : gather (1 <<< addr i) = 1 <<< i := by
  exact eq_of_beq (List.all_eq_true.mp test3 i (List.mem_range.mpr hi))
theorem unit (i w : Nat) : w &&& (1 <<< i) = if w.testBit i then 1 <<< i else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow]
  split <;> by_cases p : i=j
  all_goals first | subst j; simp_all [Nat.one_shiftLeft,Nat.testBit_two_pow] | simp_all [Nat.one_shiftLeft,Nat.testBit_two_pow]
theorem terms (w i : Nat) (l : List Nat) (h : ∀ k∈l, k<1024) :
    (gather (w &&& total l)).testBit i=(decide (i∈l) && w.testBit (addr i)) := by
  induction l with
  | nil =>
    have a : gather 0=0 := gate.1
    simp [total,a]
  | cons k l ih =>
    have g (x y : Nat) : gather (x ||| y)=gather x ||| gather y := gate.2 x y
    have p := h k (by simp)
    rw [show total (k::l)=(1 <<< addr k) ||| total l from rfl,Nat.and_or_distrib_left,g,
      Nat.testBit_or,ih (fun j hj=>h _ (List.mem_cons_of_mem _ hj)),unit]
    have e : gather 0=0 := gate.1
    split
    · rw [basis k p,Nat.one_shiftLeft,Nat.testBit_two_pow]
      by_cases hk : i=k
      · subst k; simp_all
      · simp [hk,Ne.symm hk]
    · by_cases hk : i=k
      · subst k; simp_all
      · simp [e,hk]
theorem linear (w i : Nat) : (gather w).testBit i = (decide (i<1024) && w.testBit (addr i)) := by
  rw [gate_mask,← all,terms _ _ _ (by simp)]
  simp
end Scatter
end

-- Packed
section
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 2000000
set_option linter.all false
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


def keep (w : Nat) := Scatter.gather (transform w)
theorem keepBound (w : Nat) : keep w < 2^1024 := by
  by_contra! h
  obtain ⟨i,hi,e⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h
  rw [keep,Scatter.linear,decide_eq_false (by omega),Bool.false_and] at e
  contradiction
theorem keepRead (w : Nat) (z : Fin 64) (b : Fin 16) :
    (keep w).testBit (16*z.val+b.val)=
    (retainMoments (lowMobius (project w z.val))).testBit b.val := by
  have hi : routeIndex lowRoutes b.val < 8192 := by
    have := routeSafe b;omega
  rw [keep,Scatter.linear,decide_eq_true (by omega),Bool.true_and,Scatter.addr,
      show (16*z.val+b.val)/16=z.val by omega,show (16*z.val+b.val)%16=b.val by omega,
      ← Scatter.key b,projected _ z _ hi,retainedBit _ _ b.isLt]

def chunk (g : Table) (n : Nat) :=
  fields (fun j => keep (g.toArray[13*n+j]?.getD 0)) 1024 13
def compress (tile : Nat) : List Nat :=
  let g := fast tile
  List.ofFn fun n : Fin 2 => chunk g n.val
def piece (cache : List Nat) (i : Fin 1600) : Nat :=
  ((cache[i.val/832]?.getD 0) >>> (16*(i.val%832))) &&& (2^16-1)

theorem piece_bound (cache : List Nat) (i : Fin 1600) : piece cache i<2^16 :=
  Nat.and_le_right.trans_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide : 0<1))

theorem read_piece (t : Nat) (i : Fin 1600) :
    piece (compress t) i = retainMoments (lowMobius (outputWord (fast t) i.val)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have h : i.val/832<2 := by omega
  by_cases hj : j<16
  · rw [piece,Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true hj,Bool.and_true,
        Nat.testBit_shiftRight,compress,List.getElem?_ofFn,dif_pos h,Option.getD_some]
    let l := i.val/64%13
    have lt : l<13 := by dsimp [l];omega
    change (chunk (fast t) (i.val/832)).testBit (16*(i.val%832)+j) = _
    have e : 16*(i.val%832)+j=1024*l+(16*(i.val%64)+j) := by dsimp [l];omega
    rw [e,chunk,fieldsBit _ _ (fun _ => keepBound _) _ _ _ lt (by omega),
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
set_option Elab.async false
set_option maxRecDepth 131072
set_option linter.all false
set_option maxHeartbeats 2000000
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
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 2000000
set_option linter.all false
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
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2000000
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
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 2000000
set_option linter.all false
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

-- WeaveBrisk
section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option linter.all false
set_option maxRecDepth 8192
set_option exponentiation.threshold 16384
namespace Brisk
open ParallelStream WireGrid FullCube MomentComposition Dense
def refresh (w : Nat) :=
  let w := (Nat.xor w (Nat.land (Nat.shiftLeft w 1) (Nat.shiftLeft (Slabs.blow (Nat.sub (Nat.shiftLeft 1 1) 1) 2 18) 1)))
  let w := (Nat.xor w (Nat.land (Nat.shiftLeft w 2) (Nat.shiftLeft (Slabs.blow (Nat.sub (Nat.shiftLeft 1 2) 1) 4 17) 2)))
  let w := (Nat.xor w (Nat.land (Nat.shiftLeft w 4) (Nat.shiftLeft (Slabs.blow (Nat.sub (Nat.shiftLeft 1 4) 1) 8 16) 4)))
  let w := (Nat.xor w (Nat.land (Nat.shiftLeft w 8) (Nat.shiftLeft (Slabs.blow (Nat.sub (Nat.shiftLeft 1 8) 1) 16 15) 8)))
  let w := (Nat.xor w (Nat.land (Nat.shiftLeft w 16) (Nat.shiftLeft (Slabs.blow (Nat.sub (Nat.shiftLeft 1 16) 1) 32 14) 16)))
  let w := (Nat.xor w (Nat.land (Nat.shiftLeft w 32) (Nat.shiftLeft (Slabs.blow (Nat.sub (Nat.shiftLeft 1 32) 1) 64 13) 32)))
  let w := (Nat.xor w (Nat.land (Nat.shiftLeft w 64) (Nat.shiftLeft (Slabs.blow (Nat.sub (Nat.shiftLeft 1 64) 1) 128 12) 64)))
  let w := (Nat.xor w (Nat.land (Nat.shiftLeft w 128) (Nat.shiftLeft (Slabs.blow (Nat.sub (Nat.shiftLeft 1 128) 1) 256 11) 128)))
  let w := (Nat.xor w (Nat.land (Nat.shiftLeft w 256) (Nat.shiftLeft (Slabs.blow (Nat.sub (Nat.shiftLeft 1 256) 1) 512 10) 256)))
  let w := (Nat.xor w (Nat.land (Nat.shiftLeft w 512) (Nat.shiftLeft (Slabs.blow (Nat.sub (Nat.shiftLeft 1 512) 1) 1024 9) 512)))
  let w := (Nat.xor w (Nat.land (Nat.shiftLeft w 1024) (Nat.shiftLeft (Slabs.blow (Nat.sub (Nat.shiftLeft 1 1024) 1) 2048 8) 1024)))
  let w := (Nat.xor w (Nat.land (Nat.shiftLeft w 2048) (Nat.shiftLeft (Slabs.blow (Nat.sub (Nat.shiftLeft 1 2048) 1) 4096 7) 2048)))
  let w := (Nat.xor w (Nat.land (Nat.shiftLeft w 4096) (Nat.shiftLeft (Slabs.blow (Nat.sub (Nat.shiftLeft 1 4096) 1) 8192 6) 4096)))
  w

def cuts (i : Nat) := (Slabs.blow ((1 <<< (1 <<< i))-1) (2*(1 <<< i)) (18-i)) <<< (1 <<< i)
theorem cutEq : ∀ i : Fin 13, cuts i.val = tiles i.val := by decide +kernel
theorem sameRefresh (w : Nat) : refresh w = transform w := by
  have ee : (fun (w : Nat) (i : Fin 13) => adjust w i.val) =
      (fun (w : Nat) (i : Fin 13) => w ^^^ ((w <<< (1 <<< i.val)) &&& cuts i.val)) := by
    funext w i;rw [cutEq,adjust]
  rw [transform,ee]
  rfl
def takeWord (w : Nat) := Scatter.gather (refresh w)
def squash (x : Vec) : List Nat :=
  [(takeWord (x.1) ||| ((takeWord (x.2.1) ||| ((takeWord (x.2.2.1) ||| ((takeWord (x.2.2.2.1) ||| ((takeWord (x.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| (0 <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)),
   (takeWord (x.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ||| ((takeWord (x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) ||| ((takeWord 0 ||| (0 <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024)) <<< 1024))]
def emitValues (t : Nat) := squash (loop t)
theorem sameKeep (w : Nat) : takeWord w = keep w := by rw [takeWord,sameRefresh]; rfl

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
set_option Elab.async false
set_option maxHeartbeats 300000
set_option maxRecDepth 131072
set_option linter.all false
namespace Tint
open WireGrid FullCube
def ones : Nat := Nat.sub (Nat.shiftLeft 1 524288) 1
def flip (b : Bool) (w : Nat) := if b then ones ^^^ w else w

theorem plus (a b : Bool) (x y : Nat) :
    flip a x ^^^ flip b y = flip (a ^^ b) (x ^^^ y) := by
  cases a <;> cases b <;> simp only [flip,Bool.false_eq_true,ite_true,ite_false,
    Bool.false_xor,Bool.xor_false,Bool.xor_self]
  · rw [Nat.xor_left_comm]
  · rw [Nat.xor_assoc]
  · rw [Nat.xor_assoc,Nat.xor_left_comm x,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem cancel (a b : Bool) (x : Nat) :
    flip a (flip b x) = flip (a ^^ b) x := by
  cases a <;> cases b <;> simp [flip,Nat.xor_assoc]

theorem full (i : Nat) : ones.testBit i = decide (i<524288) := by
  change ((1 <<< 524288)-1 : Nat).testBit i = _
  generalize 524288 = n
  rw [Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]


theorem turn (b : Bool) (x r : Nat) :
    rol (flip b x) r = flip b (rol x r) := by
  cases b
  · exact rfl
  · apply Nat.eq_of_testBit_eq
    intro i
    simp only [flip,ite_true,rol_all,Nat.testBit_xor,full]
    by_cases h : i < 524288
    · have ht : (if i<8192*(r%64) then i+(524288-8192*(r%64)) else i-8192*(r%64)) < 524288 := by
        split <;> omega
      simp only [decide_eq_true h,decide_eq_true ht,Bool.true_and]
    · simp only [decide_eq_false h,Bool.false_and,Bool.false_xor]
theorem short (x r i : Nat) (h : ones.testBit i = false) :
    (rol x r).testBit i = false := by
  have f := (full i).symm.trans h
  exact (rol_all x r i).trans (by rw [f];rfl)
end Tint
end

-- Chi
section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 131072
set_option linter.all false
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

def bitF (m : Nat) (a : Bool) (v : Nat) := if a then m ^^^ v else v
theorem bitRead (m : Nat) (a : Bool) (v i : Nat) :
    (bitF m a v).testBit i = ((m.testBit i && a) ^^ v.testBit i) := by
  cases a <;> simp [bitF,Nat.testBit_xor]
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
def back (u : Vec) (rc : Nat) : Vec :=
  (((u.1) ^^^ pair false (flip false (u.2.1)) (flip false (u.2.2.1))) ^^^ flip true rc, ((u.2.1) ^^^ pair false (flip true (u.2.2.1)) (flip false (u.2.2.2.1))), ((u.2.2.1) ^^^ pair true (flip false (u.2.2.2.1)) (flip false (u.2.2.2.2.1))), ((u.2.2.2.1) ^^^ pair false (flip false (u.2.2.2.2.1)) (flip false (u.1))), ((u.2.2.2.2.1) ^^^ pair true (flip false (u.1)) (flip false (u.2.1))), ((u.2.2.2.2.2.1) ^^^ pair false (flip false (u.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.1) ^^^ pair true (flip false (u.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.1) ^^^ pair false (flip false (u.2.2.2.2.2.2.2.2.1)) (flip true (u.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.1) ^^^ pair false (flip false (u.2.2.2.2.2.2.2.2.2.1)) (flip true (u.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.1) ^^^ pair true (flip true (u.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair true (flip false (u.2.2.2.2.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair false (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair true (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair false (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair true (flip false (u.2.2.2.2.2.2.2.2.2.2.1)) (flip true (u.2.2.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair true (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair false (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair true (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair true (flip true (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair false (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair true (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair true (flip true (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair false (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ pair true (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)) (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) ^^^ pair false (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (flip false (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))))
def nativeChi (u : Vec) (rc : Nat) : Vec :=
  (((u.1) ^^^ ((u.2.2.1) ^^^ ((u.2.1) &&& (u.2.2.1)))) ^^^ rc, ((u.2.1) ^^^ ((u.2.2.2.1) ^^^ ((u.2.2.1) &&& (u.2.2.2.1)))), ((u.2.2.1) ^^^ ((u.2.2.2.2.1) ^^^ ((u.2.2.2.1) &&& (u.2.2.2.2.1)))), ((u.2.2.2.1) ^^^ ((u.1) ^^^ ((u.2.2.2.2.1) &&& (u.1)))), ((u.2.2.2.2.1) ^^^ ((u.2.1) ^^^ ((u.1) &&& (u.2.1)))), ((u.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) &&& (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))), ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ^^^ ((u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) &&& (u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))))
def clean (a : Nat) : Prop := ∀ i, ones.testBit i = false → a.testBit i = false

theorem clean_all (v : Vec) (j : Fin 25) : clean ((fromVec (front v))[j.val]) := by
  fin_cases j <;> exact short _ _

theorem chi_aux (w : Vec) (rc : Nat) (h : ∀ j : Fin 25, clean ((fromVec w)[j.val])) :
    back (pre w) rc = tint (nativeChi w rc) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (?_))))))))))))))))))))))))
  · exact (congrArg (fun z => z ^^^ flip true rc) (mixBits ones false true false false _ _ _ (h 1) (h 2))).trans (plus false true _ rc)
  · exact mixBits ones true false false true _ _ _ (h 2) (h 3)
  · exact mixBits ones false false true true _ _ _ (h 3) (h 4)
  · exact mixBits ones false true false false _ _ _ (h 4) (h 0)
  · exact mixBits ones true false true false _ _ _ (h 0) (h 1)
  · exact mixBits ones true true false true _ _ _ (h 6) (h 7)
  · exact mixBits ones true false true false _ _ _ (h 7) (h 8)
  · exact mixBits ones false true true false _ _ _ (h 8) (h 9)
  · exact mixBits ones true true true true _ _ _ (h 9) (h 5)
  · exact mixBits ones true true true false _ _ _ (h 5) (h 6)
  · exact mixBits ones false false true true _ _ _ (h 11) (h 12)
  · exact mixBits ones false true false false _ _ _ (h 12) (h 13)
  · exact mixBits ones true false true false _ _ _ (h 13) (h 14)
  · exact mixBits ones false true false false _ _ _ (h 14) (h 10)
  · exact mixBits ones true false false false _ _ _ (h 10) (h 11)
  · exact mixBits ones true false true false _ _ _ (h 16) (h 17)
  · exact mixBits ones false true false false _ _ _ (h 17) (h 18)
  · exact mixBits ones true false true false _ _ _ (h 18) (h 19)
  · exact mixBits ones false true true true _ _ _ (h 19) (h 15)
  · exact mixBits ones true true false true _ _ _ (h 15) (h 16)
  · exact mixBits ones true false true false _ _ _ (h 21) (h 22)
  · exact mixBits ones false true true true _ _ _ (h 22) (h 23)
  · exact mixBits ones true true false true _ _ _ (h 23) (h 24)
  · exact mixBits ones true false true false _ _ _ (h 24) (h 20)
  · exact mixBits ones false true false false _ _ _ (h 20) (h 21)

theorem chi_eq (v : Vec) (rc : Nat) :
    back (pre (front v)) rc = tint (nativeChi (front v) rc) := chi_aux _ _ (clean_all v)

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

-- Finish
section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 131072
set_option linter.all false
namespace Tint
open Dense WireGrid ParallelStream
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
  let i2 := Nat.xor ones s2
  let i5 := Nat.xor ones s5
  let i9 := Nat.xor ones s9
  let i11 := Nat.xor ones s11
  let i19 := Nat.xor ones s19
  let i22 := Nat.xor ones s22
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


theorem emitStepEq (v : Vec) (rc : Nat) :
    active v (flip true rc) = jump v rc := by
  simp only [active,jump,back,front,flip,pair,Bool.false_eq_true,ite_true,ite_false]
  <;> rfl


def fastLow := (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft (Nat.div stripe (Nat.add (Nat.shiftLeft 1 1) 1)) 1) (Nat.lor (Nat.shiftLeft (Nat.div stripe (Nat.add (Nat.shiftLeft 1 2) 1)) 8194) (Nat.shiftLeft (Nat.div stripe (Nat.add (Nat.shiftLeft 1 4) 1)) 16388))) (Nat.lor (Nat.shiftLeft (Nat.div stripe (Nat.add (Nat.shiftLeft 1 8) 1)) 24584) (Nat.lor (Nat.shiftLeft (Nat.div stripe (Nat.add (Nat.shiftLeft 1 16) 1)) 32784) (Nat.shiftLeft (Nat.div stripe (Nat.add (Nat.shiftLeft 1 32) 1)) 40992)))) (Nat.lor (Nat.lor (Nat.shiftLeft (Nat.div stripe (Nat.add (Nat.shiftLeft 1 64) 1)) 49216) (Nat.lor (Nat.shiftLeft (Nat.div stripe (Nat.add (Nat.shiftLeft 1 128) 1)) 57472) (Nat.shiftLeft (Nat.div stripe (Nat.add (Nat.shiftLeft 1 256) 1)) 65792))) (Nat.lor (Nat.lor (Nat.shiftLeft (Nat.div stripe (Nat.add (Nat.shiftLeft 1 512) 1)) 74240) (Nat.shiftLeft (Nat.div stripe (Nat.add (Nat.shiftLeft 1 1024) 1)) 82944)) (Nat.lor (Nat.shiftLeft (Nat.div stripe (Nat.add (Nat.shiftLeft 1 2048) 1)) 92160) (Nat.shiftLeft (Nat.div stripe (Nat.add (Nat.shiftLeft 1 4096) 1)) 102400)))))
theorem lowEq : fastLow = WireGrid.low := by decide +kernel
def fastSeed (t : Nat) := fastLow ||| broadcast ((t%8192) <<< 13)
theorem seedEq (t : Nat) : fastSeed t = first t := by rw [fastSeed,lowEq];rfl
def fastStart (t : Nat) : Vec := (fastSeed t, stripe <<< 8192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
theorem startEq (t : Nat) : fastStart t = Dense.start t := by
  have e : stripe <<< 8192 = broadcast 2 := by decide +kernel
  rw [fastStart,e,seedEq];rfl

def rc0 := (Nat.xor ones stripe)
def rc1 := (Nat.xor ones (Nat.lor (Nat.shiftLeft stripe 8192) (Nat.lor (Nat.shiftLeft stripe 57344) (Nat.shiftLeft stripe 122880))))
def rc2 := (Nat.xor ones (Nat.lor (Nat.lor (Nat.shiftLeft stripe 8192) (Nat.shiftLeft stripe 24576)) (Nat.lor (Nat.shiftLeft stripe 57344) (Nat.lor (Nat.shiftLeft stripe 122880) (Nat.shiftLeft stripe 516096)))))
def rc3 := (Nat.xor ones (Nat.lor (Nat.shiftLeft stripe 122880) (Nat.lor (Nat.shiftLeft stripe 253952) (Nat.shiftLeft stripe 516096))))
def rc4 := (Nat.xor ones (Nat.lor (Nat.lor stripe (Nat.shiftLeft stripe 8192)) (Nat.lor (Nat.shiftLeft stripe 24576) (Nat.lor (Nat.shiftLeft stripe 57344) (Nat.shiftLeft stripe 122880)))))
def rc5 := (Nat.xor ones (Nat.lor stripe (Nat.shiftLeft stripe 253952)))
def rc6 := (Nat.xor ones (Nat.lor (Nat.lor stripe (Nat.shiftLeft stripe 57344)) (Nat.lor (Nat.shiftLeft stripe 122880) (Nat.lor (Nat.shiftLeft stripe 253952) (Nat.shiftLeft stripe 516096)))))
def rc7 := (Nat.xor ones (Nat.lor (Nat.lor stripe (Nat.shiftLeft stripe 24576)) (Nat.lor (Nat.shiftLeft stripe 122880) (Nat.shiftLeft stripe 516096))))
def rc8 := (Nat.xor ones (Nat.lor (Nat.shiftLeft stripe 8192) (Nat.lor (Nat.shiftLeft stripe 24576) (Nat.shiftLeft stripe 57344))))
def rc9 := (Nat.xor ones (Nat.lor (Nat.shiftLeft stripe 24576) (Nat.shiftLeft stripe 57344)))
def rc10 := (Nat.xor ones (Nat.lor (Nat.lor stripe (Nat.shiftLeft stripe 24576)) (Nat.lor (Nat.shiftLeft stripe 122880) (Nat.shiftLeft stripe 253952))))
def rc11 := (Nat.xor ones (Nat.lor (Nat.shiftLeft stripe 8192) (Nat.lor (Nat.shiftLeft stripe 24576) (Nat.shiftLeft stripe 253952))))
def rc12 := (Nat.xor ones (Nat.lor (Nat.lor stripe (Nat.lor (Nat.shiftLeft stripe 8192) (Nat.shiftLeft stripe 24576))) (Nat.lor (Nat.shiftLeft stripe 57344) (Nat.lor (Nat.shiftLeft stripe 122880) (Nat.shiftLeft stripe 253952)))))
def rc13 := (Nat.xor ones (Nat.lor (Nat.lor stripe (Nat.shiftLeft stripe 8192)) (Nat.lor (Nat.shiftLeft stripe 24576) (Nat.lor (Nat.shiftLeft stripe 57344) (Nat.shiftLeft stripe 516096)))))
def rc14 := (Nat.xor ones (Nat.lor (Nat.lor stripe (Nat.shiftLeft stripe 24576)) (Nat.lor (Nat.shiftLeft stripe 57344) (Nat.lor (Nat.shiftLeft stripe 122880) (Nat.shiftLeft stripe 516096)))))
def rc15 := (Nat.xor ones (Nat.lor (Nat.lor stripe (Nat.shiftLeft stripe 8192)) (Nat.lor (Nat.shiftLeft stripe 122880) (Nat.shiftLeft stripe 516096))))
def rc16 := (Nat.xor ones (Nat.lor (Nat.shiftLeft stripe 8192) (Nat.lor (Nat.shiftLeft stripe 122880) (Nat.shiftLeft stripe 516096))))
def rc17 := (Nat.xor ones (Nat.lor (Nat.shiftLeft stripe 57344) (Nat.shiftLeft stripe 516096)))
def rc18 := (Nat.xor ones (Nat.lor (Nat.shiftLeft stripe 8192) (Nat.lor (Nat.shiftLeft stripe 24576) (Nat.shiftLeft stripe 122880))))
def rc19 := (Nat.xor ones (Nat.lor (Nat.lor (Nat.shiftLeft stripe 8192) (Nat.shiftLeft stripe 24576)) (Nat.lor (Nat.shiftLeft stripe 253952) (Nat.shiftLeft stripe 516096))))
def rc20 := (Nat.xor ones (Nat.lor (Nat.lor stripe (Nat.shiftLeft stripe 57344)) (Nat.lor (Nat.shiftLeft stripe 122880) (Nat.lor (Nat.shiftLeft stripe 253952) (Nat.shiftLeft stripe 516096)))))
def rc21 := (Nat.xor ones (Nat.lor (Nat.shiftLeft stripe 57344) (Nat.lor (Nat.shiftLeft stripe 122880) (Nat.shiftLeft stripe 516096))))
def rc22 := (Nat.xor ones (Nat.lor stripe (Nat.shiftLeft stripe 253952)))
def rc23 := (Nat.xor ones (Nat.lor (Nat.lor (Nat.shiftLeft stripe 24576) (Nat.shiftLeft stripe 122880)) (Nat.lor (Nat.shiftLeft stripe 253952) (Nat.shiftLeft stripe 516096))))
def allRC : List Nat := [rc0,rc1,rc2,rc3,rc4,rc5,rc6,rc7,rc8,rc9,rc10,rc11,rc12,rc13,rc14,rc15,rc16,rc17,rc18,rc19,rc20,rc21,rc22,rc23]


theorem rcEq : allRC = Bound24.RC.map (fun rc => flip true (rcWord rc)) := by
  decide +kernel
def speed (t : Nat) := tint (allRC.foldl active (tint (fastStart t)))

theorem mapFold {α β γ : Type} (a b : α → β) (f g : γ → β → γ)
    (h : ∀ x t, f x (a t) = g x (b t)) (v : γ) (l : List α) :
    (l.map a).foldl f v = (l.map b).foldl g v := by
  induction l generalizing v with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.foldl_cons,h,ih]

theorem loopEq (v : Vec) (l : List Bound24.Lane) :
    (l.map (fun c => flip true (rcWord c))).foldl active v =
    (l.map rcWord).foldl jump v :=
  mapFold (fun c => flip true (rcWord c)) rcWord active jump
    (fun w c => emitStepEq w (rcWord c)) v l
theorem mapEq (xs : List Nat) (v : Vec) (xs' : List Bound24.Lane) (e : xs=xs'.map (fun c=>flip true (rcWord c))) (u : Vec) (hv : v = u) :
    tint (xs.foldl active (tint v)) = tint ((xs'.map rcWord).foldl jump (tint u)) := by
  subst xs; subst v; exact congrArg tint (loopEq _ _)
theorem speedEq (t : Nat) : speed t = Dense.loop t :=
  (mapEq allRC (fastStart t) Bound24.RC rcEq (Dense.start t) (startEq t)).trans (same t)

def squeezed (t : Nat) := Brisk.squash (speed t)
theorem squeezed_eq (t : Nat) : squeezed t = compress t := by
  exact (congrArg Brisk.squash (speedEq t)).trans (Brisk.same t)
end Tint
end

-- Bounds2
section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 131072
set_option linter.all false
namespace Tint
open Dense WireGrid ParallelStream FullCube
local infixl:33 " +++ " => Nat.xor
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
theorem clean_fields (f : Nat → Nat) (b : ∀ i,f i<2^8192) (k i : Nat)
    (h : 8192*k ≤ i) : (fields f 8192 k).testBit i = false := by
  induction k generalizing f i with
  | zero => simp [fields]
  | succ k ih =>
    have hl : 8192 ≤ i := by omega
    have hz := Nat.testBit_lt_two_pow ((b 0).trans_le (Nat.pow_le_pow_right (by decide : 0<2) hl))
    rw [fields,Nat.testBit_or,hz,Nat.testBit_shiftLeft]
    simp only [ih (fun j => f (j+1)) (fun j => b (j+1)) (i-8192) (by omega),Bool.and_false,Bool.or_self]
theorem clean_broad (a : Nat) : clean (broadcast a) := by
  intro i h
  rw [full,decide_eq_false_iff_not] at h
  simp only [broadcast,Balanced.subtree_ok,Balanced.rangeF,Nat.zero_add]
  apply clean_fields _ _ _ _ (Nat.le_of_not_lt h)
  intro j; unfold broad
  split
  · exact stripe_lt
  · exact Nat.two_pow_pos _
theorem clean_seed (t : Nat) : clean (fastSeed t) :=
  clean_o (clean_lt (by decide +kernel : fastLow < 2^524288)) (clean_broad _)

def slim (x r : Nat) :=
  let d := 8192*(r%64)
  let c := 524288-d
  if r=0 then x else Nat.lor (Nat.shiftLeft (Nat.land x (Nat.sub (Nat.shiftLeft 1 c) 1)) d) (Nat.shiftRight x c)

theorem slim_eq {x : Nat} (r : Nat) (h : clean x) : slim x r = rol x r := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hv (j : Nat) (hj : 524288≤j) : x.testBit j=false :=
    h j ((full j).trans (decide_eq_false (Nat.not_lt.mpr hj)))
  by_cases z : r=0
  · rw [rol_all,z]
    simp only [slim,ite_true,Nat.zero_mod,Nat.mul_zero,Nat.not_lt_zero,ite_false,Nat.sub_zero]
    by_cases hi : i < 524288
    · rw [decide_eq_true hi]; rfl
    · rw [hv i (by omega),Bool.and_false]
  · have e : slim x r = ((x &&& ((1 <<< (524288-8192*(r%64)))-1)) <<< (8192*(r%64))) ||| (x >>> (524288-8192*(r%64))) := by
      simp only [slim,z,ite_false];rfl
    simp only [e,rol,Nat.testBit_or,Nat.testBit_shiftRight,
      Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
    by_cases sm : i < 8192*(r%64)
    · rw [decide_eq_true sm,Bool.and_true]
    · rw [hv _ (by omega),Bool.false_and]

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
theorem tight0 (t : Nat) : tight (tint (fastStart t)) := by
  have hs := clean_seed t
  have hp : clean (stripe <<< 8192) := clean_lt (by decide +kernel)
  simp only [tight,tint,fastStart,flip,ite_true,ite_false,Bool.false_eq_true]
  exact ⟨clean_x clean_1 hs, clean_x clean_1 hp, clean_x clean_1 clean_z, clean_z, clean_z, clean_x clean_1 clean_z, clean_z, clean_z, clean_x clean_1 clean_z, clean_z, clean_x clean_1 clean_z, clean_z, clean_z, clean_z, clean_z, clean_z, clean_z, clean_z, clean_x clean_1 clean_z, clean_x clean_1 clean_z, clean_z, clean_x clean_1 clean_z, clean_x clean_1 clean_z, clean_z, clean_z⟩

end Tint
end

-- FlowCore
section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 131072
set_option linter.all false
namespace Flow
open Dense ParallelStream Tint
open WireGrid (rol)
local infixl:33 " +++ " => Nat.xor
theorem clean_r (a r : Nat) : clean (rol a r) := short a r
abbrev K (α : Type) := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α
def send {α : Type} (v : Vec) (f : K α) := f (v.1) (v.2.1) (v.2.2.1) (v.2.2.2.1) (v.2.2.2.2.1) (v.2.2.2.2.2.1) (v.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
def finish : K (List Nat) := fun g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 => Brisk.squash (tint (g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24))
def advance {α : Type} (rc : Nat) (f : K α) : K α := fun g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 =>
  let c0 := g0 +++ g5 +++ g10 +++ g15 +++ g20
  let c1 := g1 +++ g6 +++ g11 +++ g16 +++ g21
  let c2 := g2 +++ g7 +++ g12 +++ g17 +++ g22
  let c3 := g3 +++ g8 +++ g13 +++ g18 +++ g23
  let c4 := g4 +++ g9 +++ g14 +++ g19 +++ g24
  let d0 := c4 +++ (Nat.lor (Nat.shiftLeft (Nat.land c1 (Nat.sub (Nat.shiftLeft 1 516096) 1)) 8192) (Nat.shiftRight c1 516096))
  let d1 := c0 +++ (Nat.lor (Nat.shiftLeft (Nat.land c2 (Nat.sub (Nat.shiftLeft 1 516096) 1)) 8192) (Nat.shiftRight c2 516096))
  let d2 := c1 +++ (Nat.lor (Nat.shiftLeft (Nat.land c3 (Nat.sub (Nat.shiftLeft 1 516096) 1)) 8192) (Nat.shiftRight c3 516096))
  let d3 := c2 +++ (Nat.lor (Nat.shiftLeft (Nat.land c4 (Nat.sub (Nat.shiftLeft 1 516096) 1)) 8192) (Nat.shiftRight c4 516096))
  let d4 := c3 +++ (Nat.lor (Nat.shiftLeft (Nat.land c0 (Nat.sub (Nat.shiftLeft 1 516096) 1)) 8192) (Nat.shiftRight c0 516096))
  let s0 := (g0 +++ d0)
  let s1 := (Nat.lor (Nat.shiftLeft (Nat.land (g6 +++ d1) (Nat.sub (Nat.shiftLeft 1 163840) 1)) 360448) (Nat.shiftRight (g6 +++ d1) 163840))
  let s2 := (Nat.lor (Nat.shiftLeft (Nat.land (g12 +++ d2) (Nat.sub (Nat.shiftLeft 1 172032) 1)) 352256) (Nat.shiftRight (g12 +++ d2) 172032))
  let s3 := (Nat.lor (Nat.shiftLeft (Nat.land (g18 +++ d3) (Nat.sub (Nat.shiftLeft 1 352256) 1)) 172032) (Nat.shiftRight (g18 +++ d3) 352256))
  let s4 := (Nat.lor (Nat.shiftLeft (Nat.land (g24 +++ d4) (Nat.sub (Nat.shiftLeft 1 409600) 1)) 114688) (Nat.shiftRight (g24 +++ d4) 409600))
  let s5 := (Nat.lor (Nat.shiftLeft (Nat.land (g3 +++ d3) (Nat.sub (Nat.shiftLeft 1 294912) 1)) 229376) (Nat.shiftRight (g3 +++ d3) 294912))
  let s6 := (Nat.lor (Nat.shiftLeft (Nat.land (g9 +++ d4) (Nat.sub (Nat.shiftLeft 1 360448) 1)) 163840) (Nat.shiftRight (g9 +++ d4) 360448))
  let s7 := (Nat.lor (Nat.shiftLeft (Nat.land (g10 +++ d0) (Nat.sub (Nat.shiftLeft 1 499712) 1)) 24576) (Nat.shiftRight (g10 +++ d0) 499712))
  let s8 := (Nat.lor (Nat.shiftLeft (Nat.land (g16 +++ d1) (Nat.sub (Nat.shiftLeft 1 155648) 1)) 368640) (Nat.shiftRight (g16 +++ d1) 155648))
  let s9 := (Nat.lor (Nat.shiftLeft (Nat.land (g22 +++ d2) (Nat.sub (Nat.shiftLeft 1 24576) 1)) 499712) (Nat.shiftRight (g22 +++ d2) 24576))
  let s10 := (Nat.lor (Nat.shiftLeft (Nat.land (g1 +++ d1) (Nat.sub (Nat.shiftLeft 1 516096) 1)) 8192) (Nat.shiftRight (g1 +++ d1) 516096))
  let s11 := (Nat.lor (Nat.shiftLeft (Nat.land (g7 +++ d2) (Nat.sub (Nat.shiftLeft 1 475136) 1)) 49152) (Nat.shiftRight (g7 +++ d2) 475136))
  let s12 := (Nat.lor (Nat.shiftLeft (Nat.land (g13 +++ d3) (Nat.sub (Nat.shiftLeft 1 319488) 1)) 204800) (Nat.shiftRight (g13 +++ d3) 319488))
  let s13 := (Nat.lor (Nat.shiftLeft (Nat.land (g19 +++ d4) (Nat.sub (Nat.shiftLeft 1 458752) 1)) 65536) (Nat.shiftRight (g19 +++ d4) 458752))
  let s14 := (Nat.lor (Nat.shiftLeft (Nat.land (g20 +++ d0) (Nat.sub (Nat.shiftLeft 1 376832) 1)) 147456) (Nat.shiftRight (g20 +++ d0) 376832))
  let s15 := (Nat.lor (Nat.shiftLeft (Nat.land (g4 +++ d4) (Nat.sub (Nat.shiftLeft 1 303104) 1)) 221184) (Nat.shiftRight (g4 +++ d4) 303104))
  let s16 := (Nat.lor (Nat.shiftLeft (Nat.land (g5 +++ d0) (Nat.sub (Nat.shiftLeft 1 229376) 1)) 294912) (Nat.shiftRight (g5 +++ d0) 229376))
  let s17 := (Nat.lor (Nat.shiftLeft (Nat.land (g11 +++ d1) (Nat.sub (Nat.shiftLeft 1 442368) 1)) 81920) (Nat.shiftRight (g11 +++ d1) 442368))
  let s18 := (Nat.lor (Nat.shiftLeft (Nat.land (g17 +++ d2) (Nat.sub (Nat.shiftLeft 1 401408) 1)) 122880) (Nat.shiftRight (g17 +++ d2) 401408))
  let s19 := (Nat.lor (Nat.shiftLeft (Nat.land (g23 +++ d3) (Nat.sub (Nat.shiftLeft 1 65536) 1)) 458752) (Nat.shiftRight (g23 +++ d3) 65536))
  let s20 := (Nat.lor (Nat.shiftLeft (Nat.land (g2 +++ d2) (Nat.sub (Nat.shiftLeft 1 16384) 1)) 507904) (Nat.shiftRight (g2 +++ d2) 16384))
  let s21 := (Nat.lor (Nat.shiftLeft (Nat.land (g8 +++ d3) (Nat.sub (Nat.shiftLeft 1 73728) 1)) 450560) (Nat.shiftRight (g8 +++ d3) 73728))
  let s22 := (Nat.lor (Nat.shiftLeft (Nat.land (g14 +++ d4) (Nat.sub (Nat.shiftLeft 1 204800) 1)) 319488) (Nat.shiftRight (g14 +++ d4) 204800))
  let s23 := (Nat.lor (Nat.shiftLeft (Nat.land (g15 +++ d0) (Nat.sub (Nat.shiftLeft 1 188416) 1)) 335872) (Nat.shiftRight (g15 +++ d0) 188416))
  let s24 := (Nat.lor (Nat.shiftLeft (Nat.land (g21 +++ d1) (Nat.sub (Nat.shiftLeft 1 507904) 1)) 16384) (Nat.shiftRight (g21 +++ d1) 507904))
  f (s0 +++ (Nat.land s1 s2) +++ rc) (s1 +++ (Nat.land (Nat.xor ones s2) s3)) (s2 +++ (Nat.lor s3 s4)) (s3 +++ (Nat.land s4 s0)) (s4 +++ (Nat.lor s0 s1)) (s5 +++ (Nat.land s6 s7)) (s6 +++ (Nat.lor s7 s8)) (s7 +++ (Nat.land s8 (Nat.xor ones s9))) (s8 +++ (Nat.land s9 (Nat.xor ones s5))) (s9 +++ (Nat.lor (Nat.xor ones s5) s6)) (s10 +++ (Nat.lor s11 s12)) (s11 +++ (Nat.land s12 s13)) (s12 +++ (Nat.lor s13 s14)) (s13 +++ (Nat.land s14 s10)) (s14 +++ (Nat.lor s10 (Nat.xor ones s11))) (s15 +++ (Nat.lor s16 s17)) (s16 +++ (Nat.land s17 s18)) (s17 +++ (Nat.lor s18 s19)) (s18 +++ (Nat.lor (Nat.xor ones s19) s15)) (s19 +++ (Nat.land s15 s16)) (s20 +++ (Nat.lor s21 s22)) (s21 +++ (Nat.lor (Nat.xor ones s22) s23)) (s22 +++ (Nat.land s23 s24)) (s23 +++ (Nat.lor s24 s20)) (s24 +++ (Nat.land s20 s21))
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
  let d0 := c4 +++ slim c1 1
  let d1 := c0 +++ slim c2 1
  let d2 := c1 +++ slim c3 1
  let d3 := c2 +++ slim c4 1
  let d4 := c3 +++ slim c0 1
  let s0 := slim (g0 +++ d0) 0
  let s1 := slim (g6 +++ d1) 44
  let s2 := slim (g12 +++ d2) 43
  let s3 := slim (g18 +++ d3) 21
  let s4 := slim (g24 +++ d4) 14
  let s5 := slim (g3 +++ d3) 28
  let s6 := slim (g9 +++ d4) 20
  let s7 := slim (g10 +++ d0) 3
  let s8 := slim (g16 +++ d1) 45
  let s9 := slim (g22 +++ d2) 61
  let s10 := slim (g1 +++ d1) 1
  let s11 := slim (g7 +++ d2) 6
  let s12 := slim (g13 +++ d3) 25
  let s13 := slim (g19 +++ d4) 8
  let s14 := slim (g20 +++ d0) 18
  let s15 := slim (g4 +++ d4) 27
  let s16 := slim (g5 +++ d0) 36
  let s17 := slim (g11 +++ d1) 10
  let s18 := slim (g17 +++ d2) 15
  let s19 := slim (g23 +++ d3) 56
  let s20 := slim (g2 +++ d2) 62
  let s21 := slim (g8 +++ d3) 55
  let s22 := slim (g14 +++ d4) 39
  let s23 := slim (g15 +++ d0) 41
  let s24 := slim (g21 +++ d1) 2
  let i2 := Nat.xor ones s2
  let i5 := Nat.xor ones s5
  let i9 := Nat.xor ones s9
  let i11 := Nat.xor ones s11
  let i19 := Nat.xor ones s19
  let i22 := Nat.xor ones s22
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


theorem mask1 (a : Nat) : slim a 1 = (Nat.lor (Nat.shiftLeft (Nat.land a (Nat.sub (Nat.shiftLeft 1 516096) 1)) 8192) (Nat.shiftRight a 516096)) := by simp only [slim]; try (split <;> first | rfl | contradiction)
theorem mask0 (a : Nat) : slim a 0 = a := by simp only [slim]; try (split <;> first | rfl | contradiction)
theorem mask44 (a : Nat) : slim a 44 = (Nat.lor (Nat.shiftLeft (Nat.land a (Nat.sub (Nat.shiftLeft 1 163840) 1)) 360448) (Nat.shiftRight a 163840)) := by simp only [slim]; try (split <;> first | rfl | contradiction)
theorem mask43 (a : Nat) : slim a 43 = (Nat.lor (Nat.shiftLeft (Nat.land a (Nat.sub (Nat.shiftLeft 1 172032) 1)) 352256) (Nat.shiftRight a 172032)) := by simp only [slim]; try (split <;> first | rfl | contradiction)
theorem mask21 (a : Nat) : slim a 21 = (Nat.lor (Nat.shiftLeft (Nat.land a (Nat.sub (Nat.shiftLeft 1 352256) 1)) 172032) (Nat.shiftRight a 352256)) := by simp only [slim]; try (split <;> first | rfl | contradiction)
theorem mask14 (a : Nat) : slim a 14 = (Nat.lor (Nat.shiftLeft (Nat.land a (Nat.sub (Nat.shiftLeft 1 409600) 1)) 114688) (Nat.shiftRight a 409600)) := by simp only [slim]; try (split <;> first | rfl | contradiction)
theorem mask28 (a : Nat) : slim a 28 = (Nat.lor (Nat.shiftLeft (Nat.land a (Nat.sub (Nat.shiftLeft 1 294912) 1)) 229376) (Nat.shiftRight a 294912)) := by simp only [slim]; try (split <;> first | rfl | contradiction)
theorem mask20 (a : Nat) : slim a 20 = (Nat.lor (Nat.shiftLeft (Nat.land a (Nat.sub (Nat.shiftLeft 1 360448) 1)) 163840) (Nat.shiftRight a 360448)) := by simp only [slim]; try (split <;> first | rfl | contradiction)
theorem mask3 (a : Nat) : slim a 3 = (Nat.lor (Nat.shiftLeft (Nat.land a (Nat.sub (Nat.shiftLeft 1 499712) 1)) 24576) (Nat.shiftRight a 499712)) := by simp only [slim]; try (split <;> first | rfl | contradiction)
theorem mask45 (a : Nat) : slim a 45 = (Nat.lor (Nat.shiftLeft (Nat.land a (Nat.sub (Nat.shiftLeft 1 155648) 1)) 368640) (Nat.shiftRight a 155648)) := by simp only [slim]; try (split <;> first | rfl | contradiction)
theorem mask61 (a : Nat) : slim a 61 = (Nat.lor (Nat.shiftLeft (Nat.land a (Nat.sub (Nat.shiftLeft 1 24576) 1)) 499712) (Nat.shiftRight a 24576)) := by simp only [slim]; try (split <;> first | rfl | contradiction)
theorem mask6 (a : Nat) : slim a 6 = (Nat.lor (Nat.shiftLeft (Nat.land a (Nat.sub (Nat.shiftLeft 1 475136) 1)) 49152) (Nat.shiftRight a 475136)) := by simp only [slim]; try (split <;> first | rfl | contradiction)
theorem mask25 (a : Nat) : slim a 25 = (Nat.lor (Nat.shiftLeft (Nat.land a (Nat.sub (Nat.shiftLeft 1 319488) 1)) 204800) (Nat.shiftRight a 319488)) := by simp only [slim]; try (split <;> first | rfl | contradiction)
theorem mask8 (a : Nat) : slim a 8 = (Nat.lor (Nat.shiftLeft (Nat.land a (Nat.sub (Nat.shiftLeft 1 458752) 1)) 65536) (Nat.shiftRight a 458752)) := by simp only [slim]; try (split <;> first | rfl | contradiction)
theorem mask18 (a : Nat) : slim a 18 = (Nat.lor (Nat.shiftLeft (Nat.land a (Nat.sub (Nat.shiftLeft 1 376832) 1)) 147456) (Nat.shiftRight a 376832)) := by simp only [slim]; try (split <;> first | rfl | contradiction)
theorem mask27 (a : Nat) : slim a 27 = (Nat.lor (Nat.shiftLeft (Nat.land a (Nat.sub (Nat.shiftLeft 1 303104) 1)) 221184) (Nat.shiftRight a 303104)) := by simp only [slim]; try (split <;> first | rfl | contradiction)
theorem mask36 (a : Nat) : slim a 36 = (Nat.lor (Nat.shiftLeft (Nat.land a (Nat.sub (Nat.shiftLeft 1 229376) 1)) 294912) (Nat.shiftRight a 229376)) := by simp only [slim]; try (split <;> first | rfl | contradiction)
theorem mask10 (a : Nat) : slim a 10 = (Nat.lor (Nat.shiftLeft (Nat.land a (Nat.sub (Nat.shiftLeft 1 442368) 1)) 81920) (Nat.shiftRight a 442368)) := by simp only [slim]; try (split <;> first | rfl | contradiction)
theorem mask15 (a : Nat) : slim a 15 = (Nat.lor (Nat.shiftLeft (Nat.land a (Nat.sub (Nat.shiftLeft 1 401408) 1)) 122880) (Nat.shiftRight a 401408)) := by simp only [slim]; try (split <;> first | rfl | contradiction)
theorem mask56 (a : Nat) : slim a 56 = (Nat.lor (Nat.shiftLeft (Nat.land a (Nat.sub (Nat.shiftLeft 1 65536) 1)) 458752) (Nat.shiftRight a 65536)) := by simp only [slim]; try (split <;> first | rfl | contradiction)
theorem mask62 (a : Nat) : slim a 62 = (Nat.lor (Nat.shiftLeft (Nat.land a (Nat.sub (Nat.shiftLeft 1 16384) 1)) 507904) (Nat.shiftRight a 16384)) := by simp only [slim]; try (split <;> first | rfl | contradiction)
theorem mask55 (a : Nat) : slim a 55 = (Nat.lor (Nat.shiftLeft (Nat.land a (Nat.sub (Nat.shiftLeft 1 73728) 1)) 450560) (Nat.shiftRight a 73728)) := by simp only [slim]; try (split <;> first | rfl | contradiction)
theorem mask39 (a : Nat) : slim a 39 = (Nat.lor (Nat.shiftLeft (Nat.land a (Nat.sub (Nat.shiftLeft 1 204800) 1)) 319488) (Nat.shiftRight a 204800)) := by simp only [slim]; try (split <;> first | rfl | contradiction)
theorem mask41 (a : Nat) : slim a 41 = (Nat.lor (Nat.shiftLeft (Nat.land a (Nat.sub (Nat.shiftLeft 1 188416) 1)) 335872) (Nat.shiftRight a 188416)) := by simp only [slim]; try (split <;> first | rfl | contradiction)
theorem mask2 (a : Nat) : slim a 2 = (Nat.lor (Nat.shiftLeft (Nat.land a (Nat.sub (Nat.shiftLeft 1 507904) 1)) 16384) (Nat.shiftRight a 507904)) := by simp only [slim]; try (split <;> first | rfl | contradiction)
theorem job_eq (g : Vec) (rc : Nat) : jobs g rc = sweep g rc := by
  simp only [sweep,jobs,send,advance,collect,mask1,mask0,mask44,mask43,mask21,mask14,mask28,mask20,mask3,mask45,mask61,mask6,mask25,mask8,mask18,mask27,mask36,mask10,mask15,mask56,mask62,mask55,mask39,mask41,mask2]
theorem intact {g : Vec} (hg : tight g) (rc : Nat) : jobs g rc = active g rc := by
  rw [job_eq]
  rcases hg with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  simp (disch := repeat first | assumption | apply clean_x | apply clean_r) only [sweep,active,slim_eq]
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
end Flow
end

-- FlowSeed
section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 131072
set_option linter.all false
set_option exponentiation.threshold 16384
namespace Flow
open Dense Tint WireGrid ParallelStream FullCube
def steps (t : Nat) := fields (broad t) 8192 13 <<< 106496
open Balanced
theorem rangeEq {f g : Nat → Nat} (w a b n : Nat)
    (h : ∀ i<n, f (a+i)=g (b+i)) : rangeF f w a n=rangeF g w b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [succR,succR]
    have e := h 0 (by omega)
    have g' := ih (a+1) (b+1) (by
      intro i hi
      rw [show a+1+i=a+(i+1) by omega,show b+1+i=b+(i+1) by omega]
      exact h (i+1) (by omega))
    rw [g',show f a=g b from e]
theorem wholeZero (w a n : Nat) : rangeF (fun _=>0) w a n = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [succR,ih,Nat.zero_shiftLeft,Nat.zero_or]
theorem fastSteps (t : Nat) : steps t=broadcast ((t%8192) <<< 13) := by
  let f := broad ((t%8192) <<< 13)
  have eq (i : Nat) : f i=(if 13≤ i ∧ i<26 then broad t (i-13) else 0) := by
    unfold f broad
    change (if ((t%2^13) <<< 13).testBit i then stripe else 0)=_
    rw [Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow]
    by_cases lo : 13≤ i
    · simp [lo,show i-13<13 ↔ i<26 by omega];split <;> simp_all
    · simp [lo]
  have e0 : rangeF f 8192 0 13=0 := by
    apply Eq.trans _ (wholeZero 8192 0 13);apply rangeEq;intro i hi;rw [eq];simp [show ¬ 13 ≤ i by omega]
  have e1 : rangeF f 8192 13 13=rangeF (broad t) 8192 0 13 := by
    apply rangeEq;intro i hi;rw [eq];simp [show 13+i<26 by omega]
  have e2 : rangeF f 8192 26 38=0 := by
    apply Eq.trans _ (wholeZero 8192 26 38);apply rangeEq;intro i hi;rw [eq];simp [show ¬26+i<26 by omega]
  rw [broadcast,subtree_ok]
  change steps t=rangeF f 8192 0 (13+(13+38))
  rw [appendR,appendR _ _ _ 13 38,e0]
  change steps t = 0 ||| ((rangeF f 8192 13 13 ||| (rangeF f 8192 26 38 <<< 106496)) <<< 106496)
  rw [e2,e1,Nat.zero_shiftLeft,Nat.or_zero,Nat.zero_or]
  have hh : rangeF (broad t) 8192 0 13=fields (broad t) 8192 13 := by
    unfold rangeF
    rw [show (fun i => broad t (0+i))=broad t by funext i; rw [Nat.zero_add]]
  exact congrArg (fun u : Nat => u <<< 106496) hh.symm
def startFrom (t : Nat) : Vec :=
  ((Nat.lor fastLow (steps t)), Nat.shiftLeft stripe 8192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
theorem startFrom_eq (t : Nat) : startFrom t = fastStart t := by
  rw [startFrom,fastSteps];rfl
def chain := (advance rc0 (advance rc1 (advance rc2 (advance rc3 (advance rc4 (advance rc5 (advance rc6 (advance rc7 (advance rc8 (advance rc9 (advance rc10 (advance rc11 (advance rc12 (advance rc13 (advance rc14 (advance rc15 (advance rc16 (advance rc17 (advance rc18 (advance rc19 (advance rc20 (advance rc21 (advance rc22 (advance rc23 finish))))))))))))))))))))))))
theorem chain_eq : chain = allRC.foldr advance finish := by
  simp only [chain, allRC,List.foldr_cons,List.foldr_nil]
def emit (t : Nat) := send (tint (startFrom t)) chain
theorem exactness (t : Nat) : emit t = compress t := by
  have ok : allRC.all lim := by decide +kernel
  rw [emit,chain_eq,matchFold,startFrom_eq,over _ ok _ (tight0 t)]
  exact squeezed_eq t
end Flow
end

-- Forge
section
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 131072
set_option maxHeartbeats 2000000

namespace Dense
open ParallelStream
theorem leaf {a : Nat} {x : List Nat} (e : Flow.emit a = x) :
    Valid a 1 (fun _ => x) := validLeaf ((Flow.exactness a).symm.trans e)

open Lean Elab Command in
elab "record_rows " off:num " width " width:num : command => do
  let make (key : String) (i : Nat) := mkIdent (.mkSimple (key ++ toString i))
  let endAt := off.getNat + width.getNat
  let stage := fun j => Task.spawn (fun _ => Flow.emit j)
  let ahead ← IO.mkRef (stage off.getNat)
  let rec tree (a n : Nat) : CommandElabM (Term × Term) := do
    let ai := Syntax.mkNumLit (toString a)
    if n ≤ 1 then
      let data := make "saved" a
      let hit := make "tile" a
      let value := (← ahead.get).get
      if a+1 < endAt then ahead.set (stage (a+1))
      let dataName := (← getCurrNamespace) ++ data.getId
      liftCoreM do
        addAndCompile <| .defnDecl {
          name := dataName, levelParams := [], type := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
          value := toExpr value, hints := .abbrev, safety := .safe }
      elabCommand (← `(theorem $hit : Flow.emit $ai = $data := by decide +kernel))
      return (← `((fun _ => $data)), ← `((leaf $hit)))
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
  elabCommand (← `(def $name : Store := $values))
  elabCommand (← `(theorem $thm : Valid $off $width $name := $proof))

end Dense
end

-- SlabRoutes
section
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 131072
set_option maxHeartbeats 2000000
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
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2000000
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
set_option Elab.async false
set_option maxRecDepth 131072
set_option linter.all false
set_option maxHeartbeats 2000000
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
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 131072
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 16384
namespace Stripe
open Slabs ParallelStream WireGrid MomentComposition
def strip (v : List Nat) (k : Nat) :=
  ((v[k/52]?.getD 0) >>> (256*(k%52))) &&& ((1 <<< 256)-1)
def source (f : Store) (k : Nat) := Slabs.gather 256 7 fun t => strip (f t) k
def bend (i : Fin 7) := quickStep 256 7 i.val

def right (j : ℕ) := lanes 1 15 j
def gates (l r : ℕ) : ℕ × ℕ :=
  (quickMask 1 15 l &&& (quickMask 1 15 r ^^^ ((1 <<< 32768)-1)), (1 <<< r)-(1 <<< l))

def swaps : List (ℕ × ℕ) := [gates 13 14, gates 12 14, gates 11 14, gates 10 13, gates 9 12, gates 8 11, gates 7 14, gates 6 13, gates 5 12, gates 4 11]

def rearrange (w : Nat) := swaps.foldl twist w

def extend (x : Nat) := blow x 2048 4
def routes := shortRoutes.map fun r => (extend r.1,r.2)
def short (w : Nat) := routes.foldl moveMoment w &&& extend ((1 <<< 457)-1)

def bands (k : Nat) :=
  blow ((1 <<< (457*(1 <<< k)))-1) (2048*(1 <<< k)) (4-k)
def liftBand (w k : Nat) :=
  (w ||| (w >>> (1591*(1 <<< k)))) &&& bands (k+1)
def collect (w : Nat) := (List.range 4).foldl liftBand (w &&& bands 0)
def bit (f : Store) (k i : Nat) := Nat.land (Nat.shiftRight ((f i)[k/52]?.getD 0) (Nat.mul 256 (Nat.mod k 52))) (Nat.sub (Nat.shiftLeft 1 256) 1)
def p1 (f : Store) (k i : Nat) := Nat.lor (bit f k i) (Nat.shiftLeft (bit f k (Nat.add i 1)) 256)
def p2 (f : Store) (k i : Nat) := Nat.lor (p1 f k i) (Nat.shiftLeft (p1 f k (Nat.add i 2)) 512)
def p3 (f : Store) (k i : Nat) := Nat.lor (p2 f k i) (Nat.shiftLeft (p2 f k (Nat.add i 4)) 1024)
def p4 (f : Store) (k i : Nat) := Nat.lor (p3 f k i) (Nat.shiftLeft (p3 f k (Nat.add i 8)) 2048)
def p5 (f : Store) (k i : Nat) := Nat.lor (p4 f k i) (Nat.shiftLeft (p4 f k (Nat.add i 16)) 4096)
def p6 (f : Store) (k i : Nat) := Nat.lor (p5 f k i) (Nat.shiftLeft (p5 f k (Nat.add i 32)) 8192)
def p7 (f : Store) (k i : Nat) := Nat.lor (p6 f k i) (Nat.shiftLeft (p6 f k (Nat.add i 64)) 16384)
def pick (f : Store) (k : Nat) := p7 f k 0

def bundle (f : Store) (k : Nat) :=
  collect (short (rearrange ((List.finRange 7).foldr bend (pick f k))))
def answer (w i : Nat) := (w >>> (457*i)) &&& ((1 <<< 457)-1)
def Result (f : Store) (data : Nat → Nat) (a w : Nat) :=
  ∀ j : Fin w, bundle f (a+j.val)=data (a+j.val)
end Stripe
end

-- PlaneNet
section
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 131072
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 16384
namespace Stripe
open Slabs ParallelStream WireGrid MomentComposition FullCube
theorem safeNet : ∀ r∈swaps,ParallelStream.safe r := by
  unfold swaps
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  unfold ParallelStream.safe
  decide +kernel

def permutation (k : Nat) := if k<4 then k else if k<8 then k+7 else k-4
theorem order (k : Fin 15) : rearrange (SinglePlane.make k.val 15) =
    SinglePlane.make (permutation k.val) 15 := by
  fin_cases k <;> decide +kernel

theorem indexBound (p : Nat) (hp : p<32768) : swaps.foldr navigate p<32768 := by
  have ones : rearrange (2^32768-1)=2^32768-1 := by decide +kernel
  have e := congrArg (fun x : ℕ => x.testBit p) ones
  rw [rearrange,wired _ safeNet,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one,
    decide_eq_true hp] at e
  exact of_decide_eq_true e

theorem permBit (z : Fin 16) (j : Fin 2048) (k : Fin 15) :
    (2048*z.val+j.val).testBit (permutation k.val)=
    (256*(j.val/16)+(16*z.val+j.val%16)).testBit k.val := by
  have h1 : (2048*z.val+j.val)%2048=j.val := by omega
  have h2 : (2048*z.val+j.val)/2048=z.val := by omega
  let v := 256*(j.val/16)+(16*z.val+j.val%16)
  have h3 : v%256=16*z.val+j.val%16 := by dsimp [v];omega
  have h4 : v/256=j.val/16 := by dsimp [v];omega
  have lo (w n i : Nat) (hi : i<n) : w.testBit i=(w%2^n).testBit i := by
    rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  have up (w n i : Nat) (hi : n ≤ i) : w.testBit i=(w/2^n).testBit (i-n) := by
    rw [Nat.testBit_div_two_pow,Nat.sub_add_cancel hi]
  change _ = v.testBit k.val
  unfold permutation
  split
  · rename_i a
    rw [lo _ 4 _ a,lo v 4 _ a]
    congr 1; dsimp [v]; omega
  · rename_i a
    split
    · rename_i b
      rw [up _ 11 _ (by omega),lo v 8 _ b,show (2:Nat)^11=2048 by decide,h2,
        show (2:Nat)^8=256 by decide,h3,up (16*z.val+j.val%16) 4 _ (by omega),
        show (16*z.val+j.val%16)/2^4=z.val by rw [show (2:Nat)^4=16 by decide]; omega,show k.val+7-11=k.val-4 by omega]
    · rename_i b
      rw [lo _ 11 _ (by omega),up v 8 _ (by omega),show (2:Nat)^11=2048 by decide,h1,
        show (2:Nat)^8=256 by decide,h4,up j.val 4 _ (by omega),show k.val-4-4=k.val-8 by omega];rfl

theorem switch (z : Fin 16) (j : Fin 2048) : swaps.foldr navigate (2048*z.val+j.val) =
    256*(j.val/16)+(16*z.val+j.val%16) := by
  have hp : 2048*z.val+j.val<32768 := by omega
  have hs := indexBound _ hp
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases h : k<15
  · let i : Fin 15 := ⟨_,h⟩
    have b : permutation k<15 := by unfold permutation;split <;> [omega;split <;> omega]
    have e := congrArg (fun w : ℕ => w.testBit (2048*z.val+j.val)) (order i)
    rw [rearrange,wired _ safeNet,SinglePlane.bit i.isLt hs,
        SinglePlane.bit (show permutation i.val<15 from b) hp] at e
    exact e.trans (permBit z j i)
  · have bound : 32768≤2^k := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 15≤k)
    rw [Nat.testBit_lt_two_pow (hs.trans_le bound),Nat.testBit_lt_two_pow (by omega)]
end Stripe
end

-- StripeRead
section
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 131072
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 16384
namespace Stripe
open Slabs ParallelStream WireGrid MomentComposition FullCube

theorem stripBound (v : List Nat) (k : Nat) : strip v k<2^256 := by
  unfold strip; rw [Nat.one_shiftLeft]
  exact Nat.and_le_right.trans_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide : 0<1))
theorem stripRead (v : List Nat) (i : Fin 1600) {b : Nat} (hb : b<16) :
    (strip v (i.val/16)).testBit (16*(i.val%16)+b)=(piece v i).testBit b := by
  rw [strip,piece,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,Nat.testBit_and,
    Nat.testBit_two_pow_sub_one,decide_eq_true hb,decide_eq_true (by omega : 16*(i.val%16)+b<256),
    Bool.and_true,Bool.and_true,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
    show i.val/16/52=i.val/832 by omega,
    show 256*(i.val/16%52)+(16*(i.val%16)+b) = 16*(i.val%832)+b by omega]

theorem stripesMask (i : Fin 7) : lanes 256 7 i.val=quickMask 256 7 i.val := by
  fin_cases i <;> decide +kernel
theorem compare (f : Store) (i : Fin 1600) (l : List (Fin 7)) {t b : Nat} (ht : t<128) (hb : b<16) :
    (l.foldr bend (source f (i.val/16))).testBit (256*t+(16*(i.val%16)+b)) =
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
    (rearrange ((List.finRange 7).foldr bend (source f (i.val/16)))).testBit
      (2048*(i.val%16)+j)=
    ((List.finRange 7).foldr blockStep (Slabs.gather 16 7 fun u=>piece (f u) i)).testBit j := by
  let s : Fin 16 := ⟨i.val%16,by omega⟩
  have route := switch s ⟨j,h⟩
  rw [rearrange,wired _ safeNet]
  change (swaps.foldr navigate (2048*(i.val%16)+j)) = _ at route
  rw [route]
  have c := compare f i (List.finRange 7) (by omega : j/16 < 128) (by omega : j%16<16)
  rw [Nat.div_add_mod] at c
  exact c

end Stripe
end

-- StripeCollect
section
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 131072
set_option maxHeartbeats 2000000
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
theorem bands_eq (b : Nat) (hb : b≤4) :
    bands b=Balanced.packF (fun _ => (1 <<< (457*(1 <<< b)))-1) (2048*(1 <<< b)) [4-b] := by
  rw [bands,blow_eq,Balanced.pack_ok _ _ _ (2^(4-b)) (by simp [Balanced.count])]
theorem count (b : Nat) (hb : b≤4) : Balanced.count [4-b] = 16/(1 <<< b) := by
  exact (by decide +kernel : ∀ i : Fin 5, Balanced.count [4-i.val]=16/(1 <<< i.val)) ⟨b,by omega⟩

theorem bands_bit (b i j : Nat) (hb : b≤4) (hi : i<16/(1 <<< b)) (hj : j<2048*(1 <<< b)) :
    (bands b).testBit (2048*(1 <<< b)*i+j) = decide (j<457*(1 <<< b)) := by
  have p : 0<1 <<< b := by rw [Nat.one_shiftLeft];exact Nat.two_pow_pos _
  have less : 457*(1 <<< b)≤2048*(1 <<< b) := by omega
  have small : (1 <<< (457*(1 <<< b)))-1 < 2^(2048*(1 <<< b)) := by
    rw [Nat.one_shiftLeft  (457*(1 <<< b))]
    exact (Nat.sub_lt (Nat.two_pow_pos _) (by decide : 0<1)).trans_le
      (Nat.pow_le_pow_right (by decide) less)
  rw [bands_eq b hb,Balanced.pack_ok _ _ _ _ (count b hb),fieldsBit _ _ (fun _ => small) _ _ _ hi hj,
    Nat.one_shiftLeft (457*(1 <<< b)),Nat.testBit_two_pow_sub_one]

theorem stack_zero (w b i j : Nat) (hb : b≤4) (hi : i<16/(1 <<< b))
    (hl : 457*(1 <<< b) ≤ j) (hj : j<2048*(1 <<< b)) :
    (stack w b).testBit (2048*(1 <<< b)*i+j) = false := by
  cases b with
  | zero =>
    change (_ &&& bands 0).testBit _ = _
    rw [Nat.testBit_and,bands_bit _ _ _ hb hi hj,decide_eq_false (by omega),Bool.and_false]
  | succ b =>
    rw [stack,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,liftBand,
        Nat.testBit_and,bands_bit _ _ _ hb hi hj,decide_eq_false (by omega),Bool.and_false]

theorem stepRead (w b i j : Nat) (hb : b+1≤4) (hi : i<16/(1 <<< (b+1)))
    (hj : j<457*(1 <<< (b+1))) :
    (stack w (b+1)).testBit (2048*(1 <<< (b+1))*i+j) =
    if j < 457*(1 <<< b) then (stack w b).testBit (2048*(1 <<< b)*(2*i)+j)
    else (stack w b).testBit (2048*(1 <<< b)*(2*i+1)+(j-457*(1 <<< b))) := by
  have val : 1 <<< (b+1)=2*(1 <<< b) := by simp [Nat.one_shiftLeft,pow_succ']
  have hi' : 2*i+1<16/(1 <<< b) := by
    have e : 16/(1 <<< (b+1))=16/(1 <<< b)/2 := by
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

theorem whole (w b i t j : Nat) (hb : b≤4) (hi : i<16/(1 <<< b))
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
    have hi' : 2*i+1<16/(1 <<< b) := by
      have e : 16/(1 <<< (b+1))=16/(1 <<< b)/2 := by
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

theorem repBit (w : Nat) (hw : w<2^2048) (z : Fin 16) {j : Nat} (hj : j < 2048) :
    (extend w).testBit (2048*z.val+j) = w.testBit j := by
  unfold extend
  rw [blow_eq, show (2:Nat)^4=16 by decide, fieldsBit _ _ (fun _ => hw) _ _ _ z.isLt hj]

def smallBand : Nat := (1 <<< 2048)-1
def limb (w z : Nat) := (w >>> (2048*z)) &&& smallBand

theorem limbBit (w z j : Nat) :
    (limb w z).testBit j = (w.testBit (2048*z+j) && decide (j<2048)) := by
  rw [limb,smallBand,Nat.one_shiftLeft,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one]

theorem move_limb (r : Nat × Nat) (hr : safe r=true) (w : Nat) (z : Fin 16) :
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

theorem limb_fold (l : List (Nat × Nat)) (h : l.all safe=true) (w : Nat) (z : Fin 16) :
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
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 131072
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 16384
namespace Stripe
open Slabs ParallelStream WireGrid MomentComposition FullCube
theorem lane (w : ℕ) (z : Fin 16) {j : ℕ} (h : j<457) :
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
    answer (bundle f (i.val/16)) (i.val%16) = slab f i := by
  let z : Fin 16 := ⟨i.val%16,by omega⟩
  let v := rearrange ((List.finRange 7).foldr bend (source f (i.val/16)))
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j<457
  · rw [answer,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
      decide_eq_true h,Bool.and_true,Nat.testBit_shiftRight]
    change (stack (short v) 4).testBit (457*z.val+j)=_
    have t := whole (short v) 4 0 z.val j (by decide) (by decide) z.isLt h
    simp only [Nat.mul_zero,Nat.zero_add] at t
    rw [t,lane _ z h,readSelect _ _ _ _ h,limbBit,decide_eq_true (keepsIndex j h),Bool.and_true]
    rw [slab]
    rw [readSelect _ _ _ _ h]
    exact reordered f i _ (keepsIndex j h)
  · simp only [answer,slab,Slabs.select,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
      decide_eq_false h,Bool.and_false]

def lookup (data : Nat → Nat) (i : Nat) := answer (data (i/16)) (i%16)
theorem lift {f : Store} {d : Nat → Nat} (h : Result f d 0 100) :
    Fits f (lookup d) 0 1600 := by
  intro i
  simp only [Nat.zero_add,dif_pos i.isLt,lookup]
  have e := h ⟨i.val/16, by omega⟩
  simp only [Nat.zero_add] at e
  rw [←e]
  exact (same f i).symm
theorem merge {f : Store} {d : Nat → Nat} {a m n : Nat} (l : Result f d a m)
    (r : Result f d (a+m) n) : Result f d a (m+n) := by
  intro j
  by_cases h : j.val<m
  · exact l ⟨_,h⟩
  · have e:=r ⟨j.val-m,by omega⟩
    simpa only [show a+m+(j.val-m)=a+j.val by omega] using e
end Stripe
end

-- MacroStripe
section
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 131072
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 16384

namespace Dense
open Stripe ParallelStream Direct24
def blockData (f : Store) : Rows :=
  let r := (Array.range 100).map (fun i => Stripe.bundle f i)
  buildRows (fun j => r[j]?.getD 0) 0 7

open Lean Elab Command in
elab "join_columns " off:num : command => do
  let make (key : String) (i : Nat) := mkIdent (.mkSimple (key ++ toString i))
  let a := off.getNat
  let name := make "data" a
  let table := make "table" a
  let atPos := make "atPos" a
  let columns := make "columns" a
  let checked := make "checked" a
  elabCommand (← `(def $table : Rows := eval% blockData $name))
  elabCommand (← `(def $atPos (j : Nat) := atRow $table 64 j))
  elabCommand (← `(def $columns := Stripe.lookup $atPos))
  let rec combine (j n : Nat) : CommandElabM Term := do
    let pos := Syntax.mkNumLit (toString (10*j))
    if n ≤ 1 then
      let proof := make ("p" ++ toString a ++ "x") j
      elabCommand (← `(theorem $proof : Stripe.Result $name $atPos $pos 10 := by
        unfold Stripe.Result
        decide +kernel))
      return proof
    else
      let r := n / 2
      let l := Syntax.mkNumLit (toString (10*r))
      let h := Syntax.mkNumLit (toString (10*(n-r)))
      let p ← combine j r
      let q ← combine (j+r) (n-r)
      return ← `((@Stripe.merge $name $atPos $pos $l $h $p $q))
    termination_by n
    decreasing_by all_goals omega
  let tree ← combine 0 10
  elabCommand (← `(theorem $checked : Slabs.Fits $name $columns 0 1600 := Stripe.lift $tree))
end Dense
end

-- FinalCells
section
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 2000000
set_option linter.all false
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
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 2000000
set_option linter.all false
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
set_option Elab.async false
set_option linter.all false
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
set_option Elab.async false
set_option linter.all false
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
set_option Elab.async false
set_option maxRecDepth 131072
set_option linter.all false
set_option maxHeartbeats 2000000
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
set_option Elab.async false
set_option maxRecDepth 131072
set_option linter.all false
set_option maxHeartbeats 2000000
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
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=matrix) rfl).mpr (LinearMap.range_eq_top.mp top)
end Trial
end

-- Link
section
set_option Elab.async false
set_option maxRecDepth 131072
set_option linter.all false
set_option maxHeartbeats 2000000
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
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2000000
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

theorem forget {B : Submodule F Values} (h : B≤A)
    {m : ℕ} {f : Values} (t : WeightedPrefix.Tier B A m f) : f∈low 26 m := by
  induction t with
  | zero d => exact (low 26 d).zero_mem
  | one => exact one _ _
  | weaken t e ih => exact mono e ih
  | add _ _ ih g => exact (low _ _).add_mem ih g
  | @light d a u ha _ ih => rw [Nat.add_comm];exact product (h ha) ih
  | @heavy d a u ha _ ih => exact mono (by omega : 1+d≤d+2) (product ha ih)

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
  obtain ⟨B,h,_,t⟩ := WeightedPrefix.flag A z 21 first cheap
  exact hn (separation hits b (forget h t))
end Window
end

-- Adapt
section
set_option Elab.async false
set_option maxRecDepth 4096
set_option linter.all false
set_option maxHeartbeats 2000000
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
set_option Elab.async false
set_option maxRecDepth 2000
set_option linter.all false
set_option maxHeartbeats 2000000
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
set_option Elab.async false
set_option maxRecDepth 131072
set_option linter.all false
set_option maxHeartbeats 2000000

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
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 131072
set_option maxHeartbeats 2000000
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
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 2000000
set_option linter.all false
set_option exponentiation.threshold 16384
namespace Slabs
open ParallelStream
theorem good : Good 0 64 allData :=
  (@glue 0 32 _ _ (@glue 0 16 _ _ (@glue 0 8 _ _ (@glue 0 4 _ _ (@glue 0 2 _ _ (@glue 0 1 _ _ (@fromBlock 0 _ _ Dense.cert0 Dense.checked0) (@fromBlock 1 _ _ Dense.cert128 Dense.checked128)) (@glue 2 1 _ _ (@fromBlock 2 _ _ Dense.cert256 Dense.checked256) (@fromBlock 3 _ _ Dense.cert384 Dense.checked384))) (@glue 4 2 _ _ (@glue 4 1 _ _ (@fromBlock 4 _ _ Dense.cert512 Dense.checked512) (@fromBlock 5 _ _ Dense.cert640 Dense.checked640)) (@glue 6 1 _ _ (@fromBlock 6 _ _ Dense.cert768 Dense.checked768) (@fromBlock 7 _ _ Dense.cert896 Dense.checked896)))) (@glue 8 4 _ _ (@glue 8 2 _ _ (@glue 8 1 _ _ (@fromBlock 8 _ _ Dense.cert1024 Dense.checked1024) (@fromBlock 9 _ _ Dense.cert1152 Dense.checked1152)) (@glue 10 1 _ _ (@fromBlock 10 _ _ Dense.cert1280 Dense.checked1280) (@fromBlock 11 _ _ Dense.cert1408 Dense.checked1408))) (@glue 12 2 _ _ (@glue 12 1 _ _ (@fromBlock 12 _ _ Dense.cert1536 Dense.checked1536) (@fromBlock 13 _ _ Dense.cert1664 Dense.checked1664)) (@glue 14 1 _ _ (@fromBlock 14 _ _ Dense.cert1792 Dense.checked1792) (@fromBlock 15 _ _ Dense.cert1920 Dense.checked1920))))) (@glue 16 8 _ _ (@glue 16 4 _ _ (@glue 16 2 _ _ (@glue 16 1 _ _ (@fromBlock 16 _ _ Dense.cert2048 Dense.checked2048) (@fromBlock 17 _ _ Dense.cert2176 Dense.checked2176)) (@glue 18 1 _ _ (@fromBlock 18 _ _ Dense.cert2304 Dense.checked2304) (@fromBlock 19 _ _ Dense.cert2432 Dense.checked2432))) (@glue 20 2 _ _ (@glue 20 1 _ _ (@fromBlock 20 _ _ Dense.cert2560 Dense.checked2560) (@fromBlock 21 _ _ Dense.cert2688 Dense.checked2688)) (@glue 22 1 _ _ (@fromBlock 22 _ _ Dense.cert2816 Dense.checked2816) (@fromBlock 23 _ _ Dense.cert2944 Dense.checked2944)))) (@glue 24 4 _ _ (@glue 24 2 _ _ (@glue 24 1 _ _ (@fromBlock 24 _ _ Dense.cert3072 Dense.checked3072) (@fromBlock 25 _ _ Dense.cert3200 Dense.checked3200)) (@glue 26 1 _ _ (@fromBlock 26 _ _ Dense.cert3328 Dense.checked3328) (@fromBlock 27 _ _ Dense.cert3456 Dense.checked3456))) (@glue 28 2 _ _ (@glue 28 1 _ _ (@fromBlock 28 _ _ Dense.cert3584 Dense.checked3584) (@fromBlock 29 _ _ Dense.cert3712 Dense.checked3712)) (@glue 30 1 _ _ (@fromBlock 30 _ _ Dense.cert3840 Dense.checked3840) (@fromBlock 31 _ _ Dense.cert3968 Dense.checked3968)))))) (@glue 32 16 _ _ (@glue 32 8 _ _ (@glue 32 4 _ _ (@glue 32 2 _ _ (@glue 32 1 _ _ (@fromBlock 32 _ _ Dense.cert4096 Dense.checked4096) (@fromBlock 33 _ _ Dense.cert4224 Dense.checked4224)) (@glue 34 1 _ _ (@fromBlock 34 _ _ Dense.cert4352 Dense.checked4352) (@fromBlock 35 _ _ Dense.cert4480 Dense.checked4480))) (@glue 36 2 _ _ (@glue 36 1 _ _ (@fromBlock 36 _ _ Dense.cert4608 Dense.checked4608) (@fromBlock 37 _ _ Dense.cert4736 Dense.checked4736)) (@glue 38 1 _ _ (@fromBlock 38 _ _ Dense.cert4864 Dense.checked4864) (@fromBlock 39 _ _ Dense.cert4992 Dense.checked4992)))) (@glue 40 4 _ _ (@glue 40 2 _ _ (@glue 40 1 _ _ (@fromBlock 40 _ _ Dense.cert5120 Dense.checked5120) (@fromBlock 41 _ _ Dense.cert5248 Dense.checked5248)) (@glue 42 1 _ _ (@fromBlock 42 _ _ Dense.cert5376 Dense.checked5376) (@fromBlock 43 _ _ Dense.cert5504 Dense.checked5504))) (@glue 44 2 _ _ (@glue 44 1 _ _ (@fromBlock 44 _ _ Dense.cert5632 Dense.checked5632) (@fromBlock 45 _ _ Dense.cert5760 Dense.checked5760)) (@glue 46 1 _ _ (@fromBlock 46 _ _ Dense.cert5888 Dense.checked5888) (@fromBlock 47 _ _ Dense.cert6016 Dense.checked6016))))) (@glue 48 8 _ _ (@glue 48 4 _ _ (@glue 48 2 _ _ (@glue 48 1 _ _ (@fromBlock 48 _ _ Dense.cert6144 Dense.checked6144) (@fromBlock 49 _ _ Dense.cert6272 Dense.checked6272)) (@glue 50 1 _ _ (@fromBlock 50 _ _ Dense.cert6400 Dense.checked6400) (@fromBlock 51 _ _ Dense.cert6528 Dense.checked6528))) (@glue 52 2 _ _ (@glue 52 1 _ _ (@fromBlock 52 _ _ Dense.cert6656 Dense.checked6656) (@fromBlock 53 _ _ Dense.cert6784 Dense.checked6784)) (@glue 54 1 _ _ (@fromBlock 54 _ _ Dense.cert6912 Dense.checked6912) (@fromBlock 55 _ _ Dense.cert7040 Dense.checked7040)))) (@glue 56 4 _ _ (@glue 56 2 _ _ (@glue 56 1 _ _ (@fromBlock 56 _ _ Dense.cert7168 Dense.checked7168) (@fromBlock 57 _ _ Dense.cert7296 Dense.checked7296)) (@glue 58 1 _ _ (@fromBlock 58 _ _ Dense.cert7424 Dense.checked7424) (@fromBlock 59 _ _ Dense.cert7552 Dense.checked7552))) (@glue 60 2 _ _ (@glue 60 1 _ _ (@fromBlock 60 _ _ Dense.cert7680 Dense.checked7680) (@fromBlock 61 _ _ Dense.cert7808 Dense.checked7808)) (@glue 62 1 _ _ (@fromBlock 62 _ _ Dense.cert7936 Dense.checked7936) (@fromBlock 63 _ _ Dense.cert8064 Dense.checked8064)))))))
end Slabs
end

-- Compare
section
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
set_option exponentiation.threshold 16384
namespace Slabs
open ParallelStream
theorem test0 : EndCheck allData 0 32 := by
  unfold EndCheck
  decide +kernel
theorem test32 : EndCheck allData 32 32 := by
  unfold EndCheck
  decide +kernel
theorem test64 : EndCheck allData 64 32 := by
  unfold EndCheck
  decide +kernel
theorem test96 : EndCheck allData 96 32 := by
  unfold EndCheck
  decide +kernel
theorem test128 : EndCheck allData 128 32 := by
  unfold EndCheck
  decide +kernel
theorem test160 : EndCheck allData 160 32 := by
  unfold EndCheck
  decide +kernel
theorem test192 : EndCheck allData 192 32 := by
  unfold EndCheck
  decide +kernel
theorem test224 : EndCheck allData 224 32 := by
  unfold EndCheck
  decide +kernel
theorem test256 : EndCheck allData 256 32 := by
  unfold EndCheck
  decide +kernel
theorem test288 : EndCheck allData 288 32 := by
  unfold EndCheck
  decide +kernel
theorem test320 : EndCheck allData 320 32 := by
  unfold EndCheck
  decide +kernel
theorem test352 : EndCheck allData 352 32 := by
  unfold EndCheck
  decide +kernel
theorem test384 : EndCheck allData 384 32 := by
  unfold EndCheck
  decide +kernel
theorem test416 : EndCheck allData 416 32 := by
  unfold EndCheck
  decide +kernel
theorem test448 : EndCheck allData 448 32 := by
  unfold EndCheck
  decide +kernel
theorem test480 : EndCheck allData 480 32 := by
  unfold EndCheck
  decide +kernel
theorem test512 : EndCheck allData 512 32 := by
  unfold EndCheck
  decide +kernel
theorem test544 : EndCheck allData 544 32 := by
  unfold EndCheck
  decide +kernel
theorem test576 : EndCheck allData 576 32 := by
  unfold EndCheck
  decide +kernel
theorem test608 : EndCheck allData 608 32 := by
  unfold EndCheck
  decide +kernel
theorem test640 : EndCheck allData 640 32 := by
  unfold EndCheck
  decide +kernel
theorem test672 : EndCheck allData 672 32 := by
  unfold EndCheck
  decide +kernel
theorem test704 : EndCheck allData 704 32 := by
  unfold EndCheck
  decide +kernel
theorem test736 : EndCheck allData 736 32 := by
  unfold EndCheck
  decide +kernel
theorem test768 : EndCheck allData 768 32 := by
  unfold EndCheck
  decide +kernel
theorem test800 : EndCheck allData 800 32 := by
  unfold EndCheck
  decide +kernel
theorem test832 : EndCheck allData 832 32 := by
  unfold EndCheck
  decide +kernel
theorem test864 : EndCheck allData 864 32 := by
  unfold EndCheck
  decide +kernel
theorem test896 : EndCheck allData 896 32 := by
  unfold EndCheck
  decide +kernel
theorem test928 : EndCheck allData 928 32 := by
  unfold EndCheck
  decide +kernel
theorem test960 : EndCheck allData 960 32 := by
  unfold EndCheck
  decide +kernel
theorem test992 : EndCheck allData 992 32 := by
  unfold EndCheck
  decide +kernel
theorem test1024 : EndCheck allData 1024 32 := by
  unfold EndCheck
  decide +kernel
theorem test1056 : EndCheck allData 1056 32 := by
  unfold EndCheck
  decide +kernel
theorem test1088 : EndCheck allData 1088 32 := by
  unfold EndCheck
  decide +kernel
theorem test1120 : EndCheck allData 1120 32 := by
  unfold EndCheck
  decide +kernel
theorem test1152 : EndCheck allData 1152 32 := by
  unfold EndCheck
  decide +kernel
theorem test1184 : EndCheck allData 1184 32 := by
  unfold EndCheck
  decide +kernel
theorem test1216 : EndCheck allData 1216 32 := by
  unfold EndCheck
  decide +kernel
theorem test1248 : EndCheck allData 1248 32 := by
  unfold EndCheck
  decide +kernel
theorem test1280 : EndCheck allData 1280 32 := by
  unfold EndCheck
  decide +kernel
theorem test1312 : EndCheck allData 1312 32 := by
  unfold EndCheck
  decide +kernel
theorem test1344 : EndCheck allData 1344 32 := by
  unfold EndCheck
  decide +kernel
theorem test1376 : EndCheck allData 1376 32 := by
  unfold EndCheck
  decide +kernel
theorem test1408 : EndCheck allData 1408 32 := by
  unfold EndCheck
  decide +kernel
theorem test1440 : EndCheck allData 1440 32 := by
  unfold EndCheck
  decide +kernel
theorem test1472 : EndCheck allData 1472 32 := by
  unfold EndCheck
  decide +kernel
theorem test1504 : EndCheck allData 1504 32 := by
  unfold EndCheck
  decide +kernel
theorem test1536 : EndCheck allData 1536 32 := by
  unfold EndCheck
  decide +kernel
theorem test1568 : EndCheck allData 1568 32 := by
  unfold EndCheck
  decide +kernel
theorem compared : EndCheck allData 0 1600 :=
  (@append allData 0 800 800 (@append allData 0 384 416 (@append allData 0 192 192 (@append allData 0 96 96 (@append allData 0 32 64 test0 (@append allData 32 32 32 test32 test64)) (@append allData 96 32 64 test96 (@append allData 128 32 32 test128 test160))) (@append allData 192 96 96 (@append allData 192 32 64 test192 (@append allData 224 32 32 test224 test256)) (@append allData 288 32 64 test288 (@append allData 320 32 32 test320 test352)))) (@append allData 384 192 224 (@append allData 384 96 96 (@append allData 384 32 64 test384 (@append allData 416 32 32 test416 test448)) (@append allData 480 32 64 test480 (@append allData 512 32 32 test512 test544))) (@append allData 576 96 128 (@append allData 576 32 64 test576 (@append allData 608 32 32 test608 test640)) (@append allData 672 64 64 (@append allData 672 32 32 test672 test704) (@append allData 736 32 32 test736 test768))))) (@append allData 800 384 416 (@append allData 800 192 192 (@append allData 800 96 96 (@append allData 800 32 64 test800 (@append allData 832 32 32 test832 test864)) (@append allData 896 32 64 test896 (@append allData 928 32 32 test928 test960))) (@append allData 992 96 96 (@append allData 992 32 64 test992 (@append allData 1024 32 32 test1024 test1056)) (@append allData 1088 32 64 test1088 (@append allData 1120 32 32 test1120 test1152)))) (@append allData 1184 192 224 (@append allData 1184 96 96 (@append allData 1184 32 64 test1184 (@append allData 1216 32 32 test1216 test1248)) (@append allData 1280 32 64 test1280 (@append allData 1312 32 32 test1312 test1344))) (@append allData 1376 96 128 (@append allData 1376 32 64 test1376 (@append allData 1408 32 32 test1408 test1440)) (@append allData 1472 64 64 (@append allData 1472 32 32 test1472 test1504) (@append allData 1536 32 32 test1536 test1568))))))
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

end B_2f56a8e05b707be46157aacfd492e19bf0b0f9621e385576ce130e2f411a9263
