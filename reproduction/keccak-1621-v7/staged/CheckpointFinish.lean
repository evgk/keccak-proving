import Checkpoint00
import Checkpoint01
import Checkpoint02
import Checkpoint03
import Checkpoint04
import Checkpoint05
import Checkpoint06
import Checkpoint07
import Checkpoint08
import Checkpoint09
import Checkpoint10
import Checkpoint11
import Checkpoint12
import Checkpoint13
import Checkpoint14
import Checkpoint15
namespace B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979

section
set_option maxRecDepth 131072
namespace Slabs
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

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 2000000
set_option linter.all false
namespace SplitStudy
open Slabs ParallelStream

open EthLib.Cryptography.Hash.Keccak

theorem conditional
    (p0 : Good 0 4 (combine 2 (combine 1 (fun _ => Dense.columns0) (fun _ => Dense.columns128)) (combine 1 (fun _ => Dense.columns256) (fun _ => Dense.columns384))))
    (p1 : Good 4 4 (combine 2 (combine 1 (fun _ => Dense.columns512) (fun _ => Dense.columns640)) (combine 1 (fun _ => Dense.columns768) (fun _ => Dense.columns896))))
    (p2 : Good 8 4 (combine 2 (combine 1 (fun _ => Dense.columns1024) (fun _ => Dense.columns1152)) (combine 1 (fun _ => Dense.columns1280) (fun _ => Dense.columns1408))))
    (p3 : Good 12 4 (combine 2 (combine 1 (fun _ => Dense.columns1536) (fun _ => Dense.columns1664)) (combine 1 (fun _ => Dense.columns1792) (fun _ => Dense.columns1920))))
    (p4 : Good 16 4 (combine 2 (combine 1 (fun _ => Dense.columns2048) (fun _ => Dense.columns2176)) (combine 1 (fun _ => Dense.columns2304) (fun _ => Dense.columns2432))))
    (p5 : Good 20 4 (combine 2 (combine 1 (fun _ => Dense.columns2560) (fun _ => Dense.columns2688)) (combine 1 (fun _ => Dense.columns2816) (fun _ => Dense.columns2944))))
    (p6 : Good 24 4 (combine 2 (combine 1 (fun _ => Dense.columns3072) (fun _ => Dense.columns3200)) (combine 1 (fun _ => Dense.columns3328) (fun _ => Dense.columns3456))))
    (p7 : Good 28 4 (combine 2 (combine 1 (fun _ => Dense.columns3584) (fun _ => Dense.columns3712)) (combine 1 (fun _ => Dense.columns3840) (fun _ => Dense.columns3968))))
    (p8 : Good 32 4 (combine 2 (combine 1 (fun _ => Dense.columns4096) (fun _ => Dense.columns4224)) (combine 1 (fun _ => Dense.columns4352) (fun _ => Dense.columns4480))))
    (p9 : Good 36 4 (combine 2 (combine 1 (fun _ => Dense.columns4608) (fun _ => Dense.columns4736)) (combine 1 (fun _ => Dense.columns4864) (fun _ => Dense.columns4992))))
    (p10 : Good 40 4 (combine 2 (combine 1 (fun _ => Dense.columns5120) (fun _ => Dense.columns5248)) (combine 1 (fun _ => Dense.columns5376) (fun _ => Dense.columns5504))))
    (p11 : Good 44 4 (combine 2 (combine 1 (fun _ => Dense.columns5632) (fun _ => Dense.columns5760)) (combine 1 (fun _ => Dense.columns5888) (fun _ => Dense.columns6016))))
    (p12 : Good 48 4 (combine 2 (combine 1 (fun _ => Dense.columns6144) (fun _ => Dense.columns6272)) (combine 1 (fun _ => Dense.columns6400) (fun _ => Dense.columns6528))))
    (p13 : Good 52 4 (combine 2 (combine 1 (fun _ => Dense.columns6656) (fun _ => Dense.columns6784)) (combine 1 (fun _ => Dense.columns6912) (fun _ => Dense.columns7040))))
    (p14 : Good 56 4 (combine 2 (combine 1 (fun _ => Dense.columns7168) (fun _ => Dense.columns7296)) (combine 1 (fun _ => Dense.columns7424) (fun _ => Dense.columns7552))))
    (p15 : Good 60 4 (combine 2 (combine 1 (fun _ => Dense.columns7680) (fun _ => Dense.columns7808)) (combine 1 (fun _ => Dense.columns7936) (fun _ => Dense.columns8064))))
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
  have hg : Good 0 64 allData := (@glue 0 32 _ _ (@glue 0 16 _ _ (@glue 0 8 _ _ (@glue 0 4 _ _ p0 p1) (@glue 8 4 _ _ p2 p3)) (@glue 16 8 _ _ (@glue 16 4 _ _ p4 p5) (@glue 24 4 _ _ p6 p7))) (@glue 32 16 _ _ (@glue 32 8 _ _ (@glue 32 4 _ _ p8 p9) (@glue 40 4 _ _ p10 p11)) (@glue 48 8 _ _ (@glue 48 4 _ _ p12 p13) (@glue 56 4 _ _ p14 p15))))
  have valid : Window.Matches := Slabs.finish Slabs.allData hg Slabs.compared
  exact sufficient valid g a0 b0 a b c0 c hcirc

theorem combined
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
  exact conditional part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 g a0 b0 a b c0 c hcirc

end SplitStudy
end B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979
