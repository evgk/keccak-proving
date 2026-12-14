import Candidate

-- This optional lemma is independent of the exported theorem.
-- A constant complement contributes only to the discarded constant coefficient.
set_option maxHeartbeats 2000000
set_option maxRecDepth 131072
namespace B_a380c30630b5e485e7999e63c8c432615f981e730c2687649e8d9d9988538a2f.Tint
open Dense WireGrid
open FullCube ParallelStream Ripple Slabs
theorem linearTransform (x y : Nat) :
    transform (x ^^^ y) = transform x ^^^ transform y := by
  unfold transform
  generalize List.finRange 13 = t
  induction t generalizing x y with
  | nil => rfl
  | cons a t ih =>
    have e : quickStep 64 13 a.val (x ^^^ y) =
        quickStep 64 13 a.val x ^^^ quickStep 64 13 a.val y := by
      simp only [quickStep, Nat.shiftLeft_xor_distrib, Nat.and_xor_distrib_right]
      ac_rfl
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, e, ih]
theorem keep_flip (w : Nat) : Brisk.takeWord (flip true w) = Brisk.takeWord w := by
  have z : ∀ i : Fin 16, grab ones i.val = 0 := by decide +kernel
  have v (i : Nat) (hi : i < 16) : grab (w ^^^ ones) i = grab w i := by
    have h := z ⟨i,hi⟩
    change grab ones i = 0 at h
    rw [grab,clipField,mask_eq] at h
    rw [grab,grab,clipField,clipField,mask_eq,mask_eq,linearTransform]
    let m := Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (64*1)) 1) (64*chooseRow i)
    change (((transform w ^^^ transform ones) &&& m) >>> (64 * chooseRow i)) = _
    change (transform ones &&& m) >>> (64*chooseRow i) = 0 at h
    rw [Nat.and_xor_distrib_right,Nat.shiftRight_xor_distrib]
    rw [h,Nat.xor_zero]
    rfl
  have v' (f g : Nat → Nat) (d : Nat) (e : ∀ i<d, f i=g i) :
      fields f 64 d = fields g 64 d := by
    induction d generalizing f g with
    | zero => rfl
    | succ d ih =>
      rw [fields,fields,e 0 (by omega)]
      rw [ih (fun i=>f (i+1)) (fun i=>g (i+1)) (fun i hi=>e (i+1) (by omega))]
  rw [Brisk.takeWord,Brisk.takeWord,Brisk.directRead_eq,Brisk.directRead_eq,packet,packet]
  rw [show flip true w = w ^^^ ones from rfl, v' _ _ 16 v]
theorem skipTint (x : Vec) : Brisk.squash x = Brisk.squash (tint x) := by
  simp only [Brisk.squash, tint, keep_flip]
  rfl
end B_a380c30630b5e485e7999e63c8c432615f981e730c2687649e8d9d9988538a2f.Tint
