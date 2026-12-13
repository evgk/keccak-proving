-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
-- This module deliberately omits Checkpoint00. It imports the 1,616
-- computation and builds its 1,621 interface from the checked projection.
import Start
namespace B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979.SplitStudy
open Slabs Direct24
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
set_option Elab.async false

def reducedCache (a : Nat) : Rows :=
  buildRows (Reuse.shortData a) 0 11
def table : Rows × Rows × Rows × Rows := eval%
  (reducedCache 0, reducedCache 1, reducedCache 2, reducedCache 3)
def data0 (a i : Nat) :=
  let t := if a=0 then table.1 else if a=1 then table.2.1 else if a=2 then table.2.2.1 else table.2.2.2
  atRow t 1024 i

def equalRange (a : Nat) (b : Nat) :=
  ∀ j : Fin 100, data0 a (100*b+j.val) = Reuse.shortData a (100*b+j.val)

theorem tableOK (a : Fin 4) (b : Fin 16) : equalRange a.val b.val := by
  unfold equalRange
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem part0 : Good 0 4 data0 := by
  intro a ha i
  have e := tableOK ⟨a,ha⟩ ⟨i.val/100,by omega⟩ ⟨i.val%100,by omega⟩
  simp only [Nat.div_add_mod] at e
  exact e.trans (Reuse.initial a ha i)
#print axioms part0
end B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979.SplitStudy
