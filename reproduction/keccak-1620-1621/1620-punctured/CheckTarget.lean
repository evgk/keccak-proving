import Candidate
import EthLib.Cryptography.Hash.Keccak.State
open EthLib.Cryptography.Hash.Keccak
def TargetSignature.target := ∀(g : Nat)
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
            (keccakF state).bit k)), 1620 ≤ g

example : TargetSignature.target := B_9774fd87be00b9018524bd10cf54f8db3b3b507b986560b689669fc9ac650b7a.keccakF_xor_and_circuit_ge_1620
#print axioms B_9774fd87be00b9018524bd10cf54f8db3b3b507b986560b689669fc9ac650b7a.keccakF_xor_and_circuit_ge_1620

open Lean in
run_cmd do
  let actual ← getConstInfo ``B_9774fd87be00b9018524bd10cf54f8db3b3b507b986560b689669fc9ac650b7a.keccakF_xor_and_circuit_ge_1620
  let expected ← getConstInfo ``TargetSignature.target
  unless expected.value? == some actual.type do
    throwError "The elaborated target disagrees with the theorem type"
  let axioms ← collectAxioms actual.name
  for a in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError "Unexpected axiom {a}"
  logInfo "Exact target and allowed axioms checked"
