import Mathlib
/-! # A Hamiltonian cycle in a cyclic Cayley graph
For the cyclic group of order N≥3 with generator 1, the walk 0,1,…,N
returns to its start, visits every vertex exactly once before returning, and
moves by the generator at every step. Thus this connected one-generator case
needs no extra Cayley generators.
Source: https://mathoverflow.net/questions/433591
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_433591
theorem main : ∀ n : ℕ,
  let N := n+3
  (0 : ZMod N)=((N : ℕ) : ZMod N) ∧
  (∀ i : ℕ, ((i+1 : ℕ) : ZMod N) = (i : ZMod N)+1) ∧
  Function.Bijective (fun i : Fin N => ((i.val : ℕ) : ZMod N)) := by sorry
end OMA.S_mo_433591