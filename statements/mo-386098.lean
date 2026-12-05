import Mathlib

/-!
# Increasing a nowhere dense set in complete Erdős space

Source: https://mathoverflow.net/questions/386098

Complete Erdős space is the subspace
`𝔈_c = {x ∈ ℓ² : x_n ∉ ℚ for all n < ω}`
of the Hilbert space `ℓ²` of square-summable real sequences.

Question: let `X` be a closed nowhere dense subset of `𝔈_c`. Can one always find a closed
nowhere dense set `Y ⊆ 𝔈_c` such that `X ⊆ Y`, `X` is nowhere dense in `Y`, and `Y` is
homeomorphic to `𝔈_c`? `main` states the answer yes. A disproof is a closed nowhere dense
`X ⊆ 𝔈_c` for which no such `Y` exists.

Formalization: `ℓ²` is `lp (fun _ : ℕ => ℝ) 2` with its norm topology, and `completeErdosSpace`
is the set of its elements whose coordinates are all irrational, with the subspace topology.
Closedness and nowhere density of `X` and `Y` are taken in `completeErdosSpace`, while
`X` being nowhere dense in `Y` refers to the preimage of `X` in the subspace `Y`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_386098

def completeErdosSpace : Set (lp (fun _ : ℕ => ℝ) 2) :=
  {x | ∀ n, Irrational (x n)}

theorem main : ∀ X : Set completeErdosSpace, IsClosed X → IsNowhereDense X →
    ∃ Y : Set completeErdosSpace, IsClosed Y ∧ IsNowhereDense Y ∧ X ⊆ Y ∧
      IsNowhereDense ((↑) ⁻¹' X : Set Y) ∧ Nonempty (Y ≃ₜ completeErdosSpace) := by
  sorry

end OMA.S_mo_386098
