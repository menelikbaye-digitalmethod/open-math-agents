import Mathlib

/-! Source: https://mathoverflow.net/questions/347257 -/

namespace OMA.S_mo_347257

open scoped BigOperators

abbrev reached {r : ℕ} (k m : ℕ) (counts : Fin r → ℕ) : Prop :=
  k ≤ (Finset.univ.filter (fun i => m ≤ counts i)).card

def update {r : ℕ} (counts : Fin r → ℕ) (draw : Fin r) : Fin r → ℕ :=
  fun i => counts i + if i = draw then 1 else 0

def successfulWords {r : ℕ} (k m : ℕ) : ℕ → (Fin r → ℕ) → ℕ
  | 0, counts => if reached k m counts then 1 else 0
  | t + 1, counts => ∑ i : Fin r, successfulWords k m t (update counts i)

def frequency {r t : ℕ} (word : Fin t → Fin r) (i : Fin r) : ℕ :=
  ∑ j : Fin t, if i = word j then 1 else 0

/-- The stopping-time distribution for collecting any k distinct balls at least m times is computed by an occupancy recurrence for arbitrary urn size. -/
theorem main : ∀ (r k m t : ℕ), 0 < r → k ≤ r →
    ((Finset.univ.filter (fun word : Fin t → Fin r =>
        reached k m (frequency word))).card : ℚ) / (r : ℚ)^t =
      (successfulWords (r := r) k m t 0 : ℚ) / (r : ℚ)^t := by sorry

end OMA.S_mo_347257
