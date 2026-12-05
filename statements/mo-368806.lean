import Mathlib

/-!
# Probability of a substring under independent, nonuniform sampling

Source: https://mathoverflow.net/questions/368806
Credit: @marcusbuffett
-/

namespace OMA.S_mo_368806

open Finset

/-- There are `n + 1 - l` valid start positions, including the final slot
when the pattern has length zero. -/
def starts (n l : ℕ) : Finset ℕ := range (n + 1 - l)

/-- A letter is allowed at a position when every requested copy of the
pattern that covers that position requires this letter. -/
def allowed {A : Type} {l n : ℕ} [Fintype A] [DecidableEq A]
    (w : Fin l → A) (S : Finset ℕ) (j : Fin n) : Finset A :=
  univ.filter fun a => ∀ k ∈ S, ∀ i : Fin l, k + (i : ℕ) = j → a = w i

/-- Inclusion-exclusion over start positions. Each summand factors over
coordinates. An unconstrained coordinate contributes total mass one and
inconsistent overlaps contribute zero. -/
theorem main :
    ∀ {A : Type} [Fintype A] [DecidableEq A] (p : A → ℝ),
      (∀ a, 0 ≤ p a) → (∑ a, p a) = 1 →
      ∀ (n l : ℕ) (w : Fin l → A),
        (∑ x ∈ univ.filter (fun x : Fin n → A =>
          ∃ k ∈ starts n l, ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i),
          ∏ j, p (x j)) =
        ∑ S ∈ (starts n l).powerset.filter (·.Nonempty),
          (-1 : ℝ) ^ (S.card + 1) * ∏ j : Fin n, ∑ a ∈ allowed w S j, p a := by
  sorry

end OMA.S_mo_368806
