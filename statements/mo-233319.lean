import Mathlib

/-!
# Polynomial growth of a union-closed intersection threshold

Source: https://mathoverflow.net/questions/233319
Credit: @petepp2

For `c ≥ 1` and `k ≥ 0` let `s(c, k)` be the least `s` such that every union-closed family with
at least `s` members of cardinality `≥ k` has `c` members whose intersection has cardinality
`≥ k`. The poser computes `s(1, k) = 1`, `s(2, k) = 2`, `s(3, k) = k + 3`, `s(4, k) = k + 4` and
`s(5, k) = (k² + 5k)/2 + 5`, presumes that `s(c, k)` always exists, and conjectures that for
every `c ≥ 1` there is a polynomial `f_c` with `s(c, k) = f_c(k)` for all `k`.

We consider finite union-closed families of finite subsets of `ℕ`. We state the conjecture,
including the existence of `s(c, k)`: for each `c` there is a rational polynomial whose value at
every `k` is the least such threshold.
-/

namespace OMA.S_mo_233319

/-- `s` works as a threshold for `c` and `k`. -/
def Works (c k s : ℕ) : Prop :=
  ∀ F : Finset (Finset ℕ), (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    s ≤ (F.filter fun A => k ≤ A.card).card →
    ∃ T ⊆ F, T.card = c ∧ ∃ S : Finset ℕ, k ≤ S.card ∧ ∀ A ∈ T, S ⊆ A

/-- MathOverflow 233319: for every `c ≥ 1`, `s(c, k)` exists and is a polynomial in `k`. -/
theorem main : ∀ c : ℕ, 1 ≤ c → ∃ f : Polynomial ℚ, ∀ k : ℕ,
    ∃ s : ℕ, (s : ℚ) = f.eval (k : ℚ) ∧ IsLeast {s | Works c k s} s := by
  sorry

end OMA.S_mo_233319
