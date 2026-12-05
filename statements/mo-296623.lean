import Mathlib
/-! # What is the extreme value distribution for the Kolmogorov-Smirnov D statistic?
https://mathoverflow.net/questions/296623 -/
namespace OMA.S_mo_296623
noncomputable section
/-- Pooled ranks (zero based) assigned to the `a+b` labelled observations. All permutations are equiprobable under the common continuous null. Take the greatest absolute empirical CDF difference over all prefix lengths. -/
def rankKS (a b : ℕ) (π : Equiv.Perm (Fin (a+b))) : ℝ :=
  (Finset.univ : Finset (Fin (a+b+1))).sup' Finset.univ_nonempty fun k =>
    |((Finset.univ.filter fun i : Fin a => (π (i.castAdd b)).val < k.val).card : ℝ) / a -
      ((Finset.univ.filter fun j : Fin b => (π (j.natAdd a)).val < k.val).card : ℝ) / b|
def maxKS (a b n : ℕ) (ω : Fin n → Equiv.Perm (Fin (a+b))) : ℝ :=
  (Finset.univ : Finset (Fin (n+1))).sup' Finset.univ_nonempty fun i =>
    if h : i.val < n then rankKS a b (ω ⟨i.val,h⟩) else 0
/-- Exact null CDF for independent runs (probabilities as uniform counts), and its limiting law at fixed positive sample sizes. -/
theorem main : ∀ a b : ℕ, 0 < a → 0 < b →
  (∀ n : ℕ, 0 < n → ∀ x : ℝ,
    ((Finset.univ.filter fun ω : Fin n → Equiv.Perm (Fin (a+b)) => maxKS a b n ω ≤ x).card : ℝ) /
      Fintype.card (Fin n → Equiv.Perm (Fin (a+b))) =
    (((Finset.univ.filter fun π : Equiv.Perm (Fin (a+b)) => rankKS a b π ≤ x).card : ℝ) /
      Fintype.card (Equiv.Perm (Fin (a+b)))) ^ n) ∧
  (∀ x : ℝ, Filter.Tendsto (fun n : ℕ =>
    ((Finset.univ.filter fun ω : Fin n → Equiv.Perm (Fin (a+b)) => maxKS a b n ω ≤ x).card : ℝ) /
      Fintype.card (Fin n → Equiv.Perm (Fin (a+b)))) Filter.atTop
    (nhds (if x < 1 then 0 else 1))) := by sorry
end
end OMA.S_mo_296623
