import Mathlib

/-! # Likelihood estimator for inhomgeneous Poisson process
https://mathoverflow.net/questions/348553

The proposed partition estimator presupposes attainment of the binned likelihood.
We use a scalar parameter (a one-coordinate vector), and encode a counting sample
by its observed nonnegative increments on the partition. -/
namespace OMA.S_mo_348553

noncomputable def likelihood {k n : ℕ} (f : ℝ → ℝ → ℝ) (t : Fin (k+1) → ℝ)
    (x : Fin k → Fin n → ℕ) (b : ℝ) : ℝ :=
  ∏ i : Fin k, ∏ j : Fin n,
    let m := ∫ s in t i.castSucc..t i.succ, f s b
    Real.exp (-m) * m ^ (x i j) / (x i j).factorial

theorem main : ∀ (k n : ℕ), 0 < k → 0 < n → ∀ (T : ℝ), 0 < T →
    ∀ (t : Fin (k+1) → ℝ), StrictMono t → t 0 = 0 → t (Fin.last k) = T →
    ∀ (f : ℝ → ℝ → ℝ), (∀ s b, 0 < f s b) → (∀ b, Continuous (fun s => f s b)) →
    ∀ x : Fin k → Fin n → ℕ, ∃ b : ℝ, ∀ c : ℝ, likelihood f t x c ≤ likelihood f t x b := by sorry
end OMA.S_mo_348553
