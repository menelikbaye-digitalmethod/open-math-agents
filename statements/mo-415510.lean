import Mathlib

/- Determine whether the squared complementary elliptic-integral ratio is positive rational.
https://mathoverflow.net/questions/415510
Real input is supplied by a Cauchy oracle (a rational approximation at each
requested precision). A sequential oracle decision procedure may stop after
any finite prefix, and must be correct on every name of each valid input. -/
namespace OMA.S_mo_415510

noncomputable def K (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(Real.pi / 2), 1 / Real.sqrt (1 - x^2 * Real.sin t ^ 2)

noncomputable def ratio (x : ℝ) : ℝ := K (Real.sqrt (1 - x^2)) ^ 2 / K x ^ 2
def Name (a : ℕ → ℚ) (x : ℝ) : Prop :=
  ∀ n, |(a n : ℝ) - x| ≤ (1 / 2 : ℝ) ^ n
def PosRat (y : ℝ) : Prop := ∃ q : ℚ, 0 < q ∧ (q : ℝ) = y

/-- No finite-query oracle algorithm decides positive rationality of the elliptic ratio
on all real inputs in (0,1). Source: https://mathoverflow.net/questions/415510 -/
theorem main : ¬ ∃ stop : List ℚ → Option Bool,
    ∀ (x : ℝ) (a : ℕ → ℚ), 0 < x → x < 1 → Name a x →
      (∃ n b, stop (List.ofFn (fun i : Fin n => a i)) = some b) ∧
      ∀ n b, stop (List.ofFn (fun i : Fin n => a i)) = some b →
        (b = true ↔ PosRat (ratio x)) := by sorry
end OMA.S_mo_415510
