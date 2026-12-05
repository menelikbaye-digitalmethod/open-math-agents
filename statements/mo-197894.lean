import Mathlib

/-!
# Two lower-order terms for the mean longest increasing subsequence

Source: https://mathoverflow.net/questions/197894
Credit: @strickvl

We use uniform permutations of Fin n. The real constants m₁,m₂ are pinned
by the limiting first and second raw moments after centering at 2√n and
scaling by n^(1/6); the Baik–Deift–Johansson theorem identifies these with
the moments of the GUE Tracy–Widom law. The last limits specify the error
after two additional terms of the mean and one correction to its increment.
-/

namespace OMA.S_mo_197894

open Filter
open scoped Topology Classical

noncomputable def lis {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  Finset.univ.sup fun S : Finset (Fin n) =>
    if StrictMonoOn π (S : Set (Fin n)) then S.card else 0

noncomputable def average (n : ℕ) (f : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  (∑ π, f π) / n.factorial

noncomputable def mean (n : ℕ) : ℝ := average n fun π => lis π

noncomputable def scale (n : ℕ) : ℝ := (n : ℝ) ^ (1/6 : ℝ)

noncomputable def scaled (n : ℕ) (π : Equiv.Perm (Fin n)) : ℝ :=
  ((lis π : ℝ) - 2 * Real.sqrt n) / scale n

theorem main :
    ∃ m₁ m₂ : ℝ,
      Tendsto (fun n : ℕ => average n (scaled n)) atTop (𝓝 m₁) ∧
      Tendsto (fun n : ℕ => average n (fun π => (scaled n π)^2)) atTop (𝓝 m₂) ∧
      Tendsto (fun n : ℕ => scale n * (mean n - 2 * Real.sqrt n -
        m₁ * scale n - 1/2)) atTop (𝓝 (m₂ / 60)) ∧
      Tendsto (fun n : ℕ => (n : ℝ)^(5/6 : ℝ) *
        (mean (n+1) - mean n - (Real.sqrt n)⁻¹)) atTop (𝓝 (m₁ / 6)) := by
  sorry

end OMA.S_mo_197894
