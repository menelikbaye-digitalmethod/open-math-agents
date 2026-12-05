import Mathlib

/-!
# The Dirichlet series of the harmonic numbers

Source: https://mathoverflow.net/questions/457508

Consider the Dirichlet series
`F(s) = ∑' n : ℕ, (harmonic n : ℂ) / (n : ℂ) ^ s`
of the harmonic numbers `H_n = ∑_{k=1}^n 1/k`.

MathOverflow question 457508 asks for its analytic continuation, closed-form/zeta-related
representation, and asymptotic behavior at `s = 1`. Using the Euler-Maclaurin asymptotic
expansion of `H_n`, `F(s)` admits a meromorphic continuation `G` to all of `ℂ` of the form
`-ζ'(s) + γ ζ(s) + ∑ c_m ζ(s + m) + R_K(s)` on `Re(s) > -K`, analytic away from
`{1 - m | m : ℕ}`, with a double pole at `s = 1` satisfying
`G(s) = 1 / (s - 1)^2 + γ / (s - 1) + O(1)` as `s → 1`.
-/

namespace OMA.S_mo_457508

theorem main :
    (∀ s : ℂ, Summable (fun n : ℕ => (harmonic n : ℂ) / (n : ℂ) ^ s) ↔ 1 < s.re) ∧
      (∃ G : ℂ → ℂ,
        MeromorphicOn G Set.univ ∧
        AnalyticOnNhd ℂ G {s : ℂ | ∀ m : ℕ, s ≠ 1 - (m : ℂ)} ∧
        (∀ s : ℂ, 1 < s.re → G s = ∑' n : ℕ, (harmonic n : ℂ) / (n : ℂ) ^ s) ∧
        Filter.Tendsto (fun s : ℂ => (s - 1) ^ 2 * G s) (nhdsWithin 1 {1}ᶜ) (nhds 1) ∧
        Filter.Tendsto (fun s : ℂ => (s - 1) * (G s - ((s - 1) ^ 2)⁻¹))
          (nhdsWithin 1 {1}ᶜ) (nhds (Real.eulerMascheroniConstant : ℂ))) ∧
      Filter.Tendsto (fun s : ℝ => (s - 1) ^ 2 * ∑' n : ℕ, (harmonic n : ℝ) / (n : ℝ) ^ s)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
  sorry

end OMA.S_mo_457508
