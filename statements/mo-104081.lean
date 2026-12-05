import Mathlib

/-!
# A uniform binomial-tail bound

Source: Navin Goyal, https://mathoverflow.net/questions/104081.
The requested improvement removes a parameter-dependent factor 1/(a-b).
Accordingly the big-O constant and any absolute starting index are uniform in a,b.
-/
namespace OMA.S_mo_104081
open Finset

noncomputable def mass (j : ℕ) (p : ℝ) (s : ℕ) :=
  (j.choose s:ℝ) * p^s * (1-p)^(j-s)

noncomputable def cdf (j : ℕ) (p : ℝ) (s : ℕ) := ∑ i ∈ range (s+1), mass j p i

noncomputable def ratioSum (j : ℕ) (a b : ℝ) :=
  ∑ s ∈ range (j+1), mass j a s / cdf (j+1) b s

theorem main : ∃ C : ℝ, 0<C ∧ ∃ j₀ : ℕ, ∀ (j : ℕ) (a b : ℝ),
    j₀≤j → 0<b → b<a → a<1 → 1/(a-b)<(j:ℝ) →
    ratioSum j a b ≤ 1+C*Real.exp (-(a-b)^2*j) := by
  sorry

end OMA.S_mo_104081
