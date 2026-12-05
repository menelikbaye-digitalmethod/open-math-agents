import Mathlib
/-!
# A regular tetrahedron on the unit sphere
The four sign vectors (1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1),
scaled by 1/√3, are unit vectors with pairwise inner product −1/3. Thus
they realize the regular four-point configuration on S² with spherical
distance arccos(−1/3) mentioned in the question.
Source: https://mathoverflow.net/questions/280601
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_280601

noncomputable def p (s : ℝ) (i : Bool × Bool) : Fin 3 → ℝ :=
  if i.1 then (if i.2 then ![1/s,1/s,1/s] else ![1/s,-1/s,-1/s])
  else (if i.2 then ![-1/s,1/s,-1/s] else ![-1/s,-1/s,1/s])

theorem main : ∀ s : ℝ, 0 < s → s^2=3 →
  (∀ i, ∑ k, p s i k * p s i k = 1) ∧
  (∀ i j, i ≠ j → ∑ k, p s i k * p s j k = -(1:ℝ)/3) := by sorry
end OMA.S_mo_280601