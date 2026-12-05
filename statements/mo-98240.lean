import Mathlib

namespace OMA.S_mo_98240

/-- A sampler with exactly k binomial draws, each allowed to depend on earlier counts. -/
inductive Sampler : ℕ → Type
  | stop : Sampler 0
  | draw {k : ℕ} (trials : ℕ) (p : Set.Icc (0 : ℝ) 1)
      (next : ℕ → Sampler k) : Sampler (k + 1)

noncomputable def mass : {k : ℕ} → Sampler k → List ℕ → ℝ
  | _, .stop, [] => 1
  | _, .stop, _ :: _ => 0
  | _, .draw _ _ _, [] => 0
  | _, .draw n p next, x :: xs =>
      (n.choose x : ℝ) * (p : ℝ) ^ x * (1 - (p : ℝ)) ^ (n - x) * mass (next x) xs

noncomputable def histogramMass (n : ℕ) (bins : List (ℝ × ℕ)) : ℝ :=
  if (bins.map Prod.snd).sum = n then
    (n.factorial : ℝ) * (bins.map fun b => b.1 ^ b.2 / (b.2.factorial : ℝ)).prod
  else 0

theorem main : ∀ (n : ℕ) (p : List ℝ), (∀ w ∈ p, 0 ≤ w) → p.sum = 1 →
    ∃ sampler : Sampler p.length, ∀ x : List ℕ, x.length = p.length →
      mass sampler x = histogramMass n (p.zip x) := by sorry

end OMA.S_mo_98240
