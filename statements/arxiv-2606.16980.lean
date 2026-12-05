import Mathlib

/-!
# Independence of the Carlotto–Schulz eigenmodes

Oscar Perdomo, *The stability index and Yau’s conjecture for Carlotto-Schulz
minimal hypertori, part II*, linear independence assertion preceding Corollary 3.2.
https://arxiv.org/abs/2606.16980

The family consists of the Gauss-map components (5) and all mixed modes
from Lemma 3.1. The profile endpoint data and strict decrease of theta
from Theorem 2.1 give the nonvanishing needed for the independence argument.
Time is the real parameter of the periodic profile.
-/

namespace OMA.S_arxiv_2606_16980

abbrev UnitSphere (n : ℕ) := {y : Fin n → ℝ // ∑ i, (y i)^2 = 1}

noncomputable def normalY (r θ α : ℝ) : ℝ :=
  Real.cos r * Real.sin α * Real.cos θ + Real.cos α * Real.sin θ

noncomputable def normalZ (r θ α : ℝ) : ℝ :=
  Real.cos r * Real.sin α * Real.sin θ - Real.cos α * Real.cos θ

noncomputable def normalT (r α : ℝ) : ℝ := -Real.sin r * Real.sin α

noncomputable def mixedWeight (n : ℕ) (r θ : ℝ) : ℝ :=
  (((Real.sin r)⁻¹)^2 * (Real.cos θ)⁻¹ * (Real.sin θ)⁻¹)^(n - 1)

theorem main : ∀ (n : ℕ) (hn : 1 < n) (r θ α : ℝ → ℝ) (s : ℝ)
    (hr₀ : r 0 ∈ Set.Ioo 0 Real.pi) (hθ₀ : θ 0 = Real.pi / 4)
    (hα₀ : α 0 = -(Real.pi / 2)) (hθs : θ s ∈ Set.Ioo 0 (Real.pi / 4))
    (hrs : r s = Real.pi / 2) (hαs : α s = 0)
    (a b : Fin n → ℝ) (c : ℝ) (d : Fin n → Fin n → ℝ),
    (∀ (t : ℝ) (y z : UnitSphere n),
      normalY (r t) (θ t) (α t) * (∑ i, a i * y.1 i) +
      normalZ (r t) (θ t) (α t) * (∑ j, b j * z.1 j) +
      c * normalT (r t) (α t) +
      mixedWeight n (r t) (θ t) * (∑ i, ∑ j, d i j * y.1 i * z.1 j) = 0) →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  sorry

end OMA.S_arxiv_2606_16980
