import Mathlib

/-! Fundamental solution of parabolic PDE with variable coefficients.
Source: https://mathoverflow.net/questions/312703

We use the operator-valued (spatially smeared) Dirichlet kernel. In the
Dirichlet realization take H = L²(Ω), V = H¹₀(Ω), G = L²(Ω; ℝᵈ), J the
inclusion, D the weak gradient and A multiplication by the coefficient
matrix. A pair (u,w) in the graph means that w = div(a ∇u) weakly with
zero Dirichlet data. The causal forward fundamental solution is represented
by U(t-s) for s<t and zero for s>t; its unit jump is U(0)=I.
-/

namespace OMA.S_mo_312703

variable {H V G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

def Graph (J : V → H) (D : V → G) (A : G → G) (u w : H) : Prop :=
  ∃ v : V, J v = u ∧ ∀ q : V, inner ℝ w (J q) = -inner ℝ (A (D v)) (D q)

/-- Reciprocity and the backward equation. The last identity tests the causal
kernel against a time-dependent spatial test in the Dirichlet operator domain.
It states `(∂ₛ + divᵧ(a ∇ᵧ)) Z = -δ`, with the kernel paired against arbitrary
spatial data `h` in the observation variable. The time integral stops at `t`
because the causal kernel vanishes for `s > t`. -/
theorem main :
    ∀ (J : V → H) (D : V → G) (A : G → G)
      (_ : ∀ p q : G, inner ℝ (A p) q = inner ℝ p (A q))
      (U : ℝ → H → H) (W : ℝ → H → H),
      (∀ h, U 0 h = h) →
      (∀ h, ContinuousOn (fun r => U r h) (Set.Ici 0)) →
      (∀ r > 0, ∀ h, HasDerivAt (fun z => U z h) (W r h) r ∧
        Graph J D A (U r h) (W r h)) →
      (∀ r ≥ 0, ∀ h k, inner ℝ (U r h) k = inner ℝ h (U r k)) ∧
      (∀ t s : ℝ, s < t → ∀ h k l, Graph J D A k l →
        HasDerivAt (fun z => inner ℝ (U (t-z) h) k) (-inner ℝ (U (t-s) h) l) s) ∧
      (∀ b t : ℝ, b < t → ∀ (h : H) (φ φ' Lφ : ℝ → H),
        φ b = 0 → ContinuousOn φ (Set.Icc b t) →
        (∀ s ∈ Set.Ioo b t, HasDerivAt φ (φ' s) s ∧ Graph J D A (φ s) (Lφ s)) →
        IntervalIntegrable (fun s => inner ℝ (U (t-s) h) (-φ' s + Lφ s)) MeasureTheory.volume b t →
        (∫ s in b..t, inner ℝ (U (t-s) h) (-φ' s + Lφ s)) = -inner ℝ h (φ t)) := by
  sorry

end OMA.S_mo_312703
