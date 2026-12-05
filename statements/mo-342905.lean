import Mathlib

open scoped BigOperators

namespace OMA.S_mo_342905

abbrev Config (V E : Type*) := (V → ℂ) × (E → Circle)

noncomputable def layerAction {V E L : Type*} (layer : V → L) (src dst : E → V)
    (g : L → Circle) (z : Config V E) : Config V E :=
  (fun v => (g (layer v) : ℂ) * z.1 v,
   fun e => g (layer (src e)) * z.2 e * (g (layer (dst e)))⁻¹)

def covDiff {V E : Type*} (src dst : E → V) (z : Config V E) (e : E) : ℂ :=
  (z.2 e : ℂ) * z.1 (dst e) - z.1 (src e)

noncomputable def phase {L : Type*} (f : L → ℝ) (α : ℝ) : L → Circle :=
  fun l => Circle.exp (α * f l)

def dot {d : ℕ} (a b : Fin d → ℝ) : ℝ := ∑ i, a i * b i

def affineShift {d : ℕ} (a b : Fin d → ℝ) (c : ℝ)
    (θ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  θ (x + a) + dot b x + c

theorem main :
    (∀ {V E L : Type*} (layer : V → L) (src dst : E → V),
      ∃ U : (L → Circle) →* Equiv.Perm (Config V E),
        (∀ g z, U g z = layerAction layer src dst g z) ∧
        ∀ g z e, covDiff src dst (U g z) e =
          (g (layer (src e)) : ℂ) * covDiff src dst z e) ∧
    (∀ {L : Type*} (A : Set L), ∃ M : (L → Circle) →* (L → Circle),
      (∀ g l, l ∈ A → M g l = g l) ∧ (∀ g l, l ∉ A → M g l = 1)) ∧
    (∀ {L : Type*} (f : L → ℝ),
      (∃ h : Multiplicative ℝ →* (L → Circle), ∀ α, h (Multiplicative.ofAdd α) = phase f α) ∧
      (Function.Periodic (phase f) (2 * Real.pi) ↔ ∀ l, ∃ n : ℤ, f l = (n : ℝ))) ∧
    (∀ (d : ℕ) (a b a' b' : Fin d → ℝ) (c c' : ℝ) (θ : (Fin d → ℝ) → ℝ),
      affineShift a b c (affineShift a' b' c' θ) =
        affineShift (a + a') (b + b') (c + c' + dot b' a) θ ∧
      affineShift (-a) (-b) (-c + dot b a) (affineShift a b c θ) = θ ∧
      ∀ x, Circle.exp (affineShift 0 b c θ x) =
        Circle.exp (dot b x + c) * Circle.exp (θ x)) := by
  sorry

end OMA.S_mo_342905
