import Mathlib

/-!
# Property of a smooth function is true for almost every function

Source: https://mathoverflow.net/questions/477377
Credit: @Aryan-Poonacha

My question is, is this property generic? That is, given any smooth function $h:\mathbb{R}^n\to \mathbb{R}$, and $\epsilon>0$ is there a ‘nice’ smooth function $\tilde{h}$, such that $$\lVert h-\tilde{h}\rVert_\infty <\epsilon?$$
No later mathematical ask is omitted. Smooth maps between the embedded submanifolds are represented by local smooth ambient extensions. The strict uniform bound uses one common upper bound below ε. The source had no accepted answer on 2026-11-29.
The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_477377

/-- A map is smooth on a subset A if near each point of A it agrees with a smooth map of the ambient space. -/
def SmoothOnSubset {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ A, ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ x ∈ U ∧
    ∃ G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G U ∧ Set.EqOn G g (U ∩ A)

/-- The Gauss map x ↦ df(x)/‖df(x)‖, with df(x) identified with the gradient. -/
noncomputable def gaussMap {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  fun x => ‖gradient f x‖⁻¹ • gradient f x

/-- f is nice: 0 is a regular value and the Gauss map is a diffeomorphism f⁻¹(0) → S^(n-1). -/
def Nice {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ x, f x = 0 → Function.Surjective (fderiv ℝ f x)) ∧
  ∃ k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
    Set.MapsTo (gaussMap f) (f ⁻¹' {0}) (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
    Set.MapsTo k (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (f ⁻¹' {0}) ∧
    Set.LeftInvOn k (gaussMap f) (f ⁻¹' {0}) ∧
    Set.RightInvOn k (gaussMap f) (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
    SmoothOnSubset (gaussMap f) (f ⁻¹' {0}) ∧
    SmoothOnSubset k (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)

theorem main : ∀ n : ℕ, 0 < n → ¬ (∀ h : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h → ∀ ε : ℝ, 0 < ε →
    ∃ h' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h' ∧ Nice h' ∧
      ∃ δ : ℝ, δ < ε ∧ ∀ x, |h x - h' x| ≤ δ) := by
  sorry

end OMA.S_mo_477377
