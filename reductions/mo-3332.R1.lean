import OMAStatements.S_mo_3332

-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-- Reduction mo-3332.R1 of Two Commuting Mappings in the Disk

/-!
Two-Dimensional Brouwer Fixed-Point Reduction, Homeomorphism and Unique-Fixed-Point Discharges

Proves unconditionally (modulo the classical 2D Brouwer Fixed-Point Theorem `H1` on the closed unit
disk):
1. Invertible-Map Coincidence (`coincidence_of_bijective_left`, `coincidence_of_bijective_right`):
   since `closedBall 0 1 ⊆ ℝ²` is compact and Hausdorff, any continuous bijection `f` of the disk is
   a homeomorphism (`Continuous.homeoOfEquivCompactToT2`); applying Brouwer (`H1`) to `f⁻¹ ∘ g`
   (respectively `g⁻¹ ∘ f`) yields `x` with `f x = g x`.
2. Fixed-Point Invariance (`commute_preserves_fixed_left`, `commute_preserves_fixed_right`) and
   Unique-Fixed-Point Discharge (`coincidence_of_not_two_fixed_left`,
   `coincidence_of_not_two_fixed_right`): `f ∘ g = g ∘ f` implies `g` maps `Fix(f)` into `Fix(f)`
   and `f` maps `Fix(g)` into `Fix(g)`; combined with Brouwer (`Fix(f)` and `Fix(g)` nonempty),
   whenever either `f` or `g` has at most one fixed point (covering all constant maps, strict
   contractions, and unique-fixed-point maps), `g x₀ = x₀ = f x₀` gives an immediate coincidence.

Splits the problem into:
* `H1`: Classical 2D Brouwer Fixed-Point Theorem on `closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1`.
* `H2`: Coincidence of commuting continuous self-maps `f, g` of the closed unit disk when neither
  `f` nor `g` is bijective and both `Fix(f)` and `Fix(g)` contain at least two distinct points.
-/

namespace OMA.R_mo_3332_R1

open Metric

/-- If `f` is a continuous bijection of the closed unit disk, Brouwer's fixed-point property applied
to `f⁻¹ ∘ g` produces a coincidence `f x = g x`. -/
private lemma coincidence_of_bijective_left
    (hbrouwer :
      ∀ h : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, Continuous h → ∃ x, h x = x)
    {f g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hf : Continuous f) (hg : Continuous g) (hbij : Function.Bijective f) :
    ∃ x, f x = g x := by
  let e :
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Equiv.ofBijective f hbij
  have he_cont : Continuous e := hf
  have he_symm_cont : Continuous e.symm :=
    (Continuous.homeoOfEquivCompactToT2 he_cont).symm.continuous
  obtain ⟨x, hx⟩ := hbrouwer (e.symm ∘ g) (he_symm_cont.comp hg)
  refine ⟨x, ?_⟩
  have hex : e (e.symm (g x)) = e x := congrArg e hx
  rw [e.apply_symm_apply] at hex
  exact hex.symm

/-- Symmetric bijective discharge when `g` is a continuous bijection of the closed unit disk. -/
private lemma coincidence_of_bijective_right
    (hbrouwer :
      ∀ h : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, Continuous h → ∃ x, h x = x)
    {f g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hf : Continuous f) (hg : Continuous g) (hbij : Function.Bijective g) :
    ∃ x, f x = g x := by
  obtain ⟨x, hx⟩ := coincidence_of_bijective_left hbrouwer hg hf hbij
  exact ⟨x, hx.symm⟩

/-- Commuting self-maps `f ∘ g = g ∘ f`: `g` preserves every fixed point of `f`. -/
private lemma commute_preserves_fixed_left {X : Type} {f g : X → X}
    (hcomm : f ∘ g = g ∘ f) {x : X} (hx : f x = x) : f (g x) = g x :=
  (congrFun hcomm x).trans (congrArg g hx)

/-- Commuting self-maps `f ∘ g = g ∘ f`: `f` preserves every fixed point of `g`. -/
private lemma commute_preserves_fixed_right {X : Type} {f g : X → X}
    (hcomm : f ∘ g = g ∘ f) {y : X} (hy : g y = y) : g (f y) = f y :=
  (congrFun hcomm.symm y).trans (congrArg f hy)

/-- If `f` does not admit two distinct fixed points, Brouwer's fixed point `x₀` of `f` is fixed by
`g` as well, yielding `f x₀ = g x₀`. -/
private lemma coincidence_of_not_two_fixed_left
    (hbrouwer :
      ∀ h : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, Continuous h → ∃ x, h x = x)
    {f g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hf : Continuous f) (hcomm : f ∘ g = g ∘ f)
    (hnot2 : ¬ ∃ x₁ x₂, x₁ ≠ x₂ ∧ f x₁ = x₁ ∧ f x₂ = x₂) :
    ∃ x, f x = g x := by
  obtain ⟨x₀, hx₀⟩ := hbrouwer f hf
  have hgx₀ : f (g x₀) = g x₀ := commute_preserves_fixed_left hcomm hx₀
  have heq : x₀ = g x₀ := by
    by_contra hne
    exact hnot2 ⟨x₀, g x₀, hne, hx₀, hgx₀⟩
  exact ⟨x₀, hx₀.trans heq⟩

/-- Symmetric unique-fixed-point discharge when `g` does not admit two distinct fixed points. -/
private lemma coincidence_of_not_two_fixed_right
    (hbrouwer :
      ∀ h : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, Continuous h → ∃ x, h x = x)
    {f g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hg : Continuous g) (hcomm : f ∘ g = g ∘ f)
    (hnot2 : ¬ ∃ y₁ y₂, y₁ ≠ y₂ ∧ g y₁ = y₁ ∧ g y₂ = y₂) :
    ∃ x, f x = g x := by
  obtain ⟨y₀, hy₀⟩ := coincidence_of_not_two_fixed_left hbrouwer hg hcomm.symm hnot2
  exact ⟨y₀, hy₀.symm⟩

/-- Classical 2D Brouwer Fixed-Point Theorem: every continuous self-map of the closed unit disk in
`ℝ²` admits a fixed point. -/
def H1 : Prop :=
  ∀ h : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
    Continuous h → ∃ x, h x = x

/-- Open commuting-disk-maps coincidence problem for non-bijective continuous self-maps `f, g` each
possessing at least two distinct fixed points. -/
def H2 : Prop :=
  ∀ f g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
    Continuous f →
    Continuous g →
    f ∘ g = g ∘ f →
    ¬ Function.Bijective f →
    ¬ Function.Bijective g →
    (∃ x₁ x₂, x₁ ≠ x₂ ∧ f x₁ = x₁ ∧ f x₂ = x₂) →
    (∃ y₁ y₂, y₁ ≠ y₂ ∧ g y₁ = y₁ ∧ g y₂ = y₂) →
    (∀ x, f x = x → f (g x) = g x) →
    (∀ y, g y = y → g (f y) = f y) →
    ∃ x, f x = g x

theorem main : H1 → H2 → type_of% @OMA.S_mo_3332.main := by
  intro h1 h2 f g hf hg hcomm
  by_cases hbij_f : Function.Bijective f
  · exact coincidence_of_bijective_left h1 hf hg hbij_f
  · by_cases hbij_g : Function.Bijective g
    · exact coincidence_of_bijective_right h1 hf hg hbij_g
    · by_cases hfix_f : ∃ x₁ x₂, x₁ ≠ x₂ ∧ f x₁ = x₁ ∧ f x₂ = x₂
      · by_cases hfix_g : ∃ y₁ y₂, y₁ ≠ y₂ ∧ g y₁ = y₁ ∧ g y₂ = y₂
        · exact h2 f g hf hg hcomm hbij_f hbij_g hfix_f hfix_g
            (fun _ hx => commute_preserves_fixed_left hcomm hx)
            (fun _ hy => commute_preserves_fixed_right hcomm hy)
        · exact coincidence_of_not_two_fixed_right h1 hg hcomm hfix_g
      · exact coincidence_of_not_two_fixed_left h1 hf hcomm hfix_f

end OMA.R_mo_3332_R1
