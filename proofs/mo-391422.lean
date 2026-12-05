import OMAStatements.S_mo_391422
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_391422.main := by
  intro Γ G _ _ _ _ _ H ρ hρ
  let F : {a : G // ∀ γ, a * ρ γ * a⁻¹ ∈ H} → {f : Γ → H // Continuous f} :=
    fun a => ⟨fun γ => ⟨a.1 * ρ γ * a.1⁻¹, a.2 γ⟩,
      ((continuous_const.mul hρ).mul continuous_const).subtype_mk _⟩
  refine ⟨F, fun _ _ => rfl, ?_, ?_⟩
  · rintro f ⟨a, ha⟩
    refine ⟨⟨a, fun γ => ha γ ▸ (f.1 γ).property⟩, ?_⟩
    apply Subtype.ext
    funext γ
    apply Subtype.ext
    exact (ha γ).symm
  · intro a b
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨h, a.1⁻¹ * (h : G)⁻¹ * b.1, ?_, by group⟩
      intro γ
      have e := congrArg (fun x : H => (x : G)) (hh γ)
      change b.1 * ρ γ * b.1⁻¹ = (h : G) * (a.1 * ρ γ * a.1⁻¹) * (h : G)⁻¹ at e
      calc
        _ = a.1⁻¹ * (h : G)⁻¹ * (b.1 * ρ γ * b.1⁻¹) * b.1 := by group
        _ = _ := by rw [e]; group
    · rintro ⟨h, c, hc, hb⟩
      refine ⟨h, fun γ => Subtype.ext ?_⟩
      change b.1 * ρ γ * b.1⁻¹ = (h : G) * (a.1 * ρ γ * a.1⁻¹) * (h : G)⁻¹
      rw [hb]
      calc
        _ = (h : G) * a.1 * (c * ρ γ) * c⁻¹ * a.1⁻¹ * (h : G)⁻¹ := by group
        _ = _ := by rw [hc γ]; group
