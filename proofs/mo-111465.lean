import OMAStatements.S_mo_111465
import Mathlib

theorem OMA.x3 (g : Multiplicative (ZMod 3)) :
    (MonoidAlgebra.of ℚ _ g : MonoidAlgebra ℚ (Multiplicative (ZMod 3))) ^ 3 = 1 := by
  rw [← map_pow]
  have : g ^ 3 = 1 := by
    have h : ∀ h : Multiplicative (ZMod 3), h ^ 3 = 1 := by decide
    exact h g
  rw [this, map_one]

theorem OMA.Dzero (a : MonoidAlgebra ℚ (Multiplicative (ZMod 3))) :
    KaehlerDifferential.D ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3))) a = 0 := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    have h3 := congrArg (KaehlerDifferential.D ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3))))
      (OMA.x3 g)
    rw [Derivation.leibniz_pow, Derivation.map_one_eq_zero] at h3
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_eq_zero] at h3
    rcases h3 with h3 | h3
    · norm_num at h3
    · have : KaehlerDifferential.D ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3)))
            (MonoidAlgebra.of ℚ _ g) =
          (MonoidAlgebra.of ℚ _ g : MonoidAlgebra ℚ (Multiplicative (ZMod 3))) •
            ((MonoidAlgebra.of ℚ _ g : MonoidAlgebra ℚ (Multiplicative (ZMod 3))) ^ (3 - 1) •
            KaehlerDifferential.D ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3)))
              (MonoidAlgebra.of ℚ _ g)) := by
        rw [smul_smul, ← pow_succ', OMA.x3, one_smul]
      rw [this, h3, smul_zero]
  | add f g hf hg => rw [map_add, hf, hg, add_zero]
  | smul r f hf =>
    rw [(KaehlerDifferential.D ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3)))).map_smul r f, hf,
      smul_zero]

theorem OMA.unram : Algebra.FormallyUnramified ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3))) := by
  constructor
  have htop : (⊤ : Submodule (MonoidAlgebra ℚ (Multiplicative (ZMod 3)))
      Ω[(MonoidAlgebra ℚ (Multiplicative (ZMod 3)))⁄ℚ]) = ⊥ := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_eq_bot]
    rintro _ ⟨a, rfl⟩
    exact OMA.Dzero a
  exact ⟨fun a b => by
    have ha : a ∈ (⊥ : Submodule (MonoidAlgebra ℚ (Multiplicative (ZMod 3)))
      Ω[(MonoidAlgebra ℚ (Multiplicative (ZMod 3)))⁄ℚ]) := htop ▸ Submodule.mem_top
    have hb : b ∈ (⊥ : Submodule (MonoidAlgebra ℚ (Multiplicative (ZMod 3)))
      Ω[(MonoidAlgebra ℚ (Multiplicative (ZMod 3)))⁄ℚ]) := htop ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at ha hb
    rw [ha, hb]⟩

theorem OMA.et : Algebra.Etale ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 3))) := by
  haveI := OMA.unram
  exact
  { formallyEtale := Algebra.FormallyEtale.of_formallyUnramified_of_field ℚ _
    finitePresentation := (Algebra.FinitePresentation.of_finiteType).1 inferInstance }

theorem OMA.nosplit (n : ℕ) :
    ¬ Nonempty (MonoidAlgebra ℚ (Multiplicative (ZMod 3)) ≃ₐ[ℚ] (Fin n → ℚ)) := by
  rintro ⟨e⟩
  set x : MonoidAlgebra ℚ (Multiplicative (ZMod 3)) :=
    MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd 1) with hxdef
  have hx : x ≠ 1 := by
    rw [hxdef, MonoidAlgebra.of_apply, MonoidAlgebra.one_def, Ne,
      MonoidAlgebra.single_left_inj one_ne_zero]
    decide
  apply hx
  apply e.injective
  rw [map_one]
  funext i
  have h := congrArg (fun f => f i) (congrArg e (OMA.x3 (Multiplicative.ofAdd 1)))
  simp only [map_pow, map_one, Pi.pow_apply, Pi.one_apply] at h
  rw [← hxdef] at h
  have : e x i = 1 := by nlinarith [sq_nonneg (e x i + 1/2), sq_nonneg (e x i - 1)]
  simpa using this

theorem OMA.solution : type_of% @OMA.S_mo_111465.main := by
  refine ⟨ℚ, inferInstance, MonoidAlgebra ℚ (Multiplicative (ZMod 3)), inferInstance,
    inferInstance, inferInstance, OMA.et, OMA.nosplit⟩
