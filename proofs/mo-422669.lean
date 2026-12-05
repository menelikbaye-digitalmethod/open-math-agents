import OMAStatements.S_mo_422669
import Mathlib

open OMA.S_mo_422669
open scoped ContDiff Manifold

private noncomputable def phi (n : ℕ) : Circle →* Circle × Circle where
  toFun z := (z, z ^ n)
  map_one' := by simp
  map_mul' x y := by simp [mul_pow]

private noncomputable def K (n : ℕ) : Subgroup (Circle × Circle) :=
  (phi n).range

private lemma K_isClosed (n : ℕ) :
    IsClosed ((K n : Subgroup (Circle × Circle)) : Set (Circle × Circle)) := by
  have hcont : Continuous (phi n) := by
    change Continuous fun z : Circle => (z, z ^ n)
    fun_prop
  exact (isCompact_range hcont).isClosed

private lemma K_isCotoral (n : ℕ) : IsCotoral (⊥ : Subgroup (Circle × Circle)) (K n) := by
  refine ⟨K_isClosed n, bot_le, ?_⟩
  have hN : ((⊥ : Subgroup (Circle × Circle)).subgroupOf (K n)).Normal :=
    Subgroup.normal_of_isMulCommutative _
  refine ⟨hN, 1, ⟨?_⟩⟩
  let N : Subgroup (K n) := (⊥ : Subgroup (Circle × Circle)).subgroupOf (K n)
  let proj : K n →* (Fin 1 → Circle) :=
    { toFun := fun x _ => x.1.1
      map_one' := by funext _; rfl
      map_mul' := fun x y => by funext _; rfl }
  have hker : ∀ x ∈ N, proj x = 1 := by
    intro x hx
    have hx1 : (x : Circle × Circle) = 1 := hx
    funext _
    exact congrArg Prod.fst hx1
  let toF : K n ⧸ N →* (Fin 1 → Circle) := QuotientGroup.lift N proj hker
  let invF : (Fin 1 → Circle) → K n ⧸ N :=
    fun f => QuotientGroup.mk ⟨phi n (f 0), ⟨f 0, rfl⟩⟩
  have hleft : Function.LeftInverse invF toF := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      rcases x with ⟨_, z, rfl⟩
      rfl
  have hright : Function.RightInverse invF toF := by
    intro f
    funext i
    fin_cases i
    rfl
  refine
    { toFun := toF
      invFun := invF
      left_inv := hleft
      right_inv := hright
      map_mul' := toF.map_mul
      continuous_toFun := by
        apply continuous_quot_lift
        change Continuous (fun x : K n => fun _ : Fin 1 => x.1.1)
        fun_prop
      continuous_invFun := by
        refine continuous_quot_mk.comp ?_
        refine Continuous.subtype_mk ?_ _
        change Continuous (fun f : Fin 1 → Circle => (f 0, (f 0) ^ n))
        fun_prop }

private lemma K_injective : Function.Injective K := by
  intro m n hmn
  by_contra hne
  have hsub : ((m : ℝ) - (n : ℝ)) ≠ 0 := by
    intro h0
    apply hne
    exact Nat.cast_injective (sub_eq_zero.mp h0)
  let θ : ℝ := Real.pi / ((m : ℝ) - (n : ℝ))
  let z : Circle := Circle.exp θ
  have hmem : (z, z ^ m) ∈ K n := by
    rw [← hmn]
    exact ⟨z, rfl⟩
  rcases hmem with ⟨w, hw⟩
  have hwz : w = z := congrArg Prod.fst hw
  have hpow : z ^ n = z ^ m := by
    have := congrArg Prod.snd hw
    simpa [phi, hwz] using this
  have hpow1 : z ^ ((m : ℤ) - (n : ℤ)) = 1 := by
    rw [zpow_sub, zpow_natCast, zpow_natCast, hpow, mul_inv_cancel]
  have hexp : z ^ ((m : ℤ) - (n : ℤ)) = Circle.exp Real.pi := by
    dsimp [z]
    rw [← Circle.exp_intCast_mul]
    congr 1
    push_cast
    dsimp [θ]
    field_simp [hsub]
  exact Circle.exp_pi_ne_one (hexp.symm.trans hpow1)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422669.main) := by
  intro hmain
  have hbot : IsClosed ((⊥ : Subgroup (Circle × Circle)) : Set (Circle × Circle)) :=
    isClosed_singleton
  let hCS : ChartedSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (Circle × Circle) :=
    prodChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle (EuclideanSpace ℝ (Fin 1)) Circle
  have hLG :
      @LieGroup ℝ _ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) _
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) _ _
        𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ∞ (Circle × Circle) _ _ hCS := by
    rw [modelWithCornersSelf_prod]
    exact (inferInstance :
      LieGroup ((𝓡 1).prod (𝓡 1)) ∞ (Circle × Circle))
  obtain ⟨S, hS⟩ :=
    @hmain (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) _ _ _
      (Circle × Circle) _ _ _ _ _ hCS hLG ⊥ hbot
  have hmemS : ∀ n : ℕ, K n ∈ S := by
    intro n
    obtain ⟨K', hK'S, g, hg⟩ := hS (K n) (K_isCotoral n)
    have hconj : K'.map (MulAut.conj g).toMonoidHom = K' := by
      ext x
      simp [MulAut.conj_apply]
    rw [← hg, hconj]
    exact hK'S
  have hinf : (Set.range K).Infinite := Set.infinite_range_of_injective K_injective
  have hsub : Set.range K ⊆ (S : Set (Subgroup (Circle × Circle))) := by
    rintro _ ⟨n, rfl⟩
    exact hmemS n
  exact hinf (S.finite_toSet.subset hsub)
