import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2

/-!
# Kummer normalization for 2-power torsion classes in `Ш(E)`

Every `2 ^ e`-torsion class in `E.tateShafarevich` lifts to a continuous 1-cocycle with values in
`E[2 ^ e](ℚ̄)`, which is finite of cardinality at most `2 ^ (2 * e)`.
-/

open CategoryTheory ContinuousCohomology Limits Polynomial TopRep WeierstrassCurve Affine
open scoped Pointwise

namespace OMA_Kummer2

variable {Ω : Type*} [Field Ω]

private lemma eval_ΨSq_two (W : Affine Ω) {x y : Ω} (h : W.Equation x y) :
    (W.ΨSq 2).eval x = W.polynomialY.evalEval x y ^ 2 := by
  have e := congr_arg (evalEval x y) W.ψ₂_sq
  simp only [WeierstrassCurve.ψ₂, evalEval_pow, evalEval_add, evalEval_C, evalEval_mul,
    show (4 : Polynomial (Polynomial Ω)).evalEval x y = 4 by simp [evalEval]] at e
  rw [h, mul_zero, add_zero] at e
  rw [W.ΨSq_two, e]

private lemma eval_Φ_two (W : Affine Ω) {x y : Ω} (h : W.Equation x y) :
    (W.Φ 2).eval x = W.polynomialX.evalEval x y ^ 2 -
      W.a₁ * W.polynomialX.evalEval x y * W.polynomialY.evalEval x y -
      (W.a₂ + 2 * x) * W.polynomialY.evalEval x y ^ 2 := by
  have h' : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
    simpa [equation_iff] using h
  rw [W.Φ_two, evalEval_polynomialX, evalEval_polynomialY]
  simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C, b₄, b₆, b₈]
  linear_combination (8 * x + W.a₁ ^ 2 + 4 * W.a₂) * h'

private lemma card_two [CharZero Ω] [DecidableEq Ω] (W : Affine Ω) :
    Finite {P : W.Point // (2 : ℕ) • P = 0} ∧ Nat.card {P : W.Point // (2 : ℕ) • P = 0} ≤ 4 := by
  classical
  have hne : W.ΨSq 2 ≠ 0 := W.ΨSq_ne_zero (by norm_num)
  let S := (W.ΨSq 2).roots.toFinset
  have hy0 : ∀ {x y : Ω} {h : W.Nonsingular x y},
      (2 : ℕ) • Point.some x y h = 0 → W.polynomialY.evalEval x y = 0 := by
    intro x y h h2; by_contra hY
    have hy : y ≠ W.negY x y := fun e => hY <| by rw [evalEval_polynomialY]; rw [negY] at e; linear_combination e
    rw [two_nsmul, Point.add_self_of_Y_ne hy] at h2
    exact Point.some_ne_zero _ h2
  let f : {P : W.Point // (2 : ℕ) • P = 0} → Option {x : Ω // x ∈ S} := fun ⟨P, hP⟩ =>
    match P, hP with
    | .zero, _ => none
    | .some x y h, hP => some ⟨x, Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (by
        rw [IsRoot.def, eval_ΨSq_two W h.1, hy0 hP, zero_pow two_ne_zero]))⟩
  have hf : Function.Injective f := by
    rintro ⟨_ | ⟨x₁, y₁, h₁⟩, hP₁⟩ ⟨_ | ⟨x₂, y₂, h₂⟩, hP₂⟩ e
    · rfl
    · simp [f] at e
    · simp [f] at e
    · simp only [f, Option.some.injEq, Subtype.mk.injEq] at e; subst e
      have e1 := hy0 hP₁; have e2 := hy0 hP₂
      rw [evalEval_polynomialY] at e1 e2
      have hy : y₁ = y₂ := mul_left_cancel₀ (by norm_num : (2 : Ω) ≠ 0) (by linear_combination e1 - e2)
      subst hy; rfl
  refine ⟨Finite.of_injective f hf, ?_⟩
  have hle := Nat.card_le_card_of_injective f hf
  have hS : S.card ≤ 3 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ((W.natDegree_ΨSq_le 2).trans (by decide)))
  simp [Nat.card_eq_fintype_card] at hle; omega

private lemma card_pow_two [CharZero Ω] [DecidableEq Ω] (W : Affine Ω) (e : ℕ) :
    Finite {P : W.Point // (2 ^ e : ℕ) • P = 0} ∧
      Nat.card {P : W.Point // (2 ^ e : ℕ) • P = 0} ≤ 2 ^ (2 * e) := by
  induction e with
  | zero =>
    have : Subsingleton {P : W.Point // (2 ^ 0 : ℕ) • P = 0} :=
      ⟨fun ⟨_, h₁⟩ ⟨_, h₂⟩ => by simp at h₁ h₂; subst h₁ h₂; rfl⟩
    exact ⟨Finite.of_subsingleton,
      (Nat.card_le_card_of_injective (fun _ => ()) fun _ _ _ => Subsingleton.elim _ _).trans (by simp)⟩
  | succ e ih =>
    classical
    obtain ⟨_, hB⟩ := ih; obtain ⟨_, hT⟩ := card_two W
    let A := {P : W.Point // (2 ^ (e + 1) : ℕ) • P = 0}
    let B := {P : W.Point // (2 ^ e : ℕ) • P = 0}
    let T := {P : W.Point // (2 : ℕ) • P = 0}
    let φ : A → B := fun a => ⟨(2 : ℕ) • a.1, by rw [← mul_nsmul', ← pow_succ]; exact a.2⟩
    let s : B → A := fun b => if h : ∃ a : A, φ a = b then h.choose else ⟨0, smul_zero _⟩
    let ψ : A → B × T := fun a => (φ a, ⟨a.1 - (s (φ a)).1, by
      have hex : ∃ a' : A, φ a' = φ a := ⟨a, rfl⟩
      have hs : φ (s (φ a)) = φ a := by dsimp [s]; rw [dif_pos hex]; exact hex.choose_spec
      rw [smul_sub, sub_eq_zero]; exact (congrArg Subtype.val hs).symm⟩)
    have hψ : Function.Injective ψ := fun a₁ a₂ h => by
      have h1 : φ a₁ = φ a₂ := congrArg Prod.fst h
      have h2 : a₁.1 - (s (φ a₁)).1 = a₂.1 - (s (φ a₂)).1 := congrArg (fun p => p.2.1) h
      rw [h1] at h2; exact Subtype.ext (sub_left_inj.mp h2)
    refine ⟨Finite.of_injective ψ hψ, ?_⟩
    calc Nat.card A ≤ Nat.card (B × T) := Nat.card_le_card_of_injective ψ hψ
      _ = Nat.card B * Nat.card T := Nat.card_prod B T
      _ ≤ 2 ^ (2 * e) * 4 := Nat.mul_le_mul hB hT
      _ = 2 ^ (2 * (e + 1)) := by ring

private lemma surj_two [IsAlgClosed Ω] [DecidableEq Ω] (W : Affine Ω) [W.IsElliptic] :
    Function.Surjective (fun P : W.Point => (2 : ℕ) • P) := by
  rintro (_ | ⟨x₀, y₀, h₀⟩)
  · exact ⟨0, smul_zero 2⟩
  · let f : Polynomial Ω := W.Φ 2 - C x₀ * W.ΨSq 2
    have hΦ : (W.Φ 2).natDegree = 4 := by rw [W.natDegree_Φ]; norm_num
    have hlt : (C x₀ * W.ΨSq 2).natDegree < (W.Φ 2).natDegree :=
      (natDegree_C_mul_le _ _).trans_lt (lt_of_le_of_lt (b := 3) ((W.natDegree_ΨSq_le 2).trans (by decide)) (by omega))
    have hnd : f.natDegree = 4 := by rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hΦ]
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root f <| by
      rw [degree_eq_natDegree (fun h0 => by rw [h0, natDegree_zero] at hnd; omega), hnd]; decide
    have hΦx : (W.Φ 2).eval x = x₀ * (W.ΨSq 2).eval x := by
      simp only [f, IsRoot.def, eval_sub, eval_mul, eval_C] at hx; linear_combination hx
    let q : Polynomial Ω := X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
    have hq2 : q.natDegree = 2 := by
      have h1 : (X ^ 2 + C (W.a₁ * x + W.a₃) * X : Polynomial Ω).natDegree = 2 := by
        rw [natDegree_add_eq_left_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt
          (by rw [natDegree_X, natDegree_X_pow]; omega)), natDegree_X_pow]
      rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, h1]; omega), h1]
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q <| by
      rw [degree_eq_natDegree (fun h0 => by rw [h0, natDegree_zero] at hq2; omega), hq2]; decide
    have hEq : W.Equation x y := by
      rw [equation_iff]; simp only [q, IsRoot.def, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hy
      linear_combination hy
    have hns : W.Nonsingular x y := W.equation_iff_nonsingular.mp hEq
    have hpY : W.polynomialY.evalEval x y ≠ 0 := fun h0 => by
      have hΦ0 : (W.Φ 2).eval x = 0 := by rw [hΦx, eval_ΨSq_two W hEq, h0, zero_pow two_ne_zero, mul_zero]
      rw [eval_Φ_two W hEq, h0] at hΦ0
      exact hns.2.elim (· (sq_eq_zero_iff.mp (by linear_combination hΦ0))) (· h0)
    have hy_ne : y ≠ W.negY x y := fun e => hpY <| by rw [evalEval_polynomialY]; rw [negY] at e; linear_combination e
    let P : W.Point := .some x y hns
    have h2P : (2 : ℕ) • P = .some _ _ (nonsingular_add hns hns fun h => hy_ne h.2) := by
      rw [two_nsmul, Point.add_self_of_Y_ne hy_ne]
    have haddX : W.addX x x (W.slope x x y y) = x₀ := by
      have hmul : W.addX x x (W.slope x x y y) * W.polynomialY.evalEval x y ^ 2 = (W.Φ 2).eval x := by
        rw [addX, W.slope_of_Y_ne_eq_evalEval rfl hy_ne, eval_Φ_two W hEq]; field_simp [hpY]; ring
      rw [hΦx, eval_ΨSq_two W hEq] at hmul
      exact mul_right_cancel₀ (pow_ne_zero 2 hpY) hmul
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep (P := (2 : ℕ) • P) (Q := .some x₀ y₀ h₀) (by
        rw [h2P, Point.xRep_some, Point.xRep_some, haddX]) with e | e
    · exact ⟨P, e⟩
    · exact ⟨-P, by dsimp; rw [smul_neg, e, neg_neg]⟩

private lemma surj_pow_two [IsAlgClosed Ω] [DecidableEq Ω] (W : Affine Ω) [W.IsElliptic] (e : ℕ) :
    Function.Surjective (fun P : W.Point => (2 ^ e : ℕ) • P) := by
  induction e with
  | zero => exact fun Q => ⟨Q, one_smul ℕ Q⟩
  | succ e ih => intro Q; obtain ⟨R, rfl⟩ := ih Q; obtain ⟨P, rfl⟩ := surj_two W R
                 exact ⟨P, by dsimp; rw [← mul_nsmul', ← pow_succ]⟩

private lemma cont_orbit (E : Affine ℚ) (Q : E.galoisRepresentation) :
    Continuous (fun σ : Field.absoluteGaloisGroup ℚ => E.galoisRepresentation.ρ σ Q) := by
  classical
  let : DiscreteTopology E.galoisRepresentation := ⟨E.galoisRepresentation.hV3.ext_iff.mpr fun _ => Iff.rfl⟩
  rw [continuous_discrete_rng]; intro R; rw [isOpen_iff_mem_nhds]; intro σ hσ
  cases Q with
  | zero =>
    filter_upwards with τ
    have h0 (g : Field.absoluteGaloisGroup ℚ) : E.galoisRepresentation.ρ g (0 : E.galoisRepresentation) = 0 := map_zero _
    change E.galoisRepresentation.ρ τ (0 : E.galoisRepresentation) ∈ ({R} : Set _)
    rw [h0 τ]; exact h0 σ ▸ hσ
  | some x y h =>
    let F : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ ({x, y} : Set _)
    have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin fun z _ =>
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z).isIntegral
    let σ' : Gal(AlgebraicClosure ℚ/ℚ) := σ
    refine Filter.mem_of_superset (((IntermediateField.fixingSubgroup_isOpen F).leftCoset σ').mem_nhds
      ⟨1, F.fixingSubgroup.one_mem, mul_one σ'⟩) ?_
    rintro τ ⟨g, hg, rfl⟩
    let g' : Field.absoluteGaloisGroup ℚ := g
    have hgx : g x = x := hg ⟨x, IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)⟩
    have hgy : g y = y := hg ⟨y, IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)⟩
    have hs : E.galoisRepresentation.ρ g' (Point.some x y h) = Point.some x y h := by
      change Point.some (g x) (g y) _ = Point.some x y h; congr 1
    change E.galoisRepresentation.ρ (σ * g') (Point.some x y h) ∈ ({R} : Set _)
    rw [map_mul]
    change E.galoisRepresentation.ρ σ (E.galoisRepresentation.ρ g' (Point.some x y h)) ∈ ({R} : Set _)
    rw [hs]; exact hσ

end OMA_Kummer2

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2.H2 := by
  intro E _ e x hx; classical
  let X := E.galoisRepresentation; let K := homogeneousCochains X; let φ := K.toCycles 0 1
  let h₁ := K.homologyIsCokernel 0 1 (by simp); let h₂ := TopModuleCat.isColimitCoker φ
  let iso := IsColimit.coconePointUniqueUpToIso h₁ h₂
  have hπ : CategoryStruct.comp (K.homologyπ 1) iso.hom = TopModuleCat.cokerπ φ :=
    IsColimit.comp_coconePointUniqueUpToIso_hom h₁ h₂ WalkingParallelPair.one
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : cocycles X 1, π X 1 z₀ = x.val := by
    obtain ⟨z₀, hz⟩ := TopModuleCat.cokerπ_surjective φ (iso.hom x.val)
    exact ⟨z₀, (ConcreteCategory.bijective_of_isIso iso.hom).1 <| (ConcreteCategory.congr_hom hπ z₀).trans hz⟩
  have hkill : π X 1 ((2 ^ e : ℕ) • z₀) = 0 := by rw [map_nsmul, hz₀]; exact congrArg Subtype.val hx
  obtain ⟨b, hb⟩ : (2 ^ e : ℕ) • z₀ ∈ φ.hom.range := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change TopModuleCat.cokerπ φ ((2 ^ e : ℕ) • z₀) = 0
    rw [← ConcreteCategory.congr_hom hπ, ConcreteCategory.comp_apply, hkill, map_zero]
  have hb' : φ b = (2 ^ e : ℕ) • z₀ := hb
  have : (E⁄(AlgebraicClosure ℚ)).IsElliptic :=
    ⟨by change IsUnit (E.map _).Δ; rw [WeierstrassCurve.map_Δ]; exact E.isUnit_Δ.map _⟩
  obtain ⟨Q, hQ⟩ := OMA_Kummer2.surj_pow_two (E⁄(AlgebraicClosure ℚ)) e (b.1 1)
  let Q' : X := Q; have hQ' : (2 ^ e : ℕ) • Q' = b.1 1 := hQ
  let bQ : K.X 0 := ⟨⟨fun σ => X.ρ σ Q', OMA_Kummer2.cont_orbit E Q'⟩, fun g => by
    ext σ; change X.ρ g (X.ρ (g⁻¹ * σ) Q') = X.ρ σ Q'
    rw [← show X.ρ (g * (g⁻¹ * σ)) Q' = X.ρ g (X.ρ (g⁻¹ * σ) Q') by rw [map_mul]; rfl, mul_inv_cancel_left]⟩
  have hbQ : (2 ^ e : ℕ) • bQ = b := by
    apply Subtype.ext; ext σ
    have hbσ : X.ρ σ (b.1 (σ⁻¹ * σ)) = b.1 σ := DFunLike.congr_fun (b.2 σ) σ
    rw [inv_mul_cancel] at hbσ; change (2 ^ e : ℕ) • X.ρ σ Q' = b.1 σ; rw [← map_nsmul, hQ', hbσ]
  let z : cocycles X 1 := z₀ - φ bQ
  refine ⟨z, ?_, ?_⟩
  · have hc : π X 1 (φ bQ) = 0 := ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ 0 1) bQ
    rw [map_sub, hz₀, hc, sub_zero]
  · have hz0 : (2 ^ e : ℕ) • z = 0 := by dsimp [z]; rw [smul_sub, ← map_nsmul, hbQ, hb', sub_self]
    have hsub : Set.range ((K.iCycles 1 z).1 1) ⊆ {R : Point (E⁄(AlgebraicClosure ℚ)) | (2 ^ e : ℕ) • R = 0} := by
      rintro _ ⟨σ, rfl⟩
      have h0 : (K.iCycles 1 ((2 ^ e : ℕ) • z)).1 1 σ = 0 := by rw [hz0, map_zero]; rfl
      rw [map_nsmul] at h0; exact h0
    obtain ⟨hfinT, hcardT⟩ := OMA_Kummer2.card_pow_two (E⁄(AlgebraicClosure ℚ)) e
    have hfinS := Set.finite_coe_iff.mp hfinT
    exact ⟨hfinS.subset hsub, (Nat.card_mono hfinS hsub).trans hcardT⟩
