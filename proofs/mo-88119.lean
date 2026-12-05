import OMAStatements.S_mo_88119

namespace OMA.P_mo_88119
open TensorProduct Coalgebra WithConv

abbrev X := Fin 2 × Fin 2
abbrev B := FreeAlgebra ℚ X
abbrev x (i j : Fin 2) : B := FreeAlgebra.ι ℚ (i, j)

noncomputable def Δ₀ : B →ₐ[ℚ] B ⊗[ℚ] B :=
  FreeAlgebra.lift ℚ fun p : X => ∑ m, x p.1 m ⊗ₜ[ℚ] x m p.2

noncomputable def ε₀ : B →ₐ[ℚ] ℚ :=
  FreeAlgebra.lift ℚ fun p : X => if p.1 = p.2 then 1 else 0

noncomputable instance : Bialgebra ℚ B := Bialgebra.ofAlgHom Δ₀ ε₀
  (by
    ext p
    simp [Δ₀, ε₀, Fin.sum_univ_two, tmul_add, add_tmul]
    abel)
  (by
    ext p
    obtain ⟨i, j⟩ := p
    fin_cases i <;> fin_cases j <;> simp [Δ₀, ε₀, Fin.sum_univ_two])
  (by
    ext p
    obtain ⟨i, j⟩ := p
    fin_cases i <;> fin_cases j <;> simp [Δ₀, ε₀, Fin.sum_univ_two])

theorem comul_eq (a : B) : comul (R := ℚ) a = Δ₀ a := rfl
theorem counit_eq (a : B) : counit (R := ℚ) a = ε₀ a := rfl
theorem comul_x (i j : Fin 2) : comul (R := ℚ) (x i j) = ∑ m, x i m ⊗ₜ[ℚ] x m j := by
  simp [comul_eq, Δ₀]
theorem counit_x (i j : Fin 2) : counit (R := ℚ) (x i j) = if i = j then 1 else 0 := by
  simp [counit_eq, ε₀]


/-! ### group-like elements -/

abbrev Wd := MonoidAlgebra ℚ (FreeMonoid (Fin 2))
abbrev s2 : Fin 2 → Fin 2 := Equiv.swap (0 : Fin 2) 1

noncomputable def τ : B →ₐ[ℚ] Wd :=
  FreeAlgebra.lift ℚ fun p : X =>
    if p.1 = p.2 then MonoidAlgebra.single (FreeMonoid.of p.1) (1 : ℚ) else 0
noncomputable def φ0 : B →ₐ[ℚ] ℚ := FreeAlgebra.lift ℚ fun _ : X => 0
noncomputable def φP : B →ₐ[ℚ] ℚ := FreeAlgebra.lift ℚ fun p : X => if p.1 = p.2 then 0 else 1
noncomputable def Lh : B →ₐ[ℚ] B := FreeAlgebra.lift ℚ fun p : X => x (s2 p.1) p.2
noncomputable def Rh : B →ₐ[ℚ] B := FreeAlgebra.lift ℚ fun p : X => x p.1 (s2 p.2)
noncomputable def sw : Wd →ₐ[ℚ] Wd := MonoidAlgebra.mapDomainAlgHom ℚ ℚ (FreeMonoid.map s2)
noncomputable def aug : Wd →ₐ[ℚ] ℚ :=
  MonoidAlgebra.lift ℚ ℚ (FreeMonoid (Fin 2)) (FreeMonoid.lift fun _ => (0 : ℚ))

theorem hL : Lh = (Algebra.TensorProduct.lid ℚ B).toAlgHom.comp
    ((Algebra.TensorProduct.map φP (AlgHom.id ℚ B)).comp Δ₀) := by
  ext p
  obtain ⟨i, j⟩ := p
  fin_cases i <;> fin_cases j <;> simp [Lh, φP, Δ₀, Fin.sum_univ_two, s2]

theorem hR : Rh = (Algebra.TensorProduct.rid ℚ ℚ B).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id ℚ B) φP).comp Δ₀) := by
  ext p
  obtain ⟨i, j⟩ := p
  fin_cases i <;> fin_cases j <;> simp [Rh, φP, Δ₀, Fin.sum_univ_two, s2]

theorem h0 : (Algebra.ofId ℚ B).comp φ0 = (Algebra.TensorProduct.lid ℚ B).toAlgHom.comp
    ((Algebra.TensorProduct.map φ0 (AlgHom.id ℚ B)).comp Δ₀) := by
  ext p
  simp [φ0, Δ₀]

theorem hτ : (Algebra.TensorProduct.map τ τ).comp Δ₀ = (Bialgebra.comulAlgHom ℚ Wd).comp τ := by
  ext p
  obtain ⟨i, j⟩ := p
  fin_cases i <;> fin_cases j <;> simp [τ, Δ₀, Fin.sum_univ_two]

theorem hτε : (Bialgebra.counitAlgHom ℚ Wd).comp τ = ε₀ := by
  ext p
  obtain ⟨i, j⟩ := p
  fin_cases i <;> fin_cases j <;> simp [τ, ε₀]

theorem hsw : sw.comp τ = τ.comp (Lh.comp Rh) := by
  ext p
  obtain ⟨i, j⟩ := p
  fin_cases i <;> fin_cases j <;> simp [τ, sw, Lh, Rh, s2, MonoidAlgebra.mapDomain_single]

theorem haug : aug.comp τ = φ0 := by
  ext p
  obtain ⟨i, j⟩ := p
  fin_cases i <;> fin_cases j <;> simp [τ, aug, φ0]

theorem word_fix (w : FreeMonoid (Fin 2)) (h : FreeMonoid.map s2 w = w) : w = 1 := by
  have h2 : (FreeMonoid.toList w).map s2 = FreeMonoid.toList w := congrArg FreeMonoid.toList h
  apply FreeMonoid.toList.injective
  rw [FreeMonoid.toList_one]
  cases hl : FreeMonoid.toList w with
  | nil => rfl
  | cons a l =>
    rw [hl] at h2
    simp only [List.map_cons, List.cons.injEq] at h2
    exfalso
    have h3 := h2.1
    fin_cases a <;> simp [s2] at h3

theorem glike (g : B) (h0g : g ≠ 0) (hg : comul (R := ℚ) g = g ⊗ₜ[ℚ] g) : g = 1 := by
  have hΔ : Δ₀ g = g ⊗ₜ[ℚ] g := hg
  have hε : ε₀ g = 1 := by
    have h1 := rTensor_counit_comul (R := ℚ) g
    rw [hg] at h1
    have h2 := congrArg (TensorProduct.lid ℚ B) h1
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, one_smul] at h2
    have h3 : (counit (R := ℚ) g - 1) • g = 0 := by rw [sub_smul, h2, one_smul, sub_self]
    rcases smul_eq_zero.1 h3 with h4 | h4
    · exact sub_eq_zero.1 h4
    · exact absurd h4 h0g
  have hL' : Lh g = φP g • g := by rw [hL]; simp [hΔ]
  have hR' : Rh g = φP g • g := by rw [hR]; simp [hΔ]
  have hG : IsGroupLikeElem ℚ (τ g) := by
    refine ⟨?_, ?_⟩
    · have := congr($hτε g)
      simpa [hε] using this
    · have := congr($hτ g)
      simpa [hΔ] using this.symm
  obtain ⟨w, hw⟩ := MonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one.1 hG
  have hw' : MonoidAlgebra.single w (1 : ℚ) = τ g := hw
  have h1 : sw (τ g) = (φP g * φP g) • τ g := by
    have := congr($hsw g)
    simpa [hL', hR', mul_smul] using this
  rw [← hw'] at h1
  have hww : FreeMonoid.map s2 w = w := by
    by_contra hne
    have h2 := congrArg (fun y : Wd => y.coeff (FreeMonoid.map s2 w)) h1
    simp [sw, MonoidAlgebra.mapDomain_single, Finsupp.single_apply, Ne.symm hne] at h2
  have hw1 := word_fix w hww
  have hφ : φ0 g = 1 := by
    have := congr($haug g)
    rw [← this]
    simp [← hw', hw1, aug]
  have h3 := congr($h0 g)
  simp [hΔ, hφ] at h3
  exact h3.symm

theorem no_antipode (S : B →ₗ[ℚ] B)
    (h : LinearMap.mul' ℚ B ∘ₗ S.rTensor B ∘ₗ comul = Algebra.linearMap ℚ B ∘ₗ counit) :
    False := by
  have h1 := congrArg (fun f : B →ₗ[ℚ] B => φ0 (f (x 0 0))) h
  simp [comul_x, counit_x, Fin.sum_univ_two, φ0] at h1


/-! ### the coquasitriangular structure -/

abbrev M2 := Matrix (Fin 2) (Fin 2) ℚ
abbrev K1 := WithConv (B →ₗ[ℚ] ℚ)
abbrev K2 := WithConv (B ⊗[ℚ] B →ₗ[ℚ] ℚ)

noncomputable def π : B →ₐ[ℚ] M2 := FreeAlgebra.lift ℚ fun p : X => Matrix.single p.1 p.2 1
noncomputable def T : B →ₐ[ℚ] M2 := FreeAlgebra.lift ℚ fun p : X => Matrix.single p.2 p.1 1
noncomputable def ent (i j : Fin 2) : M2 →ₗ[ℚ] ℚ := Matrix.entryLinearMap ℚ ℚ i j
noncomputable def trL : M2 →ₗ[ℚ] M2 :=
  (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℚ ℚ).toLinearMap

noncomputable def ρ : B →ₐ[ℚ] K1 :=
  FreeAlgebra.lift ℚ fun p : X => toConv (ent p.2 p.1 ∘ₗ π.toLinearMap)
noncomputable def ρb : B →ₐ[ℚ] K1ᵐᵒᵖ :=
  FreeAlgebra.lift ℚ fun p : X => MulOpposite.op (toConv (ent p.1 p.2 ∘ₗ T.toLinearMap))
noncomputable def ρb' : B →ₗ[ℚ] K1 :=
  (MulOpposite.opLinearEquiv ℚ).symm.toLinearMap ∘ₗ ρb.toLinearMap

theorem ρb'_one : ρb' 1 = 1 := by simp [ρb']
theorem ρb'_mul (u v : B) : ρb' (u * v) = ρb' v * ρb' u := by simp [ρb']

theorem ρ_x (i j : Fin 2) : ρ (x i j) = toConv (ent j i ∘ₗ π.toLinearMap) := by simp [ρ]
theorem ρb'_x (i j : Fin 2) : ρb' (x i j) = toConv (ent i j ∘ₗ T.toLinearMap) := by
  simp [ρb', ρb]

theorem sw1 {A : Type} [Ring A] [Algebra ℚ A] (α β : B →ₗ[ℚ] A)
    (α1 : α 1 = 1) (αm : ∀ u v, α (u * v) = α u * α v)
    (β1 : β 1 = 1) (βm : ∀ u v, β (u * v) = β v * β u)
    (hgen : ∀ p : X, LinearMap.mul' ℚ A (TensorProduct.map α β
      (comul (R := ℚ) (FreeAlgebra.ι ℚ p))) = counit (R := ℚ) (FreeAlgebra.ι ℚ p) • (1 : A))
    (a : B) : LinearMap.mul' ℚ A (TensorProduct.map α β (comul (R := ℚ) a)) =
      counit (R := ℚ) a • (1 : A) := by
  induction a using FreeAlgebra.induction with
  | grade0 c =>
    simp [Algebra.algebraMap_eq_smul_one, α1, β1, Algebra.TensorProduct.one_def]
  | grade1 p => exact hgen p
  | mul a a' ha ha' =>
    have key : ∀ (u v : B) (Y : B ⊗[ℚ] B), LinearMap.mul' ℚ A (TensorProduct.map α β
        ((u ⊗ₜ[ℚ] v) * Y)) = α u * LinearMap.mul' ℚ A (TensorProduct.map α β Y) * β v := by
      intro u v Y
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | tmul u' v' => simp [αm, βm, mul_assoc]
      | add y z hy hz => simp [mul_add, add_mul, hy, hz]
    have key2 : ∀ Z : B ⊗[ℚ] B, LinearMap.mul' ℚ A (TensorProduct.map α β
        (Z * comul (R := ℚ) a')) =
        counit (R := ℚ) a' • LinearMap.mul' ℚ A (TensorProduct.map α β Z) := by
      intro Z
      induction Z using TensorProduct.induction_on with
      | zero => simp
      | tmul u v => rw [key, ha']; simp
      | add y z hy hz => simp [add_mul, hy, hz]
    rw [Bialgebra.comul_mul, key2, ha, Bialgebra.counit_mul, smul_smul, mul_comm]
  | add a a' ha ha' => simp [ha, ha', add_smul]

theorem sw2 {A : Type} [Ring A] [Algebra ℚ A] (α β : B →ₗ[ℚ] A)
    (α1 : α 1 = 1) (αm : ∀ u v, α (u * v) = α u * α v)
    (β1 : β 1 = 1) (βm : ∀ u v, β (u * v) = β v * β u)
    (hgen : ∀ p : X, LinearMap.mul' ℚ A (TensorProduct.map β α
      (comul (R := ℚ) (FreeAlgebra.ι ℚ p))) = counit (R := ℚ) (FreeAlgebra.ι ℚ p) • (1 : A))
    (a : B) : LinearMap.mul' ℚ A (TensorProduct.map β α (comul (R := ℚ) a)) =
      counit (R := ℚ) a • (1 : A) := by
  induction a using FreeAlgebra.induction with
  | grade0 c =>
    simp [Algebra.algebraMap_eq_smul_one, α1, β1, Algebra.TensorProduct.one_def]
  | grade1 p => exact hgen p
  | mul a a' ha ha' =>
    have key : ∀ (u v : B) (Z : B ⊗[ℚ] B), LinearMap.mul' ℚ A (TensorProduct.map β α
        (Z * (u ⊗ₜ[ℚ] v))) = β u * LinearMap.mul' ℚ A (TensorProduct.map β α Z) * α v := by
      intro u v Z
      induction Z using TensorProduct.induction_on with
      | zero => simp
      | tmul u' v' => simp [αm, βm, mul_assoc]
      | add y z hy hz => simp [mul_add, add_mul, hy, hz]
    have key2 : ∀ Y : B ⊗[ℚ] B, LinearMap.mul' ℚ A (TensorProduct.map β α
        (comul (R := ℚ) a * Y)) =
        counit (R := ℚ) a • LinearMap.mul' ℚ A (TensorProduct.map β α Y) := by
      intro Y
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | tmul u v => rw [key, ha]; simp
      | add y z hy hz => simp [mul_add, hy, hz]
    rw [Bialgebra.comul_mul, key2, ha', Bialgebra.counit_mul, smul_smul]
  | add a a' ha ha' => simp [ha, ha', add_smul]

theorem Sb1 (b : B) : LinearMap.mul' ℚ M2 (TensorProduct.map (trL ∘ₗ π.toLinearMap) T.toLinearMap
    (comul (R := ℚ) b)) = counit (R := ℚ) b • (1 : M2) := by
  refine sw2 T.toLinearMap (trL ∘ₗ π.toLinearMap) (by simp) (by simp) (by simp [trL])
    (by simp [trL]) ?_ b
  rintro ⟨i, j⟩
  rw [comul_x, counit_x]
  ext k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [π, T, trL, Fin.sum_univ_two, Matrix.single_apply, Matrix.mul_apply]

theorem Sb2 (b : B) : LinearMap.mul' ℚ M2 (TensorProduct.map T.toLinearMap (trL ∘ₗ π.toLinearMap)
    (comul (R := ℚ) b)) = counit (R := ℚ) b • (1 : M2) := by
  refine sw1 T.toLinearMap (trL ∘ₗ π.toLinearMap) (by simp) (by simp) (by simp [trL])
    (by simp [trL]) ?_ b
  rintro ⟨i, j⟩
  rw [comul_x, counit_x]
  ext k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [π, T, trL, Fin.sum_univ_two, Matrix.single_apply, Matrix.mul_apply]

theorem entlem1 (i j : Fin 2) (Z : B ⊗[ℚ] B) :
    ∑ m, LinearMap.mul' ℚ ℚ (TensorProduct.map (ent m i ∘ₗ π.toLinearMap)
      (ent m j ∘ₗ T.toLinearMap) Z) =
    ent i j (LinearMap.mul' ℚ M2 (TensorProduct.map (trL ∘ₗ π.toLinearMap) T.toLinearMap Z)) := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [ent, trL, Matrix.mul_apply]
  | add y z hy hz => simp [Finset.sum_add_distrib, hy, hz]

theorem entlem2 (i j : Fin 2) (Z : B ⊗[ℚ] B) :
    ∑ m, LinearMap.mul' ℚ ℚ (TensorProduct.map (ent i m ∘ₗ T.toLinearMap)
      (ent j m ∘ₗ π.toLinearMap) Z) =
    ent i j (LinearMap.mul' ℚ M2 (TensorProduct.map T.toLinearMap (trL ∘ₗ π.toLinearMap) Z)) := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [ent, trL, Matrix.mul_apply]
  | add y z hy hz => simp [Finset.sum_add_distrib, hy, hz]

theorem S1 (a : B) : LinearMap.mul' ℚ K1 (TensorProduct.map ρ.toLinearMap ρb'
    (comul (R := ℚ) a)) = counit (R := ℚ) a • (1 : K1) := by
  refine sw1 ρ.toLinearMap ρb' (by simp) (by simp) ρb'_one ρb'_mul ?_ a
  rintro ⟨i, j⟩
  rw [comul_x, counit_x]
  ext b
  have h := entlem1 i j (comul (R := ℚ) b)
  rw [Sb1] at h
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
    ρ_x, ρb'_x]
  by_cases hij : i = j <;> simpa [ent, Matrix.one_apply, hij, eq_comm] using h

theorem S2 (a : B) : LinearMap.mul' ℚ K1 (TensorProduct.map ρb' ρ.toLinearMap
    (comul (R := ℚ) a)) = counit (R := ℚ) a • (1 : K1) := by
  refine sw2 ρ.toLinearMap ρb' (by simp) (by simp) ρb'_one ρb'_mul ?_ a
  rintro ⟨i, j⟩
  rw [comul_x, counit_x]
  ext b
  have h := entlem2 i j (comul (R := ℚ) b)
  rw [Sb2] at h
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
    ρ_x, ρb'_x]
  by_cases hij : i = j <;> simpa [ent, Matrix.one_apply, hij, eq_comm] using h

theorem pullμ (g h : K1) : (toConv ((g * h).ofConv ∘ₗ LinearMap.mul' ℚ B) : K2) =
    toConv (g.ofConv ∘ₗ LinearMap.mul' ℚ B) * toConv (h.ofConv ∘ₗ LinearMap.mul' ℚ B) := by
  refine WithConv.ext (TensorProduct.ext' fun a b => ?_)
  show LinearMap.mul' ℚ ℚ (TensorProduct.map g.ofConv h.ofConv (comul (R := ℚ) (a * b))) =
    LinearMap.mul' ℚ ℚ (TensorProduct.map (g.ofConv ∘ₗ LinearMap.mul' ℚ B)
      (h.ofConv ∘ₗ LinearMap.mul' ℚ B) (comul (R := ℚ) (a ⊗ₜ[ℚ] b)))
  rw [Bialgebra.comul_mul, TensorProduct.comul_tmul]
  generalize comul (R := ℚ) a = Z
  generalize comul (R := ℚ) b = Y
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul u' v' => simp
    | add y z hy hz => simp only [mul_add, tmul_add, map_add, hy, hz]
  | add y z hy hz => simp only [add_mul, add_tmul, map_add, hy, hz]

noncomputable def W2 : K1 ⊗[ℚ] K1 →ₗ[ℚ] K2 :=
  TensorProduct.lift (LinearMap.mk₂ ℚ
    (fun g h : K1 => (toConv (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map g.ofConv h.ofConv) : K2))
    (by intros; refine WithConv.ext (TensorProduct.ext' fun a b => ?_); simp [add_mul])
    (by intros; refine WithConv.ext (TensorProduct.ext' fun a b => ?_); simp [mul_assoc])
    (by intros; refine WithConv.ext (TensorProduct.ext' fun a b => ?_); simp [mul_add])
    (by intros; refine WithConv.ext (TensorProduct.ext' fun a b => ?_); simp [mul_left_comm]))

theorem W2_tmul (g h : K1) : W2 (g ⊗ₜ[ℚ] h) =
    toConv (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map g.ofConv h.ofConv) := rfl

theorem W2_tmul_mul (g h g' h' : K1) :
    W2 ((g * g') ⊗ₜ[ℚ] (h * h')) = W2 (g ⊗ₜ[ℚ] h) * W2 (g' ⊗ₜ[ℚ] h') := by
  simp only [W2_tmul]
  have h1 := TensorProduct.map_convMul_map (R := ℚ) (f := g) (h := g') (g := h) (k := h')
  have h2 := LinearMap.algHom_comp_convMul_distrib (R := ℚ)
    (Algebra.TensorProduct.lmul' ℚ (S := ℚ))
    (toConv (TensorProduct.map g.ofConv h.ofConv))
    (toConv (TensorProduct.map g'.ofConv h'.ofConv))
  rw [h1, Algebra.TensorProduct.lmul'_toLinearMap] at h2
  exact WithConv.ext h2

noncomputable def G2 : B ⊗[ℚ] B →ₗ[ℚ] K2 :=
  W2 ∘ₗ TensorProduct.map ρ.toLinearMap ρ.toLinearMap ∘ₗ (TensorProduct.comm ℚ B B).toLinearMap

theorem G2_tmul (u v : B) : G2 (u ⊗ₜ[ℚ] v) = W2 (ρ v ⊗ₜ[ℚ] ρ u) := rfl

theorem G2_mul (Y1 Y2 : B ⊗[ℚ] B) : G2 (Y1 * Y2) = G2 Y1 * G2 Y2 := by
  induction Y1 using TensorProduct.induction_on with
  | zero => simp
  | tmul g h =>
    induction Y2 using TensorProduct.induction_on with
    | zero => simp
    | tmul g' h' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, G2_tmul, map_mul, map_mul, W2_tmul_mul]
      rfl
    | add y z hy hz => simp only [mul_add, map_add, hy, hz]
  | add y z hy hz => simp only [add_mul, map_add, hy, hz]

theorem G2_one : G2 1 = 1 := by
  rw [Algebra.TensorProduct.one_def, G2_tmul, map_one, W2_tmul]
  refine WithConv.ext (TensorProduct.ext' fun a b => ?_)
  simp [mul_comm]

theorem H2c (a : B) : (toConv ((ρ a).ofConv ∘ₗ LinearMap.mul' ℚ B) : K2) = G2 (Δ₀ a) := by
  induction a using FreeAlgebra.induction with
  | grade0 c =>
    have e : Δ₀ (algebraMap ℚ B c) = c • 1 := by
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    rw [e, map_smul, G2_one, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    refine WithConv.ext (TensorProduct.ext' fun a b => ?_)
    simp [mul_comm]
  | grade1 p =>
    obtain ⟨i, j⟩ := p
    simp only [Δ₀, FreeAlgebra.lift_ι_apply, map_sum, G2_tmul, W2_tmul, ρ_x]
    refine WithConv.ext (TensorProduct.ext' fun b c => ?_)
    simp [ent, Matrix.mul_apply]
  | mul a a' ha ha' => rw [map_mul, pullμ, ha, ha', map_mul, G2_mul]
  | add a a' ha ha' =>
    rw [map_add, map_add, map_add, ← ha, ← ha']
    rfl

abbrev Cv := WithConv (B →ₗ[ℚ] B)

noncomputable def J1 : B ⊗[ℚ] B →ₗ[ℚ] Cv :=
  TensorProduct.lift (LinearMap.mk₂ ℚ
    (fun u v : B => (toConv (LinearMap.smulRight (ρ v).ofConv u) : Cv))
    (by intros; refine WithConv.ext (LinearMap.ext fun b => ?_); simp [smul_add])
    (by intros; refine WithConv.ext (LinearMap.ext fun b => ?_); exact smul_comm _ _ _)
    (by intros; refine WithConv.ext (LinearMap.ext fun b => ?_); simp [add_smul])
    (by intros; refine WithConv.ext (LinearMap.ext fun b => ?_); simp [mul_smul]))

noncomputable def J2 : B ⊗[ℚ] B →ₗ[ℚ] Cv :=
  TensorProduct.lift (LinearMap.mk₂ ℚ
    (fun u v : B => (toConv (LinearMap.smulRight (ρ u).ofConv v) : Cv))
    (by intros; refine WithConv.ext (LinearMap.ext fun b => ?_); simp [add_smul])
    (by intros; refine WithConv.ext (LinearMap.ext fun b => ?_); simp [mul_smul])
    (by intros; refine WithConv.ext (LinearMap.ext fun b => ?_); simp [smul_add])
    (by intros; refine WithConv.ext (LinearMap.ext fun b => ?_); exact smul_comm _ _ _))

theorem J1_tmul (u v : B) : J1 (u ⊗ₜ[ℚ] v) = toConv (LinearMap.smulRight (ρ v).ofConv u) := rfl
theorem J2_tmul (u v : B) : J2 (u ⊗ₜ[ℚ] v) = toConv (LinearMap.smulRight (ρ u).ofConv v) := rfl

theorem smul_conv (g h : K1) (u u' : B) :
    (toConv (LinearMap.smulRight (g * h).ofConv (u * u')) : Cv) =
      toConv (LinearMap.smulRight g.ofConv u) * toConv (LinearMap.smulRight h.ofConv u') := by
  refine WithConv.ext (LinearMap.ext fun b => ?_)
  show (LinearMap.mul' ℚ ℚ (TensorProduct.map g.ofConv h.ofConv (comul (R := ℚ) b))) • (u * u') =
    LinearMap.mul' ℚ B (TensorProduct.map (LinearMap.smulRight g.ofConv u)
      (LinearMap.smulRight h.ofConv u') (comul (R := ℚ) b))
  generalize comul (R := ℚ) b = Z
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul v v' => simp [mul_comm (g.ofConv v), mul_smul]
  | add y z hy hz => simp only [map_add, add_smul, hy, hz]

theorem J1_mul (Y1 Y2 : B ⊗[ℚ] B) : J1 (Y1 * Y2) = J1 Y1 * J1 Y2 := by
  induction Y1 using TensorProduct.induction_on with
  | zero => simp
  | tmul g h =>
    induction Y2 using TensorProduct.induction_on with
    | zero => simp
    | tmul g' h' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, J1_tmul, map_mul, smul_conv]
      rfl
    | add y z hy hz => simp only [mul_add, map_add, hy, hz]
  | add y z hy hz => simp only [add_mul, map_add, hy, hz]

theorem J2_mul (Y1 Y2 : B ⊗[ℚ] B) : J2 (Y1 * Y2) = J2 Y1 * J2 Y2 := by
  induction Y1 using TensorProduct.induction_on with
  | zero => simp
  | tmul g h =>
    induction Y2 using TensorProduct.induction_on with
    | zero => simp
    | tmul g' h' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, J2_tmul, map_mul, smul_conv]
      rfl
    | add y z hy hz => simp only [mul_add, map_add, hy, hz]
  | add y z hy hz => simp only [add_mul, map_add, hy, hz]

theorem J1_one : J1 1 = 1 := by
  rw [Algebra.TensorProduct.one_def, J1_tmul]
  refine WithConv.ext (LinearMap.ext fun b => ?_)
  simp [Algebra.algebraMap_eq_smul_one]

theorem J2_one : J2 1 = 1 := by
  rw [Algebra.TensorProduct.one_def, J2_tmul]
  refine WithConv.ext (LinearMap.ext fun b => ?_)
  simp [Algebra.algebraMap_eq_smul_one]

abbrev MB := Matrix (Fin 2) (Fin 2) B

noncomputable def Pi1 : B →ₐ[ℚ] MB :=
  (matrixEquivTensor (Fin 2) ℚ B).symm.toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id ℚ B) π).comp Δ₀)
noncomputable def Pi2 : B →ₐ[ℚ] MB :=
  (matrixEquivTensor (Fin 2) ℚ B).symm.toAlgHom.comp
    ((Algebra.TensorProduct.comm ℚ M2 B).toAlgHom.comp
      ((Algebra.TensorProduct.map π (AlgHom.id ℚ B)).comp Δ₀))
noncomputable def Ym : MB := Matrix.of fun m i => x i m

theorem QM (b : B) : Pi1 b * Ym = Ym * Pi2 b := by
  induction b using FreeAlgebra.induction with
  | grade0 c => simp only [AlgHom.commutes, Algebra.commutes]
  | grade1 p =>
    obtain ⟨k, l⟩ := p
    ext j i
    fin_cases k <;> fin_cases l <;> fin_cases j <;> fin_cases i <;>
      simp [Pi1, Pi2, Δ₀, π, Ym, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply,
        matrixEquivTensor_apply_symm]
  | mul b b' hb hb' =>
    rw [map_mul, map_mul, Matrix.mul_assoc, hb', ← Matrix.mul_assoc, hb, Matrix.mul_assoc]
  | add b b' hb hb' => rw [map_add, map_add, add_mul, mul_add, hb, hb']

theorem link1 (i j : Fin 2) (Z : B ⊗[ℚ] B) :
    LinearMap.mul' ℚ B (TensorProduct.map LinearMap.id
      (∑ m, LinearMap.smulRight (ent j m ∘ₗ π.toLinearMap) (x i m)) Z) =
    ((matrixEquivTensor (Fin 2) ℚ B).symm
      (Algebra.TensorProduct.map (AlgHom.id ℚ B) π Z) * Ym) j i := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Ym, ent, matrixEquivTensor_apply_symm,
      ← Algebra.commutes, ← Algebra.smul_def, mul_add]
  | add y z hy hz => simp only [map_add, Matrix.add_mul, Matrix.add_apply, hy, hz]

theorem link2 (i j : Fin 2) (Z : B ⊗[ℚ] B) :
    LinearMap.mul' ℚ B (TensorProduct.map
      (∑ m, LinearMap.smulRight (ent m i ∘ₗ π.toLinearMap) (x m j)) LinearMap.id Z) =
    (Ym * (matrixEquivTensor (Fin 2) ℚ B).symm (Algebra.TensorProduct.comm ℚ M2 B
      (Algebra.TensorProduct.map π (AlgHom.id ℚ B) Z))) j i := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Ym, ent, matrixEquivTensor_apply_symm,
      ← Algebra.commutes, ← Algebra.smul_def, add_mul]
  | add y z hy hz => simp only [map_add, Matrix.mul_add, Matrix.add_apply, hy, hz]

theorem Qc (a : B) :
    (toConv LinearMap.id : Cv) * J1 (Δ₀ a) = J2 (Δ₀ a) * toConv LinearMap.id := by
  induction a using FreeAlgebra.induction with
  | grade0 c =>
    have e : Δ₀ (algebraMap ℚ B c) = c • 1 := by
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    rw [e, map_smul, map_smul, J1_one, J2_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  | grade1 p =>
    obtain ⟨i, j⟩ := p
    simp only [Δ₀, FreeAlgebra.lift_ι_apply, map_sum, J1_tmul, J2_tmul, ρ_x]
    refine WithConv.ext (LinearMap.ext fun b => ?_)
    have h1 := link1 i j (Δ₀ b)
    have h2 := link2 i j (Δ₀ b)
    have h3 : (Pi1 b * Ym) j i = (Ym * Pi2 b) j i := by rw [QM]
    show LinearMap.mul' ℚ B (TensorProduct.map LinearMap.id
        (∑ m, (toConv (LinearMap.smulRight (toConv (ent j m ∘ₗ π.toLinearMap) : K1).ofConv
          (x i m)) : Cv)).ofConv (Δ₀ b)) =
      LinearMap.mul' ℚ B (TensorProduct.map
        (∑ m, (toConv (LinearMap.smulRight (toConv (ent m i ∘ₗ π.toLinearMap) : K1).ofConv
          (x m j)) : Cv)).ofConv LinearMap.id (Δ₀ b))
    simp only [ofConv_sum, ofConv_toConv]
    exact h1.trans (h3.trans h2.symm)
  | mul a a' ha ha' =>
    rw [map_mul, J1_mul, J2_mul, ← mul_assoc, ha, mul_assoc, ha', mul_assoc]
  | add a a' ha ha' => rw [map_add, map_add, map_add, mul_add, add_mul, ha, ha']

/-! ### assembling the statement's five equations -/

noncomputable def unc (f : B →ₗ[ℚ] K1) : B ⊗[ℚ] B →ₗ[ℚ] ℚ :=
  TensorProduct.lift ((WithConv.linearEquiv ℚ (B →ₗ[ℚ] ℚ)).toLinearMap ∘ₗ f)

theorem unc_tmul (f : B →ₗ[ℚ] K1) (a b : B) : unc f (a ⊗ₜ[ℚ] b) = (f a).ofConv b := rfl

noncomputable def r0 : B ⊗[ℚ] B →ₗ[ℚ] ℚ := unc ρ.toLinearMap
noncomputable def rb0 : B ⊗[ℚ] B →ₗ[ℚ] ℚ := unc ρb'

theorem r0_tmul (a b : B) : r0 (a ⊗ₜ[ℚ] b) = (ρ a).ofConv b := rfl

theorem convlem (f g : B →ₗ[ℚ] K1) (Z : B ⊗[ℚ] B) : ∀ b : B,
    (LinearMap.mul' ℚ K1 (TensorProduct.map f g Z)).ofConv b =
    LinearMap.mul' ℚ ℚ (TensorProduct.map (unc f) (unc g)
      (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm ℚ ℚ ℚ ℚ B B B B
        (Z ⊗ₜ[ℚ] comul (R := ℚ) b))) := by
  induction Z using TensorProduct.induction_on with
  | zero => intro b; simp
  | tmul u v =>
    intro b
    show LinearMap.mul' ℚ ℚ (TensorProduct.map (f u).ofConv (g v).ofConv (comul (R := ℚ) b)) = _
    generalize comul (R := ℚ) b = Y
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul u' v' => simp [unc_tmul]
    | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
  | add y z hy hz =>
    intro b
    simp only [add_tmul, map_add, ofConv_add, LinearMap.add_apply, hy b, hz b]

theorem I1 : (toConv r0 * toConv rb0 : K2) = 1 := by
  refine WithConv.ext (TensorProduct.ext' fun a b => ?_)
  show LinearMap.mul' ℚ ℚ (TensorProduct.map r0 rb0 (comul (R := ℚ) (a ⊗ₜ[ℚ] b))) =
    (1 : K2).ofConv (a ⊗ₜ[ℚ] b)
  rw [TensorProduct.comul_tmul]
  have h := convlem ρ.toLinearMap ρb' (comul (R := ℚ) a) b
  rw [S1 a] at h
  rw [r0, rb0, ← h]
  simp [mul_comm]

theorem I2 : (toConv rb0 * toConv r0 : K2) = 1 := by
  refine WithConv.ext (TensorProduct.ext' fun a b => ?_)
  show LinearMap.mul' ℚ ℚ (TensorProduct.map rb0 r0 (comul (R := ℚ) (a ⊗ₜ[ℚ] b))) =
    (1 : K2).ofConv (a ⊗ₜ[ℚ] b)
  rw [TensorProduct.comul_tmul]
  have h := convlem ρb' ρ.toLinearMap (comul (R := ℚ) a) b
  rw [S2 a] at h
  rw [r0, rb0, ← h]
  simp [mul_comm]

abbrev C2 := WithConv (B ⊗[ℚ] B →ₗ[ℚ] B)

theorem QL (Z : B ⊗[ℚ] B) : ∀ Y : B ⊗[ℚ] B,
    LinearMap.mul' ℚ B (TensorProduct.map
      (LinearMap.mul' ℚ B ∘ₗ (TensorProduct.comm ℚ B B).toLinearMap)
      (Algebra.linearMap ℚ B ∘ₗ r0)
      (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm ℚ ℚ ℚ ℚ B B B B (Z ⊗ₜ[ℚ] Y))) =
    LinearMap.mul' ℚ B (TensorProduct.map LinearMap.id (J1 Z).ofConv Y) := by
  induction Z using TensorProduct.induction_on with
  | zero => intro Y; simp
  | tmul u v =>
    intro Y
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul u' v' =>
      simp [J1_tmul, r0_tmul, ← Algebra.commutes, ← Algebra.smul_def]
    | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
  | add y z hy hz =>
    intro Y
    simp only [add_tmul, map_add, ofConv_add, TensorProduct.map_add_right, LinearMap.add_apply,
      hy Y, hz Y]

theorem QR (Z : B ⊗[ℚ] B) : ∀ Y : B ⊗[ℚ] B,
    LinearMap.mul' ℚ B (TensorProduct.map
      (Algebra.linearMap ℚ B ∘ₗ r0) (LinearMap.mul' ℚ B)
      (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm ℚ ℚ ℚ ℚ B B B B (Z ⊗ₜ[ℚ] Y))) =
    LinearMap.mul' ℚ B (TensorProduct.map (J2 Z).ofConv LinearMap.id Y) := by
  induction Z using TensorProduct.induction_on with
  | zero => intro Y; simp
  | tmul u v =>
    intro Y
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul u' v' =>
      simp [J2_tmul, r0_tmul, ← Algebra.commutes, ← Algebra.smul_def]
    | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
  | add y z hy hz =>
    intro Y
    simp only [add_tmul, map_add, ofConv_add, TensorProduct.map_add_left, LinearMap.add_apply,
      hy Y, hz Y]

theorem Q' : (toConv (LinearMap.mul' ℚ B ∘ₗ (TensorProduct.comm ℚ B B).toLinearMap) : C2) *
      toConv (Algebra.linearMap ℚ B ∘ₗ r0) =
    toConv (Algebra.linearMap ℚ B ∘ₗ r0) * toConv (LinearMap.mul' ℚ B) := by
  refine WithConv.ext (TensorProduct.ext' fun a b => ?_)
  show LinearMap.mul' ℚ B (TensorProduct.map
      (LinearMap.mul' ℚ B ∘ₗ (TensorProduct.comm ℚ B B).toLinearMap)
      (Algebra.linearMap ℚ B ∘ₗ r0) (comul (R := ℚ) (a ⊗ₜ[ℚ] b))) =
    LinearMap.mul' ℚ B (TensorProduct.map
      (Algebra.linearMap ℚ B ∘ₗ r0) (LinearMap.mul' ℚ B) (comul (R := ℚ) (a ⊗ₜ[ℚ] b)))
  rw [TensorProduct.comul_tmul, QL, QR]
  exact congrArg (fun f : Cv => f.ofConv b) (Qc a)

theorem hinv : (toConv (Algebra.linearMap ℚ B ∘ₗ r0) : C2) *
    toConv (Algebra.linearMap ℚ B ∘ₗ rb0) = 1 := by
  have h := LinearMap.algHom_comp_convMul_distrib (R := ℚ) (C := B ⊗[ℚ] B) (Algebra.ofId ℚ B)
    (toConv r0) (toConv rb0)
  rw [I1] at h
  refine WithConv.ext ?_
  refine Eq.trans h.symm ?_
  refine TensorProduct.ext' fun a b => ?_
  simp

theorem Q : (toConv (LinearMap.mul' ℚ B ∘ₗ (TensorProduct.comm ℚ B B).toLinearMap) : C2) =
    toConv (Algebra.linearMap ℚ B ∘ₗ r0) * toConv (LinearMap.mul' ℚ B) *
      toConv (Algebra.linearMap ℚ B ∘ₗ rb0) := by
  rw [← Q', mul_assoc, hinv, mul_one]

theorem H1aux (Z : B ⊗[ℚ] B) : ∀ Z' Y : B ⊗[ℚ] B,
    LinearMap.mul' ℚ ℚ (TensorProduct.map (S_mo_88119.r13 r0) (S_mo_88119.r23 r0)
      (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm ℚ ℚ ℚ ℚ (B ⊗[ℚ] B) (B ⊗[ℚ] B) B B
        (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm ℚ ℚ ℚ ℚ B B B B (Z ⊗ₜ[ℚ] Z')
          ⊗ₜ[ℚ] Y))) =
    LinearMap.mul' ℚ ℚ (TensorProduct.map
      (ρ (TensorProduct.rid ℚ B (LinearMap.lTensor B (counit (R := ℚ)) Z))).ofConv
      (ρ (TensorProduct.lid ℚ B (LinearMap.rTensor B (counit (R := ℚ)) Z'))).ofConv Y) := by
  induction Z using TensorProduct.induction_on with
  | zero => intro Z' Y; simp
  | tmul a1 a2 =>
    intro Z'
    induction Z' using TensorProduct.induction_on with
    | zero => intro Y; simp
    | tmul a1' a2' =>
      intro Y
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | tmul c1 c2 =>
        simp [S_mo_88119.r13, S_mo_88119.r23, r0_tmul]
        ring
      | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
    | add y z hy hz =>
      intro Y
      simp only [tmul_add, add_tmul, map_add, ofConv_add, TensorProduct.map_add_right,
        LinearMap.add_apply, hy Y, hz Y]
  | add y z hy hz =>
    intro Z' Y
    simp only [add_tmul, map_add, ofConv_add, TensorProduct.map_add_left,
      LinearMap.add_apply, hy Z' Y, hz Z' Y]

theorem H1 : (toConv (r0 ∘ₗ TensorProduct.map (LinearMap.mul' ℚ B) LinearMap.id) :
      WithConv ((B ⊗[ℚ] B) ⊗[ℚ] B →ₗ[ℚ] ℚ)) =
    toConv (S_mo_88119.r13 r0) * toConv (S_mo_88119.r23 r0) := by
  refine WithConv.ext (TensorProduct.ext_threefold fun a a' c => ?_)
  show (ρ (a * a')).ofConv c = LinearMap.mul' ℚ ℚ (TensorProduct.map (S_mo_88119.r13 r0)
    (S_mo_88119.r23 r0) (comul (R := ℚ) ((a ⊗ₜ[ℚ] a') ⊗ₜ[ℚ] c)))
  rw [TensorProduct.comul_tmul, TensorProduct.comul_tmul, H1aux, lTensor_counit_comul,
    rTensor_counit_comul, map_mul]
  simp

theorem H2aux (Z : B ⊗[ℚ] B) : ∀ Yb Yc : B ⊗[ℚ] B,
    LinearMap.mul' ℚ ℚ (TensorProduct.map (S_mo_88119.r13 r0) (S_mo_88119.r12 r0)
      (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm ℚ ℚ ℚ ℚ (B ⊗[ℚ] B) (B ⊗[ℚ] B) B B
        (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm ℚ ℚ ℚ ℚ B B B B (Z ⊗ₜ[ℚ] Yb)
          ⊗ₜ[ℚ] Yc))) =
    (G2 Z).ofConv
      (TensorProduct.lid ℚ B (LinearMap.rTensor B (counit (R := ℚ)) Yb) ⊗ₜ[ℚ]
        TensorProduct.rid ℚ B (LinearMap.lTensor B (counit (R := ℚ)) Yc)) := by
  induction Z using TensorProduct.induction_on with
  | zero => intro Yb Yc; simp
  | tmul a1 a2 =>
    intro Yb
    induction Yb using TensorProduct.induction_on with
    | zero => intro Yc; simp
    | tmul b1 b2 =>
      intro Yc
      induction Yc using TensorProduct.induction_on with
      | zero => simp
      | tmul c1 c2 =>
        simp [S_mo_88119.r13, S_mo_88119.r23, S_mo_88119.r12, r0_tmul, G2_tmul, W2_tmul]
        ring
      | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
    | add y z hy hz =>
      intro Yc
      simp only [tmul_add, add_tmul, map_add, hy Yc, hz Yc]
  | add y z hy hz =>
    intro Yb Yc
    simp only [add_tmul, map_add, ofConv_add, LinearMap.add_apply, hy Yb Yc, hz Yb Yc]

theorem H2 : (toConv (r0 ∘ₗ TensorProduct.map LinearMap.id (LinearMap.mul' ℚ B) ∘ₗ
        (TensorProduct.assoc ℚ B B B).toLinearMap) :
      WithConv ((B ⊗[ℚ] B) ⊗[ℚ] B →ₗ[ℚ] ℚ)) =
    toConv (S_mo_88119.r13 r0) * toConv (S_mo_88119.r12 r0) := by
  refine WithConv.ext (TensorProduct.ext_threefold fun a b c => ?_)
  show (ρ a).ofConv (b * c) = LinearMap.mul' ℚ ℚ (TensorProduct.map (S_mo_88119.r13 r0)
    (S_mo_88119.r12 r0) (comul (R := ℚ) ((a ⊗ₜ[ℚ] b) ⊗ₜ[ℚ] c)))
  rw [TensorProduct.comul_tmul, TensorProduct.comul_tmul, H2aux, lTensor_counit_comul,
    rTensor_counit_comul]
  have h := congrArg (fun f : K2 => f.ofConv (b ⊗ₜ[ℚ] c)) (H2c a)
  simp only [TensorProduct.lid_tmul, TensorProduct.rid_tmul, one_smul]
  exact h

end OMA.P_mo_88119

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_88119.main) := by
  intro h
  obtain ⟨S, hS, -⟩ := h ℚ OMA.P_mo_88119.B OMA.P_mo_88119.r0
    ⟨OMA.P_mo_88119.rb0, OMA.P_mo_88119.I1, OMA.P_mo_88119.I2, OMA.P_mo_88119.Q,
      OMA.P_mo_88119.H1, OMA.P_mo_88119.H2⟩
    (fun g h0 hg => by rw [OMA.P_mo_88119.glike g h0 hg]; exact isUnit_one)
  exact OMA.P_mo_88119.no_antipode S hS
