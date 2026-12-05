import OMAStatements.S_mo_55007
import Mathlib

namespace OMA.P_mo_55007

open OMA.S_mo_55007

lemma ha_w4_sortedExp_eq (M k : ℕ) (S : Finset ℕ) (hS : S.card = k) (i : Fin k) :
    sortedExp M k S i = (((S.sort (· ≤ ·))[(i : ℕ)]'(by rw [Finset.length_sort, hS]; exact i.2) : ℕ) : ZMod M) := by
  unfold sortedExp
  rw [List.getD_eq_getElem]

lemma ha_w4_sortedExp_mem (M k : ℕ) (S : Finset ℕ) (hS : S.card = k) (i : Fin k) :
    ∃ n ∈ S, sortedExp M k S i = (n : ZMod M) := by
  refine ⟨_, ?_, ha_w4_sortedExp_eq M k S hS i⟩
  rw [← Finset.mem_sort (· ≤ ·)]
  exact List.getElem_mem _

lemma ha_w4_sortedExp_inj (M k : ℕ) (S : Finset ℕ) (hSM : S ⊆ Finset.range M) (hS : S.card = k) :
    Function.Injective (sortedExp M k S) := by
  intro i j hij
  rw [ha_w4_sortedExp_eq M k S hS, ha_w4_sortedExp_eq M k S hS] at hij
  have hlt : ∀ (m : ℕ) (hm : m < (S.sort (· ≤ ·)).length), (S.sort (· ≤ ·))[m] < M := by
    intro m hm
    have := hSM ((Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem hm))
    simpa using this
  have h2 := congrArg ZMod.val hij
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt _ _), Nat.mod_eq_of_lt (hlt _ _)] at h2
  have := (Finset.sort_nodup S (· ≤ ·)).getElem_inj_iff.1 h2
  exact Fin.ext this

def ha_w4_SignInv (M k : ℕ) (χ : Equiv.Perm (Fin k) → ℂ) (f : R M k) : Prop :=
  ∀ (σ : Equiv.Perm (Fin k)) (a : Fin k → ZMod M), f.coeff (a ∘ σ) = χ σ * f.coeff a

def ha_w4_permAE (M k : ℕ) (σ : Equiv.Perm (Fin k)) : (Fin k → ZMod M) ≃+ (Fin k → ZMod M) where
  toFun a := a ∘ σ.symm
  invFun a := a ∘ σ
  left_inv a := by ext i; simp
  right_inv a := by ext i; simp
  map_add' a b := rfl

lemma ha_w4_domCongr (M k : ℕ) (χ : Equiv.Perm (Fin k) → ℂ) (f : R M k) (hf : ha_w4_SignInv M k χ f)
    (σ : Equiv.Perm (Fin k)) :
    AddMonoidAlgebra.domCongr ℂ ℂ (ha_w4_permAE M k σ) f = χ σ • f := by
  ext a
  rw [AddMonoidAlgebra.coeff_domCongr]
  simp only [AddMonoidAlgebra.coeff_smul]
  exact hf σ a

lemma ha_w4_SignInv_mul (M k : ℕ) (χ₁ χ₂ : Equiv.Perm (Fin k) → ℂ) (f g : R M k)
    (hf : ha_w4_SignInv M k χ₁ f) (hg : ha_w4_SignInv M k χ₂ g) :
    ha_w4_SignInv M k (χ₁ * χ₂) (f * g) := by
  intro σ a
  have h := map_mul (AddMonoidAlgebra.domCongr ℂ ℂ (ha_w4_permAE M k σ)) f g
  rw [ha_w4_domCongr M k χ₁ f hf, ha_w4_domCongr M k χ₂ g hg, smul_mul_smul_comm] at h
  have h2 := congrArg (fun F : R M k => F.coeff a) h
  simp only [AddMonoidAlgebra.coeff_domCongr, AddMonoidAlgebra.coeff_smul] at h2
  exact h2


/-- The character a ↦ ψ(∑ a_i y_i) as a monoid hom on Multiplicative. -/
noncomputable def ha_chi (M k : ℕ) [NeZero M] (y : Fin k → ZMod M) :
    Multiplicative (Fin k → ZMod M) →* ℂ where
  toFun a := ZMod.stdAddChar (∑ i, (Multiplicative.toAdd a) i * y i)
  map_one' := by simp
  map_mul' := by
    intro a b
    simp [add_mul, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

/-- Evaluation at the point (ζ^(y_1), ..., ζ^(y_k)). -/
noncomputable def ha_ev (M k : ℕ) [NeZero M] (y : Fin k → ZMod M) : R M k →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (Fin k → ZMod M) (ha_chi M k y)

lemma ha_ev_single (M k : ℕ) [NeZero M] (y : Fin k → ZMod M) (a : Fin k → ZMod M) (c : ℂ) :
    ha_ev M k y (AddMonoidAlgebra.single a c) = c * ZMod.stdAddChar (∑ i, a i * y i) := by
  rw [ha_ev, AddMonoidAlgebra.lift_single, smul_eq_mul]
  rfl

lemma ha_w1_map_sum {ι : Type*} (M : ℕ) [NeZero M] (s : Finset ι) (f : ι → ZMod M) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, AddChar.map_add_eq_mul, ih]

lemma ha_w1_charsum1 (M : ℕ) [NeZero M] (d : ZMod M) :
    ∑ x : ZMod M, ZMod.stdAddChar (d * x) = if d = 0 then (M : ℂ) else 0 := by
  simp_rw [mul_comm d]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar M), ZMod.card, Nat.cast_ite, Nat.cast_zero]

lemma ha_w1_charsum (M k : ℕ) [NeZero M] (d : Fin k → ZMod M) :
    ∑ y : Fin k → ZMod M, ZMod.stdAddChar (∑ i, d i * y i) =
      if d = 0 then (M : ℂ) ^ k else 0 := by
  simp_rw [ha_w1_map_sum]
  rw [← Fintype.prod_sum (f := fun i x => ZMod.stdAddChar (d i * x))]
  simp_rw [ha_w1_charsum1]
  split_ifs with hd
  · simp [hd]
  · obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := Function.ne_iff.mp hd
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma ha_w1_ev_apply (M k : ℕ) [NeZero M] (y : Fin k → ZMod M) (H : R M k) :
    ha_ev M k y H = ∑ a, H.coeff a * ZMod.stdAddChar (∑ i, a i * y i) := by
  rw [ha_ev, AddMonoidAlgebra.lift_apply, Finsupp.sum_fintype]
  · rfl
  · intro i
    simp

lemma ha_w1_inversion (M k : ℕ) [NeZero M] (H : R M k) (b : Fin k → ZMod M) :
    ∑ y, ha_ev M k y H * ZMod.stdAddChar (-(∑ i, b i * y i)) = (M : ℂ) ^ k * H.coeff b := by
  simp_rw [ha_w1_ev_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have key : ∀ a : Fin k → ZMod M, ∑ y : Fin k → ZMod M,
      H.coeff a * ZMod.stdAddChar (∑ i, a i * y i) * ZMod.stdAddChar (-(∑ i, b i * y i)) =
      H.coeff a * (if a - b = 0 then (M : ℂ) ^ k else 0) := by
    intro a
    rw [← ha_w1_charsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_assoc, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    simp_rw [Pi.sub_apply, sub_mul]
  simp_rw [key, sub_eq_zero, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp [mul_comm]

lemma ha_ev_inj (M k : ℕ) [NeZero M] (F G : R M k) (h : ∀ y, ha_ev M k y F = ha_ev M k y G) :
    F = G := by
  rw [← sub_eq_zero]
  ext b
  have h1 := ha_w1_inversion M k (F - G) b
  simp_rw [map_sub, h, sub_self, zero_mul, Finset.sum_const_zero] at h1
  have hM : (M : ℂ) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne M))
  have := (mul_eq_zero.mp h1.symm).resolve_left hM
  simpa using this

lemma ha_ev_detPoly (M k : ℕ) [NeZero M] (y : Fin k → ZMod M) (E : Finset ℕ) :
    ha_ev M k y (detPoly M k E) =
      (Matrix.of fun r i : Fin k => ZMod.stdAddChar (sortedExp M k E r * y i)).det := by
  rw [detPoly, map_sum, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, ha_ev_single, one_mul, ha_w1_map_sum, Units.smul_def, zsmul_eq_mul,
    smul_eq_mul]
  simp only [Function.comp, Matrix.of_apply]


lemma ha_w2_val (M N : ℕ) (E : Finset ℕ) (hE : E ∈ (Finset.range M).powersetCard N)
    (i : Fin N) :
    (sortedExp M N E i).val = E.orderEmbOfFin (Finset.mem_powersetCard.1 hE).2 i := by
  have hc := (Finset.mem_powersetCard.1 hE).2
  have hlt : E.orderEmbOfFin hc i < M :=
    Finset.mem_range.1 ((Finset.mem_powersetCard.1 hE).1 (Finset.orderEmbOfFin_mem E hc i))
  have hl : (i : ℕ) < (E.sort (· ≤ ·)).length := by rw [Finset.length_sort, hc]; exact i.2
  unfold sortedExp
  rw [List.getD_eq_getElem _ _ hl, ZMod.val_natCast, Finset.orderEmbOfFin_apply]
  exact Nat.mod_eq_of_lt hlt

lemma ha_w2_inj (M N : ℕ) (E : Finset ℕ) (hE : E ∈ (Finset.range M).powersetCard N) :
    Function.Injective (sortedExp M N E) := by
  intro i j h
  have := congrArg ZMod.val h
  rw [ha_w2_val M N E hE, ha_w2_val M N E hE] at this
  exact (E.orderEmbOfFin _).injective this

lemma ha_w2_image (M N : ℕ) (E : Finset ℕ) (hE : E ∈ (Finset.range M).powersetCard N) :
    Finset.image (fun i => (sortedExp M N E i).val) Finset.univ = E := by
  simp only [ha_w2_val M N E hE]
  exact Finset.image_orderEmbOfFin_univ E _

lemma ha_w2_image_perm (M N : ℕ) (g : Fin N → ZMod M) (σ : Equiv.Perm (Fin N)) :
    Finset.image (fun i => ((g ∘ σ) i).val) Finset.univ =
      Finset.image (fun i => (g i).val) Finset.univ := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
  exact ⟨fun ⟨i, h⟩ => ⟨σ i, h⟩, fun ⟨i, h⟩ => ⟨σ.symm i, by simpa using h⟩⟩

lemma ha_w2_exists (M N : ℕ) [NeZero M] (a : Fin N → ZMod M) (ha : Function.Injective a) :
    ∃ E ∈ (Finset.range M).powersetCard N, ∃ σ : Equiv.Perm (Fin N), sortedExp M N E ∘ σ = a := by
  set E0 := Finset.image (fun i => (a i).val) Finset.univ with hE0def
  have hinj : Function.Injective (fun i => (a i).val) := fun i j h => ha (ZMod.val_injective M h)
  have hc : E0.card = N := by
    rw [hE0def, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hE0 : E0 ∈ (Finset.range M).powersetCard N := by
    refine Finset.mem_powersetCard.2 ⟨?_, hc⟩
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_range.2 (ZMod.val_lt (a i))
  have hmem : ∀ i, (a i).val ∈ E0 := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  let τ : Fin N → Fin N := fun i => (E0.orderIsoOfFin hc).symm ⟨(a i).val, hmem i⟩
  have hτ : ∀ i, E0.orderEmbOfFin hc (τ i) = (a i).val := by
    intro i
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  have hτi : Function.Injective τ := by
    intro i j h
    have := congrArg (E0.orderEmbOfFin hc) h
    rw [hτ, hτ] at this
    exact hinj this
  refine ⟨E0, hE0, Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτi), ?_⟩
  funext i
  apply ZMod.val_injective M
  simp only [Function.comp, Equiv.ofBijective_apply]
  rw [ha_w2_val M N E0 hE0]
  exact hτ i

lemma ha_w2_zero (M N : ℕ) (f : R M N) (hf : Antisym M N f) (a : Fin N → ZMod M)
    (ha : ¬ Function.Injective a) : f.coeff a = 0 := by
  simp only [Function.Injective, not_forall] at ha
  obtain ⟨i, j, hij, hne⟩ := ha
  have hsw : a ∘ Equiv.swap i j = a := by
    funext k
    simp only [Function.comp, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, hij]
    · rw [h2, hij]
    · rfl
  have := hf (Equiv.swap i j) a
  rw [hsw, Equiv.Perm.sign_swap hne] at this
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at this
  linear_combination this / 2

lemma ha_w2_coeff_det (M N : ℕ) (E : Finset ℕ) (a : Fin N → ZMod M) :
    (detPoly M N E).coeff a =
      ∑ σ : Equiv.Perm (Fin N), if sortedExp M N E ∘ σ = a then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 0 := by
  simp [detPoly, AddMonoidAlgebra.coeff_sum, Finsupp.single_apply]

lemma ha_expand (M N : ℕ) [NeZero M] (f : R M N) (hf : Antisym M N f) :
    f = ∑ E ∈ (Finset.range M).powersetCard N, f.coeff (sortedExp M N E) • detPoly M N E := by
  apply AddMonoidAlgebra.coeff_injective
  ext a
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, ha_w2_coeff_det, smul_eq_mul]
  by_cases ha : Function.Injective a
  · obtain ⟨E0, hE0, σ0, hσ0⟩ := ha_w2_exists M N a ha
    rw [Finset.sum_eq_single E0]
    · rw [Finset.sum_eq_single σ0, if_pos hσ0, ← hσ0, hf, mul_comm]
      · intro σ _ hσ
        rw [if_neg]
        intro h
        apply hσ
        rw [← hσ0] at h
        exact Equiv.ext fun i => ha_w2_inj M N E0 hE0 (congrFun h i)
      · intro h
        exact absurd (Finset.mem_univ σ0) h
    · intro E hE hne
      rw [Finset.sum_eq_zero, mul_zero]
      intro σ _
      rw [if_neg]
      intro h
      apply hne
      rw [← ha_w2_image M N E hE, ← ha_w2_image M N E0 hE0,
        ← ha_w2_image_perm M N (sortedExp M N E) σ, ← ha_w2_image_perm M N (sortedExp M N E0) σ0,
        h, hσ0]
    · intro h
      exact absurd hE0 h
  · rw [ha_w2_zero M N f hf a ha]
    symm
    apply Finset.sum_eq_zero
    intro E hE
    rw [Finset.sum_eq_zero, mul_zero]
    intro σ _
    rw [if_neg]
    intro h
    apply ha
    rw [← h]
    exact (ha_w2_inj M N E hE).comp σ.injective

lemma ha_antisym_mul3 (M N : ℕ) (f g h : R M N) (hf : Antisym M N f) (hg : Antisym M N g)
    (hh : Antisym M N h) : Antisym M N (f * g * h) := by
  set χ : Equiv.Perm (Fin N) → ℂ := fun σ => ((Equiv.Perm.sign σ : ℤ) : ℂ) with hχ
  have H := ha_w4_SignInv_mul M N _ _ _ _ (ha_w4_SignInv_mul M N χ χ f g hf hg) hh
  intro σ a
  rw [H σ a]
  congr 1
  simp only [Pi.mul_apply, hχ]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> rw [h1] <;> norm_num


lemma ha_w3_sum (M : ℕ) [NeZero M] (a : ZMod M) :
    ∑ g : ZMod M, ZMod.stdAddChar (a * g) = if a = 0 then (M : ℂ) else 0 := by
  simp_rw [mul_comm a]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar M)]
  simp [ZMod.card]

lemma ha_w3_sum2 (M : ℕ) [NeZero M] {ι : Type*} [Fintype ι] (e : ι ≃ ZMod M) (a b : ZMod M) :
    ∑ c : ι, ZMod.stdAddChar (a * e c) * ZMod.stdAddChar (-(b * e c)) =
      if a = b then (M : ℂ) else 0 := by
  have h : ∀ g : ZMod M, ZMod.stdAddChar (a * g) * ZMod.stdAddChar (-(b * g)) =
      ZMod.stdAddChar ((a - b) * g) := by
    intro g
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  rw [Equiv.sum_comp e (fun g => ZMod.stdAddChar (a * g) * ZMod.stdAddChar (-(b * g)))]
  simp_rw [h]
  rw [ha_w3_sum]
  simp [sub_eq_zero]

lemma ha_jacobi (M K N : ℕ) [NeZero M] (y : Fin K → ZMod M) (t : Fin N → ZMod M)
    (ρ e : Fin K ⊕ Fin N ≃ ZMod M) (hρ : ∀ r, ρ r = Sum.elim y t r) :
    (Matrix.of fun i j : Fin K => ZMod.stdAddChar (y i * e (Sum.inl j))).det *
      (Matrix.of fun r c : Fin K ⊕ Fin N => ZMod.stdAddChar (-(ρ r * e c))).det =
    (M : ℂ) ^ K * (Matrix.of fun i j : Fin N => ZMod.stdAddChar (-(t i * e (Sum.inr j)))).det := by
  set A := Matrix.of fun i j : Fin K => ZMod.stdAddChar (y i * e (Sum.inl j)) with hA
  set Q := Matrix.of fun r c : Fin K ⊕ Fin N => ZMod.stdAddChar (-(ρ r * e c)) with hQ
  set C := Matrix.of fun i j : Fin N => ZMod.stdAddChar (-(t i * e (Sum.inr j))) with hC
  let B : Matrix (Fin K) (Fin N) ℂ := Matrix.of fun i j => ZMod.stdAddChar (y i * e (Sum.inr j))
  let U : Matrix (Fin K ⊕ Fin N) (Fin K ⊕ Fin N) ℂ := Matrix.fromBlocks A B 0 1
  have hU : U.det = A.det := by
    simp [U]
  have hUrow : ∀ i c, U (Sum.inl i) c = ZMod.stdAddChar (y i * e c) := by
    intro i c; cases c <;> rfl
  have hprod : U * Q.transpose = Matrix.fromBlocks ((M : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)) 0
      (Matrix.of fun j i => Q (Sum.inl i) (Sum.inr j)) C.transpose := by
    ext r s
    rcases r with i | j
    · rw [Matrix.mul_apply]
      simp_rw [hUrow, Matrix.transpose_apply, hQ, Matrix.of_apply]
      rw [ha_w3_sum2 M e]
      rcases s with i' | j'
      · simp only [hρ, Sum.elim_inl, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        by_cases hii : i = i'
        · subst hii; simp
        · have : y i ≠ y i' := by
            intro hy
            have := ρ.injective (a₁ := Sum.inl i) (a₂ := Sum.inl i') (by simp [hρ, hy])
            exact hii (Sum.inl_injective this)
          simp [this, hii]
      · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        have : y i ≠ ρ (Sum.inr j') := by
          intro hy
          have := ρ.injective (a₁ := Sum.inl i) (a₂ := Sum.inr j') (by simp [hρ] at hy ⊢; exact hy)
          exact Sum.inl_ne_inr this
        simp [this]
    · rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [U, Matrix.one_apply, hQ, hC]
      rcases s with i' | j' <;> simp [hρ]
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_transpose, hU, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul,
    Matrix.det_one, Matrix.det_transpose, Fintype.card_fin, mul_one] at hdet
  exact hdet

lemma ha_detW_ne (M : ℕ) [NeZero M] :
    (Matrix.of fun u g : ZMod M => ZMod.stdAddChar (-(u * g))).det ≠ 0 := by
  set W := Matrix.of fun u g : ZMod M => ZMod.stdAddChar (-(u * g))
  set W' := Matrix.of fun u g : ZMod M => ZMod.stdAddChar (u * g)
  have h : W' * W = (M : ℂ) • (1 : Matrix (ZMod M) (ZMod M) ℂ) := by
    ext u v
    rw [Matrix.mul_apply]
    simp only [W, W', Matrix.of_apply]
    have hs := ha_w3_sum2 M (Equiv.refl (ZMod M)) u v
    simp only [Equiv.refl_apply] at hs
    simp_rw [mul_comm _ v]
    rw [hs, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hd
  intro h0
  rw [h0, mul_zero] at hd
  have : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  exact pow_ne_zero _ this hd.symm

lemma ha_compl_bij (M N : ℕ) [NeZero M] (hNM : N ≤ M) (E : Finset ℕ)
    (hE : E ∈ (Finset.range M).powersetCard N) :
    Function.Bijective (Sum.elim (sortedExp M (M - N) (Finset.range M \ E)) (sortedExp M N E)) := by
  rw [Finset.mem_powersetCard] at hE
  obtain ⟨hsub, hcard⟩ := hE
  have hc2 : (Finset.range M \ E).card = M - N := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, hcard]
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · refine Function.Injective.sumElim (ha_w4_sortedExp_inj M _ _ Finset.sdiff_subset hc2)
      (ha_w4_sortedExp_inj M _ _ hsub hcard) ?_
    intro a b hab
    obtain ⟨n, hn, hna⟩ := ha_w4_sortedExp_mem M _ _ hc2 a
    obtain ⟨m, hm, hmb⟩ := ha_w4_sortedExp_mem M _ _ hcard b
    rw [hna, hmb] at hab
    have hn' := Finset.mem_sdiff.1 hn
    have hnM : n < M := Finset.mem_range.1 hn'.1
    have hmM : m < M := Finset.mem_range.1 (hsub hm)
    have h2 := congrArg ZMod.val hab
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hnM, Nat.mod_eq_of_lt hmM] at h2
    subst h2
    exact hn'.2 hm
  · simp [ZMod.card]; omega

lemma ha_extend_bij (M K N : ℕ) [NeZero M] (hKN : K + N = M) (y : Fin K → ZMod M) (hy : Function.Injective y) :
    ∃ t : Fin N → ZMod M, Function.Bijective (Sum.elim y t) := by
  classical
  set S : Finset (ZMod M) := Finset.univ \ Finset.univ.image y with hSdef
  have hS : S.card = N := by
    rw [hSdef, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
      Finset.card_image_of_injective _ hy, Finset.card_univ, Fintype.card_fin]
    omega
  refine ⟨fun i => (S.equivFin.symm (Fin.cast hS.symm i)).1, ?_⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · refine Function.Injective.sumElim hy ?_ ?_
    · intro i j hij
      have := Subtype.ext hij
      simpa using this
    · intro a b hab
      have hm := (S.equivFin.symm (Fin.cast hS.symm b)).2
      rw [← hab, hSdef] at hm
      simp at hm
  · simp [ZMod.card]; omega


lemma ha_w5_sign_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Equiv.Perm ι) :
    (((Equiv.Perm.sign p : ℤ) : ℂ)) ^ 2 = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h]

lemma ha_w5_ev_phi (M N : ℕ) [NeZero M] (s : Finset ℕ → ℂ) (y : Fin (M - N) → ZMod M)
    (F : R M N) :
    ha_ev M (M - N) y (phi M N s F) = ∑ E ∈ (Finset.range M).powersetCard N,
      s E * F.coeff (sortedExp M N E) *
        (Matrix.of fun r i : Fin (M - N) =>
          ZMod.stdAddChar (sortedExp M (M - N) (Finset.range M \ E) r * y i)).det := by
  unfold phi
  rw [map_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [map_smul, ha_ev_detPoly, smul_eq_mul]

lemma ha_w5_ev_F (M N : ℕ) [NeZero M] (x : Fin N → ZMod M) (F : R M N) (hF : Antisym M N F) :
    ha_ev M N x F = ∑ E ∈ (Finset.range M).powersetCard N,
      F.coeff (sortedExp M N E) *
        (Matrix.of fun r i : Fin N => ZMod.stdAddChar (sortedExp M N E r * x i)).det := by
  conv_lhs => rw [ha_expand M N F hF]
  rw [map_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [map_smul, ha_ev_detPoly, smul_eq_mul]

lemma ha_w5_term (M N : ℕ) [NeZero M] (y : Fin (M - N) → ZMod M) (t : Fin N → ZMod M)
    (ρ e0 eE : Fin (M - N) ⊕ Fin N ≃ ZMod M) (hρ : ∀ r, ρ r = Sum.elim y t r) (E : Finset ℕ)
    (h1 : ∀ j, eE (Sum.inl j) = sortedExp M (M - N) (Finset.range M \ E) j)
    (h2 : ∀ j, eE (Sum.inr j) = sortedExp M N E j) :
    ((Equiv.Perm.sign (e0.trans eE.symm) : ℤ) : ℂ) *
        (Matrix.of fun u g : ZMod M => ZMod.stdAddChar (-(u * g))).det / (M : ℂ) ^ (M - N) *
        (Matrix.of fun r i : Fin (M - N) =>
          ZMod.stdAddChar (sortedExp M (M - N) (Finset.range M \ E) r * y i)).det =
      ((Equiv.Perm.sign (ρ.trans e0.symm) : ℤ) : ℂ) *
        (Matrix.of fun r i : Fin N => ZMod.stdAddChar (sortedExp M N E r * (-(t i)))).det := by
  have hA : (Matrix.of fun r i : Fin (M - N) =>
      ZMod.stdAddChar (sortedExp M (M - N) (Finset.range M \ E) r * y i)).det =
      (Matrix.of fun i j : Fin (M - N) => ZMod.stdAddChar (y i * eE (Sum.inl j))).det := by
    rw [← Matrix.det_transpose]
    congr 1
    ext i j
    simp [h1, mul_comm]
  have hC : (Matrix.of fun r i : Fin N => ZMod.stdAddChar (sortedExp M N E r * (-(t i)))).det =
      (Matrix.of fun i j : Fin N => ZMod.stdAddChar (-(t i * eE (Sum.inr j)))).det := by
    rw [← Matrix.det_transpose]
    congr 1
    ext i j
    simp [h2, mul_comm]
  have hJ := ha_jacobi M (M - N) N y t ρ eE hρ
  have hQ : (Matrix.of fun r c : Fin (M - N) ⊕ Fin N => ZMod.stdAddChar (-(ρ r * eE c))).det =
      ((Equiv.Perm.sign (ρ.trans e0.symm) : ℤ) : ℂ) *
        ((Equiv.Perm.sign (e0.trans eE.symm) : ℤ) : ℂ) *
        (Matrix.of fun u g : ZMod M => ZMod.stdAddChar (-(u * g))).det := by
    have hsub : (Matrix.of fun r c : Fin (M - N) ⊕ Fin N => ZMod.stdAddChar (-(ρ r * eE c))) =
        ((Matrix.of fun u g : ZMod M => ZMod.stdAddChar (-(u * g))).submatrix eE eE).submatrix
          ((ρ.trans e0.symm).trans (e0.trans eE.symm)) id := by
      ext r c
      simp
    rw [hsub, Matrix.det_permute, Matrix.det_submatrix_equiv_self, Equiv.Perm.sign_trans]
    push_cast
    ring
  rw [hQ] at hJ
  rw [hA, hC]
  have hMk : (M : ℂ) ^ (M - N) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne M))
  have hκ := ha_w5_sign_sq (ρ.trans e0.symm)
  rw [div_mul_eq_mul_div, div_eq_iff hMk]
  linear_combination ((Equiv.Perm.sign (ρ.trans e0.symm) : ℤ) : ℂ) * hJ -
    ((Equiv.Perm.sign (e0.trans eE.symm) : ℤ) : ℂ) *
      (Matrix.of fun u g : ZMod M => ZMod.stdAddChar (-(u * g))).det *
      (Matrix.of fun i j : Fin (M - N) => ZMod.stdAddChar (y i * eE (Sum.inl j))).det * hκ


/-- The scaling factors s_E. -/
noncomputable def ha_w5_s (M N : ℕ) [NeZero M] (hNM : N ≤ M)
    (e0 : Fin (M - N) ⊕ Fin N ≃ ZMod M) (E : Finset ℕ) : ℂ :=
  if hE : E ∈ (Finset.range M).powersetCard N then
    ((Equiv.Perm.sign (e0.trans (Equiv.ofBijective _ (ha_compl_bij M N hNM E hE)).symm) : ℤ) : ℂ) *
      (Matrix.of fun u g : ZMod M => ZMod.stdAddChar (-(u * g))).det / (M : ℂ) ^ (M - N)
  else 1

lemma ha_w5_s_ne (M N : ℕ) [NeZero M] (hNM : N ≤ M)
    (e0 : Fin (M - N) ⊕ Fin N ≃ ZMod M) (E : Finset ℕ) : ha_w5_s M N hNM e0 E ≠ 0 := by
  unfold ha_w5_s
  split_ifs with hE
  · have hMk : (M : ℂ) ^ (M - N) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne M))
    refine div_ne_zero (mul_ne_zero ?_ (ha_detW_ne M)) hMk
    intro h
    have := ha_w5_sign_sq
      (e0.trans (Equiv.ofBijective _ (ha_compl_bij M N hNM E hE)).symm)
    rw [h] at this
    norm_num at this
  · exact one_ne_zero

lemma ha_w5_core (M N : ℕ) [NeZero M] (hNM : N < M)
    (e0 : Fin (M - N) ⊕ Fin N ≃ ZMod M) (y : Fin (M - N) → ZMod M) :
    ∃ κ : ℂ, ∃ x : Fin N → ZMod M, κ ^ 3 = κ ∧ ∀ F : R M N, Antisym M N F →
      ha_ev M (M - N) y (phi M N (ha_w5_s M N hNM.le e0) F) = κ * ha_ev M N x F := by
  by_cases hy : Function.Injective y
  · obtain ⟨t, ht⟩ := ha_extend_bij M (M - N) N (by omega) y hy
    let ρ := Equiv.ofBijective _ ht
    have hκ := ha_w5_sign_sq (ρ.trans e0.symm)
    refine ⟨((Equiv.Perm.sign (ρ.trans e0.symm) : ℤ) : ℂ), fun i => -(t i), ?_, ?_⟩
    · linear_combination ((Equiv.Perm.sign (ρ.trans e0.symm) : ℤ) : ℂ) * hκ
    intro F hF
    rw [ha_w5_ev_phi, ha_w5_ev_F M N _ F hF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun E hE => ?_
    have hT := ha_w5_term M N y t ρ e0 (Equiv.ofBijective _ (ha_compl_bij M N hNM.le E hE))
      (fun r => rfl) E (fun j => rfl) (fun j => rfl)
    unfold ha_w5_s
    rw [dif_pos hE]
    linear_combination F.coeff (sortedExp M N E) * hT
  · unfold Function.Injective at hy
    push Not at hy
    obtain ⟨i, i', hii, hne⟩ := hy
    refine ⟨0, 0, by ring, fun F _ => ?_⟩
    rw [ha_w5_ev_phi, zero_mul]
    refine Finset.sum_eq_zero fun E _ => ?_
    rw [Matrix.det_zero_of_column_eq hne (fun r => by simp [hii]), mul_zero]

lemma key : type_of% @OMA.S_mo_55007.main := by
  intro M N h1 h2
  have : NeZero M := ⟨by omega⟩
  let e0 : Fin (M - N) ⊕ Fin N ≃ ZMod M :=
    Fintype.equivOfCardEq (by simp [ZMod.card]; omega)
  refine ⟨ha_w5_s M N h2.le e0, ha_w5_s_ne M N h2.le e0, ?_⟩
  intro f g h hf hg hh
  apply ha_ev_inj
  intro y
  obtain ⟨κ, x, hκ, hx⟩ := ha_w5_core M N h2 e0 y
  rw [hx _ (ha_antisym_mul3 M N f g h hf hg hh), map_mul, map_mul, map_mul, map_mul,
    hx f hf, hx g hg, hx h hh]
  linear_combination (-(ha_ev M N x f * ha_ev M N x g * ha_ev M N x h)) * hκ

end OMA.P_mo_55007

theorem OMA.solution : type_of% @OMA.S_mo_55007.main := OMA.P_mo_55007.key
