import OMAStatements.S_mo_279144
import Mathlib

open scoped BigOperators TensorProduct
open Polynomial Multiplicative MulOpposite

noncomputable section

private abbrev G := Multiplicative ℤ

private def shift (g : G) : ℝ[X] →+* ℝ[X] :=
  Polynomial.compRingHom (X + C (g.toAdd : ℝ))

private theorem shift_apply (g : G) (p : ℝ[X]) :
    shift g p = p.comp (X + C (g.toAdd : ℝ)) := rfl

private theorem shift_mul (g h : G) (p : ℝ[X]) :
    shift (g * h) p = shift g (shift h p) := by
  have hX : (X + C (h.toAdd : ℝ)).comp (X + C (g.toAdd : ℝ)) =
      (X + C ((g * h).toAdd : ℝ) : ℝ[X]) := by
    rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
      toAdd_mul, Int.cast_add, Polynomial.C_add, add_assoc]
  simp only [shift_apply, Polynomial.comp_assoc, hX]

local instance : MulSemiringAction G ℝ[X] where
  smul g p := shift g p
  one_smul p := by
    change shift (1 : G) p = p
    simp [shift_apply]
  mul_smul := shift_mul
  smul_zero g := map_zero (shift g)
  smul_add g := map_add (shift g)
  smul_one g := map_one (shift g)
  smul_mul g := map_mul (shift g)

private theorem smul_eq_shift (g : G) (p : ℝ[X]) : g • p = shift g p := rfl

local instance : SMulCommClass G ℝ ℝ[X] where
  smul_comm g r p := by
    simp only [smul_eq_shift, Algebra.smul_def, Polynomial.algebraMap_eq, map_mul]
    rw [shift_apply, Polynomial.C_comp]

private abbrev B := SkewMonoidAlgebra ℝ[X] G

private theorem shift_degree (g : G) (p : ℝ[X]) :
    (shift g p).natDegree = p.natDegree := by
  rw [shift_apply, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]

private theorem shift_leading (g : G) (p : ℝ[X]) :
    (shift g p).leadingCoeff = p.leadingCoeff := by
  rw [shift_apply, Polynomial.leadingCoeff_comp]
  · rw [Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
  · rw [Polynomial.natDegree_X_add_C]
    exact Nat.one_ne_zero

/-- At the doubled maximal Laurent exponent only the pair of top terms contributes. -/
private theorem topSquare (f : B) (g : G)
    (h : ∀ j ∈ f.support, j.toAdd ≤ g.toAdd) :
    (f * f).coeff (g * g) = f.coeff g * shift g (f.coeff g) := by
  classical
  rw [SkewMonoidAlgebra.coeff_mul]
  change (∑ a ∈ f.support, ∑ b ∈ f.support,
    if a * b = g * g then f.coeff a * a • f.coeff b else 0) = _
  have onlyTop (a b : G) (ha : a ∈ f.support) (hb : b ∈ f.support)
      (hab : a * b = g * g) : a = g ∧ b = g := by
    have ha' := h a ha
    have hb' := h b hb
    have he := congrArg Multiplicative.toAdd hab
    simp only [toAdd_mul] at he
    exact ⟨Multiplicative.toAdd.injective (by omega),
      Multiplicative.toAdd.injective (by omega)⟩
  by_cases hg : g ∈ f.support
  · rw [Finset.sum_eq_single_of_mem g hg, Finset.sum_eq_single_of_mem g hg]
    · simp [smul_eq_shift]
    · intro b hb hbg
      exact if_neg fun he => hbg (onlyTop g b hg hb he).2
    · intro a ha hag
      exact Finset.sum_eq_zero fun b hb => if_neg fun he => hag (onlyTop a b ha hb he).1
  · have he : f.coeff g = 0 := SkewMonoidAlgebra.notMem_support_iff.mp hg
    rw [he, zero_mul]
    exact Finset.sum_eq_zero fun a ha =>
      Finset.sum_eq_zero fun b hb => if_neg fun hab => hg ((onlyTop a b ha hb hab).1 ▸ ha)

private def skewCoeff (g : G) : B →+ ℝ[X] :=
  { toFun := fun f => f.coeff g
    map_zero' := rfl
    map_add' := fun a b => DFunLike.congr_fun (SkewMonoidAlgebra.coeff_add a b) g }

/-- Translation preserves polynomial leading coefficients, so the leading
coefficient at the highest Laurent exponent of a nonzero sum of squares is positive. -/
private theorem formallyRealB (n : ℕ) (f : Fin n → B)
    (h : (∑ i, f i * f i) = 0) : ∀ i, f i = 0 := by
  classical
  by_contra! hn
  obtain ⟨i, hi⟩ := hn
  let support := Finset.univ.biUnion fun k : Fin n =>
    (f k).support.image (fun j : G => j.toAdd)
  have support_nonempty : support.Nonempty := by
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr
      (fun hh => hi (SkewMonoidAlgebra.support_eq_empty.mp hh))
    exact ⟨j.toAdd, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hj⟩⟩
  let g : G := ofAdd (support.max' support_nonempty)
  have hg : ∀ k : Fin n, ∀ j ∈ (f k).support, j.toAdd ≤ g.toAdd := by
    intro k j hj
    exact Finset.le_max' support _ (Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_univ _, Finset.mem_image_of_mem _ hj⟩)
  have exists_top : ∃ k : Fin n, (f k).coeff g ≠ 0 := by
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (Finset.max'_mem support support_nonempty)
    obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp hk
    have : j = g := Multiplicative.toAdd.injective hje
    exact ⟨k, SkewMonoidAlgebra.mem_support_iff.mp (this ▸ hj)⟩
  let p : Fin n → ℝ[X] := fun k => (f k).coeff g
  have hp : (∑ k, p k * shift g (p k)) = 0 := by
    have hc := congrArg (skewCoeff (g * g)) h
    rw [map_sum, map_zero] at hc
    change (∑ k, (f k * f k).coeff (g * g)) = 0 at hc
    calc
      _ = ∑ k, (f k * f k).coeff (g * g) :=
        Finset.sum_congr rfl fun k _ => (topSquare (f k) g (hg k)).symm
      _ = 0 := hc
  let indices := Finset.univ.filter fun k : Fin n => p k ≠ 0
  let degrees := indices.image fun k => (p k).natDegree
  have hd : degrees.Nonempty := by
    obtain ⟨k, hk⟩ := exists_top
    exact ⟨(p k).natDegree, Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)⟩
  let d := degrees.max' hd
  have dle (k : Fin n) (hk : p k ≠ 0) : (p k).natDegree ≤ d :=
    Finset.le_max' degrees _ (Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))
  have coeff_top (k : Fin n) :
      (p k * shift g (p k)).coeff (d + d) =
        if p k ≠ 0 ∧ (p k).natDegree = d then (p k).leadingCoeff ^ 2 else 0 := by
    by_cases hk : p k = 0
    · simp [hk]
    by_cases he : (p k).natDegree = d
    · have hs : shift g (p k) ≠ 0 := by
        rw [← Polynomial.leadingCoeff_ne_zero, shift_leading]
        exact Polynomial.leadingCoeff_ne_zero.mpr hk
      have hdeg : (p k * shift g (p k)).natDegree = d + d := by
        rw [Polynomial.natDegree_mul hk hs, shift_degree, he]
      calc
        _ = (p k * shift g (p k)).leadingCoeff := by
          rw [← Polynomial.coeff_natDegree, hdeg]
        _ = _ := by simp [Polynomial.leadingCoeff_mul, shift_leading, hk, he, pow_two]
    · rw [if_neg (fun hh => he hh.2)]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hdeg : (p k * shift g (p k)).natDegree ≤
          (p k).natDegree + (p k).natDegree := by
        simpa only [shift_degree] using
          (Polynomial.natDegree_mul_le (p := p k) (q := shift g (p k)))
      have := dle k hk
      omega
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp (Finset.max'_mem degrees hd)
  have hk' := (Finset.mem_filter.mp hk).2
  have hc : (∑ j, (p j * shift g (p j)).coeff (d + d)) = 0 := by
    have he := congrArg (Polynomial.lcoeff ℝ (d + d)) hp
    rw [map_sum, map_zero] at he
    exact he
  have hs : (0 : ℝ) < ∑ j, (p j * shift g (p j)).coeff (d + d) := by
    apply Finset.sum_pos'
    · intro j _
      rw [coeff_top]
      split <;> positivity
    · refine ⟨k, Finset.mem_univ _, ?_⟩
      rw [coeff_top, if_pos ⟨hk', he⟩]
      exact sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hk')
  exact (ne_of_gt hs) hc

private def coordinate : B := SkewMonoidAlgebra.single 1 X

private def translator : B := SkewMonoidAlgebra.single (ofAdd 1) 1

private def translatorInv : B := SkewMonoidAlgebra.single (ofAdd (-1)) 1

private theorem translator_mul_inv : translator * translatorInv = 1 := by
  simp [translator, translatorInv]

private theorem translator_inv_mul : translatorInv * translator = 1 := by
  simp [translator, translatorInv]

private theorem translator_commutator :
    translator * coordinate - coordinate * translator = translator := by
  simp only [translator, coordinate, SkewMonoidAlgebra.single_mul_single,
    mul_one, one_mul, smul_one]
  have hx : (ofAdd (1 : ℤ) : G) • (X : ℝ[X]) = X + 1 := by
    simp [smul_eq_shift, shift_apply, Polynomial.X_comp]
  rw [hx, SkewMonoidAlgebra.single_add]
  abel

private abbrev D := B × Bᵐᵒᵖ

local instance : StarRing D where
  star x := (x.2.unop, op x.1)
  star_involutive := fun ⟨_, _⟩ => rfl
  star_mul := fun ⟨_, _⟩ ⟨_, _⟩ => rfl
  star_add := fun ⟨_, _⟩ ⟨_, _⟩ => rfl

local instance : StarModule ℝ D where
  star_smul r x := by
    rw [star_trivial r]
    rfl

private def diagonal {R : Type*} [AddCommMonoid R] [Module ℝ R] : R →ₗ[ℝ] R × Rᵐᵒᵖ where
  toFun b := (b, op b)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

private theorem diagonal_star (b : B) : star (diagonal b) = diagonal b := rfl

private theorem diagonal_jordan {R : Type*} [Semiring R] [Module ℝ R] (b c : R) :
    diagonal ((1 / 2 : ℝ) • (b * c + c * b)) =
      (1 / 2 : ℝ) • (diagonal b * diagonal c + diagonal c * diagonal b) := by
  apply Prod.ext
  · rfl
  · change op ((1 / 2 : ℝ) • (b * c + c * b)) = op ((1 / 2 : ℝ) • (c * b + b * c))
    rw [add_comm (b * c) (c * b)]

private def flipSign : D := (1, op (-1))

private theorem flipSign_square : flipSign * flipSign = 1 := by
  apply Prod.ext
  · change (1 : B) * 1 = 1
    simp
  · change op ((-1 : B) * -1) = op 1
    exact congrArg op ((neg_mul_neg (1 : B) 1).trans (one_mul 1))

private theorem flipSign_star : star flipSign = -flipSign := by
  apply Prod.ext
  · rfl
  · change op (1 : B) = op (-(-1))
    simp

/-- The commutator times the inverse translator separates the opposite factors. -/
private theorem flipSign_generated :
    (diagonal translator * diagonal coordinate - diagonal coordinate * diagonal translator) *
      diagonal translatorInv = flipSign := by
  apply Prod.ext
  · change (translator * coordinate - coordinate * translator) * translatorInv = 1
    rw [translator_commutator, translator_mul_inv]
  · change op (translatorInv * (coordinate * translator - translator * coordinate)) = op (-1)
    have hcomm : coordinate * translator - translator * coordinate = -translator := calc
      _ = -(translator * coordinate - coordinate * translator) := by abel
      _ = -translator := congrArg Neg.neg translator_commutator
    rw [hcomm]
    exact congrArg op ((mul_neg translatorInv translator).trans
      (congrArg Neg.neg translator_inv_mul))

private theorem diagonal_generates : Algebra.adjoin ℝ (Set.range (diagonal (R := B))) = ⊤ := by
  let S := Algebra.adjoin ℝ (Set.range (diagonal (R := B)))
  have hd (b : B) : diagonal b ∈ S := Algebra.subset_adjoin ⟨b, rfl⟩
  have hk : flipSign ∈ S := by
    rw [← flipSign_generated]
    exact S.mul_mem (S.sub_mem (S.mul_mem (hd _) (hd _)) (S.mul_mem (hd _) (hd _))) (hd _)
  let e : D := (1, op 0)
  have he : e = (1 / 2 : ℝ) • (1 + flipSign) := by
    apply Prod.ext
    · change (1 : B) = (1 / 2 : ℝ) • (1 + 1)
      rw [← two_smul ℝ (1 : B), smul_smul]
      norm_num
    · change op (0 : B) = op ((1 / 2 : ℝ) • (1 + -1))
      simp
  have heS : e ∈ S := by
    rw [he]
    exact S.smul_mem (S.add_mem S.one_mem hk) _
  apply top_unique
  rintro ⟨x, y⟩ _
  have hin : e * diagonal x + (1 - e) * diagonal y.unop ∈ S :=
    S.add_mem (S.mul_mem heS (hd _)) (S.mul_mem (S.sub_mem S.one_mem heS) (hd _))
  have hxy : e * diagonal x + (1 - e) * diagonal y.unop = (x, y) := by
    apply Prod.ext
    · change (1 : B) * x + (1 - 1) * y.unop = x
      simp
    · change op (x * 0 + y.unop * (1 - 0)) = y
      simp
  exact hxy ▸ hin

private abbrev A := ℂ ⊗[ℝ] D

local instance : StarModule ℂ A where
  star_smul c x := by
    induction x using TensorProduct.induction_on with
    | zero =>
      rw [smul_zero]
      have h : star (0 : A) = 0 := star_zero A
      rw [h, smul_zero]
    | tmul z d =>
      simp [TensorProduct.smul_tmul', TensorProduct.star_tmul, smul_eq_mul, star_mul, mul_comm]
    | add x y hx hy =>
      rw [smul_add]
      calc
        _ = star (c • x) + star (c • y) := star_add (c • x : A) (c • y : A)
        _ = star c • (star x + star y) := by rw [hx, hy, smul_add]
        _ = _ := congrArg (star c • ·) (star_add x y).symm

private def embed : D →ₐ[ℝ] A :=
  Algebra.TensorProduct.includeRight

private theorem embed_injective : Function.Injective embed := by
  let retract : A →ₗ[ℝ] D :=
    (TensorProduct.lid ℝ D).toLinearMap.comp (TensorProduct.map Complex.reLm LinearMap.id)
  apply Function.LeftInverse.injective (g := retract)
  intro d
  change retract (1 ⊗ₜ[ℝ] d) = d
  simp [retract, Complex.reLm]

private theorem embed_star (d : D) : star (embed d) = embed (star d) := by
  change star ((1 : ℂ) ⊗ₜ[ℝ] d) = 1 ⊗ₜ[ℝ] star d
  rw [TensorProduct.star_tmul, star_one]

private def J : Submodule ℝ A := (embed.toLinearMap.comp diagonal).range

private theorem J_selfAdjoint : ∀ x ∈ J, star x = x := by
  intro x hx
  change ∃ b : B, embed (diagonal b) = x at hx
  obtain ⟨b, rfl⟩ := hx
  rw [embed_star, diagonal_star]

private theorem J_jordan : ∀ x ∈ J, ∀ y ∈ J, (1 / 2 : ℝ) • (x * y + y * x) ∈ J := by
  intro x hx y hy
  change ∃ b : B, embed (diagonal b) = x at hx
  change ∃ c : B, embed (diagonal c) = y at hy
  obtain ⟨b, rfl⟩ := hx
  obtain ⟨c, rfl⟩ := hy
  refine ⟨(1 / 2 : ℝ) • (b * c + c * b), ?_⟩
  change embed (diagonal ((1 / 2 : ℝ) • (b * c + c * b))) =
    (1 / 2 : ℝ) • (embed (diagonal b) * embed (diagonal c) +
      embed (diagonal c) * embed (diagonal b))
  rw [diagonal_jordan, map_smul, map_add, map_mul, map_mul]

private theorem J_formallyReal (n : ℕ) (x : Fin n → J)
    (h : (∑ i, (x i : A) * (x i : A)) = 0) : ∀ i, (x i : A) = 0 := by
  classical
  have hx (i : Fin n) : ∃ b : B, embed (diagonal b) = (x i : A) := (x i).property
  choose b hb using hx
  simp_rw [← hb, ← map_mul] at h
  rw [← map_sum, ← map_zero embed] at h
  have hr := embed_injective h
  have hz : (∑ i, b i * b i) = 0 := by
    have he := congrArg (LinearMap.fst ℝ B Bᵐᵒᵖ) hr
    rw [map_sum, map_zero] at he
    exact he
  intro i
  rw [← hb i, formallyRealB n b hz i, map_zero, map_zero]

private theorem J_generates : Algebra.adjoin ℂ (J : Set A) = ⊤ := by
  have hJ : (J : Set A) = (fun d : D => (1 : ℂ) ⊗ₜ[ℝ] d) '' Set.range diagonal := by
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨diagonal b, ⟨b, rfl⟩, rfl⟩
    · rintro ⟨d, ⟨b, rfl⟩, rfl⟩
      exact ⟨b, rfl⟩
  rw [hJ]
  exact Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ diagonal_generates

theorem OMA.solution : type_of% @OMA.S_mo_279144.main := by
  let E : OMA.S_mo_279144.Envelope :=
    { A := A
      nontrivial := Function.Injective.nontrivial embed_injective
      ring := inferInstance
      algebra := inferInstance
      starRing := inferInstance
      starModule := inferInstance
      J := J
      one_mem := ⟨1, show embed (diagonal 1) = 1 from map_one embed⟩
      selfAdjoint := J_selfAdjoint
      jordanClosed := J_jordan
      formallyReal := J_formallyReal
      generates := J_generates }
  refine ⟨E, 1, fun _ => embed flipSign, ?_⟩
  change (∑ _ : Fin 1, star (embed flipSign) * embed flipSign) = (-1 : A)
  have hflip : -flipSign * flipSign = -(1 : D) :=
    (neg_mul flipSign flipSign).trans (congrArg Neg.neg flipSign_square)
  rw [Fin.sum_univ_one, embed_star, flipSign_star, ← map_mul, hflip, map_neg, map_one]
