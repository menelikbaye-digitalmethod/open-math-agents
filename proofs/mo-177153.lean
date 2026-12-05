import OMAStatements.S_mo_177153

open scoped Polynomial
open MvPolynomial

namespace SmoothUnionOfLines

noncomputable def ray {ι : Type*} (v : ι → ℂ) : MvPolynomial ι ℂ →ₐ[ℂ] ℂ[X] :=
  aeval (fun i ↦ Polynomial.C (v i) * Polynomial.X)

lemma ray_eval {ι : Type*} (v : ι → ℂ) (p : MvPolynomial ι ℂ) (t : ℂ) :
    (ray v p).eval t = aeval (t • v) p := by
  change Polynomial.aeval t (aeval _ p) = _
  rw [MvPolynomial.comp_aeval_apply]
  have hpoint : (fun i ↦ Polynomial.aeval t (Polynomial.C (v i) * Polynomial.X)) = t • v := by
    funext i
    simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  rw [hpoint]

lemma homogeneous_eval_mul {ι A : Type*} [CommRing A] [Algebra ℂ A]
    (x : ι → A) (t : A) {p : MvPolynomial ι ℂ} {d : ℕ} (hp : p.IsHomogeneous d) :
    aeval (fun i ↦ x i * t) p = aeval x p * t ^ d := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro m hm
  have hdeg : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.mp hm)
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hdeg, mul_assoc]

lemma ray_homogeneous {ι : Type*} (v : ι → ℂ) {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) :
    ray v p = Polynomial.C (aeval v p) * Polynomial.X ^ d := by
  unfold ray
  rw [homogeneous_eval_mul _ _ hp]
  congr 1
  change aeval (fun i ↦ Polynomial.C (v i)) p =
    (IsScalarTower.toAlgHom ℂ ℂ ℂ[X]) (aeval v p)
  rw [MvPolynomial.comp_aeval_apply]
  rfl

lemma ray_coeff {ι : Type*} (v : ι → ℂ) (p : MvPolynomial ι ℂ) (d : ℕ) :
    (ray v p).coeff d = aeval v (homogeneousComponent d p) := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent p]
  rw [map_sum, Polynomial.finsetSum_coeff]
  simp_rw [ray_homogeneous v (homogeneousComponent_isHomogeneous _ _),
    Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hd
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using hd), map_zero]

lemma ray_coeff_one_add {ι : Type*} (v w : ι → ℂ) (p : MvPolynomial ι ℂ) :
    (ray (v + w) p).coeff 1 = (ray v p).coeff 1 + (ray w p).coeff 1 := by
  have hmul (x : ι → ℂ) (q : MvPolynomial ι ℂ) (i : ι) :
      (ray x (q * X i)).coeff 1 = aeval (0 : ι → ℂ) q * x i := by
    rw [map_mul, show ray x (X i) = Polynomial.C (x i) * Polynomial.X from aeval_X _ _,
      ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
      Polynomial.coeff_zero_eq_eval_zero, ray_eval, zero_smul]
  induction p using MvPolynomial.induction_on with
  | C r => simp [ray]
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]; abel
  | mul_X p i _ => simp only [hmul, Pi.add_apply, mul_add]

noncomputable def vertexIdeal : Ideal ℂ[X] := Ideal.span {Polynomial.X}

abbrev Truncated (k : ℕ) := ℂ[X] ⧸ vertexIdeal ^ k

noncomputable def trunc (k : ℕ) : ℂ[X] →ₐ[ℂ] Truncated k := Ideal.Quotient.mkₐ ℂ _

lemma trunc_eq_zero {k : ℕ} {p : ℂ[X]} :
    trunc k p = 0 ↔ ∀ j < k, p.coeff j = 0 := by
  change Ideal.Quotient.mk (vertexIdeal ^ k) p = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, vertexIdeal, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]

lemma reduction_nilpotent {k : ℕ} (h : 2 ≤ k) :
    IsNilpotent (RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_pow_right h :
      vertexIdeal ^ k ≤ vertexIdeal ^ 2))) := by
  refine ⟨k, ?_⟩
  rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow]
  change ((vertexIdeal ^ 2) ^ k).map (Ideal.Quotient.mk (vertexIdeal ^ k)) = ⊥
  rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker, ← pow_mul]
  exact Ideal.pow_le_pow_right (by omega)

lemma first_order_representative {q : ℂ[X]} {a : ℂ}
    (h : trunc 2 q = trunc 2 (Polynomial.C a * Polynomial.X)) :
    ∃ b : ℂ[X], q = (Polynomial.C a + b * Polynomial.X) * Polynomial.X := by
  have hmem : q - Polynomial.C a * Polynomial.X ∈ vertexIdeal ^ 2 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change trunc 2 (q - Polynomial.C a * Polynomial.X) = 0
    rw [map_sub, h, sub_self]
  rw [vertexIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  obtain ⟨b, hb⟩ := hmem
  refine ⟨b, ?_⟩
  linear_combination hb

lemma lift_truncated {ι : Type*} (I : Ideal (MvPolynomial ι ℂ))
    [Algebra.FormallySmooth ℂ (MvPolynomial ι ℂ ⧸ I)]
    {k : ℕ} (hk : 2 ≤ k) (x : ι → ℂ)
    (hx : ∀ p ∈ I, trunc 2 (aeval (fun i ↦ Polynomial.C (x i) * Polynomial.X) p) = 0) :
    ∃ u : ι → ℂ[X], (∀ i, (u i).eval 0 = x i) ∧
      ∀ p ∈ I, trunc k (aeval (fun i ↦ u i * Polynomial.X) p) = 0 := by
  have hle : vertexIdeal ^ k ≤ vertexIdeal ^ 2 := Ideal.pow_le_pow_right hk
  let red : Truncated k →ₐ[ℂ] Truncated 2 := Ideal.Quotient.factorₐ ℂ hle
  let eval : MvPolynomial ι ℂ →ₐ[ℂ] Truncated 2 :=
    (trunc 2).comp (aeval (fun i ↦ Polynomial.C (x i) * Polynomial.X))
  let first := Ideal.Quotient.liftₐ I eval hx
  let lift := Algebra.FormallySmooth.liftOfSurjective first red
    (Ideal.Quotient.factor_surjective hle) (reduction_nilpotent hk)
  have hred : red.comp lift = first := Algebra.FormallySmooth.comp_liftOfSurjective ..
  have hrep (i : ι) : ∃ q : ℂ[X], trunc k q = lift (Ideal.Quotient.mkₐ ℂ I (X i)) :=
    Ideal.Quotient.mk_surjective _
  choose q hq using hrep
  have hq₂ (i : ι) : trunc 2 (q i) = trunc 2 (Polynomial.C (x i) * Polynomial.X) := by
    change red (trunc k (q i)) = _
    rw [hq, ← AlgHom.comp_apply, hred]
    change eval (X i) = _
    simp only [eval, AlgHom.comp_apply, aeval_X]
  choose b hb using fun i ↦ first_order_representative (hq₂ i)
  let u (i : ι) := Polynomial.C (x i) + b i * Polynomial.X
  refine ⟨u, fun i ↦ by simp [u], ?_⟩
  have hcomp : (trunc k).comp (aeval (fun i ↦ u i * Polynomial.X)) =
      lift.comp (Ideal.Quotient.mkₐ ℂ I) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X]
    rw [← hb i, hq]
  intro p hp
  change ((trunc k).comp (aeval (fun i ↦ u i * Polynomial.X))) p = 0
  rw [hcomp, AlgHom.comp_apply]
  have hp₀ : Ideal.Quotient.mkₐ ℂ I p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp
  rw [hp₀, map_zero]


lemma tangent_annihilates_homogeneous {ι : Type*} (I : Ideal (MvPolynomial ι ℂ))
    [Algebra.FormallySmooth ℂ (MvPolynomial ι ℂ ⧸ I)] (x : ι → ℂ)
    (hx : ∀ q ∈ I, trunc 2 (ray x q) = 0)
    {p : MvPolynomial ι ℂ} {d : ℕ} (hp : p ∈ I) (hd : p.IsHomogeneous d) :
    aeval x p = 0 := by
  obtain ⟨u, hu, huv⟩ := lift_truncated I (k := d + 2) (by omega) x hx
  have hzero := trunc_eq_zero.mp (huv p hp) d (by omega)
  have hcoeff := Polynomial.coeff_mul_X_pow (aeval u p) d 0
  rw [zero_add] at hcoeff
  rw [homogeneous_eval_mul _ _ hd, hcoeff, Polynomial.coeff_zero_eq_eval_zero] at hzero
  have hval : (aeval u p : ℂ[X]).eval 0 = aeval x p := by
    change Polynomial.aeval (0 : ℂ) (aeval u p) = _
    rw [MvPolynomial.comp_aeval_apply]
    exact congrArg (fun z : ι → ℂ ↦ aeval z p) (funext hu)
  exact hval ▸ hzero

end SmoothUnionOfLines

open SmoothUnionOfLines

theorem OMA.solution : type_of% @OMA.S_mo_177153.main := by
  intro n V hclosed hlines hsmooth
  let : Algebra.Smooth ℂ (MvPolynomial (Fin n) ℂ ⧸ vanishingIdeal ℂ V) := hsmooth
  obtain ⟨D, ⟨direction, hd⟩, _, hV⟩ := hlines
  have hzero : (0 : Fin n → ℂ) ∈ V := by
    rw [hV]
    exact Set.mem_iUnion.mpr ⟨direction, Set.mem_iUnion.mpr ⟨hd, 0, zero_smul _ _⟩⟩
  have hsmul (a : ℂ) {x : Fin n → ℂ} (hx : x ∈ V) : a • x ∈ V := by
    rw [hV] at hx ⊢
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hyD, b, rfl⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hyD, a * b, mul_smul _ _ _⟩⟩
  have ray_vanishing {p : MvPolynomial (Fin n) ℂ} (hp : p ∈ vanishingIdeal ℂ V)
      {x : Fin n → ℂ} (hx : x ∈ V) : ray x p = 0 := by
    apply Polynomial.funext
    intro t
    rw [ray_eval, Polynomial.eval_zero]
    exact hp _ (hsmul t hx)
  refine ⟨{ carrier := V, zero_mem' := hzero, smul_mem' := fun a _ hx ↦ hsmul a hx,
            add_mem' := ?_ }, rfl⟩
  intro x y hx hy
  have hfirst : ∀ p ∈ vanishingIdeal ℂ V, trunc 2 (ray (x + y) p) = 0 := by
    intro p hp
    apply trunc_eq_zero.mpr
    intro d hd
    interval_cases d
    · rw [Polynomial.coeff_zero_eq_eval_zero, ray_eval, zero_smul]
      exact hp _ hzero
    · rw [ray_coeff_one_add, ray_vanishing hp hx, ray_vanishing hp hy]
      simp
  change x + y ∈ V
  rw [hclosed]
  apply mem_zeroLocus_iff.mpr
  intro p hp
  rw [← sum_homogeneousComponent p, map_sum]
  apply Finset.sum_eq_zero
  intro d _
  have hcomponent : homogeneousComponent d p ∈ vanishingIdeal ℂ V := by
    intro v hv
    rw [← ray_coeff, ray_vanishing hp hv, Polynomial.coeff_zero]
  exact tangent_annihilates_homogeneous _ (x + y) hfirst hcomponent
    (homogeneousComponent_isHomogeneous _ _)
