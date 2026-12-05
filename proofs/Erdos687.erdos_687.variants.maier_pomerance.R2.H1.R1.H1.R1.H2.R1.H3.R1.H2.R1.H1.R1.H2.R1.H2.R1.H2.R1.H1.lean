import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
A curve with sufficiently many lattice points in a square has a rich line component.
For each nonlinear irreducible factor, the occupied cells of a square grid are controlled
by its intersections with the grid lines and the zeros of its horizontal partial derivative.
Within each cell, Bézout bounds how often a fixed nonzero lattice displacement occurs.

The affine Bézout bound below is from @Kay0k1's proof of
`Erdos101.erdos_101.R1.H2.R2.H2.R1.H2.R3.H3.R1.H1`.
-/

namespace OMA.RichLine

open MvPolynomial Finset
open scoped Classical

private noncomputable def toPP (K : Type*) [Field K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (Polynomial K) :=
  (MvPolynomial.finSuccEquiv K 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)))

private lemma fin2_finsupp_sum (d : Fin 2 →₀ ℕ) : d.sum (fun _ e => e) = d 0 + d 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private lemma totalDegree_eq_sup_fin2 {K : Type*} [Field K] (p : MvPolynomial (Fin 2) K) :
    p.totalDegree = p.support.sup (fun d => d 0 + d 1) := by
  simp only [MvPolynomial.totalDegree, fin2_finsupp_sum]

private lemma toPP_C {K : Type*} [Field K] (r : K) :
    toPP K (C r) = Polynomial.C (Polynomial.C r) := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  rfl

private lemma toPP_X0 {K : Type*} [Field K] :
    toPP K (X (0 : Fin 2)) = Polynomial.X := by
  simp [toPP, MvPolynomial.finSuccEquiv_X_zero]

private lemma toPP_X1 {K : Type*} [Field K] :
    toPP K (X (1 : Fin 2)) = Polynomial.C Polynomial.X := by
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingHom
    (MvPolynomial.finSuccEquiv K 1 (X (Fin.succ (0 : Fin 1)))) = Polynomial.C Polynomial.X
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  simp [MvPolynomial.uniqueAlgEquiv_apply]

private lemma toPP_monomial {K : Type*} [Field K] (d : Fin 2 →₀ ℕ) (r : K) :
    toPP K (monomial d r) = Polynomial.monomial (d 0) (Polynomial.monomial (d 1) r) := by
  have hm : monomial d r = C r * (X (0 : Fin 2)) ^ (d 0) * (X (1 : Fin 2)) ^ (d 1) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two, mul_assoc]
  rw [hm, map_mul, map_mul, map_pow, map_pow, toPP_C, toPP_X0, toPP_X1]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
    map_mul, map_pow]
  ring

private lemma eval_toPP {K : Type*} [Field K] (G : MvPolynomial (Fin 2) K) (v u : K) :
    ((toPP K G).map (Polynomial.evalRingHom u)).eval v = MvPolynomial.eval ![v, u] G := by
  have hhom : ((Polynomial.evalRingHom v).comp
      ((Polynomial.mapRingHom (Polynomial.evalRingHom u)).comp (toPP K).toRingHom)) =
      MvPolynomial.eval ![v, u] := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change ((toPP K (C r)).map (Polynomial.evalRingHom u)).eval v = _
      simp [toPP_C]
    · intro i
      fin_cases i
      · change ((toPP K (X 0)).map (Polynomial.evalRingHom u)).eval v = _
        simp [toPP_X0]
      · change ((toPP K (X 1)).map (Polynomial.evalRingHom u)).eval v = _
        simp [toPP_X1]
  exact RingHom.congr_fun hhom G

private lemma toPP_coeff_eq_zero_of_lt {K : Type*} [Field K] (G : MvPolynomial (Fin 2) K)
    {k : ℕ} (hk : G.totalDegree < k) : (toPP K G).coeff k = 0 := by
  conv_lhs => rw [G.as_sum, map_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro d hd
  rw [toPP_monomial, Polynomial.coeff_monomial]
  have hle : d 0 + d 1 ≤ G.totalDegree := by
    rw [totalDegree_eq_sup_fin2]
    exact Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 + e 1) hd
  rw [if_neg (by omega)]

private lemma toPP_coeff_natDegree_le {K : Type*} [Field K] (G : MvPolynomial (Fin 2) K) (k : ℕ) :
    ((toPP K G).coeff k).natDegree ≤ G.totalDegree - k := by
  conv_lhs => rw [G.as_sum, map_sum, Polynomial.finsetSum_coeff]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  rw [toPP_monomial, Polynomial.coeff_monomial]
  split_ifs with h0
  · have hle : d 0 + d 1 ≤ G.totalDegree := by
      rw [totalDegree_eq_sup_fin2]
      exact Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 + e 1) hd
    exact (Polynomial.natDegree_monomial_le _).trans (by omega)
  · simp

private noncomputable def shearAlgEquiv {K : Type*} [Field K] (c : K) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![X (0 : Fin 2), X (1 : Fin 2) + C c * X (0 : Fin 2)])
    (MvPolynomial.aeval ![X (0 : Fin 2), X (1 : Fin 2) - C c * X (0 : Fin 2)])
    (by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp)
    (by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp)

private lemma eval_shear {K : Type*} [Field K] (c : K) (G : MvPolynomial (Fin 2) K) (v u : K) :
    MvPolynomial.eval ![v, u] (shearAlgEquiv c G) = MvPolynomial.eval ![v, u + c * v] G := by
  have hhom : (MvPolynomial.eval ![v, u]).comp (shearAlgEquiv c).toAlgHom.toRingHom =
      MvPolynomial.eval ![v, u + c * v] := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [shearAlgEquiv]
    · intro i; fin_cases i <;> simp [shearAlgEquiv]
  exact RingHom.congr_fun hhom G

private lemma degree_aeval_le {K : Type*} [Field K] (f : Fin 2 → MvPolynomial (Fin 2) K)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (F : MvPolynomial (Fin 2) K) : (MvPolynomial.aeval f F).totalDegree ≤ F.totalDegree := by
  conv_lhs => rw [F.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro d hd
  rw [MvPolynomial.aeval_monomial]
  have h1 : ((algebraMap K (MvPolynomial (Fin 2) K)) (coeff d F) * d.prod fun i e => f i ^ e).totalDegree
      ≤ (d.prod fun i e => f i ^ e).totalDegree := by
    have hc : ((algebraMap K (MvPolynomial (Fin 2) K)) (coeff d F)).totalDegree = 0 := by
      simp [MvPolynomial.algebraMap_eq]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  refine h1.trans ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  have hp (i : Fin 2) : (f i ^ d i).totalDegree ≤ d i :=
    (MvPolynomial.totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left (d i) (hf i)).trans_eq (Nat.mul_one _))
  refine ((MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hp 0) (hp 1))).trans ?_
  rw [totalDegree_eq_sup_fin2]
  exact Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 + e 1) hd

private lemma totalDegree_shear_le {K : Type*} [Field K] (c : K) (G : MvPolynomial (Fin 2) K) :
    (shearAlgEquiv c G).totalDegree ≤ G.totalDegree := by
  let f : Fin 2 → MvPolynomial (Fin 2) K := ![X (0 : Fin 2), X (1 : Fin 2) + C c * X (0 : Fin 2)]
  have hf : ∀ i, (f i).totalDegree ≤ 1 := by
    intro i; fin_cases i
    · simp [f]
    · change (X (1 : Fin 2) + C c * X (0 : Fin 2) : MvPolynomial (Fin 2) K).totalDegree ≤ 1
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  exact degree_aeval_le f hf G

private lemma linear_pow_natDegree_and_coeff {K : Type*} [Field K] (c : K) (k : ℕ) :
    let B : Polynomial (Polynomial K) := Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C c) * Polynomial.X
    (B ^ k).natDegree ≤ k ∧ (B ^ k).coeff k = Polynomial.C (c ^ k) := by
  intro B
  induction k with
  | zero => simp [B]
  | succ k ih =>
    have hBdeg : B.natDegree ≤ 1 := by
      dsimp only [B]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact Polynomial.natDegree_mul_le.trans (by simp)
    have hdeg : (B ^ (k + 1)).natDegree ≤ k + 1 := by
      rw [pow_succ]
      exact Polynomial.natDegree_mul_le.trans (by omega)
    refine ⟨hdeg, ?_⟩
    rw [pow_succ]
    dsimp only [B]
    rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
      ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
    have h0 : (B ^ k).coeff (k + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0, zero_mul, zero_add, ih.2, ← Polynomial.C_mul, pow_succ]

private noncomputable def topPoly {K : Type*} [Field K] (G : MvPolynomial (Fin 2) K) : Polynomial K :=
  ∑ d ∈ G.support.filter (fun d => d 0 + d 1 = G.totalDegree),
    Polynomial.C (G.coeff d) * Polynomial.X ^ (d 1)

private lemma topPoly_ne_zero {K : Type*} [Field K] {G : MvPolynomial (Fin 2) K} (hG : G ≠ 0) :
    topPoly G ≠ 0 := by
  have hne : G.support.Nonempty := MvPolynomial.support_nonempty.mpr hG
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup G.support hne (fun d => d 0 + d 1)
  have hm_deg : m 0 + m 1 = G.totalDegree := by
    rw [totalDegree_eq_sup_fin2, ← hmax]
  intro hzero
  have hcoeff := congrArg (fun p : Polynomial K => p.coeff (m 1)) hzero
  rw [Polynomial.coeff_zero] at hcoeff
  dsimp only [topPoly] at hcoeff
  rw [Polynomial.finsetSum_coeff] at hcoeff
  rw [Finset.sum_eq_single m] at hcoeff
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one] at hcoeff
    exact MvPolynomial.mem_support_iff.mp hm hcoeff
  · intro d hd hdm
    have hd_deg : d 0 + d 1 = G.totalDegree := (Finset.mem_filter.mp hd).2
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h1
    · exfalso
      apply hdm
      ext i; fin_cases i
      · exact (by omega : d 0 = m 0)
      · exact h1.symm
    · rw [mul_zero]
  · intro hnot
    exact absurd (Finset.mem_filter.mpr ⟨hm, hm_deg⟩) hnot

private lemma toPP_shear_top_coeff {K : Type*} [Field K] (c : K) (G : MvPolynomial (Fin 2) K) :
    (toPP K (shearAlgEquiv c G)).coeff G.totalDegree = Polynomial.C ((topPoly G).eval c) := by
  let B : Polynomial (Polynomial K) :=
    Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C c) * Polynomial.X
  have hterm : ∀ d ∈ G.support,
      (toPP K (shearAlgEquiv c (monomial d (G.coeff d)))).coeff G.totalDegree =
        if d 0 + d 1 = G.totalDegree then Polynomial.C (G.coeff d * c ^ (d 1)) else 0 := by
    intro d hd
    have hm : monomial d (G.coeff d) = C (G.coeff d) * (X (0 : Fin 2)) ^ (d 0) * (X (1 : Fin 2)) ^ (d 1) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two, mul_assoc]
    have hmap : toPP K (shearAlgEquiv c (monomial d (G.coeff d))) =
        Polynomial.C (Polynomial.C (G.coeff d)) * (Polynomial.X ^ (d 0) * B ^ (d 1)) := by
      rw [hm, map_mul, map_mul, map_pow, map_pow, map_mul, map_mul, map_pow, map_pow]
      have hC : shearAlgEquiv c (C (G.coeff d)) = C (G.coeff d) := by simp [shearAlgEquiv]
      have hX0 : shearAlgEquiv c (X (0 : Fin 2)) = X (0 : Fin 2) := by simp [shearAlgEquiv]
      have hX1 : shearAlgEquiv c (X (1 : Fin 2)) = X (1 : Fin 2) + C c * X (0 : Fin 2) := by
        simp [shearAlgEquiv]
      rw [hC, hX0, hX1, toPP_C, toPP_X0, map_add, map_mul, toPP_X1, toPP_C, toPP_X0, mul_assoc]
    rw [hmap]
    obtain ⟨hBdeg, hBtop⟩ := linear_pow_natDegree_and_coeff c (d 1)
    have hBdeg' : (B ^ d 1).natDegree ≤ d 1 := hBdeg
    have hle : d 0 + d 1 ≤ G.totalDegree := by
      rw [totalDegree_eq_sup_fin2]
      exact Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 + e 1) hd
    split_ifs with heq
    · rw [Polynomial.coeff_C_mul, ← heq, Polynomial.coeff_X_pow_mul', if_pos (by omega)]
      have hsub : d 0 + d 1 - d 0 = d 1 := by omega
      rw [hsub, hBtop, ← Polynomial.C_mul]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hd1 : (Polynomial.C (Polynomial.C (G.coeff d)) * (Polynomial.X ^ d 0 * B ^ d 1)).natDegree
          ≤ (Polynomial.X ^ d 0 * B ^ d 1).natDegree := Polynomial.natDegree_C_mul_le _ _
      have hd2 : (Polynomial.X ^ d 0 * B ^ d 1).natDegree ≤ d 0 + d 1 := by
        refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_X_pow]
        omega
      omega
  have hGsum : toPP K (shearAlgEquiv c G) =
      ∑ d ∈ G.support, toPP K (shearAlgEquiv c (monomial d (G.coeff d))) := by
    conv_lhs => rw [G.as_sum, map_sum, map_sum]
  rw [hGsum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  dsimp only [topPoly]
  rw [Polynomial.eval_finsetSum, map_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp

private lemma isCoprime_map_fractionRing {K : Type*} [Field K]
    {f1 f2 : Polynomial (Polynomial K)}
    (hf1_ne : f1 ≠ 0)
    (hcop : ∀ H : Polynomial (Polynomial K), H ∣ f1 → H ∣ f2 → IsUnit H) :
    IsCoprime (f1.map (algebraMap (Polynomial K) (FractionRing (Polynomial K))))
              (f2.map (algebraMap (Polynomial K) (FractionRing (Polynomial K)))) := by
  let R := Polynomial K
  let F := FractionRing R
  let ι : R →+* F := algebraMap R F
  have hinj : Function.Injective ι := IsFractionRing.injective R F
  let g : Polynomial F := EuclideanDomain.gcd (f1.map ι) (f2.map ι)
  by_cases hg_unit : IsUnit g
  · obtain ⟨u, hu⟩ := hg_unit
    have hbez : g = f1.map ι * EuclideanDomain.gcdA (f1.map ι) (f2.map ι) +
        f2.map ι * EuclideanDomain.gcdB (f1.map ι) (f2.map ι) :=
      EuclideanDomain.gcd_eq_gcd_ab (f1.map ι) (f2.map ι)
    refine ⟨EuclideanDomain.gcdA (f1.map ι) (f2.map ι) * (↑u⁻¹ : Polynomial F),
            EuclideanDomain.gcdB (f1.map ι) (f2.map ι) * (↑u⁻¹ : Polynomial F), ?_⟩
    calc EuclideanDomain.gcdA (f1.map ι) (f2.map ι) * (↑u⁻¹ : Polynomial F) * f1.map ι +
            EuclideanDomain.gcdB (f1.map ι) (f2.map ι) * (↑u⁻¹ : Polynomial F) * f2.map ι
        = (f1.map ι * EuclideanDomain.gcdA (f1.map ι) (f2.map ι) +
            f2.map ι * EuclideanDomain.gcdB (f1.map ι) (f2.map ι)) * (↑u⁻¹ : Polynomial F) := by ring
      _ = (u : Polynomial F) * (↑u⁻¹ : Polynomial F) := by rw [← hbez, hu]
      _ = 1 := Units.mul_inv u
  · exfalso
    have hg_dvd1 : g ∣ f1.map ι := EuclideanDomain.gcd_dvd_left _ _
    have hg_dvd2 : g ∣ f2.map ι := EuclideanDomain.gcd_dvd_right _ _
    have hf1_map_ne : f1.map ι ≠ 0 := by
      intro h0
      exact hf1_ne (Polynomial.map_injective ι hinj (by simpa using h0))
    have hg_ne : g ≠ 0 := ne_zero_of_dvd_ne_zero hf1_map_ne hg_dvd1
    let g_int : Polynomial R := IsLocalization.integerNormalization (nonZeroDivisors R) g
    let q : Polynomial R := g_int.primPart
    have hq_prim : q.IsPrimitive := Polynomial.isPrimitive_primPart g_int
    have hq_not_unit : ¬ IsUnit q := fun hqu =>
      hg_unit (Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hg_ne hqu)
    obtain ⟨b, hb, hbg⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) g
    have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hιb_ne : ι b ≠ 0 := fun h0 => hb_ne (hinj (by simpa using h0))
    have hq_dvd_g : q.map ι ∣ g := by
      have h1 : g_int = Polynomial.C g_int.content * q := g_int.eq_C_content_mul_primPart
      have h2 : g_int.map ι = Polynomial.C (ι b) * g := by
        rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hbg
        exact hbg
      refine ⟨Polynomial.C ((ι b)⁻¹ * ι g_int.content), ?_⟩
      have h3 : Polynomial.C (ι g_int.content) * q.map ι = Polynomial.C (ι b) * g := by
        rw [← Polynomial.map_C, ← Polynomial.map_mul, ← h1, h2]
      calc g = Polynomial.C (ι b)⁻¹ * (Polynomial.C (ι b) * g) := by
            rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hιb_ne, map_one, one_mul]
        _ = Polynomial.C (ι b)⁻¹ * (Polynomial.C (ι g_int.content) * q.map ι) := by rw [← h3]
        _ = q.map ι * Polynomial.C ((ι b)⁻¹ * ι g_int.content) := by
            rw [map_mul]; ring
    have hq_dvd1 : q ∣ f1 :=
      hq_prim.dvd_of_fraction_map_dvd_fraction_map (dvd_trans hq_dvd_g hg_dvd1)
    have hq_dvd2 : q ∣ f2 :=
      hq_prim.dvd_of_fraction_map_dvd_fraction_map (dvd_trans hq_dvd_g hg_dvd2)
    exact hq_not_unit (hcop q hq_dvd1 hq_dvd2)

private lemma resultant_natDegree_le {K : Type*} [Field K]
    (f1 f2 : Polynomial (Polynomial K)) (d1 d2 : ℕ)
    (hf1 : ∀ k, (f1.coeff k).natDegree ≤ d1 - k)
    (hf2 : ∀ k, (f2.coeff k).natDegree ≤ d2 - k) :
    (Polynomial.resultant f1 f2 d1 d2).natDegree ≤ d1 * d2 := by
  rw [Polynomial.resultant, Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  have hsign : (Equiv.Perm.sign σ • ∏ j : Fin (d1 + d2), f1.sylvester f2 d1 d2 (σ j) j).natDegree ≤
      (∏ j : Fin (d1 + d2), f1.sylvester f2 d1 d2 (σ j) j).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  refine hsign.trans ?_
  by_cases hprod : (∏ j : Fin (d1 + d2), f1.sylvester f2 d1 d2 (σ j) j) = 0
  · rw [hprod, Polynomial.natDegree_zero]; exact Nat.zero_le _
  have hnz : ∀ j : Fin (d1 + d2), f1.sylvester f2 d1 d2 (σ j) j ≠ 0 := by
    intro j hj
    apply hprod
    exact Finset.prod_eq_zero (Finset.mem_univ j) hj
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  let weight : Fin (d1 + d2) → ℕ :=
    fun j => j.addCases (fun j1 => d2 + (j1 : ℕ)) (fun j2 => d1 + (j2 : ℕ))
  have hpoint : ∀ j : Fin (d1 + d2),
      (f1.sylvester f2 d1 d2 (σ j) j).natDegree + (σ j : ℕ) ≤ weight j := by
    intro j
    have hnj := hnz j
    induction j using Fin.addCases with
    | left j1 =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc] at hnj ⊢
      split_ifs at hnj with hmem
      · simp only [weight, Fin.addCases_left, if_pos hmem]
        have hdeg := hf2 ((σ (Fin.castAdd d2 j1) : ℕ) - (j1 : ℕ))
        omega
      · exact absurd rfl hnj
    | right j2 =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc] at hnj ⊢
      split_ifs at hnj with hmem
      · simp only [weight, Fin.addCases_right, if_pos hmem]
        have hdeg := hf1 ((σ (Fin.natAdd d1 j2) : ℕ) - (j2 : ℕ))
        omega
      · exact absurd rfl hnj
  have hsum_le : (∑ j : Fin (d1 + d2), (f1.sylvester f2 d1 d2 (σ j) j).natDegree) +
      (∑ j : Fin (d1 + d2), (σ j : ℕ)) ≤ ∑ j : Fin (d1 + d2), weight j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hpoint j
  have hperm : (∑ j : Fin (d1 + d2), (σ j : ℕ)) = ∑ i : Fin (d1 + d2), (i : ℕ) :=
    Equiv.sum_comp σ (fun i : Fin (d1 + d2) => (i : ℕ))
  have hsum_id : (∑ i : Fin (d1 + d2), (i : ℕ)) =
      (∑ j1 : Fin d1, (j1 : ℕ)) + (∑ j2 : Fin d2, (d1 + (j2 : ℕ))) := by
    rw [Fin.sum_univ_add]
    simp
  have hsum_w : (∑ j : Fin (d1 + d2), weight j) =
      d1 * d2 + ((∑ j1 : Fin d1, (j1 : ℕ)) + (∑ j2 : Fin d2, (d1 + (j2 : ℕ)))) := by
    rw [Fin.sum_univ_add]
    simp only [weight, Fin.addCases_left, Fin.addCases_right, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  rw [hperm, hsum_id, hsum_w] at hsum_le
  omega

private lemma affine_bezout_field {K : Type*} [Field K] [Infinite K]
    (G1 G2 : MvPolynomial (Fin 2) K) (h1 : G1 ≠ 0) (h2 : G2 ≠ 0)
    (hcop : ∀ H : MvPolynomial (Fin 2) K, H ∣ G1 → H ∣ G2 → IsUnit H)
    (T : Finset (K × K))
    (hT : ∀ p ∈ T, MvPolynomial.eval ![p.1, p.2] G1 = 0 ∧ MvPolynomial.eval ![p.1, p.2] G2 = 0) :
    T.card ≤ G1.totalDegree * G2.totalDegree := by
  let d1 := G1.totalDegree
  let d2 := G2.totalDegree
  -- Finite bad set of shear parameters c : K
  let bad_T : Finset K :=
    ((T ×ˢ T).filter (fun pq => pq.1.1 ≠ pq.2.1)).image
      (fun pq => (pq.1.2 - pq.2.2) / (pq.1.1 - pq.2.1))
  let bad : Finset K := bad_T ∪ (topPoly G1).roots.toFinset ∪ (topPoly G2).roots.toFinset
  obtain ⟨c, hc_not_mem⟩ := Infinite.exists_notMem_finset bad
  have hc_not_T : c ∉ bad_T := fun h =>
    hc_not_mem (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hc_not_1 : c ∉ (topPoly G1).roots.toFinset := fun h =>
    hc_not_mem (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hc_not_2 : c ∉ (topPoly G2).roots.toFinset := fun h =>
    hc_not_mem (Finset.mem_union_right _ h)
  have htop1_ne : (topPoly G1).eval c ≠ 0 := by
    intro h0
    apply hc_not_1
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (topPoly_ne_zero h1)).mpr h0)
  have htop2_ne : (topPoly G2).eval c ≠ 0 := by
    intro h0
    apply hc_not_2
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (topPoly_ne_zero h2)).mpr h0)
  -- Sheared bivariate polynomials viewed in K[u][v]
  let e : MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (Polynomial K) :=
    (shearAlgEquiv c).trans (toPP K)
  let f1 : Polynomial (Polynomial K) := e G1
  let f2 : Polynomial (Polynomial K) := e G2
  have hf1_coeff_top : f1.coeff d1 = Polynomial.C ((topPoly G1).eval c) :=
    toPP_shear_top_coeff c G1
  have hf2_coeff_top : f2.coeff d2 = Polynomial.C ((topPoly G2).eval c) :=
    toPP_shear_top_coeff c G2
  have hf1_coeff_zero : ∀ k, d1 < k → f1.coeff k = 0 := fun k hk =>
    toPP_coeff_eq_zero_of_lt (shearAlgEquiv c G1)
      (lt_of_le_of_lt (totalDegree_shear_le c G1) hk)
  have hf2_coeff_zero : ∀ k, d2 < k → f2.coeff k = 0 := fun k hk =>
    toPP_coeff_eq_zero_of_lt (shearAlgEquiv c G2)
      (lt_of_le_of_lt (totalDegree_shear_le c G2) hk)
  have hf1_deg : f1.natDegree = d1 := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hf1_coeff_zero
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hf1_coeff_top]
      exact Polynomial.C_ne_zero.mpr htop1_ne
  have hf2_deg : f2.natDegree = d2 := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hf2_coeff_zero
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hf2_coeff_top]
      exact Polynomial.C_ne_zero.mpr htop2_ne
  have hf1_ne : f1 ≠ 0 := fun h0 => h1 (e.injective (by simpa [f1] using h0))
  have hf1_cop : ∀ H : Polynomial (Polynomial K), H ∣ f1 → H ∣ f2 → IsUnit H := by
    intro H hH1 hH2
    have h1' : e.symm H ∣ G1 := by
      obtain ⟨q, hq⟩ := hH1
      refine ⟨e.symm q, ?_⟩
      have := congrArg e.symm hq
      simpa [f1, map_mul] using this
    have h2' : e.symm H ∣ G2 := by
      obtain ⟨q, hq⟩ := hH2
      refine ⟨e.symm q, ?_⟩
      have := congrArg e.symm hq
      simpa [f2, map_mul] using this
    have hu : IsUnit (e.symm H) := hcop (e.symm H) h1' h2'
    simpa using hu.map e.toRingHom
  -- Nonzero resultant R ∈ K[u]
  let R : Polynomial K := Polynomial.resultant f1 f2 d1 d2
  have hR_ne : R ≠ 0 := by
    let ι := algebraMap (Polynomial K) (FractionRing (Polynomial K))
    have hinj : Function.Injective ι := IsFractionRing.injective _ _
    have hcop_rat := isCoprime_map_fractionRing hf1_ne hf1_cop
    have hres_ne := Polynomial.resultant_ne_zero (f1.map ι) (f2.map ι) hcop_rat
    rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj,
      hf1_deg, hf2_deg, Polynomial.resultant_map_map] at hres_ne
    intro hR0
    apply hres_ne
    simp [R, hR0]
  -- Degree bound R.natDegree ≤ d1 * d2
  have hR_deg : R.natDegree ≤ d1 * d2 := by
    apply resultant_natDegree_le f1 f2 d1 d2
    · intro k
      exact (toPP_coeff_natDegree_le (shearAlgEquiv c G1) k).trans
        (Nat.sub_le_sub_right (totalDegree_shear_le c G1) k)
    · intro k
      exact (toPP_coeff_natDegree_le (shearAlgEquiv c G2) k).trans
        (Nat.sub_le_sub_right (totalDegree_shear_le c G2) k)
  -- Injection T ↪ R.roots via u(p) = p.2 - c * p.1
  let proj : K × K → K := fun p => p.2 - c * p.1
  have hproj_inj : Set.InjOn proj (T : Set (K × K)) := by
    intro p hp q hq heq
    dsimp only [proj] at heq
    by_cases h1eq : p.1 = q.1
    · ext
      · exact h1eq
      · rw [h1eq] at heq; exact sub_left_inj.mp heq
    · exfalso
      apply hc_not_T
      refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp, hq⟩, h1eq⟩, ?_⟩
      have hsub_ne : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr h1eq
      rw [div_eq_iff hsub_ne]
      linear_combination heq
  have hproj_root : ∀ p ∈ T, R.eval (proj p) = 0 := by
    intro p hp
    let u := proj p
    let ev : Polynomial K →+* K := Polynomial.evalRingHom u
    have h1ev_deg : (f1.map ev).natDegree = d1 := by
      apply le_antisymm
      · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
          rw [Polynomial.coeff_map, hf1_coeff_zero k hk, map_zero]
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_map, hf1_coeff_top]
        simpa [ev] using htop1_ne
    have h2ev_deg : (f2.map ev).natDegree = d2 := by
      apply le_antisymm
      · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
          rw [Polynomial.coeff_map, hf2_coeff_zero k hk, map_zero]
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_map, hf2_coeff_top]
        simpa [ev] using htop2_ne
    have h1ev_root : (f1.map ev).eval p.1 = 0 := by
      change ((toPP K (shearAlgEquiv c G1)).map ev).eval p.1 = 0
      rw [eval_toPP, eval_shear]
      have hu : u + c * p.1 = p.2 := by dsimp only [u, proj]; ring
      rw [hu]
      exact (hT p hp).1
    have h2ev_root : (f2.map ev).eval p.1 = 0 := by
      change ((toPP K (shearAlgEquiv c G2)).map ev).eval p.1 = 0
      rw [eval_toPP, eval_shear]
      have hu : u + c * p.1 = p.2 := by dsimp only [u, proj]; ring
      rw [hu]
      exact (hT p hp).2
    have h1ev_ne : f1.map ev ≠ 0 := by
      intro h0
      have := congrArg (fun q : Polynomial K => q.coeff d1) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_map, hf1_coeff_top] at this
      exact htop1_ne (by simpa [ev] using this)
    have hnotcop : ¬ IsCoprime (f1.map ev) (f2.map ev) := by
      intro hcp
      have hd1 : Polynomial.X - Polynomial.C p.1 ∣ f1.map ev :=
        Polynomial.dvd_iff_isRoot.mpr h1ev_root
      have hd2 : Polynomial.X - Polynomial.C p.1 ∣ f2.map ev :=
        Polynomial.dvd_iff_isRoot.mpr h2ev_root
      have hu_lin : IsUnit (Polynomial.X - Polynomial.C p.1) := hcp.isUnit_of_dvd' hd1 hd2
      have hdeg0 : (Polynomial.X - Polynomial.C p.1).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hu_lin
      rw [Polynomial.natDegree_X_sub_C] at hdeg0
      omega
    have hres0 : Polynomial.resultant (f1.map ev) (f2.map ev) d1 d2 = 0 := by
      rw [← h1ev_deg, ← h2ev_deg]
      exact Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl h1ev_ne, hnotcop⟩
    change ev R = 0
    rw [← Polynomial.resultant_map_map]
    exact hres0
  have hsub : (T.image proj).val ⊆ R.roots := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    exact (Polynomial.mem_roots hR_ne).mpr (hproj_root p hp)
  have hcard := Polynomial.card_le_degree_of_subset_roots hsub
  rw [Finset.card_image_of_injOn hproj_inj] at hcard
  exact hcard.trans hR_deg

private abbrev Curve := MvPolynomial (Fin 2) ℝ

private noncomputable def value (F : Curve) (p : ℝ × ℝ) : ℝ :=
  MvPolynomial.eval ![p.1, p.2] F

private lemma continuous_value (F : Curve) : Continuous (value F) := by
  apply (MvPolynomial.continuous_eval (p := F)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

private lemma bezout_irreducible {F G : Curve} (hF : Irreducible F)
    (hnd : ¬ F ∣ G) (T : Finset (ℝ × ℝ))
    (hT : ∀ p ∈ T, value F p = 0 ∧ value G p = 0) :
    T.card ≤ F.totalDegree * G.totalDegree := by
  refine affine_bezout_field F G hF.ne_zero (fun h => hnd (h ▸ dvd_zero F)) ?_ T hT
  intro H hHF hHG
  obtain ⟨Q, hQ⟩ := hHF
  rcases hF.isUnit_or_isUnit hQ with hH | hQunit
  · exact hH
  · have hassoc : Associated H F := ⟨hQunit.unit, by simpa using hQ.symm⟩
    exact (hnd (hassoc.dvd'.trans hHG)).elim

private lemma not_dvd_of_degree_lt {F G : Curve} (hG : G ≠ 0)
    (h : G.totalDegree < F.totalDegree) : ¬ F ∣ G := by
  rintro ⟨Q, rfl⟩
  have hF : F ≠ 0 := left_ne_zero_of_mul hG
  have hQ : Q ≠ 0 := right_ne_zero_of_mul hG
  rw [MvPolynomial.totalDegree_mul_of_isDomain hF hQ] at h
  omega

private noncomputable def affine (a b c : ℝ) : Curve :=
  C a * X 0 + C b * X 1 + C c

private lemma value_affine (a b c : ℝ) (p : ℝ × ℝ) :
    value (affine a b c) p = a * p.1 + b * p.2 + c := by
  simp [value, affine]

private lemma affine_degree (a b c : ℝ) : (affine a b c).totalDegree ≤ 1 := by
  unfold affine
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  all_goals exact (totalDegree_mul _ _).trans (by simp)

private lemma affine_ne_zero {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : affine a b c ≠ 0 := by
  intro hz
  have eval_zero (p : ℝ × ℝ) : a * p.1 + b * p.2 + c = 0 := by
    rw [← value_affine, hz, value, map_zero]
  have hc : c = 0 := by simpa using eval_zero (0, 0)
  have ha : a = 0 := by simpa [hc] using eval_zero (1, 0)
  have hb : b = 0 := by simpa [hc] using eval_zero (0, 1)
  exact h.elim (fun h => h ha) (fun h => h hb)

private lemma eq_affine_of_degree_le_one (F : Curve) (hF : F.totalDegree ≤ 1) :
    ∃ a b c : ℝ, F = affine a b c := by
  let e₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let e₁ : Fin 2 →₀ ℕ := Finsupp.single 1 1
  refine ⟨coeff e₀ F, coeff e₁ F, coeff 0 F, ?_⟩
  have h0 : (0 : Fin 2 →₀ ℕ) ≠ e₀ := by
    intro h
    simpa [e₀] using congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
  have h1 : (0 : Fin 2 →₀ ℕ) ≠ e₁ := by
    intro h
    simpa [e₁] using congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
  have h01 : e₀ ≠ e₁ := by
    intro h
    simpa [e₀, e₁, Finsupp.single_eq_of_ne] using congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
  have he (d : Fin 2 →₀ ℕ) (hd : d ∈ F.support) : d = 0 ∨ d = e₀ ∨ d = e₁ := by
    have hh := Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 + e 1) hd
    rw [← totalDegree_eq_sup_fin2] at hh
    have he' : d 0 + d 1 ≤ 1 := hh.trans hF
    have hcases : (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1) := by
      omega
    rcases hcases with h | h | h
    · left
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    · right; left
      ext i
      fin_cases i
      · simpa [e₀] using h.1
      · simpa [e₀, Finsupp.single_eq_of_ne] using h.2
    · right; right
      ext i
      fin_cases i
      · simpa [e₁, Finsupp.single_eq_of_ne] using h.1
      · simpa [e₁] using h.2
  ext d
  have ha (a : ℝ) (i : Fin 2) : C a * X i = monomial (Finsupp.single i 1) a := by
    simpa using (C_mul_X_pow_eq_monomial (s := i) (a := a) (n := 1))
  unfold affine
  rw [ha, ha]
  change coeff d F = coeff d (monomial e₀ (coeff e₀ F) +
    monomial e₁ (coeff e₁ F) + C (coeff 0 F))
  simp only [coeff_add, coeff_monomial, coeff_C]
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [h0.symm, h1.symm]
  rcases eq_or_ne d e₀ with rfl | hd₀
  · simp [h0, h01.symm]
  rcases eq_or_ne d e₁ with rfl | hd₁
  · simp [h1, h01]
  have hd : d ∉ F.support := fun h => (he d h).elim hd0 fun h => h.elim hd₀ hd₁
  simp [hd0.symm, hd₀.symm, hd₁.symm, notMem_support_iff.mp hd]

private lemma card_on_affine {F : Curve} (hF : Irreducible F) (hdeg : 1 < F.totalDegree)
    {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (T : Finset (ℝ × ℝ))
    (hT : ∀ p ∈ T, value F p = 0 ∧ a * p.1 + b * p.2 + c = 0) :
    T.card ≤ F.totalDegree := by
  have hL := affine_degree a b c
  have hnd := not_dvd_of_degree_lt (affine_ne_zero (c := c) hab) (hL.trans_lt hdeg)
  have h := bezout_irreducible hF hnd T fun p hp => ⟨(hT p hp).1, by
    rw [value_affine]; exact (hT p hp).2⟩
  exact h.trans (by simpa using Nat.mul_le_mul_left F.totalDegree hL)

private noncomputable def translate (v : ℝ × ℝ) (F : Curve) : Curve :=
  MvPolynomial.aeval (fun i => X i + C (![v.1, v.2] i)) F

private lemma value_translate (v : ℝ × ℝ) (F : Curve) (p : ℝ × ℝ) :
    value (translate v F) p = value F (p + v) := by
  have hhom :
      (MvPolynomial.eval ![p.1, p.2]).comp
          (MvPolynomial.aeval (fun i => X i + C (![v.1, v.2] i))).toRingHom =
        MvPolynomial.eval ![(p + v).1, (p + v).2] := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; fin_cases i <;> simp
  exact RingHom.congr_fun hhom F

private lemma translate_degree (v : ℝ × ℝ) (F : Curve) :
    (translate v F).totalDegree ≤ F.totalDegree :=
  degree_aeval_le _ (fun i => (totalDegree_add _ _).trans (by simp)) F

private lemma translate_not_dvd {F : Curve} (hF : Irreducible F) (hdeg : 1 < F.totalDegree)
    {p v : ℝ × ℝ} (hp : value F p = 0) (hv : v ≠ 0) :
    ¬ F ∣ translate v F := by
  rintro ⟨G, hG⟩
  have hz (n : ℕ) : value F (p.1 + (n : ℝ) * v.1, p.2 + (n : ℝ) * v.2) = 0 := by
    induction n with
    | zero => simpa using hp
    | succ n ih =>
      have he :
          (p.1 + (n : ℝ) * v.1, p.2 + (n : ℝ) * v.2) + v =
            (p.1 + ((n + 1 : ℕ) : ℝ) * v.1, p.2 + ((n + 1 : ℕ) : ℝ) * v.2) := by
        ext <;> simp <;> ring
      rw [← he, ← value_translate, hG, value, map_mul, show
        MvPolynomial.eval ![p.1 + (n : ℝ) * v.1, p.2 + (n : ℝ) * v.2] F = 0 from ih, zero_mul]
  let f (n : ℕ) : ℝ × ℝ := (p.1 + (n : ℝ) * v.1, p.2 + (n : ℝ) * v.2)
  have hnv : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra! h
    exact hv (Prod.ext h.1 h.2)
  have hi : Function.Injective f := by
    intro x y he
    have hf : (x : ℝ) = y := by
      rcases hnv with hv | hv
      · apply mul_right_cancel₀ hv
        exact add_left_cancel (congrArg Prod.fst he)
      · apply mul_right_cancel₀ hv
        exact add_left_cancel (congrArg Prod.snd he)
    exact_mod_cast hf
  let T := (Finset.range (F.totalDegree + 1)).image f
  have hT := card_on_affine hF hdeg (a := v.2) (b := -v.1) (c := v.1 * p.2 - v.2 * p.1)
    (hnv.symm.imp_right (fun h => neg_ne_zero.mpr h)) T (by
      intro q hq
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨hz n, by dsimp [f]; ring⟩)
  simp [T, Finset.card_image_of_injective _ hi] at hT


private noncomputable def horizontalSlice (F : Curve) (y : ℝ) : Polynomial ℝ :=
  (toPP ℝ F).map (Polynomial.evalRingHom y)

private lemma horizontalSlice_eval (F : Curve) (x y : ℝ) :
    (horizontalSlice F y).eval x = value F (x, y) :=
  eval_toPP F x y

private lemma horizontalSlice_ne_zero {F : Curve} (hF : Irreducible F)
    (hdeg : 1 < F.totalDegree) (y : ℝ) : horizontalSlice F y ≠ 0 := by
  intro hz
  let f (n : ℕ) : ℝ × ℝ := ((n : ℝ), y)
  have hinj : Function.Injective f := by
    intro a b hab
    have hc : (a : ℝ) = b := congrArg Prod.fst hab
    exact_mod_cast hc
  let T := (Finset.range (F.totalDegree + 1)).image f
  have hT := card_on_affine hF hdeg (a := 0) (b := 1) (c := -y)
    (Or.inr one_ne_zero) T (by
      intro p hp
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hp
      refine ⟨?_, by simp [f]⟩
      change value F ((n : ℝ), y) = 0
      rw [← horizontalSlice_eval, hz, Polynomial.eval_zero])
  simp [T, Finset.card_image_of_injective _ hinj] at hT

private lemma toPP_pderiv (F : Curve) :
    toPP ℝ (pderiv 0 F) = (toPP ℝ F).derivative := by
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial d a =>
    rw [pderiv_monomial, toPP_monomial, toPP_monomial, Polynomial.derivative_monomial]
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), Nat.sub_zero]
    rw [← Polynomial.C_eq_natCast, Polynomial.monomial_mul_C]

private lemma horizontalSlice_deriv (F : Curve) (y : ℝ) :
    (horizontalSlice F y).derivative = horizontalSlice (pderiv 0 F) y := by
  simp [horizontalSlice, Polynomial.derivative_map, toPP_pderiv]

private lemma pderiv_degree_lt {F : Curve} (hdeg : 0 < F.totalDegree) :
    (pderiv 0 F).totalDegree < F.totalDegree := by
  rw [totalDegree_eq_sup_fin2]
  refine lt_of_le_of_lt (Finset.sup_le ?_) (Nat.sub_lt hdeg (by decide : 0 < 1))
  intro e he
  have hc : coeff (e + Finsupp.single 0 1) F ≠ 0 := by
    intro h
    exact (mem_support_iff.mp he) (by rw [coeff_pderiv, h, zero_mul])
  have hd := le_totalDegree (mem_support_iff.mpr hc)
  rw [fin2_finsupp_sum] at hd
  simp [Finsupp.add_apply, Finsupp.single_eq_of_ne] at hd
  omega

private lemma pderiv_ne_zero {F : Curve} (hF : Irreducible F)
    (hdeg : 1 < F.totalDegree) {p : ℝ × ℝ} (hp : value F p = 0) : pderiv 0 F ≠ 0 := by
  intro hz
  let f := horizontalSlice F p.2
  have hf : f.derivative = 0 := by
    change (horizontalSlice F p.2).derivative = 0
    rw [horizontalSlice_deriv, hz]
    simp [horizontalSlice]
  have hr : f.eval p.1 = 0 := by simpa [f, horizontalSlice_eval] using hp
  have hC := Polynomial.eq_C_of_derivative_eq_zero hf
  have hc : f.coeff 0 = 0 := by rwa [hC, Polynomial.eval_C] at hr
  exact horizontalSlice_ne_zero hF hdeg p.2 (by simpa only [hc, map_zero] using hC)

private lemma exists_below_neg {f : ℝ → ℝ} (hf : Continuous f) {l y : ℝ}
    (hly : l < y) (hy : f y < 0) : ∃ z ∈ Set.Ioo l y, f z < 0 := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hf.continuousAt (-f y) (by linarith)
  let e := min δ (y - l) / 2
  have he : 0 < e := half_pos (lt_min hδ (sub_pos.mpr hly))
  have heδ : e < δ := by have := min_le_left δ (y - l); dsimp [e]; linarith
  have hel : e < y - l := by have := min_le_right δ (y - l); dsimp [e]; linarith
  refine ⟨y - e, ⟨by linarith, by linarith⟩, ?_⟩
  have h := hclose (x := y - e) (by simpa [Real.dist_eq, abs_of_nonneg he.le] using heδ :
    dist (y - e) y < δ)
  rw [Real.dist_eq, abs_lt] at h
  linarith [h.2]

private lemma polynomial_sign_change {f : Polynomial ℝ} {a l u : ℝ}
    (hla : l < a) (hau : a < u) (ha : f.eval a = 0) (hd : f.derivative.eval a ≠ 0) :
    ∃ x ∈ Set.Ioo l u, ∃ y ∈ Set.Ioo l u, x ≤ y ∧ f.eval x * f.eval y < 0 := by
  obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have hga : g.eval a ≠ 0 := by
    intro hz
    exact hd (by simp [hg, Polynomial.derivative_mul, hz])
  let h (e : ℝ) := g.eval (a - e) * g.eval (a + e)
  have hh : Continuous h := by
    exact (g.continuous.comp (continuous_const.sub continuous_id)).mul
      (g.continuous.comp (continuous_const.add continuous_id))
  have h0 : 0 < h 0 := by simpa [h] using mul_self_pos.mpr hga
  have hh0 : ContinuousAt h 0 := hh.continuousAt
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hh0 (h 0) h0
  let e := min δ (min (a - l) (u - a)) / 2
  have he : 0 < e := half_pos (lt_min hδ (lt_min (sub_pos.mpr hla) (sub_pos.mpr hau)))
  have heδ : e < δ := by
    have := min_le_left δ (min (a - l) (u - a))
    dsimp [e]
    linarith
  have hel : e < a - l := by
    have := (min_le_right δ _).trans (min_le_left (a - l) (u - a))
    dsimp [e]
    linarith
  have heu : e < u - a := by
    have := (min_le_right δ _).trans (min_le_right (a - l) (u - a))
    dsimp [e]
    linarith
  have hpos : 0 < h e := by
    have ht := hclose (x := e) (by simpa [Real.dist_eq, abs_of_pos he] using heδ)
    rw [Real.dist_eq, abs_lt] at ht
    linarith [ht.1]
  refine ⟨a - e, ⟨by linarith, by linarith⟩, a + e, ⟨by linarith, by linarith⟩, by linarith, ?_⟩
  have heq : f.eval (a - e) * f.eval (a + e) = -(e ^ 2) * h e := by
    simp only [hg, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, h]
    ring
  rw [heq]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos he)) hpos

private lemma rectangle_point (F : Curve) (l u b t : ℝ)
    (hne : ∃ p ∈ (Set.Icc l u ×ˢ Set.Icc b t), value F p = 0) :
    ∃ p ∈ (Set.Icc l u ×ˢ Set.Icc b t), value F p = 0 ∧
      (p.1 = l ∨ p.1 = u ∨ p.2 = b ∨ p.2 = t ∨ value (pderiv 0 F) p = 0) := by
  let Z := (Set.Icc l u ×ˢ Set.Icc b t) ∩ {p | value F p = 0}
  have hcomp : IsCompact Z :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_singleton.preimage (continuous_value F))
  have hZ : Z.Nonempty := by
    obtain ⟨p, hp, hz⟩ := hne
    exact ⟨p, hp, hz⟩
  obtain ⟨p, hp, hmin⟩ := hcomp.exists_isMinOn hZ continuous_snd.continuousOn
  have hpbox : p ∈ (Set.Icc l u ×ˢ Set.Icc b t) := hp.1
  have hpzero : value F p = 0 := hp.2
  refine ⟨p, hpbox, hpzero, ?_⟩
  by_contra! h
  have hxlo : l < p.1 := lt_of_le_of_ne hpbox.1.1 (Ne.symm h.1)
  have hxhi : p.1 < u := lt_of_le_of_ne hpbox.1.2 h.2.1
  have hylo : b < p.2 := lt_of_le_of_ne hpbox.2.1 (Ne.symm h.2.2.1)
  obtain ⟨a, ha, c, hc, hac, hop⟩ := polynomial_sign_change hxlo hxhi
    (by simpa only [horizontalSlice_eval] using hpzero : (horizontalSlice F p.2).eval p.1 = 0)
    (by simpa only [horizontalSlice_deriv, horizontalSlice_eval] using h.2.2.2.2)
  let g (y : ℝ) := value F (a, y) * value F (c, y)
  have hg : Continuous g := (continuous_value F |>.comp (continuous_const.prodMk continuous_id)).mul
    (continuous_value F |>.comp (continuous_const.prodMk continuous_id))
  have hgp : g p.2 < 0 := by simpa only [horizontalSlice_eval] using hop
  obtain ⟨y, hy, hgy⟩ := exists_below_neg hg hylo hgp
  have hfx : ContinuousOn (fun x => value F (x, y)) (Set.Icc a c) :=
    ((continuous_value F).comp (continuous_id.prodMk continuous_const)).continuousOn
  have hz : (0 : ℝ) ∈ (fun x => value F (x, y)) '' Set.Icc a c := by
    rcases mul_neg_iff.mp hgy with hsgn | hsgn
    · exact intermediate_value_Icc' hac hfx ⟨hsgn.2.le, hsgn.1.le⟩
    · exact intermediate_value_Icc hac hfx ⟨hsgn.1.le, hsgn.2.le⟩
  obtain ⟨x, hx, hzero⟩ := hz
  have hp' : (x, y) ∈ Z :=
    ⟨⟨⟨ha.1.le.trans hx.1, hx.2.trans hc.2.le⟩, ⟨hy.1.le, hy.2.le.trans hpbox.2.2⟩⟩, hzero⟩
  exact (not_lt_of_ge (hmin hp')) hy.2


private def InSquare (S : ℝ) (v : ℤ × ℤ) : Prop :=
  0 ≤ (v.1 : ℝ) ∧ (v.1 : ℝ) ≤ S ∧ 0 ≤ (v.2 : ℝ) ∧ (v.2 : ℝ) ≤ S

private def Rich (S M : ℝ) (X : Finset (ℤ × ℤ)) : Prop :=
  ∃ (d : ℕ) (m b : ℤ) (Y : Finset (ℤ × ℤ)),
    0 < d ∧ Nat.Coprime m.natAbs d ∧ Y ⊆ X ∧ M < (Y.card : ℝ) ∧
    (∀ v ∈ Y, (d : ℤ) * v.2 = m * v.1 + b) ∧
    (d : ℝ) ≤ 2 * S / (Y.card : ℝ) ∧ |(m : ℝ)| ≤ 2 * S / (Y.card : ℝ) ∧
    |(b : ℝ)| ≤ 4 * S ^ 2 / (Y.card : ℝ)

private lemma Rich.mono {S M : ℝ} {Y X : Finset (ℤ × ℤ)} (h : Rich S M Y) (hsub : Y ⊆ X) :
    Rich S M X := by
  obtain ⟨d, m, b, U, hd, hc, hU, hrest⟩ := h
  exact ⟨d, m, b, U, hd, hc, hU.trans hsub, hrest⟩

private lemma normalize_line {Y : Finset (ℤ × ℤ)} {S M a b : ℝ}
    (hM : 1 ≤ M) (hY : M < (Y.card : ℝ))
    (hbox : ∀ v ∈ Y, InSquare S v) (hinj : Set.InjOn Prod.fst (Y : Set (ℤ × ℤ)))
    (hgraph : ∀ v ∈ Y, (v.2 : ℝ) = a * (v.1 : ℝ) + b) : Rich S M Y := by
  have hn : 1 < Y.card := by exact_mod_cast hM.trans_lt hY
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hn
  have hqx : (q.1 : ℝ) - (p.1 : ℝ) ≠ 0 := by
    refine sub_ne_zero.mpr ?_
    intro h
    exact hpq (hinj hp hq (by exact_mod_cast h.symm))
  let r : ℚ := ((q.2 : ℚ) - (p.2 : ℚ)) / ((q.1 : ℚ) - (p.1 : ℚ))
  let d := r.den
  let m := r.num
  let c : ℤ := (d : ℤ) * p.2 - m * p.1
  have hd : 0 < d := r.den_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hcop : Nat.Coprime m.natAbs d := r.reduced
  have hra : (r : ℝ) = a := by
    simp only [r, Rat.cast_div, Rat.cast_sub, Rat.cast_intCast]
    exact (div_eq_iff hqx).mpr (by linarith only [hgraph p hp, hgraph q hq])
  have ham : a * (d : ℝ) = (m : ℝ) := by
    rw [← hra, Rat.cast_def]
    exact div_mul_cancel₀ _ hdR.ne'
  have hline (v : ℤ × ℤ) (hv : v ∈ Y) :
      (d : ℤ) * (v.2 - p.2) = m * (v.1 - p.1) := by
    have hz : (v.2 : ℝ) - (p.2 : ℝ) = a * ((v.1 : ℝ) - (p.1 : ℝ)) := by
      linarith only [hgraph p hp, hgraph v hv]
    have hr : (d : ℝ) * ((v.2 : ℝ) - (p.2 : ℝ)) = (m : ℝ) * ((v.1 : ℝ) - (p.1 : ℝ)) := by
      rw [hz, ← mul_assoc, mul_comm (d : ℝ) a, ham]
    exact_mod_cast hr
  have hcop' : IsCoprime (d : ℤ) m := Int.isCoprime_iff_gcd_eq_one.mpr (by
    simpa [Int.gcd, Nat.Coprime] using hcop.symm)
  obtain ⟨A, B, hAB⟩ := hcop'
  let k (v : ℤ × ℤ) := A * (v.1 - p.1) + B * (v.2 - p.2)
  have hkx (v : ℤ × ℤ) (hv : v ∈ Y) :
      (d : ℤ) * k v = v.1 - p.1 := by
    dsimp [k]
    linear_combination (v.1 - p.1) * hAB + B * hline v hv
  have hky (v : ℤ × ℤ) (hv : v ∈ Y) :
      m * k v = v.2 - p.2 := by
    dsimp [k]
    linear_combination (v.2 - p.2) * hAB - A * hline v hv
  have hki : Set.InjOn k (Y : Set (ℤ × ℤ)) := by
    intro u hu v hv he
    apply hinj hu hv
    have h := hkx u hu
    rw [he, hkx v hv] at h
    omega
  let K := Y.image k
  have hKn : K.Nonempty := ⟨k p, mem_image_of_mem k hp⟩
  let lo := K.min' hKn
  let hi := K.max' hKn
  have hlo : lo ∈ K := K.min'_mem hKn
  have hhi : hi ∈ K := K.max'_mem hKn
  have hKsub : K ⊆ Finset.Icc lo hi := fun z hz =>
    Finset.mem_Icc.mpr ⟨K.min'_le z hz, K.le_max' z hz⟩
  have hspanN := Finset.card_le_card hKsub
  rw [Int.card_Icc, show K.card = Y.card from Finset.card_image_of_injOn hki] at hspanN
  have hwidth : 0 ≤ hi + 1 - lo := by
    have hh : lo ≤ hi := K.min'_le _ hhi
    omega
  have hspanZ : (Y.card : ℤ) ≤ hi + 1 - lo := by
    exact (Int.toNat_of_nonneg hwidth) ▸ (Int.ofNat_le.mpr hspanN)
  have hspanR : (Y.card : ℝ) ≤ (hi : ℝ) + 1 - (lo : ℝ) := by exact_mod_cast hspanZ
  let span : ℝ := (hi : ℝ) - (lo : ℝ)
  have hY2 : (2 : ℝ) ≤ Y.card := by exact_mod_cast hn
  have hhalf : (Y.card : ℝ) / 2 ≤ span := by dsimp [span]; linarith
  have hspan0 : 0 ≤ span := by linarith
  obtain ⟨u, hu, hku⟩ := Finset.mem_image.mp hlo
  obtain ⟨v, hv, hkv⟩ := Finset.mem_image.mp hhi
  have hdx : (d : ℝ) * span = (v.1 : ℝ) - (u.1 : ℝ) := by
    have hZ : (d : ℤ) * (hi - lo) = v.1 - u.1 := by
      rw [← hku, ← hkv]
      linarith only [hkx u hu, hkx v hv]
    dsimp [span]
    exact_mod_cast hZ
  have hmy : (m : ℝ) * span = (v.2 : ℝ) - (u.2 : ℝ) := by
    have hZ : m * (hi - lo) = v.2 - u.2 := by
      rw [← hku, ← hkv]
      linarith only [hky u hu, hky v hv]
    dsimp [span]
    exact_mod_cast hZ
  have hdu : (d : ℝ) * span ≤ S := by
    rw [hdx]
    linarith only [(hbox u hu).1, (hbox v hv).2.1]
  have hmu : |(m : ℝ)| * span ≤ S := by
    rw [← abs_of_nonneg hspan0, ← abs_mul, hmy]
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · linarith only [(hbox u hu).2.2.1, (hbox v hv).2.2.2]
    · linarith only [(hbox v hv).2.2.1, (hbox u hu).2.2.2]
  have hcard_pos : 0 < (Y.card : ℝ) := by linarith
  have hdb : (d : ℝ) ≤ 2 * S / (Y.card : ℝ) := by
    refine (le_div_iff₀ hcard_pos).mpr ?_
    linarith only [mul_le_mul_of_nonneg_left hhalf hdR.le, hdu]
  have hmb : |(m : ℝ)| ≤ 2 * S / (Y.card : ℝ) := by
    refine (le_div_iff₀ hcard_pos).mpr ?_
    linarith only [mul_le_mul_of_nonneg_left hhalf (abs_nonneg (m : ℝ)), hmu]
  refine ⟨d, m, c, Y, hd, hcop, fun _ hv => hv, hY, ?_, hdb, hmb, ?_⟩
  · intro v hv
    dsimp [c]
    linarith only [hline v hv]
  · have hp0 := hbox p hp
    have hS0 : 0 ≤ S := hp0.1.trans hp0.2.1
    calc
      |(c : ℝ)| = |(d : ℝ) * (p.2 : ℝ) - (m : ℝ) * (p.1 : ℝ)| := by push_cast [c]; rfl
      _ ≤ |(d : ℝ) * (p.2 : ℝ)| + |(m : ℝ) * (p.1 : ℝ)| := abs_sub _ _
      _ = (d : ℝ) * (p.2 : ℝ) + |(m : ℝ)| * (p.1 : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hdR.le, abs_of_nonneg hp0.2.2.1,
          abs_of_nonneg hp0.1]
      _ ≤ (2 * S / (Y.card : ℝ)) * S + (2 * S / (Y.card : ℝ)) * S :=
        add_le_add (mul_le_mul hdb hp0.2.2.2 hp0.2.2.1 (by positivity))
          (mul_le_mul hmb hp0.2.1 hp0.1 (by positivity))
      _ = 4 * S ^ 2 / (Y.card : ℝ) := by ring

private noncomputable def latticeCast (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

private lemma latticeCast_injective : Function.Injective latticeCast := by
  intro p q h
  apply Prod.ext
  · have hx : (p.1 : ℝ) = (q.1 : ℝ) := congrArg Prod.fst h
    exact_mod_cast hx
  · have hy : (p.2 : ℝ) = (q.2 : ℝ) := congrArg Prod.snd h
    exact_mod_cast hy

private lemma latticeCast_zero : latticeCast 0 = 0 := by
  ext <;> simp [latticeCast]

private lemma latticeCast_sub (p q : ℤ × ℤ) :
    latticeCast (p - q) = latticeCast p - latticeCast q := by
  ext <;> simp [latticeCast]

private lemma rich_of_linear {F : Curve} {X : Finset (ℤ × ℤ)} {S M : ℝ}
    (hF : F ≠ 0) (hdeg : F.totalDegree ≤ 1) (hM : 1 ≤ M) (hcard : M < (X.card : ℝ))
    (hbox : ∀ v ∈ X, InSquare S v) (hinj : Set.InjOn Prod.fst (X : Set (ℤ × ℤ)))
    (hvan : ∀ v ∈ X, value F (latticeCast v) = 0) : Rich S M X := by
  obtain ⟨a, b, c, rfl⟩ := eq_affine_of_degree_le_one F hdeg
  have hn : 1 < X.card := by exact_mod_cast hM.trans_lt hcard
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hn
  have hroot (v : ℤ × ℤ) (hv : v ∈ X) :
      a * (v.1 : ℝ) + b * (v.2 : ℝ) + c = 0 := by
    simpa only [value_affine, latticeCast] using hvan v hv
  have hb : b ≠ 0 := by
    intro hb
    have hp' := hroot p hp
    have hq' := hroot q hq
    have hne : (p.1 : ℝ) - (q.1 : ℝ) ≠ 0 := by
      refine sub_ne_zero.mpr ?_
      intro h
      exact hpq (hinj hp hq (by exact_mod_cast h))
    have ha : a = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_right hne
      rw [hb] at hp' hq'
      linarith only [hp', hq']
    have hc : c = 0 := by simpa [ha, hb] using hp'
    exact hF (by simp [affine, ha, hb, hc])
  apply normalize_line (a := -a / b) (b := -c / b) hM hcard hbox hinj
  intro v hv
  rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hb]
  linarith only [hroot v hv]


private def band (T : ℕ) (i : ℤ) : Set ℝ :=
  Set.Icc ((i : ℝ) * (T : ℝ)) (((i : ℝ) + 1) * (T : ℝ))

private def cell (T : ℕ) (i : ℤ × ℤ) : Set (ℝ × ℝ) :=
  band T i.1 ×ˢ band T i.2

private noncomputable def gridIndex (T : ℕ) (p : ℝ × ℝ) : ℤ × ℤ :=
  (⌊p.1 / (T : ℝ)⌋, ⌊p.2 / (T : ℝ)⌋)

private lemma mem_band_floor {T : ℕ} (hT : (0 : ℝ) < T) (x : ℝ) :
    x ∈ band T ⌊x / (T : ℝ)⌋ :=
  ⟨(le_div_iff₀ hT).mp (Int.floor_le _), ((div_lt_iff₀ hT).mp (Int.lt_floor_add_one _)).le⟩

private lemma mem_cell_gridIndex {T : ℕ} (hT : (0 : ℝ) < T) (p : ℝ × ℝ) :
    p ∈ cell T (gridIndex T p) :=
  ⟨mem_band_floor hT p.1, mem_band_floor hT p.2⟩

private lemma band_index_bounds {T : ℕ} (hT : (0 : ℝ) < T) {x : ℝ} {i : ℤ}
    (hx : x ∈ band T i) : i ∈ Finset.Icc (⌊x / (T : ℝ)⌋ - 1) ⌊x / (T : ℝ)⌋ := by
  refine Finset.mem_Icc.mpr ⟨?_, Int.le_floor.mpr ((le_div_iff₀ hT).mpr hx.1)⟩
  have hh : ((⌊x / (T : ℝ)⌋ : ℤ) : ℝ) ≤ (i : ℝ) + 1 :=
    (Int.floor_le _).trans ((div_le_iff₀ hT).mpr hx.2)
  have hz : ⌊x / (T : ℝ)⌋ ≤ i + 1 := by exact_mod_cast hh
  omega

private lemma abs_sub_le_band {T : ℕ} {i : ℤ} {x y : ℝ}
    (hx : x ∈ band T i) (hy : y ∈ band T i) : |x - y| ≤ (T : ℝ) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · linarith only [hx.2, hy.1]
  · linarith only [hy.2, hx.1]

/-- Each occupied cell contains a zero on the grid boundary or a zero of the horizontal
partial derivative. A point can belong to at most four closed cells. -/
private lemma occupied_cells_bound {F : Curve} (hF : Irreducible F)
    (hdeg : 1 < F.totalDegree) {p₀ : ℝ × ℝ} (hp₀ : value F p₀ = 0)
    {T : ℕ} (hT : (0 : ℝ) < T) {N : ℤ} (hN : 0 ≤ N)
    (E : Finset (ℤ × ℤ)) (hE : E ⊆ (Finset.Icc 0 N ×ˢ Finset.Icc 0 N))
    (hroot : ∀ i ∈ E, ∃ p ∈ cell T i, value F p = 0) :
    E.card ≤ 4 * (2 * (N.toNat + 2) * F.totalDegree + F.totalDegree ^ 2) := by
  have hw (i : {i // i ∈ E}) : ∃ p ∈ cell T i.1, value F p = 0 ∧
      (p.1 = (i.1.1 : ℝ) * T ∨ p.1 = ((i.1.1 : ℝ) + 1) * T ∨
       p.2 = (i.1.2 : ℝ) * T ∨ p.2 = ((i.1.2 : ℝ) + 1) * T ∨ value (pderiv 0 F) p = 0) :=
    rectangle_point F _ _ _ _ (hroot i.1 i.2)
  choose f hf using hw
  let P := E.attach.image f
  let B := Finset.Icc (0 : ℤ) (N + 1)
  let V (i : ℤ) := P.filter (fun p => p.1 = (i : ℝ) * T)
  let H (i : ℤ) := P.filter (fun p => p.2 = (i : ℝ) * T)
  let C₀ := P.filter (fun p => value (pderiv 0 F) p = 0)
  have hP (p : ℝ × ℝ) (hp : p ∈ P) : value F p = 0 := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact (hf i).2.1
  have hB (i : ℤ) (hi : i ∈ Finset.Icc (0 : ℤ) N) : i ∈ B ∧ i + 1 ∈ B := by
    obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hi
    exact ⟨Finset.mem_Icc.mpr ⟨hl, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hPsub : P ⊆ (B.biUnion V ∪ B.biUnion H) ∪ C₀ := by
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp (hE i.2)
    rcases (hf i).2.2 with he | he | he | he | he
    · exact mem_union_left _ (mem_union_left _
        (mem_biUnion.mpr ⟨i.1.1, (hB _ hi).1, mem_filter.mpr ⟨hp, he⟩⟩))
    · exact mem_union_left _ (mem_union_left _
        (mem_biUnion.mpr ⟨i.1.1 + 1, (hB _ hi).2, mem_filter.mpr ⟨hp, by push_cast; exact he⟩⟩))
    · exact mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨i.1.2, (hB _ hj).1, mem_filter.mpr ⟨hp, he⟩⟩))
    · exact mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨i.1.2 + 1, (hB _ hj).2, mem_filter.mpr ⟨hp, by push_cast; exact he⟩⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hp, he⟩)
  have hV (i : ℤ) : (V i).card ≤ F.totalDegree := by
    refine card_on_affine hF hdeg (a := 1) (b := 0) (c := -((i : ℝ) * T))
      (Or.inl one_ne_zero) _ ?_
    intro p hp
    obtain ⟨hmem, he⟩ := mem_filter.mp hp
    exact ⟨hP p hmem, by simp [he]⟩
  have hH (i : ℤ) : (H i).card ≤ F.totalDegree := by
    refine card_on_affine hF hdeg (a := 0) (b := 1) (c := -((i : ℝ) * T))
      (Or.inr one_ne_zero) _ ?_
    intro p hp
    obtain ⟨hmem, he⟩ := mem_filter.mp hp
    exact ⟨hP p hmem, by simp [he]⟩
  have hGdeg := pderiv_degree_lt (by omega : 0 < F.totalDegree)
  have hnd := not_dvd_of_degree_lt (pderiv_ne_zero hF hdeg hp₀) hGdeg
  have hC₀ : C₀.card ≤ F.totalDegree ^ 2 := by
    refine (bezout_irreducible hF hnd C₀ (fun p hp => ?_)).trans ?_
    · obtain ⟨hmem, hz⟩ := mem_filter.mp hp
      exact ⟨hP p hmem, hz⟩
    · rw [pow_two]
      exact Nat.mul_le_mul_left _ hGdeg.le
  have hBC : B.card = N.toNat + 2 := by
    rw [Int.card_Icc]
    omega
  have hunion (L : ℤ → Finset (ℝ × ℝ)) (hL : ∀ i, (L i).card ≤ F.totalDegree) :
      (B.biUnion L).card ≤ (N.toNat + 2) * F.totalDegree := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      ∑ i ∈ B, (L i).card ≤ ∑ _i ∈ B, F.totalDegree := Finset.sum_le_sum fun i _ => hL i
      _ = (N.toNat + 2) * F.totalDegree := by simp [hBC]
  have hPL : P.card ≤ 2 * (N.toNat + 2) * F.totalDegree + F.totalDegree ^ 2 := by
    have hu := (Finset.card_le_card hPsub).trans (Finset.card_union_le _ _)
    have hu' := Finset.card_union_le (B.biUnion V) (B.biUnion H)
    have hV' := hunion V hV
    have hH' := hunion H hH
    linarith only [hu, hu', hV', hH', hC₀]
  have hEfib (p : ℝ × ℝ) : (E.attach.filter (fun i => f i = p)).card ≤ 4 := by
    let I (x : ℝ) := Finset.Icc (⌊x / (T : ℝ)⌋ - 1) ⌊x / (T : ℝ)⌋
    have hI (x : ℝ) : (I x).card = 2 := by
      dsimp only [I]
      rw [Int.card_Icc]
      omega
    have hcard := Finset.card_le_card_of_injOn
      (s := E.attach.filter (fun i => f i = p)) (t := I p.1 ×ˢ I p.2)
      Subtype.val (by
        intro i hi
        have hfp := (mem_filter.mp hi).2
        have hm := (hf i).1
        rw [hfp] at hm
        exact Finset.mem_product.mpr ⟨band_index_bounds hT hm.1, band_index_bounds hT hm.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
    simpa [hI] using hcard
  have hEP : E.card ≤ 4 * P.card := by
    have he := Finset.card_eq_sum_card_fiberwise (s := E.attach) (t := P) (f := f)
      (fun i hi => mem_image_of_mem f hi)
    rw [Finset.card_attach] at he
    calc
      E.card = ∑ p ∈ P, (E.attach.filter (fun i => f i = p)).card := he
      _ ≤ ∑ _p ∈ P, 4 := Finset.sum_le_sum fun p _ => hEfib p
      _ = 4 * P.card := by simp [Nat.mul_comm]
  exact hEP.trans (Nat.mul_le_mul_left _ hPL)

/-- Within each occupied cell, compare each lattice point to a representative. A fixed
nonzero displacement occurs at most `deg F ^ 2` times, by the translate of the curve. -/
private lemma lattice_count_grid {F : Curve} (hF : Irreducible F)
    (hdeg : 1 < F.totalDegree) {p₀ : ℝ × ℝ} (hp₀ : value F p₀ = 0)
    {T : ℕ} (hT : (0 : ℝ) < T) {N : ℤ} (hN : 0 ≤ N)
    (X : Finset (ℤ × ℤ))
    (hidx : ∀ p ∈ X, gridIndex T (latticeCast p) ∈ (Finset.Icc 0 N ×ˢ Finset.Icc 0 N))
    (hroot : ∀ p ∈ X, value F (latticeCast p) = 0) :
    X.card ≤ 4 * (2 * (N.toNat + 2) * F.totalDegree + F.totalDegree ^ 2) +
      (2 * T + 1) ^ 2 * F.totalDegree ^ 2 := by
  let idx (p : ℤ × ℤ) := gridIndex T (latticeCast p)
  let E := X.image idx
  have hE : E ⊆ (Finset.Icc 0 N ×ˢ Finset.Icc 0 N) := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    exact hidx p hp
  have hEc := occupied_cells_bound hF hdeg hp₀ hT hN E hE (by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    exact ⟨latticeCast p, mem_cell_gridIndex hT _, hroot p hp⟩)
  let rep (i : ℤ × ℤ) := if hi : i ∈ E then (mem_image.mp hi).choose else 0
  have hrep (i : ℤ × ℤ) (hi : i ∈ E) : rep i ∈ X ∧ idx (rep i) = i := by
    simpa only [rep, dif_pos hi] using (mem_image.mp hi).choose_spec
  let Δ (p : ℤ × ℤ) := p - rep (idx p)
  let J := Finset.Icc (-(T : ℤ)) (T : ℤ)
  let A := J ×ˢ J
  have hAmap : Set.MapsTo Δ (X : Set (ℤ × ℤ)) (A : Set (ℤ × ℤ)) := by
    intro p hp
    have hq := (hrep (idx p) (mem_image_of_mem idx hp)).2
    have hp' : latticeCast p ∈ cell T (idx p) := mem_cell_gridIndex hT _
    have hq' : latticeCast (rep (idx p)) ∈ cell T (idx p) := by
      have hh := mem_cell_gridIndex hT (latticeCast (rep (idx p)))
      change latticeCast (rep (idx p)) ∈ cell T (idx (rep (idx p))) at hh
      rwa [hq] at hh
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_Icc.mpr
      have hh := abs_le.mp (abs_sub_le_band hp'.1 hq'.1)
      change -((T : ℝ)) ≤ (p.1 : ℝ) - ((rep (idx p)).1 : ℝ) ∧
        (p.1 : ℝ) - ((rep (idx p)).1 : ℝ) ≤ (T : ℝ) at hh
      exact_mod_cast hh
    · apply Finset.mem_Icc.mpr
      have hh := abs_le.mp (abs_sub_le_band hp'.2 hq'.2)
      change -((T : ℝ)) ≤ (p.2 : ℝ) - ((rep (idx p)).2 : ℝ) ∧
        (p.2 : ℝ) - ((rep (idx p)).2 : ℝ) ≤ (T : ℝ) at hh
      exact_mod_cast hh
  have hzero : (X.filter (fun p => Δ p = 0)).card ≤ E.card := by
    refine Finset.card_le_card_of_injOn idx (fun _ hp => mem_image_of_mem idx (mem_filter.mp hp).1) ?_
    intro p hp q hq he
    calc
      p = rep (idx p) := sub_eq_zero.mp (mem_filter.mp hp).2
      _ = rep (idx q) := congrArg rep he
      _ = q := (sub_eq_zero.mp (mem_filter.mp hq).2).symm
  have hnonzero (v : ℤ × ℤ) (hv : v ≠ 0) :
      (X.filter (fun p => Δ p = v)).card ≤ F.totalDegree ^ 2 := by
    let U := X.filter (fun p => Δ p = v)
    have hv' : -latticeCast v ≠ 0 := by
      intro hz
      exact hv (latticeCast_injective (by rw [latticeCast_zero]; exact neg_eq_zero.mp hz))
    have hnd := translate_not_dvd hF hdeg hp₀ hv'
    have hB := bezout_irreducible hF hnd (U.image latticeCast) (by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      obtain ⟨hqX, hqv⟩ := mem_filter.mp hq
      refine ⟨hroot q hqX, ?_⟩
      rw [value_translate, ← sub_eq_add_neg, ← latticeCast_sub]
      change q - rep (idx q) = v at hqv
      rw [← hqv, sub_sub_cancel]
      exact hroot _ (hrep (idx q) (mem_image_of_mem idx hqX)).1)
    rw [Finset.card_image_of_injective _ latticeCast_injective] at hB
    rw [pow_two]
    exact hB.trans (Nat.mul_le_mul_left _ (translate_degree _ _))
  have hsum : X.card ≤ E.card + A.card * F.totalDegree ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise hAmap]
    calc
      ∑ v ∈ A, (X.filter (fun p => Δ p = v)).card ≤
          ∑ v ∈ A, ((if v = 0 then E.card else 0) + F.totalDegree ^ 2) := by
        apply Finset.sum_le_sum
        intro v _
        split_ifs with hv
        · subst v
          exact hzero.trans (Nat.le_add_right _ _)
        · simpa using hnonzero v hv
      _ ≤ E.card + A.card * F.totalDegree ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, Nat.nsmul_eq_mul]
        split_ifs <;> omega
  have hJ : J.card = 2 * T + 1 := by
    dsimp only [J]
    rw [Int.card_Icc]
    omega
  rw [show A.card = (2 * T + 1) ^ 2 by simp [A, hJ, pow_two]] at hsum
  exact hsum.trans (Nat.add_le_add_right hEc _)


/-- A grid of side length about `S ^ (1/3)` bounds the contribution of a nonlinear
irreducible factor. -/
private lemma nonlinear_lattice_bound {F : Curve} (hF : Irreducible F)
    (hdeg : 1 < F.totalDegree) {S : ℝ} (hS : 0 ≤ S) (X : Finset (ℤ × ℤ))
    (hbox : ∀ p ∈ X, InSquare S p) (hvan : ∀ p ∈ X, value F (latticeCast p) = 0) :
    (X.card : ℝ) ≤ 40 * (F.totalDegree : ℝ) ^ 2 * (1 + S ^ ((2 : ℝ) / 3)) := by
  rcases X.eq_empty_or_nonempty with hX | ⟨p₀, hp₀⟩
  · simp only [hX, Finset.card_empty, Nat.cast_zero]
    positivity
  let r := S ^ ((1 : ℝ) / 3)
  have hr : 0 ≤ r := Real.rpow_nonneg hS _
  have hr3 : r ^ 3 = S := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
    norm_num
  have hr2 : r ^ 2 = S ^ ((2 : ℝ) / 3) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
    norm_num
  let T := ⌊r⌋₊ + 1
  have hTr : r < (T : ℝ) := by simpa [T] using Nat.lt_floor_add_one r
  have hT : (0 : ℝ) < T := hr.trans_lt hTr
  have hTle : (T : ℝ) ≤ r + 1 := by
    simpa [T] using add_le_add_right (Nat.floor_le hr) (1 : ℝ)
  let N := ⌊S / (T : ℝ)⌋
  have hSN : 0 ≤ S / (T : ℝ) := div_nonneg hS hT.le
  have hN0 : 0 ≤ N := Int.floor_nonneg.mpr hSN
  have hN : (N.toNat : ℝ) ≤ r ^ 2 := by
    have hc : (N.toNat : ℝ) = (N : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hN0
    rw [hc]
    refine (Int.floor_le _).trans ((div_le_iff₀ hT).mpr ?_)
    calc S = r ^ 2 * r := by rw [← hr3]; ring
      _ ≤ r ^ 2 * (T : ℝ) := mul_le_mul_of_nonneg_left hTr.le (sq_nonneg r)
  have hindex (x : ℝ) (hx : 0 ≤ x) (hxs : x ≤ S) :
      ⌊x / (T : ℝ)⌋ ∈ Finset.Icc 0 N := by
    refine Finset.mem_Icc.mpr ⟨Int.floor_nonneg.mpr (div_nonneg hx hT.le), ?_⟩
    exact Int.floor_le_floor (div_le_div_of_nonneg_right hxs hT.le)
  have hgrid := lattice_count_grid hF hdeg (hvan p₀ hp₀) hT hN0 X (by
    intro p hp
    obtain ⟨hx, hx', hy, hy'⟩ := hbox p hp
    exact Finset.mem_product.mpr ⟨hindex _ hx hx', hindex _ hy hy'⟩) hvan
  have hT2 : (2 * (T : ℝ) + 1) ^ 2 ≤ 8 * r ^ 2 + 18 := by
    calc
      (2 * (T : ℝ) + 1) ^ 2 ≤ (2 * r + 3) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hTle]) 2
      _ ≤ 8 * r ^ 2 + 18 := by nlinarith only [sq_nonneg (2 * r - 3)]
  let d : ℝ := F.totalDegree
  have hd : 1 ≤ d := by
    dsimp [d]
    exact_mod_cast hdeg.le
  have hd2 : d ≤ d ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hd (by linarith only [hd] : 0 ≤ d)
    linarith only [h, show d ^ 2 = d * d by ring]
  rw [← hr2]
  calc
    (X.card : ℝ) ≤ 4 * (2 * ((N.toNat : ℝ) + 2) * d + d ^ 2) +
        (2 * (T : ℝ) + 1) ^ 2 * d ^ 2 := by
      dsimp only [d]
      exact_mod_cast hgrid
    _ ≤ 4 * (2 * (r ^ 2 + 2) * d ^ 2 + d ^ 2) + (8 * r ^ 2 + 18) * d ^ 2 := by
      have hA : 2 * ((N.toNat : ℝ) + 2) * d ≤ 2 * (r ^ 2 + 2) * d ^ 2 := by
        gcongr
      gcongr
    _ ≤ 40 * d ^ 2 * (1 + r ^ 2) := by
      nlinarith only [sq_nonneg d, mul_nonneg (sq_nonneg d) (sq_nonneg r)]

private lemma curve_bound_of_no_rich (S M : ℝ) (hS : 0 ≤ S) (hM : 1 ≤ M)
    (F : Curve) (hF : F ≠ 0) (X : Finset (ℤ × ℤ))
    (hbox : ∀ p ∈ X, InSquare S p) (hinj : Set.InjOn Prod.fst (X : Set (ℤ × ℤ)))
    (hvan : ∀ p ∈ X, value F (latticeCast p) = 0) (hnot : ¬ Rich S M X) :
    (X.card : ℝ) ≤ 40 * (F.totalDegree : ℝ) ^ 2 * (1 + S ^ ((2 : ℝ) / 3)) +
      (F.totalDegree : ℝ) * M := by
  let W := 1 + S ^ ((2 : ℝ) / 3)
  have hW : 0 ≤ W := by
    have := Real.rpow_nonneg hS ((2 : ℝ) / 3)
    dsimp [W]
    linarith
  change (X.card : ℝ) ≤ 40 * (F.totalDegree : ℝ) ^ 2 * W + (F.totalDegree : ℝ) * M
  induction F using WfDvdMonoid.induction_on_irreducible generalizing X with
  | zero => exact (hF rfl).elim
  | unit u hu =>
    have hX : X = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact (hu.map (MvPolynomial.eval ![(p.1 : ℝ), (p.2 : ℝ)])).ne_zero (hvan p hp)
    simp only [hX, Finset.card_empty, Nat.cast_zero]
    have hM0 : 0 ≤ M := by linarith
    positivity
  | mul F G hFn hGi ih =>
    let Y := X.filter (fun p => value G (latticeCast p) = 0)
    let Z := X.filter (fun p => ¬ value G (latticeCast p) = 0)
    have hYsub : Y ⊆ X := Finset.filter_subset _ _
    have hZsub : Z ⊆ X := Finset.filter_subset _ _
    have hYvan : ∀ p ∈ Y, value G (latticeCast p) = 0 := fun p hp => (mem_filter.mp hp).2
    have hZvan : ∀ p ∈ Z, value F (latticeCast p) = 0 := by
      intro p hp
      have hh := hvan p (hZsub hp)
      rw [value, map_mul] at hh
      exact (mul_eq_zero.mp hh).resolve_left (mem_filter.mp hp).2
    have hYn : ¬ Rich S M Y := fun h => hnot (h.mono hYsub)
    have hZn : ¬ Rich S M Z := fun h => hnot (h.mono hZsub)
    have hYbox : ∀ p ∈ Y, InSquare S p := fun p hp => hbox p (hYsub hp)
    have hZbox : ∀ p ∈ Z, InSquare S p := fun p hp => hbox p (hZsub hp)
    have hYinj : Set.InjOn Prod.fst (Y : Set (ℤ × ℤ)) := hinj.mono hYsub
    have hZinj : Set.InjOn Prod.fst (Z : Set (ℤ × ℤ)) := hinj.mono hZsub
    have hZb := ih hFn Z hZbox hZinj hZvan hZn
    have hM₀ : 0 ≤ M := by linarith
    have hYb : (Y.card : ℝ) ≤ 40 * (G.totalDegree : ℝ) ^ 2 * W + (G.totalDegree : ℝ) * M := by
      by_cases hg : 1 < G.totalDegree
      · exact le_add_of_le_of_nonneg (nonlinear_lattice_bound hGi hg hS Y hYbox hYvan) (by positivity)
      · have hb : (Y.card : ℝ) ≤ M := by
          by_contra! hlt
          exact hYn (rich_of_linear hGi.ne_zero (le_of_not_gt hg) hM hlt hYbox hYinj hYvan)
        have hGpos : 0 < G.totalDegree := by
          by_contra! h
          have he := (totalDegree_eq_zero_iff_eq_C (p := G)).mp (by omega)
          have hc : coeff 0 G ≠ 0 := by
            intro hz
            exact hGi.ne_zero (by rw [he, hz, map_zero])
          exact hGi.not_isUnit (isUnit_iff_totalDegree_of_isReduced.mpr
            ⟨isUnit_iff_ne_zero.mpr hc, by omega⟩)
        have hd : (1 : ℝ) ≤ G.totalDegree := by exact_mod_cast hGpos
        calc
          (Y.card : ℝ) ≤ M := hb
          _ ≤ (G.totalDegree : ℝ) * M := by
            simpa using mul_le_mul_of_nonneg_right hd hM₀
          _ ≤ _ := le_add_of_nonneg_left (by positivity)
    have hXc : (X.card : ℝ) = (Y.card : ℝ) + (Z.card : ℝ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not
        (s := X) (fun p => value G (latticeCast p) = 0)).symm
    rw [hXc, MvPolynomial.totalDegree_mul_of_isDomain hGi.ne_zero hFn, Nat.cast_add]
    refine (add_le_add hYb hZb).trans ?_
    have hprod : 0 ≤ (G.totalDegree : ℝ) * (F.totalDegree : ℝ) * W := by positivity
    nlinarith only [hprod]


end OMA.RichLine

open OMA.RichLine in
theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro P D S M X hP hdeg hS hM hbox hvan hinj hcard
  change Rich S M X
  by_contra hnot
  let f := Int.castRingHom ℝ
  let F : Curve := MvPolynomial.map f P
  have hf : Function.Injective f := Int.cast_injective
  have hF : F ≠ 0 := by
    intro hz
    exact hP (MvPolynomial.map_injective f hf (by simpa only [map_zero] using hz))
  have hFD : F.totalDegree ≤ D := by
    change (MvPolynomial.map f P).totalDegree ≤ D
    rw [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective P hf]
    exact hdeg
  have hreal (p : ℤ × ℤ) (hp : p ∈ X) : value F (latticeCast p) = 0 := by
    have hc := congrArg f (hvan p hp)
    rw [MvPolynomial.map_eval, map_zero] at hc
    have he : f ∘ ![p.1, p.2] = ![(p.1 : ℝ), (p.2 : ℝ)] := by
      funext i
      fin_cases i <;> rfl
    rw [he] at hc
    exact hc
  have hbound := curve_bound_of_no_rich S M hS hM F hF X hbox hinj hreal hnot
  have hD : (F.totalDegree : ℝ) ≤ (D : ℝ) := by exact_mod_cast hFD
  have hD4 : (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 4 := by
    rcases Nat.eq_zero_or_pos D with hz | hp
    · simp [hz]
    · have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hp
      exact pow_le_pow_right₀ hD1 (by decide)
  have hW : 0 ≤ 1 + S ^ ((2 : ℝ) / 3) := by positivity
  have hM0 : 0 ≤ M := by linarith
  have h1 : 40 * (F.totalDegree : ℝ) ^ 2 ≤ 182 * (D : ℝ) ^ 4 := by
    have h2 := (pow_le_pow_left₀ (Nat.cast_nonneg F.totalDegree) hD 2).trans hD4
    nlinarith only [h2, pow_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D) 4]
  have hcomp := add_le_add (mul_le_mul_of_nonneg_right h1 hW)
    (mul_le_mul_of_nonneg_right hD hM0)
  exact (not_lt_of_ge (hbound.trans hcomp)) hcard
