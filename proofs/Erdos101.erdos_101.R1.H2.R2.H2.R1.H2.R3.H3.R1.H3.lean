import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R3_H3_R1
import Mathlib

/-!
Proof of `Erdos101.erdos_101.R1.H2.R2.H2.R1.H2.R3.H3.R1.H3` (complex-reducible real-zero bound).

Take an irreducible complex factor `g = a + i b` of an irreducible `G ∈ ℝ[X, Y]` that splits over
the complex numbers. The factor `g` is not associated to its conjugate, so `a ^ 2 + b ^ 2` divides
`G` and is therefore associated to it. Real zeros of `G` are then common zeros of the coprime
polynomials `a` and `b`, and the affine Bezout bound (proved here through a generic linear shear,
Gauss's lemma over `FractionRing ℝ[X]` and the Sylvester resultant) applies.
-/

namespace OMA.Proof_Erdos101_R3H3_R1_H3

open MvPolynomial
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

private lemma totalDegree_shear_le {K : Type*} [Field K] (c : K) (G : MvPolynomial (Fin 2) K) :
    (shearAlgEquiv c G).totalDegree ≤ G.totalDegree := by
  let f : Fin 2 → MvPolynomial (Fin 2) K := ![X (0 : Fin 2), X (1 : Fin 2) + C c * X (0 : Fin 2)]
  have hf : ∀ i, (f i).totalDegree ≤ 1 := by
    intro i; fin_cases i
    · simp [f]
    · change (X (1 : Fin 2) + C c * X (0 : Fin 2) : MvPolynomial (Fin 2) K).totalDegree ≤ 1
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  change (MvPolynomial.aeval f G).totalDegree ≤ G.totalDegree
  conv_lhs => rw [G.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro d hd
  rw [MvPolynomial.aeval_monomial]
  have h1 : ((algebraMap K (MvPolynomial (Fin 2) K)) (coeff d G) * d.prod fun i e => f i ^ e).totalDegree
      ≤ (d.prod fun i e => f i ^ e).totalDegree := by
    have hc : (algebraMap K (MvPolynomial (Fin 2) K) (coeff d G)).totalDegree = 0 := by
      simp [MvPolynomial.algebraMap_eq]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  refine h1.trans ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  have hp0 : (f 0 ^ d 0).totalDegree ≤ d 0 :=
    (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left (d 0) (hf 0)).trans_eq (Nat.mul_one _))
  have hp1 : (f 1 ^ d 1).totalDegree ≤ d 1 :=
    (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left (d 1) (hf 1)).trans_eq (Nat.mul_one _))
  refine ((MvPolynomial.totalDegree_mul _ _).trans (add_le_add hp0 hp1)).trans ?_
  rw [totalDegree_eq_sup_fin2]
  exact Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 0 + e 1) hd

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

private lemma plane_bound (G1 G2 : MvPolynomial (Fin 2) ℝ) (h1 : G1 ≠ 0) (h2 : G2 ≠ 0)
    (hcop : ∀ H : MvPolynomial (Fin 2) ℝ, H ∣ G1 → H ∣ G2 → IsUnit H)
    (T : Finset (EuclideanSpace ℝ (Fin 2)))
    (hT : ∀ p ∈ T, MvPolynomial.eval (fun i => p i) G1 = 0 ∧
      MvPolynomial.eval (fun i => p i) G2 = 0) :
    T.card ≤ G1.totalDegree * G2.totalDegree := by
  let toPair : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun p => (p 0, p 1)
  have hinj : Function.Injective toPair := by
    intro p q hpq
    ext i; fin_cases i
    · exact congrArg Prod.fst hpq
    · exact congrArg Prod.snd hpq
  have hcard := affine_bezout_field G1 G2 h1 h2 hcop (T.image toPair) (by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      have hfun : ![p 0, p 1] = (fun i : Fin 2 => p i) := by
        ext i; fin_cases i <;> rfl
      rw [hfun]
      exact hT p hp)
  rwa [Finset.card_image_of_injective _ hinj] at hcard

private noncomputable def reP (g : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℝ :=
  ∑ n ∈ g.support, monomial n (MvPolynomial.coeff n g).re

private noncomputable def imP (g : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℝ :=
  ∑ n ∈ g.support, monomial n (MvPolynomial.coeff n g).im

private lemma coeff_reP (g : MvPolynomial (Fin 2) ℂ) (n : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff n (reP g) = (MvPolynomial.coeff n g).re := by
  rw [reP, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq' g.support n (fun m => (MvPolynomial.coeff m g).re)]
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, Complex.zero_re]

private lemma coeff_imP (g : MvPolynomial (Fin 2) ℂ) (n : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff n (imP g) = (MvPolynomial.coeff n g).im := by
  rw [imP, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq' g.support n (fun m => (MvPolynomial.coeff m g).im)]
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, Complex.zero_im]

private lemma totalDegree_reP_le (g : MvPolynomial (Fin 2) ℂ) :
    (reP g).totalDegree ≤ g.totalDegree := by
  apply Finset.sup_mono
  intro n hn
  rw [MvPolynomial.mem_support_iff, coeff_reP] at hn
  rw [MvPolynomial.mem_support_iff]
  intro h
  exact hn (by rw [h, Complex.zero_re])

private lemma totalDegree_imP_le (g : MvPolynomial (Fin 2) ℂ) :
    (imP g).totalDegree ≤ g.totalDegree := by
  apply Finset.sup_mono
  intro n hn
  rw [MvPolynomial.mem_support_iff, coeff_imP] at hn
  rw [MvPolynomial.mem_support_iff]
  intro h
  exact hn (by rw [h, Complex.zero_im])

private lemma re_add_im_decomp (g : MvPolynomial (Fin 2) ℂ) :
    g = MvPolynomial.map (algebraMap ℝ ℂ) (reP g) +
      C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ) (imP g) := by
  ext n
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map, coeff_reP, coeff_imP, Complex.coe_algebraMap, mul_comm]
  exact (Complex.re_add_im _).symm

private lemma conj_map_real (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.map (starRingEnd ℂ) (MvPolynomial.map (algebraMap ℝ ℂ) P) =
      MvPolynomial.map (algebraMap ℝ ℂ) P := by
  have h : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ :=
    RingHom.ext fun r => Complex.conj_ofReal r
  rw [MvPolynomial.map_map, h]

private lemma dvd_of_map_dvd_map {P Q : MvPolynomial (Fin 2) ℝ}
    (h : MvPolynomial.map (algebraMap ℝ ℂ) P ∣ MvPolynomial.map (algebraMap ℝ ℂ) Q) : P ∣ Q := by
  obtain ⟨M, hM⟩ := h
  refine ⟨reP M, ?_⟩
  ext n
  have hc : (MvPolynomial.coeff n (MvPolynomial.map (algebraMap ℝ ℂ) Q)).re =
      (MvPolynomial.coeff n (MvPolynomial.map (algebraMap ℝ ℂ) P * M)).re := by rw [hM]
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_mul, Complex.re_sum] at hc
  rw [MvPolynomial.coeff_mul]
  refine (Complex.ofReal_re (MvPolynomial.coeff n Q)).symm.trans
    (hc.trans (Finset.sum_congr rfl fun x _ => ?_))
  rw [MvPolynomial.coeff_map, coeff_reP]
  exact Complex.re_ofReal_mul _ _

private lemma totalDegree_map_real (P : MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.map (algebraMap ℝ ℂ) P).totalDegree = P.totalDegree := by
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective P (algebraMap ℝ ℂ).injective]

private lemma totalDegree_pos_of_not_isUnit {p : MvPolynomial (Fin 2) ℂ} (hp : p ≠ 0)
    (hu : ¬ IsUnit p) : 1 ≤ p.totalDegree := by
  by_contra h
  have h0 : p.totalDegree = 0 := by omega
  have hC : p = C (MvPolynomial.coeff 0 p) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
  have hc0 : MvPolynomial.coeff 0 p ≠ 0 := by
    intro hc
    apply hp
    rw [hC, hc, map_zero]
  apply hu
  rw [hC]
  exact (isUnit_iff_ne_zero.mpr hc0).map C

/- A real polynomial associated over the complex numbers to a proper-degree factor of an
irreducible real polynomial cannot exist. -/
private lemma no_real_associate {G a : MvPolynomial (Fin 2) ℝ} {g : MvPolynomial (Fin 2) ℂ}
    (hG : Irreducible G) (hg : Irreducible g)
    (hgdvd : g ∣ MvPolynomial.map (algebraMap ℝ ℂ) G)
    (hdeg : a.totalDegree < G.totalDegree)
    (hass : Associated g (MvPolynomial.map (algebraMap ℝ ℂ) a)) : False := by
  have haG : a ∣ G := dvd_of_map_dvd_map (hass.symm.dvd.trans hgdvd)
  obtain ⟨q, hq⟩ := haG
  have hanu : ¬ IsUnit a := fun hau =>
    hg.not_isUnit (hass.symm.isUnit (hau.map (MvPolynomial.map (algebraMap ℝ ℂ))))
  have hqu : IsUnit q := (hG.isUnit_or_isUnit hq).resolve_left hanu
  have h : Associated a G := ⟨hqu.unit, by simpa using hq.symm⟩
  have := OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R3_H3_R1.totalDegree_eq_of_associated h
  omega

private lemma sum_sq_form (G : MvPolynomial (Fin 2) ℝ) (hG : Irreducible G)
    (hred : ¬ Irreducible (MvPolynomial.map (algebraMap ℝ ℂ) G)) :
    ∃ a b q : MvPolynomial (Fin 2) ℝ, a ≠ 0 ∧ b ≠ 0 ∧ a.totalDegree < G.totalDegree ∧
      b.totalDegree < G.totalDegree ∧ IsUnit q ∧ G = (a ^ 2 + b ^ 2) * q := by
  have hGpos : 1 ≤ G.totalDegree :=
    OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R3_H3_R1.totalDegree_pos_of_irreducible hG
  have hF0 : MvPolynomial.map (algebraMap ℝ ℂ) G ≠ 0 := by
    intro h
    exact hG.ne_zero (MvPolynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
      (by rw [h, map_zero]))
  have hFnu : ¬ IsUnit (MvPolynomial.map (algebraMap ℝ ℂ) G) := by
    intro h
    have h0 := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp h).2
    rw [totalDegree_map_real] at h0
    omega
  have hsplit : ∃ u v : MvPolynomial (Fin 2) ℂ,
      MvPolynomial.map (algebraMap ℝ ℂ) G = u * v ∧ ¬ IsUnit u ∧ ¬ IsUnit v := by
    by_contra h
    apply hred
    refine irreducible_iff.mpr ⟨hFnu, fun u v huv => ?_⟩
    by_cases hu : IsUnit u
    · exact Or.inl hu
    by_cases hv : IsUnit v
    · exact Or.inr hv
    exact absurd ⟨u, v, huv, hu, hv⟩ h
  obtain ⟨u, v, huv, hunu, hvnu⟩ := hsplit
  have hu0 : u ≠ 0 := by
    intro h
    exact hF0 (by rw [huv, h, zero_mul])
  obtain ⟨g, hg, hgu⟩ := WfDvdMonoid.exists_irreducible_factor hunu hu0
  obtain ⟨w, hw⟩ := hgu
  obtain ⟨h, hFgh, hhnu⟩ : ∃ h : MvPolynomial (Fin 2) ℂ,
      MvPolynomial.map (algebraMap ℝ ℂ) G = g * h ∧ ¬ IsUnit h := by
    refine ⟨w * v, by rw [huv, hw, mul_assoc], fun hh => ?_⟩
    exact hvnu (isUnit_of_dvd_unit (dvd_mul_left v w) hh)
  have hh0 : h ≠ 0 := by
    intro h0
    exact hF0 (by rw [hFgh, h0, mul_zero])
  have hgdeg : g.totalDegree < G.totalDegree := by
    have hsum : (MvPolynomial.map (algebraMap ℝ ℂ) G).totalDegree =
        g.totalDegree + h.totalDegree := by
      rw [hFgh]
      exact MvPolynomial.totalDegree_mul_of_isDomain hg.ne_zero hh0
    rw [totalDegree_map_real] at hsum
    have := totalDegree_pos_of_not_isUnit hh0 hhnu
    omega
  have hgdvd : g ∣ MvPolynomial.map (algebraMap ℝ ℂ) G := ⟨h, hFgh⟩
  obtain ⟨a, b, hdec, hda, hdb⟩ : ∃ a b : MvPolynomial (Fin 2) ℝ,
      g = MvPolynomial.map (algebraMap ℝ ℂ) a +
        C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ) b ∧
      a.totalDegree < G.totalDegree ∧ b.totalDegree < G.totalDegree :=
    ⟨reP g, imP g, re_add_im_decomp g, lt_of_le_of_lt (totalDegree_reP_le g) hgdeg,
      lt_of_le_of_lt (totalDegree_imP_le g) hgdeg⟩
  obtain ⟨g', hg'def⟩ : ∃ g' : MvPolynomial (Fin 2) ℂ,
      g' = MvPolynomial.map (starRingEnd ℂ) g := ⟨_, rfl⟩
  have hconj : g' = MvPolynomial.map (algebraMap ℝ ℂ) a -
      C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ) b := by
    rw [hg'def, hdec, map_add, map_mul, conj_map_real, conj_map_real, MvPolynomial.map_C,
      Complex.conj_I, map_neg, neg_mul, ← sub_eq_add_neg]
  have hg' : Irreducible g' := by
    rw [hg'def]
    exact (MulEquiv.irreducible_iff
      (MvPolynomial.mapEquiv (Fin 2) (starRingAut : RingAut ℂ)).toMulEquiv).mpr hg
  have hg'dvd : g' ∣ MvPolynomial.map (algebraMap ℝ ℂ) G := by
    have h1 := map_dvd (MvPolynomial.map (σ := Fin 2) (starRingEnd ℂ)) hgdvd
    rwa [conj_map_real, ← hg'def] at h1
  have hII : (C Complex.I : MvPolynomial (Fin 2) ℂ) * C Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  have hnass : ¬ Associated g g' := by
    rintro ⟨e, he⟩
    obtain ⟨c, _, hec⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp e.isUnit
    rw [hec] at he
    have hhalf : (C (2⁻¹ : ℂ) : MvPolynomial (Fin 2) ℂ) * 2 = 1 := by
      have h2 : (2 : MvPolynomial (Fin 2) ℂ) = C 2 := (map_ofNat C 2).symm
      rw [h2, ← map_mul, inv_mul_cancel₀ (two_ne_zero), map_one]
    have hcases : (2⁻¹ : ℂ) * (1 + c) ≠ 0 ∨ (2⁻¹ : ℂ) * (-Complex.I) * (1 - c) ≠ 0 := by
      by_cases h1 : 1 + c = 0
      · right
        have hc : 1 - c = 2 := by linear_combination -h1
        rw [hc]
        exact mul_ne_zero (mul_ne_zero (inv_ne_zero two_ne_zero)
          (neg_ne_zero.mpr Complex.I_ne_zero)) two_ne_zero
      · left
        exact mul_ne_zero (inv_ne_zero two_ne_zero) h1
    rcases hcases with hne | hne
    · refine no_real_associate hG hg hgdvd hda ?_
      have hunit : IsUnit (C ((2⁻¹ : ℂ) * (1 + c)) : MvPolynomial (Fin 2) ℂ) :=
        (isUnit_iff_ne_zero.mpr hne).map C
      refine ⟨hunit.unit, ?_⟩
      rw [IsUnit.unit_spec]
      calc g * C ((2⁻¹ : ℂ) * (1 + c)) = C (2⁻¹ : ℂ) * (g + g * C c) := by
            rw [map_mul, map_add, map_one]; ring
        _ = C (2⁻¹ : ℂ) * (g + g') := by rw [he]
        _ = (C (2⁻¹ : ℂ) * 2) * MvPolynomial.map (algebraMap ℝ ℂ) a := by
            have hs : g + g' = 2 * MvPolynomial.map (algebraMap ℝ ℂ) a := by
              linear_combination hdec + hconj
            rw [hs, mul_assoc]
        _ = MvPolynomial.map (algebraMap ℝ ℂ) a := by rw [hhalf, one_mul]
    · refine no_real_associate hG hg hgdvd hdb ?_
      have hunit : IsUnit (C ((2⁻¹ : ℂ) * (-Complex.I) * (1 - c)) : MvPolynomial (Fin 2) ℂ) :=
        (isUnit_iff_ne_zero.mpr hne).map C
      refine ⟨hunit.unit, ?_⟩
      rw [IsUnit.unit_spec]
      calc g * C ((2⁻¹ : ℂ) * (-Complex.I) * (1 - c))
          = C (2⁻¹ : ℂ) * (-C Complex.I) * (g - g * C c) := by
            rw [map_mul, map_mul, map_sub, map_one, map_neg]; ring
        _ = C (2⁻¹ : ℂ) * (-C Complex.I) * (g - g') := by rw [he]
        _ = (C (2⁻¹ : ℂ) * 2) * MvPolynomial.map (algebraMap ℝ ℂ) b := by
            have hs : g - g' = 2 * (C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ) b) := by
              linear_combination hdec - hconj
            rw [hs]
            linear_combination (-(C (2⁻¹ : ℂ) * 2 * MvPolynomial.map (algebraMap ℝ ℂ) b)) * hII
        _ = MvPolynomial.map (algebraMap ℝ ℂ) b := by rw [hhalf, one_mul]
  have ha0 : a ≠ 0 := by
    intro h0
    apply hnass
    have hneg : g' = -g := by
      rw [hconj, hdec, h0, map_zero, zero_sub, zero_add]
    rw [hneg]
    exact ⟨-1, by simp⟩
  have hb0 : b ≠ 0 := by
    intro h0
    apply hnass
    have hsame : g' = g := by
      rw [hconj, hdec, h0, map_zero, mul_zero, sub_zero, add_zero]
    rw [hsame]
  have hnorm : MvPolynomial.map (algebraMap ℝ ℂ) (a ^ 2 + b ^ 2) = g * g' := by
    rw [map_add, map_pow, map_pow]
    have hprod : g * g' =
        (MvPolynomial.map (algebraMap ℝ ℂ) a +
          C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ) b) *
        (MvPolynomial.map (algebraMap ℝ ℂ) a -
          C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ) b) := by
      rw [← hdec, ← hconj]
    rw [hprod]
    linear_combination (MvPolynomial.map (algebraMap ℝ ℂ) b) ^ 2 * hII
  have hNdvd : (a ^ 2 + b ^ 2) ∣ G := by
    apply dvd_of_map_dvd_map
    rw [hnorm]
    have hp' : Prime g' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hg'
    have hdvdh : g' ∣ h := by
      rcases hp'.dvd_or_dvd (hFgh ▸ hg'dvd) with h1 | h1
      · exact absurd (hg'.associated_of_dvd hg h1).symm hnass
      · exact h1
    rw [hFgh]
    exact mul_dvd_mul_left g hdvdh
  obtain ⟨q, hq⟩ := hNdvd
  have hNnu : ¬ IsUnit (a ^ 2 + b ^ 2) := by
    intro hu
    have h1 := hu.map (MvPolynomial.map (algebraMap ℝ ℂ))
    rw [hnorm] at h1
    exact hg.not_isUnit (isUnit_of_mul_isUnit_left h1)
  have hqu : IsUnit q := (hG.isUnit_or_isUnit hq).resolve_left hNnu
  exact ⟨a, b, q, ha0, hb0, hda, hdb, hqu, hq⟩

end OMA.Proof_Erdos101_R3H3_R1_H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R3_H3_R1.H3 := by
  intro G hG hred T hT
  obtain ⟨a, b, q, ha0, hb0, hda, hdb, hqu, hGq⟩ :=
    OMA.Proof_Erdos101_R3H3_R1_H3.sum_sq_form G hG hred
  have hcop : ∀ H : MvPolynomial (Fin 2) ℝ, H ∣ a → H ∣ b → IsUnit H := by
    intro H hHa hHb
    by_contra hnu
    have hHG : H ∣ G := by
      rw [hGq]
      exact dvd_mul_of_dvd_left
        (dvd_add (dvd_pow hHa two_ne_zero) (dvd_pow hHb two_ne_zero)) q
    obtain ⟨r, hr⟩ := hHG
    have hru : IsUnit r := (hG.isUnit_or_isUnit hr).resolve_left hnu
    have has : Associated H G := ⟨hru.unit, by simpa using hr.symm⟩
    obtain ⟨s, hs⟩ : G ∣ a := has.symm.dvd.trans hHa
    have hs0 : s ≠ 0 := by
      intro h0
      exact ha0 (by rw [hs, h0, mul_zero])
    have hdega : a.totalDegree = G.totalDegree + s.totalDegree := by
      conv_lhs => rw [hs]
      exact MvPolynomial.totalDegree_mul_of_isDomain hG.ne_zero hs0
    omega
  have hcard := OMA.Proof_Erdos101_R3H3_R1_H3.plane_bound a b ha0 hb0 hcop T (by
    intro p hp
    have h0 := hT p hp
    rw [hGq, map_mul] at h0
    have hqne : MvPolynomial.eval (fun i => p i) q ≠ 0 :=
      (hqu.map (MvPolynomial.eval (fun i => p i))).ne_zero
    have hsq := (mul_eq_zero.mp h0).resolve_right hqne
    rw [map_add, map_pow, map_pow] at hsq
    have h2 := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsq
    exact ⟨pow_eq_zero_iff two_ne_zero |>.mp h2.1, pow_eq_zero_iff two_ne_zero |>.mp h2.2⟩)
  rw [sq]
  exact hcard.trans (Nat.mul_le_mul hda.le hdb.le)
