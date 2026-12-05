import OMAStatements.S_mo_179522
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

namespace MO179522Proof

open OMA.S_mo_179522

lemma base_poly_irreducible (m : ℕ) (hm : 1 ≤ m) :
    Irreducible (Polynomial.X ^ m - Polynomial.C (2 : ℤ)) := by
  have hm0 : m ≠ 0 := by omega
  have hdeg : (Polynomial.X ^ m - Polynomial.C (2 : ℤ)).natDegree = m := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow m
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
      exact hm
  have hmonic : (Polynomial.X ^ m - Polynomial.C (2 : ℤ)).Monic :=
    Polynomial.monic_X_pow_sub_C (2 : ℤ) hm0
  refine Polynomial.irreducible_of_eisenstein_criterion (P := Ideal.span {(2 : ℤ)})
    ((Ideal.span_singleton_prime (by norm_num)).mpr (Int.prime_iff_natAbs_prime.mpr Nat.prime_two))
    ?_ ?_ ?_ ?_ hmonic.isPrimitive
  · rw [hmonic.leadingCoeff, Ideal.mem_span_singleton]
    norm_num
  · intro n hn
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg, Nat.cast_lt] at hn
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [hm0.symm]
    · simp [hn.ne, hn0]
  · rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg]
    exact_mod_cast hm
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [hm0.symm]

lemma shifted_poly_irreducible (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (a : ℤ) (ha : Odd a) :
    Irreducible ((Polynomial.C (2 ^ k : ℤ) * Polynomial.X - Polynomial.C a) ^ m - Polynomial.C 2) ∧
      ((Polynomial.C (2 ^ k : ℤ) * Polynomial.X - Polynomial.C a) ^ m - Polynomial.C 2).natDegree = m := by
  let Q : Polynomial ℤ := Polynomial.C (2 ^ k : ℤ) * Polynomial.X - Polynomial.C a
  let P : Polynomial ℤ := Q ^ m - Polynomial.C 2
  have h2k : (2 ^ k : ℤ) ≠ 0 := by positivity
  have hQ_deg : Q.natDegree = 1 := by
    dsimp only [Q]
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_C_mul_X _ h2k]
  have hQ_lc : Q.leadingCoeff = (2 ^ k : ℤ) := by
    dsimp only [Q]
    rw [Polynomial.leadingCoeff_sub_of_degree_lt]
    · exact Polynomial.leadingCoeff_C_mul_X _
    · exact Polynomial.degree_C_le.trans_lt
        (by rw [Polynomial.degree_C_mul_X h2k]; exact zero_lt_one)
  have hQm_lc_ne : Q.leadingCoeff ^ m ≠ 0 := by rw [hQ_lc]; positivity
  have hQm_deg : (Q ^ m).natDegree = m := by
    rw [Polynomial.natDegree_pow' hQm_lc_ne, hQ_deg, mul_one]
  have hQm_lc : (Q ^ m).leadingCoeff = (2 ^ k : ℤ) ^ m := by
    rw [Polynomial.leadingCoeff_pow' hQm_lc_ne, hQ_lc]
  have hP_deg : P.natDegree = m := by
    dsimp only [P]
    rw [Polynomial.natDegree_sub_C, hQm_deg]
  have hP_lc : P.leadingCoeff = (2 ^ k : ℤ) ^ m := by
    dsimp only [P]
    have hQm_ne : Q ^ m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (by rw [hQm_lc]; positivity)
    rw [Polynomial.leadingCoeff_sub_of_degree_lt]
    · exact hQm_lc
    · exact Polynomial.degree_C_le.trans_lt (by
        rw [Polynomial.degree_eq_natDegree hQm_ne, hQm_deg]
        exact_mod_cast hm)
  have hP_prim : P.IsPrimitive := by
    intro r hr
    have h1 : r ∣ P.leadingCoeff := by
      rcases hr with ⟨S, hS⟩
      rw [← Polynomial.coeff_natDegree, hS, Polynomial.coeff_C_mul]
      exact dvd_mul_right _ _
    have h0 : r ∣ P.coeff 0 := by
      rcases hr with ⟨S, hS⟩
      rw [hS, Polynomial.coeff_C_mul]
      exact dvd_mul_right _ _
    rw [hP_lc] at h1
    have hcoeff0 : P.coeff 0 = (-a) ^ m - 2 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp [P, Q]
    rw [hcoeff0] at h0
    have hodd0 : Odd ((-a) ^ m - 2) := by
      have hodd_neg : Odd (-a) := ha.neg
      obtain ⟨t, ht⟩ := hodd_neg.pow (n := m)
      refine ⟨t - 1, ?_⟩
      linarith
    have hnot2 : ¬ (2 : ℕ) ∣ ((-a) ^ m - 2).natAbs := by
      intro hdvd
      obtain ⟨t, ht⟩ := hodd0
      have hdvdZ : (2 : ℤ) ∣ (-a) ^ m - 2 := Int.ofNat_dvd_left.mpr hdvd
      rw [ht] at hdvdZ
      omega
    have hcop : Nat.Coprime (2 ^ (k * m)) ((-a) ^ m - 2).natAbs :=
      Nat.Coprime.pow_left (k * m) (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2)
    have hr1 : r.natAbs ∣ 2 ^ (k * m) := by
      have h1' := Int.natAbs_dvd_natAbs.mpr h1
      simpa [← pow_mul] using h1'
    have hr0 : r.natAbs ∣ ((-a) ^ m - 2).natAbs := Int.natAbs_dvd_natAbs.mpr h0
    have hrdvd1 : r.natAbs ∣ 1 := hcop ▸ Nat.dvd_gcd hr1 hr0
    exact Int.isUnit_iff_natAbs_eq.mpr (Nat.dvd_one.mp hrdvd1)
  have hbaseQ : Irreducible (Polynomial.X ^ m - (2 : Polynomial ℚ)) := by
    have hprim := (Polynomial.monic_X_pow_sub_C (2 : ℤ) (Nat.ne_of_gt hm)).isPrimitive
    simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] using
      (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp
        (base_poly_irreducible m hm)
  have hPQ : Irreducible (P.map (Int.castRingHom ℚ)) := by
    let f : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ :=
      Polynomial.aeval (Polynomial.C ((2 ^ k : ℚ)⁻¹) * (Polynomial.X + Polynomial.C (a : ℚ)))
    let g : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ :=
      Polynomial.aeval (Polynomial.C (2 ^ k : ℚ) * Polynomial.X - Polynomial.C (a : ℚ))
    have h2kQ : (2 ^ k : ℚ) ≠ 0 := by positivity
    have hfg : f.comp g = AlgHom.id ℚ (Polynomial ℚ) := by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, AlgHom.id_apply, f, g, Polynomial.aeval_X, map_sub, map_mul,
        Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul, mul_one]
      have hcinv : Polynomial.C (2 ^ k : ℚ) * Polynomial.C ((2 ^ k : ℚ)⁻¹) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ h2kQ, map_one]
      calc Polynomial.C (2 ^ k : ℚ) * (Polynomial.C ((2 ^ k : ℚ)⁻¹) * (Polynomial.X + Polynomial.C (a : ℚ))) -
            Polynomial.C (a : ℚ)
          = (Polynomial.C (2 ^ k : ℚ) * Polynomial.C ((2 ^ k : ℚ)⁻¹)) * (Polynomial.X + Polynomial.C (a : ℚ)) -
            Polynomial.C (a : ℚ) := by ring
        _ = Polynomial.X := by rw [hcinv, one_mul, add_sub_cancel_right]
    have hgf : g.comp f = AlgHom.id ℚ (Polynomial ℚ) := by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, AlgHom.id_apply, f, g, Polynomial.aeval_X, map_mul, map_add,
        Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul, mul_one]
      have hcinv : Polynomial.C ((2 ^ k : ℚ)⁻¹) * Polynomial.C (2 ^ k : ℚ) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ h2kQ, map_one]
      calc Polynomial.C ((2 ^ k : ℚ)⁻¹) *
            (Polynomial.C (2 ^ k : ℚ) * Polynomial.X - Polynomial.C (a : ℚ) + Polynomial.C (a : ℚ))
          = (Polynomial.C ((2 ^ k : ℚ)⁻¹) * Polynomial.C (2 ^ k : ℚ)) * Polynomial.X := by ring
        _ = Polynomial.X := by rw [hcinv, one_mul]
    let e : Polynomial ℚ ≃ₐ[ℚ] Polynomial ℚ := AlgEquiv.ofAlgHom g f hgf hfg
    have he_eq : e (Polynomial.X ^ m - (2 : Polynomial ℚ)) = P.map (Int.castRingHom ℚ) := by
      change Polynomial.aeval (Polynomial.C (2 ^ k : ℚ) * Polynomial.X - Polynomial.C (a : ℚ))
        (Polynomial.X ^ m - (2 : Polynomial ℚ)) = P.map (Int.castRingHom ℚ)
      simp only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat]
      dsimp only [P, Q]
      simp [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X]
    rw [← he_eq]
    exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr hbaseQ
  refine ⟨(Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hP_prim).mpr hPQ, hP_deg⟩

lemma dense_algDegree (m : ℕ) (hm : 1 ≤ m) :
    Dense {α : ℝ | ∃ P : Polynomial ℤ, IsAlgDegree m α P} := by
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hk' : 1 / (2 : ℝ) ^ k < ε := by simpa [one_div, inv_pow] using hk
  let θ : ℝ := (2 : ℝ) ^ ((m : ℝ)⁻¹)
  let y : ℝ := x * (2 : ℝ) ^ k - θ
  let n : ℤ := ⌊y⌋
  let a : ℤ := if Odd n then n else n + 1
  have ha_odd : Odd a := by
    dsimp only [a]
    by_cases hn : Odd n
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      exact (Int.not_odd_iff_even.mp hn).add_one
  let α : ℝ := ((a : ℝ) + θ) / (2 : ℝ) ^ k
  let P : Polynomial ℤ := (Polynomial.C (2 ^ k : ℤ) * Polynomial.X - Polynomial.C a) ^ m - Polynomial.C 2
  obtain ⟨hPirr, hPdeg⟩ := shifted_poly_irreducible m hm k a ha_odd
  have hProot : Polynomial.aeval α P = 0 := by
    dsimp only [P]
    rw [map_sub, map_pow, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_C,
      Polynomial.aeval_C, Polynomial.aeval_X]
    simp only [eq_intCast, Int.cast_pow, Int.cast_ofNat]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hlin : (2 : ℝ) ^ k * α - (a : ℝ) = θ := by
      dsimp only [α]
      field_simp [h2k]
      ring
    rw [hlin]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hθ : θ ^ m = (2 : ℝ) := by
      dsimp only [θ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, inv_mul_cancel₀ hm_ne, Real.rpow_one]
    rw [hθ, sub_self]
  have hdist : dist α x < ε := by
    rw [Real.dist_eq]
    have hny1 : y - 1 < (n : ℝ) := Int.sub_one_lt_floor y
    have hny2 : (n : ℝ) ≤ y := Int.floor_le y
    have hay : |(a : ℝ) - y| ≤ 1 := by
      dsimp only [a]
      split_ifs
      · rw [abs_le]
        constructor <;> linarith
      · push_cast
        rw [abs_le]
        constructor <;> linarith
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc |α - x| = |((a : ℝ) - y) / (2 : ℝ) ^ k| := by
          dsimp only [α, y]
          have h2k : (2 : ℝ) ^ k ≠ 0 := h2k_pos.ne'
          congr 1
          field_simp [h2k]
          ring
      _ = |(a : ℝ) - y| / (2 : ℝ) ^ k := by rw [abs_div, abs_of_pos h2k_pos]
      _ ≤ 1 / (2 : ℝ) ^ k := div_le_div_of_nonneg_right hay h2k_pos.le
      _ < ε := hk'
  exact ⟨α, hdist, ⟨P, hPirr, hPdeg, hProot⟩⟩

lemma main_proof :
    ∀ m : ℕ, 1 ≤ m →
      IsGδ (UmUltra m) ∧ Dense (UmUltra m) ∧ Uncountable (UmUltra m) := by
  intro m hm
  let G : ℕ → Set ℝ := fun n =>
    ⋃ (α : ℝ) (P : Polynomial ℤ) (_ : IsAlgDegree m α P),
      Metric.ball α ((Real.exp (Real.exp (Real.exp (polyHeight P : ℝ)))) ^ (-(n : ℝ)))
  have hUm_eq : UmUltra m = ⋂ n : ℕ, G n := by
    ext ξ
    simp only [UmUltra, G, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Metric.mem_ball,
      Real.dist_eq, exists_prop]
    constructor
    · rintro ⟨α, P, h⟩ n
      exact ⟨α n, P n, (h n).1, (h n).2⟩
    · intro h
      choose α hα using h
      choose P hP using hα
      exact ⟨α, P, hP⟩
  have hG_open : ∀ n : ℕ, IsOpen (G n) := fun n =>
    isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => Metric.isOpen_ball)))
  have hG_dense : ∀ n : ℕ, Dense (G n) := by
    intro n
    refine (dense_algDegree m hm).mono ?_
    rintro α ⟨P, hP⟩
    simp only [G, Set.mem_iUnion, Metric.mem_ball, exists_prop]
    refine ⟨α, P, hP, ?_⟩
    rw [dist_self]
    exact Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hGδ : IsGδ (UmUltra m) := by
    rw [hUm_eq]
    exact IsGδ.iInter_of_isOpen hG_open
  have hDense : Dense (UmUltra m) := by
    rw [hUm_eq]
    exact dense_iInter_of_isOpen hG_open hG_dense
  have hUncount : Uncountable (UmUltra m) := by
    by_contra hnot
    simp only [not_uncountable_iff, Set.countable_coe_iff] at hnot
    have hcomp_dense : Dense (⋂ x ∈ UmUltra m, ({x}ᶜ : Set ℝ)) :=
      dense_biInter_of_isOpen (fun _ _ => isOpen_compl_singleton) hnot
        (fun x _ => dense_compl_singleton x)
    have hcomp_Gδ : IsGδ (⋂ x ∈ UmUltra m, ({x}ᶜ : Set ℝ)) :=
      IsGδ.biInter_of_isOpen hnot (fun _ _ => isOpen_compl_singleton)
    have hinter_dense : Dense (UmUltra m ∩ ⋂ x ∈ UmUltra m, ({x}ᶜ : Set ℝ)) :=
      hDense.inter_of_Gδ hGδ hcomp_Gδ hcomp_dense
    have hinter_empty : UmUltra m ∩ ⋂ x ∈ UmUltra m, ({x}ᶜ : Set ℝ) = ∅ := by
      ext x
      simp
    rw [hinter_empty] at hinter_dense
    have hne := hinter_dense.nonempty
    simp at hne
  exact ⟨hGδ, hDense, hUncount⟩

end MO179522Proof

theorem OMA.solution : type_of% @OMA.S_mo_179522.main := @MO179522Proof.main_proof
