import OMAStatements.S_arxiv_2308_09074
import Mathlib

-- Lemma 3.4(a) and Lemma 3.8(a) of arXiv:2308.09074. Write f = 1 + u with u divisible by q; then
-- f^k = sum_i C(k,i) u^i and only i <= n contribute to the q^n coefficient. C(k,i) is the value
-- at k of a rational polynomial of degree <= i. Part two follows from the Cauchy product.

namespace OMA.Proof_arxiv_2308_09074

open PowerSeries

/-- The rational polynomial whose value at k is the binomial coefficient C(k, i). -/
noncomputable def B (i : ℕ) : Polynomial ℚ :=
  Polynomial.C ((i.factorial : ℚ)⁻¹) * descPochhammer ℚ i

theorem B_natDegree (i : ℕ) : (B i).natDegree ≤ i := by
  unfold B
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [descPochhammer_natDegree]

theorem B_eval (i k : ℕ) : (B i).eval (k : ℚ) = (k.choose i : ℚ) := by
  unfold B
  rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  have : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  push_cast
  field_simp

theorem coeff_pow_zero {R : Type*} [CommRing R] (u : PowerSeries R) (hu : constantCoeff u = 0)
    (n i : ℕ) (h : n < i) : coeff n (u ^ i) = 0 := by
  have h1 : (X : PowerSeries R) ∣ u := X_dvd_iff.mpr hu
  have h2 : (X : PowerSeries R) ^ i ∣ u ^ i := pow_dvd_pow_of_dvd h1 i
  exact (X_pow_dvd_iff.mp h2) n h

theorem coeff_pow_eq {R : Type*} [CommRing R] (f : PowerSeries R) (n k : ℕ)
    (hf : constantCoeff f = 1) :
    coeff n (f ^ k) = ∑ i ∈ Finset.range (n + 1), (k.choose i : R) * coeff n ((f - 1) ^ i) := by
  have hu : constantCoeff (f - 1) = 0 := by simp [hf]
  have e : f ^ k = ∑ i ∈ Finset.range (k + 1), (f - 1) ^ i * (k.choose i : PowerSeries R) := by
    conv_lhs => rw [show f = (f - 1) + 1 by ring]
    rw [add_pow]
    simp
  have key : ∀ m, (∑ i ∈ Finset.range m, (k.choose i : R) * coeff n ((f - 1) ^ i)) =
      ∑ i ∈ (Finset.range m).filter (fun i => i ≤ n ∧ i ≤ k),
        (k.choose i : R) * coeff n ((f - 1) ^ i) := by
    intro m
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · by_cases h1 : i ≤ n
      · have : k < i := by
          by_contra h2
          exact h ⟨h1, not_lt.mp h2⟩
        simp [Nat.choose_eq_zero_of_lt this]
      · rw [coeff_pow_zero _ hu _ _ (not_le.mp h1), mul_zero]
  have e2 : coeff n (f ^ k) =
      ∑ i ∈ Finset.range (k + 1), (k.choose i : R) * coeff n ((f - 1) ^ i) := by
    rw [e, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, ← map_natCast (C (R := R)), coeff_C_mul]
  rw [e2, key (k + 1), key (n + 1)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- The polynomial computing the q^n coefficient of f^k. -/
noncomputable def PP {R : Type*} [CommRing R] [Algebra ℚ R] (f : PowerSeries R) (n : ℕ) :
    Polynomial R :=
  ∑ i ∈ Finset.range (n + 1),
    Polynomial.C (coeff n ((f - 1) ^ i)) * (B i).map (algebraMap ℚ R)

theorem PP_natDegree {R : Type*} [CommRing R] [Algebra ℚ R] (f : PowerSeries R) (n : ℕ) :
    (PP f n).natDegree ≤ n := by
  unfold PP
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_map_le).trans ?_
  have := Finset.mem_range.mp hi
  exact (B_natDegree i).trans (by omega)

theorem PP_eval {R : Type*} [CommRing R] [Algebra ℚ R] (f : PowerSeries R) (n k : ℕ)
    (hf : constantCoeff f = 1) : coeff n (f ^ k) = (PP f n).eval (k : R) := by
  rw [coeff_pow_eq f n k hf]
  unfold PP
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_natCast_map, B_eval, map_natCast,
    mul_comm]

theorem totalDegree_aeval_X {R : Type*} [CommRing R] (p : Polynomial R) (j : Fin 2) :
    (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin 2) R) p).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun i hi => ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  rw [MvPolynomial.X_pow_eq_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have := Finset.mem_range.mp hi
  simp
  omega

end OMA.Proof_arxiv_2308_09074

open OMA.Proof_arxiv_2308_09074 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_arxiv_2308_09074.main := by
  intro R _ _
  refine ⟨fun f hf n => ⟨PP f n, PP_natDegree f n, fun k => PP_eval f n k hf⟩, ?_⟩
  intro f g hf hg n
  refine ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
    Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) (PP f p.1) *
      Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) (PP g p.2), ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    refine Finset.sup_le fun p hp => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_aeval_X (PP f p.1) 0
    have h2 := totalDegree_aeval_X (PP g p.2) 1
    have h3 := PP_natDegree f p.1
    have h4 := PP_natDegree g p.2
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    omega
  · intro k l
    rw [coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, PP_eval f p.1 k hf, PP_eval g p.2 l hg]
    congr 1
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
        Polynomial.eval_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
        Polynomial.eval_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
