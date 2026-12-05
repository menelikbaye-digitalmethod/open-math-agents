import OMAReductions.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1
import Mathlib

/-!
# The non-prime-field case of the Alon–Jaeger–Tarsi conjecture
The bounded-monomial argument follows Amir Jafari, Proposition 2.2 with one basis
(https://arxiv.org/abs/2608.23647). The resulting case is the theorem of Noga Alon
and Michael Tarsi (1989). The final step uses Alon's Combinatorial Nullstellensatz.
-/

namespace JaegerPolynomial

open Finset MvPolynomial

variable {F : Type} [Field F] {n p : ℕ}

private noncomputable def rowPolynomial (A : Matrix (Fin n) (Fin n) F) (i : Fin n) :
    MvPolynomial (Fin n) F :=
  ∑ j, C (A i j) * X j

private noncomputable def substitute (B : Matrix (Fin n) (Fin n) F) :
    MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) F :=
  eval₂Hom C (rowPolynomial B)

private theorem substitute_row (A B : Matrix (Fin n) (Fin n) F) (i : Fin n) :
    substitute B (rowPolynomial A i) = rowPolynomial (A * B) i := by
  classical
  calc
    _ = ∑ j, ∑ k, C (A i j * B j k) * X k := by
      have hC (a : F) : substitute B (C a) = C a := by simp [substitute]
      have hX (j : Fin n) : substitute B (X j) = rowPolynomial B j := by simp [substitute]
      simp only [rowPolynomial, map_sum, map_mul, hC, hX, Finset.mul_sum, mul_assoc]
    _ = ∑ k, ∑ j, C (A i j * B j k) * X k := Finset.sum_comm
    _ = _ := by simp only [rowPolynomial, Matrix.mul_apply, map_sum, Finset.sum_mul]

private theorem rowPolynomial_one (i : Fin n) :
    rowPolynomial (1 : Matrix (Fin n) (Fin n) F) i = X i := by
  classical
  unfold rowPolynomial
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [Ne.symm hji]
  · intro hi
    exact (hi (mem_univ i)).elim

private noncomputable def powerIdeal (F : Type) [Field F] (n p : ℕ) : Ideal (MvPolynomial (Fin n) F) :=
  Ideal.span (Set.range fun i : Fin n => (X i : MvPolynomial (Fin n) F) ^ p)

private theorem pow_mem_powerIdeal (i : Fin n) :
    (X i : MvPolynomial (Fin n) F) ^ p ∈ powerIdeal F n p :=
  Ideal.subset_span ⟨i, rfl⟩

private theorem substitute_preserves_powerIdeal [Fact p.Prime] [CharP F p]
    (B : Matrix (Fin n) (Fin n) F) :
    powerIdeal F n p ≤ Ideal.comap (substitute B) (powerIdeal F n p) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change substitute B ((X i : MvPolynomial (Fin n) F) ^ p) ∈ powerIdeal F n p
  rw [map_pow, show substitute B (X i) = rowPolynomial B i by simp [substitute]]
  have hpow :
      (rowPolynomial B i) ^ p = ∑ j, C (B i j) ^ p * (X j : MvPolynomial (Fin n) F) ^ p := by
    calc
      _ = ∑ j, (C (B i j) * X j : MvPolynomial (Fin n) F) ^ p := by
        simpa only [rowPolynomial, frobenius_def] using
          map_sum (frobenius (MvPolynomial (Fin n) F) p)
            (fun j : Fin n => C (B i j) * X j) univ
      _ = _ := by simp_rw [mul_pow]
  rw [hpow]
  exact (powerIdeal F n p).sum_mem fun j _ =>
    Ideal.mul_mem_left _ _ (pow_mem_powerIdeal j)

private theorem mem_powerIdeal_of_no_small_monomial (f : MvPolynomial (Fin n) F)
    (h : ∀ t : Fin n →₀ ℕ, (∀ i, t i < p) → f.coeff t = 0) :
    f ∈ powerIdeal F n p := by
  classical
  have hsum : f = ∑ t ∈ f.support, monomial t (f.coeff t) := by
    ext t
    simp only [coeff_sum, coeff_monomial, sum_ite_eq', mem_support_iff]
    split <;> simp_all
  rw [hsum]
  apply (powerIdeal F n p).sum_mem
  intro t ht
  have ht' : f.coeff t ≠ 0 := mem_support_iff.mp ht
  obtain ⟨i, hi⟩ : ∃ i, p ≤ t i := by
    by_contra! hh
    exact ht' (h t hh)
  have hs : Finsupp.single i p ≤ t := by
    intro j
    by_cases hji : j = i
    · simpa [hji] using hi
    · simp [Ne.symm hji]
  have he : Finsupp.single i p + (t - Finsupp.single i p) = t := by
    rw [add_comm, tsub_add_cancel_of_le hs]
  have hm : monomial t (f.coeff t) =
      X i ^ p * monomial (t - Finsupp.single i p) (f.coeff t) := by
    rw [X_pow_eq_monomial, monomial_mul, he, one_mul]
  rw [hm, mul_comm]
  exact Ideal.mul_mem_left _ _ (pow_mem_powerIdeal i)

private theorem low_coeff_vanishes_on_powerIdeal {f : MvPolynomial (Fin n) F}
    (hf : f ∈ powerIdeal F n p) {t : Fin n →₀ ℕ} (ht : ∀ i, t i < p) :
    f.coeff t = 0 := by
  classical
  let J : Ideal (MvPolynomial (Fin n) F) := {
    carrier := {g | ∀ s : Fin n →₀ ℕ, (∀ i, s i < p) → g.coeff s = 0}
    zero_mem' := by
      intro s hs
      change (0 : MvPolynomial (Fin n) F).coeff s = 0
      simp
    add_mem' := by
      intro x y hx hy s hs
      change ∀ s : Fin n →₀ ℕ, (∀ i, s i < p) → x.coeff s = 0 at hx
      change ∀ s : Fin n →₀ ℕ, (∀ i, s i < p) → y.coeff s = 0 at hy
      change (x + y).coeff s = 0
      simp [hx s hs, hy s hs]
    smul_mem' := by
      intro c g hg s hs
      change ∀ s : Fin n →₀ ℕ, (∀ i, s i < p) → g.coeff s = 0 at hg
      change (c * g).coeff s = 0
      rw [coeff_mul]
      apply Finset.sum_eq_zero
      intro uv huv
      have he := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
      have ht' (i : Fin n) : uv.2 i < p := by
        have hi := congrArg (fun f : Fin n →₀ ℕ => f i) he
        rw [Finsupp.add_apply] at hi
        exact (show uv.2 i ≤ s i by omega).trans_lt (hs i)
      rw [hg uv.2 ht', mul_zero]
  }
  have hI : powerIdeal F n p ≤ J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩ s hs
    change ((X i : MvPolynomial (Fin n) F) ^ p).coeff s = 0
    rw [X_pow_eq_monomial, coeff_monomial]
    have he : Finsupp.single i p ≠ s := by
      intro h
      have hi : p = s i := by
        simpa using congrArg (fun f : Fin n →₀ ℕ => f i) h
      exact (not_lt_of_ge (le_of_eq hi)) (hs i)
    simp [he]
  exact hI hf t ht

/-- The product of the row forms of an invertible matrix has a nonzero
monomial with every exponent strictly below the characteristic. -/
theorem exists_small_monomial [Fact p.Prime] [CharP F p]
    (A : Matrix (Fin n) (Fin n) F) (hA : IsUnit A.det) :
    ∃ t : Fin n →₀ ℕ, (∀ i, t i < p) ∧ (∏ i, rowPolynomial A i).coeff t ≠ 0 := by
  classical
  by_contra! h
  have hI := mem_powerIdeal_of_no_small_monomial (p := p) (∏ i, rowPolynomial A i) h
  have hsub := substitute_preserves_powerIdeal (p := p) A⁻¹ hI
  change substitute A⁻¹ (∏ i, rowPolynomial A i) ∈ powerIdeal F n p at hsub
  simp only [map_prod, substitute_row, Matrix.mul_nonsing_inv A hA, rowPolynomial_one] at hsub
  let t : Fin n →₀ ℕ := ∑ i : Fin n, Finsupp.single i 1
  have ht (i : Fin n) : t i = 1 := by
    simp [t, Finset.sum_apply', Finsupp.single_apply]
  have hc := low_coeff_vanishes_on_powerIdeal hsub (t := t)
    (fun i => (ht i).symm ▸ (Fact.out : p.Prime).one_lt)
  have hm : (∏ i : Fin n, X i : MvPolynomial (Fin n) F) = monomial t 1 := by
    simpa only [t, X, prod_const_one] using
      (monomial_sum_prod (R := F) (univ : Finset (Fin n))
        (fun i => Finsupp.single i 1) (fun _ => (1 : F))).symm
  rw [hm, coeff_monomial, if_pos rfl] at hc
  exact one_ne_zero hc

/-- The Alon–Tarsi theorem for finite fields of non-prime order. -/
theorem nowhere_zero_nonprime [Fintype F] (hq : ¬ (Fintype.card F).Prime)
    (A : Matrix (Fin n) (Fin n) F) (hA : IsUnit A.det) :
    ∃ x y : Fin n → F, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y := by
  classical
  obtain ⟨p, hpchar, k, hp, hcard⟩ := FiniteField.card' F
  letI : CharP F p := hpchar
  letI : Fact p.Prime := ⟨hp⟩
  have hk₂ : 2 ≤ (k : ℕ) := by
    have hk₀ : 0 < (k : ℕ) := k.property
    by_contra! h
    have e : (k : ℕ) = 1 := by omega
    exact hq (by rw [hcard, e, pow_one]; exact hp)
  have hqp : p < Fintype.card F := by
    rw [hcard]
    exact (show p < p ^ 2 by nlinarith [hp.two_le]).trans_le
      (Nat.pow_le_pow_right hp.pos hk₂)
  obtain ⟨t, ht, hcoeff⟩ := exists_small_monomial (p := p) A hA
  let P : MvPolynomial (Fin n) F := ∏ i, rowPolynomial A i
  have hrow (i : Fin n) : (rowPolynomial A i).IsHomogeneous 1 := by
    unfold rowPolynomial
    exact IsHomogeneous.sum univ _ 1 (fun j _ => isHomogeneous_C_mul_X (A i j) j)
  have hhom : P.IsHomogeneous n := by
    simpa [P] using
      IsHomogeneous.prod (univ : Finset (Fin n)) (rowPolynomial A) (fun _ => 1)
        (fun i _ => hrow i)
  have hdegree : Finsupp.degree t = n := by
    by_contra! he
    exact hcoeff (hhom.coeff_eq_zero he)
  have hne : P ≠ 0 := by
    intro he
    exact hcoeff (show P.coeff t = 0 by rw [he]; simp)
  let S : Finset F := univ.erase 0
  have hs : S.card = Fintype.card F - 1 := by simp [S]
  have htS (i : Fin n) : t i < S.card := by
    have := ht i
    omega
  obtain ⟨x, hx, he⟩ := combinatorial_nullstellensatz_exists_eval_nonzero P t hcoeff
    ((hhom.totalDegree hne).trans hdegree.symm) (fun _ => S) htS
  have hrowEval (i : Fin n) : eval x (rowPolynomial A i) = A.mulVec x i := by
    simp [rowPolynomial, Matrix.mulVec, dotProduct]
  have hEval : eval x P = ∏ i, A.mulVec x i := by
    simp only [P, map_prod, hrowEval]
  refine ⟨x, A.mulVec x, fun i => (mem_erase.mp (hx i)).1, ?_, rfl⟩
  intro i hi
  have hz : (∏ j, A.mulVec x j) = 0 := Finset.prod_eq_zero (mem_univ i) hi
  exact he (hEval.trans hz)

end JaegerPolynomial

theorem OMA.solution : OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1.H2 := by
  intro F _ _ _ hq n A hA
  exact JaegerPolynomial.nowhere_zero_nonprime hq A hA
