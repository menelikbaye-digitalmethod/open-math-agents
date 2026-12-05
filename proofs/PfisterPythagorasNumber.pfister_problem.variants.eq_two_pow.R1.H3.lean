import OMAReductions.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1
import Mathlib

-- Port: the whole proof of PfisterPythagorasNumber.pfister_problem.variants.lower_bound from
-- proofs/PfisterPythagorasNumber.pfister_problem.variants.lower_bound.lean; H3 is that statement
-- with its hypotheses as universal binders.

namespace OMA.R_PfisterPythagorasNumber_pfister_problem_variants_lower_bound_R1

 
def H1 : Prop :=
  ¬ IsSumSqOfLength 3 (algebraMap (MvPolynomial (Fin 2) ℝ) (MvRatFunc (Fin 2) ℝ)
    (1 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 +
      MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 -
      3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2))

 

def H2 : Prop :=
  ∀ (k m : ℕ) (f : MvPolynomial (Fin k) ℝ),
    ¬ IsSumSqOfLength m (algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) f) →
    ¬ IsSumSqOfLength (m + 1)
      (algebraMap (MvPolynomial (Fin (k + 1)) ℝ) (MvRatFunc (Fin (k + 1)) ℝ)
        (MvPolynomial.rename Fin.castSucc f + MvPolynomial.X (Fin.last k) ^ 2))

section Proof

private lemma isSumSq_sq {R : Type*} [Semiring R] (a : R) : IsSumSq (a ^ 2) := by
  simpa [sq] using IsSumSq.sq_add a IsSumSq.zero

private lemma isSumSq_map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) {a : R}
    (ha : IsSumSq a) : IsSumSq (φ a) := by
  induction ha with
  | zero => simp
  | sq_add b _ ih =>
    rw [map_add, map_mul]
    exact IsSumSq.sq_add (φ b) ih

private lemma motzkin_isSumSq :
    IsSumSq (algebraMap (MvPolynomial (Fin 2) ℝ) (MvRatFunc (Fin 2) ℝ)
      (1 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 +
        MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 -
        3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2)) := by
  set x : MvRatFunc (Fin 2) ℝ := algebraMap (MvPolynomial (Fin 2) ℝ) (MvRatFunc (Fin 2) ℝ) (MvPolynomial.X 0)
  set y : MvRatFunc (Fin 2) ℝ := algebraMap (MvPolynomial (Fin 2) ℝ) (MvRatFunc (Fin 2) ℝ) (MvPolynomial.X 1)
  have hd_poly : (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
    intro h
    have hev := congr_arg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0)) h
    simp at hev
  have hd : x ^ 2 + y ^ 2 ≠ 0 := by
    have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) ℝ) (MvRatFunc (Fin 2) ℝ)
    intro h
    apply hd_poly
    apply hinj
    simpa [x, y] using h
  set d : MvRatFunc (Fin 2) ℝ := x ^ 2 + y ^ 2
  set a : MvRatFunc (Fin 2) ℝ := x * y * (x ^ 2 + y ^ 2 - 2)
  set b : MvRatFunc (Fin 2) ℝ := x * (y ^ 2 - 1)
  set c : MvRatFunc (Fin 2) ℝ := y * (x ^ 2 - 1)
  have heq :
      algebraMap (MvPolynomial (Fin 2) ℝ) (MvRatFunc (Fin 2) ℝ)
        (1 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 +
          MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 -
          3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2) =
      (x * a / d) ^ 2 + (y * a / d) ^ 2 + (x * b / d) ^ 2 + (y * b / d) ^ 2 +
        (x * c / d) ^ 2 + (y * c / d) ^ 2 := by
    have hmap :
        algebraMap (MvPolynomial (Fin 2) ℝ) (MvRatFunc (Fin 2) ℝ)
          (1 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 +
            MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 -
            3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2) =
        1 + x ^ 2 * y ^ 4 + x ^ 4 * y ^ 2 - 3 * x ^ 2 * y ^ 2 := by
      simp [x, y, map_ofNat]
    rw [hmap]
    have hd' : d ≠ 0 := hd
    field_simp [hd']
    simp only [d, a, b, c]
    ring
  rw [heq]
  exact (((((isSumSq_sq _).add (isSumSq_sq _)).add (isSumSq_sq _)).add
    (isSumSq_sq _)).add (isSumSq_sq _)).add (isSumSq_sq _)

private lemma rename_castSucc_isSumSq (k : ℕ) (f : MvPolynomial (Fin k) ℝ)
    (hf : IsSumSq (algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) f)) :
    IsSumSq (algebraMap (MvPolynomial (Fin (k + 1)) ℝ) (MvRatFunc (Fin (k + 1)) ℝ)
      (MvPolynomial.rename Fin.castSucc f)) := by
  have hinj : Function.Injective (MvPolynomial.rename (R := ℝ) (Fin.castSucc : Fin k → Fin (k + 1))) :=
    MvPolynomial.rename_injective _ (Fin.castSucc_injective k)
  let φ : MvRatFunc (Fin k) ℝ →+* MvRatFunc (Fin (k + 1)) ℝ :=
    IsFractionRing.lift (g := (algebraMap (MvPolynomial (Fin (k + 1)) ℝ) (MvRatFunc (Fin (k + 1)) ℝ)).comp
      (MvPolynomial.rename (R := ℝ) Fin.castSucc).toRingHom)
      ((IsFractionRing.injective (MvPolynomial (Fin (k + 1)) ℝ) (MvRatFunc (Fin (k + 1)) ℝ)).comp hinj)
  have hcomm : φ (algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) f) =
      algebraMap (MvPolynomial (Fin (k + 1)) ℝ) (MvRatFunc (Fin (k + 1)) ℝ)
        (MvPolynomial.rename Fin.castSucc f) := by
    exact IsFractionRing.lift_algebraMap _ f
  rw [← hcomm]
  exact isSumSq_map φ hf

theorem main : H1 → H2 → type_of% @PfisterPythagorasNumber.pfister_problem.variants.lower_bound := by
  intro h1 h2
  have hex : ∀ r : ℕ, ∃ f : MvPolynomial (Fin (r + 2)) ℝ,
      IsSumSq (algebraMap (MvPolynomial (Fin (r + 2)) ℝ) (MvRatFunc (Fin (r + 2)) ℝ) f) ∧
      ¬ IsSumSqOfLength (r + 3)
        (algebraMap (MvPolynomial (Fin (r + 2)) ℝ) (MvRatFunc (Fin (r + 2)) ℝ) f) := by
    intro r
    induction r with
    | zero =>
      exact ⟨1 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 +
        MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 -
        3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2, motzkin_isSumSq, h1⟩
    | succ r ih =>
      obtain ⟨f, hsq, hnot⟩ := ih
      refine ⟨MvPolynomial.rename Fin.castSucc f + MvPolynomial.X (Fin.last (r + 2)) ^ 2, ?_, ?_⟩
      · rw [map_add, map_pow]
        exact (rename_castSucc_isSumSq (r + 2) f hsq).add (isSumSq_sq _)
      · exact h2 (r + 2) (r + 3) f hnot
  intro n hn p hp
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨f, hsq, hnot⟩ := hex r
  by_contra hlt
  have hle : p ≤ r + 3 := by omega
  exact hnot ((hp _ hsq).of_le hle)

end Proof

end OMA.R_PfisterPythagorasNumber_pfister_problem_variants_lower_bound_R1

section

open Polynomial

private lemma formally_real_mvpoly {k n : ℕ} (p : Fin n → MvPolynomial (Fin k) ℝ)
    (hp : ∑ i, p i * p i = 0) : ∀ i, p i = 0 := by
  have hev : ∀ (x : Fin k → ℝ) (i : Fin n), MvPolynomial.eval x (p i) = 0 := by
    intro x
    have hsum : ∑ i : Fin n, MvPolynomial.eval x (p i) ^ 2 = 0 := by
      have h0 := congrArg (MvPolynomial.eval x) hp
      simpa [map_sum, map_mul, pow_two] using h0
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).1 hsum
    exact fun i => sq_eq_zero_iff.1 (hsq i (Finset.mem_univ i))
  intro i
  exact MvPolynomial.funext fun x => by simpa using hev x i

private lemma formally_real_mvratfunc {k n : ℕ} (c : Fin n → MvRatFunc (Fin k) ℝ)
    (hc : ∑ i, c i * c i = 0) : ∀ i, c i = 0 := by
  choose num den hden hfrac using fun i => IsFractionRing.div_surjective (MvPolynomial (Fin k) ℝ) (c i)
  let B : MvPolynomial (Fin k) ℝ := ∏ j : Fin n, den j
  have hB : B ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => mem_nonZeroDivisors_iff_ne_zero.1 (hden j)
  let p : Fin n → MvPolynomial (Fin k) ℝ := fun i => num i * ∏ j ∈ Finset.univ.erase i, den j
  have hp_eq : ∀ i, algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) (p i) =
      algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) B * c i := by
    intro i
    have hBi : B = den i * ∏ j ∈ Finset.univ.erase i, den j := by
      dsimp only [B]
      rw [← Finset.mul_prod_erase Finset.univ den (Finset.mem_univ i)]
    have hdi0 : algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) (den i) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
        (mem_nonZeroDivisors_iff_ne_zero.1 (hden i))
    rw [← hfrac i]
    simp only [p, map_mul, map_prod, hBi]
    field_simp [hdi0]
  have hp_sum : ∑ i, p i * p i = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ)
    simp only [map_sum, map_mul, map_zero]
    have hmul : ∑ i : Fin n, algebraMap _ (MvRatFunc (Fin k) ℝ) (p i) *
          algebraMap _ (MvRatFunc (Fin k) ℝ) (p i) =
        algebraMap _ (MvRatFunc (Fin k) ℝ) B * algebraMap _ (MvRatFunc (Fin k) ℝ) B *
          ∑ i : Fin n, c i * c i := by
      simp only [hp_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hc, mul_zero] at hmul
    exact hmul
  have hp0 := formally_real_mvpoly p hp_sum
  have hBK : algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) B ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hB
  intro i
  have hmul := hp_eq i
  rw [hp0 i, map_zero] at hmul
  exact (mul_eq_zero.1 hmul.symm).resolve_left hBK

private lemma coeff_two_mul_sq {K : Type*} [CommRing K] {D : ℕ} {f : Polynomial K}
    (hf : f.natDegree ≤ D) : (f * f).coeff (2 * D) = f.coeff D * f.coeff D := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (D, D)]
  · rintro ⟨a, b⟩ hab hne
    have hab' : a + b = 2 * D := by simpa using hab
    have hne' : a ≠ D ∨ b ≠ D := by
      by_contra h
      push Not at h
      exact hne (Prod.ext h.1 h.2)
    have hcases : D < a ∨ D < b := by omega
    rcases hcases with ha | hb
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf ha), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf hb), mul_zero]
  · intro h
    exfalso
    apply h
    simp [Nat.two_mul]

private lemma formally_real_poly {k n : ℕ} (s : Fin n → Polynomial (MvRatFunc (Fin k) ℝ))
    (hs : ∑ i, s i * s i = 0) : ∀ i, s i = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨i0, hi0⟩ := hne
  let D : ℕ := Finset.univ.sup fun i => (s i).natDegree
  have hle : ∀ i, (s i).natDegree ≤ D := fun i =>
    Finset.le_sup (f := fun i => (s i).natDegree) (Finset.mem_univ i)
  have hsum : ∑ i : Fin n, (s i).coeff D * (s i).coeff D = 0 := by
    have hcoeff := congrArg (fun p => Polynomial.coeff p (2 * D)) hs
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcoeff
    have hsq : ∑ i : Fin n, (s i * s i).coeff (2 * D) =
        ∑ i : Fin n, (s i).coeff D * (s i).coeff D :=
      Finset.sum_congr rfl fun i _ => coeff_two_mul_sq (hle i)
    rwa [hsq] at hcoeff
  have hc0 := formally_real_mvratfunc (fun i => (s i).coeff D) hsum
  have hD_mem : ∃ i, (s i).natDegree = D := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i0, Finset.mem_univ i0⟩
      (fun i => (s i).natDegree)
    exact ⟨j, hj.symm⟩
  obtain ⟨j, hj⟩ := hD_mem
  have hj0 : s j ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hj
    have hle0 := hle i0
    rw [← hj] at hle0
    have hdeg0 : (s i0).natDegree = 0 := Nat.eq_zero_of_le_zero hle0
    have hs0 := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc_i0 := hc0 i0
    rw [← hj] at hc_i0
    exact hi0 (by rw [hs0, hc_i0, map_zero])
  have hlead := hc0 j
  rw [← hj] at hlead
  exact hj0 (Polynomial.leadingCoeff_eq_zero.1 hlead)

private lemma cassels_descent {k m : ℕ} (A : Polynomial (MvRatFunc (Fin k) ℝ))
    (q : Polynomial (MvRatFunc (Fin k) ℝ)) (hq0 : q ≠ 0) (hq1 : 1 ≤ q.natDegree)
    (p : Fin m → Polynomial (MvRatFunc (Fin k) ℝ))
    (heq : q * q * A = ∑ i, p i * p i) :
    ∃ q' : Polynomial (MvRatFunc (Fin k) ℝ), q' ≠ 0 ∧ q'.natDegree < q.natDegree ∧
      ∃ p' : Fin m → Polynomial (MvRatFunc (Fin k) ℝ),
        q' * q' * A = ∑ i, p' i * p' i := by
  let K := MvRatFunc (Fin k) ℝ
  let r : Fin m → Polynomial K := fun i => p i / q
  let s : Fin m → Polynomial K := fun i => p i % q
  have hdiv : ∀ i, p i = q * r i + s i := fun i => (EuclideanDomain.div_add_mod (p i) q).symm
  by_cases hs0 : ∀ i, s i = 0
  · refine ⟨1, one_ne_zero, by simpa using (by omega : 0 < q.natDegree), r, ?_⟩
    have hmul : q * q * A = q * q * ∑ i : Fin m, r i * r i := by
      rw [heq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hp_eq : p i = q * r i := by simpa [hs0 i] using hdiv i
      rw [hp_eq]; ring
    simpa using mul_left_cancel₀ (mul_ne_zero hq0 hq0) hmul
  · have hs_ne : ∃ i, s i ≠ 0 := by push Not at hs0; exact hs0
    let S : Polynomial K := ∑ i, s i * s i
    have hS0 : S ≠ 0 := by
      intro hS
      obtain ⟨i0, hi0⟩ := hs_ne
      exact hi0 (formally_real_poly s hS i0)
    have hS_deg : S.natDegree < 2 * q.natDegree := by
      have hs_deg : ∀ i : Fin m, (s i * s i).natDegree ≤ 2 * (q.natDegree - 1) := by
        intro i
        by_cases hsi : s i = 0
        · simp [hsi]
        · have hlt : (s i).natDegree < q.natDegree :=
            Polynomial.natDegree_mod_lt (p i) (by omega : q.natDegree ≠ 0)
          rw [Polynomial.natDegree_mul hsi hsi]
          omega
      calc
        S.natDegree ≤ Finset.fold max 0 (Polynomial.natDegree ∘ fun i => s i * s i) Finset.univ :=
          Polynomial.natDegree_sum_le Finset.univ _
        _ ≤ 2 * (q.natDegree - 1) := by
          rw [Finset.fold_max_le]
          refine ⟨by omega, fun i _ => hs_deg i⟩
        _ < 2 * q.natDegree := by omega
    let QV : Polynomial K := A - ∑ i, r i * r i
    let BUV : Polynomial K := 2 * (A * q - ∑ i, p i * r i)
    let q' : Polynomial K := QV * q - BUV
    let p' : Fin m → Polynomial K := fun i => QV * p i - BUV * r i
    have hQ_new : q' * q' * A = ∑ i, p' i * p' i := by
      have hid : q' * q' * A - ∑ i, p' i * p' i =
          QV * QV * (q * q * A - ∑ i, p i * p i) -
          QV * BUV * (2 * (A * q - ∑ i, p i * r i) - BUV) +
          BUV * BUV * ((A - ∑ i, r i * r i) - QV) := by
        have hsub : ∀ i, p' i * p' i =
            QV * QV * (p i * p i) - 2 * QV * BUV * (p i * r i) + BUV * BUV * (r i * r i) := by
          intro i; dsimp [p']; ring
        simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        dsimp [q']
        ring
      have hzero : q' * q' * A - ∑ i, p' i * p' i = 0 := by
        rw [hid, heq]
        dsimp [QV, BUV]
        ring
      exact sub_eq_zero.1 hzero
    have hprod : -q' * q = S := by
      have hid : -q' * q = (q * q * A - ∑ i, p i * p i) + ∑ i, (p i - q * r i) * (p i - q * r i) := by
        have hsub : ∀ i, (p i - q * r i) * (p i - q * r i) =
            p i * p i - 2 * q * (p i * r i) + q * q * (r i * r i) := by
          intro i; ring
        simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        dsimp [q', QV, BUV]
        ring
      rw [hid, heq, sub_self, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsi : p i - q * r i = s i := by
        have := hdiv i
        linear_combination this
      rw [hsi]
    have hq'0 : q' ≠ 0 := by
      intro hz
      rw [hz, neg_zero, zero_mul] at hprod
      exact hS0 hprod.symm
    have hdeg_lt : q'.natDegree < q.natDegree := by
      have hm := Polynomial.natDegree_mul (neg_ne_zero.2 hq'0) hq0
      rw [Polynomial.natDegree_neg, hprod] at hm
      omega
    exact ⟨q', hq'0, hdeg_lt, p', hQ_new⟩

private noncomputable abbrev splitVars (k : ℕ) : MvPolynomial (Fin (k + 1)) ℝ →+*
    Polynomial (MvRatFunc (Fin k) ℝ) :=
  (Polynomial.mapRingHom (algebraMap _ _)).comp (MvPolynomial.finSuccEquiv ℝ k).toRingHom

private lemma polynomial_witness {k m : ℕ} (G : MvPolynomial (Fin (k + 1)) ℝ)
    (hs : IsSumSqOfLength m (algebraMap _ (MvRatFunc (Fin (k + 1)) ℝ) G)) :
    ∃ p : Fin m → Polynomial (MvRatFunc (Fin k) ℝ),
      splitVars k G = ∑ i, p i * p i := by
  obtain ⟨g, hg⟩ := hs
  choose num den hden hfrac using fun i =>
    IsFractionRing.div_surjective (MvPolynomial (Fin (k + 1)) ℝ) (g i)
  let Q : MvPolynomial (Fin (k + 1)) ℝ := ∏ j : Fin m, den j
  have hQ0 : Q ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => mem_nonZeroDivisors_iff_ne_zero.1 (hden j)
  let P : Fin m → MvPolynomial (Fin (k + 1)) ℝ :=
    fun i => num i * ∏ j ∈ Finset.univ.erase i, den j
  have hP_eq : ∀ i, algebraMap (MvPolynomial (Fin (k + 1)) ℝ) (MvRatFunc (Fin (k + 1)) ℝ) (P i) =
      algebraMap (MvPolynomial (Fin (k + 1)) ℝ) (MvRatFunc (Fin (k + 1)) ℝ) Q * g i := by
    intro i
    have hQi : Q = den i * ∏ j ∈ Finset.univ.erase i, den j := by
      dsimp only [Q]
      rw [← Finset.mul_prod_erase Finset.univ den (Finset.mem_univ i)]
    have hdi0 : algebraMap (MvPolynomial (Fin (k + 1)) ℝ) (MvRatFunc (Fin (k + 1)) ℝ) (den i) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
        (mem_nonZeroDivisors_iff_ne_zero.1 (hden i))
    rw [← hfrac i]
    simp only [P, map_mul, map_prod, hQi]
    field_simp [hdi0]
  have hpoly_eq : Q * Q * G = ∑ i : Fin m, P i * P i := by
    apply IsFractionRing.injective (MvPolynomial (Fin (k + 1)) ℝ) (MvRatFunc (Fin (k + 1)) ℝ)
    simp only [map_sum, map_mul]
    calc
      algebraMap _ _ Q * algebraMap _ _ Q * algebraMap _ _ G
          = algebraMap _ _ Q * algebraMap _ _ Q * ∑ i : Fin m, g i * g i := by
              rw [hg]
      _ = ∑ i : Fin m, algebraMap _ _ (P i) * algebraMap _ _ (P i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hP_eq i]
          ring
  let α : MvPolynomial (Fin (k + 1)) ℝ ≃ₐ[ℝ] Polynomial (MvPolynomial (Fin k) ℝ) :=
    MvPolynomial.finSuccEquiv ℝ k
  let Φ : MvPolynomial (Fin (k + 1)) ℝ →+* Polynomial (MvRatFunc (Fin k) ℝ) :=
    (Polynomial.mapRingHom (algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ))).comp
      α.toRingHom
  have hΦ_inj : Function.Injective Φ :=
    (Polynomial.map_injective _
      (IsFractionRing.injective (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ))).comp α.injective
  have hsol : ∃ q : Polynomial (MvRatFunc (Fin k) ℝ), q ≠ 0 ∧
      ∃ p : Fin m → Polynomial (MvRatFunc (Fin k) ℝ),
        q * q * (Φ G) = ∑ i, p i * p i := by
    refine ⟨Φ Q, fun h => hQ0 (hΦ_inj (by simpa using h)), fun i => Φ (P i), ?_⟩
    have hmap := congrArg Φ hpoly_eq
    simpa only [map_mul, map_sum] using hmap
  have hex_deg : ∃ d : ℕ, ∃ q : Polynomial (MvRatFunc (Fin k) ℝ), q ≠ 0 ∧ q.natDegree = d ∧
      ∃ p : Fin m → Polynomial (MvRatFunc (Fin k) ℝ),
        q * q * (Φ G) = ∑ i, p i * p i := by
    obtain ⟨q, hq0, p, hp⟩ := hsol
    exact ⟨q.natDegree, q, hq0, rfl, p, hp⟩
  classical
  let d := Nat.find hex_deg
  obtain ⟨q, hq0, hq_deg, p, heq⟩ := Nat.find_spec hex_deg
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · obtain ⟨c, rfl⟩ : ∃ c, q = Polynomial.C c :=
      ⟨q.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero (by omega)⟩
    have hc : c ≠ 0 := by simpa using hq0
    refine ⟨fun i => Polynomial.C c⁻¹ * p i, ?_⟩
    calc
      Φ G = Polynomial.C (c⁻¹ * c⁻¹) * (Polynomial.C c * Polynomial.C c * Φ G) := by
        simp only [← mul_assoc, ← Polynomial.C_mul]
        have hh : c⁻¹*c⁻¹*c*c = 1 := by field_simp
        rw [hh, map_one, one_mul]
      _ = _ := by
        rw [heq, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_mul]
        ring
  · obtain ⟨q', hq'0, hlt, p', heq'⟩ := cassels_descent (Φ G) q hq0 (by omega) p heq
    exfalso
    exact Nat.find_min hex_deg (hq_deg ▸ hlt) ⟨q', hq'0, rfl, p', heq'⟩

private noncomputable abbrev x : MvRatFunc (Fin 1) ℝ :=
  algebraMap _ _ (MvPolynomial.X (0 : Fin 1) : MvPolynomial _ ℝ)

private lemma quartic_witness (h : ¬ OMA.R_PfisterPythagorasNumber_pfister_problem_variants_lower_bound_R1.H1) :
    ∃ p : Fin 3 → Polynomial (MvRatFunc (Fin 1) ℝ),
      (Polynomial.C (x ^ 2) * Polynomial.X ^ 4 + Polynomial.C (x ^ 2 * (x ^ 2 - 3)) *
        Polynomial.X ^ 2 + 1 = ∑ i, p i * p i) ∧ ∀ i, (p i).natDegree ≤ 2 := by
  classical
  unfold OMA.R_PfisterPythagorasNumber_pfister_problem_variants_lower_bound_R1.H1 at h
  obtain ⟨p, hp⟩ := polynomial_witness (k := 1) _ (not_not.mp h)
  let F : Polynomial (MvRatFunc (Fin 1) ℝ) :=
    Polynomial.C (x ^ 2) * Polynomial.X ^ 4 + Polynomial.C (x ^ 2 * (x ^ 2 - 3)) *
      Polynomial.X ^ 2 + 1
  have h0 : splitVars 1 (MvPolynomial.X 0) = Polynomial.X := by
    change Polynomial.map _ (MvPolynomial.finSuccEquiv ℝ 1 (MvPolynomial.X 0)) = _
    rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]
  have h1 : splitVars 1 (MvPolynomial.X 1) = Polynomial.C x := by
    change Polynomial.map _ (MvPolynomial.finSuccEquiv ℝ 1 (MvPolynomial.X (0 : Fin 1).succ)) = _
    rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  have heq : F = ∑ i, p i * p i := by
    rw [← hp]
    simp only [F, map_add, map_one, map_sub, map_pow, map_mul, map_ofNat, h0, h1]
    ring
  have hA_deg : F.natDegree ≤ 4 := by
    dsimp [F]
    compute_degree
  have hp_deg : ∀ i : Fin 3, (p i).natDegree ≤ 2 := by
    by_contra hgt
    push Not at hgt
    let D : ℕ := Finset.univ.sup fun i => (p i).natDegree
    have hD2 : 3 ≤ D := by
      obtain ⟨i1, hi1⟩ := hgt
      exact le_trans hi1 (Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_univ i1))
    have hle : ∀ i, (p i).natDegree ≤ D := fun i =>
      Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_univ i)
    have hcoeff0 : F.coeff (2 * D) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hsum : ∑ i : Fin 3, (p i).coeff D * (p i).coeff D = 0 := by
      have hc := congrArg (fun r => Polynomial.coeff r (2 * D)) heq
      rw [hcoeff0, Polynomial.finsetSum_coeff] at hc
      have hsq : ∑ i : Fin 3, (p i * p i).coeff (2 * D) =
          ∑ i : Fin 3, (p i).coeff D * (p i).coeff D :=
        Finset.sum_congr rfl fun i _ => coeff_two_mul_sq (hle i)
      exact hsq.symm.trans hc.symm
    have hc_zero := formally_real_mvratfunc (fun i => (p i).coeff D) hsum
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => (p i).natDegree)
    have hj0 : p j ≠ 0 := by
      intro hz
      rw [hz, Polynomial.natDegree_zero] at hj
      omega
    have hlead := hc_zero j
    dsimp only [D] at hlead
    rw [hj] at hlead
    exact hj0 (Polynomial.leadingCoeff_eq_zero.1 hlead)
  exact ⟨p, heq, hp_deg⟩

private def dot3 {K : Type*} [CommRing K] (a b : Fin 3 → K) : K :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

private lemma gram_three {K : Type*} [CommRing K] (a b c : Fin 3 → K)
    (hab : dot3 a b = 0) (hbc : dot3 b c = 0) :
    ∃ w, w ^ 2 = (dot3 a a * dot3 c c - dot3 a c ^ 2) * dot3 b b := by
  refine ⟨a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
    a 2 * (b 0 * c 1 - b 1 * c 0), ?_⟩
  linear_combination (norm := (unfold dot3; ring))
    (2 * dot3 a c * dot3 b c - dot3 a b * dot3 c c) * hab -
    (dot3 a a * dot3 b c) * hbc

private lemma coefficient_relations (p : Fin 3 → Polynomial (MvRatFunc (Fin 1) ℝ))
    (heq : Polynomial.C (x ^ 2) * Polynomial.X ^ 4 + Polynomial.C (x ^ 2 * (x ^ 2 - 3)) *
      Polynomial.X ^ 2 + 1 = ∑ i, p i * p i)
    (hd : ∀ i, (p i).natDegree ≤ 2) :
    let a := fun i => (p i).coeff 2
    let b := fun i => (p i).coeff 1
    let c := fun i => (p i).coeff 0
    dot3 a a = x^2 ∧ dot3 a b = 0 ∧ dot3 b b + 2 * dot3 a c = x^2 * (x^2 - 3) ∧
      dot3 b c = 0 ∧ dot3 c c = 1 := by
  intro a b c
  have hp : ∀ i, p i = Polynomial.C (a i) * Polynomial.X ^ 2 +
      Polynomial.C (b i) * Polynomial.X + Polynomial.C (c i) := by
    intro i
    ext n
    rcases n with _ | _ | _ | n
    · simp [c]
    · simp [b]
    · simp [a]
    · have hz := Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (hd i) (by omega : 2 < n+3))
      simp [hz]
  have hs : ∀ i, p i * p i =
      Polynomial.C (a i * a i) * Polynomial.X^4 +
      Polynomial.C (2 * a i * b i) * Polynomial.X^3 +
      Polynomial.C (b i * b i + 2 * a i * c i) * Polynomial.X^2 +
      Polynomial.C (2 * b i * c i) * Polynomial.X + Polynomial.C (c i * c i) := by
    intro i
    rw [hp i]
    simp only [map_add, map_mul, map_ofNat]
    ring
  simp only [hs, Fin.sum_univ_three] at heq
  have hcoeff := fun n => congrArg (fun r : Polynomial (MvRatFunc (Fin 1) ℝ) => r.coeff n) heq
  have h4 := hcoeff 4
  have h3 := hcoeff 3
  have h2 := hcoeff 2
  have h1 := hcoeff 1
  have h0 := hcoeff 0
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C, Polynomial.coeff_one] at h4 h3 h2 h1 h0
  norm_num at h4 h3 h2 h1 h0
  unfold dot3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -h4
  · linear_combination -h3/2
  · linear_combination -h2
  · linear_combination -h1/2
  · linear_combination -h0

private noncomputable def specialize (t : ℝ) : MvPolynomial (Fin 1) ℝ →+* ℝ :=
  let e := MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)
  let coeff : MvRatFunc (Fin 0) ℝ →+* ℝ := IsFractionRing.lift (g := e.toRingHom) e.injective
  ((Polynomial.evalRingHom t).comp (Polynomial.mapRingHom coeff)).comp (splitVars 0)

private lemma specialize_X (t : ℝ) : specialize t (MvPolynomial.X 0) = t := by
  simp [specialize, splitVars, MvPolynomial.finSuccEquiv_X_zero]

private lemma specialize_nonneg (G : MvPolynomial (Fin 1) ℝ) {m : ℕ}
    (h : IsSumSqOfLength m (algebraMap _ (MvRatFunc (Fin 1) ℝ) G)) (t : ℝ) :
    0 ≤ specialize t G := by
  obtain ⟨p, hp⟩ := polynomial_witness G h
  let e := MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)
  let coeff : MvRatFunc (Fin 0) ℝ →+* ℝ := IsFractionRing.lift (g := e.toRingHom) e.injective
  let ev := (Polynomial.evalRingHom t).comp (Polynomial.mapRingHom coeff)
  change 0 ≤ ev (splitVars 0 G)
  rw [hp, map_sum]
  exact Finset.sum_nonneg fun i _ => by rw [map_mul]; exact mul_self_nonneg _

private lemma dot3_rep {K : Type*} [CommRing K] (a : Fin 3 → K) :
    IsSumSqOfLength 3 (dot3 a a) := ⟨a, by simp [Fin.sum_univ_three, dot3]⟩

private lemma cross_rep {K : Type*} [CommRing K] (a c : Fin 3 → K) :
    IsSumSqOfLength 3 (4 * (dot3 a a * dot3 c c - dot3 a c ^ 2)) := by
  refine ⟨![2*(a 0*c 1-a 1*c 0), 2*(a 1*c 2-a 2*c 1), 2*(a 2*c 0-a 0*c 2)], ?_⟩
  simp [Fin.sum_univ_three, dot3]
  ring

private lemma det_ne_zero (u w : MvRatFunc (Fin 1) ℝ)
    (hw : w ^ 2 = (4*x^2-u^2) * (x^2*(x^2-3)-u))
    (hs : IsSumSqOfLength 3 (4*x^2-u^2))
    (ht : IsSumSqOfLength 3 (x^2*(x^2-3)-u)) : w ≠ 0 := by
  intro hz
  rw [hz, zero_pow (by decide : 2 ≠ 0)] at hw
  rcases mul_eq_zero.mp hw.symm with hu | hu
  · have hh : (u-2*x)*(u+2*x) = 0 := by linear_combination -hu
    rcases mul_eq_zero.mp hh with he | he
    · rw [sub_eq_zero.mp he] at ht
      let X : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0
      have hh := specialize_nonneg (X^2*(X^2-3)-2*X)
        (m := 3) (by simpa [X, x, map_ofNat] using ht) 1
      norm_num [X, specialize_X, map_ofNat] at hh
    · have he' : u = -(2*x) := by linear_combination he
      rw [he'] at ht
      let X : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0
      have hh := specialize_nonneg (X^2*(X^2-3)- -(2*X))
        (m := 3) (by simpa [X, x, map_ofNat] using ht) (-1)
      norm_num [X, specialize_X, map_ofNat] at hh
  · rw [(sub_eq_zero.mp hu).symm] at hs
    let X : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0
    have hh := specialize_nonneg (4*X^2-(X^2*(X^2-3))^2)
      (m := 3) (by simpa [X, x, map_ofNat] using hs) 3
    norm_num [X, specialize_X, map_ofNat] at hh

 
theorem OMA.cep_of_point_classification
    (hE : ∀ u w : MvRatFunc (Fin 1) ℝ,
      w^2 = (u-2*x)*(u+2*x)*(u-x^2*(x^2-3)) → w = 0) :
    OMA.R_PfisterPythagorasNumber_pfister_problem_variants_lower_bound_R1.H1 := by
  by_contra hn
  obtain ⟨u, w, hw, hne, _, _⟩ := witness hn
  exact hne (hE u w hw)
where
  witness (hn : ¬ OMA.R_PfisterPythagorasNumber_pfister_problem_variants_lower_bound_R1.H1) :
      ∃ u w : MvRatFunc (Fin 1) ℝ,
        w^2 = (u-2*x)*(u+2*x)*(u-x^2*(x^2-3)) ∧ w ≠ 0 ∧
        IsSumSqOfLength 3 (4*x^2-u^2) ∧ IsSumSqOfLength 3 (x^2*(x^2-3)-u) := by
    obtain ⟨p, hp, hd⟩ := quartic_witness hn
    let a := fun i => (p i).coeff 2
    let b := fun i => (p i).coeff 1
    let c := fun i => (p i).coeff 0
    obtain ⟨haa, hab, hbb, hbc, hcc⟩ := coefficient_relations p hp hd
    obtain ⟨v, hv⟩ := gram_three a b c hab hbc
    let u := 2*dot3 a c
    have hb : dot3 b b = x^2*(x^2-3)-u := by linear_combination hbb
    change dot3 a a = _ at haa
    change dot3 c c = _ at hcc
    rw [haa, hcc, mul_one, hb] at hv
    have hw : (2*v)^2 = (4*x^2-u^2)*(x^2*(x^2-3)-u) := by
      dsimp [u] at hv ⊢
      linear_combination 4*hv
    have hs := cross_rep a c
    rw [haa, hcc, mul_one] at hs
    have hs' : IsSumSqOfLength 3 (4*x^2-u^2) := by
      rwa [show 4*x^2-u^2 = 4*(x^2-dot3 a c^2) by dsimp [u]; ring]
    have hw0 := det_ne_zero u (2*v) hw hs' (hb ▸ dot3_rep b)
    refine ⟨u, 2*v, ?_, hw0, hs', hb ▸ dot3_rep b⟩
    linear_combination hw

private noncomputable abbrev univPoly := MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)

private noncomputable abbrev univRat : MvRatFunc (Fin 1) ℝ →+* RatFunc ℝ :=
  IsFractionRing.lift (g := (algebraMap ℝ[X] (RatFunc ℝ)).comp univPoly.toRingHom)
    ((RatFunc.algebraMap_injective ℝ).comp univPoly.injective)

private lemma univRat_map (p : MvPolynomial (Fin 1) ℝ) :
    univRat (algebraMap _ _ p) = algebraMap _ _ (univPoly p) :=
  IsFractionRing.lift_algebraMap _ p

private lemma univRat_x : univRat x = algebraMap _ _ (X : ℝ[X]) := by
  rw [x, univRat_map]
  simp [univPoly, MvPolynomial.uniqueAlgEquiv_apply]

private lemma specialize_univ (p : ℝ[X]) (t : ℝ) :
    specialize t (univPoly.symm p) = p.eval t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.eval_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    congr 1
    · rw [show univPoly.symm (C a) = MvPolynomial.C a by simp [univPoly]]
      simp [specialize, splitVars, MvPolynomial.finSuccEquiv_apply,
        IsFractionRing.lift_algebraMap]
      exact MvPolynomial.coeff_zero_C (σ := Fin 0) a
    · rw [show univPoly.symm X = MvPolynomial.X 0 by simp [univPoly], specialize_X]

private lemma mul_sq_rep {F : Type*} [CommRing F] {z : F} {n : ℕ}
    (hz : IsSumSqOfLength n z) (d : F) : IsSumSqOfLength n (z*d^2) := by
  obtain ⟨a, rfl⟩ := hz
  refine ⟨fun i => a i * d, ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

 
private lemma cleared_real_bounds (u : MvRatFunc (Fin 1) ℝ)
    (hs : IsSumSqOfLength 3 (4*x^2-u^2)) (ht : IsSumSqOfLength 3 (x^2*(x^2-3)-u))
    (t : ℝ) :
    let P := (univRat u).num
    let Q := (univRat u).denom
    (P.eval t)^2 ≤ 4*t^2*(Q.eval t)^2 ∧
      P.eval t * Q.eval t ≤ t^2*(t^2-3)*(Q.eval t)^2 := by
  let P := (univRat u).num
  let Q := (univRat u).denom
  let ι := (algebraMap (MvPolynomial (Fin 1) ℝ) (MvRatFunc (Fin 1) ℝ)).comp univPoly.symm.toRingHom
  have hι (p : ℝ[X]) : univRat (ι p) = algebraMap _ _ p := by
    change univRat (algebraMap _ _ (univPoly.symm p)) = _
    rw [univRat_map, AlgEquiv.apply_symm_apply]
  have hX : ι X = x := univRat.injective ((hι X).trans univRat_x.symm)
  have hu : ι P = u * ι Q := by
    apply univRat.injective
    rw [hι, map_mul, hι]
    exact (div_eq_iff (RatFunc.algebraMap_ne_zero (univRat u).denom_ne_zero)).mp
      (univRat u).num_div_denom
  have H₁ := mul_sq_rep hs (ι Q)
  have H₂ := mul_sq_rep ht (ι Q)
  have e₁ : ι (4*X^2*Q^2-P^2) = (4*x^2-u^2)*(ι Q)^2 := by
    simp only [map_sub, map_mul, map_pow, map_ofNat, hX, hu]
    ring
  have e₂ : ι (X^2*(X^2-3)*Q^2-P*Q) = (x^2*(x^2-3)-u)*(ι Q)^2 := by
    simp only [map_sub, map_mul, map_pow, map_ofNat, hX, hu]
    ring
  rw [← e₁] at H₁
  rw [← e₂] at H₂
  have s₁ := specialize_nonneg (univPoly.symm (4*X^2*Q^2-P^2)) H₁ t
  have s₂ := specialize_nonneg (univPoly.symm (X^2*(X^2-3)*Q^2-P*Q)) H₂ t
  rw [specialize_univ] at s₁ s₂
  simpa [sub_nonneg, P, Q] using And.intro s₁ s₂

 
private lemma curve_denominators (u w : RatFunc ℝ) (a b c : ℝ[X])
    (hw : w^2 = (u-algebraMap _ _ a)*(u-algebraMap _ _ b)*(u-algebraMap _ _ c)) :
    ∃ S : ℝ[X], u.denom = S^2 ∧ w.denom = S^3 := by
  let F (e : ℝ[X]) := u.num - e*u.denom
  let N := F a * F b * F c
  have hf (e : ℝ[X]) : IsCoprime (F e) u.denom := by
    simpa only [F, IsCoprime.sub_mul_right_left_iff] using u.isCoprime_num_denom
  have hc : IsCoprime N u.denom := ((hf a).mul_left (hf b)).mul_left (hf c)
  have h : w.num^2 * u.denom^3 = N * w.denom^2 := by
    apply RatFunc.algebraMap_injective ℝ
    have hu := (div_eq_iff (RatFunc.algebraMap_ne_zero u.denom_ne_zero)).mp u.num_div_denom
    have hv := (div_eq_iff (RatFunc.algebraMap_ne_zero w.denom_ne_zero)).mp w.num_div_denom
    simp only [N, F, map_mul, map_sub, map_pow, hu, hv]
    linear_combination (algebraMap _ _ w.denom)^2 * (algebraMap _ _ u.denom)^3 * hw
  have h₁ : u.denom^3 ∣ w.denom^2 := hc.symm.pow_left.dvd_of_dvd_mul_left
    (h ▸ dvd_mul_left _ _)
  have h₂ : w.denom^2 ∣ u.denom^3 := w.isCoprime_num_denom.symm.pow_left.pow_right.dvd_of_dvd_mul_left
    (h.symm ▸ dvd_mul_left _ _)
  have he := Polynomial.eq_of_monic_of_associated (u.monic_denom.pow 3)
    (w.monic_denom.pow 2) (associated_of_dvd_dvd h₁ h₂)
  have hd : u.denom ∣ w.denom := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
    (by decide : 2 ≠ 0)).mp ((pow_dvd_pow u.denom (by decide : 2 ≤ 3)).trans h₁)
  obtain ⟨S, hS⟩ := hd
  rw [hS] at he
  have he' : u.denom^2 * u.denom = u.denom^2 * S^2 := by
    linear_combination he
  have hQ := mul_left_cancel₀ (pow_ne_zero 2 u.denom_ne_zero) he'
  refine ⟨S, hQ, ?_⟩
  rw [hS, hQ]
  ring

private lemma degree_bound (P Q : ℝ[X]) (hQ : Q ≠ 0)
    (hs : ∀ t : ℝ, (P.eval t)^2 ≤ 4*t^2*(Q.eval t)^2) :
    P.natDegree ≤ Q.natDegree + 1 := by
  let D : ℝ[X] := X*Q
  have hD : D ≠ 0 := mul_ne_zero X_ne_zero hQ
  suffices h : P.degree ≤ D.degree by
    simpa [D, natDegree_mul X_ne_zero hQ, Nat.add_comm] using natDegree_le_natDegree h
  by_contra! hlt
  have hlim := P.abs_div_tendsto_atTop_atTop_of_degree_gt D hlt hD
  obtain ⟨t, ht⟩ := (hlim.eventually_gt_atTop 2).exists
  have h := hs t
  have h' : |P.eval t| ≤ |2*D.eval t| := sq_le_sq.mp (by
    simp only [D, eval_mul, eval_X]
    nlinarith only [h])
  by_cases hz : D.eval t = 0
  · norm_num [hz] at ht
  · rw [abs_div, lt_div_iff₀ (abs_pos.mpr hz)] at ht
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h'
    linarith

private lemma denominator_degree (P S : ℝ[X]) (hroot : ∀ t : ℝ, S.eval t ≠ 0)
    (hd : P.natDegree ≤ (S^2).natDegree+1)
    (hb : ∀ t : ℝ, (P.eval t)^2 ≤ 4*t^2*(S.eval t)^4 ∧
      P.eval t ≤ t^2*(t^2-3)*(S.eval t)^2) :
    2 ≤ S.natDegree ∧ Even S.natDegree := by
  have hEven : Even S.natDegree := Nat.not_odd_iff_even.mp fun h => by
    let T := S * S.comp (-X)
    have hS : S ≠ 0 := fun he => hroot 0 (by simp [he])
    have hn : 0 < S.natDegree := by obtain ⟨k, hk⟩ := h; omega
    have hdT : 0 < T.degree := by
      apply natDegree_pos_iff_degree_pos.mp
      simp [T, natDegree_mul hS (mt comp_neg_X_eq_zero_iff.mp hS), natDegree_comp]
      omega
    have hT : T.leadingCoeff ≤ 0 := by
      simp [T, h.neg_one_pow]
      nlinarith [sq_nonneg S.leadingCoeff]
    obtain ⟨z, hz⟩ := ((T.tendsto_atBot_of_leadingCoeff_nonpos hdT hT).eventually_lt_atBot 0).exists
    have hzero : 0 ≤ T.eval 0 := by simpa [T] using mul_self_nonneg (S.eval 0)
    obtain ⟨r, hr⟩ := intermediate_value_univ z 0 T.continuous ⟨hz.le, hzero⟩
    have hprod : S.eval r * S.eval (-r) = 0 := by simpa [T] using hr
    exact (mul_ne_zero (hroot r) (hroot (-r))) hprod
  refine ⟨?_, hEven⟩
  by_contra! hlt
  obtain ⟨k, hk⟩ := hEven
  have hz : S.natDegree = 0 := by omega
  let c := S.coeff 0
  have hS : S = C c := eq_C_of_natDegree_eq_zero hz
  rw [hS, ← map_pow, natDegree_C] at hd
  obtain ⟨a, b, hP⟩ := exists_eq_X_add_C_of_natDegree_le_one hd
  have h₀ := (hb 0).1
  have hpos := (hb 1).2
  have hneg := (hb (-1)).2
  have hc := hroot 0
  simp [hS] at hc
  simp [hP] at h₀
  norm_num [hS, hP] at hpos hneg
  nlinarith [sq_pos_of_ne_zero hc]

 
theorem OMA.cep_polynomial_witness
    (hn : ¬ OMA.R_PfisterPythagorasNumber_pfister_problem_variants_lower_bound_R1.H1) :
    ∃ P S W : ℝ[X], W ≠ 0 ∧ IsCoprime P S ∧ (∀ t : ℝ, S.eval t ≠ 0) ∧
      P.natDegree ≤ (S^2).natDegree+1 ∧ 2 ≤ S.natDegree ∧ Even S.natDegree ∧
      W^2 = (P-2*X*S^2)*(P+2*X*S^2)*(P-X^2*(X^2-3)*S^2) ∧
      ∀ t : ℝ, (P.eval t)^2 ≤ 4*t^2*(S.eval t)^4 ∧
        P.eval t ≤ t^2*(t^2-3)*(S.eval t)^2 := by
  obtain ⟨u, w, hw, hnw, hs, ht⟩ := OMA.cep_of_point_classification.witness hn
  let U := univRat u
  let V := univRat w
  let ι := algebraMap ℝ[X] (RatFunc ℝ)
  have h : V^2 = (U-ι (2*X))*(U-ι (-(2*X)))*(U-ι (X^2*(X^2-3))) := by
    have he := congrArg univRat hw
    simpa only [U, V, ι, map_pow, map_mul, map_add, map_sub, map_neg, map_ofNat,
      univRat_x, sub_neg_eq_add] using he
  obtain ⟨S, hS, hV⟩ := curve_denominators U V _ _ _ h
  have hb (t : ℝ) := cleared_real_bounds u hs ht t
  have hb' (t : ℝ) : (U.num.eval t)^2 ≤ 4*t^2*(U.denom.eval t)^2 ∧
      U.num.eval t * U.denom.eval t ≤ t^2*(t^2-3)*(U.denom.eval t)^2 := hb t
  have hcop := U.isCoprime_num_denom
  rw [hS] at hcop
  have hcop' := (IsCoprime.pow_right_iff (by decide : 0 < 2)).mp hcop
  have hroot (t : ℝ) : S.eval t ≠ 0 := by
    intro hz
    have he := (hb' t).1
    rw [hS, eval_pow, hz] at he
    have hp : U.num.eval t = 0 := by nlinarith [sq_nonneg (U.num.eval t)]
    obtain ⟨a, b, hab⟩ := hcop'
    have := congrArg (eval t) hab
    simp [hp, hz] at this
  have hd : U.num.natDegree ≤ (S^2).natDegree+1 := by
    rw [← hS]
    exact degree_bound _ _ U.denom_ne_zero fun t => (hb' t).1
  have hbounds (t : ℝ) : (U.num.eval t)^2 ≤ 4*t^2*(S.eval t)^4 ∧
      U.num.eval t ≤ t^2*(t^2-3)*(S.eval t)^2 := by
    obtain ⟨ha, hb₂⟩ := hb' t
    rw [hS, eval_pow] at ha hb₂
    constructor
    · nlinarith only [ha]
    · apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (hroot t))
      nlinarith only [hb₂]
  obtain ⟨hdeg, heven⟩ := denominator_degree _ _ hroot hd hbounds
  refine ⟨U.num, S, V.num, RatFunc.num_ne_zero (fun he => hnw (univRat.injective
    (he.trans univRat.map_zero.symm))), hcop', hroot, hd, hdeg, heven, ?_, hbounds⟩
  · apply RatFunc.algebraMap_injective ℝ
    have hU := (div_eq_iff (RatFunc.algebraMap_ne_zero U.denom_ne_zero)).mp U.num_div_denom
    have hW := (div_eq_iff (RatFunc.algebraMap_ne_zero V.denom_ne_zero)).mp V.num_div_denom
    rw [hS, map_pow] at hU
    rw [hV, map_pow] at hW
    simp only [map_pow, map_mul, map_add, map_sub, map_ofNat, hU, hW]
    simp only [ι, map_neg, map_pow, map_mul, map_sub, map_ofNat] at h
    linear_combination (algebraMap _ _ S)^6 * h

private lemma linear_square_discriminant {a b L M N : ℝ}
    (h : ∀ t : ℝ, (a*t+b)^2 = L*t^2+M*t+N) : M^2-4*L*N = 0 := by
  have h₀ : b^2 = N := by simpa using h 0
  have h₁ : 2*a*b = M := by linear_combination (h 1 - h (-1))/2
  have h₂ : a^2 = L := by linear_combination (h 1 + h (-1))/2 - h 0
  rw [← h₀, ← h₁, ← h₂]
  ring

 
theorem OMA.cep_real_fibers (t : ℝ) :
    ∃ a b : ℝ, a^2 = (2-t)*(2*t^2+1)^2 + t*(t-1)^2*(2*t)^2 ∧
      b^2 = (2+t)*(2*t^2+1)^2 - t*(t+1)^2*(2*t)^2 := by
  have h₁ : 0 ≤ 8*t^2-t+2 := by nlinarith [sq_nonneg (16*t-1)]
  have h₂ : 0 ≤ 8*t^2+t+2 := by nlinarith [sq_nonneg (16*t+1)]
  refine ⟨_, _, (Real.sq_sqrt h₁).trans ?_, (Real.sq_sqrt h₂).trans ?_⟩ <;> ring

 
theorem OMA.cep_no_quadratic_system (p q r a b c d : ℝ)
    (hA : ∀ t : ℝ, (a*t+b)^2 =
      (2-t)*(t^2+p*t+q)^2+t*(t-1)^2*(t+r)^2)
    (hB : ∀ t : ℝ, (c*t+d)^2 =
      (2+t)*(t^2+p*t+q)^2-t*(t+1)^2*(t+r)^2) : False := by
  have hr : r = p := by
    linear_combination -(hA (-2)-4*hA (-1)+6*hA 0-4*hA 1+hA 2)/48
  subst r
  have hq : q = 1/2 := by
    linear_combination (-hA (-2)+2*hA (-1)-2*hA 1+hA 2)/24
  subst q
  have h₁ : (p^2+2*p-1/4)^2-4*(2+p)*(1/2) = 0 := by
    apply linear_square_discriminant (a := a) (b := b)
    intro t
    linear_combination hA t
  have h₂ : (-p^2+2*p+1/4)^2-4*(2-p)*(1/2) = 0 := by
    apply linear_square_discriminant (a := c) (b := d)
    intro t
    linear_combination hB t
  have f : (2*p+3)^2*(4*p^2+4*p-7) = 0 := by linear_combination 16*h₁
  have g : (2*p-3)^2*(4*p^2-4*p-7) = 0 := by linear_combination 16*h₂
  rcases mul_eq_zero.mp f with h | l
  · have hp : p = -(3/2) := by linarith [sq_eq_zero_iff.mp h]
    norm_num [hp] at g
  rcases mul_eq_zero.mp g with h | k
  · have hp : p = 3/2 := by linarith [sq_eq_zero_iff.mp h]
    norm_num [hp] at l
  have hp : p = 0 := by linarith
  norm_num [hp] at k

 
def OMA.cepCurve {R : Type*} [CommRing R] (e g : R) : WeierstrassCurve R :=
  ⟨0, -g, 0, -e^2, e^2*g⟩

theorem OMA.cep_invariants {R : Type*} [CommRing R] (e g : R) :
    (cepCurve e g).Δ = 64*e^2*(g-e)^2*(g+e)^2 ∧
    (cepCurve e g).c₄ = 16*(g^2+3*e^2) := by
  constructor <;> dsimp [cepCurve, WeierstrassCurve.Δ, WeierstrassCurve.c₄,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring

theorem OMA.cep_finite_chart {R : Type*} [CommRing R] (t : R) :
    (cepCurve (2*t) (t^2*(t^2-3))).Δ = 256*t^6*(t-2)^2*(t+2)^2*(t-1)^4*(t+1)^4 ∧
    (cepCurve (2*t) (t^2*(t^2-3))).c₄ = 16*t^2*(t^6-6*t^4+9*t^2+12) := by
  obtain ⟨h, k⟩ := cep_invariants (2*t) (t^2*(t^2-3))
  constructor <;> first | rw [h]; ring | rw [k]; ring

theorem OMA.cep_infinite_chart {R : Type*} [CommRing R] (z : R) :
    (cepCurve (2*z^3) (1-3*z^2)).Δ = 256*z^6*(2*z-1)^2*(2*z+1)^2*(z-1)^4*(z+1)^4 ∧
    (cepCurve (2*z^3) (1-3*z^2)).c₄ = 16*(1-6*z^2+9*z^4+12*z^6) := by
  obtain ⟨h, k⟩ := cep_invariants (2*z^3) (1-3*z^2)
  constructor <;> first | rw [h]; ring | rw [k]; ring

theorem OMA.cep_imaginary_section {R : Type*} [CommRing R] (t i : R) (hi : i^2 = -1) :
    (i*t^2*(t^2-4))^2 = (t^2-2*t)*(t^2+2*t)*(t^2-t^2*(t^2-3)) := by
  linear_combination t^4*(t^2-4)^2*hi

 















namespace OMA

 


theorem cep_twist_picard_fuchs {K : Type*} [Field K] [CharZero K]
    (Ds Du : Derivation ℚ K K) (s u : K)
    (hss : Ds s = 1) (hsu : Ds u = 0) (hus : Du s = 0) (huu : Du u = 1) :
    let F := (u^2 - 4*s^3)*(u - s^2*(s-3))
    let A := 4*s^2*(s-4)*(s-1)
    let B := 4*s*(4*s^2-15*s+8)
    let C₀ := 3*(3*s^2-7*s+1)
    let H := -72*s^7*(s-1) + 12*s^5*(3*s^3-28*s^2+73*s-60)*u +
      6*s^3*(9*s^2-s-20)*u^2 + 12*s^2*(s^2-4*s+6)*u^3 -
      6*(3*s^2-7*s+1)*u^4
    A*(3*(Ds F)^2-2*F*Ds (Ds F)) - 2*B*F*Ds F + 4*C₀*F^2 =
      4*F*Du H - 6*(Du F)*H := by
  dsimp only
  have hnum (D : Derivation ℚ K K) (n : ℕ) [n.AtLeastTwo] :
      D (ofNat(n) : K) = 0 := D.map_natCast n
  simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    smul_eq_mul, nsmul_eq_mul, hnum, Derivation.map_one_eq_zero, map_zero, hss, hsu,
    hus, huu, mul_zero, mul_one, zero_add, add_zero, sub_zero, Nat.reduceSub, Nat.cast_ofNat, pow_one]
  ring

 
theorem cep_twist_cover_norm {R : Type*} [CommRing R] (s v w : R)
    (h : w^2 = -s^3*(s-1)^2*v^4 + 2*s^2*(s-3)*v^2 - (s-4)) :
    ((s-1)*w)^2 + s*(s*(s-1)^2*v^2-(s-3))^2 = 4 := by
  linear_combination (s-1)^2*h

 
theorem cep_twist_cover_point {K : Type*} [Field K] (s z : K)
    (hz : z^2 = 64*s^2+31*s+4) (hd : 2*s+1 ≠ 0) :
    let v := 2/(2*s+1)
    let w := z/(2*s+1)^2
    w^2 = -s^3*(s-1)^2*v^4 + 2*s^2*(s-3)*v^2 - (s-4) := by
  dsimp only
  field_simp [hd]
  linear_combination hz

 

theorem cep_twist_cover_real_fibers (s : ℝ) :
    ∃ v w : ℝ, w^2 = -s^3*(s-1)^2*v^4 + 2*s^2*(s-3)*v^2 - (s-4) := by
  by_cases hd : 2*s+1 = 0
  · refine ⟨0, Real.sqrt (4-s), ?_⟩
    rw [Real.sq_sqrt (by linarith : 0 ≤ 4-s)]
    ring
  · have hpos : 0 ≤ 64*s^2+31*s+4 := by nlinarith [sq_nonneg (128*s+31)]
    exact ⟨_, _, cep_twist_cover_point s _ (Real.sq_sqrt hpos) hd⟩

private lemma odd_top_coeff_of_square (T N : ℝ[X]) (d : ℕ)
    (h : T^2 = N) (hd : N.natDegree ≤ 2*d+1) : N.coeff (2*d+1) = 0 := by
  rw [← h, natDegree_pow] at hd
  apply coeff_eq_zero_of_natDegree_lt
  rw [← h, natDegree_pow]
  omega

 

theorem cep_twist_no_simple_fraction (a b : ℝ) (w : RatFunc ℝ) :
    w^2 ≠ algebraMap ℝ[X] (RatFunc ℝ)
      (-X^3*(X-1)^2*C (a^4) + 2*X^2*(X-3)*C (a^2)*(X+C b)^2 -
        (X-4)*(X+C b)^4) := by
  intro hw
  obtain ⟨T, rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := ℝ[X]) (by decide : 0 < 2) (hw ▸ isIntegral_algebraMap)
  rw [← map_pow] at hw
  have h := (RatFunc.algebraMap_injective ℝ) hw
  have c₅ := odd_top_coeff_of_square T _ 2 h (by compute_degree!)
  have l₅ : (-X^3*(X-1)^2*C (a^4) + 2*X^2*(X-3)*C (a^2)*(X+C b)^2 -
      (X-4)*(X+C b)^4).coeff 5 = -(a^2-1)^2 := by
    compute_degree <;> first | decide | ring
  rw [show 2*2+1 = 5 by decide, l₅] at c₅
  have ha : a^2 = 1 := by nlinarith
  have h₄ : a^4 = 1 := by linear_combination (a^2+1)*ha
  rw [ha, h₄, map_one] at h
  have h₃ : T^2 = -C ((2*b-1)^2)*X^3 - C (2*b^2*(2*b-9))*X^2 -
      C (b^3*(b-16))*X + C (4*b^4) := by
    rw [h]
    simp only [map_pow, map_sub, map_mul, map_ofNat, map_one]
    ring
  have c₃ := odd_top_coeff_of_square T _ 1 h₃ (by compute_degree!)
  have l₃ : (-C ((2*b-1)^2)*X^3 - C (2*b^2*(2*b-9))*X^2 -
      C (b^3*(b-16))*X + C (4*b^4)).coeff 3 = -(2*b-1)^2 := by
    compute_degree <;> first | decide | simp [coeff_zero_eq_eval_zero]
  rw [show 2*1+1 = 3 by decide, l₃] at c₃
  have hb : b = 1/2 := by nlinarith
  rw [hb] at h₃
  norm_num at h₃
  have hd : (T^2).natDegree ≤ 2 := by rw [h₃]; compute_degree!
  rw [natDegree_pow] at hd
  obtain ⟨m, n, hT⟩ := exists_eq_X_add_C_of_natDegree_le_one (show T.natDegree ≤ 1 by omega)
  have hk := linear_square_discriminant (a := m) (b := n) (L := 4)
    (M := 31/16) (N := 1/4) (by
      intro t
      have he := congrArg (eval t) h₃
      rw [hT] at he
      norm_num [eval_add, eval_mul, eval_pow, eval_sub] at he
      linarith)
  norm_num at hk

open Filter Topology in
 


theorem cep_period_obstruction (A C₀ f g df dg : ℝ → ℝ) (c : ℝ)
    (hf : ∀ x < 0, HasDerivAt f (df x) x) (hg : ∀ x < 0, HasDerivAt g (dg x) x)
    (hAf : ∀ x < 0, HasDerivAt (fun t => A t * df t) (-(C₀ x*f x)) x)
    (hAg : ∀ x < 0, HasDerivAt (fun t => A t * dg t) (c-C₀ x*g x) x)
    (hpos : ∀ x < 0, 0 < f x) :
    let W := fun t => f t*(A t*dg t) - g t*(A t*df t)
    ContinuousOn W (Set.Iic 0) → Tendsto W atBot (𝓝 (W 0)) → c = 0 := by
  intro W hc hl
  by_contra hn
  let G := fun t => c*W t
  have hG (x : ℝ) (hx : x < 0) : HasDerivAt G (c^2*f x) x := by
    have h := (((hf x hx).mul (hAg x hx)).sub ((hg x hx).mul (hAf x hx))).const_mul c
    convert h using 1 <;> first | rfl | ring
  have hmon : StrictMonoOn G (Set.Iic 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic 0) (continuousOn_const.mul hc)
    intro x hx
    rw [interior_Iic] at hx
    change 0 < deriv G x
    rw [(hG x hx).deriv]
    exact mul_pos (sq_pos_of_ne_zero hn) (hpos x hx)
  have hlim : Tendsto G atBot (𝓝 (G 0)) := tendsto_const_nhds.mul hl
  have hle : G 0 ≤ G (-1) := le_of_tendsto hlim <|
    (eventually_le_atBot (-1 : ℝ)).mono fun t ht =>
      hmon.monotoneOn (ht.trans (by norm_num)) (by norm_num [Set.mem_Iic]) ht
  exact (not_lt_of_ge hle) (hmon (by norm_num [Set.mem_Iic]) (by simp) (by norm_num))

 

theorem cep_twist_regular_kernel (g : PowerSeries ℝ) :
    let E := fun h : PowerSeries ℝ => PowerSeries.X * PowerSeries.derivative ℝ h
    let K := fun (a b c : ℝ) => a • E (E g) + b • E g + c • g
    K 16 16 3 = PowerSeries.X * (K 20 40 21 - PowerSeries.X * K 4 12 9) → g = 0 := by
  intro E K h
  have he (f : PowerSeries ℝ) (n : ℕ) :
      PowerSeries.coeff n (E f) = (n : ℝ) * PowerSeries.coeff n f := by
    cases n with
    | zero => simp [E, PowerSeries.coeff_zero_X_mul]
    | succ n =>
      rw [show E f = _ from rfl, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast
      ring
  have hk (a b c : ℝ) (n : ℕ) :
      PowerSeries.coeff n (K a b c) =
        (a*n^2 + b*n + c) * PowerSeries.coeff n g := by
    simp only [K, map_add, PowerSeries.coeff_smul, smul_eq_mul, he]
    ring
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn := congrArg (PowerSeries.coeff n) h
    rw [hk] at hn
    have hr : PowerSeries.coeff n (PowerSeries.X * (K 20 40 21 - PowerSeries.X * K 4 12 9)) = 0 := by
      cases n with
      | zero => exact PowerSeries.coeff_zero_X_mul _
      | succ n =>
        rw [PowerSeries.coeff_succ_X_mul, map_sub, hk, ih n (by omega), mul_zero]
        cases n with
        | zero => simp only [PowerSeries.coeff_zero_X_mul, sub_zero]
        | succ n => rw [PowerSeries.coeff_succ_X_mul, hk, ih n (by omega), mul_zero, sub_zero]
    exact (mul_eq_zero.mp (hn.trans hr)).resolve_left (by positivity)


 




















private lemma cep_nonsquare_of_negative_value (p : ℝ[X]) (a : ℝ)
    (ha : p.eval a < 0) (z : RatFunc ℝ) : z^2 ≠ algebraMap _ _ p := by
  intro hz
  obtain ⟨q, rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := ℝ[X]) (by decide : 0 < 2) (hz ▸ isIntegral_algebraMap)
  rw [← map_pow] at hz
  have he := congrArg (eval a) (RatFunc.algebraMap_injective ℝ hz)
  rw [eval_pow] at he
  linarith [sq_nonneg (q.eval a)]

private lemma cep_tangent_square {K : Type*} [Field K] {e g u w m r : K}
    (hp : w^2 = (u^2-e^2)*(u-g)) (hm : 2*w*m = 3*u^2-2*g*u-e^2)
    (hr : (r^2-e^2)*(r-g) = 0) (hur : u ≠ r) :
    ((w+m*(r-u))/(u-r))^2 = m^2+g-u-u-r := by
  field_simp [sub_ne_zero.mpr hur]
  linear_combination hp - (u-r)*hm + hr

open Classical in
 


theorem cep_double_nonzero_ordinate :
    let x : RatFunc ℝ := algebraMap ℝ[X] _ X
    let E := (cepCurve (2*x) (x^2*(x^2-3))).toAffine
    ∀ (u w : RatFunc ℝ) (h : E.Nonsingular u w), w ≠ 0 →
      ∃ (v z : RatFunc ℝ) (hv : E.Nonsingular v z), z ≠ 0 ∧
        WeierstrassCurve.Affine.Point.some u w h + WeierstrassCurve.Affine.Point.some u w h =
          WeierstrassCurve.Affine.Point.some v z hv := by
  classical
  intro x E u w h hw
  let e := 2*x
  let g := x^2*(x^2-3)
  have eqn {a b : RatFunc ℝ} (he : E.Equation a b) : b^2 = (a^2-e^2)*(a-g) := by
    have h' := (E.equation_iff ..).mp he
    change b^2+0*a*b+0*b = a^3+(-g)*a^2+(-e^2)*a+e^2*g at h'
    linear_combination h'
  have hp := eqn h.1
  have hy : w ≠ E.negY u w := by
    change w ≠ -w-0*u-0
    intro hn
    exact hw (by linear_combination hn/2)
  let m := E.slope u u w w
  have hm : 2*w*m = 3*u^2-2*g*u-e^2 := by
    dsimp only [m]
    rw [E.slope_of_Y_ne rfl hy]
    change 2*w*((3*u^2+2*(-g)*u+(-e^2)-0*w)/(w-(-w-0*u-0))) = _
    field_simp [hw]
    ring
  have hd := WeierstrassCurve.Affine.nonsingular_add h h (fun he => hy he.2)
  refine ⟨_, _, hd, ?_, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy⟩
  intro hz
  have hv := eqn hd.1
  rw [hz, zero_pow (by decide : 2 ≠ 0)] at hv
  let v := m^2+g-u-u
  have heq : E.addX u u m = v := by
    change m^2+0*m-(-g)-u-u = _
    simp [v]
  change 0 = ((E.addX u u m)^2-e^2)*(E.addX u u m-g) at hv
  rw [heq, show v^2-e^2 = (v-e)*(v+e) by ring] at hv
  have hs (r : RatFunc ℝ) (hr : (r^2-e^2)*(r-g) = 0) :
      ∃ z : RatFunc ℝ, z^2 = v-r := by
    have hur : u ≠ r := by
      intro hu
      rw [hu, hr] at hp
      exact hw (sq_eq_zero_iff.mp hp)
    exact ⟨_, cep_tangent_square hp hm hr hur⟩
  rcases mul_eq_zero.mp hv.symm with ha | hb
  · rcases mul_eq_zero.mp ha with h₁ | h₂
    · obtain ⟨z, hsq⟩ := hs (-e) (by ring)
      rw [sub_eq_zero.mp h₁] at hsq
      apply cep_nonsquare_of_negative_value (4*X) (-1) (by norm_num) z
      rw [hsq]
      simp only [e, x, map_mul, map_ofNat]
      ring
    · obtain ⟨z, hsq⟩ := hs e (by ring)
      rw [eq_neg_of_add_eq_zero_left h₂] at hsq
      apply cep_nonsquare_of_negative_value (-(4*X)) 1 (by norm_num) z
      rw [hsq]
      simp only [e, x, map_mul, map_neg, map_ofNat]
      ring
  · obtain ⟨z, hsq⟩ := hs e (by ring)
    rw [sub_eq_zero.mp hb] at hsq
    apply cep_nonsquare_of_negative_value (X^2*(X^2-3)-2*X) 1 (by norm_num) z
    simpa only [x, g, e, map_pow, map_sub, map_mul, map_ofNat] using hsq


 

 
def cepTwistCubic {R : Type*} [CommRing R] (s u : R) :=
  (u^2-4*s^3)*(u-s^2*(s-3))

 
def cepTwistPrimitiveNumerator {R : Type*} [CommRing R] (s u : R) :=
  -72*s^7*(s-1) + 12*s^5*(3*s^3-28*s^2+73*s-60)*u +
  6*s^3*(9*s^2-s-20)*u^2 + 12*s^2*(s^2-4*s+6)*u^3 -
  6*(3*s^2-7*s+1)*u^4

 

theorem cep_period_regular_chart {R : Type*} [CommRing R] (s t : R) :
    let e := s^2*(s-3)
    let es := 3*s^2-6*s
    let h := (t^2+e)^2-4*s^3
    let hs := 2*(t^2+e)*es-12*s^2
    let hss := 2*es^2+2*(t^2+e)*(6*s-6)-24*s
    let ht := 4*t*(t^2+e)
    let a := 6*s^3*(s-1)*(3*s^4-26*s^3+72*s^2-57*s+20)
    let b := -24*s^2*(s^2-4*s+6)
    let c := -6*(3*s^2-7*s+1)
    let D := t*(a+b*t^2+c*t^4)
    let Dt := a+3*b*t^2+5*c*t^4
    4*s^2*(s-4)*(s-1)*(3*hs^2-2*h*hss) -
      8*s*(4*s^2-15*s+8)*h*hs + 12*(3*s^2-7*s+1)*h^2 = 2*h*Dt-3*ht*D := by
  dsimp only
  ring

 


theorem cep_vertical_chart {R : Type*} [CommRing R] (s u : R) :
    let d := u^2-4*s^3
    let l := u-s^2*(s-3)
    let es := 3*s^2-6*s
    let fs := -12*s^2*l-d*es
    let fu := 2*u*l+d
    let fss := -24*s*l+24*s^2*es-d*(6*s-6)
    let fsu := -12*s^2-2*u*es
    let fuu := 2*l+4*u
    let A := 4*s^2*(s-4)*(s-1)
    let B := 4*s*(4*s^2-15*s+8)
    let K := 576*s^6*(4*s^5-40*s^4+141*s^3-205*s^2+92*s+11) -
      576*s^5*u*(12*s^3-82*s^2+163*s-87) -
      288*s^3*u^2*(s^4-7*s^3+6*s^2+24*s-21) +
      432*s^2*u^3*(s-3)*(3*s^2-7*s+1) - 324*u^4*(3*s^2-7*s+1)
    2*fu^3*cepTwistPrimitiveNumerator s u + A*fs^2*fu^2 -
      2*cepTwistCubic s u*(A*(fss*fu^2-2*fsu*fs*fu+fuu*fs^2)+B*fs*fu^2) =
      (cepTwistCubic s u)^2*K := by
  dsimp [cepTwistCubic, cepTwistPrimitiveNumerator]
  ring

 

theorem cep_base_infinity_chart {K : Type*} [Field K] (t U : K) (ht : t ≠ 0) :
    let s := t⁻¹
    let u := U/t^4
    let A := 4*s^2*(s-4)*(s-1)
    let B := 4*s*(4*s^2-15*s+8)
    let fs := -12*s^2*(u-s^2*(s-3))-(u^2-4*s^3)*(3*s^2-6*s)
    let fu := 2*u*(u-s^2*(s-3))+u^2-4*s^3
    let du := 4*s^3*U
    t^18*(cepTwistPrimitiveNumerator s u+(12*A*s^2*U+B*du)*cepTwistCubic s u-A*(du*fs+8*s^6*U^2*fu)) =
      -2*U^4*(35*t^2-21*t+1) - 20*U^3*t^2*(6*t^2-4*t+1) -
      2*U^2*t^5*(60*t^2-157*t+37) - 20*U*t^6*(36*t^3-79*t^2+36*t-5) +
      72*t^10*(t-1) := by
  dsimp [cepTwistCubic, cepTwistPrimitiveNumerator]
  field_simp
  ring

 


theorem cep_vertical_manin_numerator {R : Type*} [CommRing R]
    (A B H K w a j ass asu auu p q k l : R)
    (hK : 2*j^3*H + A*a^2*j^2 -
      2*w^2*(A*(ass*j^2-2*asu*a*j+auu*a^2)+B*a*j^2) = w^4*K)
    (h₁ : a+j*p = 2*w*k)
    (h₂ : ass+2*asu*p+auu*p^2+j*q = 2*k^2+2*w*l) :
    (2*H+2*(A*q+B*p)*w^2-A*(2*a*p+j*p^2))*j^3 =
      w^3*(w*K+4*(A*l+B*k)*j^2-8*A*(asu*j-auu*a)*k-8*A*auu*w*k^2) := by
  linear_combination hK + (2*A*w^2*j^2)*h₂ +
    (-A*j^2*(a+j*p+2*w*k)-4*A*w^2*asu*j -
      2*A*w^2*auu*(j*p-a+2*w*k)+2*B*w^2*j^2)*h₁

 


theorem cep_section_at_infinity {K : Type*} [Field K]
    (a b c da db dc A B z p q : K) (hz : z ≠ 0) :
    let u := 1/z^2
    let f := u^3+a*u^2+b*u+c
    let fs := da*u^2+db*u+dc
    let fu := 3*u^2+2*a*u+b
    let du := -2*p/z^3
    let ddu := 6*p^2/z^4-2*q/z^3
    let V := 1+a*z^2+b*z^4+c*z^6
    let Vs := da*z^2+db*z^4+dc*z^6
    let Vz := 2*a*z+4*b*z^3+6*c*z^5
    z^9*(2*(A*ddu+B*du)*f-A*(2*fs*du+fu*du^2)) =
      2*A*(Vz*p^2+2*Vs*p-2*V*q)-4*B*V*p := by
  dsimp only
  field_simp
  ring

 


theorem cep_twist_double_avoids_roots :
    let s : RatFunc ℝ := algebraMap ℝ[X] _ X
    let e := s^2*(s-3)
    let d := 4*s^3
    ∀ u w m : RatFunc ℝ, w^2 = (u^2-d)*(u-e) → 2*w*m = 3*u^2-2*e*u-d →
      let v := m^2+e-2*u
      (v^2-d)*(v-e) ≠ 0 := by
  intro s e d u w m hw hm v hv
  rcases mul_eq_zero.mp hv with hx | hx
  · apply cep_nonsquare_of_negative_value (4*X^3) (-1) (by norm_num) v
    simpa only [d, s, map_mul, map_ofNat, map_pow] using sub_eq_zero.mp hx
  · have hdup : ((u-e)^2-(e^2-d))^2 = 4*w^2*(v-e) := by
      dsimp [v]
      linear_combination (8*u)*hw -
        (3*u^2-2*e*u-d+2*w*m)*hm
    rw [hx, mul_zero] at hdup
    have hsq := sub_eq_zero.mp (sq_eq_zero_iff.mp hdup)
    apply cep_nonsquare_of_negative_value ((X^2*(X-3))^2-4*X^3) 2 (by norm_num) (u-e)
    simpa only [e, d, s, map_sub, map_mul, map_ofNat, map_pow] using hsq

noncomputable section
open Filter Topology Set MeasureTheory

private theorem cep_integral_deriv (f df : ℝ → ℝ → ℝ) (s : ℝ) (hs : s < 0)
    (hc : ∀ z < 0, Continuous (f z))
    (hdc : ∀ p : ℝ × ℝ, p.1 < 0 → ContinuousAt (fun q : ℝ × ℝ => df q.1 q.2) p)
    (hd : ∀ z < 0, ∀ t, HasDerivAt (fun a => f a t) (df z t) z) :
    HasDerivAt (fun a => ∫ t in (0:ℝ)..1, f a t) (∫ t in (0:ℝ)..1, df s t) s := by
  let S := Icc (s-1) (s/2)
  have hS : S ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hneg {z : ℝ} (hz : z ∈ S) : z < 0 := lt_of_le_of_lt hz.2 (by linarith)
  have hc' : ContinuousOn (fun q : ℝ × ℝ => df q.1 q.2) (S ×ˢ Icc 0 1) :=
    fun p hp => (hdc p (hneg hp.1)).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc'
  have hcont : Continuous (df s) := continuous_iff_continuousAt.mpr fun t =>
    (hdc (s,t) hs).comp (continuousAt_const.prodMk continuousAt_id)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => C) hS ?_ ((hc s hs).intervalIntegrable ..)
      hcont.aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hS] with a ha using (hc a (hneg ha)).aestronglyMeasurable
  · filter_upwards with t ht a ha
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    exact hC (a,t) ⟨ha, ht.1.le, ht.2⟩
  · filter_upwards with t _ a ha using hd a (hneg ha) t

private def cepCompactQ (s t : ℝ) := t^2+s^2*(s-3)*(1-t)^2
private def cepCompactH (s t : ℝ) := (cepCompactQ s t)^2-4*s^3*(1-t)^4
private def cepCompactHs (s t : ℝ) :=
  2*cepCompactQ s t*(3*s^2-6*s)*(1-t)^2-12*s^2*(1-t)^4
private def cepCompactHss (s t : ℝ) :=
  2*((3*s^2-6*s)*(1-t)^2)^2+2*cepCompactQ s t*(6*s-6)*(1-t)^2-24*s*(1-t)^4
private def cepCompactHt (s t : ℝ) :=
  2*cepCompactQ s t*(2*t-2*s^2*(s-3)*(1-t))+16*s^3*(1-t)^3

private theorem cepCompactH_pos {s : ℝ} (hs : s < 0) (t : ℝ) : 0 < cepCompactH s t := by
  by_cases ht : t = 1
  · simp [ht, cepCompactH, cepCompactQ]
  · have h := mul_pos (pow_pos (neg_pos.mpr hs) 3) (pow_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm ht))) 4)
    rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ (1-t)^4)] at h
    dsimp [cepCompactH]
    nlinarith [sq_nonneg (cepCompactQ s t)]

private def cepPa (s : ℝ) := 6*s^3*(s-1)*(3*s^4-26*s^3+72*s^2-57*s+20)
private def cepPb (s : ℝ) := -24*s^2*(s^2-4*s+6)
private def cepPc (s : ℝ) := -6*(3*s^2-7*s+1)
private def cepCompactD (s t : ℝ) :=
  cepPa s*t*(1-t)^5+cepPb s*t^3*(1-t)^3+cepPc s*t^5*(1-t)
private def cepCompactDt (s t : ℝ) :=
  cepPa s*((1-t)^5-5*t*(1-t)^4)+cepPb s*(3*t^2*(1-t)^3-3*t^3*(1-t)^2)+
  cepPc s*(5*t^4*(1-t)-t^5)
private def cepA (s : ℝ) := 4*s^2*(s-4)*(s-1)
private def cepB (s : ℝ) := 4*s*(4*s^2-15*s+8)
private def cepC (s : ℝ) := 3*(3*s^2-7*s+1)
private def cepDensity (s t : ℝ) := 2/Real.sqrt (cepCompactH s t)
private def cepDensityS (s t : ℝ) := -cepCompactHs s t/(Real.sqrt (cepCompactH s t))^3
private def cepFlux (s t : ℝ) := cepA s*cepDensityS s t
private def cepPrimitive (s t : ℝ) := cepCompactD s t/(Real.sqrt (cepCompactH s t))^3
private def cepPrimitiveT (s t : ℝ) :=
  (2*cepCompactH s t*cepCompactDt s t-3*cepCompactD s t*cepCompactHt s t)/
    (2*(Real.sqrt (cepCompactH s t))^5)

private theorem cep_compact_identity (s t : ℝ) :
    cepA s*(3*(cepCompactHs s t)^2-2*cepCompactH s t*cepCompactHss s t)-
      2*cepB s*cepCompactH s t*cepCompactHs s t+4*cepC s*(cepCompactH s t)^2 =
    2*cepCompactH s t*cepCompactDt s t-3*cepCompactHt s t*cepCompactD s t := by
  dsimp [cepA, cepB, cepC, cepCompactH, cepCompactQ, cepCompactHs, cepCompactHss,
    cepCompactHt, cepCompactD, cepCompactDt, cepPa, cepPb, cepPc]
  ring

private lemma cep_dhs (s t : ℝ) :
    HasDerivAt (fun a => cepCompactH a t) (cepCompactHs s t) s := by
  unfold cepCompactH cepCompactHs cepCompactQ
  have hi := hasDerivAt_id s
  have hc (c : ℝ) := hasDerivAt_const s c
  have he := (hi.fun_pow 2).fun_mul (hi.fun_sub (hc 3))
  have hq := (hc (t^2)).fun_add (he.fun_mul (hc ((1-t)^2)))
  apply ((hq.fun_pow 2).fun_sub (((hc 4).fun_mul (hi.fun_pow 3)).fun_mul (hc ((1-t)^4)))).congr_deriv
  norm_num
  ring

private lemma cep_dhss (s t : ℝ) :
    HasDerivAt (fun a => cepCompactHs a t) (cepCompactHss s t) s := by
  unfold cepCompactHss cepCompactHs cepCompactQ
  have hi := hasDerivAt_id s
  have hc (c : ℝ) := hasDerivAt_const s c
  have he := (hi.fun_pow 2).fun_mul (hi.fun_sub (hc 3))
  have hq := (hc (t^2)).fun_add (he.fun_mul (hc ((1-t)^2)))
  have hes := ((hc 3).fun_mul (hi.fun_pow 2)).fun_sub ((hc 6).fun_mul hi)
  have h₁ := (((hc 2).fun_mul hq).fun_mul hes).fun_mul (hc ((1-t)^2))
  apply (h₁.fun_sub (((hc 12).fun_mul (hi.fun_pow 2)).fun_mul (hc ((1-t)^4)))).congr_deriv
  norm_num
  ring

private lemma cep_dht (s t : ℝ) :
    HasDerivAt (cepCompactH s) (cepCompactHt s t) t := by
  unfold cepCompactHt cepCompactH cepCompactQ
  have hi := hasDerivAt_id t
  have hc (c : ℝ) := hasDerivAt_const t c
  have hz := (hc 1).fun_sub hi
  have hq := (hi.fun_pow 2).fun_add ((hc (s^2*(s-3))).fun_mul (hz.fun_pow 2))
  apply ((hq.fun_pow 2).fun_sub ((hc (4*s^3)).fun_mul (hz.fun_pow 4))).congr_deriv
  norm_num
  ring

private lemma cep_ddt (s t : ℝ) :
    HasDerivAt (cepCompactD s) (cepCompactDt s t) t := by
  unfold cepCompactD cepCompactDt
  have hi := hasDerivAt_id t
  have hc (c : ℝ) := hasDerivAt_const t c
  have hz := (hc 1).fun_sub hi
  have ha := ((hc (cepPa s)).fun_mul hi).fun_mul (hz.fun_pow 5)
  have hb := ((hc (cepPb s)).fun_mul (hi.fun_pow 3)).fun_mul (hz.fun_pow 3)
  have hd := ((hc (cepPc s)).fun_mul (hi.fun_pow 5)).fun_mul hz
  apply ((ha.fun_add hb).fun_add hd).congr_deriv
  norm_num
  ring

private lemma cep_da (s : ℝ) : HasDerivAt cepA (cepB s) s := by
  unfold cepA cepB
  have hi := hasDerivAt_id s
  have hc (c : ℝ) := hasDerivAt_const s c
  have h₁ := ((hc 4).fun_mul (hi.fun_pow 2)).fun_mul (hi.fun_sub (hc 4))
  apply (h₁.fun_mul (hi.fun_sub (hc 1))).congr_deriv
  norm_num
  ring

private lemma cep_density_deriv (s : ℝ) (hs : s < 0) (t : ℝ) :
    HasDerivAt (fun a => cepDensity a t) (cepDensityS s t) s := by
  have h := cepCompactH_pos hs t
  have hb := (Real.sqrt_pos.mpr h).ne'
  apply (((hasDerivAt_const s (2:ℝ)).fun_div ((cep_dhs s t).sqrt h.ne') hb)).congr_deriv
  dsimp only [cepDensityS]
  field_simp
  ring

private lemma cep_primitive_deriv (s : ℝ) (hs : s < 0) (t : ℝ) :
    HasDerivAt (cepPrimitive s) (cepPrimitiveT s t) t := by
  have h := cepCompactH_pos hs t
  have hb := (Real.sqrt_pos.mpr h).ne'
  apply ((cep_ddt s t).fun_div (((cep_dht s t).sqrt h.ne').fun_pow 3)
    (pow_ne_zero 3 hb)).congr_deriv
  dsimp only [cepPrimitiveT]
  have hsq := Real.sq_sqrt h.le
  generalize he : Real.sqrt (cepCompactH s t) = b at *
  rw [← hsq]
  field_simp
  ring

private lemma cep_flux_deriv (s : ℝ) (hs : s < 0) (t : ℝ) :
    HasDerivAt (fun a => cepFlux a t) (cepPrimitiveT s t-cepC s*cepDensity s t) s := by
  have h := cepCompactH_pos hs t
  have hb := (Real.sqrt_pos.mpr h).ne'
  apply ((cep_da s).fun_mul (((cep_dhss s t).neg).fun_div
    (((cep_dhs s t).sqrt h.ne').fun_pow 3) (pow_ne_zero 3 hb))).congr_deriv
  dsimp only [cepPrimitiveT, cepDensity, Pi.neg_apply]
  rw [show 3*cepCompactD s t*cepCompactHt s t = 3*cepCompactHt s t*cepCompactD s t by ring,
    ← cep_compact_identity]
  have hsq := Real.sq_sqrt h.le
  generalize he : Real.sqrt (cepCompactH s t) = b at *
  rw [← hsq]
  field_simp
  ring

private lemma cep_period_continuity (p : ℝ × ℝ) (hp : p.1 < 0) :
    ContinuousAt (fun q : ℝ × ℝ => cepDensity q.1 q.2) p ∧
    ContinuousAt (fun q : ℝ × ℝ => cepDensityS q.1 q.2) p ∧
    ContinuousAt (fun q : ℝ × ℝ => cepPrimitiveT q.1 q.2) p := by
  have hb := (Real.sqrt_pos.mpr (cepCompactH_pos hp p.2)).ne'
  dsimp [cepDensity, cepDensityS, cepPrimitiveT, cepCompactDt, cepCompactHt,
    cepCompactD, cepCompactHs, cepCompactH, cepCompactQ, cepPa, cepPb, cepPc] at *
  refine ⟨?_, ?_, ?_⟩ <;> fun_prop (disch := first | exact hb | positivity | exact pow_ne_zero _ hb |
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hb))

 
noncomputable def cepTwistPeriod (s : ℝ) := ∫ t in (0:ℝ)..1, cepDensity s t

 
noncomputable def cepTwistPeriodDeriv (s : ℝ) := ∫ t in (0:ℝ)..1, cepDensityS s t

 


theorem cep_positive_period :
    (∀ s < 0, 0 < cepTwistPeriod s) ∧
    (∀ s < 0, HasDerivAt cepTwistPeriod (cepTwistPeriodDeriv s) s) ∧
    (∀ s < 0, HasDerivAt (fun a => 4*a^2*(a-4)*(a-1)*cepTwistPeriodDeriv a)
      (-(3*(3*s^2-7*s+1)*cepTwistPeriod s)) s) := by
  have slices {F : ℝ → ℝ → ℝ} {s : ℝ}
      (h : ∀ t, ContinuousAt (fun p : ℝ × ℝ => F p.1 p.2) (s,t)) : Continuous (F s) :=
    continuous_iff_continuousAt.mpr fun t => (h t).comp (continuousAt_const.prodMk continuousAt_id)
  have hc (s : ℝ) (hs : s < 0) : Continuous (cepDensity s) :=
    slices (fun t => (cep_period_continuity (s,t) hs).1)
  have hc₁ (s : ℝ) (hs : s < 0) : Continuous (cepDensityS s) :=
    slices (fun t => (cep_period_continuity (s,t) hs).2.1)
  have hc₂ (s : ℝ) (hs : s < 0) : Continuous (cepPrimitiveT s) :=
    slices (fun t => (cep_period_continuity (s,t) hs).2.2)
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    exact intervalIntegral.intervalIntegral_pos_of_pos ((hc s hs).intervalIntegrable ..)
      (fun t => div_pos (by norm_num) (Real.sqrt_pos.mpr (cepCompactH_pos hs t))) zero_lt_one
  · intro s hs
    exact cep_integral_deriv _ _ s hs hc (fun p hp => (cep_period_continuity p hp).2.1)
      cep_density_deriv
  · intro s hs
    have h := cep_integral_deriv cepFlux (fun a t => cepPrimitiveT a t-cepC a*cepDensity a t)
      s hs (fun z hz => continuous_const.mul (hc₁ z hz)) (fun p hp =>
        (cep_period_continuity p hp).2.2.sub ((by unfold cepC; fun_prop :
          ContinuousAt (fun q : ℝ × ℝ => cepC q.1) p).mul (cep_period_continuity p hp).1))
      cep_flux_deriv
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
      (fun t _ => cep_primitive_deriv s hs t) ((hc₂ s hs).intervalIntegrable ..)
    have hz : ∫ t in (0:ℝ)..1, cepPrimitiveT s t = 0 := by
      simpa [cepPrimitive, cepCompactD] using hftc
    rw [intervalIntegral.integral_sub ((hc₂ s hs).intervalIntegrable ..)
      ((show Continuous (fun t => cepC s * cepDensity s t) from
        continuous_const.mul (hc s hs)).intervalIntegrable ..), hz,
      intervalIntegral.integral_const_mul, zero_sub] at h
    simpa only [cepFlux, intervalIntegral.integral_const_mul, cepA, cepC, cepTwistPeriodDeriv, cepTwistPeriod] using h

end


 

def cepNormalizedManin {R : Type*} [CommRing R] (s z p q : R) : R :=
  let l := 1-s^2*(s-3)*z
  let d := 1-4*s^3*z^2
  let a := 4*(s-4)*(s-1)
  let b := 4*(4*s^2-15*s+8)
  let h := -72*s^7*(s-1)*z^4+12*s^5*(3*s^3-28*s^2+73*s-60)*z^3+
    6*s^3*(9*s^2-s-20)*z^2+12*s^2*(s^2-4*s+6)*z-6*(3*s^2-7*s+1)
  let fs := -12*s^2*z^2*l-d*(3*s^2-6*s)*z
  2*h+2*(a*q+b*p)*d*l-a*(2*s*fs*p+(2*l+d)*p^2)

open Filter Topology in
 


theorem cep_manin_limit_at_zero (n : ℕ) (U V W : ℝ → ℝ)
    (hU : ContinuousAt U 0) (hV : ContinuousAt V 0) (hW : ContinuousAt W 0)
    (hu : U 0 ≠ 0) :
    Tendsto (fun s : ℝ => cepNormalizedManin s (s^n/U s)
      (s*V s/U s-n) (s^2*W s/U s-2*n*s*V s/U s+n*(n+1)))
      (𝓝 0) (𝓝 (-4*((2:ℝ)*n+1)*(2*n+3))) := by
  let f := fun s : ℝ => cepNormalizedManin s (s^n/U s)
    (s*V s/U s-n) (s^2*W s/U s-2*n*s*V s/U s+n*(n+1))
  have hc : ContinuousAt f 0 := by
    dsimp [f, cepNormalizedManin]
    fun_prop (disch := exact hu)
  have he : f 0 = -4*((2:ℝ)*n+1)*(2*n+3) := by
    simp [f, cepNormalizedManin]
    ring
  rw [← he]
  exact hc.tendsto

 

theorem cep_normalized_manin_identity {K : Type*} [Field K] (s u p q : K) (hu : u ≠ 0) :
    let A := 4*s^2*(s-4)*(s-1)
    let B := 4*s*(4*s^2-15*s+8)
    let fs := -12*s^2*(u-s^2*(s-3))-(u^2-4*s^3)*(3*s^2-6*s)
    let fu := 2*u*(u-s^2*(s-3))+u^2-4*s^3
    u^4*cepNormalizedManin s (1/u) (s*p/u) (s^2*q/u) =
      2*cepTwistPrimitiveNumerator s u + 2*(A*q+B*p)*cepTwistCubic s u -
      A*(2*fs*p+fu*p^2) := by
  dsimp [cepNormalizedManin, cepTwistPrimitiveNumerator, cepTwistCubic]
  field_simp
  ring

end OMA

end

namespace OMA

 

theorem cep_manin_squared_chart {K : Type*} [Field K] (s u w N c : K)
    (hu : u ≠ 0) (hw : w^2 = cepTwistCubic s u) (hc : u^4*N = 4*c*w^3) :
    16*c^2*((1-4*s^3*(1/u)^2)*(1-s^2*(s-3)*(1/u)))^3 = (1/u)*N^2 := by
  have hF : ((1-4*s^3*(1/u)^2)*(1-s^2*(s-3)*(1/u)))*u^3 = w^2 := by
    rw [hw]
    unfold cepTwistCubic
    field_simp
  apply mul_right_cancel₀ (pow_ne_zero 9 hu)
  calc
    _ = 16*c^2*((1-4*s^3*(1/u)^2)*(1-s^2*(s-3)*(1/u))*u^3)^3 := by ring
    _ = (4*c*w^3)^2 := by rw [hF]; ring
    _ = (u^4*N)^2 := by rw [hc]
    _ = _ := by field_simp

open Filter Topology in
 


theorem cep_constant_manin_at_zero (n : ℕ) (U V W : ℝ → ℝ) (c : ℝ)
    (hU : ContinuousAt U 0) (hV : ContinuousAt V 0) (hW : ContinuousAt W 0)
    (hu : U 0 ≠ 0) :
    let Z := fun s : ℝ => s^n/U s
    let N := fun s : ℝ => cepNormalizedManin s (Z s)
      (s*V s/U s-n) (s^2*W s/U s-2*n*s*V s/U s+n*(n+1))
    (∀ᶠ s in 𝓝[≠] (0:ℝ), 16*c^2*((1-4*s^3*(Z s)^2)*(1-s^2*(s-3)*Z s))^3 =
      Z s*(N s)^2) → n = 0 ∧ U 0*c^2 = 9 := by
  intro Z N h
  let L := -4*((2:ℝ)*n+1)*(2*n+3)
  have hN : Tendsto N (𝓝[≠] 0) (𝓝 L) :=
    (cep_manin_limit_at_zero n U V W hU hV hW hu).mono_left nhdsWithin_le_nhds
  have hZ : ContinuousAt Z 0 := (continuousAt_id.pow n).div hU hu
  let D := fun s : ℝ => (1-4*s^3*(Z s)^2)*(1-s^2*(s-3)*Z s)
  have hD : ContinuousAt D 0 := by dsimp [D]; fun_prop
  have hD0 : D 0 = 1 := by simp [D]
  have hleft : Tendsto (fun s => 16*c^2*(D s)^3) (𝓝[≠] 0) (𝓝 (16*c^2)) := by
    have ht : Tendsto D (𝓝[≠] 0) (𝓝 1) := hD0 ▸ hD.tendsto.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := 16*c^2)).mul (ht.pow 3)
  have hlim : 16*c^2 = Z 0*L^2 :=
    tendsto_nhds_unique (hleft.congr' h) ((hZ.tendsto.mono_left nhdsWithin_le_nhds).mul (hN.pow 2))
  cases n with
  | zero =>
    refine ⟨rfl, ?_⟩
    norm_num [Z, L] at hlim
    field_simp [hu] at hlim
    linarith
  | succ k =>
    have hc : c = 0 := by
      simpa [Z] using hlim
    have hneg : L < 0 := by dsimp [L]; nlinarith [Nat.cast_nonneg (α := ℝ) (k+1), sq_nonneg ((k:ℝ)+1)]
    have heU : ∀ᶠ s in 𝓝[≠] (0:ℝ), U s ≠ 0 :=
      (hU.eventually_ne hu).filter_mono nhdsWithin_le_nhds
    have heN := (hN.eventually_ne hneg.ne)
    have hne : ∀ᶠ s in 𝓝[≠] (0:ℝ), s ≠ 0 := self_mem_nhdsWithin
    obtain ⟨s, he, hsU, hsN, hs⟩ := (h.and (heU.and (heN.and hne))).exists
    have hz : Z s ≠ 0 := div_ne_zero (pow_ne_zero _ hs) hsU
    exact False.elim ((mul_ne_zero hz (pow_ne_zero 2 hsN)) (by simpa [hc] using he.symm))

end OMA

namespace OMA

 



theorem cep_manin_denominator_cancellation {R : Type*} [CommRing R]
    (a b c da db dc A B X Z p q k l : R) :
    let F := X^3+a*X^2*Z^2+b*X*Z^4+c*Z^6
    let J := 3*X^2+2*a*X*Z^2+b*Z^4
    let T := da*X^2+db*X*Z^2+dc*Z^4
    let P := p*Z-2*X*k
    let Q := q*Z^2-4*p*Z*k-2*X*Z*l+6*X*k^2
    let G := 2*(A*(q*Z-4*p*k-2*X*l)+B*P)*F -
      A*(2*T*P*Z^2+J*(p^2*Z-4*X*k*p)) +
      4*A*k^2*(a*X^3*Z+2*b*X^2*Z^3+3*c*X*Z^5)
    2*(A*Q+B*Z*P)*F-A*(2*T*P*Z^3+J*P^2) = Z*G := by
  dsimp only
  ring

 


theorem cep_duplicate_resultant {R : Type*} [CommRing R] (a b X Z : R) :
    let F := Z*X*(X^2+a*X*Z+b*Z^2)
    let N := (X^2-b*Z^2)^2
    let P := 2*a*b*Z^3-a*X^2*Z-5*b*X*Z^2+3*X^3
    let Q := a^2*Z^2-2*a*X*Z-4*b*Z^2-3*X^2
    P*F+(Z*Q)*N = Z^7*b^2*(a^2-4*b) := by
  dsimp only
  ring

 

theorem cep_duplicate_finite_bound {R : Type*} [CommRing R] (s : R) :
    let a := 2*s*(s-3)
    let b := s*(s-4)*(s-1)^2
    b^2*(a^2-4*b) = 16*s^3*(s-4)^2*(s-1)^4 := by
  dsimp only
  ring

end OMA

namespace OMA

 

theorem cep_duplicate_common_divisor {R : Type*} [CommRing R]
    (s X Z g : R) (hcop : IsCoprime X Z) :
    let a := 2*s*(s-3)
    let b := s*(s-4)*(s-1)^2
    g ∣ Z*X*(X^2+a*X*Z+b*Z^2) → g ∣ (X^2-b*Z^2)^2 →
      g ∣ 16*s^3*(s-4)^2*(s-1)^4 := by
  intro a b hF hN
  have hcop' : IsCoprime (X^2-b*Z^2) Z := by
    rw [show b*Z^2 = b*Z*Z by ring, IsCoprime.sub_mul_right_left_iff]
    exact hcop.pow_left
  have hgZ := IsCoprime.of_isCoprime_of_dvd_left hcop'.pow_left hN
  apply hgZ.pow_right.dvd_of_dvd_mul_left (y := Z^7)
  obtain ⟨f, hf⟩ := hF
  obtain ⟨n, hn⟩ := hN
  let P := 2*a*b*Z^3-a*X^2*Z-5*b*X*Z^2+3*X^3
  let Q := a^2*Z^2-2*a*X*Z-4*b*Z^2-3*X^2
  refine ⟨P*f+Z*Q*n, ?_⟩
  calc
    _ = Z^7*(b^2*(a^2-4*b)) := by rw [cep_duplicate_finite_bound s]
    _ = P*(Z*X*(X^2+a*X*Z+b*Z^2))+(Z*Q)*(X^2-b*Z^2)^2 := by
      linear_combination -(cep_duplicate_resultant a b X Z)
    _ = _ := by rw [hf, hn]; ring

end OMA

namespace OMA

 
def cepInfinityManin {R : Type*} [CommRing R] (t z p q : R) : R :=
  let l := 1-t*(1-3*t)*z
  let d := 1-4*t^5*z^2
  let a := 4*(1-4*t)*(1-t)
  let b := 4*(4-15*t+8*t^2)
  let h := -72*t^10*(1-t)*z^4 + 12*t^6*(3-28*t+73*t^2-60*t^3)*z^3 +
    6*t^5*(9-t-20*t^2)*z^2 + 12*t^2*(1-4*t+6*t^2)*z - 6*(3-7*t+t^2)
  let v := -12*t^5*z^2*l-d*(3*t-6*t^2)*z
  2*h+2*(a*q+b*p)*d*l-a*(2*v*p+(2*l+d)*p^2)

theorem cep_infinity_manin_identity {K : Type*} [Field K] (t z p q : K) (ht : t ≠ 0) :
    t^2*cepNormalizedManin t⁻¹ (t^4*z) p q = cepInfinityManin t z p q := by
  dsimp [cepInfinityManin, cepNormalizedManin]
  field_simp

open Filter Topology in
 

theorem cep_manin_limit_at_infinity (n : ℕ) (U V W : ℝ → ℝ)
    (hU : ContinuousAt U 0) (hV : ContinuousAt V 0) (hW : ContinuousAt W 0)
    (hu : U 0 ≠ 0) :
    let m := (n:ℝ)+4
    Tendsto (fun t : ℝ => cepInfinityManin t (t^n/U t) (m-t*V t/U t)
      (m*(m-1)-2*(m-1)*t*V t/U t+t^2*W t/U t))
      (𝓝 0) (𝓝 (-4*((n:ℝ)+1)^2)) := by
  intro m
  let N := fun t : ℝ => cepInfinityManin t (t^n/U t) (m-t*V t/U t)
    (m*(m-1)-2*(m-1)*t*V t/U t+t^2*W t/U t)
  have hc : ContinuousAt N 0 := by dsimp [N, cepInfinityManin]; fun_prop (disch := exact hu)
  have he : N 0 = -4*((n:ℝ)+1)^2 := by simp [N, m, cepInfinityManin]; ring
  exact he ▸ hc.tendsto

end OMA

namespace OMA
open Polynomial

 



theorem cep_twist_finite_bad_fibers (P Z B : ℝ[X])
    (h : B^2 = P^4 + 2*X^2*(X-3)*Z^2*P^2 + X^3*(X-4)*(X-1)^2*Z^4) :
    (Z.eval 0 ≠ 0 → P.eval 0 ≠ 0) ∧ (Z.eval 1 ≠ 0 → P.eval 1 ≠ 0) ∧
      (Z.eval 4 ≠ 0 → P.eval 4 ≠ 0) := by
  have atRoot (a : ℝ) (ha : a=0 ∨ a=1 ∨ a=4) (hp : P.eval a=0) :
      ∃ p b : ℝ[X], P=(X-C a)*p ∧ B=(X-C a)*b := by
    have he := congrArg (eval a) h
    have hb : B.eval a = 0 := by
      rcases ha with rfl | rfl | rfl <;> norm_num [hp] at he <;> exact he
    obtain ⟨p, hp'⟩ := dvd_iff_isRoot.mpr (show IsRoot P a from hp)
    obtain ⟨b, hb'⟩ := dvd_iff_isRoot.mpr (show IsRoot B a from hb)
    exact ⟨p,b,hp',hb'⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hz hp
    obtain ⟨p,b,hp',hb'⟩ := atRoot 0 (by simp) hp
    simp at hp' hb'
    rw [hp', hb'] at h
    have h₁ : b^2 = X^2*p^4+2*X^2*(X-3)*Z^2*p^2+X*(X-4)*(X-1)^2*Z^4 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := ℝ)))
      linear_combination h
    have he := congrArg (eval 0) h₁
    have hb : b.eval 0 = 0 := by simpa using he
    obtain ⟨d,hd⟩ := dvd_iff_isRoot.mpr (show IsRoot b 0 from hb)
    simp at hd
    rw [hd] at h₁
    have h₂ : X*d^2 = X*p^4+2*X*(X-3)*Z^2*p^2+(X-4)*(X-1)^2*Z^4 := by
      apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
      linear_combination h₁
    have he₂ := congrArg (eval 0) h₂
    norm_num [hz] at he₂
  · intro hz hp
    obtain ⟨p,b,hp',hb'⟩ := atRoot 1 (by simp) hp
    simp at hp' hb'
    rw [hp', hb'] at h
    have h₁ : b^2 = (X-1)^2*p^4+2*X^2*(X-3)*Z^2*p^2+X^3*(X-4)*Z^4 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (by simpa using X_sub_C_ne_zero (1:ℝ)))
      linear_combination h
    have he := congrArg (eval 1) h₁
    norm_num at he
    nlinarith [sq_nonneg (b.eval 1), sq_nonneg (Z.eval 1*p.eval 1),
      sq_pos_of_ne_zero (pow_ne_zero 2 hz)]
  · intro hz hp
    obtain ⟨p,b,hp',hb'⟩ := atRoot 4 (by simp) hp
    simp only [map_ofNat] at hp' hb'
    rw [hp', hb'] at h
    have h₁ : (X-4)*b^2 = (X-4)^3*p^4+2*X^2*(X-3)*Z^2*(X-4)*p^2+X^3*(X-1)^2*Z^4 := by
      apply mul_left_cancel₀ (show (X-4 : ℝ[X]) ≠ 0 by simpa only [map_ofNat] using X_sub_C_ne_zero (4:ℝ))
      linear_combination h
    have he := congrArg (eval 4) h₁
    norm_num [hz] at he

end OMA

namespace OMA
open Polynomial

 



theorem cep_twist_infinite_bad_fiber (P Z B : ℝ[X]) (hc : IsCoprime P Z)
    (h : B^2 = (P^2+X*(1-3*X)*Z^2)^2-4*X^5*Z^4) :
    let M := P^4-X^2*(1-4*X)*(1-X)^2*Z^4
    let D := 2*P*B*Z
    ∃ N T : ℝ[X], N.eval 0 ≠ 0 ∧ M*T=N*D ∧ (D ≠ 0 → T ≠ 0) := by
  intro M D
  by_cases hp : P.eval 0 = 0
  · have hz : Z.eval 0 ≠ 0 := by
      intro hz
      obtain ⟨a,b,hab⟩ := hc
      have he := congrArg (eval 0) hab
      simp [hp, hz] at he
    have he := congrArg (eval 0) h
    have hb : B.eval 0 = 0 := by simpa [hp] using he
    obtain ⟨p,hp'⟩ := dvd_iff_isRoot.mpr (show IsRoot P 0 from hp)
    obtain ⟨b,hb'⟩ := dvd_iff_isRoot.mpr (show IsRoot B 0 from hb)
    simp at hp' hb'
    let N := X^2*p^4-(1-4*X)*(1-X)^2*Z^4
    let T := 2*p*b*Z
    have hM : M = X^2*N := by dsimp [M, N]; rw [hp']; ring
    have hD : D = X^2*T := by dsimp [D, T]; rw [hp',hb']; ring
    refine ⟨N,T, by simp [N,hz], ?_, ?_⟩
    · rw [hM,hD]; ring
    · exact fun hd ht => hd (by rw [hD,ht,mul_zero])
  · exact ⟨M,D,by simp [M,hp],rfl,id⟩

 

theorem cep_twist_double_squares {K : Type*} [Field K] [CharZero K]
    (e d u w m v y : K) (h₀ : w ≠ 0) (hw : w^2=(u^2-d)*(u-e))
    (hm : 2*w*m=3*u^2-2*e*u-d) (hv : v=m^2+e-2*u)
    (hy : y^2=(v^2-d)*(v-e)) (hn : y ≠ 0) :
    ∃ r k : K, v=e+r^2 ∧ v^2-d=k^2 := by
  have hdup : ((u-e)^2-(e^2-d))^2=4*w^2*(v-e) := by
    rw [hv]
    linear_combination (8*u)*hw-(3*u^2-2*e*u-d+2*w*m)*hm
  let r := ((u-e)^2-(e^2-d))/(2*w)
  have hr : r^2=v-e := by dsimp [r]; field_simp; linear_combination hdup
  have hnr : r ≠ 0 := by
    intro hz
    rw [← hr,hz] at hy
    exact hn (by simpa using hy)
  refine ⟨r,y/r,by rw [hr]; ring, ?_⟩
  field_simp
  linear_combination -hy+(v^2-d)*hr

end OMA

namespace OMA
open Polynomial

 


theorem cep_no_bounded_fixed_section (P D W T : ℝ[X]) (hD : D ≠ 0)
    (hT : T ≠ 0) (hP : P.natDegree ≤ D.natDegree) :
    W^2*D^3 ≠ (P^2-4*X*D^2)*(P-X*(X-3)*D)*T^2 := by
  have hx : (X-3 : ℝ[X]).natDegree=1 := by compute_degree!
  have hx' : (X-3 : ℝ[X]) ≠ 0 := by intro h; simp [h] at hx
  have h₁ : (4*X*D^2 : ℝ[X]).natDegree = 1+2*D.natDegree := by
    rw [natDegree_mul (mul_ne_zero (by norm_num) X_ne_zero) (pow_ne_zero 2 hD),
      natDegree_pow, natDegree_mul (by norm_num) X_ne_zero]
    simp
  have h₂ : (X*(X-3)*D).natDegree = 2+D.natDegree := by
    rw [natDegree_mul (mul_ne_zero X_ne_zero hx') hD, natDegree_mul X_ne_zero hx',
      natDegree_X,hx]
  have hF := natDegree_sub_eq_right_of_natDegree_lt (p := P^2) (q := 4*X*D^2)
    (by rw [natDegree_pow,h₁]; omega)
  have hG := natDegree_sub_eq_right_of_natDegree_lt (p := P) (q := X*(X-3)*D)
    (by rw [h₂]; omega)
  rw [h₁] at hF
  rw [h₂] at hG
  have hf : P^2-4*X*D^2 ≠ 0 := by intro h; rw [h,natDegree_zero] at hF; omega
  have hg : P-X*(X-3)*D ≠ 0 := by intro h; rw [h,natDegree_zero] at hG; omega
  intro he
  have hw : W ≠ 0 := by
    intro hz
    exact (mul_ne_zero (mul_ne_zero hf hg) (pow_ne_zero 2 hT)) (by simpa [hz] using he.symm)
  have hd := congrArg natDegree he
  rw [natDegree_mul (pow_ne_zero 2 hw) (pow_ne_zero 3 hD),
    natDegree_mul (mul_ne_zero hf hg) (pow_ne_zero 2 hT), natDegree_mul hf hg, hF,hG,
    natDegree_pow,natDegree_pow,natDegree_pow] at hd
  omega

 


theorem cep_no_torsion_translate (P S : ℝ[X]) (hz : ∀ t : ℝ, S.eval t ≠ 0)
    (hb : ∀ t : ℝ, P.eval t ≤ t^2*(t^2-3)*(S.eval t)^2) :
    ¬ ∀ t : ℝ, let g := t^2*(t^2-3)
      (P.eval t-g*(S.eval t)^2)*(P.eval (-t)-g*(S.eval (-t))^2) =
        (g^2-4*t^2)*(S.eval t)^2*(S.eval (-t))^2 := by
  intro h
  have hp := hb (1/2)
  have hm := hb (-(1/2))
  have he := h (1/2)
  norm_num at hp hm he
  have hpos := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hp) (sub_nonpos.mpr hm)
  nlinarith only [hpos, he, mul_pos (sq_pos_of_ne_zero (hz (1/2)))
    (sq_pos_of_ne_zero (hz (-(1/2))))]

end OMA

namespace OMA

 



theorem cep_trace_free_descent {K : Type*} [Field K] [CharZero K]
    (s a b p q : K) (hs : s ≠ 0)
    (hnonsq : ∀ z : K, z^2 ≠ 4*s) :
    let g := s*(s-3)
    p^2+s*q^2=(a^2+s*b^2-4*s)*(a-g)+2*s*a*b^2 →
    2*p*q=(a^2+s*b^2-4*s)*b+2*a*b*(a-g) →
    (b=0 → q ≠ 0) → (a-g)^2-s*b^2 ≠ g^2-4*s →
    ∃ u w : K, w ≠ 0 ∧ w^2=cepTwistCubic s u := by
  intro g h₀ h₁ hfix htrans
  suffices ∃ v z : K, z ≠ 0 ∧ s*z^2=(v^2-4*s)*(v-g) by
    obtain ⟨v,z,hz,he⟩ := this
    refine ⟨s*v,s^2*z,mul_ne_zero (pow_ne_zero 2 hs) hz,?_⟩
    dsimp [cepTwistCubic, g] at *
    linear_combination s^3*he
  by_cases hb : b=0
  · have hq := hfix hb
    have hp : p=0 := by
      rw [hb] at h₁
      have hh : p*q=0 := by linear_combination h₁/2
      exact (mul_eq_zero.mp hh).resolve_right hq
    exact ⟨a,q,hq,by simpa [hb,hp] using h₀⟩
  let k := p/(s*b)
  have hp : p=s*b*k := by dsimp [k]; field_simp
  rw [hp] at h₀ h₁
  have h : 2*s*k*q=3*a^2+s*b^2-4*s-2*a*g := by
    apply mul_left_cancel₀ hb
    linear_combination h₁
  let v := s*k^2+g-2*a
  let z := k*(a-v)-q
  have hcurve : s*z^2=(v^2-4*s)*(v-g) := by
    dsimp [z,v]
    linear_combination h₀-(3*a-s*k^2-g)*h
  refine ⟨v,z,?_,hcurve⟩
  intro hz
  have hroot : (v^2-4*s)*(v-g)=0 := by simpa [hz] using hcurve.symm
  have hv := sub_eq_zero.mp ((mul_eq_zero.mp hroot).resolve_left
    (sub_ne_zero.mpr (hnonsq v)))
  have hk : s*k^2=2*a := by
    change s*k^2+g-2*a=g at hv
    linear_combination hv
  have hq : q=k*(a-g) := by dsimp [z] at hz; rw [hv] at hz; linear_combination -hz
  rw [hq] at h
  apply htrans
  linear_combination h-2*(a-g)*hk

end OMA

namespace OMA
open Polynomial
private noncomputable abbrev quadExpand := expand ℝ 2

private theorem cep_even_odd (F : ℝ[X]) : ∃ A B : ℝ[X], F=quadExpand A+X*quadExpand B := by
  induction F using Polynomial.recOnHorner with
  | M0 => exact ⟨0,0,by simp⟩
  | MC f a _ _ ih =>
    obtain ⟨A,B,h⟩ := ih
    exact ⟨A+C a,B,by simp [h,quadExpand,expand_C]; ring⟩
  | MX f _ ih =>
    obtain ⟨A,B,h⟩ := ih
    exact ⟨X*B,A,by simp [h,quadExpand,expand_X]; ring⟩

private theorem cep_expand_reflect (F : ℝ[X]) : (quadExpand F).comp (-X)=quadExpand F := by
  induction F using Polynomial.recOnHorner with
  | M0 => simp
  | MC f a _ _ ih => simpa [quadExpand,add_comp,expand_C] using congrArg (·+C a) ih
  | MX f _ ih => simpa [quadExpand,mul_comp,expand_X,pow_comp] using ih

private theorem cep_part_unique (A B : ℝ[X]) (h : quadExpand A+X*quadExpand B=0) :
    A=0 ∧ B=0 := by
  have hr := congrArg (fun f : ℝ[X] => f.comp (-X)) h
  simp only [add_comp,mul_comp,X_comp,cep_expand_reflect,zero_comp] at hr
  have hb : X*quadExpand B=0 := by
    apply mul_left_cancel₀ (show (2:ℝ[X]) ≠ 0 by norm_num)
    linear_combination h-hr
  have he := (mul_eq_zero.mp hb).resolve_left X_ne_zero
  exact ⟨(expand_eq_zero (by decide : 0<2)).mp (by simpa [hb] using h),
    (expand_eq_zero (by decide : 0<2)).mp he⟩

private theorem cep_split_curve (A B P Q D : ℝ[X])
    (h : (quadExpand P+X*quadExpand Q)^2*quadExpand D =
      ((quadExpand A+X*quadExpand B)^2-4*X^2*(quadExpand D)^2)*
      (quadExpand A+X*quadExpand B-X^2*(X^2-3)*quadExpand D)) :
    let g := X*(X-3)
    (P^2+X*Q^2)*D=(A^2+X*B^2-4*X*D^2)*(A-g*D)+2*X*A*B^2 ∧
      2*P*Q*D=(A^2+X*B^2-4*X*D^2)*B+2*A*B*(A-g*D) := by
  intro g
  constructor <;> apply sub_eq_zero.mp
  all_goals
    have H := cep_part_unique ((P^2+X*Q^2)*D-((A^2+X*B^2-4*X*D^2)*(A-g*D)+2*X*A*B^2))
      (2*P*Q*D-((A^2+X*B^2-4*X*D^2)*B+2*A*B*(A-g*D))) (by
      dsimp only [g,quadExpand]
      simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,expand_X]
      linear_combination h)
    first | exact H.1 | exact H.2
end OMA

namespace OMA
open Polynomial

 

private theorem cep_split_witness (F S W : ℝ[X]) (hS : S ≠ 0)
    (hd : F.natDegree ≤ (S^2).natDegree+1)
    (h : W^2=(F-2*X*S^2)*(F+2*X*S^2)*(F-X^2*(X^2-3)*S^2)) :
    let J := S.comp (-X)
    ∃ A B P Q D : ℝ[X], D ≠ 0 ∧
      (S*J)^3=quadExpand D ∧ F*S*J^3=quadExpand A+X*quadExpand B ∧
      (B=0 → A.natDegree ≤ D.natDegree) ∧
      (P^2+X*Q^2)*D=(A^2+X*B^2-4*X*D^2)*(A-X*(X-3)*D)+2*X*A*B^2 ∧
      2*P*Q*D=(A^2+X*B^2-4*X*D^2)*B+2*A*B*(A-X*(X-3)*D) := by
  intro J
  obtain ⟨U,V,hS'⟩ := cep_even_odd S
  have hJ : J=quadExpand U-X*quadExpand V := by
    dsimp [J]; rw [hS']; simp [add_comp,mul_comp,cep_expand_reflect,sub_eq_add_neg]
  let D := (U^2-X*V^2)^3
  have hD : (S*J)^3=quadExpand D := by
    rw [hS',hJ]
    simp only [D,quadExpand,map_sub,map_mul,map_pow,expand_X]
    ring
  have hJn : J ≠ 0 := by
    intro hz
    have hh := congrArg (fun f : ℝ[X] => f.comp (-X)) hz
    exact hS (by simpa [J,comp_neg_X_comp_neg_X] using hh)
  have hDn : D ≠ 0 := fun hz => (pow_ne_zero 3 (mul_ne_zero hS hJn)) (by simpa [hz] using hD)
  obtain ⟨A,B,hF⟩ := cep_even_odd (F*S*J^3)
  obtain ⟨P,Q,hW⟩ := cep_even_odd (W*J^3)
  have hdeg (hb : B=0) : A.natDegree ≤ D.natDegree := by
    by_cases hf : F=0
    · have he : quadExpand A=0 := by simpa [hf,hb] using hF.symm
      simp [(expand_eq_zero (by decide : 0<2)).mp he]
    have he := congrArg natDegree hF
    have he' := congrArg natDegree hD
    simp only [hb,map_zero,mul_zero,add_zero,natDegree_mul (mul_ne_zero hf hS) (pow_ne_zero 3 hJn),
      natDegree_mul hf hS,natDegree_pow,quadExpand,natDegree_expand] at he
    simp only [natDegree_pow,natDegree_mul hS hJn,quadExpand,natDegree_expand] at he'
    rw [natDegree_pow] at hd
    omega
  refine ⟨A,B,P,Q,D,hDn,hD,hF,hdeg,?_⟩
  apply cep_split_curve
  rw [← hF,← hW,← hD]
  linear_combination S^3*J^9*h

end OMA

namespace OMA
open Polynomial

private theorem cep_translation_specializes (F S A B D : ℝ[X])
    (hz : ∀ t : ℝ, S.eval t ≠ 0) :
    let J := S.comp (-X)
    (S*J)^3=quadExpand D →
    F*S*J^3=quadExpand A+X*quadExpand B →
    (A-X*(X-3)*D)^2-X*B^2=((X*(X-3))^2-4*X)*D^2 →
    ∀ t : ℝ, let g := t^2*(t^2-3)
      (F.eval t-g*(S.eval t)^2)*(F.eval (-t)-g*(S.eval (-t))^2) =
        (g^2-4*t^2)*(S.eval t)^2*(S.eval (-t))^2 := by
  intro J hD hF hT t g
  have hr := congrArg (fun f : ℝ[X] => f.comp (-X)) hF
  simp only [mul_comp,pow_comp,add_comp,X_comp,cep_expand_reflect] at hr
  have hJ : J.comp (-X)=S := comp_neg_X_comp_neg_X S
  rw [hJ] at hr
  have he := congrArg quadExpand hT
  simp only [quadExpand,map_mul,map_pow,map_sub,map_ofNat,expand_X] at he
  let G : ℝ[X] := X^2*(X^2-3)
  have H : (F*S*J^3-G*(S*J)^3)*(F.comp (-X)*J*S^3-G*(S*J)^3) =
      (G^2-4*X^2)*((S*J)^3)^2 := by
    rw [hD,hF,hr]
    dsimp [G,quadExpand]
    linear_combination he
  have Ht := congrArg (eval t) H
  simp only [G,J,eval_mul,eval_pow,eval_sub,eval_ofNat,eval_X,eval_comp,eval_neg] at Ht
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 (hz t)) (pow_ne_zero 4 (hz (-t))))
  dsimp [g]
  linear_combination Ht

end OMA

namespace OMA
open Polynomial

 


theorem cep_twist_witness
    (hn : ¬ R_PfisterPythagorasNumber_pfister_problem_variants_lower_bound_R1.H1) :
    let s : RatFunc ℝ := algebraMap ℝ[X] _ X
    ∃ u w : RatFunc ℝ, w ≠ 0 ∧ w^2=cepTwistCubic s u := by
  intro s
  obtain ⟨F,S,W,_,_,hz,hd,_,_,h,hb⟩ := cep_polynomial_witness hn
  have hS : S ≠ 0 := fun he => hz 0 (by simp [he])
  obtain ⟨A,B,P,Q,D,hD,hD',hF,hdeg,h₀,h₁⟩ := cep_split_witness F S W hS hd h
  let ι := algebraMap ℝ[X] (RatFunc ℝ)
  have hDn : ι D ≠ 0 := RatFunc.algebraMap_ne_zero hD
  have h₀' := congrArg ι h₀
  have h₁' := congrArg ι h₁
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat] at h₀' h₁'
  apply cep_trace_free_descent s (ι A/ι D) (ι B/ι D) (ι P/ι D) (ι Q/ι D)
    (RatFunc.algebraMap_ne_zero X_ne_zero)
  · intro z he
    apply cep_nonsquare_of_negative_value (4*X) (-1) (by norm_num) z
    simpa only [s,map_mul,map_ofNat] using he
  · dsimp only [s]
    field_simp [hDn]
    linear_combination h₀'
  · dsimp only [s]
    field_simp [hDn]
    linear_combination h₁'
  · intro hB hQ
    have getZero (U : ℝ[X]) (hu : ι U/ι D=0) : U=0 :=
      (map_eq_zero_iff ι (RatFunc.algebraMap_injective ℝ)).mp ((div_eq_zero_iff.mp hu).resolve_right hDn)
    have hB' := getZero B hB
    have hQ' := getZero Q hQ
    apply cep_no_bounded_fixed_section A D P D hD hD (hdeg hB')
    rw [hB',hQ'] at h₀
    linear_combination D^2*h₀
  · intro he
    have ht : (A-X*(X-3)*D)^2-X*B^2=((X*(X-3))^2-4*X)*D^2 := by
      apply RatFunc.algebraMap_injective ℝ
      simp only [map_sub,map_mul,map_pow,map_ofNat]
      dsimp only [s] at he
      field_simp [hDn] at he
      linear_combination he
    exact cep_no_torsion_translate F S hz (fun t => (hb t).2)
      (cep_translation_specializes F S A B D hz hD' hF ht)

end OMA

namespace OMA
open Polynomial

 

theorem cep_twist_double_witness :
    let s : RatFunc ℝ := algebraMap ℝ[X] _ X
    let e := s^2*(s-3)
    ∀ u w : RatFunc ℝ, w ≠ 0 → w^2=cepTwistCubic s u →
      ∃ v y r k : RatFunc ℝ, y ≠ 0 ∧ y^2=cepTwistCubic s v ∧
        v=e+r^2 ∧ v^2-4*s^3=k^2 := by
  intro s e u w hwn hw
  let d := 4*s^3
  let m := (3*u^2-2*e*u-d)/(2*w)
  have hm : 2*w*m=3*u^2-2*e*u-d := by dsimp [m]; field_simp
  let v := m^2+e-2*u
  let y := -w+m*(u-v)
  change w^2=(u^2-d)*(u-e) at hw
  have hy : y^2=(v^2-d)*(v-e) := by
    dsimp only [y,v]
    linear_combination hw+(m^2+e-3*u)*hm
  have hn : (v^2-d)*(v-e) ≠ 0 := cep_twist_double_avoids_roots u w m hw hm
  have hyn : y ≠ 0 := fun h => hn (by simpa [h] using hy.symm)
  obtain ⟨r,k,hr,hk⟩ := cep_twist_double_squares e d u w m v y hwn hw hm rfl hy hyn
  exact ⟨v,y,r,k,hyn,hy,hr,hk⟩

 

theorem cep_twist_square_polynomials :
    let ι := algebraMap ℝ[X] (RatFunc ℝ)
    let s := ι X
    ∀ v r k : RatFunc ℝ, v=s^2*(s-3)+r^2 → v^2-4*s^3=k^2 →
    ∃ B : ℝ[X], ι B=k*(ι r.denom)^2 ∧
      B^2 = r.num^4+2*X^2*(X-3)*r.denom^2*r.num^2+
        X^3*(X-4)*(X-1)^2*r.denom^4 ∧
      r.num.eval 0 ≠ 0 ∧ r.num.eval 1 ≠ 0 ∧ r.num.eval 4 ≠ 0 := by
  intro ι s v r k hv hk
  let P := r.num
  let Z := r.denom
  let F := P^4+2*X^2*(X-3)*Z^2*P^2+X^3*(X-4)*(X-1)^2*Z^4
  have hZ : ι Z ≠ 0 := RatFunc.algebraMap_ne_zero r.denom_ne_zero
  have hr : ι P = r*ι Z := (div_eq_iff hZ).mp r.num_div_denom
  have hsq : (k*(ι Z)^2)^2=ι F := by
    dsimp only [F]
    simp only [map_pow,map_add,map_sub,map_mul,map_ofNat,map_one,hr]
    rw [hv] at hk
    dsimp only [s] at hk
    linear_combination -(ι Z)^4*hk
  obtain ⟨B,hB⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := ℝ[X]) (by decide : 0 < 2) (hsq ▸ isIntegral_algebraMap)
  have hBF : B^2=F := by
    apply RatFunc.algebraMap_injective ℝ
    rw [map_pow,hB]
    exact hsq
  obtain ⟨h₀,h₁,h₄⟩ := cep_twist_finite_bad_fibers P Z B hBF
  have liftAt (t : ℝ) (h : Z.eval t ≠ 0 → P.eval t ≠ 0) : P.eval t ≠ 0 := by
    intro hp
    apply h _ hp
    intro hz
    obtain ⟨a,b,hab⟩ := r.isCoprime_num_denom
    have he := congrArg (eval t) hab
    change eval t (a*P+b*Z)=eval t 1 at he
    simp [hp,hz] at he
  exact ⟨B,hB,hBF,liftAt 0 h₀,liftAt 1 h₁,liftAt 4 h₄⟩

end OMA

namespace OMA
open Polynomial

 



theorem cep_finite_chart_coprime (P Z B : ℝ[X]) (hc : IsCoprime P Z)
    (h : B^2=P^4+2*X^2*(X-3)*Z^2*P^2+X^3*(X-4)*(X-1)^2*Z^4)
    (h₀ : P.eval 0 ≠ 0) (h₁ : P.eval 1 ≠ 0) (h₄ : P.eval 4 ≠ 0) :
    let U := P^2+X^2*(X-3)*Z^2
    IsCoprime (P*B) (Z*(2*U*P^2+B^2)) := by
  intro U
  apply (isCoprime_iff_aeval_ne_zero _ _).mpr
  intro K _ _ _ t
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  let p := aeval t P
  let z := aeval t Z
  let b := aeval t B
  let u := p^2+t^2*(t-3)*z^2
  have hr (a : ℝ) (ha : P.eval a ≠ 0) (ht : t=algebraMap ℝ K a) : p ≠ 0 := by
    dsimp [p]
    rw [ht,aeval_algebraMap_apply_eq_algebraMap_eval]
    exact (map_ne_zero_iff _ (algebraMap ℝ K).injective).mpr ha
  have hcurve : b^2=p^4+2*t^2*(t-3)*z^2*p^2+t^3*(t-4)*(t-1)^2*z^4 := by
    simpa only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_one,aeval_X] using congrArg (aeval t) h
  have hh : b^2=u^2-4*t^3*z^4 := by dsimp [u]; linear_combination hcurve
  simp only [U,map_mul,map_add,map_pow,aeval_X,map_sub,map_ofNat]
  change p*b ≠ 0 ∨ z*(2*u*p^2+b^2) ≠ 0
  by_cases hp : p=0
  · have hz := (aeval_ne_zero_of_isCoprime hc t).resolve_left (not_not.mpr hp)
    have ht₀ : t ≠ 0 := fun ht => hr 0 h₀ (by simpa using ht) hp
    have ht₁ : t-1 ≠ 0 := sub_ne_zero.mpr fun ht => hr 1 h₁ (by simpa using ht) hp
    have ht₄ : t-4 ≠ 0 := sub_ne_zero.mpr fun ht => hr 4 h₄ (by simpa only [map_ofNat] using ht) hp
    have hpos : b^2 ≠ 0 := by
      rw [hcurve,hp]
      simpa using mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 ht₀) ht₄)
        (pow_ne_zero 2 ht₁)) (pow_ne_zero 4 hz)
    exact Or.inr (by simpa [hp] using mul_ne_zero hz hpos)
  by_cases hb : b=0
  · have hz : z ≠ 0 := by
      intro he
      exact (pow_ne_zero 4 hp) (by simpa [hb,he] using hcurve.symm)
    have hu : u ≠ 0 := by
      intro he
      have h4 : (4:K) ≠ 0 := by norm_num
      have ht : t=0 := by simpa [hb,he,h4,hz] using hh
      exact (pow_ne_zero 2 hp) (by simpa [u,ht] using he)
    have h2 : (2:K) ≠ 0 := by norm_num
    exact Or.inr (by simpa [hb] using mul_ne_zero hz (mul_ne_zero (mul_ne_zero h2 hu) (pow_ne_zero 2 hp)))
  exact Or.inl (mul_ne_zero hp hb)

end OMA

namespace OMA

private theorem cep_degree_pow {a : RatFunc ℝ} (ha : a ≠ 0) (n : ℕ) :
    (a^n).intDegree = n*a.intDegree := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,RatFunc.intDegree_mul (pow_ne_zero _ ha) ha,ih]; push_cast; ring

private theorem cep_degree_add {a b : RatFunc ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hlt : a.intDegree < b.intDegree) : a+b ≠ 0 ∧ (a+b).intDegree=b.intDegree := by
  have hn : a+b ≠ 0 := by
    intro h
    have he : a= -b := eq_neg_of_add_eq_zero_left h
    rw [he,RatFunc.intDegree_neg] at hlt
    exact lt_irrefl _ hlt
  have hi := RatFunc.intDegree_add_le hb hn
  have he : (a+b)+(-a)=b := by ring
  have hl := RatFunc.intDegree_add_le (x := a+b) (neg_ne_zero.mpr ha) (he.symm ▸ hb)
  rw [he,RatFunc.intDegree_neg] at hl
  exact ⟨hn,by omega⟩

 


theorem cep_quadruple_degree (e d b r : RatFunc ℝ)
    (he : e.intDegree=3) (hd : d.intDegree=3) (hb : b.intDegree=6) (hr : r ≠ 0) :
    let v := e+r^2
    let h := (r^4-b)^2/(4*r^2*(v^2-d))
    4 ≤ (e+h).intDegree := by
  intro v h
  have en : e ≠ 0 := by intro h; simp [h] at he
  have dn : d ≠ 0 := by intro h; simp [h] at hd
  have bn : b ≠ 0 := by intro h; simp [h] at hb
  have hv : v ≠ 0 ∧ v.intDegree = max 3 (2*r.intDegree) := by
    by_cases hi : 2 ≤ r.intDegree
    · have H := cep_degree_add en (pow_ne_zero 2 hr) (by rw [he,cep_degree_pow hr]; omega)
      exact ⟨H.1,H.2.trans (by rw [cep_degree_pow hr]; omega)⟩
    · have H := cep_degree_add (pow_ne_zero 2 hr) en (by rw [he,cep_degree_pow hr]; omega)
      rw [add_comm] at H
      exact ⟨H.1,H.2.trans (by omega)⟩
  have hg : v^2-d ≠ 0 ∧ (v^2-d).intDegree=(v^2).intDegree := by
    simpa only [add_comm (-d),← sub_eq_add_neg] using
      cep_degree_add (neg_ne_zero.mpr dn) (pow_ne_zero 2 hv.1)
        (by rw [RatFunc.intDegree_neg,hd,cep_degree_pow hv.1,hv.2]; omega)
  have hf : r^4-b ≠ 0 ∧ (r^4-b).intDegree=max 6 (4*r.intDegree) := by
    by_cases hi : 2 ≤ r.intDegree
    · have H := cep_degree_add (neg_ne_zero.mpr bn) (pow_ne_zero 4 hr)
        (by rw [RatFunc.intDegree_neg,hb,cep_degree_pow hr]; omega)
      rw [add_comm,← sub_eq_add_neg] at H
      exact ⟨H.1,H.2.trans (by rw [cep_degree_pow hr]; omega)⟩
    · have H := cep_degree_add (pow_ne_zero 4 hr) (neg_ne_zero.mpr bn)
        (by rw [RatFunc.intDegree_neg,hb,cep_degree_pow hr]; omega)
      rw [← sub_eq_add_neg] at H
      exact ⟨H.1,H.2.trans (by rw [RatFunc.intDegree_neg,hb]; omega)⟩
  have h4 : (4 : RatFunc ℝ).intDegree=0 := by simpa only [map_ofNat] using RatFunc.intDegree_C (4:ℝ)
  have hden := mul_ne_zero (mul_ne_zero (by norm_num : (4:RatFunc ℝ) ≠ 0) (pow_ne_zero 2 hr)) hg.1
  have hlarge : 4 ≤ h.intDegree := by
    dsimp only [h]
    rw [RatFunc.intDegree_div (pow_ne_zero 2 hf.1) hden,
      RatFunc.intDegree_mul (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr)) hg.1,
      RatFunc.intDegree_mul (by norm_num) (pow_ne_zero 2 hr),
      h4,cep_degree_pow hf.1,hf.2,cep_degree_pow hr,hg.2,cep_degree_pow hv.1,hv.2]
    omega
  have hn : h ≠ 0 := by intro hz; simp [hz] at hlarge
  exact (cep_degree_add en hn (by omega)).2.symm ▸ hlarge

end OMA

namespace OMA
open Polynomial

 


theorem cep_constant_of_chart_bounds (R : RatFunc ℝ) (W V N M : ℝ[X]) (j k : ℕ)
    (hc : IsCoprime W V) (hdeg : R.intDegree ≤ 0) :
    let ι := algebraMap ℝ[X] (RatFunc ℝ)
    R*(ι W)^j=ι N → R*(ι V)^k=ι M → ∃ c : ℝ, R=RatFunc.C c := by
  intro ι hN hM
  obtain ⟨a,b,hab⟩ : IsCoprime (W^j) (V^k) := hc.pow_left.pow_right
  have hab' := congrArg ι hab
  simp only [map_add,map_mul,map_pow,map_one] at hab'
  have hp : R=ι (a*N+b*M) := by
    rw [map_add,map_mul,map_mul,← hN,← hM]
    linear_combination -R*hab'
  have hd := hdeg
  rw [hp,RatFunc.intDegree_polynomial] at hd
  have hC := eq_C_of_natDegree_eq_zero (show (a*N+b*M).natDegree=0 by omega)
  refine ⟨(a*N+b*M).coeff 0,?_⟩
  calc
    R = ι (a*N+b*M) := hp
    _ = ι (C ((a*N+b*M).coeff 0)) := congrArg ι hC
    _ = _ := rfl

end OMA

namespace OMA
open Polynomial

 


theorem cep_quadrupled_twist_witness
    (hn : ¬ R_PfisterPythagorasNumber_pfister_problem_variants_lower_bound_R1.H1) :
    let s := algebraMap ℝ[X] (RatFunc ℝ) X
    ∃ u w r k : RatFunc ℝ, w ≠ 0 ∧ w^2=cepTwistCubic s u ∧
      u=s^2*(s-3)+r^2 ∧ u^2-4*s^3=k^2 ∧ 4 ≤ u.intDegree ∧
      r.num.eval 0 ≠ 0 ∧ r.num.eval 1 ≠ 0 ∧ r.num.eval 4 ≠ 0 := by
  intro s
  let e := s^2*(s-3)
  let d := 4*s^3
  let b := e^2-d
  obtain ⟨u,w,hw,heq⟩ := cep_twist_witness hn
  obtain ⟨v,y,r,_,hy,hcurve,hr,_⟩ := cep_twist_double_witness u w hw heq
  change y^2=(v^2-d)*(v-e) at hcurve
  change v=e+r^2 at hr
  have hrn : r ≠ 0 := by
    intro he
    have : v=e := by simpa [he] using hr
    exact hy (by simpa [this] using hcurve)
  let m := (3*v^2-2*e*v-d)/(2*y)
  let a := m^2+e-2*v
  let z := -y+m*(v-a)
  have hm : 2*y*m=3*v^2-2*e*v-d := by dsimp [m]; field_simp
  have hz : z^2=(a^2-d)*(a-e) := by
    dsimp only [z,a]
    linear_combination hcurve+(m^2+e-3*v)*hm
  have hroot : (a^2-d)*(a-e) ≠ 0 := cep_twist_double_avoids_roots v y m hcurve hm
  have hzn : z ≠ 0 := fun h => hroot (by simpa [h] using hz.symm)
  obtain ⟨R,K,hR,hK⟩ := cep_twist_double_squares e d v y m a z hy hcurve hm rfl hz hzn
  obtain ⟨_,_,_,h₀,h₁,h₄⟩ := cep_twist_square_polynomials a R K hR hK
  refine ⟨a,z,R,K,hzn,hz,hR,hK,?_,h₀,h₁,h₄⟩
  let ι := algebraMap ℝ[X] (RatFunc ℝ)
  have ed : e.intDegree=3 := by
    have H : ι (X^2*(X-3))=e := by simp [ι,e,s,map_ofNat]
    rw [← H,RatFunc.intDegree_polynomial]; norm_cast; compute_degree!
  have dd : d.intDegree=3 := by
    have H : ι (4*X^3)=d := by simp [ι,d,s,map_ofNat]
    rw [← H,RatFunc.intDegree_polynomial]; norm_cast; compute_degree!
  have bd : b.intDegree=6 := by
    have H : ι ((X^2*(X-3))^2-4*X^3)=b := by simp [ι,b,e,d,s,map_ofNat]
    rw [← H,RatFunc.intDegree_polynomial]; norm_cast; compute_degree!
  have dup : ((v-e)^2-b)^2=4*y^2*(a-e) := by
    dsimp only [a,b]
    linear_combination (8*v)*hcurve-(3*v^2-2*e*v-d+2*y*m)*hm
  have hve : v-e=r^2 := by rw [hr]; ring
  have hden : 4*r^2*(v^2-d) ≠ 0 := by
    have he : 4*r^2*(v^2-d)=4*y^2 := by rw [hcurve,hve]; ring
    rw [he]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
  have hab : a=e+(r^4-b)^2/(4*r^2*(v^2-d)) := by
    apply (sub_eq_iff_eq_add').mp
    apply (eq_div_iff hden).mpr
    rw [hve,hcurve,hve] at dup
    linear_combination -dup
  rw [hab,hr]
  exact cep_quadruple_degree e d b r ed dd bd hrn

end OMA

namespace OMA
open Polynomial

 
noncomputable def cepWeightedDerivative (Z U : ℝ[X]) (n : ℕ) : ℝ[X] :=
  Z * derivative U - n * derivative Z * U

 
theorem cep_weighted_curve_derivatives (U W Z a b c : ℝ[X])
    (h : W^2 = U^3 + a*U^2*Z^2 + b*U*Z^4 + c*Z^6) :
    let D := cepWeightedDerivative Z
    let P := D U 2
    let Q := D P 3
    let K := D W 3
    let L := D K 4
    let J := 3*U^2 + 2*a*U*Z^2 + b*Z^4
    let T := derivative a*U^2 + derivative b*U*Z^2 + derivative c*Z^4
    let S := 2*derivative a*U + derivative b*Z^2
    let E := derivative (derivative a)*U^2 + derivative (derivative b)*U*Z^2 +
      derivative (derivative c)*Z^4
    T*Z^3+J*P = 2*W*K ∧
      E*Z^4+2*(S*Z^3)*P+(6*U+2*a*Z^2)*P^2+J*Q = 2*K^2+2*W*L := by
  intro D P Q K L J T S E
  have first : T*Z^3+J*P=2*W*K := by
    have dh := congrArg derivative h
    simp only [derivative_pow,derivative_add,derivative_mul,map_natCast] at dh
    dsimp [T,J,P,K,D,cepWeightedDerivative]
    linear_combination -Z*dh + 6*derivative Z*h
  refine ⟨first, ?_⟩
  have dh := congrArg derivative first
  simp only [derivative_add, derivative_mul, derivative_pow, derivative_ofNat,
    T,J,map_natCast] at dh
  dsimp only [Q,L,D,cepWeightedDerivative]
  dsimp only [E,S,T,J] at *
  have hP : P=Z*derivative U-2*derivative Z*U := by simp [P,D,cepWeightedDerivative]
  have hK : K=Z*derivative W-3*derivative Z*W := by simp [K,D,cepWeightedDerivative]
  linear_combination Z*dh - 7*derivative Z*first +
    ((6*U+2*a*Z^2)*P + (2*derivative a*U+derivative b*Z^2)*Z^3)*hP - 2*K*hK


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
 


theorem cep_manin_polynomial (P Z B : ℝ[X]) (hc : IsCoprime P Z)
    (h : B^2=P^4+2*X^2*(X-3)*Z^2*P^2+X^3*(X-4)*(X-1)^2*Z^4)
    (h₀ : P.eval 0 ≠ 0) (h₁ : P.eval 1 ≠ 0) (h₄ : P.eval 4 ≠ 0) :
    let s : ℝ[X] := X
    let a := -(s^2*(s-3))
    let b := -(4*s^3)
    let c := a*b
    let U := P^2-a*Z^2
    let W := P*B
    let D := cepWeightedDerivative Z
    let p := D U 2
    let q := D p 3
    let A := 4*s^2*(s-4)*(s-1)
    let E := 4*s*(4*s^2-15*s+8)
    let J := 3*U^2+2*a*U*Z^2+b*Z^4
    let T := derivative a*U^2+derivative b*U*Z^2+derivative c*Z^4
    let H := -72*s^7*(s-1)*Z^8+12*s^5*(3*s^3-28*s^2+73*s-60)*U*Z^6+
      6*s^3*(9*s^2-s-20)*U^2*Z^4+12*s^2*(s^2-4*s+6)*U^3*Z^2-
      6*(3*s^2-7*s+1)*U^4
    ∃ M : ℝ[X], 2*H*Z^2+2*(A*q+E*Z*p)*W^2-A*(2*T*p*Z^3+J*p^2) = Z*W^3*M := by
  intro s a b c U W D p q A E J T H
  have hb : B^2 = U^2+b*Z^4 := by
    dsimp [U,a,b,s]
    linear_combination h
  have hw : W^2=U^3+a*U^2*Z^2+b*U*Z^4+c*Z^6 := by
    dsimp [W]; rw [mul_pow,hb]; dsimp [U,c]; ring
  let k := D W 3
  let l := D k 4
  let S := 2*derivative a*U+derivative b*Z^2
  let V := 6*U+2*a*Z^2
  let T₂ := derivative (derivative a)*U^2+derivative (derivative b)*U*Z^2+
    derivative (derivative c)*Z^4
  obtain ⟨d₁,d₂⟩ := cep_weighted_curve_derivatives U W Z a b c hw
  change T*Z^3+J*p=2*W*k at d₁
  change T₂*Z^4+2*(S*Z^3)*p+V*p^2+J*q=2*k^2+2*W*l at d₂
  let K := 576*s^6*(4*s^5-40*s^4+141*s^3-205*s^2+92*s+11)*Z^8 -
    576*s^5*U*(12*s^3-82*s^2+163*s-87)*Z^6 -
    288*s^3*U^2*(s^4-7*s^3+6*s^2+24*s-21)*Z^4 +
    432*s^2*U^3*(s-3)*(3*s^2-7*s+1)*Z^2 - 324*U^4*(3*s^2-7*s+1)
  have hK : 2*J^3*(H*Z^2)+A*(T*Z^3)^2*J^2-
      2*W^2*(A*(T₂*Z^4*J^2-2*(S*Z^3)*(T*Z^3)*J+V*(T*Z^3)^2)+
        (E*Z)*(T*Z^3)*J^2)=W^4*(K*Z^2) := by
    rw [show W^4=(W^2)^2 by ring, hw]
    have da : derivative a = -3*s^2+6*s := by
      simp [a,s,derivative_mul,derivative_pow,map_ofNat]; ring
    have db : derivative b = -12*s^2 := by
      simp [b,s,derivative_mul,derivative_pow,map_ofNat]; ring
    have dc : derivative c = 24*s^5-60*s^4 := by
      simp only [c,derivative_mul,da,db]; dsimp only [a,b]; ring
    have dda : derivative (derivative a) = -6*s+6 := by
      rw [da]; simp [s,derivative_mul,derivative_pow,map_ofNat]; ring
    have ddb : derivative (derivative b) = -24*s := by
      rw [db]; simp [s,derivative_mul,derivative_pow,map_ofNat]; ring
    have ddc : derivative (derivative c) = 120*s^4-240*s^3 := by
      rw [dc]; simp [s,derivative_mul,derivative_pow,map_ofNat]; ring
    dsimp only [J,H,A,T,T₂,S,V,E,K]
    rw [dda,ddb,ddc,da,db,dc]
    dsimp only [c,a,b]
    ring
  have hv := cep_vertical_manin_numerator A (E*Z) (H*Z^2) (K*Z^2) W (T*Z^3) J
    (T₂*Z^4) (S*Z^3) V p q k l hK d₁ d₂
  let F := U^3+a*U^2*Z^2+b*U*Z^4+c*Z^6
  let G := 2*(A*(derivative (derivative U)*Z-4*derivative U*derivative Z-
      2*U*derivative (derivative Z))+E*p)*F -
      A*(2*T*p*Z^2+J*((derivative U)^2*Z-4*U*derivative Z*derivative U))+
      4*A*(derivative Z)^2*(a*U^3*Z+2*b*U^2*Z^3+3*c*U*Z^5)
  have hh := cep_manin_denominator_cancellation a b c (derivative a) (derivative b)
    (derivative c) A E U Z (derivative U) (derivative (derivative U)) (derivative Z)
    (derivative (derivative Z))
  have hq : q=derivative (derivative U)*Z^2-4*derivative U*Z*derivative Z-
      2*U*Z*derivative (derivative Z)+6*U*(derivative Z)^2 := by
    simp [q,p,D,cepWeightedDerivative,derivative_mul]; ring
  have hg : 2*(A*q+E*Z*p)*W^2-A*(2*T*p*Z^3+J*p^2)=Z*G := by
    rw [hq,hw]
    dsimp only [p,D,cepWeightedDerivative,G,F,T,J]
    push_cast
    convert hh using 1 <;> ring
  let N := 2*H*Z+G
  have hj : J=2*U*P^2+B^2 := by rw [hb]; dsimp [J,U]; ring
  have cop : IsCoprime W (Z*J) := by
    rw [hj]
    simpa only [W,U,a,s,neg_mul,sub_neg_eq_add] using
      cep_finite_chart_coprime P Z B hc h h₀ h₁ h₄
  have hN : W^3 ∣ (Z*J^3)*N := by
    refine ⟨W*(K*Z^2)+4*(A*l+(E*Z)*k)*J^2-8*A*((S*Z^3)*J-V*(T*Z^3))*k-8*A*V*W*k^2, ?_⟩
    dsimp only [N]
    linear_combination hv-J^3*hg
  obtain ⟨cwz,cwj⟩ := IsCoprime.mul_right_iff.mp cop
  have cop' : IsCoprime (W^3) (Z*J^3) := (cwz.mul_right cwj.pow_right).pow_left
  obtain ⟨M, hm⟩ := cop'.dvd_of_dvd_mul_left hN
  refine ⟨M, ?_⟩
  dsimp only [N] at hm
  linear_combination hg + Z*hm

private theorem cep_weighted_derivative_degree (Z U : ℝ[X]) (n : ℕ) :
    (cepWeightedDerivative Z U n).natDegree ≤ Z.natDegree+U.natDegree-1 := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · by_cases hu : U.natDegree=0
    · simp [derivative_of_natDegree_zero hu]
    · have := natDegree_mul_le (p:=Z) (q:=derivative U)
      have := natDegree_derivative_lt hu
      omega
  · by_cases hz : Z.natDegree=0
    · simp [derivative_of_natDegree_zero hz]
    · have h := natDegree_mul_le (p:=(n:ℝ[X])*derivative Z) (q:=U)
      have j := natDegree_mul_le (p:=(n:ℝ[X])) (q:=derivative Z)
      have := natDegree_derivative_lt hz
      simp at j
      omega

 

theorem cep_manin_constant (P Z B : ℝ[X]) (hc : IsCoprime P Z)
    (h : B^2=P^4+2*X^2*(X-3)*Z^2*P^2+X^3*(X-4)*(X-1)^2*Z^4)
    (h₀ : P.eval 0 ≠ 0) (h₁ : P.eval 1 ≠ 0) (h₄ : P.eval 4 ≠ 0)
    (hz : Z ≠ 0) (hd : Z.natDegree+2 ≤ P.natDegree) :
    let s : ℝ[X] := X
    let a := -(s^2*(s-3))
    let b := -(4*s^3)
    let c := a*b
    let U := P^2-a*Z^2
    let W := P*B
    let D := cepWeightedDerivative Z
    let p := D U 2
    let q := D p 3
    let A := 4*s^2*(s-4)*(s-1)
    let E := 4*s*(4*s^2-15*s+8)
    let J := 3*U^2+2*a*U*Z^2+b*Z^4
    let T := derivative a*U^2+derivative b*U*Z^2+derivative c*Z^4
    let H := -72*s^7*(s-1)*Z^8+12*s^5*(3*s^3-28*s^2+73*s-60)*U*Z^6+
      6*s^3*(9*s^2-s-20)*U^2*Z^4+12*s^2*(s^2-4*s+6)*U^3*Z^2-
      6*(3*s^2-7*s+1)*U^4
    ∃ v : ℝ, 2*H*Z^2+2*(A*q+E*Z*p)*W^2-A*(2*T*p*Z^3+J*p^2) = Z*W^3*C v := by
  intro s a b c U W D p q A E J T H
  obtain ⟨M,hM⟩ := cep_manin_polynomial P Z B hc h h₀ h₁ h₄
  change 2*H*Z^2+2*(A*q+E*Z*p)*W^2-A*(2*T*p*Z^3+J*p^2) = Z*W^3*M at hM
  let d := P.natDegree
  let z := Z.natDegree
  change z+2 ≤ d at hd
  have hP : P.natDegree ≤ d := le_rfl
  have hZ : Z.natDegree ≤ z := le_rfl
  have hs : s.natDegree ≤ 1 := by simp [s]
  have ha : a.natDegree ≤ 3 := by dsimp [a,s]; compute_degree
  have hb : b.natDegree ≤ 3 := by dsimp [b,s]; compute_degree
  have hc' : c.natDegree ≤ 6 := by
    dsimp only [c]; exact natDegree_mul_le_of_le ha hb
  have hU : U.natDegree ≤ 2*d := by
    dsimp only [U]
    compute_degree; omega
  have degreeB : B.natDegree=2*d := by
    let Y := 2*s^2*(s-3)*Z^2*P^2+s^3*(s-4)*(s-1)^2*Z^4
    have hy : Y.natDegree < 4*d := by
      have bound : Y.natDegree ≤ 4*d-1 := by
        dsimp only [Y]; compute_degree; omega
      omega

    have he : B^2=P^4+Y := by dsimp only [Y,s]; linear_combination h
    have ht := congrArg natDegree he
    rw [natDegree_add_eq_left_of_natDegree_lt (by simpa [natDegree_pow,d] using hy),
      natDegree_pow,natDegree_pow] at ht
    dsimp only [d]; omega
  have pn : P ≠ 0 := fun he => h₀ (by simp [he])
  have bn : B ≠ 0 := by intro he; rw [he,natDegree_zero] at degreeB; omega
  have wn : W ≠ 0 := mul_ne_zero pn bn
  have degreeW : W.natDegree=3*d := by rw [natDegree_mul pn bn,degreeB]; dsimp [d]; omega
  have hW := degreeW.le
  have hp := cep_weighted_derivative_degree Z U 2
  change p.natDegree ≤ _ at hp
  have hq := cep_weighted_derivative_degree Z p 3
  change q.natDegree ≤ _ at hq
  have hA : A.natDegree ≤ 4 := by dsimp [A,s]; compute_degree
  have hE : E.natDegree ≤ 3 := by dsimp [E,s]; compute_degree
  have hJ : J.natDegree ≤ 4*d := by
    dsimp only [J]; compute_degree; omega
  have ha' := natDegree_derivative_le a
  have hb' := natDegree_derivative_le b
  have hc'' := natDegree_derivative_le c
  have hT : T.natDegree ≤ 4*d+2 := by
    dsimp only [T]; compute_degree; omega
  have hH : H.natDegree ≤ 8*d+2 := by
    dsimp only [H]; compute_degree; omega
  have hm : (Z*W^3*M).natDegree ≤ z+9*d := by
    rw [← hM]; compute_degree; omega
  have hm0 : M.natDegree = 0 := by
    by_cases hn : M = 0
    · simp [hn]
    · rw [natDegree_mul (mul_ne_zero hz (pow_ne_zero _ wn)) hn,
        natDegree_mul hz (pow_ne_zero _ wn),natDegree_pow,degreeW] at hm
      dsimp only [z] at hm; omega
  exact ⟨M.coeff 0, hM.trans (congrArg (Z*W^3*·) (eq_C_of_natDegree_eq_zero hm0))⟩


private theorem cep_euler_power (n : ℕ) (f : ℝ[X]) :
    X*derivative (X^n*f)=X^n*((n:ℝ[X])*f+X*derivative f) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_mul,derivative_pow,derivative_X]
    simp only [Nat.succ_sub_one,map_add,map_one,map_natCast,pow_succ,Nat.cast_succ]
    ring

 

theorem cep_polynomial_manin_at_zero (U W Z H J T : ℝ[X]) (v : ℝ)
    (hz : Z ≠ 0) (hu : U.eval 0 ≠ 0) (hw : (W.eval 0)^2=(U.eval 0)^3)
    (hh : H.eval 0 = -6*(U.eval 0)^4) (hj : J.eval 0 = 3*(U.eval 0)^2) :
    let p := cepWeightedDerivative Z U 2
    let q := cepWeightedDerivative Z p 3
    let a : ℝ[X] := 4*(X-4)*(X-1)
    let b : ℝ[X] := 4*(4*X^2-15*X+8)
    2*H*Z^2+2*(X^2*a*q+X*b*Z*p)*W^2-X^2*a*(2*T*p*Z^3+J*p^2)=Z*W^3*C v →
    Z.eval 0 ≠ 0 ∧ v ≠ 0 := by
  intro p q a b he
  let n := Z.rootMultiplicity 0
  obtain ⟨Y,hZ,hY⟩ := Z.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hz 0
  simp only [map_zero,sub_zero] at hZ hY
  have hy : Y.eval 0 ≠ 0 := by
    intro hh
    apply hY
    simpa using (dvd_iff_isRoot.mpr hh : X-C (0:ℝ) ∣ Y)
  let I : ℝ[X] := X^n
  change Z=I*Y at hZ
  let N := (n:ℝ[X])
  let V := N*Y+X*derivative Y
  let F := X*Y*derivative U-2*V*U
  let G := Y*((N-1)*F+X*derivative F)-3*V*F
  have dZ : X*derivative Z=I*V := by rw [hZ]; exact cep_euler_power n Y
  have dp : X*p=I*F := by
    dsimp only [p,cepWeightedDerivative,F]
    push_cast
    linear_combination (X*derivative U)*hZ-2*U*dZ
  have de := congrArg (fun f : ℝ[X] => X*derivative f) dp
  change X*derivative (X*p)=X*derivative (X^n*F) at de
  rw [cep_euler_power,derivative_mul,derivative_X,one_mul] at de
  have dq : X^2*q=I^2*G := by
    dsimp only [q,cepWeightedDerivative,G]
    push_cast
    linear_combination (X^2*derivative p)*hZ + I*Y*de - I*Y*dp -
      3*(X*p)*dZ - 3*I*V*dp
  let L := 2*H*Y^2+2*(a*G+b*Y*F)*W^2-a*(2*X*T*F*I^2*Y^3+J*F^2)
  have eq : I*L=Y*W^3*C v := by
    apply mul_left_cancel₀ (pow_ne_zero n (X_ne_zero (R:=ℝ)))
    change I*(I*L)=I*(Y*W^3*C v)
    dsimp only [L]
    rw [hZ] at he
    linear_combination he-2*a*W^2*dq+
      (-2*b*I*Y*W^2+2*X*a*T*(I*Y)^3+a*J*(X*p+I*F))*dp
  have Hl : L.eval 0 = -4*(4*(n:ℝ)+1)*(4*(n:ℝ)+3)*(U.eval 0)^4*(Y.eval 0)^2 := by
    simp [L,G,F,V,N,a,b,hh,hj,hw]
    ring
  have ln : L.eval 0 ≠ 0 := by rw [Hl]; positivity
  have wn : W.eval 0 ≠ 0 := fun h => (pow_ne_zero 3 hu) (by simpa [h] using hw.symm)
  have vn : v ≠ 0 := by
    intro h
    rw [h,map_zero,mul_zero] at eq
    exact ln (by simp [(mul_eq_zero.mp eq).resolve_left (pow_ne_zero n (X_ne_zero (R:=ℝ)))])
  refine ⟨?_,vn⟩
  intro hez
  have ev := congrArg (eval 0) eq
  have hz0 := congrArg (eval 0) hZ
  simp only [eval_mul,hez,eval_pow,eval_C] at ev hz0
  have iz : I.eval 0 = 0 := (mul_eq_zero.mp hz0.symm).resolve_right hy
  rw [iz,zero_mul] at ev
  exact (mul_ne_zero (mul_ne_zero hy (pow_ne_zero _ wn)) vn) ev.symm

 

theorem cep_polynomial_twist_witness
    (hn : ¬ R_PfisterPythagorasNumber_pfister_problem_variants_lower_bound_R1.H1) :
    ∃ P Z B : ℝ[X], IsCoprime P Z ∧ Z ≠ 0 ∧ Z.natDegree + 2 ≤ P.natDegree ∧
      B^2=P^4+2*X^2*(X-3)*Z^2*P^2+X^3*(X-4)*(X-1)^2*Z^4 ∧
      P.eval 0 ≠ 0 ∧ P.eval 1 ≠ 0 ∧ P.eval 4 ≠ 0 := by
  obtain ⟨u,w,r,k,_,_,h₁,h₂,hd,h₀,h₁',h₄⟩ := cep_quadrupled_twist_witness hn
  obtain ⟨B,_,he,_,_,_⟩ := cep_twist_square_polynomials u r k h₁ h₂
  refine ⟨r.num,r.denom,B,r.isCoprime_num_denom,r.denom_ne_zero,?_,he,h₀,h₁',h₄⟩
  let ι := algebraMap ℝ[X] (RatFunc ℝ)
  let s := ι X
  let e := s^2*(s-3)
  change u=e+r^2 at h₁
  have hn' : u ≠ 0 := by intro h; simp [h] at hd
  have hr : r ≠ 0 := by intro h; simp [h] at h₀
  have ed : e.intDegree=3 := by
    have he : ι (X^2*(X-3))=e := by simp [ι,e,s,map_ofNat]
    rw [← he,RatFunc.intDegree_polynomial]; norm_cast; compute_degree!
  rw [h₁] at hn' hd
  have h := RatFunc.intDegree_add_le (pow_ne_zero 2 hr) hn'
  rw [ed,pow_two,RatFunc.intDegree_mul hr hr] at h
  have hdeg : r.intDegree=(r.num.natDegree:ℤ)-r.denom.natDegree := rfl
  rw [hdeg] at h
  rw [pow_two] at hd
  omega


 

theorem cep_moving_root_chart {K : Type*} [CommRing K] (s r p q : K) :
    let e := s^2*(s-3)
    let u := e+r^2
    let h := u^2-4*s^3
    let es := 3*s^2-6*s
    let us := es+2*r*p
    let uss := 6*s-6+2*p^2+2*r*q
    let fs := -12*s^2*r^2-h*es
    let fu := 2*u*r^2+h
    let hs := 2*u*es-12*s^2
    let ht := 4*r*u
    let A := 4*s^2*(s-4)*(s-1)
    let B := 4*s*(4*s^2-15*s+8)
    let D := r*(6*s^3*(s-1)*(3*s^4-26*s^3+72*s^2-57*s+20)-
      24*s^2*(s^2-4*s+6)*r^2-6*(3*s^2-7*s+1)*r^4)
    2*cepTwistPrimitiveNumerator s u+2*(A*uss+B*us)*h*r^2-A*(2*fs*us+fu*us^2)=
      2*r^3*(D+2*(A*q+B*p)*h-2*A*hs*p-A*ht*p^2) := by
  dsimp [cepTwistPrimitiveNumerator]
  ring

 
noncomputable def cepClearedManin (P Z B : ℝ[X]) : ℝ[X] :=
    let s : ℝ[X] := X
    let a := -(s^2*(s-3))
    let b := -(4*s^3)
    let c := a*b
    let U := P^2-a*Z^2
    let W := P*B
    let D := cepWeightedDerivative Z
    let p := D U 2
    let q := D p 3
    let A := 4*s^2*(s-4)*(s-1)
    let E := 4*s*(4*s^2-15*s+8)
    let J := 3*U^2+2*a*U*Z^2+b*Z^4
    let T := derivative a*U^2+derivative b*U*Z^2+derivative c*Z^4
    let H := -72*s^7*(s-1)*Z^8+12*s^5*(3*s^3-28*s^2+73*s-60)*U*Z^6+
      6*s^3*(9*s^2-s-20)*U^2*Z^4+12*s^2*(s^2-4*s+6)*U^3*Z^2-
      6*(3*s^2-7*s+1)*U^4
    2*H*Z^2+2*(A*q+E*Z*p)*W^2-A*(2*T*p*Z^3+J*p^2)

 


theorem cep_nonzero_manin_witness
    (hn : ¬ R_PfisterPythagorasNumber_pfister_problem_variants_lower_bound_R1.H1) :
    ∃ (P Z B : ℝ[X]) (v : ℝ), IsCoprime P Z ∧ Z.eval 0 ≠ 0 ∧ P.eval 0 ≠ 0 ∧
      Z.natDegree+2 ≤ P.natDegree ∧
      B^2=P^4+2*X^2*(X-3)*Z^2*P^2+X^3*(X-4)*(X-1)^2*Z^4 ∧
      v ≠ 0 ∧ (P.eval 0)^2*v^2=144*(Z.eval 0)^2 ∧ cepClearedManin P Z B = Z*(P*B)^3*C v := by
  obtain ⟨P,Z,B,hcop,hz,hd,he,h₀,h₁,h₄⟩ := cep_polynomial_twist_witness hn
  obtain ⟨v,hv⟩ := cep_manin_constant P Z B hcop he h₀ h₁ h₄ hz hd
  let s : ℝ[X] := X
  let a := -(s^2*(s-3))
  let b := -(4*s^3)
  let c := a*b
  let U := P^2-a*Z^2
  let W := P*B
  let D := cepWeightedDerivative Z
  let p := D U 2
  let q := D p 3
  let A := 4*s^2*(s-4)*(s-1)
  let E := 4*s*(4*s^2-15*s+8)
  let J := 3*U^2+2*a*U*Z^2+b*Z^4
  let T := derivative a*U^2+derivative b*U*Z^2+derivative c*Z^4
  let H := -72*s^7*(s-1)*Z^8+12*s^5*(3*s^3-28*s^2+73*s-60)*U*Z^6+
    6*s^3*(9*s^2-s-20)*U^2*Z^4+12*s^2*(s^2-4*s+6)*U^3*Z^2-
    6*(3*s^2-7*s+1)*U^4
  change 2*H*Z^2+2*(A*q+E*Z*p)*W^2-A*(2*T*p*Z^3+J*p^2)=Z*W^3*C v at hv
  have hU : U.eval 0=(P.eval 0)^2 := by simp [U,a,s]
  have hB := congrArg (eval 0) he
  simp at hB
  have hW : (W.eval 0)^2=(U.eval 0)^3 := by
    rw [hU]; simp only [W,eval_mul,mul_pow,hB]; ring
  have zt := cep_polynomial_manin_at_zero U W Z H J T v hz
    (hU.symm ▸ pow_ne_zero 2 h₀) hW (by simp [H,s])
    (by simp [J,a,b,s])
  have hresult : Z.eval 0 ≠ 0 ∧ v ≠ 0 := by
    apply zt
    dsimp only [A,E,s] at hv
    linear_combination hv
  have ev := congrArg (eval 0) hv
  simp [A,E,H,s] at ev
  have hsq := congrArg (fun x : ℝ => x^2) ev
  have w6 : (W.eval 0)^6=(U.eval 0)^9 := by rw [show (W.eval 0)^6=((W.eval 0)^2)^3 by ring,hW]; ring
  have hnormal : (P.eval 0)^2*v^2=144*(Z.eval 0)^2 := by
    rw [← hU]
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 8 (hU.symm ▸ pow_ne_zero 2 h₀)) (pow_ne_zero 2 hresult.1))
    linear_combination -hsq - (Z.eval 0)^2*v^2*w6
  exact ⟨P,Z,B,v,hcop,hresult.1,h₀,hd,he,hresult.2,hnormal,hv⟩


open Filter Topology MeasureTheory in
 

theorem cep_moving_integral_derivative (f : ℝ → ℝ → ℝ) (r : ℝ → ℝ) (s b p d : ℝ)
    (hc : Continuous f.uncurry) (hr : HasDerivAt r p s)
    (hd : HasDerivAt (fun x => ∫ t in r s..b, f x t) d s) :
    HasDerivAt (fun x => ∫ t in r x..b, f x t) (d-p*f s (r s)) s := by
  let M (u : ℝ × ℝ) := ∫ t in (0:ℝ)..1, f u.1 ((u.2-r s)*t+r s)
  have mc : Continuous M := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact hc.comp (by fun_prop : Continuous
      (fun u : (ℝ × ℝ) × ℝ => (u.1.1,(u.1.2-r s)*u.2+r s)))
  have ms : M (s,r s)=f s (r s) := by simp [M]
  have mt := (mc.continuousAt.comp (continuousAt_id.prodMk hr.continuousAt)).tendsto
  change Tendsto (fun x => M (x,r x)) (𝓝 s) (𝓝 (M (s,r s))) at mt
  rw [ms] at mt
  let g (x : ℝ) := ∫ t in r s..r x, f x t
  have rule (x : ℝ) : g x=(r x-r s)*M (x,r x) := by
    change _ = (r x-r s) • ∫ t in (0:ℝ)..1, f x ((r x-r s)*t+r s)
    rw [intervalIntegral.smul_integral_comp_mul_add]; simp [g]
  have dg : HasDerivAt g (p*f s (r s)) s := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    apply (hr.tendsto_slope.mul (mt.mono_left nhdsWithin_le_nhds)).congr'
    filter_upwards with x
    simp only [slope_def_field, rule,sub_self,zero_mul,sub_zero]
    ring
  apply (hd.sub dg).congr_of_eventuallyEq
  filter_upwards with x
  have cont : Continuous (f x) := hc.uncurry_left x
  have eq := intervalIntegral.integral_add_adjacent_intervals
    (cont.intervalIntegrable (μ:=volume) (r s) (r x)) (cont.intervalIntegrable (μ:=volume) (r x) b)
  change _ = (∫ t in r s..b, f x t) - ∫ t in r s..r x, f x t
  linarith


 


theorem cep_period_compact_ode :
    let s := fun t : ℝ => -t/(1-t)
    let z := fun t => -(s t)*cepTwistPeriod (s t)
    let v := fun t => (cepTwistPeriod (s t)+s t*cepTwistPeriodDeriv (s t))/(1-t)^2
    ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < z t ∧ HasDerivAt z (v t) t ∧
      HasDerivAt (fun x => 4*(4-3*x)*v x)
        (-((1/(1-t)^2+1/(t*(1-t))+3/t^2)*z t)) t := by
  intro s z v t ht
  have hn : 1-t ≠ 0 := by linarith [ht.2]
  have tn := ht.1.ne'
  have hs : s t < 0 := div_neg_of_neg_of_pos (by linarith [ht.1]) (by linarith [ht.2])
  have hI := hasDerivAt_id t
  have h1 := (hasDerivAt_const t (1:ℝ)).sub hI
  have ds : HasDerivAt s (-1/(1-t)^2) t := by
    convert hI.neg.div h1 hn using 1 <;> first | rfl | (dsimp; field_simp; ring)
  obtain ⟨hpos,hf,hF⟩ := cep_positive_period
  have df := (hf _ hs).comp t ds
  have dF := (hF _ hs).comp t ds
  refine ⟨mul_pos (neg_pos.mpr hs) (hpos _ hs), ?_, ?_⟩
  · convert ds.neg.mul df using 1 <;> first | rfl | (dsimp [v]; field_simp)
  let A := fun w : ℝ => 4*w^2*(w-4)*(w-1)
  let m := fun x : ℝ => 4*(4-3*x)/(1-x)^2
  let n := fun x : ℝ => -(1-x)/x
  have dm : HasDerivAt m ((20-12*t)/(1-t)^3) t := by
    have d := ((hasDerivAt_const t (4:ℝ)).sub (hI.const_mul 3)).const_mul 4
    convert d.div (h1.pow 2) (pow_ne_zero 2 hn) using 1 <;> first | rfl | (dsimp; field_simp; ring)
  have dn : HasDerivAt n (1/t^2) t := by
    convert h1.neg.div hI tn using 1 <;> first | rfl | (dsimp; field_simp; ring)
  have calcD := (dm.mul df).add (dn.mul dF)
  have heq {x : ℝ} (h : x ∈ Set.Ioo (0:ℝ) 1) :
      4*(4-3*x)*v x=m x*cepTwistPeriod (s x)+n x*(A (s x)*cepTwistPeriodDeriv (s x)) := by
    have hx : 1-x ≠ 0 := by linarith [h.2]
    dsimp [A,m,n,v,s]
    field_simp [h.1.ne',hx]; ring
  apply HasDerivAt.congr_of_eventuallyEq (f:=fun x => m x*cepTwistPeriod (s x)+n x*(A (s x)*cepTwistPeriodDeriv (s x))) _
    (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx using heq hx)
  convert calcD using 1 <;> first | rfl | (dsimp [s,z,m,n,A]; field_simp; ring)


private theorem cep_interval_mono (F D : ℝ → ℝ) (b : ℝ)
    (h : ∀ t ∈ Set.Ioo 0 b, HasDerivAt F (D t) t ∧ 0 ≤ D t) :
    MonotoneOn F (Set.Ioo 0 b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo ..)
  · exact fun t ht => (h t ht).1.continuousAt.continuousWithinAt
  · exact fun t ht => (h t (interior_subset ht)).1.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨h₁,h₂⟩ := h t (interior_subset ht)
    rwa [h₁.deriv]

open Filter Topology Set in
 

theorem cep_period_small_near_endpoint (z h p q : ℝ → ℝ)
    (hh : ∀ t ∈ Ioo (0:ℝ) 1, 0 < z t ∧ 0 < p t ∧ p t ≤ 16 ∧ 1/t^2 ≤ q t ∧
      HasDerivAt z (h t/p t) t ∧ HasDerivAt h (-(q t*z t)) t)
    {b ε : ℝ} (hb : 0 < b) (hb' : b < 1) (he : 0 < ε) :
    ∃ t ∈ Ioo 0 b, z t < ε := by
  by_contra! lower
  have sub {t : ℝ} (ht : t ∈ Ioo 0 b) : t ∈ Ioo 0 1 := ⟨ht.1,ht.2.trans hb'⟩
  let u := b/2
  have hu : u ∈ Ioo 0 b := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  have mon := cep_interval_mono (fun t => ε/t-h t) (fun t => -ε/t^2+q t*z t) b (by
    intro t ht
    obtain ⟨_,_,_,hq,_,dh⟩ := hh t (sub ht)
    refine ⟨?_, ?_⟩
    · convert ((hasDerivAt_const t ε).div (hasDerivAt_id t) ht.1.ne').sub dh using 1 <;>
        first | rfl | (dsimp; ring)
    · have H := mul_le_mul hq (lower t ht) he.le ((by positivity : 0 ≤ 1/t^2).trans hq)
      rw [one_div] at H
      rw [div_eq_inv_mul]; linarith)
  let K := ε/u-h u
  let a := min (u/2) (ε/(2*(|K|+1)))
  have ha : 0 < a := lt_min (half_pos hu.1) (div_pos he (by positivity))
  have hau : a < u := (min_le_left ..).trans_lt (half_lt_self hu.1)
  have haK : 2*a*K ≤ ε := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*(|K|+1))).mp (min_le_right (u/2) (ε/(2*(|K|+1))))
    change a*(2*(|K|+1)) ≤ ε at h
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self K) ha.le]
  have hK {t : ℝ} (ht : t ∈ Ioo 0 a) : ε/2 ≤ t*h t := by
    have ht' : t ∈ Ioo 0 b := ⟨ht.1,ht.2.trans (hau.trans hu.2)⟩
    have hm₀ := mon ht' hu (ht.2.trans hau).le
    change ε/t-h t ≤ K at hm₀
    have hm := (div_le_iff₀ ht.1).mp (show ε/t ≤ K+h t by linarith)
    have hKt : t*K ≤ ε/2 := by
      rcases le_or_gt 0 K with hk|hk
      · nlinarith [mul_le_mul_of_nonneg_right ht.2.le hk]
      · nlinarith [mul_neg_of_pos_of_neg ht.1 hk]
    nlinarith
  have mon₂ := cep_interval_mono (fun t => z t-(ε/32)*Real.log t)
      (fun t => h t/p t-(ε/32)*t⁻¹) a (by
    intro t ht
    obtain ⟨_,hp,hp',_,dz,_⟩ := hh t ⟨ht.1,ht.2.trans (hau.trans (hu.2.trans hb'))⟩
    refine ⟨dz.sub ((Real.hasDerivAt_log ht.1.ne').const_mul _), ?_⟩
    apply sub_nonneg.mpr
    rw [le_div_iff₀ hp,← mul_le_mul_iff_right₀ ht.1]
    calc
      t*((ε/32)*t⁻¹*p t) = (ε/32)*p t := by field_simp [ht.1.ne']
      _ ≤ ε/2 := by nlinarith [mul_le_mul_of_nonneg_left hp' he.le]
      _ ≤ t*h t := hK ht)
  let v := a/2
  have hv : v ∈ Ioo 0 a := ⟨half_pos ha,half_lt_self ha⟩
  have logbound := (Real.tendsto_log_nhdsGT_zero.eventually_lt_atBot
    (Real.log v-32*z v/ε))
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), t < v := (eventually_lt_nhds hv.1).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,hl,ht,ht'⟩ := (logbound.and (small.and self_mem_nhdsWithin)).exists
  have hz := (hh t ⟨ht',ht.trans (hv.2.trans (hau.trans (hu.2.trans hb')))⟩).1
  have hm := mon₂ ⟨ht',ht.trans hv.2⟩ hv ht.le
  dsimp only at hm
  have hbad := (lt_div_iff₀ he).mp (show Real.log t-Real.log v < -(32*z v)/ε by rw [neg_div]; linarith)
  nlinarith


open Set in
 

theorem cep_period_flux_small (z h p q : ℝ → ℝ)
    (hh : ∀ t ∈ Ioo (0:ℝ) 1, 0 < z t ∧ 0 < p t ∧ p t ≤ 16 ∧ 1/t^2 ≤ q t ∧
      HasDerivAt z (h t/p t) t ∧ HasDerivAt h (-(q t*z t)) t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Ioo (0:ℝ) (1/2), t < δ ∧ z t < δ ∧ |t*h t| < δ := by
  have mon := cep_interval_mono (fun x => -h x) (fun x => q x*z x) 1 (by
    intro x hx
    obtain ⟨hz,_,_,hq,_,dh⟩ := hh x hx
    exact ⟨by convert dh.neg using 1 <;> first | rfl | ring,mul_nonneg ((by positivity : 0 ≤ 1/x^2).trans hq) hz.le⟩)
  let b := min (1/2:ℝ) (δ/(|h (1/2)|+1))
  have hb : 0 < b := lt_min (by norm_num) (by positivity)
  have hb' : b ≤ 1/2 := min_le_left .. 
  obtain ⟨t,ht,hz⟩ := cep_period_small_near_endpoint z h p q hh hb (by linarith) (show 0 < δ/32 by positivity)
  have hhalf : t < 1/2 := ht.2.trans_le hb'
  have hhalf' : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1,by linarith⟩
  have hsize : t*(|h (1/2)|+1) < δ :=
    (lt_div_iff₀ (by positivity)).mp (ht.2.trans_le (min_le_right ..))
  refine ⟨t,⟨ht.1,hhalf⟩,by nlinarith [mul_nonneg ht.1.le (abs_nonneg (h (1/2)))],by linarith,?_⟩
  rw [abs_lt]
  constructor
  · have hm := mon hhalf' (show (1/2:ℝ) ∈ Ioo 0 1 by constructor <;> norm_num) hhalf.le
    dsimp only at hm
    have ht0 := ht.1
    nlinarith [mul_le_mul_of_nonneg_left (show h (1/2) ≤ h t by linarith) ht.1.le,
      mul_le_mul_of_nonneg_left (neg_abs_le (h (1/2))) ht.1.le]
  · by_cases hn : h t ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.1.le hn).trans_lt hδ
    have interval {x : ℝ} (hx : x ∈ Icc (t/2) t) : x ∈ Ioo (0:ℝ) 1 :=
      ⟨(half_pos ht.1).trans_le hx.1,hx.2.trans_lt hhalf'.2⟩
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope z (fun x => h x/p x) (half_lt_self ht.1)
      (fun x hx => (hh x (interval hx)).2.2.2.2.1.continuousAt.continuousWithinAt)
      (fun x hx => (hh x (interval ⟨hx.1.le,hx.2.le⟩)).2.2.2.2.1)
    have hc' := interval ⟨hc.1.le,hc.2.le⟩
    obtain ⟨_,hp,hp',_,_,_⟩ := hh c hc'
    have hle := mon hc' hhalf' hc.2.le
    dsimp only at hle
    have h₁ : h t/16 ≤ h c/p c := by
      apply (le_div_iff₀ hp).mpr
      nlinarith [mul_le_mul_of_nonneg_left hp' (le_of_not_ge hn)]
    have H := (eq_div_iff (sub_pos.mpr (half_lt_self ht.1)).ne').mp he
    have hz' := (hh (t/2) ⟨half_pos ht.1,(half_lt_self ht.1).trans hhalf'.2⟩).1
    nlinarith [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr (half_le_self ht.1.le))]


 

theorem cep_period_compact_endpoints :
    let s := fun t : ℝ => -t/(1-t)
    let z := fun t => -(s t)*cepTwistPeriod (s t)
    let v := fun t => (cepTwistPeriod (s t)+s t*cepTwistPeriodDeriv (s t))/(1-t)^2
    let p := fun t : ℝ => 4*(4-3*t)
    let h := fun t => p t*v t
    ∀ δ > 0, (∃ t ∈ Set.Ioo (0:ℝ) (1/2), t < δ ∧ z t < δ ∧ |t*h t| < δ) ∧
      (∃ t ∈ Set.Ioo (1/2:ℝ) 1, 1-t < δ ∧ z t < δ ∧ |(1-t)*h t| < δ) := by
  intro s z v p h δ hδ
  let q := fun t : ℝ => 1/(1-t)^2+1/(t*(1-t))+3/t^2
  have original (t : ℝ) (ht : t ∈ Set.Ioo 0 1) := cep_period_compact_ode t ht
  have bounds (t : ℝ) (ht : t ∈ Set.Ioo 0 1) : 0 < p t ∧ p t ≤ 16 ∧ 1/t^2 ≤ q t ∧ 1/(1-t)^2 ≤ q t := by
    have hn : 0 < 1-t := by linarith [ht.2]
    have hp : 0 ≤ 1/(t*(1-t)) := by have := ht.1; positivity
    dsimp [p,q]
    constructor
    · linarith [ht.2]
    constructor
    · linarith [ht.1]
    constructor
    · have : 0 ≤ 1/(1-t)^2 := by positivity
      have hl : 1/t^2 ≤ 3/t^2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
      linarith
    · have : 0 ≤ 3/t^2 := by positivity
      linarith
  have dz (t : ℝ) (ht : t ∈ Set.Ioo 0 1) : HasDerivAt z (h t/p t) t := by
    rw [show h t/p t=v t by dsimp only [h]; field_simp [(bounds t ht).1.ne']]
    exact (original t ht).2.1
  refine ⟨cep_period_flux_small z h p q (fun t ht => ⟨(original t ht).1,(bounds t ht).1,
    (bounds t ht).2.1,(bounds t ht).2.2.1,dz t ht,(original t ht).2.2⟩) hδ, ?_⟩
  obtain ⟨x,hx,hxδ,hz,hh⟩ := cep_period_flux_small (fun t => z (1-t)) (fun t => -h (1-t))
    (fun t => p (1-t)) (fun t => q (1-t)) (fun t ht => by
      have ht' : 1-t ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
      have d := (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
      refine ⟨(original _ ht').1,(bounds _ ht').1,(bounds _ ht').2.1,
        by simpa using (bounds _ ht').2.2.2, ?_, ?_⟩
      · convert (dz _ ht').comp t d using 1 <;> first | rfl | ring
      · convert ((original _ ht').2.2.comp t d).neg using 1 <;> first | rfl | ring) hδ
  exact ⟨1-x,⟨by linarith [hx.2],by linarith [hx.1]⟩,by simpa using hxδ,hz,by simpa using hh⟩


open Set in
 


theorem cep_compact_green_obstruction (W G : ℝ → ℝ) (c K b : ℝ)
    (hK : 0 ≤ K) (hb : 0 < b)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, 0 < G t ∧ HasDerivAt W (c*G t) t) :
    let s := fun t : ℝ => -t/(1-t)
    let z := fun t => -(s t)*cepTwistPeriod (s t)
    let h := fun t => 4*(4-3*t)*((cepTwistPeriod (s t)+s t*cepTwistPeriodDeriv (s t))/(1-t)^2)
    (∀ t ∈ Ioo (0:ℝ) 1, t < b → |W t| ≤ K*(z t+|t*h t|)) →
    (∀ t ∈ Ioo (0:ℝ) 1, 1-t < b → |W t| ≤ K*(z t+|(1-t)*h t|)) → c=0 := by
  intro s z h left right
  by_contra hc
  let F := fun t => c*W t
  have mon : StrictMonoOn F (Ioo (0:ℝ) 1) := by
    have d (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt F (c*(c*G t)) t := (hd t ht).2.const_mul c
    apply strictMonoOn_of_deriv_pos (convex_Ioo ..) (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    intro x hx
    have ht := interior_subset hx
    rw [(d x ht).deriv]
    rw [← mul_assoc,← sq]
    exact mul_pos (sq_pos_of_ne_zero hc) (hd x ht).1
  let m := F (2/3)-F (1/3)
  have mpos : 0 < m := sub_pos.mpr (mon (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by norm_num))
  let δ := min (min b (1/3)) (m/(8*(|c|+1)*(K+1)))
  have dpos : 0 < δ := lt_min (lt_min hb (by norm_num)) (by positivity)
  have db : δ ≤ b := (min_le_left ..).trans (min_le_left ..)
  have dt : δ ≤ 1/3 := (min_le_left ..).trans (min_le_right ..)
  have dm : δ*(8*(|c|+1)*(K+1)) ≤ m := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  obtain ⟨⟨a,ha,haδ,az,ah⟩,⟨y,hy,hyδ,yz,yh⟩⟩ := cep_period_compact_endpoints δ dpos
  change z a < δ at az
  change z y < δ at yz
  change |a*h a| < δ at ah
  change |(1-y)*h y| < δ at yh
  have ha' : a ∈ Ioo (0:ℝ) 1 := ⟨ha.1,by linarith [ha.2]⟩
  have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hy.1],hy.2⟩
  have bound (x : ℝ) (H : |W x| ≤ K*(2*δ)) : |F x| ≤ |c| * (K*(2*δ)) := by
    dsimp only [F]; rw [abs_mul]; exact mul_le_mul_of_nonneg_left H (abs_nonneg c)
  have ba := bound a ((left a ha' (haδ.trans_le db)).trans (mul_le_mul_of_nonneg_left (by linarith) hK))
  have by' := bound y ((right y hy' (hyδ.trans_le db)).trans (mul_le_mul_of_nonneg_left (by linarith) hK))
  have ma := mon ha' (by constructor <;> norm_num : (1/3:ℝ) ∈ Ioo 0 1) (haδ.trans_le dt)
  have my := mon (by constructor <;> norm_num : (2/3:ℝ) ∈ Ioo 0 1) hy' (by linarith)
  have hsmall : 4*δ* |c| * K < m := by
    have H : |c| * K ≤ (|c|+1)*(K+1) := by nlinarith [abs_nonneg c]
    nlinarith [mul_le_mul_of_nonneg_left H dpos.le, mul_pos dpos (show 0 < (|c|+1)*(K+1) by positivity)]
  dsimp only [m] at hsmall
  linarith [neg_abs_le (F a),le_abs_self (F y)]



noncomputable section
open Filter Topology Set MeasureTheory

private theorem cep_fixed_endpoint_deriv (f df : ℝ → ℝ → ℝ) (s a b : ℝ) (hs : s < 0)
    (hc : ∀ z < 0, Continuous (f z))
    (hdc : ∀ p : ℝ × ℝ, p.1 < 0 → ContinuousAt (fun q : ℝ × ℝ => df q.1 q.2) p)
    (hd : ∀ z < 0, ∀ t, HasDerivAt (fun v => f v t) (df z t) z) :
    HasDerivAt (fun v => ∫ t in a..b, f v t) (∫ t in a..b, df s t) s := by
  let l := b-a
  let T := fun t : ℝ => l*t+a
  have eq (F : ℝ → ℝ) : (∫ t in a..b, F t) = l * ∫ t in (0:ℝ)..1, F (T t) := by
    change _ = l • ∫ t in (0:ℝ)..1, F (l*t+a)
    rw [intervalIntegral.smul_integral_comp_mul_add]; simp [l]
  simp_rw [eq]
  apply HasDerivAt.const_mul
  apply cep_integral_deriv (fun x t => f x (T t)) (fun x t => df x (T t)) s hs
  · exact fun x hx => (hc x hx).comp (by dsimp [T]; fun_prop)
  · intro x hx
    exact (hdc (x.1,T x.2) hx).comp (f:=fun q : ℝ × ℝ => (q.1,T q.2)) (by dsimp [T]; fun_prop :
      ContinuousAt (fun q : ℝ × ℝ => (q.1,T q.2)) x)
  · exact fun x hx t => hd x hx (T t)

private theorem cep_variable_endpoint_deriv (f df : ℝ → ℝ → ℝ) (r : ℝ → ℝ)
    (s p : ℝ) (hs : s < 0) (hr : HasDerivAt r p s)
    (hc : ∀ q : ℝ × ℝ, q.1 < 0 → ContinuousAt f.uncurry q)
    (hdc : ∀ q : ℝ × ℝ, q.1 < 0 → ContinuousAt df.uncurry q)
    (hd : ∀ z < 0, ∀ t, HasDerivAt (fun v => f v t) (df z t) z) :
    HasDerivAt (fun x => ∫ t in r x..(1:ℝ), f x t)
      ((∫ t in r s..(1:ℝ), df s t)-p*f s (r s)) s := by
  let F := fun x t => f (min x (s/2)) t
  have hE : ∀ᶠ x in 𝓝 s, min x (s/2)=x :=
    (eventually_lt_nhds (by linarith : s<s/2)).mono fun _ h => min_eq_left h.le
  have cont : Continuous F.uncurry := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hn : min x.1 (s/2) < 0 := (min_le_right ..).trans_lt (by linarith)
    exact (hc (_,x.2) hn).comp (f:=fun q : ℝ × ℝ => (min q.1 (s/2),q.2)) (by fun_prop :
      ContinuousAt (fun q : ℝ × ℝ => (min q.1 (s/2),q.2)) x)
  have fixed := cep_fixed_endpoint_deriv f df s (r s) 1 hs (fun z hz =>
    continuous_iff_continuousAt.mpr fun t => (hc (z,t) hz).comp
      (continuousAt_const.prodMk continuousAt_id)) hdc hd
  have fixed' := fixed.congr_of_eventuallyEq (f₁:=fun x => ∫ t in r s..(1:ℝ), F x t)
    (by filter_upwards [hE] with x hx; simp only [F,hx])
  have moving := cep_moving_integral_derivative F r s 1 p _ cont hr fixed'
  have hs' : min s (s/2)=s := min_eq_left (by linarith)
  simp only [F,hs'] at moving
  apply moving.congr_of_eventuallyEq
  filter_upwards [hE] with x hx; simp only [hx]

end


noncomputable section
open Filter Topology MeasureTheory

private theorem cep_compact_density_graph (r : ℝ → ℝ) (s p : ℝ) (hs : s<0)
    (hr : HasDerivAt r p s) :
    HasDerivAt (fun x => cepDensity x (r x))
      (-(cepCompactHs s (r s)+cepCompactHt s (r s)*p)/(Real.sqrt (cepCompactH s (r s)))^3) s := by
  let t := r s
  have dx := hasDerivAt_id s
  have d1 := (hasDerivAt_const s (1:ℝ)).sub hr
  have de := (dx.pow 2).mul (dx.sub_const 3)
  have dQ := (hr.pow 2).add (de.mul (d1.pow 2))
  have dH := (dQ.pow 2).sub (((dx.pow 3).const_mul 4).mul (d1.pow 4))
  have hc : HasDerivAt (fun x => cepCompactH x (r x)) (cepCompactHs s t+cepCompactHt s t*p) s := by
    convert dH using 1 <;> first | rfl | (dsimp [t,cepCompactHs,cepCompactQ,cepCompactHt]; ring)
  have hv := cepCompactH_pos hs t
  have hb := (Real.sqrt_pos.mpr hv).ne'
  convert (hasDerivAt_const s (2:ℝ)).div (hc.sqrt hv.ne') hb using 1 <;>
    first | rfl | (dsimp [t] at *; field_simp; ring)

noncomputable def cepIncompletePeriod (r : ℝ → ℝ) (s : ℝ) :=
  ∫ t in r s..1, cepDensity s t

noncomputable def cepIncompleteSlope (r p : ℝ → ℝ) (s : ℝ) :=
  (∫ t in r s..1, cepDensityS s t)-p s*cepDensity s (r s)

private theorem cep_incomplete_equation (r p : ℝ → ℝ) (s q : ℝ) (hs : s<0)
    (dr : HasDerivAt r (p s) s) (dp : HasDerivAt p q s) :
    let t := r s
    let M := cepCompactD s t + 2*(cepA s*q+cepB s*p s)*cepCompactH s t-
      2*cepA s*cepCompactHs s t*p s-cepA s*cepCompactHt s t*(p s)^2
    HasDerivAt (cepIncompletePeriod r) (cepIncompleteSlope r p s) s ∧
    HasDerivAt (fun x => cepA x*cepIncompleteSlope r p x)
      (-M/(Real.sqrt (cepCompactH s t))^3-cepC s*cepIncompletePeriod r s) s := by
  intro t M
  refine ⟨cep_variable_endpoint_deriv cepDensity cepDensityS r s (p s) hs dr
    (fun x hx => (cep_period_continuity x hx).1)
    (fun x hx => (cep_period_continuity x hx).2.1) cep_density_deriv,?_⟩
  let dF := fun a y => cepPrimitiveT a y-cepC a*cepDensity a y
  have F := cep_variable_endpoint_deriv cepFlux dF r s (p s) hs dr
    (fun x hx => (by dsimp [cepA]; fun_prop : ContinuousAt (fun y : ℝ × ℝ => cepA y.1) x).mul
      (cep_period_continuity x hx).2.1)
    (fun x hx => (cep_period_continuity x hx).2.2.sub
      ((by dsimp [cepC]; fun_prop : ContinuousAt (fun y : ℝ × ℝ => cepC y.1) x).mul
        (cep_period_continuity x hx).1)) cep_flux_deriv
  have cont {F : ℝ → ℝ → ℝ} (hF : ∀ t, ContinuousAt F.uncurry (s,t)) : Continuous (F s) :=
    continuous_iff_continuousAt.mpr fun t => (hF t).comp (continuousAt_const.prodMk continuousAt_id)
  have hP := cont (F:=cepPrimitiveT) (fun y => (cep_period_continuity (s,y) hs).2.2)
  have hD := cont (F:=cepDensity) (fun y => (cep_period_continuity (s,y) hs).1)
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=r s) (b:=(1:ℝ))
    (fun y _ => cep_primitive_deriv s hs y) (hP.intervalIntegrable ..)
  have integral : (∫ y in r s..1, dF s y) = -cepPrimitive s t-cepC s*cepIncompletePeriod r s := by
    dsimp only [dF,cepIncompletePeriod,t]
    rw [intervalIntegral.integral_sub (hP.intervalIntegrable ..)
      ((show Continuous (fun y => cepC s*cepDensity s y) from continuous_const.mul hD).intervalIntegrable ..),ftc,intervalIntegral.integral_const_mul]
    simp [cepPrimitive,cepCompactD]
  rw [integral] at F
  have productD := ((cep_da s).mul dp).mul (cep_compact_density_graph r s (p s) hs dr)
  have H := F.sub productD
  have ident : (fun x => cepA x*cepIncompleteSlope r p x) =
      (fun x => ∫ y in r x..1, cepFlux x y) - ((cepA*p)*(fun x => cepDensity x (r x))) := by
    funext x
    simp [cepIncompleteSlope,cepFlux,intervalIntegral.integral_const_mul]; ring
  rw [ident]
  convert H using 1 <;> try rfl
  have pos := cepCompactH_pos hs t
  have sq := Real.sq_sqrt pos.le
  have hn := (Real.sqrt_pos.mpr pos).ne'
  dsimp only [M,cepPrimitive,cepFlux,cepDensity,cepDensityS,Pi.mul_apply]
  change _ = -(cepCompactD s t/(Real.sqrt (cepCompactH s t))^3)-cepC s*cepIncompletePeriod r s -
    p s*(cepA s*(-cepCompactHs s t/(Real.sqrt (cepCompactH s t))^3)) -
    ((cepB s*p s+cepA s*q)*(2/Real.sqrt (cepCompactH s t))+
      cepA s*p s*(-(cepCompactHs s t+cepCompactHt s t*p s)/(Real.sqrt (cepCompactH s t))^3))
  generalize hb : Real.sqrt (cepCompactH s t)=b at *
  field_simp
  linear_combination 2*(cepA s*q+cepB s*p s)*sq

end

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in

 

theorem cep_projective_manin_chart (P Z B : ℝ[X]) (v : ℝ)
    (hc : B^2=P^4+2*X^2*(X-3)*Z^2*P^2+X^3*(X-4)*(X-1)^2*Z^4)
    (hm : cepClearedManin P Z B=Z*(P*B)^3*C v) (hP : P ≠ 0) (hZ : Z ≠ 0) :
    let x : ℝ[X] := X
    let e := x^2*(x-3)
    let U := P^2+e*Z^2
    let D := P+Z
    let L := derivative P*Z-P*derivative Z
    let V := derivative L*D-2*L*derivative D
    let A := 4*x^2*(x-4)*(x-1)
    let E := 4*x*(4*x^2-15*x+8)
    let G := 6*x^3*(x-1)*(3*x^4-26*x^3+72*x^2-57*x+20)*P*Z^5-
      24*x^2*(x^2-4*x+6)*P^3*Z^3-6*(3*x^2-7*x+1)*P^5*Z
    let S := 2*U*(3*x^2-6*x)*Z^2-12*x^2*Z^4
    let T := 4*U*(P-e*Z)+16*x^3*Z^3
    2*(G*D+2*(A*V+E*D*L)*B^2-2*A*S*L*D-A*T*L^2) = D*B^3*C v := by
  intro x e U D L V A E G S T
  let es := 3*x^2-6*x
  let ess := 6*x-6
  let pd := cepWeightedDerivative Z U 2
  let qd := cepWeightedDerivative Z pd 3
  let L₂ := derivative L*Z-2*L*derivative Z
  have de : derivative e=es := by simp [e,es,x,derivative_mul,derivative_pow,map_ofNat]; ring
  have dde : derivative es=ess := by simp [es,ess,x,derivative_mul,derivative_pow,map_ofNat]; ring
  have hp : pd=es*Z^3+2*P*L := by
    dsimp [pd,cepWeightedDerivative,U,L]
    simp [derivative_add,derivative_mul,derivative_pow,de,map_ofNat]; ring
  have hq : qd=ess*Z^4+2*L^2+2*P*L₂ := by
    dsimp only [qd,cepWeightedDerivative]
    rw [hp]
    simp [derivative_mul,derivative_pow,dde,map_ofNat,L₂]
    dsimp only [L]; ring
  have hb : B^2=U^2-4*x^3*Z^4 := by dsimp [U,e,x]; linear_combination hc
  let H := -72*x^7*(x-1)*Z^8+12*x^5*(3*x^3-28*x^2+73*x-60)*U*Z^6+
    6*x^3*(9*x^2-x-20)*U^2*Z^4+12*x^2*(x^2-4*x+6)*U^3*Z^2-6*(3*x^2-7*x+1)*U^4
  let Hs := -es*B^2-12*x^2*P^2*Z^2
  let Hu := 2*U*P^2+B^2
  have hT : derivative (-e)*U^2+derivative (-(4*x^3))*U*Z^2+
      derivative ((-e)*(-(4*x^3)))*Z^4=Hs := by
    dsimp only [Hs]; rw [hb]
    simp [derivative_mul,derivative_pow,de,x,map_ofNat]
    dsimp [U,e,x]; ring
  have hJ : 3*U^2+2*(-e)*U*Z^2+(-(4*x^3))*Z^4=Hu := by
    dsimp only [Hu]; rw [hb]; dsimp only [U]; ring
  have heq : 2*H*Z^2+2*(A*qd+E*Z*pd)*(P*B)^2-A*(2*Hs*pd*Z^3+Hu*pd^2)=Z*(P*B)^3*C v := by
    rw [← hm,← hT,← hJ]
    simp only [cepClearedManin,neg_mul,sub_neg_eq_add,H,U,e,x,pd,qd,A,E]
  let G₀ := 6*x^3*(x-1)*(3*x^4-26*x^3+72*x^2-57*x+20)*P*Z^4-
    24*x^2*(x^2-4*x+6)*P^3*Z^2-6*(3*x^2-7*x+1)*P^5
  let M := G₀*Z^2+2*(A*L₂+E*Z*L)*B^2-2*A*(2*U*es-12*x^2*Z^2)*L*Z^3-4*A*P*U*L^2
  have hraw : 2*H*Z^2+2*(A*qd+E*Z*pd)*(P*B)^2-A*(2*Hs*pd*Z^3+Hu*pd^2)=2*P^3*M := by
    rw [hp,hq,mul_pow]
    dsimp only [M,G₀,Hs,Hu,H]
    rw [hb]
    dsimp only [U,e,es,ess,A,E]
    ring
  have gj : G=G₀*Z := by dsimp only [G,G₀]; ring
  have hs : S=(2*U*es-12*x^2*Z^2)*Z^2 := by dsimp only [S,es]; ring
  have ht : T*Z=4*P*U*D-4*B^2 := by dsimp only [T,D]; rw [hb]; dsimp only [U]; ring
  have dv : Z*V=D*L₂-2*L^2 := by
    dsimp only [D,V,L₂]
    rw [derivative_add]
    dsimp only [L]; ring
  have hm' : Z*(G*D+2*(A*V+E*D*L)*B^2-2*A*S*L*D-A*T*L^2)=D*M := by
    dsimp only [M]
    rw [gj,hs]
    linear_combination 2*A*B^2*dv-A*L^2*ht
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hP) hZ)
  linear_combination 2*P^3*hm' + D*heq-D*hraw


noncomputable section
open Polynomial

def cepSectionCoord (P Z : ℝ[X]) (x : ℝ) := P.eval x/(P+Z).eval x
def cepSectionSlope (P Z : ℝ[X]) (x : ℝ) :=
  (derivative P*Z-P*derivative Z).eval x/((P+Z).eval x)^2

 


theorem cep_section_incomplete_ode (P Z B : ℝ[X]) (v x : ℝ) (hx : x < 0)
    (hP : P ≠ 0) (hZ : Z ≠ 0) (hn : (P+Z).eval x ≠ 0) (hb : B.eval x ≠ 0)
    (hc : B^2=P^4+2*X^2*(X-3)*Z^2*P^2+X^3*(X-4)*(X-1)^2*Z^4)
    (hm : cepClearedManin P Z B=Z*(P*B)^3*C v) :
    let t := cepSectionCoord P Z
    let dt := cepSectionSlope P Z
    let g := cepIncompletePeriod t
    let dg := cepIncompleteSlope t dt
    HasDerivAt g (dg x) x ∧ HasDerivAt (fun a => cepA a*dg a)
      (-(v/2*(B.eval x/|B.eval x|)^3)-cepC x*g x) x := by
  intro t dt g dg
  let d := P+Z
  let l := derivative P*Z-P*derivative Z
  let j := derivative l*d-2*l*derivative d
  let n := d.eval x
  let b := B.eval x
  let y := P.eval x
  let z := Z.eval x
  let u := y^2+x^2*(x-3)*z^2
  have nd : n ≠ 0 := hn
  have bs : b^2=u^2-4*x^3*z^4 := by
    have h := congrArg (eval x) hc
    simp only [eval_pow,eval_add,eval_mul,eval_X,eval_sub,eval_ofNat,eval_one] at h
    dsimp [b,u,y,z]; linear_combination h
  have hp := P.hasDerivAt x
  have hd := d.hasDerivAt x
  have hl := l.hasDerivAt x
  have dr : HasDerivAt t (dt x) x := by
    convert hp.div hd hn using 1 <;> first | rfl | (simp [dt,cepSectionSlope,d,derivative_add]; ring)
  have dd : HasDerivAt dt (j.eval x/n^3) x := by
    convert hl.div (hd.pow 2) (pow_ne_zero 2 hn) using 1 <;> first | rfl |
      (simp [j,n,eval_mul,eval_sub]; field_simp [hn])
  obtain ⟨hg,hg'⟩ := cep_incomplete_equation t dt x (j.eval x/n^3) hx dr dd
  refine ⟨hg,?_⟩
  let G := 6*x^3*(x-1)*(3*x^4-26*x^3+72*x^2-57*x+20)*y*z^5-
    24*x^2*(x^2-4*x+6)*y^3*z^3-6*(3*x^2-7*x+1)*y^5*z
  let S := 2*u*(3*x^2-6*x)*z^2-12*x^2*z^4
  let T := 4*u*(y-x^2*(x-3)*z)+16*x^3*z^3
  have he := congrArg (eval x) (cep_projective_manin_chart P Z B v hc hm hP hZ)
  change eval x _=eval x _ at he
  simp only [eval_add,eval_mul,eval_X,eval_pow,eval_ofNat,eval_one,eval_sub,eval_C] at he
  have H : 2*(G*n+2*(cepA x*j.eval x+cepB x*n*l.eval x)*b^2-
      2*cepA x*S*l.eval x*n-cepA x*T*(l.eval x)^2)=n*b^3*v := by
    simpa only [G,n,d,S,T,u,b,y,z,j,l,cepA,cepB,eval_add,eval_mul,eval_sub,eval_ofNat] using he
  have te : t x=y/n := rfl
  have tz : 1-t x=z/n := by rw [te]; field_simp [nd]; simp [n,d,y,z]
  have cQ : cepCompactQ x (t x)=u/n^2 := by
    dsimp only [cepCompactQ]; rw [tz,te]; dsimp only [u]; field_simp
  have cH : cepCompactH x (t x)=b^2/n^4 := by
    dsimp only [cepCompactH]; rw [cQ,tz,bs]; field_simp
  have cS : cepCompactHs x (t x)=S/n^4 := by
    dsimp only [cepCompactHs]; rw [cQ,tz]; dsimp only [S]; field_simp
  have cT : cepCompactHt x (t x)=T/n^3 := by
    dsimp only [cepCompactHt]; rw [cQ,tz,te]; dsimp only [T]; field_simp; ring
  have cD : cepCompactD x (t x)=G/n^6 := by
    dsimp only [cepCompactD]; rw [tz,te]; dsimp only [G,cepPa,cepPb,cepPc]; field_simp; ring
  have cR : Real.sqrt (cepCompactH x (t x))=|b|/n^2 := by
    rw [cH,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq_eq_abs,
      show n^4=(n^2)^2 by ring,Real.sqrt_sq_eq_abs,abs_of_nonneg (sq_nonneg n)]
  change HasDerivAt (fun a => cepA a*dg a) _ x at hg'
  convert hg' using 1
  rw [cR,cD,cH,cS,cT]
  change -(v/2*(b/|b|)^3)-_ = _
  have de : dt x=l.eval x/n^2 := rfl
  rw [de]
  have absn : |b| ≠ 0 := abs_ne_zero.mpr hb
  field_simp [nd,absn]
  linear_combination H
end


noncomputable section
open Set MeasureTheory

private def cepTail (s t : ℝ) := ∫ y in t..(1:ℝ), cepDensity s y

private theorem cep_density_homogeneous (s y z : ℝ) (hd : y+z ≠ 0) :
    cepDensity s (y/(y+z)) =
      2*(y+z)^2/Real.sqrt ((y^2+s^2*(s-3)*z^2)^2-4*s^3*z^4) := by
  have h : 1-y/(y+z)=z/(y+z) := by field_simp; ring
  have H : cepCompactH s (y/(y+z))=((y^2+s^2*(s-3)*z^2)^2-4*s^3*z^4)/(y+z)^4 := by
    dsimp [cepCompactH,cepCompactQ]; rw [h]; field_simp
  have hroot : Real.sqrt (cepCompactH s (y/(y+z))) =
      Real.sqrt ((y^2+s^2*(s-3)*z^2)^2-4*s^3*z^4)/(y+z)^2 := by
    rw [H,Real.sqrt_div' _ (by positivity),show (y+z)^4=((y+z)^2)^2 by ring,
      Real.sqrt_sq_eq_abs,abs_of_nonneg (sq_nonneg _)]
  rw [cepDensity,hroot,div_div_eq_mul_div]

private theorem cep_transition_stationary (s : ℝ) (hs : s<0)
    (y z : ℝ → ℝ) (t p q : ℝ) (hy : HasDerivAt y p t) (hz : HasDerivAt z q t)
    (hadd : y t+z t ≠ 0) (hsub : y t-z t ≠ 0) :
    HasDerivAt (fun t => cepTail s (y t/(y t+z t))+cepTail s (y t/(y t-z t))) 0 t := by
  have cont : Continuous (cepDensity s) := continuous_iff_continuousAt.mpr fun u =>
    (cep_period_continuity (s,u) hs).1.comp (continuousAt_const.prodMk continuousAt_id)
  have d (u : ℝ) : HasDerivAt (cepTail s) (-cepDensity s u) u :=
    intervalIntegral.integral_hasDerivAt_left (cont.intervalIntegrable ..) cont.stronglyMeasurable.stronglyMeasurableAtFilter
      cont.continuousAt
  have a := (d _).comp t (hy.div (hy.add hz) hadd)
  have b := (d _).comp t (hy.div (hy.sub hz) hsub)
  convert a.add b using 1 <;> try rfl
  simp only [Pi.div_apply,Pi.add_apply,Pi.sub_apply]
  rw [cep_density_homogeneous s _ _ hadd,show y t-z t=y t+(-z t) by ring,
    cep_density_homogeneous s _ _ (by simpa only [← sub_eq_add_neg] using hsub)]
  simp only [neg_sq, (show Even 4 by decide : Even 4).neg_pow]
  field_simp [hadd,hsub,← sub_eq_add_neg]; ring

private theorem cep_projective_transition (s y z : ℝ) (hs : s<0) :
    (|y| < |z| → cepTail s (y/(y+z))+cepTail s (y/(y-z))=2*cepTwistPeriod s) ∧
    (|z| < |y| → cepTail s (y/(y+z))+cepTail s (y/(y-z))=0) := by
  have avoid {a b : ℝ} (h : |a| < |b|) : a+b ≠ 0 ∧ a-b ≠ 0 := by
    constructor
    · intro he; rw [eq_neg_of_add_eq_zero_left he,abs_neg] at h; exact (lt_irrefl _ h)
    · intro he; rw [sub_eq_zero.mp he] at h; exact (lt_irrefl _ h)
  have eq (F : ℝ → ℝ) (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt F 0 t) : F 1=F 0 := by
    obtain ⟨x,_,hx⟩ := exists_hasDerivAt_eq_slope F (fun _ => (0:ℝ)) zero_lt_one
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
      (fun t ht => hf t ⟨ht.1.le,ht.2.le⟩)
    exact sub_eq_zero.mp (by simpa using hx.symm)
  constructor
  · intro h
    have f := eq (fun t => cepTail s (t*y/(t*y+z))+cepTail s (t*y/(t*y-z))) (by
      intro t ht
      have H : |t*y| < |z| := by rw [abs_mul,abs_of_nonneg ht.1]; nlinarith [mul_le_mul_of_nonneg_right ht.2 (abs_nonneg y)]
      exact cep_transition_stationary s hs (fun t => t*y) (fun _ => z) t _ _
        ((hasDerivAt_id t).mul_const y) (hasDerivAt_const t z) (avoid H).1 (avoid H).2)
    change _ = 2*cepTail s 0
    simpa [two_mul] using f
  · intro h
    have hy : y ≠ 0 := fun he => (not_lt_of_ge (abs_nonneg z)) (by simpa [he] using h)
    have f := eq (fun t => cepTail s (y/(y+t*z))+cepTail s (y/(y-t*z))) (by
      intro t ht
      have H : |t*z| < |y| := by rw [abs_mul,abs_of_nonneg ht.1]; nlinarith [mul_le_mul_of_nonneg_right ht.2 (abs_nonneg z)]
      exact cep_transition_stationary s hs (fun _ => y) (fun t => t*z) t _ _
        (hasDerivAt_const t y) ((hasDerivAt_id t).mul_const z)
        (by simpa [add_comm] using (avoid H).1) (by intro he; exact (avoid H).2 (sub_eq_zero.mpr (sub_eq_zero.mp he).symm)))
    simpa [cepTail,hy] using f
end


noncomputable section
open Filter Topology Set Polynomial

private def cepSectionG (P Z : ℝ[X]) := cepIncompletePeriod (cepSectionCoord P Z)
private def cepSectionG' (P Z : ℝ[X]) := cepIncompleteSlope (cepSectionCoord P Z) (cepSectionSlope P Z)
private def cepSectionW (P Z : ℝ[X]) (s : ℝ) :=
  cepTwistPeriod s*(cepA s*cepSectionG' P Z s)-
    cepSectionG P Z s*(cepA s*cepTwistPeriodDeriv s)

private theorem cep_reflect_chart (P Z B : ℝ[X]) (v : ℝ)
    (hc : B^2=P^4+2*X^2*(X-3)*Z^2*P^2+X^3*(X-4)*(X-1)^2*Z^4)
    (hm : cepClearedManin P Z B=Z*(P*B)^3*C v) :
    B^2=(-P)^4+2*X^2*(X-3)*Z^2*(-P)^2+X^3*(X-4)*(X-1)^2*Z^4 ∧
    cepClearedManin (-P) Z B=Z*((-P)*B)^3*C (-v) := by
  constructor
  · linear_combination hc
  · have h : cepClearedManin (-P) Z B=cepClearedManin P Z B := by simp [cepClearedManin,neg_mul]
    rw [h,hm,map_neg]; ring

private theorem cep_nonvanishing_ordinate (P Z B : ℝ[X]) (hcop : IsCoprime P Z)
    (hc : B^2=P^4+2*X^2*(X-3)*Z^2*P^2+X^3*(X-4)*(X-1)^2*Z^4)
    (x : ℝ) (hx : x<0) : B.eval x ≠ 0 := by
  let u := (P.eval x)^2+x^2*(x-3)*(Z.eval x)^2
  have he := congrArg (eval x) hc
  simp only [eval_pow,eval_add,eval_mul,eval_X,eval_sub,eval_ofNat,eval_one] at he
  have hb : (B.eval x)^2=u^2-4*x^3*(Z.eval x)^4 := by dsimp only [u]; linear_combination he
  intro h
  by_cases hz : Z.eval x=0
  · obtain ⟨a,b,hab⟩ := hcop
    have h' := congrArg (eval x) hab
    simp only [eval_mul,eval_add,eval_one,hz,mul_zero,add_zero] at h'
    have hn : P.eval x ≠ 0 := by intro he; simp [he] at h'
    exact (pow_ne_zero 4 hn) (by simpa [h,hz] using he.symm)
  · have hneg : 0 < (-x)^3*(Z.eval x)^4 := mul_pos (pow_pos (neg_pos.mpr hx) _) ((show Even 4 by decide).pow_pos hz)
    nlinarith [sq_nonneg u]

private theorem cep_chart_wronskian_agrees (P Z B : ℝ[X]) (v x : ℝ) (hx : x < 0)
    (hP : P ≠ 0) (hZ : Z ≠ 0) (hb : B.eval x ≠ 0)
    (hn : (P+Z).eval x ≠ 0) (hn' : (-P+Z).eval x ≠ 0)
    (hc : B^2=P^4+2*X^2*(X-3)*Z^2*P^2+X^3*(X-4)*(X-1)^2*Z^4)
    (hm : cepClearedManin P Z B=Z*(P*B)^3*C v) :
    cepSectionW P Z x= -cepSectionW (-P) Z x := by
  obtain ⟨hc',hm'⟩ := cep_reflect_chart P Z B v hc hm
  have da := (cep_section_incomplete_ode P Z B v x hx hP hZ hn hb hc hm).1
  have db := (cep_section_incomplete_ode (-P) Z B (-v) x hx (neg_ne_zero.mpr hP) hZ hn' hb hc' hm').1
  change HasDerivAt (cepSectionG P Z) (cepSectionG' P Z x) x at da
  change HasDerivAt (cepSectionG (-P) Z) (cepSectionG' (-P) Z x) x at db
  have ne : |P.eval x| ≠ |Z.eval x| := by
    rintro he
    rcases abs_eq_abs.mp he with h | h
    · exact hn' (by simp [h])
    · exact hn (by simp [h])
  have ds (t : ℝ) : cepSectionG P Z t +cepSectionG (-P) Z t =
      cepTail t (P.eval t/(P.eval t+Z.eval t))+cepTail t (P.eval t/(P.eval t-Z.eval t)) := by
    dsimp [cepSectionG,cepIncompletePeriod,cepSectionCoord,cepTail]
    simp only [eval_add,eval_neg]
    rw [show -P.eval t+Z.eval t= -(P.eval t-Z.eval t) by ring,neg_div_neg_eq]
  have ep : ∃ m : ℝ, (fun t => cepSectionG P Z t+cepSectionG (-P) Z t) =ᶠ[𝓝 x]
      (fun t => m*cepTwistPeriod t) := by
    rcases lt_or_gt_of_ne ne with h|h
    · refine ⟨2,?_⟩
      filter_upwards [eventually_lt_nhds hx, P.continuous.abs.continuousAt.eventually_lt Z.continuous.abs.continuousAt h] with t ht he
      rw [ds]; exact (cep_projective_transition t _ _ ht).1 he
    · refine ⟨0,?_⟩
      filter_upwards [eventually_lt_nhds hx, Z.continuous.abs.continuousAt.eventually_lt P.continuous.abs.continuousAt h] with t ht he
      rw [ds,zero_mul]; exact (cep_projective_transition t _ _ ht).2 he
  obtain ⟨m,ep⟩ := ep
  have h₀ := ep.eq_of_nhds
  have hd := ((da.add db).congr_of_eventuallyEq ep.symm).unique ((cep_positive_period.2.1 x hx).const_mul m)
  dsimp only [cepSectionW]
  linear_combination cepA x*cepTwistPeriod x*hd-cepA x*cepTwistPeriodDeriv x*h₀

private theorem cep_section_wderiv (P Z B : ℝ[X]) (v x : ℝ) (hx : x<0)
    (hP : P ≠ 0) (hZ : Z ≠ 0) (hn : (P+Z).eval x ≠ 0) (hb : B.eval x ≠ 0)
    (hc : B^2=P^4+2*X^2*(X-3)*Z^2*P^2+X^3*(X-4)*(X-1)^2*Z^4)
    (hm : cepClearedManin P Z B=Z*(P*B)^3*C v) :
    HasDerivAt (cepSectionW P Z) (-(v/2*(B.eval x/|B.eval x|)^3)*cepTwistPeriod x) x := by
  obtain ⟨hg,hdg⟩ := cep_section_incomplete_ode P Z B v x hx hP hZ hn hb hc hm
  obtain ⟨_,hf,hdf⟩ := cep_positive_period
  convert ((hf x hx).mul hdg).sub (hg.mul (hdf x hx)) using 1 <;> first | rfl |
    (dsimp [cepA,cepC,cepSectionG,cepSectionG']; ring)

def cepGlobalW (P Z : ℝ[X]) (x : ℝ) :=
  if (P+Z).eval x = 0 then -cepSectionW (-P) Z x else cepSectionW P Z x

theorem cep_global_wronskian (P Z B : ℝ[X]) (v : ℝ) (hv : v ≠ 0)
    (hP : P ≠ 0) (hZ : Z ≠ 0) (hcop : IsCoprime P Z)
    (hc : B^2=P^4+2*X^2*(X-3)*Z^2*P^2+X^3*(X-4)*(X-1)^2*Z^4)
    (hm : cepClearedManin P Z B=Z*(P*B)^3*C v) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x < 0, HasDerivAt (cepGlobalW P Z) (c*cepTwistPeriod x) x := by
  have hb := cep_nonvanishing_ordinate P Z B hcop hc
  have hs : ∃ b : ℝ, b ≠ 0 ∧ ∀ x < 0, B.eval x/|B.eval x|=b := by
    rcases isPreconnected_Iio.mapsTo_Ioi_or_Iio B.continuous.continuousOn
      (fun x hx => hb x hx) with hp|hn
    · exact ⟨1,one_ne_zero,fun x hx => by rw [abs_of_pos (hp hx),div_self (hb _ hx)]⟩
    · exact ⟨-1,by norm_num,fun x hx => by rw [abs_of_neg (hn hx),div_neg,div_self (hb _ hx)]⟩
  obtain ⟨b,nb,hb'⟩ := hs
  refine ⟨-(v/2*b^3),neg_ne_zero.mpr (mul_ne_zero (div_ne_zero hv (by norm_num)) (pow_ne_zero _ nb)),?_⟩
  intro x hx
  rw [← hb' x hx]
  by_cases ha : (P+Z).eval x=0
  · have hn : (-P+Z).eval x ≠ 0 := by
      intro he
      simp only [eval_add,eval_neg] at he ha
      obtain ⟨a,b,h⟩ := hcop
      have H := congrArg (eval x) h
      have pz : P.eval x=0 := by linarith
      have zz : Z.eval x=0 := by linarith
      simp [pz,zz] at H
    obtain ⟨hc',hm'⟩ := cep_reflect_chart P Z B v hc hm
    have d := (cep_section_wderiv (-P) Z B (-v) x hx (neg_ne_zero.mpr hP) hZ hn (hb x hx) hc' hm').neg
    have e : cepGlobalW P Z =ᶠ[𝓝 x] -cepSectionW (-P) Z := by
      filter_upwards [eventually_lt_nhds hx,(-P+Z).continuous.continuousAt.eventually_ne hn] with y hy hny
      by_cases he : (P+Z).eval y=0
      · simp only [cepGlobalW,he,if_true,Pi.neg_apply]
      · simpa only [cepGlobalW,if_neg he,Pi.neg_apply] using cep_chart_wronskian_agrees P Z B v y hy hP hZ (hb y hy) he hny hc hm
    convert d.congr_of_eventuallyEq e using 1 <;> first | rfl | ring
  · apply (cep_section_wderiv P Z B v x hx hP hZ ha (hb x hx) hc hm).congr_of_eventuallyEq
    filter_upwards [(P+Z).continuous.continuousAt.eventually_ne ha] with y hy
    simp only [cepGlobalW,if_neg hy]
end


noncomputable section
open Filter Topology Set Polynomial

private def cepBase (t : ℝ) := -t/(1-t)

private theorem cep_reverse_eval (F : ℝ[X]) {x : ℝ} (hx : x ≠ 0) :
    F.reverse.eval x⁻¹*x^F.natDegree=F.eval x := by
  let := invertibleOfNonzero hx
  simpa only [invOf_eq_inv,eval₂_id] using eval₂_reverse_mul_pow (RingHom.id ℝ) x F

 

private theorem cep_ratio_infinity (F D : ℝ[X]) (m : ℕ) (hd : D ≠ 0)
    (hdeg : F.natDegree+m ≤ D.natDegree) :
    ∃ L : ℝ → ℝ, ContinuousAt L 1 ∧ ∀ᶠ t in 𝓝[≠] (1:ℝ),
      D.eval (cepBase t) ≠ 0 ∧ F.eval (cepBase t)/D.eval (cepBase t)=(1-t)^m*L t := by
  let e := D.natDegree-F.natDegree-m
  let u := fun t : ℝ => -(1-t)/t
  let L := fun t : ℝ => (-1/t)^m*(u t)^e*F.reverse.eval (u t)/D.reverse.eval (u t)
  have hu : ContinuousAt u 1 := by dsimp [u]; fun_prop (disch:=norm_num)
  have un : D.reverse.eval (u 1) ≠ 0 := by
    rw [show u 1=0 by simp [u],← coeff_zero_eq_eval_zero,coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr hd
  have dn := (D.reverse.continuous.continuousAt.comp hu).eventually_ne un
  refine ⟨L,by dsimp only [L]; fun_prop (disch:=first | exact un | norm_num),?_⟩
  filter_upwards [dn.filter_mono nhdsWithin_le_nhds,
    ((eventually_gt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds),
    self_mem_nhdsWithin] with t ht ht₀ h₁
  change t ≠ 1 at h₁
  have nz : 1-t ≠ 0 := sub_ne_zero.mpr h₁.symm
  have bn : cepBase t ≠ 0 := div_ne_zero (neg_ne_zero.mpr ht₀.ne') nz
  have ub : u t=(cepBase t)⁻¹ := by dsimp [u,cepBase]; field_simp
  have us : (1-t)*(-1/t)=u t := by dsimp only [u]; ring
  have iv : u t*cepBase t=1 := by rw [ub,inv_mul_cancel₀ bn]
  have df := cep_reverse_eval F bn
  have dd := cep_reverse_eval D bn
  rw [← ub] at df dd
  change D.reverse.eval (u t) ≠ 0 at ht
  have den : D.eval (cepBase t) ≠ 0 := dd ▸ mul_ne_zero ht (pow_ne_zero _ bn)
  refine ⟨den,?_⟩
  rw [div_eq_iff den,← df,← dd]
  dsimp only [L]
  rw [show D.natDegree=(m+e)+F.natDegree by dsimp only [e]; omega,pow_add]
  field_simp [ht]
  have hcancel : (1-t)^m*(-1/t)^m*(u t)^e*(cepBase t)^(m+e)=1 := by
    rw [← mul_pow,us,← pow_add,← mul_pow,iv,one_pow]
  linear_combination -(F.reverse.eval (u t))*hcancel

private theorem cep_projective_at_infinity (P Z : ℝ[X]) (hd : Z.natDegree+2 ≤ P.natDegree) :
    ∃ L N : ℝ → ℝ, ContinuousAt L 1 ∧ ContinuousAt N 1 ∧
      ∀ᶠ t in 𝓝[≠] (1:ℝ), (P+Z).eval (cepBase t) ≠ 0 ∧
        1-cepSectionCoord P Z (cepBase t)=(1-t)^2*L t ∧
        cepSectionSlope P Z (cepBase t)=(1-t)^3*N t := by
  let D := P+Z
  let K := derivative P*Z-P*derivative Z
  have dD : D.natDegree=P.natDegree := natDegree_add_eq_left_of_natDegree_lt (by omega)
  have nD : D ≠ 0 := by intro he; rw [he,natDegree_zero] at dD; omega
  have dK : K.natDegree+3 ≤ (D^2).natDegree := by
    rw [natDegree_pow,dD]
    have h : K = cepWeightedDerivative Z P 1 := by simp [K,cepWeightedDerivative]; ring
    have d := cep_weighted_derivative_degree Z P 1
    rw [← h] at d; omega
  obtain ⟨L,hL,he⟩ := cep_ratio_infinity Z D 2 nD (by omega)
  obtain ⟨N,hN,hf⟩ := cep_ratio_infinity K (D^2) 3 (pow_ne_zero _ nD) dK
  refine ⟨L,N,hL,hN,?_⟩
  filter_upwards [he,hf] with t he hf
  refine ⟨he.1,?_,by simpa only [cepSectionSlope,eval_pow,D,K] using hf.2⟩
  rw [← he.2]
  dsimp only [cepSectionCoord]
  change 1-P.eval _/D.eval _=Z.eval _/D.eval _
  field_simp [he.1]; simp [D]

end


noncomputable section
open Filter Topology Set MeasureTheory Polynomial

private theorem cep_bounded_average (F : ℝ → ℝ → ℝ) (a : ℝ)
    (h : ∀ y ∈ Icc (0:ℝ) 1, ContinuousAt F.uncurry (a,y)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t in 𝓝 a, |∫ y in (0:ℝ)..1, F t y| ≤ M := by
  have cont : ContinuousOn (F a) (Icc 0 1) := fun y hy =>
    ((h y hy).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  let M := |C|+1
  have H : ∀ᶠ t in 𝓝 a, ∀ y ∈ Icc (0:ℝ) 1, |F t y| < M := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    have hy' := hC y hy
    rw [Real.norm_eq_abs] at hy'
    exact (h y hy).abs.eventually_lt continuousAt_const (by dsimp [M]; linarith [le_abs_self C])
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  filter_upwards [H] with t ht
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (f:=F t) (a:=(0:ℝ)) (b:=1)
    (C:=M) (fun y hy => by rw [uIoc_of_le zero_le_one] at hy; exact (ht y ⟨hy.1.le,hy.2⟩).le)
  simpa using hi

private theorem cep_chart_boundary_bounds (P Z : ℝ[X]) (a : ℝ) (L N : ℝ → ℝ)
    (hL : ContinuousAt L a) (hN : ContinuousAt N a)
    (ha : a=1 ∨ a=0 ∧ L a < 1)
    (hmodel : ∀ᶠ t in 𝓝[≠] a,
      1-cepSectionCoord P Z (cepBase t)=(1-t)^2*L t ∧
      cepSectionSlope P Z (cepBase t)=(1-t)^3*N t) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t in 𝓝[≠] a, t ∈ Ioo (0:ℝ) 1 →
      |cepSectionG P Z (cepBase t)| ≤ M*(1-t)^2 ∧
      |cepSectionG' P Z (cepBase t)| ≤ M*(1-t)^3 := by
  let V := fun t y : ℝ => y*L t
  let Y := fun t y : ℝ => 1-(1-t)^2*V t y
  let Q := fun t y : ℝ => (Y t y)^2+t^2*(2*t-3)*(1-t)*(V t y)^2
  let H := fun t y : ℝ => (Q t y)^2+4*t^3*(1-t)^5*(V t y)^4
  let S := fun t y : ℝ => 2*Q t y*(3*t^2+6*t*(1-t))*(V t y)^2-12*t^2*(1-t)^4*(V t y)^4
  let F := fun t y => 2/Real.sqrt (H t y)
  let FS := fun t y => -S t y/(Real.sqrt (H t y))^3
  let g := fun t y => L t*F t y
  let dg := fun t y => (1-t)*L t*FS t y-N t*F t 1
  have hpos (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : 0 < H a y := by
    rcases ha with rfl|⟨rfl,h⟩
    · norm_num [H,Q,Y]
    · have hv : 0 < 1-y*L 0 := by
        rcases le_or_gt 0 (L 0) with hp|hn
        · nlinarith [mul_le_mul_of_nonneg_right hy.2 hp]
        · nlinarith [mul_nonpos_of_nonneg_of_nonpos hy.1 hn.le]
      simpa [H,Q,Y,V] using pow_pos (pow_pos hv 2) 2
  have hcont (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      ContinuousAt (fun w : ℝ × ℝ => F w.1 w.2) (a,y) ∧
      ContinuousAt (fun w : ℝ × ℝ => FS w.1 w.2) (a,y) := by
    have c : ContinuousAt (fun w : ℝ × ℝ => L w.1) (a,y) := hL.comp continuousAt_fst
    have n := (Real.sqrt_pos.mpr (hpos y hy)).ne'
    have ch : ContinuousAt (fun w : ℝ × ℝ => H w.1 w.2) (a,y) := by dsimp [H,Q,Y,V]; fun_prop
    have cs : ContinuousAt (fun w : ℝ × ℝ => S w.1 w.2) (a,y) := by dsimp [S,Q,Y,V]; fun_prop
    exact ⟨continuousAt_const.div ch.sqrt n,cs.neg.div (ch.sqrt.pow 3) (pow_ne_zero 3 n)⟩
  obtain ⟨M,mpos,hM⟩ := cep_bounded_average g a (fun y hy =>
    (hL.comp continuousAt_fst).mul (hcont _ hy).1)
  obtain ⟨D,dpos,hD⟩ := cep_bounded_average dg a (fun y hy => by
    have c₁ : ContinuousAt (fun w : ℝ × ℝ => F w.1 1) (a,y) :=
      (hcont 1 ⟨zero_le_one,le_rfl⟩).1.comp (x:=(a,y)) (f:=fun w : ℝ × ℝ => (w.1,(1:ℝ)))
        (continuousAt_fst.prodMk continuousAt_const)
    exact (((continuousAt_const.sub continuousAt_fst).mul (hL.comp continuousAt_fst)).mul
      (hcont y hy).2).sub ((hN.comp continuousAt_fst).mul c₁))
  refine ⟨M+D,by linarith,?_⟩
  filter_upwards [hmodel,hM.filter_mono nhdsWithin_le_nhds,hD.filter_mono nhdsWithin_le_nhds] with t ht hg hd
  intro hi
  have nt : 1-t ≠ 0 := by linarith [hi.2]
  let x := cepBase t
  let endp := cepSectionCoord P Z x
  have eq (f : ℝ → ℝ) : (∫ y in endp..1, f y) = (1-endp)*∫ y in (0:ℝ)..1, f (Y t y) := by
    have et : ∀ y, Y t y=(-(1-endp))*y+1 := by
      intro y; dsimp only [Y,V]; rw [show 1-endp=(1-t)^2*L t from ht.1]; ring
    simp_rw [et]
    have key := intervalIntegral.smul_integral_comp_mul_add (a:=(0:ℝ)) (b:=1) f (-(1-endp)) 1
    simp only [smul_eq_mul,mul_zero,zero_add,mul_one,neg_sub,sub_add_cancel] at key
    rw [intervalIntegral.integral_symm,← key]; simp only [neg_sub]; ring
  have identity (y : ℝ) :
      cepDensity x (Y t y)=F t y ∧ cepDensityS x (Y t y)=(1-t)^2*FS t y := by
    have yy : 1-Y t y=(1-t)^2*V t y := by dsimp only [Y]; ring
    have cq : cepCompactQ x (Y t y)=Q t y := by
      dsimp only [cepCompactQ,Q]; rw [yy]; dsimp only [x,cepBase]; field_simp; ring
    have ch : cepCompactH x (Y t y)=H t y := by
      dsimp only [cepCompactH,H]; rw [yy,cq]; dsimp only [x,cepBase]; field_simp; ring
    have cs : cepCompactHs x (Y t y)=(1-t)^2*S t y := by
      dsimp only [cepCompactHs,S]; rw [yy,cq]; dsimp only [x,cepBase]; field_simp; ring
    constructor
    · dsimp only [cepDensity,F]; rw [ch]
    · dsimp only [cepDensityS,FS]; rw [cs,ch]; ring
  have ep : Y t 1=endp := by dsimp only [Y,V,one_mul]; linarith [ht.1]
  have H₀ : cepSectionG P Z x=(1-t)^2*∫ y in (0:ℝ)..1, g t y := by
    dsimp only [cepSectionG,cepIncompletePeriod]
    change (∫ y in endp..1, cepDensity x y)=_
    rw [eq,ht.1]
    simp_rw [fun y => (identity y).1]
    dsimp only [g]; rw [intervalIntegral.integral_const_mul]; ring
  have H₁ : cepSectionG' P Z x=(1-t)^3*∫ y in (0:ℝ)..1, dg t y := by
    dsimp only [cepSectionG',cepIncompleteSlope]
    change (∫ y in endp..1, cepDensityS x y)-cepSectionSlope P Z x*cepDensity x endp=_
    rw [eq,ht.1,ht.2,← ep,(identity 1).1]
    simp_rw [fun y => (identity y).2]
    have cont : Continuous (fun y => FS t y) := by
      have hx : x < 0 := div_neg_of_neg_of_pos (by linarith [hi.1]) (by linarith [hi.2])
      have cd : Continuous (fun y => cepDensityS x (Y t y)) := continuous_iff_continuousAt.mpr fun y =>
        (cep_period_continuity (x,Y t y) hx).2.1.comp (f:=fun w => (x,Y t w)) (x:=y) (continuousAt_const.prodMk (by dsimp [Y,V]; fun_prop))
      have hfun : (fun y => FS t y)=(fun y => cepDensityS x (Y t y)/(1-t)^2) := by
        funext y; rw [(identity y).2]; field_simp
      rw [hfun]; exact cd.div_const _
    dsimp only [dg]
    rw [intervalIntegral.integral_sub ((show Continuous (fun y => (1-t)*L t*FS t y) from
      continuous_const.mul cont).intervalIntegrable ..) intervalIntegrable_const]
    simp only [intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,one_smul]; ring
  change |cepSectionG P Z x| ≤ _ ∧ |cepSectionG' P Z x| ≤ _
  rw [H₀,H₁,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hi.2.le) 3)]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hg (sq_nonneg (1-t)),mul_nonneg dpos (sq_nonneg (1-t))]
  · nlinarith [mul_le_mul_of_nonneg_left hd (pow_nonneg (sub_nonneg.mpr hi.2.le) 3),
      mul_nonneg mpos (pow_nonneg (sub_nonneg.mpr hi.2.le) 3)]
end


noncomputable section
open Filter Topology Set Polynomial

private theorem cep_scaled_wronskian_bound (P Z : ℝ[X]) (t M : ℝ) (ht : t ∈ Ioo (0:ℝ) 1)
    (hm : 0 ≤ M) :
    let x := cepBase t
    let z := -x*cepTwistPeriod x
    let h := 4*(4-3*t)*((cepTwistPeriod x+x*cepTwistPeriodDeriv x)/(1-t)^2)
    |cepSectionG P Z x| ≤ M*(1-t)^2 → |cepSectionG' P Z x| ≤ M*(1-t)^3 →
      |cepSectionW P Z x| ≤ (32*M)*(z+|t*h|) ∧
      |cepSectionW P Z x| ≤ (32*M)*(z+|(1-t)*h|) := by
  intro x z h hg hdg
  have tt := ht.1
  have tu := ht.2
  have hh : 0 < 1-t := by linarith
  have hx : x < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr tt) hh
  have zp : 0 < z := mul_pos (neg_pos.mpr hx) (cep_positive_period.1 x hx)
  let G := -x*cepSectionG P Z x
  let V := (cepSectionG P Z x+x*cepSectionG' P Z x)/(1-t)^2
  let p := 4*(4-3*t)
  have hp : 0 < p := by dsimp only [p]; linarith
  have hp' : p ≤ 16 := by dsimp only [p]; linarith
  have ax : |x|=t/(1-t) := by rw [abs_of_neg hx]; dsimp [x,cepBase]; ring
  have gx : |G| ≤ M*t*(1-t) := by
    dsimp only [G]
    rw [abs_mul,abs_neg,ax]
    calc
      _ ≤ t/(1-t)*(M*(1-t)^2) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by field_simp
  have vx : |V| ≤ 2*M := by
    dsimp only [V]; rw [abs_div,abs_of_nonneg (sq_nonneg (1-t)),div_le_iff₀ (sq_pos_of_pos hh)]
    apply (abs_add_le ..).trans; rw [abs_mul,ax]
    have H := mul_le_mul_of_nonneg_left hdg (show 0 ≤ t/(1-t) by positivity)
    rw [show t/(1-t)*(M*(1-t)^3)=t*(M*(1-t)^2) by field_simp] at H
    nlinarith [mul_le_mul_of_nonneg_right ht.2.le (mul_nonneg hm (sq_nonneg (1-t)))]
  have ident : cepSectionW P Z x=G*h-z*p*V := by
    dsimp only [G,h,z,p,V,cepSectionW,cepA,x,cepBase]
    field_simp; ring
  have absW := abs_add_le (G*h) (-(z*p*V))
  rw [← sub_eq_add_neg,abs_neg] at absW
  rw [← ident,abs_mul,abs_mul (z*p) V,abs_mul z p,abs_of_pos zp,abs_of_pos hp] at absW
  have bnd : |cepSectionW P Z x| ≤ (32*M)*z + (M*t*(1-t))* |h| := by
    calc
      _ ≤ |G| * |h|+z*p* |V| := absW
      _ ≤ (M*t*(1-t))* |h|+z*p*(2*M) := add_le_add
        (mul_le_mul_of_nonneg_right gx (abs_nonneg _)) (mul_le_mul_of_nonneg_left vx (by positivity))
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hp' (mul_nonneg zp.le hm)]
  have smallL : M*t*(1-t) ≤ 32*M*t := by
    nlinarith [mul_nonneg (mul_nonneg hm tt.le) tt.le, mul_nonneg hm tt.le]
  have smallR : M*t*(1-t) ≤ 32*M*(1-t) := by
    nlinarith [mul_le_mul_of_nonneg_right tu.le (mul_nonneg hm hh.le),mul_nonneg hm hh.le]
  rw [abs_mul t h,abs_mul (1-t) h,abs_of_pos tt,abs_of_pos hh]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right smallL (abs_nonneg h)]
  · nlinarith [mul_le_mul_of_nonneg_right smallR (abs_nonneg h)]

private theorem cep_projective_at_zero (P Z : ℝ[X]) (hp : 0 < P.eval 0*Z.eval 0) :
    ∃ L N : ℝ → ℝ, ContinuousAt L 0 ∧ ContinuousAt N 0 ∧ L 0 < 1 ∧
      ∀ᶠ t in 𝓝[≠] (0:ℝ), (P+Z).eval (cepBase t) ≠ 0 ∧
        1-cepSectionCoord P Z (cepBase t)=(1-t)^2*L t ∧
        cepSectionSlope P Z (cepBase t)=(1-t)^3*N t := by
  have base : ContinuousAt cepBase 0 := by unfold cepBase; fun_prop (disch:=norm_num)
  have b0 : cepBase 0=0 := by simp [cepBase]
  have den : (P+Z).eval (cepBase 0) ≠ 0 := by
    rw [b0,eval_add]
    intro h
    nlinarith [sq_nonneg (P.eval 0),congrArg (P.eval 0*·) h]
  let L := fun t => (1-cepSectionCoord P Z (cepBase t))/(1-t)^2
  let N := fun t => cepSectionSlope P Z (cepBase t)/(1-t)^3
  have pos : 0 < P.eval 0/(P+Z).eval 0 := by
    rw [eval_add,div_pos_iff]
    rcases mul_pos_iff.mp hp with ⟨p,z⟩|⟨p,z⟩
    · exact Or.inl ⟨p,by linarith⟩
    · exact Or.inr ⟨p,by linarith⟩
  refine ⟨L,N,?_,?_,?_,?_⟩
  · dsimp [L,cepSectionCoord]; fun_prop (disch:=first | exact den | norm_num)
  · dsimp [N,cepSectionSlope]; fun_prop (disch:=first | exact den | exact pow_ne_zero _ den | norm_num)
  · simp [L,cepSectionCoord,b0] at *; linarith
  · filter_upwards [((P+Z).continuous.continuousAt.comp base).eventually_ne den |>.filter_mono nhdsWithin_le_nhds,
      ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)] with t ht ht₁
    have nn : 1-t ≠ 0 := by linarith
    exact ⟨ht,by dsimp only [L]; field_simp,by dsimp only [N]; field_simp⟩
end

open Filter Topology Polynomial

private theorem cep_no_oriented_section (P Z B : ℝ[X]) (v : ℝ) (hv : v ≠ 0)
    (hcop : IsCoprime P Z) (hp : 0 < P.eval 0*Z.eval 0)
    (hd : Z.natDegree+2 ≤ P.natDegree)
    (hc : B^2=P^4+2*X^2*(X-3)*Z^2*P^2+X^3*(X-4)*(X-1)^2*Z^4)
    (hm : cepClearedManin P Z B=Z*(P*B)^3*C v) : False := by
  have hP : P ≠ 0 := by intro he; simp [he] at hp
  have hZ : Z ≠ 0 := by intro he; simp [he] at hp
  obtain ⟨c,hn,dW⟩ := cep_global_wronskian P Z B v hv hP hZ hcop hc hm
  let W := fun t => cepGlobalW P Z (cepBase t)
  let G := fun t => cepTwistPeriod (cepBase t)/(1-t)^2
  let z := fun t => -(cepBase t)*cepTwistPeriod (cepBase t)
  let h := fun t => 4*(4-3*t)*((cepTwistPeriod (cepBase t)+cepBase t*cepTwistPeriodDeriv (cepBase t))/(1-t)^2)
  have forcing (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
      0 < G t ∧ HasDerivAt W ((-c)*G t) t := by
    have h1 : 0 < 1-t := by linarith [ht.2]
    have hx : cepBase t < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr ht.1) h1
    have dx : HasDerivAt cepBase (-1/(1-t)^2) t := by
      convert (hasDerivAt_id t).neg.div ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)) h1.ne' using 1 <;>
        first | rfl | (dsimp; field_simp; ring)
    refine ⟨div_pos (cep_positive_period.1 _ hx) (sq_pos_of_pos h1),?_⟩
    convert (dW _ hx).comp t dx using 1 <;> first | rfl | (dsimp only [G]; ring)
  have near (a : ℝ) (L N : ℝ → ℝ) (hL : ContinuousAt L a) (hN : ContinuousAt N a)
      (ha : a=1 ∨ a=0 ∧ L a<1)
      (hmod : ∀ᶠ t in 𝓝[≠] a, (P+Z).eval (cepBase t) ≠ 0 ∧
        1-cepSectionCoord P Z (cepBase t)=(1-t)^2*L t ∧
        cepSectionSlope P Z (cepBase t)=(1-t)^3*N t) :
      ∃ K ε : ℝ, 0 ≤ K ∧ 0 < ε ∧ ∀ t ∈ Set.Ioo (0:ℝ) 1, dist t a < ε →
        |W t| ≤ K*(z t+|t*h t|) ∧ |W t| ≤ K*(z t+|(1-t)*h t|) := by
    obtain ⟨M,hM,hs⟩ := cep_chart_boundary_bounds P Z a L N hL hN ha (hmod.mono fun _ h => h.2)
    have ev := hmod.and hs
    obtain ⟨ε,εpos,ball⟩ := Metric.mem_nhdsWithin_iff.mp ev
    refine ⟨32*M,ε,by positivity,εpos,?_⟩
    intro t ht he
    have ne : t ≠ a := by rcases ha with rfl|⟨rfl,_⟩; exact ht.2.ne; exact ht.1.ne'
    obtain ⟨hn,hh⟩ := ball ⟨he,ne⟩
    obtain ⟨hg,hg'⟩ := hh ht
    dsimp only [W,cepGlobalW]
    rw [if_neg hn.1]
    exact cep_scaled_wronskian_bound P Z t M ht hM hg hg'
  obtain ⟨L,N,hL,hN,h0,hleft⟩ := cep_projective_at_zero P Z hp
  obtain ⟨U,V,hU,hV,hright⟩ := cep_projective_at_infinity P Z hd
  obtain ⟨K,b,hK,hb,left⟩ := near 0 L N hL hN (Or.inr ⟨rfl,h0⟩) hleft
  obtain ⟨J,e,hJ,he,right⟩ := near 1 U V hU hV (Or.inl rfl) hright
  have hZpos (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) : 0 < z t := by
    have hx : cepBase t < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr ht.1) (by linarith [ht.2])
    exact mul_pos (neg_pos.mpr hx) (cep_positive_period.1 _ hx)
  apply (neg_ne_zero.mpr hn)
  apply cep_compact_green_obstruction W G (-c) (K+J) (min b e) (by linarith) (lt_min hb he) forcing
  · intro t ht hd
    have d : dist t 0 < b := by simpa [Real.dist_eq,abs_of_pos ht.1] using hd.trans_le (min_le_left ..)
    apply (left t ht d).1.trans
    exact mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (hZpos t ht).le (abs_nonneg _))
  · intro t ht hd
    have d : dist t 1 < e := by rw [Real.dist_eq,abs_of_neg (sub_neg.mpr ht.2),neg_sub]; exact hd.trans_le (min_le_right ..)
    apply (right t ht d).2.trans
    exact mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (hZpos t ht).le (abs_nonneg _))


end OMA

 

theorem OMA.closed_H1 : OMA.R_PfisterPythagorasNumber_pfister_problem_variants_lower_bound_R1.H1 := by
  classical
  by_contra hn
  obtain ⟨P,Z,B,v,hcop,hz,hp,hd,hc,hv,_,hm⟩ := OMA.cep_nonzero_manin_witness hn
  rcases lt_or_gt_of_ne (mul_ne_zero hp hz) with h|h
  · obtain ⟨hc',hm'⟩ := OMA.cep_reflect_chart P Z B v hc hm
    apply OMA.cep_no_oriented_section (-P) Z B (-v) (neg_ne_zero.mpr hv) _ _ _ hc' hm'
    · exact hcop.neg_left
    · simpa using neg_pos.mpr h
    · simpa using hd
  · exact OMA.cep_no_oriented_section P Z B v hv hcop h hd hc hm

open scoped BigOperators Polynomial
open Polynomial Finset

section


private def FormReal (R : Type*) [CommRing R] : Prop :=
  ∀ (n : ℕ) (g : Fin n → R), ∑ i, g i * g i = 0 → ∀ i, g i = 0

private lemma formReal_real : FormReal ℝ := fun _ g h i =>
  mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (g j)).mp h i (mem_univ i))

private lemma formReal_equiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (hR : FormReal R) :
    FormReal S := fun n g h i => by
  have h' : ∑ j, e.symm (g j) * e.symm (g j) = 0 := e.injective (by simp [map_sum, map_mul, h])
  simpa using congrArg e (hR n _ h' i)

private lemma coeff_sq_2d {R : Type*} [CommRing R] (p : R[X]) (d : ℕ) (hd : p.natDegree ≤ d) :
    (p * p).coeff (d + d) = p.coeff d * p.coeff d := by
  rw [coeff_mul]
  refine sum_eq_single (d, d) (fun ⟨u, v⟩ huv hne => ?_) (fun h => by simp at h)
  have huv' : u + v = d + d := by simpa using huv
  have hlt : d < u ∨ d < v := by
    by_contra h
    exact hne (by ext <;> omega)
  rcases hlt with hu | hv
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hu), zero_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hv), mul_zero]

private lemma formReal_poly {R : Type*} [CommRing R] (hR : FormReal R) : FormReal R[X] := by
  intro n g hsum i₀
  by_contra hi₀
  let fn : Fin n → ℕ := fun j => (g j).natDegree
  let d : ℕ := univ.sup fn
  have hle : ∀ j, (g j).natDegree ≤ d := fun j => le_sup (f := fn) (mem_univ j)
  have h0 : ∀ j, (g j).coeff d = 0 := hR n (fun j => (g j).coeff d) <| by
    have h1 := congrArg (fun p : R[X] => p.coeff (d + d)) hsum
    simp only [finsetSum_coeff, coeff_zero] at h1
    exact (sum_congr rfl fun j _ => coeff_sq_2d (g j) d (hle j)).symm.trans h1
  obtain ⟨j₁, _, hj₁⟩ := exists_mem_eq_sup univ ⟨i₀, mem_univ i₀⟩ fn
  change d = (g j₁).natDegree at hj₁
  by_cases hd0 : d = 0
  · have hdeg0 : (g i₀).natDegree = 0 := Nat.eq_zero_of_le_zero (hd0 ▸ hle i₀)
    have hc0 : (g i₀).coeff 0 = 0 := hd0 ▸ h0 i₀
    rw [eq_C_of_natDegree_eq_zero hdeg0, hc0, map_zero] at hi₀
    exact hi₀ rfl
  · have hpos : 0 < (g j₁).natDegree := by omega
    have hnz : g j₁ ≠ 0 := fun h => by simp [h] at hpos
    have hlead : (g j₁).coeff d ≠ 0 := by rw [hj₁]; exact leadingCoeff_ne_zero.mpr hnz
    exact hlead (h0 j₁)

private lemma formReal_mv : ∀ k : ℕ, FormReal (MvPolynomial (Fin k) ℝ)
  | 0 => formReal_equiv (MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)).symm formReal_real
  | k + 1 => formReal_equiv (MvPolynomial.finSuccEquiv ℝ k).symm (formReal_poly (formReal_mv k))


private lemma clear_denom (A K : Type*) [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] {n : ℕ} (g : Fin n → K) :
    ∃ (D : A) (B : Fin n → A), D ≠ 0 ∧ (∀ i, B i = 0 → g i = 0) ∧
      algebraMap A K (∑ i, B i * B i) =
        (∑ i, g i * g i) * (algebraMap A K D * algebraMap A K D) := by
  classical
  choose z hz using fun j => IsLocalization.surj (nonZeroDivisors A) (g j)
  let s : Fin n → nonZeroDivisors A := fun j => (z j).2
  let D : A := ∏ j, (s j : A)
  let R : Fin n → A := fun j => ∏ l ∈ univ.erase j, (s l : A)
  have hs : ∀ j, (s j : A) ≠ 0 := fun j => nonZeroDivisors.ne_zero (s j).2
  have hR : ∀ j, R j ≠ 0 := fun j => prod_ne_zero_iff.mpr fun l _ => hs l
  have hmul : ∀ j, g j * algebraMap A K D = algebraMap A K ((z j).1 * R j) := fun j => by
    dsimp only [D]
    rw [← mul_prod_erase univ (fun l => (s l : A)) (mem_univ j), map_mul, ← mul_assoc]
    change (g j * algebraMap A K (z j).2) * _ = _
    rw [hz j, ← map_mul]
  refine ⟨D, fun j => (z j).1 * R j, prod_ne_zero_iff.mpr fun j _ => hs j, fun i hBi => ?_, ?_⟩
  · have ha0 : (z i).1 = 0 := (mul_eq_zero.mp hBi).resolve_right (hR i)
    have hgi : g i * algebraMap A K (s i : A) = 0 := by
      change g i * algebraMap A K (z i).2 = 0
      rw [hz i, ha0, map_zero]
    have hsiK : algebraMap A K (s i : A) ≠ 0 :=
      fun h => hs i (IsFractionRing.injective A K (h.trans (map_zero _).symm))
    exact (mul_eq_zero.mp hgi).resolve_right hsiK
  · rw [map_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, ← hmul j]
    ring

private lemma formReal_frac (A K : Type*) [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] (hA : FormReal A) : FormReal K := fun n g hsum i => by
  obtain ⟨_, B, _, hB0, hK⟩ := clear_denom A K g
  rw [hsum, zero_mul, ← map_zero (algebraMap A K)] at hK
  exact hB0 i (hA n B (IsFractionRing.injective A K hK) i)

private lemma two_ne_zero_of_formReal {F : Type*} [Field F] (hF : FormReal F) : (2 : F) ≠ 0 :=
  fun h2 => one_ne_zero <| hF 2 (fun _ => 1) (by rw [Fin.sum_univ_two, mul_one, one_add_one_eq_two, h2]) 0


private lemma refl_id {R : Type*} [CommRing R] {n : ℕ} (P D : R[X]) (A Q : Fin n → R[X])
    (hPD : ∑ i, A i * A i = P * (D * D)) :
    let B := fun i => A i - D * Q i
    let N := ∑ i, B i * B i
    let M := P * D - ∑ i, A i * Q i
    let D' := P * D - 2 * (∑ i, A i * Q i) + D * (∑ i, Q i * Q i)
    let A' := fun j => (P - ∑ i, Q i * Q i) * A j - 2 * M * Q j
    D * D' = N ∧ D ^ 4 * (∑ j, A' j * A' j) = D ^ 4 * (P * (D' * D')) := by
  intro B N M D' A'
  have hDD' : D * D' = N := by
    calc D * D' = (∑ i, A i * A i) - 2 * D * (∑ i, A i * Q i) + D * D * (∑ i, Q i * Q i) := by
          rw [hPD]; dsimp [D']; ring
      _ = ∑ i, (A i * A i - 2 * D * (A i * Q i) + D * D * (Q i * Q i)) := by
          simp only [mul_sum, sum_add_distrib, sum_sub_distrib]
      _ = N := sum_congr rfl fun i _ => by dsimp [B]; ring
  refine ⟨hDD', ?_⟩
  let AB := ∑ i, A i * B i
  have hAB : AB = D * M := by
    calc AB = ∑ i, (A i * A i - D * (A i * Q i)) := sum_congr rfl fun i _ => by dsimp [B]; ring
      _ = P * (D * D) - D * (∑ i, A i * Q i) := by rw [sum_sub_distrib, mul_sum, hPD]
      _ = D * M := by dsimp [M]; ring
  have hDA' : ∀ j, D * D * A' j = 2 * AB * B j - N * A j := fun j => by
    have hDQ : D * Q j = A j - B j := by dsimp [B]; ring
    calc D * D * A' j = D * (D * P - D * (∑ i, Q i * Q i)) * A j - 2 * (D * M) * (D * Q j) := by
          dsimp [A']; ring
      _ = (D * (D * P - D * (∑ i, Q i * Q i)) - 2 * AB) * A j + 2 * AB * B j := by
          rw [← hAB, hDQ]; ring
      _ = (- (D * D')) * A j + 2 * AB * B j := by rw [hAB]; dsimp [M, D']; ring
      _ = 2 * AB * B j - N * A j := by rw [hDD']; ring
  calc D ^ 4 * (∑ j, A' j * A' j) = ∑ j, (D * D * A' j) * (D * D * A' j) := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ = ∑ j, (4 * AB * AB * (B j * B j) - 4 * AB * N * (A j * B j) + N * N * (A j * A j)) :=
        sum_congr rfl fun j _ => by rw [hDA' j]; ring
    _ = 4 * AB * AB * N - 4 * AB * N * AB + N * N * (∑ j, A j * A j) := by
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]; rfl
    _ = D ^ 4 * (P * (D' * D')) := by rw [hPD, ← hDD']; ring


private lemma poly_descent {F : Type*} [Field F] (hF : FormReal F) {n : ℕ} (P : F[X]) :
    ∀ (deg : ℕ) (D : F[X]), D ≠ 0 → D.natDegree = deg →
      (∃ A : Fin n → F[X], ∑ i, A i * A i = P * (D * D)) →
      ∃ f : Fin n → F[X], ∑ i, f i * f i = P := by
  intro deg
  induction deg using Nat.strong_induction_on with
  | h deg ih =>
    intro D hD hdeg ⟨A, hA⟩
    by_cases hdeg0 : deg = 0
    · have hD0 : D.natDegree = 0 := hdeg.trans hdeg0
      have hc0 : D.coeff 0 ≠ 0 := fun hc => hD ((eq_C_of_natDegree_eq_zero hD0).trans (by simp [hc]))
      refine ⟨fun i => C (D.coeff 0)⁻¹ * A i, ?_⟩
      have hDC : D = C (D.coeff 0) := eq_C_of_natDegree_eq_zero hD0
      have hu : C (D.coeff 0)⁻¹ * C (D.coeff 0) = (1 : F[X]) := by
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
      calc ∑ i, (C (D.coeff 0)⁻¹ * A i) * (C (D.coeff 0)⁻¹ * A i)
          = (C (D.coeff 0)⁻¹ * C (D.coeff 0)⁻¹) * (P * (C (D.coeff 0) * C (D.coeff 0))) := by
            rw [← hDC, ← hA, mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ = (C (D.coeff 0)⁻¹ * C (D.coeff 0)) * (C (D.coeff 0)⁻¹ * C (D.coeff 0)) * P := by ring
        _ = P := by rw [hu, one_mul, one_mul]
    · let lc := D.leadingCoeff
      have hlc : lc ≠ 0 := leadingCoeff_ne_zero.mpr hD
      let Dm : F[X] := C lc⁻¹ * D
      have hmon : Dm.Monic := by rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
      have hDm_nz : Dm ≠ 0 := hmon.ne_zero
      have hDm_deg : Dm.natDegree = deg := by rw [natDegree_C_mul (inv_ne_zero hlc), hdeg]
      have hDm1 : Dm ≠ 1 := fun h1 => hdeg0 (by rw [← hDm_deg, h1, natDegree_one])
      let Am : Fin n → F[X] := fun i => C lc⁻¹ * A i
      have hAm : ∑ i, Am i * Am i = P * (Dm * Dm) := by
        calc ∑ i, (C lc⁻¹ * A i) * (C lc⁻¹ * A i)
            = (C lc⁻¹ * C lc⁻¹) * (P * (D * D)) := by
              rw [← hA, mul_sum]; exact sum_congr rfl fun _ _ => by ring
          _ = P * (Dm * Dm) := by dsimp [Dm]; ring
      let Q : Fin n → F[X] := fun i => Am i /ₘ Dm
      let B : Fin n → F[X] := fun i => Am i - Dm * Q i
      by_cases hallB : ∀ i, B i = 0
      · refine ⟨Q, mul_left_cancel₀ (pow_ne_zero 2 hDm_nz) ?_⟩
        calc Dm ^ 2 * (∑ i, Q i * Q i) = ∑ i, Am i * Am i := by
              rw [mul_sum]
              exact sum_congr rfl fun i _ => by rw [sub_eq_zero.mp (hallB i)]; ring
          _ = Dm ^ 2 * P := by rw [hAm]; ring
      · simp only [not_forall] at hallB
        obtain ⟨i₀, hi₀⟩ := hallB
        let N : F[X] := ∑ i, B i * B i
        have hN_nz : N ≠ 0 := fun hN => hi₀ (formReal_poly hF n B hN i₀)
        have hN_deg : N.natDegree ≤ 2 * (deg - 1) :=
          natDegree_sum_le_of_forall_le univ _ fun i _ => by
            by_cases hBi : B i = 0
            · simp [hBi]
            · have hmod : B i = Am i %ₘ Dm := by
                have hd := modByMonic_add_div (Am i) Dm; dsimp [B, Q]; linear_combination -hd
              have hlt : (B i).natDegree < deg := by
                rw [← hDm_deg, hmod]; exact natDegree_modByMonic_lt (Am i) hmon hDm1
              exact natDegree_mul_le.trans (by omega)
        let M : F[X] := P * Dm - ∑ i, Am i * Q i
        let D' : F[X] := P * Dm - 2 * (∑ i, Am i * Q i) + Dm * (∑ i, Q i * Q i)
        let A' : Fin n → F[X] := fun j => (P - ∑ i, Q i * Q i) * Am j - 2 * M * Q j
        obtain ⟨hDD', hA'sq⟩ := refl_id P Dm Am Q hAm
        change Dm * D' = N at hDD'
        change Dm ^ 4 * (∑ j, A' j * A' j) = Dm ^ 4 * (P * (D' * D')) at hA'sq
        have hD'_nz : D' ≠ 0 := fun h0 => hN_nz (by rw [← hDD', h0, mul_zero])
        have hadd : Dm.natDegree + D'.natDegree = N.natDegree := by
          rw [← hDD', natDegree_mul hDm_nz hD'_nz]
        exact ih D'.natDegree (by omega) D' hD'_nz rfl
          ⟨A', mul_left_cancel₀ (pow_ne_zero 4 hDm_nz) hA'sq⟩

private lemma lin_sq {R : Type*} [CommRing R] (a b : R) :
    ((C a * X + C b) * (C a * X + C b)).coeff 2 = a * a ∧
    ((C a * X + C b) * (C a * X + C b)).coeff 1 = 2 * (a * b) ∧
    ((C a * X + C b) * (C a * X + C b)).coeff 0 = b * b := by
  have h : (C a * X + C b) * (C a * X + C b) =
      C (a * a) * X ^ 2 + C (2 * (a * b)) * X ^ 1 + C (b * b) * X ^ 0 := by
    simp only [map_mul, map_ofNat, pow_zero, pow_one]; ring
  rw [h]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [coeff_add, coeff_C_mul_X_pow] <;> simp


private lemma elim_sq {F : Type*} [Field F] (hF : FormReal F) (m : ℕ) (c : F)
    (f : Fin (m + 1) → F[X]) (hf : ∑ j, f j * f j = C c + X ^ 2) : IsSumSqOfLength m c := by
  have hdeg1 : ∀ j, (f j).natDegree ≤ 1 := by
    by_contra hnot
    simp only [not_forall, not_le] at hnot
    obtain ⟨j₀, hj₀⟩ := hnot
    let fn : Fin (m + 1) → ℕ := fun j => (f j).natDegree
    let d : ℕ := univ.sup fn
    have hd2 : 2 ≤ d := (Nat.succ_le_of_lt hj₀).trans (le_sup (f := fn) (mem_univ j₀))
    have hle : ∀ j, (f j).natDegree ≤ d := fun j => le_sup (f := fn) (mem_univ j)
    have hsum0 : ∑ j, (f j).coeff d * (f j).coeff d = 0 := by
      have h1 := congrArg (fun p : F[X] => p.coeff (d + d)) hf
      rw [finsetSum_coeff, coeff_add, coeff_C, if_neg (by omega),
        coeff_X_pow, if_neg (by omega), add_zero] at h1
      exact (sum_congr rfl fun j _ => coeff_sq_2d (f j) d (hle j)).symm.trans h1
    have hall0 := hF (m + 1) (fun j => (f j).coeff d) hsum0
    obtain ⟨j₁, _, hj₁⟩ := exists_mem_eq_sup univ ⟨0, mem_univ 0⟩ fn
    change d = (f j₁).natDegree at hj₁
    have hpos : 0 < (f j₁).natDegree := by omega
    have hlead : (f j₁).coeff d ≠ 0 := by
      rw [hj₁]
      exact leadingCoeff_ne_zero.mpr fun h => by simp [h] at hpos
    exact hlead (hall0 j₁)
  let a : Fin (m + 1) → F := fun j => (f j).coeff 1
  let b : Fin (m + 1) → F := fun j => (f j).coeff 0
  have hlin : ∀ j, f j = C (a j) * X + C (b j) := fun j => eq_X_add_C_of_natDegree_le_one (hdeg1 j)
  have ha_sq : ∑ j, a j * a j = 1 := by
    have h2 := congrArg (fun p : F[X] => p.coeff 2) hf
    rw [finsetSum_coeff, coeff_add, coeff_C, if_neg (by decide), zero_add,
      coeff_X_pow, if_pos rfl] at h2
    exact (sum_congr rfl fun j _ => by rw [hlin j, (lin_sq (a j) (b j)).1]).symm.trans h2
  have hab : ∑ j, a j * b j = 0 := by
    have h1 := congrArg (fun p : F[X] => p.coeff 1) hf
    rw [finsetSum_coeff, coeff_add, coeff_C, if_neg (by decide), zero_add,
      coeff_X_pow, if_neg (by decide)] at h1
    have h2ab : 2 * ∑ j, a j * b j = 0 := by
      rw [mul_sum, ← h1]
      exact sum_congr rfl fun j _ => by rw [hlin j, (lin_sq (a j) (b j)).2.1]
    exact (mul_eq_zero.mp h2ab).resolve_left (two_ne_zero_of_formReal hF)
  have hb_sq : ∑ j, b j * b j = c := by
    have h0 := congrArg (fun p : F[X] => p.coeff 0) hf
    rw [finsetSum_coeff, coeff_add, coeff_C, if_pos rfl, coeff_X_pow,
      if_neg (by decide), add_zero] at h0
    exact (sum_congr rfl fun j _ => by rw [hlin j, (lin_sq (a j) (b j)).2.2]).symm.trans h0
  by_cases ha0 : a 0 = 1
  · have hai0 : ∀ i : Fin m, a i.succ = 0 := hF m (fun i => a i.succ) <| by
      rw [Fin.sum_univ_succ, ha0, mul_one] at ha_sq; linear_combination ha_sq
    have hb0 : b 0 = 0 := by
      rw [Fin.sum_univ_succ, ha0, one_mul,
        sum_eq_zero fun i _ => by rw [hai0 i, zero_mul], add_zero] at hab
      exact hab
    exact ⟨fun i => b i.succ, by rw [← hb_sq, Fin.sum_univ_succ, hb0, mul_zero, zero_add]⟩
  · have h1a : 1 - a 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm ha0)
    let u : Fin (m + 1) → F := Fin.cons (a 0 - 1) (fun i => a i.succ)
    let t : F := b 0 / (1 - a 0)
    let b' : Fin (m + 1) → F := fun j => b j + t * u j
    have hb'0 : b' 0 = 0 := by
      simp only [b', t, u, Fin.cons_zero]
      have hd : b 0 / (1 - a 0) * (a 0 - 1) = -b 0 := by field_simp [h1a]; ring
      linear_combination hd
    have hu_sq : ∑ j, u j * u j = 2 * (1 - a 0) := by
      have hs := Fin.sum_univ_succ (fun j => a j * a j); rw [ha_sq] at hs
      rw [Fin.sum_univ_succ]; simp only [u, Fin.cons_zero, Fin.cons_succ]
      linear_combination -hs
    have hub : ∑ j, u j * b j = -b 0 := by
      have hs := Fin.sum_univ_succ (fun j => a j * b j); rw [hab] at hs
      rw [Fin.sum_univ_succ]; simp only [u, Fin.cons_zero, Fin.cons_succ]
      linear_combination -hs
    have hb'_sq : ∑ j, b' j * b' j = c := by
      have hexp : ∀ j, b' j * b' j = b j * b j + 2 * t * (u j * b j) + t * t * (u j * u j) :=
        fun j => by dsimp [b']; ring
      calc ∑ j, b' j * b' j
          = (∑ j, b j * b j) + 2 * t * (∑ j, u j * b j) + t * t * (∑ j, u j * u j) := by
            simp only [hexp, sum_add_distrib, ← mul_sum]
        _ = c := by rw [hb_sq, hub, hu_sq]; dsimp [t]; field_simp [h1a]; ring
    exact ⟨fun i => b' i.succ, by rw [← hb'_sq, Fin.sum_univ_succ, hb'0, mul_zero, zero_add]⟩

private def swapLast (k : ℕ) : Fin (k + 1) ≃ Fin (k + 1) where
  toFun := Fin.lastCases 0 Fin.succ
  invFun := Fin.cases (Fin.last k) Fin.castSucc
  left_inv := Fin.lastCases (by simp) (fun _ => by simp)
  right_inv := Fin.cases (by simp) (fun _ => by simp)

private lemma finSucc_rename_succ (k : ℕ) (q : MvPolynomial (Fin k) ℝ) :
    (MvPolynomial.finSuccEquiv ℝ k) (MvPolynomial.rename Fin.succ q) = C q := by
  induction q using MvPolynomial.induction_on with
  | C _ => simp [MvPolynomial.finSuccEquiv_apply]
  | add _ _ hp hr => simp [map_add, hp, hr]
  | mul_X _ _ hp => simp [map_mul, hp, MvPolynomial.rename_X, MvPolynomial.finSuccEquiv_X_succ]

end


theorem OMA.closed_H2 : OMA.R_PfisterPythagorasNumber_pfister_problem_variants_lower_bound_R1.H2 := by
  intro k m f hnot ⟨g1, hg1⟩
  apply hnot
  let Rk := MvPolynomial (Fin k) ℝ
  let F := MvRatFunc (Fin k) ℝ
  let Rk1 := MvPolynomial (Fin (k + 1)) ℝ
  let F1 := MvRatFunc (Fin (k + 1)) ℝ
  have hF : FormReal F := formReal_frac Rk F (formReal_mv k)
  let e1 : Rk1 ≃+* Rk[X] :=
    (MvPolynomial.renameEquiv ℝ (swapLast k)).trans (MvPolynomial.finSuccEquiv ℝ k)
  let toFX : Rk1 →+* F[X] := (mapRingHom (algebraMap Rk F)).comp e1.toRingHom
  have hinj : Function.Injective ((algebraMap F[X] (RatFunc F)).comp toFX) :=
    (IsFractionRing.injective F[X] (RatFunc F)).comp
      ((Polynomial.map_injective _ (IsFractionRing.injective Rk F)).comp e1.injective)
  let Ψ : F1 →+* RatFunc F := IsFractionRing.lift hinj
  have hCS : toFX (MvPolynomial.rename Fin.castSucc f) = C (algebraMap Rk F f) := by
    have he1 : e1 (MvPolynomial.rename Fin.castSucc f) = C f := by
      change (MvPolynomial.finSuccEquiv ℝ k) ((MvPolynomial.renameEquiv ℝ (swapLast k)) _) = C f
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename,
        show swapLast k ∘ Fin.castSucc = Fin.succ by ext; simp [swapLast], finSucc_rename_succ]
    change Polynomial.map (algebraMap Rk F) (e1 (MvPolynomial.rename Fin.castSucc f)) = _
    rw [he1, map_C]
  have hL : toFX (MvPolynomial.X (Fin.last k)) = X := by
    have he1 : e1 (MvPolynomial.X (Fin.last k)) = X := by
      change (MvPolynomial.finSuccEquiv ℝ k) ((MvPolynomial.renameEquiv ℝ (swapLast k)) _) = X
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
        show swapLast k (Fin.last k) = 0 by simp [swapLast], MvPolynomial.finSuccEquiv_X_zero]
    change Polynomial.map (algebraMap Rk F) (e1 (MvPolynomial.X (Fin.last k))) = X
    rw [he1, map_X]
  let c : F := algebraMap Rk F f
  let P : F[X] := C c + X ^ 2
  have hΨ : Ψ (algebraMap Rk1 F1
      (MvPolynomial.rename Fin.castSucc f + MvPolynomial.X (Fin.last k) ^ 2)) =
      algebraMap F[X] (RatFunc F) P := by
    rw [IsFractionRing.lift_algebraMap]
    change algebraMap F[X] (RatFunc F) (toFX _) = _
    rw [map_add, map_pow, hCS, hL]
  let g : Fin (m + 1) → RatFunc F := fun j => Ψ (g1 j)
  have hg : ∑ j, g j * g j = algebraMap F[X] (RatFunc F) P := by
    rw [← hΨ, hg1, map_sum]
    exact sum_congr rfl fun j _ => (map_mul Ψ (g1 j) (g1 j)).symm
  obtain ⟨D, B, hD, _, hK⟩ := clear_denom F[X] (RatFunc F) g
  rw [hg, ← map_mul, ← map_mul] at hK
  obtain ⟨pf, hpf⟩ := poly_descent hF P D.natDegree D hD rfl
    ⟨B, IsFractionRing.injective F[X] (RatFunc F) hK⟩
  exact elim_sq hF m c pf hpf

theorem OMA.solution : OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1.H3 :=
  fun n hn _ hp => OMA.R_PfisterPythagorasNumber_pfister_problem_variants_lower_bound_R1.main
    OMA.closed_H1 OMA.closed_H2 n hn hp
