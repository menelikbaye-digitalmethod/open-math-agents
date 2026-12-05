import OMAStatements.S_mo_2754

/-!
# Proof for MathOverflow #2754 (Asymptotics for Christoffel numbers)

Proves `sum_i lambda_i / (1 - x_i) = 2 * H_n` via Gauss-Legendre quadrature applied to
`Q_n(x) = (1 - P_n(x)) / (1 - x)`, Bonnet's derivative identity giving `int_{-1}^1 Q_n = 2 * H_n`,
logarithmic bounds `2 * log(n + 1) <= 2 * H_n <= 2 * (1 + log n)`, and the associated Cauchy-Schwarz
extremal inequality attained by `Q_{n+1}(x) >= 0` on `[-1, 1]`.
-/

namespace OMA.P2754

open OMA.S_mo_2754 Polynomial

-- Step 1: Basic properties & Rodrigues' formula

lemma shiftedLegendre_map_natDegree (n : ℕ) :
    ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)).natDegree = n := by
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
  · calc ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)).natDegree
        ≤ (Polynomial.shiftedLegendre n).natDegree := Polynomial.natDegree_map_le
      _ = n := Polynomial.natDegree_shiftedLegendre n
  · rw [Polynomial.coeff_map, Polynomial.coeff_shiftedLegendre]
    simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, Nat.choose_self, Nat.cast_one, mul_one, ne_eq, mul_eq_zero,
      pow_eq_zero_iff', neg_eq_zero, one_ne_zero, false_and, false_or]
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'

lemma affine_natDegree : (C (1 / 2 : ℝ) * (1 - X)).natDegree = 1 := by
  have h : C (1 / 2 : ℝ) * (1 - X) = C (-1 / 2 : ℝ) * X + C (1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, C_neg]; ring
  rw [h]
  compute_degree!

lemma legendrePoly_natDegree (n : ℕ) : (legendrePoly n).natDegree = n := by
  dsimp [legendrePoly]
  rw [Polynomial.natDegree_comp, shiftedLegendre_map_natDegree, affine_natDegree, mul_one]

lemma legendrePoly_ne_zero (n : ℕ) : legendrePoly n ≠ 0 := by
  intro h
  have h1 := legendrePoly_natDegree n
  rw [h, Polynomial.natDegree_zero] at h1
  rcases n with _ | n
  · have h0 : legendrePoly 0 = 1 := by
      simp [legendrePoly, Polynomial.shiftedLegendre]
    rw [h0] at h
    exact one_ne_zero h
  · omega

lemma legendrePoly_eval_one (n : ℕ) : (legendrePoly n).eval 1 = 1 := by
  dsimp [legendrePoly]
  rw [Polynomial.eval_comp, Polynomial.eval_map]
  simp [Polynomial.eval₂_at_zero, Polynomial.coeff_shiftedLegendre]

lemma legendrePoly_eval_neg_one (n : ℕ) : (legendrePoly n).eval (-1) = (-1 : ℝ) ^ n := by
  dsimp [legendrePoly]
  rw [Polynomial.eval_comp, Polynomial.eval_map]
  have hval : (C (1 / 2 : ℝ) * (1 - X)).eval (-1) = 1 := by simp; norm_num
  rw [hval]
  have hsym := Polynomial.shiftedLegendre_eval_symm n (0 : ℝ)
  have h0 : aeval (0 : ℝ) (Polynomial.shiftedLegendre n) = 1 := by
    simp [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_shiftedLegendre]
  have h1 : aeval (1 - (0 : ℝ)) (Polynomial.shiftedLegendre n) =
      Polynomial.eval₂ (Int.castRingHom ℝ) 1 (Polynomial.shiftedLegendre n) := by
    simp [Polynomial.aeval_def]
  rw [h0, h1] at hsym
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  calc Polynomial.eval₂ (Int.castRingHom ℝ) 1 (Polynomial.shiftedLegendre n)
      = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n *
          Polynomial.eval₂ (Int.castRingHom ℝ) 1 (Polynomial.shiftedLegendre n)) := by
          rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : ℝ) ^ n * 1 := by rw [← hsym]
    _ = (-1 : ℝ) ^ n := mul_one _

lemma iterate_derivative_comp_affine (p : ℝ[X]) (a b : ℝ) (k : ℕ) :
    derivative^[k] (p.comp (C a * X + C b)) =
      C (a ^ k) * (derivative^[k] p).comp (C a * X + C b) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, derivative_mul,
      derivative_C, zero_mul, zero_add, derivative_comp]
    have hd : derivative (C a * X + C b) = C a := by
      simp [derivative_add, derivative_mul]
    rw [hd, pow_succ', C_mul]
    ring

lemma legendrePoly_rodrigues (n : ℕ) :
    C ((2 ^ n : ℝ) * (Nat.factorial n : ℝ)) * legendrePoly n =
      derivative^[n] ((X ^ 2 - 1 : ℝ[X]) ^ n) := by
  let t : ℝ[X] := C (1 / 2 : ℝ) * (1 - X)
  have ht : t = C (-1 / 2 : ℝ) * X + C (1 / 2 : ℝ) := by
    dsimp [t]; rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, C_neg]; ring
  have hrod := congrArg (Polynomial.map (Int.castRingHom ℝ))
    (Polynomial.factorial_mul_shiftedLegendre_eq n)
  have hmap_deriv : ∀ (k : ℕ) (q : ℤ[X]),
      (derivative^[k] q).map (Int.castRingHom ℝ) =
        derivative^[k] (q.map (Int.castRingHom ℝ)) := by
    intro k q
    induction k generalizing q with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← derivative_map, ih]
  rw [Polynomial.map_mul, Polynomial.map_natCast, hmap_deriv] at hrod
  have hcomp := congrArg (fun q : ℝ[X] => q.comp t) hrod
  rw [Polynomial.mul_comp, Polynomial.natCast_comp] at hcomp
  have hcomp_deriv :
      (derivative^[n] ((X ^ n * (1 - (X : ℤ[X])) ^ n).map (Int.castRingHom ℝ))).comp t =
        C ((-2 : ℝ) ^ n) *
          derivative^[n] (((X ^ n * (1 - (X : ℤ[X])) ^ n).map (Int.castRingHom ℝ)).comp t) := by
    rw [ht, iterate_derivative_comp_affine]
    have hpow : (-2 : ℝ) ^ n * (-1 / 2 : ℝ) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    rw [← mul_assoc, ← C_mul, hpow, C_1, one_mul]
  rw [hcomp_deriv] at hcomp
  have hbase : ((X ^ n * (1 - (X : ℤ[X])) ^ n).map (Int.castRingHom ℝ)).comp t =
      C ((-1 : ℝ) ^ n / (4 : ℝ) ^ n) * (X ^ 2 - 1 : ℝ[X]) ^ n := by
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.one_comp, Polynomial.X_comp]
    have heq : t * (1 - t) = C (1 / 4 : ℝ) * (1 - X ^ 2) := by
      dsimp [t]
      have hc1 : C (1 / 2 : ℝ) * C (1 / 2 : ℝ) = C (1 / 4 : ℝ) := by rw [← C_mul]; norm_num
      have hc2 : C (1 / 2 : ℝ) = C (1 / 4 : ℝ) * 2 := by rw [← C_ofNat, ← C_mul]; norm_num
      calc (C (1 / 2 : ℝ) * (1 - X)) * (1 - C (1 / 2 : ℝ) * (1 - X))
          = C (1 / 2 : ℝ) * (1 - X) - (C (1 / 2 : ℝ) * C (1 / 2 : ℝ)) * (1 - X) ^ 2 := by ring
        _ = C (1 / 4 : ℝ) * 2 * (1 - X) - C (1 / 4 : ℝ) * (1 - X) ^ 2 := by rw [hc1, hc2]
        _ = C (1 / 4 : ℝ) * (1 - X ^ 2) := by ring
    rw [← mul_pow, heq, mul_pow, ← C_pow]
    have hneg : (1 - X ^ 2 : ℝ[X]) = - (X ^ 2 - 1) := by ring
    rw [hneg, neg_pow, show (-1 : ℝ[X]) ^ n = C ((-1 : ℝ) ^ n) by simp, ← mul_assoc, ← C_mul]
    rw [show (1 / 4 : ℝ) ^ n * (-1 : ℝ) ^ n = (-1 : ℝ) ^ n / (4 : ℝ) ^ n by
      simp [div_eq_mul_inv, mul_comm]]
  rw [hbase, iterate_derivative_C_mul] at hcomp
  have hcoeff : (-2 : ℝ) ^ n * ((-1 : ℝ) ^ n / (4 : ℝ) ^ n) = 1 / (2 ^ n : ℝ) := by
    calc (-2 : ℝ) ^ n * ((-1 : ℝ) ^ n / (4 : ℝ) ^ n)
        = ((-2 : ℝ) * (-1 : ℝ)) ^ n / (2 ^ n * 2 ^ n) := by
          rw [mul_div_assoc', ← mul_pow]; congr 2; rw [← mul_pow]; norm_num
      _ = 2 ^ n / (2 ^ n * 2 ^ n) := by norm_num
      _ = 1 / 2 ^ n := by
          have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp
  rw [← mul_assoc, ← C_mul, hcoeff] at hcomp
  have hcomp' : C (2 ^ n : ℝ) * (C (Nat.factorial n : ℝ) * ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)).comp t) =
      C (2 ^ n : ℝ) * (C (1 / (2 ^ n : ℝ)) * derivative^[n] ((X ^ 2 - 1 : ℝ[X]) ^ n)) := by
    rw [← C_eq_natCast] at hcomp
    rw [hcomp]
  have hcancel : C (2 ^ n : ℝ) * (C (1 / (2 ^ n : ℝ)) * derivative^[n] ((X ^ 2 - 1 : ℝ[X]) ^ n)) =
      derivative^[n] ((X ^ 2 - 1 : ℝ[X]) ^ n) := by
    rw [← mul_assoc, ← C_mul, show (2 : ℝ) ^ n * (1 / (2 : ℝ) ^ n) = 1 by field_simp, C_1, one_mul]
  rw [hcancel] at hcomp'
  dsimp [legendrePoly]
  rw [← mul_assoc, ← C_mul] at hcomp'
  exact hcomp'

-- Step 2: Orthogonality

lemma pow_dvd_iterate_derivative_sq_sub_one (n k : ℕ) (hk : k ≤ n) :
    (X ^ 2 - 1 : ℝ[X]) ^ (n - k) ∣ derivative^[k] ((X ^ 2 - 1 : ℝ[X]) ^ n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih (Nat.le_of_succ_le hk)
    rw [Function.iterate_succ_apply', hq]
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [hsub, derivative_mul, derivative_pow, derivative_sub,
      derivative_X_pow, derivative_one]
    refine ⟨C ((n - (k + 1) + 1 : ℕ) : ℝ) * (C 2 * X) * q + (X ^ 2 - 1) * derivative q, ?_⟩
    have hpow : (X ^ 2 - 1 : ℝ[X]) ^ (n - (k + 1) + 1) =
        (X ^ 2 - 1) ^ (n - (k + 1)) * (X ^ 2 - 1) := pow_succ _ _
    have hsub1 : n - (k + 1) + 1 - 1 = n - (k + 1) := by omega
    rw [hsub1, hpow]
    ring

lemma iterate_derivative_sq_sub_one_eval_endpoints (n k : ℕ) (hk : k < n) :
    (derivative^[k] ((X ^ 2 - 1 : ℝ[X]) ^ n)).eval 1 = 0 ∧
    (derivative^[k] ((X ^ 2 - 1 : ℝ[X]) ^ n)).eval (-1) = 0 := by
  obtain ⟨q, hq⟩ := pow_dvd_iterate_derivative_sq_sub_one n k (le_of_lt hk)
  have hpos : 0 < n - k := by omega
  have hne : n - k ≠ 0 := hpos.ne'
  rw [hq]
  simp [eval_mul, eval_pow, hne]

lemma integral_mul_iterate_derivative_eq (n k : ℕ) (hk : k ≤ n) (q : ℝ[X]) :
    ∫ x in (-1 : ℝ)..1, (derivative^[k] ((X ^ 2 - 1 : ℝ[X]) ^ n)).eval x * q.eval x =
      (-1 : ℝ) ^ k *
        ∫ x in (-1 : ℝ)..1, ((X ^ 2 - 1 : ℝ[X]) ^ n).eval x * (derivative^[k] q).eval x := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    have hk' : k < n := hk
    have hderiv_f : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t => (derivative^[k] ((X ^ 2 - 1 : ℝ[X]) ^ n)).eval t)
          ((derivative^[k + 1] ((X ^ 2 - 1 : ℝ[X]) ^ n)).eval x) x := by
      intro x _
      rw [Function.iterate_succ_apply']
      exact ((derivative^[k] ((X ^ 2 - 1 : ℝ[X]) ^ n)).hasDerivAt x)
    have hderiv_q : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t => q.eval t) ((derivative q).eval x) x :=
      fun x _ => q.hasDerivAt x
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv_q hderiv_f
      (q.derivative.continuous.intervalIntegrable _ _)
      ((derivative^[k + 1] ((X ^ 2 - 1 : ℝ[X]) ^ n)).continuous.intervalIntegrable _ _)
    have hbd := iterate_derivative_sq_sub_one_eval_endpoints n k hk'
    have hibp' : ∫ x in (-1 : ℝ)..1,
        (derivative^[k + 1] ((X ^ 2 - 1 : ℝ[X]) ^ n)).eval x * q.eval x =
        - ∫ x in (-1 : ℝ)..1,
          (derivative^[k] ((X ^ 2 - 1 : ℝ[X]) ^ n)).eval x * (derivative q).eval x := by
      have heq1 : (fun x => (derivative^[k + 1] ((X ^ 2 - 1 : ℝ[X]) ^ n)).eval x * q.eval x) =
          fun x => q.eval x * (derivative^[k + 1] ((X ^ 2 - 1 : ℝ[X]) ^ n)).eval x := by
        ext x; ring
      have heq2 : (fun x => (derivative^[k] ((X ^ 2 - 1 : ℝ[X]) ^ n)).eval x * (derivative q).eval x) =
          fun x => (derivative q).eval x * (derivative^[k] ((X ^ 2 - 1 : ℝ[X]) ^ n)).eval x := by
        ext x; ring
      rw [heq1, hibp, hbd.1, hbd.2, heq2]
      ring
    rw [hibp', ih (le_of_lt hk') (derivative q), Function.iterate_succ_apply]
    ring

lemma legendrePoly_orthogonal (n : ℕ) (q : ℝ[X]) (hq : q.natDegree < n) :
    ∫ x in (-1 : ℝ)..1, (legendrePoly n).eval x * q.eval x = 0 := by
  have hconst : (2 ^ n : ℝ) * (Nat.factorial n : ℝ) ≠ 0 := by positivity
  have h1 := integral_mul_iterate_derivative_eq n n le_rfl q
  rw [← legendrePoly_rodrigues n] at h1
  have hzero : derivative^[n] q = 0 := Polynomial.iterate_derivative_eq_zero hq
  rw [hzero] at h1
  simp only [eval_zero, mul_zero, intervalIntegral.integral_zero, eval_mul, eval_C] at h1
  have hpull : (∫ x in (-1 : ℝ)..1, ((2 ^ n : ℝ) * (Nat.factorial n : ℝ)) * (legendrePoly n).eval x * q.eval x) =
      ((2 ^ n : ℝ) * (Nat.factorial n : ℝ)) * ∫ x in (-1 : ℝ)..1, (legendrePoly n).eval x * q.eval x := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext x; ring
  have h1' : ∫ x in (-1 : ℝ)..1, ((2 ^ n : ℝ) * (Nat.factorial n : ℝ)) * (legendrePoly n).eval x * q.eval x = 0 := by
    simpa [mul_assoc] using h1
  exact (mul_eq_zero.mp (hpull.symm.trans h1')).resolve_left hconst

-- Step 3: Roots in (-1, 1)

lemma isCoprime_X_sub_C_real {a b : ℝ} (hab : a ≠ b) : IsCoprime (X - C a) (X - C b) := by
  refine ⟨C (1 / (b - a)), C (1 / (a - b)), ?_⟩
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hc1 : (1 : ℝ) / (b - a) + 1 / (a - b) = 0 := by field_simp; ring
  have hc2 : (1 : ℝ) / (b - a) * a + 1 / (a - b) * b = -1 := by field_simp; ring
  calc C (1 / (b - a)) * (X - C a) + C (1 / (a - b)) * (X - C b)
      = (C (1 / (b - a)) + C (1 / (a - b))) * X -
          (C (1 / (b - a)) * C a + C (1 / (a - b)) * C b) := by ring
    _ = C (1 / (b - a) + 1 / (a - b)) * X -
          C (1 / (b - a) * a + 1 / (a - b) * b) := by rw [← C_add, ← C_mul, ← C_mul, ← C_add]
    _ = 1 := by rw [hc1, hc2, C_0, zero_mul, zero_sub, C_neg, C_1, neg_neg]

lemma rootMultiplicity_prod_X_sub_C {R : Finset ℝ} (r : ℝ) :
    (∏ s ∈ R, (X - C s)).rootMultiplicity r = if r ∈ R then 1 else 0 := by
  classical
  have hne : (∏ s ∈ R, (X - C s)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s _ => X_sub_C_ne_zero s
  by_cases hr : r ∈ R
  · rw [if_pos hr]
    rw [← Finset.mul_prod_erase R _ hr, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero r)
      (Finset.prod_ne_zero_iff.mpr fun s _ => X_sub_C_ne_zero s))]
    have h1 : (X - C r).rootMultiplicity r = 1 := by
      rw [rootMultiplicity_X_sub_C, if_pos rfl]
    have h2 : (∏ s ∈ R.erase r, (X - C s)).rootMultiplicity r = 0 := by
      rw [rootMultiplicity_eq_zero_iff]
      intro h
      rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff] at h
      obtain ⟨s, hs, h0⟩ := h
      rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h0
      exact ((Finset.mem_erase.mp hs).1 h0.symm).elim
    omega
  · rw [if_neg hr, rootMultiplicity_eq_zero_iff]
    intro h
    rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff] at h
    obtain ⟨s, hs, h0⟩ := h
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h0
    exact (hr (h0 ▸ hs)).elim

lemma finset_prod_dvd_of_pairwise_coprime {ι : Type*} (S : Finset ι) (g : ι → ℝ[X]) (f : ℝ[X])
    (hcop : (S : Set ι).Pairwise fun a b => IsCoprime (g a) (g b))
    (hdvd : ∀ i ∈ S, g i ∣ f) : (∏ i ∈ S, g i) ∣ f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S' ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : IsCoprime (g a) (∏ i ∈ S', g i) :=
      IsCoprime.prod_right fun i hi =>
        hcop (Finset.mem_insert_self a S') (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    exact h1.mul_dvd (hdvd a (Finset.mem_insert_self a S'))
      (ih (hcop.mono (Finset.subset_insert a S')) fun i hi => hdvd i (Finset.mem_insert_of_mem hi))

lemma legendrePoly_roots_spec (n : ℕ) :
    (legendrePoly n).roots.card = n ∧ (legendrePoly n).roots.Nodup ∧
      ∀ r ∈ (legendrePoly n).roots, r ∈ Set.Ioo (-1 : ℝ) 1 := by
  classical
  set P := legendrePoly n
  have hP0 : P ≠ 0 := legendrePoly_ne_zero n
  let R : Finset ℝ :=
    P.roots.toFinset.filter (fun r => r ∈ Set.Ioo (-1 : ℝ) 1 ∧ Odd (P.rootMultiplicity r))
  let q : ℝ[X] := ∏ r ∈ R, (X - C r)
  have hq0 : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ => X_sub_C_ne_zero r
  have hq_deg : q.natDegree = R.card := by
    dsimp [q]
    rw [Polynomial.natDegree_prod_of_monic (f := fun r => X - C r) (s := R) (fun r _ => monic_X_sub_C r)]
    simp
  have hR_le : R.card ≤ n := by
    calc R.card ≤ P.roots.toFinset.card := Finset.card_filter_le _ _
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := card_roots' P
      _ = n := legendrePoly_natDegree n
  have hR_eq : R.card = n := by
    by_contra hne
    have hlt : q.natDegree < n := by omega
    have hort := legendrePoly_orthogonal n q hlt
    have heq_int : (∫ x in (-1 : ℝ)..1, P.eval x * q.eval x) =
        ∫ x in (-1 : ℝ)..1, (P * q).eval x := by
      simp_rw [eval_mul]
    rw [heq_int] at hort
    set f := P * q
    have hf0 : f ≠ 0 := mul_ne_zero hP0 hq0
    have heven : ∀ r ∈ Set.Ioo (-1 : ℝ) 1, Even (f.rootMultiplicity r) := by
      intro r hr
      rw [rootMultiplicity_mul hf0, rootMultiplicity_prod_X_sub_C]
      by_cases hmem : r ∈ P.roots.toFinset
      · by_cases hodd : Odd (P.rootMultiplicity r)
        · have hrR : r ∈ R := Finset.mem_filter.mpr ⟨hmem, hr, hodd⟩
          rw [if_pos hrR]
          exact hodd.add_odd odd_one
        · have hrR : r ∉ R := fun h => hodd (Finset.mem_filter.mp h).2.2
          rw [if_neg hrR, add_zero]
          exact Nat.not_odd_iff_even.mp hodd
      · have hm0 : P.rootMultiplicity r = 0 := by
          rw [rootMultiplicity_eq_zero_iff]
          intro h; exact absurd (Multiset.mem_toFinset.mpr ((mem_roots hP0).mpr h)) hmem
        have hrR : r ∉ R := fun h => hmem (Finset.mem_filter.mp h).1
        rw [hm0, if_neg hrR, zero_add]
        exact Even.zero
    let S : Finset ℝ := f.roots.toFinset.filter (fun r => r ∈ Set.Ioo (-1 : ℝ) 1)
    let h : ℝ[X] := ∏ r ∈ S, (X - C r) ^ (f.rootMultiplicity r / 2)
    have hh2 : h ^ 2 = ∏ r ∈ S, (X - C r) ^ (f.rootMultiplicity r) := by
      dsimp [h]
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [← pow_mul, mul_comm]
      have hdiv : 2 * (f.rootMultiplicity r / 2) = f.rootMultiplicity r :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (heven r (Finset.mem_filter.mp hr).2))
      rw [hdiv]
    have hcop : (S : Set ℝ).Pairwise fun a b =>
        IsCoprime ((X - C a) ^ (f.rootMultiplicity a)) ((X - C b) ^ (f.rootMultiplicity b)) := by
      intro a _ b _ hab
      exact (isCoprime_X_sub_C_real hab).pow
    have hdvd_h2 : h ^ 2 ∣ f := by
      rw [hh2]
      exact finset_prod_dvd_of_pairwise_coprime S _ f hcop fun r _ => pow_rootMultiplicity_dvd f r
    obtain ⟨g, hg⟩ := hdvd_h2
    have hg0 : g ≠ 0 := right_ne_zero_of_mul (hg ▸ hf0)
    have hg_noroots : ∀ r ∈ Set.Ioo (-1 : ℝ) 1, g.eval r ≠ 0 := by
      intro r hr hgr
      have hr_f : r ∈ S := by
        refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hf0).mpr ?_), hr⟩
        rw [hg, IsRoot, eval_mul, hgr, mul_zero]
      have hdvd1 : (X - C r) ^ (f.rootMultiplicity r + 1) ∣ f := by
        nth_rw 2 [hg]
        rw [hh2, ← Finset.mul_prod_erase S _ hr_f]
        obtain ⟨g', hg'⟩ := dvd_iff_isRoot.mpr hgr
        rw [hg']
        refine ⟨(∏ s ∈ S.erase r, (X - C s) ^ (f.rootMultiplicity s)) * g', ?_⟩
        rw [pow_succ]
        ring
      exact not_le_of_gt (Nat.lt_succ_self _) ((le_rootMultiplicity_iff hf0).mpr hdvd1)
    have hnot_zero : ∃ x₀ ∈ Set.Icc (-1 : ℝ) 1, f.eval x₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hinf : (Set.Ioo (-1 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
      have hsub : Set.Ioo (-1 : ℝ) 1 ⊆ (f.roots.toFinset : Set ℝ) := by
        intro x hx
        exact Multiset.mem_toFinset.mpr ((mem_roots hf0).mpr (hall x (Set.Ioo_subset_Icc_self hx)))
      exact hinf (f.roots.toFinset.finite_toSet.subset hsub)
    obtain ⟨x₀, hx₀, hfx₀⟩ := hnot_zero
    have hg_sign : (∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < g.eval x) ∨
        (∀ x ∈ Set.Ioo (-1 : ℝ) 1, g.eval x < 0) := by
      have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      rcases lt_or_gt_of_ne (hg_noroots 0 h0) with hneg | hpos
      · right
        intro x hx
        by_contra hx0
        push Not at hx0
        have hxpos : 0 < g.eval x := lt_of_le_of_ne hx0 (hg_noroots x hx).symm
        obtain ⟨s, hs, hs0⟩ : ∃ s ∈ Set.uIcc 0 x, g.eval s = 0 := by
          rcases le_total 0 x with h0x | hx0'
          · obtain ⟨s, hs1, hs2⟩ :=
              intermediate_value_Icc h0x g.continuous.continuousOn ⟨le_of_lt hneg, le_of_lt hxpos⟩
            exact ⟨s, Set.uIcc_of_le h0x ▸ hs1, hs2⟩
          · obtain ⟨s, hs1, hs2⟩ :=
              intermediate_value_Icc' hx0' g.continuous.continuousOn ⟨le_of_lt hneg, le_of_lt hxpos⟩
            exact ⟨s, Set.uIcc_of_ge hx0' ▸ hs1, hs2⟩
        rw [Set.mem_uIcc] at hs
        have hs_Ioo : s ∈ Set.Ioo (-1 : ℝ) 1 := by
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by linarith [h0.1], by linarith [hx.2]⟩
          · exact ⟨by linarith [hx.1], by linarith [h0.2]⟩
        exact hg_noroots s hs_Ioo hs0
      · left
        intro x hx
        by_contra hx0
        push Not at hx0
        have hxneg : g.eval x < 0 := lt_of_le_of_ne hx0 (hg_noroots x hx)
        obtain ⟨s, hs, hs0⟩ : ∃ s ∈ Set.uIcc 0 x, g.eval s = 0 := by
          rcases le_total 0 x with h0x | hx0'
          · obtain ⟨s, hs1, hs2⟩ :=
              intermediate_value_Icc' h0x g.continuous.continuousOn ⟨le_of_lt hxneg, le_of_lt hpos⟩
            exact ⟨s, Set.uIcc_of_le h0x ▸ hs1, hs2⟩
          · obtain ⟨s, hs1, hs2⟩ :=
              intermediate_value_Icc hx0' g.continuous.continuousOn ⟨le_of_lt hxneg, le_of_lt hpos⟩
            exact ⟨s, Set.uIcc_of_ge hx0' ▸ hs1, hs2⟩
        rw [Set.mem_uIcc] at hs
        have hs_Ioo : s ∈ Set.Ioo (-1 : ℝ) 1 := by
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by linarith [h0.1], by linarith [hx.2]⟩
          · exact ⟨by linarith [hx.1], by linarith [h0.2]⟩
        exact hg_noroots s hs_Ioo hs0
    have hcl : closure (Set.Ioo (-1 : ℝ) 1) = Set.Icc (-1 : ℝ) 1 := closure_Ioo (by norm_num)
    rcases hg_sign with hpos | hneg
    · have hIcc : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ f.eval x := by
        have hcl_set : IsClosed {x : ℝ | 0 ≤ f.eval x} := isClosed_le continuous_const f.continuous
        have hsub : Set.Icc (-1 : ℝ) 1 ⊆ {x : ℝ | 0 ≤ f.eval x} := by
          rw [← hcl]
          refine hcl_set.closure_subset_iff.mpr fun y hy => ?_
          change 0 ≤ f.eval y
          rw [hg, eval_mul, eval_pow]
          exact mul_nonneg (sq_nonneg _) (le_of_lt (hpos y hy))
        exact fun x hx => hsub hx
      have hpos_int : 0 < ∫ x in (-1 : ℝ)..1, f.eval x :=
        intervalIntegral.integral_pos (by norm_num) f.continuous.continuousOn
          (fun x hx => hIcc x (Set.Ioc_subset_Icc_self hx))
          ⟨x₀, hx₀, lt_of_le_of_ne (hIcc x₀ hx₀) hfx₀.symm⟩
      linarith
    · have hIcc : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ -f.eval x := by
        have hcl_set : IsClosed {x : ℝ | 0 ≤ -f.eval x} := isClosed_le continuous_const f.continuous.neg
        have hsub : Set.Icc (-1 : ℝ) 1 ⊆ {x : ℝ | 0 ≤ -f.eval x} := by
          rw [← hcl]
          refine hcl_set.closure_subset_iff.mpr fun y hy => ?_
          change 0 ≤ -f.eval y
          rw [hg, eval_mul, eval_pow]
          have : h.eval y ^ 2 * g.eval y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_lt (hneg y hy))
          linarith
        exact fun x hx => hsub hx
      have hpos_int : 0 < ∫ x in (-1 : ℝ)..1, -f.eval x :=
        intervalIntegral.integral_pos (by norm_num) f.continuous.neg.continuousOn
          (fun x hx => hIcc x (Set.Ioc_subset_Icc_self hx))
          ⟨x₀, hx₀, lt_of_le_of_ne (hIcc x₀ hx₀) (neg_ne_zero.mpr hfx₀).symm⟩
      rw [intervalIntegral.integral_neg] at hpos_int
      linarith
  have h1 : R.card ≤ P.roots.toFinset.card := Finset.card_filter_le P.roots.toFinset _
  have h2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le P.roots
  have h3 : P.roots.card ≤ n := (card_roots' P).trans (le_of_eq (legendrePoly_natDegree n))
  have hcard_eq : P.roots.card = n := by linarith
  have htoFinset_eq : R = P.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    linarith
  have hnodup : P.roots.Nodup := by
    rw [← Multiset.toFinset_card_eq_card_iff_nodup]
    linarith
  refine ⟨hcard_eq, hnodup, fun r hr => ?_⟩
  have hrR : r ∈ R := htoFinset_eq ▸ Multiset.mem_toFinset.mpr hr
  exact (Finset.mem_filter.mp hrR).2.1

-- Step 4: Lagrange basis & Gauss-Legendre quadrature

lemma legendrePoly_exists_roots (n : ℕ) :
    ∃ x : Fin n → ℝ, StrictMono x ∧
      ∀ i : Fin n, x i ∈ Set.Ioo (-1 : ℝ) 1 ∧ (legendrePoly n).IsRoot (x i) := by
  classical
  obtain ⟨hcard, hnodup, hIoo⟩ := legendrePoly_roots_spec n
  let L := (legendrePoly n).roots.toFinset.sort (· ≤ ·)
  have hL_len : L.length = n := by
    have h1 : L.length = (legendrePoly n).roots.toFinset.card := Finset.length_sort _
    rw [h1, Multiset.toFinset_card_eq_card_iff_nodup.mpr hnodup, hcard]
  have hL_sorted_le : L.Pairwise (· ≤ ·) := (legendrePoly n).roots.toFinset.pairwise_sort _
  have hL_nodup : L.Nodup := (legendrePoly n).roots.toFinset.sort_nodup _
  let x : Fin n → ℝ := fun i => L.get ⟨i.1, by omega⟩
  have hL_lt : StrictMono x := by
    intro a b hab
    have hle : x a ≤ x b :=
      (List.pairwise_iff_get.mp hL_sorted_le) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab
    have hne : x a ≠ x b :=
      (List.nodup_iff_injective_get.mp hL_nodup).ne (by simp [Fin.ext_iff]; exact Fin.val_ne_of_ne hab.ne)
    exact lt_of_le_of_ne hle hne
  refine ⟨x, hL_lt, fun i => ?_⟩
  have hmem : x i ∈ (legendrePoly n).roots := by
    rw [← Multiset.mem_toFinset, ← Finset.mem_sort (· ≤ ·)]
    exact List.get_mem L ⟨i.1, by omega⟩
  exact ⟨hIoo _ hmem, (mem_roots (legendrePoly_ne_zero n)).mp hmem⟩

lemma legendrePoly_roots_eq {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    (hroot : ∀ i, (legendrePoly n).IsRoot (x i)) :
    (∀ i, x i ∈ Set.Ioo (-1 : ℝ) 1) ∧
    legendrePoly n = C (legendrePoly n).leadingCoeff * ∏ i : Fin n, (X - C (x i)) := by
  classical
  obtain ⟨hcard, hnodup, hIoo⟩ := legendrePoly_roots_spec n
  have hP0 := legendrePoly_ne_zero n
  have hsub : Finset.univ.image x ⊆ (legendrePoly n).roots.toFinset := by
    intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact Multiset.mem_toFinset.mpr ((mem_roots hP0).mpr (hroot i))
  have himg_card : (Finset.univ.image x).card = n := by
    rw [Finset.card_image_of_injective _ hx.injective, Finset.card_fin]
  have htoFin_card : (legendrePoly n).roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_eq_card_iff_nodup.mpr hnodup, hcard]
  have heq_set : Finset.univ.image x = (legendrePoly n).roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨fun i => ?_, ?_⟩
  · have hmem : x i ∈ (legendrePoly n).roots := by
      rw [← Multiset.mem_toFinset, ← heq_set]
      exact Finset.mem_image_of_mem x (Finset.mem_univ i)
    exact hIoo _ hmem
  · let U : ℝ[X] := ∏ i : Fin n, (X - C (x i))
    have hdvd : U ∣ legendrePoly n :=
      finset_prod_dvd_of_pairwise_coprime Finset.univ _ _
        (fun i _ j _ hij => isCoprime_X_sub_C_real (hx.injective.ne hij))
        fun i _ => dvd_iff_isRoot.mpr (hroot i)
    obtain ⟨r, hr⟩ := hdvd
    have hU_monic : U.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (x i)
    have hU_deg : U.natDegree = n := by
      dsimp [U]
      rw [Polynomial.natDegree_prod_of_monic (f := fun i => X - C (x i)) (s := Finset.univ)
        (fun i _ => monic_X_sub_C (x i))]
      simp
    have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr ▸ hP0)
    have hr_deg : r.natDegree = 0 := by
      have hdeg := congrArg natDegree hr
      rw [legendrePoly_natDegree, natDegree_mul hU_monic.ne_zero hr0, hU_deg] at hdeg
      omega
    obtain ⟨c, hc⟩ := natDegree_eq_zero.mp hr_deg
    rw [← hc] at hr
    have hlc : (legendrePoly n).leadingCoeff = c := by
      rw [hr, Polynomial.leadingCoeff_mul, hU_monic.leadingCoeff, Polynomial.leadingCoeff_C, one_mul]
    nth_rw 1 [hr]
    rw [hlc, mul_comm]

noncomputable def lagrangePoly (n : ℕ) (x : Fin n → ℝ) (i : Fin n) : ℝ[X] :=
  C (1 / (legendrePoly n).derivative.eval (x i)) * (legendrePoly n /ₘ (X - C (x i)))

lemma legendrePoly_divByMonic_eq {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    (hroot : ∀ i, (legendrePoly n).IsRoot (x i)) (i : Fin n) :
    legendrePoly n /ₘ (X - C (x i)) =
      C (legendrePoly n).leadingCoeff * ∏ j ∈ Finset.univ.erase i, (X - C (x j)) := by
  have hfac := (legendrePoly_roots_eq hx hroot).2
  have h1 : legendrePoly n =
      (X - C (x i)) * (C (legendrePoly n).leadingCoeff * ∏ j ∈ Finset.univ.erase i, (X - C (x j))) := by
    nth_rw 1 [hfac]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    ring
  nth_rw 1 [h1]
  rw [Polynomial.mul_divByMonic_cancel_left _ (monic_X_sub_C (x i))]

lemma legendrePoly_deriv_eval_root {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    (hroot : ∀ i, (legendrePoly n).IsRoot (x i)) (i : Fin n) :
    (legendrePoly n).derivative.eval (x i) =
      (legendrePoly n).leadingCoeff * ∏ j ∈ Finset.univ.erase i, (x i - x j) := by
  have hfac := (legendrePoly_roots_eq hx hroot).2
  let Q := C (legendrePoly n).leadingCoeff * ∏ j ∈ Finset.univ.erase i, (X - C (x j))
  have h1 : legendrePoly n = (X - C (x i)) * Q := by
    nth_rw 1 [hfac]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    dsimp [Q]; ring
  nth_rw 1 [h1]
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, Q, eval_prod]

lemma legendrePoly_deriv_eval_root_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    (hroot : ∀ i, (legendrePoly n).IsRoot (x i)) (i : Fin n) :
    (legendrePoly n).derivative.eval (x i) ≠ 0 := by
  rw [legendrePoly_deriv_eval_root hx hroot i]
  refine mul_ne_zero (leadingCoeff_ne_zero.mpr (legendrePoly_ne_zero n)) ?_
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  exact sub_ne_zero.mpr (hx.injective.ne (Finset.mem_erase.mp hj).1.symm)

lemma lagrangePoly_eval {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    (hroot : ∀ i, (legendrePoly n).IsRoot (x i)) (i j : Fin n) :
    (lagrangePoly n x i).eval (x j) = if j = i then 1 else 0 := by
  have hdiv := legendrePoly_divByMonic_eq hx hroot i
  have hder := legendrePoly_deriv_eval_root hx hroot i
  have hder0 := legendrePoly_deriv_eval_root_ne_zero hx hroot i
  dsimp [lagrangePoly]
  rw [eval_mul, eval_C, hdiv, eval_mul, eval_C, eval_prod]
  by_cases hij : j = i
  · subst hij
    rw [if_pos rfl]
    simp only [eval_sub, eval_X, eval_C]
    rw [← hder]
    field_simp
  · rw [if_neg hij]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
    have hprod0 : (∏ k ∈ Finset.univ.erase i, (X - C (x k)).eval (x j)) = 0 :=
      Finset.prod_eq_zero hj_mem (by simp)
    rw [hprod0, mul_zero, mul_zero]

lemma lagrangePoly_natDegree_lt {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : StrictMono x)
    (hroot : ∀ i, (legendrePoly n).IsRoot (x i)) (i : Fin n) :
    (lagrangePoly n x i).natDegree < n := by
  have hdiv := legendrePoly_divByMonic_eq hx hroot i
  dsimp [lagrangePoly]
  calc (C (1 / (legendrePoly n).derivative.eval (x i)) * (legendrePoly n /ₘ (X - C (x i)))).natDegree
      ≤ (legendrePoly n /ₘ (X - C (x i))).natDegree := natDegree_C_mul_le _ _
    _ = (C (legendrePoly n).leadingCoeff * ∏ j ∈ Finset.univ.erase i, (X - C (x j))).natDegree := by
        rw [hdiv]
    _ ≤ (∏ j ∈ Finset.univ.erase i, (X - C (x j))).natDegree := natDegree_C_mul_le _ _
    _ = (Finset.univ.erase i).card := by
        rw [Polynomial.natDegree_prod_of_monic (f := fun j => X - C (x j))
          (s := Finset.univ.erase i) (fun j _ => monic_X_sub_C (x j))]
        simp
    _ = n - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
    _ < n := by omega

lemma christoffelWeight_eq_integral {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : StrictMono x)
    (hroot : ∀ i, (legendrePoly n).IsRoot (x i)) (i : Fin n) :
    christoffelWeight n (x i) = ∫ y in (-1 : ℝ)..1, (lagrangePoly n x i).eval y := by
  have hdeg := lagrangePoly_natDegree_lt hn hx hroot i
  have h1 : ∀ y : ℝ, ((legendrePoly n /ₘ (X - C (x i))).eval y /
      (legendrePoly n).derivative.eval (x i)) ^ 2 = ((lagrangePoly n x i).eval y) ^ 2 := by
    intro y
    dsimp [lagrangePoly]
    rw [eval_mul, eval_C]
    ring
  dsimp [christoffelWeight]
  simp_rw [h1]
  let diff := lagrangePoly n x i ^ 2 - lagrangePoly n x i
  have hdiff_roots : ∀ j : Fin n, diff.IsRoot (x j) := by
    intro j
    dsimp [diff]
    rw [IsRoot, eval_sub, eval_pow, lagrangePoly_eval hx hroot i j]
    split_ifs <;> norm_num
  have hdvdU : (∏ j : Fin n, (X - C (x j))) ∣ diff :=
    finset_prod_dvd_of_pairwise_coprime Finset.univ _ _
      (fun a _ b _ hab => isCoprime_X_sub_C_real (hx.injective.ne hab))
      fun j _ => dvd_iff_isRoot.mpr (hdiff_roots j)
  obtain ⟨q0, hq0⟩ := hdvdU
  have hfac := (legendrePoly_roots_eq hx hroot).2
  set lc := (legendrePoly n).leadingCoeff
  have hlc0 : lc ≠ 0 := leadingCoeff_ne_zero.mpr (legendrePoly_ne_zero n)
  let q := C (1 / lc) * q0
  have hdiff_eq : diff = legendrePoly n * q := by
    dsimp [q]
    have h1c : C lc * C (1 / lc) = 1 := by
      rw [← C_mul, mul_one_div_cancel hlc0, map_one]
    calc diff = (∏ j : Fin n, (X - C (x j))) * q0 := hq0
      _ = (C lc * C (1 / lc)) * ((∏ j : Fin n, (X - C (x j))) * q0) := by rw [h1c, one_mul]
      _ = (C lc * ∏ j : Fin n, (X - C (x j))) * (C (1 / lc) * q0) := by ring
      _ = legendrePoly n * (C (1 / lc) * q0) := by rw [← hfac]
  have hq_deg : q.natDegree < n := by
    by_cases hq_zero : q = 0
    · rw [hq_zero, natDegree_zero]; omega
    · have hdiff_deg : diff.natDegree ≤ 2 * (n - 1) := by
        dsimp [diff]
        calc (lagrangePoly n x i ^ 2 - lagrangePoly n x i).natDegree
            ≤ max (lagrangePoly n x i ^ 2).natDegree (lagrangePoly n x i).natDegree :=
              natDegree_sub_le _ _
          _ ≤ max (2 * (lagrangePoly n x i).natDegree) (lagrangePoly n x i).natDegree := by
              gcongr; exact natDegree_pow_le
          _ ≤ 2 * (n - 1) := by omega
      have hdeg := congrArg natDegree hdiff_eq
      rw [natDegree_mul (legendrePoly_ne_zero n) hq_zero, legendrePoly_natDegree] at hdeg
      omega
  have hort := legendrePoly_orthogonal n q hq_deg
  have hint_diff : ∫ y in (-1 : ℝ)..1, diff.eval y = 0 := by
    have : (fun y => diff.eval y) = fun y => (legendrePoly n).eval y * q.eval y := by
      ext y; rw [hdiff_eq, eval_mul]
    rw [this]; exact hort
  have heq_sub : (fun y => diff.eval y) = fun y => (lagrangePoly n x i).eval y ^ 2 - (lagrangePoly n x i).eval y := by
    ext y; dsimp [diff]; rw [eval_sub, eval_pow]
  have hint_sub : ∫ y in (-1 : ℝ)..1, ((lagrangePoly n x i).eval y ^ 2 - (lagrangePoly n x i).eval y) =
      (∫ y in (-1 : ℝ)..1, (lagrangePoly n x i).eval y ^ 2) -
        ∫ y in (-1 : ℝ)..1, (lagrangePoly n x i).eval y :=
    intervalIntegral.integral_sub
      (((lagrangePoly n x i).continuous.pow 2).intervalIntegrable _ _)
      ((lagrangePoly n x i).continuous.intervalIntegrable _ _)
  rw [heq_sub, hint_sub] at hint_diff
  linarith

lemma christoffelWeight_nonneg {n : ℕ} (r : ℝ) : 0 ≤ christoffelWeight n r := by
  dsimp [christoffelWeight]
  exact intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _

lemma gauss_legendre_quadrature {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : StrictMono x)
    (hroot : ∀ i, (legendrePoly n).IsRoot (x i)) (g : ℝ[X]) (hg : g.natDegree < 2 * n) :
    ∫ y in (-1 : ℝ)..1, g.eval y = ∑ i : Fin n, christoffelWeight n (x i) * g.eval (x i) := by
  let U : ℝ[X] := ∏ j : Fin n, (X - C (x j))
  have hU_monic : U.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (x j)
  have hU_deg : U.natDegree = n := by
    dsimp [U]
    rw [Polynomial.natDegree_prod_of_monic (f := fun j => X - C (x j)) (s := Finset.univ)
      (fun j _ => monic_X_sub_C (x j))]
    simp
  have hdiv_mod : g %ₘ U + U * (g /ₘ U) = g := Polynomial.modByMonic_add_div g U
  let q0 := g /ₘ U
  let r := g %ₘ U
  have hr_deg : r.natDegree < n := by
    rw [← hU_deg]
    refine natDegree_modByMonic_lt g hU_monic ?_
    intro h1; rw [h1, natDegree_one] at hU_deg; omega
  have hq0_deg : q0.natDegree < n := by
    by_cases hq0_zero : q0 = 0
    · rw [hq0_zero, natDegree_zero]; omega
    · have hUq_deg : (U * q0).natDegree = n + q0.natDegree := by
        rw [natDegree_mul hU_monic.ne_zero hq0_zero, hU_deg]
      have hlt' : r.natDegree < (U * q0).natDegree := by omega
      have hsum := natDegree_add_eq_left_of_natDegree_lt hlt'
      rw [add_comm, hdiv_mod] at hsum
      omega
  have hfac := (legendrePoly_roots_eq hx hroot).2
  set lc := (legendrePoly n).leadingCoeff
  have hlc0 : lc ≠ 0 := leadingCoeff_ne_zero.mpr (legendrePoly_ne_zero n)
  let q := C (1 / lc) * q0
  have hq_deg : q.natDegree < n := lt_of_le_of_lt (natDegree_C_mul_le _ _) hq0_deg
  have hPq : legendrePoly n * q = U * q0 := by
    dsimp [q]
    have h1 : C lc * C (1 / lc) = 1 := by
      rw [← C_mul, mul_one_div_cancel hlc0, map_one]
    calc legendrePoly n * (C (1 / lc) * q0)
        = (C lc * U) * (C (1 / lc) * q0) := by nth_rw 1 [hfac]
      _ = (C lc * C (1 / lc)) * (U * q0) := by ring
      _ = U * q0 := by rw [h1, one_mul]
  let p := ∑ i : Fin n, C (g.eval (x i)) * lagrangePoly n x i
  have hp_deg : p.natDegree < n := by
    have hsum : ∀ s : Finset (Fin n),
        (∑ i ∈ s, C (g.eval (x i)) * lagrangePoly n x i).natDegree < n := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp; omega
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt
          (lt_of_le_of_lt (natDegree_C_mul_le _ _) (lagrangePoly_natDegree_lt hn hx hroot a)) ih)
    exact hsum Finset.univ
  have hr_eq_p : r = p := by
    by_contra hne
    have hsub0 : r - p ≠ 0 := sub_ne_zero.mpr hne
    have hsub_deg : (r - p).natDegree < n :=
      lt_of_le_of_lt (natDegree_sub_le r p) (max_lt hr_deg hp_deg)
    have hroots : ∀ i : Fin n, (r - p).IsRoot (x i) := by
      intro i
      have hUi : U.eval (x i) = 0 := by
        dsimp [U]; rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      have hgi : g.eval (x i) = r.eval (x i) := by
        have := congrArg (fun f : ℝ[X] => f.eval (x i)) hdiv_mod
        rw [eval_add, eval_mul, hUi, zero_mul, add_zero] at this
        exact this.symm
      have hpi : p.eval (x i) = g.eval (x i) := by
        dsimp [p]
        rw [eval_finsetSum]
        simp_rw [eval_mul, eval_C, lagrangePoly_eval hx hroot]
        simp
      rw [IsRoot, eval_sub, ← hgi, hpi, sub_self]
    have himg : Finset.univ.image x ⊆ (r - p).roots.toFinset := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact Multiset.mem_toFinset.mpr ((mem_roots hsub0).mpr (hroots i))
    have hcard : n ≤ (r - p).natDegree := by
      calc n = (Finset.univ.image x).card := by
            rw [Finset.card_image_of_injective _ hx.injective, Finset.card_fin]
        _ ≤ (r - p).roots.toFinset.card := Finset.card_le_card himg
        _ ≤ (r - p).roots.card := Multiset.toFinset_card_le _
        _ ≤ (r - p).natDegree := card_roots' _
    omega
  have hg_eq : g = legendrePoly n * q + p := by
    rw [hPq, ← hr_eq_p, add_comm]
    exact hdiv_mod.symm
  have heval_g : (fun y => g.eval y) = fun y => (legendrePoly n).eval y * q.eval y + p.eval y := by
    ext y; rw [hg_eq, eval_add, eval_mul]
  have hint_add : ∫ y in (-1 : ℝ)..1, ((legendrePoly n).eval y * q.eval y + p.eval y) =
      (∫ y in (-1 : ℝ)..1, (legendrePoly n).eval y * q.eval y) + ∫ y in (-1 : ℝ)..1, p.eval y :=
    intervalIntegral.integral_add
      (((legendrePoly n).continuous.mul q.continuous).intervalIntegrable _ _)
      (p.continuous.intervalIntegrable _ _)
  rw [heval_g, hint_add, legendrePoly_orthogonal n q hq_deg, zero_add]
  dsimp [p]
  simp_rw [eval_finsetSum, eval_mul, eval_C]
  have hint_sum : ∫ y in (-1 : ℝ)..1, ∑ i : Fin n, g.eval (x i) * (lagrangePoly n x i).eval y =
      ∑ i : Fin n, ∫ y in (-1 : ℝ)..1, g.eval (x i) * (lagrangePoly n x i).eval y :=
    intervalIntegral.integral_finsetSum fun i _ =>
      (continuous_const.mul (lagrangePoly n x i).continuous).intervalIntegrable _ _
  rw [hint_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, christoffelWeight_eq_integral hn hx hroot i, mul_comm]

-- Step 5: Bonnet identity & integral of Q_n

lemma shiftedLegendre_bonnet (k : ℕ) :
    - X * (derivative (shiftedLegendre (k + 1)) + derivative (shiftedLegendre k)) =
      ((k + 1 : ℕ) : ℤ[X]) * (shiftedLegendre k - shiftedLegendre (k + 1)) := by
  ext m
  rcases m with _ | m
  · simp [coeff_shiftedLegendre]
  · simp only [neg_mul, coeff_neg, coeff_X_mul, coeff_add, coeff_derivative,
      coeff_natCast_mul, coeff_sub, coeff_shiftedLegendre]
    set s : ℕ := m + 1
    by_cases hsk : s ≤ k
    · have hsk1 : s ≤ k + 1 := by omega
      have hnat : (k + 1 - s) * (k + 1).choose s * (k + 1 + s).choose (k + 1) =
          (k + 1 + s) * k.choose s * (k + s).choose k := by
        have h1 : (k + 1).choose s * s.factorial * (k + 1 - s).factorial = (k + 1).factorial :=
          Nat.choose_mul_factorial_mul_factorial hsk1
        have h2 : (k + 1 + s).choose (k + 1) * (k + 1).factorial * (k + 1 + s - (k + 1)).factorial =
            (k + 1 + s).factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
        have h3 : k.choose s * s.factorial * (k - s).factorial = k.factorial :=
          Nat.choose_mul_factorial_mul_factorial hsk
        have h4 : (k + s).choose k * k.factorial * (k + s - k).factorial = (k + s).factorial :=
          Nat.choose_mul_factorial_mul_factorial (by omega)
        rw [show k + 1 + s - (k + 1) = s by omega] at h2
        rw [show k + s - k = s by omega] at h4
        have hfac1 : (k + 1 - s).factorial = (k + 1 - s) * (k - s).factorial := by
          rw [show k + 1 - s = (k - s) + 1 by omega, Nat.factorial_succ]
        have hfac2 : (k + 1 + s).factorial = (k + 1 + s) * (k + s).factorial := by
          rw [show k + 1 + s = (k + s) + 1 by omega, Nat.factorial_succ]
        have hfac3 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
        have hmul_pos : 0 < s.factorial * (k - s).factorial * k.factorial * s.factorial := by positivity
        refine Nat.eq_of_mul_eq_mul_right hmul_pos ?_
        calc ((k + 1 - s) * (k + 1).choose s * (k + 1 + s).choose (k + 1)) *
              (s.factorial * (k - s).factorial * k.factorial * s.factorial)
            = ((k + 1).choose s * s.factorial * ((k + 1 - s) * (k - s).factorial)) *
                ((k + 1 + s).choose (k + 1) * k.factorial * s.factorial) := by ring
          _ = (k + 1).factorial * ((k + 1 + s).choose (k + 1) * k.factorial * s.factorial) := by
              rw [← hfac1, h1]
          _ = k.factorial * ((k + 1 + s).choose (k + 1) * ((k + 1) * k.factorial) * s.factorial) := by
              rw [hfac3]; ring
          _ = k.factorial * (k + 1 + s).factorial := by rw [← hfac3, h2]
          _ = k.factorial * ((k + 1 + s) * (k + s).factorial) := by rw [hfac2]
          _ = (k + 1 + s) * (k.choose s * s.factorial * (k - s).factorial) *
                ((k + s).choose k * k.factorial * s.factorial) := by rw [h3, h4]; ring
          _ = ((k + 1 + s) * k.choose s * (k + s).choose k) *
                (s.factorial * (k - s).factorial * k.factorial * s.factorial) := by ring
      have hz : ((k + 1 : ℤ) - (s : ℤ)) * ↑((k + 1).choose s) * ↑((k + 1 + s).choose (k + 1)) =
          ((k + 1 : ℤ) + (s : ℤ)) * ↑(k.choose s) * ↑((k + s).choose k) := by
        have hnat' : ((k + 1 - s : ℕ) : ℤ) * ↑((k + 1).choose s) * ↑((k + 1 + s).choose (k + 1)) =
            ((k + 1 + s : ℕ) : ℤ) * ↑(k.choose s) * ↑((k + s).choose k) := by exact_mod_cast hnat
        rw [Nat.cast_sub hsk1] at hnat'
        push_cast at hnat' ⊢
        linarith
      push_cast at hz ⊢
      rw [show (m : ℤ) + 1 = (s : ℤ) by rfl]
      linear_combination (-1 : ℤ) ^ s * hz
    · by_cases hsk1 : s = k + 1
      · have hm : m = k := by omega
        have h0 : k.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hsk1]
        simp [hm]
        ring
      · have h1 : (k + 1).choose s = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h2 : k.choose s = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h1, h2]

lemma legendrePoly_bonnet (k : ℕ) :
    (1 - X) * (derivative (legendrePoly (k + 1)) + derivative (legendrePoly k)) =
      C ((k + 1 : ℕ) : ℝ) * (legendrePoly k - legendrePoly (k + 1)) := by
  let t : ℝ[X] := C (1 / 2 : ℝ) * (1 - X)
  have hdt : derivative t = C (-1 / 2 : ℝ) := by
    dsimp [t]; rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub,
      derivative_one, derivative_X, zero_sub, mul_neg, mul_one, ← C_neg]
    congr 1; norm_num
  have hbon := congrArg (Polynomial.map (Int.castRingHom ℝ)) (shiftedLegendre_bonnet k)
  simp only [Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_natCast] at hbon
  have hcomp := congrArg (fun q : ℝ[X] => q.comp t) hbon
  simp only [Polynomial.mul_comp, Polynomial.neg_comp, Polynomial.X_comp, Polynomial.add_comp,
    Polynomial.sub_comp, Polynomial.natCast_comp] at hcomp
  have hder : ∀ j : ℕ, derivative (legendrePoly j) =
      C (-1 / 2 : ℝ) * (derivative ((shiftedLegendre j).map (Int.castRingHom ℝ))).comp t := by
    intro j
    dsimp [legendrePoly, t]
    rw [derivative_comp, hdt, mul_comm]
  rw [hder (k + 1), hder k]
  dsimp [legendrePoly]
  have h1 : (1 - X : ℝ[X]) = C (2 : ℝ) * t := by
    dsimp [t]; rw [← mul_assoc, ← C_mul]; norm_num
  have h2 (a b : ℝ[X]) : C (2 : ℝ) * t * (C (-1 / 2 : ℝ) * a + C (-1 / 2 : ℝ) * b) = -t * (a + b) := by
    calc C (2 : ℝ) * t * (C (-1 / 2 : ℝ) * a + C (-1 / 2 : ℝ) * b)
        = (C (2 : ℝ) * C (-1 / 2 : ℝ)) * t * (a + b) := by ring
      _ = (-1) * t * (a + b) := by rw [← C_mul]; norm_num
      _ = -t * (a + b) := by ring
  have ht_def : C (1 / 2 : ℝ) * (1 - X) = t := rfl
  nth_rw 1 [h1]
  rw [h2, derivative_map, derivative_map, ht_def, hcomp, C_eq_natCast]

noncomputable def Q (n : ℕ) : ℝ[X] :=
  (legendrePoly n - 1) /ₘ (X - 1)

lemma one_sub_X_mul_Q (n : ℕ) : (1 - X) * Q n = 1 - legendrePoly n := by
  have hroot : (legendrePoly n - 1).eval 1 = 0 := by
    rw [eval_sub, legendrePoly_eval_one, eval_one, sub_self]
  have hmod : (legendrePoly n - 1) %ₘ (X - 1) = 0 :=
    (modByMonic_eq_zero_iff_dvd (monic_X_sub_C 1)).mpr (dvd_iff_isRoot.mpr hroot)
  have hdiv := Polynomial.modByMonic_add_div (legendrePoly n - 1) (X - 1)
  rw [hmod, zero_add] at hdiv
  calc (1 - X) * Q n = - ((X - 1) * Q n) := by ring
    _ = - (legendrePoly n - 1) := by dsimp [Q]; rw [hdiv]
    _ = 1 - legendrePoly n := by ring

lemma Q_natDegree_le (n : ℕ) (hn : 1 ≤ n) : (Q n).natDegree ≤ n - 1 := by
  have h := one_sub_X_mul_Q n
  by_cases hQ0 : Q n = 0
  · rw [hQ0, natDegree_zero]; omega
  · have h1X : (1 - X : ℝ[X]) ≠ 0 := by
      intro hz; have := congrArg (fun p : ℝ[X] => p.eval 0) hz; simp at this
    have h1X_deg : (1 - X : ℝ[X]).natDegree = 1 := by
      rw [show (1 - X : ℝ[X]) = C (-1 : ℝ) * X + C 1 by simp; ring]
      compute_degree!
    have hdeg := congrArg natDegree h
    rw [natDegree_mul h1X hQ0, h1X_deg] at hdeg
    have hrhs : (1 - legendrePoly n).natDegree ≤ n := by
      calc (1 - legendrePoly n).natDegree ≤ max (1 : ℝ[X]).natDegree (legendrePoly n).natDegree :=
            natDegree_sub_le _ _
        _ = n := by simp [legendrePoly_natDegree]
    omega

lemma Q_natDegree (n : ℕ) (hn : 1 ≤ n) : (Q n).natDegree = n - 1 := by
  have h := one_sub_X_mul_Q n
  have h0_deg : (1 - legendrePoly n).natDegree = n := by
    rw [sub_eq_add_neg, add_comm,
      natDegree_add_eq_left_of_natDegree_lt (p := -legendrePoly n) (q := 1)
        (by simp [legendrePoly_natDegree]; exact hn),
      natDegree_neg, legendrePoly_natDegree]
  have hQ0 : Q n ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h
    have := congrArg natDegree h
    rw [natDegree_zero, h0_deg] at this
    omega
  have h1X : (1 - X : ℝ[X]) ≠ 0 := by
    intro hz; have := congrArg (fun p : ℝ[X] => p.eval 0) hz; simp at this
  have h1X_deg : (1 - X : ℝ[X]).natDegree = 1 := by
    rw [show (1 - X : ℝ[X]) = C (-1 : ℝ) * X + C 1 by simp; ring]
    compute_degree!
  have hdeg := congrArg natDegree h
  rw [natDegree_mul h1X hQ0, h1X_deg, h0_deg] at hdeg
  omega

lemma Q_zero : Q 0 = 0 := by
  have h0 : legendrePoly 0 = 1 := by simp [legendrePoly, Polynomial.shiftedLegendre]
  simp [Q, h0]

lemma derivative_legendrePoly_add (k : ℕ) :
    derivative (legendrePoly (k + 1)) + derivative (legendrePoly k) =
      C ((k + 1 : ℕ) : ℝ) * (Q (k + 1) - Q k) := by
  have h1X : (1 - X : ℝ[X]) ≠ 0 := by
    intro hz; have := congrArg (fun p : ℝ[X] => p.eval 0) hz; simp at this
  refine mul_left_cancel₀ h1X ?_
  rw [legendrePoly_bonnet k]
  calc C ((k + 1 : ℕ) : ℝ) * (legendrePoly k - legendrePoly (k + 1))
      = C ((k + 1 : ℕ) : ℝ) * ((1 - legendrePoly (k + 1)) - (1 - legendrePoly k)) := by ring
    _ = C ((k + 1 : ℕ) : ℝ) * ((1 - X) * Q (k + 1) - (1 - X) * Q k) := by
        rw [one_sub_X_mul_Q (k + 1), one_sub_X_mul_Q k]
    _ = (1 - X) * (C ((k + 1 : ℕ) : ℝ) * (Q (k + 1) - Q k)) := by ring

lemma integral_Q_eq_twoHarmonic (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (Q n).eval x = twoHarmonic n := by
  induction n with
  | zero => simp [Q_zero, twoHarmonic]
  | succ k ih =>
    have hder := derivative_legendrePoly_add k
    have hftc : ∫ x in (-1 : ℝ)..1, (derivative (legendrePoly (k + 1)) + derivative (legendrePoly k)).eval x =
        (legendrePoly (k + 1) + legendrePoly k).eval 1 -
          (legendrePoly (k + 1) + legendrePoly k).eval (-1) := by
      have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt (fun t => (legendrePoly (k + 1) + legendrePoly k).eval t)
            ((derivative (legendrePoly (k + 1)) + derivative (legendrePoly k)).eval x) x := by
        intro x _
        rw [← derivative_add]
        exact (legendrePoly (k + 1) + legendrePoly k).hasDerivAt x
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((derivative (legendrePoly (k + 1)) + derivative (legendrePoly k)).continuous.intervalIntegrable _ _)
    have hbd : (legendrePoly (k + 1) + legendrePoly k).eval 1 -
        (legendrePoly (k + 1) + legendrePoly k).eval (-1) = 2 := by
      simp only [eval_add, legendrePoly_eval_one, legendrePoly_eval_neg_one, pow_succ]
      ring
    rw [hder] at hftc
    simp_rw [eval_mul, eval_C, eval_sub] at hftc
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((Q (k + 1)).continuous.intervalIntegrable _ _)
        ((Q k).continuous.intervalIntegrable _ _), ih] at hftc
    have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hdiff : ∫ x in (-1 : ℝ)..1, (Q (k + 1)).eval x = twoHarmonic k + 2 / ((k + 1 : ℕ) : ℝ) := by
      rw [hbd] at hftc
      have hmul : ((k + 1 : ℕ) : ℝ) * ((∫ x in (-1 : ℝ)..1, (Q (k + 1)).eval x) - twoHarmonic k) = 2 := hftc
      field_simp at hmul ⊢
      linarith
    rw [hdiff]
    dsimp [twoHarmonic]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    ring

lemma sum_christoffel_div_one_sub_eq {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : StrictMono x)
    (hroot : ∀ i, (legendrePoly n).IsRoot (x i)) :
    ∑ i : Fin n, christoffelWeight n (x i) / (1 - x i) = twoHarmonic n := by
  have hIoo := (legendrePoly_roots_eq hx hroot).1
  have hdeg : (Q n).natDegree < 2 * n := by
    have := Q_natDegree_le n hn
    omega
  have hquad := gauss_legendre_quadrature hn hx hroot (Q n) hdeg
  rw [integral_Q_eq_twoHarmonic n] at hquad
  rw [hquad]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : 1 - x i ≠ 0 := by linarith [(hIoo i).2]
  have hQxi : (1 - x i) * (Q n).eval (x i) = 1 := by
    have := congrArg (fun p : ℝ[X] => p.eval (x i)) (one_sub_X_mul_Q n)
    rw [eval_mul, eval_sub, eval_one, eval_X, eval_sub, eval_one, (hroot i).eq_zero, sub_zero] at this
    exact this
  have hQxi' : (Q n).eval (x i) = 1 / (1 - x i) := by
    field_simp; linarith
  rw [hQxi', div_eq_mul_inv, one_div]

-- Step 6: Harmonic bounds, Legendre ODE, |P_n| <= 1, and Cauchy-Schwarz

lemma twoHarmonic_bounds (n : ℕ) (hn : 1 ≤ n) :
    2 * Real.log (n + 1 : ℝ) ≤ twoHarmonic n ∧
      twoHarmonic n ≤ 2 * (1 + Real.log (n : ℝ)) := by
  have hlo_step : ∀ k : ℕ, 1 ≤ k → Real.log (k + 1 : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
    intro k hk
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < k + 1) hkpos)
    rw [Real.log_div (by linarith) hkpos.ne'] at h
    have heq : (k + 1 : ℝ) / k - 1 = 1 / k := by field_simp; ring
    linarith
  have hhi_step : ∀ k : ℕ, 2 ≤ k → 1 / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
    intro k hk
    have hkpos : (0 : ℝ) < k := by positivity
    have hk1pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]
      exact sub_pos.mpr (by exact_mod_cast (by omega : 1 < k))
    have h := Real.log_le_sub_one_of_pos (div_pos hk1pos hkpos)
    rw [Real.log_div hk1pos.ne' hkpos.ne', Nat.cast_sub (by omega : 1 ≤ k)] at h
    have heq : ((k : ℝ) - 1) / k - 1 = - (1 / k) := by field_simp; ring
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    linarith
  have hlo : Real.log (n + 1 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp; exact le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext j; simp; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hs := hlo_step (k + 1) (by omega)
        have ih' := ih hk1
        push_cast at hs ih' ⊢
        linarith
  have hhi : ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k ≤ 1 + Real.log (n : ℝ) := by
    clear hlo
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext j; simp; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hs := hhi_step (k + 1) (by omega)
        have ih' := ih hk1
        simp only [Nat.add_sub_cancel] at hs
        push_cast at hs ih' ⊢
        linarith
  dsimp [twoHarmonic]
  constructor <;> linarith

lemma iterate_derivative_X_mul (f : ℝ[X]) (k : ℕ) :
    derivative^[k + 1] (X * f) = X * derivative^[k + 1] f + C ((k + 1 : ℕ) : ℝ) * derivative^[k] f := by
  induction k with
  | zero => simp [derivative_mul, add_comm]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_add, derivative_mul, derivative_mul,
      derivative_X, one_mul, derivative_C, zero_mul, zero_add,
      ← Function.iterate_succ_apply' derivative (k + 1) f,
      ← Function.iterate_succ_apply' derivative k f]
    simp only [map_natCast]
    push_cast
    ring

lemma iterate_derivative_sq_sub_one_mul (f : ℝ[X]) (k : ℕ) :
    derivative^[k + 2] ((X ^ 2 - 1) * f) =
      (X ^ 2 - 1) * derivative^[k + 2] f +
        C (2 * ((k + 2 : ℕ) : ℝ)) * X * derivative^[k + 1] f +
        C (((k + 2) * (k + 1) : ℕ) : ℝ) * derivative^[k] f := by
  induction k with
  | zero =>
    have h1 : derivative ((X ^ 2 - 1) * f) = C 2 * X * f + (X ^ 2 - 1) * derivative f := by
      rw [derivative_mul, derivative_sub, derivative_X_pow, derivative_one]; ring
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_zero_apply,
      Function.iterate_one, h1, derivative_add, derivative_mul, derivative_mul, derivative_mul,
      derivative_C, zero_mul, zero_add, derivative_X, mul_one, derivative_sub,
      derivative_X_pow, derivative_one, Function.iterate_zero_apply,
      show derivative^[2] f = derivative (derivative f) from rfl]
    simp only [map_mul, map_ofNat, map_natCast]
    push_cast
    ring
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [derivative_add, derivative_mul, derivative_sub, derivative_X_pow, derivative_one,
      derivative_C, zero_mul, zero_add, derivative_X, mul_one]
    rw [← Function.iterate_succ_apply' derivative (k + 2) f,
      ← Function.iterate_succ_apply' derivative (k + 1) f,
      ← Function.iterate_succ_apply' derivative k f]
    simp only [map_mul, map_ofNat, map_natCast]
    push_cast
    ring

lemma legendrePoly_ode (n : ℕ) (hn : 1 ≤ n) :
    (1 - X ^ 2) * derivative (derivative (legendrePoly n)) -
        C 2 * X * derivative (legendrePoly n) +
        C ((n * (n + 1) : ℕ) : ℝ) * legendrePoly n = 0 := by
  let u : ℝ[X] := (X ^ 2 - 1) ^ n
  have hu_eq : (X ^ 2 - 1) * derivative u = C (2 * (n : ℝ)) * X * u := by
    dsimp [u]
    rw [derivative_pow, derivative_sub, derivative_X_pow, derivative_one]
    have hpow : (X ^ 2 - 1 : ℝ[X]) ^ n = (X ^ 2 - 1) * (X ^ 2 - 1) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    rw [hpow]
    simp only [map_mul, map_ofNat, map_natCast]
    ring
  have hiter := congrArg (derivative^[n + 1]) hu_eq
  have hL : derivative^[n + 1] ((X ^ 2 - 1) * derivative u) =
      (X ^ 2 - 1) * derivative^[n + 2] u +
        C (2 * ((n + 1 : ℕ) : ℝ)) * X * derivative^[n + 1] u +
        C (((n + 1) * n : ℕ) : ℝ) * derivative^[n] u := by
    have h := iterate_derivative_sq_sub_one_mul (derivative u) (n - 1)
    rw [← Function.iterate_succ_apply derivative (n - 1 + 2) u,
      ← Function.iterate_succ_apply derivative (n - 1 + 1) u,
      ← Function.iterate_succ_apply derivative (n - 1) u] at h
    simp only [Nat.succ_eq_add_one] at h
    rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega,
      show n + 1 + 1 = n + 2 by omega] at h
    exact h
  have hR : derivative^[n + 1] (C (2 * (n : ℝ)) * X * u) =
      C (2 * (n : ℝ)) * (X * derivative^[n + 1] u + C ((n + 1 : ℕ) : ℝ) * derivative^[n] u) := by
    rw [mul_assoc, iterate_derivative_C_mul, iterate_derivative_X_mul]
  rw [hL, hR] at hiter
  have hdiff : (X ^ 2 - 1) * derivative^[n + 2] u + C 2 * X * derivative^[n + 1] u -
      C ((n * (n + 1) : ℕ) : ℝ) * derivative^[n] u = 0 := by
    have hcalc : (X ^ 2 - 1) * derivative^[n + 2] u + C 2 * X * derivative^[n + 1] u -
        C ((n * (n + 1) : ℕ) : ℝ) * derivative^[n] u =
        ((X ^ 2 - 1) * derivative^[n + 2] u +
          C (2 * ((n + 1 : ℕ) : ℝ)) * X * derivative^[n + 1] u +
          C (((n + 1) * n : ℕ) : ℝ) * derivative^[n] u) -
        C (2 * (n : ℝ)) * (X * derivative^[n + 1] u + C ((n + 1 : ℕ) : ℝ) * derivative^[n] u) := by
      simp only [map_mul, map_ofNat, map_natCast]
      push_cast
      ring
    rw [hcalc, hiter, sub_self]
  have hrod := legendrePoly_rodrigues n
  set c : ℝ := (2 ^ n : ℝ) * (Nat.factorial n : ℝ)
  have hc0 : c ≠ 0 := by positivity
  have hu_n : derivative^[n] u = C c * legendrePoly n := hrod.symm
  have hu_n1 : derivative^[n + 1] u = C c * derivative (legendrePoly n) := by
    rw [Function.iterate_succ_apply', hu_n, derivative_C_mul]
  have hu_n2 : derivative^[n + 2] u = C c * derivative (derivative (legendrePoly n)) := by
    rw [Function.iterate_succ_apply', hu_n1, derivative_C_mul]
  rw [hu_n, hu_n1, hu_n2] at hdiff
  have hfac : C c * ((1 - X ^ 2) * derivative (derivative (legendrePoly n)) -
      C 2 * X * derivative (legendrePoly n) +
      C ((n * (n + 1) : ℕ) : ℝ) * legendrePoly n) = 0 := by
    have : C c * ((1 - X ^ 2) * derivative (derivative (legendrePoly n)) -
        C 2 * X * derivative (legendrePoly n) +
        C ((n * (n + 1) : ℕ) : ℝ) * legendrePoly n) =
        - ((X ^ 2 - 1) * (C c * derivative (derivative (legendrePoly n))) +
          C 2 * X * (C c * derivative (legendrePoly n)) -
          C ((n * (n + 1) : ℕ) : ℝ) * (C c * legendrePoly n)) := by ring
    rw [this, hdiff, neg_zero]
  exact (mul_eq_zero.mp hfac).resolve_left (C_ne_zero.mpr hc0)

lemma legendrePoly_sq_le_one (n : ℕ) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, (legendrePoly n).eval x ^ 2 ≤ 1 := by
  rcases n with _ | n
  · intro x _
    have h0 : legendrePoly 0 = 1 := by simp [legendrePoly, Polynomial.shiftedLegendre]
    simp [h0]
  · set P := legendrePoly (n + 1)
    set N : ℝ := (((n + 1) * (n + 2) : ℕ) : ℝ)
    have hN0 : 0 < N := by positivity
    let F : ℝ → ℝ := fun x => P.eval x ^ 2 + (1 - x ^ 2) / N * (P.derivative.eval x) ^ 2
    have hF_deriv : ∀ x : ℝ, HasDerivAt F (2 * x / N * (P.derivative.eval x) ^ 2) x := by
      intro x
      have hP := P.hasDerivAt x
      have hP' := P.derivative.hasDerivAt x
      have h1 : HasDerivAt (fun t => P.eval t ^ 2) (2 * P.eval x * P.derivative.eval x) x :=
        (hP.pow 2).congr_deriv (by simp)
      have h2 : HasDerivAt (fun t => (1 - t ^ 2) / N) (-2 * x / N) x := by
        have ht : HasDerivAt (fun t => 1 - t ^ 2) (-2 * x) x :=
          ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).congr_deriv (by simp)
        simpa [div_eq_mul_inv] using ht.div_const N
      have h3 : HasDerivAt (fun t => (P.derivative.eval t) ^ 2)
          (2 * P.derivative.eval x * P.derivative.derivative.eval x) x :=
        (hP'.pow 2).congr_deriv (by simp)
      have hode := congrArg (fun p : ℝ[X] => p.eval x) (legendrePoly_ode (n + 1) (by omega))
      simp only [eval_add, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C, eval_zero] at hode
      have h23 := h2.mul h3
      refine (h1.add h23).congr_deriv ?_
      have hode' : (1 - x ^ 2) * P.derivative.derivative.eval x =
          2 * x * P.derivative.eval x - N * P.eval x := by
        dsimp [N]; linarith
      field_simp
      rw [hode']
      ring
    have hmono : MonotoneOn F (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
      · exact (P.continuous.pow 2 |>.add (((continuous_const.sub (continuous_pow 2)).div_const N).mul
          (P.derivative.continuous.pow 2))).continuousOn
      · exact fun x _ => (hF_deriv x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hF_deriv x).deriv]
        have hx0 : 0 ≤ x := (interior_subset hx).1
        positivity
    have hanti : AntitoneOn F (Set.Icc (-1) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0) ?_ ?_ ?_
      · exact (P.continuous.pow 2 |>.add (((continuous_const.sub (continuous_pow 2)).div_const N).mul
          (P.derivative.continuous.pow 2))).continuousOn
      · exact fun x _ => (hF_deriv x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hF_deriv x).deriv]
        have hx0 : x ≤ 0 := (interior_subset hx).2
        exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hN0.le)
          (sq_nonneg _)
    intro x hx
    have hnonneg : 0 ≤ (1 - x ^ 2) / N * (P.derivative.eval x) ^ 2 := by
      have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      positivity
    rcases le_total 0 x with hx0 | hx0
    · have hFx : F x ≤ F 1 := hmono ⟨hx0, hx.2⟩ ⟨by norm_num, le_rfl⟩ hx.2
      have hF1 : F 1 = 1 := by
        dsimp [F]
        simp [P, legendrePoly_eval_one]
      linarith
    · have hFx : F x ≤ F (-1) := hanti ⟨le_rfl, by norm_num⟩ ⟨hx.1, hx0⟩ hx.1
      have hFneg1 : F (-1) = 1 := by
        dsimp [F]
        simp only [P, legendrePoly_eval_neg_one, neg_sq, one_pow, sub_self, zero_div, zero_mul, add_zero]
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      linarith

lemma Q_nonneg_on_Icc (n : ℕ) : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ (Q n).eval x := by
  have hIco : ∀ x ∈ Set.Ico (-1 : ℝ) 1, 0 ≤ (Q n).eval x := by
    intro x hx
    have hsq := legendrePoly_sq_le_one n x (Set.Ico_subset_Icc_self hx)
    have hle1 : (legendrePoly n).eval x ≤ 1 := by nlinarith
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have heq : (1 - x) * (Q n).eval x = 1 - (legendrePoly n).eval x := by
      have := congrArg (fun p : ℝ[X] => p.eval x) (one_sub_X_mul_Q n)
      simpa [eval_mul, eval_sub, eval_one, eval_X] using this
    exact nonneg_of_mul_nonneg_right (by linarith) h1x
  have hcl : closure (Set.Ico (-1 : ℝ) 1) = Set.Icc (-1 : ℝ) 1 := closure_Ico (by norm_num)
  have hcl_set : IsClosed {x : ℝ | 0 ≤ (Q n).eval x} := isClosed_le continuous_const (Q n).continuous
  have hsub : Set.Icc (-1 : ℝ) 1 ⊆ {x : ℝ | 0 ≤ (Q n).eval x} := by
    rw [← hcl]
    exact hcl_set.closure_subset_iff.mpr hIco
  exact fun x hx => hsub hx

lemma cauchy_schwarz_poly_bound (n : ℕ) (g : ℝ[X]) (hg : g.natDegree ≤ n) :
    (∫ x in (-1 : ℝ)..1, g.eval x) ^ 2 ≤
      twoHarmonic (n + 1) * ∫ x in (-1 : ℝ)..1, (1 - x) * g.eval x ^ 2 := by
  obtain ⟨x, hx, hroots⟩ := legendrePoly_exists_roots (n + 1)
  have hIoo := (legendrePoly_roots_eq hx (fun i => (hroots i).2)).1
  have hn1 : 1 ≤ n + 1 := by omega
  have hg_deg : g.natDegree < 2 * (n + 1) := by omega
  have hw_deg : ((1 - X) * g ^ 2).natDegree < 2 * (n + 1) := by
    have h1X_deg : (1 - X : ℝ[X]).natDegree ≤ 1 := by
      rw [show (1 - X : ℝ[X]) = C (-1 : ℝ) * X + C 1 by simp; ring]
      compute_degree!
    calc ((1 - X) * g ^ 2).natDegree
        ≤ (1 - X : ℝ[X]).natDegree + (g ^ 2).natDegree := natDegree_mul_le
      _ ≤ 1 + 2 * g.natDegree := by gcongr; exact natDegree_pow_le
      _ < 2 * (n + 1) := by omega
  have hq1 := gauss_legendre_quadrature hn1 hx (fun i => (hroots i).2) g hg_deg
  have hq2 := gauss_legendre_quadrature hn1 hx (fun i => (hroots i).2) ((1 - X) * g ^ 2) hw_deg
  have heval_w : (fun y => ((1 - X) * g ^ 2).eval y) = fun y => (1 - y) * g.eval y ^ 2 := by
    ext y; simp [eval_mul, eval_sub, eval_one, eval_X, eval_pow]
  rw [heval_w] at hq2
  have hsum_w : ∫ y in (-1 : ℝ)..1, (1 - y) * g.eval y ^ 2 =
      ∑ i : Fin (n + 1), christoffelWeight (n + 1) (x i) * ((1 - x i) * g.eval (x i) ^ 2) := by
    rw [hq2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [eval_mul, eval_sub, eval_one, eval_X, eval_pow]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n + 1)))
    (fun i => Real.sqrt (christoffelWeight (n + 1) (x i) / (1 - x i)))
    (fun i => Real.sqrt (christoffelWeight (n + 1) (x i) * (1 - x i)) * g.eval (x i))
  have hprod_eq : (∑ i : Fin (n + 1),
      Real.sqrt (christoffelWeight (n + 1) (x i) / (1 - x i)) *
        (Real.sqrt (christoffelWeight (n + 1) (x i) * (1 - x i)) * g.eval (x i))) =
      ∫ y in (-1 : ℝ)..1, g.eval y := by
    rw [hq1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hw_nn : 0 ≤ christoffelWeight (n + 1) (x i) := christoffelWeight_nonneg _
    have h1x_pos : 0 < 1 - x i := sub_pos.mpr (hIoo i).2
    rw [← mul_assoc, ← Real.sqrt_mul (div_nonneg hw_nn h1x_pos.le)]
    have hdiv : christoffelWeight (n + 1) (x i) / (1 - x i) *
        (christoffelWeight (n + 1) (x i) * (1 - x i)) =
        christoffelWeight (n + 1) (x i) ^ 2 := by
      field_simp
    rw [hdiv, Real.sqrt_sq hw_nn]
  have hsq1 : (∑ i : Fin (n + 1), Real.sqrt (christoffelWeight (n + 1) (x i) / (1 - x i)) ^ 2) =
      twoHarmonic (n + 1) := by
    rw [← sum_christoffel_div_one_sub_eq hn1 hx (fun i => (hroots i).2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hw_nn : 0 ≤ christoffelWeight (n + 1) (x i) := christoffelWeight_nonneg _
    have h1x_pos : 0 < 1 - x i := sub_pos.mpr (hIoo i).2
    exact Real.sq_sqrt (div_nonneg hw_nn h1x_pos.le)
  have hsq2 : (∑ i : Fin (n + 1),
      (Real.sqrt (christoffelWeight (n + 1) (x i) * (1 - x i)) * g.eval (x i)) ^ 2) =
      ∫ y in (-1 : ℝ)..1, (1 - y) * g.eval y ^ 2 := by
    rw [hsum_w]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hw_nn : 0 ≤ christoffelWeight (n + 1) (x i) := christoffelWeight_nonneg _
    have h1x_pos : 0 < 1 - x i := sub_pos.mpr (hIoo i).2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hw_nn h1x_pos.le)]
    ring
  rw [hprod_eq, hsq1, hsq2] at hcs
  exact hcs

lemma twoHarmonic_pos (n : ℕ) (hn : 1 ≤ n) : 0 < twoHarmonic n := by
  have h1 := (twoHarmonic_bounds n hn).1
  have hlog : 0 < Real.log (n + 1 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
  linarith

lemma integral_one_sub_mul_Q_sq (n : ℕ) (hn : 1 ≤ n) :
    ∫ x in (-1 : ℝ)..1, (1 - x) * (Q n).eval x ^ 2 = twoHarmonic n := by
  obtain ⟨x, hx, hroots⟩ := legendrePoly_exists_roots n
  have hIoo := (legendrePoly_roots_eq hx (fun i => (hroots i).2)).1
  have hw_deg : ((1 - X) * Q n ^ 2).natDegree < 2 * n := by
    have h1X_deg : (1 - X : ℝ[X]).natDegree ≤ 1 := by
      rw [show (1 - X : ℝ[X]) = C (-1 : ℝ) * X + C 1 by simp; ring]
      compute_degree!
    have hQ_deg : (Q n).natDegree ≤ n - 1 := Q_natDegree_le n hn
    calc ((1 - X) * Q n ^ 2).natDegree
        ≤ (1 - X : ℝ[X]).natDegree + (Q n ^ 2).natDegree := natDegree_mul_le
      _ ≤ 1 + 2 * (Q n).natDegree := by gcongr; exact natDegree_pow_le
      _ < 2 * n := by omega
  have hquad := gauss_legendre_quadrature hn hx (fun i => (hroots i).2) ((1 - X) * Q n ^ 2) hw_deg
  have heval : (fun y => ((1 - X) * Q n ^ 2).eval y) = fun y => (1 - y) * (Q n).eval y ^ 2 := by
    ext y; simp [eval_mul, eval_sub, eval_one, eval_X, eval_pow]
  rw [heval] at hquad
  rw [hquad, ← sum_christoffel_div_one_sub_eq hn hx (fun i => (hroots i).2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : 1 - x i ≠ 0 := by linarith [(hIoo i).2]
  have hQxi : (1 - x i) * (Q n).eval (x i) = 1 := by
    have := congrArg (fun p : ℝ[X] => p.eval (x i)) (one_sub_X_mul_Q n)
    rw [eval_mul, eval_sub, eval_one, eval_X, eval_sub, eval_one,
      (hroots i).2.eq_zero, sub_zero] at this
    exact this
  have hQxi' : (Q n).eval (x i) = 1 / (1 - x i) := by
    field_simp; linarith
  simp only [eval_mul, eval_sub, eval_one, eval_X, eval_pow, hQxi']
  field_simp

end OMA.P2754

theorem OMA.solution : type_of% @OMA.S_mo_2754.main := by
  constructor
  · intro n hn
    refine ⟨OMA.P2754.legendrePoly_exists_roots n, fun x hx hroot => ?_⟩
    have hIoo := (OMA.P2754.legendrePoly_roots_eq hx hroot).1
    have heq := OMA.P2754.sum_christoffel_div_one_sub_eq hn hx hroot
    have hbds := OMA.P2754.twoHarmonic_bounds n hn
    exact ⟨hIoo, heq, heq ▸ hbds.1, heq ▸ hbds.2⟩
  · intro n
    refine ⟨fun g hg => OMA.P2754.cauchy_schwarz_poly_bound n g hg, OMA.P2754.Q (n + 1), ?_⟩
    have hn1 : 1 ≤ n + 1 := by omega
    have hdeg : (OMA.P2754.Q (n + 1)).natDegree = n := by
      simpa using OMA.P2754.Q_natDegree (n + 1) hn1
    have hnonneg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ (OMA.P2754.Q (n + 1)).eval x :=
      OMA.P2754.Q_nonneg_on_Icc (n + 1)
    have hint1 : ∫ x in (-1 : ℝ)..1, (OMA.P2754.Q (n + 1)).eval x = OMA.S_mo_2754.twoHarmonic (n + 1) :=
      OMA.P2754.integral_Q_eq_twoHarmonic (n + 1)
    have hint2 : ∫ x in (-1 : ℝ)..1, (1 - x) * (OMA.P2754.Q (n + 1)).eval x ^ 2 =
        OMA.S_mo_2754.twoHarmonic (n + 1) :=
      OMA.P2754.integral_one_sub_mul_Q_sq (n + 1) hn1
    have hpos : 0 < ∫ x in (-1 : ℝ)..1, (1 - x) * (OMA.P2754.Q (n + 1)).eval x ^ 2 := by
      rw [hint2]
      exact OMA.P2754.twoHarmonic_pos (n + 1) hn1
    refine ⟨hdeg, hnonneg, hpos, ?_⟩
    rw [hint1, hint2, pow_two]
