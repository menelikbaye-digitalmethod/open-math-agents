import OMAReductions.R_oeis_a397047_R1

/-!
Decimal digit-sum parity over the primes.
The proof uses finite Fourier analysis, carry propagation, Vaughan's identity,
and the elementary Chebyshev estimates. All supporting proofs are included.
-/

/- Core -/

open Filter Finset
open scoped BigOperators Topology

namespace P259

def decimalSum (n : ℕ) : ℕ := (Nat.digits 10 n).sum

def paritySign (n : ℕ) : ℝ := (-1 : ℝ) ^ decimalSum n

def parityChar (n : ℕ) : ℂ := (-1 : ℂ) ^ decimalSum n

def truncatedChar (k n : ℕ) : ℂ := parityChar (n % 10 ^ k)

@[simp] theorem decimalSum_zero : decimalSum 0 = 0 := by
  simp [decimalSum]

theorem decimalSum_rec (n : ℕ) :
    decimalSum n = n % 10 + decimalSum (n / 10) := by
  by_cases h : n = 0
  · simp [h]
  · simp only [decimalSum, Nat.digits_eq_cons_digits_div (by decide : 1 < (10 : ℕ)) h,
      List.sum_cons]

theorem decimalSum_append_digit (n d : ℕ) (hd : d < 10) :
    decimalSum (d + 10 * n) = d + decimalSum n := by
  rw [decimalSum_rec]
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd,
    Nat.add_mul_div_left d n (by decide : 0 < (10 : ℕ)), Nat.div_eq_of_lt hd, zero_add]

theorem decimalSum_small (n : ℕ) (hn : n < 10) : decimalSum n = n := by
  simpa using decimalSum_append_digit 0 n hn

theorem decimalSum_split (k n : ℕ) :
    decimalSum n = decimalSum (n % 10 ^ k) + decimalSum (n / 10 ^ k) := by
  induction k generalizing n with
  | zero => simp only [pow_zero, Nat.mod_one, Nat.div_one, decimalSum_zero, zero_add]
  | succ k ih =>
    have hp : 0 < 10 ^ k := by positivity
    have hm : (n % (10 ^ (k + 1))) % 10 = n % 10 := by
      rw [pow_succ']
      exact Nat.mod_mul_right_mod n 10 (10 ^ k)
    have hd : n % (10 ^ (k + 1)) / 10 = (n / 10) % 10 ^ k := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have hq : n / 10 ^ (k + 1) = (n / 10) / 10 ^ k := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [decimalSum_rec n, decimalSum_rec (n % 10 ^ (k + 1)), hm, hd,
      hq, ih (n / 10)]
    omega

theorem decimalSum_append (k n m : ℕ) (hm : m < 10 ^ k) :
    decimalSum (m + 10 ^ k * n) = decimalSum m + decimalSum n := by
  rw [decimalSum_split k]
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm,
    Nat.add_mul_div_left m n (by positivity : 0 < 10 ^ k), Nat.div_eq_of_lt hm, zero_add]

@[simp] theorem parityChar_zero : parityChar 0 = 1 := by
  simp [parityChar]

@[simp] theorem paritySign_zero : paritySign 0 = 1 := by
  simp [paritySign]

theorem parityChar_eq_coe_sign (n : ℕ) : parityChar n = (paritySign n : ℂ) := by
  simp [parityChar, paritySign]

theorem parityChar_append_digit (n d : ℕ) (hd : d < 10) :
    parityChar (d + 10 * n) = (-1 : ℂ) ^ d * parityChar n := by
  simp only [parityChar, decimalSum_append_digit n d hd, pow_add]

theorem parityChar_append (k n m : ℕ) (hm : m < 10 ^ k) :
    parityChar (m + 10 ^ k * n) = parityChar m * parityChar n := by
  simp only [parityChar, decimalSum_append k n m hm, pow_add]

theorem parityChar_split (k n : ℕ) :
    parityChar n = truncatedChar k n * parityChar (n / 10 ^ k) := by
  simp only [parityChar, truncatedChar, decimalSum_split k n, pow_add]

@[simp] theorem norm_parityChar (n : ℕ) : ‖parityChar n‖ = 1 := by
  simp [parityChar, norm_pow]

@[simp] theorem abs_paritySign (n : ℕ) : |paritySign n| = 1 := by
  simp [paritySign, abs_pow]

@[simp] theorem parityChar_mul_self (n : ℕ) : parityChar n * parityChar n = 1 := by
  rw [← pow_two, parityChar, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

@[simp] theorem parityChar_conj (n : ℕ) : starRingEnd ℂ (parityChar n) = parityChar n := by
  simp [parityChar]

theorem paritySign_eq_ite (n : ℕ) :
    paritySign n = if Even (decimalSum n) then 1 else -1 := by
  exact neg_one_pow_eq_ite

@[simp] theorem truncatedChar_zero (n : ℕ) : truncatedChar 0 n = 1 := by
  simp only [truncatedChar, pow_zero, Nat.mod_one, parityChar_zero]

theorem truncatedChar_eq (k n : ℕ) (hn : n < 10 ^ k) :
    truncatedChar k n = parityChar n := by
  simp only [truncatedChar, Nat.mod_eq_of_lt hn]

@[simp] theorem norm_truncatedChar (k n : ℕ) : ‖truncatedChar k n‖ = 1 := by
  exact norm_parityChar _

theorem truncatedChar_periodic (k : ℕ) : Function.Periodic (truncatedChar k) (10 ^ k) := by
  intro n
  simp [truncatedChar]

/-- Higher digits cancel whenever no boundary of a decimal block is crossed. -/
theorem carry_cancellation (k a b : ℕ) (h : a / 10 ^ k = b / 10 ^ k) :
    parityChar a * parityChar b = truncatedChar k a * truncatedChar k b := by
  rw [parityChar_split k a, parityChar_split k b, h]
  calc
    truncatedChar k a * parityChar (b / 10 ^ k) *
        (truncatedChar k b * parityChar (b / 10 ^ k)) =
      (truncatedChar k a * truncatedChar k b) *
        (parityChar (b / 10 ^ k) * parityChar (b / 10 ^ k)) := by ring
    _ = _ := by rw [parityChar_mul_self, mul_one]

theorem quotient_add_of_no_carry (k a h : ℕ) (hh : a % 10 ^ k + h < 10 ^ k) :
    (a + h) / 10 ^ k = a / 10 ^ k := by
  have hlt : h < 10 ^ k := by omega
  have hm : a % 10 ^ k + h % 10 ^ k < 10 ^ k := by
    simpa only [Nat.mod_eq_of_lt hlt] using hh
  rw [Nat.add_div_eq_of_add_mod_lt hm, Nat.div_eq_of_lt hlt, add_zero]

theorem carry_cancellation_add (k a h : ℕ) (hh : a % 10 ^ k + h < 10 ^ k) :
    parityChar (a + h) * parityChar a =
      truncatedChar k (a + h) * truncatedChar k a := by
  exact carry_cancellation k (a + h) a (quotient_add_of_no_carry k a h hh)

theorem carry_cancellation_mul (k m n h : ℕ)
    (hh : (m * n) % 10 ^ k + m * h < 10 ^ k) :
    parityChar (m * (n + h)) * parityChar (m * n) =
      truncatedChar k (m * (n + h)) * truncatedChar k (m * n) := by
  simpa only [Nat.mul_add] using carry_cancellation_add k (m * n) (m * h) hh

def evenPrimeCount (n : ℕ) : ℕ :=
  ((range (n + 1)).filter (fun p => p.Prime ∧ Even (decimalSum p))).card

def signedPrimeSum (n : ℕ) : ℝ := ∑ p ∈ n.primesLE, paritySign p

theorem evenPrimeCount_eq (n : ℕ) :
    evenPrimeCount n = (n.primesLE.filter (fun p => Even (decimalSum p))).card := by
  simp only [evenPrimeCount, Nat.primesLE_eq_filter_range, Finset.filter_filter]

theorem signedPrimeSum_eq (n : ℕ) :
    signedPrimeSum n = 2 * (evenPrimeCount n : ℝ) - n.primeCounting := by
  classical
  have h (p : ℕ) :
      paritySign p = 2 * (if Even (decimalSum p) then (1 : ℝ) else 0) - 1 := by
    rw [paritySign_eq_ite]
    split_ifs <;> norm_num
  simp only [signedPrimeSum, h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_boole, Finset.sum_const, nsmul_eq_mul, mul_one,
    Nat.primesLE_card_eq_primeCounting, ← evenPrimeCount_eq]

theorem primeCounting_pos (n : ℕ) (hn : 2 ≤ n) : 0 < n.primeCounting := by
  have hz : n.primeCounting ≠ 0 := by
    intro h
    have := Nat.primeCounting_eq_zero_iff.mp h
    omega
  exact Nat.pos_of_ne_zero hz

theorem density_identity (n : ℕ) (hn : 2 ≤ n) :
    (evenPrimeCount n : ℝ) / n.primeCounting =
      (1 + signedPrimeSum n / n.primeCounting) / 2 := by
  have hp : (n.primeCounting : ℝ) ≠ 0 := by
    exact_mod_cast (primeCounting_pos n hn).ne'
  rw [signedPrimeSum_eq]
  field_simp
  ring

/-- The exact final counting bridge.  Its hypothesis remains to be proved. -/
theorem density_of_signed_cancellation
    (h : Tendsto (fun n : ℕ => signedPrimeSum n / n.primeCounting) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (evenPrimeCount n : ℝ) / n.primeCounting)
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have h' : Tendsto (fun n : ℕ => (1 + signedPrimeSum n / n.primeCounting) / 2)
      atTop (𝓝 ((1 + 0) / 2 : ℝ)) :=
    (tendsto_const_nhds.add h).div_const (2 : ℝ)
  simp only [add_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (density_identity n hn).symm

theorem sum_blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (q m : ℕ) :
    (∑ n ∈ range (q * m), f n) =
      ∑ a ∈ range m, ∑ d ∈ range q, f (q * a + d) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

def blockPolynomial (k : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ range (10 ^ k), parityChar n * z ^ n

theorem blockPolynomial_zero (z : ℂ) : blockPolynomial 0 z = 1 := by
  simp [blockPolynomial]

theorem blockPolynomial_succ (k : ℕ) (z : ℂ) :
    blockPolynomial (k + 1) z =
      (∑ d ∈ range 10, (-1 : ℂ) ^ d * z ^ d) * blockPolynomial k (z ^ 10) := by
  unfold blockPolynomial
  rw [pow_succ', sum_blocks]
  have h (a d : ℕ) (hd : d ∈ range 10) :
      parityChar (10 * a + d) * z ^ (10 * a + d) =
        ((-1 : ℂ) ^ d * z ^ d) * (parityChar a * (z ^ 10) ^ a) := by
    rw [Nat.add_comm (10 * a) d, parityChar_append_digit a d (mem_range.mp hd),
      pow_add, pow_mul]
    ring
  simp_rw [Finset.sum_congr rfl (fun d hd => h _ d hd), ← Finset.sum_mul,
    ← Finset.mul_sum]

theorem blockPolynomial_product (k : ℕ) (z : ℂ) :
    blockPolynomial k z =
      ∏ j ∈ range k, (∑ d ∈ range 10, (-1 : ℂ) ^ d * (z ^ (10 ^ j)) ^ d) := by
  induction k generalizing z with
  | zero => simp [blockPolynomial_zero]
  | succ k ih =>
    rw [blockPolynomial_succ, ih, Finset.prod_range_succ']
    simp only [pow_zero, pow_one]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [← pow_mul, ← pow_succ']

theorem blockPolynomial_norm_le (k : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖blockPolynomial k z‖ ≤ (10 : ℝ) ^ k := by
  calc
    ‖blockPolynomial k z‖ ≤ ∑ n ∈ range (10 ^ k), ‖parityChar n * z ^ n‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ range (10 ^ k), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul, norm_parityChar, one_mul, norm_pow]
      exact pow_le_one₀ (norm_nonneg z) hz
    _ = (10 : ℝ) ^ k := by simp

end P259


/- Spectral -/

open scoped BigOperators

namespace P259

/-- The signed one-digit polynomial for decimal digit-sum parity. -/
def digitMask (z : ℂ) : ℂ :=
  ∑ d ∈ Finset.range 10, (-1 : ℂ) ^ d * z ^ d

lemma continuous_digitMask : Continuous digitMask := by
  unfold digitMask
  fun_prop

lemma norm_digitMask_le_ten {z : ℂ} (hz : ‖z‖ = 1) :
    ‖digitMask z‖ ≤ 10 := by
  calc
    ‖digitMask z‖ ≤ ∑ d ∈ Finset.range 10, ‖(-1 : ℂ) ^ d * z ^ d‖ :=
      norm_sum_le _ _
    _ = 10 := by simp [norm_mul, norm_pow, hz]

lemma digitMask_first_two (z : ℂ) :
    digitMask z = (1 - z) +
      ∑ d ∈ Finset.range 8, (-1 : ℂ) ^ (2 + d) * z ^ (2 + d) := by
  unfold digitMask
  rw [show 10 = 2 + 8 by decide, Finset.sum_range_add]
  congr 1
  simp [Finset.sum_range_succ, sub_eq_add_neg]

lemma norm_digitMask_le_first_two {z : ℂ} (hz : ‖z‖ = 1) :
    ‖digitMask z‖ ≤ ‖(1 : ℂ) - z‖ + 8 := by
  rw [digitMask_first_two]
  calc
    ‖(1 - z) + ∑ d ∈ Finset.range 8, (-1 : ℂ) ^ (2 + d) * z ^ (2 + d)‖
        ≤ ‖(1 : ℂ) - z‖ +
          ‖∑ d ∈ Finset.range 8, (-1 : ℂ) ^ (2 + d) * z ^ (2 + d)‖ :=
      norm_add_le _ _
    _ ≤ ‖(1 : ℂ) - z‖ +
          ∑ d ∈ Finset.range 8, ‖(-1 : ℂ) ^ (2 + d) * z ^ (2 + d)‖ := by
      exact add_le_add le_rfl
        (norm_sum_le (Finset.range 8)
          (fun d => (-1 : ℂ) ^ (2 + d) * z ^ (2 + d)))
    _ = ‖(1 : ℂ) - z‖ + 8 := by simp [norm_mul, norm_pow, hz]

set_option maxHeartbeats 1000000 in
/-- Equality in the elementary ten-term bound forces the unique aligned phase. -/
lemma eq_neg_one_of_norm_digitMask_eq_ten {z : ℂ} (hz : ‖z‖ = 1)
    (hmask : ‖digitMask z‖ = 10) : z = -1 := by
  have hsplit := norm_digitMask_le_first_two hz
  have hpair : ‖(1 : ℂ) - z‖ ≤ 2 := by
    calc
      ‖(1 : ℂ) - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ = 2 := by norm_num [hz]
  have hpair_eq : ‖(1 : ℂ) - z‖ = 2 := by
    linarith only [hsplit, hmask, hpair]
  have hn := Complex.sq_norm z
  have hp := Complex.sq_norm ((1 : ℂ) - z)
  rw [hz] at hn
  rw [hpair_eq] at hp
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re,
    Complex.sub_im, Complex.one_im] at hn hp
  have hre : z.re = -1 := by nlinarith only [hn, hp]
  have him : z.im = 0 := by nlinarith only [hn, hre, sq_nonneg z.im]
  apply Complex.ext
  · simpa using hre
  · simpa using him

lemma digitMask_one : digitMask 1 = 0 := by
  norm_num [digitMask, Finset.sum_range_succ]

set_option maxHeartbeats 1000000 in
/-- Two successive decimal positions cannot both attain their trivial maximum. -/
lemma norm_digitMask_pair_lt {z : ℂ} (hz : ‖z‖ = 1) :
    ‖digitMask z * digitMask (z ^ 10)‖ < 100 := by
  have hz10 : ‖z ^ 10‖ = 1 := by simp [norm_pow, hz]
  have ha := norm_digitMask_le_ten hz
  have hb := norm_digitMask_le_ten hz10
  by_contra h
  have hlo : 100 ≤ ‖digitMask z‖ * ‖digitMask (z ^ 10)‖ := by
    simpa only [norm_mul] using (le_of_not_gt h)
  have hupper : ‖digitMask z‖ * ‖digitMask (z ^ 10)‖ ≤ ‖digitMask z‖ * 10 :=
    mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  have heq : ‖digitMask z‖ = 10 := by nlinarith only [ha, hlo, hupper]
  have he := eq_neg_one_of_norm_digitMask_eq_ten hz heq
  subst z
  norm_num [digitMask_one] at hlo

/-- A uniform two-digit contraction. No numerical approximation is used. -/
lemma exists_digitMask_pair_bound :
    ∃ C : ℝ, 0 < C ∧ C < 100 ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖digitMask z * digitMask (z ^ 10)‖ ≤ C := by
  let f : ℂ → ℝ := fun z => ‖digitMask z * digitMask (z ^ 10)‖
  have hf : Continuous f := by
    exact (continuous_digitMask.mul
      (continuous_digitMask.comp (continuous_id.pow 10))).norm
  have hnonempty : (Metric.sphere (0 : ℂ) 1).Nonempty := by
    exact ⟨1, by simp⟩
  obtain ⟨z, hz, hmax⟩ :=
    (isCompact_sphere (0 : ℂ) (1 : ℝ)).exists_isMaxOn hnonempty hf.continuousOn
  have hz' : ‖z‖ = 1 := by simpa using hz
  have hlt : f z < 100 := norm_digitMask_pair_lt hz'
  have hnonneg : 0 ≤ f z := norm_nonneg _
  refine ⟨(f z + 100) / 2, by linarith, by linarith, ?_⟩
  intro w hw
  have hle : f w ≤ f z := (isMaxOn_iff.mp hmax) w (by simpa using hw)
  change f w ≤ (f z + 100) / 2
  linarith

set_option maxHeartbeats 1000000 in
/-- The finite-dimensional inequality used for the one-digit Fourier L1 bound.
One Fourier coordinate of size at least six improves the trivial Cauchy bound. -/
lemma sum_le_thirty_of_sum_sq (a : Fin 10 → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i ^ 2 = 100) (hi : ∃ i, 6 ≤ a i) :
    ∑ i, a i ≤ 30 := by
  obtain ⟨i, hi⟩ := hi
  let s : Finset (Fin 10) := Finset.univ.erase i
  have hc : s.card = 9 := by simp [s]
  have hsq : (∑ j ∈ s, a j ^ 2) + a i ^ 2 = 100 := by
    rw [← hs]
    exact Finset.sum_erase_add Finset.univ (fun j => a j ^ 2) (Finset.mem_univ i)
  have hsum : (∑ j ∈ s, a j) + a i = ∑ j, a j :=
    Finset.sum_erase_add Finset.univ a (Finset.mem_univ i)
  have ht : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg (fun j _ => ha j)
  have hspos : 0 ≤ ∑ j ∈ s, a j ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg (a j))
  have hai : a i ≤ 10 := by nlinarith only [hsq, hspos, ha i]
  have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := a)
  rw [hc] at hcs
  norm_num only [Nat.cast_ofNat] at hcs
  have hmul : 0 ≤ a i * (a i - 6) :=
    mul_nonneg (ha i) (sub_nonneg.mpr hi)
  have hbound : (∑ j ∈ s, a j) ^ 2 ≤ (30 - a i) ^ 2 := by
    nlinarith only [hcs, hsq, hmul]
  have hright : 0 ≤ 30 - a i := by linarith only [hai]
  have htail : ∑ j ∈ s, a j ≤ 30 - a i :=
    (sq_le_sq₀ ht hright).mp hbound
  linarith only [htail, hsum]

set_option maxHeartbeats 1000000 in
/-- A slightly weaker contraction needs only a quadratic lower bound for cosine. -/
lemma sum_le_thirty_one_of_sum_sq (a : Fin 10 → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i ^ 2 = 100) (hi : ∃ i, (11 / 2 : ℝ) ≤ a i) :
    ∑ i, a i ≤ 31 := by
  obtain ⟨i, hi⟩ := hi
  let s : Finset (Fin 10) := Finset.univ.erase i
  have hc : s.card = 9 := by simp [s]
  have hsq : (∑ j ∈ s, a j ^ 2) + a i ^ 2 = 100 := by
    rw [← hs]
    exact Finset.sum_erase_add Finset.univ (fun j => a j ^ 2) (Finset.mem_univ i)
  have hsum : (∑ j ∈ s, a j) + a i = ∑ j, a j :=
    Finset.sum_erase_add Finset.univ a (Finset.mem_univ i)
  have ht : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg (fun j _ => ha j)
  have hspos : 0 ≤ ∑ j ∈ s, a j ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg (a j))
  have hai : a i ≤ 10 := by nlinarith only [hsq, hspos, ha i]
  have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := a)
  rw [hc] at hcs
  norm_num only [Nat.cast_ofNat] at hcs
  have hmul : 0 ≤ (a i - 11 / 2) * (10 * a i - 7) :=
    mul_nonneg (sub_nonneg.mpr hi) (by linarith only [hi])
  have hbound : (∑ j ∈ s, a j) ^ 2 ≤ (31 - a i) ^ 2 := by
    nlinarith only [hcs, hsq, hmul]
  have hright : 0 ≤ 31 - a i := by linarith only [hai]
  have htail : ∑ j ∈ s, a j ≤ 31 - a i :=
    (sq_le_sq₀ ht hright).mp hbound
  linarith only [htail, hsum]

set_option maxHeartbeats 1000000 in
/-- A decimal Fourier sample within half a mesh width of the aligned phase is large.
This is the real part after multiplying the mask by its central unit phase. -/
lemma decimal_cosine_sum_lower {t : ℝ} (ht : |t| ≤ Real.pi / 10) :
    (11 / 2 : ℝ) ≤ ∑ d ∈ Finset.range 10, Real.cos (((d : ℝ) - 9 / 2) * t) := by
  have hpi2 : Real.pi ^ 2 < 10 := by
    have h := (sq_lt_sq₀ Real.pi_pos.le (by norm_num : (0 : ℝ) ≤ 3.15)).2 Real.pi_lt_d2
    norm_num at h
    linarith only [h]
  have ht2 := (sq_le_sq₀ (abs_nonneg t) (by positivity : 0 ≤ Real.pi / 10)).2 ht
  rw [sq_abs] at ht2
  have hquad :
      (∑ d ∈ Finset.range 10, (1 - ((((d : ℝ) - 9 / 2) * t) ^ 2) / 2)) =
        10 - (165 / 4 : ℝ) * t ^ 2 := by
    norm_num [Finset.sum_range_succ]
    ring
  calc
    (11 / 2 : ℝ) ≤ 10 - (165 / 4 : ℝ) * t ^ 2 := by nlinarith only [hpi2, ht2]
    _ = ∑ d ∈ Finset.range 10, (1 - ((((d : ℝ) - 9 / 2) * t) ^ 2) / 2) := hquad.symm
    _ ≤ ∑ d ∈ Finset.range 10, Real.cos (((d : ℝ) - 9 / 2) * t) := by
      exact Finset.sum_le_sum (fun d _ => Real.one_sub_sq_div_two_le_cos)

end P259


/- SpectralExtra -/

open scoped BigOperators

namespace P259


/-- Near the aligned phase, the signs in the decimal mask cancel. -/
lemma digitMask_neg_exp (t : ℝ) :
    digitMask (-Complex.exp ((t : ℂ) * Complex.I)) =
      ∑ d ∈ Finset.range 10, Complex.exp ((d : ℂ) * (t : ℂ) * Complex.I) := by
  unfold digitMask
  apply Finset.sum_congr rfl
  intro d hd
  rw [← mul_pow]
  simp only [neg_mul_neg, one_mul]
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

/-- Centering the ten Fourier phases expresses the real part as ten cosines. -/
lemma centered_digitMask_re (t : ℝ) :
    (Complex.exp (-(9 / 2 : ℂ) * (t : ℂ) * Complex.I) *
      digitMask (-Complex.exp ((t : ℂ) * Complex.I))).re =
      ∑ d ∈ Finset.range 10, Real.cos (((d : ℝ) - 9 / 2) * t) := by
  rw [digitMask_neg_exp, Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Complex.exp_add]
  have he : -(9 / 2 : ℂ) * (t : ℂ) * Complex.I +
      (d : ℂ) * (t : ℂ) * Complex.I =
      ((((d : ℝ) - 9 / 2) * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, Complex.exp_re]
  simp

/-- A Fourier sample within one half of a decimal mesh interval has norm at least 11/2.
The constants follow from the global quadratic lower bound for cosine. -/
lemma norm_digitMask_near_aligned {t : ℝ} (ht : |t| ≤ Real.pi / 10) :
    (11 / 2 : ℝ) ≤ ‖digitMask (-Complex.exp ((t : ℂ) * Complex.I))‖ := by
  have hphase : ‖Complex.exp (-(9 / 2 : ℂ) * (t : ℂ) * Complex.I)‖ = 1 := by
    have he : -(9 / 2 : ℂ) * (t : ℂ) * Complex.I =
        (((-9 / 2 : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [he, Complex.norm_exp_ofReal_mul_I]
  calc
    (11 / 2 : ℝ) ≤ ∑ d ∈ Finset.range 10,
        Real.cos (((d : ℝ) - 9 / 2) * t) := decimal_cosine_sum_lower ht
    _ = (Complex.exp (-(9 / 2 : ℂ) * (t : ℂ) * Complex.I) *
        digitMask (-Complex.exp ((t : ℂ) * Complex.I))).re :=
      (centered_digitMask_re t).symm
    _ ≤ ‖Complex.exp (-(9 / 2 : ℂ) * (t : ℂ) * Complex.I) *
        digitMask (-Complex.exp ((t : ℂ) * Complex.I))‖ := Complex.re_le_norm _
    _ = ‖digitMask (-Complex.exp ((t : ℂ) * Complex.I))‖ := by
      rw [norm_mul, hphase, one_mul]

/-- The strict two-position contraction propagates through every even-length block. -/
lemma norm_blockPolynomial_even_le (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ z : ℂ, ‖z‖ = 1 → ‖digitMask z * digitMask (z ^ 10)‖ ≤ C)
    (k : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖blockPolynomial (2 * k) z‖ ≤ C ^ k := by
  induction k generalizing z with
  | zero => simp [blockPolynomial_zero]
  | succ k ih =>
    have hz' : ‖(z ^ 10) ^ 10‖ = 1 := by simp [norm_pow, hz]
    have hrec : blockPolynomial (2 * (k + 1)) z =
        (digitMask z * digitMask (z ^ 10)) *
          blockPolynomial (2 * k) ((z ^ 10) ^ 10) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
        blockPolynomial_succ, blockPolynomial_succ]
      change digitMask z * (digitMask (z ^ 10) *
        blockPolynomial (2 * k) ((z ^ 10) ^ 10)) = _
      exact (mul_assoc _ _ _).symm
    calc
      ‖blockPolynomial (2 * (k + 1)) z‖ =
          ‖digitMask z * digitMask (z ^ 10)‖ *
            ‖blockPolynomial (2 * k) ((z ^ 10) ^ 10)‖ := by
        rw [hrec, norm_mul]
      _ ≤ C * C ^ k :=
        mul_le_mul (hC z hz) (ih _ hz') (norm_nonneg _) hC0
      _ = C ^ (k + 1) := (pow_succ' _ _).symm

/-- An odd-length block has just one unpaired decimal position. -/
lemma norm_blockPolynomial_odd_le (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ z : ℂ, ‖z‖ = 1 → ‖digitMask z * digitMask (z ^ 10)‖ ≤ C)
    (k : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖blockPolynomial (2 * k + 1) z‖ ≤ 10 * C ^ k := by
  have hz' : ‖z ^ 10‖ = 1 := by simp [norm_pow, hz]
  rw [blockPolynomial_succ]
  change ‖digitMask z * blockPolynomial (2 * k) (z ^ 10)‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (norm_digitMask_le_ten hz)
    (norm_blockPolynomial_even_le C hC0 hC k (z ^ 10) hz')
    (norm_nonneg _) (by norm_num)

lemma exists_blockPolynomial_geometric_bound :
    ∃ C : ℝ, 0 < C ∧ C < 100 ∧
      ∀ (k : ℕ) (z : ℂ), ‖z‖ = 1 →
        ‖blockPolynomial (2 * k) z‖ ≤ C ^ k ∧
        ‖blockPolynomial (2 * k + 1) z‖ ≤ 10 * C ^ k := by
  obtain ⟨C, hC0, hC100, hC⟩ := exists_digitMask_pair_bound
  refine ⟨C, hC0, hC100, ?_⟩
  intro k z hz
  exact ⟨norm_blockPolynomial_even_le C hC0.le hC k z hz,
    norm_blockPolynomial_odd_le C hC0.le hC k z hz⟩

end P259


/- DFT -/

open scoped BigOperators ComplexConjugate

namespace P259

/-- The finite Fourier matrix is symmetric for the bilinear, unconjugated pairing. -/
lemma dft_bilinear_symmetry {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) :
    (∑ k, ZMod.dft f k * g k) = ∑ j, f j * ZMod.dft g j := by
  simp only [ZMod.dft_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_comm k j]
  ring

/-- Conjugation reverses the sign of the Fourier variable. -/
lemma dft_conj {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (fun j => conj (f j)) k = conj (ZMod.dft f (-k)) := by
  simp only [ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, mul_neg, neg_neg]
  apply Finset.sum_congr rfl
  intro j hj
  rw [AddChar.map_neg_eq_conj]

/-- Parseval's identity in a form which avoids real-valued norms until the final step. -/
lemma dft_parseval_complex {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    (∑ k, ZMod.dft f k * conj (ZMod.dft f k)) =
      (N : ℂ) * ∑ j, f j * conj (f j) := by
  rw [dft_bilinear_symmetry]
  simp_rw [dft_conj]
  rw [ZMod.dft_dft]
  simp only [neg_neg, smul_eq_mul, map_mul, map_natCast]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The unnormalized discrete Fourier transform multiplies squared L2 mass by its size. -/
lemma dft_parseval {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    (∑ k, ‖ZMod.dft f k‖ ^ 2) = (N : ℝ) * ∑ j, ‖f j‖ ^ 2 := by
  have h := dft_parseval_complex f
  simp only [Complex.mul_conj] at h
  have hreal := congrArg Complex.re h
  simpa only [Complex.re_sum, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, Complex.ofReal_re, zero_mul, sub_zero,
    Complex.normSq_eq_norm_sq] using hreal

/-- In particular, a unit-modulus sequence has total unnormalized Fourier mass N squared. -/
lemma dft_parseval_of_norm_one {N : ℕ} [NeZero N] (f : ZMod N → ℂ)
    (hf : ∀ j, ‖f j‖ = 1) :
    (∑ k, ‖ZMod.dft f k‖ ^ 2) = (N : ℝ) ^ 2 := by
  rw [dft_parseval]
  simp [hf, ZMod.card, pow_two]

end P259


/- Fourier -/

open scoped BigOperators ComplexConjugate

namespace P259

lemma sum_zmod_val {R : Type*} [AddCommMonoid R] (N : ℕ) [NeZero N]
    (f : ℕ → R) : (∑ a : ZMod N, f a.val) = ∑ a ∈ Finset.range N, f a := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ N => exact Fin.sum_univ_eq_sum_range f (N + 1)

lemma sum_zmod_cast {R : Type*} [AddCommMonoid R] (N : ℕ) [NeZero N]
    (f : ZMod N → R) : (∑ a : ZMod N, f a) = ∑ a ∈ Finset.range N, f a := by
  simpa only [ZMod.natCast_zmod_val] using sum_zmod_val N (fun a => f (a : ZMod N))

noncomputable def normalizedDFT {N : ℕ} [NeZero N]
    (f : ZMod N → ℂ) (a : ZMod N) : ℂ := (N : ℂ)⁻¹ * ZMod.dft f a

lemma normalizedDFT_inversion {N : ℕ} [NeZero N]
    (f : ZMod N → ℂ) (n : ZMod N) :
    f n = ∑ a : ZMod N, normalizedDFT f a * ZMod.stdAddChar (a * n) := by
  have h := congrFun (ZMod.dft.symm_apply_apply f) n
  rw [ZMod.invDFT_apply] at h
  rw [← h]
  simp only [smul_eq_mul, normalizedDFT, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  ring

lemma normalizedDFT_parseval {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    (∑ a : ZMod N, ‖normalizedDFT f a‖ ^ 2) =
      (N : ℝ)⁻¹ * ∑ n : ZMod N, ‖f n‖ ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [normalizedDFT, norm_mul, norm_inv, Complex.norm_natCast, mul_pow,
    ← Finset.mul_sum, dft_parseval]
  field_simp

lemma normalizedDFT_parseval_of_norm_one {N : ℕ} [NeZero N]
    (f : ZMod N → ℂ) (hf : ∀ n, ‖f n‖ = 1) :
    (∑ a : ZMod N, ‖normalizedDFT f a‖ ^ 2) = 1 := by
  rw [normalizedDFT_parseval]
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp [hf, ZMod.card, hN]

lemma norm_stdAddChar {N : ℕ} [NeZero N] (a : ZMod N) :
    ‖ZMod.stdAddChar a‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

lemma stdAddChar_nat_mul {N : ℕ} [NeZero N] (n : ℕ) (a : ZMod N) :
    ZMod.stdAddChar ((n : ZMod N) * a) = (ZMod.stdAddChar a) ^ n := by
  simpa only [nsmul_eq_mul] using (ZMod.stdAddChar (N := N)).map_nsmul_eq_pow n a

noncomputable def decimalRoot (k : ℕ) (a : ℤ) : ℂ :=
  ZMod.stdAddChar (-a : ZMod (10 ^ k))

noncomputable def decimalFourier (k : ℕ) (a : ℤ) : ℂ :=
  normalizedDFT (fun n : ZMod (10 ^ k) => parityChar n.val) (a : ZMod (10 ^ k))

@[simp] lemma norm_decimalRoot (k : ℕ) (a : ℤ) : ‖decimalRoot k a‖ = 1 :=
  norm_stdAddChar _

lemma decimalRoot_eq_exp (k : ℕ) (a : ℤ) :
    decimalRoot k a = Complex.exp (2 * Real.pi * Complex.I * (-a) / (10 : ℂ) ^ k) := by
  unfold decimalRoot
  rw [← Int.cast_neg, ZMod.stdAddChar_coe]
  push_cast
  rfl

lemma decimalRoot_succ_pow (k : ℕ) (a : ℤ) :
    decimalRoot (k + 1) a ^ 10 = decimalRoot k a := by
  rw [decimalRoot_eq_exp, decimalRoot_eq_exp, ← Complex.exp_nat_mul]
  congr 1
  rw [pow_succ]
  field_simp
  push_cast
  ring

lemma decimalFourier_eq_blockPolynomial (k : ℕ) (a : ℤ) :
    decimalFourier k a = ((10 : ℂ) ^ k)⁻¹ * blockPolynomial k (decimalRoot k a) := by
  unfold decimalFourier normalizedDFT
  rw [ZMod.dft_apply, sum_zmod_cast (10 ^ k)]
  push_cast
  congr 1
  unfold blockPolynomial
  apply Finset.sum_congr rfl
  intro n hn
  have hval : (n : ZMod (10 ^ k)).val = n :=
    ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)
  simp only [smul_eq_mul, hval]
  rw [show -((n : ZMod (10 ^ k)) * a) = (n : ZMod (10 ^ k)) * (-a) by ring,
    stdAddChar_nat_mul]
  exact mul_comm _ _

lemma decimalFourier_succ (k : ℕ) (a : ℤ) :
    decimalFourier (k + 1) a =
      (digitMask (decimalRoot (k + 1) a) / 10) * decimalFourier k a := by
  rw [decimalFourier_eq_blockPolynomial, blockPolynomial_succ, decimalRoot_succ_pow,
    decimalFourier_eq_blockPolynomial]
  change ((10 : ℂ) ^ (k + 1))⁻¹ *
    (digitMask (decimalRoot (k + 1) a) * blockPolynomial k (decimalRoot k a)) = _
  rw [pow_succ]
  field_simp

@[simp] lemma decimalFourier_zero (a : ℤ) : decimalFourier 0 a = 1 := by
  rw [decimalFourier_eq_blockPolynomial, blockPolynomial_zero]
  norm_num

lemma decimalRoot_periodic (k : ℕ) (a t : ℤ) :
    decimalRoot k (a + t * (10 : ℤ) ^ k) = decimalRoot k a := by
  unfold decimalRoot
  congr 1
  have h : ((10 : ℤ) ^ k : ZMod (10 ^ k)) = 0 := by
    exact_mod_cast ZMod.natCast_self (10 ^ k)
  push_cast
  push_cast at h
  rw [h]
  ring

lemma decimalFourier_periodic (k : ℕ) (a t : ℤ) :
    decimalFourier k (a + t * (10 : ℤ) ^ k) = decimalFourier k a := by
  simp only [decimalFourier_eq_blockPolynomial, decimalRoot_periodic]

lemma decimalFourier_mod (k : ℕ) (a : ℤ) :
    decimalFourier k (a % (10 : ℤ) ^ k) = decimalFourier k a := by
  have h := decimalFourier_periodic k (a % (10 : ℤ) ^ k) (a / (10 : ℤ) ^ k)
  rw [Int.emod_add_ediv_mul] at h
  exact h.symm

lemma norm_decimalFourier_le_one (k : ℕ) (a : ℤ) : ‖decimalFourier k a‖ ≤ 1 := by
  have hp : (0 : ℝ) < 10 ^ k := by positivity
  rw [decimalFourier_eq_blockPolynomial, norm_mul, norm_inv, norm_pow]
  norm_num only [Complex.norm_ofNat]
  calc
    ((10 : ℝ) ^ k)⁻¹ * ‖blockPolynomial k (decimalRoot k a)‖ ≤
        ((10 : ℝ) ^ k)⁻¹ * (10 : ℝ) ^ k := by
      exact mul_le_mul_of_nonneg_left
        (blockPolynomial_norm_le k _ (norm_decimalRoot k a).le) (inv_nonneg.mpr hp.le)
    _ = 1 := inv_mul_cancel₀ hp.ne'

@[simp] lemma decimalFourier_at_zero (k : ℕ) : decimalFourier (k + 1) 0 = 0 := by
  rw [decimalFourier_succ]
  have h : decimalRoot (k + 1) 0 = 1 := by simp [decimalRoot]
  rw [h, digitMask_one]
  simp

lemma decimalFourier_parseval (k : ℕ) :
    (∑ a ∈ Finset.range (10 ^ k), ‖decimalFourier k a‖ ^ 2) = 1 := by
  have h := normalizedDFT_parseval_of_norm_one
    (fun n : ZMod (10 ^ k) => parityChar n.val) (fun n => norm_parityChar n.val)
  rw [sum_zmod_cast] at h
  simpa only [decimalFourier, Int.cast_natCast] using h

lemma decimalFourier_inversion (k n : ℕ) :
    truncatedChar k n = ∑ a ∈ Finset.range (10 ^ k),
      decimalFourier k a * ZMod.stdAddChar ((a : ZMod (10 ^ k)) * (n : ZMod (10 ^ k))) := by
  have h := normalizedDFT_inversion (fun n : ZMod (10 ^ k) => parityChar n.val)
    (n : ZMod (10 ^ k))
  rw [sum_zmod_cast] at h
  simpa only [decimalFourier, Int.cast_natCast, truncatedChar, ZMod.val_natCast] using h

end P259


/- Sampling -/

open scoped BigOperators ComplexConjugate

namespace P259

/-- Sampling the decimal digit polynomial on a translated root grid. -/
noncomputable def digitSample (R : ℕ) [NeZero R] (z : ℂ) (k : ZMod R) : ℂ :=
  digitMask (z * ZMod.stdAddChar (-k))

lemma stdAddChar_neg_nat_mul {R : ℕ} [NeZero R] (d : ℕ) (k : ZMod R) :
    ZMod.stdAddChar (-((d : ZMod R) * k)) = (ZMod.stdAddChar (-k)) ^ d := by
  rw [← AddChar.map_nsmul_eq_pow]
  congr 1
  simp [nsmul_eq_mul, mul_neg]

/-- The ten-point discrete transform is exactly the translated mask sample. -/
lemma dft_digitSample (z : ℂ) (k : ZMod 10) :
    ZMod.dft (fun j : ZMod 10 => (-1 : ℂ) ^ j.val * z ^ j.val) k =
      digitSample 10 z k := by
  rw [ZMod.dft_apply]
  simp only [smul_eq_mul]
  calc
    (∑ j : ZMod 10, ZMod.stdAddChar (-(j * k)) *
        ((-1 : ℂ) ^ j.val * z ^ j.val)) =
      ∑ j : ZMod 10, (-1 : ℂ) ^ j.val *
        (z * ZMod.stdAddChar (-k)) ^ j.val := by
      apply Finset.sum_congr rfl
      intro j hj
      have hc := stdAddChar_neg_nat_mul j.val k
      rw [ZMod.natCast_zmod_val] at hc
      rw [hc, mul_pow]
      ring
    _ = digitSample 10 z k := by
      exact sum_zmod_val 10
        (fun d => (-1 : ℂ) ^ d * (z * ZMod.stdAddChar (-k)) ^ d)

lemma digitSample_parseval (z : ℂ) (hz : ‖z‖ = 1) :
    (∑ k : ZMod 10, ‖digitSample 10 z k‖ ^ 2) = 100 := by
  have h := dft_parseval_of_norm_one
    (fun j : ZMod 10 => (-1 : ℂ) ^ j.val * z ^ j.val)
    (by intro j; simp [norm_mul, norm_pow, hz])
  simp_rw [dft_digitSample] at h
  norm_num at h
  exact h

/-- Integer representatives let phase selection avoid a separate periodicity argument. -/
lemma digitSample_exp (θ : ℝ) (a : ℤ) :
    digitSample 10 (Complex.exp ((θ : ℂ) * Complex.I)) (a : ZMod 10) =
      digitMask (Complex.exp (((θ - Real.pi * a / 5 : ℝ) : ℂ) * Complex.I)) := by
  unfold digitSample
  rw [show -(a : ZMod 10) = ((-a : ℤ) : ZMod 10) by simp,
    ZMod.stdAddChar_coe, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma exists_digitSample_large (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ k : ZMod 10, (11 / 2 : ℝ) ≤ ‖digitSample 10 z k‖ := by
  obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff z).mp hz
  let x : ℝ := 5 * θ / Real.pi - 5
  let a : ℤ := round x
  let t : ℝ := (Real.pi / 5) * (x - a)
  have ht : |t| ≤ Real.pi / 10 := by
    calc
      |t| = (Real.pi / 5) * |x - a| := by
        dsimp [t]
        rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 5)]
      _ ≤ (Real.pi / 5) * (1 / 2) :=
        mul_le_mul_of_nonneg_left (abs_sub_round x) (by positivity)
      _ = Real.pi / 10 := by ring
  have he : θ - Real.pi * (a : ℝ) / 5 = Real.pi + t := by
    dsimp [t, x]
    field_simp
    ring
  refine ⟨(a : ZMod 10), ?_⟩
  rw [digitSample_exp, he]
  have hexp : Complex.exp (((Real.pi + t : ℝ) : ℂ) * Complex.I) =
      -Complex.exp ((t : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [hexp]
  exact norm_digitMask_near_aligned ht

/-- A strict decimal L1 contraction, uniform over the continuous phase. -/
lemma sum_norm_digitSample_ten_le (z : ℂ) (hz : ‖z‖ = 1) :
    (∑ k : ZMod 10, ‖digitSample 10 z k‖) ≤ 31 := by
  obtain ⟨k, hk⟩ := exists_digitSample_large z hz
  exact sum_le_thirty_one_of_sum_sq
    (fun k : Fin 10 => ‖digitSample 10 z k‖) (fun k => norm_nonneg _)
    (digitSample_parseval z hz) ⟨k, hk⟩


/-- The ordinary finite geometric polynomial. -/
def geomMask (N : ℕ) (z : ℂ) : ℂ := ∑ d ∈ Finset.range N, z ^ d

lemma digitMask_eq_geomMask (z : ℂ) : digitMask z = geomMask 10 (-z) := by
  unfold digitMask geomMask
  apply Finset.sum_congr rfl
  intro d hd
  rw [← mul_pow]
  simp

lemma norm_geomMask_le (N : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖geomMask N z‖ ≤ N := by
  calc
    ‖geomMask N z‖ ≤ ∑ d ∈ Finset.range N, ‖z ^ d‖ := norm_sum_le _ _
    _ = N := by simp [norm_pow, hz]

lemma geomMask_factor (A R : ℕ) (z : ℂ) :
    geomMask (R * A) z = geomMask A (z ^ R) * geomMask R z := by
  unfold geomMask
  rw [sum_blocks]
  simp_rw [pow_add, pow_mul, ← Finset.mul_sum]
  rw [← Finset.sum_mul]

set_option maxHeartbeats 1000000 in
lemma eq_one_of_norm_geomMask_eq {N : ℕ} (hN : 2 ≤ N) {z : ℂ}
    (hz : ‖z‖ = 1) (heq : ‖geomMask N z‖ = N) : z = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  have hsplit : geomMask (2 + m) z = (1 + z) +
      ∑ d ∈ Finset.range m, z ^ (2 + d) := by
    unfold geomMask
    rw [Finset.sum_range_add]
    simp [Finset.sum_range_succ]
  have htail : ‖∑ d ∈ Finset.range m, z ^ (2 + d)‖ ≤ m := by
    calc
      _ ≤ ∑ d ∈ Finset.range m, ‖z ^ (2 + d)‖ := norm_sum_le _ _
      _ = m := by simp [norm_pow, hz]
  have hpair : ‖(1 : ℂ) + z‖ ≤ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ = 2 := by simp [hz]; norm_num
  have hbound := norm_add_le (1 + z) (∑ d ∈ Finset.range m, z ^ (2 + d))
  rw [← hsplit, heq] at hbound
  push_cast at hbound
  have hp : ‖(1 : ℂ) + z‖ = 2 := by linarith
  have hn := Complex.sq_norm z
  have hnp := Complex.sq_norm ((1 : ℂ) + z)
  rw [hz] at hn
  rw [hp] at hnp
  simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re,
    Complex.add_im, Complex.one_im] at hn hnp
  have hre : z.re = 1 := by nlinarith only [hn, hnp]
  have him : z.im = 0 := by nlinarith only [hn, hre, sq_nonneg z.im]
  apply Complex.ext
  · simpa using hre
  · simpa using him

lemma stdAddChar_pow_modulus {R : ℕ} [NeZero R] (k : ZMod R) :
    (ZMod.stdAddChar k) ^ R = 1 := by
  rw [← AddChar.map_nsmul_eq_pow]
  simp [nsmul_eq_mul]

lemma dft_geomMask {R : ℕ} [NeZero R] (z : ℂ) (k : ZMod R) :
    ZMod.dft (fun j : ZMod R => z ^ j.val) k =
      geomMask R (z * ZMod.stdAddChar (-k)) := by
  rw [ZMod.dft_apply]
  simp only [smul_eq_mul]
  calc
    (∑ j : ZMod R, ZMod.stdAddChar (-(j * k)) * z ^ j.val) =
      ∑ j : ZMod R, (z * ZMod.stdAddChar (-k)) ^ j.val := by
      apply Finset.sum_congr rfl
      intro j hj
      have hc := stdAddChar_neg_nat_mul j.val k
      rw [ZMod.natCast_zmod_val] at hc
      rw [hc, mul_pow]
      ring
    _ = geomMask R (z * ZMod.stdAddChar (-k)) :=
      sum_zmod_val R (fun d => (z * ZMod.stdAddChar (-k)) ^ d)

lemma geomMask_parseval {R : ℕ} [NeZero R] (z : ℂ) (hz : ‖z‖ = 1) :
    (∑ k : ZMod R, ‖geomMask R (z * ZMod.stdAddChar (-k))‖ ^ 2) = (R : ℝ) ^ 2 := by
  have h := dft_parseval_of_norm_one (fun j : ZMod R => z ^ j.val)
    (by intro j; simp [norm_pow, hz])
  simpa only [dft_geomMask] using h

lemma geomMask_grid_l1_le {R : ℕ} [NeZero R] (z : ℂ) (hz : ‖z‖ = 1) :
    (∑ k : ZMod R, ‖geomMask R (z * ZMod.stdAddChar (-k))‖) ≤
      (R : ℝ) * Real.sqrt R := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun k : ZMod R => ‖geomMask R (z * ZMod.stdAddChar (-k))‖)
  rw [geomMask_parseval z hz] at hcs
  simp only [Finset.card_univ, ZMod.card] at hcs
  have hnonneg : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hr := Real.sq_sqrt hnonneg
  apply (sq_le_sq₀ (Finset.sum_nonneg (by intro k hk; exact norm_nonneg _))
    (mul_nonneg hnonneg (Real.sqrt_nonneg _))).mp
  nlinarith only [hcs, hr]

lemma geomMask_eq_zero_or_eq_nat {R : ℕ} {w : ℂ} (hw : w ^ R = 1) :
    geomMask R w = 0 ∨ geomMask R w = R := by
  by_cases h : w = 1
  · right; simp [h, geomMask]
  · left
    have hg := geom_sum_mul w R
    rw [hw, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr h)

lemma geomMask_grid_l1_eq {R : ℕ} [NeZero R] (z : ℂ) (hz : ‖z‖ = 1)
    (hp : z ^ R = 1) :
    (∑ k : ZMod R, ‖geomMask R (z * ZMod.stdAddChar (-k))‖) = R := by
  have hpoint (k : ZMod R) :
      ‖geomMask R (z * ZMod.stdAddChar (-k))‖ ^ 2 =
        (R : ℝ) * ‖geomMask R (z * ZMod.stdAddChar (-k))‖ := by
    have hw : (z * ZMod.stdAddChar (-k)) ^ R = 1 := by
      rw [mul_pow, hp, stdAddChar_pow_modulus, one_mul]
    rcases geomMask_eq_zero_or_eq_nat hw with h | h <;> rw [h]
    · simp
    · simp [pow_two]
  have hs := geomMask_parseval (R := R) z hz
  simp_rw [hpoint] at hs
  rw [← Finset.mul_sum] at hs
  have hR : (R : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne R)
  apply (mul_left_cancel₀ hR)
  simpa only [pow_two] using hs

/-- A proper factor of the grid size gives a strict L1 improvement over Cauchy. -/
lemma geomMask_grid_l1_lt {A R : ℕ} [NeZero R] (hA : 2 ≤ A) (hR : 2 ≤ R)
    (z : ℂ) (hz : ‖z‖ = 1) :
    (∑ k : ZMod R, ‖geomMask (R * A) (z * ZMod.stdAddChar (-k))‖) <
      ((R * A : ℕ) : ℝ) * Real.sqrt R := by
  have hzR : ‖z ^ R‖ = 1 := by simp [norm_pow, hz]
  have hfactor (k : ZMod R) :
      geomMask (R * A) (z * ZMod.stdAddChar (-k)) =
        geomMask A (z ^ R) * geomMask R (z * ZMod.stdAddChar (-k)) := by
    rw [geomMask_factor, mul_pow, stdAddChar_pow_modulus, mul_one]
  simp_rw [hfactor, norm_mul]
  rw [← Finset.mul_sum]
  have hle := norm_geomMask_le A hzR
  have hs := geomMask_grid_l1_le (R := R) z hz
  have hApos : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hsqrt : (1 : ℝ) < Real.sqrt R := by
    apply (Real.lt_sqrt (by norm_num)).2
    exact_mod_cast (by omega : 1 < R)
  by_cases heq : ‖geomMask A (z ^ R)‖ = A
  · have hp := eq_one_of_norm_geomMask_eq hA hzR heq
    rw [geomMask_grid_l1_eq z hz hp, heq]
    push_cast
    nlinarith only [hsqrt, mul_pos hApos hRpos]
  · have hlt : ‖geomMask A (z ^ R)‖ < A := lt_of_le_of_ne hle heq
    calc
      _ ≤ ‖geomMask A (z ^ R)‖ * ((R : ℝ) * Real.sqrt R) :=
        mul_le_mul_of_nonneg_left hs (norm_nonneg _)
      _ < (A : ℝ) * ((R : ℝ) * Real.sqrt R) :=
        mul_lt_mul_of_pos_right hlt (mul_pos hRpos (Real.sqrt_pos.2 hRpos))
      _ = ((R * A : ℕ) : ℝ) * Real.sqrt R := by push_cast; ring

lemma sum_norm_digitSample_two_lt (z : ℂ) (hz : ‖z‖ = 1) :
    (∑ k : ZMod 2, ‖digitSample 2 z k‖) < 10 * Real.sqrt 2 := by
  have h := geomMask_grid_l1_lt (A := 5) (R := 2) (by decide) (by decide)
    (-z) (by simpa using hz)
  simpa only [digitSample, digitMask_eq_geomMask, neg_mul, Nat.reduceMul,
    Nat.cast_ofNat] using h

lemma sum_norm_digitSample_five_lt (z : ℂ) (hz : ‖z‖ = 1) :
    (∑ k : ZMod 5, ‖digitSample 5 z k‖) < 10 * Real.sqrt 5 := by
  have h := geomMask_grid_l1_lt (A := 2) (R := 5) (by decide) (by decide)
    (-z) (by simpa using hz)
  simpa only [digitSample, digitMask_eq_geomMask, neg_mul, Nat.reduceMul,
    Nat.cast_ofNat] using h

lemma sum_norm_digitSample_ten_lt (z : ℂ) (hz : ‖z‖ = 1) :
    (∑ k : ZMod 10, ‖digitSample 10 z k‖) < 10 * Real.sqrt 10 := by
  have hs := sum_norm_digitSample_ten_le z hz
  have hr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)
  have hp := Real.sqrt_nonneg (10 : ℝ)
  nlinarith only [hs, hr, hp]


lemma neg_sample_pow_ten (z : ℂ) (k : ZMod 10) :
    (-(z * ZMod.stdAddChar (-k))) ^ 10 = z ^ 10 := by
  rw [neg_pow, mul_pow, stdAddChar_pow_modulus]
  norm_num

lemma digitSample_ne_zero_of_pow_ne_one (z : ℂ) (hp : z ^ 10 ≠ 1)
    (k : ZMod 10) : digitSample 10 z k ≠ 0 := by
  intro h
  rw [digitSample, digitMask_eq_geomMask] at h
  have hg := geom_sum_mul (-(z * ZMod.stdAddChar (-k))) 10
  change geomMask 10 (-(z * ZMod.stdAddChar (-k))) *
    (-(z * ZMod.stdAddChar (-k)) - 1) = _ at hg
  rw [h, zero_mul, neg_sample_pow_ten] at hg
  exact hp (sub_eq_zero.mp hg.symm)

lemma digitSample_sq_eq_ten_mul_of_pow_eq_one (z : ℂ) (hp : z ^ 10 = 1)
    (k : ZMod 10) : ‖digitSample 10 z k‖ ^ 2 = 10 * ‖digitSample 10 z k‖ := by
  rw [digitSample, digitMask_eq_geomMask]
  have hw : (-(z * ZMod.stdAddChar (-k))) ^ 10 = 1 := by
    rw [neg_sample_pow_ten, hp]
  rcases geomMask_eq_zero_or_eq_nat hw with h | h <;> rw [h] <;> norm_num

/-- Every proper subset of at least two decimal samples has a strict L1 saving.
No description of that subset as an arithmetic progression is required. -/
lemma digitSample_subset_l1_lt {s : Finset (ZMod 10)}
    (hsmall : 2 ≤ s.card) (hproper : s.card < 10) (z : ℂ) (hz : ‖z‖ = 1) :
    (∑ k ∈ s, ‖digitSample 10 z k‖) < 10 * Real.sqrt s.card := by
  have hnonneg : ∀ k : ZMod 10, (0 : ℝ) ≤ ‖digitSample 10 z k‖ ^ 2 :=
    fun k => sq_nonneg _
  have hmass : (∑ k ∈ s, ‖digitSample 10 z k‖ ^ 2) ≤ 100 := by
    rw [← digitSample_parseval z hz]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (by intro k hk hks; exact hnonneg k)
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast (by omega : 0 < s.card)
  have hsqrt : (1 : ℝ) < Real.sqrt s.card := by
    apply (Real.lt_sqrt (by norm_num)).2
    exact_mod_cast (by omega : 1 < s.card)
  by_cases hp : z ^ 10 = 1
  · simp_rw [digitSample_sq_eq_ten_mul_of_pow_eq_one z hp] at hmass
    rw [← Finset.mul_sum] at hmass
    linarith
  · have hout : ∃ k : ZMod 10, k ∉ s := by
      by_contra h
      push Not at h
      have hs : s = Finset.univ := Finset.eq_univ_iff_forall.mpr h
      simp [hs, ZMod.card] at hproper
    obtain ⟨k, hk⟩ := hout
    have hmasslt : (∑ k ∈ s, ‖digitSample 10 z k‖ ^ 2) < 100 := by
      rw [← digitSample_parseval z hz]
      apply Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ k) hk
      · exact sq_pos_of_pos (norm_pos_iff.mpr (digitSample_ne_zero_of_pow_ne_one z hp k))
      · intro j hj hjs; exact hnonneg j
    have hcs := sq_sum_le_card_mul_sum_sq (s := s)
      (f := fun k : ZMod 10 => ‖digitSample 10 z k‖)
    have hbound := lt_of_le_of_lt hcs (mul_lt_mul_of_pos_left hmasslt hcard)
    have hsqr : (10 * Real.sqrt (s.card : ℝ)) ^ 2 = 100 * s.card := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    apply (sq_lt_sq₀ (Finset.sum_nonneg (by intro j hj; exact norm_nonneg _))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mp
    rw [hsqr]
    nlinarith only [hbound]

lemma digitSample_subset_l1_lt_of_two_le {s : Finset (ZMod 10)}
    (hsmall : 2 ≤ s.card) (z : ℂ) (hz : ‖z‖ = 1) :
    (∑ k ∈ s, ‖digitSample 10 z k‖) < 10 * Real.sqrt s.card := by
  by_cases hproper : s.card < 10
  · exact digitSample_subset_l1_lt hsmall hproper z hz
  · have hc : s.card = 10 := by
      have := s.card_le_univ
      rw [ZMod.card] at this
      omega
    have hs : s = Finset.univ := s.eq_univ_of_card (by simpa [ZMod.card] using hc)
    rw [hs]
    simpa only [Finset.card_univ, ZMod.card, Nat.cast_ofNat] using sum_norm_digitSample_ten_lt z hz

lemma exists_digitSample_subset_bound (s : Finset (ZMod 10)) (hs : 2 ≤ s.card) :
    ∃ C : ℝ, C < 10 * Real.sqrt s.card ∧
      ∀ z : ℂ, ‖z‖ = 1 → (∑ k ∈ s, ‖digitSample 10 z k‖) ≤ C := by
  let f : ℂ → ℝ := fun z => ∑ k ∈ s, ‖digitSample 10 z k‖
  have hf : Continuous f := by
    unfold f digitSample
    exact continuous_finsetSum s (fun k hk =>
      (continuous_digitMask.comp (continuous_id.mul continuous_const)).norm)
  have hne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  obtain ⟨z, hz, hmax⟩ :=
    (isCompact_sphere (0 : ℂ) (1 : ℝ)).exists_isMaxOn hne hf.continuousOn
  have hz' : ‖z‖ = 1 := by simpa using hz
  refine ⟨f z, digitSample_subset_l1_lt_of_two_le hs z hz', ?_⟩
  intro w hw
  exact (isMaxOn_iff.mp hmax) w (by simpa using hw)

/-- One exponent works for every decimal-grid subset of cardinality at least two.
This form is stronger than the three arithmetic sampling cases needed below. -/
lemma exists_digitSample_subset_exponent :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      ∀ s : Finset (ZMod 10), 2 ≤ s.card →
        ∀ z : ℂ, ‖z‖ = 1 →
          (∑ k ∈ s, ‖digitSample 10 z k‖) ≤ 10 * (s.card : ℝ) ^ η := by
  have hevent : ∀ᶠ η : ℝ in 𝓝 (1 / 2 : ℝ),
      ∀ s : Finset (ZMod 10), 2 ≤ s.card →
        ∀ z : ℂ, ‖z‖ = 1 →
          (∑ k ∈ s, ‖digitSample 10 z k‖) ≤ 10 * (s.card : ℝ) ^ η := by
    apply Filter.eventually_all.mpr
    intro s
    by_cases hs : 2 ≤ s.card
    · obtain ⟨C, hC, hbound⟩ := exists_digitSample_subset_bound s hs
      have hcard : (s.card : ℝ) ≠ 0 := by
        exact_mod_cast (by omega : s.card ≠ 0)
      have hcont : Continuous (fun x : ℝ => 10 * (s.card : ℝ) ^ x) :=
        continuous_const.mul (Real.continuous_const_rpow hcard)
      have ht : ∀ᶠ x : ℝ in 𝓝 (1 / 2 : ℝ), C < 10 * (s.card : ℝ) ^ x :=
        (hcont.tendsto (1 / 2 : ℝ)).eventually_const_lt (by
          simpa only [← Real.sqrt_eq_rpow] using hC)
      filter_upwards [ht] with η hη
      intro hs z hz
      exact (hbound z hz).trans hη.le
    · exact Filter.Eventually.of_forall (fun η hs' => (hs hs').elim)
  obtain ⟨l, u, ⟨hl, hu⟩, hI⟩ := hevent.exists_Ioo_subset
  let m : ℝ := max 0 l
  have hm : m < 1 / 2 := max_lt (by norm_num) hl
  have hm0 : 0 ≤ m := le_max_left _ _
  have hml : l ≤ m := le_max_right _ _
  let η : ℝ := (m + 1 / 2) / 2
  have hη0 : 0 < η := by dsimp [η]; linarith
  have hηhalf : η < 1 / 2 := by dsimp [η]; linarith
  refine ⟨η, hη0, hηhalf, hI ?_⟩
  constructor <;> dsimp [η] <;> linarith


/-- Uniform contraction for an arbitrary collection of at most R decimal lifts. -/
lemma exists_digitSample_contraction :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      ∀ R : ℕ, 2 ≤ R → R ≤ 10 →
        ∀ s : Finset (ZMod 10), s.card ≤ R →
          ∀ z : ℂ, ‖z‖ = 1 →
            (∑ k ∈ s, ‖digitSample 10 z k‖) / 10 ≤ (R : ℝ) ^ η := by
  obtain ⟨η, hη0, hηhalf, hη⟩ := exists_digitSample_subset_exponent
  refine ⟨η, hη0, hηhalf, ?_⟩
  intro R hR hR10 s hs z hz
  obtain ⟨t, hst, ht⟩ := Finset.exists_superset_card_eq hs (by simpa [ZMod.card] using hR10)
  have htbound := hη t (by omega) z hz
  rw [ht] at htbound
  have hsum : (∑ k ∈ s, ‖digitSample 10 z k‖) ≤
      ∑ k ∈ t, ‖digitSample 10 z k‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg hst (by intro k hk hks; exact norm_nonneg _)
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 10)).mpr
  nlinarith only [hsum, htbound]

end P259


/- FourierLift -/

open scoped BigOperators ComplexConjugate

namespace P259

lemma decimalRoot_lift (k : ℕ) (a j : ℤ) :
    decimalRoot (k + 1) (a + j * (10 : ℤ) ^ k) =
      decimalRoot (k + 1) a * ZMod.stdAddChar (-(j : ZMod 10)) := by
  rw [decimalRoot_eq_exp, decimalRoot_eq_exp,
    show -(j : ZMod 10) = ((-j : ℤ) : ZMod 10) by simp,
    ZMod.stdAddChar_coe, ← Complex.exp_add]
  congr 1
  push_cast
  rw [pow_succ]
  field_simp
  ring

lemma decimalFourier_lift (k : ℕ) (a j : ℤ) :
    decimalFourier (k + 1) (a + j * (10 : ℤ) ^ k) =
      (digitSample 10 (decimalRoot (k + 1) a) (j : ZMod 10) / 10) *
        decimalFourier k a := by
  rw [decimalFourier_succ, decimalRoot_lift, decimalFourier_periodic]
  rfl

lemma norm_decimalFourier_lift (k : ℕ) (a j : ℤ) :
    ‖decimalFourier (k + 1) (a + j * (10 : ℤ) ^ k)‖ =
      (‖digitSample 10 (decimalRoot (k + 1) a) (j : ZMod 10)‖ / 10) *
        ‖decimalFourier k a‖ := by
  rw [decimalFourier_lift, norm_mul, norm_div]
  norm_num

lemma decimalFourier_lift_parseval_zmod (k : ℕ) (a : ℤ) :
    (∑ j : ZMod 10,
      ‖decimalFourier (k + 1) (a + (j.val : ℤ) * (10 : ℤ) ^ k)‖ ^ 2) =
        ‖decimalFourier k a‖ ^ 2 := by
  simp_rw [norm_decimalFourier_lift, Int.cast_natCast, ZMod.natCast_zmod_val,
    mul_pow, div_pow]
  rw [← Finset.sum_mul, ← Finset.sum_div,
    digitSample_parseval _ (norm_decimalRoot _ _)]
  norm_num

lemma decimalFourier_lift_parseval (k : ℕ) (a : ℤ) :
    (∑ j ∈ Finset.range 10,
      ‖decimalFourier (k + 1) (a + (j : ℤ) * (10 : ℤ) ^ k)‖ ^ 2) =
        ‖decimalFourier k a‖ ^ 2 := by
  rw [← sum_zmod_val 10]
  exact decimalFourier_lift_parseval_zmod k a

/-- Exact L2 mass on a complete fiber of the reduction modulo a decimal power. -/
lemma decimalFourier_fiber_parseval (k l : ℕ) (a : ℤ) :
    (∑ j ∈ Finset.range (10 ^ l),
      ‖decimalFourier (k + l) (a + (j : ℤ) * (10 : ℤ) ^ k)‖ ^ 2) =
        ‖decimalFourier k a‖ ^ 2 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, sum_blocks, Finset.sum_comm]
    have hphase (d b : ℕ) :
        a + (((10 ^ l * b + d : ℕ) : ℤ)) * (10 : ℤ) ^ k =
          (a + (d : ℤ) * (10 : ℤ) ^ k) + (b : ℤ) * (10 : ℤ) ^ (k + l) := by
      push_cast
      rw [pow_add]
      ring
    simp_rw [hphase, show k + (l + 1) = k + l + 1 by omega,
      decimalFourier_lift_parseval]
    exact ih

end P259


/- FourierSymmetry -/

open scoped BigOperators

namespace P259

lemma decimalFourier_neg (l : ℕ) (a : ℤ) :
    decimalFourier l (-a) = starRingEnd ℂ (decimalFourier l a) := by
  have hd : ZMod.dft (fun j : ZMod (10 ^ l) => parityChar j.val)
        (-(a : ZMod (10 ^ l))) =
      starRingEnd ℂ (ZMod.dft (fun j : ZMod (10 ^ l) => parityChar j.val)
        (a : ZMod (10 ^ l))) := by
    simpa only [parityChar_conj, neg_neg] using
      dft_conj (fun j : ZMod (10 ^ l) => parityChar j.val) (-(a : ZMod (10 ^ l)))
  unfold decimalFourier normalizedDFT
  rw [Int.cast_neg, hd, map_mul, map_inv₀, map_natCast]

lemma norm_decimalFourier_neg (l : ℕ) (a : ℤ) :
    ‖decimalFourier l (-a)‖ = ‖decimalFourier l a‖ := by
  rw [decimalFourier_neg, Complex.norm_conj]

/-- L2 mass over an integral number of decimal periods. -/
lemma decimalFourier_parseval_periods (l k : ℕ) :
    (∑ a ∈ Finset.range (k * 10 ^ l), ‖decimalFourier l a‖ ^ 2) = (k : ℝ) := by
  rw [Nat.mul_comm k, sum_blocks]
  have hp (a b : ℕ) : decimalFourier l ((10 ^ l * a + b : ℕ) : ℤ) =
      decimalFourier l b := by
    push_cast
    rw [add_comm, mul_comm ((10 : ℤ) ^ l) (a : ℤ), decimalFourier_periodic]
  simp_rw [hp, decimalFourier_parseval]
  simp

end P259


/- Prefix -/

open scoped BigOperators

namespace P259

/-- A Fourier polynomial for an arbitrary initial segment of the decimal sequence. -/
def prefixPolynomial (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range n, parityChar j * z ^ j

@[simp] lemma prefixPolynomial_zero (z : ℂ) : prefixPolynomial 0 z = 0 := by
  simp [prefixPolynomial]

@[simp] lemma prefixPolynomial_one (z : ℂ) : prefixPolynomial 1 z = 1 := by
  simp [prefixPolynomial]

lemma prefixPolynomial_pow (L : ℕ) (z : ℂ) :
    prefixPolynomial (10 ^ L) z = blockPolynomial L z := rfl

lemma prefixPolynomial_translate (L a b : ℕ) (hb : b ≤ 10 ^ L) (z : ℂ) :
    (∑ j ∈ Finset.range b, parityChar (10 ^ L * a + j) * z ^ (10 ^ L * a + j)) =
      (parityChar a * z ^ (10 ^ L * a)) * prefixPolynomial b z := by
  rw [prefixPolynomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < 10 ^ L := (Finset.mem_range.mp hj).trans_le hb
  rw [Nat.add_comm (10 ^ L * a) j, parityChar_append L a j hj', pow_add]
  ring

lemma prefixPolynomial_decimal_split (L n : ℕ) (z : ℂ) :
    prefixPolynomial n z =
      (∑ a ∈ Finset.range (n / 10 ^ L), parityChar a * z ^ (10 ^ L * a)) *
        blockPolynomial L z +
      (parityChar (n / 10 ^ L) * z ^ (10 ^ L * (n / 10 ^ L))) *
        prefixPolynomial (n % 10 ^ L) z := by
  have hp : 0 < 10 ^ L := by positivity
  have hn : n = 10 ^ L * (n / 10 ^ L) + n % 10 ^ L := (Nat.div_add_mod n (10 ^ L)).symm
  conv_lhs => rw [prefixPolynomial, hn]
  rw [Finset.sum_range_add, sum_blocks]
  have hf : (∑ a ∈ Finset.range (n / 10 ^ L),
      ∑ j ∈ Finset.range (10 ^ L),
        parityChar (10 ^ L * a + j) * z ^ (10 ^ L * a + j)) =
      (∑ a ∈ Finset.range (n / 10 ^ L), parityChar a * z ^ (10 ^ L * a)) *
        blockPolynomial L z := by
    simp_rw [prefixPolynomial_translate L _ _ le_rfl z, prefixPolynomial_pow]
    rw [Finset.sum_mul]
  rw [hf, prefixPolynomial_translate L _ _ (Nat.mod_lt n hp).le z]

/-- Digit decomposition loses only one factor proportional to the number of positions. -/
lemma norm_prefixPolynomial_le_blocks (L n : ℕ) (hn : n ≤ 10 ^ L)
    (z : ℂ) (hz : ‖z‖ = 1) (B : ℝ) (hB : 1 ≤ B)
    (hblocks : ∀ j ≤ L, ‖blockPolynomial j z‖ ≤ B) :
    ‖prefixPolynomial n z‖ ≤ 10 * (L + 1 : ℝ) * B := by
  induction L generalizing n with
  | zero =>
    have hn' : n = 0 ∨ n = 1 := by simp only [pow_zero] at hn; omega
    rcases hn' with rfl | rfl
    · simp only [prefixPolynomial_zero, norm_zero, Nat.cast_zero, zero_add, mul_one]
      positivity
    · simp only [prefixPolynomial_one, norm_one, Nat.cast_zero, zero_add, mul_one]
      linarith
  | succ L ih =>
    have hp : 0 < 10 ^ L := by positivity
    have ha : n / 10 ^ L ≤ 10 := by
      apply (Nat.div_le_iff_le_mul_add_pred hp).2
      rw [pow_succ] at hn
      omega
    have hh : ‖∑ a ∈ Finset.range (n / 10 ^ L),
        parityChar a * z ^ (10 ^ L * a)‖ ≤ 10 := by
      calc
        _ ≤ ∑ a ∈ Finset.range (n / 10 ^ L),
            ‖parityChar a * z ^ (10 ^ L * a)‖ := norm_sum_le _ _
        _ = (n / 10 ^ L : ℕ) := by simp [norm_pow, hz]
        _ ≤ (10 : ℝ) := by exact_mod_cast ha
    have ht := ih (n % 10 ^ L) (Nat.mod_lt n hp).le
      (fun j hj => hblocks j (hj.trans (Nat.le_succ _)))
    have hphase : ‖parityChar (n / 10 ^ L) * z ^ (10 ^ L * (n / 10 ^ L))‖ = 1 := by
      simp [norm_pow, hz]
    rw [prefixPolynomial_decimal_split]
    calc
      _ ≤ ‖(∑ a ∈ Finset.range (n / 10 ^ L),
          parityChar a * z ^ (10 ^ L * a)) * blockPolynomial L z‖ +
        ‖(parityChar (n / 10 ^ L) * z ^ (10 ^ L * (n / 10 ^ L))) *
          prefixPolynomial (n % 10 ^ L) z‖ := norm_add_le _ _
      _ ≤ 10 * B + 10 * (L + 1 : ℝ) * B := by
        rw [norm_mul, norm_mul, hphase, one_mul]
        exact add_le_add
          (mul_le_mul hh (hblocks L (Nat.le_succ _)) (norm_nonneg _) (by norm_num)) ht
      _ = 10 * ((L + 1 : ℕ) + 1 : ℝ) * B := by push_cast; ring

/-- Replace the paired contraction by a single geometric base below ten. -/
lemma exists_blockPolynomial_base :
    ∃ r : ℝ, 1 < r ∧ r < 10 ∧
      ∀ (L : ℕ) (z : ℂ), ‖z‖ = 1 → ‖blockPolynomial L z‖ ≤ 10 * r ^ L := by
  obtain ⟨C, hC0, hC100, hC⟩ := exists_digitMask_pair_bound
  let A : ℝ := (C + 100) / 2
  have hA1 : 1 < A := by dsimp [A]; linarith
  have hA100 : A < 100 := by dsimp [A]; linarith
  have hCA : C ≤ A := by dsimp [A]; linarith
  let r : ℝ := Real.sqrt A
  have hr1 : 1 < r := by
    dsimp [r]
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    simpa using hA1
  have hr10 : r < 10 := by
    dsimp [r]
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 10)]
    norm_num only [show (10 : ℝ) ^ 2 = 100 by norm_num]
    exact hA100
  have hr2 : r ^ 2 = A := Real.sq_sqrt (by linarith : 0 ≤ A)
  have hpair (z : ℂ) (hz : ‖z‖ = 1) :
      ‖digitMask z * digitMask (z ^ 10)‖ ≤ A := (hC z hz).trans hCA
  refine ⟨r, hr1, hr10, ?_⟩
  intro L z hz
  have hmod : L % 2 = 0 ∨ L % 2 = 1 := by omega
  rcases hmod with he | ho
  · have hL : L = 2 * (L / 2) := by omega
    rw [hL]
    calc
      _ ≤ A ^ (L / 2) := norm_blockPolynomial_even_le A (by linarith) hpair _ z hz
      _ = r ^ (2 * (L / 2)) := by rw [pow_mul, hr2]
      _ ≤ 10 * r ^ (2 * (L / 2)) := by
        have hp : 0 ≤ r ^ (2 * (L / 2)) := pow_nonneg (by linarith) _
        linarith
  · have hL : L = 2 * (L / 2) + 1 := by omega
    rw [hL]
    calc
      _ ≤ 10 * A ^ (L / 2) := norm_blockPolynomial_odd_le A (by linarith) hpair _ z hz
      _ = 10 * r ^ (2 * (L / 2)) := by rw [pow_mul, hr2]
      _ ≤ 10 * r ^ (2 * (L / 2) + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_right₀ hr1.le (Nat.le_succ _)

lemma prefixPolynomial_succ (n : ℕ) (z : ℂ) :
    prefixPolynomial (n + 1) z = prefixPolynomial n z + parityChar n * z ^ n := by
  exact Finset.sum_range_succ _ _

lemma norm_prefixPolynomial_le_blocks_succ (L n : ℕ) (hn : n ≤ 10 ^ L + 1)
    (z : ℂ) (hz : ‖z‖ = 1) (B : ℝ) (hB : 1 ≤ B)
    (hblocks : ∀ j ≤ L, ‖blockPolynomial j z‖ ≤ B) :
    ‖prefixPolynomial n z‖ ≤ 10 * (L + 1 : ℝ) * B := by
  by_cases h : n ≤ 10 ^ L
  · exact norm_prefixPolynomial_le_blocks L n h z hz B hB hblocks
  · have hn' : n = 10 ^ L + 1 := by omega
    rw [hn', prefixPolynomial_succ, prefixPolynomial_pow]
    calc
      _ ≤ ‖blockPolynomial L z‖ + ‖parityChar (10 ^ L) * z ^ (10 ^ L)‖ := norm_add_le _ _
      _ ≤ B + 1 := by
        simp only [norm_mul, norm_parityChar, one_mul, norm_pow, hz, one_pow]
        exact add_le_add (hblocks L le_rfl) le_rfl
      _ ≤ 10 * (L + 1 : ℝ) * B := by
        have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
        nlinarith only [hB, hL]

/-- Uniformity in the unit complex phase is retained for every prefix in a decimal box. -/
lemma exists_prefixPolynomial_base :
    ∃ r : ℝ, 1 < r ∧ r < 10 ∧
      ∀ (L n : ℕ) (z : ℂ), n ≤ 10 ^ L + 1 → ‖z‖ = 1 →
        ‖prefixPolynomial n z‖ ≤ 100 * (L + 1 : ℝ) * r ^ L := by
  obtain ⟨r, hr1, hr10, hr⟩ := exists_blockPolynomial_base
  refine ⟨r, hr1, hr10, ?_⟩
  intro L n z hn hz
  have hpow : 1 ≤ r ^ L := one_le_pow₀ hr1.le
  have hblocks (j : ℕ) (hj : j ≤ L) : ‖blockPolynomial j z‖ ≤ 10 * r ^ L := by
    exact (hr j z hz).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1.le hj)
      (by norm_num))
  have h := norm_prefixPolynomial_le_blocks_succ L n hn z hz (10 * r ^ L) (by linarith) hblocks
  nlinarith only [h]

/-- Orthogonality of the finite character filter for an arbitrary positive modulus. -/
lemma stdAddChar_power_sum {m : ℕ} [NeZero m] (n : ℕ) :
    (∑ a : ZMod m, ZMod.stdAddChar a ^ n) = if m ∣ n then (m : ℂ) else 0 := by
  simpa only [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm (n : ZMod m),
    ZMod.natCast_eq_zero_iff, ZMod.card, Nat.cast_ite, Nat.cast_zero] using
    (AddChar.sum_mulShift (R' := ℂ) (n : ZMod m) (ZMod.isPrimitive_stdAddChar m))

lemma prefixPolynomial_character_filter {m : ℕ} [NeZero m] (N : ℕ) :
    (∑ a : ZMod m, prefixPolynomial N (ZMod.stdAddChar a)) =
      (m : ℂ) * ∑ n ∈ Finset.range N, if m ∣ n then parityChar n else 0 := by
  simp only [prefixPolynomial]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [← Finset.mul_sum, stdAddChar_power_sum]
  split_ifs <;> ring

/-- Selecting the multiples of m from a Fourier-uniform prefix loses no factor of m. -/
lemma norm_multiples_filter_le (m N : ℕ) (hm : 0 < m) (B : ℝ)
    (hB : ∀ z : ℂ, ‖z‖ = 1 → ‖prefixPolynomial N z‖ ≤ B) :
    ‖∑ n ∈ Finset.range N, if m ∣ n then parityChar n else 0‖ ≤ B := by
  let : NeZero m := ⟨hm.ne'⟩
  have hs : ‖∑ a : ZMod m, prefixPolynomial N (ZMod.stdAddChar a)‖ ≤ (m : ℝ) * B := by
    calc
      _ ≤ ∑ a : ZMod m, ‖prefixPolynomial N (ZMod.stdAddChar a)‖ := norm_sum_le _ _
      _ ≤ ∑ _a : ZMod m, B := by
        apply Finset.sum_le_sum
        intro a ha
        exact hB _ (by rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _)
      _ = (m : ℝ) * B := by simp [ZMod.card]
  rw [prefixPolynomial_character_filter, norm_mul, Complex.norm_natCast] at hs
  exact (mul_le_mul_iff_right₀ (by exact_mod_cast hm : (0 : ℝ) < m)).mp hs

lemma multiples_filter_range (f : ℕ → ℂ) (m t : ℕ) (hm : 0 < m) :
    (∑ n ∈ Finset.range (m * t), if m ∣ n then f n else 0) =
      ∑ n ∈ Finset.range t, f (m * n) := by
  rw [sum_blocks]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_eq_single 0]
  · simp
  · intro d hd hd0
    have hnot : ¬ m ∣ m * a + d := by
      intro h
      have hmd : m ∣ d := (Nat.dvd_add_iff_left (Nat.dvd_mul_right m a)).mpr (by simpa only [Nat.add_comm] using h)
      have : m ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hmd
      exact (not_le.mpr (Finset.mem_range.mp hd)) this
    simp only [if_neg hnot]
  · intro h
    exact (h (Finset.mem_range.mpr hm)).elim

/-- The full Type I input, uniform in the progression modulus and its endpoint. -/
lemma exists_progression_prefix_base :
    ∃ r : ℝ, 1 < r ∧ r < 10 ∧
      ∀ (L m t : ℕ), 0 < m → m * t ≤ 10 ^ L →
        ‖∑ n ∈ Finset.range t, parityChar (m * n)‖ ≤
          100 * (L + 1 : ℝ) * r ^ L := by
  obtain ⟨r, hr1, hr10, hr⟩ := exists_prefixPolynomial_base
  refine ⟨r, hr1, hr10, ?_⟩
  intro L m t hm hmt
  rw [← multiples_filter_range parityChar m t hm]
  exact norm_multiples_filter_le m (m * t) hm _ (fun z hz => hr L _ z (hmt.trans (Nat.le_succ _)) hz)

/-- Discrete Abel summation with an increasing nonnegative weight. -/
lemma norm_sum_monotone_smul_le (a : ℕ → ℂ) (w : ℕ → ℝ) (N : ℕ)
    (B : ℝ) (hB : 0 ≤ B) (hw : Monotone w) (hw0 : 0 ≤ w 0)
    (hprefix : ∀ t ≤ N, ‖∑ n ∈ Finset.range t, a n‖ ≤ B) :
    ‖∑ n ∈ Finset.range N, w n • a n‖ ≤ 2 * B * w N := by
  have hw_nonneg (t : ℕ) : 0 ≤ w t := hw0.trans (hw (Nat.zero_le t))
  have hdelta (t : ℕ) : 0 ≤ w (t + 1) - w t := sub_nonneg.mpr (hw (Nat.le_succ t))
  rw [Finset.sum_range_by_parts]
  have htail : ‖∑ i ∈ Finset.range (N - 1),
      (w (i + 1) - w i) • ∑ n ∈ Finset.range (i + 1), a n‖ ≤
        (w (N - 1) - w 0) * B := by
    calc
      _ ≤ ∑ i ∈ Finset.range (N - 1),
          ‖(w (i + 1) - w i) • ∑ n ∈ Finset.range (i + 1), a n‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (N - 1), (w (i + 1) - w i) * B := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hdelta i)]
        apply mul_le_mul_of_nonneg_left (hprefix (i + 1) (by
          have := Finset.mem_range.mp hi
          omega)) (hdelta i)
      _ = (w (N - 1) - w 0) * B := by
        rw [← Finset.sum_mul, Finset.sum_range_sub]
  calc
    _ ≤ ‖w (N - 1) • ∑ n ∈ Finset.range N, a n‖ +
        ‖∑ i ∈ Finset.range (N - 1),
          (w (i + 1) - w i) • ∑ n ∈ Finset.range (i + 1), a n‖ := norm_sub_le _ _
    _ ≤ w (N - 1) * B + (w (N - 1) - w 0) * B := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg (N - 1))]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hprefix N le_rfl) (hw_nonneg (N - 1))) htail
    _ ≤ 2 * B * w N := by
      have hmono := hw (Nat.sub_le N 1)
      nlinarith only [hmono, hB, hw0]

lemma monotone_log_nat : Monotone (fun n : ℕ => Real.log n) := by
  intro a b hab
  by_cases ha : a = 0
  · simpa only [ha, Nat.cast_zero, Real.log_zero] using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero ha) (by exact_mod_cast hab)

/-- Increasing logarithmic weights cost at most twice the endpoint logarithm. -/
lemma norm_sum_log_mul_le (a : ℕ → ℂ) (N : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hprefix : ∀ t ≤ N, ‖∑ n ∈ Finset.range t, a n‖ ≤ B) :
    ‖∑ n ∈ Finset.range N, (Real.log n : ℂ) * a n‖ ≤ 2 * B * Real.log N := by
  simpa only [Complex.real_smul] using
    norm_sum_monotone_smul_le a (fun n => Real.log n) N B hB
      monotone_log_nat (by simp) hprefix

/-- Both Type I estimates hold with one common geometric base. -/
lemma exists_typeI_base :
    ∃ r : ℝ, 1 < r ∧ r < 10 ∧
      ∀ (L m t : ℕ), 0 < m → m * t ≤ 10 ^ L →
        ‖∑ n ∈ Finset.range t, parityChar (m * n)‖ ≤
          100 * (L + 1 : ℝ) * r ^ L ∧
        ‖∑ n ∈ Finset.range t, (Real.log n : ℂ) * parityChar (m * n)‖ ≤
          200 * (L + 1 : ℝ) * r ^ L * Real.log ((10 : ℝ) ^ L) := by
  obtain ⟨r, hr1, hr10, hr⟩ := exists_progression_prefix_base
  refine ⟨r, hr1, hr10, ?_⟩
  intro L m t hm hmt
  refine ⟨hr L m t hm hmt, ?_⟩
  have hB : 0 ≤ 100 * (L + 1 : ℝ) * r ^ L := by positivity
  have hprefix (s : ℕ) (hs : s ≤ t) :
      ‖∑ n ∈ Finset.range s, parityChar (m * n)‖ ≤ 100 * (L + 1 : ℝ) * r ^ L :=
    hr L m s hm ((Nat.mul_le_mul_left m hs).trans hmt)
  have ht : t ≤ 10 ^ L := (Nat.le_mul_of_pos_left t hm).trans hmt
  have hlog : Real.log t ≤ Real.log ((10 : ℝ) ^ L) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using monotone_log_nat ht
  have h := norm_sum_log_mul_le (fun n => parityChar (m * n)) t _ hB hprefix
  calc
    _ ≤ 2 * (100 * (L + 1 : ℝ) * r ^ L) * Real.log t := h
    _ ≤ 2 * (100 * (L + 1 : ℝ) * r ^ L) * Real.log ((10 : ℝ) ^ L) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by ring

/-- A base below ten supplies a positive saving, uniformly under any later weakening. -/
lemma exists_decimal_saving {r : ℝ} (hr1 : 1 < r) (hr10 : r < 10) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 / 100 ∧
      ∀ c ≤ c₀, ∀ L : ℕ, r ^ L ≤ (10 : ℝ) ^ ((1 - c) * L) := by
  let a : ℝ := Real.logb 10 r
  have ha0 : 0 < a := Real.logb_pos (by norm_num) hr1
  have ha1 : a < 1 := by
    apply (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 10)
      (by linarith : 0 < r)).2
    simpa only [Real.rpow_one] using hr10
  let c₀ : ℝ := min ((1 - a) / 2) (1 / 200)
  have hcpos : 0 < c₀ := lt_min (by linarith) (by norm_num)
  have hchalf : c₀ ≤ (1 - a) / 2 := min_le_left _ _
  have hcsmall : c₀ ≤ 1 / 200 := min_le_right _ _
  refine ⟨c₀, hcpos, by linarith, ?_⟩
  intro c hc L
  have hle : r ≤ (10 : ℝ) ^ (1 - c) := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 10)
      (by linarith : 0 < r)).1
    change a ≤ 1 - c
    linarith
  calc
    r ^ L ≤ ((10 : ℝ) ^ (1 - c)) ^ L :=
      pow_le_pow_left₀ (by linarith) hle L
    _ = (10 : ℝ) ^ ((1 - c) * L) :=
      (Real.rpow_mul_natCast (by norm_num) (1 - c) L).symm

lemma exists_blockPolynomial_saving :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 / 100 ∧
      ∀ c ≤ c₀, ∀ (L : ℕ) (z : ℂ), ‖z‖ = 1 →
        ‖blockPolynomial L z‖ ≤ 10 * (10 : ℝ) ^ ((1 - c) * L) := by
  obtain ⟨r, hr1, hr10, hr⟩ := exists_blockPolynomial_base
  obtain ⟨c₀, hcpos, hcsmall, hc⟩ := exists_decimal_saving hr1 hr10
  refine ⟨c₀, hcpos, hcsmall, ?_⟩
  intro c hcc L z hz
  exact (hr L z hz).trans (mul_le_mul_of_nonneg_left (hc c hcc L) (by norm_num))

/-- The Type I bounds in the power-saving notation used by the Type II argument. -/
lemma exists_typeI_saving :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 / 100 ∧
      ∀ c ≤ c₀, ∀ (L m t : ℕ), 0 < m → m * t ≤ 10 ^ L →
        ‖∑ n ∈ Finset.range t, parityChar (m * n)‖ ≤
          100 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) ∧
        ‖∑ n ∈ Finset.range t, (Real.log n : ℂ) * parityChar (m * n)‖ ≤
          200 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) *
            Real.log ((10 : ℝ) ^ L) := by
  obtain ⟨r, hr1, hr10, hr⟩ := exists_typeI_base
  obtain ⟨c₀, hcpos, hcsmall, hc⟩ := exists_decimal_saving hr1 hr10
  refine ⟨c₀, hcpos, hcsmall, ?_⟩
  intro c hcc L m t hm hmt
  obtain ⟨hplain, hlog⟩ := hr L m t hm hmt
  constructor
  · exact hplain.trans (mul_le_mul_of_nonneg_left (hc c hcc L) (by positivity))
  · apply hlog.trans
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (one_le_pow₀ (by norm_num)))
    exact mul_le_mul_of_nonneg_left (hc c hcc L) (by positivity)

/-- Decreasing weights have total variation exactly equal to their initial value. -/
lemma norm_sum_antitone_smul_le (a : ℕ → ℂ) (w : ℕ → ℝ) (N : ℕ)
    (B : ℝ) (_hB : 0 ≤ B) (hw : Antitone w) (hw0 : ∀ n, 0 ≤ w n)
    (hprefix : ∀ t ≤ N, ‖∑ n ∈ Finset.range t, a n‖ ≤ B) :
    ‖∑ n ∈ Finset.range N, w n • a n‖ ≤ B * w 0 := by
  have hdelta (t : ℕ) : w (t + 1) - w t ≤ 0 := sub_nonpos.mpr (hw (Nat.le_succ t))
  rw [Finset.sum_range_by_parts]
  have htail : ‖∑ i ∈ Finset.range (N - 1),
      (w (i + 1) - w i) • ∑ n ∈ Finset.range (i + 1), a n‖ ≤
        (w 0 - w (N - 1)) * B := by
    calc
      _ ≤ ∑ i ∈ Finset.range (N - 1),
          ‖(w (i + 1) - w i) • ∑ n ∈ Finset.range (i + 1), a n‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (N - 1), -(w (i + 1) - w i) * B := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (hdelta i)]
        apply mul_le_mul_of_nonneg_left (hprefix (i + 1) (by
          have := Finset.mem_range.mp hi
          omega)) (neg_nonneg.mpr (hdelta i))
      _ = (w 0 - w (N - 1)) * B := by
        rw [← Finset.sum_mul, Finset.sum_neg_distrib, Finset.sum_range_sub]
        ring
  calc
    _ ≤ ‖w (N - 1) • ∑ n ∈ Finset.range N, a n‖ +
        ‖∑ i ∈ Finset.range (N - 1),
          (w (i + 1) - w i) • ∑ n ∈ Finset.range (i + 1), a n‖ := norm_sub_le _ _
    _ ≤ w (N - 1) * B + (w 0 - w (N - 1)) * B := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 (N - 1))]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hprefix N le_rfl) (hw0 (N - 1))) htail
    _ = B * w 0 := by ring

/-- Uniform bounds on all log-weighted prefixes remove the logarithm at constant cost. -/
lemma norm_sum_le_of_log_weighted (a : ℕ → ℂ) (N : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hprefix : ∀ t ≤ N,
      ‖∑ n ∈ Finset.range t, (Real.log (n + 2 : ℕ) : ℂ) * a (n + 2)‖ ≤ B) :
    ‖∑ n ∈ Finset.range N, a (n + 2)‖ ≤ B / Real.log 2 := by
  have hlog (n : ℕ) : 0 < Real.log (n + 2 : ℕ) := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < n + 2)
  have hmono : Antitone (fun n : ℕ => 1 / Real.log (n + 2 : ℕ)) := by
    intro a b hab
    exact one_div_le_one_div_of_le (hlog a) (monotone_log_nat (Nat.add_le_add_right hab 2))
  have heq (n : ℕ) :
      (1 / Real.log (n + 2 : ℕ)) •
        ((Real.log (n + 2 : ℕ) : ℂ) * a (n + 2)) = a (n + 2) := by
    rw [Complex.real_smul]
    push_cast
    rw [← mul_assoc, one_div_mul_cancel (by exact_mod_cast (hlog n).ne')]
    simp only [one_mul]
  have h := norm_sum_antitone_smul_le
    (fun n => (Real.log (n + 2 : ℕ) : ℂ) * a (n + 2))
    (fun n : ℕ => 1 / Real.log (n + 2 : ℕ)) N B hB hmono
    (fun n => le_of_lt (one_div_pos.mpr (hlog n))) hprefix
  simp only [heq, Nat.zero_add, Nat.cast_ofNat] at h
  simpa only [div_eq_mul_inv, one_mul] using h

lemma multiples_filter_range_succ (f : ℕ → ℂ) (m t : ℕ) (hm : 0 < m) :
    (∑ n ∈ Finset.range (m * t + 1), if m ∣ n then f n else 0) =
      ∑ n ∈ Finset.range (t + 1), f (m * n) := by
  rw [Finset.sum_range_succ, multiples_filter_range f m t hm, Finset.sum_range_succ]
  simp only [dvd_mul_right, if_true]

/-- Exact inclusive progression endpoints require no extra decimal scale. -/
lemma exists_progression_inclusive_base :
    ∃ r : ℝ, 1 < r ∧ r < 10 ∧
      ∀ (L m t : ℕ), 0 < m → m * t ≤ 10 ^ L →
        ‖∑ n ∈ Finset.range (t + 1), parityChar (m * n)‖ ≤
          100 * (L + 1 : ℝ) * r ^ L := by
  obtain ⟨r, hr1, hr10, hr⟩ := exists_prefixPolynomial_base
  refine ⟨r, hr1, hr10, ?_⟩
  intro L m t hm hmt
  rw [← multiples_filter_range_succ parityChar m t hm]
  exact norm_multiples_filter_le m (m * t + 1) hm _
    (fun z hz => hr L _ z (Nat.add_le_add_right hmt 1) hz)

end P259


/- Kernel -/

open Finset
open scoped BigOperators

namespace P259

/-- Integer distance to the zero residue. -/
def cyclicDist (Q t : ℕ) : ℕ := min (t % Q) (Q - t % Q)

@[simp] lemma cyclicDist_mod (Q t : ℕ) : cyclicDist Q (t % Q) = cyclicDist Q t := by
  simp [cyclicDist]

lemma cyclicDist_lt {Q : ℕ} (hQ : 0 < Q) (t : ℕ) : cyclicDist Q t < Q :=
  lt_of_le_of_lt (min_le_left _ _) (Nat.mod_lt _ hQ)

lemma two_mul_cyclicDist_le (Q t : ℕ) : 2 * cyclicDist Q t ≤ Q := by
  unfold cyclicDist
  have ha := min_le_left (t % Q) (Q - t % Q)
  have hb := min_le_right (t % Q) (Q - t % Q)
  by_cases hQ : Q = 0
  · simp [hQ]
  · have hm := Nat.mod_lt t (Nat.pos_of_ne_zero hQ)
    omega

lemma cyclicDist_eq_zero_iff {Q : ℕ} (hQ : 0 < Q) (t : ℕ) :
    cyclicDist Q t = 0 ↔ t % Q = 0 := by
  have hm := Nat.mod_lt t hQ
  unfold cyclicDist
  omega

@[simp] lemma cyclicDist_zero (Q : ℕ) : cyclicDist Q 0 = 0 := by simp [cyclicDist]

lemma cyclicDist_small {Q t : ℕ} (ht : 2 * t ≤ Q) : cyclicDist Q t = t := by
  by_cases hQ : Q = 0
  · have : t = 0 := by omega
    simp [hQ, this]
  · have htQ : t < Q := by omega
    rw [cyclicDist, Nat.mod_eq_of_lt htQ, min_eq_left (by omega)]

lemma cyclicDist_mul (g Q t : ℕ) :
    cyclicDist (g * Q) (g * t) = g * cyclicDist Q t := by
  simp only [cyclicDist, Nat.mul_mod_mul_left, ← Nat.mul_sub_left_distrib, ← mul_min]

lemma cyclicDist_nested {d Q : ℕ} (hdQ : d ≤ Q) (t : ℕ) :
    cyclicDist Q (cyclicDist d t) = cyclicDist d t :=
  cyclicDist_small ((two_mul_cyclicDist_le d t).trans hdQ)

/-- Capped reciprocal-distance majorant, retaining the singular frequency. -/
noncomputable def cyclicKernel (M : ℝ) (Q t : ℕ) : ℝ :=
  if cyclicDist Q t = 0 then M else min M ((Q : ℝ) / cyclicDist Q t)

lemma cyclicKernel_nonneg {M : ℝ} (hM : 0 ≤ M) (Q t : ℕ) :
    0 ≤ cyclicKernel M Q t := by
  unfold cyclicKernel
  split_ifs
  · exact hM
  · exact le_min hM (by positivity)

lemma cyclicKernel_le_cap (M : ℝ) (Q t : ℕ) : cyclicKernel M Q t ≤ M := by
  unfold cyclicKernel
  split_ifs
  · rfl
  · exact min_le_left _ _

lemma cyclicKernel_le_div {M : ℝ} {Q t : ℕ} (ht : cyclicDist Q t ≠ 0) :
    cyclicKernel M Q t ≤ (Q : ℝ) / cyclicDist Q t := by
  rw [cyclicKernel, if_neg ht]
  exact min_le_right _ _

@[simp] lemma cyclicKernel_zero (M : ℝ) (Q : ℕ) : cyclicKernel M Q 0 = M := by
  simp [cyclicKernel]

@[simp] lemma cyclicKernel_mod (M : ℝ) (Q t : ℕ) :
    cyclicKernel M Q (t % Q) = cyclicKernel M Q t := by
  simp [cyclicKernel]

lemma cyclicKernel_eq_of_dist_eq {M : ℝ} {Q a b : ℕ}
    (h : cyclicDist Q a = cyclicDist Q b) :
    cyclicKernel M Q a = cyclicKernel M Q b := by simp only [cyclicKernel, h]

lemma cyclicKernel_antitone_dist {M : ℝ} (_hM : 0 ≤ M) {Q a b : ℕ}
    (h : cyclicDist Q a ≤ cyclicDist Q b) :
    cyclicKernel M Q b ≤ cyclicKernel M Q a := by
  by_cases ha : cyclicDist Q a = 0
  · simpa only [cyclicKernel, ha, if_pos] using cyclicKernel_le_cap M Q b
  · have hb : cyclicDist Q b ≠ 0 := by omega
    simp only [cyclicKernel, if_neg ha, if_neg hb]
    exact min_le_min_left M (div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast Nat.pos_of_ne_zero ha) (by exact_mod_cast h))

lemma cyclicKernel_scale {g : ℕ} (hg : 0 < g) (M : ℝ) (Q t : ℕ) :
    cyclicKernel M (g * Q) (g * t) = cyclicKernel M Q t := by
  rw [cyclicKernel, cyclicDist_mul, cyclicKernel]
  have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  by_cases ht : cyclicDist Q t = 0
  · simp [ht]
  · have hgt : g * cyclicDist Q t ≠ 0 := mul_ne_zero hg.ne' ht
    rw [if_neg hgt, if_neg ht]
    push_cast
    rw [mul_div_mul_left _ _ hg0]

lemma cyclicKernel_rescale {d Q : ℕ} (hd : 0 < d) (hdQ : d ≤ Q)
    (M : ℝ) (t : ℕ) :
    cyclicKernel M Q (cyclicDist d t) =
      (Q : ℝ) / d * cyclicKernel (M * d / Q) d t := by
  have hQ : 0 < Q := hd.trans_le hdQ
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hq : 0 ≤ (Q : ℝ) / d := by positivity
  simp only [cyclicKernel, cyclicDist_nested hdQ]
  split_ifs with ht
  · field_simp
  · rw [mul_min_of_nonneg _ _ hq]
    congr 1 <;> field_simp

lemma norm_geom_sum_le_length {z : ℂ} (hz : ‖z‖ ≤ 1) (L : ℕ) :
    ‖∑ j ∈ range L, z ^ j‖ ≤ L := by
  calc
    _ ≤ ∑ j ∈ range L, ‖z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range L, (1 : ℝ) := by
      apply sum_le_sum
      intro j hj
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hz
    _ = _ := by simp

lemma norm_geom_sum_mul_le_two {z : ℂ} (hz : ‖z‖ ≤ 1) (L : ℕ) :
    ‖∑ j ∈ range L, z ^ j‖ * ‖z - 1‖ ≤ 2 := by
  rw [← norm_mul, geom_sum_mul]
  calc
    ‖z ^ L - 1‖ ≤ ‖z ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 := by
      rw [norm_pow, norm_one]
      have := pow_le_one₀ (norm_nonneg z) hz (n := L)
      linarith

lemma norm_geom_sum_le_of_separation {z : ℂ} (hz : ‖z‖ ≤ 1)
    {d : ℝ} (hd : 0 < d) (hsep : d ≤ ‖z - 1‖) (L : ℕ) :
    ‖∑ j ∈ range L, z ^ j‖ ≤ min (L : ℝ) (2 / d) := by
  refine le_min (norm_geom_sum_le_length hz L) ?_
  apply (le_div_iff₀ hd).2
  exact (mul_le_mul_of_nonneg_left hsep (norm_nonneg _)).trans
    (norm_geom_sum_mul_le_two hz L)

lemma sin_pi_mul_lower {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    2 * min x (1 - x) ≤ Real.sin (Real.pi * x) := by
  by_cases hh : x ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    have h := Real.mul_le_sin (x := Real.pi * x) (by positivity)
      (by nlinarith [Real.pi_pos])
    have he : 2 / Real.pi * (Real.pi * x) = 2 * x := by
      field_simp
    rwa [he] at h
  · rw [min_eq_right (by linarith)]
    have h := Real.mul_le_sin (x := Real.pi * (1 - x))
      (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hx1))
      (by nlinarith [Real.pi_pos])
    have he : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by
      field_simp
    rw [he, show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring,
      Real.sin_pi_sub] at h
    exact h

lemma chord_lower_on_unit_interval {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    4 * min x (1 - x) ≤
      ‖Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) - 1‖ := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one]
  have he : 2 * Real.pi * x / 2 = Real.pi * x := by ring
  rw [he, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := sin_pi_mul_lower hx hx1
  have hs : Real.sin (Real.pi * x) ≤ |Real.sin (Real.pi * x)| := le_abs_self _
  linarith

lemma stdAddChar_norm {Q : ℕ} [NeZero Q] (a : ZMod Q) :
    ‖ZMod.stdAddChar a‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

lemma stdAddChar_separation {Q : ℕ} [NeZero Q] (t : ℕ) :
    4 * (cyclicDist Q t : ℝ) / Q ≤
      ‖ZMod.stdAddChar (t : ZMod Q) - 1‖ := by
  have hQ : 0 < Q := NeZero.pos Q
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  let r := t % Q
  have hr : r < Q := Nat.mod_lt t hQ
  have hrr : (r : ℝ) < Q := by exact_mod_cast hr
  have h := chord_lower_on_unit_interval
    (x := (r : ℝ) / Q) (by positivity) ((div_le_one hQr).2 hrr.le)
  have hcast : (1 : ℝ) - (r : ℝ) / Q = ((Q - r : ℕ) : ℝ) / Q := by
    rw [Nat.cast_sub hr.le]
    field_simp
  rw [hcast, min_div_div_right hQr.le, ← Nat.cast_min] at h
  have hc : ZMod.stdAddChar (t : ZMod Q) =
      Complex.exp (Complex.I * ((2 * Real.pi * ((r : ℝ) / Q) : ℝ) : ℂ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    simp only [ZMod.val_natCast]
    push_cast
    congr 1
    ring
  rw [hc]
  convert h using 1; simp only [cyclicDist, r]; ring

lemma norm_stdAddChar_geom_sum_le {Q : ℕ} [NeZero Q] (t L : ℕ) :
    ‖∑ j ∈ range L, (ZMod.stdAddChar (t : ZMod Q)) ^ j‖ ≤
      cyclicKernel L Q t := by
  have hz := stdAddChar_norm (t : ZMod Q)
  by_cases ht : cyclicDist Q t = 0
  · rw [cyclicKernel, if_pos ht]
    exact norm_geom_sum_le_length hz.le L
  · rw [cyclicKernel, if_neg ht]
    refine le_min (norm_geom_sum_le_length hz.le L) ?_
    have hQ : 0 < (Q : ℝ) := by exact_mod_cast NeZero.pos Q
    have hd : 0 < (cyclicDist Q t : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht
    have hsep := stdAddChar_separation (Q := Q) t
    have hsum := norm_geom_sum_mul_le_two hz.le L
    have hmul := mul_le_mul_of_nonneg_left hsep
      (norm_nonneg (∑ j ∈ range L, (ZMod.stdAddChar (t : ZMod Q)) ^ j))
    apply (le_div_iff₀ hd).2
    have hprod :
        ‖∑ j ∈ range L, (ZMod.stdAddChar (t : ZMod Q)) ^ j‖ *
          (4 * (cyclicDist Q t : ℝ) / Q) ≤ 2 := hmul.trans hsum
    have hprod' := (div_le_iff₀ hQ).1 (show
        (‖∑ j ∈ range L, (ZMod.stdAddChar (t : ZMod Q)) ^ j‖ *
          (4 * (cyclicDist Q t : ℝ))) / Q ≤ 2 by
      simpa only [mul_div_assoc] using hprod)
    nlinarith

lemma norm_stdAddChar_interval_le {Q : ℕ} [NeZero Q] (t a L : ℕ) :
    ‖∑ j ∈ range L, ZMod.stdAddChar (((a + j) * t : ℕ) : ZMod Q)‖ ≤
      cyclicKernel L Q t := by
  have he : (∑ j ∈ range L, ZMod.stdAddChar (((a + j) * t : ℕ) : ZMod Q)) =
      ZMod.stdAddChar ((a * t : ℕ) : ZMod Q) *
        ∑ j ∈ range L, (ZMod.stdAddChar (t : ZMod Q)) ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.add_mul, Nat.cast_add, AddChar.map_add_eq_mul]
    congr 1
    simpa only [nsmul_eq_mul, Nat.cast_mul] using
      (ZMod.stdAddChar (N := Q)).map_nsmul_eq_pow j (t : ZMod Q)
  rw [he, norm_mul, stdAddChar_norm, one_mul]
  exact norm_stdAddChar_geom_sum_le t L

lemma grid_residue_lt {g T r j : ℕ} (hr : r < g) (hj : j < T) :
    r + g * j < g * T := by
  calc
    r + g * j < g * (j + 1) := by nlinarith
    _ ≤ g * T := Nat.mul_le_mul_left g (by omega)

lemma grid_distance_lower {g T r j : ℕ} (hr : r < g) (hj : j < T) :
    cyclicDist g r ≤ cyclicDist (g * T) (r + g * j) := by
  have hlt := grid_residue_lt hr hj
  rw [cyclicDist, Nat.mod_eq_of_lt hr, cyclicDist, Nat.mod_eq_of_lt hlt]
  have hmul : g * j + g ≤ g * T := by
    simpa only [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left g (by omega : j + 1 ≤ T)
  have ha := min_le_left r (g - r)
  have hb := min_le_right r (g - r)
  apply le_min <;> omega

lemma grid_distance_interior {g T r j : ℕ} (hr : r < g) (hj : j < T) :
    g * min j (T - 1 - j) ≤ cyclicDist (g * T) (r + g * j) := by
  have hlt := grid_residue_lt hr hj
  rw [cyclicDist, Nat.mod_eq_of_lt hlt, mul_min]
  apply le_min
  · exact (min_le_left _ _).trans (Nat.le_add_left _ _)
  · have hm : g * (T - 1 - j) + g * j + g = g * T := by
      calc
        _ = g * ((T - 1 - j) + j + 1) := by ring
        _ = g * T := by congr 1; omega
    have hmin := min_le_right (g * j) (g * (T - 1 - j))
    omega

noncomputable def endpointEnvelope (S A : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then S else A / j

lemma endpointEnvelope_nonneg {S A : ℝ} (hS : 0 ≤ S) (hA : 0 ≤ A) (j : ℕ) :
    0 ≤ endpointEnvelope S A j := by
  unfold endpointEnvelope
  split_ifs
  · exact hS
  · positivity

lemma kernel_grid_point_bound {M : ℝ} (hM : 0 ≤ M) {g T r j : ℕ}
    (hr : r < g) (hj : j < T) :
    cyclicKernel M (g * T) (r + g * j) ≤
      endpointEnvelope (cyclicKernel M (g * T) (cyclicDist g r)) T j +
      endpointEnvelope (cyclicKernel M (g * T) (cyclicDist g r)) T (T - 1 - j) := by
  have hg : 0 < g := by omega
  have hT : 0 < T := by omega
  have hgT : g ≤ g * T := by nlinarith
  have hd := grid_distance_lower hr hj
  rw [← cyclicDist_nested hgT r] at hd
  have hsing := cyclicKernel_antitone_dist hM hd
  have hS := cyclicKernel_nonneg hM (g * T) (cyclicDist g r)
  by_cases hj0 : j = 0
  · simpa only [endpointEnvelope, if_pos hj0] using
      hsing.trans (le_add_of_nonneg_right (endpointEnvelope_nonneg hS (by positivity) _))
  by_cases hjend : T - 1 - j = 0
  · simpa only [endpointEnvelope, if_pos hjend] using
      hsing.trans (le_add_of_nonneg_left (endpointEnvelope_nonneg hS (by positivity) _))
  have hdpos : 0 < g * min j (T - 1 - j) := by
    exact mul_pos hg (lt_min (Nat.pos_of_ne_zero hj0) (Nat.pos_of_ne_zero hjend))
  have hdi := grid_distance_interior hr hj
  have hdne : cyclicDist (g * T) (r + g * j) ≠ 0 := by omega
  have hdreal : (0 : ℝ) < g * min j (T - 1 - j) := by exact_mod_cast hdpos
  have hbound := (cyclicKernel_le_div (M := M) hdne).trans
    (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (g * T : ℕ))
      hdreal (by exact_mod_cast hdi))
  simp only [endpointEnvelope, if_neg hj0, if_neg hjend]
  have hge : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hquot : ((g * T : ℕ) : ℝ) / ((g : ℝ) * (min j (T - 1 - j) : ℕ)) =
      (T : ℝ) / (min j (T - 1 - j) : ℕ) := by
    push_cast
    rw [mul_div_mul_left _ _ hge]
  rw [hquot] at hbound
  rcases le_total j (T - 1 - j) with h | h
  · rw [min_eq_left h] at hbound
    exact hbound.trans (le_add_of_nonneg_right (by positivity))
  · rw [min_eq_right h] at hbound
    exact hbound.trans (le_add_of_nonneg_left (by positivity))

lemma sum_endpointEnvelope {S A : ℝ} (hA : 0 ≤ A) {T : ℕ} (hT : 0 < T) :
    (∑ j ∈ range T, endpointEnvelope S A j) ≤ S + A * (harmonic T : ℝ) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  rw [sum_range_succ']
  simp only [endpointEnvelope, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
    if_false, if_true]
  have he : (∑ j ∈ range u, A / ((j + 1 : ℕ) : ℝ)) = A * (harmonic u : ℝ) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv,
      Finset.mul_sum]
  rw [he]
  have hH : (harmonic u : ℝ) ≤ harmonic (u + 1) := by
    rw [harmonic_succ]
    push_cast
    exact le_add_of_nonneg_right (by positivity)
  have hu : u.succ = u + 1 := rfl
  rw [hu]
  nlinarith

lemma cyclicKernel_grid_bound {M : ℝ} (hM : 0 ≤ M) {g T r : ℕ}
    (hr : r < g) (hT : 0 < T) :
    (∑ j ∈ range T, cyclicKernel M (g * T) (r + g * j)) ≤
      2 * cyclicKernel M (g * T) (cyclicDist g r) + 2 * T * (harmonic T : ℝ) := by
  have hp := Finset.sum_le_sum (s := range T)
    (fun j hj => kernel_grid_point_bound hM hr (mem_range.mp hj))
  rw [sum_add_distrib, sum_range_reflect] at hp
  have hs := sum_endpointEnvelope
    (S := cyclicKernel M (g * T) (cyclicDist g r)) (by positivity : (0 : ℝ) ≤ T) hT
  nlinarith

lemma cyclicKernel_grid_log_bound {M : ℝ} (hM : 0 ≤ M) {g T r : ℕ}
    (hr : r < g) (hT : 0 < T) :
    (∑ j ∈ range T, cyclicKernel M (g * T) (r + g * j)) ≤
      2 * cyclicKernel M (g * T) (cyclicDist g r) + 2 * T * (1 + Real.log T) := by
  exact (cyclicKernel_grid_bound hM hr hT).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log T)
      (by positivity : (0 : ℝ) ≤ 2 * T)))

lemma cyclicKernel_eq_of_modEq {M : ℝ} {Q a b : ℕ} (h : a ≡ b [MOD Q]) :
    cyclicKernel M Q a = cyclicKernel M Q b := by
  unfold cyclicKernel cyclicDist
  rw [h]

lemma sum_range_affine_mod {R : Type*} [AddCommMonoid R] {T A : ℕ}
    (hT : 0 < T) (hA : A.Coprime T) (b : ℕ) (f : ℕ → R) :
    (∑ i ∈ range T, f ((b + A * i) % T)) = ∑ i ∈ range T, f i := by
  let φ : ℕ → ℕ := fun i => (b + A * i) % T
  have hmap : Set.MapsTo φ (range T) (range T) := by
    intro i hi
    exact mem_range.mpr (Nat.mod_lt _ hT)
  have hinj : Set.InjOn φ (range T) := by
    intro i hi j hj hij
    have hm : b + A * i ≡ b + A * j [MOD T] := hij
    have hc := Nat.ModEq.add_left_cancel' b hm
    have he := Nat.ModEq.cancel_left_of_coprime hA.symm hc
    exact he.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  exact Finset.sum_nbij φ (fun i hi => hmap hi) hinj
    (Finset.surjOn_of_injOn_of_card_le φ hmap hinj le_rfl) (by intro i hi; rfl)

lemma cyclicKernel_grid_reindex {M : ℝ} {g T A : ℕ}
    (_hg : 0 < g) (hT : 0 < T) (hA : A.Coprime T) (b : ℕ) :
    (∑ i ∈ range T, cyclicKernel M (g * T) (b + (g * A) * i)) =
      ∑ j ∈ range T, cyclicKernel M (g * T) (b % g + g * j) := by
  calc
    _ = ∑ i ∈ range T,
        cyclicKernel M (g * T) (b % g + g * ((b / g + A * i) % T)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have he : b + (g * A) * i = b % g + g * (b / g + A * i) := by
        have hb := Nat.mod_add_div b g
        nlinarith
      rw [he]
      apply cyclicKernel_eq_of_modEq
      exact ((Nat.mod_modEq (b / g + A * i) T).mul_left' g).symm.add_left (b % g)
    _ = _ := sum_range_affine_mod hT hA (b / g)
      (fun j => cyclicKernel M (g * T) (b % g + g * j))

lemma cyclicKernel_coprime_progression_bound {M : ℝ} (hM : 0 ≤ M) {g T A : ℕ}
    (hg : 0 < g) (hT : 0 < T) (hA : A.Coprime T) (b : ℕ) :
    (∑ i ∈ range T, cyclicKernel M (g * T) (b + (g * A) * i)) ≤
      2 * cyclicKernel M (g * T) (cyclicDist g b) + 2 * T * (harmonic T : ℝ) := by
  rw [cyclicKernel_grid_reindex hg hT hA b]
  simpa only [cyclicDist_mod] using
    cyclicKernel_grid_bound hM (Nat.mod_lt b hg) hT

lemma cyclicKernel_progression_bound {M : ℝ} (hM : 0 ≤ M) {Q : ℕ}
    (hQ : 0 < Q) (A b : ℕ) :
    (∑ i ∈ range (Q / A.gcd Q), cyclicKernel M Q (b + A * i)) ≤
      2 * cyclicKernel M Q (cyclicDist (A.gcd Q) b) +
        2 * ((Q / A.gcd Q : ℕ) : ℝ) * (harmonic (Q / A.gcd Q) : ℝ) := by
  have hg : 0 < A.gcd Q := Nat.gcd_pos_of_pos_right A hQ
  have hAQ : A.gcd Q ∣ Q := Nat.gcd_dvd_right A Q
  have hAA : A.gcd Q ∣ A := Nat.gcd_dvd_left A Q
  have hT : 0 < Q / A.gcd Q := Nat.div_pos (Nat.le_of_dvd hQ hAQ) hg
  have hc : (A / A.gcd Q).Coprime (Q / A.gcd Q) := Nat.coprime_div_gcd_div_gcd hg
  have h := cyclicKernel_coprime_progression_bound hM hg hT hc b
  simpa only [Nat.mul_div_cancel' hAQ, Nat.mul_div_cancel' hAA] using h

lemma sum_periodic_range_mul (f : ℕ → ℝ) {T : ℕ} (hf : Function.Periodic f T)
    (k : ℕ) : (∑ i ∈ range (k * T), f i) = (k : ℝ) * ∑ i ∈ range T, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    have he : (∑ i ∈ range T, f (k * T + i)) = ∑ i ∈ range T, f i := by
      apply sum_congr rfl
      intro i hi
      simpa [Nat.add_comm] using hf.nat_mul k i
    rw [he]
    push_cast
    ring

lemma periodic_nonneg_prefix_bound (f : ℕ → ℝ) {T : ℕ} (hT : 0 < T)
    (hf : Function.Periodic f T) (hpos : ∀ i, 0 ≤ f i) (N : ℕ) :
    (∑ i ∈ range N, f i) ≤ ((N / T : ℕ) + 1 : ℝ) * ∑ i ∈ range T, f i := by
  have hN : N ≤ (N / T + 1) * T := by
    have hm := Nat.mod_lt N hT
    have he := Nat.mod_add_div N T
    nlinarith
  calc
    _ ≤ ∑ i ∈ range ((N / T + 1) * T), f i := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono hN)
      intro i hi hni
      exact hpos i
    _ = _ := by rw [sum_periodic_range_mul f hf]; push_cast; rfl

lemma cyclicKernel_periodic (M : ℝ) (Q : ℕ) : Function.Periodic (cyclicKernel M Q) Q := by
  intro t
  unfold cyclicKernel cyclicDist
  simp

lemma cyclicKernel_progression_periodic (M : ℝ) {Q : ℕ} (_hQ : 0 < Q) (A b : ℕ) :
    Function.Periodic (fun i => cyclicKernel M Q (b + A * i)) (Q / A.gcd Q) := by
  intro i
  have hd : A.gcd Q ∣ A := Nat.gcd_dvd_left A Q
  have hq : A.gcd Q ∣ Q := Nat.gcd_dvd_right A Q
  have hm : A * (Q / A.gcd Q) = (A / A.gcd Q) * Q := by
    calc
      _ = (A.gcd Q * (A / A.gcd Q)) * (Q / A.gcd Q) := by
        rw [Nat.mul_div_cancel' hd]
      _ = (A / A.gcd Q) * (A.gcd Q * (Q / A.gcd Q)) := by ring
      _ = _ := by rw [Nat.mul_div_cancel' hq]
  have he : b + A * (i + Q / A.gcd Q) =
      (b + A * i) + (A / A.gcd Q) * Q := by rw [Nat.mul_add, hm]; omega
  change cyclicKernel M Q (b + A * (i + Q / A.gcd Q)) = _
  rw [he]
  simpa using (cyclicKernel_periodic M Q).nat_mul (A / A.gcd Q) (b + A * i)

lemma cyclicKernel_progression_prefix_bound {M : ℝ} (hM : 0 ≤ M) {Q : ℕ}
    (hQ : 0 < Q) (A b N : ℕ) :
    (∑ i ∈ range N, cyclicKernel M Q (b + A * i)) ≤
      (((N / (Q / A.gcd Q) : ℕ) : ℝ) + 1) *
        (2 * cyclicKernel M Q (cyclicDist (A.gcd Q) b) +
          2 * ((Q / A.gcd Q : ℕ) : ℝ) * (harmonic (Q / A.gcd Q) : ℝ)) := by
  have hg : 0 < A.gcd Q := Nat.gcd_pos_of_pos_right A hQ
  have hT : 0 < Q / A.gcd Q :=
    Nat.div_pos (Nat.le_of_dvd hQ (Nat.gcd_dvd_right A Q)) hg
  refine (periodic_nonneg_prefix_bound _ hT
    (cyclicKernel_progression_periodic M hQ A b)
    (fun i => cyclicKernel_nonneg hM Q (b + A * i)) N).trans ?_
  apply mul_le_mul_of_nonneg_left (cyclicKernel_progression_bound hM hQ A b)
  positivity

lemma card_near_cyclicDist_le (Q B : ℕ) :
    ((range Q).filter (fun t => cyclicDist Q t < B)).card ≤ 2 * B := by
  let s := (range Q).filter (fun t => t < B)
  let u := (range Q).filter (fun t => Q - t < B)
  have hsub : (range Q).filter (fun t => cyclicDist Q t < B) ⊆ s ∪ u := by
    intro t ht
    obtain ⟨htQ, htB⟩ := mem_filter.mp ht
    rw [cyclicDist, Nat.mod_eq_of_lt (mem_range.mp htQ)] at htB
    rcases min_lt_iff.mp htB with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨htQ, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨htQ, h⟩)
  have hs : s.card ≤ B := by
    calc
      s.card ≤ (range B).card := card_le_card (by
        intro t ht
        exact mem_range.mpr (mem_filter.mp ht).2)
      _ = B := card_range B
  have hu : u.card ≤ B := by
    have hm : Set.MapsTo (fun t => Q - t) u (range B) := by
      intro t ht
      exact mem_range.mpr (mem_filter.mp ht).2
    have hi : Set.InjOn (fun t => Q - t) u := by
      intro a ha b hb hab
      have haQ := mem_range.mp (mem_filter.mp ha).1
      have hbQ := mem_range.mp (mem_filter.mp hb).1
      dsimp only at hab
      omega
    simpa only [card_range] using card_le_card_of_injOn (fun t => Q - t) hm hi
  have hcard := (card_le_card hsub).trans (card_union_le s u)
  omega

lemma weighted_cyclicKernel_bound {M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E)
    {Q B : ℕ} (hQ : 0 < Q) (hB : 0 < B) (w : ℕ → ℝ)
    (hw0 : w 0 = 0) (hw : ∀ t < Q, 0 ≤ w t) (hwE : ∀ t < Q, w t ≤ E)
    (hwsum : ∑ t ∈ range Q, w t ≤ 1) :
    (∑ t ∈ range Q, w t * cyclicKernel M Q t) ≤
      2 * E * Q * B + (Q : ℝ) / B := by
  have hpoint (t : ℕ) (ht : t ∈ range Q) :
      w t * cyclicKernel M Q t ≤
        (if cyclicDist Q t < B then E * Q else 0) + w t * ((Q : ℝ) / B) := by
    have htQ := mem_range.mp ht
    have hwt := hw t htQ
    by_cases hnear : cyclicDist Q t < B
    · rw [if_pos hnear]
      have hsmall : w t * cyclicKernel M Q t ≤ E * Q := by
        by_cases hz : cyclicDist Q t = 0
        · have ht0 : t = 0 := by
            have hm := (cyclicDist_eq_zero_iff hQ t).mp hz
            rwa [Nat.mod_eq_of_lt htQ] at hm
          rw [ht0, hw0, zero_mul]
          positivity
        · have hd1 : (1 : ℝ) ≤ cyclicDist Q t := by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
          have hk := (cyclicKernel_le_div (M := M) hz).trans
            (div_le_self (by positivity : (0 : ℝ) ≤ Q) hd1)
          exact mul_le_mul (hwE t htQ) hk (cyclicKernel_nonneg hM Q t) hE
      exact hsmall.trans (le_add_of_nonneg_right (by positivity))
    · rw [if_neg hnear, zero_add]
      have hd : B ≤ cyclicDist Q t := by omega
      have hdn : cyclicDist Q t ≠ 0 := by omega
      have hbr : (0 : ℝ) < B := by exact_mod_cast hB
      have hk := (cyclicKernel_le_div (M := M) hdn).trans
        (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ Q)
          hbr (by exact_mod_cast hd))
      exact mul_le_mul_of_nonneg_left hk hwt
  have hs := sum_le_sum hpoint
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, ← sum_mul] at hs
  have hc : (((range Q).filter (fun t => cyclicDist Q t < B)).card : ℝ) ≤ 2 * B := by
    exact_mod_cast card_near_cyclicDist_le Q B
  have hnear := mul_le_mul_of_nonneg_right hc (mul_nonneg hE (Nat.cast_nonneg Q))
  have hfar := mul_le_mul_of_nonneg_right hwsum (by positivity : 0 ≤ (Q : ℝ) / B)
  nlinarith

lemma weighted_cyclicKernel_unit_bound {M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E)
    {Q B A : ℕ} (hQ : 0 < Q) (hB : 0 < B) (hA : A.Coprime Q) (w : ℕ → ℝ)
    (hw0 : w 0 = 0) (hw : ∀ t < Q, 0 ≤ w t) (hwE : ∀ t < Q, w t ≤ E)
    (hwsum : ∑ t ∈ range Q, w t ≤ 1) :
    (∑ t ∈ range Q, w t * cyclicKernel M Q (A * t)) ≤
      2 * E * Q * B + (Q : ℝ) / B := by
  let I : ℕ := ((A : ZMod Q)⁻¹).val
  have hIA : I * A ≡ 1 [MOD Q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_mul, Nat.cast_one] using ZMod.val_inv_mul hA
  have hI : I.Coprime Q := Nat.coprime_of_mul_modEq_one A hIA
  let v : ℕ → ℝ := fun t => w ((I * t) % Q)
  have hvsum : (∑ t ∈ range Q, v t) = ∑ t ∈ range Q, w t := by
    simpa only [zero_add] using sum_range_affine_mod hQ hI 0 w
  have hbound := weighted_cyclicKernel_bound hM hE hQ hB v
    (by simpa [v] using hw0)
    (fun t ht => hw _ (Nat.mod_lt _ hQ))
    (fun t ht => hwE _ (Nat.mod_lt _ hQ))
    (by rwa [hvsum])
  have he : (∑ t ∈ range Q, w t * cyclicKernel M Q (A * t)) =
      ∑ t ∈ range Q, v t * cyclicKernel M Q t := by
    calc
      _ = ∑ t ∈ range Q, v ((A * t) % Q) * cyclicKernel M Q ((A * t) % Q) := by
        apply sum_congr rfl
        intro t ht
        have hm : I * ((A * t) % Q) ≡ t [MOD Q] := by
          exact ((Nat.mod_modEq (A * t) Q).mul_left I).trans
            (by simpa only [Nat.mul_assoc, one_mul] using hIA.mul_right t)
        have heq : (I * ((A * t) % Q)) % Q = t := by
          simpa only [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp ht)] using hm
        simp only [v, heq, cyclicKernel_mod]
      _ = _ := by
        simpa only [zero_add] using sum_range_affine_mod hQ hA 0
          (fun t => v t * cyclicKernel M Q t)
  rw [he]
  exact hbound

end P259


/- FibreArithmetic -/

open scoped BigOperators

namespace P259

/-- The lifts that remain in a specified residue class. -/
def decimalLifts (Q M a u : ℕ) : Finset (ZMod 10) :=
  Finset.univ.filter (fun j => (u + j.val * Q) % M = a % M)

lemma decimalLifts_congr {Q M a u : ℕ} (hM : 0 < M)
    {i j : ZMod 10} (hi : i ∈ decimalLifts Q M a u)
    (hj : j ∈ decimalLifts Q M a u) :
    i.val ≡ j.val [MOD M / M.gcd Q] := by
  have hi' : u + i.val * Q ≡ a [MOD M] := (Finset.mem_filter.mp hi).2
  have hj' : u + j.val * Q ≡ a [MOD M] := (Finset.mem_filter.mp hj).2
  exact (Nat.ModEq.add_left_cancel' u (hi'.trans hj'.symm)).cancel_right_div_gcd hM

lemma decimalLifts_card_le {Q M a u r : ℕ} (hM : 0 < M)
    (hr : r = M / M.gcd Q) (hr0 : 0 < r) (hr10 : r ∣ 10) :
    (decimalLifts Q M a u).card ≤ 10 / r := by
  have hmap : Set.MapsTo (fun j : ZMod 10 => j.val / r)
      (decimalLifts Q M a u) (Finset.range (10 / r)) := by
    intro j hj
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hr0).mpr
    rw [Nat.div_mul_cancel hr10]
    exact j.val_lt
  have hinj : Set.InjOn (fun j : ZMod 10 => j.val / r)
      (decimalLifts Q M a u) := by
    intro i hi j hj hij
    change i.val / r = j.val / r at hij
    have he : i.val % r = j.val % r := by
      rw [hr]
      exact decimalLifts_congr hM hi hj
    have hv : i.val = j.val := by
      calc
        i.val = i.val % r + r * (i.val / r) := (Nat.mod_add_div _ _).symm
        _ = j.val % r + r * (j.val / r) := by rw [he, hij]
        _ = j.val := Nat.mod_add_div _ _
    exact ZMod.val_injective 10 hv
  simpa only [Finset.card_range] using
    Finset.card_le_card_of_injOn (fun j : ZMod 10 => j.val / r) hmap hinj

lemma decimalLifts_empty_of_not_congr {Q M d a u : ℕ} (hdQ : d ∣ Q) (hdM : d ∣ M)
    (hu : u % d ≠ a % d) : decimalLifts Q M a u = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  have h' : u + j.val * Q ≡ a [MOD M] := (Finset.mem_filter.mp hj).2
  have h : u + j.val * Q ≡ a [MOD d] := h'.of_dvd hdM
  apply hu
  change (u + j.val * Q) % d = a % d at h
  have hm : (j.val * Q) % d = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdQ j.val)
  rwa [Nat.add_mod, hm, add_zero, Nat.mod_mod] at h

lemma gcd_decimal_growth (Q k : ℕ) :
    Q.gcd k ∣ (10 * Q).gcd k ∧ (10 * Q).gcd k ∣ 10 * Q.gcd k := by
  constructor
  · exact Nat.gcd_dvd_gcd_of_dvd_left k (dvd_mul_left Q 10)
  · have h := Nat.gcd_dvd_gcd_of_dvd_right (10 * Q) (dvd_mul_left k 10)
    simpa only [Nat.gcd_mul_left] using h

lemma gcd_decimal_nested (Q k : ℕ) : ((10 * Q).gcd k).gcd Q = Q.gcd k := by
  calc
    ((10 * Q).gcd k).gcd Q = ((10 * Q).gcd Q).gcd k := Nat.gcd_right_comm _ _ _
    _ = Q.gcd k := by rw [Nat.gcd_mul_left_left]

lemma decimal_gcd_ratio {Q k : ℕ} (hQ : 0 < Q) (hk : ¬10 ∣ k) :
    let r := (10 * Q).gcd k / Q.gcd k
    0 < r ∧ r ∣ 10 ∧ (r = 1 ∨ r = 2 ∨ r = 5) ∧
      (10 * Q).gcd k = r * Q.gcd k := by
  dsimp
  have hd : 0 < Q.gcd k := Nat.gcd_pos_of_pos_left k hQ
  have hD : 0 < (10 * Q).gcd k := Nat.gcd_pos_of_pos_left k (by positivity)
  obtain ⟨hg, hg10⟩ := gcd_decimal_growth Q k
  have he := Nat.div_mul_cancel hg
  have hr0 : 0 < (10 * Q).gcd k / Q.gcd k :=
    Nat.div_pos (Nat.le_of_dvd hD hg) hd
  have hr10 : (10 * Q).gcd k / Q.gcd k ∣ 10 := by
    rw [← he] at hg10
    exact Nat.dvd_of_mul_dvd_mul_right hd hg10
  have hrk : (10 * Q).gcd k / Q.gcd k ∣ k :=
    (Nat.div_dvd_of_dvd hg).trans (Nat.gcd_dvd_right _ _)
  have hrne : (10 * Q).gcd k / Q.gcd k ≠ 10 := by
    intro h
    apply hk
    rwa [h] at hrk
  have hrle : (10 * Q).gcd k / Q.gcd k ≤ 10 := Nat.le_of_dvd (by decide) hr10
  have hvalues : (10 * Q).gcd k / Q.gcd k = 1 ∨
      (10 * Q).gcd k / Q.gcd k = 2 ∨ (10 * Q).gcd k / Q.gcd k = 5 := by
    interval_cases h : (10 * Q).gcd k / Q.gcd k <;> norm_num [h] at *
  exact ⟨hr0, hr10, hvalues, he.symm⟩

lemma decimal_gcd_lift_modulus (δ L k : ℕ) :
    (10 ^ δ * ((10 * 10 ^ L).gcd k)).gcd (10 ^ (δ + L)) =
      10 ^ δ * ((10 ^ L).gcd k) := by
  rw [pow_add, Nat.gcd_mul_left, gcd_decimal_nested]

end P259


/- Fibre -/

open scoped BigOperators

namespace P259

noncomputable def fourierFibre (k M a : ℕ) : ℝ :=
  ∑ h ∈ Finset.range (10 ^ k), if h % M = a % M then ‖decimalFourier k h‖ else 0

lemma fourierFibre_nonneg (k M a : ℕ) : 0 ≤ fourierFibre k M a := by
  apply Finset.sum_nonneg
  intro h hh
  split_ifs <;> positivity

lemma decimalFourier_nat_mod (k a : ℕ) :
    decimalFourier k ((a % 10 ^ k : ℕ) : ℤ) = decimalFourier k a := by
  have h := decimalFourier_mod k (a : ℤ)
  norm_cast at h ⊢

lemma fourierFibre_base (k a : ℕ) :
    fourierFibre k (10 ^ k) a = ‖decimalFourier k a‖ := by
  unfold fourierFibre
  have hq : 0 < 10 ^ k := by positivity
  rw [Finset.sum_eq_single (a % 10 ^ k)]
  · simp only [Nat.mod_mod, ite_true, decimalFourier_nat_mod]
  · intro h hh hne
    have hh' : h < 10 ^ k := Finset.mem_range.mp hh
    simp only [Nat.mod_eq_of_lt hh', if_neg hne]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (Nat.mod_lt a hq))).elim

lemma fourierFibre_succ (k M a : ℕ) :
    fourierFibre (k + 1) M a =
      ∑ u ∈ Finset.range (10 ^ k), ‖decimalFourier k u‖ *
        ((∑ j ∈ decimalLifts (10 ^ k) M a u,
          ‖digitSample 10 (decimalRoot (k + 1) u) j‖) / 10) := by
  unfold fourierFibre
  rw [pow_succ, sum_blocks, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  rw [← sum_zmod_val 10]
  unfold decimalLifts
  rw [Finset.sum_filter, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hc : (10 ^ k * j.val + u : ℕ) = u + j.val * 10 ^ k := by ring
  rw [hc]
  split_ifs with h
  · have hl := norm_decimalFourier_lift k (u : ℤ) (j.val : ℤ)
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hl
    push_cast at hl
    push_cast
    rw [hl]
    ring
  · simp

lemma fourierFibre_step {η : ℝ}
    (hη : ∀ R : ℕ, 2 ≤ R → R ≤ 10 →
      ∀ s : Finset (ZMod 10), s.card ≤ R → ∀ z : ℂ, ‖z‖ = 1 →
        (∑ j ∈ s, ‖digitSample 10 z j‖) / 10 ≤ (R : ℝ) ^ η)
    (k M d r a : ℕ) (hM : 0 < M) (hdQ : d ∣ 10 ^ k) (hdM : d ∣ M)
    (hr : r = M / M.gcd (10 ^ k)) (hr0 : 0 < r) (hr10 : r ∣ 10)
    (hR2 : 2 ≤ 10 / r) (hR10 : 10 / r ≤ 10) :
    fourierFibre (k + 1) M a ≤ ((10 / r : ℕ) : ℝ) ^ η * fourierFibre k d a := by
  rw [fourierFibre_succ]
  unfold fourierFibre
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u hu
  by_cases hcong : u % d = a % d
  · rw [if_pos hcong]
    have hcard := decimalLifts_card_le (Q := 10 ^ k) (M := M) (a := a) (u := u)
      hM hr hr0 hr10
    have hb := hη (10 / r) hR2 hR10 _ hcard (decimalRoot (k + 1) u)
      (norm_decimalRoot _ _)
    exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (mul_comm _ _)
  · rw [if_neg hcong, mul_zero,
      decimalLifts_empty_of_not_congr hdQ hdM hcong]
    simp

/-- Composite-base fiber induction, keeping the gcd visible until the endpoint. -/
lemma fourierFibre_gcd_bound {η : ℝ}
    (hη : ∀ R : ℕ, 2 ≤ R → R ≤ 10 →
      ∀ s : Finset (ZMod 10), s.card ≤ R → ∀ z : ℂ, ‖z‖ = 1 →
        (∑ j ∈ s, ‖digitSample 10 z j‖) / 10 ≤ (R : ℝ) ^ η)
    (δ L k a : ℕ) (hk : ¬10 ∣ k) :
    fourierFibre (δ + L) (10 ^ δ * (10 ^ L).gcd k) a ≤
      ((10 : ℝ) ^ L / ((10 ^ L).gcd k : ℝ)) ^ η * ‖decimalFourier δ a‖ := by
  induction L with
  | zero => simp [fourierFibre_base]
  | succ L ih =>
    let d := (10 ^ L).gcd k
    let D := (10 * 10 ^ L).gcd k
    let r := D / d
    have hd0 : 0 < d := Nat.gcd_pos_of_pos_left k (by positivity)
    have hD0 : 0 < D := Nat.gcd_pos_of_pos_left k (by positivity)
    obtain ⟨hr0, hr10, hrvals, hDr⟩ := decimal_gcd_ratio (Q := 10 ^ L) (k := k)
      (by positivity) hk
    change 0 < r at hr0
    change r ∣ 10 at hr10
    change r = 1 ∨ r = 2 ∨ r = 5 at hrvals
    change D = r * d at hDr
    have hR2 : 2 ≤ 10 / r := by rcases hrvals with h | h | h <;> rw [h] <;> decide
    have hR10 : 10 / r ≤ 10 := Nat.div_le_self _ _
    have hM : 0 < 10 ^ δ * D := Nat.mul_pos (by positivity) hD0
    have hdQ : 10 ^ δ * d ∣ 10 ^ (δ + L) := by
      rw [pow_add]
      exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left _ _)
    have hdM : 10 ^ δ * d ∣ 10 ^ δ * D :=
      Nat.mul_dvd_mul_left _ (gcd_decimal_growth (10 ^ L) k).1
    have hratio : r = (10 ^ δ * D) / (10 ^ δ * D).gcd (10 ^ (δ + L)) := by
      rw [decimal_gcd_lift_modulus]
      exact (Nat.mul_div_mul_left _ _ (by positivity : 0 < 10 ^ δ)).symm
    have hs := fourierFibre_step hη (δ + L) (10 ^ δ * D) (10 ^ δ * d) r a
      hM hdQ hdM hratio hr0 hr10 hR2 hR10
    have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
    have hRcast : ((10 / r : ℕ) : ℝ) = 10 / (r : ℝ) := by
      exact Nat.cast_div hr10 hrR
    have hprod : ((10 / r : ℕ) : ℝ) * ((10 : ℝ) ^ L / (d : ℝ)) =
        (10 : ℝ) ^ (L + 1) / (D : ℝ) := by
      rw [hRcast, hDr, Nat.cast_mul, pow_succ]
      field_simp
    have he : ((10 / r : ℕ) : ℝ) ^ η *
        (((10 : ℝ) ^ L / (d : ℝ)) ^ η * ‖decimalFourier δ a‖) =
        ((10 : ℝ) ^ (L + 1) / (D : ℝ)) ^ η * ‖decimalFourier δ a‖ := by
      rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity), hprod]
    have hb := hs.trans (mul_le_mul_of_nonneg_left ih (Real.rpow_nonneg (by positivity) _))
    rw [he] at hb
    simpa only [Nat.add_assoc, pow_succ', d, D] using hb

lemma exists_fourierFibre_bound :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      ∀ δ L k a : ℕ, k ∣ 10 ^ L → ¬10 ∣ k →
        fourierFibre (δ + L) (k * 10 ^ δ) a ≤
          ((10 : ℝ) ^ L / (k : ℝ)) ^ η * ‖decimalFourier δ a‖ := by
  obtain ⟨η, hη0, hηhalf, hη⟩ := exists_digitSample_contraction
  refine ⟨η, hη0, hηhalf, ?_⟩
  intro δ L k a hk hk10
  have h := fourierFibre_gcd_bound hη δ L k a hk10
  rwa [Nat.gcd_eq_right hk, Nat.mul_comm (10 ^ δ) k] at h

end P259


/- FourierEstimates -/

open scoped BigOperators

namespace P259

lemma decimal_normalization (c : ℝ) (L : ℕ) :
    ((10 : ℝ) ^ L)⁻¹ * (10 * (10 : ℝ) ^ ((1 - c) * L)) =
      10 * (10 : ℝ) ^ (-c * L) := by
  have hp : ((10 : ℝ) ^ ((1 - c) * L)) / (10 : ℝ) ^ L =
      (10 : ℝ) ^ (-c * L) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub (by norm_num)]
    congr 1
    ring
  calc
    _ = 10 * ((10 : ℝ) ^ ((1 - c) * L) / (10 : ℝ) ^ L) := by ring
    _ = _ := by rw [hp]

lemma norm_decimalFourier_of_block_bound {c : ℝ}
    (h : ∀ (L : ℕ) (z : ℂ), ‖z‖ = 1 →
      ‖blockPolynomial L z‖ ≤ 10 * (10 : ℝ) ^ ((1 - c) * L))
    (L : ℕ) (a : ℤ) :
    ‖decimalFourier L a‖ ≤ 10 * (10 : ℝ) ^ (-c * L) := by
  rw [decimalFourier_eq_blockPolynomial, norm_mul, norm_inv, norm_pow]
  norm_num only [Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left (h L _ (norm_decimalRoot _ _)) (by positivity)).trans_eq
    (decimal_normalization c L)

lemma exists_decimalFourier_saving :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 / 100 ∧
      ∀ c ≤ c₀, ∀ (L : ℕ) (a : ℤ),
        ‖decimalFourier L a‖ ≤ 10 * (10 : ℝ) ^ (-c * L) := by
  obtain ⟨c₀, hc0, hcsmall, hc⟩ := exists_blockPolynomial_saving
  exact ⟨c₀, hc0, hcsmall, fun c hcc => norm_decimalFourier_of_block_bound (hc c hcc)⟩

/-- An optimized integer split of the weighted kernel uses only a ceiling. -/
lemma weighted_cyclicKernel_saving {M X : ℝ} (hM : 0 ≤ M) (hX : 1 ≤ X)
    {Q A : ℕ} (hQ : 0 < Q) (hA : A.Coprime Q) (w : ℕ → ℝ)
    (hw0 : w 0 = 0) (hw : ∀ t < Q, 0 ≤ w t)
    (hwX : ∀ t < Q, w t ≤ 100 / X ^ 2)
    (hwsum : ∑ t ∈ Finset.range Q, w t ≤ 1) :
    (∑ t ∈ Finset.range Q, w t * cyclicKernel M Q (A * t)) ≤
      401 * Q / X := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  let B : ℕ := ⌈X⌉₊
  have hB : 0 < B := Nat.ceil_pos.mpr hXpos
  have hXB : X ≤ (B : ℝ) := Nat.le_ceil X
  have hBX : (B : ℝ) ≤ 2 * X := by
    have h := Nat.ceil_lt_add_one hXpos.le
    change (B : ℝ) < X + 1 at h
    linarith
  have h := weighted_cyclicKernel_unit_bound hM (by positivity : 0 ≤ 100 / X ^ 2)
    hQ hB hA w hw0 hw hwX hwsum
  have hnear : 2 * (100 / X ^ 2) * (Q : ℝ) * (B : ℝ) ≤ 400 * Q / X := by
    calc
      _ ≤ 2 * (100 / X ^ 2) * (Q : ℝ) * (2 * X) :=
        mul_le_mul_of_nonneg_left hBX (by positivity)
      _ = _ := by field_simp; ring
  have hfar : (Q : ℝ) / B ≤ (Q : ℝ) / X :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg Q) hXpos hXB
  exact (h.trans (add_le_add hnear hfar)).trans_eq (by ring)

lemma decimalFourier_weighted_kernel_bound {c M : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hF : ∀ (L : ℕ) (a : ℤ),
      ‖decimalFourier L a‖ ≤ 10 * (10 : ℝ) ^ (-c * L))
    {L A : ℕ} (hL : 0 < L) (hA : A.Coprime (10 ^ L)) :
    (∑ a ∈ Finset.range (10 ^ L), ‖decimalFourier L a‖ ^ 2 *
      cyclicKernel M (10 ^ L) (A * a)) ≤
        401 * (10 : ℝ) ^ ((1 - c) * L) := by
  let X : ℝ := (10 : ℝ) ^ (c * L)
  have hX : 1 ≤ X := Real.one_le_rpow (by norm_num) (mul_nonneg hc (Nat.cast_nonneg L))
  have hscale : (10 : ℝ) ^ (-c * L) = 1 / X := by
    dsimp [X]
    rw [show -c * (L : ℝ) = -(c * L) by ring, Real.rpow_neg (by norm_num), one_div]
  have hw0 : ‖decimalFourier L (0 : ℕ)‖ ^ 2 = 0 := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
    simp
  have hwX (t : ℕ) (ht : t < 10 ^ L) :
      ‖decimalFourier L t‖ ^ 2 ≤ 100 / X ^ 2 := by
    have h := hF L t
    rw [hscale] at h
    have hs := sq_le_sq₀ (norm_nonneg (decimalFourier L t))
      (by positivity : 0 ≤ 10 * (1 / X))
    have hsq := hs.mpr h
    calc
      _ ≤ (10 * (1 / X)) ^ 2 := hsq
      _ = _ := by ring
  have h := weighted_cyclicKernel_saving hM hX (by positivity) hA
    (fun t => ‖decimalFourier L t‖ ^ 2) hw0 (fun t ht => sq_nonneg _) hwX
    (decimalFourier_parseval L).le
  have he : ((10 : ℝ) ^ L) / X = (10 : ℝ) ^ ((1 - c) * L) := by
    dsimp [X]
    rw [← Real.rpow_natCast, ← Real.rpow_sub (by norm_num)]
    congr 1
    ring
  push_cast at h
  calc
    _ ≤ 401 * (10 : ℝ) ^ L / X := h
    _ = 401 * ((10 : ℝ) ^ L / X) := by ring
    _ = _ := by rw [he]

end P259


/- Divisor -/

open scoped BigOperators

namespace P259

/-- A geometric sequence dominates the successor function with an elementary constant. -/
lemma exists_successor_le_geometric {b : ℝ} (hb : 1 < b) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ k : ℕ, (k + 1 : ℝ) ≤ A * b ^ k := by
  let A : ℝ := max 1 (1 / (b - 1))
  have hA : 1 ≤ A := le_max_left _ _
  have hAδ : 1 ≤ A * (b - 1) := by
    apply (div_le_iff₀ (by linarith : 0 < b - 1)).mp
    exact le_max_right _ _
  refine ⟨A, hA, ?_⟩
  intro k
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hbern := one_add_mul_sub_le_pow (by linarith : -1 ≤ b) k
  calc
    (k + 1 : ℝ) ≤ A * (1 + (k : ℝ) * (b - 1)) := by nlinarith only [hA, hAδ, hk]
    _ ≤ A * b ^ k := mul_le_mul_of_nonneg_left hbern (by linarith)

/-- A finite prime threshold absorbs every exponent factor at large primes. -/
lemma exists_rpow_prime_threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ p : ℕ, M ≤ p → 2 ≤ (p : ℝ) ^ ε := by
  obtain ⟨M, hM⟩ := exists_nat_ge ((2 : ℝ) ^ ε⁻¹)
  refine ⟨M, ?_⟩
  intro p hp
  have hMp : (M : ℝ) ≤ p := by exact_mod_cast hp
  have hle := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
    (hM.trans hMp) hε.le
  simpa only [Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 2) hε.ne'] using hle

lemma prime_power_exponent_bound {ε A : ℝ} (hε : 0 < ε)
    (hA : 1 ≤ A) (hsmall : ∀ k : ℕ, (k + 1 : ℝ) ≤ A * ((2 : ℝ) ^ ε) ^ k)
    (M : ℕ) (hM : ∀ p : ℕ, M ≤ p → 2 ≤ (p : ℝ) ^ ε)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (k + 1 : ℝ) ≤ (if p < M then A else 1) * ((p : ℝ) ^ ε) ^ k := by
  by_cases hpm : p < M
  · rw [if_pos hpm]
    apply (hsmall k).trans
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) _ k
    exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp.two_le) hε.le
  · rw [if_neg hpm, one_mul]
    calc
      (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).succ_le
      _ ≤ ((p : ℝ) ^ ε) ^ k := pow_le_pow_left₀ (by norm_num) (hM p (by omega)) k

lemma prod_small_prime_constants_le (n M : ℕ) (A : ℝ) (hA : 1 ≤ A) :
    (∏ p ∈ n.primeFactors, if p < M then A else 1) ≤ A ^ M := by
  have hcard : (n.primeFactors.filter (fun p => p < M)).card ≤ M := by
    calc
      _ ≤ (Finset.range M).card := Finset.card_le_card (by
        intro p hp
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      _ = M := Finset.card_range M
  calc
    (∏ p ∈ n.primeFactors, if p < M then A else 1) =
        A ^ (n.primeFactors.filter (fun p => p < M)).card := by
      rw [Finset.prod_ite]
      simp
    _ ≤ A ^ M := pow_le_pow_right₀ hA hcard

lemma prod_prime_factor_rpow (n : ℕ) (hn : n ≠ 0) (ε : ℝ) :
    (∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p) = (n : ℝ) ^ ε := by
  have hterm (p : ℕ) : ((p : ℝ) ^ ε) ^ n.factorization p =
      ((p : ℝ) ^ n.factorization p) ^ ε := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p),
      mul_comm ε (n.factorization p : ℝ), Real.rpow_natCast_mul (Nat.cast_nonneg p)]
  simp_rw [hterm]
  rw [Real.finsetProd_rpow _ _ (by intro p hp; positivity)]
  congr 1
  exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm

/-- The elementary subpower divisor bound, valid with an arbitrary positive exponent. -/
lemma exists_card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨A, hA, hsmall⟩ := exists_successor_le_geometric
    (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hε)
  obtain ⟨M, hM⟩ := exists_rpow_prime_threshold hε
  refine ⟨A ^ M, pow_pos (by linarith) _, ?_⟩
  intro n hn
  have hpoint (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p + 1 : ℝ) ≤
        (if p < M then A else 1) * ((p : ℝ) ^ ε) ^ n.factorization p :=
    prime_power_exponent_bound hε hA hsmall M hM (Nat.prime_of_mem_primeFactors hp) _
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, (n.factorization p + 1 : ℝ) := by
      rw [Nat.card_divisors hn.ne']
      push_cast
      rfl
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < M then A else 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
      exact Finset.prod_le_prod (fun p hp => by positivity) hpoint
    _ = (∏ p ∈ n.primeFactors, if p < M then A else 1) * (n : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib, prod_prime_factor_rpow n hn.ne']
    _ ≤ A ^ M * (n : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_right (prod_small_prime_constants_le n M A hA)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)

end P259


/- DivisorExtra -/

open scoped BigOperators

namespace P259

/-- The first coordinate injects every positive product fiber into the divisors. -/
lemma card_mul_fiber_le_divisors (S : Finset (ℕ × ℕ)) (a : ℕ) (ha : 0 < a) :
    (S.filter (fun x => x.1 * x.2 = a)).card ≤ a.divisors.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro x hx
    have hxa := (Finset.mem_filter.mp hx).2
    exact Nat.mem_divisors.mpr ⟨⟨x.2, hxa.symm⟩, ha.ne'⟩
  · intro x hx y hy hxy
    have hxa := (Finset.mem_filter.mp hx).2
    have hya := (Finset.mem_filter.mp hy).2
    have hxp : 0 < x.1 := by
      by_contra h
      have hzero : x.1 = 0 := by omega
      simp only [hzero, zero_mul] at hxa
      omega
    apply Prod.ext hxy
    have hp : x.1 * x.2 = x.1 * y.2 := by
      calc
        x.1 * x.2 = a := hxa
        _ = y.1 * y.2 := hya.symm
        _ = x.1 * y.2 := by rw [hxy]
    exact Nat.eq_of_mul_eq_mul_left hxp hp

lemma card_positive_pairs_le_sum_divisors (S : Finset (ℕ × ℕ)) (T : Finset ℕ)
    (hpos : ∀ a ∈ T, 0 < a) (hmap : ∀ x ∈ S, x.1 * x.2 ∈ T) :
    S.card ≤ ∑ a ∈ T, a.divisors.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : ℕ × ℕ => x.1 * x.2) hmap]
  exact Finset.sum_le_sum (fun a ha => card_mul_fiber_le_divisors S a (hpos a ha))

/-- The divisor bound transfers a sparse set of products to a sparse set of pairs. -/
lemma exists_card_pairs_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (S : Finset (ℕ × ℕ)) (T : Finset ℕ),
      (∀ a ∈ T, 0 < a ∧ a ≤ X) → (∀ x ∈ S, x.1 * x.2 ∈ T) →
      (S.card : ℝ) ≤ C * (X : ℝ) ^ ε * T.card := by
  obtain ⟨C, hC, hdiv⟩ := exists_card_divisors_le_rpow hε
  refine ⟨C, hC, ?_⟩
  intro X S T hT hmap
  calc
    (S.card : ℝ) ≤ (∑ a ∈ T, a.divisors.card : ℕ) := by
      exact_mod_cast card_positive_pairs_le_sum_divisors S T (fun a ha => (hT a ha).1) hmap
    _ = ∑ a ∈ T, (a.divisors.card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _a ∈ T, C * (X : ℝ) ^ ε := by
      apply Finset.sum_le_sum
      intro a ha
      exact (hdiv a (hT a ha).1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg a) (by exact_mod_cast (hT a ha).2) hε.le) hC.le)
    _ = C * (X : ℝ) ^ ε * T.card := by simp [mul_comm]

end P259


/- DecimalDivisors -/

open scoped BigOperators

namespace P259

/-- After removing complete decimal factors, a divisor of a decimal power has one prime base. -/
lemma decimal_divisor_is_prime_power_divisor (L k : ℕ)
    (hk : k ∣ 10 ^ L) (h10 : ¬ 10 ∣ k) : k ∣ 2 ^ L ∨ k ∣ 5 ^ L := by
  have hprod : k ∣ 2 ^ L * 5 ^ L := by
    simpa only [← mul_pow, show (2 : ℕ) * 5 = 10 by decide] using hk
  by_cases h2 : 2 ∣ k
  · have h5 : ¬ 5 ∣ k := by
      intro h
      exact h10 ((by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2 h)
    exact Or.inl (((by decide : Nat.Prime 5).coprime_pow_of_not_dvd h5).dvd_of_dvd_mul_right hprod)
  · exact Or.inr ((Nat.prime_two.coprime_pow_of_not_dvd h2).dvd_of_dvd_mul_left hprod)

lemma decimal_divisor_le_five_pow (L k : ℕ)
    (hk : k ∣ 10 ^ L) (h10 : ¬ 10 ∣ k) : k ≤ 5 ^ L := by
  rcases decimal_divisor_is_prime_power_divisor L k hk h10 with h2 | h5
  · exact (Nat.le_of_dvd (by positivity) h2).trans (Nat.pow_le_pow_left (by decide) L)
  · exact Nat.le_of_dvd (by positivity) h5

/-- The unbalanced divisors of 10^L: powers of two or powers of five. -/
def unbalancedDecimalDivisors (L : ℕ) : Finset ℕ :=
  (10 ^ L).divisors.filter (fun k => ¬ 10 ∣ k)

lemma mem_unbalancedDecimalDivisors {L k : ℕ} :
    k ∈ unbalancedDecimalDivisors L ↔ k ∣ 10 ^ L ∧ ¬ 10 ∣ k := by
  constructor
  · intro h
    obtain ⟨hdiv, h10⟩ := Finset.mem_filter.mp h
    exact ⟨(Nat.mem_divisors.mp hdiv).1, h10⟩
  · rintro ⟨hdiv, h10⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv, by positivity⟩, h10⟩

lemma unbalancedDecimalDivisors_subset (L : ℕ) :
    unbalancedDecimalDivisors L ⊆ (2 ^ L).divisors ∪ (5 ^ L).divisors := by
  intro k hk
  obtain ⟨hd, h10⟩ := mem_unbalancedDecimalDivisors.mp hk
  rcases decimal_divisor_is_prime_power_divisor L k hd h10 with h2 | h5
  · exact Finset.mem_union.mpr (Or.inl (Nat.mem_divisors.mpr ⟨h2, by positivity⟩))
  · exact Finset.mem_union.mpr (Or.inr (Nat.mem_divisors.mpr ⟨h5, by positivity⟩))

lemma card_unbalancedDecimalDivisors_le (L : ℕ) :
    (unbalancedDecimalDivisors L).card ≤ 2 * (L + 1) := by
  have h := (Finset.card_le_card (unbalancedDecimalDivisors_subset L)).trans
    (Finset.card_union_le (2 ^ L).divisors (5 ^ L).divisors)
  rw [Nat.divisors_prime_pow Nat.prime_two L,
    Nat.divisors_prime_pow (by decide : Nat.Prime 5) L] at h
  simp only [Finset.card_map, Finset.card_range] at h
  omega

lemma sum_unbalancedDecimalDivisors_rpow_le (L : ℕ) (α : ℝ) (hα : 0 ≤ α) :
    (∑ k ∈ unbalancedDecimalDivisors L, (k : ℝ) ^ α) ≤
      2 * (L + 1 : ℝ) * ((5 : ℝ) ^ L) ^ α := by
  have hpoint (k : ℕ) (hk : k ∈ unbalancedDecimalDivisors L) :
      (k : ℝ) ^ α ≤ ((5 : ℝ) ^ L) ^ α := by
    obtain ⟨hd, h10⟩ := mem_unbalancedDecimalDivisors.mp hk
    apply Real.rpow_le_rpow (Nat.cast_nonneg k) _ hα
    exact_mod_cast decimal_divisor_le_five_pow L k hd h10
  calc
    _ ≤ ∑ _k ∈ unbalancedDecimalDivisors L, ((5 : ℝ) ^ L) ^ α :=
      Finset.sum_le_sum hpoint
    _ = ((unbalancedDecimalDivisors L).card : ℝ) * ((5 : ℝ) ^ L) ^ α := by simp
    _ ≤ 2 * (L + 1 : ℝ) * ((5 : ℝ) ^ L) ^ α :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_unbalancedDecimalDivisors_le L)
        (Real.rpow_nonneg (by positivity) _)

lemma sum_unbalancedDecimalDivisors_fourier_weight (L : ℕ) (η : ℝ) (hη : η ≤ 1 / 2) :
    (∑ k ∈ unbalancedDecimalDivisors L, (k : ℝ) ^ (1 - 2 * η)) ≤
      2 * (L + 1 : ℝ) * (5 : ℝ) ^ ((1 - 2 * η) * L) := by
  have h := sum_unbalancedDecimalDivisors_rpow_le L (1 - 2 * η) (by linarith)
  simpa only [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 5), mul_comm (L : ℝ)] using h

end P259


/- DecimalDivisorsExtra -/

open scoped BigOperators

namespace P259

lemma five_rpow_le_ten_rpow_saving (L : ℕ) (α c : ℝ)
    (hα : 0 ≤ α) (hc : c ≤ α / 8) :
    (5 : ℝ) ^ (α * L) ≤ (10 : ℝ) ^ ((α - 2 * c) * L) := by
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hbase : (5 : ℝ) ^ (4 : ℕ) ≤ (10 : ℝ) ^ (3 : ℕ) := by norm_num
  have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (5 : ℝ) ^ (4 : ℕ))
    hbase (by positivity : 0 ≤ α * L / 4)
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 5),
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 10)] at h
  norm_num only [Nat.cast_ofNat] at h
  have he : (4 : ℝ) * (α * L / 4) = α * L := by ring
  rw [he] at h
  apply h.trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10)
  have hdiff : 0 ≤ (α - 8 * c) * L := mul_nonneg (by linarith) hL
  nlinarith only [hdiff]

/-- The one-prime divisor weights produce the exponential saving used in Type II. -/
lemma weighted_unbalancedDecimalDivisors_saving (δ L : ℕ) (η c : ℝ)
    (hη : η ≤ 1 / 2) (hc : c ≤ (1 - 2 * η) / 8) :
    (10 : ℝ) ^ ((δ : ℝ) + 2 * η * L) *
        (∑ k ∈ unbalancedDecimalDivisors L, (k : ℝ) ^ (1 - 2 * η)) ≤
      2 * (L + 1 : ℝ) * (10 : ℝ) ^ ((δ : ℝ) + L - 2 * c * L) := by
  have hsum := sum_unbalancedDecimalDivisors_fourier_weight L η hη
  have hfive := five_rpow_le_ten_rpow_saving L (1 - 2 * η) c (by linarith) hc
  calc
    _ ≤ (10 : ℝ) ^ ((δ : ℝ) + 2 * η * L) *
        (2 * (L + 1 : ℝ) * (5 : ℝ) ^ ((1 - 2 * η) * L)) :=
      mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (by norm_num) _)
    _ ≤ (10 : ℝ) ^ ((δ : ℝ) + 2 * η * L) *
        (2 * (L + 1 : ℝ) * (10 : ℝ) ^ (((1 - 2 * η) - 2 * c) * L)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
      exact mul_le_mul_of_nonneg_left hfive (by positivity)
    _ = 2 * (L + 1 : ℝ) * (10 : ℝ) ^ ((δ : ℝ) + L - 2 * c * L) := by
      rw [mul_left_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 10)]
      congr 2
      ring

end P259


/- Carry -/

open scoped BigOperators

namespace P259

/-- Final residue positions of a block, including the harmless closed endpoint. -/
def carryTail (Q B : ℕ) : Finset ℕ :=
  (Finset.range Q).filter (fun a => Q ≤ a + B)

lemma carryTail_eq_Ico {Q B : ℕ} (hB : B ≤ Q) :
    carryTail Q B = Finset.Ico (Q - B) Q := by
  ext a
  simp only [carryTail, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

lemma card_carryTail {Q B : ℕ} (hB : B ≤ Q) :
    (carryTail Q B).card = B := by
  rw [carryTail_eq_Ico hB, Nat.card_Ico]
  omega

/-- A completely explicit count of all possible carry products in a prefix. -/
lemma card_mod_carry_prefix (X Q B : ℕ) (hQ : 0 < Q) (hB : B ≤ Q) :
    ((Finset.range (X + 1)).filter (fun a => Q ≤ a % Q + B)).card ≤
      (X / Q + 1) * B := by
  let s := (Finset.range (X + 1)).filter (fun a => Q ≤ a % Q + B)
  let t := (Finset.range (X / Q + 1)).product (carryTail Q B)
  have hc : s.card ≤ t.card := by
    apply Finset.card_le_card_of_injOn (fun a => (a / Q, a % Q))
    · intro a ha
      obtain ⟨haX, hcarry⟩ := Finset.mem_filter.mp ha
      have haX' : a ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp haX)
      have hdiv : a / Q ≤ X / Q := Nat.div_le_div_right haX'
      change (a / Q, a % Q) ∈ (Finset.range (X / Q + 1)).product (carryTail Q B)
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hQ), hcarry⟩
    · intro a ha b hb hab
      have hd := congrArg Prod.fst hab
      have hm := congrArg Prod.snd hab
      have hda := Nat.mod_add_div a Q
      have hdb := Nat.mod_add_div b Q
      dsimp at hd hm
      rw [hd, hm] at hda
      omega
  change s.card ≤ ((Finset.range (X / Q + 1)).product (carryTail Q B)).card at hc
  rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_range, card_carryTail hB] at hc
  exact hc

lemma card_divisorsAntidiagonal (a : ℕ) :
    a.divisorsAntidiagonal.card = a.divisors.card := by
  rw [← Nat.map_div_right_divisors, Finset.card_map]

/-- Counting product representations costs precisely the divisor function. -/
lemma card_pairs_le_sum_divisors (P : Finset (ℕ × ℕ)) (A : Finset ℕ)
    (hP : ∀ x ∈ P, x.1 * x.2 ∈ A ∧ x.1 * x.2 ≠ 0) :
    P.card ≤ ∑ a ∈ A, a.divisors.card := by
  let f : ℕ × ℕ → Σ _ : ℕ, ℕ × ℕ := fun x => ⟨x.1 * x.2, x⟩
  have hc : P.card ≤ (A.sigma Nat.divisorsAntidiagonal).card := by
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      exact Finset.mem_sigma.mpr ⟨(hP x hx).1,
        Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (hP x hx).2⟩⟩
    · intro x hx y hy hxy
      exact congrArg Sigma.snd hxy
  simpa only [Finset.card_sigma, card_divisorsAntidiagonal] using hc

lemma card_pairs_le_real_card_mul (P : Finset (ℕ × ℕ)) (A : Finset ℕ) (D : ℝ)
    (hP : ∀ x ∈ P, x.1 * x.2 ∈ A ∧ x.1 * x.2 ≠ 0)
    (hD : ∀ a ∈ A, (a.divisors.card : ℝ) ≤ D) :
    (P.card : ℝ) ≤ (A.card : ℝ) * D := by
  have hc : (P.card : ℝ) ≤ ∑ a ∈ A, (a.divisors.card : ℝ) := by
    exact_mod_cast card_pairs_le_sum_divisors P A hP
  calc
    _ ≤ ∑ a ∈ A, (a.divisors.card : ℝ) := hc
    _ ≤ ∑ a ∈ A, D := Finset.sum_le_sum hD
    _ = (A.card : ℝ) * D := by simp

def badCarryProducts (μ ν ρ : ℕ) : Finset ℕ :=
  (Finset.range (10 ^ (μ + ν) + 1)).filter
    (fun a => 0 < a ∧ 10 ^ (μ + 2 * ρ) ≤ a % 10 ^ (μ + 2 * ρ) + 10 ^ (μ + ρ))

def badCarryPairs (μ ν ρ r : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 (10 ^ μ)).product (Finset.Icc 1 (10 ^ ν))).filter
    (fun x => 10 ^ (μ + 2 * ρ) ≤ (x.1 * x.2) % 10 ^ (μ + 2 * ρ) + x.1 * r)

lemma carry_shift_lt_width {μ ρ m r : ℕ} (hm : m ≤ 10 ^ μ) (hr : r < 10 ^ ρ) :
    m * r < 10 ^ (μ + ρ) := by
  rw [pow_add]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right r hm)
    (Nat.mul_lt_mul_of_pos_left hr (by positivity))

lemma badCarryPairs_product_mem {μ ν ρ r : ℕ} (hr : r < 10 ^ ρ)
    {x : ℕ × ℕ} (hx : x ∈ badCarryPairs μ ν ρ r) :
    x.1 * x.2 ∈ badCarryProducts μ ν ρ ∧ x.1 * x.2 ≠ 0 := by
  obtain ⟨hxbox, hcarry⟩ := Finset.mem_filter.mp hx
  obtain ⟨hm, hn⟩ := Finset.mem_product.mp hxbox
  obtain ⟨hm0, hmle⟩ := Finset.mem_Icc.mp hm
  obtain ⟨hn0, hnle⟩ := Finset.mem_Icc.mp hn
  have hpos : 0 < x.1 * x.2 := Nat.mul_pos (by omega) (by omega)
  have hbound : x.1 * x.2 ≤ 10 ^ (μ + ν) := by
    rw [pow_add]
    exact Nat.mul_le_mul hmle hnle
  have hshift := carry_shift_lt_width hmle hr
  refine ⟨?_, hpos.ne'⟩
  simp only [badCarryProducts, Finset.mem_filter, Finset.mem_range]
  omega

lemma card_badCarryProducts {μ ν ρ : ℕ} (hρ : 2 * ρ ≤ ν) :
    (badCarryProducts μ ν ρ).card ≤ 2 * 10 ^ (μ + ν - ρ) := by
  have hB : 10 ^ (μ + ρ) ≤ 10 ^ (μ + 2 * ρ) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hsub : badCarryProducts μ ν ρ ⊆
      (Finset.range (10 ^ (μ + ν) + 1)).filter
        (fun a => 10 ^ (μ + 2 * ρ) ≤ a % 10 ^ (μ + 2 * ρ) + 10 ^ (μ + ρ)) := by
    intro a ha
    obtain ⟨ha, _, hc⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨ha, hc⟩
  have hc := (Finset.card_le_card hsub).trans
    (card_mod_carry_prefix (10 ^ (μ + ν)) (10 ^ (μ + 2 * ρ))
      (10 ^ (μ + ρ)) (by positivity) hB)
  have hdiv : 10 ^ (μ + ν) / 10 ^ (μ + 2 * ρ) = 10 ^ (ν - 2 * ρ) := by
    rw [show μ + ν = (ν - 2 * ρ) + (μ + 2 * ρ) by omega, pow_add]
    exact Nat.mul_div_left _ (by positivity)
  rw [hdiv] at hc
  have hp : 1 ≤ 10 ^ (ν - 2 * ρ) := Nat.one_le_pow _ _ (by decide)
  have he : 10 ^ (ν - 2 * ρ) * 10 ^ (μ + ρ) = 10 ^ (μ + ν - ρ) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    _ ≤ (10 ^ (ν - 2 * ρ) + 1) * 10 ^ (μ + ρ) := hc
    _ ≤ (2 * 10 ^ (ν - 2 * ρ)) * 10 ^ (μ + ρ) := by
      exact Nat.mul_le_mul_right _ (by omega)
    _ = 2 * 10 ^ (μ + ν - ρ) := by rw [Nat.mul_assoc, he]

lemma card_badCarryPairs_le_divisor_sum {μ ν ρ r : ℕ} (hr : r < 10 ^ ρ) :
    (badCarryPairs μ ν ρ r).card ≤ ∑ a ∈ badCarryProducts μ ν ρ, a.divisors.card := by
  exact card_pairs_le_sum_divisors _ _ (fun x hx => badCarryPairs_product_mem hr hx)

lemma card_badCarryPairs_le {μ ν ρ r : ℕ} (hρ : 2 * ρ ≤ ν) (hr : r < 10 ^ ρ)
    {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ a : ℕ, 0 < a → a ≤ 10 ^ (μ + ν) → (a.divisors.card : ℝ) ≤ D) :
    ((badCarryPairs μ ν ρ r).card : ℝ) ≤ 2 * (10 : ℝ) ^ (μ + ν - ρ) * D := by
  have hc := card_pairs_le_real_card_mul (badCarryPairs μ ν ρ r)
    (badCarryProducts μ ν ρ) D (fun x hx => badCarryPairs_product_mem hr hx)
    (by
      intro a ha
      obtain ⟨ha, ha0, _⟩ := Finset.mem_filter.mp ha
      apply hD a ha0
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
  have hcard : ((badCarryProducts μ ν ρ).card : ℝ) ≤ 2 * (10 : ℝ) ^ (μ + ν - ρ) := by
    exact_mod_cast card_badCarryProducts hρ
  exact hc.trans (mul_le_mul_of_nonneg_right hcard hD0)


/-- The discrepancy created by truncating a positive-shift product correlation. -/
def carryError (k r : ℕ) (x : ℕ × ℕ) : ℂ :=
  parityChar (x.1 * (x.2 + r)) * parityChar (x.1 * x.2) -
    truncatedChar k (x.1 * (x.2 + r)) * truncatedChar k (x.1 * x.2)

lemma carryError_eq_zero {k r : ℕ} {x : ℕ × ℕ}
    (h : (x.1 * x.2) % 10 ^ k + x.1 * r < 10 ^ k) : carryError k r x = 0 := by
  unfold carryError
  rw [carry_cancellation_mul k x.1 x.2 r h, sub_self]

lemma norm_carryError_le_two (k r : ℕ) (x : ℕ × ℕ) : ‖carryError k r x‖ ≤ 2 := by
  unfold carryError
  calc
    _ ≤ ‖parityChar (x.1 * (x.2 + r)) * parityChar (x.1 * x.2)‖ +
        ‖truncatedChar k (x.1 * (x.2 + r)) * truncatedChar k (x.1 * x.2)‖ :=
      norm_sub_le _ _
    _ = 2 := by norm_num [norm_mul]

lemma sum_norm_carryError_le (μ ν ρ r : ℕ) (P : Finset (ℕ × ℕ))
    (hP : P ⊆ (Finset.Icc 1 (10 ^ μ)).product (Finset.Icc 1 (10 ^ ν))) :
    (∑ x ∈ P, ‖carryError (μ + 2 * ρ) r x‖) ≤
      2 * ((badCarryPairs μ ν ρ r).card : ℝ) := by
  let B := P.filter (fun x =>
    10 ^ (μ + 2 * ρ) ≤ (x.1 * x.2) % 10 ^ (μ + 2 * ρ) + x.1 * r)
  have heq : (∑ x ∈ B, ‖carryError (μ + 2 * ρ) r x‖) =
      ∑ x ∈ P, ‖carryError (μ + 2 * ρ) r x‖ := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hxb
    have hlt : (x.1 * x.2) % 10 ^ (μ + 2 * ρ) + x.1 * r < 10 ^ (μ + 2 * ρ) := by
      by_contra h
      exact hxb (Finset.mem_filter.mpr ⟨hx, by omega⟩)
    rw [carryError_eq_zero hlt, norm_zero]
  have hsub : B ⊆ badCarryPairs μ ν ρ r := by
    intro x hx
    obtain ⟨hxP, hc⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hP hxP, hc⟩
  have hcard : (B.card : ℝ) ≤ (badCarryPairs μ ν ρ r).card := by
    exact_mod_cast Finset.card_le_card hsub
  calc
    _ = ∑ x ∈ B, ‖carryError (μ + 2 * ρ) r x‖ := heq.symm
    _ ≤ ∑ x ∈ B, (2 : ℝ) := Finset.sum_le_sum (fun x hx => norm_carryError_le_two _ _ _)
    _ = (B.card : ℝ) * 2 := by simp
    _ ≤ 2 * ((badCarryPairs μ ν ρ r).card : ℝ) := by linarith

lemma sum_correlation_carry_error_le (μ ν ρ r : ℕ) (s t : Finset ℕ)
    (hs : s ⊆ Finset.Icc 1 (10 ^ μ)) (ht : t ⊆ Finset.Icc 1 (10 ^ ν)) :
    (∑ n ∈ t, ‖∑ m ∈ s, carryError (μ + 2 * ρ) r (m, n)‖) ≤
      2 * ((badCarryPairs μ ν ρ r).card : ℝ) := by
  have hP : s.product t ⊆ (Finset.Icc 1 (10 ^ μ)).product (Finset.Icc 1 (10 ^ ν)) := by
    intro x hx
    obtain ⟨hxs, hxt⟩ := Finset.mem_product.mp hx
    exact Finset.mem_product.mpr ⟨hs hxs, ht hxt⟩
  calc
    _ ≤ ∑ n ∈ t, ∑ m ∈ s, ‖carryError (μ + 2 * ρ) r (m, n)‖ := by
      exact Finset.sum_le_sum (fun n hn => norm_sum_le _ _)
    _ = ∑ x ∈ s.product t, ‖carryError (μ + 2 * ρ) r x‖ := by
      rw [Finset.product_eq_sprod, Finset.sum_product, Finset.sum_comm]
    _ ≤ _ := sum_norm_carryError_le μ ν ρ r (s.product t) hP

lemma sum_correlation_carry_error_le_divisor_bound {μ ν ρ r : ℕ}
    (hρ : 2 * ρ ≤ ν) (hr : r < 10 ^ ρ) (s t : Finset ℕ)
    (hs : s ⊆ Finset.Icc 1 (10 ^ μ)) (ht : t ⊆ Finset.Icc 1 (10 ^ ν))
    {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ a : ℕ, 0 < a → a ≤ 10 ^ (μ + ν) → (a.divisors.card : ℝ) ≤ D) :
    (∑ n ∈ t, ‖∑ m ∈ s, carryError (μ + 2 * ρ) r (m, n)‖) ≤
      4 * (10 : ℝ) ^ (μ + ν - ρ) * D := by
  have h1 := sum_correlation_carry_error_le μ ν ρ r s t hs ht
  have h2 := card_badCarryPairs_le hρ hr hD0 hD
  linarith

end P259


/- CarryEstimates -/

open scoped BigOperators

namespace P259

/-- The elementary divisor estimate gives a uniform power-saving carry error. -/
lemma exists_carry_error_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ ν ρ r : ℕ, 2 * ρ ≤ ν → r < 10 ^ ρ →
      ∀ s t : Finset ℕ, s ⊆ Finset.Icc 1 (10 ^ μ) → t ⊆ Finset.Icc 1 (10 ^ ν) →
        (∑ n ∈ t, ‖∑ m ∈ s, carryError (μ + 2 * ρ) r (m, n)‖) ≤
          C * (10 : ℝ) ^ ((1 + ε) * (μ + ν : ℕ) - ρ) := by
  obtain ⟨C, hC, hdiv⟩ := exists_card_divisors_le_rpow hε
  refine ⟨4 * C, by positivity, ?_⟩
  intro μ ν ρ r hρ hr s t hs ht
  let D : ℝ := C * ((10 : ℝ) ^ (μ + ν)) ^ ε
  have hD : ∀ a : ℕ, 0 < a → a ≤ 10 ^ (μ + ν) → (a.divisors.card : ℝ) ≤ D := by
    intro a ha hax
    refine (hdiv a ha).trans ?_
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.rpow_le_rpow (Nat.cast_nonneg a) _ hε.le
    exact_mod_cast hax
  have h := sum_correlation_carry_error_le_divisor_bound hρ hr s t hs ht
    (by dsimp [D]; positivity) hD
  have hρS : ρ ≤ μ + ν := by omega
  have he : 4 * (10 : ℝ) ^ (μ + ν - ρ) * D =
      (4 * C) * (10 : ℝ) ^ ((1 + ε) * (μ + ν : ℕ) - ρ) := by
    dsimp [D]
    rw [← Real.rpow_natCast_mul (by norm_num)]
    rw [← Real.rpow_natCast (10 : ℝ) (μ + ν - ρ)]
    rw [Nat.cast_sub hρS]
    calc
      _ = (4 * C) * ((10 : ℝ) ^ (((μ + ν : ℕ) : ℝ) - ρ) *
          (10 : ℝ) ^ (((μ + ν : ℕ) : ℝ) * ε)) := by ring
      _ = _ := by
        rw [← Real.rpow_add (by norm_num)]
        congr 2
        ring
  exact h.trans_eq he

end P259


/- VanDerCorput -/

open Finset
open scoped BigOperators ComplexConjugate

namespace P259

noncomputable def vdcCorrelation {Q : ℕ} [NeZero Q] (a : ZMod Q → ℂ)
    (h : ZMod Q) : ℂ := ∑ x, a (x + h) * conj (a x)

noncomputable def vdcAverage {Q : ℕ} [NeZero Q] (a : ZMod Q → ℂ)
    (R : ℕ) (x : ZMod Q) : ℂ := ∑ r ∈ range R, a (x + r)

lemma vdc_sum_translation {Q : ℕ} [NeZero Q] {V : Type*} [AddCommMonoid V]
    (f : ZMod Q → V) (h : ZMod Q) : (∑ x, f (x + h)) = ∑ x, f x := by
  exact Fintype.sum_equiv (Equiv.addRight h) _ _ (fun x => rfl)

lemma vdc_shift_pair {Q : ℕ} [NeZero Q] (a : ZMod Q → ℂ) (r s : ZMod Q) :
    (∑ x, a (x + r) * conj (a (x + s))) = vdcCorrelation a (r - s) := by
  unfold vdcCorrelation
  apply Fintype.sum_equiv (Equiv.addRight s)
  intro x
  congr 2
  simp

lemma vdcCorrelation_neg {Q : ℕ} [NeZero Q] (a : ZMod Q → ℂ) (h : ZMod Q) :
    vdcCorrelation a (-h) = conj (vdcCorrelation a h) := by
  unfold vdcCorrelation
  simp only [map_sum, map_mul, starRingEnd_self_apply]
  apply Fintype.sum_equiv (Equiv.addRight (-h))
  intro x
  simp only [Equiv.coe_addRight]
  have he : x + -h + h = x := by abel
  rw [he]
  ring

lemma norm_vdcCorrelation_neg {Q : ℕ} [NeZero Q] (a : ZMod Q → ℂ) (h : ZMod Q) :
    ‖vdcCorrelation a (-h)‖ = ‖vdcCorrelation a h‖ := by
  rw [vdcCorrelation_neg, RCLike.norm_conj]

lemma norm_vdcCorrelation_sub {Q : ℕ} [NeZero Q] (a : ZMod Q → ℂ) (r s : ℕ)
    (hrs : r ≤ s) :
    ‖vdcCorrelation a ((r : ZMod Q) - s)‖ = ‖vdcCorrelation a (s - r : ℕ)‖ := by
  rw [Nat.cast_sub hrs]
  rw [← neg_sub (s : ZMod Q) r, norm_vdcCorrelation_neg]

lemma vdcAverage_sum {Q : ℕ} [NeZero Q] (a : ZMod Q → ℂ) (R : ℕ) :
    (∑ x, vdcAverage a R x) = (R : ℂ) * ∑ x, a x := by
  unfold vdcAverage
  rw [sum_comm]
  simp only [vdc_sum_translation, sum_const, card_range, nsmul_eq_mul]

lemma vdcAverage_succ {Q : ℕ} [NeZero Q] (a : ZMod Q → ℂ) (R : ℕ) (x : ZMod Q) :
    vdcAverage a (R + 1) x = vdcAverage a R x + a (x + R) := by
  exact sum_range_succ _ _

lemma vdc_norm_add_sq (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (z * conj w).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma vdc_norm_sum_sq_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ x ∈ s, f x‖ ^ 2 ≤ s.card * ∑ x ∈ s, ‖f x‖ ^ 2 := by
  have hn := norm_sum_le s f
  have hp : 0 ≤ ∑ x ∈ s, ‖f x‖ := sum_nonneg (fun x hx => norm_nonneg _)
  have hs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun x => ‖f x‖)
  nlinarith [norm_nonneg (∑ x ∈ s, f x)]

lemma vdc_cross_bound {Q : ℕ} [NeZero Q] (a : ZMod Q → ℂ) (R : ℕ) :
    (∑ x, vdcAverage a R x * conj (a (x + R))).re ≤
      ∑ r ∈ range R, ‖vdcCorrelation a (r + 1 : ℕ)‖ := by
  have he : (∑ x, vdcAverage a R x * conj (a (x + R))) =
      ∑ r ∈ range R, vdcCorrelation a ((r : ZMod Q) - R) := by
    simp only [vdcAverage, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro r hr
    exact vdc_shift_pair a r R
  rw [he]
  calc
    _ ≤ ‖∑ r ∈ range R, vdcCorrelation a ((r : ZMod Q) - R)‖ :=
      Complex.re_le_norm _
    _ ≤ ∑ r ∈ range R, ‖vdcCorrelation a ((r : ZMod Q) - R)‖ := norm_sum_le _ _
    _ = ∑ r ∈ range R, ‖vdcCorrelation a (R - 1 - r + 1 : ℕ)‖ := by
      apply sum_congr rfl
      intro r hr
      have hrR := mem_range.mp hr
      rw [norm_vdcCorrelation_sub a r R hrR.le]
      rw [show R - r = R - 1 - r + 1 by omega]
    _ = _ := sum_range_reflect (fun r => ‖vdcCorrelation a (r + 1 : ℕ)‖) R

lemma vdc_energy_step {Q : ℕ} [NeZero Q] (a : ZMod Q → ℂ) (R : ℕ) :
    (∑ x, ‖vdcAverage a (R + 1) x‖ ^ 2) ≤
      (∑ x, ‖vdcAverage a R x‖ ^ 2) + (∑ x, ‖a x‖ ^ 2) +
        2 * ∑ r ∈ range R, ‖vdcCorrelation a (r + 1 : ℕ)‖ := by
  simp only [vdcAverage_succ, vdc_norm_add_sq, sum_add_distrib, ← mul_sum]
  rw [vdc_sum_translation (fun x => ‖a x‖ ^ 2) (R : ZMod Q)]
  have h := vdc_cross_bound a R
  rw [Complex.re_sum] at h
  linarith

lemma vdc_average_energy_bound {Q : ℕ} [NeZero Q] (a : ZMod Q → ℂ) (R : ℕ) :
    (∑ x, ‖vdcAverage a (R + 1) x‖ ^ 2) ≤
      ((R : ℝ) + 1) * ((∑ x, ‖a x‖ ^ 2) +
        2 * ∑ r ∈ range R, ‖vdcCorrelation a (r + 1 : ℕ)‖) := by
  induction R with
  | zero => simp [vdcAverage]
  | succ R ih =>
    have hs := vdc_energy_step a (R + 1)
    have hnonneg : 0 ≤ ‖vdcCorrelation a (R + 1 : ℕ)‖ := norm_nonneg _
    rw [sum_range_succ] at hs ⊢
    push_cast at ih hs hnonneg ⊢
    nlinarith [mul_nonneg (Nat.cast_nonneg R) hnonneg]

lemma cyclic_van_der_corput {Q : ℕ} [NeZero Q] (a : ZMod Q → ℂ) (R : ℕ) :
    ‖∑ x, a x‖ ^ 2 ≤ (Q : ℝ) / (R + 1) *
      ((∑ x, ‖a x‖ ^ 2) + 2 * ∑ r ∈ range R, ‖vdcCorrelation a (r + 1 : ℕ)‖) := by
  have hc := vdc_norm_sum_sq_le (univ : Finset (ZMod Q)) (vdcAverage a (R + 1))
  rw [vdcAverage_sum, norm_mul] at hc
  simp only [Complex.norm_natCast, card_univ, ZMod.card] at hc
  have he := vdc_average_energy_bound a R
  have hprod := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg Q)
  have hR : (0 : ℝ) < R + 1 := by positivity
  have heq : (Q : ℝ) / (R + 1) *
      ((∑ x, ‖a x‖ ^ 2) + 2 * ∑ r ∈ range R, ‖vdcCorrelation a (r + 1 : ℕ)‖) =
      (Q * ((∑ x, ‖a x‖ ^ 2) + 2 * ∑ r ∈ range R, ‖vdcCorrelation a (r + 1 : ℕ)‖)) /
        (R + 1) := by ring
  rw [heq]
  apply (le_div_iff₀ hR).2
  have hh := hc.trans hprod
  push_cast at hh ⊢
  apply (mul_le_mul_iff_right₀ hR).mp
  nlinarith only [hh]

lemma vdc_sum_cast {V : Type*} [AddCommMonoid V] (Q : ℕ) [NeZero Q]
    (f : ZMod Q → V) : (∑ x, f x) = ∑ n ∈ range Q, f n := by
  have hv (g : ℕ → V) : (∑ x : ZMod Q, g x.val) = ∑ n ∈ range Q, g n := by
    cases Q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ Q => exact Fin.sum_univ_eq_sum_range g (Q + 1)
  simpa only [ZMod.natCast_zmod_val] using hv (fun n => f (n : ZMod Q))

lemma vdc_sum_cutoff {V : Type*} [AddCommMonoid V] (f : ℕ → V) {N Q : ℕ}
    (hN : N ≤ Q) :
    (∑ n ∈ range Q, if n < N then f n else 0) = ∑ n ∈ range N, f n := by
  calc
    _ = ∑ n ∈ range N, if n < N then f n else 0 := by
      symm
      apply sum_subset (range_mono hN)
      intro n hn hnN
      simp only [mem_range] at hnN
      simp [hnN]
    _ = _ := by
      apply sum_congr rfl
      intro n hn
      simp [mem_range.mp hn]

noncomputable def vdcPad (N Q : ℕ) (a : ℕ → ℂ) (x : ZMod Q) : ℂ :=
  if x.val < N then a x.val else 0

lemma vdcPad_sum {N Q : ℕ} [NeZero Q] (a : ℕ → ℂ) (hN : N ≤ Q) :
    (∑ x : ZMod Q, vdcPad N Q a x) = ∑ n ∈ range N, a n := by
  rw [vdc_sum_cast]
  calc
    _ = ∑ n ∈ range Q, if n < N then a n else 0 := by
      apply sum_congr rfl
      intro n hn
      simp only [vdcPad, ZMod.val_natCast_of_lt (mem_range.mp hn)]
    _ = _ := vdc_sum_cutoff a hN

lemma vdcPad_energy {N Q : ℕ} [NeZero Q] (a : ℕ → ℂ) (hN : N ≤ Q) :
    (∑ x : ZMod Q, ‖vdcPad N Q a x‖ ^ 2) = ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  rw [vdc_sum_cast]
  calc
    _ = ∑ n ∈ range Q, if n < N then ‖a n‖ ^ 2 else 0 := by
      apply sum_congr rfl
      intro n hn
      simp only [vdcPad, ZMod.val_natCast_of_lt (mem_range.mp hn)]
      split_ifs <;> simp
    _ = _ := vdc_sum_cutoff (fun n => ‖a n‖ ^ 2) hN

lemma vdcPad_correlation {N Q h : ℕ} [NeZero Q] (a : ℕ → ℂ) (hQ : N + h ≤ Q) :
    vdcCorrelation (vdcPad N Q a) (h : ZMod Q) =
      ∑ n ∈ range (N - h), a (n + h) * conj (a n) := by
  unfold vdcCorrelation
  rw [vdc_sum_cast]
  calc
    _ = ∑ n ∈ range Q, if n < N - h then a (n + h) * conj (a n) else 0 := by
      apply sum_congr rfl
      intro n hn
      have hnQ := mem_range.mp hn
      by_cases hnN : n < N
      · have hnhQ : n + h < Q := by omega
        have hval : ((n : ZMod Q) + h).val = n + h := by
          rw [← Nat.cast_add, ZMod.val_natCast_of_lt hnhQ]
        simp only [vdcPad, hval, ZMod.val_natCast_of_lt hnQ, if_pos hnN]
        by_cases hnhN : n + h < N
        · have hnh : n < N - h := by omega
          simp [hnhN, hnh]
        · have hnh : ¬n < N - h := by omega
          simp [hnhN, hnh]
      · have hnh : ¬n < N - h := by omega
        simp [vdcPad, ZMod.val_natCast_of_lt hnQ, hnN, hnh]
    _ = _ := vdc_sum_cutoff _ (by omega)

lemma nat_van_der_corput (a : ℕ → ℂ) {N R : ℕ} (hR : 0 < R) (hRN : R ≤ N) :
    ‖∑ n ∈ range N, a n‖ ^ 2 ≤ (2 * (N : ℝ) / R) *
      ((∑ n ∈ range N, ‖a n‖ ^ 2) +
        2 * ∑ r ∈ range (R - 1),
          ‖∑ n ∈ range (N - (r + 1)), a (n + (r + 1)) * conj (a n)‖) := by
  let Q := N + R
  have hQ : 0 < Q := by dsimp [Q]; omega
  haveI : NeZero Q := ⟨hQ.ne'⟩
  have hNQ : N ≤ Q := by dsimp [Q]; omega
  have h := cyclic_van_der_corput (vdcPad N Q a) (R - 1)
  rw [vdcPad_sum a hNQ, vdcPad_energy a hNQ] at h
  have hRone : ((R - 1 : ℕ) : ℝ) + 1 = R := by exact_mod_cast Nat.sub_add_cancel hR
  rw [hRone] at h
  have hcorr : (∑ r ∈ range (R - 1), ‖vdcCorrelation (vdcPad N Q a) (r + 1 : ℕ)‖) =
      ∑ r ∈ range (R - 1),
        ‖∑ n ∈ range (N - (r + 1)), a (n + (r + 1)) * conj (a n)‖ := by
    apply sum_congr rfl
    intro r hr
    rw [vdcPad_correlation a (by dsimp [Q]; have := mem_range.mp hr; omega)]
  rw [hcorr] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg R)
    have hQle : Q ≤ 2 * N := by dsimp [Q]; omega
    exact_mod_cast hQle
  · positivity

lemma nat_van_der_corput_bounded (a : ℕ → ℂ) {N R : ℕ} (hR : 0 < R) (hRN : R ≤ N)
    (ha : ∀ n < N, ‖a n‖ ≤ 1) :
    ‖∑ n ∈ range N, a n‖ ^ 2 ≤ (2 * (N : ℝ) / R) *
      ((N : ℝ) + 2 * ∑ r ∈ range (R - 1),
        ‖∑ n ∈ range (N - (r + 1)), a (n + (r + 1)) * conj (a n)‖) := by
  refine (nat_van_der_corput a hR hRN).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add _ le_rfl
  calc
    (∑ n ∈ range N, ‖a n‖ ^ 2) ≤ ∑ n ∈ range N, (1 : ℝ) := by
      apply sum_le_sum
      intro n hn
      have h := ha n (mem_range.mp hn)
      nlinarith [norm_nonneg (a n)]
    _ = N := by simp

end P259


/- VanDerCorputFamily -/

open Finset
open scoped BigOperators ComplexConjugate

namespace P259

lemma vdc_family_norm_correlation_sub {ι : Type*} {Q : ℕ} [NeZero Q]
    (s : Finset ι) (a : ι → ZMod Q → ℂ) (r t : ℕ) (hrt : r ≤ t) :
    ‖∑ m ∈ s, vdcCorrelation (a m) ((r : ZMod Q) - t)‖ =
      ‖∑ m ∈ s, vdcCorrelation (a m) (t - r : ℕ)‖ := by
  have he : (∑ m ∈ s, vdcCorrelation (a m) ((r : ZMod Q) - t)) =
      conj (∑ m ∈ s, vdcCorrelation (a m) (t - r : ℕ)) := by
    rw [map_sum]
    apply sum_congr rfl
    intro m hm
    rw [Nat.cast_sub hrt, ← vdcCorrelation_neg]
    congr 1
    abel
  rw [he, RCLike.norm_conj]

lemma vdc_family_cross_bound {ι : Type*} {Q : ℕ} [NeZero Q]
    (s : Finset ι) (a : ι → ZMod Q → ℂ) (R : ℕ) :
    (∑ m ∈ s, ∑ x, vdcAverage (a m) R x * conj (a m (x + R))).re ≤
      ∑ r ∈ range R, ‖∑ m ∈ s, vdcCorrelation (a m) (r + 1 : ℕ)‖ := by
  have he : (∑ m ∈ s, ∑ x, vdcAverage (a m) R x * conj (a m (x + R))) =
      ∑ r ∈ range R, ∑ m ∈ s, vdcCorrelation (a m) ((r : ZMod Q) - R) := by
    calc
      _ = ∑ m ∈ s, ∑ r ∈ range R, vdcCorrelation (a m) ((r : ZMod Q) - R) := by
        apply sum_congr rfl
        intro m hm
        simp only [vdcAverage, sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro r hr
        exact vdc_shift_pair (a m) r R
      _ = _ := sum_comm
  rw [he]
  calc
    _ ≤ ‖∑ r ∈ range R, ∑ m ∈ s, vdcCorrelation (a m) ((r : ZMod Q) - R)‖ :=
      Complex.re_le_norm _
    _ ≤ ∑ r ∈ range R, ‖∑ m ∈ s, vdcCorrelation (a m) ((r : ZMod Q) - R)‖ := norm_sum_le _ _
    _ = ∑ r ∈ range R, ‖∑ m ∈ s, vdcCorrelation (a m) (R - 1 - r + 1 : ℕ)‖ := by
      apply sum_congr rfl
      intro r hr
      have hrR := mem_range.mp hr
      rw [vdc_family_norm_correlation_sub s a r R hrR.le]
      rw [show R - r = R - 1 - r + 1 by omega]
    _ = _ := sum_range_reflect
      (fun r => ‖∑ m ∈ s, vdcCorrelation (a m) (r + 1 : ℕ)‖) R

lemma vdc_family_energy_step {ι : Type*} {Q : ℕ} [NeZero Q]
    (s : Finset ι) (a : ι → ZMod Q → ℂ) (R : ℕ) :
    (∑ m ∈ s, ∑ x, ‖vdcAverage (a m) (R + 1) x‖ ^ 2) ≤
      (∑ m ∈ s, ∑ x, ‖vdcAverage (a m) R x‖ ^ 2) +
        (∑ m ∈ s, ∑ x, ‖a m x‖ ^ 2) +
        2 * ∑ r ∈ range R, ‖∑ m ∈ s, vdcCorrelation (a m) (r + 1 : ℕ)‖ := by
  simp only [vdcAverage_succ, vdc_norm_add_sq, sum_add_distrib, ← mul_sum]
  have htrans (m : ι) : (∑ x : ZMod Q, ‖a m (x + R)‖ ^ 2) = ∑ x, ‖a m x‖ ^ 2 :=
    vdc_sum_translation (fun x => ‖a m x‖ ^ 2) R
  simp_rw [htrans]
  have h := vdc_family_cross_bound s a R
  simp only [Complex.re_sum] at h
  linarith

lemma vdc_family_average_energy_bound {ι : Type*} {Q : ℕ} [NeZero Q]
    (s : Finset ι) (a : ι → ZMod Q → ℂ) (R : ℕ) :
    (∑ m ∈ s, ∑ x, ‖vdcAverage (a m) (R + 1) x‖ ^ 2) ≤
      ((R : ℝ) + 1) * ((∑ m ∈ s, ∑ x, ‖a m x‖ ^ 2) +
        2 * ∑ r ∈ range R, ‖∑ m ∈ s, vdcCorrelation (a m) (r + 1 : ℕ)‖) := by
  induction R with
  | zero => simp [vdcAverage]
  | succ R ih =>
    have hs := vdc_family_energy_step s a (R + 1)
    have hnonneg : 0 ≤ ‖∑ m ∈ s, vdcCorrelation (a m) (R + 1 : ℕ)‖ := norm_nonneg _
    rw [sum_range_succ] at hs ⊢
    push_cast at ih hs hnonneg ⊢
    nlinarith [mul_nonneg (Nat.cast_nonneg R) hnonneg]

lemma cyclic_van_der_corput_family_l2 {ι : Type*} {Q : ℕ} [NeZero Q]
    (s : Finset ι) (a : ι → ZMod Q → ℂ) (R : ℕ) :
    (∑ m ∈ s, ‖∑ x, a m x‖ ^ 2) ≤ (Q : ℝ) / (R + 1) *
      ((∑ m ∈ s, ∑ x, ‖a m x‖ ^ 2) +
        2 * ∑ r ∈ range R, ‖∑ m ∈ s, vdcCorrelation (a m) (r + 1 : ℕ)‖) := by
  have hc : ((R : ℝ) + 1) ^ 2 * (∑ m ∈ s, ‖∑ x, a m x‖ ^ 2) ≤
      Q * (∑ m ∈ s, ∑ x, ‖vdcAverage (a m) (R + 1) x‖ ^ 2) := by
    have hpoint (m : ι) (hm : m ∈ s) :=
      vdc_norm_sum_sq_le (univ : Finset (ZMod Q)) (vdcAverage (a m) (R + 1))
    have hh := sum_le_sum hpoint
    simp only [vdcAverage_sum, norm_mul, Complex.norm_natCast, mul_pow,
      card_univ, ZMod.card, ← mul_sum] at hh
    push_cast at hh
    exact hh
  have he := vdc_family_average_energy_bound s a R
  have hh := hc.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg Q))
  have hR : (0 : ℝ) < R + 1 := by positivity
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hR).2
  apply (mul_le_mul_iff_right₀ hR).mp
  nlinarith only [hh]

lemma nat_van_der_corput_family_l2 {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℂ)
    {N R : ℕ} (hR : 0 < R) (hRN : R ≤ N) :
    (∑ m ∈ s, ‖∑ n ∈ range N, a m n‖ ^ 2) ≤ (2 * (N : ℝ) / R) *
      ((∑ m ∈ s, ∑ n ∈ range N, ‖a m n‖ ^ 2) +
        2 * ∑ r ∈ range (R - 1),
          ‖∑ m ∈ s, ∑ n ∈ range (N - (r + 1)), a m (n + (r + 1)) * conj (a m n)‖) := by
  let Q := N + R
  have hQ : 0 < Q := by dsimp [Q]; omega
  haveI : NeZero Q := ⟨hQ.ne'⟩
  have hNQ : N ≤ Q := by dsimp [Q]; omega
  have h := cyclic_van_der_corput_family_l2 s (fun m => vdcPad N Q (a m)) (R - 1)
  have hsum (m : ι) := vdcPad_sum (a m) hNQ
  have henergy (m : ι) := vdcPad_energy (a m) hNQ
  simp_rw [hsum, henergy] at h
  have hRone : ((R - 1 : ℕ) : ℝ) + 1 = R := by exact_mod_cast Nat.sub_add_cancel hR
  rw [hRone] at h
  have hcorr : (∑ r ∈ range (R - 1),
        ‖∑ m ∈ s, vdcCorrelation (vdcPad N Q (a m)) (r + 1 : ℕ)‖) =
      ∑ r ∈ range (R - 1),
        ‖∑ m ∈ s, ∑ n ∈ range (N - (r + 1)), a m (n + (r + 1)) * conj (a m n)‖ := by
    apply sum_congr rfl
    intro r hr
    congr 1
    apply sum_congr rfl
    intro m hm
    rw [vdcPad_correlation (a m) (by dsimp [Q]; have := mem_range.mp hr; omega)]
  rw [hcorr] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg R)
    have hQle : Q ≤ 2 * N := by dsimp [Q]; omega
    exact_mod_cast hQle
  · positivity

lemma nat_van_der_corput_family_l1 {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℂ)
    {N R : ℕ} (hR : 0 < R) (hRN : R ≤ N) :
    (∑ m ∈ s, ‖∑ n ∈ range N, a m n‖) ^ 2 ≤ (2 * s.card * (N : ℝ) / R) *
      ((∑ m ∈ s, ∑ n ∈ range N, ‖a m n‖ ^ 2) +
        2 * ∑ r ∈ range (R - 1),
          ‖∑ m ∈ s, ∑ n ∈ range (N - (r + 1)), a m (n + (r + 1)) * conj (a m n)‖) := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun m => ‖∑ n ∈ range N, a m n‖)
  have h := nat_van_der_corput_family_l2 s a hR hRN
  have hh := hcs.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg s.card))
  rw [show (2 * s.card * (N : ℝ) / R) = (s.card : ℝ) * (2 * N / R) by ring, mul_assoc]
  exact hh

lemma vdc_bilinear_correlation_bound {ι : Type*} (s : Finset ι)
    (b : ℕ → ℂ) (f : ι → ℕ → ℂ) {N h : ℕ}
    (hb : ∀ n < N, ‖b n‖ ≤ 1) :
    ‖∑ m ∈ s, ∑ n ∈ range (N - h),
        (b (n + h) * f m (n + h)) * conj (b n * f m n)‖ ≤
      ∑ n ∈ range (N - h), ‖∑ m ∈ s, f m (n + h) * conj (f m n)‖ := by
  have he : (∑ m ∈ s, ∑ n ∈ range (N - h),
        (b (n + h) * f m (n + h)) * conj (b n * f m n)) =
      ∑ n ∈ range (N - h), (b (n + h) * conj (b n)) *
        ∑ m ∈ s, f m (n + h) * conj (f m n) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro n hn
    rw [mul_sum]
    apply sum_congr rfl
    intro m hm
    rw [map_mul]
    ring
  rw [he]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro n hn
  have hnlt := mem_range.mp hn
  have hnN : n < N := by omega
  have hnhN : n + h < N := by omega
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  have hprod : ‖b (n + h)‖ * ‖b n‖ ≤ 1 :=
    mul_le_one₀ (hb _ hnhN) (norm_nonneg _) (hb _ hnN)
  exact (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)).trans_eq (one_mul _)

lemma bilinear_van_der_corput {ι : Type*} (s : Finset ι)
    (b : ℕ → ℂ) (f : ι → ℕ → ℂ) {N R : ℕ} (hR : 0 < R) (hRN : R ≤ N)
    (hb : ∀ n < N, ‖b n‖ ≤ 1) (hf : ∀ m ∈ s, ∀ n < N, ‖f m n‖ ≤ 1) :
    (∑ m ∈ s, ‖∑ n ∈ range N, b n * f m n‖) ^ 2 ≤
      (2 * s.card * (N : ℝ) / R) *
        (s.card * (N : ℝ) + 2 * ∑ r ∈ range (R - 1),
          ∑ n ∈ range (N - (r + 1)),
            ‖∑ m ∈ s, f m (n + (r + 1)) * conj (f m n)‖) := by
  have h := nat_van_der_corput_family_l1 s (fun m n => b n * f m n) hR hRN
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply add_le_add
  · calc
      _ ≤ ∑ m ∈ s, ∑ n ∈ range N, (1 : ℝ) := by
        apply sum_le_sum
        intro m hm
        apply sum_le_sum
        intro n hn
        rw [norm_mul]
        have hh : ‖b n‖ * ‖f m n‖ ≤ 1 :=
          mul_le_one₀ (hb n (mem_range.mp hn)) (norm_nonneg _) (hf m hm n (mem_range.mp hn))
        have hp : 0 ≤ ‖b n‖ * ‖f m n‖ := by positivity
        nlinarith
      _ = _ := by simp
  · apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    apply sum_le_sum
    intro r hr
    exact vdc_bilinear_correlation_bound s b f hb

end P259


/- CorrelationFourier -/

open Finset
open scoped BigOperators

namespace P259

/-- Exact two-frequency expansion of a truncated real correlation. -/
lemma truncated_correlation_fourier (l m n r : ℕ) :
    truncatedChar l (m * (n + r)) * truncatedChar l (m * n) =
      ∑ h₁ ∈ range (10 ^ l), ∑ h₂ ∈ range (10 ^ l),
        (decimalFourier l h₁ * decimalFourier l h₂) *
          ZMod.stdAddChar ((m * ((h₁ + h₂) * n + h₁ * r) : ℕ) : ZMod (10 ^ l)) := by
  rw [decimalFourier_inversion, decimalFourier_inversion, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h₁ hh₁
  apply Finset.sum_congr rfl
  intro h₂ hh₂
  have hc :
      ZMod.stdAddChar ((h₁ : ZMod (10 ^ l)) * ((m * (n + r) : ℕ) : ZMod (10 ^ l))) *
        ZMod.stdAddChar ((h₂ : ZMod (10 ^ l)) * ((m * n : ℕ) : ZMod (10 ^ l))) =
      ZMod.stdAddChar ((m * ((h₁ + h₂) * n + h₁ * r) : ℕ) : ZMod (10 ^ l)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    ring
  calc
    _ = (decimalFourier l h₁ * decimalFourier l h₂) *
        (ZMod.stdAddChar ((h₁ : ZMod (10 ^ l)) * ((m * (n + r) : ℕ) : ZMod (10 ^ l))) *
          ZMod.stdAddChar ((h₂ : ZMod (10 ^ l)) * ((m * n : ℕ) : ZMod (10 ^ l)))) := by ring
    _ = _ := by rw [hc]

lemma truncated_correlation_interval_fourier (l b M n r : ℕ) :
    (∑ j ∈ range M, truncatedChar l ((b + j) * (n + r)) *
        truncatedChar l ((b + j) * n)) =
      ∑ h₁ ∈ range (10 ^ l), ∑ h₂ ∈ range (10 ^ l),
        (decimalFourier l h₁ * decimalFourier l h₂) *
          ∑ j ∈ range M,
            ZMod.stdAddChar (((b + j) * ((h₁ + h₂) * n + h₁ * r) : ℕ) : ZMod (10 ^ l)) := by
  simp_rw [truncated_correlation_fourier]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h₁ hh₁
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h₂ hh₂
  rw [Finset.mul_sum]

/-- The complete finite Fourier reduction to a capped geometric kernel. -/
lemma norm_truncated_correlation_interval_le (l b M n r : ℕ) :
    ‖∑ j ∈ range M, truncatedChar l ((b + j) * (n + r)) *
        truncatedChar l ((b + j) * n)‖ ≤
      ∑ h₁ ∈ range (10 ^ l), ∑ h₂ ∈ range (10 ^ l),
        ‖decimalFourier l h₁‖ * ‖decimalFourier l h₂‖ *
          cyclicKernel M (10 ^ l) ((h₁ + h₂) * n + h₁ * r) := by
  rw [truncated_correlation_interval_fourier]
  calc
    _ ≤ ∑ h₁ ∈ range (10 ^ l),
        ‖∑ h₂ ∈ range (10 ^ l), (decimalFourier l h₁ * decimalFourier l h₂) *
          ∑ j ∈ range M,
            ZMod.stdAddChar (((b + j) * ((h₁ + h₂) * n + h₁ * r) : ℕ) : ZMod (10 ^ l))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ h₁ ∈ range (10 ^ l), ∑ h₂ ∈ range (10 ^ l),
        ‖(decimalFourier l h₁ * decimalFourier l h₂) *
          ∑ j ∈ range M,
            ZMod.stdAddChar (((b + j) * ((h₁ + h₂) * n + h₁ * r) : ℕ) : ZMod (10 ^ l))‖ :=
      Finset.sum_le_sum (fun h₁ hh₁ => norm_sum_le _ _)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro h₁ hh₁
      apply Finset.sum_le_sum
      intro h₂ hh₂
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_stdAddChar_interval_le ((h₁ + h₂) * n + h₁ * r) b M)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))

lemma sum_norm_truncated_correlation_interval_le (l b M n₀ N r : ℕ) :
    (∑ i ∈ range N, ‖∑ j ∈ range M,
      truncatedChar l ((b + j) * (n₀ + i + r)) * truncatedChar l ((b + j) * (n₀ + i))‖) ≤
      ∑ h₁ ∈ range (10 ^ l), ∑ h₂ ∈ range (10 ^ l),
        (‖decimalFourier l h₁‖ * ‖decimalFourier l h₂‖) *
          ∑ i ∈ range N, cyclicKernel M (10 ^ l) ((h₁ + h₂) * (n₀ + i) + h₁ * r) := by
  calc
    _ ≤ ∑ i ∈ range N, ∑ h₁ ∈ range (10 ^ l), ∑ h₂ ∈ range (10 ^ l),
        ‖decimalFourier l h₁‖ * ‖decimalFourier l h₂‖ *
          cyclicKernel M (10 ^ l) ((h₁ + h₂) * (n₀ + i) + h₁ * r) :=
      Finset.sum_le_sum (fun i hi => norm_truncated_correlation_interval_le l b M (n₀ + i) r)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h₁ hh₁
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h₂ hh₂
      rw [Finset.mul_sum]

/-- An arbitrary n-window costs only the number of complete residue blocks. -/
lemma cyclicKernel_affine_window_bound {M : ℝ} (hM : 0 ≤ M) {Q : ℕ}
    (hQ : 0 < Q) (A B n₀ N : ℕ) :
    (∑ i ∈ range N, cyclicKernel M Q (A * (n₀ + i) + B)) ≤
      ((N / Q : ℕ) + 1 : ℝ) * ∑ n ∈ range Q, cyclicKernel M Q (A * n + B) := by
  let f : ℕ → ℝ := fun n => cyclicKernel M Q (A * (n₀ + n) + B)
  have hf : Function.Periodic f Q := by
    intro n
    dsimp [f]
    apply cyclicKernel_eq_of_modEq
    change (A * (n₀ + (n + Q)) + B) % Q = (A * (n₀ + n) + B) % Q
    simp [Nat.mul_add, Nat.add_mod, Nat.mul_mod, Nat.add_assoc]
  have h := periodic_nonneg_prefix_bound f hQ hf
    (fun i => cyclicKernel_nonneg hM Q _) N
  have he : (∑ i ∈ range Q, f i) = ∑ i ∈ range Q, cyclicKernel M Q (A * i + B) := by
    let g : ℕ → ℝ := fun i => cyclicKernel M Q (A * i + B)
    have hi (i : ℕ) : f i = g ((n₀ + 1 * i) % Q) := by
      dsimp [f, g]
      apply cyclicKernel_eq_of_modEq
      simpa only [one_mul] using ((Nat.mod_modEq (n₀ + i) Q).mul_left A).symm.add_right B
    simp_rw [hi]
    exact sum_range_affine_mod hQ (Nat.coprime_one_left Q) n₀ g
  simpa only [he] using h

lemma sum_norm_truncated_correlation_period_le (l b M n₀ N r : ℕ) :
    (∑ i ∈ range N, ‖∑ j ∈ range M,
      truncatedChar l ((b + j) * (n₀ + i + r)) * truncatedChar l ((b + j) * (n₀ + i))‖) ≤
      ((N / 10 ^ l : ℕ) + 1 : ℝ) *
        ∑ h₁ ∈ range (10 ^ l), ∑ h₂ ∈ range (10 ^ l),
          (‖decimalFourier l h₁‖ * ‖decimalFourier l h₂‖) *
            ∑ n ∈ range (10 ^ l), cyclicKernel M (10 ^ l) ((h₁ + h₂) * n + h₁ * r) := by
  refine (sum_norm_truncated_correlation_interval_le l b M n₀ N r).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h₁ hh₁
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h₂ hh₂
  have h := mul_le_mul_of_nonneg_left
    (cyclicKernel_affine_window_bound (by positivity : (0 : ℝ) ≤ M)
      (by positivity : 0 < 10 ^ l) (h₁ + h₂) (h₁ * r) n₀ N)
    (mul_nonneg (norm_nonneg (decimalFourier l h₁)) (norm_nonneg (decimalFourier l h₂)))
  convert h using 1 <;> ring


/-- Completing the n-sum to the full modulus retains a single gcd singularity. -/
lemma cyclicKernel_affine_full_period_bound {M : ℝ} (hM : 0 ≤ M) {Q : ℕ}
    (hQ : 0 < Q) (A B : ℕ) :
    (∑ n ∈ range Q, cyclicKernel M Q (B + A * n)) ≤
      2 * (A.gcd Q : ℝ) * cyclicKernel M Q (cyclicDist (A.gcd Q) B) +
        2 * Q * (harmonic (Q / A.gcd Q) : ℝ) := by
  have hs := sum_periodic_range_mul (fun n => cyclicKernel M Q (B + A * n))
    (cyclicKernel_progression_periodic M hQ A B) (A.gcd Q)
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right A Q)] at hs
  rw [hs]
  have hb := mul_le_mul_of_nonneg_left (cyclicKernel_progression_bound hM hQ A B)
    (Nat.cast_nonneg (A.gcd Q) : (0 : ℝ) ≤ A.gcd Q)
  have he : (A.gcd Q : ℝ) * ((Q / A.gcd Q : ℕ) : ℝ) = Q := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right A Q)
  calc
    _ ≤ (A.gcd Q : ℝ) *
        (2 * cyclicKernel M Q (cyclicDist (A.gcd Q) B) +
          2 * ((Q / A.gcd Q : ℕ) : ℝ) * (harmonic (Q / A.gcd Q) : ℝ)) := hb
    _ = _ := by
      rw [mul_add]
      have hsecond : (A.gcd Q : ℝ) *
          (2 * ((Q / A.gcd Q : ℕ) : ℝ) * (harmonic (Q / A.gcd Q) : ℝ)) =
            2 * Q * (harmonic (Q / A.gcd Q) : ℝ) := by
        calc
          _ = 2 * ((A.gcd Q : ℝ) * ((Q / A.gcd Q : ℕ) : ℝ)) *
              (harmonic (Q / A.gcd Q) : ℝ) := by ring
          _ = _ := by rw [he]
      rw [hsecond]
      ring

end P259


/- Vaughan -/

open scoped BigOperators
open Finset

namespace P259

noncomputable def arithCut (U : ℕ) (f : ArithmeticFunction ℝ) :
    ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

noncomputable def arithTail (U : ℕ) (f : ArithmeticFunction ℝ) :
    ArithmeticFunction ℝ :=
  ⟨fun n => if U < n then f n else 0, by simp⟩

theorem arithCut_apply (U n : ℕ) (f : ArithmeticFunction ℝ) :
    arithCut U f n = if n ≤ U then f n else 0 := rfl

theorem arithTail_apply (U n : ℕ) (f : ArithmeticFunction ℝ) :
    arithTail U f n = if U < n then f n else 0 := rfl

theorem arithCut_add_tail (U : ℕ) (f : ArithmeticFunction ℝ) :
    arithCut U f + arithTail U f = f := by
  apply ArithmeticFunction.ext
  intro n
  change (if n ≤ U then f n else 0) + (if U < n then f n else 0) = f n
  by_cases h : n ≤ U
  · simp [h, Nat.not_lt_of_ge h]
  · simp [h, Nat.lt_of_not_ge h]

noncomputable def muR : ArithmeticFunction ℝ :=
  (ArithmeticFunction.moebius : ArithmeticFunction ℝ)

noncomputable def zetaR : ArithmeticFunction ℝ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℝ)

theorem muR_mul_zetaR : muR * zetaR = 1 := by
  exact ArithmeticFunction.coe_moebius_mul_coe_zeta

theorem zetaR_mul_mangoldt :
    zetaR * ArithmeticFunction.vonMangoldt = ArithmeticFunction.log := by
  exact ArithmeticFunction.zeta_mul_vonMangoldt

theorem vaughan_identity (U V : ℕ) :
    ArithmeticFunction.vonMangoldt =
      arithCut V ArithmeticFunction.vonMangoldt +
        arithCut U muR * ArithmeticFunction.log -
        arithCut U muR * zetaR * arithCut V ArithmeticFunction.vonMangoldt +
        arithTail U muR * zetaR * arithTail V ArithmeticFunction.vonMangoldt := by
  let A := arithCut U muR
  let B := arithTail U muR
  let C := arithCut V ArithmeticFunction.vonMangoldt
  let D := arithTail V ArithmeticFunction.vonMangoldt
  have hμ : A + B = muR := arithCut_add_tail U muR
  have hΛ : C + D = ArithmeticFunction.vonMangoldt :=
    arithCut_add_tail V ArithmeticFunction.vonMangoldt
  change ArithmeticFunction.vonMangoldt =
    C + A * ArithmeticFunction.log - A * zetaR * C + B * zetaR * D
  calc
    ArithmeticFunction.vonMangoldt = C + D := hΛ.symm
    _ = C + (A + B) * zetaR * D := by rw [hμ, muR_mul_zetaR, one_mul]
    _ = C + A * (zetaR * (C + D)) - A * zetaR * C + B * zetaR * D := by ring
    _ = C + A * ArithmeticFunction.log - A * zetaR * C + B * zetaR * D := by
      rw [hΛ, zetaR_mul_mangoldt]

noncomputable def vaughanA (U V : ℕ) : ArithmeticFunction ℝ :=
  arithCut U muR * arithCut V ArithmeticFunction.vonMangoldt

noncomputable def vaughanB (V : ℕ) : ArithmeticFunction ℝ :=
  zetaR * arithTail V ArithmeticFunction.vonMangoldt

theorem vaughan_identity_grouped (U V : ℕ) :
    ArithmeticFunction.vonMangoldt =
      arithCut V ArithmeticFunction.vonMangoldt +
        arithCut U muR * ArithmeticFunction.log -
        vaughanA U V * zetaR + arithTail U muR * vaughanB V := by
  calc
    ArithmeticFunction.vonMangoldt =
      arithCut V ArithmeticFunction.vonMangoldt +
        arithCut U muR * ArithmeticFunction.log -
        arithCut U muR * zetaR * arithCut V ArithmeticFunction.vonMangoldt +
        arithTail U muR * zetaR * arithTail V ArithmeticFunction.vonMangoldt :=
      vaughan_identity U V
    _ = _ := by unfold vaughanA vaughanB; ring

theorem vaughan_point (U V n : ℕ) :
    ArithmeticFunction.vonMangoldt n =
      arithCut V ArithmeticFunction.vonMangoldt n +
        (arithCut U muR * ArithmeticFunction.log) n -
        (vaughanA U V * zetaR) n + (arithTail U muR * vaughanB V) n := by
  exact congrArg (fun f : ArithmeticFunction ℝ => f n) (vaughan_identity_grouped U V)

theorem abs_muR_le_one (n : ℕ) : |muR n| ≤ 1 := by
  change |(ArithmeticFunction.moebius n : ℝ)| ≤ 1
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

theorem abs_arithCut_muR_le_one (U n : ℕ) : |arithCut U muR n| ≤ 1 := by
  rw [arithCut_apply]
  split_ifs
  · exact abs_muR_le_one n
  · simp

theorem abs_arithTail_muR_le_one (U n : ℕ) : |arithTail U muR n| ≤ 1 := by
  rw [arithTail_apply]
  split_ifs
  · exact abs_muR_le_one n
  · simp

theorem arithCut_mangoldt_nonneg (V n : ℕ) :
    0 ≤ arithCut V ArithmeticFunction.vonMangoldt n := by
  rw [arithCut_apply]
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

theorem arithTail_mangoldt_nonneg (V n : ℕ) :
    0 ≤ arithTail V ArithmeticFunction.vonMangoldt n := by
  rw [arithTail_apply]
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

theorem arithCut_mangoldt_le (V n : ℕ) :
    arithCut V ArithmeticFunction.vonMangoldt n ≤ ArithmeticFunction.vonMangoldt n := by
  rw [arithCut_apply]
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem arithTail_mangoldt_le (V n : ℕ) :
    arithTail V ArithmeticFunction.vonMangoldt n ≤ ArithmeticFunction.vonMangoldt n := by
  rw [arithTail_apply]
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem vaughanA_eq_zero (U V n : ℕ) (hn : U * V < n) : vaughanA U V n = 0 := by
  rw [vaughanA, ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro d hd
  have he : d.1 * d.2 = n := (Nat.mem_divisorsAntidiagonal.mp hd).1
  by_cases ha : d.1 ≤ U
  · have hb : ¬d.2 ≤ V := by
      intro hb
      have h := Nat.mul_le_mul ha hb
      rw [he] at h
      exact hn.not_ge h
    simp [arithCut, ha, hb]
  · simp [arithCut, ha]

theorem abs_vaughanA_le_log (U V n : ℕ) : |vaughanA U V n| ≤ Real.log n := by
  rw [vaughanA, mul_comm, ArithmeticFunction.mul_apply]
  rw [Nat.sum_divisorsAntidiagonal (fun a b =>
    arithCut V ArithmeticFunction.vonMangoldt a * arithCut U muR b)]
  calc
    |∑ d ∈ n.divisors,
      arithCut V ArithmeticFunction.vonMangoldt d * arithCut U muR (n / d)| ≤
        ∑ d ∈ n.divisors,
          |arithCut V ArithmeticFunction.vonMangoldt d * arithCut U muR (n / d)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d := by
      apply Finset.sum_le_sum
      intro d hd
      rw [abs_mul, abs_of_nonneg (arithCut_mangoldt_nonneg V d)]
      calc
        arithCut V ArithmeticFunction.vonMangoldt d * |arithCut U muR (n / d)| ≤
          arithCut V ArithmeticFunction.vonMangoldt d * 1 :=
          mul_le_mul_of_nonneg_left (abs_arithCut_muR_le_one U (n / d))
            (arithCut_mangoldt_nonneg V d)
        _ ≤ ArithmeticFunction.vonMangoldt d := by
          rw [mul_one]
          exact arithCut_mangoldt_le V d
    _ = Real.log n := ArithmeticFunction.vonMangoldt_sum

theorem vaughanB_apply (V n : ℕ) : vaughanB V n =
    ∑ d ∈ n.divisors, arithTail V ArithmeticFunction.vonMangoldt d := by
  exact ArithmeticFunction.coe_zeta_mul_apply

theorem vaughanB_nonneg (V n : ℕ) : 0 ≤ vaughanB V n := by
  rw [vaughanB_apply]
  exact Finset.sum_nonneg fun d _ => arithTail_mangoldt_nonneg V d

theorem vaughanB_le_log (V n : ℕ) : vaughanB V n ≤ Real.log n := by
  rw [vaughanB_apply, ← ArithmeticFunction.vonMangoldt_sum]
  exact Finset.sum_le_sum fun d _ => arithTail_mangoldt_le V d

theorem vaughanB_eq_zero (V n : ℕ) (hn : n ≤ V) : vaughanB V n = 0 := by
  rw [vaughanB_apply]
  apply Finset.sum_eq_zero
  intro d hd
  obtain ⟨hdvd, hn0⟩ := Nat.mem_divisors.mp hd
  have hdle : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
  rw [arithTail_apply, if_neg (Nat.not_lt_of_ge (hdle.trans hn))]

theorem vaughan_weighted_sum (U V N : ℕ) (w : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * w n) =
      (∑ n ∈ Finset.Icc 1 N, (arithCut V ArithmeticFunction.vonMangoldt n : ℂ) * w n) +
      (∑ n ∈ Finset.Icc 1 N, ((arithCut U muR * ArithmeticFunction.log) n : ℂ) * w n) -
      (∑ n ∈ Finset.Icc 1 N, ((vaughanA U V * zetaR) n : ℂ) * w n) +
      (∑ n ∈ Finset.Icc 1 N, ((arithTail U muR * vaughanB V) n : ℂ) * w n) := by
  calc
    _ = ∑ n ∈ Finset.Icc 1 N,
      ((arithCut V ArithmeticFunction.vonMangoldt n +
        (arithCut U muR * ArithmeticFunction.log) n -
        (vaughanA U V * zetaR) n + (arithTail U muR * vaughanB V) n : ℝ) : ℂ) * w n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [← vaughan_point U V n]
    _ = _ := by
      simp only [Complex.ofReal_add, Complex.ofReal_sub, add_mul, sub_mul,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]

end P259


/- VaughanExtra -/

open scoped BigOperators
open Finset

namespace P259

/-- Reindex a finite collection of positive divisor pairs as a hyperbolic region.
The lower limits of one keep all natural-number divisions away from zero. -/
theorem sum_divisorsAntidiagonal_hyperbola {R : Type*} [AddCommMonoid R]
    (N : ℕ) (F : ℕ → ℕ → R) :
    (∑ k ∈ Finset.Icc 1 N, ∑ p ∈ k.divisorsAntidiagonal, F p.1 p.2) =
      ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d), F d m := by
  classical
  calc
    _ = ∑ x ∈ (Finset.Icc 1 N).sigma (fun k => k.divisorsAntidiagonal),
        F x.2.1 x.2.2 := Finset.sum_sigma' (Finset.Icc 1 N)
          (fun k => k.divisorsAntidiagonal) (fun _ p => F p.1 p.2)
    _ = ∑ y ∈ (Finset.Icc 1 N).sigma (fun d => Finset.Icc 1 (N / d)),
        F y.1 y.2 := by
      refine Finset.sum_bij'
        (fun x _ => (⟨x.2.1, x.2.2⟩ : Σ _d : ℕ, ℕ))
        (fun y _ => (⟨y.1 * y.2, (y.1, y.2)⟩ : Σ _k : ℕ, ℕ × ℕ))
        ?_ ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hk, hp⟩ := Finset.mem_sigma.mp hx
        obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
        have he : x.2.1 * x.2.2 = x.1 :=
          (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hd : 0 < x.2.1 := Nat.pos_of_ne_zero
          (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp)
        have hm : 0 < x.2.2 := Nat.pos_of_ne_zero
          (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)
        apply Finset.mem_sigma.mpr
        constructor
        · apply Finset.mem_Icc.mpr
          refine ⟨hd, ?_⟩
          calc
            x.2.1 ≤ x.2.1 * x.2.2 := Nat.le_mul_of_pos_right _ hm
            _ = x.1 := he
            _ ≤ N := hkN
        · apply Finset.mem_Icc.mpr
          refine ⟨hm, (Nat.le_div_iff_mul_le hd).mpr ?_⟩
          calc
            x.2.2 * x.2.1 = x.2.1 * x.2.2 := Nat.mul_comm _ _
            _ = x.1 := he
            _ ≤ N := hkN
      · intro y hy
        obtain ⟨hd, hm⟩ := Finset.mem_sigma.mp hy
        obtain ⟨hd1, hdN⟩ := Finset.mem_Icc.mp hd
        obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
        have hp : 0 < y.1 * y.2 := Nat.mul_pos hd1 hm1
        have hle : y.1 * y.2 ≤ N := by
          rw [Nat.mul_comm]
          exact (Nat.le_div_iff_mul_le hd1).mp hmN
        apply Finset.mem_sigma.mpr
        exact ⟨Finset.mem_Icc.mpr ⟨hp, hle⟩,
          Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt hp⟩⟩
      · rintro ⟨k, a, b⟩ hx
        have he : a * b = k :=
          (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx).2).1
        subst k
        rfl
      · rintro ⟨d, m⟩ hy
        rfl
      · intro x hx
        rfl
    _ = _ := Finset.sum_sigma (Finset.Icc 1 N)
      (fun d => Finset.Icc 1 (N / d)) (fun y => F y.1 y.2)

/-- Weighted Dirichlet convolution becomes an ordinary double sum in the
hyperbolic region. This is the bridge from Vaughan's arithmetic-function
identity to Type I and Type II bilinear sums. -/
theorem weighted_convolution_hyperbola {R : Type*} [Semiring R]
    (N : ℕ) (f g : ArithmeticFunction R) (w : ℕ → R) :
    (∑ k ∈ Finset.Icc 1 N, (f * g) k * w k) =
      ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d),
        f d * g m * w (d * m) := by
  calc
    _ = ∑ k ∈ Finset.Icc 1 N, ∑ p ∈ k.divisorsAntidiagonal,
        f p.1 * g p.2 * w (p.1 * p.2) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [ArithmeticFunction.mul_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]
    _ = _ := sum_divisorsAntidiagonal_hyperbola N
      (fun d m => f d * g m * w (d * m))

/-- The real-coefficient / complex-weight version used for the Möbius,
logarithm and von Mangoldt coefficients in exponential sums. -/
theorem weighted_real_convolution_hyperbola
    (N : ℕ) (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ) :
    (∑ k ∈ Finset.Icc 1 N, ((f * g) k : ℂ) * w k) =
      ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d),
        (f d : ℂ) * (g m : ℂ) * w (d * m) := by
  calc
    _ = ∑ k ∈ Finset.Icc 1 N, ∑ p ∈ k.divisorsAntidiagonal,
        (f p.1 : ℂ) * (g p.2 : ℂ) * w (p.1 * p.2) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Complex.ofReal_mul, (Nat.mem_divisorsAntidiagonal.mp hp).1]
    _ = _ := sum_divisorsAntidiagonal_hyperbola N
      (fun d m => (f d : ℂ) * (g m : ℂ) * w (d * m))

theorem weighted_real_convolution_hyperbola_factored
    (N : ℕ) (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ) :
    (∑ k ∈ Finset.Icc 1 N, ((f * g) k : ℂ) * w k) =
      ∑ d ∈ Finset.Icc 1 N, (f d : ℂ) *
        ∑ m ∈ Finset.Icc 1 (N / d), (g m : ℂ) * w (d * m) := by
  rw [weighted_real_convolution_hyperbola]
  simp only [Finset.mul_sum, mul_assoc]

end P259


/- Parameters -/

open scoped BigOperators

namespace P259

/-- Compatible positive savings, chosen once for all three analytic inputs. -/
structure DecimalBounds (c η : ℝ) : Prop where
  c_pos : 0 < c
  c_small : c < 1 / 100
  eta_pos : 0 < η
  eta_small : η < 1 / 2
  c_eta : c ≤ (1 - 2 * η) / 8
  fourier : ∀ (L : ℕ) (a : ℤ),
    ‖decimalFourier L a‖ ≤ 10 * (10 : ℝ) ^ (-c * L)
  fibre : ∀ δ L k a : ℕ, k ∣ 10 ^ L → ¬10 ∣ k →
    fourierFibre (δ + L) (k * 10 ^ δ) a ≤
      ((10 : ℝ) ^ L / (k : ℝ)) ^ η * ‖decimalFourier δ a‖
  progression : ∀ L m t : ℕ, 0 < m → m * t ≤ 10 ^ L →
    ‖∑ n ∈ Finset.range (t + 1), parityChar (m * n)‖ ≤
      100 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L)
  typeI : ∀ L m t : ℕ, 0 < m → m * t ≤ 10 ^ L →
    ‖∑ n ∈ Finset.range t, (Real.log n : ℂ) * parityChar (m * n)‖ ≤
      200 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) * Real.log ((10 : ℝ) ^ L)

lemma exists_decimalBounds : ∃ c η : ℝ, DecimalBounds c η := by
  obtain ⟨η, hη0, hηsmall, hfibre⟩ := exists_fourierFibre_bound
  obtain ⟨cF, hcF, hcFsmall, hF⟩ := exists_decimalFourier_saving
  obtain ⟨cI, hcI, hcIsmall, hI⟩ := exists_typeI_saving
  obtain ⟨r, hr1, hr10, hprog⟩ := exists_progression_inclusive_base
  obtain ⟨cP, hcP, hcPsmall, hP⟩ := exists_decimal_saving hr1 hr10
  let c := min cF (min cI (min cP ((1 - 2 * η) / 8)))
  have hcpos : 0 < c := lt_min hcF (lt_min hcI (lt_min hcP (by linarith)))
  have hcFc : c ≤ cF := min_le_left _ _
  have hcIc : c ≤ cI := (min_le_right _ _).trans (min_le_left _ _)
  have hcPc : c ≤ cP :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcη : c ≤ (1 - 2 * η) / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨c, η, ⟨hcpos, hcFc.trans_lt hcFsmall, hη0, hηsmall, hcη,
    hF c hcFc, hfibre, ?_, ?_⟩⟩
  · intro L m t hm hmt
    exact (hprog L m t hm hmt).trans
      (mul_le_mul_of_nonneg_left (hP c hcPc L) (by positivity))
  · intro L m t hm hmt
    exact (hI c hcIc L m t hm hmt).2

lemma DecimalBounds.weighted_kernel {c η : ℝ} (h : DecimalBounds c η)
    {M : ℝ} (hM : 0 ≤ M) {L A : ℕ} (hL : 0 < L) (hA : A.Coprime (10 ^ L)) :
    (∑ a ∈ Finset.range (10 ^ L), ‖decimalFourier L a‖ ^ 2 *
      cyclicKernel M (10 ^ L) (A * a)) ≤
        401 * (10 : ℝ) ^ ((1 - c) * L) :=
  decimalFourier_weighted_kernel_bound h.c_pos.le hM h.fourier hL hA

end P259

/- PositiveIntervals.lean -/

open scoped BigOperators

namespace P259

lemma sum_Icc_one_eq_range {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℕ → A) :
    (∑ n ∈ Finset.Icc 1 N, f n) = ∑ i ∈ Finset.range N, f (1 + i) := by
  have hI : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hI, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]

lemma sum_range_succ_eq_zero_add_Icc {A : Type*} [AddCommMonoid A]
    (N : ℕ) (f : ℕ → A) :
    (∑ n ∈ Finset.range (N + 1), f n) = f 0 + ∑ n ∈ Finset.Icc 1 N, f n := by
  rw [sum_Icc_one_eq_range, Finset.sum_range_succ']
  simp only [Nat.add_comm, add_comm]

lemma log_nat_le_decimal {L n : ℕ} (hn : n ≤ 10 ^ L) :
    Real.log n ≤ Real.log ((10 : ℝ) ^ L) := by
  by_cases hn0 : n = 0
  · subst n
    simpa only [Nat.cast_zero, Real.log_zero] using
      Real.log_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10))
  · apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0)
    exact_mod_cast hn

lemma norm_sum_supported_Icc_le (N U : ℕ) (f : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ n ∈ Finset.Icc 1 N, ‖f n‖ ≤ B)
    (hs : ∀ n ∈ Finset.Icc 1 N, U < n → f n = 0) :
    ‖∑ n ∈ Finset.Icc 1 N, f n‖ ≤ (U : ℝ) * B := by
  have hsub : Finset.Icc 1 (min N U) ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨hn1, hnm⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨hn1, hnm.trans (min_le_left _ _)⟩
  have he : (∑ n ∈ Finset.Icc 1 (min N U), f n) =
      ∑ n ∈ Finset.Icc 1 N, f n := by
    apply Finset.sum_subset hsub
    intro n hn hnot
    apply hs n hn
    have hN := Finset.mem_Icc.mp hn
    simp only [Finset.mem_Icc, le_min_iff, not_and, not_le] at hnot
    omega
  rw [← he]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 (min N U), B :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n hn => hf n (hsub hn)))
    _ = (min N U : ℕ) * B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right N U) hB

end P259


/- TypeIIDefs.lean -/

open scoped BigOperators

namespace P259

noncomputable def fourierS3 (ell δ k r : ℕ) (M : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (k * 10 ^ δ), ‖decimalFourier δ a‖ ^ 2 *
    cyclicKernel M (10 ^ ell) (cyclicDist (k * 10 ^ δ) (a * r))

noncomputable def fourierKernelSum (ell M r : ℕ) : ℝ :=
  ∑ h₁ ∈ Finset.range (10 ^ ell), ∑ h₂ ∈ Finset.range (10 ^ ell),
    ‖decimalFourier ell h₁‖ * ‖decimalFourier ell h₂‖ *
      ∑ n ∈ Finset.range (10 ^ ell),
        cyclicKernel M (10 ^ ell) ((h₁ + h₂) * n + h₁ * r)

noncomputable def truncatedCorrelationL1 (ell b M a N r : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, ‖∑ m ∈ Finset.range M,
    truncatedChar ell ((b + m) * (a + n + r)) *
      truncatedChar ell ((b + m) * (a + n))‖

lemma fourierS3_nonneg (ell δ k r : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ fourierS3 ell δ k r M := by
  exact Finset.sum_nonneg (fun a ha =>
    mul_nonneg (sq_nonneg _) (cyclicKernel_nonneg hM _ _))

lemma fourierKernelSum_nonneg (ell M r : ℕ) : 0 ≤ fourierKernelSum ell M r := by
  unfold fourierKernelSum
  exact Finset.sum_nonneg (fun a ha => Finset.sum_nonneg (fun b hb =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Finset.sum_nonneg (fun n hn => cyclicKernel_nonneg (Nat.cast_nonneg M) _ _))))

lemma truncatedCorrelationL1_period_bound (ell b M a N r : ℕ) :
    truncatedCorrelationL1 ell b M a N r ≤
      ((N / 10 ^ ell : ℕ) + 1 : ℝ) * fourierKernelSum ell M r := by
  exact sum_norm_truncated_correlation_period_le ell b M a N r

end P259


/- Grouping.lean -/

open scoped BigOperators

namespace P259

noncomputable def groupResidueMass (N d a : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ h ∈ Finset.range N, if h % d = a % d then w h else 0

lemma group_sum_residue_classes (N d : ℕ) (hd : 0 < d) (f : ℕ → ℝ) :
    (∑ h ∈ Finset.range N, f h) =
      ∑ a ∈ Finset.range d, ∑ h ∈ Finset.range N, if h % d = a then f h else 0 := by
  calc
    _ = ∑ h ∈ Finset.range N, ∑ a ∈ Finset.range d,
        if h % d = a then f h else 0 := by
      apply Finset.sum_congr rfl
      intro h hh
      simp [Nat.mod_lt h hd]
    _ = _ := Finset.sum_comm

lemma group_dvd_add_iff_mod (d a h₁ h₂ : ℕ) (ha : a < d) (hh : h₁ % d = a) :
    d ∣ h₁ + h₂ ↔ h₂ % d = (d - a) % d := by
  have hc : (h₁ : ZMod d) = (a : ZMod d) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by simpa [Nat.mod_eq_of_lt ha] using hh)
  have hn : ((d - a : ℕ) : ZMod d) = -(a : ZMod d) := by
    rw [Nat.cast_sub ha.le, ZMod.natCast_self, zero_sub]
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, hc,
    ← ZMod.natCast_eq_natCast_iff', hn]
  exact add_eq_zero_iff_eq_neg'

lemma group_pair_residues (N d : ℕ) (hd : 0 < d) (w W : ℕ → ℝ) :
    (∑ h₁ ∈ Finset.range N, ∑ h₂ ∈ Finset.range N,
      if d ∣ h₁ + h₂ then w h₁ * w h₂ * W (h₁ % d) else 0) =
      ∑ a ∈ Finset.range d,
        groupResidueMass N d a w * groupResidueMass N d (d - a) w * W a := by
  rw [group_sum_residue_classes N d hd]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' := Finset.mem_range.mp ha
  calc
    _ = ∑ h₁ ∈ Finset.range N,
        (if h₁ % d = a then w h₁ else 0) *
          groupResidueMass N d (d - a) w * W a := by
      apply Finset.sum_congr rfl
      intro h₁ hh₁
      by_cases hh : h₁ % d = a
      · simp only [if_pos hh]
        unfold groupResidueMass
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro h₂ hh₂
        simp only [group_dvd_add_iff_mod d a h₁ h₂ ha' hh, hh]
        split_ifs <;> ring
      · simp [hh]
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      simp only [groupResidueMass, Nat.mod_eq_of_lt ha']

lemma group_cyclicDist_mod_mul (d h r : ℕ) :
    cyclicDist d ((h % d) * r) = cyclicDist d (h * r) := by
  unfold cyclicDist
  simp [Nat.mul_mod]

lemma group_gcd_sum_le_divisors (Q : ℕ) (hQ : 0 < Q) (f : ℕ → ℕ → ℕ → ℝ)
    (hf : ∀ a b d, 0 ≤ f a b d) :
    (∑ a ∈ Finset.range Q, ∑ b ∈ Finset.range Q, f a b ((a + b).gcd Q)) ≤
      ∑ d ∈ Q.divisors, ∑ a ∈ Finset.range Q, ∑ b ∈ Finset.range Q,
        if d ∣ a + b then f a b d else 0 := by
  calc
    _ ≤ ∑ a ∈ Finset.range Q, ∑ b ∈ Finset.range Q,
        ∑ d ∈ Q.divisors, if d ∣ a + b then f a b d else 0 := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      have hm : (a + b).gcd Q ∈ Q.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hQ.ne'⟩
      have hs := Finset.single_le_sum
        (f := fun d => if d ∣ a + b then f a b d else 0)
        (fun d hd => by split_ifs; exact hf a b d; exact le_rfl) hm
      simpa only [if_pos (Nat.gcd_dvd_left (a + b) Q)] using hs
    _ = _ := by
      calc
        _ = ∑ a ∈ Finset.range Q, ∑ d ∈ Q.divisors,
            ∑ b ∈ Finset.range Q, if d ∣ a + b then f a b d else 0 := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.sum_comm]
        _ = _ := Finset.sum_comm

lemma group_decimal_divisor_decomposition (ell d : ℕ) (hd : d ∣ 10 ^ ell) :
    ∃ δ ≤ ell, ∃ k ∈ unbalancedDecimalDivisors (ell - δ), d = k * 10 ^ δ := by
  induction ell generalizing d with
  | zero =>
      have he : d = 1 := Nat.dvd_one.mp (by simpa using hd)
      subst d
      refine ⟨0, le_rfl, 1, ?_, by simp⟩
      apply mem_unbalancedDecimalDivisors.mpr
      norm_num
  | succ ell ih =>
      by_cases hten : 10 ∣ d
      · obtain ⟨e, he⟩ := hten
        have hediv : e ∣ 10 ^ ell := by
          apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 10)
          simpa [he, pow_succ, Nat.mul_comm] using hd
        obtain ⟨δ, hδ, k, hk, hek⟩ := ih e hediv
        refine ⟨δ + 1, Nat.succ_le_succ hδ, k, ?_, ?_⟩
        · simpa only [Nat.add_sub_add_right] using hk
        · rw [he, hek, pow_succ]
          ring
      · refine ⟨0, Nat.zero_le _, d, ?_, by simp⟩
        exact mem_unbalancedDecimalDivisors.mpr ⟨by simpa using hd, hten⟩

lemma group_decimal_divisor_sum_le (ell : ℕ) (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    (∑ d ∈ (10 ^ ell).divisors, f d) ≤
      ∑ δ ∈ Finset.range (ell + 1),
        ∑ k ∈ unbalancedDecimalDivisors (ell - δ), f (k * 10 ^ δ) := by
  classical
  let s := (Finset.range (ell + 1)).sigma (fun δ => unbalancedDecimalDivisors (ell - δ))
  let p : (δ : ℕ) × ℕ → ℕ := fun t => t.2 * 10 ^ t.1
  have hs : (10 ^ ell).divisors ⊆ s.image p := by
    intro d hd
    obtain ⟨δ, hδ, k, hk, he⟩ :=
      group_decimal_divisor_decomposition ell d (Nat.mem_divisors.mp hd).1
    exact Finset.mem_image.mpr ⟨⟨δ, k⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by change δ < ell + 1; omega), hk⟩, he.symm⟩
  calc
    _ ≤ ∑ d ∈ s.image p, f d :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun d hd hnd => hf d)
    _ ≤ ∑ t ∈ s, f (p t) := Finset.sum_image_le_of_nonneg (fun d hd => hf d)
    _ = _ := by simp only [s, p, Finset.sum_sigma]

lemma group_norm_fourier_reflect (δ k a : ℕ) (ha : a ≤ k * 10 ^ δ) :
    ‖decimalFourier δ ((k * 10 ^ δ - a : ℕ) : ℤ)‖ = ‖decimalFourier δ a‖ := by
  have he : ((k * 10 ^ δ - a : ℕ) : ℤ) =
      -(a : ℤ) + (k : ℤ) * (10 : ℤ) ^ δ := by
    rw [Nat.cast_sub ha, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [he, decimalFourier_periodic, norm_decimalFourier_neg]


lemma group_harmonic_nonneg (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  exact Finset.sum_nonneg (fun i hi => by positivity)

lemma group_harmonic_mono {m n : ℕ} (h : m ≤ n) :
    (harmonic m : ℝ) ≤ (harmonic n : ℝ) := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun i hi hni => by positivity)

noncomputable def groupFourierGcdSum (ell M r : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (10 ^ ell), ∑ b ∈ Finset.range (10 ^ ell),
    ‖decimalFourier ell a‖ * ‖decimalFourier ell b‖ * ((a + b).gcd (10 ^ ell) : ℝ) *
      cyclicKernel M (10 ^ ell) (cyclicDist ((a + b).gcd (10 ^ ell)) (a * r))

noncomputable def groupFourierDivisorTerm (ell M r d : ℕ) : ℝ :=
  (d : ℝ) * ∑ a ∈ Finset.range d,
    fourierFibre ell d a * fourierFibre ell d (d - a) *
      cyclicKernel M (10 ^ ell) (cyclicDist d (a * r))

lemma groupFourierDivisorTerm_nonneg (ell M r d : ℕ) :
    0 ≤ groupFourierDivisorTerm ell M r d := by
  unfold groupFourierDivisorTerm
  exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun a ha =>
    mul_nonneg (mul_nonneg (fourierFibre_nonneg _ _ _) (fourierFibre_nonneg _ _ _))
      (cyclicKernel_nonneg (Nat.cast_nonneg _) _ _)))

lemma fourierKernelSum_le_gcd (ell M r : ℕ) :
    fourierKernelSum ell M r ≤ 2 * groupFourierGcdSum ell M r +
      2 * (10 : ℝ) ^ ell * (harmonic (10 ^ ell) : ℝ) *
        (∑ a ∈ Finset.range (10 ^ ell), ‖decimalFourier ell a‖) ^ 2 := by
  have hQ : 0 < (10 : ℕ) ^ ell := by positivity
  calc
    _ ≤ ∑ a ∈ Finset.range (10 ^ ell), ∑ b ∈ Finset.range (10 ^ ell),
        ‖decimalFourier ell a‖ * ‖decimalFourier ell b‖ *
          (2 * ((a + b).gcd (10 ^ ell) : ℝ) *
              cyclicKernel M (10 ^ ell) (cyclicDist ((a + b).gcd (10 ^ ell)) (a * r)) +
            2 * (10 : ℝ) ^ ell * (harmonic (10 ^ ell) : ℝ)) := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hbnd := cyclicKernel_affine_full_period_bound (Nat.cast_nonneg M) hQ (a + b) (a * r)
      simp only [add_comm (a * r), Nat.cast_pow, Nat.cast_ofNat] at hbnd
      apply hbnd.trans
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left
        (group_harmonic_mono (Nat.div_le_self _ _)) (by positivity)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, groupFourierGcdSum, pow_two]
      simp only [Finset.mul_sum, Finset.sum_mul]
      congr 1
      all_goals
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        ring

lemma groupFourierGcdSum_le_divisors (ell M r : ℕ) :
    groupFourierGcdSum ell M r ≤
      ∑ d ∈ (10 ^ ell).divisors, groupFourierDivisorTerm ell M r d := by
  have hg := group_gcd_sum_le_divisors (10 ^ ell) (by positivity)
    (fun a b d => ‖decimalFourier ell a‖ * ‖decimalFourier ell b‖ * (d : ℝ) *
      cyclicKernel M (10 ^ ell) (cyclicDist d (a * r)))
    (fun a b d => mul_nonneg
      (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Nat.cast_nonneg _))
      (cyclicKernel_nonneg (Nat.cast_nonneg _) _ _))
  refine hg.trans_eq ?_
  apply Finset.sum_congr rfl
  intro d hd
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by positivity)
  calc
    _ = (d : ℝ) * (∑ a ∈ Finset.range (10 ^ ell), ∑ b ∈ Finset.range (10 ^ ell),
        if d ∣ a + b then ‖decimalFourier ell a‖ * ‖decimalFourier ell b‖ *
          cyclicKernel M (10 ^ ell) (cyclicDist d ((a % d) * r)) else 0) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      rw [group_cyclicDist_mod_mul]
      split_ifs <;> ring
    _ = _ := by
      rw [group_pair_residues (10 ^ ell) d hdpos
        (fun a => ‖decimalFourier ell a‖)
        (fun a => cyclicKernel M (10 ^ ell) (cyclicDist d (a * r)))]
      rfl

lemma group_fibre_weight_identity (δ L k : ℕ) (η : ℝ) (hk : 0 < k) :
    ((k * 10 ^ δ : ℕ) : ℝ) * (((10 : ℝ) ^ L / k) ^ η) ^ 2 =
      (10 : ℝ) ^ ((δ : ℝ) + 2 * η * L) * (k : ℝ) ^ (1 - 2 * η) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← Real.rpow_natCast (((10 : ℝ) ^ L / k) ^ η) 2,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ L / k)]
  norm_num only [Nat.cast_ofNat]
  rw [Real.div_rpow (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ L) hk'.le,
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 10),
    Real.rpow_sub hk', Real.rpow_one, Real.rpow_add (by norm_num : (0 : ℝ) < 10),
    Real.rpow_natCast]
  rw [show (L : ℝ) * (η * 2) = 2 * η * L by ring,
    show η * 2 = 2 * η by ring]
  ring

lemma groupFourierDivisorTerm_le_S3 {c η : ℝ} (h : DecimalBounds c η)
    (ell δ k M r : ℕ) (hδ : δ ≤ ell)
    (hk : k ∈ unbalancedDecimalDivisors (ell - δ)) :
    groupFourierDivisorTerm ell M r (k * 10 ^ δ) ≤
      (10 : ℝ) ^ ((δ : ℝ) + 2 * η * ((ell - δ : ℕ) : ℝ)) *
        (k : ℝ) ^ (1 - 2 * η) * fourierS3 ell δ k r M := by
  obtain ⟨hkd, hk10⟩ := mem_unbalancedDecimalDivisors.mp hk
  have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hkd (by positivity)
  have hell : δ + (ell - δ) = ell := Nat.add_sub_of_le hδ
  have hf (a : ℕ) : fourierFibre ell (k * 10 ^ δ) a ≤
      ((10 : ℝ) ^ (ell - δ) / k) ^ η * ‖decimalFourier δ a‖ := by
    simpa only [hell] using h.fibre δ (ell - δ) k a hkd hk10
  have hcoef : 0 ≤ ((10 : ℝ) ^ (ell - δ) / k) ^ η :=
    Real.rpow_nonneg (by positivity) _
  unfold groupFourierDivisorTerm
  calc
    _ ≤ (k * 10 ^ δ : ℕ) *
        ∑ a ∈ Finset.range (k * 10 ^ δ),
          (((10 : ℝ) ^ (ell - δ) / k) ^ η) ^ 2 *
            (‖decimalFourier δ a‖ ^ 2 *
              cyclicKernel M (10 ^ ell) (cyclicDist (k * 10 ^ δ) (a * r))) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro a ha
      have haref := group_norm_fourier_reflect δ k a (Finset.mem_range.mp ha).le
      have hfneg := hf (k * 10 ^ δ - a)
      rw [haref] at hfneg
      have hp := mul_le_mul (hf a) hfneg (fourierFibre_nonneg _ _ _)
        (mul_nonneg hcoef (norm_nonneg _))
      have ht := mul_le_mul_of_nonneg_right hp
        (cyclicKernel_nonneg (Nat.cast_nonneg M) (10 ^ ell) (cyclicDist (k * 10 ^ δ) (a * r)))
      convert ht using 1 <;> ring
    _ = _ := by
      rw [← Finset.mul_sum, ← mul_assoc, group_fibre_weight_identity δ (ell - δ) k η hkpos]
      rfl


lemma groupFourierGcdSum_le_uniformS3 {c η : ℝ} (h : DecimalBounds c η)
    (ell M r : ℕ) (B : ℕ → ℝ)
    (hB : ∀ δ ≤ ell, 0 ≤ B δ)
    (hS : ∀ δ ≤ ell, ∀ k ∈ unbalancedDecimalDivisors (ell - δ),
      fourierS3 ell δ k r M ≤ B δ) :
    groupFourierGcdSum ell M r ≤
      2 * (ell + 1 : ℝ) * (10 : ℝ) ^ ell *
        ∑ δ ∈ Finset.range (ell + 1), (10 : ℝ) ^ (-2 * c * ((ell - δ : ℕ) : ℝ)) * B δ := by
  calc
    _ ≤ ∑ d ∈ (10 ^ ell).divisors, groupFourierDivisorTerm ell M r d :=
      groupFourierGcdSum_le_divisors ell M r
    _ ≤ ∑ δ ∈ Finset.range (ell + 1),
        ∑ k ∈ unbalancedDecimalDivisors (ell - δ),
          groupFourierDivisorTerm ell M r (k * 10 ^ δ) :=
      group_decimal_divisor_sum_le ell _ (groupFourierDivisorTerm_nonneg ell M r)
    _ ≤ ∑ δ ∈ Finset.range (ell + 1),
        2 * (ell + 1 : ℝ) * (10 : ℝ) ^ ell *
          ((10 : ℝ) ^ (-2 * c * ((ell - δ : ℕ) : ℝ)) * B δ) := by
      apply Finset.sum_le_sum
      intro δ hδmem
      have hδ : δ ≤ ell := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hδmem
      have hBδ := hB δ hδ
      have hL : ((ell - δ : ℕ) : ℝ) ≤ ell := by exact_mod_cast Nat.sub_le ell δ
      have hexp : (δ : ℝ) + (ell - δ : ℕ) - 2 * c * (ell - δ : ℕ) =
          (ell : ℝ) + (-2 * c * (ell - δ : ℕ)) := by
        rw [Nat.cast_sub hδ]
        ring
      calc
        _ ≤ ∑ k ∈ unbalancedDecimalDivisors (ell - δ),
            (10 : ℝ) ^ ((δ : ℝ) + 2 * η * ((ell - δ : ℕ) : ℝ)) *
              (k : ℝ) ^ (1 - 2 * η) * fourierS3 ell δ k r M :=
          Finset.sum_le_sum (fun k hk => groupFourierDivisorTerm_le_S3 h ell δ k M r hδ hk)
        _ ≤ ∑ k ∈ unbalancedDecimalDivisors (ell - δ),
            (10 : ℝ) ^ ((δ : ℝ) + 2 * η * ((ell - δ : ℕ) : ℝ)) *
              (k : ℝ) ^ (1 - 2 * η) * B δ := by
          apply Finset.sum_le_sum
          intro k hk
          exact mul_le_mul_of_nonneg_left (hS δ hδ k hk)
            (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
              (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        _ = ((10 : ℝ) ^ ((δ : ℝ) + 2 * η * ((ell - δ : ℕ) : ℝ)) *
              ∑ k ∈ unbalancedDecimalDivisors (ell - δ), (k : ℝ) ^ (1 - 2 * η)) * B δ := by
          rw [Finset.mul_sum, Finset.sum_mul]
        _ ≤ (2 * ((ell - δ : ℕ) + 1 : ℝ) *
              (10 : ℝ) ^ ((δ : ℝ) + (ell - δ : ℕ) - 2 * c * (ell - δ : ℕ))) * B δ :=
          mul_le_mul_of_nonneg_right
            (weighted_unbalancedDecimalDivisors_saving δ (ell - δ) η c h.eta_small.le h.c_eta) hBδ
        _ ≤ (2 * (ell + 1 : ℝ) *
              (10 : ℝ) ^ ((δ : ℝ) + (ell - δ : ℕ) - 2 * c * (ell - δ : ℕ))) * B δ := by
          apply mul_le_mul_of_nonneg_right _ hBδ
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by norm_num) _)
          nlinarith
        _ = _ := by
          rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 10), Real.rpow_natCast]
          ring
    _ = _ := by rw [Finset.mul_sum]

lemma group_fourierL1_le {c η : ℝ} (h : DecimalBounds c η) (ell : ℕ) :
    (∑ a ∈ Finset.range (10 ^ ell), ‖decimalFourier ell a‖) ≤
      (10 : ℝ) ^ (η * ell) := by
  have hf := h.fibre 0 ell 1 0 (one_dvd _) (by norm_num)
  simpa [fourierFibre, Nat.mod_one, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 10),
    mul_comm (ell : ℝ) η] using hf

lemma group_fourierL1_error_le {c η : ℝ} (h : DecimalBounds c η) (ell : ℕ) :
    2 * (10 : ℝ) ^ ell * (harmonic (10 ^ ell) : ℝ) *
        (∑ a ∈ Finset.range (10 ^ ell), ‖decimalFourier ell a‖) ^ 2 ≤
      2 * (harmonic (10 ^ ell) : ℝ) * (10 : ℝ) ^ ((2 - c) * ell) := by
  have hs := group_fourierL1_le h ell
  have hs0 : 0 ≤ ∑ a ∈ Finset.range (10 ^ ell), ‖decimalFourier ell a‖ :=
    Finset.sum_nonneg (fun a ha => norm_nonneg _)
  have hs2 : (∑ a ∈ Finset.range (10 ^ ell), ‖decimalFourier ell a‖) ^ 2 ≤
      ((10 : ℝ) ^ (η * ell)) ^ 2 := pow_le_pow_left₀ hs0 hs 2
  calc
    _ ≤ 2 * (10 : ℝ) ^ ell * (harmonic (10 ^ ell) : ℝ) *
        ((10 : ℝ) ^ (η * ell)) ^ 2 :=
      mul_le_mul_of_nonneg_left hs2
        (mul_nonneg (by positivity) (group_harmonic_nonneg _))
    _ = 2 * (harmonic (10 ^ ell) : ℝ) * (10 : ℝ) ^ ((1 + 2 * η) * ell) := by
      rw [← Real.rpow_natCast ((10 : ℝ) ^ (η * ell)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      norm_num only [Nat.cast_ofNat]
      calc
        _ = 2 * (harmonic (10 ^ ell) : ℝ) *
            ((10 : ℝ) ^ ell * (10 : ℝ) ^ (η * ell * 2)) := by ring
        _ = _ := by
          rw [← Real.rpow_natCast (10 : ℝ) ell,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 10)]
          congr 2
          ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (group_harmonic_nonneg _))
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10)
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg ell)
      have hc := h.c_eta
      have hp := h.c_pos
      linarith

lemma fourierKernelSum_le_uniformS3 {c η : ℝ} (h : DecimalBounds c η)
    (ell M r : ℕ) (B : ℕ → ℝ)
    (hB : ∀ δ ≤ ell, 0 ≤ B δ)
    (hS : ∀ δ ≤ ell, ∀ k ∈ unbalancedDecimalDivisors (ell - δ),
      fourierS3 ell δ k r M ≤ B δ) :
    fourierKernelSum ell M r ≤
      4 * (ell + 1 : ℝ) * (10 : ℝ) ^ ell *
        (∑ δ ∈ Finset.range (ell + 1), (10 : ℝ) ^ (-2 * c * ((ell - δ : ℕ) : ℝ)) * B δ) +
      2 * (harmonic (10 ^ ell) : ℝ) * (10 : ℝ) ^ ((2 - c) * ell) := by
  have hg := groupFourierGcdSum_le_uniformS3 h ell M r B hB hS
  have he := group_fourierL1_error_le h ell
  have hraw := fourierKernelSum_le_gcd ell M r
  nlinarith

end P259


/- S3.lean -/

open Finset
open scoped BigOperators

namespace P259

lemma norm_decimalFourier_succ_le (j : ℕ) (a : ℤ) :
    ‖decimalFourier (j + 1) a‖ ≤ ‖decimalFourier j a‖ := by
  rw [decimalFourier_succ, norm_mul, norm_div]
  norm_num only [Complex.norm_ofNat]
  have hd : ‖digitMask (decimalRoot (j + 1) a)‖ / 10 ≤ 1 := by
    have h := norm_digitMask_le_ten (norm_decimalRoot (j + 1) a)
    linarith
  exact (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans_eq (one_mul _)

lemma norm_decimalFourier_antitone (a : ℤ) :
    Antitone (fun j : ℕ => ‖decimalFourier j a‖) :=
  antitone_nat_of_succ_le (fun j => norm_decimalFourier_succ_le j a)

lemma cyclicKernel_block_progression {B H : ℕ} (hB : 0 < B) (hH : 0 < H)
    {T : ℝ} (hT : 0 ≤ T) (r b : ℕ) :
    (∑ i ∈ range H, cyclicKernel T (B * H) (b + (B * r) * i)) ≤
      2 * (r.gcd H : ℝ) * cyclicKernel T (B * H) (cyclicDist (B * r.gcd H) b) +
        2 * H * (harmonic (H / r.gcd H) : ℝ) := by
  have hg : 0 < r.gcd H := Nat.gcd_pos_of_pos_right r hH
  have hdiv : r.gcd H ∣ H := Nat.gcd_dvd_right r H
  have hq : 0 < B * H := Nat.mul_pos hB hH
  have hperiod : (B * H) / (B * r).gcd (B * H) = H / r.gcd H := by
    rw [Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hB]
  have hp := cyclicKernel_progression_periodic T hq (B * r) b
  rw [hperiod] at hp
  have he := sum_periodic_range_mul
    (fun i => cyclicKernel T (B * H) (b + (B * r) * i)) hp (r.gcd H)
  rw [Nat.mul_div_cancel' hdiv] at he
  have hb := cyclicKernel_progression_bound hT hq (B * r) b
  rw [hperiod, Nat.gcd_mul_left] at hb
  rw [he]
  refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans_eq ?_
  have hmul : (r.gcd H : ℝ) * ((H / r.gcd H : ℕ) : ℝ) = H := by
    exact_mod_cast Nat.mul_div_cancel' hdiv
  calc
    _ = 2 * (r.gcd H : ℝ) * cyclicKernel T (B * H) (cyclicDist (B * r.gcd H) b) +
        2 * ((r.gcd H : ℝ) * ((H / r.gcd H : ℕ) : ℝ)) *
          (harmonic (H / r.gcd H) : ℝ) := by ring
    _ = _ := by rw [hmul]

lemma cyclicKernel_gcd_rescale {B H r : ℕ} (hB : 0 < B) (hH : 0 < H)
    (T : ℝ) (a : ℕ) :
    (r.gcd H : ℝ) * cyclicKernel T (B * H) (cyclicDist (B * r.gcd H) (a * r)) =
      (H : ℝ) * cyclicKernel (T * r.gcd H / H) B (a * (r / r.gcd H)) := by
  have hg : 0 < r.gcd H := Nat.gcd_pos_of_pos_right r hH
  have hgd : r.gcd H ∣ H := Nat.gcd_dvd_right r H
  have hgr : r.gcd H ∣ r := Nat.gcd_dvd_left r H
  have hgle : r.gcd H ≤ H := Nat.le_of_dvd hH hgd
  have hBr : 0 < B * r.gcd H := Nat.mul_pos hB hg
  have hBrle : B * r.gcd H ≤ B * H := Nat.mul_le_mul_left B hgle
  rw [cyclicKernel_rescale hBr hBrle]
  have he : a * r = r.gcd H * (a * (r / r.gcd H)) := by
    calc
      a * r = a * (r.gcd H * (r / r.gcd H)) := by rw [Nat.mul_div_cancel' hgr]
      _ = _ := by ring
  have hcap : T * (B * r.gcd H : ℕ) / (B * H : ℕ) = T * r.gcd H / H := by
    have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
    push_cast
    field_simp
  rw [hcap, he, Nat.mul_comm B (r.gcd H), cyclicKernel_scale hg]
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hg0 : (r.gcd H : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  push_cast
  field_simp

lemma fourierS3_split {ell j H r : ℕ} {M : ℝ} (hH : 0 < H)
    (hdQ : H * 10 ^ j ≤ 10 ^ ell) :
    fourierS3 ell j H r M =
      ((10 : ℝ) ^ ell / (H * 10 ^ j : ℕ)) *
        ∑ a ∈ range (10 ^ j), ‖decimalFourier j a‖ ^ 2 *
          ∑ i ∈ range H, cyclicKernel (M * (H * 10 ^ j : ℕ) / (10 : ℝ) ^ ell)
            (10 ^ j * H) (a * r + (10 ^ j * r) * i) := by
  have hd : 0 < H * 10 ^ j := Nat.mul_pos hH (by positivity)
  unfold fourierS3
  simp_rw [cyclicKernel_rescale hd hdQ]
  rw [mul_comm H (10 ^ j), sum_blocks, sum_comm]
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hf : decimalFourier j ((10 : ℤ) ^ j * (i : ℤ) + (a : ℤ)) = decimalFourier j a := by
    rw [add_comm, mul_comm ((10 : ℤ) ^ j) (i : ℤ), decimalFourier_periodic]
  rw [hf]
  have he : (10 ^ j * i + a) * r = a * r + (10 ^ j * r) * i := by ring
  rw [he]
  ring

/-- The exact progression reduction common to the small- and large-delta estimates. -/
lemma fourierS3_progression {ell j H r : ℕ} {M : ℝ} (hM : 0 ≤ M) (hH : 0 < H)
    (hdQ : H * 10 ^ j ≤ 10 ^ ell) :
    fourierS3 ell j H r M ≤
      (2 * (10 : ℝ) ^ ell / (10 : ℝ) ^ j) *
        ((∑ a ∈ range (10 ^ j), ‖decimalFourier j a‖ ^ 2 *
          cyclicKernel (M * r.gcd H * (10 : ℝ) ^ j / (10 : ℝ) ^ ell)
            (10 ^ j) (a * (r / r.gcd H))) + (harmonic (H / r.gcd H) : ℝ)) := by
  have hB : 0 < (10 : ℕ) ^ j := by positivity
  have hQ : (0 : ℝ) < (10 : ℝ) ^ ell := by positivity
  let T : ℝ := M * (H * 10 ^ j : ℕ) / (10 : ℝ) ^ ell
  have hT : 0 ≤ T := by dsimp [T]; positivity
  rw [fourierS3_split hH hdQ]
  have hbound (a : ℕ) :
      (∑ i ∈ range H, cyclicKernel T (10 ^ j * H) (a * r + (10 ^ j * r) * i)) ≤
        2 * H * cyclicKernel (M * r.gcd H * (10 : ℝ) ^ j / (10 : ℝ) ^ ell)
          (10 ^ j) (a * (r / r.gcd H)) + 2 * H * (harmonic (H / r.gcd H) : ℝ) := by
    have h := cyclicKernel_block_progression hB hH hT r (a * r)
    rw [mul_assoc 2 (r.gcd H : ℝ), cyclicKernel_gcd_rescale hB hH] at h
    have he : T * r.gcd H / H = M * r.gcd H * (10 : ℝ) ^ j / (10 : ℝ) ^ ell := by
      have hH0 : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
      dsimp [T]
      push_cast
      field_simp
    simpa only [he, mul_assoc] using h
  have hs := sum_le_sum (fun a (ha : a ∈ range (10 ^ j)) =>
    mul_le_mul_of_nonneg_left (hbound a) (sq_nonneg (‖decimalFourier j a‖)))
  refine (mul_le_mul_of_nonneg_left hs (by positivity :
    0 ≤ (10 : ℝ) ^ ell / (H * 10 ^ j : ℕ))).trans_eq ?_
  simp_rw [mul_add, sum_add_distrib]
  have hfirst :
      (∑ a ∈ range (10 ^ j), ‖decimalFourier j a‖ ^ 2 *
        (2 * H * cyclicKernel (M * r.gcd H * (10 : ℝ) ^ j / (10 : ℝ) ^ ell)
          (10 ^ j) (a * (r / r.gcd H)))) =
      2 * H * ∑ a ∈ range (10 ^ j), ‖decimalFourier j a‖ ^ 2 *
        cyclicKernel (M * r.gcd H * (10 : ℝ) ^ j / (10 : ℝ) ^ ell)
          (10 ^ j) (a * (r / r.gcd H)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a ha
    ring
  rw [hfirst, ← sum_mul, decimalFourier_parseval, one_mul]
  have hH0 : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  push_cast
  field_simp

lemma fourierS3_small_raw {ell δ k r : ℕ} {M : ℝ} (hM : 0 ≤ M) (hk : 0 < k)
    (hdQ : k * 10 ^ δ ≤ 10 ^ ell) :
    fourierS3 ell δ k r M ≤ 2 * r.gcd k * M +
      2 * ((10 : ℝ) ^ ell / (10 : ℝ) ^ δ) * (harmonic (k / r.gcd k) : ℝ) := by
  have h := fourierS3_progression (r := r) hM hk hdQ
  have hs : (∑ a ∈ range (10 ^ δ), ‖decimalFourier δ a‖ ^ 2 *
      cyclicKernel (M * r.gcd k * (10 : ℝ) ^ δ / (10 : ℝ) ^ ell)
        (10 ^ δ) (a * (r / r.gcd k))) ≤
      M * r.gcd k * (10 : ℝ) ^ δ / (10 : ℝ) ^ ell := by
    calc
      _ ≤ ∑ a ∈ range (10 ^ δ), ‖decimalFourier δ a‖ ^ 2 *
          (M * r.gcd k * (10 : ℝ) ^ δ / (10 : ℝ) ^ ell) := by
        exact sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left
          (cyclicKernel_le_cap _ _ _) (sq_nonneg _))
      _ = _ := by rw [← sum_mul, decimalFourier_parseval, one_mul]
  refine (h.trans (mul_le_mul_of_nonneg_left (add_le_add hs le_rfl) (by positivity))).trans_eq ?_
  field_simp

lemma s3_harmonic_nonneg (n : ℕ) : (0 : ℝ) ≤ harmonic n := by
  unfold harmonic
  push_cast
  exact sum_nonneg (fun i hi => by positivity)

lemma s3_harmonic_mono : Monotone (fun n : ℕ => (harmonic n : ℝ)) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [harmonic_succ, Rat.cast_add]
  exact le_add_of_nonneg_right (by positivity)

lemma s3_decimal_divisor_le {ell δ k : ℕ} (hδ : δ ≤ ell) (hk : k ∣ 10 ^ (ell - δ)) :
    k * 10 ^ δ ≤ 10 ^ ell := by
  have hdiv : k * 10 ^ δ ∣ 10 ^ ell := by
    have h := Nat.mul_dvd_mul hk (dvd_refl (10 ^ δ))
    rwa [← pow_add, Nat.sub_add_cancel hδ] at h
  exact Nat.le_of_dvd (by positivity) hdiv

lemma fourierS3_small {ell μ ρ δ k r : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (hMμ : M ≤ (10 : ℝ) ^ μ) (hell : ell = μ + 2 * ρ)
    (hr : 0 < r) (hrρ : r < 10 ^ ρ) (hδ : δ ≤ ell) (hkd : k ∣ 10 ^ (ell - δ)) :
    fourierS3 ell δ k r M ≤ 2 * (10 : ℝ) ^ ell * (1 + (harmonic (10 ^ ell) : ℝ)) := by
  have hk : 0 < k := Nat.pos_of_dvd_of_pos hkd (by positivity)
  have hdQ := s3_decimal_divisor_le hδ hkd
  have hg : (r.gcd k : ℝ) ≤ (10 : ℝ) ^ ρ := by
    exact_mod_cast (Nat.le_of_dvd hr (Nat.gcd_dvd_left r k)).trans hrρ.le
  have hpow : (10 : ℝ) ^ ρ * (10 : ℝ) ^ μ ≤ (10 : ℝ) ^ ell := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hgm : (r.gcd k : ℝ) * M ≤ (10 : ℝ) ^ ell :=
    (mul_le_mul hg hMμ hM (by positivity)).trans hpow
  have hkQ : k ≤ 10 ^ ell := by
    calc
      k = k * 1 := by simp
      _ ≤ k * 10 ^ δ := Nat.mul_le_mul_left _ (one_le_pow₀ (by norm_num))
      _ ≤ _ := hdQ
  have hh : (harmonic (k / r.gcd k) : ℝ) ≤ harmonic (10 ^ ell) :=
    s3_harmonic_mono ((Nat.div_le_self k _).trans hkQ)
  have hQdiv : (10 : ℝ) ^ ell / (10 : ℝ) ^ δ ≤ (10 : ℝ) ^ ell :=
    div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  have hprod : ((10 : ℝ) ^ ell / (10 : ℝ) ^ δ) * (harmonic (k / r.gcd k) : ℝ) ≤
      (10 : ℝ) ^ ell * (harmonic (10 ^ ell) : ℝ) :=
    mul_le_mul hQdiv hh (s3_harmonic_nonneg _) (by positivity)
  have h := fourierS3_small_raw (r := r) hM hk hdQ
  nlinarith only [h, hgm, hprod]

lemma quotient_gcd_not_dvd_of_pow {p r H Δ : ℕ} (hH : 0 < H) (hr : 0 < r)
    (hpH : p ^ Δ ∣ H) (hrp : r < p ^ Δ) : ¬p ∣ r / r.gcd H := by
  intro hpr
  have hg : 0 < r.gcd H := Nat.gcd_pos_of_pos_right r hH
  have hc : (r / r.gcd H).Coprime (H / r.gcd H) :=
    Nat.coprime_div_gcd_div_gcd hg
  have hpc : p.Coprime (H / r.gcd H) := hc.of_dvd_left hpr
  have hpowc : (p ^ Δ).Coprime (H / r.gcd H) := hpc.pow_left Δ
  have hpdiv : p ^ Δ ∣ r.gcd H * (H / r.gcd H) := by
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right r H)]
  have hpg : p ^ Δ ∣ r.gcd H := hpowc.dvd_of_dvd_mul_right hpdiv
  have hpr : p ^ Δ ∣ r := hpg.trans (Nat.gcd_dvd_left r H)
  exact (not_le_of_gt hrp) (Nat.le_of_dvd hr hpr)

lemma decimal_quotient_gcd_coprime {k ρ r : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hrρ : r < 10 ^ ρ) :
    (r / r.gcd (k * 10 ^ (4 * ρ))).Coprime 10 := by
  have hH : 0 < k * 10 ^ (4 * ρ) := Nat.mul_pos hk (by positivity)
  have hp (p : ℕ) (hp10 : p ∣ 10) (h2p : 2 ≤ p) :
      ¬p ∣ r / r.gcd (k * 10 ^ (4 * ρ)) := by
    have hpow : p ^ (4 * ρ) ∣ k * 10 ^ (4 * ρ) :=
      dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hp10 (4 * ρ)) k
    have hten : 10 ^ ρ ≤ p ^ (4 * ρ) := by
      calc
        10 ^ ρ ≤ (2 ^ 4) ^ ρ := Nat.pow_le_pow_left (by norm_num) ρ
        _ = 2 ^ (4 * ρ) := (pow_mul _ _ _).symm
        _ ≤ p ^ (4 * ρ) := Nat.pow_le_pow_left h2p _
    exact quotient_gcd_not_dvd_of_pow hH hr hpow (hrρ.trans_le hten)
  have h2 : (r / r.gcd (k * 10 ^ (4 * ρ))).Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (hp 2 (by norm_num) (by norm_num))).symm
  have h5 : (r / r.gcd (k * 10 ^ (4 * ρ))).Coprime 5 :=
    ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr
      (hp 5 (by norm_num) (by norm_num))).symm
  exact h2.mul_right h5

lemma fourierS3_reduce_length {ell δ j k H r : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hj : j ≤ δ) (hsize : k * 10 ^ δ = H * 10 ^ j) :
    fourierS3 ell δ k r M ≤ fourierS3 ell j H r M := by
  unfold fourierS3
  rw [hsize]
  apply sum_le_sum
  intro a ha
  apply mul_le_mul_of_nonneg_right _ (cyclicKernel_nonneg hM _ _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (norm_decimalFourier_antitone a hj)

lemma fourierS3_large {c η : ℝ} (hb : DecimalBounds c η)
    {ell μ ρ δ k r : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (_hMμ : M ≤ (10 : ℝ) ^ μ) (_hell : ell = μ + 2 * ρ)
    (hr : 0 < r) (hrρ : r < 10 ^ ρ) (hδ : δ ≤ ell)
    (hkd : k ∣ 10 ^ (ell - δ)) (hlarge : 4 * ρ < δ) :
    fourierS3 ell δ k r M ≤
      (802 + 2 * (harmonic (10 ^ ell) : ℝ)) * (10 : ℝ) ^ ell *
        (10 : ℝ) ^ (-c * (δ - 4 * ρ : ℕ)) := by
  let j := δ - 4 * ρ
  let H := k * 10 ^ (4 * ρ)
  have hj : 0 < j := Nat.sub_pos_of_lt hlarge
  have hk : 0 < k := Nat.pos_of_dvd_of_pos hkd (by positivity)
  have hH : 0 < H := Nat.mul_pos hk (by positivity)
  have hdQ := s3_decimal_divisor_le hδ hkd
  have hsize : k * 10 ^ δ = H * 10 ^ j := by
    dsimp [H, j]
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hlarge.le]
  have hdQ' : H * 10 ^ j ≤ 10 ^ ell := by rwa [← hsize]
  have hreduce := fourierS3_reduce_length (ell := ell) (r := r) hM (Nat.sub_le δ (4 * ρ)) hsize
  have hprog := fourierS3_progression (ell := ell) (j := j) (r := r) hM hH hdQ'
  have hcop : (r / r.gcd H).Coprime (10 ^ j) :=
    (decimal_quotient_gcd_coprime hk hr hrρ).pow_right j
  have hw := hb.weighted_kernel
    (show 0 ≤ M * r.gcd H * (10 : ℝ) ^ j / (10 : ℝ) ^ ell by positivity) hj hcop
  have hw' : (∑ a ∈ range (10 ^ j), ‖decimalFourier j a‖ ^ 2 *
      cyclicKernel (M * r.gcd H * (10 : ℝ) ^ j / (10 : ℝ) ^ ell)
        (10 ^ j) (a * (r / r.gcd H))) ≤ 401 * (10 : ℝ) ^ ((1 - c) * j) := by
    simpa only [Nat.mul_comm] using hw
  have hHQ : H ≤ 10 ^ ell := by
    calc
      H = H * 1 := by simp
      _ ≤ H * 10 ^ j := Nat.mul_le_mul_left _ (one_le_pow₀ (by norm_num))
      _ ≤ _ := hdQ'
  have hh : (harmonic (H / r.gcd H) : ℝ) ≤ harmonic (10 ^ ell) :=
    s3_harmonic_mono ((Nat.div_le_self H _).trans hHQ)
  have hbound := (hreduce.trans hprog).trans
    (mul_le_mul_of_nonneg_left (add_le_add hw' hh) (by positivity))
  have he : (10 : ℝ) ^ ((1 - c) * j) / (10 : ℝ) ^ j =
      (10 : ℝ) ^ (-c * j) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub (by norm_num)]
    congr 1
    ring
  have hdec : 1 / (10 : ℝ) ^ j ≤ (10 : ℝ) ^ (-c * j) := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hc : c ≤ 1 := by linarith [hb.c_small]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  have herr : 2 * (10 : ℝ) ^ ell / (10 : ℝ) ^ j * (harmonic (10 ^ ell) : ℝ) ≤
      2 * (10 : ℝ) ^ ell * (10 : ℝ) ^ (-c * j) * (harmonic (10 ^ ell) : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hdec
      (mul_nonneg (by positivity : 0 ≤ 2 * (10 : ℝ) ^ ell) (s3_harmonic_nonneg (10 ^ ell)))
    calc
      _ = (2 * (10 : ℝ) ^ ell * (harmonic (10 ^ ell) : ℝ)) * (1 / (10 : ℝ) ^ j) := by ring
      _ ≤ (2 * (10 : ℝ) ^ ell * (harmonic (10 ^ ell) : ℝ)) * (10 : ℝ) ^ (-c * j) := h
      _ = _ := by ring
  calc
    _ ≤ 2 * (10 : ℝ) ^ ell / (10 : ℝ) ^ j *
        (401 * (10 : ℝ) ^ ((1 - c) * j) + (harmonic (10 ^ ell) : ℝ)) := hbound
    _ = 802 * (10 : ℝ) ^ ell * (10 : ℝ) ^ (-c * j) +
        2 * (10 : ℝ) ^ ell / (10 : ℝ) ^ j * (harmonic (10 ^ ell) : ℝ) := by
      rw [mul_add]
      congr 1
      calc
        _ = 802 * (10 : ℝ) ^ ell * ((10 : ℝ) ^ ((1 - c) * j) / (10 : ℝ) ^ j) := by ring
        _ = _ := by rw [he]
    _ ≤ 802 * (10 : ℝ) ^ ell * (10 : ℝ) ^ (-c * j) +
        2 * (10 : ℝ) ^ ell * (10 : ℝ) ^ (-c * j) * (harmonic (10 ^ ell) : ℝ) :=
      add_le_add le_rfl herr
    _ = _ := by ring

end P259


/- TypeIIParameters.lean -/

open scoped BigOperators

namespace P259

lemma exists_polynomial_decimal_bound (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ,
      (L + 1 : ℝ) ^ p ≤ C * (10 : ℝ) ^ (ε * L) := by
  by_cases hp : p = 0
  · subst p
    refine ⟨1, by norm_num, ?_⟩
    intro L
    simpa using Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 10)
      (mul_nonneg hε.le (Nat.cast_nonneg L))
  have hp0 : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  obtain ⟨A, hA, hgeom⟩ := exists_successor_le_geometric
    (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 10) (div_pos hε hp0))
  refine ⟨A ^ p, pow_pos (by linarith) _, ?_⟩
  intro L
  have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ L + 1) (hgeom L) p
  rw [mul_pow, ← pow_mul, ← Real.rpow_mul_natCast (by norm_num)] at h
  have he : (ε / (p : ℝ)) * ((L * p : ℕ) : ℝ) = ε * L := by
    push_cast
    field_simp
  rwa [he] at h

lemma harmonic_decimal_le (ell : ℕ) :
    (harmonic (10 ^ ell) : ℝ) ≤ 9 * (ell + 1 : ℝ) := by
  have h := harmonic_le_one_add_log (10 ^ ell)
  have hlog : Real.log 10 ≤ (9 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
    linarith
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
  have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg ell)
  nlinarith

lemma typeII_polynomial_coefficient (ell : ℕ) :
    4 * (ell + 1 : ℝ) ^ 2 * (802 + 2 * (harmonic (10 ^ ell) : ℝ)) +
      2 * (harmonic (10 ^ ell) : ℝ) ≤ 4000 * (ell + 1 : ℝ) ^ 3 := by
  have h := harmonic_decimal_le ell
  have hL : 1 ≤ (ell + 1 : ℝ) := by have : (0 : ℝ) ≤ ell := Nat.cast_nonneg ell; linarith
  have hsq : (ell + 1 : ℝ) ≤ (ell + 1 : ℝ) ^ 3 := by nlinarith [sq_nonneg (ell : ℝ)]
  have h2 : (ell + 1 : ℝ) ^ 2 ≤ (ell + 1 : ℝ) ^ 3 := by
    nlinarith [sq_nonneg (ell : ℝ), mul_nonneg (Nat.cast_nonneg ell) (sq_nonneg (ell : ℝ))]
  calc
    _ ≤ 4 * (ell + 1 : ℝ) ^ 2 * (802 + 18 * (ell + 1 : ℝ)) +
        18 * (ell + 1 : ℝ) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (by linarith)
    _ ≤ _ := by nlinarith

lemma typeII_floor_parameters {c : ℝ} (hc : 0 < c) (hcsmall : c < 1 / 100)
    (μ ν : ℕ) (hμν : μ ≤ ν) (hwindow : c * (μ + ν : ℕ) / 6 ≤ μ) :
    ∃ ρ : ℕ, 2 * ρ ≤ ν ∧
      4 * (ρ : ℝ) ≤ c * μ ∧
      (2 - c) * μ + 6 * (ρ : ℝ) ≤ (μ + ν : ℕ) ∧
      c ^ 2 / 24 * (μ + ν : ℕ) - 1 ≤ ρ := by
  let ξ := c ^ 2 / 24
  let ρ : ℕ := ⌊ξ * (μ + ν : ℕ)⌋₊
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hξsmall : ξ ≤ 1 / 4 := by
    dsimp [ξ]
    nlinarith
  have hfloor : (ρ : ℝ) ≤ ξ * (μ + ν : ℕ) := Nat.floor_le (by positivity)
  have hfloor' : ξ * (μ + ν : ℕ) < (ρ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsum : ((μ + ν : ℕ) : ℝ) = (μ : ℝ) + ν := by push_cast; rfl
  have hμνR : (μ : ℝ) ≤ ν := by exact_mod_cast hμν
  have hS : (0 : ℝ) ≤ (μ + ν : ℕ) := Nat.cast_nonneg _
  have hρν : 2 * ρ ≤ ν := by
    have hmul := mul_le_mul_of_nonneg_right hξsmall hS
    have hh : 2 * (ρ : ℝ) ≤ ν := by nlinarith
    exact_mod_cast hh
  have hfour : 4 * (ρ : ℝ) ≤ c * μ := by
    have hmul := mul_le_mul_of_nonneg_left hwindow hc.le
    dsimp [ξ] at hfloor
    nlinarith
  have hsecond : (2 - c) * μ + 6 * (ρ : ℝ) ≤ (μ + ν : ℕ) := by
    have hgap : 0 ≤ c * (2 - c) * (μ + ν : ℕ) :=
      mul_nonneg (mul_nonneg hc.le (by linarith)) (Nat.cast_nonneg _)
    have hhalf := mul_le_mul_of_nonneg_left hμνR (by linarith : 0 ≤ 2 - c)
    dsimp [ξ] at hfloor
    nlinarith
  refine ⟨ρ, hρν, hfour, hsecond, ?_⟩
  dsimp [ξ] at hfloor'
  linarith

lemma typeII_profile_delta_sum {c : ℝ} (hc : 0 ≤ c) (ell Δ : ℕ) :
    (∑ δ ∈ Finset.range (ell + 1),
      (10 : ℝ) ^ (-2 * c * (ell - δ : ℕ)) *
        (10 : ℝ) ^ (-c * ((δ : ℝ) - Δ))) ≤
      (ell + 1 : ℝ) * (10 : ℝ) ^ (-c * ell + c * Δ) := by
  calc
    _ ≤ ∑ _δ ∈ Finset.range (ell + 1), (10 : ℝ) ^ (-c * ell + c * Δ) := by
      apply Finset.sum_le_sum
      intro δ hδ
      have hδell : δ ≤ ell := by have := Finset.mem_range.mp hδ; omega
      rw [← Real.rpow_add (by norm_num), Nat.cast_sub hδell]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hδR : (δ : ℝ) ≤ ell := by exact_mod_cast hδell
      have hmul := mul_le_mul_of_nonneg_left hδR hc
      nlinarith
    _ = _ := by simp [mul_comm]

end P259


/- TypeIIClosing.lean -/

open scoped BigOperators

namespace P259

lemma fourierS3_profile {c η : ℝ} (hb : DecimalBounds c η)
    {ell μ ρ δ k r : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hMμ : M ≤ (10 : ℝ) ^ μ) (hell : ell = μ + 2 * ρ)
    (hr : 0 < r) (hrρ : r < 10 ^ ρ) (hδ : δ ≤ ell)
    (hkd : k ∣ 10 ^ (ell - δ)) :
    fourierS3 ell δ k r M ≤
      (802 + 2 * (harmonic (10 ^ ell) : ℝ)) * (10 : ℝ) ^ ell *
        (10 : ℝ) ^ (-c * ((δ : ℝ) - 4 * ρ)) := by
  by_cases hd : 4 * ρ < δ
  · have h := fourierS3_large hb hM hMμ hell hr hrρ hδ hkd hd
    simpa only [Nat.cast_sub hd.le, Nat.cast_mul, Nat.cast_ofNat] using h
  · have hd' : (δ : ℝ) ≤ 4 * ρ := by exact_mod_cast (by omega : δ ≤ 4 * ρ)
    have hp : 1 ≤ (10 : ℝ) ^ (-c * ((δ : ℝ) - 4 * ρ)) :=
      Real.one_le_rpow (by norm_num) (by nlinarith [hb.c_pos])
    have hh : 0 ≤ (harmonic (10 ^ ell) : ℝ) := group_harmonic_nonneg _
    have hsmall := fourierS3_small hM hMμ hell hr hrρ hδ hkd
    calc
      _ ≤ 2 * (10 : ℝ) ^ ell * (1 + (harmonic (10 ^ ell) : ℝ)) := hsmall
      _ ≤ (802 + 2 * (harmonic (10 ^ ell) : ℝ)) * (10 : ℝ) ^ ell := by
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 10) ell]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hp

lemma fourierKernelSum_explicit_bound {c η : ℝ} (hb : DecimalBounds c η)
    {ell μ ρ M r : ℕ} (hMμ : M ≤ 10 ^ μ) (hell : ell = μ + 2 * ρ)
    (hr : 0 < r) (hrρ : r < 10 ^ ρ) :
    fourierKernelSum ell M r ≤ 4000 * (ell + 1 : ℝ) ^ 3 *
      (10 : ℝ) ^ ((2 - c) * ell + 4 * c * ρ) := by
  let A : ℝ := 802 + 2 * (harmonic (10 ^ ell) : ℝ)
  let B (δ : ℕ) : ℝ := A * (10 : ℝ) ^ ell *
    (10 : ℝ) ^ (-c * ((δ : ℝ) - 4 * ρ))
  have hh : 0 ≤ (harmonic (10 ^ ell) : ℝ) := group_harmonic_nonneg _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB (δ : ℕ) (_ : δ ≤ ell) : 0 ≤ B δ := by dsimp [B]; positivity
  have hS (δ : ℕ) (hδ : δ ≤ ell) (k : ℕ)
      (hk : k ∈ unbalancedDecimalDivisors (ell - δ)) :
      fourierS3 ell δ k r M ≤ B δ := by
    obtain ⟨hkd, _⟩ := Finset.mem_filter.mp hk
    exact fourierS3_profile hb (Nat.cast_nonneg M)
      (by exact_mod_cast hMμ) hell hr hrρ hδ (Nat.mem_divisors.mp hkd).1
  have hbase := fourierKernelSum_le_uniformS3 hb ell M r B hB hS
  have hsum : (∑ δ ∈ Finset.range (ell + 1),
      (10 : ℝ) ^ (-2 * c * (ell - δ : ℕ)) * B δ) ≤
      (A * (10 : ℝ) ^ ell) *
        ((ell + 1 : ℝ) * (10 : ℝ) ^ (-c * ell + c * (4 * ρ : ℕ))) := by
    calc
      _ = (A * (10 : ℝ) ^ ell) * ∑ δ ∈ Finset.range (ell + 1),
          (10 : ℝ) ^ (-2 * c * (ell - δ : ℕ)) *
            (10 : ℝ) ^ (-c * ((δ : ℝ) - (4 * ρ : ℕ))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro δ hδ
        dsimp [B]
        push_cast
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (typeII_profile_delta_sum hb.c_pos.le ell (4 * ρ)) (by positivity)
  have hmain : 4 * (ell + 1 : ℝ) * (10 : ℝ) ^ ell *
      ((A * (10 : ℝ) ^ ell) *
        ((ell + 1 : ℝ) * (10 : ℝ) ^ (-c * ell + c * (4 * ρ : ℕ)))) =
      (4 * (ell + 1 : ℝ) ^ 2 * A) *
        (10 : ℝ) ^ ((2 - c) * ell + 4 * c * ρ) := by
    rw [← Real.rpow_natCast (10 : ℝ) ell]
    push_cast
    calc
      _ = (4 * (ell + 1 : ℝ) ^ 2 * A) *
          ((10 : ℝ) ^ (ell : ℝ) * (10 : ℝ) ^ (ell : ℝ) *
            (10 : ℝ) ^ (-c * ell + c * (4 * ρ))) := by ring
      _ = _ := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 2
        ring
  have herr : 2 * (harmonic (10 ^ ell) : ℝ) * (10 : ℝ) ^ ((2 - c) * ell) ≤
      2 * (harmonic (10 ^ ell) : ℝ) *
        (10 : ℝ) ^ ((2 - c) * ell + 4 * c * ρ) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have := mul_nonneg hb.c_pos.le (Nat.cast_nonneg ρ)
    linarith
  calc
    _ ≤ (4 * (ell + 1 : ℝ) ^ 2 * A) *
        (10 : ℝ) ^ ((2 - c) * ell + 4 * c * ρ) +
        2 * (harmonic (10 ^ ell) : ℝ) * (10 : ℝ) ^ ((2 - c) * ell + 4 * c * ρ) := by
      apply hbase.trans
      rw [← hmain]
      exact add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity)) herr
    _ = (4 * (ell + 1 : ℝ) ^ 2 * A + 2 * (harmonic (10 ^ ell) : ℝ)) *
        (10 : ℝ) ^ ((2 - c) * ell + 4 * c * ρ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (typeII_polynomial_coefficient ell)
      (Real.rpow_nonneg (by norm_num) _)

lemma truncatedCorrelationL1_decimal_bound {c η : ℝ} (hb : DecimalBounds c η)
    (μ ν ρ b M a N r : ℕ) (hMμ : M ≤ 10 ^ μ) (hNν : N ≤ 10 ^ ν)
    (hr : 0 < r) (hrρ : r < 10 ^ ρ)
    (hρν : 2 * ρ ≤ ν) (hfour : 4 * (ρ : ℝ) ≤ c * μ)
    (hsecond : (2 - c) * μ + 6 * (ρ : ℝ) ≤ (μ + ν : ℕ)) :
    truncatedCorrelationL1 (μ + 2 * ρ) b M a N r ≤
      8000 * ((μ + ν : ℕ) + 1 : ℝ) ^ 3 *
        (10 : ℝ) ^ ((μ + ν : ℕ) - (ρ : ℝ)) := by
  let ell := μ + 2 * ρ
  let E : ℝ := (2 - c) * ell + 4 * c * ρ
  have hellS : ell ≤ μ + ν := by dsimp [ell]; omega
  have hpoly : (ell + 1 : ℝ) ^ 3 ≤ ((μ + ν : ℕ) + 1 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hellS 1) 3
  have hpref : ((N / 10 ^ ell : ℕ) + 1 : ℝ) ≤
      1 + (10 : ℝ) ^ ((ν : ℝ) - ell) := by
    have hdiv : ((N / 10 ^ ell : ℕ) : ℝ) ≤ (10 : ℝ) ^ ν / (10 : ℝ) ^ ell := by
      calc
        _ ≤ (N : ℝ) / (10 ^ ell : ℕ) := Nat.cast_div_le
        _ ≤ _ := by
          norm_num only [Nat.cast_pow, Nat.cast_ofNat]
          apply div_le_div_of_nonneg_right (by exact_mod_cast hNν) (by positivity)
    rw [← Real.rpow_natCast (10 : ℝ) ν, ← Real.rpow_natCast (10 : ℝ) ell,
      ← Real.rpow_sub (by norm_num)] at hdiv
    linarith
  have hE : E ≤ (μ + ν : ℕ) - (ρ : ℝ) := by
    dsimp [E, ell]
    push_cast
    have hp : 2 * c * ρ ≤ ρ := by
      have h := mul_le_mul_of_nonneg_right (show 2 * c ≤ 1 by linarith [hb.c_small])
        (Nat.cast_nonneg ρ)
      simpa only [one_mul] using h
    push_cast at hsecond
    nlinarith
  have hE' : ((ν : ℝ) - ell) + E ≤ (μ + ν : ℕ) - (ρ : ℝ) := by
    dsimp [E, ell]
    push_cast
    have hp : 2 * c * ρ ≤ ρ := by
      have h := mul_le_mul_of_nonneg_right (show 2 * c ≤ 1 by linarith [hb.c_small])
        (Nat.cast_nonneg ρ)
      simpa only [one_mul] using h
    nlinarith
  have hpow : (1 + (10 : ℝ) ^ ((ν : ℝ) - ell)) * (10 : ℝ) ^ E ≤
      2 * (10 : ℝ) ^ ((μ + ν : ℕ) - (ρ : ℝ)) := by
    rw [add_mul, one_mul, ← Real.rpow_add (by norm_num)]
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10) hE
    have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10) hE'
    linarith
  calc
    _ ≤ ((N / 10 ^ ell : ℕ) + 1 : ℝ) * fourierKernelSum ell M r :=
      truncatedCorrelationL1_period_bound ell b M a N r
    _ ≤ (1 + (10 : ℝ) ^ ((ν : ℝ) - ell)) *
        (4000 * (ell + 1 : ℝ) ^ 3 * (10 : ℝ) ^ E) :=
      mul_le_mul hpref (fourierKernelSum_explicit_bound hb hMμ rfl hr hrρ)
        (fourierKernelSum_nonneg _ _ _) (by positivity)
    _ = (4000 * (ell + 1 : ℝ) ^ 3) *
        ((1 + (10 : ℝ) ^ ((ν : ℝ) - ell)) * (10 : ℝ) ^ E) := by ring
    _ ≤ (4000 * ((μ + ν : ℕ) + 1 : ℝ) ^ 3) *
        (2 * (10 : ℝ) ^ ((μ + ν : ℕ) - (ρ : ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by norm_num)) hpow
        (by positivity) (by positivity)
    _ = _ := by ring

end P259


/- TypeIIBilinear.lean -/

open scoped BigOperators ComplexConjugate

namespace P259

noncomputable def positiveBilinearL1 (μ ν : ℕ) (b : ℕ → ℂ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (10 ^ μ),
    ‖∑ n ∈ Finset.Icc 1 (10 ^ ν), b n * parityChar (m * n)‖

noncomputable def parityCorrelationL1 (M N r : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, ‖∑ m ∈ Finset.range M,
    parityChar ((1 + m) * (1 + n + r)) * parityChar ((1 + m) * (1 + n))‖

lemma positiveBilinearL1_nonneg (μ ν : ℕ) (b : ℕ → ℂ) :
    0 ≤ positiveBilinearL1 μ ν b :=
  Finset.sum_nonneg (fun m hm => norm_nonneg _)

lemma parityCorrelationL1_nonneg (M N r : ℕ) : 0 ≤ parityCorrelationL1 M N r :=
  Finset.sum_nonneg (fun n hn => norm_nonneg _)

lemma parityCorrelationL1_le_truncated (ell M N r : ℕ) :
    parityCorrelationL1 M N r ≤ truncatedCorrelationL1 ell 1 M 1 N r +
      ∑ n ∈ Finset.Icc 1 N, ‖∑ m ∈ Finset.Icc 1 M, carryError ell r (m, n)‖ := by
  rw [sum_Icc_one_eq_range]
  simp_rw [sum_Icc_one_eq_range]
  unfold parityCorrelationL1 truncatedCorrelationL1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n hn
  have he : (∑ m ∈ Finset.range M,
      parityChar ((1 + m) * (1 + n + r)) * parityChar ((1 + m) * (1 + n))) =
      (∑ m ∈ Finset.range M,
        truncatedChar ell ((1 + m) * (1 + n + r)) *
          truncatedChar ell ((1 + m) * (1 + n))) +
      ∑ m ∈ Finset.range M, carryError ell r (1 + m, 1 + n) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [carryError]
    ring
  rw [he]
  exact norm_add_le _ _

lemma positiveBilinearL1_vdc (μ ν ρ : ℕ) (hρν : ρ ≤ ν) (b : ℕ → ℂ)
    (hb : ∀ n ∈ Finset.Icc 1 (10 ^ ν), ‖b n‖ ≤ 1) :
    (positiveBilinearL1 μ ν b) ^ 2 ≤
      (2 * (10 : ℝ) ^ μ * (10 : ℝ) ^ ν / (10 : ℝ) ^ ρ) *
        ((10 : ℝ) ^ μ * (10 : ℝ) ^ ν +
          2 * ∑ r ∈ Finset.range (10 ^ ρ - 1),
            parityCorrelationL1 (10 ^ μ) (10 ^ ν - (r + 1)) (r + 1)) := by
  have hR : 0 < 10 ^ ρ := by positivity
  have hRN : 10 ^ ρ ≤ 10 ^ ν := Nat.pow_le_pow_right (by norm_num) hρν
  have hb' : ∀ n < 10 ^ ν, ‖b (1 + n)‖ ≤ 1 := by
    intro n hn
    exact hb _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have h := bilinear_van_der_corput (Finset.Icc 1 (10 ^ μ))
    (fun n => b (1 + n)) (fun m n => parityChar (m * (1 + n)))
    hR hRN hb' (by intro m hm n hn; simp)
  have hleft : (∑ m ∈ Finset.Icc 1 (10 ^ μ),
      ‖∑ n ∈ Finset.range (10 ^ ν), b (1 + n) * parityChar (m * (1 + n))‖) =
      positiveBilinearL1 μ ν b := by
    unfold positiveBilinearL1
    simp_rw [sum_Icc_one_eq_range]
  have hcorr (r : ℕ) : (∑ n ∈ Finset.range (10 ^ ν - (r + 1)),
      ‖∑ m ∈ Finset.Icc 1 (10 ^ μ),
        parityChar (m * (1 + (n + (r + 1)))) *
          conj (parityChar (m * (1 + n)))‖) =
      parityCorrelationL1 (10 ^ μ) (10 ^ ν - (r + 1)) (r + 1) := by
    simp only [parityChar_conj, sum_Icc_one_eq_range, parityCorrelationL1, Nat.add_assoc]
  simp_rw [hleft, hcorr] at h
  simpa only [Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat] using h

lemma exists_parityCorrelation_bound {c η : ℝ} (hb : DecimalBounds c η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ ν ρ N r : ℕ,
      N ≤ 10 ^ ν → 0 < r → r < 10 ^ ρ →
      2 * ρ ≤ ν → 4 * (ρ : ℝ) ≤ c * μ →
      (2 - c) * μ + 6 * (ρ : ℝ) ≤ (μ + ν : ℕ) →
      parityCorrelationL1 (10 ^ μ) N r ≤
        C * ((μ + ν : ℕ) + 1 : ℝ) ^ 3 *
          (10 : ℝ) ^ ((1 + ε) * (μ + ν : ℕ) - ρ) := by
  obtain ⟨D, hD, hcarry⟩ := exists_carry_error_bound hε
  refine ⟨8000 + D, by positivity, ?_⟩
  intro μ ν ρ N r hN hr hrρ hρν hfour hsecond
  have ht := truncatedCorrelationL1_decimal_bound hb μ ν ρ 1 (10 ^ μ) 1 N r
    le_rfl hN hr hrρ hρν hfour hsecond
  have he := hcarry μ ν ρ r hρν hrρ
    (Finset.Icc 1 (10 ^ μ)) (Finset.Icc 1 N) (Finset.Subset.refl _)
    (by
      intro n hn
      exact Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans hN⟩)
  have hp : 1 ≤ ((μ + ν : ℕ) + 1 : ℝ) ^ 3 :=
    one_le_pow₀ (by
      have hS : (0 : ℝ) ≤ ((μ + ν : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith)
  have hx : (10 : ℝ) ^ ((μ + ν : ℕ) - (ρ : ℝ)) ≤
      (10 : ℝ) ^ ((1 + ε) * (μ + ν : ℕ) - ρ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have := mul_nonneg hε.le (Nat.cast_nonneg (μ + ν))
    nlinarith
  have htp := mul_le_mul_of_nonneg_left hx
    (by positivity : 0 ≤ 8000 * ((μ + ν : ℕ) + 1 : ℝ) ^ 3)
  have hep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp hD.le)
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 10)
      ((1 + ε) * (μ + ν : ℕ) - ρ))
  have hsum := (parityCorrelationL1_le_truncated (μ + 2 * ρ) (10 ^ μ) N r).trans
    (add_le_add (ht.trans htp) (he.trans (by simpa only [mul_one] using hep)))
  exact hsum.trans_eq (by ring)

lemma positiveBilinearL1_square_bound {ε C : ℝ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (μ ν ρ : ℕ) (hρν : ρ ≤ ν)
    (b : ℕ → ℂ) (hb : ∀ n ∈ Finset.Icc 1 (10 ^ ν), ‖b n‖ ≤ 1)
    (hcorr : ∀ r : ℕ, 0 < r → r < 10 ^ ρ →
      parityCorrelationL1 (10 ^ μ) (10 ^ ν - r) r ≤
        C * ((μ + ν : ℕ) + 1 : ℝ) ^ 3 *
          (10 : ℝ) ^ ((1 + ε) * (μ + ν : ℕ) - ρ)) :
    (positiveBilinearL1 μ ν b) ^ 2 ≤
      (2 + 4 * C) * ((μ + ν : ℕ) + 1 : ℝ) ^ 3 *
        (10 : ℝ) ^ ((2 + ε) * (μ + ν : ℕ) - ρ) := by
  let P : ℝ := ((μ + ν : ℕ) + 1 : ℝ) ^ 3
  let X : ℝ := (10 : ℝ) ^ ((1 + ε) * (μ + ν : ℕ) - ρ)
  have hP : 1 ≤ P := one_le_pow₀ (by
      have hS : (0 : ℝ) ≤ ((μ + ν : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith)
  have hX : 0 ≤ X := Real.rpow_nonneg (by norm_num) _
  have hcorrsum : (∑ r ∈ Finset.range (10 ^ ρ - 1),
      parityCorrelationL1 (10 ^ μ) (10 ^ ν - (r + 1)) (r + 1)) ≤
      (10 : ℝ) ^ ρ * (C * P * X) := by
    calc
      _ ≤ ∑ _r ∈ Finset.range (10 ^ ρ - 1), C * P * X := by
        apply Finset.sum_le_sum
        intro r hr
        exact hcorr (r + 1) (by omega) (by have := Finset.mem_range.mp hr; omega)
      _ = ((10 ^ ρ - 1 : ℕ) : ℝ) * (C * P * X) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.sub_le (10 ^ ρ) 1) (by positivity)
  have hdiag : (10 : ℝ) ^ μ * (10 : ℝ) ^ ν ≤ (10 : ℝ) ^ ρ * X := by
    dsimp [X]
    rw [← pow_add, ← Real.rpow_natCast (10 : ℝ) (μ + ν),
      ← Real.rpow_natCast (10 : ℝ) ρ, ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have := mul_nonneg hε (Nat.cast_nonneg (μ + ν))
    nlinarith
  have hin : (10 : ℝ) ^ μ * (10 : ℝ) ^ ν +
      2 * (10 : ℝ) ^ ρ * (C * P * X) ≤
      (1 + 2 * C) * P * (10 : ℝ) ^ ρ * X := by
    have hp := mul_le_mul_of_nonneg_right hP
      (by positivity : 0 ≤ (10 : ℝ) ^ ρ * X)
    nlinarith only [hdiag, hp]
  have hpref : 0 ≤ 2 * (10 : ℝ) ^ μ * (10 : ℝ) ^ ν / (10 : ℝ) ^ ρ := by positivity
  calc
    _ ≤ (2 * (10 : ℝ) ^ μ * (10 : ℝ) ^ ν / (10 : ℝ) ^ ρ) *
        ((10 : ℝ) ^ μ * (10 : ℝ) ^ ν + 2 *
          ((10 : ℝ) ^ ρ * (C * P * X))) :=
      (positiveBilinearL1_vdc μ ν ρ hρν b hb).trans
        (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hcorrsum (by norm_num : (0 : ℝ) ≤ 2))) hpref)
    _ ≤ (2 * (10 : ℝ) ^ μ * (10 : ℝ) ^ ν / (10 : ℝ) ^ ρ) *
        ((1 + 2 * C) * P * (10 : ℝ) ^ ρ * X) := by
      apply mul_le_mul_of_nonneg_left _ hpref
      simpa only [mul_assoc] using hin
    _ = (2 + 4 * C) * P * ((10 : ℝ) ^ (μ + ν) * X) := by
      rw [pow_add]
      field_simp
      ring
    _ = _ := by
      dsimp [X, P]
      rw [← Real.rpow_natCast (10 : ℝ) (μ + ν), ← Real.rpow_add (by norm_num)]
      congr 2
      ring

end P259


/- TypeIIRectangle.lean -/

open scoped BigOperators

namespace P259

lemma exists_typeII_rectangle_bound {c η : ℝ} (hb : DecimalBounds c η) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ ν : ℕ,
      μ ≤ ν → c * (μ + ν : ℕ) / 6 ≤ μ →
      ∀ b : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 (10 ^ ν), ‖b n‖ ≤ 1) →
      positiveBilinearL1 μ ν b ≤
        C * (10 : ℝ) ^ ((1 - c ^ 2 / 96) * (μ + ν : ℕ)) := by
  have hc := hb.c_pos
  let ξ : ℝ := c ^ 2 / 24
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hε : 0 < ξ / 4 := by positivity
  obtain ⟨K, hK, hcorr⟩ := exists_parityCorrelation_bound hb hε
  obtain ⟨A, hA, hpoly⟩ := exists_polynomial_decimal_bound 3 hε
  let D : ℝ := 10 * (2 + 4 * K) * A
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D + 1, by positivity, ?_⟩
  intro μ ν hμν hwindow b hbcoef
  obtain ⟨ρ, hρν, hfour, hsecond, hfloor⟩ :=
    typeII_floor_parameters hb.c_pos hb.c_small μ ν hμν hwindow
  have hcorr' (r : ℕ) (hr : 0 < r) (hrρ : r < 10 ^ ρ) :
      parityCorrelationL1 (10 ^ μ) (10 ^ ν - r) r ≤
        K * ((μ + ν : ℕ) + 1 : ℝ) ^ 3 *
          (10 : ℝ) ^ ((1 + ξ / 4) * (μ + ν : ℕ) - ρ) :=
    hcorr μ ν ρ (10 ^ ν - r) r (Nat.sub_le _ _) hr hrρ hρν hfour hsecond
  have hsquare := positiveBilinearL1_square_bound hε.le hK.le μ ν ρ
    (by omega) b hbcoef hcorr'
  have hfloor' : ξ * (μ + ν : ℕ) - 1 ≤ ρ := hfloor
  have hexp : (2 + ξ / 4) * (μ + ν : ℕ) - (ρ : ℝ) ≤
      (2 - 3 * ξ / 4) * (μ + ν : ℕ) + 1 := by linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10) hexp
  have hpoly' := hpoly (μ + ν)
  have hbound : (positiveBilinearL1 μ ν b) ^ 2 ≤
      D * (10 : ℝ) ^ ((2 - ξ / 2) * (μ + ν : ℕ)) := by
    calc
      _ ≤ (2 + 4 * K) * ((μ + ν : ℕ) + 1 : ℝ) ^ 3 *
          (10 : ℝ) ^ ((2 + ξ / 4) * (μ + ν : ℕ) - ρ) := hsquare
      _ ≤ (2 + 4 * K) * ((μ + ν : ℕ) + 1 : ℝ) ^ 3 *
          (10 : ℝ) ^ ((2 - 3 * ξ / 4) * (μ + ν : ℕ) + 1) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ (2 + 4 * K) * (A * (10 : ℝ) ^ ((ξ / 4) * (μ + ν : ℕ))) *
          (10 : ℝ) ^ ((2 - 3 * ξ / 4) * (μ + ν : ℕ) + 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpoly' (by positivity)) (by positivity)
      _ = D * (10 : ℝ) ^ ((2 - ξ / 2) * (μ + ν : ℕ)) := by
        dsimp [D]
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 10), Real.rpow_one]
        calc
          _ = (10 * (2 + 4 * K) * A) *
              ((10 : ℝ) ^ ((ξ / 4) * (μ + ν : ℕ)) *
                (10 : ℝ) ^ ((2 - 3 * ξ / 4) * (μ + ν : ℕ))) := by ring
          _ = _ := by
            rw [← Real.rpow_add (by norm_num)]
            congr 2
            ring
  have hsqr : ((10 : ℝ) ^ ((1 - ξ / 4) * (μ + ν : ℕ))) ^ 2 =
      (10 : ℝ) ^ ((2 - ξ / 2) * (μ + ν : ℕ)) := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num only [Nat.cast_ofNat]
    congr 1
    ring
  have hDsq : D ≤ (D + 1) ^ 2 := by nlinarith [sq_nonneg D]
  have hout : positiveBilinearL1 μ ν b ≤
      (D + 1) * (10 : ℝ) ^ ((1 - ξ / 4) * (μ + ν : ℕ)) := by
    apply (sq_le_sq₀ (positiveBilinearL1_nonneg μ ν b) (by positivity)).mp
    rw [mul_pow, hsqr]
    exact hbound.trans (mul_le_mul_of_nonneg_right hDsq (by positivity))
  have hτ : ξ / 4 = c ^ 2 / 96 := by dsimp [ξ]; ring
  rwa [hτ] at hout

end P259


/- Cutoff.lean -/

open Finset
open scoped BigOperators

namespace P259

noncomputable def intervalIndicator {Q : ℕ} (a L : ℕ) (x : ZMod Q) : ℂ :=
  if a ≤ x.val ∧ x.val < a + L then 1 else 0

lemma intervalIndicator_fourier {Q : ℕ} [NeZero Q] (a L : ℕ) (hI : a + L ≤ Q)
    (h : ZMod Q) :
    normalizedDFT (intervalIndicator a L) h = (Q : ℂ)⁻¹ *
      ∑ j ∈ range L, ZMod.stdAddChar (((a + j) * (-h).val : ℕ) : ZMod Q) := by
  unfold normalizedDFT
  rw [ZMod.dft_apply, sum_zmod_cast Q]
  congr 1
  calc
    _ = ∑ n ∈ (range Q).filter (fun n => a ≤ n ∧ n < a + L),
        ZMod.stdAddChar (-((n : ZMod Q) * h)) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n hn
      simp only [smul_eq_mul, intervalIndicator,
        ZMod.val_natCast_of_lt (mem_range.mp hn)]
      split_ifs <;> simp
    _ = ∑ n ∈ Ico a (a + L), ZMod.stdAddChar (-((n : ZMod Q) * h)) := by
      congr 1
      ext n
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    _ = ∑ j ∈ range L, ZMod.stdAddChar (-(((a + j : ℕ) : ZMod Q) * h)) := by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      congr 1
      simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
      ring

lemma cyclicKernel_mono_cap {M N : ℝ} (hMN : M ≤ N) (Q t : ℕ) :
    cyclicKernel M Q t ≤ cyclicKernel N Q t := by
  unfold cyclicKernel
  split_ifs
  · exact hMN
  · exact min_le_min_right _ hMN

noncomputable def intervalFourierEnvelope {Q : ℕ} [NeZero Q] (h : ZMod Q) : ℝ :=
  (Q : ℝ)⁻¹ * cyclicKernel Q Q (-h).val

lemma intervalFourierEnvelope_nonneg {Q : ℕ} [NeZero Q] (h : ZMod Q) :
    0 ≤ intervalFourierEnvelope h := by
  exact mul_nonneg (by positivity) (cyclicKernel_nonneg (Nat.cast_nonneg Q) Q _)

lemma intervalFourierEnvelope_le_one {Q : ℕ} [NeZero Q] (h : ZMod Q) :
    intervalFourierEnvelope h ≤ 1 := by
  have hQ : (Q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have hb := mul_le_mul_of_nonneg_left (cyclicKernel_le_cap (Q : ℝ) Q (-h).val)
    (by positivity : (0 : ℝ) ≤ (Q : ℝ)⁻¹)
  simpa only [intervalFourierEnvelope, inv_mul_cancel₀ hQ] using hb

lemma intervalIndicator_fourier_bound {Q : ℕ} [NeZero Q] (a L : ℕ) (hI : a + L ≤ Q)
    (h : ZMod Q) :
    ‖normalizedDFT (intervalIndicator a L) h‖ ≤ intervalFourierEnvelope h := by
  rw [intervalIndicator_fourier a L hI h, norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_stdAddChar_interval_le (-h).val a L).trans
    (cyclicKernel_mono_cap (by exact_mod_cast (by omega : L ≤ Q)) Q (-h).val)

lemma intervalFourierEnvelope_sum {Q : ℕ} [NeZero Q] :
    (∑ h : ZMod Q, intervalFourierEnvelope h) ≤ 2 + 2 * (harmonic Q : ℝ) := by
  have hQ : 0 < Q := NeZero.pos Q
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hgrid := cyclicKernel_grid_bound (M := (Q : ℝ)) (g := 1) (T := Q) (r := 0)
    (by positivity) (by decide) hQ
  simp only [one_mul, zero_add, cyclicDist_zero, cyclicKernel_zero] at hgrid
  have hneg : (∑ h : ZMod Q, cyclicKernel Q Q (-h).val) =
      ∑ h : ZMod Q, cyclicKernel Q Q h.val := by
    exact Fintype.sum_equiv (Equiv.neg (ZMod Q)) _ _ (fun h => rfl)
  simp only [intervalFourierEnvelope, ← mul_sum, hneg, sum_zmod_val] at ⊢
  have hb := mul_le_mul_of_nonneg_left hgrid (by positivity : (0 : ℝ) ≤ (Q : ℝ)⁻¹)
  have he : (Q : ℝ)⁻¹ * (2 * Q + 2 * Q * (harmonic Q : ℝ)) =
      2 + 2 * (harmonic Q : ℝ) := by field_simp
  rwa [he] at hb

lemma intervalFourierEnvelope_sum_log {Q : ℕ} [NeZero Q] :
    (∑ h : ZMod Q, intervalFourierEnvelope h) ≤ 4 + 2 * Real.log Q := by
  have h := intervalFourierEnvelope_sum (Q := Q)
  have hh := harmonic_le_one_add_log Q
  linarith

lemma intervalIndicator_fourier_expansion {Q : ℕ} [NeZero Q] (a L : ℕ) (x : ZMod Q) :
    intervalIndicator a L x =
      ∑ h : ZMod Q, normalizedDFT (intervalIndicator a L) h * ZMod.stdAddChar (h * x) :=
  normalizedDFT_inversion _ _

/-- A cutoff interval has a frequency envelope independent of its endpoints. -/
lemma norm_interval_cutoff_le {Q : ℕ} [NeZero Q]
    (a L : ℕ) (hI : a + L ≤ Q) (t : Finset ℕ) (F : ℕ → ℂ) :
    ‖∑ n ∈ t, intervalIndicator a L (n : ZMod Q) * F n‖ ≤
      ∑ h : ZMod Q, intervalFourierEnvelope h *
        ‖∑ n ∈ t, F n * ZMod.stdAddChar (h * (n : ZMod Q))‖ := by
  have he : (∑ n ∈ t, intervalIndicator a L (n : ZMod Q) * F n) =
      ∑ h : ZMod Q, normalizedDFT (intervalIndicator a L) h *
        ∑ n ∈ t, F n * ZMod.stdAddChar (h * (n : ZMod Q)) := by
    simp_rw [intervalIndicator_fourier_expansion, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro h hh
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    ring
  rw [he]
  refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (intervalIndicator_fourier_bound a L hI h)
    (norm_nonneg _)

/-- Each row may have a different interval. A common Fourier envelope permits the
sum of row norms to remain inside the uniform rectangle estimate. -/
lemma interval_cutoff_rows_le {ι : Type*} {Q : ℕ} [NeZero Q]
    (s : Finset ι) (t : Finset ℕ) (a L : ι → ℕ) (F : ι → ℕ → ℂ)
    (hI : ∀ m ∈ s, a m + L m ≤ Q) (B : ℝ) (hB : 0 ≤ B)
    (hrect : ∀ h : ZMod Q,
      (∑ m ∈ s, ‖∑ n ∈ t, F m n * ZMod.stdAddChar (h * (n : ZMod Q))‖) ≤ B) :
    (∑ m ∈ s, ‖∑ n ∈ t, intervalIndicator (a m) (L m) (n : ZMod Q) * F m n‖) ≤
      (4 + 2 * Real.log Q) * B := by
  calc
    _ ≤ ∑ m ∈ s, ∑ h : ZMod Q, intervalFourierEnvelope h *
        ‖∑ n ∈ t, F m n * ZMod.stdAddChar (h * (n : ZMod Q))‖ :=
      sum_le_sum fun m hm => norm_interval_cutoff_le (a m) (L m) (hI m hm) t (F m)
    _ = ∑ h : ZMod Q, intervalFourierEnvelope h *
        ∑ m ∈ s, ‖∑ n ∈ t, F m n * ZMod.stdAddChar (h * (n : ZMod Q))‖ := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ h : ZMod Q, intervalFourierEnvelope h * B :=
      sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hrect h)
        (intervalFourierEnvelope_nonneg h)
    _ = (∑ h : ZMod Q, intervalFourierEnvelope h) * B := (sum_mul _ _ _).symm
    _ ≤ (4 + 2 * Real.log Q) * B :=
      mul_le_mul_of_nonneg_right intervalFourierEnvelope_sum_log hB

end P259


/- PrimeBridge.lean -/

open Filter Finset
open scoped BigOperators Topology

namespace P259

noncomputable def mangoldtSum (N : ℕ) : ℂ :=
  ∑ n ∈ range (N + 1), (ArithmeticFunction.vonMangoldt n : ℂ) * parityChar n

lemma mangoldtSum_eq_Icc (N : ℕ) :
    mangoldtSum N = ∑ n ∈ Icc 1 N,
      (ArithmeticFunction.vonMangoldt n : ℂ) * parityChar n := by
  unfold mangoldtSum
  symm
  apply sum_subset
  · intro n hn
    simp only [mem_Icc, mem_range] at hn ⊢
    omega
  · intro n hn hn'
    simp only [mem_range, mem_Icc] at hn hn'
    have : n = 0 := by omega
    simp [this]

noncomputable def primeChar (n : ℕ) : ℂ := if n.Prime then parityChar n else 0

noncomputable def weightedPrimeSum (N : ℕ) : ℂ :=
  ∑ n ∈ range (N + 1), (Real.log n : ℂ) * primeChar n

lemma sum_range_primeChar (N : ℕ) :
    (∑ n ∈ range (N + 1), primeChar n) = (signedPrimeSum N : ℂ) := by
  simp only [primeChar, ← sum_filter]
  rw [← Nat.primesLE_eq_filter_range]
  simp only [signedPrimeSum, Complex.ofReal_sum, parityChar_eq_coe_sign]

lemma sum_shift_primeChar (N : ℕ) :
    (∑ n ∈ range N, primeChar (n + 2)) = (signedPrimeSum (N + 1) : ℂ) := by
  rw [← sum_range_primeChar]
  rw [show N + 1 + 1 = 2 + N by omega, sum_range_add]
  simp only [sum_range_succ, sum_range_zero, primeChar, Nat.not_prime_zero,
    Nat.not_prime_one, if_false, add_zero, zero_add]
  apply sum_congr rfl
  intro n hn
  rw [Nat.add_comm]

lemma sum_shift_weightedPrime (N : ℕ) :
    (∑ n ∈ range N, (Real.log (n + 2 : ℕ) : ℂ) * primeChar (n + 2)) =
      weightedPrimeSum (N + 1) := by
  unfold weightedPrimeSum
  rw [show N + 1 + 1 = 2 + N by omega, sum_range_add]
  simp only [sum_range_succ, sum_range_zero, primeChar, Nat.not_prime_zero,
    Nat.not_prime_one, if_false, mul_zero, add_zero, zero_add]
  apply sum_congr rfl
  intro n hn
  rw [Nat.add_comm]

lemma norm_mangoldtSum_sub_weightedPrimeSum_le (N : ℕ) :
    ‖mangoldtSum N - weightedPrimeSum N‖ ≤
      Chebyshev.psi N - Chebyshev.theta N := by
  have he : mangoldtSum N - weightedPrimeSum N =
      ∑ n ∈ (range (N + 1)).filter (fun n => ¬n.Prime),
        (ArithmeticFunction.vonMangoldt n : ℂ) * parityChar n := by
    simp only [mangoldtSum, weightedPrimeSum, ← sum_sub_distrib, sum_filter]
    apply sum_congr rfl
    intro n hn
    by_cases hp : n.Prime
    · simp [primeChar, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [primeChar, hp]
  rw [he, Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  calc
    _ ≤ ∑ n ∈ (range (N + 1)).filter (fun n => ¬n.Prime),
        ‖(ArithmeticFunction.vonMangoldt n : ℂ) * parityChar n‖ := norm_sum_le _ _
    _ = ∑ n ∈ (range (N + 1)).filter (fun n => ¬n.Prime),
        ArithmeticFunction.vonMangoldt n := by
      apply sum_congr rfl
      intro n hn
      simp only [norm_mul, norm_parityChar, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    _ = ∑ n ∈ (Ioc 0 N).filter (fun n => ¬n.Prime),
        ArithmeticFunction.vonMangoldt n := by
      symm
      apply sum_subset
      · intro n hn
        simp only [mem_filter, mem_Ioc, mem_range] at hn ⊢
        exact ⟨by omega, hn.2⟩
      · intro n hn hn'
        simp only [mem_filter, mem_Ioc, mem_range] at hn hn'
        have hn0 : ¬0 < n := by
          intro hpos
          exact hn' ⟨⟨hpos, Nat.le_of_lt_succ hn.1⟩, hn.2⟩
        have : n = 0 := by omega
        simp [this]

lemma exists_weightedPrime_power_bound {C α : ℝ} (hC : 0 ≤ C)
    (hα : 1 / 2 ≤ α)
    (hM : ∀ N : ℕ, ‖mangoldtSum N‖ ≤ C * (N : ℝ) ^ α) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ, ‖weightedPrimeSum N‖ ≤ D * (N : ℝ) ^ α := by
  obtain ⟨K, hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨C + |K|, add_nonneg hC (abs_nonneg K), ?_⟩
  intro N
  by_cases hN : N = 0
  · subst N
    simp [weightedPrimeSum, primeChar] <;> positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  have hs : Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ α := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 hα
  calc
    ‖weightedPrimeSum N‖ ≤ ‖mangoldtSum N‖ + ‖mangoldtSum N - weightedPrimeSum N‖ := by
      have he : weightedPrimeSum N = mangoldtSum N - (mangoldtSum N - weightedPrimeSum N) := by ring
      calc
        _ = ‖mangoldtSum N - (mangoldtSum N - weightedPrimeSum N)‖ := congrArg norm he
        _ ≤ _ := norm_sub_le _ _
    _ ≤ C * (N : ℝ) ^ α + (Chebyshev.psi N - Chebyshev.theta N) :=
      add_le_add (hM N) (norm_mangoldtSum_sub_weightedPrimeSum_le N)
    _ ≤ C * (N : ℝ) ^ α + K * Real.sqrt N := add_le_add le_rfl (hK N)
    _ ≤ C * (N : ℝ) ^ α + |K| * (N : ℝ) ^ α := by
      apply add_le_add le_rfl
      exact (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hs (abs_nonneg K))
    _ = (C + |K|) * (N : ℝ) ^ α := by ring

lemma signedPrimeSum_power_bound {D α : ℝ} (hD : 0 ≤ D) (hα : 0 ≤ α)
    (hW : ∀ N : ℕ, ‖weightedPrimeSum N‖ ≤ D * (N : ℝ) ^ α) (N : ℕ) :
    |signedPrimeSum N| ≤ (D / Real.log 2) * (N : ℝ) ^ α := by
  by_cases hN : N = 0
  · subst N
    simp [signedPrimeSum] <;> positivity
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have hb : 0 ≤ D * ((n + 1 : ℕ) : ℝ) ^ α := mul_nonneg hD (Real.rpow_nonneg (by positivity) _)
  have ht (t : ℕ) (ht : t ≤ n) :
      ‖∑ j ∈ range t, (Real.log (j + 2 : ℕ) : ℂ) * primeChar (j + 2)‖ ≤
        D * ((n + 1 : ℕ) : ℝ) ^ α := by
    rw [sum_shift_weightedPrime]
    exact (hW (t + 1)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right ht 1) hα) hD)
  have h := norm_sum_le_of_log_weighted primeChar n _ hb ht
  rw [sum_shift_primeChar, Complex.norm_real, Real.norm_eq_abs] at h
  convert h using 1 <;> ring

lemma eventually_primeCounting_lower :
    ∀ᶠ N : ℕ in atTop,
      (Real.log 2 / 2) * (N : ℝ) / Real.log N ≤ (N.primeCounting : ℝ) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have ht : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 1) / ((N : ℝ) + 1))
      atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop).atTop_add
        (tendsto_const_nhds (x := (1 : ℝ))))
  have hb : ∀ᶠ N : ℕ in atTop,
      Real.log ((N : ℝ) + 1) / ((N : ℝ) + 1) < Real.log 2 / 4 :=
    ht.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hb, eventually_ge_atTop 2] with N hN hN2
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hnpos : 0 < (N : ℝ) + 1 := by positivity
  have hsmall : Real.log ((N : ℝ) + 1) ≤ (Real.log 2 / 2) * (N : ℝ) := by
    have h := (div_lt_iff₀ hnpos).mp hN
    calc
      _ ≤ (Real.log 2 / 4) * ((N : ℝ) + 1) := h.le
      _ ≤ (Real.log 2 / 4) * (2 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  exact (div_le_div_of_nonneg_right (by nlinarith only [hsmall] :
    (Real.log 2 / 2) * (N : ℝ) ≤ (N : ℝ) * Real.log 2 - Real.log ((N : ℝ) + 1))
    hlogN.le).trans (Chebyshev.pi_ge N)

lemma signed_cancellation_of_power_bound {A α : ℝ} (hA : 0 ≤ A) (hα : α < 1)
    (hS : ∀ N : ℕ, |signedPrimeSum N| ≤ A * (N : ℝ) ^ α) :
    Tendsto (fun N : ℕ => signedPrimeSum N / N.primeCounting) atTop (𝓝 0) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have ht : Tendsto (fun N : ℕ =>
      (2 * A / Real.log 2) * (Real.log N / (N : ℝ) ^ (1 - α))) atTop (𝓝 0) := by
    have h0 := (isLittleO_log_rpow_atTop (show 0 < 1 - α by linarith)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
    simpa only [mul_zero, Function.comp_def] using h0.const_mul (2 * A / Real.log 2)
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_primeCounting_lower, eventually_ge_atTop 2] with N hπ hN
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hnpos : 0 < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hpipos : 0 < (N.primeCounting : ℝ) := by exact_mod_cast primeCounting_pos N hN
  have hden : 0 < (Real.log 2 / 2) * (N : ℝ) / Real.log N := by positivity
  have hrpow : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hnpos _
  have he : (N : ℝ) ^ α * (N : ℝ) ^ (1 - α) = N := by
    rw [← Real.rpow_add hnpos, show α + (1 - α) = 1 by ring, Real.rpow_one]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpipos]
  calc
    _ ≤ (A * (N : ℝ) ^ α) / (N.primeCounting : ℝ) :=
      div_le_div_of_nonneg_right (hS N) hpipos.le
    _ ≤ (A * (N : ℝ) ^ α) / ((Real.log 2 / 2) * (N : ℝ) / Real.log N) :=
      div_le_div_of_nonneg_left (by positivity) hden hπ
    _ = (2 * A / Real.log 2) * (Real.log N / (N : ℝ) ^ (1 - α)) := by
      field_simp [ne_of_gt hlogN, ne_of_gt hlog2, ne_of_gt hnpos, ne_of_gt hrpow]
      simpa only [mul_assoc] using congrArg (fun x : ℝ => A * x) he

lemma signed_cancellation_of_mangoldt_power_bound {C α : ℝ}
    (hC : 0 ≤ C) (hαlo : 1 / 2 ≤ α) (hαhi : α < 1)
    (hM : ∀ N : ℕ, ‖mangoldtSum N‖ ≤ C * (N : ℝ) ^ α) :
    Tendsto (fun N : ℕ => signedPrimeSum N / N.primeCounting) atTop (𝓝 0) := by
  obtain ⟨D, hD, hW⟩ := exists_weightedPrime_power_bound hC hαlo hM
  exact signed_cancellation_of_power_bound (by positivity) hαhi
    (signedPrimeSum_power_bound hD (by linarith) hW)

/-- Passing from decimal boxes to every integer costs a fixed factor. -/
lemma mangoldt_power_bound_of_decimal {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hM : ∀ L N : ℕ, N ≤ 10 ^ L →
      ‖mangoldtSum N‖ ≤ C * (10 : ℝ) ^ (α * L)) :
    ∀ N : ℕ, ‖mangoldtSum N‖ ≤ (C * (10 : ℝ) ^ α) * (N : ℝ) ^ α := by
  intro N
  by_cases hN : N = 0
  · subst N
    simp [mangoldtSum] <;> positivity
  let L := Nat.log 10 N + 1
  have hNL : N ≤ 10 ^ L :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < (10 : ℕ)) N).le
  have hLN : 10 ^ L ≤ 10 * N := by
    dsimp [L]
    rw [pow_succ']
    exact Nat.mul_le_mul_left 10 (Nat.pow_log_le_self 10 hN)
  have hcast : ((10 ^ L : ℕ) : ℝ) ≤ 10 * (N : ℝ) := by exact_mod_cast hLN
  have he : (10 : ℝ) ^ (α * L) = ((10 ^ L : ℕ) : ℝ) ^ α := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  calc
    _ ≤ C * (10 : ℝ) ^ (α * L) := hM L N hNL
    _ = C * ((10 ^ L : ℕ) : ℝ) ^ α := by rw [he]
    _ ≤ C * (10 * (N : ℝ)) ^ α := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hcast hα.le) hC
    _ = (C * (10 : ℝ) ^ α) * (N : ℝ) ^ α := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      ring

/-- A lower cutoff on the decimal scale is absorbed into a fixed constant. -/
lemma decimal_mangoldt_uniform_of_large_scales {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α)
    (L₀ : ℕ) (hM : ∀ L : ℕ, L₀ ≤ L → ∀ N : ℕ, N ≤ 10 ^ L →
      ‖mangoldtSum N‖ ≤ C * (10 : ℝ) ^ (α * L)) :
    ∀ L N : ℕ, N ≤ 10 ^ L →
      ‖mangoldtSum N‖ ≤ (C * (10 : ℝ) ^ (α * L₀)) * (10 : ℝ) ^ (α * L) := by
  intro L N hN
  have hNL : N ≤ 10 ^ max L L₀ := hN.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hmax : ((max L L₀ : ℕ) : ℝ) ≤ (L : ℝ) + L₀ := by
    exact_mod_cast max_le (Nat.le_add_right L L₀) (Nat.le_add_left L₀ L)
  calc
    _ ≤ C * (10 : ℝ) ^ (α * ((max L L₀ : ℕ) : ℝ)) := hM (max L L₀) (le_max_right _ _) N hNL
    _ ≤ C * (10 : ℝ) ^ (α * ((L : ℝ) + L₀)) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hmax hα)) hC
    _ = _ := by
      rw [mul_add, Real.rpow_add (by norm_num)]
      ring

/-- The analytic endpoint needed by the finite Type I/II argument. -/
lemma signed_cancellation_of_decimal_mangoldt {C σ : ℝ} (hC : 0 ≤ C)
    (hσ : 0 < σ) (hσhalf : σ ≤ 1 / 2)
    (hM : ∀ L N : ℕ, N ≤ 10 ^ L →
      ‖mangoldtSum N‖ ≤ C * (10 : ℝ) ^ ((1 - σ) * L)) :
    Tendsto (fun N : ℕ => signedPrimeSum N / N.primeCounting) atTop (𝓝 0) := by
  apply signed_cancellation_of_mangoldt_power_bound
    (C := C * (10 : ℝ) ^ (1 - σ)) (α := 1 - σ)
    (by positivity) (by linarith) (by linarith)
  exact mangoldt_power_bound_of_decimal hC (by linarith) hM

end P259


/- VaughanScalars.lean -/

namespace P259

lemma decimal_cutoff_le {c : ℝ} (hc : 0 ≤ c) (L : ℕ) :
    ((10 ^ ⌊c * L / 4⌋₊ : ℕ) : ℝ) ≤ (10 : ℝ) ^ (c * L / 4) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (Nat.floor_le (by positivity))

lemma decimal_cutoff_square_le {c : ℝ} (hc : 0 ≤ c) (L : ℕ) :
    ((10 ^ ⌊c * L / 4⌋₊ : ℕ) : ℝ) ^ 2 ≤ (10 : ℝ) ^ (c * L / 2) := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (decimal_cutoff_le hc L) 2
  rw [← Real.rpow_mul_natCast (by norm_num)] at h
  norm_num only [Nat.cast_ofNat] at h
  convert h using 1 <;> congr 1 <;> ring

lemma decimal_cutoff_typeI_exponents {c : ℝ} (hc : 0 ≤ c) (hsmall : c < 1 / 100)
    (L : ℕ) :
    ((10 ^ ⌊c * L / 4⌋₊ : ℕ) : ℝ) ≤
        (10 : ℝ) ^ ((1 - c / 2) * L) ∧
    ((10 ^ ⌊c * L / 4⌋₊ : ℕ) : ℝ) * (10 : ℝ) ^ ((1 - c) * L) ≤
        (10 : ℝ) ^ ((1 - c / 2) * L) ∧
    ((10 ^ ⌊c * L / 4⌋₊ : ℕ) : ℝ) ^ 2 * (10 : ℝ) ^ ((1 - c) * L) ≤
        (10 : ℝ) ^ ((1 - c / 2) * L) := by
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hU := decimal_cutoff_le hc L
  have hU2 := decimal_cutoff_square_le hc L
  refine ⟨hU.trans ?_, ?_, ?_⟩
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h := mul_le_mul_of_nonneg_right (show c / 4 ≤ 1 - c / 2 by linarith) hL
    nlinarith only [h]
  · calc
      _ ≤ (10 : ℝ) ^ (c * L / 4) * (10 : ℝ) ^ ((1 - c) * L) :=
        mul_le_mul_of_nonneg_right hU (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add (by norm_num)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith [mul_nonneg hc hL]
  · calc
      _ ≤ (10 : ℝ) ^ (c * L / 2) * (10 : ℝ) ^ ((1 - c) * L) :=
        mul_le_mul_of_nonneg_right hU2 (by positivity)
      _ = _ := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring

lemma log_decimal_le (L : ℕ) : Real.log ((10 : ℝ) ^ L) ≤ 9 * (L + 1 : ℝ) := by
  have h10 : Real.log (10 : ℝ) ≤ 9 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
    linarith
  rw [Real.log_pow]
  have hm := mul_le_mul_of_nonneg_left h10 (Nat.cast_nonneg L)
  linarith

lemma typeI_scalar_sum_le {c : ℝ} (hc : 0 ≤ c) (hsmall : c < 1 / 100) (L : ℕ) :
    let U : ℝ := (10 ^ ⌊c * L / 4⌋₊ : ℕ)
    U * Real.log ((10 : ℝ) ^ L) +
      U * (201 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) *
        Real.log ((10 : ℝ) ^ L)) +
      U ^ 2 * (Real.log ((10 : ℝ) ^ L) *
        (101 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L))) ≤
      3000 * (L + 1 : ℝ) ^ 2 * (10 : ℝ) ^ ((1 - c / 2) * L) := by
  dsimp only
  let U : ℝ := (10 ^ ⌊c * L / 4⌋₊ : ℕ)
  let P : ℝ := (10 : ℝ) ^ ((1 - c) * L)
  let X : ℝ := (10 : ℝ) ^ ((1 - c / 2) * L)
  let T : ℝ := L + 1
  let G : ℝ := Real.log ((10 : ℝ) ^ L)
  have hU : 0 ≤ U := Nat.cast_nonneg _
  have hP : 0 ≤ P := Real.rpow_nonneg (by norm_num) _
  have hX : 0 ≤ X := Real.rpow_nonneg (by norm_num) _
  have hT : 1 ≤ T := by dsimp [T]; have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
  have hG : 0 ≤ G := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have hGT : G ≤ 9 * T := log_decimal_le L
  obtain ⟨h0, h1, h2⟩ := decimal_cutoff_typeI_exponents hc hsmall L
  change U ≤ X at h0
  change U * P ≤ X at h1
  change U ^ 2 * P ≤ X at h2
  change U * G + U * (201 * T * P * G) + U ^ 2 * (G * (101 * T * P)) ≤ 3000 * T ^ 2 * X
  have h0' : U * G ≤ 9 * T * X := by
    have h := mul_le_mul h0 hGT hG hX
    nlinarith only [h]
  have h1' : U * (201 * T * P * G) ≤ 1809 * T ^ 2 * X := by
    have h := mul_le_mul h1 hGT hG hX
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 201 * T by positivity)
    nlinarith only [hh]
  have h2' : U ^ 2 * (G * (101 * T * P)) ≤ 909 * T ^ 2 * X := by
    have h := mul_le_mul h2 hGT hG hX
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 101 * T by positivity)
    nlinarith only [hh]
  have hTX : T * X ≤ T ^ 2 * X := by
    apply mul_le_mul_of_nonneg_right _ hX
    nlinarith
  have hTX0 : 0 ≤ T ^ 2 * X := by positivity
  nlinarith only [h0', h1', h2', hTX, hTX0]

lemma decimal_window_of_shell {c : ℝ} (hc : 0 < c) {L μ ν : ℕ}
    (hL : 4 ≤ L) (hμ : ⌊c * L / 4⌋₊ < μ) (hν : μ + ν ≤ L + 2) :
    c * (μ + ν : ℕ) / 6 ≤ μ := by
  have hfloor : c * L / 4 < (⌊c * L / 4⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hμR : (⌊c * L / 4⌋₊ : ℝ) + 1 ≤ μ := by exact_mod_cast hμ
  have hLR : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hνR : ((μ + ν : ℕ) : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast hν
  have hνc := mul_le_mul_of_nonneg_left hνR hc.le
  have hLc := mul_le_mul_of_nonneg_left hLR hc.le
  nlinarith

end P259


/- VaughanBounds.lean -/

open scoped BigOperators

namespace P259

lemma DecimalBounds.progression_Icc {c η : ℝ} (hb : DecimalBounds c η)
    (L m t : ℕ) (hm : 0 < m) (hmt : m * t ≤ 10 ^ L) :
    ‖∑ n ∈ Finset.Icc 1 t, parityChar (m * n)‖ ≤
      101 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) := by
  have h := hb.progression L m t hm hmt
  have hsum := sum_range_succ_eq_zero_add_Icc t (fun n => parityChar (m * n))
  simp only [Nat.mul_zero, parityChar_zero] at hsum
  have hnorm : ‖∑ n ∈ Finset.Icc 1 t, parityChar (m * n)‖ ≤
      ‖∑ n ∈ Finset.range (t + 1), parityChar (m * n)‖ + 1 := by
    have he : (∑ n ∈ Finset.Icc 1 t, parityChar (m * n)) =
        (∑ n ∈ Finset.range (t + 1), parityChar (m * n)) - 1 := by rw [hsum]; ring
    rw [he]
    simpa using norm_sub_le (∑ n ∈ Finset.range (t + 1), parityChar (m * n)) 1
  have hp : 1 ≤ (10 : ℝ) ^ ((1 - c) * L) :=
    Real.one_le_rpow (by norm_num)
      (mul_nonneg (by linarith [hb.c_small]) (Nat.cast_nonneg L))
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma DecimalBounds.log_progression_Icc {c η : ℝ} (hb : DecimalBounds c η)
    (L m t : ℕ) (hm : 0 < m) (hmt : m * t ≤ 10 ^ L) :
    ‖∑ n ∈ Finset.Icc 1 t, (Real.log n : ℂ) * parityChar (m * n)‖ ≤
      201 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) *
        Real.log ((10 : ℝ) ^ L) := by
  have h := hb.typeI L m t hm hmt
  have htQ : t ≤ 10 ^ L := (Nat.le_mul_of_pos_left t hm).trans hmt
  have hlog := log_nat_le_decimal htQ
  have hlog0 : 0 ≤ Real.log (t : ℝ) := Real.log_natCast_nonneg t
  have hlast : ‖(Real.log t : ℂ) * parityChar (m * t)‖ ≤
      Real.log ((10 : ℝ) ^ L) := by
    simpa only [norm_mul, norm_parityChar, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hlog0] using hlog
  have he : (∑ n ∈ Finset.Icc 1 t, (Real.log n : ℂ) * parityChar (m * n)) =
      (∑ n ∈ Finset.range t, (Real.log n : ℂ) * parityChar (m * n)) +
        (Real.log t : ℂ) * parityChar (m * t) := by
    have hs := sum_range_succ_eq_zero_add_Icc t
      (fun n => (Real.log n : ℂ) * parityChar (m * n))
    simpa only [Finset.sum_range_succ, Nat.cast_zero, Real.log_zero,
      Complex.ofReal_zero, zero_mul, zero_add] using hs.symm
  rw [he]
  have hn := (norm_add_le _ _).trans (add_le_add h hlast)
  have hp : 1 ≤ (10 : ℝ) ^ ((1 - c) * L) :=
    Real.one_le_rpow (by norm_num)
      (mul_nonneg (by linarith [hb.c_small]) (Nat.cast_nonneg L))
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hQ : 0 ≤ Real.log ((10 : ℝ) ^ L) :=
    Real.log_nonneg (one_le_pow₀ (by norm_num))
  have hge : 1 ≤ (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) := by nlinarith
  have hprod := mul_le_mul_of_nonneg_right hge hQ
  nlinarith only [hn, hprod]

lemma vaughan_short_sum_le (L U N : ℕ) (hN : N ≤ 10 ^ L) :
    ‖∑ n ∈ Finset.Icc 1 N,
      (arithCut U ArithmeticFunction.vonMangoldt n : ℂ) * parityChar n‖ ≤
      (U : ℝ) * Real.log ((10 : ℝ) ^ L) := by
  apply norm_sum_supported_Icc_le N U _
    (Real.log_nonneg (one_le_pow₀ (by norm_num)))
  · intro n hn
    rw [norm_mul, norm_parityChar, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (arithCut_mangoldt_nonneg U n)]
    exact (arithCut_mangoldt_le U n).trans
      (ArithmeticFunction.vonMangoldt_le_log.trans
        (log_nat_le_decimal ((Finset.mem_Icc.mp hn).2.trans hN)))
  · intro n hn hun
    simp [arithCut_apply, Nat.not_le_of_gt hun]

lemma DecimalBounds.vaughan_first_typeI_le {c η : ℝ} (hb : DecimalBounds c η)
    (L U N : ℕ) (hN : N ≤ 10 ^ L) :
    ‖∑ n ∈ Finset.Icc 1 N,
      ((arithCut U muR * ArithmeticFunction.log) n : ℂ) * parityChar n‖ ≤
      (U : ℝ) * (201 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) *
        Real.log ((10 : ℝ) ^ L)) := by
  rw [weighted_real_convolution_hyperbola_factored]
  apply norm_sum_supported_Icc_le N U _ (by
    have hlog := Real.log_nonneg (one_le_pow₀ (n := L) (by norm_num : (1 : ℝ) ≤ 10))
    positivity)
  · intro d hd
    have hd0 := (Finset.mem_Icc.mp hd).1
    have hdt : d * (N / d) ≤ 10 ^ L := (Nat.mul_div_le N d).trans hN
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hi := hb.log_progression_Icc L d (N / d) hd0 hdt
    have hn : ‖∑ m ∈ Finset.Icc 1 (N / d),
        (ArithmeticFunction.log m : ℂ) * parityChar (d * m)‖ ≤
        201 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) *
          Real.log ((10 : ℝ) ^ L) := hi
    exact (mul_le_mul_of_nonneg_right (abs_arithCut_muR_le_one U d)
      (norm_nonneg _)).trans (by simpa only [one_mul] using hn)
  · intro d hd hdU
    simp [arithCut_apply, Nat.not_le_of_gt hdU]

lemma DecimalBounds.vaughan_second_typeI_le {c η : ℝ} (hb : DecimalBounds c η)
    (L U N : ℕ) (hN : N ≤ 10 ^ L) :
    ‖∑ n ∈ Finset.Icc 1 N,
      ((vaughanA U U * zetaR) n : ℂ) * parityChar n‖ ≤
      ((U * U : ℕ) : ℝ) * (Real.log ((10 : ℝ) ^ L) *
        (101 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L))) := by
  rw [weighted_real_convolution_hyperbola_factored]
  apply norm_sum_supported_Icc_le N (U * U) _ (by
    have hlog := Real.log_nonneg (one_le_pow₀ (n := L) (by norm_num : (1 : ℝ) ≤ 10))
    positivity)
  · intro d hd
    have hd0 := (Finset.mem_Icc.mp hd).1
    have hdt : d * (N / d) ≤ 10 ^ L := (Nat.mul_div_le N d).trans hN
    have hz : (∑ m ∈ Finset.Icc 1 (N / d), (zetaR m : ℂ) * parityChar (d * m)) =
        ∑ m ∈ Finset.Icc 1 (N / d), parityChar (d * m) := by
      apply Finset.sum_congr rfl
      intro m hm
      have hm0 : m ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hm).1
      simp [zetaR, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hm0]
    rw [norm_mul, hz, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul
    · exact (abs_vaughanA_le_log U U d).trans
        (log_nat_le_decimal ((Finset.mem_Icc.mp hd).2.trans hN))
    · exact hb.progression_Icc L d (N / d) hd0 hdt
    · positivity
    · exact Real.log_nonneg (one_le_pow₀ (by norm_num))
  · intro d hd hdU
    rw [vaughanA_eq_zero U U d hdU, Complex.ofReal_zero, zero_mul]

end P259


/- ShellAssembly.lean -/

open Finset
open scoped BigOperators

namespace P259

def decimalShell (j : ℕ) : Finset ℕ := Ioc (10 ^ j) (10 ^ (j + 1))

lemma decimalShell_subset (j : ℕ) : decimalShell j ⊆ Icc 1 (10 ^ (j + 1)) := by
  intro n hn
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hn
  have hp : 0 < 10 ^ j := by positivity
  exact mem_Icc.mpr ⟨by omega, hhi⟩

lemma sum_decimalShells {R : Type*} [AddCommMonoid R] (L : ℕ) (f : ℕ → R) :
    (∑ n ∈ Ioc 1 (10 ^ L), f n) =
      ∑ j ∈ range L, ∑ n ∈ decimalShell j, f n := by
  classical
  induction L with
  | zero => simp
  | succ L ih =>
    have hp : 1 ≤ 10 ^ L := one_le_pow₀ (by decide)
    have hp' : 10 ^ L ≤ 10 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have he : Ioc 1 (10 ^ (L + 1)) = Ioc 1 (10 ^ L) ∪ decimalShell L := by
      ext n
      simp only [mem_union, mem_Ioc, decimalShell]
      omega
    have hd : Disjoint (Ioc 1 (10 ^ L)) (decimalShell L) := by
      apply disjoint_left.mpr
      intro n hn hn'
      obtain ⟨_, hhi⟩ := mem_Ioc.mp hn
      obtain ⟨hlo, _⟩ := mem_Ioc.mp hn'
      omega
    rw [he, sum_union hd, ih, sum_range_succ]

noncomputable def cutoffBilinearSum (s t : Finset ℕ) (a b : ℕ → ℂ) (K : ℕ) : ℂ :=
  ∑ m ∈ s, a m * ∑ n ∈ t, if m * n ≤ K then b n * parityChar (m * n) else 0

lemma cutoffBilinearSum_swap (s t : Finset ℕ) (a b : ℕ → ℂ) (K : ℕ) :
    cutoffBilinearSum s t a b K = cutoffBilinearSum t s b a K := by
  unfold cutoffBilinearSum
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro m hm
  rw [Nat.mul_comm n m]
  by_cases h : m * n ≤ K <;> simp [h] <;> ring

/-- A row-dependent product cutoff costs only a logarithm in the inner endpoint. -/
lemma norm_cutoffBilinearSum_le (s t : Finset ℕ) (M N Q K : ℕ)
    (hs : s ⊆ Icc 1 M) (ht : t ⊆ Icc 1 N) (hNQ : N < Q)
    (a b : ℕ → ℂ) (ha : ∀ m ∈ s, ‖a m‖ ≤ 1) (hb : ∀ n ∈ t, ‖b n‖ ≤ 1)
    (B : ℝ) (hB : 0 ≤ B)
    (hrect : ∀ g : ℕ → ℂ, (∀ n ∈ Icc 1 N, ‖g n‖ ≤ 1) →
      (∑ m ∈ Icc 1 M, ‖∑ n ∈ Icc 1 N, g n * parityChar (m * n)‖) ≤ B) :
    ‖cutoffBilinearSum s t a b K‖ ≤ (4 + 2 * Real.log Q) * B := by
  have hQ : Q ≠ 0 := by omega
  letI : NeZero Q := ⟨hQ⟩
  let b' : ℕ → ℂ := fun n => if n ∈ t then b n else 0
  let F : ℕ → ℕ → ℂ := fun m n => b' n * parityChar (m * n)
  let len : ℕ → ℕ := fun m => min N (K / m) + 1
  have hb' (n : ℕ) (_ : n ∈ Icc 1 N) : ‖b' n‖ ≤ 1 := by
    dsimp [b']
    split_ifs with hn
    · exact hb n hn
    · simp
  have hlen (m : ℕ) (_ : m ∈ s) : 0 + len m ≤ Q := by
    dsimp [len]
    have := min_le_left N (K / m)
    omega
  have hind (m : ℕ) (hm : m ∈ s) (n : ℕ) (hn : n ∈ Icc 1 N) :
      intervalIndicator 0 (len m) (n : ZMod Q) = if m * n ≤ K then 1 else 0 := by
    have hm0 : 0 < m := (mem_Icc.mp (hs hm)).1
    have hnN : n ≤ N := (mem_Icc.mp hn).2
    have hnQ : n < Q := hnN.trans_lt hNQ
    have he : n < min N (K / m) + 1 ↔ m * n ≤ K := by
      rw [Nat.lt_succ_iff, le_min_iff, and_iff_right hnN,
        Nat.le_div_iff_mul_le hm0, Nat.mul_comm n m]
    simp only [intervalIndicator, len, ZMod.val_natCast_of_lt hnQ,
      Nat.zero_le, true_and, zero_add, he]
  have hrows (h : ZMod Q) :
      (∑ m ∈ s, ‖∑ n ∈ Icc 1 N, F m n * ZMod.stdAddChar (h * (n : ZMod Q))‖) ≤ B := by
    let g : ℕ → ℂ := fun n => b' n * ZMod.stdAddChar (h * (n : ZMod Q))
    have hg (n : ℕ) (hn : n ∈ Icc 1 N) : ‖g n‖ ≤ 1 := by
      simpa only [g, norm_mul, norm_stdAddChar, mul_one] using hb' n hn
    calc
      _ ≤ ∑ m ∈ Icc 1 M,
          ‖∑ n ∈ Icc 1 N, F m n * ZMod.stdAddChar (h * (n : ZMod Q))‖ :=
        sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => norm_nonneg _)
      _ = ∑ m ∈ Icc 1 M, ‖∑ n ∈ Icc 1 N, g n * parityChar (m * n)‖ := by
        apply sum_congr rfl
        intro m hm
        congr 1
        apply sum_congr rfl
        intro n hn
        dsimp [F, g]
        ring
      _ ≤ B := hrect g hg
  have hroweq (m : ℕ) (hm : m ∈ s) :
      (∑ n ∈ t, if m * n ≤ K then b n * parityChar (m * n) else 0) =
      ∑ n ∈ Icc 1 N, intervalIndicator 0 (len m) (n : ZMod Q) * F m n := by
    have he : (∑ n ∈ Icc 1 N, intervalIndicator 0 (len m) (n : ZMod Q) * F m n) =
        ∑ n ∈ t, intervalIndicator 0 (len m) (n : ZMod Q) * F m n := by
      symm
      apply sum_subset ht
      intro n hn hnt
      simp [F, b', hnt]
    rw [he]
    apply sum_congr rfl
    intro n hn
    rw [hind m hm n (ht hn)]
    simp only [F, b', if_pos hn]
    split_ifs <;> simp
  have hcut := interval_cutoff_rows_le s (Icc 1 N) (fun _ => 0) len F hlen B hB hrows
  calc
    _ ≤ ∑ m ∈ s, ‖a m * ∑ n ∈ t,
        if m * n ≤ K then b n * parityChar (m * n) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ s, ‖∑ n ∈ Icc 1 N,
        intervalIndicator 0 (len m) (n : ZMod Q) * F m n‖ := by
      apply sum_le_sum
      intro m hm
      rw [norm_mul, hroweq m hm]
      exact (mul_le_mul_of_nonneg_right (ha m hm) (norm_nonneg _)).trans_eq (one_mul _)
    _ ≤ _ := hcut

lemma norm_cutoff_decimal_box_le (s t : Finset ℕ) (μ ν L K : ℕ)
    (hs : s ⊆ Icc 1 (10 ^ μ)) (ht : t ⊆ Icc 1 (10 ^ ν))
    (hνL : ν ≤ L) (hsize : μ + ν ≤ L + 2)
    (a b : ℕ → ℂ) (ha : ∀ m ∈ s, ‖a m‖ ≤ 1) (hb : ∀ n ∈ t, ‖b n‖ ≤ 1)
    (C α : ℝ) (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hrect : ∀ g : ℕ → ℂ, (∀ n ∈ Icc 1 (10 ^ ν), ‖g n‖ ≤ 1) →
      (∑ m ∈ Icc 1 (10 ^ μ), ‖∑ n ∈ Icc 1 (10 ^ ν), g n * parityChar (m * n)‖) ≤
        C * (10 : ℝ) ^ (α * (μ + ν : ℕ))) :
    ‖cutoffBilinearSum s t a b K‖ ≤
      22 * C * (L + 1 : ℝ) * (10 : ℝ) ^ (α * (L + 2 : ℕ)) := by
  have hNQ : 10 ^ ν < 10 ^ (ν + 1) := by
    rw [pow_succ]
    have hp : 0 < 10 ^ ν := by positivity
    omega
  have hcut := norm_cutoffBilinearSum_le s t (10 ^ μ) (10 ^ ν) (10 ^ (ν + 1)) K
    hs ht hNQ a b ha hb _ (by positivity) hrect
  have hlog10 : Real.log 10 ≤ (9 : ℝ) := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
  have hlog : 4 + 2 * Real.log ((10 ^ (ν + 1) : ℕ) : ℝ) ≤ 22 * (L + 1 : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hh := mul_le_mul_of_nonneg_left hlog10 (Nat.cast_nonneg (ν + 1))
    have hν : (ν : ℝ) ≤ L := by exact_mod_cast hνL
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    push_cast at hh ⊢
    nlinarith only [hh, hν, hL0]
  have hp : (10 : ℝ) ^ (α * (μ + ν : ℕ)) ≤ (10 : ℝ) ^ (α * (L + 2 : ℕ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hsize) hα)
  calc
    _ ≤ (4 + 2 * Real.log ((10 ^ (ν + 1) : ℕ) : ℝ)) *
        (C * (10 : ℝ) ^ (α * (μ + ν : ℕ))) := hcut
    _ ≤ (22 * (L + 1 : ℝ)) * (C * (10 : ℝ) ^ (α * (L + 2 : ℕ))) :=
      mul_le_mul hlog (mul_le_mul_of_nonneg_left hp hC) (by positivity) (by positivity)
    _ = _ := by ring

lemma cutoffBilinearSum_decimalShells (L K : ℕ) (a b : ℕ → ℂ) :
    cutoffBilinearSum (Ioc 1 (10 ^ L)) (Ioc 1 (10 ^ L)) a b K =
      ∑ j ∈ range L, ∑ i ∈ range L,
        cutoffBilinearSum (decimalShell j) (decimalShell i) a b K := by
  unfold cutoffBilinearSum
  rw [sum_decimalShells]
  simp_rw [sum_decimalShells, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]

lemma cutoffBilinearSum_eq_zero_left (s t : Finset ℕ) (a b : ℕ → ℂ) (K : ℕ)
    (ha : ∀ m ∈ s, a m = 0) : cutoffBilinearSum s t a b K = 0 := by
  unfold cutoffBilinearSum
  apply sum_eq_zero
  intro m hm
  rw [ha m hm, zero_mul]

lemma cutoffBilinearSum_eq_zero_right (s t : Finset ℕ) (a b : ℕ → ℂ) (K : ℕ)
    (hb : ∀ n ∈ t, b n = 0) : cutoffBilinearSum s t a b K = 0 := by
  rw [cutoffBilinearSum_swap]
  exact cutoffBilinearSum_eq_zero_left t s b a K hb

lemma cutoffBilinearSum_eq_zero_product (s t : Finset ℕ) (a b : ℕ → ℂ) (K : ℕ)
    (hprod : ∀ m ∈ s, ∀ n ∈ t, K < m * n) : cutoffBilinearSum s t a b K = 0 := by
  unfold cutoffBilinearSum
  apply sum_eq_zero
  intro m hm
  have he : (∑ n ∈ t, if m * n ≤ K then b n * parityChar (m * n) else 0) = 0 := by
    apply sum_eq_zero
    intro n hn
    exact if_neg (Nat.not_le_of_gt (hprod m hm n hn))
  rw [he, mul_zero]

/-- Decimal shells convert the smaller-variable rectangular estimate to an
arbitrary hyperbolic prefix. Both coefficients vanish below the same cutoff. -/
lemma norm_tail_square_of_rectangles (L k K : ℕ) (hK : K ≤ 10 ^ L)
    (a b : ℕ → ℂ)
    (ha : ∀ m ∈ Icc 1 (10 ^ L), ‖a m‖ ≤ 1)
    (hb : ∀ n ∈ Icc 1 (10 ^ L), ‖b n‖ ≤ 1)
    (ha0 : ∀ m ≤ 10 ^ k, a m = 0) (hb0 : ∀ n ≤ 10 ^ k, b n = 0)
    (C α : ℝ) (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hrect : ∀ μ ν : ℕ, μ ≤ ν → k < μ → μ + ν ≤ L + 2 →
      ∀ g : ℕ → ℂ, (∀ n ∈ Icc 1 (10 ^ ν), ‖g n‖ ≤ 1) →
      (∑ m ∈ Icc 1 (10 ^ μ), ‖∑ n ∈ Icc 1 (10 ^ ν), g n * parityChar (m * n)‖) ≤
        C * (10 : ℝ) ^ (α * (μ + ν : ℕ))) :
    ‖cutoffBilinearSum (Ioc 1 (10 ^ L)) (Ioc 1 (10 ^ L)) a b K‖ ≤
      22 * C * (L + 1 : ℝ) ^ 3 * (10 : ℝ) ^ (α * (L + 2 : ℕ)) := by
  let T : ℝ := 22 * C * (L + 1 : ℝ) * (10 : ℝ) ^ (α * (L + 2 : ℕ))
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hsub (j : ℕ) (hj : j < L) : decimalShell j ⊆ Icc 1 (10 ^ L) := by
    intro n hn
    obtain ⟨hn1, hnhi⟩ := mem_Icc.mp (decimalShell_subset j hn)
    exact mem_Icc.mpr ⟨hn1, hnhi.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have hbox (j : ℕ) (hj : j ∈ range L) (i : ℕ) (hi : i ∈ range L) :
      ‖cutoffBilinearSum (decimalShell j) (decimalShell i) a b K‖ ≤ T := by
    have hjL := mem_range.mp hj
    have hiL := mem_range.mp hi
    by_cases hjk : j < k
    · rw [cutoffBilinearSum_eq_zero_left _ _ _ _ _ (by
        intro m hm
        apply ha0
        exact (mem_Ioc.mp hm).2.trans (Nat.pow_le_pow_right (by decide) (by omega))), norm_zero]
      exact hT
    by_cases hik : i < k
    · rw [cutoffBilinearSum_eq_zero_right _ _ _ _ _ (by
        intro n hn
        apply hb0
        exact (mem_Ioc.mp hn).2.trans (Nat.pow_le_pow_right (by decide) (by omega))), norm_zero]
      exact hT
    by_cases hsize : (j + 1) + (i + 1) ≤ L + 2
    · rcases le_total (j + 1) (i + 1) with hji | hij
      · exact norm_cutoff_decimal_box_le _ _ (j + 1) (i + 1) L K
          (decimalShell_subset j) (decimalShell_subset i) (by omega) hsize a b
          (fun m hm => ha m (hsub j hjL hm)) (fun n hn => hb n (hsub i hiL hn))
          C α hC hα (hrect (j + 1) (i + 1) hji (by omega) hsize)
      · rw [cutoffBilinearSum_swap]
        have hsize' : (i + 1) + (j + 1) ≤ L + 2 := by omega
        exact norm_cutoff_decimal_box_le _ _ (i + 1) (j + 1) L K
          (decimalShell_subset i) (decimalShell_subset j) (by omega) hsize' b a
          (fun n hn => hb n (hsub i hiL hn)) (fun m hm => ha m (hsub j hjL hm))
          C α hC hα (hrect (i + 1) (j + 1) hij (by omega) hsize')
    · rw [cutoffBilinearSum_eq_zero_product _ _ _ _ _ (by
        intro m hm n hn
        have hmlo := (mem_Ioc.mp hm).1
        have hnlo := (mem_Ioc.mp hn).1
        have hp : 0 < 10 ^ i := by positivity
        have hpow : 10 ^ L ≤ 10 ^ (j + i) := Nat.pow_le_pow_right (by decide) (by omega)
        have hmn : 10 ^ (j + i) < m * n := by
          rw [pow_add]
          exact (Nat.mul_lt_mul_of_pos_right hmlo hp).trans_le (Nat.mul_le_mul_left m hnlo.le)
        exact (hK.trans hpow).trans_lt hmn), norm_zero]
      exact hT
  rw [cutoffBilinearSum_decimalShells]
  calc
    _ ≤ ∑ j ∈ range L, ‖∑ i ∈ range L,
        cutoffBilinearSum (decimalShell j) (decimalShell i) a b K‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range L, ∑ i ∈ range L,
        ‖cutoffBilinearSum (decimalShell j) (decimalShell i) a b K‖ :=
      sum_le_sum (fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ j ∈ range L, ∑ i ∈ range L, T :=
      sum_le_sum (fun j hj => sum_le_sum (fun i hi => hbox j hj i hi))
    _ = (L : ℝ) ^ 2 * T := by simp; ring
    _ ≤ (L + 1 : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_right
      (by
        have hLr : (0 : ℝ) ≤ L := Nat.cast_nonneg L
        nlinarith only [hLr]) hT
    _ = _ := by dsimp [T]; ring

lemma sum_hyperbola_eq_square {R : Type*} [AddCommMonoid R]
    (N Q : ℕ) (hNQ : N ≤ Q) (F : ℕ → ℕ → R) :
    (∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 (N / m), F m n) =
      ∑ m ∈ Icc 1 Q, ∑ n ∈ Icc 1 Q, if m * n ≤ N then F m n else 0 := by
  classical
  have hinner (m : ℕ) (hm : 0 < m) :
      (∑ n ∈ Icc 1 (N / m), F m n) =
        ∑ n ∈ Icc 1 Q, if m * n ≤ N then F m n else 0 := by
    have hdiv : N / m ≤ Q := (Nat.div_le_self N m).trans hNQ
    calc
      _ = ∑ n ∈ Icc 1 (N / m), if m * n ≤ N then F m n else 0 := by
        apply sum_congr rfl
        intro n hn
        have hp : m * n ≤ N := by
          rw [Nat.mul_comm]
          exact (Nat.le_div_iff_mul_le hm).mp (mem_Icc.mp hn).2
        rw [if_pos hp]
      _ = _ := by
        apply sum_subset
        · intro n hn
          exact mem_Icc.mpr ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2.trans hdiv⟩
        · intro n hn hn'
          apply if_neg
          intro hp
          apply hn'
          apply mem_Icc.mpr
          exact ⟨(mem_Icc.mp hn).1, (Nat.le_div_iff_mul_le hm).mpr (by simpa [Nat.mul_comm] using hp)⟩
  calc
    _ = ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 Q, if m * n ≤ N then F m n else 0 :=
      sum_congr rfl (fun m hm => hinner m (mem_Icc.mp hm).1)
    _ = _ := by
      apply sum_subset
      · intro m hm
        exact mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans hNQ⟩
      · intro m hm hm'
        have hmN : N < m := by
          have hm1 := (mem_Icc.mp hm).1
          simp only [mem_Icc] at hm'
          omega
        apply sum_eq_zero
        intro n hn
        have hp := Nat.le_mul_of_pos_right m (mem_Icc.mp hn).1
        exact if_neg (Nat.not_le_of_gt (hmN.trans_le hp))

lemma cutoffBilinearSum_Icc_eq_Ioc (Q K : ℕ) (a b : ℕ → ℂ)
    (ha1 : a 1 = 0) (hb1 : b 1 = 0) :
    cutoffBilinearSum (Icc 1 Q) (Icc 1 Q) a b K =
      cutoffBilinearSum (Ioc 1 Q) (Ioc 1 Q) a b K := by
  have hsub : Ioc 1 Q ⊆ Icc 1 Q := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨by omega, hhi⟩
  unfold cutoffBilinearSum
  calc
    _ = ∑ m ∈ Ioc 1 Q, a m * ∑ n ∈ Icc 1 Q,
        if m * n ≤ K then b n * parityChar (m * n) else 0 := by
      symm
      apply sum_subset hsub
      intro m hm hm'
      have hm1 : m = 1 := by
        simp only [mem_Icc, mem_Ioc] at hm hm'
        omega
      simp [hm1, ha1]
    _ = _ := by
      apply sum_congr rfl
      intro m hm
      congr 1
      symm
      apply sum_subset hsub
      intro n hn hn'
      have hn1 : n = 1 := by
        simp only [mem_Icc, mem_Ioc] at hn hn'
        omega
      simp [hn1, hb1]

/-- The normalized unit-coefficient tail estimate, including the hyperbolic cutoff,
feeds Vaughan's identity with only polynomial losses in the decimal length. -/
lemma vaughan_tail_of_rectangle_bound {c C τ : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hτ : τ ≤ 1)
    (hrect : ∀ μ ν : ℕ, μ ≤ ν → c * (μ + ν : ℕ) / 6 ≤ μ →
      ∀ b : ℕ → ℂ, (∀ n ∈ Icc 1 (10 ^ ν), ‖b n‖ ≤ 1) →
        positiveBilinearL1 μ ν b ≤ C * (10 : ℝ) ^ ((1 - τ) * (μ + ν : ℕ)))
    (L N : ℕ) (hL : 4 ≤ L) (hN : N ≤ 10 ^ L) :
    let U : ℕ := 10 ^ ⌊c * L / 4⌋₊
    ‖∑ n ∈ Icc 1 N, ((arithTail U muR * vaughanB U) n : ℂ) * parityChar n‖ ≤
      200 * C * (L + 1 : ℝ) ^ 4 * (10 : ℝ) ^ ((1 - τ) * (L + 2 : ℕ)) := by
  dsimp only
  let k : ℕ := ⌊c * L / 4⌋₊
  let U : ℕ := 10 ^ k
  let G : ℝ := Real.log ((10 : ℝ) ^ L)
  let a : ℕ → ℂ := fun n => (arithTail U muR n : ℂ)
  let b : ℕ → ℂ := fun n => (vaughanB U n : ℂ) / (G : ℂ)
  have hG : 0 < G := by
    dsimp [G]
    rw [Real.log_pow]
    exact mul_pos (by exact_mod_cast (by omega : 0 < L)) (Real.log_pos (by norm_num))
  have hGc : (G : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
  have ha (m : ℕ) (_ : m ∈ Icc 1 (10 ^ L)) : ‖a m‖ ≤ 1 := by
    simpa only [a, Complex.norm_real, Real.norm_eq_abs] using abs_arithTail_muR_le_one U m
  have hb (n : ℕ) (hn : n ∈ Icc 1 (10 ^ L)) : ‖b n‖ ≤ 1 := by
    simp only [b, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (vaughanB_nonneg U n), abs_of_pos hG]
    apply (div_le_one hG).mpr
    exact (vaughanB_le_log U n).trans (log_nat_le_decimal (mem_Icc.mp hn).2)
  have ha0 (m : ℕ) (hm : m ≤ 10 ^ k) : a m = 0 := by
    simp [a, arithTail_apply, U, Nat.not_lt_of_ge hm]
  have hb0 (n : ℕ) (hn : n ≤ 10 ^ k) : b n = 0 := by
    simp only [b, vaughanB_eq_zero U n hn, Complex.ofReal_zero, zero_div]
  have hunit := norm_tail_square_of_rectangles L k N hN a b ha hb ha0 hb0
    C (1 - τ) hC (sub_nonneg.mpr hτ) (by
      intro μ ν hμν hμ hsize g hg
      exact hrect μ ν hμν (decimal_window_of_shell hc hL hμ hsize) g hg)
  have hU1 : 1 ≤ 10 ^ k := one_le_pow₀ (by decide)
  have hscale (n : ℕ) : (G : ℂ) * b n = (vaughanB U n : ℂ) := by
    dsimp [b]
    field_simp
  have he : (∑ n ∈ Icc 1 N, ((arithTail U muR * vaughanB U) n : ℂ) * parityChar n) =
      (G : ℂ) * cutoffBilinearSum (Ioc 1 (10 ^ L)) (Ioc 1 (10 ^ L)) a b N := by
    rw [weighted_real_convolution_hyperbola,
      sum_hyperbola_eq_square N (10 ^ L) hN]
    rw [← cutoffBilinearSum_Icc_eq_Ioc _ _ a b (ha0 1 hU1) (hb0 1 hU1)]
    unfold cutoffBilinearSum
    rw [mul_sum]
    apply sum_congr rfl
    intro m hm
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro n hn
    by_cases hp : m * n ≤ N
    · simp only [if_pos hp]
      change (a m * (vaughanB U n : ℂ)) * parityChar (m * n) = _
      rw [← hscale n]
      ring
    · simp [hp]
  change ‖∑ n ∈ Icc 1 N, ((arithTail U muR * vaughanB U) n : ℂ) * parityChar n‖ ≤ _
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hG]
  calc
    _ ≤ G * (22 * C * (L + 1 : ℝ) ^ 3 * (10 : ℝ) ^ ((1 - τ) * (L + 2 : ℕ))) :=
      mul_le_mul_of_nonneg_left hunit hG.le
    _ ≤ (9 * (L + 1 : ℝ)) *
        (22 * C * (L + 1 : ℝ) ^ 3 * (10 : ℝ) ^ ((1 - τ) * (L + 2 : ℕ))) :=
      mul_le_mul_of_nonneg_right (log_decimal_le L) (by positivity)
    _ = 198 * C * (L + 1 : ℝ) ^ 4 * (10 : ℝ) ^ ((1 - τ) * (L + 2 : ℕ)) := by ring
    _ ≤ _ := by gcongr; norm_num

end P259


/- VaughanAssembly.lean -/

open scoped BigOperators

namespace P259

lemma mangoldtSum_vaughan_norm_bound (U N : ℕ) :
    ‖mangoldtSum N‖ ≤
      ‖∑ n ∈ Finset.Icc 1 N,
        (arithCut U ArithmeticFunction.vonMangoldt n : ℂ) * parityChar n‖ +
      ‖∑ n ∈ Finset.Icc 1 N,
        ((arithCut U muR * ArithmeticFunction.log) n : ℂ) * parityChar n‖ +
      ‖∑ n ∈ Finset.Icc 1 N,
        ((vaughanA U U * zetaR) n : ℂ) * parityChar n‖ +
      ‖∑ n ∈ Finset.Icc 1 N,
        ((arithTail U muR * vaughanB U) n : ℂ) * parityChar n‖ := by
  rw [mangoldtSum_eq_Icc, vaughan_weighted_sum U U]
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)

lemma DecimalBounds.mangoldtSum_typeI_tail_bound {c η : ℝ} (hb : DecimalBounds c η)
    (L N : ℕ) (hN : N ≤ 10 ^ L) :
    ‖mangoldtSum N‖ ≤
      3000 * (L + 1 : ℝ) ^ 2 * (10 : ℝ) ^ ((1 - c / 2) * L) +
      ‖∑ n ∈ Finset.Icc 1 N,
        ((arithTail (10 ^ ⌊c * L / 4⌋₊) muR *
          vaughanB (10 ^ ⌊c * L / 4⌋₊)) n : ℂ) * parityChar n‖ := by
  let U := 10 ^ ⌊c * L / 4⌋₊
  have h0 := vaughan_short_sum_le L U N hN
  have h1 := hb.vaughan_first_typeI_le L U N hN
  have h2 := hb.vaughan_second_typeI_le L U N hN
  have hs := add_le_add (add_le_add h0 h1) h2
  have hscalar := typeI_scalar_sum_le hb.c_pos.le hb.c_small L
  change (U : ℝ) * Real.log ((10 : ℝ) ^ L) +
    (U : ℝ) * (201 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) *
      Real.log ((10 : ℝ) ^ L)) +
    (U : ℝ) ^ 2 * (Real.log ((10 : ℝ) ^ L) *
      (101 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L))) ≤ _ at hscalar
  have h2eq : ((U * U : ℕ) : ℝ) = (U : ℝ) ^ 2 := by push_cast; ring
  rw [h2eq] at hs
  exact (mangoldtSum_vaughan_norm_bound U N).trans
    (add_le_add (hs.trans hscalar) le_rfl)

lemma decimal_mangoldt_saving_of_tail {c η τ K : ℝ} (hb : DecimalBounds c η)
    (hτ : 0 < τ) (hτc : τ ≤ c / 2) (hK : 0 < K)
    (htail : ∀ L N : ℕ, 4 ≤ L → N ≤ 10 ^ L →
      ‖∑ n ∈ Finset.Icc 1 N,
        ((arithTail (10 ^ ⌊c * L / 4⌋₊) muR *
          vaughanB (10 ^ ⌊c * L / 4⌋₊)) n : ℂ) * parityChar n‖ ≤
      K * (L + 1 : ℝ) ^ 4 * (10 : ℝ) ^ ((1 - τ) * ((L : ℝ) + 2))) :
    ∃ C : ℝ, 0 < C ∧ ∀ L N : ℕ, 4 ≤ L → N ≤ 10 ^ L →
      ‖mangoldtSum N‖ ≤ C * (10 : ℝ) ^ ((1 - τ / 2) * L) := by
  obtain ⟨A, hA, hpoly⟩ := exists_polynomial_decimal_bound 4 (show 0 < τ / 2 by positivity)
  refine ⟨(3000 + 100 * K) * A, by positivity, ?_⟩
  intro L N hL hN
  have hT : 1 ≤ (L + 1 : ℝ) := by have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
  have h24 : (L + 1 : ℝ) ^ 2 ≤ (L + 1 : ℝ) ^ 4 :=
    pow_le_pow_right₀ hT (by decide)
  have hpow : (10 : ℝ) ^ ((1 - c / 2) * L) ≤
      (10 : ℝ) ^ ((1 - τ) * L) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg L)
  have hshift : (10 : ℝ) ^ ((1 - τ) * ((L : ℝ) + 2)) ≤
      100 * (10 : ℝ) ^ ((1 - τ) * L) := by
    calc
      _ ≤ (10 : ℝ) ^ ((1 - τ) * L + 2) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith
      _ = _ := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 10)]
        norm_num
        ring
  have hI : 3000 * (L + 1 : ℝ) ^ 2 * (10 : ℝ) ^ ((1 - c / 2) * L) ≤
      3000 * (L + 1 : ℝ) ^ 4 * (10 : ℝ) ^ ((1 - τ) * L) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h24 (by norm_num)) hpow
      (by positivity) (by positivity)
  have hII := (htail L N hL hN).trans
    (mul_le_mul_of_nonneg_left hshift (by positivity : 0 ≤ K * (L + 1 : ℝ) ^ 4))
  have htotal := (hb.mangoldtSum_typeI_tail_bound L N hN).trans (add_le_add hI hII)
  calc
    _ ≤ (3000 + 100 * K) * (L + 1 : ℝ) ^ 4 *
        (10 : ℝ) ^ ((1 - τ) * L) := by
      exact htotal.trans_eq (by ring)
    _ ≤ (3000 + 100 * K) * (A * (10 : ℝ) ^ ((τ / 2) * L)) *
        (10 : ℝ) ^ ((1 - τ) * L) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hpoly L) (by positivity)) (by positivity)
    _ = _ := by
      calc
        _ = ((3000 + 100 * K) * A) *
            ((10 : ℝ) ^ ((τ / 2) * L) * (10 : ℝ) ^ ((1 - τ) * L)) := by ring
        _ = _ := by
          rw [← Real.rpow_add (by norm_num)]
          congr 2
          ring

end P259


open Filter
open scoped Topology
/-- Identify the prime-counting limit with the reduction target. -/
theorem P259.target_of_signed_cancellation
    (h : Tendsto (fun n : ℕ => P259.signedPrimeSum n / n.primeCounting)
      atTop (𝓝 0)) : OMA.R_oeis_a397047_R1.H1 := by
  unfold OMA.R_oeis_a397047_R1.H1
  apply (P259.density_of_signed_cancellation h).congr'
  apply Filter.Eventually.of_forall
  intro n
  apply congrArg (fun k : ℕ => (k : ℝ) / (n.primeCounting : ℝ))
  unfold P259.evenPrimeCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p hp
  rfl


open Filter
open scoped Topology

theorem OMA.solution : OMA.R_oeis_a397047_R1.H1 := by
  obtain ⟨c, η, hb⟩ := P259.exists_decimalBounds
  have hc : 0 < c := hb.c_pos
  have hcsmall : c < 1 / 100 := hb.c_small
  obtain ⟨C, hC, hrect⟩ := P259.exists_typeII_rectangle_bound hb
  let τ : ℝ := c ^ 2 / 96
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτc : τ ≤ c / 2 := by
    have hp := mul_nonneg hc.le (show 0 ≤ 48 - c by linarith)
    dsimp [τ]
    nlinarith only [hp]
  have hτone : τ ≤ 1 := by linarith
  obtain ⟨D, hD, hlarge⟩ := P259.decimal_mangoldt_saving_of_tail hb hτ hτc
    (show 0 < 200 * C by positivity) (by
      intro L N hL hN
      have h := P259.vaughan_tail_of_rectangle_bound hc hC.le hτone hrect L N hL hN
      simpa only [Nat.cast_add, Nat.cast_ofNat] using h)
  have hall := P259.decimal_mangoldt_uniform_of_large_scales hD.le
    (show 0 ≤ 1 - τ / 2 by linarith) 4
    (fun L hL N hN => hlarge L N hL hN)
  have hcancel := P259.signed_cancellation_of_decimal_mangoldt
    (C := D * (10 : ℝ) ^ ((1 - τ / 2) * 4)) (σ := τ / 2)
    (by positivity) (by positivity) (by linarith) hall
  exact P259.target_of_signed_cancellation hcancel
