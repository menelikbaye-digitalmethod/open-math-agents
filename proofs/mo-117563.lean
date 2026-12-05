import OMAStatements.S_mo_117563
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section

namespace OMA.S_mo_117563

open scoped BigOperators

section Polynomials

variable {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]

private theorem coeff_right_shift (p : SkewPolynomial R) (m k : ℕ) :
    (p * SkewPolynomial.X ^ m).coeff k = if m ≤ k then p.coeff (k - m) else 0 := by
  induction p using SkewPolynomial.induction with
  | h0 => simp
  | ha j r p _ _ ih =>
    rw [add_mul, SkewPolynomial.coeff_add, SkewPolynomial.monomial_mul_X_pow, ih,
      SkewPolynomial.coeff_add]
    by_cases h : m ≤ k
    · have hj : j + m = k ↔ j = k - m := by omega
      simp [h, SkewPolynomial.coeff_monomial, hj]
    · have hj : j + m ≠ k := by omega
      simp [h, SkewPolynomial.coeff_monomial, hj]

private theorem mem_truncationIdeal_iff (p : SkewPolynomial R) (n : ℕ) :
    p ∈ truncationIdeal R n ↔ ∀ k < n, p.coeff k = 0 := by
  constructor
  · intro hp k hk
    change p ∈ Ideal.span {(SkewPolynomial.X : SkewPolynomial R) ^ n} at hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    simp [coeff_right_shift, Nat.not_le_of_lt hk]
  · induction p using SkewPolynomial.induction with
    | h0 => exact fun _ => (truncationIdeal R n).zero_mem
    | ha j r p hj hr ih =>
      intro h
      have hpj := SkewPolynomial.notMem_support_iff.mp hj
      have hnj : n ≤ j := by
        by_contra hle
        have hlt : j < n := Nat.lt_of_not_ge hle
        have hzero := h j hlt
        apply hr
        simpa [SkewPolynomial.coeff_add, SkewPolynomial.coeff_monomial, hpj] using hzero
      apply (truncationIdeal R n).add_mem
      · apply Ideal.mem_span_singleton'.mpr
        exact ⟨SkewPolynomial.monomial (j - n) r, by
          rw [SkewPolynomial.monomial_mul_X_pow, Nat.sub_add_cancel hnj]⟩
      · apply ih
        intro k hk
        have hne : j ≠ k := by omega
        simpa [SkewPolynomial.coeff_add, SkewPolynomial.coeff_monomial, hne] using h k hk

private theorem right_shift_ne_zero {p : SkewPolynomial R} (hp : p ≠ 0) (n : ℕ) :
    p * SkewPolynomial.X ^ n ≠ 0 := by
  intro h
  apply hp
  apply SkewPolynomial.ext
  intro k
  have hk := congrArg (fun q : SkewPolynomial R => q.coeff (k + n)) h
  simpa [coeff_right_shift, Nat.le_add_left] using hk

private def degreeBound (p : SkewPolynomial R) : ℕ := p.support.sup id + 1

omit [MulSemiringAction (Multiplicative ℕ) R] in
private theorem coeff_eq_zero_of_degreeBound_le (p : SkewPolynomial R) {k : ℕ}
    (hk : degreeBound p ≤ k) : p.coeff k = 0 := by
  apply SkewPolynomial.notMem_support_iff.mp
  intro h
  have hsup : k ≤ p.support.sup id := Finset.le_sup (f := id) h
  unfold degreeBound at hk
  omega

/-- The blocks occupied by the summands start at these offsets. -/
private def offset (a : SkewPolynomial R) : ℕ → ℕ
  | 0 => 0
  | n + 1 => offset a n + degreeBound (a ^ n)

private theorem offset_strictMono (a : SkewPolynomial R) : StrictMono (offset a) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change offset a n < offset a n + degreeBound (a ^ n)
  unfold degreeBound
  omega

private theorem le_offset (a : SkewPolynomial R) (n : ℕ) : n ≤ offset a n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    exact Nat.succ_le_of_lt (ih.trans_lt (offset_strictMono a (Nat.lt_succ_self n)))

private def polynomialSum (a : SkewPolynomial R) (n : ℕ) : SkewPolynomial R :=
  ∑ i ∈ Finset.range n, a ^ i * SkewPolynomial.X ^ offset a i

private theorem polynomialSum_coeff_eq_zero (a : SkewPolynomial R) (n k : ℕ)
    (hk : offset a n ≤ k) : (polynomialSum a n).coeff k = 0 := by
  induction n with
  | zero => simp [polynomialSum]
  | succ n ih =>
    have h : offset a n ≤ k := (offset_strictMono a (Nat.lt_succ_self n)).le.trans hk
    have hd : degreeBound (a ^ n) ≤ k - offset a n := by
      change offset a n + degreeBound (a ^ n) ≤ k at hk
      omega
    rw [polynomialSum, Finset.sum_range_succ, SkewPolynomial.coeff_add]
    change (polynomialSum a n).coeff k + (a ^ n * SkewPolynomial.X ^ offset a n).coeff k = 0
    rw [ih h, coeff_right_shift, if_pos h, coeff_eq_zero_of_degreeBound_le _ hd, add_zero]

end Polynomials

section Series

variable {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]

private def projection (n : ℕ) : SkewPowerSeries R →+* Truncation R n where
  toFun f := f.val n
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem series_ext {f g : SkewPowerSeries R} (h : ∀ n, projection n f = projection n g) :
    f = g := Subtype.ext (funext h)

private def toSeries : SkewPolynomial R →+* SkewPowerSeries R where
  toFun p := ⟨fun n => Ideal.Quotient.mk (truncationIdeal R n) p, fun _ _ _ => rfl⟩
  map_zero' := series_ext fun n => map_zero (Ideal.Quotient.mk (truncationIdeal R n))
  map_one' := series_ext fun n => map_one (Ideal.Quotient.mk (truncationIdeal R n))
  map_add' p q := series_ext fun n => map_add (Ideal.Quotient.mk (truncationIdeal R n)) p q
  map_mul' p q := series_ext fun n => map_mul (Ideal.Quotient.mk (truncationIdeal R n)) p q

private def seriesX : SkewPowerSeries R := toSeries SkewPolynomial.X

private theorem projection_seriesX_pow (n i : ℕ) :
    projection n ((seriesX : SkewPowerSeries R) ^ i) =
      Ideal.Quotient.mk (truncationIdeal R n) (SkewPolynomial.X ^ i) := by
  rw [seriesX, ← map_pow]
  rfl

private theorem projection_seriesX_pow_eq_zero {n i : ℕ} (h : n ≤ i) :
    projection n ((seriesX : SkewPowerSeries R) ^ i) = 0 := by
  rw [projection_seriesX_pow, Ideal.Quotient.eq_zero_iff_mem]
  apply Ideal.mem_span_singleton'.mpr
  exact ⟨SkewPolynomial.X ^ (i - n), by rw [← pow_add, Nat.sub_add_cancel h]⟩

private theorem seriesX_pow_ne_zero [Nontrivial R] (i : ℕ) :
    (seriesX : SkewPowerSeries R) ^ i ≠ 0 := by
  intro h
  have hz := congrArg (projection (R := R) (i + 1)) h
  rw [projection_seriesX_pow, map_zero, Ideal.Quotient.eq_zero_iff_mem] at hz
  have hc := (mem_truncationIdeal_iff _ _).mp hz i (Nat.lt_succ_self i)
  rw [← SkewPolynomial.monomial_one_right_eq_X_pow, SkewPolynomial.coeff_monomial,
    if_pos rfl] at hc
  exact one_ne_zero hc

/-- A sum whose term of index `i` vanishes in every truncation of order at most `i`. -/
private def seriesSum (f : ℕ → SkewPowerSeries R)
    (hf : ∀ i n, n ≤ i → projection n (f i) = 0) : SkewPowerSeries R :=
  ⟨fun n => ∑ i ∈ Finset.range n, projection n (f i), by
    intro m n h
    change truncate R h (∑ i ∈ Finset.range n, projection n (f i)) =
      ∑ i ∈ Finset.range m, projection m (f i)
    rw [map_sum]
    calc
      _ = ∑ i ∈ Finset.range n, projection m (f i) :=
        Finset.sum_congr rfl (fun i _ => (f i).property m n h)
      _ = _ := (Finset.sum_subset (Finset.range_mono h) (by
        intro i _ hi
        exact hf i m (Nat.le_of_not_gt fun hmi => hi (Finset.mem_range.mpr hmi)))).symm⟩

private theorem projection_seriesSum {f : ℕ → SkewPowerSeries R}
    (hf : ∀ i n, n ≤ i → projection n (f i) = 0) {m n : ℕ} (h : m ≤ n) :
    projection m (seriesSum f hf) = ∑ i ∈ Finset.range n, projection m (f i) := by
  change (∑ i ∈ Finset.range m, projection m (f i)) =
    ∑ i ∈ Finset.range n, projection m (f i)
  apply Finset.sum_subset (Finset.range_mono h)
  intro i _ hi
  exact hf i m (Nat.le_of_not_gt fun hmi => hi (Finset.mem_range.mpr hmi))

end Series

section Diagonal

variable {R S : Type*} [Ring R] [Ring S]
  [MulSemiringAction (Multiplicative ℕ) R] [MulSemiringAction (Multiplicative ℕ) S]

/-- A single series agrees with each transported polynomial sum modulo the next offset. -/
private theorem exists_series_with_remainders
    (e : SkewPolynomial R ≃+* SkewPowerSeries S) (a : SkewPolynomial R)
    (ha : e a = seriesX) :
    ∃ z : SkewPowerSeries S, ∀ n, ∃ t : SkewPowerSeries S,
      z = e (polynomialSum a n) + t * (e SkewPolynomial.X) ^ offset a n := by
  let b := e SkewPolynomial.X
  let f (i : ℕ) : SkewPowerSeries S := (seriesX : SkewPowerSeries S) ^ i * b ^ offset a i
  have hf (i m : ℕ) (h : m ≤ i) : projection m (f i) = 0 := by
    simp only [f, map_mul, projection_seriesX_pow_eq_zero h, zero_mul]
  refine ⟨seriesSum f hf, fun n => ?_⟩
  let g (i : ℕ) : SkewPowerSeries S :=
    (seriesX : SkewPowerSeries S) ^ (n + i) * b ^ (offset a (n + i) - offset a n)
  have hg (i m : ℕ) (h : m ≤ i) : projection m (g i) = 0 := by
    simp only [g, map_mul, projection_seriesX_pow_eq_zero (show m ≤ n + i by omega), zero_mul]
  refine ⟨seriesSum g hg, series_ext (fun m => ?_)⟩
  rw [projection_seriesSum hf (show m ≤ n + m by omega), Finset.sum_range_add,
    map_add, map_mul, projection_seriesSum hg (le_refl m), Finset.sum_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [polynomialSum, f, b, ← ha, map_sum, map_mul, map_pow]
  · apply Finset.sum_congr rfl
    intro i _
    rw [← map_mul]
    dsimp [f, g, b]
    rw [mul_assoc, ← pow_add,
      Nat.sub_add_cancel ((offset_strictMono a).monotone (Nat.le_add_right n i))]

private theorem no_ringEquiv [Nontrivial S] (e : SkewPolynomial R ≃+* SkewPowerSeries S) :
    False := by
  let a := e.symm seriesX
  have ha : e a = seriesX := e.apply_symm_apply _
  obtain ⟨z, hz⟩ := exists_series_with_remainders e a ha
  let p := e.symm z
  have he (n : ℕ) (hn : degreeBound p ≤ n) : p = polynomialSum a n := by
    obtain ⟨t, ht⟩ := hz n
    have hr : p - polynomialSum a n = e.symm t * SkewPolynomial.X ^ offset a n := by
      apply e.injective
      simpa [p, map_sub, map_mul, map_pow] using sub_eq_iff_eq_add'.mpr ht
    apply SkewPolynomial.ext
    intro k
    by_cases hk : k < offset a n
    · apply sub_eq_zero.mp
      rw [← SkewPolynomial.coeff_sub, hr, coeff_right_shift, if_neg (Nat.not_le_of_lt hk)]
    · have hk' := Nat.le_of_not_gt hk
      rw [polynomialSum_coeff_eq_zero a n k hk']
      exact coeff_eq_zero_of_degreeBound_le p (hn.trans ((le_offset a n).trans hk'))
  let n := degreeBound p
  have hsame : polynomialSum a n = polynomialSum a (n + 1) :=
    (he n le_rfl).symm.trans (he (n + 1) (Nat.le_succ _))
  have hzero : a ^ n * SkewPolynomial.X ^ offset a n = 0 := by
    rw [show polynomialSum a (n + 1) = polynomialSum a n +
        a ^ n * SkewPolynomial.X ^ offset a n from Finset.sum_range_succ _ _] at hsame
    exact add_left_cancel (hsame.symm.trans (add_zero _).symm)
  have hpow : a ^ n ≠ 0 := by
    intro h
    apply seriesX_pow_ne_zero (R := S) n
    rw [← ha, ← map_pow, h, map_zero]
  exact right_shift_ne_zero hpow _ hzero

end Diagonal

end OMA.S_mo_117563

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117563.main) := by
  intro h
  obtain ⟨R, S, r, s, _, hs, σ, τ, ⟨e⟩⟩ := h
  exact @OMA.S_mo_117563.no_ringEquiv R S r s
    (@OMA.S_mo_117563.skewAction R r σ) (@OMA.S_mo_117563.skewAction S s τ) hs e
