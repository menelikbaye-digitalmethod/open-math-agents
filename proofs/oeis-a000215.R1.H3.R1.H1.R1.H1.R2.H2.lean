import OMAReductions.R_oeis_a000215_R1_H3_R1_H1_R1_H1_R2
import Mathlib

/-!
In Lebesgue's factorization of `x ^ 2 + 1`, the Gaussian conjugate factors are
coprime when `x` is even. A parity induction shows that an odd power of `1 + 2*c*i`
with exponent greater than one has real part differing from `1` by a nonzero
multiple of `4` whenever `c ≠ 0`.
-/

private theorem gaussian_unit_pow_four (u : GaussianInt) (hu : IsUnit u) : u ^ 4 = 1 := by
  obtain ⟨a, b⟩ := u
  have hnorm := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) _).mpr hu
  change a * a - (-1) * b * b = 1 at hnorm
  have ha : |a| ≤ 1 := by
    simpa using sq_le_sq.mp (show a ^ 2 ≤ (1 : ℤ) ^ 2 by nlinarith only [hnorm, sq_nonneg b])
  have hb : |b| ≤ 1 := by
    simpa using sq_le_sq.mp (show b ^ 2 ≤ (1 : ℤ) ^ 2 by nlinarith only [hnorm, sq_nonneg a])
  obtain ⟨ha₀, ha₁⟩ := abs_le.mp ha
  obtain ⟨hb₀, hb₁⟩ := abs_le.mp hb
  interval_cases a <;> interval_cases b <;> norm_num at hnorm <;> decide

private theorem gaussian_unit_pow_pow (u : GaussianInt) (hu : IsUnit u) {e : ℕ}
    (he : Odd e) : (u ^ e) ^ e = u := by
  obtain ⟨k, hk⟩ := he
  have hee : e * e = 4 * (k ^ 2 + k) + 1 := by rw [hk]; ring
  rw [← pow_mul, hee, pow_add, pow_mul, gaussian_unit_pow_four u hu, one_pow, one_mul, pow_one]

private theorem gaussian_re_dvd_re_odd_pow (z : GaussianInt) {e : ℕ} (he : Odd e) :
    z.re ∣ (z ^ e).re := by
  obtain ⟨w, hw⟩ := he.add_dvd_pow_add_pow z (star z)
  have h := congrArg (fun v : GaussianInt => v.re) hw
  simp only [← star_pow, Zsqrtd.re_add, Zsqrtd.re_star, Zsqrtd.re_mul,
    Zsqrtd.im_add, Zsqrtd.im_star, add_neg_cancel, mul_zero, zero_mul, add_zero] at h
  exact ⟨w.re, by linarith only [h]⟩

-- Squaring doubles the common factor d while preserving the odd real coefficient a.
private theorem gaussian_pow_coordinates (c : ℤ) (n : ℕ) :
    ∃ d a b : ℤ, (d = 0 ↔ n = 0) ∧ Odd a ∧
      (⟨1 - 4 * c ^ 2, 4 * c⟩ : GaussianInt) ^ n = ⟨1 + 4 * c ^ 2 * d * a, 4 * c * d * b⟩ := by
  induction n using Nat.binaryRec with
  | zero =>
    refine ⟨0, 1, 0, by simp, odd_one, ?_⟩
    ext <;> simp
  | bit bit n ih =>
    obtain ⟨d, a, b, hd, ha, hpow⟩ := ih
    let a' := a + 2 * (d * (c ^ 2 * a ^ 2 - b ^ 2))
    let b' := b * (1 + 4 * c ^ 2 * d * a)
    have hdouble : (⟨1 - 4 * c ^ 2, 4 * c⟩ : GaussianInt) ^ (2 * n) =
        ⟨1 + 4 * c ^ 2 * (2 * d) * a', 4 * c * (2 * d) * b'⟩ := by
      rw [mul_comm 2 n, pow_mul, hpow, pow_two]
      ext <;> simp [a', b', Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
    cases bit with
    | false =>
      rw [Nat.bit_false_apply]
      exact ⟨2 * d, a', b', by simpa using hd, ha.add_even (even_two_mul _), hdouble⟩
    | true =>
      rw [Nat.bit_true_apply, pow_succ, hdouble]
      refine ⟨1, 2 * (d * a' - 4 * c ^ 2 * d * a' - 4 * d * b') - 1,
        1 + 4 * c ^ 2 * (2 * d) * a' + (2 * d) * b' * (1 - 4 * c ^ 2),
        by simp, (even_two_mul _).sub_odd odd_one, ?_⟩
      ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

private theorem gaussian_re_odd_pow_ne (c : ℤ) (hc : c ≠ 0) (k : ℕ) (hk : k ≠ 0) :
    let z : GaussianInt := ⟨1, 2 * c⟩
    (z ^ (2 * k + 1)).re ≠ 1 ∧ (z ^ (2 * k + 1)).re ≠ -1 := by
  intro z
  have hsq : z ^ 2 = ⟨1 - 4 * c ^ 2, 4 * c⟩ := by
    rw [pow_two]
    ext <;> simp [z, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
  obtain ⟨d, a, b, hd, ha, hpow⟩ := gaussian_pow_coordinates c k
  have hre : (z ^ (2 * k + 1)).re = 1 + 4 * (c ^ 2 * d * (a - 2 * b)) := by
    rw [pow_succ, pow_mul, hsq, hpow]
    simp [z, Zsqrtd.re_mul]
    ring
  have hab : a - 2 * b ≠ 0 := by
    have hodd := ha.sub_even (even_two_mul b)
    exact fun h => Int.not_odd_zero (h ▸ hodd)
  have hfactor : c ^ 2 * d * (a - 2 * b) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) (mt hd.mp hk)) hab
  rw [hre]
  constructor <;> omega

theorem OMA.solution : OMA.R_oeis_a000215_R1_H3_R1_H1_R1_H1_R2.H2 := by
  intro t _ ht q e _ he heOdd h
  let z : GaussianInt := ⟨1, 4 * (t : ℤ)⟩
  have hzNorm : z.norm = (16 : ℤ) * (t : ℤ) ^ 2 + 1 := by
    change 1 * 1 - (-1) * (4 * (t : ℤ)) * (4 * (t : ℤ)) = _
    ring
  have hprod : z * star z = (q : GaussianInt) ^ e := by
    have hnorm : z.norm = (q : ℤ) ^ e := by rw [hzNorm]; exact_mod_cast h
    rw [← Zsqrtd.norm_eq_mul_conj, hnorm]
    norm_cast
  have hcoprime : IsCoprime z (star z) := by
    refine ⟨⟨1 - 8 * (t : ℤ) ^ 2, -4 * (t : ℤ)⟩, ⟨-8 * (t : ℤ) ^ 2, 0⟩, ?_⟩
    ext <;> simp [z, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
  obtain ⟨v, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcoprime hprod
  let w : GaussianInt := v * (u : GaussianInt) ^ e
  have hw : w ^ e = z := by
    dsimp [w]
    rw [mul_pow, gaussian_unit_pow_pow _ u.isUnit heOdd, hu]
  have hreal : (w ^ e).re = 1 := by rw [hw]
  have hsign : w.re = 1 ∨ w.re = -1 := by
    have hd := gaussian_re_dvd_re_odd_pow w heOdd
    rw [hreal] at hd
    exact Int.isUnit_eq_one_or (isUnit_of_dvd_one hd)
  have hnormPow : w.norm ^ e = z.norm := by
    change Zsqrtd.normMonoidHom w ^ e = Zsqrtd.normMonoidHom z
    rw [← map_pow, hw]
  have hnormW : w.norm = 1 + w.im ^ 2 := by
    have hsq : w.re ^ 2 = 1 := by rcases hsign with hs | hs <;> rw [hs] <;> norm_num
    change w.re * w.re - (-1) * w.im * w.im = _
    nlinarith only [hsq]
  have heven : Even w.im := by
    have hodd : Odd w.norm := by
      apply (Int.odd_pow' (by omega : e ≠ 0)).mp
      rw [hnormPow, hzNorm]
      exact ⟨8 * (t : ℤ) ^ 2, by ring⟩
    rw [hnormW] at hodd
    exact (Int.even_pow' (by decide : (2 : ℕ) ≠ 0)).mp ((Int.odd_add.mp hodd).mp odd_one)
  have him_ne : w.im ≠ 0 := by
    intro him
    have hzOne : z.norm = 1 := by rw [← hnormPow, hnormW, him]; norm_num
    rw [hzNorm] at hzOne
    have htPos : (0 : ℤ) < (t : ℤ) := by exact_mod_cast (show 0 < t by omega)
    have hpos : (0 : ℤ) < 16 * (t : ℤ) ^ 2 := by positivity
    linarith only [hzOne, hpos]
  obtain ⟨c, hc⟩ := heven
  rw [← two_mul] at hc
  have hc_ne : c ≠ 0 := fun hzero => him_ne (by simp [hc, hzero])
  have hreal_neg : ((-w) ^ e).re = -1 := by rw [heOdd.neg_pow, Zsqrtd.re_neg, hreal]
  obtain ⟨k, hk⟩ := heOdd
  have hk_ne : k ≠ 0 := by omega
  rcases hsign with hpos | hneg
  · have hcoords : w = ⟨1, 2 * c⟩ := by ext <;> assumption
    rw [hcoords, hk] at hreal
    exact (gaussian_re_odd_pow_ne c hc_ne k hk_ne).1 hreal
  · have hcoords : -w = ⟨1, 2 * (-c)⟩ := by ext <;> simp [hneg, hc]
    rw [hcoords, hk] at hreal_neg
    exact (gaussian_re_odd_pow_ne (-c) (neg_ne_zero.mpr hc_ne) k hk_ne).2 hreal_neg
