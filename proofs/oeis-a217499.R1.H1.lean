import OMAReductions.R_oeis_a217499_R1
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace SeedTwoThirds

lemma iterate_eq_sum_powers {R : Type*} [CommRing R] (x y : R) (hxy : x * y = 1) (n : ℕ) :
    Nat.iterate (fun z : R => z ^ 2 - 2) n (x + y) = x ^ (2 ^ n) + y ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hprod : x ^ (2 ^ n) * y ^ (2 ^ n) = 1 := by
      rw [← mul_pow, hxy, one_pow]
    calc
      (x ^ (2 ^ n) + y ^ (2 ^ n)) ^ 2 - 2 =
          (x ^ (2 ^ n)) ^ 2 + (y ^ (2 ^ n)) ^ 2 +
            2 * (x ^ (2 ^ n) * y ^ (2 ^ n)) - 2 := by ring
      _ = x ^ (2 ^ (n + 1)) + y ^ (2 ^ (n + 1)) := by
        rw [hprod, mul_one, add_sub_cancel_right, ← pow_mul, ← pow_mul, ← pow_succ]

lemma sum_powers_eq_zero {R : Type*} [CommRing R] {x y : R} {n : ℕ}
    (hxy : x * y = 1) (hx : x ^ (n * 2) = -1) : x ^ n + y ^ n = 0 := by
  have h := congrArg (fun z => z * y ^ n) hx
  have hprod : x ^ n * y ^ n = 1 := by rw [← mul_pow, hxy, one_pow]
  rw [pow_mul, pow_two, mul_assoc, hprod, mul_one, neg_one_mul] at h
  rw [h, neg_add_cancel]

lemma half_power_eq_neg_one {q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [Algebra (ZMod q) K]
    [CharP K q] (hq4 : q % 4 = 3) (leg2 : legendreSym q 2 = 1)
    (leg3 : legendreSym q 3 = -1) (h3ne : (3 : K) ≠ 0) (a : K) (ha : a ^ 2 = -2) :
    ((1 - 2 * a) / 3) ^ ((q + 1) / 2) = -1 := by
  have h2base : (2 : ZMod q) ^ (q / 2) = 1 := by
    simpa [leg2] using (legendreSym.eq_pow q 2).symm
  have h3base : (3 : ZMod q) ^ (q / 2) = -1 := by
    simpa [leg3] using (legendreSym.eq_pow q 3).symm
  have h2 : (2 : K) ^ (q / 2) = 1 := by
    simpa only [map_pow, map_ofNat, map_one, map_neg] using congrArg (algebraMap (ZMod q) K) h2base
  have h3 : (3 : K) ^ (q / 2) = -1 := by
    simpa only [map_pow, map_ofNat, map_one, map_neg] using congrArg (algebraMap (ZMod q) K) h3base
  have hodd : Odd (q / 2) := ⟨q / 4, by omega⟩
  have heven : Even ((q + 1) / 2) := ⟨q / 4 + 1, by omega⟩
  have haq : a ^ q = -a := by
    conv_lhs => rw [show q = 2 * (q / 2) + 1 by omega, pow_succ, pow_mul, ha]
    rw [hodd.neg_pow, h2, neg_one_mul]
  -- Frobenius conjugates the two factors of 3.
  have hnorm : (1 + a) ^ (q + 1) = 3 := by
    have : ExpChar K q := .prime (Fact.out : q.Prime)
    rw [pow_succ, add_pow_expChar, one_pow, haq, ← sub_eq_add_neg, mul_comm, ← sq_sub_sq, ha]
    norm_num
  have hw : 3 * ((1 - 2 * a) / 3) = -((1 + a) ^ 2) := by
    rw [mul_div_cancel₀ _ h3ne, add_pow_two, ha]
    ring
  have h3pow : (3 : K) ^ ((q + 1) / 2) = -3 := by
    rw [show (q + 1) / 2 = q / 2 + 1 by omega, pow_succ, h3, neg_one_mul]
  have h := congrArg (fun z : K => z ^ ((q + 1) / 2)) hw
  change (3 * ((1 - 2 * a) / 3)) ^ ((q + 1) / 2) =
    (-((1 + a) ^ 2)) ^ ((q + 1) / 2) at h
  rw [mul_pow, heven.neg_pow, ← pow_mul, show 2 * ((q + 1) / 2) = q + 1 by omega,
    hnorm, h3pow] at h
  exact mul_left_cancel₀ (neg_ne_zero.mpr h3ne) (h.trans (by ring))

end SeedTwoThirds

open SeedTwoThirds

theorem OMA.solution : OMA.R_oeis_a217499_R1.H1 := by
  intro p hp hp7 hprime
  let q := 2 ^ p - 1
  have : Fact q.Prime := ⟨hprime⟩
  let K := AlgebraicClosure (ZMod q)
  let ι := algebraMap (ZMod q) K
  have hp3 : 3 ≤ p := by omega
  have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
  have hq3 : q % 3 = 1 := mersenne_mod_three hpOdd hp3
  have hq4 : q % 4 = 3 := mersenne_mod_four (show 2 ≤ p by omega)
  have hqAdd : q + 1 = 2 ^ p := succ_mersenne p
  have hqLarge : 3 < q := mersenne_lt_mersenne.mpr (show 2 < p by omega)
  have h3F : (3 : ZMod q) ≠ 0 := by
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by norm_num) hqLarge)
      ((ZMod.natCast_eq_zero_iff 3 q).mp h)
  have h3K : (3 : K) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using ι.injective.ne h3F
  have hseed : (((2 ^ p + 1) / 3 : ℕ) : ZMod q) = 2 / 3 := by
    apply (eq_div_iff h3F).2
    have hquot : (2 ^ p + 1) / 3 * 3 = q + 2 := by
      omega
    change ((((2 ^ p + 1) / 3 : ℕ) : ZMod q) * ((3 : ℕ) : ZMod q)) = 2
    rw [← Nat.cast_mul, hquot, Nat.cast_add, ZMod.natCast_self, zero_add]
    rfl
  have hpow : 2 ^ (p - 2) * 2 = (q + 1) / 2 := by
    have hp' : p = (p - 2) + 1 + 1 := by omega
    have hp2 : (2 : ℕ) ^ p = 2 ^ (p - 2) * 2 * 2 := by
      conv_lhs => rw [hp', pow_succ, pow_succ]
    rw [hqAdd, hp2]
    omega
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-2 : K) zero_lt_two
  let x : K := (1 - 2 * a) / 3
  let y : K := (1 + 2 * a) / 3
  have hxy : x * y = 1 := by
    change ((1 - 2 * a) / 3) * ((1 + 2 * a) / 3) = 1
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h3K h3K), one_mul]
    linear_combination -4 * ha
  have hsum : x + y = 2 / 3 := by
    dsimp [x, y]
    ring
  have hx : x ^ (2 ^ (p - 2) * 2) = -1 := by
    rw [hpow]
    exact half_power_eq_neg_one (q := q) hq4 (@legendreSym_mersenne_two p ⟨hprime⟩ hp3)
      (@legendreSym_mersenne_three p ⟨hprime⟩ hp3 hpOdd) h3K a ha
  have hmap : Function.Semiconj ι (fun z : ZMod q => z ^ 2 - 2)
      (fun z : K => z ^ 2 - 2) := by
    intro z
    simp only [map_sub, map_pow, map_ofNat]
  change Nat.iterate (fun z : ZMod q => z ^ 2 - 2) (p - 2)
    (((2 ^ p + 1) / 3 : ℕ) : ZMod q) = 0
  apply ι.injective
  rw [map_zero, (hmap.iterate_right (p - 2)) _, hseed, map_div₀,
    map_ofNat, map_ofNat, ← hsum, iterate_eq_sum_powers x y hxy]
  exact sum_powers_eq_zero hxy hx
