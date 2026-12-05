import OMAStatements.S_mse_453864

-- Reduction mse-453864.R1 of A conjecture about Lucas series
-- Credit: @TunaTuskW
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of `mse-453864` via the quadratic congruence `L_{(p+1)/4}^2 ≡ ((-2)^{(p+1)/4})^2 (mod p)`

For every prime `p ≡ 3, 7 (mod 20)` and `2p = x^2 + 5y^2`, letting `k = (p + 1) / 4`, we prove
unconditionally:
1. `lucas (p + 1) ≡ -2 [ZMOD p]` via Frobenius in `Zsqrtd 5` and `(5 / p) = -1`.
2. `lucas (2 * k) ≡ 0 [ZMOD p]` and `lucas k ^ 2 ≡ ((-2) ^ k) ^ 2 [ZMOD p]`, so
   `lucas k ≡ (-2)^k [ZMOD p]` or `lucas k ≡ -((-2)^k) [ZMOD p]`.
3. `(-2 : ZMod p) ^ k` is always a nonzero square in `ZMod p`, while `-1` is a non-square since
   `p ≡ 3 (mod 4)`. Hence `lucas k ≡ (-2)^k [ZMOD p]` iff `IsSquare (lucas k : ZMod p)`.

This reduces the conjecture to the quadratic-character determination of `lucas ((p + 1) / 4)` in
the two parity regimes for `k = (p + 1) / 4`:
* `H1`: `p ≡ 3 (mod 8)` (`k` odd, `L_k^2 ≡ -2 (mod p)`).
* `H2`: `p ≡ 7 (mod 8)` (`k` even, `L_k^2 ≡ 2 (mod p)`).
-/

namespace OMA.R_mse_453864_R1

open OMA.S_mse_453864

/-- Quadratic character of `L_{(p+1)/4}` when `p ≡ 3 (mod 8)` (`k` odd). -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → (p % 20 = 3 ∨ p % 20 = 7) → p % 8 = 3 →
    ∀ (x y : ℤ), 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
      (IsSquare ((lucas ((p + 1) / 4) : ℤ) : ZMod p) ↔
        (y ≡ ((p : ℤ) - 1) / 2 [ZMOD 8] ∨ y ≡ -(((p : ℤ) - 1) / 2) [ZMOD 8]))

/-- Quadratic character of `L_{(p+1)/4}` when `p ≡ 7 (mod 8)` (`k` even). -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → (p % 20 = 3 ∨ p % 20 = 7) → p % 8 = 7 →
    ∀ (x y : ℤ), 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
      (IsSquare ((lucas ((p + 1) / 4) : ℤ) : ZMod p) ↔
        (y ≡ ((p : ℤ) - 1) / 2 [ZMOD 8] ∨ y ≡ -(((p : ℤ) - 1) / 2) [ZMOD 8]))

lemma binet_pow_add : ∀ n : ℕ,
    (⟨1, 1⟩ : Zsqrtd 5) ^ n + (⟨1, -1⟩ : Zsqrtd 5) ^ n = ⟨2 ^ n * lucas n, 0⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      have ha : (⟨1, 1⟩ : Zsqrtd 5) ^ (m + 2) =
          (⟨2, 0⟩ : Zsqrtd 5) * (⟨1, 1⟩ : Zsqrtd 5) ^ (m + 1) +
          (⟨4, 0⟩ : Zsqrtd 5) * (⟨1, 1⟩ : Zsqrtd 5) ^ m := by
        have hq : (⟨1, 1⟩ : Zsqrtd 5) ^ 2 = ⟨2, 0⟩ * ⟨1, 1⟩ + ⟨4, 0⟩ := by
          rw [pow_two]; ext <;> norm_num
        calc (⟨1, 1⟩ : Zsqrtd 5) ^ (m + 2)
            = (⟨1, 1⟩ : Zsqrtd 5) ^ 2 * (⟨1, 1⟩ : Zsqrtd 5) ^ m := by ring
          _ = (⟨2, 0⟩ * ⟨1, 1⟩ + ⟨4, 0⟩) * (⟨1, 1⟩ : Zsqrtd 5) ^ m := by rw [hq]
          _ = ⟨2, 0⟩ * (⟨1, 1⟩ : Zsqrtd 5) ^ (m + 1) + ⟨4, 0⟩ * (⟨1, 1⟩ : Zsqrtd 5) ^ m := by ring
      have hb : (⟨1, -1⟩ : Zsqrtd 5) ^ (m + 2) =
          (⟨2, 0⟩ : Zsqrtd 5) * (⟨1, -1⟩ : Zsqrtd 5) ^ (m + 1) +
          (⟨4, 0⟩ : Zsqrtd 5) * (⟨1, -1⟩ : Zsqrtd 5) ^ m := by
        have hq : (⟨1, -1⟩ : Zsqrtd 5) ^ 2 = ⟨2, 0⟩ * ⟨1, -1⟩ + ⟨4, 0⟩ := by
          rw [pow_two]; ext <;> norm_num
        calc (⟨1, -1⟩ : Zsqrtd 5) ^ (m + 2)
            = (⟨1, -1⟩ : Zsqrtd 5) ^ 2 * (⟨1, -1⟩ : Zsqrtd 5) ^ m := by ring
          _ = (⟨2, 0⟩ * ⟨1, -1⟩ + ⟨4, 0⟩) * (⟨1, -1⟩ : Zsqrtd 5) ^ m := by rw [hq]
          _ = ⟨2, 0⟩ * (⟨1, -1⟩ : Zsqrtd 5) ^ (m + 1) + ⟨4, 0⟩ * (⟨1, -1⟩ : Zsqrtd 5) ^ m := by ring
      rw [ha, hb]
      have hcomb :
          (⟨2, 0⟩ : Zsqrtd 5) * (⟨1, 1⟩ ^ (m + 1) + ⟨1, -1⟩ ^ (m + 1)) +
          (⟨4, 0⟩ : Zsqrtd 5) * (⟨1, 1⟩ ^ m + ⟨1, -1⟩ ^ m) =
          ⟨2 ^ (m + 2) * lucas (m + 2), 0⟩ := by
        rw [h1, h2]
        ext <;> simp [lucas] <;> ring
      calc (⟨2, 0⟩ : Zsqrtd 5) * ⟨1, 1⟩ ^ (m + 1) + ⟨4, 0⟩ * ⟨1, 1⟩ ^ m +
            (⟨2, 0⟩ * ⟨1, -1⟩ ^ (m + 1) + ⟨4, 0⟩ * ⟨1, -1⟩ ^ m)
          = ⟨2, 0⟩ * (⟨1, 1⟩ ^ (m + 1) + ⟨1, -1⟩ ^ (m + 1)) +
            ⟨4, 0⟩ * (⟨1, 1⟩ ^ m + ⟨1, -1⟩ ^ m) := by ring
        _ = ⟨2 ^ (m + 2) * lucas (m + 2), 0⟩ := hcomb

lemma lucas_double (m : ℕ) : lucas (2 * m) = lucas m ^ 2 - 2 * (-1 : ℤ) ^ m := by
  have hprod : ((⟨1, 1⟩ : Zsqrtd 5) * (⟨1, -1⟩ : Zsqrtd 5)) ^ m = ⟨(-4) ^ m, 0⟩ := by
    have hmul : (⟨1, 1⟩ : Zsqrtd 5) * (⟨1, -1⟩ : Zsqrtd 5) = ⟨-4, 0⟩ := by ext <;> norm_num
    rw [hmul]
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, ih]
      ext <;> simp [pow_succ]
  have h1 := binet_pow_add m
  have h2 := binet_pow_add (2 * m)
  have hsq : ((⟨1, 1⟩ : Zsqrtd 5) ^ m + (⟨1, -1⟩ : Zsqrtd 5) ^ m) ^ 2 =
      ((⟨1, 1⟩ : Zsqrtd 5) ^ (2 * m) + (⟨1, -1⟩ : Zsqrtd 5) ^ (2 * m)) +
      ⟨2, 0⟩ * ((⟨1, 1⟩ : Zsqrtd 5) * (⟨1, -1⟩ : Zsqrtd 5)) ^ m := by
    have ha : (⟨1, 1⟩ : Zsqrtd 5) ^ (2 * m) = ((⟨1, 1⟩ : Zsqrtd 5) ^ m) ^ 2 := by ring
    have hb : (⟨1, -1⟩ : Zsqrtd 5) ^ (2 * m) = ((⟨1, -1⟩ : Zsqrtd 5) ^ m) ^ 2 := by ring
    rw [ha, hb, mul_pow]
    have h2' : (⟨2, 0⟩ : Zsqrtd 5) = (2 : Zsqrtd 5) := by ext <;> simp
    rw [h2']
    ring
  rw [h1, h2, hprod] at hsq
  have hre := congrArg Zsqrtd.re hsq
  simp only [pow_two, Zsqrtd.re_mul, Zsqrtd.re_add, mul_zero, add_zero] at hre
  have h4 : (2 ^ m : ℤ) * (2 ^ m : ℤ) = 2 ^ (2 * m) := by ring
  have h4m : (-4 : ℤ) ^ m = 2 ^ (2 * m) * (-1 : ℤ) ^ m := by
    calc (-4 : ℤ) ^ m = (4 * (-1) : ℤ) ^ m := by ring
      _ = 4 ^ m * (-1 : ℤ) ^ m := mul_pow 4 (-1) m
      _ = 2 ^ (2 * m) * (-1 : ℤ) ^ m := by
        congr 1
        rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hlin : (2 ^ (2 * m) : ℤ) * (lucas m ^ 2 - 2 * (-1 : ℤ) ^ m) =
      (2 ^ (2 * m) : ℤ) * lucas (2 * m) := by
    rw [h4m] at hre
    have hmul : (2 ^ m * lucas m) * (2 ^ m * lucas m) = (2 ^ (2 * m) : ℤ) * lucas m ^ 2 := by
      calc (2 ^ m * lucas m) * (2 ^ m * lucas m)
          = ((2 ^ m : ℤ) * (2 ^ m : ℤ)) * lucas m ^ 2 := by ring
        _ = (2 ^ (2 * m) : ℤ) * lucas m ^ 2 := by rw [h4]
    linarith [hre, hmul]
  have hpos : (2 ^ (2 * m) : ℤ) ≠ 0 := by positivity
  exact (mul_left_cancel₀ hpos hlin).symm

lemma zsqrtd_pow_prime_mod (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (c : ℤ) :
    ((⟨1, c⟩ : Zsqrtd 5) ^ p).re ≡ 1 [ZMOD (p : ℤ)] ∧
    ((⟨1, c⟩ : Zsqrtd 5) ^ p).im ≡ c * 5 ^ ((p - 1) / 2) [ZMOD (p : ℤ)] := by
  have hsplit : (⟨1, c⟩ : Zsqrtd 5) = (⟨1, 0⟩ : Zsqrtd 5) + (⟨0, c⟩ : Zsqrtd 5) := by
    ext <;> simp
  rw [hsplit, add_pow]
  have hterm : ∀ j ∈ Finset.range (p + 1),
      ((⟨1, 0⟩ : Zsqrtd 5) ^ j * (⟨0, c⟩ : Zsqrtd 5) ^ (p - j) * (p.choose j : Zsqrtd 5)).re ≡
        (if j = p then (1 : ℤ) else 0) [ZMOD (p : ℤ)] ∧
      ((⟨1, 0⟩ : Zsqrtd 5) ^ j * (⟨0, c⟩ : Zsqrtd 5) ^ (p - j) * (p.choose j : Zsqrtd 5)).im ≡
        (if j = 0 then c * 5 ^ ((p - 1) / 2) else 0) [ZMOD (p : ℤ)] := by
    intro j hj
    have hjle : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow_im : ∀ m : ℕ, (⟨0, c⟩ : Zsqrtd 5) ^ (2 * m + 1) = ⟨0, c ^ (2 * m + 1) * 5 ^ m⟩ := by
      intro m
      induction m with
      | zero => ext <;> simp
      | succ k ih =>
        have hstep : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
        rw [hstep, pow_add, ih]
        have hsq : (⟨0, c⟩ : Zsqrtd 5) ^ 2 = ⟨5 * c ^ 2, 0⟩ := by
          rw [pow_two]; ext <;> simp <;> ring
        rw [hsq]
        ext <;> simp <;> ring
    by_cases hj0 : j = 0
    · subst hj0
      have hp_ne0 : (0 : ℕ) ≠ p := hp.ne_zero.symm
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        if_neg hp_ne0, if_true]
      have hp_eq : p = 2 * ((p - 1) / 2) + 1 := by omega
      rw [hp_eq, hpow_im]
      constructor
      · exact Int.ModEq.refl 0
      · simp only [← hp_eq]
        have : Fact p.Prime := ⟨hp⟩
        have hferm : (c : ZMod p) ^ p = (c : ZMod p) := ZMod.pow_card (c : ZMod p)
        have hcp : c ^ p ≡ c [ZMOD (p : ℤ)] := by
          rw [← ZMod.intCast_eq_intCast_iff]
          simp [hferm]
        exact hcp.mul_right (5 ^ ((p - 1) / 2))
    · by_cases hjp : j = p
      · rw [hjp]
        have hp_ne0 : p ≠ 0 := hp.ne_zero
        simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, if_true,
          if_neg hp_ne0]
        have h1p : (⟨1, 0⟩ : Zsqrtd 5) ^ p = ⟨1, 0⟩ := by
          change (1 : Zsqrtd 5) ^ p = 1
          exact one_pow p
        rw [h1p]
        exact ⟨Int.ModEq.refl 1, Int.ModEq.refl 0⟩
      · have hjlt : j < p := lt_of_le_of_ne hjle hjp
        have hdvd_nat : p ∣ p.choose j := hp.dvd_choose_self hj0 hjlt
        have hdvd : (p : ℤ) ∣ (p.choose j : ℤ) := Int.ofNat_dvd.mpr hdvd_nat
        simp only [if_neg hjp, if_neg hj0]
        constructor
        · simp only [Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, mul_zero, add_zero]
          exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hdvd _)
        · simp only [Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, mul_zero, zero_add]
          exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hdvd _)
  have hsum_re : (∑ j ∈ Finset.range (p + 1),
      (⟨1, 0⟩ : Zsqrtd 5) ^ j * (⟨0, c⟩ : Zsqrtd 5) ^ (p - j) * (p.choose j : Zsqrtd 5)).re =
      ∑ j ∈ Finset.range (p + 1),
      ((⟨1, 0⟩ : Zsqrtd 5) ^ j * (⟨0, c⟩ : Zsqrtd 5) ^ (p - j) * (p.choose j : Zsqrtd 5)).re := by
    have hlin : ∀ (s : Finset ℕ) (f : ℕ → Zsqrtd 5), (∑ j ∈ s, f j).re = ∑ j ∈ s, (f j).re := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    exact hlin _ _
  have hsum_im : (∑ j ∈ Finset.range (p + 1),
      (⟨1, 0⟩ : Zsqrtd 5) ^ j * (⟨0, c⟩ : Zsqrtd 5) ^ (p - j) * (p.choose j : Zsqrtd 5)).im =
      ∑ j ∈ Finset.range (p + 1),
      ((⟨1, 0⟩ : Zsqrtd 5) ^ j * (⟨0, c⟩ : Zsqrtd 5) ^ (p - j) * (p.choose j : Zsqrtd 5)).im := by
    have hlin : ∀ (s : Finset ℕ) (f : ℕ → Zsqrtd 5), (∑ j ∈ s, f j).im = ∑ j ∈ s, (f j).im := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    exact hlin _ _
  rw [hsum_re, hsum_im]
  have hmod_sum : ∀ (f g : ℕ → ℤ), (∀ j ∈ Finset.range (p + 1), f j ≡ g j [ZMOD (p : ℤ)]) →
      (∑ j ∈ Finset.range (p + 1), f j) ≡ (∑ j ∈ Finset.range (p + 1), g j) [ZMOD (p : ℤ)] := by
    intro f g hfg
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_sum, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hfg j hj)
  constructor
  · have h := hmod_sum _ _ (fun j hj => (hterm j hj).1)
    have hsum1 : (∑ j ∈ Finset.range (p + 1), if j = p then (1 : ℤ) else 0) = 1 := by
      simp
    rwa [hsum1] at h
  · have h := hmod_sum _ _ (fun j hj => (hterm j hj).2)
    have hsum2 : (∑ j ∈ Finset.range (p + 1), if j = 0 then c * 5 ^ ((p - 1) / 2) else 0) =
        c * 5 ^ ((p - 1) / 2) := by
      simp
    rwa [hsum2] at h

lemma legendre_five_neg_one (p : ℕ) (hp : p.Prime) (hmod : p % 20 = 3 ∨ p % 20 = 7) :
    (5 : ℤ) ^ ((p - 1) / 2) ≡ -1 [ZMOD (p : ℤ)] := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp5 : p ≠ 5 := by omega
  have hp2 : p ≠ 2 := by omega
  have hleg : legendreSym p 5 = -1 := by
    have hqr := legendreSym.quadratic_reciprocity' hp2 (by decide : (5 : ℕ) ≠ 2)
    have h5mod : legendreSym 5 (p : ℤ) = -1 := by
      have hp5m : p % 5 = 2 ∨ p % 5 = 3 := by omega
      rcases hp5m with h5 | h5
      · rw [legendreSym.mod 5 (p : ℤ)]
        have : (p : ℤ) % (5 : ℕ) = 2 := by omega
        rw [this, legendreSym.eq_neg_one_iff]
        rintro ⟨r, hr⟩
        have h := congrArg ZMod.val hr
        change (2 : ZMod 5).val = (r * r).val at h
        rw [ZMod.val_mul] at h
        have hv : (2 : ZMod 5).val = 2 := rfl
        have hr5 : r.val < 5 := r.val_lt
        rw [hv] at h
        set rv := r.val
        interval_cases rv <;> omega
      · rw [legendreSym.mod 5 (p : ℤ)]
        have : (p : ℤ) % (5 : ℕ) = 3 := by omega
        rw [this, legendreSym.eq_neg_one_iff]
        rintro ⟨r, hr⟩
        have h := congrArg ZMod.val hr
        change (3 : ZMod 5).val = (r * r).val at h
        rw [ZMod.val_mul] at h
        have hv : (3 : ZMod 5).val = 3 := rfl
        have hr5 : r.val < 5 := r.val_lt
        rw [hv] at h
        set rv := r.val
        interval_cases rv <;> omega
    have hsign : (-1 : ℤ) ^ (p / 2 * (5 / 2)) = 1 := by
      have : p / 2 * (5 / 2) = 2 * (p / 2) := by omega
      rw [this, pow_mul]; norm_num
    rw [hsign, one_mul] at hqr
    change legendreSym p (5 : ℕ) = -1
    rw [← hqr]
    exact h5mod
  have heuler := legendreSym.eq_pow p (5 : ℤ)
  have hdiv : p / 2 = (p - 1) / 2 := by omega
  rw [hleg, hdiv] at heuler
  rw [← ZMod.intCast_eq_intCast_iff]
  simpa using heuler.symm

lemma lucas_p_add_one (p : ℕ) (hp : p.Prime) (hmod : p % 20 = 3 ∨ p % 20 = 7) :
    lucas (p + 1) ≡ -2 [ZMOD (p : ℤ)] := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := by omega
  have h5 := legendre_five_neg_one p hp hmod
  have ha := zsqrtd_pow_prime_mod p hp hodd 1
  have hb := zsqrtd_pow_prime_mod p hp hodd (-1)
  have hre_a : ((⟨1, 1⟩ : Zsqrtd 5) ^ (p + 1)).re ≡ -4 [ZMOD (p : ℤ)] := by
    rw [pow_succ, Zsqrtd.re_mul]
    have h1 : ((⟨1, 1⟩ : Zsqrtd 5) ^ p).re * 1 ≡ 1 * 1 [ZMOD (p : ℤ)] := ha.1.mul_right 1
    have h2 : 5 * ((⟨1, 1⟩ : Zsqrtd 5) ^ p).im * 1 ≡ 5 * (1 * (-1)) * 1 [ZMOD (p : ℤ)] := by
      have him : ((⟨1, 1⟩ : Zsqrtd 5) ^ p).im ≡ 1 * (-1) [ZMOD (p : ℤ)] :=
        ha.2.trans (h5.mul_left 1)
      exact (him.mul_left 5).mul_right 1
    simpa [mul_assoc] using h1.add h2
  have hre_b : ((⟨1, -1⟩ : Zsqrtd 5) ^ (p + 1)).re ≡ -4 [ZMOD (p : ℤ)] := by
    rw [pow_succ, Zsqrtd.re_mul]
    have h1 : ((⟨1, -1⟩ : Zsqrtd 5) ^ p).re * 1 ≡ 1 * 1 [ZMOD (p : ℤ)] := hb.1.mul_right 1
    have h2 : 5 * ((⟨1, -1⟩ : Zsqrtd 5) ^ p).im * (-1) ≡ 5 * ((-1) * (-1)) * (-1) [ZMOD (p : ℤ)] := by
      have him : ((⟨1, -1⟩ : Zsqrtd 5) ^ p).im ≡ (-1) * (-1) [ZMOD (p : ℤ)] :=
        hb.2.trans (h5.mul_left (-1))
      exact (him.mul_left 5).mul_right (-1)
    simpa [mul_assoc] using h1.add h2
  have hbin := congrArg Zsqrtd.re (binet_pow_add (p + 1))
  simp only [Zsqrtd.re_add] at hbin
  have hsum : (2 : ℤ) ^ (p + 1) * lucas (p + 1) ≡ -8 [ZMOD (p : ℤ)] := by
    rw [← hbin]
    simpa using hre_a.add hre_b
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp hdvd)
    omega
  have h2pow : (2 : ZMod p) ^ (p + 1) = 4 := by
    have hf : (2 : ZMod p) ^ p = (2 : ZMod p) := ZMod.pow_card _
    calc (2 : ZMod p) ^ (p + 1)
        = (2 : ZMod p) ^ p * (2 : ZMod p) := pow_succ _ p
      _ = (2 : ZMod p) * (2 : ZMod p) := by rw [hf]
      _ = 4 := by norm_num
  rw [← ZMod.intCast_eq_intCast_iff] at hsum ⊢
  push_cast at hsum ⊢
  rw [h2pow] at hsum
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = (2 : ZMod p) * (2 : ZMod p) := by norm_num
    rw [this]
    exact mul_ne_zero h2ne h2ne
  have hlin : (4 : ZMod p) * (lucas (p + 1) : ZMod p) = (4 : ZMod p) * (-2 : ZMod p) := by
    linear_combination hsum
  exact mul_left_cancel₀ h4ne hlin

lemma lucas_k_sq (p : ℕ) (hp : p.Prime) (hmod : p % 20 = 3 ∨ p % 20 = 7) :
    ((lucas ((p + 1) / 4) : ℤ) : ZMod p) ^ 2 = (((-2 : ℤ) ^ ((p + 1) / 4) : ℤ) : ZMod p) ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  set k := (p + 1) / 4
  have h4k : 4 * k = p + 1 := by omega
  have h2k_sq : ((lucas (2 * k) : ℤ) : ZMod p) ^ 2 = 0 := by
    have hd := lucas_double (2 * k)
    have h4k' : 2 * (2 * k) = p + 1 := by omega
    rw [h4k'] at hd
    have hp1 := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (lucas_p_add_one p hp hmod)
    have hcast := congrArg (Int.cast (R := ZMod p)) hd
    push_cast at hcast
    have heven : (-1 : ZMod p) ^ (2 * k) = 1 := by
      rw [pow_mul]; norm_num
    rw [heven, mul_one] at hcast
    push_cast at hp1
    linear_combination hp1 - hcast
  have h2k_zero : ((lucas (2 * k) : ℤ) : ZMod p) = 0 := sq_eq_zero_iff.mp h2k_sq
  have hk_sq : ((lucas k : ℤ) : ZMod p) ^ 2 = 2 * (-1 : ZMod p) ^ k := by
    have hd := lucas_double k
    have hcast := congrArg (Int.cast (R := ZMod p)) hd
    push_cast at hcast
    rw [h2k_zero] at hcast
    linear_combination -hcast
  have htwo_leg : (2 : ZMod p) ^ ((p - 1) / 2) = (-1 : ZMod p) ^ k := by
    have hp2 : p ≠ 2 := by omega
    have h2l : legendreSym p 2 = if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
      rw [legendreSym.at_two hp2]
      have hchi : ZMod.χ₈ p = if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
        have hodd : p % 8 = 3 ∨ p % 8 = 7 := by omega
        rcases hodd with h8 | h8
        · have : (p : ZMod 8) = 3 := by
            rw [← Nat.mod_add_div p 8, h8]; push_cast
            have h8z : (8 : ZMod 8) = 0 := rfl
            rw [h8z, zero_mul, add_zero]
          simp [h8, ZMod.χ₈, this]
        · have : (p : ZMod 8) = 7 := by
            rw [← Nat.mod_add_div p 8, h8]; push_cast
            have h8z : (8 : ZMod 8) = 0 := rfl
            rw [h8z, zero_mul, add_zero]
          simp [h8, ZMod.χ₈, this]
      exact hchi
    have heuler := legendreSym.eq_pow p (2 : ℤ)
    have hdiv : p / 2 = (p - 1) / 2 := by omega
    rw [h2l, hdiv] at heuler
    have hodd8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
    rcases hodd8 with h8 | h8
    · have hkodd : k % 2 = 1 := by omega
      have hpow : (-1 : ZMod p) ^ k = -1 := by
        rw [← Nat.div_add_mod k 2, hkodd, pow_add, pow_mul]; norm_num
      rw [hpow]
      have hcond : ¬ (p % 8 = 1 ∨ p % 8 = 7) := by omega
      rw [if_neg hcond] at heuler
      simpa using heuler.symm
    · have hkeven : k % 2 = 0 := by omega
      have hpow : (-1 : ZMod p) ^ k = 1 := by
        rw [← Nat.div_add_mod k 2, hkeven, add_zero, pow_mul]; norm_num
      rw [hpow]
      have hcond : p % 8 = 1 ∨ p % 8 = 7 := Or.inr h8
      rw [if_pos hcond] at heuler
      simpa using heuler.symm
  have hrhs : (((-2 : ℤ) ^ k : ℤ) : ZMod p) ^ 2 = 2 * (-1 : ZMod p) ^ k := by
    push_cast
    have h1 : ((-2 : ZMod p) ^ k) ^ 2 = (2 : ZMod p) ^ (2 * k) := by
      rw [← pow_mul, mul_comm k 2, pow_mul]
      have hsq : (-2 : ZMod p) ^ 2 = (2 : ZMod p) ^ 2 := by ring
      rw [hsq, ← pow_mul]
    have h2 : 2 * k = (p - 1) / 2 + 1 := by omega
    rw [h1, h2, pow_succ, htwo_leg, mul_comm]
  rw [hk_sq, hrhs]

lemma neg_two_pow_k_isSquare (p : ℕ) (hp : p.Prime) (hmod : p % 20 = 3 ∨ p % 20 = 7) :
    IsSquare (((-2 : ℤ) ^ ((p + 1) / 4) : ℤ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  set k := (p + 1) / 4
  have hodd8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
  rcases hodd8 with h8 | h8
  · -- p ≡ 3 (mod 8): (-2/p) = (-1/p)*(2/p) = (-1)*(-1) = 1, so -2 is a square mod p
    have hp2 : p ≠ 2 := by omega
    have hleg : legendreSym p (-2 : ℤ) = 1 := by
      rw [show (-2 : ℤ) = (-1) * 2 by norm_num, legendreSym.mul, legendreSym.at_neg_one hp2,
        legendreSym.at_two hp2]
      have h4 : (p : ZMod 4) = 3 := by
        have : p % 4 = 3 := by omega
        rw [← Nat.mod_add_div p 4, this]; push_cast
        have h4z : (4 : ZMod 4) = 0 := rfl
        rw [h4z, zero_mul, add_zero]
      have h8' : (p : ZMod 8) = 3 := by
        rw [← Nat.mod_add_div p 8, h8]; push_cast
        have h8z : (8 : ZMod 8) = 0 := rfl
        rw [h8z, zero_mul, add_zero]
      simp [ZMod.χ₄, ZMod.χ₈, h4, h8']
    have hsq : IsSquare ((-2 : ℤ) : ZMod p) :=
      (legendreSym.eq_one_iff p (by
        intro h0
        have hdvd : (p : ℤ) ∣ -2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-2) p).mp h0
        have hdvd2 : p ∣ 2 := Int.ofNat_dvd.mp (dvd_neg.mp hdvd)
        have hle := Nat.le_of_dvd (by decide) hdvd2
        omega)).mp hleg
    obtain ⟨r, hr⟩ := hsq
    refine ⟨r ^ k, ?_⟩
    push_cast
    rw [show (-2 : ZMod p) = r * r from by simpa using hr, mul_pow]
  · -- p ≡ 7 (mod 8): k is even, so (-2)^k = ((-2)^(k/2))^2
    have hkeven : 2 * (k / 2) = k := by omega
    refine ⟨((-2 : ZMod p) ^ (k / 2)), ?_⟩
    push_cast
    rw [← pow_add, show k / 2 + k / 2 = k by omega]

theorem main : H1 → H2 → type_of% @OMA.S_mse_453864.main := by
  intro h1 h2 p hp hmod x y hxy
  have : Fact p.Prime := ⟨hp⟩
  set k := (p + 1) / 4
  have hsq_eq := lucas_k_sq p hp hmod
  have hsign : ((lucas k : ℤ) : ZMod p) = (((-2 : ℤ) ^ k : ℤ) : ZMod p) ∨
      ((lucas k : ℤ) : ZMod p) = -((((-2 : ℤ) ^ k : ℤ) : ZMod p)) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq
  have hrhs_sq : IsSquare (((-2 : ℤ) ^ k : ℤ) : ZMod p) := neg_two_pow_k_isSquare p hp hmod
  have hneg1_nsq : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  have hrhs_ne : (((-2 : ℤ) ^ k : ℤ) : ZMod p) ≠ 0 := by
    push_cast
    apply pow_ne_zero
    intro h0
    have hdvd : (p : ℤ) ∣ -2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-2) p).mp (by simpa using h0)
    have hdvd2 : p ∣ 2 := Int.ofNat_dvd.mp (dvd_neg.mp hdvd)
    have hle := Nat.le_of_dvd (by decide) hdvd2
    omega
  have hneg_rhs_nsq : ¬ IsSquare (-((((-2 : ℤ) ^ k : ℤ) : ZMod p))) := by
    intro hns
    obtain ⟨a, ha⟩ := hrhs_sq
    obtain ⟨b, hb⟩ := hns
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at ha
      exact hrhs_ne ha
    apply hneg1_nsq
    refine ⟨b / a, ?_⟩
    have : (b / a) * (b / a) = (b * b) / (a * a) := by ring
    rw [this, ← hb, ← ha, neg_div, div_self hrhs_ne]
  have hchar : IsSquare ((lucas k : ℤ) : ZMod p) ↔
      (y ≡ ((p : ℤ) - 1) / 2 [ZMOD 8] ∨ y ≡ -(((p : ℤ) - 1) / 2) [ZMOD 8]) := by
    have hp8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
    rcases hp8 with h8 | h8
    · exact h1 p hp hmod h8 x y hxy
    · exact h2 p hp hmod h8 x y hxy
  split_ifs with hc
  · have hlsq : IsSquare ((lucas k : ℤ) : ZMod p) := hchar.mpr hc
    rw [← ZMod.intCast_eq_intCast_iff]
    rcases hsign with hpos | hneg
    · exact hpos
    · rw [hneg] at hlsq
      exact absurd hlsq hneg_rhs_nsq
  · have hlnsq : ¬ IsSquare ((lucas k : ℤ) : ZMod p) := fun h => hc (hchar.mp h)
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rcases hsign with hpos | hneg
    · rw [hpos] at hlnsq
      exact absurd hrhs_sq hlnsq
    · simpa using hneg

end OMA.R_mse_453864_R1
