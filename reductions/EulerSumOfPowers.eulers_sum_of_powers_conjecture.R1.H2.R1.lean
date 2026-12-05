import OMAReductions.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1

-- Reduction EulerSumOfPowers.eulers_sum_of_powers_conjecture.R1.H2.R1
-- of step EulerSumOfPowers.eulers_sum_of_powers_conjecture.R1.H2
-- Credit: @galkatz373

/-!
# Prime-exponent (`p ≥ 5`), pairwise-coprime normalization, and First-Case vs. Second-Case split of Fermat's Last Theorem for EulerSumOfPowers.eulers_sum_of_powers_conjecture.R1.H2

For every exponent `k > 5` with `¬ 3 ∣ k` and `¬ 4 ∣ k`, and any positive `a : Fin 2 → ℕ`, `b : ℕ`
with `(a 0) ^ k + (a 1) ^ k = b ^ k`:
1. **Odd prime factor `p ≥ 5` dividing `k`:** writing `m = if Even k then k / 2 else k`, since
   `¬ 4 ∣ k` and `¬ 3 ∣ k` and `6 ≤ k`, we prove `Odd m`, `¬ 3 ∣ m`, `5 ≤ m`, and hence
   `p := m.minFac` is a prime `≥ 5` dividing `k`.
2. **Pairwise-coprime normalization & parity forcing:** setting `q = k / p`, `x₀ = (a 0) ^ q`,
   `y₀ = (a 1) ^ q`, `z₀ = b ^ q`, and dividing out `g = x₀.gcd y₀` (using `g ^ p ∣ z₀ ^ p → g ∣ z₀`)
   produces positive integers `x, y, z` with `x ^ p + y ^ p = z ^ p`, `x < z`, `y < z`,
   pairwise coprime (`x.Coprime y`, `x.Coprime z`, `y.Coprime z`), and `2 ∣ x * y * z` (since two
   odd numbers sum to an even number).
3. **Classical Sophie Germain Case I vs. Case II split:**
   - `H1` (**First Case of FLT**): `p ∤ x ∧ p ∤ y ∧ p ∤ z`.
   - `H2` (**Second Case of FLT**): `p ∣ x ∨ p ∣ y ∨ p ∣ z`.
-/

namespace OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1

private theorem exists_prime_ge_five_dvd {k : ℕ} (hk : 5 < k) (h3 : ¬ 3 ∣ k) (h4 : ¬ 4 ∣ k) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ k := by
  let m := if k % 2 = 0 then k / 2 else k
  have hm_dvd : m ∣ k := by
    dsimp only [m]
    split_ifs with h2
    · exact ⟨2, by omega⟩
    · exact dvd_refl k
  have hm_odd : m % 2 = 1 := by
    dsimp only [m]
    split_ifs with h2
    · have : k % 4 ≠ 0 := fun h => h4 (Nat.dvd_iff_mod_eq_zero.mpr h)
      omega
    · omega
  have hm_not3 : ¬ 3 ∣ m := fun h => h3 (h.trans hm_dvd)
  have hm5 : 5 ≤ m := by
    have hm_ge3 : 3 ≤ m := by
      dsimp only [m]; split_ifs with h2 <;> omega
    have hne3 : m ≠ 3 := fun h => hm_not3 (by rw [h])
    omega
  refine ⟨m.minFac, Nat.minFac_prime (by omega), ?_, (Nat.minFac_dvd m).trans hm_dvd⟩
  have hp := Nat.minFac_prime (by omega : m ≠ 1)
  have hne2 : m.minFac ≠ 2 := fun h => by
    have := Nat.mod_eq_zero_of_dvd (h ▸ Nat.minFac_dvd m); omega
  have hne3 : m.minFac ≠ 3 := fun h => hm_not3 (h ▸ Nat.minFac_dvd m)
  have hne4 : m.minFac ≠ 4 := fun h => absurd (h ▸ hp) (by decide)
  have hge2 := hp.two_le
  omega

private theorem dvd_of_pow_dvd_pow {g z p : ℕ} (hp : 0 < p) (h : g ^ p ∣ z ^ p) : g ∣ z :=
  (Nat.pow_dvd_pow_iff hp.ne').mp h

private theorem two_dvd_mul_of_pow_add {x y z p : ℕ} (_hp : 1 ≤ p) (heq : x ^ p + y ^ p = z ^ p) :
    2 ∣ x * y * z := by
  rw [Nat.dvd_iff_mod_eq_zero]
  by_cases hx : x % 2 = 0
  · exact Nat.mod_eq_zero_of_dvd
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_iff_mod_eq_zero.mpr hx) y) z)
  by_cases hy : y % 2 = 0
  · exact Nat.mod_eq_zero_of_dvd
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_iff_mod_eq_zero.mpr hy) x) z)
  have hxp : x ^ p % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr (by omega)).pow)
  have hyp : y ^ p % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr (by omega)).pow)
  have hzp : z ^ p % 2 = 0 := by omega
  have hz : z % 2 = 0 := by
    by_contra hzo
    have := Nat.odd_iff.mp ((Nat.odd_iff.mpr (by omega) : Odd z).pow (n := p))
    omega
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Nat.dvd_iff_mod_eq_zero.mpr hz) (x * y))

/-- First Case of Fermat's Last Theorem for odd primes `p ≥ 5`: no pairwise-coprime positive
solution to `x ^ p + y ^ p = z ^ p` with `p ∤ x`, `p ∤ y`, and `p ∤ z`. -/
def H1 : Prop :=
  ∀ p x y z : ℕ, p.Prime → 5 ≤ p → 0 < x → 0 < y → 0 < z →
    x < z → y < z → x.Coprime y → x.Coprime z → y.Coprime z →
    2 ∣ x * y * z → ¬ p ∣ x → ¬ p ∣ y → ¬ p ∣ z →
    x ^ p + y ^ p ≠ z ^ p

/-- Second Case of Fermat's Last Theorem for odd primes `p ≥ 5`: no pairwise-coprime positive
solution to `x ^ p + y ^ p = z ^ p` with `p ∣ x ∨ p ∣ y ∨ p ∣ z`. -/
def H2 : Prop :=
  ∀ p x y z : ℕ, p.Prime → 5 ≤ p → 0 < x → 0 < y → 0 < z →
    x < z → y < z → x.Coprime y → x.Coprime z → y.Coprime z →
    2 ∣ x * y * z → (p ∣ x ∨ p ∣ y ∨ p ∣ z) →
    x ^ p + y ^ p ≠ z ^ p

theorem main : H1 → H2 → OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1.H2 := by
  intro hCase1 hCase2 k b hk h3 h4 a ha hsum
  rw [Fin.sum_univ_two] at hsum
  obtain ⟨p, hp, hp5, q, hkq⟩ := exists_prime_ge_five_dvd hk h3 h4
  set x₀ := a 0 ^ q
  set y₀ := a 1 ^ q
  set z₀ := b ^ q
  have hx₀ : 0 < x₀ := pow_pos (ha 0) q
  have hy₀ : 0 < y₀ := pow_pos (ha 1) q
  have heq₀ : x₀ ^ p + y₀ ^ p = z₀ ^ p := by
    dsimp only [x₀, y₀, z₀]
    rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm q p, ← hkq]
    exact hsum
  set g := x₀.gcd y₀
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y₀ hx₀
  have hgx : g ∣ x₀ := Nat.gcd_dvd_left x₀ y₀
  have hgy : g ∣ y₀ := Nat.gcd_dvd_right x₀ y₀
  have hgz : g ∣ z₀ := by
    apply dvd_of_pow_dvd_pow (by omega : 0 < p)
    rw [← heq₀]
    exact dvd_add (pow_dvd_pow_of_dvd hgx p) (pow_dvd_pow_of_dvd hgy p)
  set x := x₀ / g
  set y := y₀ / g
  set z := z₀ / g
  have hx_pos : 0 < x := Nat.div_pos (Nat.le_of_dvd hx₀ hgx) hg_pos
  have hy_pos : 0 < y := Nat.div_pos (Nat.le_of_dvd hy₀ hgy) hg_pos
  have heq : x ^ p + y ^ p = z ^ p := by
    have hmul : g ^ p * (x ^ p + y ^ p) = g ^ p * z ^ p := by
      rw [mul_add, ← mul_pow, ← mul_pow, ← mul_pow,
          Nat.mul_div_cancel' hgx, Nat.mul_div_cancel' hgy, Nat.mul_div_cancel' hgz]
      exact heq₀
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos p) hmul
  have hz_pos : 0 < z := by
    by_contra h0
    have hz0 : z = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz0, zero_pow (by omega)] at heq
    have := pow_pos hx_pos p
    omega
  have hxz : x < z := by
    have : x ^ p < z ^ p := by have := pow_pos hy_pos p; omega
    exact (Nat.pow_lt_pow_iff_left (by omega : p ≠ 0)).mp this
  have hyz : y < z := by
    have : y ^ p < z ^ p := by have := pow_pos hx_pos p; omega
    exact (Nat.pow_lt_pow_iff_left (by omega : p ≠ 0)).mp this
  have hcop_xy : x.Coprime y := Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop_xz : x.Coprime z := by
    refine Nat.coprime_of_dvd' fun r hr hrx hrz => ?_
    have hryp : r ∣ y ^ p := by
      have h1 : r ∣ z ^ p := dvd_trans hrz (dvd_pow_self z (by omega))
      have h2 : r ∣ x ^ p := dvd_trans hrx (dvd_pow_self x (by omega))
      have hsub : z ^ p - x ^ p = y ^ p := by omega
      rw [← hsub]
      exact Nat.dvd_sub h1 h2
    have hry : r ∣ y := hr.dvd_of_dvd_pow hryp
    exact absurd (Nat.le_of_dvd (by decide) (hcop_xy.gcd_eq_one ▸ Nat.dvd_gcd hrx hry))
      (by have := hr.two_le; omega)
  have hcop_yz : y.Coprime z := by
    refine Nat.coprime_of_dvd' fun r hr hry hrz => ?_
    have hrxp : r ∣ x ^ p := by
      have h1 : r ∣ z ^ p := dvd_trans hrz (dvd_pow_self z (by omega))
      have h2 : r ∣ y ^ p := dvd_trans hry (dvd_pow_self y (by omega))
      have hsub : z ^ p - y ^ p = x ^ p := by omega
      rw [← hsub]
      exact Nat.dvd_sub h1 h2
    have hrx : r ∣ x := hr.dvd_of_dvd_pow hrxp
    exact absurd (Nat.le_of_dvd (by decide) (hcop_xy.gcd_eq_one ▸ Nat.dvd_gcd hrx hry))
      (by have := hr.two_le; omega)
  have h2mul : 2 ∣ x * y * z := two_dvd_mul_of_pow_add (by omega) heq
  by_cases hdiv : p ∣ x ∨ p ∣ y ∨ p ∣ z
  · exact hCase2 p x y z hp hp5 hx_pos hy_pos hz_pos hxz hyz hcop_xy hcop_xz hcop_yz h2mul hdiv heq
  · push Not at hdiv
    exact hCase1 p x y z hp hp5 hx_pos hy_pos hz_pos hxz hyz hcop_xy hcop_xz hcop_yz
      h2mul hdiv.1 hdiv.2.1 hdiv.2.2 heq

end OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1
