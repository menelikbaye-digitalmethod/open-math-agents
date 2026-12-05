import OMAReductions.R_SierpinskiNumber_extended_sierpinski_problem_R1

-- Reduction SierpinskiNumber.extended_sierpinski_problem.R1.H1.R1
-- of step SierpinskiNumber.extended_sierpinski_problem.R1.H1
-- Credit: @galkatz373

/-!
# Proth's theorem (1878) and independent Proth-certificate reduction for `SierpinskiNumber.extended_sierpinski_problem.R1.H1`

We prove Proth's primality theorem unconditionally: for any `1 ≤ k`, `1 ≤ n` with `k < 2 ^ n`,
if there exists `a : ℕ` with `(k * 2 ^ n + 1) ∣ a ^ (k * 2 ^ (n - 1)) + 1`, then `k * 2 ^ n + 1`
is prime (via `orderOf (a : ZMod p)` for `p = (k * 2 ^ n + 1).minFac`, forcing `2 ^ n ∣ p - 1`,
hence `2 ^ n < p` and `k * 2 ^ n + 1 < p ^ 2`).

Since every singleton Extended Sierpiński candidate `(k, r) ∈ {(22699, 46), (79309, 38), (156511, 48)}`
satisfies `k < 2 ^ 18 ≤ 2 ^ (72 * t + r)` for all `t : ℕ`, Proth's theorem applies unconditionally
to all `t : ℕ`, splitting `H1` into three independent Proth-witness subgoals:
- `H1`: Proth witness for `(22699, 46)`;
- `H2`: Proth witness for `(79309, 38)`;
- `H3`: Proth witness for `(156511, 48)`.
-/

namespace OMA.R_SierpinskiNumber_extended_sierpinski_problem_R1_H1_R1

private theorem proth_prime {k n a : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hlt : k < 2 ^ n)
    (hdvd : k * 2 ^ n + 1 ∣ a ^ (k * 2 ^ (n - 1)) + 1) :
    (k * 2 ^ n + 1).Prime := by
  set N := k * 2 ^ n + 1
  have hN2 : 2 ≤ N := by
    have : 2 ≤ 2 ^ n := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hn)
    have : 2 ≤ k * 2 ^ n := le_trans this (Nat.le_mul_of_pos_left _ hk)
    omega
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ N := Nat.minFac_dvd N
  have hp_ne2 : p ≠ 2 := by
    intro h2
    rw [h2] at hp_dvd
    have h2N : N % 2 = 0 := Nat.mod_eq_zero_of_dvd hp_dvd
    have h2pow : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
    have h2mul : (k * 2 ^ n) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2pow k)
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hp_dvd_pow : p ∣ a ^ (k * 2 ^ (n - 1)) + 1 := hp_dvd.trans hdvd
  have hneg1 : (a : ZMod p) ^ (k * 2 ^ (n - 1)) = -1 := by
    have h0 : ((a ^ (k * 2 ^ (n - 1)) + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd_pow
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hone : (a : ZMod p) ^ (k * 2 ^ n) = 1 := by
    have hexp : k * 2 ^ n = k * 2 ^ (n - 1) + k * 2 ^ (n - 1) := by
      have : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      rw [this]; ring
    rw [hexp, pow_add, hneg1]
    ring
  have ha_ne0 : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (mul_pos hk (pow_pos (by decide) _)).ne'] at hneg1
    exact one_ne_zero (neg_eq_zero.mp hneg1.symm)
  have hfermat : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha_ne0
  set d := orderOf (a : ZMod p)
  have hd_dvd_full : d ∣ k * 2 ^ n := orderOf_dvd_of_pow_eq_one hone
  have hd_dvd_p1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hfermat
  have hd_not_half : ¬ d ∣ k * 2 ^ (n - 1) := by
    intro hdvd_h
    have h1 : (a : ZMod p) ^ (k * 2 ^ (n - 1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_h
    rw [hneg1] at h1
    have h20 : (2 : ZMod p) = 0 := by linear_combination -h1
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    have := Nat.le_of_dvd (by decide) hp2
    have := hp.two_le
    omega
  have h2n_dvd_d : 2 ^ n ∣ d := by
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_dvd_iff] at hd_dvd_p1; have := hp.two_le; omega
    obtain ⟨u, v, hu, hv, hduv⟩ := dvd_mul.mp hd_dvd_full
    obtain ⟨e, he_le, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hv
    have he_eq : e = n := by
      by_contra hne
      have hle' : e ≤ n - 1 := by omega
      have hdiv_h : d ∣ k * 2 ^ (n - 1) := by
        rw [hduv]
        exact Nat.mul_dvd_mul hu (pow_dvd_pow 2 hle')
      exact hd_not_half hdiv_h
    rw [hduv, he_eq]
    exact dvd_mul_left (2 ^ n) u
  have h2n_dvd_p1 : 2 ^ n ∣ p - 1 := h2n_dvd_d.trans hd_dvd_p1
  have hp_gt : 2 ^ n < p := by
    have := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p - 1) h2n_dvd_p1
    omega
  by_contra hnotp
  have hsq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnotp
  have hN_lt : N < (2 ^ n) ^ 2 := by
    have h1 : k + 1 ≤ 2 ^ n := by omega
    have h2 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    change k * 2 ^ n + 1 < (2 ^ n) ^ 2
    nlinarith
  have hsq_gt : (2 ^ n) ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hp_gt (by decide)
  omega

/-- Proth primality witness for the Extended Sierpiński singleton candidate `(22699, 46)`. -/
def H1 : Prop :=
  ∃ t a : ℕ, 22699 * 2 ^ (72 * t + 46) + 1 ∣ a ^ (22699 * 2 ^ (72 * t + 45)) + 1

/-- Proth primality witness for the Extended Sierpiński singleton candidate `(79309, 38)`. -/
def H2 : Prop :=
  ∃ t a : ℕ, 79309 * 2 ^ (72 * t + 38) + 1 ∣ a ^ (79309 * 2 ^ (72 * t + 37)) + 1

/-- Proth primality witness for the Extended Sierpiński singleton candidate `(156511, 48)`. -/
def H3 : Prop :=
  ∃ t a : ℕ, 156511 * 2 ^ (72 * t + 48) + 1 ∣ a ^ (156511 * 2 ^ (72 * t + 47)) + 1

theorem main : H1 → H2 → H3 → OMA.R_SierpinskiNumber_extended_sierpinski_problem_R1.H1 := by
  intro h1 h2 h3 c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · obtain ⟨t, a, hdvd⟩ := h1
    refine ⟨t, proth_prime (by decide) (by omega) ?_ (by simpa using hdvd)⟩
    calc 22699 < 2 ^ 18 := by decide
      _ ≤ 2 ^ (72 * t + 46) := Nat.pow_le_pow_right (by decide) (by omega)
  · obtain ⟨t, a, hdvd⟩ := h2
    refine ⟨t, proth_prime (by decide) (by omega) ?_ (by simpa using hdvd)⟩
    calc 79309 < 2 ^ 18 := by decide
      _ ≤ 2 ^ (72 * t + 38) := Nat.pow_le_pow_right (by decide) (by omega)
  · obtain ⟨t, a, hdvd⟩ := h3
    refine ⟨t, proth_prime (by decide) (by omega) ?_ (by simpa using hdvd)⟩
    calc 156511 < 2 ^ 18 := by decide
      _ ≤ 2 ^ (72 * t + 48) := Nat.pow_le_pow_right (by decide) (by omega)

end OMA.R_SierpinskiNumber_extended_sierpinski_problem_R1_H1_R1
