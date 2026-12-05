import OMAReductions.R_SierpinskiNumber_selfridge_conjecture_R1

-- Reduction SierpinskiNumber.selfridge_conjecture.R1.H3.R1
-- of step SierpinskiNumber.selfridge_conjecture.R1.H3
-- Credit: @galkatz373

/-!
# Proth's theorem (1878) and forced mod-4 exponent classification for SierpinskiNumber.selfridge_conjecture.R1.H3

We prove Proth's primality theorem unconditionally and classify the five remaining Seventeen-or-Bust
candidates `k ∈ {21181, 22699, 24737, 55459, 67607}` by their forced mod-4 exponent classes:
1. **Proth's theorem (`proth_prime`):** for any odd `k ≥ 1` and `n ≥ 1` with `k < 2 ^ n` (in
   particular `17 ≤ n` covers all `k ≤ 67607`), if there exists `a : ℕ` with
   `(k * 2 ^ n + 1) ∣ a ^ (k * 2 ^ (n - 1)) + 1`, then `k * 2 ^ n + 1` is prime (proved via
   `orderOf (a : ZMod p)` for `p = (k * 2 ^ n + 1).minFac`, forcing `2 ^ n ∣ p - 1`, hence
   `2 ^ n < p` and `k * 2 ^ n + 1 < p ^ 2`).
2. **Mod-4 exponent forcing (from mod-3 and mod-5 covering obstructions):**
   - `H1` (`k = 21181`, `21181 ≡ 1 mod 3`, `21181 ≡ 1 mod 5`): Proth witness with `17 ≤ n` and `n % 4 = 0`.
   - `H2` (`k ∈ {22699, 55459}`, `k ≡ 1 mod 3`, `k ≡ 4 mod 5`): Proth witness with `17 ≤ n` and `n % 4 = 2`.
   - `H3` (`k ∈ {24737, 67607}`, `k ≡ 2 mod 3`, `k ≡ 2 mod 5`): Proth witness with `17 ≤ n` and `n % 4 = 3`.
-/

namespace OMA.R_SierpinskiNumber_selfridge_conjecture_R1_H3_R1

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
    have h2 : 1 ≤ 2 ^ n := one_le_pow₀ (by decide)
    have h3 : N ≤ (k + 1) * 2 ^ n := by
      dsimp only [N]; nlinarith only [h2]
    have h4 : (k + 1) * 2 ^ n ≤ (2 ^ n) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_right _ h1
    have hne : N ≠ (2 ^ n) ^ 2 := by
      intro heq
      have h2div : 2 ∣ N := by
        rw [heq, sq]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      have h2m : N % 2 = 0 := Nat.mod_eq_zero_of_dvd h2div
      have h2pow : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
      have h2mul : (k * 2 ^ n) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2pow k)
      omega
    omega
  have hp2_gt : (2 ^ n) ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hp_gt (by decide)
  omega

/-- Seventeen-or-Bust candidate `k = 21181` (forced `n % 4 = 0`): Proth witness with `17 ≤ n`. -/
def H1 : Prop :=
  ∃ n a : ℕ, 17 ≤ n ∧ n % 4 = 0 ∧ (21181 * 2 ^ n + 1) ∣ a ^ (21181 * 2 ^ (n - 1)) + 1

/-- Seventeen-or-Bust candidates `k ∈ {22699, 55459}` (forced `n % 4 = 2`): Proth witness with `17 ≤ n`. -/
def H2 : Prop :=
  ∀ k ∈ ({22699, 55459} : Finset ℕ),
    ∃ n a : ℕ, 17 ≤ n ∧ n % 4 = 2 ∧ (k * 2 ^ n + 1) ∣ a ^ (k * 2 ^ (n - 1)) + 1

/-- Seventeen-or-Bust candidates `k ∈ {24737, 67607}` (forced `n % 4 = 3`): Proth witness with `17 ≤ n`. -/
def H3 : Prop :=
  ∀ k ∈ ({24737, 67607} : Finset ℕ),
    ∃ n a : ℕ, 17 ≤ n ∧ n % 4 = 3 ∧ (k * 2 ^ n + 1) ∣ a ^ (k * 2 ^ (n - 1)) + 1

theorem main : H1 → H2 → H3 → OMA.R_SierpinskiNumber_selfridge_conjecture_R1.H3 := by
  intro h1 h2 h3 k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨n, a, hn17, _, hdvd⟩ := h1
    have hlt : 21181 < 2 ^ n :=
      lt_of_lt_of_le (by decide : 21181 < 2 ^ 17) (Nat.pow_le_pow_right (by decide) hn17)
    exact ⟨n, proth_prime (by decide) (by omega) hlt hdvd⟩
  · obtain ⟨n, a, hn17, _, hdvd⟩ := h2 22699 (by simp)
    have hlt : 22699 < 2 ^ n :=
      lt_of_lt_of_le (by decide : 22699 < 2 ^ 17) (Nat.pow_le_pow_right (by decide) hn17)
    exact ⟨n, proth_prime (by decide) (by omega) hlt hdvd⟩
  · obtain ⟨n, a, hn17, _, hdvd⟩ := h3 24737 (by simp)
    have hlt : 24737 < 2 ^ n :=
      lt_of_lt_of_le (by decide : 24737 < 2 ^ 17) (Nat.pow_le_pow_right (by decide) hn17)
    exact ⟨n, proth_prime (by decide) (by omega) hlt hdvd⟩
  · obtain ⟨n, a, hn17, _, hdvd⟩ := h2 55459 (by simp)
    have hlt : 55459 < 2 ^ n :=
      lt_of_lt_of_le (by decide : 55459 < 2 ^ 17) (Nat.pow_le_pow_right (by decide) hn17)
    exact ⟨n, proth_prime (by decide) (by omega) hlt hdvd⟩
  · obtain ⟨n, a, hn17, _, hdvd⟩ := h3 67607 (by simp)
    have hlt : 67607 < 2 ^ n :=
      lt_of_lt_of_le (by decide : 67607 < 2 ^ 17) (Nat.pow_le_pow_right (by decide) hn17)
    exact ⟨n, proth_prime (by decide) (by omega) hlt hdvd⟩

end OMA.R_SierpinskiNumber_selfridge_conjecture_R1_H3_R1
