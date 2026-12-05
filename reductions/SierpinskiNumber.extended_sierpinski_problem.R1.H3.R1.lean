import OMAReductions.R_SierpinskiNumber_extended_sierpinski_problem_R1

-- Reduction SierpinskiNumber.extended_sierpinski_problem.R1.H3.R1
-- of step SierpinskiNumber.extended_sierpinski_problem.R1.H3
-- Credit: @galkatz373

/-!
# Proth's theorem (1878) and mod-6 arithmetic classification for `SierpinskiNumber.extended_sierpinski_problem.R1.H3`

We prove two unconditional structural theorems and split odd `k ∈ (78557, 271129)` by `k % 6`:
1. **Proth's theorem (`proth_prime`):** for any `1 ≤ k`, `1 ≤ n` with `k < 2 ^ n`, if
   `(k * 2 ^ n + 1) ∣ a ^ (k * 2 ^ (n - 1)) + 1` for some `a`, then `k * 2 ^ n + 1` is prime.
   Since every `k < 271129 < 2 ^ 19` and every `t ≥ 16` gives `72 * t + r ≥ 1152 ≥ 19`, Proth's
   theorem applies unconditionally to every witness with `16 ≤ t`.
2. **Mod-3 forced residue parity (`even_of_coprime_mod3_eq_one`, `odd_of_coprime_mod3_eq_two`):**
   because `3 ∣ 2 ^ 72 - 1`, every admissible residue `r` (satisfying
   `(k * 2 ^ r + 1).Coprime (2 ^ 72 - 1)`) is forced to be even when `k % 3 = 1` and odd when
   `k % 3 = 2`.
3. **Three-way mod-6 classification:**
   - `H1`: `k % 6 = 1`, Proth witness with `16 ≤ t` and `Even r`;
   - `H2`: `k % 6 = 5`, Proth witness with `16 ≤ t` and `Odd r`;
   - `H3`: `k % 6 = 3` (`3 ∣ k`, no mod-3 obstruction), Proth witness with `16 ≤ t`.
-/

namespace OMA.R_SierpinskiNumber_extended_sierpinski_problem_R1_H3_R1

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

private theorem two_pow_mod_three_of_even {r : ℕ} (hr : Even r) : 2 ^ r % 3 = 1 := by
  obtain ⟨m, rfl⟩ := hr
  rw [← two_mul, pow_mul]
  have : (2 ^ 2) % 3 = 1 := by decide
  rw [Nat.pow_mod, this, one_pow]
  decide

private theorem two_pow_mod_three_of_odd {r : ℕ} (hr : Odd r) : 2 ^ r % 3 = 2 := by
  obtain ⟨m, rfl⟩ := hr
  rw [pow_succ, Nat.mul_mod, two_pow_mod_three_of_even ⟨m, by omega⟩]

private theorem even_of_coprime_mod3_eq_one {k r : ℕ} (hk : k % 3 = 1)
    (hcop : (k * 2 ^ r + 1).Coprime (2 ^ 72 - 1)) : Even r := by
  rcases Nat.even_or_odd r with he | ho
  · exact he
  · exfalso
    have h3_dvd_lhs : 3 ∣ k * 2 ^ r + 1 := by
      have hmod : (k * 2 ^ r + 1) % 3 = 0 := by
        rw [Nat.add_mod, Nat.mul_mod, hk, two_pow_mod_three_of_odd ho]
      exact Nat.dvd_of_mod_eq_zero hmod
    have h3_dvd_rhs : 3 ∣ 2 ^ 72 - 1 := by decide
    have h3_dvd_gcd : 3 ∣ Nat.gcd (k * 2 ^ r + 1) (2 ^ 72 - 1) := Nat.dvd_gcd h3_dvd_lhs h3_dvd_rhs
    rw [hcop.gcd_eq_one] at h3_dvd_gcd
    exact absurd (Nat.le_of_dvd (by decide) h3_dvd_gcd) (by decide)

private theorem odd_of_coprime_mod3_eq_two {k r : ℕ} (hk : k % 3 = 2)
    (hcop : (k * 2 ^ r + 1).Coprime (2 ^ 72 - 1)) : Odd r := by
  rcases Nat.even_or_odd r with he | ho
  · exfalso
    have h3_dvd_lhs : 3 ∣ k * 2 ^ r + 1 := by
      have hmod : (k * 2 ^ r + 1) % 3 = 0 := by
        rw [Nat.add_mod, Nat.mul_mod, hk, two_pow_mod_three_of_even he]
      exact Nat.dvd_of_mod_eq_zero hmod
    have h3_dvd_rhs : 3 ∣ 2 ^ 72 - 1 := by decide
    have h3_dvd_gcd : 3 ∣ Nat.gcd (k * 2 ^ r + 1) (2 ^ 72 - 1) := Nat.dvd_gcd h3_dvd_lhs h3_dvd_rhs
    rw [hcop.gcd_eq_one] at h3_dvd_gcd
    exact absurd (Nat.le_of_dvd (by decide) h3_dvd_gcd) (by decide)
  · exact ho

/-- Proth witnesses for `k % 6 = 1` in `(78557, 271129)` (restricted to even residues mod 72). -/
def H1 : Prop :=
  ∀ k : ℕ, 78557 < k → k < 271129 → k % 6 = 1 →
    let residues := (List.range 72).filter fun r => r % 2 = 0 ∧ (k * 2 ^ r + 1).Coprime (2 ^ 72 - 1)
    2 ≤ residues.length → (∀ n ≤ 1200, (k * 2 ^ n + 1).Composite) →
      ∃ r ∈ residues, ∃ t ≥ 16, ∃ a : ℕ,
        k * 2 ^ (72 * t + r) + 1 ∣ a ^ (k * 2 ^ (72 * t + r - 1)) + 1

/-- Proth witnesses for `k % 6 = 5` in `(78557, 271129)` (restricted to odd residues mod 72). -/
def H2 : Prop :=
  ∀ k : ℕ, 78557 < k → k < 271129 → k % 6 = 5 →
    let residues := (List.range 72).filter fun r => r % 2 = 1 ∧ (k * 2 ^ r + 1).Coprime (2 ^ 72 - 1)
    2 ≤ residues.length → (∀ n ≤ 1200, (k * 2 ^ n + 1).Composite) →
      ∃ r ∈ residues, ∃ t ≥ 16, ∃ a : ℕ,
        k * 2 ^ (72 * t + r) + 1 ∣ a ^ (k * 2 ^ (72 * t + r - 1)) + 1

/-- Proth witnesses for `k % 6 = 3` in `(78557, 271129)` (`3 ∣ k`, no mod-3 obstruction). -/
def H3 : Prop :=
  ∀ k : ℕ, 78557 < k → k < 271129 → k % 6 = 3 →
    let residues := (List.range 72).filter fun r => (k * 2 ^ r + 1).Coprime (2 ^ 72 - 1)
    2 ≤ residues.length → (∀ n ≤ 1200, (k * 2 ^ n + 1).Composite) →
      ∃ r ∈ residues, ∃ t ≥ 16, ∃ a : ℕ,
        k * 2 ^ (72 * t + r) + 1 ∣ a ^ (k * 2 ^ (72 * t + r - 1)) + 1

theorem main : H1 → H2 → H3 → OMA.R_SierpinskiNumber_extended_sierpinski_problem_R1.H3 := by
  intro h1 h2 h3 k hodd hlo hhi
  dsimp only
  intro hlen hcomp
  have hk_lt_pow : ∀ r t : ℕ, 16 ≤ t → k < 2 ^ (72 * t + r) := fun r t ht =>
    calc k < 2 ^ 19 := by omega
      _ ≤ 2 ^ (72 * t + r) := Nat.pow_le_pow_right (by decide) (by omega)
  have hmod2 : k % 2 = 1 := by omega
  have hmod6 : k % 6 = 1 ∨ k % 6 = 3 ∨ k % 6 = 5 := by omega
  rcases hmod6 with h6 | h6 | h6
  · have hfilt : ((List.range 72).filter fun r => (k * 2 ^ r + 1).Coprime (2 ^ 72 - 1)) =
        ((List.range 72).filter fun r => r % 2 = 0 ∧ (k * 2 ^ r + 1).Coprime (2 ^ 72 - 1)) := by
      refine List.filter_congr fun r _ => ?_
      simp only [decide_eq_decide]
      constructor
      · intro hcop
        have he := even_of_coprime_mod3_eq_one (by omega) hcop
        exact ⟨Nat.even_iff.mp he, hcop⟩
      · exact fun h => h.2
    have hlen' : 2 ≤ ((List.range 72).filter fun r =>
        r % 2 = 0 ∧ (k * 2 ^ r + 1).Coprime (2 ^ 72 - 1)).length := by
      rw [← hfilt]; exact hlen
    obtain ⟨r, hr, t, ht, a, hdvd⟩ := h1 k hlo hhi h6 hlen' hcomp
    exact ⟨r, by rw [hfilt]; exact hr, t, proth_prime (by omega) (by omega) (hk_lt_pow r t ht) hdvd⟩
  · obtain ⟨r, hr, t, ht, a, hdvd⟩ := h3 k hlo hhi h6 hlen hcomp
    exact ⟨r, hr, t, proth_prime (by omega) (by omega) (hk_lt_pow r t ht) hdvd⟩
  · have hfilt : ((List.range 72).filter fun r => (k * 2 ^ r + 1).Coprime (2 ^ 72 - 1)) =
        ((List.range 72).filter fun r => r % 2 = 1 ∧ (k * 2 ^ r + 1).Coprime (2 ^ 72 - 1)) := by
      refine List.filter_congr fun r _ => ?_
      simp only [decide_eq_decide]
      constructor
      · intro hcop
        have ho := odd_of_coprime_mod3_eq_two (by omega) hcop
        exact ⟨Nat.odd_iff.mp ho, hcop⟩
      · exact fun h => h.2
    have hlen' : 2 ≤ ((List.range 72).filter fun r =>
        r % 2 = 1 ∧ (k * 2 ^ r + 1).Coprime (2 ^ 72 - 1)).length := by
      rw [← hfilt]; exact hlen
    obtain ⟨r, hr, t, ht, a, hdvd⟩ := h2 k hlo hhi h6 hlen' hcomp
    exact ⟨r, by rw [hfilt]; exact hr, t, proth_prime (by omega) (by omega) (hk_lt_pow r t ht) hdvd⟩

end OMA.R_SierpinskiNumber_extended_sierpinski_problem_R1_H3_R1
