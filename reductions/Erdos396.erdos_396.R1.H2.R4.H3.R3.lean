import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4

-- Reduction Erdos396.erdos_396.R1.H2.R4.H3.R3 of step Erdos396.erdos_396.R1.H2.R4.H3
-- Credit: @bennybuoy

/-!
# Splitting the core into small primes and large primes

Put `L = k + 1` and look for the block just below a multiple `t` of `(2L)!`, that is
`m = t - (L + 1)`, so that the block `m + 1, ..., m + L` is `t - L, ..., t - 1`.

* `H1` (small primes, a digit computation): if `(2L)! ∣ t` then for every prime `p ≤ 2L` the
  block `(t - 1) ⋯ (t - L)` has the same `p`-adic valuation as `L!`, while `t - 1 ≡ -1` modulo
  `p ^ v_p((2L)!)` produces at least `v_p((2L)!) ≥ v_p(L!)` carries in `(t - 1) + (t - 1)`.
* `H2` (large primes, the core): some multiple `t` of `(2L)!` such that each of the `L` numbers
  `t - 1, ..., t - L` is divisible by its central binomial coefficient at all primes `p > 2L`.
  This is strictly weaker than asking for `L` consecutive integers dividing their own central
  binomial coefficients, and it no longer mentions carries of an auxiliary integer.

The glue: a carry of `N = m + j` at a position above `v_p(N)` survives subtracting `j` when
`2 j < p` (the gap between `2 (N mod p^s)` and `p^s` is a positive multiple of `p`), and all
carries of `N` lie above `v_p(N)`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R3

/-- Small primes are paid automatically just below a multiple of `(2L)!`. -/
def H1 : Prop :=
  ∀ L t : ℕ, 0 < L → L < t → (2 * L).factorial ∣ t →
    ∀ p : ℕ, p.Prime → p ≤ 2 * L →
      ((t - 1).descFactorial L).factorization p ≤ (t - 1).centralBinom.factorization p

/-- Large primes: the `L` integers just below some multiple of `(2L)!` divide their central
binomial coefficients at every prime `p > 2L`. -/
def H2 : Prop :=
  ∀ L : ℕ, 6 ≤ L → ∃ t : ℕ, (2 * L).factorial ∣ t ∧ L < t ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ L → ∀ p : ℕ, p.Prime → 2 * L < p →
      (t - i).factorization p ≤ (t - i).centralBinom.factorization p

theorem carry_sub_shift {m j p s : ℕ} (hp : p.Prime) (hj : 2 * j < p)
    (hd : p ∣ m + j) (hs : 0 < s) (hc : p ^ s ≤ 2 * ((m + j) % p ^ s)) :
    p ^ s ≤ 2 * (m % p ^ s) := by
  let q := p ^ s
  let u := (m + j) % q
  have hq : 0 < q := pow_pos hp.pos _
  have hpq : p ∣ q := dvd_pow_self _ hs.ne'
  have hpu : p ∣ u := (Nat.dvd_mod_iff hpq).2 hd
  have hqu : q ≤ 2 * u := hc
  by_cases hj0 : j = 0
  · simpa [hj0] using hc
  have hodd : Odd q := (hp.odd_of_ne_two (by omega)).pow
  obtain ⟨z, hz⟩ := hodd
  have hgap : p ∣ 2 * u - q := Nat.dvd_sub (dvd_mul_of_dvd_right hpu 2) hpq
  have hmargin := Nat.le_of_dvd (by omega : 0 < 2 * u - q) hgap
  have huj : j ≤ u := by omega
  have hrepr : m = (u - j) + q * ((m + j) / q) := by
    have h := Nat.mod_add_div (m + j) q
    change u + q * ((m + j) / q) = m + j at h
    omega
  have hmod : m % q = u - j := by
    conv_lhs => rw [hrepr]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ hq)
  change q ≤ 2 * (m % q)
  omega

theorem excess_of_val_le {m j p : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hjp : 2 * j < p) (hd : p ∣ m + j)
    (hval : (m + j).factorization p ≤ (m + j).centralBinom.factorization p) :
    (m + j).factorization p ≤
      ((Finset.Ioc ((m + j).factorization p) (Nat.log p (2 * m))).filter
        fun s => p ^ s ≤ 2 * (m % p ^ s)).card := by
  let N := m + j
  have hN : N ≠ 0 := by dsimp [N]; omega
  change N.factorization p ≤ N.centralBinom.factorization p at hval
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_add_one (Nat.log p (N + N)))] at hval
  apply hval.trans
  apply Finset.card_le_card
  intro s hs
  obtain ⟨hI, hc⟩ := Finset.mem_filter.mp hs
  have hspos := (Finset.mem_Ico.mp hI).1
  have he : N.factorization p < s := by
    by_contra! hle
    have hz := Nat.mod_eq_zero_of_dvd ((hp.pow_dvd_iff_le_factorization hN).2 hle)
    rw [hz] at hc
    have := pow_pos hp.pos s
    omega
  have hc' := carry_sub_shift hp hjp hd hspos (by simpa [two_mul, N] using hc)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Ioc.mpr ⟨he, Nat.le_log_of_pow_le hp.one_lt ?_⟩, hc'⟩
  exact hc'.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R4.H3 := by
  intro hsmall hlarge k hk
  obtain ⟨t, hD, hLt, ht⟩ := hlarge (k + 1) (by omega)
  refine ⟨t - (k + 1 + 1), ?_, ?_⟩
  · intro p hp hpk
    have h := hsmall (k + 1) t (by omega) hLt hD p hp hpk
    rwa [show t - (k + 1 + 1) + (k + 1) = t - 1 by omega]
  · intro p hp hpL j hj hjL hd
    apply excess_of_val_le hp hj (by omega) hd
    have h := ht (k + 1 + 1 - j) (by omega) (by omega) p hp hpL
    rwa [show t - (k + 1 + 1 - j) = t - (k + 1 + 1) + j by omega] at h

end OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R3
