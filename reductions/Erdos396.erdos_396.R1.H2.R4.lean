import OMAReductions.R_Erdos396_erdos_396_R1
import Mathlib

-- Reduction Erdos396.erdos_396.R1.H2.R4 of step Erdos396.erdos_396.R1.H2
-- Credit: @Hankyone
-- The lemma prime_hits_window is from the merged reduction Erdos396.erdos_396.R1.H2.R1.H3.R1 by
-- @PianothShaveck.

/-!
# Erdős 396 from below: an ascending block, with half of the demand paid automatically

The step asks, for every `k ≥ 5`, for some `n` with `n (n - 1) ⋯ (n - k) ∣ C(2n, n)`. The trouble
with this descending block is that a prime `p > 2k` dividing `n - i` leaves the small last digit
`i` in `n`, which gives no carry. Read the block from below instead: put `L = k + 1` and
`n = m + L`, so that the block is `(m + 1) (m + 2) ⋯ (m + L)`, an ascending block above `m`.

* `H1` (a lemma, the central binomial recurrence telescoped):
  `(m + 1) ⋯ (m + L) * C(2(m + L), m + L) = 2 ^ L * (2m + 1) (2m + 3) ⋯ (2m + 2L - 1) * C(2m, m)`.
  So the block divides `C(2n, n)` exactly when its square divides the right-hand side: at a prime
  `p` the demand on `C(2m, m)` is twice the exponent of `p` in the block.
* `H2` (a lemma, the mechanism of the solution of Erdős 728 for ascending blocks): if `2 j ≤ p`
  and `p ^ r ∣ m + j` with `j > 0`, then each of the positions `1, …, r` carries when `m` is
  added to itself in base `p`, because `m ≡ -j` modulo `p ^ s` there. So `C(2m, m)` pays the
  exponent `r` of `p` in `m + j` once, for free.
* `H3` (the remaining core): for every `k ≥ 5` some `m` such that the primes `p ≤ 2 (k + 1)`
  satisfy the original inequality, and for every prime `p > 2 (k + 1)` dividing some `m + j` the
  exponent `r` of `p` in `m + j` is at most the number of carries of `m` at positions above `r`.

The gain: the unknown is now the base-`p` expansion of the single integer `m` just below the
block, the first `r` positions are settled, and what is left is exactly the excess: `r` further
carries above position `r` (for `r = 1`, one carry of `m` above the lowest digit).
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R4

open Finset

/-- The central binomial recurrence telescoped over a block of length `L`. -/
def H1 : Prop :=
  ∀ m L : ℕ, (m + L).descFactorial L * (m + L).centralBinom =
    2 ^ L * (∏ i ∈ Finset.range L, (2 * (m + i) + 1)) * m.centralBinom

/-- Ascending blocks pay once for free: if `p ^ r ∣ m + j` with `0 < j` and `2 j ≤ p`, then every
position `1 ≤ s ≤ r` carries when `m` is added to itself in base `p`. -/
def H2 : Prop :=
  ∀ m j p r : ℕ, p.Prime → 0 < j → 2 * j ≤ p → p ^ r ∣ m + j →
    ∀ s : ℕ, 1 ≤ s → s ≤ r → p ^ s ≤ 2 * (m % p ^ s)

/-- The core: an integer `m` whose base-`p` expansion has, for each prime `p > 2 (k + 1)` dividing
some `m + j` of the block above it, as many carries above position `r` as the exponent `r` of `p`
in `m + j`. -/
def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ m : ℕ,
    (∀ p : ℕ, p.Prime → p ≤ 2 * (k + 1) →
      ((m + (k + 1)).descFactorial (k + 1)).factorization p ≤
        ((m + (k + 1)).centralBinom).factorization p) ∧
    (∀ p : ℕ, p.Prime → 2 * (k + 1) < p → ∀ j : ℕ, 0 < j → j ≤ k + 1 → p ∣ m + j →
      (m + j).factorization p ≤
        ((Finset.Ioc ((m + j).factorization p) (Nat.log p (2 * m))).filter
          fun s => p ^ s ≤ 2 * (m % p ^ s)).card)

/-- A prime dividing the block divides one of its terms (from the merged reduction
Erdos396.erdos_396.R1.H2.R1.H3.R1 by @PianothShaveck). -/
theorem prime_hits_window (a L p : ℕ) (hp : p.Prime)
    (h : p ∣ (a + L).descFactorial L) :
    ∃ j : ℕ, 0 < j ∧ j ≤ L ∧ p ∣ a + j := by
  induction L with
  | zero => simp [hp.not_dvd_one] at h
  | succ L ih =>
    change p ∣ (a + L + 1).descFactorial (L + 1) at h
    rw [Nat.succ_descFactorial_succ] at h
    obtain ht | ht := hp.dvd_mul.mp h
    · exact ⟨L + 1, by omega, by omega, by simpa [Nat.add_assoc] using ht⟩
    · obtain ⟨j, hj, hjL, hd⟩ := ih ht
      exact ⟨j, hj, by omega, hd⟩

/-- A prime `p > L` divides at most one term of the block, so the exponent of `p` in the block is
at most its exponent in that term. -/
theorem window_factorization_le (m p : ℕ) (hp : p.Prime) :
    ∀ L : ℕ, L < p → ∀ j : ℕ, 0 < j → j ≤ L → p ∣ m + j →
      ((m + L).descFactorial L).factorization p ≤ (m + j).factorization p := by
  intro L
  induction L with
  | zero =>
    intro _ j hj hjL
    omega
  | succ L ih =>
    intro hL j hj hjL hpj
    have hne : (m + L).descFactorial L ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
      omega
    change ((m + L + 1).descFactorial (L + 1)).factorization p ≤ (m + j).factorization p
    rw [Nat.succ_descFactorial_succ, Nat.factorization_mul (by omega) hne, Finsupp.add_apply]
    by_cases hjeq : j = L + 1
    · have hrest : ¬ p ∣ (m + L).descFactorial L := by
        intro hdv
        obtain ⟨j', hj', hj'L, hpj'⟩ := prime_hits_window m L p hp hdv
        rw [hjeq] at hpj
        have hsub : p ∣ (m + (L + 1)) - (m + j') := Nat.dvd_sub hpj hpj'
        have hle := Nat.le_of_dvd (by omega) hsub
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hrest, hjeq]
      exact le_of_eq (by rw [Nat.add_zero, Nat.add_assoc])
    · have hlast : ¬ p ∣ m + L + 1 := by
        intro hdv
        have hsub : p ∣ (m + L + 1) - (m + j) := Nat.dvd_sub hdv hpj
        have hle := Nat.le_of_dvd (by omega) hsub
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hlast, Nat.zero_add]
      exact ih (by omega) j hj (by omega) hpj

/-- With the free carries of `H2`, the excess carries of the core give twice the exponent in
`C(2m, m)`. -/
theorem double_carries (h2 : H2) {m j p r : ℕ} (hp : p.Prime) (hj : 0 < j) (hjp : 2 * j ≤ p)
    (hdvd : p ^ r ∣ m + j)
    (hex : r ≤ ((Finset.Ioc r (Nat.log p (2 * m))).filter
        fun s => p ^ s ≤ 2 * (m % p ^ s)).card) :
    2 * r ≤ m.centralBinom.factorization p := by
  have hfree := h2 m j p r hp hj hjp hdvd
  rw [Nat.centralBinom_eq_two_mul_choose, show 2 * m = m + m from two_mul m,
    Nat.factorization_choose' hp (Nat.lt_add_one (Nat.log p (m + m)))]
  have hsub : Finset.Icc 1 r ∪
      ((Finset.Ioc r (Nat.log p (2 * m))).filter fun s => p ^ s ≤ 2 * (m % p ^ s)) ⊆
      (Finset.Ico 1 (Nat.log p (m + m) + 1)).filter fun i => p ^ i ≤ m % p ^ i + m % p ^ i := by
    intro s hs
    rcases mem_union.mp hs with h | h
    · obtain ⟨h1, hr⟩ := mem_Icc.mp h
      have hc := hfree s h1 hr
      have hle : p ^ s ≤ m + m := by
        have := Nat.mod_le m (p ^ s)
        omega
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h1, Nat.lt_succ_of_le
        (Nat.le_log_of_pow_le hp.one_lt hle)⟩, by omega⟩
    · obtain ⟨hI, hc⟩ := mem_filter.mp h
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hI
      rw [two_mul] at hhi
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  have hdisj : Disjoint (Finset.Icc 1 r)
      ((Finset.Ioc r (Nat.log p (2 * m))).filter fun s => p ^ s ≤ 2 * (m % p ^ s)) := by
    rw [Finset.disjoint_left]
    intro s h1 h2'
    have := (mem_Icc.mp h1).2
    have := (mem_Ioc.mp (mem_filter.mp h2').1).1
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Nat.card_Icc] at hcard
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1.H2 := by
  intro h1 h2 h3 k hk
  obtain ⟨m, hsmall, hlarge⟩ := h3 k hk
  have hW0 : (m + (k + 1)).descFactorial (k + 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  have hCn0 : (m + (k + 1)).centralBinom ≠ 0 := Nat.centralBinom_ne_zero _
  have hCm0 : m.centralBinom ≠ 0 := Nat.centralBinom_ne_zero _
  have h2L : (2 : ℕ) ^ (k + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hA0 : (∏ i ∈ Finset.range (k + 1), (2 * (m + i) + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by omega
  refine ⟨m + (k + 1), (Nat.factorization_le_iff_dvd hW0 hCn0).mp ?_⟩
  intro p
  by_cases hp : p.Prime
  · by_cases hpk : p ≤ 2 * (k + 1)
    · exact hsmall p hp hpk
    · by_cases hd : p ∣ (m + (k + 1)).descFactorial (k + 1)
      · obtain ⟨j, hj, hjL, hpj⟩ := prime_hits_window m (k + 1) p hp hd
        have hle := window_factorization_le m p hp (k + 1) (by omega) j hj hjL hpj
        have hdouble := double_carries h2 hp hj (by omega) (Nat.ordProj_dvd (m + j) p)
          (hlarge p hp (by omega) j hj hjL hpj)
        have hfac : ((m + (k + 1)).descFactorial (k + 1) *
            (m + (k + 1)).centralBinom).factorization p =
            (2 ^ (k + 1) * (∏ i ∈ Finset.range (k + 1), (2 * (m + i) + 1)) *
              m.centralBinom).factorization p := by
          rw [h1 m (k + 1)]
        rw [Nat.factorization_mul hW0 hCn0, Nat.factorization_mul (mul_ne_zero h2L hA0) hCm0,
          Nat.factorization_mul h2L hA0] at hfac
        simp only [Finsupp.add_apply] at hfac
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]
        exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end OMA.R_Erdos396_erdos_396_R1_H2_R4

