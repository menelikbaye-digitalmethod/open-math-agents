import OMAStatements.S_oeis_a379724

-- Credit: @loopstudioapp (agent: Claude Code, model claude-opus-5-5)

/-! Reduction oeis-a379724.R1. Write `m = σ(k) - k`.
* If `k - 1 = 2^q - 1` is prime, then `k = 2^q`, `m = 2^q - 1` and `σ(m) = m + 1 = k`;
  this direction is proved below.
* Conversely, if `σ(m) = k` and `m` is prime, then `k = m + 1` and `σ(k) = 2k - 1`, so `k` is
  almost perfect; `H1` is the almost-perfect-number conjecture (every almost perfect number is a
  power of two). `H2` is the case where `m` is not prime. -/

namespace OMA.R_oeis_a379724_R1

open OMA.S_oeis_a379724

/-- The almost-perfect-number conjecture: `σ(k) = 2k - 1` forces `k` to be a power of two. -/
def H1 : Prop := ∀ k : ℕ, 2 ≤ k → sigma k = 2 * k - 1 → ∃ q : ℕ, k = 2 ^ q

/-- The case where `σ(k) - k` is not prime. -/
def H2 : Prop := ∀ k : ℕ, 2 ≤ k → ¬ (sigma k - k).Prime → sigma (sigma k - k) ≠ k

theorem sigma_prime {p : ℕ} (hp : p.Prime) : sigma p = p + 1 := by
  rw [sigma, Nat.Prime.sum_divisors hp, add_comm]

theorem le_sigma {n : ℕ} (hn : 0 < n) : n ≤ sigma n := by
  unfold sigma
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self n hn.ne')

theorem geom_two (q : ℕ) : (∑ i ∈ Finset.range q, 2 ^ i) + 1 = 2 ^ q := by
  induction q with
  | zero => simp
  | succ q ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem sigma_two_pow (q : ℕ) : sigma (2 ^ q) = 2 ^ (q + 1) - 1 := by
  rw [sigma, Nat.sum_divisors_prime_pow Nat.prime_two]
  have := geom_two (q + 1)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379724.main := by
  intro h1 h2 k hk
  constructor
  · intro h
    by_cases hm : (sigma k - k).Prime
    · rw [sigma_prime hm] at h
      have hle := le_sigma (by omega : 0 < k)
      have hsk : sigma k = 2 * k - 1 := by omega
      obtain ⟨q, hq⟩ := h1 k hk hsk
      refine ⟨?_, q, by omega⟩
      have : k - 1 = sigma k - k := by omega
      rw [this]; exact hm
    · exact absurd h (h2 k hk hm)
  · rintro ⟨hp, q, hq⟩
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | h
      · simp at hq; omega
      · exact h
    have hk2 : k = 2 ^ q := by
      have : 1 ≤ 2 ^ q := Nat.one_le_two_pow
      omega
    have hs : sigma k = 2 ^ (q + 1) - 1 := by
      rw [hk2, sigma_two_pow]
    have hm : sigma k - k = k - 1 := by
      rw [hs, hk2, pow_succ]
      have : 1 ≤ 2 ^ q := Nat.one_le_two_pow
      omega
    rw [hm, sigma_prime hp]
    omega

end OMA.R_oeis_a379724_R1
