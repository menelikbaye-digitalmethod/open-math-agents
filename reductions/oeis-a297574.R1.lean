import OMAStatements.S_oeis_a297574

-- Credit: @GunungApi

namespace OMA.R_oeis_a297574_R1

open OMA.S_oeis_a297574 (u v)
open scoped Nat

private theorem lift_from_primes (w : ℕ → ℤ) (n T K : ℕ)
    (hn : 0 < n) (hT : 0 < T) (hK : 0 < K)
    (periodic : ∀ m : ℕ, m ≡ n [MOD T] → w m ≡ w n [ZMOD ((n : ℤ) ^ 2)])
    (prime_step : ∀ p : ℕ, p.Prime → p ≡ 1 [MOD K] →
      w (n * p) ≡ w n [ZMOD (p : ℤ)]) :
    Set.Infinite {m : ℕ | 0 < m ∧ w m ≡ w n [ZMOD ((m : ℤ) * n)]} := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨p, hprime, hlarge, hp⟩ :=
    Nat.exists_prime_gt_modEq_one (k := T * K) (max n b) (Nat.ne_of_gt (Nat.mul_pos hT hK))
  have hnlt : n < p := lt_of_le_of_lt (le_max_left _ _) hlarge
  have hblt : b < p := lt_of_le_of_lt (le_max_right _ _) hlarge
  have hpT : p ≡ 1 [MOD T] := hp.of_dvd (dvd_mul_right T K)
  have hpK : p ≡ 1 [MOD K] := hp.of_dvd (dvd_mul_left K T)
  have hnp : n * p ≡ n [MOD T] := by
    simpa only [Nat.mul_one] using hpT.mul_left n
  have hcop : p.Coprime (n ^ 2) :=
    ((hprime.coprime_iff_not_dvd).2 (fun hp_dvd => (not_le_of_gt hnlt) (Nat.le_of_dvd hn hp_dvd))).pow_right 2
  have hfrom_p := prime_step p hprime hpK
  have hfrom_n := periodic (n * p) hnp
  have hcop' : (p : ℤ).natAbs.Coprime (((n : ℤ) ^ 2).natAbs) := by
    simpa [Int.natAbs_pow] using hcop
  have hjoint := (Int.modEq_and_modEq_iff_modEq_mul hcop').1 ⟨hfrom_p, hfrom_n⟩
  have hmodulus : (p : ℤ) * (n : ℤ) ^ 2 = ((n * p : ℕ) : ℤ) * n := by
    push_cast
    ring
  rw [hmodulus] at hjoint
  have hpm : p ≤ n * p := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right p hn
  exact ⟨n * p, ⟨Nat.mul_pos hn hprime.pos, hjoint⟩, lt_of_lt_of_le hblt hpm⟩

/-- Both recurrence states at index n belong to the periodic part modulo n² for n ≥ 16. -/
def H1 : Prop :=
  ∀ A B : ℤ, ∀ n : ℕ, 16 ≤ n →
    ∃ T : ℕ, 0 < T ∧ ∀ m : ℕ, m ≡ n [MOD T] →
      u A B m ≡ u A B n [ZMOD ((n : ℤ) ^ 2)] ∧
      v A B m ≡ v A B n [ZMOD ((n : ℤ) ^ 2)]

/-- Multiplying the index by a prime which splits the characteristic polynomial
in a suitable progression preserves both recurrences modulo that prime. -/
def H2 : Prop :=
  ∀ A B : ℤ, A ^ 2 ≠ 4 * B →
    ∃ K : ℕ, 0 < K ∧ ∀ p : ℕ, p.Prime → p ≡ 1 [MOD K] → ∀ n : ℕ,
      u A B (n * p) ≡ u A B n [ZMOD (p : ℤ)] ∧
      v A B (n * p) ≡ v A B n [ZMOD (p : ℤ)]

/-- The indices below the uniform stabilization threshold require their own construction. -/
def H3 : Prop :=
  ∀ A B : ℤ, A ^ 2 ≠ 4 * B → ∀ n : ℕ, 0 < n → n < 16 →
    Set.Infinite {m : ℕ | 0 < m ∧ u A B m ≡ u A B n [ZMOD ((m : ℤ) * n)]} ∧
    Set.Infinite {m : ℕ | 0 < m ∧ v A B m ≡ v A B n [ZMOD ((m : ℤ) * n)]}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a297574.main := by
  intro h1 h2 h3 A B hD n hn
  by_cases hsmall : n < 16
  · exact h3 A B hD n hn hsmall
  · obtain ⟨T, hT, hperiod⟩ := h1 A B n (Nat.le_of_not_lt hsmall)
    obtain ⟨K, hK, hprime⟩ := h2 A B hD
    exact ⟨
      lift_from_primes (u A B) n T K hn hT hK
        (fun m hm => (hperiod m hm).1) (fun p hp hm => (hprime p hp hm n).1),
      lift_from_primes (v A B) n T K hn hT hK
        (fun m hm => (hperiod m hm).2) (fun p hp hm => (hprime p hp hm n).2)⟩

end OMA.R_oeis_a297574_R1
