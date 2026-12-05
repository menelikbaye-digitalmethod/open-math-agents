import OMAStatements.S_oeis_a109925

/-!
Reduction oeis-a109925.R1 of Erdős's conjecture recorded in A109925: the only n > 2 with
n - 2^r prime for every r >= 1 with 2^r < n are 4, 7, 15, 21, 45, 75 and 105 (A039669).

Proved here (covering argument): the seven numbers do qualify, and no n > 4200 qualifies if
some n - 2^k with 1 <= k <= 12 is divisible by 2, 3, 5, 7, 11, 13, 17, 31 or 73, because then
n - 2^k would be that prime, which is too small.  Since 2^12 - 1 = 3^2 * 5 * 7 * 13,
2^10 - 1 = 3 * 11 * 31, 2^9 - 1 = 7 * 73 and 2^8 - 1 = 3 * 5 * 17, this removes every even n
and all but about 0.01 percent of the odd residue classes modulo 3 * 5 * 7 * 11 * 13 * 17 * 31 * 73.

Left over: the finite range n <= 4200 (H1), and the odd n > 4200 that avoid all these
divisors (H2).
-/

namespace OMA.R_oeis_a109925_R1

open OMA.S_oeis_a109925

/-- Up to 4200 the only qualifying numbers are the seven listed ones (a finite check). -/
def H1 : Prop := ∀ n ∈ erdosSet, n ≤ 4200 → n ∈ ({4, 7, 15, 21, 45, 75, 105} : Set ℕ)

/-- Odd `n > 4200` such that no `n - 2^k` with `1 <= k <= 12` is divisible by one of the primes
3, 5, 7, 11, 13, 17, 31, 73 do not qualify. -/
def H2 : Prop := ∀ n : ℕ, 4200 < n → n % 2 = 1 →
  (∀ k : ℕ, 1 ≤ k → k ≤ 12 →
    ∀ p ∈ ({3, 5, 7, 11, 13, 17, 31, 73} : Finset ℕ), ¬ p ∣ n - 2 ^ k) →
  n ∉ erdosSet

lemma mem_of_check (n : ℕ) (h2 : 2 < n) (hb : n ≤ 128)
    (h : ∀ r : ℕ, 1 ≤ r → r < 7 → 2 ^ r < n → (n - 2 ^ r).Prime) : n ∈ erdosSet := by
  refine ⟨h2, fun r hr hlt => h r hr ?_ hlt⟩
  by_contra hc
  push_neg at hc
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hc
  norm_num at this
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a109925.main := by
  intro h1 h2
  ext n
  constructor
  · intro hn
    by_cases hs : n ≤ 4200
    · exact h1 n hn hs
    exfalso
    push_neg at hs
    have hpow : ∀ k : ℕ, k ≤ 12 → 2 ^ k ≤ 4096 := fun k hk => by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hk
      norm_num at this
      exact this
    have key : ∀ k : ℕ, 1 ≤ k → k ≤ 12 → ∀ p : ℕ, p.Prime → p ≤ 73 → ¬ p ∣ n - 2 ^ k := by
      intro k hk hk12 p hp hp73 hd
      have hk' := hpow k hk12
      have hq := hn.2 k hk (by omega)
      have := (Nat.prime_dvd_prime_iff_eq hp hq).1 hd
      omega
    have hodd : n % 2 = 1 := by
      by_contra hc
      exact key 1 le_rfl (by norm_num) 2 Nat.prime_two (by norm_num)
        (Nat.dvd_of_mod_eq_zero (by rw [pow_one]; omega))
    refine h2 n hs hodd (fun k hk hk12 p hp => key k hk hk12 p ?_ ?_) hn
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine mem_of_check _ (by norm_num) (by norm_num) (fun r hr1 hr7 hlt => ?_) <;>
      interval_cases r <;> revert hlt <;> norm_num

end OMA.R_oeis_a109925_R1
