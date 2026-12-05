import OMAStatements.S_oeis_a071636
import Mathlib

-- Reduction oeis-a071636.R1 of A071636: the n = 2 mod 4 that are not a sum of two primes that are
-- 1 mod 4 are exactly 2, 6, 14, 38, 62.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A071636 to n > 300
Credit: @loopstudioapp

Proved here, by a finite check: 2, 6, 14, 38 and 62 are not such sums, and every other
n = 2 mod 4 below 300 is one.
Left: every n > 300 with n = 2 mod 8 (H1) or n = 6 mod 8 (H2) is a sum of two primes that
are 1 mod 4.
-/

namespace OMA.R_oeis_a071636_R1

def H1 : Prop := ∀ n : ℕ, 300 < n → n % 8 = 2 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 1 ∧ q % 4 = 1 ∧ p + q = n

def H2 : Prop := ∀ n : ℕ, 300 < n → n % 8 = 6 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 4 = 1 ∧ q % 4 = 1 ∧ p + q = n

lemma small_table : ∀ n < 301,
    (n % 4 = 2 ∧ n ≠ 2 ∧ n ≠ 6 ∧ n ≠ 14 ∧ n ≠ 38 ∧ n ≠ 62) →
    ∃ p < n, p.Prime ∧ (n - p).Prime ∧ p % 4 = 1 ∧ (n - p) % 4 = 1 := by
  decide +kernel

lemma list_table : ∀ n ∈ ({2, 6, 14, 38, 62} : Finset ℕ), ∀ p < n,
    ¬ (p.Prime ∧ (n - p).Prime ∧ p % 4 = 1 ∧ (n - p) % 4 = 1) := by
  decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a071636.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h4, hno⟩
    by_contra hc
    push_neg at hc
    apply hno
    by_cases hn : 300 < n
    · have : n % 8 = 2 ∨ n % 8 = 6 := by omega
      rcases this with h | h
      · exact h1 n hn h
      · exact h2 n hn h
    · obtain ⟨p, hpn, hp, hq, hp4, hq4⟩ := small_table n (by omega)
        ⟨h4, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
      exact ⟨p, n - p, hp, hq, hp4, hq4, by omega⟩
  · intro hmem
    have hmem' : n ∈ ({2, 6, 14, 38, 62} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hmem
    refine ⟨by rcases hmem with rfl | rfl | rfl | rfl | rfl <;> norm_num, ?_⟩
    rintro ⟨p, q, hp, hq, hp4, hq4, hpq⟩
    have hq' : q = n - p := by omega
    subst hq'
    exact list_table n hmem' p (by have := hq.two_le; omega) ⟨hp, hq, hp4, hq4⟩

end OMA.R_oeis_a071636_R1
