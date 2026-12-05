import OMAReductions.R_OeisA261876_conjecture_1_R1

-- Reduction OeisA261876.conjecture_1.R1.H2.R1 of the open core of Sun's conjecture (i) in A261876.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
Scaling every coordinate of a witness by k multiplies x^2 + y^2 + z^2 + w^2 by k^2 and
(5 x^2 + 7 y^2 + 9 z^2) y z by k^4, keeps z > 0, and keeps the product a square. So
a m > 0 implies a (k^2 m) > 0. If n is 7 mod 8 and k^2 divides n with k ≥ 2, then k is odd,
k^2 is 1 mod 8, and m = n / k^2 is again 7 mod 8 and smaller. Strong induction therefore
reduces the open core to squarefree n congruent to 7 mod 8, which splits into the primes (H1)
and the squarefree composites (H2).
-/

namespace OMA.R_OeisA261876_conjecture_1_R1_H2_R1

open OeisA261876 OMA.R_OeisA261876_conjecture_1_R1

/-- Conjecture (i) for every prime congruent to 7 modulo 8. -/
def H1 : Prop :=
  ∀ n : ℕ, n.Prime → n % 8 = 7 → 0 < a n

/-- Conjecture (i) for every squarefree composite congruent to 7 modulo 8. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 8 = 7 → ¬ n.Prime → (∀ k : ℕ, 2 ≤ k → ¬ k ^ 2 ∣ n) → 0 < a n

lemma scale {m k : ℕ} (hk : 0 < k) (h : 0 < a m) : 0 < a (k ^ 2 * m) := by
  obtain ⟨x, y, z, w, heq, hz, r, hr⟩ := rep_of_pos h
  apply pos_of_rep (x := k * x) (y := k * y) (z := k * z) (w := k * w)
  · rw [← heq]
    ring
  · exact Nat.mul_pos hk hz
  · refine ⟨k ^ 2 * r, ?_⟩
    calc
      (5 * (k * x) ^ 2 + 7 * (k * y) ^ 2 + 9 * (k * z) ^ 2) * (k * y) * (k * z)
          = k ^ 4 * ((5 * x ^ 2 + 7 * y ^ 2 + 9 * z ^ 2) * y * z) := by ring
      _ = k ^ 2 * r * (k ^ 2 * r) := by rw [hr]; ring

theorem main : H1 → H2 → OMA.R_OeisA261876_conjecture_1_R1.H2 := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hs : ∃ k : ℕ, 2 ≤ k ∧ k ^ 2 ∣ n
    · obtain ⟨k, hk, m, rfl⟩ := hs
      have hk2 : k % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one k with h | h
        · exfalso
          have h0 : (k ^ 2 * m) % 2 = 0 := by simp [Nat.mul_mod, Nat.pow_mod, h]
          omega
        · exact h
      have hk8 : k ^ 2 % 8 = 1 := by
        have : k % 8 = 1 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 7 := by omega
        rcases this with h | h | h | h <;> simp [Nat.pow_mod, h]
      have hm8 : m % 8 = 7 := by
        rw [Nat.mul_mod, hk8, one_mul, Nat.mod_mod] at hn
        exact hn
      have hm : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · omega
        · exact h
      have hk4 : 4 ≤ k ^ 2 := by nlinarith
      have hlt : m < k ^ 2 * m := by nlinarith
      exact scale (by omega) (ih m hlt hm8)
    · simp only [not_exists, not_and] at hs
      by_cases hp : n.Prime
      · exact h1 n hp hn
      · exact h2 n hn hp (fun k hk hd => absurd hd (hs k hk))

end OMA.R_OeisA261876_conjecture_1_R1_H2_R1
