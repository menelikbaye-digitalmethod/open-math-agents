import OMAStatements.S_oeis_a073751

-- Reduction oeis-a073751.R1 of A073751
-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a073751_R1

open ArithmeticFunction
open OMA.S_oeis_a073751

/-- Adjacent weak maximizers have a common positive parameter.
At a shared parameter the maximization can also include 1. -/
def H1 : Prop :=
  ∀ m n : ℕ, IsCA m → IsCA n → m < n →
    (∀ k, m < k → k < n → ¬ IsCA k) →
    ∃ ε : ℝ, 0 < ε ∧
      let F (k : ℕ) := (sigma 1 k : ℝ) / (k : ℝ) ^ (1 + ε)
      ∀ k : ℕ, 1 ≤ k → F k ≤ F m ∧ F k ≤ F n

/-- The prime-power maximizers of the score have adjacent exponents if they
differ. A changed exponent forces a tie in the one-prime optimization. -/
def H2 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
    (let F (k : ℕ) := (sigma 1 k : ℝ) / (k : ℝ) ^ (1 + ε)
     ∀ k : ℕ, 1 ≤ k → F k ≤ F m ∧ F k ≤ F n) →
    ∀ p : ℕ, p.Prime →
      m.factorization p ≤ n.factorization p + 1 ∧
      n.factorization p ≤ m.factorization p + 1 ∧
      (m.factorization p ≠ n.factorization p →
        ∃ a : ℕ, ((p : ℝ) ^ (1 + ε) - p) * (sigma 1 (p ^ a) : ℝ) = 1)

/-- Distinct prime coordinates have no simultaneous critical value.
This uses only the specific divisor-sum ratios at prime-power thresholds. -/
def H3 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q →
    ((p : ℝ) ^ (1 + ε) - p) * (sigma 1 (p ^ a) : ℝ) = 1 →
    ((q : ℝ) ^ (1 + ε) - q) * (sigma 1 (q ^ b) : ℝ) = 1 → False

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a073751.main := by
  intro hCommon hLocal hSeparate m n hm hn hmn hAdjacent
  obtain ⟨ε, hε, hMax⟩ := hCommon m n hm hn hmn hAdjacent
  have hm_pos : 0 < m := by have := hm.1; omega
  have hn_pos : 0 < n := by have := hn.1; omega
  have hChanged : ∃ p : ℕ, m.factorization p ≠ n.factorization p := by
    by_contra! hEq
    have he : m.factorization = n.factorization := Finsupp.ext hEq
    have he' := Nat.factorization_inj hm_pos.ne' hn_pos.ne' he
    omega
  obtain ⟨p, hp_changed⟩ := hChanged
  have hp : p.Prime := by
    by_contra hNot
    simp [Nat.factorization_eq_zero_of_not_prime _ hNot] at hp_changed
  have hChanges := hLocal ε hε m n hm_pos hn_pos hMax
  obtain ⟨a, ha⟩ := (hChanges p hp).2.2 hp_changed
  have hSame (q : ℕ) (hqp : q ≠ p) : m.factorization q = n.factorization q := by
    by_cases hq : q.Prime
    · by_contra hne
      obtain ⟨b, hb⟩ := (hChanges q hq).2.2 hne
      exact hSeparate ε hε p q a b hp hq hqp.symm ha hb
    · rw [Nat.factorization_eq_zero_of_not_prime _ hq, Nat.factorization_eq_zero_of_not_prime _ hq]
  have hp_inc : n.factorization p = m.factorization p + 1 := by
    have hp_bound := (hChanges p hp).2.1
    by_contra hNoInc
    have hLe : n.factorization ≤ m.factorization := by
      intro q
      by_cases hqp : q = p
      · subst q
        omega
      · rw [hSame q hqp]
    have hDvd := (Nat.factorization_le_iff_dvd hn_pos.ne' hm_pos.ne').mp hLe
    exact (Nat.not_le_of_lt hmn) (Nat.le_of_dvd hm_pos hDvd)
  refine ⟨p, hp, Nat.factorization_inj hn_pos.ne' (Nat.mul_ne_zero hm_pos.ne' hp.ne_zero) ?_⟩
  rw [Nat.factorization_mul hm_pos.ne' hp.ne_zero, hp.factorization]
  ext q
  by_cases hqp : q = p
  · subst q
    simpa using hp_inc
  · simpa [Finsupp.single_eq_of_ne hqp] using (hSame q hqp).symm

end OMA.R_oeis_a073751_R1
