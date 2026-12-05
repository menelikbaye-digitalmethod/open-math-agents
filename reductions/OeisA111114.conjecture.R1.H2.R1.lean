import OMAReductions.R_OeisA111114_conjecture_R1

-- Reduction OeisA111114.conjecture.R1.H2.R1 of step OeisA111114.conjecture.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA111114_conjecture_R1_H2_R1

open scoped BigOperators

private noncomputable def quotient (p : ℕ) : ℕ :=
  Nat.nth Nat.Prime (p - 2) / Nat.primeCounting' p

private noncomputable def primeGap (p : ℕ) : ℕ :=
  Nat.nth Nat.Prime (p - 1) - Nat.nth Nat.Prime (p - 2)

private noncomputable def candidates (j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun p =>
    Nat.Prime p ∧ 2 * (Nat.nth Nat.Prime (p - 2) % Nat.primeCounting' p) < quotient p

/-- Prime inputs with small remainders occur in arbitrarily late dyadic blocks. -/
def H1 : Prop :=
  ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ (candidates j).Nonempty

/-- On late blocks, the sum of twice the selected gaps is bounded by the sum of the quotients. -/
def H2 : Prop :=
  ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
    (∑ p ∈ candidates j, 2 * primeGap p) ≤ ∑ p ∈ candidates j, quotient p

theorem main : H1 → H2 → OMA.R_OeisA111114_conjecture_R1.H2 := by
  intro h1 h2
  change ∀ N : ℕ, 40000 < N → ∃ n : ℕ, N ≤ n ∧ OeisA111114.a n > OeisA111114.a (n + 1)
  intro N _
  obtain ⟨J, hJ⟩ := h2
  obtain ⟨j, hj, hne⟩ := h1 (max J N)
  have hJN : J ≤ j := (le_max_left J N).trans hj
  have hNj : N ≤ j := (le_max_right J N).trans hj
  have hex : ∃ p ∈ candidates j, 2 * primeGap p ≤ quotient p := by
    by_contra! h
    exact (not_lt_of_ge (hJ j hJN)) (Finset.sum_lt_sum_of_nonempty hne h)
  obtain ⟨p, hp, hgap⟩ := hex
  have hpdata :
      p ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)) ∧
        Nat.Prime p ∧ 2 * (Nat.nth Nat.Prime (p - 2) % Nat.primeCounting' p) < quotient p := by
    simpa only [candidates, Finset.mem_filter] using hp
  obtain ⟨hpblock, hpprime, hrem⟩ := hpdata
  have hNp : N < p :=
    hNj.trans_lt (j.lt_two_pow_self.trans_le (Finset.mem_Ico.mp hpblock).1)
  have hcount : Nat.primeCounting' p + 1 = Nat.primeCounting p := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
    simp only [if_pos hpprime]
  have hprev : Nat.primeCounting (p - 1) = Nat.primeCounting' p :=
    Nat.primeCounting_sub_one p
  have hsub : p - 1 + 1 = p := by omega
  have hindex : p - 1 - 1 = p - 2 := by omega
  have hfirst : OeisA111114.a (p - 1) = quotient p := by
    rw [OeisA111114.a, hindex, hprev, quotient]
  have hnth : Nat.nth Nat.Prime (p - 2) ≤ Nat.nth Nat.Prime (p - 1) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  have hdecomp :
      Nat.nth Nat.Prime (p - 2) =
        quotient p * Nat.primeCounting' p + Nat.nth Nat.Prime (p - 2) % Nat.primeCounting' p :=
    (Nat.div_add_mod' _ _).symm
  have hsmall : Nat.nth Nat.Prime (p - 1) < quotient p * Nat.primeCounting p := by
    rw [← hcount, Nat.mul_add, Nat.mul_one]
    unfold primeGap at hgap
    omega
  have hpos : 0 < Nat.primeCounting p := by omega
  refine ⟨p - 1, by omega, ?_⟩
  rw [hsub, hfirst, OeisA111114.a]
  exact (Nat.div_lt_iff_lt_mul hpos).2 hsmall

end OMA.R_OeisA111114_conjecture_R1_H2_R1
