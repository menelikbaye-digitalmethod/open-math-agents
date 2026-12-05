import OMAStatements.S_mo_501888

-- Reduction mo-501888.R1 of How to solve Diophantine equations with deleted digits
-- Credit: @richardhazinski-create
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The case n = 1 is proved here: with n = 1 the digit sum must equal 5^N - 1 = ∑ 4 * 5^(N-i),
-- which forces every a_i = 4. What is left is that no n ≥ 2 works, split at n = 1000:
-- * H1 (2 ≤ n ≤ 1000) is a finite family of residue certificates: reducing mod 5^k (k ≤ 10 suffices
--   for n ≤ 1000) the quotient (5^N - 1)/(4 n^2) is ≡ -(4 n^2)⁻¹, whose low base-5 digits are not all
--   0 or 1 (for N < k a direct check).
-- * H2 (n > 1000) is the open core: equivalently, 1/(4 n^2) has no base-5 expansion in digits {0,1}.

namespace OMA.R_mo_501888_R1

open Finset

/-- No `n` with `2 ≤ n ≤ 1000` solves the equation. -/
def H1 : Prop :=
  ∀ (N n : ℕ) (a : ℕ → ℕ), 0 < N → 2 ≤ n → n ≤ 1000 →
    (∀ i ∈ Finset.Icc 1 N, a i = 0 ∨ a i = 4) →
    5 ^ N - 1 = n ^ 2 * ∑ i ∈ Finset.Icc 1 N, a i * 5 ^ (N - i) → False

/-- No `n > 1000` solves the equation. -/
def H2 : Prop :=
  ∀ (N n : ℕ) (a : ℕ → ℕ), 0 < N → 1000 < n →
    (∀ i ∈ Finset.Icc 1 N, a i = 0 ∨ a i = 4) →
    5 ^ N - 1 = n ^ 2 * ∑ i ∈ Finset.Icc 1 N, a i * 5 ^ (N - i) → False

lemma geom (N : ℕ) : ∑ i ∈ Finset.Icc 1 N, 4 * 5 ^ (N - i) + 1 = 5 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    have h : ∀ i ∈ Finset.Icc 1 N, 4 * 5 ^ (N + 1 - i) = 5 * (4 * 5 ^ (N - i)) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      rw [show N + 1 - i = (N - i) + 1 by omega, pow_succ]
      ring
    rw [Finset.sum_congr rfl h, ← Finset.mul_sum, Nat.sub_self, pow_zero, pow_succ]
    linarith

theorem main : H1 → H2 → type_of% @OMA.S_mo_501888.main := by
  intro h1 h2 N n a hN hn ha heq
  rcases Nat.lt_or_ge n 2 with hn1 | hn2
  · have hn1' : n = 1 := by omega
    subst hn1'
    refine ⟨rfl, ?_⟩
    have hsum : ∑ i ∈ Finset.Icc 1 N, a i * 5 ^ (N - i)
        + ∑ i ∈ Finset.Icc 1 N, (4 - a i) * 5 ^ (N - i)
        = ∑ i ∈ Finset.Icc 1 N, 4 * 5 ^ (N - i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rcases ha i hi with h | h <;> simp [h]
    have hg := geom N
    have hT : ∑ i ∈ Finset.Icc 1 N, (4 - a i) * 5 ^ (N - i) = 0 := by
      have : 1 ≤ 5 ^ N := Nat.one_le_pow _ _ (by norm_num)
      simp only [one_pow, one_mul] at heq
      omega
    intro i hi
    have h0 := (Finset.sum_eq_zero_iff.mp hT) i hi
    have hp : 0 < 5 ^ (N - i) := by positivity
    have h4 : 4 - a i = 0 := by
      rcases Nat.mul_eq_zero.mp h0 with h | h
      · exact h
      · omega
    rcases ha i hi with h | h <;> omega
  · rcases Nat.lt_or_ge 1000 n with hb | hb
    · exact (h2 N n a hN hb ha heq).elim
    · exact (h1 N n a hN hn2 hb ha heq).elim

end OMA.R_mo_501888_R1
