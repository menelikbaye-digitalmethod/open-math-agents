import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R1

-- Credit: @Oceanswave

/-!
# 2-Adic Valuation & Odd-Orbit Density-Zero Reduction for Collatz Convergence

`CollatzConjecture.collatz_conjecture.R3.H1.R2.H2.R1.H2` asserts that the set of natural
numbers whose Collatz orbit drops strictly below `n ^ (4 / 5)` yet still fails to reach `1`
has natural density `0`.

Because every even Collatz step halves its input (`collatzStep (2 * n) = n`), a positive integer
`n = 2 ^ k * m` (with `m` odd) reaches `1` if and only if its odd part `m` reaches `1`. Using
the 2-adic valuation decomposition, this reduction strips both the even-factor tower and the
power-law contraction filter, reducing the target to odd non-terminating orbits:
* `H1`: **2-Adic Valuation Density-Zero Lifting Theorem**: for any predicate `P : ℕ → Prop`
  closed under halving (`∀ n > 0, P (2 * n) → P n`), if the odd elements satisfying `P` have
  natural density `0`, then all positive elements satisfying `P` have natural density `0`.
* `H2`: **Odd Non-Terminating Collatz Orbits Have Natural Density Zero**: for every `d > 0`,
  eventually every finite subset `S ⊆ [0, X)` of odd integers failing to reach `1` under
  `CollatzConjecture.collatzStep` satisfies `d * S.card < X`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R1_H2_R1

/-- 2-adic valuation density-zero lifting theorem: any halving-closed predicate `P : ℕ → Prop`
whose odd solutions have natural density `0` has natural density `0` on all positive integers. -/
def H1 : Prop :=
  ∀ P : ℕ → Prop, (∀ n : ℕ, 0 < n → P (2 * n) → P n) →
    (∀ d : ℕ, 0 < d → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      ∀ S : Finset ℕ, (∀ n ∈ S, n < X ∧ Odd n ∧ P n) → d * S.card < X) →
    ∀ d : ℕ, 0 < d → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      ∀ S : Finset ℕ, (∀ n ∈ S, n < X ∧ 0 < n ∧ P n) → d * S.card < X

/-- Odd non-terminating Collatz orbits have natural density zero. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ S : Finset ℕ,
      (∀ n ∈ S, n < X ∧ Odd n ∧ ¬ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1) →
      d * S.card < X

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R1.H2 := by
  classical
  intro h1 h2 d hd
  have hhalf : ∀ n : ℕ, 0 < n →
      (¬ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] (2 * n) = 1) →
      (¬ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1) := by
    intro n _ h2n ⟨t, ht⟩
    apply h2n
    refine ⟨t + 1, ?_⟩
    rw [Function.iterate_succ_apply]
    have hstep : CollatzConjecture.collatzStep (2 * n) = n := by
      unfold CollatzConjecture.collatzStep
      rw [if_pos (even_two_mul n)]
      omega
    rw [hstep, ht]
  obtain ⟨N, hN⟩ :=
    h1 (fun n => ¬ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1) hhalf h2 d hd
  refine ⟨N, fun X hX => ?_⟩
  apply hN X hX
  intro n hn
  rw [Finset.mem_filter, Finset.mem_range] at hn
  refine ⟨hn.1, ?_, hn.2.2⟩
  by_contra h0
  have hn0 : n = 0 := by omega
  subst hn0
  obtain ⟨i, hi⟩ := hn.2.1
  simp only [zero_pow (by decide : 4 ≠ 0)] at hi
  omega

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R1_H2_R1
