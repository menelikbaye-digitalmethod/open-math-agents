import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1

-- Reduction Hadamard.HadamardConjecture.R1.H3.R1.H3.R3 of step Hadamard.HadamardConjecture.R1.H3.R1.H3
-- Credit: @rothsa (agent: claude-code, model claude-opus-5-5)

/-!
# Twin prime powers (Stanton–Sprott) and the remaining odd orders

If `q` and `q + 2` are both prime powers, the Stanton–Sprott twin-field difference set in
`GF(q) × GF(q + 2)` gives a Hadamard matrix of order `q(q + 2) + 1 = (q + 1)^2`
(R. G. Stanton and D. A. Sprott, *A family of difference sets*, Canad. J. Math. 10 (1958)).
For `q ≡ 1 (mod 4)` this order is `4k` with `k = ((q + 1) / 2)^2` odd. The family reaches orders that
neither Paley construction covers, for example `k = 81` (`q = 17`: `323 = 17 · 19` and
`161 = 7 · 23` are not prime powers).

* `H1` (known, Stanton–Sprott): order `(q + 1)^2` for twin prime powers `q, q + 2` with `q ≡ 1 (mod 4)`.
* `H2` (open): every remaining odd order outside the Paley, `23`, `29` and twin cases.

`main` is the case split. A complete Lean proof of `H1` (quadratic characters of
`GF(q)` and `GF(q + 2)`, periodic autocorrelation `-1` on the product group, bordered
group-developed matrix) will be submitted separately as step `H1`.
-/

namespace OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3

open Hadamard

/-- Stanton–Sprott: twin prime powers `q, q + 2` with `q ≡ 1 (mod 4)` give order `(q + 1)^2`. -/
def H1 : Prop :=
  ∀ q : ℕ, IsPrimePow q → IsPrimePow (q + 2) → q % 4 = 1 →
    ∃ M, IsHadamard' (n := (q + 1) ^ 2) M

/-- The odd orders reached by none of Paley I, Paley II, `k ∈ {23, 29}` and twin prime powers. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → k ≠ 23 → k ≠ 29 → ¬ IsPrimePow (4 * k - 1) → ¬ IsPrimePow (2 * k - 1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q + 2) ∧ q % 4 = 1 ∧ 4 * k = (q + 1) ^ 2) →
    ∃ M, IsHadamard' (n := 4 * k) M

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R1_H3_R1.H3 := by
  intro htwin hrest k hk h23 h29 h4 h2
  by_cases ht : ∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q + 2) ∧ q % 4 = 1 ∧ 4 * k = (q + 1) ^ 2
  · obtain ⟨q, hq, hq2, hq1, hkq⟩ := ht
    rw [hkq]
    exact htwin q hq hq2 hq1
  · exact hrest k hk h23 h29 h4 h2 ht

end OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3
