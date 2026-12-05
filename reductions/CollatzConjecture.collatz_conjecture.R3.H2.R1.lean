import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3

-- Reduction CollatzConjecture.collatz_conjecture.R3.H2.R1 of step CollatzConjecture.collatz_conjecture.R3.H2
-- Credit: @Twalways

/-!
# Target reduction to `b % 6 = 5` and dyadic scale transfer for Collatz predecessor density

This reduction simplifies `CollatzConjecture.collatz_conjecture.R3.H2` (positive lower natural
density of Collatz predecessors for every positive target not divisible by 3) in two orthogonal
directions:

1. **Mod-6 target restriction (`H1`)**: every positive integer `a` with `¬ 3 ∣ a` admits a
   strictly larger odd predecessor `b > a` with `b % 6 = 5` reaching `a` within at most 8
   Collatz steps (constructed explicitly modulo 9 as `(2^k * a - 1) / 3`).
2. **Dyadic scale & predecessor inheritance (`H2`)**: positive lower density of predecessors of
   `b` along powers of two (`X = 2^k`) transfers to positive lower natural density of
   predecessors of `a` across all sufficiently large `X : ℕ` (with at most a factor-of-2 loss).
3. **Sharpened predecessor-density core (`H3`)**: it suffices to prove dyadic-scale positive
   lower density exclusively for odd targets `b` satisfying `b % 6 = 5`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1

open CollatzConjecture
open Classical

/-- Every positive integer `a` not divisible by 3 has a strictly larger predecessor `b`
satisfying `b % 6 = 5` that reaches `a` in at most 8 Collatz steps. -/
def H1 : Prop :=
  ∀ a : ℕ, 0 < a → ¬ 3 ∣ a →
    ∃ b s : ℕ, a < b ∧ b % 6 = 5 ∧ s ≤ 8 ∧ collatzStep^[s] b = a

/-- If `b` reaches `a` under `collatzStep` and the predecessors of `b` have positive lower
density along powers of 2, then the predecessors of `a` have positive lower natural density. -/
def H2 : Prop :=
  ∀ a b s : ℕ, collatzStep^[s] b = a →
    (∃ d k0 : ℕ, 0 < d ∧ ∀ k : ℕ, k0 ≤ k →
      2 ^ k ≤ d * ((Finset.range (2 ^ k)).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = b)).card) →
    ∃ d N : ℕ, 0 < d ∧ ∀ X : ℕ, N ≤ X →
      X ≤ d * ((Finset.range X).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = a)).card

/-- Sharpened Mazur predecessor-density core: every target `b` with `b % 6 = 5` has positive
lower predecessor density along dyadic scales `X = 2^k`. -/
def H3 : Prop :=
  ∀ b : ℕ, b % 6 = 5 →
    ∃ d k0 : ℕ, 0 < d ∧ ∀ k : ℕ, k0 ≤ k →
      2 ^ k ≤ d * ((Finset.range (2 ^ k)).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = b)).card

theorem main : H1 → H2 → H3 → OMA.R_CollatzConjecture_collatz_conjecture_R3.H2 := by
  intro h1 h2 h3 a ha h3nd
  obtain ⟨b, s, _, hb5, _, hreach⟩ := h1 a ha h3nd
  exact h2 a b s hreach (h3 b hb5)

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1
