import Mathlib

/-!
# Restricted weak type bound at the endpoint

MathOverflow #235069 asks whether there exists an operator `T` that is of strong type `(∞, ∞)`
with norm `≤ 1` and of strong type `(q, q)` for all `q > p` with operator norm growing like
`O(1 / (q - p))` as `q → p⁺` (bounded by `C * (1 + 1 / (q - p))` for all `q > p`), yet fails to
be of restricted weak type `(p, p)` at the endpoint `p`.

We formalize the positive answer on `(ℕ, counting measure)` for every `p ≥ 1`: there exist an
`ℝ`-linear operator `T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)` and a constant `C > 0` satisfying:
1. Strong type `(∞, ∞)` with norm `≤ 1`;
2. Strong type `(q, q)` with norm `≤ C * (1 + 1 / (q - p))` for all `q > p`;
3. Failure of restricted weak type `(p, p)`: for every `K : ℝ`, there exist a nonempty finite set
   `E : Finset ℕ` and a threshold `t > 0` such that the superlevel set
   `{n : ℕ | t < |T (Set.indicator (E : Set ℕ) 1) n|}` is finite and satisfies
   `K * (E.card : ℝ) ^ (1 / p) < t * (ncard : ℝ) ^ (1 / p)`.

Source: https://mathoverflow.net/questions/235069
-/

namespace OMA.S_mo_235069

theorem main :
    ∀ p : ℝ, 1 ≤ p →
      ∃ (T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)) (C : ℝ), 0 < C ∧
        (∀ (f : ℕ → ℝ) (M : ℝ), 0 ≤ M → (∀ n, |f n| ≤ M) → ∀ n, |T f n| ≤ M) ∧
        (∀ q : ℝ, p < q → ∀ f : ℕ → ℝ,
          Summable (fun n => |f n| ^ q) →
          Summable (fun n => |T f n| ^ q) ∧
            (∑' n, |T f n| ^ q) ^ (1 / q) ≤
              (C * (1 + 1 / (q - p))) * (∑' n, |f n| ^ q) ^ (1 / q)) ∧
        (∀ K : ℝ, ∃ (E : Finset ℕ) (t : ℝ), E.Nonempty ∧ 0 < t ∧
          {n : ℕ | t < |T (Set.indicator (E : Set ℕ) 1) n|}.Finite ∧
          K * (E.card : ℝ) ^ (1 / p) <
            t * (({n : ℕ | t < |T (Set.indicator (E : Set ℕ) 1) n|}).ncard : ℝ) ^ (1 / p)) := by
  sorry

end OMA.S_mo_235069
