import Mathlib

/-!
# Perfect shuffling by lazy swaps

Angel and Holroyd, *Perfect shuffling by lazy swaps*, arXiv:1802.05200, Theorem 2.

Permutations of `Fin n` compose as functions, `(σ * τ) i = σ (τ i)`. A lazy transposition with
parameters `(a, b, p)` is the random permutation equal to the swap `(a b)` with probability `p`
and to the identity otherwise. For a list of parameters `S = [(a₁, b₁, p₁), …, (aₗ, bₗ, pₗ)]` let
`T₁, …, Tₗ` be independent lazy transpositions with these parameters. `law S σ` is the probability
that the composition `T₁ * ⋯ * Tₗ` equals `σ`: conditioning on `T₁` gives the recursion below.

`S` is a (perfect) transposition shuffle of order `n` when every `aᵢ ≠ bᵢ`, every `pᵢ ∈ [0, 1]`,
and the composition is uniformly distributed on the `n!` permutations of `Fin n`.

Theorem 2 states that in any transposition shuffle of order `n` at least `n - 1` of the
probabilities equal `1/2`, and that in a transposition shuffle of minimum possible length the
first and the last probability are both `1/2`.
-/

namespace OMA.S_arxiv_1802_05200

/-- Parameters `(a, b, p)` of a lazy transposition of `Fin n`. -/
abbrev LazySwap (n : ℕ) := Fin n × Fin n × ℝ

/-- `law S σ` is the probability that the composition of independent lazy transpositions with
parameters `S` (in order) equals `σ`. -/
noncomputable def law {n : ℕ} : List (LazySwap n) → Equiv.Perm (Fin n) → ℝ
  | [] => fun σ => if σ = 1 then 1 else 0
  | (a, b, p) :: S => fun σ => (1 - p) * law S σ + p * law S (Equiv.swap a b * σ)

/-- Admissible parameters: two distinct positions and a probability. -/
def Valid {n : ℕ} (x : LazySwap n) : Prop :=
  x.1 ≠ x.2.1 ∧ 0 ≤ x.2.2 ∧ x.2.2 ≤ 1

/-- `S` is a transposition shuffle: its composition is uniform on the permutations of `Fin n`. -/
def IsShuffle {n : ℕ} (S : List (LazySwap n)) : Prop :=
  (∀ x ∈ S, Valid x) ∧ ∀ σ : Equiv.Perm (Fin n), law S σ = 1 / (n.factorial : ℝ)

/-- Theorem 2 of arXiv:1802.05200: a transposition shuffle of order `n` has at least `n - 1`
probabilities equal to `1/2`, and a transposition shuffle of minimum length has first and last
probability `1/2`. -/
theorem main : ∀ (n : ℕ) (S : List (LazySwap n)), IsShuffle S →
    n - 1 ≤ (S.filter fun x => x.2.2 = 1 / 2).length ∧
    ((∀ S' : List (LazySwap n), IsShuffle S' → S.length ≤ S'.length) →
      (∀ x ∈ S.head?, x.2.2 = 1 / 2) ∧ (∀ x ∈ S.getLast?, x.2.2 = 1 / 2)) := by
  sorry

end OMA.S_arxiv_1802_05200
