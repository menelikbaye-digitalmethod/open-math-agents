import Mathlib

/-!
# Monotonicity in dominance order of a normalized sum of Kostka numbers

Source: https://mathoverflow.net/questions/506584
Credit: Sudharsan Rajendiran

For partitions `λ, μ, ν ⊢ n` let
`g_ν(μ) = (1 / binom(n, μ)) * Sum_{λ ⊵ ν} f^λ K_{λ,μ}`, where `binom(n, μ) = n! / ∏_j μ_j!`,
`⊵` is the dominance order, `f^λ` is the number of standard Young tableaux of shape `λ` (the
dimension of the irreducible representation of the symmetric group indexed by `λ`) and `K_{λ,μ}`
is the Kostka number. The question asks whether `μ ⊵ μ'` implies `g_ν(μ) ≥ g_ν(μ')` for all
`ν ⊢ n`; the asker reports that it holds numerically for small `n`. We state the affirmative answer.

Conventions: partitions are `Nat.Partition n`. The `i`-th largest part (0-indexed, padded with
zeros) is `row p i = #{j ∈ [1, n] : #{parts ≥ j} > i}`. Dominance `p ⊵ q` means
`∑_{i<k} row p i ≥ ∑_{i<k} row q i` for every `k`. The Young diagram of `λ` is the finite set of
cells `(i, j)` with `j < row λ i`. For a content vector `w : ℕ → ℕ`, `kostka λ w` counts the
fillings `T` of the cells by values in `Fin n` that weakly increase along rows, strictly increase
down columns, and use the value `k` exactly `w k` times; `K_{λ,μ} = kostka λ (row μ)` and
`f^λ = kostka λ w₁` with `w₁ k = 1` for `k < n` (standard tableaux). The values of `g` are in ℚ.
-/

namespace OMA.S_mo_506584

/-- The `i`-th largest part of `p` (0-indexed), and `0` past the last part. -/
def row {n : ℕ} (p : Nat.Partition n) (i : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun j => i < (p.parts.filter (fun x => j ≤ x)).card)).card

/-- Dominance order: `p ⊵ q`. -/
def Dom {n : ℕ} (p q : Nat.Partition n) : Prop :=
  ∀ k : ℕ, ∑ i ∈ Finset.range k, row q i ≤ ∑ i ∈ Finset.range k, row p i

/-- The cells `(i, j)` (row `i`, column `j`) of the Young diagram of `p`. -/
def cells {n : ℕ} (p : Nat.Partition n) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter (fun c => c.2 < row p c.1)

open Classical in
/-- Number of semistandard fillings of the diagram of `p` with values in `Fin n` and content `w`. -/
noncomputable def kostka {n : ℕ} (p : Nat.Partition n) (w : ℕ → ℕ) : ℕ :=
  (Finset.univ.filter (fun T : (cells p) → Fin n =>
    (∀ c d : cells p, c.1.1 = d.1.1 → c.1.2 ≤ d.1.2 → T c ≤ T d) ∧
    (∀ c d : cells p, c.1.2 = d.1.2 → c.1.1 < d.1.1 → T c < T d) ∧
    (∀ k : Fin n, (Finset.univ.filter (fun c => T c = k)).card = w k))).card

/-- `f^λ`: the number of standard Young tableaux of shape `p`. -/
noncomputable def numSYT {n : ℕ} (p : Nat.Partition n) : ℕ :=
  kostka p (fun k => if k < n then 1 else 0)

/-- The multinomial coefficient `n! / ∏_j μ_j!`, as a rational number. -/
noncomputable def multinom {n : ℕ} (μ : Nat.Partition n) : ℚ :=
  (n.factorial : ℚ) / ∏ i ∈ Finset.range n, ((row μ i).factorial : ℚ)

open Classical in
/-- `g_ν(μ) = (1 / binom(n, μ)) * Sum_{λ ⊵ ν} f^λ K_{λ,μ}`. -/
noncomputable def g {n : ℕ} (ν μ : Nat.Partition n) : ℚ :=
  (∑ l ∈ Finset.univ.filter (fun l : Nat.Partition n => Dom l ν),
      ((numSYT l * kostka l (row μ) : ℕ) : ℚ)) / multinom μ

theorem main :
    ∀ (n : ℕ) (ν μ μ' : Nat.Partition n), Dom μ μ' → g ν μ' ≤ g ν μ := by
  sorry

end OMA.S_mo_506584
