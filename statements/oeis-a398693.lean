import Mathlib

/-!
# OEIS A398693: largest subdirectly irreducible factor of the dominance lattice of partitions

Source: https://oeis.org/A398693
Credit: Sudharsan Rajendiran

A398693(n), `n >= 13`, is the cardinality of the unique largest subdirectly irreducible factor in
the irredundant subdirect decomposition of Brylawski's lattice of partitions of `n` under the
dominance order. The entry conjectures (verified for `n <= 60`)
`a(n) = A000041(n) - 4 n + 7 - (-1)^n`. We state this for all `n >= 13`.

Conventions: partitions are `Nat.Partition n`; `row p i` is the `i`-th largest part (0-indexed,
`0` past the last part), and `Dom p q` (`p` is below `q`) means every partial sum
`∑_{i<k} row p i` is at most the corresponding one of `q`. Joins and meets are expressed as least
upper and greatest lower bounds for `Dom` (they exist by Brylawski). A lattice congruence is an
equivalence relation (a `Setoid`) compatible with joins and meets. For a finite lattice `L`, the
quotient `L/θ` is subdirectly irreducible exactly when `θ` is a meet-irreducible element of the
congruence lattice (`θ ≠ ⊤`, and `θ = θ₁ ⊓ θ₂` for congruences forces `θ₁ = θ` or `θ₂ = θ`). The
irredundant decomposition uses the minimal such `θ`, and every meet-irreducible congruence lies
above one of them, so the largest factor has cardinality equal to the largest number of classes
of a meet-irreducible congruence. We state that this maximum is `p(n) - 4n + 7 - (-1)^n`, with
`p(n) = Fintype.card (Nat.Partition n)`. (A brute-force computation reproduces a(13) = 57 and
a(14) = 85.)
-/

namespace OMA.S_oeis_a398693

/-- The `i`-th largest part of `p` (0-indexed), and `0` past the last part. -/
def row {n : ℕ} (p : Nat.Partition n) (i : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun j => i < (p.parts.filter (fun x => j ≤ x)).card)).card

/-- Dominance order: `Dom p q` means `p` is dominated by `q`. -/
def Dom {n : ℕ} (p q : Nat.Partition n) : Prop :=
  ∀ k : ℕ, ∑ i ∈ Finset.range k, row p i ≤ ∑ i ∈ Finset.range k, row q i

/-- `j` is the join (least upper bound) of `a` and `b` in the dominance order. -/
def IsJoin {n : ℕ} (a b j : Nat.Partition n) : Prop :=
  Dom a j ∧ Dom b j ∧ ∀ u, Dom a u → Dom b u → Dom j u

/-- `m` is the meet (greatest lower bound) of `a` and `b` in the dominance order. -/
def IsMeet {n : ℕ} (a b m : Nat.Partition n) : Prop :=
  Dom m a ∧ Dom m b ∧ ∀ u, Dom u a → Dom u b → Dom u m

/-- `θ` is a lattice congruence of the dominance lattice. -/
def IsCong {n : ℕ} (θ : Setoid (Nat.Partition n)) : Prop :=
  ∀ a b c x y : Nat.Partition n, θ a b →
    (IsJoin a c x → IsJoin b c y → θ x y) ∧ (IsMeet a c x → IsMeet b c y → θ x y)

/-- `θ` is meet-irreducible in the lattice of congruences. -/
def MeetIrr {n : ℕ} (θ : Setoid (Nat.Partition n)) : Prop :=
  θ ≠ ⊤ ∧ ∀ θ₁ θ₂ : Setoid (Nat.Partition n), IsCong θ₁ → IsCong θ₂ →
    θ₁ ⊓ θ₂ = θ → θ₁ = θ ∨ θ₂ = θ

theorem main :
    ∀ n : ℕ, 13 ≤ n →
      IsGreatest {k : ℤ | ∃ θ : Setoid (Nat.Partition n), IsCong θ ∧ MeetIrr θ ∧
          ((Nat.card (Quotient θ) : ℕ) : ℤ) = k}
        ((Fintype.card (Nat.Partition n) : ℤ) - 4 * n + 7 - (-1) ^ n) := by
  sorry

end OMA.S_oeis_a398693
