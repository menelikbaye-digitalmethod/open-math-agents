import Mathlib

/-!
# OEIS A130519: partial sums of floor(k/4) and effective weights of numerical semigroups

Source: https://oeis.org/A130519
Credit: Sudharsan Rajendiran

A130519(n) = Sum_{k=0..n} floor(k/4) (offset 0). Stefano Spezia conjectured (Jan 04 2019) that
`a(n+2)` is the maximum effective weight of a numerical semigroup of genus `n` (see N. Pflueger,
On non-primitive Weierstrass points). The effective weight of a numerical semigroup `S` is the
number of pairs `(a, b)` such that `a` is a minimal generator of `S`, `b` is a gap of `S`, and
`a < b`.

Formalization conventions: a numerical semigroup is described by its finite set of gaps
`G : Finset ℕ`. The set `S = ℕ \ G` must contain 0 and be closed under addition. Its genus is
`G.card`. A minimal generator is a positive `a ∉ G` that is not the sum of two positive elements of
`S`. The maximum is stated as two claims: some numerical semigroup of genus `n` has effective
weight `a(n+2)`, and every numerical semigroup of genus `n` has effective weight at most `a(n+2)`.
-/

namespace OMA.S_oeis_a130519

/-- A130519(n) = Sum_{k=0..n} floor(k/4). -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), k / 4

/-- `G` is the gap set of a numerical semigroup: `0 ∉ G` and `ℕ \ G` is closed under addition. -/
def IsGapSet (G : Finset ℕ) : Prop := 0 ∉ G ∧ ∀ x y : ℕ, x ∉ G → y ∉ G → x + y ∉ G

/-- `a` is a minimal generator of the semigroup `ℕ \ G`: `a` is a positive element that is not a
sum of two positive elements of the semigroup. -/
def IsMinGen (G : Finset ℕ) (a : ℕ) : Prop :=
  0 < a ∧ a ∉ G ∧ ¬ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ∉ G ∧ y ∉ G ∧ x + y = a

open Classical in
/-- The effective weight: the number of pairs `(a, b)` with `a` a minimal generator, `b ∈ G` a gap,
and `a < b`. -/
noncomputable def ewt (G : Finset ℕ) : ℕ :=
  ∑ b ∈ G, ((Finset.range b).filter (fun a => IsMinGen G a)).card

theorem main :
    ∀ n : ℕ,
      (∃ G : Finset ℕ, IsGapSet G ∧ G.card = n ∧ ewt G = a (n + 2)) ∧
      (∀ G : Finset ℕ, IsGapSet G → G.card = n → ewt G ≤ a (n + 2)) := by
  sorry

end OMA.S_oeis_a130519
