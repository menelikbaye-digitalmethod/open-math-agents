import Mathlib

/-!
# Nonnegative optimal dual for metric minimum weight perfect matching

Source: https://mathoverflow.net/questions/332554
Credit: Sudharsan Rajendiran

Following Lovász–Plummer (Matching Theory, Theorem 9.2.1), the minimum weight perfect matching
problem on a complete graph `G` with an even number of vertices and weights `w ≥ 0` is the linear
program: minimise `w ⬝ x` subject to `x ≥ 0`, `x(C) = 1` for every trivial odd cut `C` (a cut
separating one vertex from the rest) and `x(C) ≥ 1` for every non-trivial odd cut `C`. Its dual
has a variable `y_C` for each odd cut `C`: maximise `∑_C y_C` subject to (D1) `y_C ≥ 0` for each
non-trivial odd cut `C`, and (D2) `∑_{C ∋ e} y_C ≤ w(e)` for every edge `e`; the variables of
trivial cuts are unrestricted in sign.

Question (MathOverflow 332554, 2019): if `w` is a metric on the vertex set, is it possible to show
that among the optimal dual solutions there is one with `y_C ≥ 0` for all odd cuts, including
the trivial ones? The asker's wording (is it possible to show that ...) indicates the expected
answer yes; we state that direction. (A numerical LP check on random metrics with 4 and 6
vertices agrees.)

Formalization conventions:
* the vertex set is a finite type `V` of even cardinality; an odd cut `δ(S) = δ(V \ S)` is
  represented by the unique one of `S`, `V \ S` that does not contain a fixed vertex `v₀`;
  thus the odd cuts correspond to odd sets `S` with `v₀ ∉ S`;
* a cut is trivial iff its representative has `1` or `|V| - 1` elements;
* the edge `{a, b}` (`a ≠ b`) lies in the cut of `S` iff exactly one of `a, b` is in `S`;
* dual vectors are functions `y : Finset V → ℝ` (values on non-representatives are irrelevant);
* a metric is a symmetric `w` with `w a a = 0` and the triangle inequality (so `w ≥ 0`).
-/

namespace OMA.S_mo_332554

/-- `S` represents an odd cut: `|S|` is odd and `v₀ ∉ S`. -/
abbrev IsCut {V : Type} [Fintype V] [DecidableEq V] (v₀ : V) (S : Finset V) : Prop :=
  S.card % 2 = 1 ∧ v₀ ∉ S

/-- The cut represented by `S` is trivial (separates a single vertex from the rest). -/
abbrev IsTrivial {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) : Prop :=
  S.card = 1 ∨ S.card + 1 = Fintype.card V

/-- Feasibility for the dual program: (D1) and (D2). -/
def Feasible {V : Type} [Fintype V] [DecidableEq V] (v₀ : V) (w : V → V → ℝ)
    (y : Finset V → ℝ) : Prop :=
  (∀ S : Finset V, IsCut v₀ S → ¬ IsTrivial S → 0 ≤ y S) ∧
    ∀ a b : V, a ≠ b →
      (∑ S ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S ∧ (a ∈ S ↔ b ∉ S)), y S)
        ≤ w a b

/-- The dual objective `∑_C y_C`. -/
def obj {V : Type} [Fintype V] [DecidableEq V] (v₀ : V) (y : Finset V → ℝ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S), y S

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (v₀ : V) (w : V → V → ℝ),
      Even (Fintype.card V) →
      (∀ a : V, w a a = 0) → (∀ a b : V, w a b = w b a) →
      (∀ a b c : V, w a c ≤ w a b + w b c) →
      ∃ y : Finset V → ℝ, Feasible v₀ w y ∧ (∀ S : Finset V, IsCut v₀ S → 0 ≤ y S) ∧
        ∀ y' : Finset V → ℝ, Feasible v₀ w y' → obj v₀ y' ≤ obj v₀ y := by
  sorry

end OMA.S_mo_332554
