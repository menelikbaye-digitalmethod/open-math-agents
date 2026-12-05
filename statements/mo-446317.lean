import Mathlib

/-!
# Find at least one square-boxed subcontinuum

Source: https://mathoverflow.net/questions/446317

A plane continuum is a closed, bounded, connected (nonempty) subset of the plane, and it is
non-degenerate if it has at least two points. A subcontinuum of `C` is a continuum contained in
`C`. A continuum is indecomposable if it is not the union of two proper subcontinua, and
hereditarily indecomposable if every subcontinuum of it is indecomposable; the pseudo-arc is an
example. The bounding box of a closed bounded set `C` is the smallest rectangle `[a, b] × [c, d]`
with horizontal and vertical sides that contains `C`, and `C` is square-boxed if its bounding box
is a square, that is, `b - a = d - c`.

Question: if `C` is a non-degenerate hereditarily indecomposable plane continuum, must `C` have
at least one non-degenerate square-boxed subcontinuum? `main` states the answer yes. A disproof
is a non-degenerate hereditarily indecomposable plane continuum none of whose non-degenerate
subcontinua is square-boxed.

Formalization: the plane is `ℝ × ℝ`, whose product topology is the euclidean one, so a
continuum is a compact connected set (`IsConnected` includes nonemptiness). The width and the
height of the bounding box of a continuum `K` are the differences between the largest and the
smallest first, respectively second, coordinates of points of `K`, written with `sSup` and `sInf`
of the coordinate projections of `K`; these are attained because `K` is compact and nonempty.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_446317

def IsContinuum (K : Set (ℝ × ℝ)) : Prop :=
  IsCompact K ∧ IsConnected K

def IsIndecomposable (K : Set (ℝ × ℝ)) : Prop :=
  ∀ A B : Set (ℝ × ℝ), IsContinuum A → IsContinuum B → A ⊆ K → B ⊆ K → A ∪ B = K →
    A = K ∨ B = K

def IsHereditarilyIndecomposable (C : Set (ℝ × ℝ)) : Prop :=
  ∀ K ⊆ C, IsContinuum K → IsIndecomposable K

noncomputable def boxWidth (K : Set (ℝ × ℝ)) : ℝ :=
  sSup (Prod.fst '' K) - sInf (Prod.fst '' K)

noncomputable def boxHeight (K : Set (ℝ × ℝ)) : ℝ :=
  sSup (Prod.snd '' K) - sInf (Prod.snd '' K)

theorem main : ∀ C : Set (ℝ × ℝ), IsContinuum C → C.Nontrivial → IsHereditarilyIndecomposable C →
    ∃ K ⊆ C, IsContinuum K ∧ K.Nontrivial ∧ boxWidth K = boxHeight K := by
  sorry

end OMA.S_mo_446317
