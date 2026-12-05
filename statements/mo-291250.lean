import Mathlib

/-!
# Smooth and Nash diffeomorphism of open semialgebraic sets

Source: https://mathoverflow.net/questions/291250 (A. S., 2018-01-22; CC BY-SA).
Credit: @Toolbloxindex

Let $M,N\subset \mathbb{R}^n$ be two open semi-algebraic subsets, and assume that $M$ and $N$ are $C^\infty$ diffeomorphic, i.e. isomorphic as smooth submanifolds of $\mathbb{R}^n$. Does this imply that $M$ and $N$ are also $C^\omega$-Nash diffeomorphic?

Conventions: The dimension is a natural number, including zero, and `Fin n → ℝ` is the real
coordinate space with Mathlib's finite product topology and norm. Openness is `IsOpen`.
Semialgebraic sets are finite Boolean combinations of real multivariate polynomial zero sets and
strict positivity sets. Forward and inverse maps are represented by ambient functions whose
restrictions are mutually inverse by `Set.MapsTo` and `Set.InvOn`. Smoothness on the open domains
is `ContDiffOn ℝ ∞`. The two maps in a Nash diffeomorphism are real analytic on their open
domains by `AnalyticOnNhd ℝ` and have semialgebraic graphs there. A graph is the image of the
domain under the pairing of the input and output coordinates, indexed by `Fin n ⊕ Fin n`.

Not stated here: Separate assertions about the low-dimensional cases and the sufficient
finite-regularity condition cited from Shiota, or the boundary heuristic.
-/

namespace OMA.S_mo_291250

open scoped ContDiff

/-- Real coordinate space of dimension `n`. -/
abbrev Space (n : ℕ) := Fin n → ℝ

/-- Finite Boolean combinations of real polynomial equations and strict inequalities. -/
inductive IsSemialgebraic {ι : Type} : Set (ι → ℝ) → Prop
  | zero (p : MvPolynomial ι ℝ) : IsSemialgebraic {x | p.eval x = 0}
  | positive (p : MvPolynomial ι ℝ) : IsSemialgebraic {x | 0 < p.eval x}
  | compl {S : Set (ι → ℝ)} : IsSemialgebraic S → IsSemialgebraic Sᶜ
  | inter {S T : Set (ι → ℝ)} :
      IsSemialgebraic S → IsSemialgebraic T → IsSemialgebraic (S ∩ T)
  | union {S T : Set (ι → ℝ)} :
      IsSemialgebraic S → IsSemialgebraic T → IsSemialgebraic (S ∪ T)

/-- The graph of an ambient map restricted to its domain, in input and output coordinates. -/
def restrictedGraph {n : ℕ} (f : Space n → Space n) (M : Set (Space n)) :
    Set ((Fin n ⊕ Fin n) → ℝ) :=
  (fun x => Sum.elim x (f x)) '' M

/-- There are mutually inverse maps that are smooth on the respective domains. -/
def SmoothDiffeomorphic {n : ℕ} (M N : Set (Space n)) : Prop :=
  ∃ f g : Space n → Space n,
    Set.MapsTo f M N ∧ Set.MapsTo g N M ∧ Set.InvOn g f M N ∧
      ContDiffOn ℝ ∞ f M ∧ ContDiffOn ℝ ∞ g N

/-- There are mutually inverse maps that are real analytic and have semialgebraic graphs
on the respective domains. -/
def NashDiffeomorphic {n : ℕ} (M N : Set (Space n)) : Prop :=
  ∃ f g : Space n → Space n,
    Set.MapsTo f M N ∧ Set.MapsTo g N M ∧ Set.InvOn g f M N ∧
      AnalyticOnNhd ℝ f M ∧ AnalyticOnNhd ℝ g N ∧
      IsSemialgebraic (restrictedGraph f M) ∧ IsSemialgebraic (restrictedGraph g N)

theorem main :
    ∀ (n : ℕ) (M N : Set (Space n)),
      (IsOpen M ∧ IsOpen N ∧ IsSemialgebraic M ∧ IsSemialgebraic N →
        (SmoothDiffeomorphic M N → NashDiffeomorphic M N)) := by
  sorry

end OMA.S_mo_291250
