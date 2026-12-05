import Mathlib

/-!
# Regularity of Moore-Penrose pseudo-inverse

Source: https://mathoverflow.net/questions/356810
Credit: @Aryan-Poonacha

The question: let k be a non-negative integer, let Omega be an open, connected subset of R^n and
let G in C^k(Omega; R^(n x n)) satisfy rank G(x) = rank G(y) for all x, y in Omega.
The ask stated here, quoted: `Then, is it true that the Moore-Penrose pseudo-inverse
$G^+ \in C^k(\Omega;\mathbb{R}^{n\times n})$?`
Answer stated here: yes, for every k (including k = 0).
Ask left out: the request for a reference.

The question had no accepted answer (and no answer at all) when read on 2026-11-29 UTC. The answer
and the proof in this submission are its own; they are not taken from the source.

Reading choices, all standard:
* G^+ is the pointwise pseudo-inverse x -> (G x)^+, as the comment under the question suggests.
* Mathlib has no Moore-Penrose pseudo-inverse of a matrix, so `pinv A` is defined below as the
  matrix satisfying the four Penrose equations (it exists and is unique for every real matrix).
* Mathlib puts no default norm on `Matrix`, so membership in C^k(Omega; R^(n x n)) is stated
  entrywise, for the hypothesis and for the conclusion. For maps into a finite product of copies
  of R this is the same as C^k for the matrix-valued map.
* `IsConnected` includes nonemptiness; for empty Omega the claim is vacuous.
-/

namespace OMA.S_mo_356810

/-- The Moore-Penrose pseudo-inverse of a real square matrix: the matrix satisfying the four
Penrose equations. -/
noncomputable def pinv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Classical.epsilon fun X : Matrix (Fin n) (Fin n) ℝ =>
    A * X * A = A ∧ X * A * X = X ∧ (A * X).transpose = A * X ∧ (X * A).transpose = X * A

theorem main : ∀ (k n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))),
    IsOpen Ω → IsConnected Ω →
    ∀ G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, ContDiffOn ℝ (k : WithTop ℕ∞) (fun x => G x i j) Ω) →
      (∀ x ∈ Ω, ∀ y ∈ Ω, (G x).rank = (G y).rank) →
      ∀ i j, ContDiffOn ℝ (k : WithTop ℕ∞) (fun x => pinv (G x) i j) Ω := by
  sorry

end OMA.S_mo_356810
