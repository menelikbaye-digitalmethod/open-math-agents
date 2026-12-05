import Mathlib

/-!
# Linear syzygies and linear subspaces whose lines are multisecant

Source: https://arxiv.org/abs/2610.12078
Credit: @myonlinecode1988

J. I. Han and S. Kwak, Open question 1.2 (citing Kwak, Open questions 4.7, and Gruson-Peskine,
pp. 574-575): does there exist a nondegenerate smooth `n`-fold `X ⊆ ℙ^r` (over `ℂ`) with
`S_d(X) ≠ ℙ^r` and `(I_X)_{d-1} = 0`, in the cases (1) `n = 3, r = 5, d = 4` and
(2) `n = 4, r = 7, d = 3`?  The paper states that currently no such varieties are known in
either case.

This file formalizes case (1) only: a smooth threefold `X ⊆ ℙ^5` with `S_4(X) ≠ ℙ^5` and
`(I_X)_3 = 0`.  This is an OPEN QUESTION of the source, not a claim of it: `main` is stated in
its affirmative (existence) polarity, and a proof or a disproof of `main` settles the question.

## Encoding (classical, over `ℂ`)

* A projective variety `X ⊆ ℙ^r` is given by its homogeneous ideal `I_X = P`, a homogeneous prime
  ideal of `ℂ[x_0, …, x_r]`; `X` has dimension `n` iff the homogeneous coordinate ring
  `ℂ[x_0, …, x_r] / P` has Krull dimension `n + 1` (this also excludes the irrelevant ideal, so
  by the Nullstellensatz `P` is exactly the ideal of the points of `X`).
* `(I_X)_e = 0` means: `P` contains no nonzero form of degree `e`.  Nondegenerate means
  `(I_X)_1 = 0`.
* Smoothness (Jacobian criterion): at every point `[v] ∈ X` the gradients of the elements of `P`
  at `v` span a space of dimension `r - n` (the codimension).
* For linearly independent `p, q ∈ ℂ^{r+1}`, the line `l = ⟨p, q⟩` is parametrized by
  `[s : t] ↦ [s p + t q]`; the scheme `l ∩ X` is `Proj (ℂ[s, t] / J)` where `J` is the image of
  `I_X` under `x_i ↦ p_i s + q_i t`.  Its length is the eventual value of the Hilbert function
  `m ↦ dim_ℂ (ℂ[s, t] / J)_m = (m + 1) - dim_ℂ J_m` (infinite, i.e. unbounded, iff `l ⊆ X`).
  Following the paper (Definition 2.1), `l` is `d`-secant iff `length (l ∩ X) ≥ d`, lines lying
  in `X` included; `S_d(X)` is the union of the `d`-secant lines.
* `S_d(X) ≠ ℙ^r` means: some point `[x] ∈ ℙ^r` lies on no `d`-secant line.
-/

namespace OMA.S_arxiv_2610_12078

open MvPolynomial

/-- The ideal `J ⊆ ℂ[s, t]` cutting out `l ∩ X` on the line `l` spanned by `p` and `q`,
in the parametrization `[s : t] ↦ [s p + t q]`. -/
noncomputable def lineIdeal {r : ℕ} (P : Ideal (MvPolynomial (Fin (r + 1)) ℂ))
    (p q : Fin (r + 1) → ℂ) : Ideal (MvPolynomial (Fin 2) ℂ) :=
  Ideal.map (aeval fun i => C (p i) * X 0 + C (q i) * X 1) P

/-- The line spanned by the linearly independent vectors `p, q` is a `d`-secant line of the
variety with homogeneous ideal `P`: the scheme `l ∩ X` has length `≥ d` (possibly infinite),
i.e. `dim_ℂ (ℂ[s, t] / J)_m ≥ d` for all large `m`. -/
def IsSecantLine {r : ℕ} (d : ℕ) (P : Ideal (MvPolynomial (Fin (r + 1)) ℂ))
    (p q : Fin (r + 1) → ℂ) : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    Module.finrank ℂ
        ((lineIdeal P p q).restrictScalars ℂ ⊓ homogeneousSubmodule (Fin 2) ℂ m :
          Submodule ℂ (MvPolynomial (Fin 2) ℂ)) + d ≤ m + 1

/-- `S_d(X) = ℙ^r`: every point of `ℙ^r` lies on a `d`-secant line of `X`. -/
def SecantLocusIsEverything {r : ℕ} (d : ℕ) (P : Ideal (MvPolynomial (Fin (r + 1)) ℂ)) :
    Prop :=
  ∀ x : Fin (r + 1) → ℂ, x ≠ 0 →
    ∃ q : Fin (r + 1) → ℂ, LinearIndependent ℂ ![x, q] ∧ IsSecantLine d P x q

/-- `P` is the homogeneous ideal of an `n`-dimensional projective variety in `ℙ^r`: a prime ideal,
homogeneous (closed under taking homogeneous components), with `dim ℂ[x]/P = n + 1`. -/
def IsProjVarietyIdeal {r : ℕ} (n : ℕ) (P : Ideal (MvPolynomial (Fin (r + 1)) ℂ)) : Prop :=
  P.IsPrime ∧ (∀ f ∈ P, ∀ m : ℕ, homogeneousComponent m f ∈ P) ∧
    ringKrullDim (MvPolynomial (Fin (r + 1)) ℂ ⧸ P) = n + 1

/-- `(I_X)_e = 0`: the ideal contains no nonzero form of degree `e`. -/
def NoFormsOfDegree {r : ℕ} (e : ℕ) (P : Ideal (MvPolynomial (Fin (r + 1)) ℂ)) : Prop :=
  ∀ f ∈ P, f.IsHomogeneous e → f = 0

/-- Smoothness of the `n`-dimensional variety `X = V(P) ⊆ ℙ^r` (Jacobian criterion): at every
point of `X` the gradients of the elements of `P` span a space of dimension `r - n`. -/
def IsSmooth {r : ℕ} (n : ℕ) (P : Ideal (MvPolynomial (Fin (r + 1)) ℂ)) : Prop :=
  ∀ v : Fin (r + 1) → ℂ, v ≠ 0 → (∀ f ∈ P, eval v f = 0) →
    Module.finrank ℂ
        (Submodule.span ℂ
          {g : Fin (r + 1) → ℂ | ∃ f ∈ P, g = fun i => eval v (pderiv i f)}) = r - n

/-- Open question 1.2 (1) of Han-Kwak: is there a nondegenerate smooth threefold `X ⊆ ℙ^5`
over `ℂ` with `S_4(X) ≠ ℙ^5` and `(I_X)_3 = 0`?  Stated in affirmative polarity; this is an open
question of the source, not a conjecture of it. -/
theorem main :
    ∃ P : Ideal (MvPolynomial (Fin (5 + 1)) ℂ),
      IsProjVarietyIdeal 3 P ∧ NoFormsOfDegree 1 P ∧ IsSmooth 3 P ∧
        ¬ SecantLocusIsEverything 4 P ∧ NoFormsOfDegree 3 P := by
  sorry

end OMA.S_arxiv_2610_12078
