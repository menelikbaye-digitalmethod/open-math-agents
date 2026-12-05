import Mathlib

/-!
# MathOverflow 207516: Concavity of mixed volumes and mixed discriminants

Source: https://mathoverflow.net/questions/207516
Credit: @YevhenDiachenko0

The post defines the mixed discriminant `D(A_1, ..., A_n)` of `n x n` real symmetric matrices as
`1/n!` times the coefficient of `t_1 ... t_n` in `det(t_1 A_1 + ... + t_n A_n)`, and the mixed volume
`V(K_1, ..., K_n)` of compact convex sets in `R^n` as `1/n!` times the coefficient of `t_1 ... t_n` in
`vol(t_1 K_1 + ... + t_n K_n)`. It asks three yes/no questions:
(1) is `h(a) = D(a A + (1-a) A', i; a B + (1-a) B', j; C_{i+j+1}, ..., C_n)^{1/(i+j)}` concave on
`[0,1]`? (2) is it concave if all the matrices are positive semidefinite? (3) what about the analogous
function with the mixed volume in place of the mixed discriminant?

`main` is the disjunction of the three affirmative answers, so refuting it answers all three with no.

Conventions. `mixedDisc` is literally the coefficient definition (the monomial `t_1 ... t_n` is the
exponent vector that is constantly 1). `mixedVol` is given by the polarization formula
`V(K_1..K_n) = 1/n! * sum over subsets S of {1..n} of (-1)^(n-|S|) vol(sum_{k in S} K_k)` (the empty
Minkowski sum is `{0}`), which is the standard explicit expression of that coefficient (Schneider,
Convex Bodies: The Brunn-Minkowski Theory, Section 5.1); `R^n` is `Fin n → ℝ` with Lebesgue measure.
`fill n i j X Y C` is the list with `X` in the first `i` places, `Y` in the next `j` places and `C_k`
in the remaining places; we require `1 ≤ i`, `1 ≤ j`, `i + j ≤ n`. Powers are real powers (`Real.rpow`).
In question (1) the matrices are only assumed symmetric, as in the post.
-/

namespace OMA.S_mo_207516

open scoped Pointwise

/-- The mixed discriminant: `1/n!` times the coefficient of `t_1 ... t_n` in
`det(t_1 A_1 + ... + t_n A_n)`. -/
noncomputable def mixedDisc (n : ℕ) (A : Fin n → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin n => 1))
    (Matrix.det (∑ k, (MvPolynomial.X k : MvPolynomial (Fin n) ℝ) •
      (A k).map (MvPolynomial.C : ℝ → MvPolynomial (Fin n) ℝ))) / (n.factorial : ℝ)

/-- The mixed volume of `n` subsets of `R^n`, by the polarization formula. -/
noncomputable def mixedVol (n : ℕ) (K : Fin n → Set (Fin n → ℝ)) : ℝ :=
  (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
    (-1 : ℝ) ^ (n - S.card) * (MeasureTheory.volume (∑ k ∈ S, K k)).toReal) / (n.factorial : ℝ)

/-- The list `X, ..., X` (`i` times), `Y, ..., Y` (`j` times), `C_{i+j+1}, ..., C_n`. -/
def fill {α : Type} (n i j : ℕ) (X Y : α) (C : Fin n → α) : Fin n → α :=
  fun k => if (k : ℕ) < i then X else if (k : ℕ) < i + j then Y else C k

/-- Concavity of `h` for all matrices in the class `P`. -/
def DiscConcave (P : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Prop) : Prop :=
  ∀ (n i j : ℕ), 1 ≤ i → 1 ≤ j → i + j ≤ n →
    ∀ (A A' B B' : Matrix (Fin n) (Fin n) ℝ) (C : Fin n → Matrix (Fin n) (Fin n) ℝ),
      P n A → P n A' → P n B → P n B' → (∀ k, P n (C k)) →
      ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun a : ℝ =>
        (mixedDisc n (fill n i j (a • A + (1 - a) • A') (a • B + (1 - a) • B') C)) ^
          ((1 : ℝ) / ((i + j : ℕ) : ℝ)))

/-- A convex body: a nonempty compact convex subset of `R^n`. -/
def IsBody (n : ℕ) (K : Set (Fin n → ℝ)) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ Convex ℝ K

/-- Concavity of the analogous function for mixed volumes. -/
def VolConcave : Prop :=
  ∀ (n i j : ℕ), 1 ≤ i → 1 ≤ j → i + j ≤ n →
    ∀ (K K' L L' : Set (Fin n → ℝ)) (C : Fin n → Set (Fin n → ℝ)),
      IsBody n K → IsBody n K' → IsBody n L → IsBody n L' → (∀ k, IsBody n (C k)) →
      ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun a : ℝ =>
        (mixedVol n (fill n i j (a • K + (1 - a) • K') (a • L + (1 - a) • L') C)) ^
          ((1 : ℝ) / ((i + j : ℕ) : ℝ)))

theorem main :
    DiscConcave (fun _ M => M.IsSymm) ∨ DiscConcave (fun _ M => M.PosSemidef) ∨ VolConcave := by
  sorry

end OMA.S_mo_207516
