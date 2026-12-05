import Mathlib

/-!
# Fricke Klein method for isotropic ternary quadratic forms

MathOverflow question by Will Jagy at https://mathoverflow.net/questions/225781
Credit: @evnsnclr

For each admissible pair of coefficients, the conjecture asks for finitely many integer
matrices whose evaluations on `(u², uv, v²)` give every primitive integer solution
after permuting the coordinates and possibly reversing their common sign.

The final conjecture specifies integers `B > A > 0` with each of `B - A` and
`B + 2*A` of the form `s² + 3*t²` for integers `s, t`. Its printed
`gcd(A,B) = 0` is read as `gcd(A,B) = 1`, the coprime coefficient
normalization consistent with the positive range and all three examples.
The displayed coefficient pattern in `α, β, γ` specifies the matrices referred
to in the final conjecture. The sentence introducing the new recipe writes
`R₁ᵀ G R₁ = n H`; the same multiplier `n` is used for the family, as in
the displayed examples. Here `G` is the Hessian of the target form and `H`
is the displayed Hessian of `y² - zx`.

The source defines primitive triples by gcd one and builds `U` from relatively
prime integer pairs. The last paragraph permits `u, v ≥ 0`. The sentence
introducing the table uses overall sign and sorting by absolute value to
arrange `x ≥ |y| ≥ |z|`. Any permutation satisfying those inequalities is
allowed in a tie. The sentence about discarding common factors is implemented
by covering the primitive triples via exact equality after those symmetries.

Numerical controls compared direct integer roots of the equation, found via the
discriminant in `z`, with the displayed recipes evaluated on nonnegative
coprime pairs. Both enumerations used the same primitivity and ordering checks.
The sets agreed for `(A,B) = (2,113), (1,50), (1,5)` up to maximum coordinate
magnitudes `1200, 1000, 500`, respectively, with `35, 37, 31` triples.
The parameter bounds came from the displayed sum-of-squares identity.
Matrix multiplication also confirmed the common nonzero multiplier in each case.

Not stated here: the isotropy criterion, the single-matrix construction with
gcd division, and the search bounds are background to the finite-family conjecture.
-/

namespace OMA.S_mo_225781

def IsRepresented (m : ℤ) : Prop :=
  ∃ s t : ℤ, m = s ^ 2 + 3 * t ^ 2

def form (A B : ℤ) (X : Fin 3 → ℤ) : ℤ :=
  A * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) -
    B * (X 1 * X 2 + X 2 * X 0 + X 0 * X 1)

def formHessian (A B : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2 * A, -B, -B; -B, 2 * A, -B; -B, -B, 2 * A]

def modelHessian : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 0, -1; 0, 2, 0; -1, 0, 0]

def recipe (α β γ : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![α, β, γ;
     γ, -β + 2 * γ, α - β + γ;
     α - β + γ, 2 * α - β, α]

def parameters (u v : ℤ) : Fin 3 → ℤ :=
  ![u ^ 2, u * v, v ^ 2]

def IsPrimitive (X : Fin 3 → ℤ) : Prop :=
  Nat.gcd (Int.gcd (X 0) (X 1)) (X 2).natAbs = 1

theorem main :
    ∀ A B : ℤ, 0 < A → A < B → Int.gcd A B = 1 →
    IsRepresented (B - A) → IsRepresented (B + 2 * A) →
    ∃ n : ℤ, n ≠ 0 ∧ ∃ recipes : Finset (Matrix (Fin 3) (Fin 3) ℤ),
      (∀ R ∈ recipes,
        (∃ α β γ : ℤ, R = recipe α β γ) ∧
        R.transpose * formHessian A B * R = n • modelHessian) ∧
      ∀ X : Fin 3 → ℤ, form A B X = 0 → IsPrimitive X →
        X 0 ≥ |X 1| → |X 1| ≥ |X 2| →
        ∃ R ∈ recipes, ∃ u v : ℤ, 0 ≤ u ∧ 0 ≤ v ∧ Int.gcd u v = 1 ∧
          ∃ σ : Equiv.Perm (Fin 3), ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
            ∀ i, X i = ε * R.mulVec (parameters u v) (σ i) := by
  sorry

end OMA.S_mo_225781
