import Mathlib

/-!
# Geometric Mordellicity of the specialized complete intersections

Source: https://mathoverflow.net/questions/291956 (Sajad Salami, 2018-02-02; CC BY-SA).
Credit: @Toolbloxindex

The question asks whether, for a characteristic-zero field, the stated range of
parameters and every pairwise distinct specialization of the parameters, all
subvarieties of the resulting projective zero locus over the algebraic closure
are of general type.
Question: Is it possible to show that $X_{b, n}$ is a Geometric Mordellic variety, i.e., $X_{b, n}$ does not contain subvarieties which are not of general type over $\bar{k}$ the algebraic closure of $k$?

Conventions: The integers $s,r,n$ in the given range are natural numbers in Lean.
The strict threshold on $n$ is written $sr+1+n<ns$, using $s\ge 2$. The ordered
coordinates and specialization parameters have indices in `Fin (n + 1)`.
The initial determinant rows have exponents $0,\ldots,r$ and the remaining row
contains coordinate $s$-th powers. The columns are $0,\ldots,r,i$ for $i>r$.
The generic determinant specializes by replacing the transcendental entries by
the injection `b`, then mapping the coefficients into Mathlib's
`AlgebraicClosure k`. On the chart where coordinate $a$ is nonzero it is set
to $1$, with the other variables keeping their relative order. A subvariety is
an integral closed subvariety, including points and the entire variety when
integral. Prime ideals containing the chart equations describe precisely the
nonempty integral affine chart pieces, whose closures give the projective
subvarieties and whose quotient fraction fields are their function fields.
Locally closed integral subvarieties have the same function field as their
closures. General type is birational, using smooth projective models in
characteristic zero. A derivation basis gives coordinates on rational top
forms by determinant pairing. Regular pluricanonical forms are those regular
on every smooth affine model of the function field, using Mathlib's
`Algebra.Smooth` and `IsFractionRing`. General type means that ratios of
forms in one positive tensor power include as many algebraically independent
elements as the dimension.

Not stated here: The generic smoothness, complete intersection, dimension and general type assertions, and the smoothness assertion for the specializations.
-/

namespace OMA.S_mo_291956

/-- The source determinant with columns indexed by the first coordinates and the chosen
extra coordinate, and rows indexed by powers of the parameters and the coordinate row.
The extra row and extra column both have index `none`. -/
def determinantEquation {R : Type*} [CommRing R] {r n : ℕ} (hrn : r < n)
    (s : ℕ) (b y : Fin (n + 1) → R) (i : Fin (n + 1)) : R :=
  Matrix.det (Matrix.of fun (row col : Option (Fin (r + 1))) =>
    let j := col.elim i (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt hrn)))
    match row with
    | some e => b j ^ e.val
    | none => y j ^ s)

/-- The specialized equations on the standard affine chart for coordinate `a`. -/
def chartEquations {K : Type*} [Field K] {r n : ℕ} (hrn : r < n)
    (s : ℕ) (b : Fin (n + 1) → K) (a : Fin (n + 1)) :
    Set (MvPolynomial (Fin n) K) :=
  let y := Fin.insertNth (α := fun _ => MvPolynomial (Fin n) K) a 1 MvPolynomial.X
  Set.range fun i : {i : Fin (n + 1) // r < i.val} =>
    determinantEquation hrn s (fun j => MvPolynomial.C (b j)) y i.val

/-- In coordinates given by pairing with a derivation basis, a rational form in the
`m`-th tensor power of the top differential is regular on an affine model if
its coefficient lies in the `m)-th power of the module of top differentials.
Regularity here is tested on all smooth affine models with the same function field. -/
def IsRegularPluriform {K F : Type*} [Field K] [Field F] [Algebra K F] {d : ℕ}
    (derivations : Fin d → Derivation K F F) (m : ℕ) (coefficient : F) : Prop :=
  ∀ A : Subalgebra K F, ((Algebra.Smooth K A ∧ IsFractionRing A F) →
    coefficient ∈ (Submodule.span A (Set.range fun x : Fin d → A =>
      Matrix.det (Matrix.of fun i j => derivations i (x j : F)))) ^ m)

/-- The function field is of general type when its pluricanonical ratios have full
transcendence degree. The length of a derivation basis is the dimension in
characteristic zero. -/
def IsOfGeneralType (K F : Type*) [Field K] [Field F] [Algebra K F] : Prop :=
  ∃ (d : ℕ) (derivations : Module.Basis (Fin d) F (Derivation K F F)) (m : ℕ),
    0 < m ∧ ∃ (denominator : F) (numerators : Fin d → F),
      denominator ≠ 0 ∧ IsRegularPluriform derivations m denominator ∧
      (∀ j, IsRegularPluriform derivations m (numerators j)) ∧
      AlgebraicIndependent K (fun j => numerators j / denominator)

theorem main :
    ∀ (k : Type*) [Field k] [CharZero k] (s r n : ℕ)
      (_ : 2 ≤ s) (_ : s ≤ r) (hrn : r < n) (_ : s * r + 1 + n < n * s)
      (b : Fin (n + 1) → k), (Function.Injective b →
        ∀ (a : Fin (n + 1)) (I : Ideal (MvPolynomial (Fin n) (AlgebraicClosure k)))
          [I.IsPrime],
          (chartEquations hrn s (fun j => algebraMap k (AlgebraicClosure k) (b j)) a ⊆ I →
            IsOfGeneralType (AlgebraicClosure k)
              (FractionRing (MvPolynomial (Fin n) (AlgebraicClosure k) ⧸ I)))) := by
  sorry

end OMA.S_mo_291956
