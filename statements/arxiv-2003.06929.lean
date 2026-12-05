import Mathlib

/-!
# Asymptotic behaviour of Kac polynomials

Conjecture 3.1 of Lucien Hennecart.
Source: https://arxiv.org/abs/2003.06929
-/

namespace OMA.S_arxiv_2003_06929

/-- The finite quiver after replacing each arrow by its positive multiplicity.
The entry at `i,j` is the number of arrows from `i` to `j`. -/
abbrev Arrows (n : ℕ) := Fin n → Fin n → ℕ

/-- A representation in bases of its vertex spaces. -/
abbrev QuiverRep (K : Type) {n : ℕ} (arrows : Arrows n) (d : Fin n → ℕ) :=
  ∀ i j, Fin (arrows i j) → Matrix (Fin (d j)) (Fin (d i)) K

def Isomorphic {K : Type} [Field K] {n : ℕ} {a : Arrows n} {d : Fin n → ℕ}
    (M N : QuiverRep K a d) : Prop :=
  ∃ g : ∀ i, (Matrix (Fin (d i)) (Fin (d i)) K)ˣ,
    ∀ i j k, (g j).val * M i j k = N i j k * (g i).val

/-- After base change to the algebraic closure, indecomposability says that a
nonzero representation admits only the zero and identity idempotent endomorphisms. -/
def AbsolutelyIndecomposable {K : Type} [Field K] {n : ℕ} {a : Arrows n}
    {d : Fin n → ℕ} (M : QuiverRep K a d) : Prop :=
  (∃ i, 0 < d i) ∧
    ∀ e : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (AlgebraicClosure K),
      (∀ i, e i * e i = e i) →
      (∀ i j k,
        e j * (M i j k).map (algebraMap K (AlgebraicClosure K)) =
          (M i j k).map (algebraMap K (AlgebraicClosure K)) * e i) →
      (∀ i, e i = 0) ∨ (∀ i, e i = 1)

abbrev AbsoluteRep (K : Type) [Field K] {n : ℕ} (a : Arrows n) (d : Fin n → ℕ) :=
  {M : QuiverRep K a d // AbsolutelyIndecomposable M}

abbrev IsoClasses (K : Type) [Field K] {n : ℕ} (a : Arrows n) (d : Fin n → ℕ) :=
  Quot (fun M N : AbsoluteRep K a d => Isomorphic M.val N.val)

def IsKacPolynomial {n : ℕ} (a : Arrows n) (d : Fin n → ℕ) (P : Polynomial ℤ) : Prop :=
  ∀ (K : Type) [Field K] [Finite K], P.eval (Nat.card K : ℤ) = (Nat.card (IsoClasses K a d) : ℤ)

/-- The conjectured valuation sums over imaginary vertices of the quiver,
as in Conjecture 3.1. -/
theorem main :
    ∀ (n : ℕ) (a : Arrows n) (d : Fin n → ℕ) (P : Polynomial ℤ),
      IsKacPolynomial a d P → P ≠ 0 →
      P.natTrailingDegree = ∑ i, if 0 < a i i then 1 + d i * (a i i - 1) else 0 := by
  sorry

end OMA.S_arxiv_2003_06929
