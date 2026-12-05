import Mathlib

/-!
# Kantor's conjecture on flag-transitive generalized quadrangles

Source: https://arxiv.org/html/2610.38819v1#S1
Credit: @kumagi

The target is the conjecture quoted in Section 1. Theorem 1 of the paper
establishes the case with the additional point and line primitivity assumptions.
The classical families are those in Table 2.1. The two exceptional examples
use the affine hyperoval construction T₂* from arXiv:1406.6445, Section 2.
The Lunelli–Sce coordinates and field generator follow Section 7.3 of
https://backoffice.biblio.ugent.be/download/987539/1017495.
-/

namespace OMA.S_arxiv_2610_38819

/-- The thick quadrangle axioms for a finite point-line incidence relation. -/
def IsThickGQ {P L : Type} (I : P → L → Prop) : Prop :=
  Nonempty P ∧ Nonempty L ∧
  ∃ s t : ℕ, 2 ≤ s ∧ 2 ≤ t ∧
    (∀ l : L, {p : P | I p l}.ncard = s + 1) ∧
    (∀ p : P, {l : L | I p l}.ncard = t + 1) ∧
    (∀ p q : P, p ≠ q → ∀ l m : L, I p l → I q l → I p m → I q m → l = m) ∧
    (∀ p l, ¬ I p l → ∃! q : P, I q l ∧ ∃ m : L, I p m ∧ I q m)

/-- A single subgroup preserves incidence and acts transitively on incident pairs. -/
def HasFlagTransitiveGroup {P L : Type} (I : P → L → Prop) : Prop :=
  ∃ G : Subgroup (Equiv.Perm P × Equiv.Perm L),
    (∀ g : G, ∀ p l, I (g.val.1 p) (g.val.2 l) ↔ I p l) ∧
    (∀ p p' l l', I p l → I p' l' →
      ∃ g : G, g.val.1 p = p' ∧ g.val.2 l = l')

/-- Isomorphism of incidence structures, preserving the two sorts. -/
def Isomorphic {P L P' L' : Type}
    (I : P → L → Prop) (J : P' → L' → Prop) : Prop :=
  ∃ (eP : P ≃ P') (eL : L ≃ L'), ∀ p l, I p l ↔ J (eP p) (eL l)

/-- For a predicate on subspaces, the polar geometry uses inclusion of
admissible one-dimensional subspaces in admissible two-dimensional subspaces. -/
def PolarIncidence {K : Type} [Field K] {n : ℕ}
    (A : Submodule K (Fin n → K) → Prop)
    (p : {U : Submodule K (Fin n → K) // Module.finrank K U = 1 ∧ A U})
    (l : {U : Submodule K (Fin n → K) // Module.finrank K U = 2 ∧ A U}) : Prop :=
  p.val ≤ l.val

def Symplectic {K : Type} [Field K] (U : Submodule K (Fin 4 → K)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U,
    x 0 * y 1 - x 1 * y 0 + x 2 * y 3 - x 3 * y 2 = 0

def Parabolic {K : Type} [Field K] (U : Submodule K (Fin 5 → K)) : Prop :=
  ∀ x ∈ U, x 0 * x 1 + x 2 * x 3 + x 4 ^ 2 = 0

/-- The first four coordinates form two hyperbolic pairs. The last two use
an anisotropic binary form when X² + X + c has no root in K. -/
def Elliptic {K : Type} [Field K] (c : K) (U : Submodule K (Fin 6 → K)) : Prop :=
  ∀ x ∈ U, x 0 * x 1 + x 2 * x 3 + x 4 ^ 2 + x 4 * x 5 + c * x 5 ^ 2 = 0

/-- Over a field of size q², the diagonal Hermitian form uses conjugation x ↦ x^q. -/
def Hermitian {K : Type} [Field K] {n : ℕ} (q : ℕ)
    (U : Submodule K (Fin n → K)) : Prop :=
  ∀ x ∈ U, ∑ i, x i ^ q * x i = 0

/-- The five polar constructions in Table 2.1, with the sixth (the dual
Hermitian geometry) accounted for by taking duals in the conjecture. -/
def IsClassical {P L : Type} (I : P → L → Prop) : Prop :=
  ∃ (K : Type) (inst : Field K),
    letI := inst
    Finite K ∧
    (Isomorphic I (PolarIncidence (Symplectic (K := K))) ∨
     Isomorphic I (PolarIncidence (Parabolic (K := K))) ∨
     (∃ c : K, (∀ x : K, x ^ 2 + x + c ≠ 0) ∧
       Isomorphic I (PolarIncidence (Elliptic c))) ∨
     (∃ q : ℕ, IsPrimePow q ∧ Nat.card K = q ^ 2 ∧
       (Isomorphic I (PolarIncidence (Hermitian (K := K) (n := 4) q)) ∨
        Isomorphic I (PolarIncidence (Hermitian (K := K) (n := 5) q)))))

/-- Vector representatives for an o-polynomial hyperoval in the plane at
infinity. A vector's actual affine direction is its one-dimensional span. -/
def HyperovalVector {K : Type} [Field K] (f : K → K) (v : Fin 3 → K) : Prop :=
  v = ![1, 0, 0] ∨ v = ![0, 1, 0] ∨ ∃ x : K, v = ![x, f x, 1]

/-- Lines in T₂*(H) are affine lines with a direction represented in H.
Using subsets identifies the different choices of base point on a line. -/
def HyperovalLine {K : Type} [Field K] (f : K → K) (S : Set (Fin 3 → K)) : Prop :=
  ∃ a v : Fin 3 → K, HyperovalVector f v ∧ S = Set.range (fun r : K => a + r • v)

def HyperovalIncidence {K : Type} [Field K] (f : K → K)
    (p : Fin 3 → K) (l : {S : Set (Fin 3 → K) // HyperovalLine f S}) : Prop :=
  p ∈ l.val

/-- The o-polynomial of the Lunelli–Sce hyperoval over the field of size 16. -/
def LunelliSce {K : Type} [Field K] (η x : K) : K :=
  x ^ 12 + x ^ 10 + η ^ 11 * x ^ 8 + x ^ 6 + η ^ 2 * x ^ 4 + η ^ 9 * x ^ 2

/-- The regular hyperoval over the field of size 4 yields GQ(3,5).
The specified hyperoval over the field of size 16 yields the example of order (15,17). -/
def IsSporadic {P L : Type} (I : P → L → Prop) : Prop :=
  ∃ (K : Type) (inst : Field K),
    letI := inst
    ((Nat.card K = 4 ∧ Isomorphic I (HyperovalIncidence (fun x : K => x ^ 2))) ∨
     (Nat.card K = 16 ∧ ∃ η : K, IsPrimitiveRoot η 15 ∧ η ^ 4 = η + 1 ∧
       Isomorphic I (HyperovalIncidence (LunelliSce η))))

/-- Kantor's conjecture, with duality given by exchanging points and lines. -/
theorem main :
    ∀ (P L : Type) [Finite P] [Finite L] (I : P → L → Prop),
      IsThickGQ I → HasFlagTransitiveGroup I →
        IsClassical I ∨ IsSporadic I ∨
          IsClassical (Function.swap I) ∨ IsSporadic (Function.swap I) := by
  sorry

end OMA.S_arxiv_2610_38819
