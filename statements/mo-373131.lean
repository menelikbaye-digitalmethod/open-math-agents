import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation

/-!
# Cartan matrices of combinatorial algebras
Source: https://mathoverflow.net/questions/373131
Credit: @titxue

We use a full basis presentation of a split basic Schurian bound quiver algebra
over its field. In topological order C(i,j) records the dimension of e_i A e_j,
a Boolean since each such space has dimension at most one. Choose a nonzero
basis element u_ij in each supported corner, with u_ii the vertex idempotent.
Products with mismatched inner indices vanish. The other products take the
form u_ij u_jk = t_ijk u_ik, with zero for any missing corner. The two unit
laws and the scalar associativity law below are exactly the algebra axioms.
Conversely the table defines an algebra on these coordinates. Its off-diagonal
ideal is nilpotent by triangularity, and its quotient is a product of copies of
the field. It therefore gives a split basic acyclic bound quiver algebra.

In A e_j the socle is the sum of exactly the basis corners annihilated on the
left by every off-diagonal corner. Each contributes one simple. The right
condition is the analogous one for e_i A. Connectivity is that of the
underlying undirected support. Its components agree with the quiver's.

Question 1 requests examples. Question 2 is the first conjunct: an algebra
isomorphism may be any multiplicative unital linear equivalence. Question 3
is expressed by an explicit finite recognition test: guess the nonzero
products and test the unit, associativity and two socle conditions on indices.
-/

namespace OMA.S_mo_373131

abbrev Pattern (n : ℕ) := Fin n → Fin n → Bool
abbrev Table (n : ℕ) (K : Type) := Fin n → Fin n → Fin n → K

def shape {n : ℕ} (C : Pattern n) : Prop :=
  0 < n ∧ (∀ i, C i i = true) ∧ (∀ i j, C i j = true → i ≤ j) ∧
    ∀ i j, Relation.EqvGen (fun x y => C x y = true) i j

def supportRules {n : ℕ} (C : Pattern n) (P : Fin n → Fin n → Fin n → Prop) : Prop :=
  (∀ i j k, P i j k → C i j = true ∧ C j k = true ∧ C i k = true) ∧
  (∀ j, ∃! i, C i j = true ∧ ∀ h, h ≠ i → ¬ P h i j) ∧
  (∀ i, ∃! j, C i j = true ∧ ∀ h, h ≠ j → ¬ P i j h)

def algebraTable {n : ℕ} {K : Type} [Field K] (C : Pattern n) (t : Table n K) : Prop :=
  supportRules C (fun i j k => t i j k ≠ 0) ∧
  (∀ i j, t i i j = if C i j then 1 else 0) ∧
  (∀ i j, t i j j = if C i j then 1 else 0) ∧
  ∀ i j k l, t i j k * t i k l = t j k l * t i j l

def certificate {n : ℕ} (C : Pattern n) (b : Table n Bool) : Prop :=
  supportRules C (fun i j k => b i j k = true) ∧
  (∀ i j, b i i j = C i j) ∧ (∀ i j, b i j j = C i j) ∧
  ∀ i j k l, (b i j k && b i k l) = (b j k l && b i j l)

abbrev Carrier {n : ℕ} (C : Pattern n) (K : Type) :=
  {ij : Fin n × Fin n // C ij.1 ij.2 = true} → K

def coeff {n : ℕ} {C : Pattern n} {K : Type} [Field K]
    (x : Carrier C K) (i j : Fin n) : K :=
  if h : C i j = true then x ⟨(i,j),h⟩ else 0

def product {n : ℕ} {C : Pattern n} {K : Type} [Field K]
    (t : Table n K) (x y : Carrier C K) : Carrier C K :=
  fun ij => ∑ k, coeff x ij.val.1 k * coeff y k ij.val.2 * t ij.val.1 k ij.val.2

def unitVec {n : ℕ} (C : Pattern n) (K : Type) [Field K] : Carrier C K :=
  fun ij => if ij.val.1 = ij.val.2 then 1 else 0

def isomorphic {n m : ℕ} {K : Type} [Field K] (C : Pattern n) (D : Pattern m)
    (t : Table n K) (u : Table m K) : Prop :=
  ∃ f : Carrier C K ≃ₗ[K] Carrier D K, f (unitVec C K) = unitVec D K ∧
    ∀ x y, f (product t x y) = product u (f x) (f y)

def sameCartan {n m : ℕ} (C : Pattern n) (D : Pattern m) : Prop :=
  ∃ p : Fin n ≃ Fin m, ∀ i j, C i j = D (p i) (p j)

theorem main :
    (∀ (K : Type) [Field K] (n m : ℕ) (C : Pattern n) (D : Pattern m)
      (t : Table n K) (u : Table m K), shape C → shape D →
      algebraTable C t → algebraTable D u → (isomorphic C D t u ↔ sameCartan C D)) ∧
    (∀ (K : Type) [Field K] (n : ℕ) (C : Pattern n), shape C →
      ((∃ t : Table n K, algebraTable C t) ↔ ∃ b : Table n Bool, certificate C b)) := by
  sorry

end OMA.S_mo_373131
