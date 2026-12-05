import Mathlib

/-!
# Finite nonabelian groups with locally commuting presentations

Source: https://mathoverflow.net/questions/317286
Credit: @harryxo

The restated question asks whether there are finite nonabelian groups admitting a locally
commuting presentation, other than the Pauli groups on n qubits for n at least two.
A presentation is locally commuting if any two distinct generators appearing in a
relation have their commutator among the relations.

Formalization notes:
* The generators of a finite presentation are indexed by `Fin k`. Each relator is a
  list of signed generators, with `true` denoting the positive sign. Keeping the lists
  records which generators appear before free reduction.
* `PresentedGroup` takes the quotient by the normal closure of the relators.
* `Pauli n` records the two vectors and the top-right entry of the block matrix
  displayed in the question. Its multiplication is block matrix multiplication
  over the field with two elements.
* The last condition excludes multiplicative isomorphisms with all the indicated
  Pauli groups. A disproof would rule out every finite presentation of this kind.
-/

namespace OMA.S_mo_317286

def commWord {k : ℕ} (a b : Fin k) : List (Fin k × Bool) :=
  [(a, true), (b, true), (a, false), (b, false)]

def LocallyCommuting {k : ℕ} (rels : List (List (Fin k × Bool))) : Prop :=
  ∀ w ∈ rels, ∀ a b : Fin k, a ≠ b →
    a ∈ w.map Prod.fst → b ∈ w.map Prod.fst → commWord a b ∈ rels

abbrev Presented {k : ℕ} (rels : List (List (Fin k × Bool))) :=
  PresentedGroup (FreeGroup.mk '' {w | w ∈ rels})

structure Pauli (n : ℕ) where
  a : Fin n → ZMod 2
  b : Fin n → ZMod 2
  c : ZMod 2

def dot {n : ℕ} (a b : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i, a i * b i

def pauliMul {n : ℕ} (x y : Pauli n) : Pauli n :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c + dot x.a y.b⟩

def pauliOne (n : ℕ) : Pauli n := ⟨0, 0, 0⟩

def pauliInv {n : ℕ} (x : Pauli n) : Pauli n :=
  ⟨-x.a, -x.b, -x.c + dot x.a x.b⟩

instance (n : ℕ) : Group (Pauli n) where
  mul := pauliMul
  one := pauliOne n
  inv := pauliInv
  mul_assoc x y z := by
    change pauliMul (pauliMul x y) z = pauliMul x (pauliMul y z)
    simp only [pauliMul, add_assoc]
    congr 1
    simp only [dot, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  one_mul x := by
    change pauliMul (pauliOne n) x = x
    cases x
    simp [pauliMul, pauliOne, dot]
  mul_one x := by
    change pauliMul x (pauliOne n) = x
    cases x
    simp [pauliMul, pauliOne, dot]
  inv_mul_cancel x := by
    change pauliMul (pauliInv x) x = pauliOne n
    have h (t : ZMod 2) : t + t = 0 := by
      rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
    simpa [pauliMul, pauliInv, pauliOne, dot, Finset.sum_neg_distrib, add_assoc] using
      h (x.c + ∑ i, x.a i * x.b i)

theorem main : ∃ (k : ℕ) (rels : List (List (Fin k × Bool))),
    LocallyCommuting rels ∧ Finite (Presented rels) ∧
    (∃ x y : Presented rels, x * y ≠ y * x) ∧
    ∀ n ≥ 2, ¬ Nonempty (Presented rels ≃* Pauli n) := by
  sorry

end OMA.S_mo_317286
