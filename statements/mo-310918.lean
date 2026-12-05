import Mathlib

/-!
# Bad forcing permutations

Source: https://mathoverflow.net/questions/310918
Question by Vladimir Kanovei. Will Brian suggested alternating first bits in
https://mathoverflow.net/questions/310918#comment775077_310918.

A condition in the finite-support product of countably many Cohen forcings is
a finite consistent set of triples (row, column, bit). A real array is generic
over a family M of forcing tests when it meets every dense test in M. This is
the usual external characterization of Cohen genericity over a ground model.

P lists the permutations in the ground model, including the identity. The two
displayed kinds of tests belong to any ground model containing the parameters:
one requests a fresh row with a given first bit, and the other asks that the
first bits along a fixed ground-model permutation disagree somewhere with
alternation. Their density is part of the conclusion.

The exhibited reindexing is specified by a single arithmetic formula in the
generic array, so it belongs to the forcing extension. The theorem proves
that it lies outside P and that its reindexed array is not generic.
-/

namespace OMA.S_mo_310918

abbrev ArrayBits := ℕ → ℕ → Bool
abbrev Assignment := ℕ × ℕ × Bool
def compatible (x : ArrayBits) (s : Finset Assignment) : Prop :=
  ∀ t ∈ s, x t.1 t.2.1 = t.2.2
abbrev Condition := {s : Finset Assignment // ∃ x : ArrayBits, compatible x s}

def DenseTest (D : Set Condition) : Prop :=
  ∀ p : Condition, ∃ q ∈ D, p.val ⊆ q.val
def Generic (M : Set (Set Condition)) (x : ArrayBits) : Prop :=
  ∀ D ∈ M, DenseTest D → ∃ p ∈ D, compatible x p.val

def altBit (j : ℕ) : Bool := decide (j % 2 = 1)
def fresh (b : Bool) (N : ℕ) : Set Condition :=
  {p | ∃ j, N < j ∧ (j, 0, b) ∈ p.val}
def differs (σ : Equiv.Perm ℕ) : Set Condition :=
  {p | ∃ j, (σ j, 0, !(altBit j)) ∈ p.val}

theorem main :
    (∀ b N, DenseTest (fresh b N)) ∧
    (∀ σ, DenseTest (differs σ)) ∧
    ∀ (M : Set (Set Condition)) (P : Set (Equiv.Perm ℕ)),
      Equiv.refl ℕ ∈ P → (∀ b N, fresh b N ∈ M) → (∀ σ ∈ P, differs σ ∈ M) →
      ∀ x : ArrayBits, Generic M x →
      ∃ π : Equiv.Perm ℕ,
        (∀ j, π j = Nat.nth (fun i => x i 0 = altBit j) (j / 2)) ∧
        (∀ j, x (π j) 0 = altBit j) ∧ π ∉ P ∧
        ¬ Generic M (fun i => x (π i)) := by
  sorry

end OMA.S_mo_310918
