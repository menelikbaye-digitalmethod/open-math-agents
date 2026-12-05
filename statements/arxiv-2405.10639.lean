import Mathlib

/-!
# Families with Reimer's conditions that fail abundance, with large member sets

Source: Kengbo Lu and Abigail Raz, *Note on the union-closed sets conjecture and Reimer's average
set size theorem*,
arXiv:2405.10639. https://arxiv.org/abs/2405.10639

The abstract: Reimer showed that every union-closed family satisfies certain conditions
(Reimer's conditions). It is natural to ask whether all families satisfying Reimer's conditions
meet the abundance condition (Conjecture 2 of the paper, posed in Gowers' polymath project);
Raz gave a minimal counterexample. The paper gives a general method to construct infinitely
many such counterexamples with any fixed lower bound on the size of the member sets.

This file states that result: for every `m ≥ 1` there is a family satisfying Reimer's
conditions that fails the abundance condition and all of whose members have at least `m`
elements.

## Encoding

The ground set `[n]` is `Fin n`, and a family is a `Finset (Finset (Fin n))`.

* Definition 1.1 (abundance): some element belongs to at least half of the sets of the
  family, written `S.card ≤ 2 * #{A ∈ S | i ∈ A}`.
* Definition 1.2 (filter): `F ⊆ P([n])` with `F ∈ F` and `i ∈ [n]` implying `F ∪ {i} ∈ F`.
* Definition 2 (Reimer's conditions): there are a filter `F` and a bijection `A ↦ F_A` from
  `S` to `F` with `A ⊆ F_A` (subset condition) and, for distinct `A, B ∈ S`, the intervals
  `[A, F_A] = {C | A ⊆ C ⊆ F_A}` and `[B, F_B]` disjoint (non-interference condition). The
  bijection is a function `φ` on finite sets with `Set.BijOn φ S F`.

The lower bound `m ≥ 1` on the member sets excludes the trivial family `{∅}`, so every family
produced is non-trivial; non-emptiness is also stated.
-/

namespace OMA.S_arxiv_2405_10639

/-- A filter in the sense of the paper: closed under adding one element. -/
def IsFilter {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ i : Fin n, insert i A ∈ F

/-- Reimer's conditions (Definition 2 of arXiv:2405.10639). -/
def ReimerConditions {n : ℕ} (S : Finset (Finset (Fin n))) : Prop :=
  ∃ F : Finset (Finset (Fin n)), IsFilter F ∧
    ∃ φ : Finset (Fin n) → Finset (Fin n),
      Set.BijOn φ (S : Set (Finset (Fin n))) (F : Set (Finset (Fin n))) ∧
      (∀ A ∈ S, A ⊆ φ A) ∧
      ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ∀ C : Finset (Fin n),
        ¬ (A ⊆ C ∧ C ⊆ φ A ∧ B ⊆ C ∧ C ⊆ φ B)

/-- The abundance condition: some element lies in at least half of the sets. -/
def Abundant {n : ℕ} (S : Finset (Finset (Fin n))) : Prop :=
  ∃ i : Fin n, S.card ≤ 2 * (S.filter (fun A => i ∈ A)).card

/-- arXiv:2405.10639: for every lower bound `m ≥ 1` there is a non-empty family satisfying
Reimer's conditions, failing the abundance condition, all of whose members have at least `m`
elements. -/
theorem main : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, ∃ S : Finset (Finset (Fin n)),
    S.Nonempty ∧ ReimerConditions S ∧ ¬ Abundant S ∧ ∀ A ∈ S, m ≤ A.card := by
  sorry

end OMA.S_arxiv_2405_10639
