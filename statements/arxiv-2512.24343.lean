import Mathlib

/-!
# The charge function for even-dimensional partitions

Hao Feng, Tian-Shun Chen, and Kilar Zhang, *Charge functions for all
dimensional partitions*, Section IV, Conjecture.
https://arxiv.org/abs/2512.24343

The generic Calabi–Yau projection identifies lattice sites differing by an
integer diagonal shift. We index its fibers by the nonnegative representative
with some zero coordinate. Signed pole order is computed by counting the
linear factors in (III.6)–(III.11), as in (IV.2)–(IV.6).
-/

namespace OMA.S_arxiv_2512_24343

open Finset Classical

abbrev Box (n : ℕ) := Fin n → ℕ

def IsPartition {n : ℕ} (D : Finset (Box n)) : Prop :=
  ∀ ⦃a b : Box n⦄, b ∈ D → a ≤ b → a ∈ D

def diagonalShift {n : ℕ} (a : Box n) (t : ℕ) : Box n :=
  fun i => a i + t

def raise {n : ℕ} (a : Box n) (S : Finset (Fin n)) : Box n :=
  fun i => a i + if i ∈ S then 1 else 0

def lower {n : ℕ} (a : Box n) (S : Finset (Fin n)) : Box n :=
  fun i => a i - if i ∈ S then 1 else 0

def Addable {n : ℕ} (D : Finset (Box n)) (a : Box n) : Prop :=
  a ∉ D ∧ ∀ i, 0 < a i → lower a {i} ∈ D

def Removable {n : ℕ} (D : Finset (Box n)) (a : Box n) : Prop :=
  a ∈ D ∧ ∀ i, raise a {i} ∉ D

def admissible {n : ℕ} (D : Finset (Box n)) (a : Box n) (S : Finset (Fin n)) : Prop :=
  (∀ i ∈ S, 0 < a i) ∧ lower a S ∈ D

def cube {n : ℕ} (D : Finset (Box n)) (a : Box n) (S : Finset (Fin n)) : Prop :=
  raise a S ∈ D

def supports {n : ℕ} (a : Box n) : Finset (Fin n) :=
  Finset.univ.filter fun i => 0 < a i

noncomputable def count {α : Type*} (s : Finset α) (p : α → Prop) : ℤ :=
  (s.filter p).card

/-- The positive- and negative-weight terms at the first lift. A subset of
even positive size contributes a zero. A singleton contributes a pole, and
an odd subset with at least three coordinates contributes a pole precisely
when all the required boxes in the corresponding cluster are present.
A subset of size n−1 contributes two poles when its cluster is present and
one zero when its base box is present. This zero comes from the negative
single-axis factor after a diagonal shift. The full-set cluster is
impossible at a normalized site. -/
noncomputable def firstOrder {n : ℕ} (D : Finset (Box n)) (a : Box n) : ℤ :=
  let s := (supports a).powerset
  let F := admissible D a
  count s (fun S => Odd S.card ∧
      (if S.card = 1 then F S else ∀ i ∈ S, F (S.erase i))) -
    count s (fun S => S.Nonempty ∧ Even S.card ∧ F S) +
    count s (fun S => S.card + 1 = n ∧ ∀ i ∈ S, F (S.erase i)) -
    count s (fun S => S.card + 1 = n ∧ F S)

/-- Pole-order contribution at the next lift, expressed by complements in
the elementary cube above a. The two terms counting vertices and the term
counting the full star retain the coefficients in (IV.4)–(IV.6). -/
noncomputable def nextOrder {n : ℕ} (D : Finset (Box n)) (a : Box n) : ℤ :=
  let s := (Finset.univ : Finset (Fin n)).powerset
  let C := cube D a
  let U := fun S : Finset (Fin n) => ∀ i ∉ S, C (insert i S)
  count s (fun S => S.card + 1 = n ∧ C S) +
  count s (fun S => Odd S.card ∧ S.card + 1 < n ∧ U S) +
  count s (fun S => S.card = 1 ∧ U S) -
  count s (fun S => S.card = 1 ∧ C S) -
  count s (fun S => S.Nonempty ∧ Even S.card ∧ S.card < n ∧ C S) -
  (if ∀ i : Fin n, C {i} then 2 else 0)

/-- Sum of the signed factor multiplicities over the projection fiber.
The terms from the negative single-axis factors are grouped one lift
below their positive-axis counterparts. -/
noncomputable def poleOrder {n : ℕ} (D : Finset (Box n)) (a : Box n) : ℤ :=
  (if a = 0 then 1 else 0) + firstOrder D a +
    ∑ t ∈ Finset.range (D.sup (fun b => ∑ i, b i) + 1), nextOrder D (diagonalShift a t)

theorem main :
    ∀ (n : ℕ), Even n → 4 ≤ n →
      ∀ (D : Finset (Box n)), IsPartition D →
        ∀ (a : Box n), (∃ i, a i = 0) →
          poleOrder D a ≤ 1 ∧
            (poleOrder D a = 1 ↔
              ∃ t : ℕ, Addable D (diagonalShift a t) ∨ Removable D (diagonalShift a t)) := by
  sorry

end OMA.S_arxiv_2512_24343
