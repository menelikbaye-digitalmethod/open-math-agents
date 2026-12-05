import Mathlib

/-!
# Is the centroid property equivalent to the middle line property of the triangle?

Source: https://mathoverflow.net/questions/437949 (Taras Banakh, CC BY-SA 4.0).
Credit: @jeremyfo

The source: "By a Tarski plane I understand a set `X` endowed with a betweenness relation
`B ⊆ X³` and a congruence relation `≡ ⊆ X² × X²` satisfying all Tarski axioms except for the
Continuity Axiom and the Axiom of Euclid." Write `M x y z` (`y` is a midpoint between `x` and
`z`) if `B x y z` and `xy ≡ yz`. Two weak versions of the parallel postulate:

* (ML) `∀ a b c x y z, (M a x b ∧ M b y c ∧ M c z a) → xy ≡ az`
  (the middle line of a triangle is half of the base);
* (CE) `∀ a b c, ∃ p q x y, M a p c ∧ M b q c ∧ B a x q ∧ M p x y ∧ M x y b`
  (the centroid divides the medians in ratio `1 : 2`).

"Question 1. Is (ML) equivalent to (CE)?"

`main` states the positive answer to Question 1: in every Tarski plane, (ML) holds if and only
if (CE) holds.

Reading choices, where the source leaves something implicit:
* "All Tarski axioms except Continuity and Euclid" are the axioms A1–A9 of the plane in the
  system of Schwabhäuser, Szmielew and Tarski: reflexivity, transitivity and identity for
  congruence, segment construction, the five-segment axiom, identity for betweenness, the
  inner form of the Pasch axiom, and the lower and upper dimension axioms for dimension two.
* `Cong a b c d` stands for `ab ≡ cd`.

Status (not part of the statement): no answer was posted. The author can prove that (ML)
implies (CE) under the Archimedes axiom.

Not stated here: Question 2 of the source (whether (ML) implies (CE)), which is one half of
the statement.
-/

namespace OMA.S_mo_437949

/-- A Tarski plane: a betweenness relation `B` and a congruence relation `Cong`
(`Cong a b c d` for `ab ≡ cd`) satisfying Tarski's axioms A1–A9, that is, all axioms of the
plane except the axiom of Euclid and the continuity axiom. -/
structure IsTarskiPlane {X : Type*} (B : X → X → X → Prop) (Cong : X → X → X → X → Prop) :
    Prop where
  /-- A1: reflexivity of congruence. -/
  cong_pseudo_refl : ∀ a b, Cong a b b a
  /-- A2: transitivity of congruence. -/
  cong_inner_trans : ∀ a b p q r s, Cong a b p q → Cong a b r s → Cong p q r s
  /-- A3: identity of congruence. -/
  cong_identity : ∀ a b c, Cong a b c c → a = b
  /-- A4: segment construction. -/
  segment_construction : ∀ q a b c, ∃ x, B q a x ∧ Cong a x b c
  /-- A5: the five-segment axiom. -/
  five_segment : ∀ a b c d a' b' c' d', a ≠ b → B a b c → B a' b' c' →
    Cong a b a' b' → Cong b c b' c' → Cong a d a' d' → Cong b d b' d' → Cong c d c' d'
  /-- A6: identity of betweenness. -/
  between_identity : ∀ a b, B a b a → a = b
  /-- A7: the inner Pasch axiom. -/
  inner_pasch : ∀ a b c p q, B a p c → B b q c → ∃ x, B p x b ∧ B q x a
  /-- A8: lower dimension axiom (there are three non-collinear points). -/
  lower_dim : ∃ a b c, ¬ B a b c ∧ ¬ B b c a ∧ ¬ B c a b
  /-- A9: upper dimension axiom (the dimension is at most two). -/
  upper_dim : ∀ a b c p q, Cong a p a q → Cong b p b q → Cong c p c q → p ≠ q →
    B a b c ∨ B b c a ∨ B c a b

/-- `y` is a midpoint between `x` and `z`. -/
def Mid {X : Type*} (B : X → X → X → Prop) (Cong : X → X → X → X → Prop) (x y z : X) : Prop :=
  B x y z ∧ Cong x y y z

/-- (ML): the middle line of a triangle is congruent to half of the base. -/
def ML {X : Type*} (B : X → X → X → Prop) (Cong : X → X → X → X → Prop) : Prop :=
  ∀ a b c x y z, Mid B Cong a x b → Mid B Cong b y c → Mid B Cong c z a → Cong x y a z

/-- (CE): the centroid divides the medians of a triangle in ratio `1 : 2`. -/
def CE {X : Type*} (B : X → X → X → Prop) (Cong : X → X → X → X → Prop) : Prop :=
  ∀ a b c, ∃ p q x y,
    Mid B Cong a p c ∧ Mid B Cong b q c ∧ B a x q ∧ Mid B Cong p x y ∧ Mid B Cong x y b

universe u

theorem main :
    ∀ (X : Type u) (B : X → X → X → Prop) (Cong : X → X → X → X → Prop),
      IsTarskiPlane B Cong → (ML B Cong ↔ CE B Cong) := by
  sorry

end OMA.S_mo_437949
