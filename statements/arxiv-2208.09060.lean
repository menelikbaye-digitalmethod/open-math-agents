import Mathlib

/-!
The complete-characterization conjecture in "On toral posets and contact Lie
algebras" (https://arxiv.org/abs/2208.09060), stated separately as Conjectures
28 and 51. The incidence algebra is represented by supported matrices.
The contact predicate is the equivalent radical criterion of Lemma 5.
The toral predicate follows Definitions 8, 12 and 19, with the identifications
from Table 1 and the reflexive transitive closure of the two glued orders.
-/

open Set Matrix

namespace OMA.S_arxiv_2208_09060

abbrev Order (n : ℕ) := PartialOrder (Fin n)
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Form (n : ℕ) := Mat n →ₗ[ℂ] ℂ

def leRel {n : ℕ} (P : Order n) : Fin n → Fin n → Prop := P.le

def naturallyLabeled {n : ℕ} (P : Order n) : Prop :=
  ∀ a b, leRel P a b → a ≤ b

def ltRel {n : ℕ} (P : Order n) (a b : Fin n) : Prop :=
  leRel P a b ∧ a ≠ b

def minimal {n : ℕ} (P : Order n) (a : Fin n) : Prop :=
  ∀ b, leRel P b a → b = a

def maximal {n : ℕ} (P : Order n) (a : Fin n) : Prop :=
  ∀ b, leRel P a b → b = a

def extreme {n : ℕ} (P : Order n) : Set (Fin n) := {a | minimal P a ∨ maximal P a}

def comparable {n : ℕ} (P : Order n) (a b : Fin n) : Prop := leRel P a b ∨ leRel P b a

def comparabilityGraph {n : ℕ} (P : Order n) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ comparable P a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def incidence {n : ℕ} (P : Order n) (X : Mat n) : Prop :=
  ∀ i j, ¬ leRel P i j → X i j = 0

def typeA {n : ℕ} (P : Order n) (X : Mat n) : Prop :=
  incidence P X ∧ X.trace = 0

def bracket {n : ℕ} (X Y : Mat n) : Mat n := X * Y - Y * X

def radical {n : ℕ} (P : Order n) (φ : Form n) (X : Mat n) : Prop :=
  typeA P X ∧ ∀ Y, typeA P Y → φ (bracket X Y) = 0

def frobeniusForm {n : ℕ} (P : Order n) (φ : Form n) : Prop :=
  ∀ X, radical P φ X → X = 0

def contactForm {n : ℕ} (P : Order n) (φ : Form n) : Prop :=
  ∃ B, typeA P B ∧ φ B ≠ 0 ∧ ∀ X, radical P φ X ↔ ∃ c : ℂ, X = c • B

def frobenius {n : ℕ} (P : Order n) : Prop := ∃ φ, frobeniusForm P φ
def contact {n : ℕ} (P : Order n) : Prop := ∃ φ, contactForm P φ

def binarySpectrum {n : ℕ} (P : Order n) (φ : Form n) : Prop :=
  ∃ B : Mat n, typeA P B ∧ (∀ Y, typeA P Y → φ (bracket B Y) = φ Y) ∧
    ∃ (k : ℕ) (e : Fin (k + k) → Mat n) (C : Matrix (Fin (k + k)) (Fin (k + k)) ℂ),
      LinearIndependent ℂ e ∧
      (∀ X, typeA P X ↔ X ∈ Submodule.span ℂ (range e)) ∧
      (∀ j, bracket B (e j) = ∑ i, C i j • e i) ∧
      C.charpoly = Polynomial.X ^ k * (Polynomial.X - 1) ^ k

def formCoefficients {n : ℕ} (S : Finset (Fin n × Fin n)) (φ : Form n) : Prop :=
  ∀ X, φ X = ∑ e ∈ S, X e.1 e.2

def smallGraph {n : ℕ} (S : Finset (Fin n × Fin n))
    (h : ∀ e ∈ S, e.1 ≠ e.2) : SimpleGraph (Fin n) where
  Adj a b := (a, b) ∈ S ∨ (b, a) ∈ S
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a ha => h (a, a) (ha.elim id id) rfl⟩

def sources {n : ℕ} (S : Finset (Fin n × Fin n)) : Set (Fin n) :=
  {a | (∃ b, (a, b) ∈ S) ∧ ∀ b, (b, a) ∉ S}

def sinks {n : ℕ} (S : Finset (Fin n × Fin n)) : Set (Fin n) :=
  {a | (∃ b, (b, a) ∈ S) ∧ ∀ b, (a, b) ∉ S}

def small {n : ℕ} (P : Order n) (S : Finset (Fin n × Fin n)) : Prop :=
  ∃ h : ∀ e ∈ S, ltRel P e.1 e.2,
    (smallGraph S (fun e he => (h e he).2)).IsTree ∧
    (∀ a b, a ∈ sources S → leRel P b a → b ∈ sources S) ∧
    (∀ a b, a ∈ sinks S → leRel P a b → b ∈ sinks S) ∧
    (∀ a, a ∈ sources S ∨ a ∈ sinks S) ∧
    (∀ a ∈ extreme P, ∀ b ∈ extreme P, ltRel P a b → (a, b) ∈ S)

def toralPair {n : ℕ} (P : Order n) : Prop :=
  ((extreme P).ncard = 2 ∨ (extreme P).ncard = 3) ∧
  ∃ (S : Finset (Fin n × Fin n)) (φ : Form n),
    naturallyLabeled P ∧ formCoefficients S φ ∧ frobeniusForm P φ ∧ binarySpectrum P φ ∧ small P S ∧
    ∀ X, incidence P X →
      (∀ Y, incidence P Y → φ (bracket X Y) = 0) →
      (∀ i j, X i i = X j j) ∧ (∀ i j, ltRel P i j → X i j = 0)

def contactToralPair {n : ℕ} (P : Order n) : Prop :=
  ((extreme P).ncard = 2 ∨ (extreme P).ncard = 3) ∧
  (comparabilityGraph P).Connected ∧
  ∃ (h : 0 < n) (S : Finset (Fin n × Fin n)) (φ : Form n),
    naturallyLabeled P ∧ formCoefficients (insert (⟨0, h⟩, ⟨0, h⟩) S) φ ∧ contactForm P φ ∧ small P S

def sameSide {n m : ℕ} (Q : Order n) (S : Order m) (x : Fin n) (a : Fin m) : Prop :=
  (minimal Q x ∧ minimal S a) ∨ (maximal Q x ∧ maximal S a)

def tableRule {n : ℕ} (x y z : Option (Fin n)) : Prop :=
  (x = none ∧ y.isSome ∧ z = none) ∨                      -- A1
  (x = none ∧ y = none ∧ z.isSome) ∨                      -- A2
  (x = none ∧ y.isSome ∧ z.isSome) ∨                      -- B
  (x.isSome ∧ y = none ∧ z = none) ∨                      -- C
  (x.isSome ∧ y.isSome ∧ z = none) ∨                      -- D1 or E1
  (x.isSome ∧ y = none ∧ z.isSome) ∨                      -- D2 or E2
  (x.isSome ∧ y.isSome ∧ z.isSome)                        -- F, G1, G2 or H

def glued {n m k : ℕ} (Q : Order n) (S : Order m) (P : Order k) : Prop :=
  ∃ (f : Fin n ↪ Fin k) (g : Fin m ↪ Fin k),
    naturallyLabeled P ∧ range f ∪ range g = univ ∧ range f ≠ univ ∧
    (∃ (c a₁ : Fin m) (a₂ : Option (Fin m)) (x y z : Option (Fin n)),
      (match a₂ with
        | none => extreme S = {c, a₁} ∧ ltRel S c a₁ ∧ z = none
        | some a => extreme S = {c, a₁, a} ∧ a₁ ≠ a ∧
            ((ltRel S c a₁ ∧ ltRel S c a) ∨ (ltRel S a₁ c ∧ ltRel S a c))) ∧
      tableRule x y z ∧
      (∀ i, x = some i → sameSide Q S i c) ∧
      (∀ i, y = some i → sameSide Q S i a₁) ∧
      (∀ i, z = some i → ∃ a, a₂ = some a ∧ sameSide Q S i a) ∧
      (∀ i j, f i = g j ↔ (x = some i ∧ j = c) ∨ (y = some i ∧ j = a₁) ∨
        (z = some i ∧ a₂ = some j))) ∧
    ∀ u v, leRel P u v ↔ Relation.ReflTransGen
      (fun s t => (∃ i j, f i = s ∧ f j = t ∧ leRel Q i j) ∨
        (∃ i j, g i = s ∧ g j = t ∧ leRel S i j)) u v

inductive Toral : (n : ℕ) → Order n → Prop
  | start {n} {P : Order n} : toralPair P ∨ contactToralPair P → Toral n P
  | extend {n m k} {Q : Order n} {S : Order m} {P : Order k} :
      Toral n Q → (toralPair S ∨ contactToralPair S) → glued Q S P → Toral k P

def disjointSum {n a b : ℕ} (P : Order n) (A : Order a) (B : Order b) : Prop :=
  ∃ e : Fin a ⊕ Fin b ≃ Fin n, ∀ x y, leRel P (e x) (e y) ↔
    match x, y with
    | .inl i, .inl j => leRel A i j
    | .inr i, .inr j => leRel B i j
    | _, _ => False

def Characterization : Prop :=
  (∀ n (P : Order n), 0 < n → naturallyLabeled P →
    (comparabilityGraph P).Connected → contact P → Toral n P) ∧
  (∀ n (P : Order n), 0 < n → naturallyLabeled P → ¬ (comparabilityGraph P).Connected →
    (contact P ↔ ∃ (a b : ℕ) (A : Order a) (B : Order b),
      frobenius A ∧ Toral a A ∧ frobenius B ∧ Toral b B ∧ disjointSum P A B))

theorem main : Characterization := by sorry

end OMA.S_arxiv_2208_09060
