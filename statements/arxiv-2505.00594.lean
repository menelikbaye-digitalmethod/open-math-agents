import Mathlib

/-!
# Decomposing graphs into stable and ordered parts

Buffière and Ossona de Mendez, Conjecture 7.2 of https://arxiv.org/abs/2505.00594v2.
We use the finite relational setting of Section 2, the copying, coloring,
and interpretation normal form of transductions, and the characterization
of monadic dependence and stability in Theorem 2.1.
-/

namespace OMA.S_arxiv_2505_00594

open FirstOrder

structure Signature where
  nullary : ℕ
  unary : ℕ
  binary : ℕ

inductive Symbol (s : Signature) : ℕ → Type
  | nullary : Fin s.nullary → Symbol s 0
  | unary : Fin s.unary → Symbol s 1
  | binary : Fin s.binary → Symbol s 2

def language (s : Signature) : Language :=
  ⟨fun _ => Empty, Symbol s⟩

structure Relations (s : Signature) (V : Type) where
  nullary : Fin s.nullary → Prop
  unary : Fin s.unary → Set V
  binary : Fin s.binary → V → V → Prop

def realizes {s : Signature} {V : Type} {n : ℕ}
    (M : Relations s V) (φ : (language s).Formula (Fin n)) (x : Fin n → V) : Prop :=
  letI : (language s).Structure V :=
    { funMap := fun f _ => f.elim
      RelMap := fun r a =>
        match r with
        | .nullary i => M.nullary i
        | .unary i => a 0 ∈ M.unary i
        | .binary i => M.binary i (a 0) (a 1) }
  φ.Realize x

structure Transduction (s t : Signature) where
  copies : ℕ
  copies_pos : 0 < copies
  colors : ℕ
  domain : (language ⟨s.nullary, s.unary + colors, s.binary + 1⟩).Formula (Fin 1)
  nullary : Fin t.nullary → (language ⟨s.nullary, s.unary + colors, s.binary + 1⟩).Formula (Fin 0)
  unary : Fin t.unary → (language ⟨s.nullary, s.unary + colors, s.binary + 1⟩).Formula (Fin 1)
  binary : Fin t.binary → (language ⟨s.nullary, s.unary + colors, s.binary + 1⟩).Formula (Fin 2)

/-- The new binary relation connects distinct copies of the same original vertex. -/
def coloredCopies {s : Signature} {V : Type} {k c : ℕ}
    (M : Relations s V) (color : Fin c → Set (Fin k × V)) :
    Relations ⟨s.nullary, s.unary + c, s.binary + 1⟩ (Fin k × V) where
  nullary := M.nullary
  unary i := Fin.addCases (fun j => Prod.snd ⁻¹' M.unary j) color i
  binary i x y := Fin.lastCases (x.1 ≠ y.1 ∧ x.2 = y.2)
    (fun j => x.1 = y.1 ∧ M.binary j x.2 y.2) i

/-- The embedding labels the output vertices by the selected copies. -/
def Transduction.Produces {s t : Signature} {V W : Type}
    (T : Transduction s t) (M : Relations s V) (N : Relations t W)
    (e : W ↪ Fin T.copies × V) : Prop :=
  ∃ color : Fin T.colors → Set (Fin T.copies × V),
    let A := coloredCopies M color
    (∀ x, realizes A T.domain ![x] ↔ x ∈ Set.range e) ∧
    (∀ i, realizes A (T.nullary i) Fin.elim0 ↔ N.nullary i) ∧
    (∀ i x, realizes A (T.unary i) ![e x] ↔ x ∈ N.unary i) ∧
    (∀ i x y, realizes A (T.binary i) ![e x, e y] ↔ N.binary i x y)

abbrev FiniteStructure (s : Signature) := Σ n : ℕ, Relations s (Fin n)

def Transduces {s t : Signature} (C : Set (FiniteStructure s))
    (D : Set (FiniteStructure t)) : Prop :=
  ∃ T : Transduction s t, ∀ N ∈ D,
    ∃ M ∈ C, ∃ e : Fin N.1 ↪ Fin T.copies × Fin M.1, T.Produces M.2 N.2 e

abbrev Graph := Σ n : ℕ, SimpleGraph (Fin n)
def graphSignature : Signature := ⟨0, 0, 1⟩

def graphStructure (G : Graph) : FiniteStructure graphSignature :=
  ⟨G.1, ⟨Fin.elim0, Fin.elim0, fun _ => G.2.Adj⟩⟩

def orderStructure (n : ℕ) : FiniteStructure graphSignature :=
  ⟨n, ⟨Fin.elim0, Fin.elim0, fun _ x y => x < y⟩⟩

def MonadicallyDependent {s : Signature} (C : Set (FiniteStructure s)) : Prop :=
  ¬ Transduces C (Set.range graphStructure)

def MonadicallyStable {s : Signature} (C : Set (FiniteStructure s)) : Prop :=
  ¬ Transduces C (Set.range orderStructure)

def HasTreewidthAtMost {V : Type} (G : SimpleGraph V) (w : ℕ) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (bag : Fin n → Finset V),
    T.IsTree ∧
    (∀ v, (T.induce {i | v ∈ bag i}).Connected) ∧
    (∀ u v, G.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i) ∧
    (∀ i, (bag i).card ≤ w + 1)

def Cover {V : Type} (r : V → V → Prop) (x y : V) : Prop :=
  r x y ∧ ¬ ∃ z, r x z ∧ r z y

def coverGraph {V : Type} (r : V → V → Prop) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (Cover r x y ∨ Cover r y x)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The last binary symbol is the poset order. The last unary symbol marks the ground. -/
def modelSignature (a c b : ℕ) : Signature := ⟨a, c + 1, b + 1⟩

def stableReduct {a c b : ℕ} (M : FiniteStructure (modelSignature a c b)) :
    FiniteStructure ⟨a, c + 1, b⟩ :=
  ⟨M.1, ⟨M.2.nullary, M.2.unary, fun i => M.2.binary i.castSucc⟩⟩

def Models {a c b : ℕ} (C : Set Graph) (D : Set (FiniteStructure (modelSignature a c b))) : Prop :=
  ∃ (T : Transduction graphSignature (modelSignature a c b))
    (edge : (language (modelSignature a c b)).Formula (Fin 2)),
    ∀ G ∈ C, ∃ M ∈ D, ∃ e : Fin M.1 ↪ Fin T.copies × Fin G.1,
      T.Produces (graphStructure G).2 M.2 e ∧
      let ground := M.2.unary (Fin.last c)
      Set.BijOn (fun x => (e x).2) ground Set.univ ∧
      ∀ x ∈ ground, ∀ y ∈ ground,
        realizes M.2 edge ![x, y] ↔ G.2.Adj (e x).2 (e y).2

theorem main : ∀ C : Set Graph,
    MonadicallyDependent (graphStructure '' C) →
    ∃ (a c b w : ℕ) (D : Set (FiniteStructure (modelSignature a c b))),
      MonadicallyDependent D ∧
      MonadicallyStable (stableReduct '' D) ∧
      (∀ M ∈ D, let r := M.2.binary (Fin.last b)
        Std.Irrefl r ∧ IsTrans _ r ∧ HasTreewidthAtMost (coverGraph r) w) ∧
      Models C D := by
  sorry

end OMA.S_arxiv_2505_00594
