import Mathlib

/-!
# Deciding isomorphism between graphs interpreted in the pure set

Source: https://mathoverflow.net/questions/231864 (Szymon Toruńczyk, 2016-02-22; CC BY-SA).
Credit: @Toolbloxindex

The source asks, “The question is: is this problem decidable at all?” The claim is that
one algorithm takes any two first-order interpretations of graphs in the pure equality
structure on the natural numbers, halts, and says whether their quotient graphs are
isomorphic.

Conventions: The ambient type is `ℕ` in Mathlib's empty first-order language, with logical
equality and no parameters. The arity `d : ℕ` includes zero. A tuple is indexed by `Fin d`.
The formulas have free-variable contexts of sizes `d`, `d + d`, and `d + d`, with the first
and second tuples occupying consecutive blocks in each binary formula. The two relations
are supported on the interpreted domain, which may be empty. The identification formula
defines an equivalence relation there. The edge formula defines a symmetric relation
invariant under replacing either endpoint by an equivalent vertex. The given edge
criterion permits loops. Vertices are Mathlib setoid quotients, and graph isomorphism
is Mathlib's `RelIso` on the induced adjacency relations. A description is coded by its
arity and the prefix codes of the three formulas. Computable decidability uses Mathlib's
`Partrec` and requires termination and a correct Boolean answer on every pair of valid
descriptions.

Not stated here: The categoricity, stability, coordinatization and recursive enumerability
observations, the parameter and closure observations, the reduction from arbitrary structures
to graphs, the Kneser examples, the variants involving other ambient structures, the
one-dimensional answer, and the comments on normal forms for the identification relation.
-/

namespace OMA.S_mo_231864

open FirstOrder

/-- Realize a formula in the natural numbers with only logical equality. -/
def realizes {d : ℕ} (φ : Language.empty.Formula (Fin d)) (v : Fin d → ℕ) : Prop :=
  letI : Language.empty.Structure ℕ := Language.emptyStructure
  φ.Realize v

/-- A tuple arity and the three parameter-free formulas of a potential interpretation. -/
structure Description where
  arity : ℕ
  domain : Language.empty.Formula (Fin arity)
  identification : Language.empty.Formula (Fin (arity + arity))
  edge : Language.empty.Formula (Fin (arity + arity))

/-- The tuples satisfying the domain formula in the pure set. -/
def Description.Vertex (D : Description) : Type :=
  {v : Fin D.arity → ℕ // realizes D.domain v}

/-- Realize a binary formula on the concatenation of the two supplied tuples. -/
def Description.realizesPair (D : Description)
    (φ : Language.empty.Formula (Fin (D.arity + D.arity)))
    (v w : Fin D.arity → ℕ) : Prop :=
  realizes φ (fun i => Fin.addCases (motive := fun _ => ℕ) v w i)

/-- The identification relation on domain tuples. -/
def Description.identified (D : Description) (v w : D.Vertex) : Prop :=
  D.realizesPair D.identification v.val w.val

/-- The edge relation on domain tuples before taking the quotient. -/
def Description.adjacent (D : Description) (v w : D.Vertex) : Prop :=
  D.realizesPair D.edge v.val w.val

/-- The two formulas define relations on the domain, with identification a graph congruence. -/
def Description.Valid (D : Description) : Prop :=
  (∀ v w : Fin D.arity → ℕ,
    ((D.realizesPair D.identification v w ∨ D.realizesPair D.edge v w) →
      (realizes D.domain v ∧ realizes D.domain w))) ∧
  Equivalence D.identified ∧
  Std.Symm D.adjacent ∧
  (∀ v v' w w' : D.Vertex,
    (D.identified v v' → D.identified w w' → (D.adjacent v w ↔ D.adjacent v' w')))

/-- The setoid given by the valid interpretation's identification formula. -/
def Description.vertexSetoid (D : Description) (hD : D.Valid) : Setoid D.Vertex where
  r := D.identified
  iseqv := hD.2.1

/-- Two quotient vertices are adjacent exactly when they have adjacent representatives. -/
def Description.quotientAdj (D : Description) (hD : D.Valid)
    (x y : Quotient (D.vertexSetoid hD)) : Prop :=
  ∃ v w : D.Vertex,
    Quotient.mk (D.vertexSetoid hD) v = x ∧
    Quotient.mk (D.vertexSetoid hD) w = y ∧
    D.adjacent v w

/-- Number free variables first and then bound variables. Every pure equality term is a variable. -/
def variableCode {d n : ℕ} : Language.empty.Term (Fin d ⊕ Fin n) → ℕ
  | .var (.inl i) => i.val
  | .var (.inr i) => d + i.val
  | .func f _ => isEmptyElim f

/-- Encode a formula in prefix order, tagging falsum, equality, implication, and universal
quantification with 0, 1, 2, and 3, respectively. -/
def formulaCode {d : ℕ} {n : ℕ} : Language.empty.BoundedFormula (Fin d) n → List ℕ
  | .falsum => [0]
  | .equal t u => [1, variableCode t, variableCode u]
  | .rel R _ => isEmptyElim R
  | .imp φ ψ => 2 :: (formulaCode φ ++ formulaCode ψ)
  | .all φ => 3 :: formulaCode φ

/-- The finite data passed to an algorithm for one interpretation. -/
abbrev Description.Code := ℕ × List ℕ × List ℕ × List ℕ

/-- Encode the arity, domain formula, identification formula, and edge formula in that order. -/
def Description.code (D : Description) : Description.Code :=
  (D.arity, formulaCode D.domain, formulaCode D.identification, formulaCode D.edge)

theorem main :
    ∃ run : Description.Code × Description.Code → Part Bool,
      Partrec run ∧
      ∀ (G H : Description) (hG : G.Valid) (hH : H.Valid),
        ∃ answer : Bool, answer ∈ run (G.code, H.code) ∧
          ((answer = true) ↔ Nonempty (RelIso (G.quotientAdj hG) (H.quotientAdj hH))) := by
  sorry

end OMA.S_mo_231864
