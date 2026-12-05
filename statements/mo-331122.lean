import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# MathOverflow 331122: Coloring triples (and p-tuples) in trees

Source: https://mathoverflow.net/questions/331122
Credit: @scipher888

Question: For a tree `(P, ≤)` (a poset where `{s ≤ t}` is finite and linearly ordered for
every `t`), define transfinite derivatives `P^0 = P`, `P^(ξ+1) = P^ξ \ MAX(P^ξ)`, and
`P^λ = ⋂_{ζ < λ} P^ζ` for limit ordinals `λ`, and let `rank(P)` be the least ordinal `ξ`
with `P^ξ = ∅` (when `P` is well-founded). Let `⟨P⟩^p` be the set of linearly ordered
subsets of `P` of cardinality `p`. Does there exist for every ordinal `ξ` and `p, k ∈ ℕ`
(`k > 0`) an ordinal `ζ = ζ(ξ, p, k)` such that for every well-founded tree `P` with
`rank(P) ≥ ζ` and every `k`-coloring `f : ⟨P⟩^p → Fin k`, there is a subset `Q ⊆ P` with
`rank(Q) = ξ` on which `f|_{⟨Q⟩^p}` is constant?
-/

namespace OMA.S_mo_331122

/-- `(P, ≤)` is a tree in the sense of MO 331122: for every `t ∈ P`, the ancestor set
`{s : P | s ≤ t}` is finite and linearly ordered. -/
def IsTree (P : Type) [PartialOrder P] : Prop :=
  ∀ t : P, {s : P | s ≤ t}.Finite ∧ ∀ a b : P, a ≤ t → b ≤ t → a ≤ b ∨ b ≤ a

/-- Transfinite derivatives of a subset `Q ⊆ P` in a poset `(P, ≤)`:
`Q^0 = Q`, `Q^(ξ+1) = Q^ξ \ MAX(Q^ξ)`, and `Q^λ = ⋂_{ζ < λ} Q^ζ` at limit ordinals. -/
noncomputable def treeDeriv (P : Type) [PartialOrder P] (Q : Set P) (ξ : Ordinal.{0}) : Set P :=
  Ordinal.limitRecOn ξ
    Q
    (fun _ S => S \ {x ∈ S | ∀ y ∈ S, x ≤ y → y = x})
    (fun o _ f => ⋂ (ζ : Ordinal.{0}) (h : ζ < o), f ζ h)

/-- The rank of a well-founded subset `Q ⊆ P`: the least ordinal `ξ` with `Q^ξ = ∅`. -/
noncomputable def treeRank (P : Type) [PartialOrder P] (Q : Set P) : Ordinal.{0} :=
  sInf {ξ : Ordinal.{0} | treeDeriv P Q ξ = ∅}

/-- The set `⟨P⟩^p` of linearly ordered subsets of `P` of cardinality `p`. -/
def ChainOfSize (P : Type) [PartialOrder P] (p : ℕ) : Type :=
  {s : Finset P // s.card = p ∧ ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x}

theorem main :
    ∀ (ξ : Ordinal.{0}) (p k : ℕ), 0 < k →
      ∃ ζ : Ordinal.{0},
        ∀ (P : Type) [PartialOrder P], IsTree P →
          (∃ η : Ordinal.{0}, treeDeriv P Set.univ η = ∅) →
          ζ ≤ treeRank P Set.univ →
          ∀ f : ChainOfSize P p → Fin k,
            ∃ Q : Set P,
              (∃ η : Ordinal.{0}, treeDeriv P Q η = ∅) ∧
              treeRank P Q = ξ ∧
              ∃ c : Fin k, ∀ s : ChainOfSize P p, (↑s.1 : Set P) ⊆ Q → f s = c := by
  sorry

end OMA.S_mo_331122
