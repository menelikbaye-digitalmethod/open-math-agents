import Mathlib

/-! # Set- Theoretic Tree property and Model Theory
Source: https://mathoverflow.net/questions/264305
-/

universe u v w
namespace OMA.S_mo_264305

/-- Level presentation of the set-theoretic tree property. The order on nodes
is non-strict; each node has a unique predecessor at each earlier level. -/
def TreeProperty (I : Type u) [LinearOrder I] : Prop :=
  ∀ (T : Type u) (level : T → I) (leT : T → T → Prop),
    (∀ t, leT t t) →
    (∀ {s t r}, leT s t → leT t r → leT s r) →
    (∀ {s t}, leT s t → level s ≤ level t) →
    (∀ {s t}, leT s t → level s = level t → s = t) →
    (∀ t i, i ≤ level t → ∃ s, level s = i ∧ leT s t) →
    (∀ {s t r}, leT s r → leT t r → level s = level t → s = t) →
    (∀ i, Nonempty {t // level t = i}) →
    (∀ i, Cardinal.mk {t // level t = i} < Cardinal.mk I) →
    ∃ b : I → T, (∀ i, level (b i) = i) ∧ ∀ i j, i ≤ j → leT (b i) (b j)

/-- A tree-property technique for realizing a long system of formulas in a
fixed structure. Index variables and stages by the initial ordinal of κ. If
each initial fragment has nonzero but fewer than κ realizing tuples in M,
there is a single tuple in M realizing all the formulas. -/
theorem main :
    ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I],
    (∀ i : I, Cardinal.mk {j : I // j < i} < Cardinal.mk I) → TreeProperty I →
    ∀ (L : FirstOrder.Language.{v,w}) (M : Type u) [L.Structure M]
      (C : Type (max u v w)) (stage : C → I)
      (φ : ∀ c, L.Formula {j // j ≤ stage c}),
    let Good := fun (i : I) (a : {j // j ≤ i} → M) =>
      ∀ c : C, ∀ h : stage c ≤ i, (φ c).Realize (fun j => a ⟨j.1, j.2.trans h⟩)
    (∀ i, ∃ a, Good i a) →
    (∀ i, Cardinal.mk {a // Good i a} < Cardinal.mk I) →
    ∃ a : I → M, ∀ c, (φ c).Realize (fun j => a j.1) := by sorry

end OMA.S_mo_264305
