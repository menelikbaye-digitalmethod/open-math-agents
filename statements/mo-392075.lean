import Mathlib
/-! # Banach–Mazur game and mappings
https://mathoverflow.net/questions/392075 -/
namespace OMA.S_mo_392075
open Set
abbrev Move (X : Type*) [TopologicalSpace X] := {s : Set X // IsOpen s ∧ s.Nonempty}
def Wins (X : Type*) [TopologicalSpace X] := ∃ S : List (Move X) → Move X → Move X,
  (∀ h u, (S h u).val ⊆ u.val) ∧ ∀ u : ℕ → Move X,
    (∀ n, (u (n+1)).val ⊆ (S (List.ofFn fun i : Fin n => u i) (u n)).val) →
    ∃ x, ∀ n, x ∈ (S (List.ofFn fun i : Fin n => u i) (u n)).val
def cyl {A : Type*} (h : List A) : Set (ℕ → A) := {p | (List.ofFn fun i : Fin h.length => p i) = h}
/-- A Baire power with a finer topology in which every nonempty open contains a prefix cylinder. -/
def Admissible {A : Type*} (T : TopologicalSpace (ℕ → A)) :=
  (∀ h : List A, @IsOpen _ T (cyl h)) ∧ ∀ U : Set (ℕ → A), @IsOpen _ T U → U.Nonempty → ∃ h, cyl h ⊆ U
universe u
theorem main : ∀ (X : Type u) [TopologicalSpace X] [Nonempty X], Wins X ↔
  ∃ (A : Type u) (_ : Nonempty A) (T : TopologicalSpace (ℕ → A)) (f : (ℕ → A) → X),
    Admissible T ∧ @Continuous _ _ T _ f ∧ DenseRange f ∧
    ∀ U : Set (ℕ → A), @IsOpen _ T U → U.Nonempty → (interior (closure (f '' U))).Nonempty := by sorry
end OMA.S_mo_392075
