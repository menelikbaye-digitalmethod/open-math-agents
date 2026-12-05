import Mathlib

/-! # Integral sections of higher-order jet fields
Source: https://mathoverflow.net/questions/455643

Local bundle coordinates are used: the base and fiber are real normed coordinate
spaces. Derivatives are recorded by words of directions (including the empty
word for the fiber value). Only arrays realized by smooth germs are jets.
-/

namespace OMA.S_mo_455643

variable {B F : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivatives of a section in bundle coordinates. -/
noncomputable def derivativeWord (f : B → F) : List B → B → F
  | [] => f
  | v :: w => fun x => fderiv ℝ (derivativeWord f w) x v

abbrev Word (B : Type*) (r : ℕ) := {w : List B // w.length ≤ r}

noncomputable def data (r : ℕ) (f : B → F) (x : B) : Word B r → F :=
  fun w => derivativeWord f w x

/-- The fiber of the jet bundle, described by representatives. A smooth local
representative is encoded by a total function smooth on an open neighborhood. -/
def Jet (r : ℕ) (x : B) := {a : Word B r → F //
  ∃ (f : B → F) (U : Set B), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ⊤ f U ∧ a = data r f x}

def truncate (r : ℕ) {x : B} (a : Jet (F := F) (r + 1) x) : Jet (F := F) r x :=
  ⟨fun w => a.val ⟨w.val, w.property.trans (Nat.le_succ r)⟩, by
    obtain ⟨f, U, hU, hx, hf, ha⟩ := a.property
    exact ⟨f, U, hU, hx, hf, by ext w; rw [ha]; rfl⟩⟩

/-- A field of order `r+1`, i.e. a section of jet truncation. -/
structure Field (r : ℕ) where
  lift : ∀ x : B, Jet (F := F) r x → Jet (F := F) (r + 1) x
  section_law : ∀ x a, truncate r (lift x a) = a

/-- A smooth local section of the source projection of the order `r` jet bundle. -/
structure LocalSection (r : ℕ) (U : Set B) where
  value : ∀ x : B, Jet (F := F) r x
  smooth : ∀ w : Word B r, ContDiffOn ℝ ⊤ (fun x => (value x).val w) U

/-- In the first-jet embedding the derivative of the coordinate indexed by
`w` in direction `v` is the coordinate indexed by `v :: w`. The equality of
values in the first jet is already the field's section law. -/
def Integral {r : ℕ} {U : Set B} (X : Field (B := B) (F := F) r)
    (s : LocalSection (F := F) r U) : Prop :=
  ∀ x ∈ U, ∀ (w : Word B r) (v : B),
    fderiv ℝ (fun y => (s.value y).val w) x v =
      (X.lift x (s.value x)).val ⟨v :: w.val, Nat.succ_le_succ w.property⟩

/-- Every integral section of the embedded field is the prolongation of a
unique local section (uniqueness on its domain), and that section satisfies
 the original higher-order field equation. The converse holds as well. -/
theorem main :
    ∀ {B F : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      (r : ℕ) (U : Set B), IsOpen U →
      ∀ (X : Field (B := B) (F := F) r) (s : LocalSection (F := F) r U),
      Integral X s ↔
        ∃ f : B → F, ContDiffOn ℝ ⊤ f U ∧
          (∀ x ∈ U, (s.value x).val = data r f x ∧
            (X.lift x (s.value x)).val = data (r + 1) f x) ∧
          (∀ g : B → F, (∀ x ∈ U, (s.value x).val = data r g x) → Set.EqOn g f U) := by
  sorry

end OMA.S_mo_455643
