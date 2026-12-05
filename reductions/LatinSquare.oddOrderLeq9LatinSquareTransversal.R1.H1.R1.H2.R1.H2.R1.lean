import OMAReductions.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1_H2_R1
import Mathlib

/-!
For each of the three canonical second rows, look for an odd signed closed
walk in the graph of unused column-symbol pairs. Equal-color constraints
preserve the Boolean coordinate and opposite-color constraints change it.
A path from one copy of a pair to its other copy is a certificate of
inconsistent coloring.
-/

-- Credit: @katatah
namespace OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1_H2_R1_H2_R1

private theorem odd_walk_obstruction {α : Type} {U : α → Prop} {S D : α → α → Prop}
    {e : α} (path : Relation.ReflTransGen (fun x y : α × Bool =>
      U x.1 ∧ U y.1 ∧ ((x.2 = y.2 ∧ S x.1 y.1) ∨ (x.2 ≠ y.2 ∧ D x.1 y.1)))
      (e, false) (e, true)) (c : α → Bool)
    (same : ∀ x y, U x → U y → S x y → c x = c y)
    (different : ∀ x y, U x → U y → D x y → c x ≠ c y) : False := by
  have invariant (x y : α × Bool) (walk : Relation.ReflTransGen (fun a b : α × Bool =>
      U a.1 ∧ U b.1 ∧ ((a.2 = b.2 ∧ S a.1 b.1) ∨ (a.2 ≠ b.2 ∧ D a.1 b.1))) x y) :
      (c x.1 ^^ x.2) = (c y.1 ^^ y.2) := by
    induction walk with
    | refl => rfl
    | @tail a b _ edge ih =>
      apply ih.trans
      rcases edge with ⟨ha, hb, ⟨eq, hs⟩ | ⟨ne, hd⟩⟩
      · rw [eq, same _ _ ha hb hs]
      · have xor_eq (ca cb pa pb : Bool) (hc : ca ≠ cb) (hp : pa ≠ pb) :
            (ca ^^ pa) = (cb ^^ pb) := by
          revert ca cb pa pb
          decide
        exact xor_eq _ _ _ _ (different _ _ ha hb hd) ne
  have impossible := invariant _ _ path
  cases c e <;> simp_all

/-- Find an odd signed closed walk for the fixed second row with cycle type `4+3+2`. -/
def H1 : Prop :=
  let R := {i : Fin 9 // i ≠ 7 ∧ i ≠ 8}
  let row : Fin 9 → Fin 9 := ![1, 2, 3, 0, 5, 6, 4, 8, 7]
  ∀ (P : R → Fin 9 → Fin 9),
    (∀ i, Function.Injective (P i)) → (∀ j, Function.Injective (fun i => P i j)) →
    (∀ j, P ⟨0, by decide⟩ j = j) → (∀ i, P i 0 = i.val) →
    (∀ j, P ⟨1, by decide⟩ j = row j) →
    let unused (e : Fin 9 × Fin 9) := ∀ i, P i e.1 ≠ e.2
    ∃ e, Relation.ReflTransGen (fun x y : (Fin 9 × Fin 9) × Bool =>
      unused x.1 ∧ unused y.1 ∧
      ((x.2 = y.2 ∧ ∃ σ τ : Equiv.Perm (Fin 9),
        σ 7 = x.1.1 ∧ σ 8 = y.1.1 ∧ τ 7 = x.1.2 ∧ τ 8 = y.1.2 ∧
        ∀ i : R, P i (σ i) = τ i) ∨
      (x.2 ≠ y.2 ∧ x.1 ≠ y.1 ∧ (x.1.1 = y.1.1 ∨ x.1.2 = y.1.2))))
      (e, false) (e, true)

/-- Find an odd signed closed walk for the fixed second row with cycle type `3+3+3`. -/
def H2 : Prop :=
  let R := {i : Fin 9 // i ≠ 7 ∧ i ≠ 8}
  let row : Fin 9 → Fin 9 := ![1, 2, 0, 4, 5, 3, 7, 8, 6]
  ∀ (P : R → Fin 9 → Fin 9),
    (∀ i, Function.Injective (P i)) → (∀ j, Function.Injective (fun i => P i j)) →
    (∀ j, P ⟨0, by decide⟩ j = j) → (∀ i, P i 0 = i.val) →
    (∀ j, P ⟨1, by decide⟩ j = row j) →
    let unused (e : Fin 9 × Fin 9) := ∀ i, P i e.1 ≠ e.2
    ∃ e, Relation.ReflTransGen (fun x y : (Fin 9 × Fin 9) × Bool =>
      unused x.1 ∧ unused y.1 ∧
      ((x.2 = y.2 ∧ ∃ σ τ : Equiv.Perm (Fin 9),
        σ 7 = x.1.1 ∧ σ 8 = y.1.1 ∧ τ 7 = x.1.2 ∧ τ 8 = y.1.2 ∧
        ∀ i : R, P i (σ i) = τ i) ∨
      (x.2 ≠ y.2 ∧ x.1 ≠ y.1 ∧ (x.1.1 = y.1.1 ∨ x.1.2 = y.1.2))))
      (e, false) (e, true)

/-- Find an odd signed closed walk for the fixed second row with cycle type `3+2+2+2`. -/
def H3 : Prop :=
  let R := {i : Fin 9 // i ≠ 7 ∧ i ≠ 8}
  let row : Fin 9 → Fin 9 := ![1, 2, 0, 4, 3, 6, 5, 8, 7]
  ∀ (P : R → Fin 9 → Fin 9),
    (∀ i, Function.Injective (P i)) → (∀ j, Function.Injective (fun i => P i j)) →
    (∀ j, P ⟨0, by decide⟩ j = j) → (∀ i, P i 0 = i.val) →
    (∀ j, P ⟨1, by decide⟩ j = row j) →
    let unused (e : Fin 9 × Fin 9) := ∀ i, P i e.1 ≠ e.2
    ∃ e, Relation.ReflTransGen (fun x y : (Fin 9 × Fin 9) × Bool =>
      unused x.1 ∧ unused y.1 ∧
      ((x.2 = y.2 ∧ ∃ σ τ : Equiv.Perm (Fin 9),
        σ 7 = x.1.1 ∧ σ 8 = y.1.1 ∧ τ 7 = x.1.2 ∧ τ 8 = y.1.2 ∧
        ∀ i : R, P i (σ i) = τ i) ∨
      (x.2 ≠ y.2 ∧ x.1 ≠ y.1 ∧ (x.1.1 = y.1.1 ∨ x.1.2 = y.1.2))))
      (e, false) (e, true)

theorem main : H1 → H2 → H3 → OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1_H2_R1.H2 := by
  intro one two three P u rowInj colInj first col marked
  dsimp only
  rintro ⟨color, different, same⟩
  have finish (e : Fin 9 × Fin 9) (walk : Relation.ReflTransGen
      (fun x y : (Fin 9 × Fin 9) × Bool =>
      (∀ i, P i x.1.1 ≠ x.1.2) ∧ (∀ i, P i y.1.1 ≠ y.1.2) ∧
      ((x.2 = y.2 ∧ ∃ σ τ : Equiv.Perm (Fin 9),
        σ 7 = x.1.1 ∧ σ 8 = y.1.1 ∧ τ 7 = x.1.2 ∧ τ 8 = y.1.2 ∧
        ∀ i, P i (σ i) = τ i) ∨
      (x.2 ≠ y.2 ∧ x.1 ≠ y.1 ∧ (x.1.1 = y.1.1 ∨ x.1.2 = y.1.2))))
      (e, false) (e, true)) : False :=
    odd_walk_obstruction (D := fun x y => x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2))
      walk color same (fun x y hx hy ⟨hne, inc⟩ =>
      different x y hx hy hne inc)
  fin_cases u
  · obtain ⟨e, h⟩ := one P rowInj colInj first col marked
    exact finish e h
  · obtain ⟨e, h⟩ := two P rowInj colInj first col marked
    exact finish e h
  · obtain ⟨e, h⟩ := three P rowInj colInj first col marked
    exact finish e h

end OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1_H2_R1_H2_R1
