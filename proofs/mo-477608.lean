import OMAStatements.S_mo_477608
import Mathlib

/-!
# MO 477608: the 3/2 strengthening fails (two-element antichain)

Statement. Let e(P) be the number of linear extensions of a finite poset P, and let P - x denote P
with x removed. The question asks whether, for minimal elements x and y of P such that no element z
covers both x and y while covering nothing else, the Chan-Pak bound e(P) e(P - {x,y}) / (e(P-x) e(P-y)) <= 2
can be improved to 3/2. The claim formalized is that there is a finite poset P with two distinct
minimal elements x, y satisfying that condition, for which
3/2 * (e(P-x) e(P-y)) < e(P) e(P-{x,y}).

The claim is true, witnessed by the two-element antichain P = {x, y} with no relations.

1. Minimality: no element is strictly below x or y, so x and y are minimal.
2. No cover: no element is strictly above x or y, so no element z covers x, and hence no z covers
   both x and y.
3. Counting linear extensions of this antichain:
   - e(P) = 2, since both bijections {x, y} to {0, 1} are strictly order preserving (no constraints);
   - e(P - x) = 1 and e(P - y) = 1, since a single point has one extension;
   - e(P - {x,y}) = 1, since the empty poset has exactly one extension.
4. The inequality becomes 3/2 * (1 * 1) = 3/2 < 2 = 2 * 1, which is true.
-/

namespace OMA.S_mo_477608

/-- Two points ordered by equality. -/
inductive Point | x | y
  deriving DecidableEq

instance : Fintype Point where
  elems := {.x, .y}
  complete := fun p => by cases p <;> decide

instance : PartialOrder Point where
  le := Eq
  le_refl := Eq.refl
  le_trans := fun _ _ _ => Eq.trans
  le_antisymm := fun _ _ h _ => h
  lt := fun _ _ => False
  lt_iff_le_not_ge := by simp [eq_comm]

instance : DecidableLT Point := fun _ _ => isFalse id

/-- Step 1: x is minimal, since the only element below x is x itself. -/
lemma point_isMin_x : IsMin Point.x := by
  intro b h
  -- b <= x means b = x, so x <= b holds as well.
  exact Eq.symm h

/-- Step 1: y is minimal, by the same argument as for x. -/
lemma point_isMin_y : IsMin Point.y := by
  intro b h
  exact Eq.symm h

/-- Step 2: no element z covers x and y, because there are no strict relations at all. -/
lemma no_common_cover :
    ¬ ∃ z : Point, Point.x ⋖ z ∧ Point.y ⋖ z ∧ ∀ w : Point, w ⋖ z → w = Point.x ∨ w = Point.y := by
  rintro ⟨z, hz, _⟩
  -- A cover x ⋖ z needs x < z, but the strict order on Point is empty.
  exact hz.1

/-- Bounded ranks can equivalently take values in a finite ordinal. -/
lemma countRanks (α : Type) [PartialOrder α] [Fintype α] :
    numLinExt α = Nat.card {f : α → Fin (Fintype.card α) //
      StrictMono f ∧ Function.Injective f} := by
  unfold numLinExt
  rw [Nat.card_eq_fintype_card (α := α)]
  apply Nat.card_congr
  exact {
    toFun := fun f => ⟨fun x => ⟨f.val x, f.property.2.2 x⟩,
      fun _ _ h => f.property.1 h, fun _ _ h => f.property.2.1 (congrArg Fin.val h)⟩
    invFun := fun f => ⟨fun x => (f.val x).val,
      fun _ _ h => f.property.1 h, fun _ _ h => f.property.2 (Fin.ext h),
      fun x => (f.val x).isLt⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Enumerate bounded maps and test both conditions on pairs of points: a linear extension is a
map to {0, ..., n-1} that is strictly monotone (x < y gives f x < f y) and injective. -/
lemma enumerate (α : Type) [PartialOrder α] [Fintype α] [DecidableLT α] [DecidableEq α] :
    numLinExt α = ((Finset.univ : Finset (α → Fin (Fintype.card α))).filter
      fun f => ∀ x y, (x < y → f x < f y) ∧ (f x = f y → x = y)).card := by
  rw [countRanks, ← Fintype.card_coe]
  conv_rhs => rw [← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h x y
    exact ⟨fun hxy => h.1 hxy, fun he => h.2 he⟩
  · intro h
    exact ⟨fun {x y} => (h x y).1, fun {x y} => (h x y).2⟩

/-- Steps 3 and 4: the counting inequality for the two-point antichain. After rewriting each
extension count as a filtered cardinality, a finite check over all maps verifies the numbers
e(P) = 2, e(P-x) = e(P-y) = 1, e(P-{x,y}) = 1 and 3/2 * 1 < 2 * 1. -/
lemma ratio_ineq :
    (3 / 2 : ℚ) * ((numLinExt {a : Point // a ≠ Point.x} : ℚ) * (numLinExt {a : Point // a ≠ Point.y} : ℚ)) <
      (numLinExt Point : ℚ) * (numLinExt {a : Point // a ≠ Point.x ∧ a ≠ Point.y} : ℚ) := by
  simp only [enumerate]
  decide +kernel

end OMA.S_mo_477608

open OMA.S_mo_477608 in
theorem OMA.solution : type_of% @OMA.S_mo_477608.main := by
  -- Witness: the two-point antichain with distinct minimal elements x and y.
  refine ⟨Point, inferInstance, inferInstance, Point.x, Point.y, by decide,
    point_isMin_x, point_isMin_y, no_common_cover, ratio_ineq⟩
