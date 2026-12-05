import OMAStatements.S_mo_229246
import Mathlib

/-!
The statement is false. The counterexample is the dihedron `{3,2}`: two triangles glued along
their whole boundary. It is an abstract `3`-polytope, and both of its facets (the two triangles)
lie above every vertex. Take `m = 0` and three different vertices `H`, `H'`, `K`. A sequence from
`H` to `H' ≠ H` has `r ≥ 1`, and its first odd term `s 1` must be a facet that is not above `K`.
No facet qualifies.

The faces are encoded as `Fin 10`:
* `0` is the least face (rank `-1`);
* `1, 2, 3` are the vertices (rank `0`);
* `4 = {1,2}`, `5 = {2,3}`, `6 = {1,3}` are the edges (rank `1`);
* `7, 8` are the two triangles (rank `2`);
* `9` is the greatest face (rank `3`).
All the polytope axioms are finite checks. For strong connectedness, every proper face of a
section of rank at least `2` is joined to a fixed hub face of that section (vertex `1` for a
triangle, triangle `7` otherwise) by three incidence steps inside the section, in both directions.
-/

namespace OMA.P229246

/-- Incidence between a vertex and an edge. -/
def inc (a b : ℕ) : Bool :=
  (a == 1 && (b == 4 || b == 6)) || (a == 2 && (b == 4 || b == 5)) ||
    (a == 3 && (b == 5 || b == 6))

/-- The order of the dihedron `{3,2}` on `Fin 10`. -/
def leb (a b : Fin 10) : Bool :=
  a.val == b.val || a.val == 0 || b.val == 9 ||
    ((1 ≤ a.val && a.val ≤ 6) && (b.val == 7 || b.val == 8)) || inc a.val b.val

lemma leb_refl : ∀ a : Fin 10, leb a a = true := by decide

lemma leb_trans : ∀ a b c : Fin 10, leb a b = true → leb b c = true → leb a c = true := by
  decide

lemma leb_antisymm : ∀ a b : Fin 10, leb a b = true → leb b a = true → a = b := by decide

/-- The faces of the dihedron. -/
def D : Type := Fin 10

instance : DecidableEq D := inferInstanceAs (DecidableEq (Fin 10))

instance : Fintype D := inferInstanceAs (Fintype (Fin 10))

instance : PartialOrder D where
  le a b := leb a b = true
  lt a b := leb a b = true ∧ ¬ leb b a = true
  le_refl := leb_refl
  le_trans := leb_trans
  lt_iff_le_not_ge := fun _ _ => Iff.rfl
  le_antisymm := leb_antisymm

instance decLE (a b : D) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (leb a b = true))

instance decLT (a b : D) : Decidable (a < b) :=
  inferInstanceAs (Decidable (leb a b = true ∧ ¬ leb b a = true))

/-- The rank function. -/
def rk (a : D) : ℤ :=
  if (a : Fin 10).val = 0 then -1
  else if (a : Fin 10).val ≤ 3 then 0
  else if (a : Fin 10).val ≤ 6 then 1
  else if (a : Fin 10).val ≤ 8 then 2
  else 3

/-- Named faces. -/
def face (k : Fin 10) : D := k

lemma strictMono' : ∀ F G : D, F < G → rk F < rk G := by decide +kernel

lemma no_gap' : ∀ F G : D, F < G → rk F + 1 < rk G → ∃ H, F < H ∧ H < G := by
  decide +kernel

lemma diamond' : ∀ F G : D, F < G → rk G = rk F + 2 →
    ∃ A B : D, A ≠ B ∧ ∀ H, (F < H ∧ H < G) ↔ (H = A ∨ H = B) := by
  decide +kernel

/-- One incidence step inside the section `G/F`. -/
def step (F G X Y : D) : Prop := F < Y ∧ Y < G ∧ (X ≤ Y ∨ Y ≤ X)

instance (F G X Y : D) : Decidable (step F G X Y) := by unfold step; infer_instance

/-- The hub of a section of rank at least `2`: a vertex for a triangle, a triangle otherwise. -/
def hub (_F G : D) : D := if rk G = 2 then face 1 else face 7

/-- `A` is a proper face of the section `G/F`, which has rank at least `2`. -/
def inSect (F G A : D) : Prop := F < G ∧ rk F + 3 ≤ rk G ∧ F < A ∧ A < G

instance (F G A : D) : Decidable (inSect F G A) := by unfold inSect; infer_instance

/-- Three incidence steps inside `G/F`. -/
def path (F G A B : D) : Prop := ∃ x y : D, step F G A x ∧ step F G x y ∧ step F G y B

instance (F G A B : D) : Decidable (path F G A B) := by unfold path; infer_instance

lemma toHub : ∀ F G A : D, inSect F G A → path F G A (hub F G) := by decide +kernel

lemma fromHub : ∀ F G A : D, inSect F G A → path F G (hub F G) A := by decide +kernel

lemma rtg_of_path {F G A B : D} (h : path F G A B) :
    Relation.ReflTransGen (fun X Y => F < Y ∧ Y < G ∧ (X ≤ Y ∨ Y ≤ X)) A B := by
  obtain ⟨x, y, h1, h2, h3⟩ := h
  exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2
    (Relation.ReflTransGen.single h3))

lemma polytope : OMA.S_mo_229246.IsAbstractPolytope 3 rk where
  strictMono := strictMono'
  exists_least := ⟨face 0, by decide, by decide⟩
  exists_greatest := ⟨face 9, by decide, by decide⟩
  no_gap := no_gap'
  diamond := diamond'
  strongly_connected := by
    intro F G hFG hr A B hA hA' hB hB'
    exact (rtg_of_path (toHub F G A ⟨hFG, hr, hA, hA'⟩)).trans
      (rtg_of_path (fromHub F G B ⟨hFG, hr, hB, hB'⟩))

lemma facets_above : ∀ x : D, rk x = ((3 : ℕ) : ℤ) - 1 → face 3 ≤ x := by decide

end OMA.P229246

open OMA.P229246 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229246.main) := by
  intro h
  obtain ⟨r, s, h0, hr, -, -, hodd⟩ := h D 3 rk polytope (by norm_num) 0 le_rfl (by norm_num)
    (face 1) (face 2) (face 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [h0] at hr
    exact absurd hr (by decide)
  obtain ⟨h1, h2⟩ := hodd 1 (by omega) odd_one
  exact h2 (facets_above _ h1)
