import OMAStatements.S_oeis_a160420
open Finset

/-! Every toothpick of the structure is vertical exactly when its midpoint has even coordinate
sum (a new toothpick sits one step from the old midpoint and is perpendicular to it). The
length-4 toothpick with midpoint 2c covers the doubles of the three points covered by the
length-2 toothpick with midpoint c, plus the two points 2c - d, 2c + d (d the unit direction),
which have one odd coordinate. Doubling is injective and the odd points are disjoint from the
doubled ones; by the parity invariant, two toothpicks never share an odd point, so the odd points
number exactly twice the number of toothpicks. -/

namespace OMAA160420Helpers

open OMA.S_oeis_a160420

/-- The parity invariant. -/
def Inv (S : Finset Toothpick) : Prop :=
  ∀ t ∈ S, (t.2 = true ↔ (t.1.1 + t.1.2) % 2 = 0)

theorem inv_step (S : Finset Toothpick) (h : Inv S) : Inv (step S) := by
  intro x hx
  simp only [step, mem_union, mem_biUnion, mem_image] at hx
  rcases hx with hx | ⟨t, ht, e, he, rfl⟩
  · exact h x hx
  · have h1 := h t ht
    simp only [exposedEnds, mem_filter, mem_insert,
      mem_singleton] at he
    obtain ⟨⟨c1, c2⟩, v⟩ := t
    rcases he.1 with rfl | rfl <;> cases v <;> simp [pt] at h1 ⊢ <;> omega

theorem inv_stage : ∀ n, Inv (stage n)
  | 0 => by simp [Inv, stage]
  | 1 => by simp [Inv, stage]
  | n + 2 => inv_step _ (inv_stage (n + 1))

/-- Doubling of grid points. -/
def dbl (p : ℤ × ℤ) : ℤ × ℤ := (2 * p.1, 2 * p.2)

theorem dbl_inj : Function.Injective dbl := by
  intro p q h
  simp only [dbl, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

/-- The odd points of the length-4 toothpicks. -/
def oddPts (S : Finset Toothpick) : Finset (ℤ × ℤ) :=
  (S ×ˢ ({-1, 1} : Finset ℤ)).image fun x => pt (2 * x.1.1.1, 2 * x.1.1.2) x.1.2 x.2

theorem decomp (S : Finset Toothpick) :
    (S.biUnion fun t => cover 2 (2 * t.1.1, 2 * t.1.2) t.2) =
      (S.biUnion fun t => cover 1 t.1 t.2).image dbl ∪ oddPts S := by
  ext p
  simp only [cover, oddPts, mem_biUnion, mem_union, mem_image,
    mem_range, mem_product, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨⟨c1, c2⟩, v⟩, ht, i, hi, rfl⟩
    interval_cases i
    · exact Or.inl ⟨_, ⟨_, ht, 0, by omega, rfl⟩, by cases v <;> simp [pt, dbl] <;> ring⟩
    · exact Or.inr ⟨(((c1, c2), v), -1), ⟨ht, Or.inl rfl⟩, by cases v <;> simp [pt]⟩
    · exact Or.inl ⟨_, ⟨_, ht, 1, by omega, rfl⟩, by cases v <;> simp [pt, dbl]⟩
    · exact Or.inr ⟨(((c1, c2), v), 1), ⟨ht, Or.inr rfl⟩, by cases v <;> simp [pt]⟩
    · exact Or.inl ⟨_, ⟨_, ht, 2, by omega, rfl⟩, by cases v <;> simp [pt, dbl] <;> ring⟩
  · rintro (⟨q, ⟨⟨⟨c1, c2⟩, v⟩, ht, i, hi, rfl⟩, rfl⟩ | ⟨⟨⟨⟨c1, c2⟩, v⟩, s⟩, ⟨ht, hs⟩, rfl⟩)
    · refine ⟨_, ht, 2 * i, by omega, ?_⟩
      cases v <;> simp [pt, dbl] <;> ring
    · rcases hs with rfl | rfl
      · exact ⟨_, ht, 1, by omega, by cases v <;> simp [pt]⟩
      · exact ⟨_, ht, 3, by omega, by cases v <;> simp [pt]⟩

theorem disj (S : Finset Toothpick) :
    Disjoint ((S.biUnion fun t => cover 1 t.1 t.2).image dbl) (oddPts S) := by
  rw [disjoint_left]
  rintro p hp1 hp2
  simp only [cover, oddPts, mem_biUnion, mem_image, mem_range,
    mem_product, mem_insert, mem_singleton] at hp1 hp2
  obtain ⟨q, ⟨⟨⟨c1, c2⟩, v⟩, -, i, -, rfl⟩, rfl⟩ := hp1
  obtain ⟨⟨⟨⟨d1, d2⟩, w⟩, s⟩, ⟨-, hs⟩, h⟩ := hp2
  cases v <;> cases w <;> simp [pt, dbl, Prod.ext_iff] at h <;> omega

theorem card_odd (S : Finset Toothpick) (h : Inv S) : (oddPts S).card = 2 * S.card := by
  rw [oddPts, card_image_of_injOn, card_product]
  · simp [mul_comm]
  · rintro ⟨⟨⟨c1, c2⟩, v⟩, s⟩ hx ⟨⟨⟨d1, d2⟩, w⟩, t⟩ hy hxy
    simp only [coe_product, Set.mem_prod, mem_coe, mem_insert,
      mem_singleton] at hx hy
    have h1 := h _ hx.1
    have h2 := h _ hy.1
    have hs := hx.2
    have ht := hy.2
    simp only at h1 h2 hxy
    cases v <;> cases w <;> simp [pt, Prod.ext_iff] at h1 h2 hxy ⊢ <;> omega

theorem count (S : Finset Toothpick) (h : Inv S) :
    (S.biUnion fun t => cover 2 (2 * t.1.1, 2 * t.1.2) t.2).card =
      (S.biUnion fun t => cover 1 t.1 t.2).card + 2 * S.card := by
  rw [decomp, card_union_of_disjoint (disj S), card_image_of_injective _ dbl_inj,
    card_odd S h]

end OMAA160420Helpers

open OMA.S_oeis_a160420 OMAA160420Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a160420.main := by
  intro n
  exact count _ (inv_stage n)
