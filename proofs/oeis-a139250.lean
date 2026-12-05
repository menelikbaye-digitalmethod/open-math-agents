import OMAStatements.S_oeis_a139250
import Mathlib

namespace OMA.S_oeis_a139250

open Finset

/-!
## Layer 1: General Face Properties, Monotonicity, and Dihedral Isometries
-/

/-- Generalization of `face` to an arbitrary wall set `W : Finset Stick`. -/
def faceW (W : Finset Stick) (b : Box) : Prop :=
  b.x₀ < b.x₁ ∧ b.y₀ < b.y₁ ∧ rim b ⊆ W ∧ Disjoint (interiorWalls b) W

lemma face_iff_faceW (n : ℕ) (b : Box) : face n b ↔ faceW (walls (stage n)) b := Iff.rfl

/-- Membership characterization of `walls s`. -/
lemma mem_walls_iff {s : Finset Stick} {w : Stick} :
    w ∈ walls s ↔
      if w.2 then
        ((w.1.1 + 1, w.1.2), true) ∈ s ∨ (w.1, true) ∈ s
      else
        ((w.1.1, w.1.2 + 1), false) ∈ s ∨ (w.1, false) ∈ s := by
  simp only [walls, mem_biUnion]
  rcases w with ⟨⟨x, y⟩, h⟩
  cases h
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨⟨⟨a, b⟩, o⟩, hu, hw⟩
      cases o <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton,
        Prod.mk.injEq, and_false, or_self, and_true] at hw
      rcases hw with ⟨rfl, h1⟩ | ⟨rfl, rfl⟩
      · left
        have : b = y + 1 := by omega
        subst this
        exact hu
      · right; exact hu
    · rintro (h1 | h2)
      · exact ⟨((x, y + 1), false), h1, by simp⟩
      · exact ⟨((x, y), false), h2, by simp⟩
  · simp only [↓reduceIte]
    constructor
    · rintro ⟨⟨⟨a, b⟩, o⟩, hu, hw⟩
      cases o
      · simp at hw
      · simp only [↓reduceIte, mem_insert, mem_singleton, Prod.mk.injEq, and_true] at hw
        rcases hw with ⟨h1, rfl⟩ | ⟨rfl, rfl⟩
        · left
          have : a = x + 1 := by omega
          subst this
          exact hu
        · right; exact hu
    · rintro (h1 | h2)
      · exact ⟨((x + 1, y), true), h1, by simp⟩
      · exact ⟨((x, y), true), h2, by simp⟩

lemma mem_rim_horiz {b : Box} {x y : ℤ} (hx0 : b.x₀ ≤ x) (hx1 : x < b.x₁)
    (hy : y = b.y₀ ∨ y = b.y₁) : ((x, y), true) ∈ rim b := by
  simp only [rim, mem_union, mem_biUnion, mem_range, mem_insert, mem_singleton]
  left
  refine ⟨(x - b.x₀).toNat, ?_, ?_⟩
  · simp only [width]; omega
  · have hx : b.x₀ + ↑(x - b.x₀).toNat = x := by omega
    rcases hy with rfl | rfl
    · left; rw [hx]
    · right; rw [hx]

lemma mem_rim_vert {b : Box} {x y : ℤ} (hy0 : b.y₀ ≤ y) (hy1 : y < b.y₁)
    (hx : x = b.x₀ ∨ x = b.x₁) : ((x, y), false) ∈ rim b := by
  simp only [rim, mem_union, mem_biUnion, mem_range, mem_insert, mem_singleton]
  right
  refine ⟨(y - b.y₀).toNat, ?_, ?_⟩
  · simp only [height]; omega
  · have hy : b.y₀ + ↑(y - b.y₀).toNat = y := by omega
    rcases hx with rfl | rfl
    · left; rw [hy]
    · right; rw [hy]

lemma mem_interiorWalls_horiz {b : Box} {x y : ℤ}
    (hx0 : b.x₀ ≤ x) (hx1 : x < b.x₁) (hy0 : b.y₀ < y) (hy1 : y < b.y₁) :
    ((x, y), true) ∈ interiorWalls b := by
  simp only [interiorWalls, mem_union, mem_image, mem_product, mem_range]
  left
  refine ⟨((x - b.x₀).toNat, (y - b.y₀ - 1).toNat), ⟨?_, ?_⟩, ?_⟩
  · simp only [width]; omega
  · simp only [height]; omega
  · ext <;> simp <;> omega

lemma mem_interiorWalls_vert {b : Box} {x y : ℤ}
    (hx0 : b.x₀ < x) (hx1 : x < b.x₁) (hy0 : b.y₀ ≤ y) (hy1 : y < b.y₁) :
    ((x, y), false) ∈ interiorWalls b := by
  simp only [interiorWalls, mem_union, mem_image, mem_product, mem_range]
  right
  refine ⟨((x - b.x₀ - 1).toNat, (y - b.y₀).toNat), ⟨?_, ?_⟩, ?_⟩
  · simp only [width]; omega
  · simp only [height]; omega
  · ext <;> simp <;> omega

lemma mem_interiorWalls_iff {b : Box} {w : Stick} :
    w ∈ interiorWalls b ↔
      if w.2 then
        b.x₀ ≤ w.1.1 ∧ w.1.1 < b.x₁ ∧ b.y₀ < w.1.2 ∧ w.1.2 < b.y₁
      else
        b.x₀ < w.1.1 ∧ w.1.1 < b.x₁ ∧ b.y₀ ≤ w.1.2 ∧ w.1.2 < b.y₁ := by
  rcases w with ⟨⟨x, y⟩, h⟩
  cases h
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hw
      simp only [interiorWalls, mem_union, mem_image, mem_product, mem_range] at hw
      rcases hw with ⟨⟨i, j⟩, _, hEq⟩ | ⟨⟨i, j⟩, ⟨hi, hj⟩, hEq⟩
      · cases hEq
      · simp only [Prod.mk.injEq, and_true] at hEq
        simp only [width, height] at hi hj
        omega
    · rintro ⟨h1, h2, h3, h4⟩
      exact mem_interiorWalls_vert h1 h2 h3 h4
  · simp only [↓reduceIte]
    constructor
    · intro hw
      simp only [interiorWalls, mem_union, mem_image, mem_product, mem_range] at hw
      rcases hw with ⟨⟨i, j⟩, ⟨hi, hj⟩, hEq⟩ | ⟨⟨i, j⟩, _, hEq⟩
      · simp only [Prod.mk.injEq, and_true] at hEq
        simp only [width, height] at hi hj
        omega
      · cases hEq
    · rintro ⟨h1, h2, h3, h4⟩
      exact mem_interiorWalls_horiz h1 h2 h3 h4

lemma mem_rim_iff {b : Box} {w : Stick} :
    w ∈ rim b ↔
      if w.2 then
        b.x₀ ≤ w.1.1 ∧ w.1.1 < b.x₁ ∧ (w.1.2 = b.y₀ ∨ w.1.2 = b.y₁)
      else
        b.y₀ ≤ w.1.2 ∧ w.1.2 < b.y₁ ∧ (w.1.1 = b.x₀ ∨ w.1.1 = b.x₁) := by
  rcases w with ⟨⟨x, y⟩, h⟩
  cases h
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hw
      simp only [rim, mem_union, mem_biUnion, mem_range, mem_insert, mem_singleton] at hw
      rcases hw with ⟨i, _, hEq⟩ | ⟨j, hj, hEq⟩
      · rcases hEq with hEq | hEq <;> cases hEq
      · simp only [height] at hj
        rcases hEq with hEq | hEq <;> simp only [Prod.mk.injEq, and_true] at hEq <;> omega
    · rintro ⟨h1, h2, h3⟩
      exact mem_rim_vert h1 h2 h3
  · simp only [↓reduceIte]
    constructor
    · intro hw
      simp only [rim, mem_union, mem_biUnion, mem_range, mem_insert, mem_singleton] at hw
      rcases hw with ⟨i, hi, hEq⟩ | ⟨j, _, hEq⟩
      · simp only [width] at hi
        rcases hEq with hEq | hEq <;> simp only [Prod.mk.injEq, and_true] at hEq <;> omega
      · rcases hEq with hEq | hEq <;> cases hEq
    · rintro ⟨h1, h2, h3⟩
      exact mem_rim_horiz h1 h2 h3

/-- Tiling uniqueness: two faces of the same wall set that share any unit cell must be equal. -/
lemma faceW_eq_of_shared_cell {W : Finset Stick} {b₁ b₂ : Box}
    (h₁ : faceW W b₁) (h₂ : faceW W b₂) {x y : ℤ}
    (hx1 : b₁.x₀ ≤ x) (hx1' : x < b₁.x₁) (hy1 : b₁.y₀ ≤ y) (hy1' : y < b₁.y₁)
    (hx2 : b₂.x₀ ≤ x) (hx2' : x < b₂.x₁) (hy2 : b₂.y₀ ≤ y) (hy2' : y < b₂.y₁) :
    b₁ = b₂ := by
  have hx0 : b₁.x₀ = b₂.x₀ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hin : ((b₂.x₀, y), false) ∈ interiorWalls b₁ :=
        mem_interiorWalls_vert hlt (by omega) hy1 hy1'
      have hrim : ((b₂.x₀, y), false) ∈ rim b₂ :=
        mem_rim_vert hy2 hy2' (Or.inl rfl)
      exact Finset.disjoint_left.mp h₁.2.2.2 hin (h₂.2.2.1 hrim)
    · have hin : ((b₁.x₀, y), false) ∈ interiorWalls b₂ :=
        mem_interiorWalls_vert hgt (by omega) hy2 hy2'
      have hrim : ((b₁.x₀, y), false) ∈ rim b₁ :=
        mem_rim_vert hy1 hy1' (Or.inl rfl)
      exact Finset.disjoint_left.mp h₂.2.2.2 hin (h₁.2.2.1 hrim)
  have hx1_eq : b₁.x₁ = b₂.x₁ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hin : ((b₁.x₁, y), false) ∈ interiorWalls b₂ :=
        mem_interiorWalls_vert (by omega) hlt hy2 hy2'
      have hrim : ((b₁.x₁, y), false) ∈ rim b₁ :=
        mem_rim_vert hy1 hy1' (Or.inr rfl)
      exact Finset.disjoint_left.mp h₂.2.2.2 hin (h₁.2.2.1 hrim)
    · have hin : ((b₂.x₁, y), false) ∈ interiorWalls b₁ :=
        mem_interiorWalls_vert (by omega) hgt hy1 hy1'
      have hrim : ((b₂.x₁, y), false) ∈ rim b₂ :=
        mem_rim_vert hy2 hy2' (Or.inr rfl)
      exact Finset.disjoint_left.mp h₁.2.2.2 hin (h₂.2.2.1 hrim)
  have hy0 : b₁.y₀ = b₂.y₀ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hin : ((x, b₂.y₀), true) ∈ interiorWalls b₁ :=
        mem_interiorWalls_horiz hx1 hx1' hlt (by omega)
      have hrim : ((x, b₂.y₀), true) ∈ rim b₂ :=
        mem_rim_horiz hx2 hx2' (Or.inl rfl)
      exact Finset.disjoint_left.mp h₁.2.2.2 hin (h₂.2.2.1 hrim)
    · have hin : ((x, b₁.y₀), true) ∈ interiorWalls b₂ :=
        mem_interiorWalls_horiz hx2 hx2' hgt (by omega)
      have hrim : ((x, b₁.y₀), true) ∈ rim b₁ :=
        mem_rim_horiz hx1 hx1' (Or.inl rfl)
      exact Finset.disjoint_left.mp h₂.2.2.2 hin (h₁.2.2.1 hrim)
  have hy1_eq : b₁.y₁ = b₂.y₁ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hin : ((x, b₁.y₁), true) ∈ interiorWalls b₂ :=
        mem_interiorWalls_horiz hx2 hx2' (by omega) hlt
      have hrim : ((x, b₁.y₁), true) ∈ rim b₁ :=
        mem_rim_horiz hx1 hx1' (Or.inr rfl)
      exact Finset.disjoint_left.mp h₂.2.2.2 hin (h₁.2.2.1 hrim)
    · have hin : ((x, b₂.y₁), true) ∈ interiorWalls b₁ :=
        mem_interiorWalls_horiz hx1 hx1' (by omega) hgt
      have hrim : ((x, b₂.y₁), true) ∈ rim b₂ :=
        mem_rim_horiz hx2 hx2' (Or.inr rfl)
      exact Finset.disjoint_left.mp h₁.2.2.2 hin (h₂.2.2.1 hrim)
  cases b₁; cases b₂
  simp only at hx0 hx1_eq hy0 hy1_eq
  subst hx0; subst hx1_eq; subst hy0; subst hy1_eq; rfl

/-- Monotonicity of faces under `next`: once a rectangular face is enclosed, no future toothpick
can ever enter its interior. -/
lemma faceW_next {s : Finset Stick} {b : Box} (hb : faceW (walls s) b) :
    faceW (walls (next s)) b := by
  refine ⟨hb.1, hb.2.1, ?_, ?_⟩
  · intro w hw
    have hw' := hb.2.2.1 hw
    simp only [walls, mem_biUnion] at hw' ⊢
    rcases hw' with ⟨u, hu, hwu⟩
    exact ⟨u, mem_union_left _ hu, hwu⟩
  · rw [Finset.disjoint_left]
    intro w hwin hwnext
    simp only [walls, mem_biUnion] at hwnext
    rcases hwnext with ⟨u, hu, hwu⟩
    simp only [next, mem_union] at hu
    rcases hu with hus | hunew
    · exact Finset.disjoint_left.mp hb.2.2.2 hwin (mem_biUnion.mpr ⟨u, hus, hwu⟩)
    · simp only [mem_biUnion, mem_image, mem_filter] at hunew
      rcases hunew with ⟨v, hvs, p, ⟨hpends, hpexp⟩, rfl⟩
      rcases p with ⟨x, y⟩
      rcases v with ⟨⟨vx, vy⟩, vo⟩
      cases vo
      · -- v is vertical, so new stick u = ((x, y), true) is horizontal
        simp only [Bool.not_false, ↓reduceIte, mem_insert, mem_singleton] at hwu
        simp only [ends, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton,
          Prod.mk.injEq] at hpends
        have hbounds : b.x₀ ≤ x ∧ x ≤ b.x₁ ∧ b.y₀ < y ∧ y < b.y₁ := by
          rcases hwu with rfl | rfl <;> rw [mem_interiorWalls_iff] at hwin <;>
            simp only [↓reduceIte] at hwin <;> omega
        by_cases hx_int : b.x₀ < x ∧ x < b.x₁
        · -- Strictly inside b: v puts a vertical wall inside interiorWalls b
          rcases hpends with ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩
          · have hvw : ((vx, vy - 1), false) ∈ walls s := by
              rw [mem_walls_iff]; simp only [Bool.false_eq_true, ↓reduceIte]
              left; convert hvs using 1; simp
            have hvin : ((vx, vy - 1), false) ∈ interiorWalls b :=
              mem_interiorWalls_vert (by omega) (by omega) (by omega) (by omega)
            exact Finset.disjoint_left.mp hb.2.2.2 hvin hvw
          · have hvw : ((vx, vy), false) ∈ walls s := by
              rw [mem_walls_iff]; simp only [Bool.false_eq_true, ↓reduceIte]
              right; exact hvs
            have hvin : ((vx, vy), false) ∈ interiorWalls b :=
              mem_interiorWalls_vert (by omega) (by omega) (by omega) (by omega)
            exact Finset.disjoint_left.mp hb.2.2.2 hvin hvw
        · -- On the left or right vertical rim of b: (x, y) is covered by two walls on rim b
          have hx_edge : x = b.x₀ ∨ x = b.x₁ := by omega
          have hw1 : ((x, y - 1), false) ∈ walls s :=
            hb.2.2.1 (mem_rim_vert (by omega) (by omega) hx_edge)
          have hw2 : ((x, y), false) ∈ walls s :=
            hb.2.2.1 (mem_rim_vert (by omega) (by omega) hx_edge)
          rw [mem_walls_iff] at hw1 hw2
          simp only [Bool.false_eq_true, ↓reduceIte] at hw1 hw2
          have h1 : ((x, y), false) ∈ s ∨ ((x, y - 1), false) ∈ s := by
            rcases hw1 with h | h
            · left; convert h using 1; simp
            · right; exact h
          have h2 : ((x, y + 1), false) ∈ s ∨ ((x, y), false) ∈ s := hw2
          have hnot_center : ((x, y), false) ≠ ((vx, vy), false) := by
            intro hEq
            simp only [Prod.mk.injEq, and_true] at hEq
            rcases hpends with ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩ <;> omega
          have hocc_mid : (x, y) ∈ occupied ((x, y), false) := by
            simp [occupied]
          have hocc_lo : (x, y) ∈ occupied ((x, y - 1), false) := by
            simp [occupied, ends]
          have hocc_hi : (x, y) ∈ occupied ((x, y + 1), false) := by
            simp [occupied, ends]
          rcases h1 with hm | hlo
          · exact hpexp ((x, y), false) (mem_erase.mpr ⟨hnot_center, hm⟩) hocc_mid
          · rcases h2 with hhi | hm
            · by_cases hEq : ((x, y - 1), false) = ((vx, vy), false)
              · have hne : ((x, y + 1), false) ≠ ((vx, vy), false) := by
                  intro hEq2
                  simp only [Prod.mk.injEq, and_true] at hEq hEq2
                  omega
                exact hpexp ((x, y + 1), false) (mem_erase.mpr ⟨hne, hhi⟩) hocc_hi
              · exact hpexp ((x, y - 1), false) (mem_erase.mpr ⟨hEq, hlo⟩) hocc_lo
            · exact hpexp ((x, y), false) (mem_erase.mpr ⟨hnot_center, hm⟩) hocc_mid
      · -- v is horizontal, so new stick u = ((x, y), false) is vertical
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_singleton] at hwu
        simp only [ends, ↓reduceIte, mem_insert, mem_singleton, Prod.mk.injEq] at hpends
        have hbounds : b.x₀ < x ∧ x < b.x₁ ∧ b.y₀ ≤ y ∧ y ≤ b.y₁ := by
          rcases hwu with rfl | rfl <;> rw [mem_interiorWalls_iff] at hwin <;>
            simp only [Bool.false_eq_true, ↓reduceIte] at hwin <;> omega
        by_cases hy_int : b.y₀ < y ∧ y < b.y₁
        · rcases hpends with ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩
          · have hvw : ((vx - 1, vy), true) ∈ walls s := by
              rw [mem_walls_iff]; simp only [↓reduceIte]
              left; convert hvs using 1; simp
            have hvin : ((vx - 1, vy), true) ∈ interiorWalls b :=
              mem_interiorWalls_horiz (by omega) (by omega) (by omega) (by omega)
            exact Finset.disjoint_left.mp hb.2.2.2 hvin hvw
          · have hvw : ((vx, vy), true) ∈ walls s := by
              rw [mem_walls_iff]; simp only [↓reduceIte]
              right; exact hvs
            have hvin : ((vx, vy), true) ∈ interiorWalls b :=
              mem_interiorWalls_horiz (by omega) (by omega) (by omega) (by omega)
            exact Finset.disjoint_left.mp hb.2.2.2 hvin hvw
        · have hy_edge : y = b.y₀ ∨ y = b.y₁ := by omega
          have hw1 : ((x - 1, y), true) ∈ walls s :=
            hb.2.2.1 (mem_rim_horiz (by omega) (by omega) hy_edge)
          have hw2 : ((x, y), true) ∈ walls s :=
            hb.2.2.1 (mem_rim_horiz (by omega) (by omega) hy_edge)
          rw [mem_walls_iff] at hw1 hw2
          simp only [↓reduceIte] at hw1 hw2
          have h1 : ((x, y), true) ∈ s ∨ ((x - 1, y), true) ∈ s := by
            rcases hw1 with h | h
            · left; convert h using 1; simp
            · right; exact h
          have h2 : ((x + 1, y), true) ∈ s ∨ ((x, y), true) ∈ s := hw2
          have hnot_center : ((x, y), true) ≠ ((vx, vy), true) := by
            intro hEq
            simp only [Prod.mk.injEq, and_true] at hEq
            rcases hpends with ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩ <;> omega
          have hocc_mid : (x, y) ∈ occupied ((x, y), true) := by simp [occupied]
          have hocc_lo : (x, y) ∈ occupied ((x - 1, y), true) := by simp [occupied, ends]
          have hocc_hi : (x, y) ∈ occupied ((x + 1, y), true) := by simp [occupied, ends]
          rcases h1 with hm | hlo
          · exact hpexp ((x, y), true) (mem_erase.mpr ⟨hnot_center, hm⟩) hocc_mid
          · rcases h2 with hhi | hm
            · by_cases hEq : ((x - 1, y), true) = ((vx, vy), true)
              · have hne : ((x + 1, y), true) ≠ ((vx, vy), true) := by
                  intro hEq2
                  simp only [Prod.mk.injEq, and_true] at hEq hEq2
                  omega
                exact hpexp ((x + 1, y), true) (mem_erase.mpr ⟨hne, hhi⟩) hocc_hi
              · exact hpexp ((x - 1, y), true) (mem_erase.mpr ⟨hEq, hlo⟩) hocc_lo
            · exact hpexp ((x, y), true) (mem_erase.mpr ⟨hnot_center, hm⟩) hocc_mid

lemma face_zero_false (b : Box) : ¬ face 0 b := by
  intro hb
  have hmem : ((b.x₀, b.y₀), true) ∈ rim b := mem_rim_horiz (le_refl _) hb.1 (Or.inl rfl)
  have hw := hb.2.2.1 hmem
  simp [stage, walls] at hw

lemma face_mono {n m : ℕ} {b : Box} (hnm : n ≤ m) (hb : face n b) : face m b := by
  by_cases hn : n = 0
  · subst hn; exact absurd hb (face_zero_false b)
  · induction m with
    | zero => omega
    | succ m ih =>
      by_cases hEq : n = m + 1
      · subst hEq; exact hb
      · have hle : n ≤ m := by omega
        have hbm : face m b := ih hle
        have hm0 : m ≠ 0 := by omega
        change faceW (walls (stage (m + 1))) b
        simp only [stage, hm0, ↓reduceIte]
        exact faceW_next hbm

/-- Rigid dihedral isometry on grid points. -/
def mapPt (sw fx fy : Bool) (p q : Pt) : Pt :=
  let r := if sw then (q.2, q.1) else q
  (p.1 + (if fx then -r.1 else r.1), p.2 + (if fy then -r.2 else r.2))

/-- Rigid dihedral isometry on toothpicks. -/
def mapStick (sw fx fy : Bool) (p : Pt) (u : Stick) : Stick :=
  (mapPt sw fx fy p u.1, xor sw u.2)

/-- Rigid dihedral isometry on unit walls. -/
def mapWall (sw fx fy : Bool) (p : Pt) (w : Stick) : Stick :=
  let q := mapPt sw fx fy p w.1
  if xor sw w.2 then
    ((if fx then q.1 - 1 else q.1, q.2), true)
  else
    ((q.1, if fy then q.2 - 1 else q.2), false)

lemma mapPt_injective (sw fx fy : Bool) (p : Pt) : Function.Injective (mapPt sw fx fy p) := by
  rintro ⟨x1, y1⟩ ⟨x2, y2⟩ h
  cases sw <;> cases fx <;> cases fy <;>
    simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h ⊢ <;>
    constructor <;> omega

lemma mapStick_injective (sw fx fy : Bool) (p : Pt) : Function.Injective (mapStick sw fx fy p) := by
  rintro ⟨q1, o1⟩ ⟨q2, o2⟩ h
  simp only [mapStick, Prod.mk.injEq] at h
  have hq := mapPt_injective sw fx fy p h.1
  cases sw <;> cases o1 <;> cases o2 <;> simp_all

lemma mapWall_injective (sw fx fy : Bool) (p : Pt) : Function.Injective (mapWall sw fx fy p) := by
  rintro ⟨⟨x1, y1⟩, o1⟩ ⟨⟨x2, y2⟩, o2⟩ h
  cases sw <;> cases fx <;> cases fy <;> cases o1 <;> cases o2 <;>
    simp [mapWall, mapPt] at h ⊢ <;> omega

lemma place_injective (sw fx fy : Bool) (p : Pt) : Function.Injective (place sw fx fy p) := by
  rintro ⟨a0, b0, a1, b1⟩ ⟨c0, d0, c1, d1⟩ h
  cases sw <;> cases fx <;> cases fy <;>
    simp only [place, Bool.false_eq_true, ↓reduceIte, Box.mk.injEq] at h ⊢ <;>
    omega

lemma place_comp (u1 v1 w1 u2 v2 w2 : Bool) (p1 p2 : Pt) :
    ∃ u3 v3 w3 : Bool, ∃ p3 : Pt, ∀ b : Box,
      place u1 v1 w1 p1 (place u2 v2 w2 p2 b) = place u3 v3 w3 p3 b := by
  refine ⟨xor u1 u2, xor v1 (if u1 then w2 else v2), xor w1 (if u1 then v2 else w2),
    mapPt u1 v1 w1 p1 p2, fun b => ?_⟩
  rcases b with ⟨x0, y0, x1, y1⟩
  cases u1 <;> cases v1 <;> cases w1 <;> cases u2 <;> cases v2 <;> cases w2 <;>
    simp only [place, mapPt, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Box.mk.injEq] <;> omega

lemma isHidden_image_place {s : ℕ} {g : Finset Box} (hg : IsHidden s g)
    (u v w : Bool) (p : Pt) : IsHidden s (g.image (place u v w p)) := by
  rcases hg with ⟨u2, v2, w2, p2, rfl⟩
  rcases place_comp u v w u2 v2 w2 p p2 with ⟨u3, v3, w3, p3, hcomp⟩
  refine ⟨u3, v3, w3, p3, ?_⟩
  rw [Finset.image_image]
  congr 1
  funext b
  exact hcomp b

def invPt (sw fx fy : Bool) (p q : Pt) : Pt :=
  let a := if fx then p.1 - q.1 else q.1 - p.1
  let b := if fy then p.2 - q.2 else q.2 - p.2
  if sw then (b, a) else (a, b)

def invWall (sw fx fy : Bool) (p : Pt) (w : Stick) : Stick :=
  let q := if w.2 then
    (if fx then w.1.1 + 1 else w.1.1, w.1.2)
  else
    (w.1.1, if fy then w.1.2 + 1 else w.1.2)
  (invPt sw fx fy p q, xor sw w.2)

lemma mapWall_invWall (sw fx fy : Bool) (p : Pt) (w : Stick) :
    mapWall sw fx fy p (invWall sw fx fy p w) = w := by
  rcases w with ⟨⟨x, y⟩, o⟩
  cases sw <;> cases fx <;> cases fy <;> cases o <;>
    simp [mapWall, invWall, mapPt, invPt] <;> omega

lemma ends_mapStick (sw fx fy : Bool) (p : Pt) (u : Stick) :
    ends (mapStick sw fx fy p u) = (ends u).image (mapPt sw fx fy p) := by
  rcases u with ⟨⟨x, y⟩, o⟩
  cases sw <;> cases fx <;> cases fy <;> cases o <;>
    ext ⟨a, b⟩ <;> simp [mapStick, mapPt, ends] <;> omega

lemma occupied_mapStick (sw fx fy : Bool) (p : Pt) (u : Stick) :
    occupied (mapStick sw fx fy p u) = (occupied u).image (mapPt sw fx fy p) := by
  rw [occupied, occupied, image_insert, ← ends_mapStick]
  rfl

lemma walls_singleton_mapStick (sw fx fy : Bool) (p : Pt) (u : Stick) :
    walls {mapStick sw fx fy p u} = (walls {u}).image (mapWall sw fx fy p) := by
  rcases u with ⟨⟨x, y⟩, o⟩
  cases sw <;> cases fx <;> cases fy <;> cases o <;>
    (ext ⟨⟨a, b⟩, h⟩; simp only [walls, singleton_biUnion, mapStick, mapWall, mapPt,
      image_insert, image_singleton, mem_insert, mem_singleton, Prod.mk.injEq,
      Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte];
     constructor <;> rintro (⟨⟨h1, h2⟩, rfl⟩ | ⟨⟨h1, h2⟩, rfl⟩) <;>
       first | (left; exact ⟨⟨by omega, by omega⟩, rfl⟩) | (right; exact ⟨⟨by omega, by omega⟩, rfl⟩))

lemma walls_image_mapStick (sw fx fy : Bool) (p : Pt) (s : Finset Stick) :
    walls (s.image (mapStick sw fx fy p)) = (walls s).image (mapWall sw fx fy p) := by
  ext w
  simp only [walls, mem_biUnion, mem_image]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, hw⟩
    have h1 : w ∈ walls {mapStick sw fx fy p u} := by simpa [walls] using hw
    rw [walls_singleton_mapStick, mem_image] at h1
    rcases h1 with ⟨w0, hw0, rfl⟩
    simp only [walls, singleton_biUnion] at hw0
    exact ⟨w0, ⟨u, hu, hw0⟩, rfl⟩
  · rintro ⟨w0, ⟨u, hu, hw0⟩, rfl⟩
    have h1 : mapWall sw fx fy p w0 ∈ (walls {u}).image (mapWall sw fx fy p) :=
      mem_image_of_mem _ (by simpa [walls] using hw0)
    rw [← walls_singleton_mapStick] at h1
    simp only [walls, singleton_biUnion] at h1
    exact ⟨mapStick sw fx fy p u, ⟨u, hu, rfl⟩, h1⟩

lemma rim_place (sw fx fy : Bool) (p : Pt) (b : Box) :
    rim (place sw fx fy p b) = (rim b).image (mapWall sw fx fy p) := by
  ext w
  rw [mem_rim_iff, mem_image]
  constructor
  · intro hw
    refine ⟨invWall sw fx fy p w, ?_, mapWall_invWall sw fx fy p w⟩
    rw [mem_rim_iff]
    rcases w with ⟨⟨wx, wy⟩, wo⟩
    cases sw <;> cases fx <;> cases fy <;> cases wo <;>
      simp only [place, invWall, invPt, Bool.xor_false, Bool.xor_true, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hw ⊢ <;> omega
  · rintro ⟨⟨⟨x, y⟩, o⟩, hr, rfl⟩
    rw [mem_rim_iff] at hr
    cases sw <;> cases fx <;> cases fy <;> cases o <;>
      simp only [mapWall, mapPt, place, Bool.xor_false, Bool.xor_true, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr ⊢ <;> omega

lemma interiorWalls_place (sw fx fy : Bool) (p : Pt) (b : Box) :
    interiorWalls (place sw fx fy p b) = (interiorWalls b).image (mapWall sw fx fy p) := by
  ext w
  rw [mem_interiorWalls_iff, mem_image]
  constructor
  · intro hw
    refine ⟨invWall sw fx fy p w, ?_, mapWall_invWall sw fx fy p w⟩
    rw [mem_interiorWalls_iff]
    rcases w with ⟨⟨wx, wy⟩, wo⟩
    cases sw <;> cases fx <;> cases fy <;> cases wo <;>
      simp only [place, invWall, invPt, Bool.xor_false, Bool.xor_true, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hw ⊢ <;> omega
  · rintro ⟨⟨⟨x, y⟩, o⟩, hr, rfl⟩
    rw [mem_interiorWalls_iff] at hr
    cases sw <;> cases fx <;> cases fy <;> cases o <;>
      simp only [mapWall, mapPt, place, Bool.xor_false, Bool.xor_true, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr ⊢ <;> omega

lemma faceW_image_mapWall {W : Finset Stick} {b : Box}
    (sw fx fy : Bool) (p : Pt) (hb : faceW W b) :
    faceW (W.image (mapWall sw fx fy p)) (place sw fx fy p b) := by
  have hbx := hb.1
  have hby := hb.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases sw <;> cases fx <;> cases fy <;> simp only [place, Bool.false_eq_true, ↓reduceIte] <;>
      omega
  · cases sw <;> cases fx <;> cases fy <;> simp only [place, Bool.false_eq_true, ↓reduceIte] <;>
      omega
  · rw [rim_place]
    exact Finset.image_subset_image hb.2.2.1
  · rw [interiorWalls_place, Finset.disjoint_left]
    intro w hw1 hw2
    rcases mem_image.mp hw1 with ⟨w1, hw1', rfl⟩
    rcases mem_image.mp hw2 with ⟨w2, hw2', hEq⟩
    have := mapWall_injective sw fx fy p hEq
    subst this
    exact Finset.disjoint_left.mp hb.2.2.2 hw1' hw2'

/-!
## Layer 2: Corner Automaton `Q` and Self-Similar Block `B`
-/

/-- The L-shaped blocked quadrant `{ (x, y) | x ≤ -1 ∧ y ≤ 0 }`. -/
def blocked (p : Pt) : Prop := p.1 ≤ -1 ∧ p.2 ≤ 0

instance instDecidablePredBlocked : DecidablePred blocked :=
  fun p => inferInstanceAs (Decidable (p.1 ≤ -1 ∧ p.2 ≤ 0))

/-- New sticks added in one step, avoiding points satisfying `blk`. -/
def stepFrom (blk : Pt → Prop) [DecidablePred blk] (s : Finset Stick) : Finset Stick :=
  s.biUnion fun u =>
    ((ends u).filter fun p => ¬ blk p ∧ ∀ v ∈ s.erase u, p ∉ occupied v).image
      fun p => (p, !u.2)

lemma next_eq_union_stepFrom (s : Finset Stick) :
    next s = s ∪ stepFrom (fun _ => False) s := by
  ext u
  simp [next, stepFrom]

def nextQ (s : Finset Stick) : Finset Stick :=
  s ∪ stepFrom blocked s

def Q : ℕ → Finset Stick
  | 0 => ∅
  | n + 1 => if n = 0 then {((0, 0), false)} else nextQ (Q n)

lemma Q_zero : Q 0 = ∅ := rfl
lemma Q_one : Q 1 = {((0, 0), false)} := rfl
lemma Q_succ_succ (n : ℕ) : Q (n + 2) = nextQ (Q (n + 1)) := rfl

lemma Q_mono {a b : ℕ} (hab : a ≤ b) : Q a ⊆ Q b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Subset.rfl
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; exact Subset.rfl
    · have hle : a ≤ b := by omega
      have hsub := ih hle
      cases b with
      | zero =>
        have ha : a = 0 := by omega
        subst ha; simp [Q]
      | succ k =>
        exact hsub.trans subset_union_left

lemma mem_Q_one_of_pos {t : ℕ} (ht : 1 ≤ t) : ((0, 0), false) ∈ Q t :=
  Q_mono ht (by simp [Q_one])

lemma Q_stepFrom_ne_origin {t : ℕ} (ht : 1 ≤ t) {v : Stick} (hv : v ∈ Q t) {p : Pt}
    (hend : p ∈ ends v) (hexp : ∀ w ∈ (Q t).erase v, p ∉ occupied w) : p ≠ (0, 0) := by
  intro hp
  subst hp
  have horig : ((0, 0), false) ∈ Q t := mem_Q_one_of_pos ht
  by_cases hEq : ((0, 0), false) = v
  · subst hEq; simp [ends] at hend
  · exact hexp ((0, 0), false) (mem_erase.mpr ⟨hEq, horig⟩) (by simp [occupied])

lemma mem_stepFrom_iff {blk : Pt → Prop} [DecidablePred blk] {s : Finset Stick} {u : Stick} :
    u ∈ stepFrom blk s ↔
      ∃ v ∈ s, u.1 ∈ ends v ∧ u.2 = !v.2 ∧ ¬ blk u.1 ∧
        ∀ w ∈ s.erase v, u.1 ∉ occupied w := by
  simp only [stepFrom, mem_biUnion, mem_image, mem_filter]
  constructor
  · rintro ⟨v, hv, p, ⟨hp1, hp2, hp3⟩, rfl⟩
    exact ⟨v, hv, hp1, rfl, hp2, hp3⟩
  · rintro ⟨v, hv, h1, h2, h3, h4⟩
    exact ⟨v, hv, u.1, ⟨h1, h3, h4⟩, Prod.ext rfl h2.symm⟩

lemma occupied_of_mem_walls_horiz {s : Finset Stick} {x y : ℤ}
    (hw : ((x, y), true) ∈ walls s) :
    (∃ u ∈ s, (x, y) ∈ occupied u) ∧ (∃ u ∈ s, (x + 1, y) ∈ occupied u) := by
  rw [mem_walls_iff] at hw
  simp only [↓reduceIte] at hw
  rcases hw with h1 | h2
  · exact ⟨⟨((x + 1, y), true), h1, by simp [occupied, ends]⟩,
           ⟨((x + 1, y), true), h1, by simp [occupied]⟩⟩
  · exact ⟨⟨((x, y), true), h2, by simp [occupied]⟩,
           ⟨((x, y), true), h2, by simp [occupied, ends]⟩⟩

lemma occupied_of_mem_walls_vert {s : Finset Stick} {x y : ℤ}
    (hw : ((x, y), false) ∈ walls s) :
    (∃ u ∈ s, (x, y) ∈ occupied u) ∧ (∃ u ∈ s, (x, y + 1) ∈ occupied u) := by
  rw [mem_walls_iff] at hw
  simp only [Bool.false_eq_true, ↓reduceIte] at hw
  rcases hw with h1 | h2
  · exact ⟨⟨((x, y + 1), false), h1, by simp [occupied, ends]⟩,
           ⟨((x, y + 1), false), h1, by simp [occupied]⟩⟩
  · exact ⟨⟨((x, y), false), h2, by simp [occupied]⟩,
           ⟨((x, y), false), h2, by simp [occupied, ends]⟩⟩

lemma mapStick_not_orient (sw fx fy : Bool) (p : Pt) (q : Pt) (o : Bool) :
    (mapPt sw fx fy p q, !(mapStick sw fx fy p (q, o)).2) = mapStick sw fx fy p (q, !o) := by
  cases sw <;> cases o <;> simp [mapStick]

/-- Key locality lemma: how an isometrically embedded piece `C₀.image f ⊆ S` contributes to
`stepFrom blk S`. -/
lemma piece_stepFrom_iff {blk : Pt → Prop} [DecidablePred blk]
    (sw fx fy : Bool) (p₀ : Pt) {C₀ S : Finset Stick}
    (hsub : C₀.image (mapStick sw fx fy p₀) ⊆ S) {v : Stick} (hv : v ∈ C₀) {u : Stick} :
    (u.1 ∈ ends (mapStick sw fx fy p₀ v) ∧ u.2 = !(mapStick sw fx fy p₀ v).2 ∧
      ¬ blk u.1 ∧ ∀ w ∈ S.erase (mapStick sw fx fy p₀ v), u.1 ∉ occupied w) ↔
    (∃ q ∈ ends v, u = mapStick sw fx fy p₀ (q, !v.2) ∧
      ¬ blk (mapPt sw fx fy p₀ q) ∧
      (∀ w₀ ∈ C₀.erase v, q ∉ occupied w₀) ∧
      (∀ w ∈ S, w ∉ C₀.image (mapStick sw fx fy p₀) → mapPt sw fx fy p₀ q ∉ occupied w)) := by
  rcases v with ⟨vp, vo⟩
  let f := mapStick sw fx fy p₀
  let fp := mapPt sw fx fy p₀
  have hfinj : Function.Injective f := mapStick_injective sw fx fy p₀
  have hfpinj : Function.Injective fp := mapPt_injective sw fx fy p₀
  constructor
  · rintro ⟨hend, ho, hblk, hexp⟩
    rw [ends_mapStick, mem_image] at hend
    rcases hend with ⟨q, hq, hqu⟩
    refine ⟨q, hq, ?_, ?_, ?_, ?_⟩
    · apply Prod.ext
      · exact hqu.symm
      · rw [ho]; cases sw <;> cases vo <;> simp [mapStick]
    · rwa [hqu]
    · intro w₀ hw₀ hmem
      have hw₀_ne : w₀ ≠ (vp, vo) := (mem_erase.mp hw₀).1
      have hw₀_in : w₀ ∈ C₀ := (mem_erase.mp hw₀).2
      have hfw : f w₀ ∈ S.erase (f (vp, vo)) :=
        mem_erase.mpr ⟨fun h => hw₀_ne (hfinj h), hsub (mem_image_of_mem f hw₀_in)⟩
      have hocc : mapPt sw fx fy p₀ q ∈ occupied (f w₀) := by
        rw [occupied_mapStick]
        exact mem_image_of_mem (mapPt sw fx fy p₀) hmem
      rw [hqu] at hocc
      exact hexp (f w₀) hfw hocc
    · intro w hwS hwNot hocc
      have hne : w ≠ f (vp, vo) := fun h => hwNot (h ▸ mem_image_of_mem f hv)
      rw [hqu] at hocc
      exact hexp w (mem_erase.mpr ⟨hne, hwS⟩) hocc
  · rintro ⟨q, hq, rfl, hblk, hexpC, hexpOut⟩
    refine ⟨?_, ?_, hblk, ?_⟩
    · rw [ends_mapStick]
      exact mem_image_of_mem fp hq
    · cases sw <;> cases vo <;> simp [mapStick]
    · intro w hw hocc
      have hne : w ≠ f (vp, vo) := (mem_erase.mp hw).1
      have hwS : w ∈ S := (mem_erase.mp hw).2
      by_cases hwC : w ∈ C₀.image f
      · rcases mem_image.mp hwC with ⟨w₀, hw₀C, rfl⟩
        have hw₀ne : w₀ ≠ (vp, vo) := fun h => hne (by rw [h])
        rw [occupied_mapStick, mem_image] at hocc
        rcases hocc with ⟨q', hq', hq'eq⟩
        have : q' = q := hfpinj hq'eq
        subst this
        exact hexpC w₀ (mem_erase.mpr ⟨hw₀ne, hw₀C⟩) hq'
      · exact hexpOut w hwS hwC hocc

/-- The three child isometries of `B j` inside `B (j + 1)`. -/
def tNE (m : ℤ) : Stick → Stick := mapStick false false false (m, m)
def tNW (m : ℤ) : Stick → Stick := mapStick false true false (-m, m)
def tSE (m : ℤ) : Stick → Stick := mapStick true false true (m - 1, -m)

def pNE (m : ℤ) : Pt → Pt := mapPt false false false (m, m)
def pNW (m : ℤ) : Pt → Pt := mapPt false true false (-m, m)
def pSE (m : ℤ) : Pt → Pt := mapPt true false true (m - 1, -m)

lemma pNE_apply (m : ℤ) (q : Pt) : pNE m q = (m + q.1, m + q.2) := by
  simp [pNE, mapPt]
lemma pNW_apply (m : ℤ) (q : Pt) : pNW m q = (-m - q.1, m + q.2) := by
  simp [pNW, mapPt]; omega
lemma pSE_apply (m : ℤ) (q : Pt) : pSE m q = (m - 1 + q.2, -m - q.1) := by
  simp [pSE, mapPt]; omega

/-- Recursive definition of the self-similar corner block `B j` (`j ≥ 1`). -/
def B : ℕ → Finset Stick
  | 0 => ∅
  | 1 => {((0, 0), false), ((0, 1), true)}
  | j + 2 =>
    let m : ℤ := (2 : ℤ) ^ j
    B (j + 1) ∪ (B (j + 1)).image (tNE m) ∪ (B (j + 1)).image (tNW m) ∪ (B (j + 1)).image (tSE m)

lemma B_one : B 1 = {((0, 0), false), ((0, 1), true)} := rfl

lemma B_succ (j : ℕ) (hj : 1 ≤ j) :
    B (j + 1) =
      B j ∪ (B j).image (tNE (2 ^ (j - 1))) ∪
      (B j).image (tNW (2 ^ (j - 1))) ∪ (B j).image (tSE (2 ^ (j - 1))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simp [B]

lemma mem_B_origin {j : ℕ} (hj : 1 ≤ j) : ((0, 0), false) ∈ B j := by
  induction j with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [B_one]
    | succ k' =>
      rw [B_succ (k' + 1) (by omega)]
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ (ih (by omega))))

/-- Full inductive invariant for `Q` and `B` at level `j ≥ 2` (`m = 2^(j-1)`, `n = 2^j`). -/
structure QInv (j : ℕ) : Prop where
  q_eq : Q (2 ^ j) = insert ((2 ^ (j - 1) - 1, -(2 ^ (j - 1))), true) (B j)
  q_sub : Q (2 ^ j - 1) ⊆ B j
  q_extra_not_mem : ((2 ^ (j - 1) - 1, -(2 ^ (j - 1))), true) ∉ B j
  b_bounds : ∀ u ∈ B j, ∀ p ∈ occupied u,
    -(2 ^ (j - 1) : ℤ) ≤ p.1 ∧ p.1 ≤ 2 ^ (j - 1) ∧
    -(2 ^ (j - 1) : ℤ) ≤ p.2 ∧ p.2 ≤ 2 ^ (j - 1) ∧
    ¬ (p.1 ≤ -2 ∧ p.2 ≤ -1) ∧
    (p.1 = -(2 ^ (j - 1) : ℤ) → p.2 = 2 ^ (j - 1)) ∧
    (p.1 = 2 ^ (j - 1) → p.2 = 2 ^ (j - 1)) ∧
    (p.2 = -(2 ^ (j - 1) : ℤ) → p.1 = 2 ^ (j - 1) - 1)
  q_bounds : ∀ t, t ≤ 2 ^ j - 1 → ∀ u ∈ Q t, ∀ p ∈ occupied u,
    -(2 ^ (j - 1) : ℤ) + 1 ≤ p.1 ∧ p.1 ≤ 2 ^ (j - 1) - 1 ∧
    -(2 ^ (j - 1) : ℤ) ≤ p.2 ∧ p.2 ≤ 2 ^ (j - 1) ∧
    ¬ (p.1 ≤ -2 ∧ p.2 ≤ -1) ∧
    (p.2 = -(2 ^ (j - 1) : ℤ) → p.1 = 2 ^ (j - 1) - 1) ∧
    (t ≤ 2 ^ j - 2 → -(2 ^ (j - 1) : ℤ) + 1 ≤ p.2)
  wall_top : ∀ x : ℤ, -(2 ^ (j - 1) : ℤ) ≤ x → x < 2 ^ (j - 1) →
    ((x, 2 ^ (j - 1)), true) ∈ walls (B j)
  wall_right : ∀ y : ℤ, -(2 ^ (j - 1) : ℤ) ≤ y → y < 2 ^ (j - 1) →
    ((2 ^ (j - 1) - 1, y), false) ∈ walls (B j)
  wall_left : ∀ y : ℤ, 0 ≤ y → y < 2 ^ (j - 1) →
    ((-(2 ^ (j - 1) : ℤ) + 1, y), false) ∈ walls (B j)
  wall_bot : ∀ x : ℤ, -1 ≤ x → x < 2 ^ (j - 1) - 1 →
    ((x, -(2 ^ (j - 1) : ℤ) + 1), true) ∈ walls (B j)
  step_B : stepFrom blocked (B j) =
    {((-(2 ^ (j - 1) : ℤ), 2 ^ (j - 1)), false),
     ((2 ^ (j - 1), 2 ^ (j - 1)), false),
     ((2 ^ (j - 1) - 1, -(2 ^ (j - 1))), true)}

/-- Occupied boundary points of `B j` derived directly from its four solid walls. -/
lemma QInv.occ_top {j : ℕ} (hj : 2 ≤ j) (h : QInv j) {x : ℤ}
    (hx1 : -(2 ^ (j - 1) : ℤ) ≤ x) (hx2 : x ≤ 2 ^ (j - 1)) :
    ∃ u ∈ B j, (x, (2 ^ (j - 1) : ℤ)) ∈ occupied u := by
  have hm : (2 : ℤ) ≤ 2 ^ (j - 1) := by
    have : 1 ≤ j - 1 := by omega
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j - 1) := pow_le_pow_right₀ (by norm_num) this
  by_cases hlt : x < 2 ^ (j - 1)
  · exact (occupied_of_mem_walls_horiz (h.wall_top x hx1 hlt)).1
  · have hx : x = 2 ^ (j - 1) := by omega
    subst hx
    have h2 := (occupied_of_mem_walls_horiz (h.wall_top (2 ^ (j - 1) - 1) (by omega) (by omega))).2
    simpa [sub_add_cancel] using h2

lemma QInv.occ_right {j : ℕ} (hj : 2 ≤ j) (h : QInv j) {y : ℤ}
    (hy1 : -(2 ^ (j - 1) : ℤ) ≤ y) (hy2 : y ≤ 2 ^ (j - 1)) :
    ∃ u ∈ B j, ((2 ^ (j - 1) : ℤ) - 1, y) ∈ occupied u := by
  have hm : (2 : ℤ) ≤ 2 ^ (j - 1) := by
    have : 1 ≤ j - 1 := by omega
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j - 1) := pow_le_pow_right₀ (by norm_num) this
  by_cases hlt : y < 2 ^ (j - 1)
  · exact (occupied_of_mem_walls_vert (h.wall_right y hy1 hlt)).1
  · have hy : y = 2 ^ (j - 1) := by omega
    subst hy
    have h2 := (occupied_of_mem_walls_vert (h.wall_right (2 ^ (j - 1) - 1) (by omega) (by omega))).2
    simpa [sub_add_cancel] using h2

lemma QInv.occ_left {j : ℕ} (hj : 2 ≤ j) (h : QInv j) {y : ℤ}
    (hy1 : 0 ≤ y) (hy2 : y ≤ 2 ^ (j - 1)) :
    ∃ u ∈ B j, (-(2 ^ (j - 1) : ℤ) + 1, y) ∈ occupied u := by
  have hm : (2 : ℤ) ≤ 2 ^ (j - 1) := by
    have : 1 ≤ j - 1 := by omega
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j - 1) := pow_le_pow_right₀ (by norm_num) this
  by_cases hlt : y < 2 ^ (j - 1)
  · exact (occupied_of_mem_walls_vert (h.wall_left y hy1 hlt)).1
  · have hy : y = 2 ^ (j - 1) := by omega
    subst hy
    have h2 := (occupied_of_mem_walls_vert (h.wall_left (2 ^ (j - 1) - 1) (by omega) (by omega))).2
    simpa [sub_add_cancel] using h2

lemma QInv.occ_bot {j : ℕ} (hj : 2 ≤ j) (h : QInv j) {x : ℤ}
    (hx1 : -1 ≤ x) (hx2 : x ≤ 2 ^ (j - 1) - 1) :
    ∃ u ∈ B j, (x, -(2 ^ (j - 1) : ℤ) + 1) ∈ occupied u := by
  have hm : (2 : ℤ) ≤ 2 ^ (j - 1) := by
    have : 1 ≤ j - 1 := by omega
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j - 1) := pow_le_pow_right₀ (by norm_num) this
  by_cases hlt : x < 2 ^ (j - 1) - 1
  · exact (occupied_of_mem_walls_horiz (h.wall_bot x hx1 hlt)).1
  · have hx : x = 2 ^ (j - 1) - 1 := by omega
    subst hx
    rcases (occupied_of_mem_walls_horiz (h.wall_bot (2 ^ (j - 1) - 2) (by omega) (by omega))).2 with ⟨u, hu, hocc⟩
    exact ⟨u, hu, by convert hocc using 1; ext <;> dsimp <;> try omega⟩

/-- Any `Q`-step from `Q (2^j - 1)` produces `B j` plus the single extra stick. -/
lemma QInv.B_eq_union_erase {j : ℕ} (hj : 2 ≤ j) (h : QInv j) :
    B j = Q (2 ^ j - 1) ∪ (stepFrom blocked (Q (2 ^ j - 1))).erase
      ((2 ^ (j - 1) - 1, -(2 ^ (j - 1))), true) := by
  have hpow : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQstep : Q (2 ^ j) = Q (2 ^ j - 1) ∪ stepFrom blocked (Q (2 ^ j - 1)) := by
    obtain ⟨r, hr⟩ : ∃ r, 2 ^ j = r + 2 := ⟨2 ^ j - 2, by omega⟩
    rw [hr]; simp [Q_succ_succ, nextQ]
  have hEq : insert ((2 ^ (j - 1) - 1, -(2 ^ (j - 1))), true) (B j) =
      Q (2 ^ j - 1) ∪ stepFrom blocked (Q (2 ^ j - 1)) := by
    rw [← h.q_eq, hQstep]
  ext u
  constructor
  · intro hu
    have hu_ne : u ≠ ((2 ^ (j - 1) - 1, -(2 ^ (j - 1))), true) :=
      fun heq => h.q_extra_not_mem (heq ▸ hu)
    have hmem : u ∈ Q (2 ^ j - 1) ∪ stepFrom blocked (Q (2 ^ j - 1)) := by
      rw [← hEq]; exact mem_insert_of_mem hu
    rcases mem_union.mp hmem with h1 | h2
    · exact mem_union_left _ h1
    · exact mem_union_right _ (mem_erase.mpr ⟨hu_ne, h2⟩)
  · intro hu
    rcases mem_union.mp hu with h1 | h2
    · exact h.q_sub h1
    · have hne := (mem_erase.mp h2).1
      have hst := (mem_erase.mp h2).2
      have hmem : u ∈ insert ((2 ^ (j - 1) - 1, -(2 ^ (j - 1))), true) (B j) := by
        rw [hEq]; exact mem_union_right _ hst
      exact (mem_insert.mp hmem).resolve_left hne

/-- Base case `j = 2`: verified directly by finite evaluation. -/
lemma QInv_two : QInv 2 := by
  have hq_eq : Q 4 = insert ((1, -2), true) (B 2) := by decide
  have hq_sub : Q 3 ⊆ B 2 := by decide
  have hq_extra : ((1, -2), true) ∉ B 2 := by decide
  have hstep_B : stepFrom blocked (B 2) =
      {((-2, 2), false), ((2, 2), false), ((1, -2), true)} := by decide
  refine ⟨by simpa using hq_eq, by simpa using hq_sub, by simpa using hq_extra,
    ?_, ?_, ?_, ?_, ?_, ?_, by simpa using hstep_B⟩
  · have hb : ∀ u ∈ B 2, ∀ p ∈ occupied u,
        (-2 : ℤ) ≤ p.1 ∧ p.1 ≤ 2 ∧ (-2 : ℤ) ≤ p.2 ∧ p.2 ≤ 2 ∧
        ¬ (p.1 ≤ -2 ∧ p.2 ≤ -1) ∧
        (p.1 = -2 → p.2 = 2) ∧ (p.1 = 2 → p.2 = 2) ∧ (p.2 = -2 → p.1 = 1) := by decide
    simpa using hb
  · intro t ht
    have h0 : ∀ u ∈ Q 0, ∀ p ∈ occupied u,
        (-1 : ℤ) ≤ p.1 ∧ p.1 ≤ 1 ∧ (-2 : ℤ) ≤ p.2 ∧ p.2 ≤ 2 ∧
        ¬ (p.1 ≤ -2 ∧ p.2 ≤ -1) ∧ (p.2 = -2 → p.1 = 1) ∧ (-1 : ℤ) ≤ p.2 := by decide
    have h1 : ∀ u ∈ Q 1, ∀ p ∈ occupied u,
        (-1 : ℤ) ≤ p.1 ∧ p.1 ≤ 1 ∧ (-2 : ℤ) ≤ p.2 ∧ p.2 ≤ 2 ∧
        ¬ (p.1 ≤ -2 ∧ p.2 ≤ -1) ∧ (p.2 = -2 → p.1 = 1) ∧ (-1 : ℤ) ≤ p.2 := by decide
    have h2 : ∀ u ∈ Q 2, ∀ p ∈ occupied u,
        (-1 : ℤ) ≤ p.1 ∧ p.1 ≤ 1 ∧ (-2 : ℤ) ≤ p.2 ∧ p.2 ≤ 2 ∧
        ¬ (p.1 ≤ -2 ∧ p.2 ≤ -1) ∧ (p.2 = -2 → p.1 = 1) ∧ (-1 : ℤ) ≤ p.2 := by decide
    have h3 : ∀ u ∈ Q 3, ∀ p ∈ occupied u,
        (-1 : ℤ) ≤ p.1 ∧ p.1 ≤ 1 ∧ (-2 : ℤ) ≤ p.2 ∧ p.2 ≤ 2 ∧
        ¬ (p.1 ≤ -2 ∧ p.2 ≤ -1) ∧ (p.2 = -2 → p.1 = 1) := by decide
    have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    have hpow2 : (2 : ℤ) ^ (2 - 1) = 2 := by norm_num
    have hpow4 : (2 : ℕ) ^ 2 - 2 = 2 := by norm_num
    rw [hpow2, hpow4]
    rcases ht' with rfl | rfl | rfl | rfl
    · intro u hu p hp; have := h0 u hu p hp; refine ⟨by omega, by omega, by omega, by omega, this.2.2.2.2.1, by omega, fun _ => by omega⟩
    · intro u hu p hp; have := h1 u hu p hp; refine ⟨by omega, by omega, by omega, by omega, this.2.2.2.2.1, by omega, fun _ => by omega⟩
    · intro u hu p hp; have := h2 u hu p hp; refine ⟨by omega, by omega, by omega, by omega, this.2.2.2.2.1, by omega, fun _ => by omega⟩
    · intro u hu p hp; have := h3 u hu p hp; refine ⟨by omega, by omega, by omega, by omega, this.2.2.2.2.1, by omega, fun hle => by omega⟩
  · intro x hx1 hx2
    have hw : ((-2, 2), true) ∈ walls (B 2) ∧ ((-1, 2), true) ∈ walls (B 2) ∧
        ((0, 2), true) ∈ walls (B 2) ∧ ((1, 2), true) ∈ walls (B 2) := by decide
    have hx : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 := by norm_num at hx1 hx2; omega
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> tauto
  · intro y hy1 hy2
    have hw : ((1, -2), false) ∈ walls (B 2) ∧ ((1, -1), false) ∈ walls (B 2) ∧
        ((1, 0), false) ∈ walls (B 2) ∧ ((1, 1), false) ∈ walls (B 2) := by decide
    have hy : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 := by norm_num at hy1 hy2; omega
    rcases hy with rfl | rfl | rfl | rfl <;> norm_num <;> tauto
  · intro y hy1 hy2
    have hw : ((-1, 0), false) ∈ walls (B 2) ∧ ((-1, 1), false) ∈ walls (B 2) := by decide
    have hy : y = 0 ∨ y = 1 := by norm_num at hy1 hy2; omega
    rcases hy with rfl | rfl <;> norm_num <;> tauto
  · intro x hx1 hx2
    have hw : ((-1, -1), true) ∈ walls (B 2) ∧ ((0, -1), true) ∈ walls (B 2) := by decide
    have hx : x = -1 ∨ x = 0 := by norm_num at hx1 hx2; omega
    rcases hx with rfl | rfl <;> norm_num <;> tauto

lemma two_le_pow_sub_one {j : ℕ} (hj : 2 ≤ j) : (2 : ℤ) ≤ 2 ^ (j - 1) := by
  have : 1 ≤ j - 1 := by omega
  calc (2 : ℤ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (j - 1) := pow_le_pow_right₀ (by norm_num) this

lemma pow_succ_eq_two_mul_int {j : ℕ} (hj : 1 ≤ j) :
    (2 : ℤ) ^ j = 2 * (2 : ℤ) ^ (j - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simp [pow_succ, mul_comm]

lemma QInv.occ_extra_point {j : ℕ} (hj : 2 ≤ j) (h : QInv j) :
    ∃ u ∈ Q (2 ^ j - 1), ((2 ^ (j - 1) : ℤ) - 1, -(2 ^ (j - 1) : ℤ)) ∈ occupied u := by
  have hpow : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQstep : Q (2 ^ j) = Q (2 ^ j - 1) ∪ stepFrom blocked (Q (2 ^ j - 1)) := by
    obtain ⟨r, hr⟩ : ∃ r, 2 ^ j = r + 2 := ⟨2 ^ j - 2, by omega⟩
    rw [hr]; simp [Q_succ_succ, nextQ]
  have hmem : ((2 ^ (j - 1) - 1, -(2 ^ (j - 1))), true) ∈ Q (2 ^ j) := by
    rw [h.q_eq]; exact mem_insert_self _ _
  rw [hQstep, mem_union] at hmem
  rcases hmem with h1 | h2
  · exact absurd (h.q_sub h1) h.q_extra_not_mem
  · rw [mem_stepFrom_iff] at h2
    rcases h2 with ⟨v, hv, hend, _, _, _⟩
    exact ⟨v, hv, mem_insert_of_mem hend⟩

lemma QInv.b_bounds_succ {j : ℕ} (hj : 2 ≤ j) (h : QInv j) :
    ∀ u ∈ B (j + 1), ∀ p ∈ occupied u,
      -(2 ^ j : ℤ) ≤ p.1 ∧ p.1 ≤ 2 ^ j ∧
      -(2 ^ j : ℤ) ≤ p.2 ∧ p.2 ≤ 2 ^ j ∧
      ¬ (p.1 ≤ -2 ∧ p.2 ≤ -1) ∧
      (p.1 = -(2 ^ j : ℤ) → p.2 = 2 ^ j) ∧
      (p.1 = 2 ^ j → p.2 = 2 ^ j) ∧
      (p.2 = -(2 ^ j : ℤ) → p.1 = 2 ^ j - 1) := by
  have hm2 : (2 : ℤ) ≤ 2 ^ (j - 1) := two_le_pow_sub_one hj
  have h2m : (2 : ℤ) ^ j = 2 * (2 : ℤ) ^ (j - 1) := pow_succ_eq_two_mul_int (by omega)
  set m : ℤ := (2 : ℤ) ^ (j - 1) with hm_def
  intro u hu p hp
  rw [B_succ j (by omega)] at hu
  simp only [mem_union, mem_image] at hu
  rcases hu with ((huB | ⟨u0, hu0, rfl⟩) | ⟨u0, hu0, rfl⟩) | ⟨u0, hu0, rfl⟩
  · have hb := h.b_bounds u huB p hp
    omega
  · rw [tNE, occupied_mapStick, mem_image] at hp
    rcases hp with ⟨q, hq, rfl⟩
    have hb := h.b_bounds u0 hu0 q hq
    simp only [mapPt, Bool.false_eq_true, ↓reduceIte]
    omega
  · rw [tNW, occupied_mapStick, mem_image] at hp
    rcases hp with ⟨q, hq, rfl⟩
    have hb := h.b_bounds u0 hu0 q hq
    simp only [mapPt, Bool.false_eq_true, ↓reduceIte]
    omega
  · rw [tSE, occupied_mapStick, mem_image] at hp
    rcases hp with ⟨q, hq, rfl⟩
    have hb := h.b_bounds u0 hu0 q hq
    simp only [mapPt, Bool.false_eq_true, ↓reduceIte]
    omega

lemma QInv.walls_succ {j : ℕ} (hj : 2 ≤ j) (h : QInv j) :
    (∀ x : ℤ, -(2 ^ j : ℤ) ≤ x → x < 2 ^ j → ((x, 2 ^ j), true) ∈ walls (B (j + 1))) ∧
    (∀ y : ℤ, -(2 ^ j : ℤ) ≤ y → y < 2 ^ j → ((2 ^ j - 1, y), false) ∈ walls (B (j + 1))) ∧
    (∀ y : ℤ, 0 ≤ y → y < 2 ^ j → ((-(2 ^ j : ℤ) + 1, y), false) ∈ walls (B (j + 1))) ∧
    (∀ x : ℤ, -1 ≤ x → x < 2 ^ j - 1 → ((x, -(2 ^ j : ℤ) + 1), true) ∈ walls (B (j + 1))) := by
  have hm2 : (2 : ℤ) ≤ 2 ^ (j - 1) := two_le_pow_sub_one hj
  have h2m : (2 : ℤ) ^ j = 2 * (2 : ℤ) ^ (j - 1) := pow_succ_eq_two_mul_int (by omega)
  set m : ℤ := (2 : ℤ) ^ (j - 1) with hm_def
  have hsubNE : ((walls (B j)).image (mapWall false false false (m, m))) ⊆ walls (B (j + 1)) := by
    rw [← walls_image_mapStick]
    intro w hw
    simp only [walls, mem_biUnion] at hw ⊢
    rcases hw with ⟨u, hu, hwu⟩
    refine ⟨u, ?_, hwu⟩
    rw [B_succ j (by omega)]
    exact mem_union_left _ (mem_union_left _ (mem_union_right _ hu))
  have hsubNW : ((walls (B j)).image (mapWall false true false (-m, m))) ⊆ walls (B (j + 1)) := by
    rw [← walls_image_mapStick]
    intro w hw
    simp only [walls, mem_biUnion] at hw ⊢
    rcases hw with ⟨u, hu, hwu⟩
    refine ⟨u, ?_, hwu⟩
    rw [B_succ j (by omega)]
    exact mem_union_left _ (mem_union_right _ hu)
  have hsubSE : ((walls (B j)).image (mapWall true false true (m - 1, -m))) ⊆ walls (B (j + 1)) := by
    rw [← walls_image_mapStick]
    intro w hw
    simp only [walls, mem_biUnion] at hw ⊢
    rcases hw with ⟨u, hu, hwu⟩
    refine ⟨u, ?_, hwu⟩
    rw [B_succ j (by omega)]
    exact mem_union_right _ hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx1 hx2
    by_cases hx0 : 0 ≤ x
    · have hw := h.wall_top (x - m) (by omega) (by omega)
      have := hsubNE (mem_image_of_mem _ hw)
      convert this using 1; simp [mapWall, mapPt]; omega
    · have hw := h.wall_top (-m - x - 1) (by omega) (by omega)
      have := hsubNW (mem_image_of_mem _ hw)
      convert this using 1; simp [mapWall, mapPt]; omega
  · intro y hy1 hy2
    by_cases hy0 : 0 ≤ y
    · have hw := h.wall_right (y - m) (by omega) (by omega)
      have := hsubNE (mem_image_of_mem _ hw)
      convert this using 1; simp [mapWall, mapPt]; omega
    · have hw := h.wall_top (-m - y - 1) (by omega) (by omega)
      have := hsubSE (mem_image_of_mem _ hw)
      convert this using 1; simp [mapWall, mapPt]; omega
  · intro y hy1 hy2
    have hw := h.wall_right (y - m) (by omega) (by omega)
    have := hsubNW (mem_image_of_mem _ hw)
    convert this using 1; simp [mapWall, mapPt]; omega
  · intro x hx1 hx2
    have hw := h.wall_right (x - m + 1) (by omega) (by omega)
    have := hsubSE (mem_image_of_mem _ hw)
    convert this using 1; simp [mapWall, mapPt]; omega

lemma Q_center_not_blocked (t : ℕ) : ∀ u ∈ Q t, ¬ blocked u.1 := by
  induction t with
  | zero => intro u hu; simp [Q_zero] at hu
  | succ k ih =>
    cases k with
    | zero =>
      intro u hu
      simp only [Q, ↓reduceIte, mem_singleton] at hu
      subst hu
      decide
    | succ k' =>
      intro u hu
      rw [Q_succ_succ, nextQ, mem_union] at hu
      rcases hu with h1 | h2
      · exact ih u h1
      · rw [mem_stepFrom_iff] at h2
        rcases h2 with ⟨_, _, _, _, hnb, _⟩
        exact hnb

lemma QInv.B_center_bounds {j : ℕ} (hj : 2 ≤ j) (h : QInv j) :
    ∀ u ∈ B j,
      -((2 : ℤ) ^ (j - 1) - 1) ≤ u.1.1 ∧ u.1.1 ≤ (2 : ℤ) ^ (j - 1) - 1 ∧
      -((2 : ℤ) ^ (j - 1) - 1) ≤ u.1.2 ∧ u.1.2 ≤ (2 : ℤ) ^ (j - 1) ∧ ¬ blocked u.1 := by
  have hm2 : (2 : ℤ) ≤ 2 ^ (j - 1) := two_le_pow_sub_one hj
  set m : ℤ := (2 : ℤ) ^ (j - 1) with hm_def
  intro u hu
  have hc := h.b_bounds u hu u.1 (mem_insert_self _ _)
  have hnb : ¬ blocked u.1 := Q_center_not_blocked (2 ^ j) u (by rw [h.q_eq]; exact mem_insert_of_mem hu)
  have hx_ne_neg : u.1.1 ≠ -m := by
    intro hx
    have hy := hc.2.2.2.2.2.1 hx
    cases ho : u.2
    · have := h.b_bounds u hu (u.1.1, u.1.2 + 1) (by simp [occupied, ends, ho]); omega
    · have := h.b_bounds u hu (u.1.1 - 1, u.1.2) (by simp [occupied, ends, ho]); omega
  have hx_ne_pos : u.1.1 ≠ m := by
    intro hx
    have hy := hc.2.2.2.2.2.2.1 hx
    cases ho : u.2
    · have := h.b_bounds u hu (u.1.1, u.1.2 + 1) (by simp [occupied, ends, ho]); omega
    · have := h.b_bounds u hu (u.1.1 + 1, u.1.2) (by simp [occupied, ends, ho]); omega
  have hy_ne_neg : u.1.2 ≠ -m := by
    intro hy
    have hx := hc.2.2.2.2.2.2.2 hy
    cases ho : u.2
    · have := h.b_bounds u hu (u.1.1, u.1.2 - 1) (by simp [occupied, ends, ho]); omega
    · have := h.b_bounds u hu (u.1.1 + 1, u.1.2) (by simp [occupied, ends, ho]); omega
  exact ⟨by omega, by omega, by omega, hc.2.2.2.1, hnb⟩

/-- Every `blocked` point reachable inside `Q t` (`t ≤ 2^j - 1`) or `B j` maps under `NE/NW/SE`
into an occupied boundary point of `B j`. -/
lemma QInv.blocked_pt_occ_in_B {j : ℕ} (hj : 2 ≤ j) (h : QInv j) {q : Pt}
    (hqx : -(2 ^ (j - 1) : ℤ) + 1 ≤ q.1) (hqy : -(2 ^ (j - 1) : ℤ) + 1 ≤ q.2)
    (hqL : ¬ (q.1 ≤ -2 ∧ q.2 ≤ -1)) (hblk : blocked q) :
    let m : ℤ := (2 : ℤ) ^ (j - 1)
    (∃ w ∈ B j, pNE m q ∈ occupied w) ∧
    (∃ w ∈ B j, pNW m q ∈ occupied w) ∧
    (∃ w ∈ B j, pSE m q ∈ occupied w) := by
  have hm2 : (2 : ℤ) ≤ 2 ^ (j - 1) := two_le_pow_sub_one hj
  set m : ℤ := (2 : ℤ) ^ (j - 1) with hm_def
  have hcases : (q.2 = 0 ∧ -(m - 1) ≤ q.1 ∧ q.1 ≤ -1) ∨ (q.1 = -1 ∧ -(m - 1) ≤ q.2 ∧ q.2 ≤ 0) := by
    simp only [blocked] at hblk; omega
  rcases hcases with ⟨hy0, hx1, hx2⟩ | ⟨hx1, hy1, hy2⟩
  · refine ⟨?_, ?_, ?_⟩
    · rcases h.occ_top hj (x := m + q.1) (by omega) (by omega) with ⟨w, hw, hocc⟩
      exact ⟨w, hw, by rw [pNE_apply, hy0]; simpa using hocc⟩
    · rcases h.occ_top hj (x := -m - q.1) (by omega) (by omega) with ⟨w, hw, hocc⟩
      exact ⟨w, hw, by rw [pNW_apply, hy0]; simpa using hocc⟩
    · rcases h.occ_right hj (y := -m - q.1) (by omega) (by omega) with ⟨w, hw, hocc⟩
      exact ⟨w, hw, by rw [pSE_apply, hy0]; simpa using hocc⟩
  · refine ⟨?_, ?_, ?_⟩
    · rcases h.occ_right hj (y := m + q.2) (by omega) (by omega) with ⟨w, hw, hocc⟩
      exact ⟨w, hw, by rw [pNE_apply, hx1]; convert hocc using 1; ext <;> dsimp <;> try omega⟩
    · rcases h.occ_left hj (y := m + q.2) (by omega) (by omega) with ⟨w, hw, hocc⟩
      exact ⟨w, hw, by rw [pNW_apply, hx1]; convert hocc using 1; ext <;> dsimp <;> try omega⟩
    · rcases h.occ_bot hj (x := m - 1 + q.2) (by omega) (by omega) with ⟨w, hw, hocc⟩
      exact ⟨w, hw, by rw [pSE_apply, hx1]; convert hocc using 1; ext <;> dsimp <;> try omega⟩

/-- Every stick in `B j` is disjoint from any image of `B j` (or `Q t` for `t ≤ 2^j - 1`) under
`tNE m`, `tNW m`, `tSE m`, and the three child images are pairwise disjoint as stick sets. -/
lemma QInv.pieces_disjoint_B {j : ℕ} (hj : 2 ≤ j) (h : QInv j) :
    let m : ℤ := (2 : ℤ) ^ (j - 1)
    (∀ u ∈ B j, u ∉ (B j).image (tNE m) ∧ u ∉ (B j).image (tNW m) ∧ u ∉ (B j).image (tSE m)) ∧
    (∀ u ∈ (B j).image (tNE m), u ∉ (B j).image (tNW m) ∧ u ∉ (B j).image (tSE m)) ∧
    (∀ u ∈ (B j).image (tNW m), u ∉ (B j).image (tSE m)) := by
  have hm2 : (2 : ℤ) ≤ 2 ^ (j - 1) := two_le_pow_sub_one hj
  set m : ℤ := (2 : ℤ) ^ (j - 1) with hm_def
  have hcb := h.B_center_bounds hj
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨ux, uy⟩, uo⟩ hu
    have hu_c := hcb _ hu; dsimp only at hu_c
    refine ⟨?_, ?_, ?_⟩
    · intro hne
      rcases mem_image.mp hne with ⟨⟨⟨vx, vy⟩, vo⟩, hv, hEq⟩
      have hv_c := hcb _ hv; dsimp only at hv_c
      have hp : (ux, uy) = pNE m (vx, vy) := congrArg Prod.fst hEq.symm
      rw [pNE_apply, Prod.mk.injEq] at hp
      simp only [blocked] at hv_c
      omega
    · intro hnw
      rcases mem_image.mp hnw with ⟨⟨⟨vx, vy⟩, vo⟩, hv, hEq⟩
      have hv_c := hcb _ hv; dsimp only at hv_c
      have hp : (ux, uy) = pNW m (vx, vy) := congrArg Prod.fst hEq.symm
      rw [pNW_apply, Prod.mk.injEq] at hp
      simp only [blocked] at hv_c
      omega
    · intro hse
      rcases mem_image.mp hse with ⟨⟨⟨vx, vy⟩, vo⟩, hv, hEq⟩
      have hv_c := hcb _ hv; dsimp only at hv_c
      have hp : (ux, uy) = pSE m (vx, vy) := congrArg Prod.fst hEq.symm
      rw [pSE_apply, Prod.mk.injEq] at hp
      simp only [blocked] at hv_c
      omega
  · intro u hu
    rcases mem_image.mp hu with ⟨v1, hv1, rfl⟩
    have hv1_c := hcb v1 hv1
    refine ⟨?_, ?_⟩
    · intro hnw
      rcases mem_image.mp hnw with ⟨v2, hv2, hEq⟩
      have hv2_c := hcb v2 hv2
      have hp : pNE m v1.1 = pNW m v2.1 := congrArg Prod.fst hEq.symm
      rw [pNE_apply, pNW_apply, Prod.mk.injEq] at hp
      omega
    · intro hse
      rcases mem_image.mp hse with ⟨v2, hv2, hEq⟩
      have hv2_c := hcb v2 hv2
      have hp : pNE m v1.1 = pSE m v2.1 := congrArg Prod.fst hEq.symm
      rw [pNE_apply, pSE_apply, Prod.mk.injEq] at hp
      omega
  · intro u hu hse
    rcases mem_image.mp hu with ⟨v1, hv1, rfl⟩
    rcases mem_image.mp hse with ⟨v2, hv2, hEq⟩
    have hv1_c := hcb v1 hv1
    have hv2_c := hcb v2 hv2
    have hp : pNW m v1.1 = pSE m v2.1 := congrArg Prod.fst hEq.symm
    rw [pNW_apply, pSE_apply, Prod.mk.injEq] at hp
    omega

/-- Exposed ends of `B (j + 1)` with `blocked` are the exact three outer corners. -/
lemma QInv.step_B_succ {j : ℕ} (hj : 2 ≤ j) (h : QInv j) :
    stepFrom blocked (B (j + 1)) =
      {((-(2 ^ j : ℤ), 2 ^ j), false),
       ((2 ^ j, 2 ^ j), false),
       ((2 ^ j - 1, -(2 ^ j)), true)} := by
  have hm2 : (2 : ℤ) ≤ 2 ^ (j - 1) := two_le_pow_sub_one hj
  have h2m : (2 : ℤ) ^ j = 2 * (2 : ℤ) ^ (j - 1) := pow_succ_eq_two_mul_int (by omega)
  set m : ℤ := (2 : ℤ) ^ (j - 1) with hm_def
  have hB1 : B (j + 1) = B j ∪ (B j).image (tNE m) ∪ (B j).image (tNW m) ∪ (B j).image (tSE m) :=
    B_succ j (by omega)
  have hdisj := h.pieces_disjoint_B hj
  have hsubB : B j ⊆ B (j + 1) := by rw [hB1]; intro x hx; simp [hx]
  have hsubNE : (B j).image (tNE m) ⊆ B (j + 1) := by rw [hB1]; intro x hx; simp [hx]
  have hsubNW : (B j).image (tNW m) ⊆ B (j + 1) := by rw [hB1]; intro x hx; simp [hx]
  have hsubSE : (B j).image (tSE m) ⊆ B (j + 1) := by rw [hB1]; intro x hx; simp [hx]
  have horig : ((0, 0), false) ∈ B j := mem_B_origin (by omega)
  have hocc_top_m : ∃ w ∈ B j, (-m, m) ∈ occupied w := h.occ_top hj (by omega) (by omega)
  -- Helper: check each of the 3 outer corners is actually in stepFrom blocked (B (j + 1))
  have hmem_corner : ∀ u ∈ ({((-2 * m, 2 * m), false), ((2 * m, 2 * m), false),
      ((2 * m - 1, -2 * m), true)} : Finset Stick), u ∈ stepFrom blocked (B (j + 1)) := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · -- ((-2m, 2m), false) comes from NW m of ((m, m), false)
      have hst : ((m, m), false) ∈ stepFrom blocked (B j) := by rw [h.step_B]; simp [m]
      rw [mem_stepFrom_iff] at hst
      rcases hst with ⟨v, hv, hend, ho, _, hexp⟩
      rw [mem_stepFrom_iff]
      refine ⟨tNW m v, hsubNW (mem_image_of_mem _ hv), ?_⟩
      apply (piece_stepFrom_iff false true false (-m, m) hsubNW hv (u := ((-2 * m, 2 * m), false))).mpr
      refine ⟨(m, m), hend, ?_, ?_, hexp, ?_⟩
      · simp [tNW, mapStick, mapPt, ← ho]; omega
      · simp [mapPt, blocked]; omega
      · intro w hw hnot hocc
        rw [hB1] at hw
        simp only [mem_union] at hw
        have hp : mapPt false true false (-m, m) (m, m) = (-2 * m, 2 * m) := by simp [mapPt, m]; try omega
        rw [hp] at hocc
        rcases hw with ((hwB | hwNE) | hwNW) | hwSE
        · have := h.b_bounds w hwB _ hocc; omega
        · rcases mem_image.mp hwNE with ⟨w0, hw0, rfl⟩
          rw [tNE, occupied_mapStick, mem_image] at hocc
          rcases hocc with ⟨q, hq, hEq⟩
          have := h.b_bounds w0 hw0 q hq
          simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq
          omega
        · exact hnot hwNW
        · rcases mem_image.mp hwSE with ⟨w0, hw0, rfl⟩
          rw [tSE, occupied_mapStick, mem_image] at hocc
          rcases hocc with ⟨q, hq, hEq⟩
          have := h.b_bounds w0 hw0 q hq
          simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq
          omega
    · -- ((2m, 2m), false) comes from NE m of ((m, m), false)
      have hst : ((m, m), false) ∈ stepFrom blocked (B j) := by rw [h.step_B]; simp [m]
      rw [mem_stepFrom_iff] at hst
      rcases hst with ⟨v, hv, hend, ho, _, hexp⟩
      rw [mem_stepFrom_iff]
      refine ⟨tNE m v, hsubNE (mem_image_of_mem _ hv), ?_⟩
      apply (piece_stepFrom_iff false false false (m, m) hsubNE hv (u := ((2 * m, 2 * m), false))).mpr
      refine ⟨(m, m), hend, ?_, ?_, hexp, ?_⟩
      · simp [tNE, mapStick, mapPt, ← ho]; omega
      · simp [mapPt, blocked]; omega
      · intro w hw hnot hocc
        rw [hB1] at hw
        simp only [mem_union] at hw
        have hp : mapPt false false false (m, m) (m, m) = (2 * m, 2 * m) := by simp [mapPt, m]; try omega
        rw [hp] at hocc
        rcases hw with ((hwB | hwNE) | hwNW) | hwSE
        · have := h.b_bounds w hwB _ hocc; omega
        · exact hnot hwNE
        · rcases mem_image.mp hwNW with ⟨w0, hw0, rfl⟩
          rw [tNW, occupied_mapStick, mem_image] at hocc
          rcases hocc with ⟨q, hq, hEq⟩
          have := h.b_bounds w0 hw0 q hq
          simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq
          omega
        · rcases mem_image.mp hwSE with ⟨w0, hw0, rfl⟩
          rw [tSE, occupied_mapStick, mem_image] at hocc
          rcases hocc with ⟨q, hq, hEq⟩
          have := h.b_bounds w0 hw0 q hq
          simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq
          omega
    · -- ((2m - 1, -2m), true) comes from SE m of ((m, m), false)
      have hst : ((m, m), false) ∈ stepFrom blocked (B j) := by rw [h.step_B]; simp [m]
      rw [mem_stepFrom_iff] at hst
      rcases hst with ⟨v, hv, hend, ho, _, hexp⟩
      rw [mem_stepFrom_iff]
      refine ⟨tSE m v, hsubSE (mem_image_of_mem _ hv), ?_⟩
      apply (piece_stepFrom_iff true false true (m - 1, -m) hsubSE hv (u := ((2 * m - 1, -2 * m), true))).mpr
      refine ⟨(m, m), hend, ?_, ?_, hexp, ?_⟩
      · simp [tSE, mapStick, mapPt, ← ho]; omega
      · simp [mapPt, blocked]; omega
      · intro w hw hnot hocc
        rw [hB1] at hw
        simp only [mem_union] at hw
        have hp : mapPt true false true (m - 1, -m) (m, m) = (2 * m - 1, -2 * m) := by
          simp [mapPt]; omega
        rw [hp] at hocc
        rcases hw with ((hwB | hwNE) | hwNW) | hwSE
        · have := h.b_bounds w hwB _ hocc; omega
        · rcases mem_image.mp hwNE with ⟨w0, hw0, rfl⟩
          rw [tNE, occupied_mapStick, mem_image] at hocc
          rcases hocc with ⟨q, hq, hEq⟩
          have := h.b_bounds w0 hw0 q hq
          simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq
          omega
        · rcases mem_image.mp hwNW with ⟨w0, hw0, rfl⟩
          rw [tNW, occupied_mapStick, mem_image] at hocc
          rcases hocc with ⟨q, hq, hEq⟩
          have := h.b_bounds w0 hw0 q hq
          simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq
          omega
        · exact hnot hwSE
  ext u
  rw [h2m]
  constructor
  · intro hu
    rw [mem_stepFrom_iff] at hu
    rcases hu with ⟨v, hv, hend, ho, hblk, hexp⟩
    rw [hB1] at hv
    simp only [mem_union] at hv
    rcases hv with ((hvB | hvNE) | hvNW) | hvSE
    · -- v ∈ B j: u must be in stepFrom blocked (B j), whose 3 points are all occupied in child pieces
      have huB : u ∈ stepFrom blocked (B j) := by
        rw [mem_stepFrom_iff]
        exact ⟨v, hvB, hend, ho, hblk, fun w hw => hexp w (mem_erase.mpr ⟨(mem_erase.mp hw).1, hsubB (mem_erase.mp hw).2⟩)⟩
      rw [h.step_B] at huB
      simp only [mem_insert, mem_singleton] at huB
      rcases huB with rfl | rfl | rfl
      · exfalso
        have hne : tNW m ((0, 0), false) ≠ v := fun hEq => (hdisj.1 v hvB).2.1 (hEq ▸ mem_image_of_mem _ horig)
        exact hexp _ (mem_erase.mpr ⟨hne, hsubNW (mem_image_of_mem _ horig)⟩) (by simp [tNW, mapStick, mapPt, occupied, m])
      · exfalso
        have hne : tNE m ((0, 0), false) ≠ v := fun hEq => (hdisj.1 v hvB).1 (hEq ▸ mem_image_of_mem _ horig)
        exact hexp _ (mem_erase.mpr ⟨hne, hsubNE (mem_image_of_mem _ horig)⟩) (by simp [tNE, mapStick, mapPt, occupied, m])
      · exfalso
        have hne : tSE m ((0, 0), false) ≠ v := fun hEq => (hdisj.1 v hvB).2.2 (hEq ▸ mem_image_of_mem _ horig)
        exact hexp _ (mem_erase.mpr ⟨hne, hsubSE (mem_image_of_mem _ horig)⟩) (by simp [tSE, mapStick, mapPt, occupied, m])
    · -- v ∈ NE m (B j)
      rcases mem_image.mp hvNE with ⟨v0, hv0, rfl⟩
      have hp := (piece_stepFrom_iff false false false (m, m) hsubNE hv0).mp ⟨hend, ho, hblk, hexp⟩
      rcases hp with ⟨q, hq, rfl, hblkNE, hexp0, hexpOut⟩
      have hqb := h.b_bounds v0 hv0 q (mem_insert_of_mem hq)
      by_cases hqblk : blocked q
      · exfalso
        have hq1 : -(m - 1) ≤ q.1 := by simp only [blocked] at hqblk; omega
        have hq2 : -(m - 1) ≤ q.2 := by simp only [blocked] at hqblk; omega
        rcases (h.blocked_pt_occ_in_B hj (by omega) (by omega) hqb.2.2.2.2.1 hqblk).1 with ⟨w, hw, hocc⟩
        exact hexpOut w (hsubB hw) (hdisj.1 w hw).1 hocc
      · have hu0 : (q, !v0.2) ∈ stepFrom blocked (B j) := by
          rw [mem_stepFrom_iff]; exact ⟨v0, hv0, hq, rfl, hqblk, hexp0⟩
        rw [h.step_B] at hu0
        simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hu0
        rcases hu0 with ⟨rfl, ho'⟩ | ⟨rfl, ho'⟩ | ⟨rfl, ho'⟩
        · exfalso
          rcases hocc_top_m with ⟨w0, hw0, hocc⟩
          have hw_in : tNW m w0 ∈ B (j + 1) := hsubNW (mem_image_of_mem _ hw0)
          have hw_not : tNW m w0 ∉ (B j).image (tNE m) :=
            fun hmem => (hdisj.2.1 _ hmem).1 (mem_image_of_mem _ hw0)
          have hocc' : mapPt false false false (m, m) (-m, m) ∈ occupied (tNW m w0) := by
            rw [tNW, occupied_mapStick, mem_image]
            exact ⟨(-m, m), hocc, by simp [mapPt, m]; try omega⟩
          exact hexpOut _ hw_in hw_not hocc'
        · simp [tNE, mapStick, mapPt, ho', m] <;> omega
        · exfalso
          rcases hocc_top_m with ⟨w0, hw0, hocc⟩
          have hw_in : tSE m w0 ∈ B (j + 1) := hsubSE (mem_image_of_mem _ hw0)
          have hw_not : tSE m w0 ∉ (B j).image (tNE m) :=
            fun hmem => (hdisj.2.1 _ hmem).2 (mem_image_of_mem _ hw0)
          have hocc' : mapPt false false false (m, m) (m - 1, -m) ∈ occupied (tSE m w0) := by
            rw [tSE, occupied_mapStick, mem_image]
            exact ⟨(-m, m), hocc, by simp [mapPt, m]; try omega⟩
          exact hexpOut _ hw_in hw_not hocc'
    · -- v ∈ NW m (B j)
      rcases mem_image.mp hvNW with ⟨v0, hv0, rfl⟩
      have hp := (piece_stepFrom_iff false true false (-m, m) hsubNW hv0).mp ⟨hend, ho, hblk, hexp⟩
      rcases hp with ⟨q, hq, rfl, hblkNW, hexp0, hexpOut⟩
      have hqb := h.b_bounds v0 hv0 q (mem_insert_of_mem hq)
      by_cases hqblk : blocked q
      · exfalso
        have hq1 : -(m - 1) ≤ q.1 := by simp only [blocked] at hqblk; omega
        have hq2 : -(m - 1) ≤ q.2 := by simp only [blocked] at hqblk; omega
        rcases (h.blocked_pt_occ_in_B hj (by omega) (by omega) hqb.2.2.2.2.1 hqblk).2.1 with ⟨w, hw, hocc⟩
        exact hexpOut w (hsubB hw) (hdisj.1 w hw).2.1 hocc
      · have hu0 : (q, !v0.2) ∈ stepFrom blocked (B j) := by
          rw [mem_stepFrom_iff]; exact ⟨v0, hv0, hq, rfl, hqblk, hexp0⟩
        rw [h.step_B] at hu0
        simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hu0
        rcases hu0 with ⟨rfl, ho'⟩ | ⟨rfl, ho'⟩ | ⟨rfl, ho'⟩
        · exfalso
          rcases hocc_top_m with ⟨w0, hw0, hocc⟩
          have hw_in : tNE m w0 ∈ B (j + 1) := hsubNE (mem_image_of_mem _ hw0)
          have hw_not : tNE m w0 ∉ (B j).image (tNW m) :=
            (hdisj.2.1 _ (mem_image_of_mem _ hw0)).1
          have hocc' : mapPt false true false (-m, m) (-m, m) ∈ occupied (tNE m w0) := by
            rw [tNE, occupied_mapStick, mem_image]
            exact ⟨(-m, m), hocc, by simp [mapPt, m]; try omega⟩
          exact hexpOut _ hw_in hw_not hocc'
        · simp [tNW, mapStick, mapPt, ho', m] <;> omega
        · exfalso
          simp only [mapPt, blocked, Bool.false_eq_true, ↓reduceIte] at hblkNW
          omega
    · -- v ∈ SE m (B j)
      rcases mem_image.mp hvSE with ⟨v0, hv0, rfl⟩
      have hp := (piece_stepFrom_iff true false true (m - 1, -m) hsubSE hv0).mp ⟨hend, ho, hblk, hexp⟩
      rcases hp with ⟨q, hq, rfl, hblkSE, hexp0, hexpOut⟩
      have hqb := h.b_bounds v0 hv0 q (mem_insert_of_mem hq)
      by_cases hqblk : blocked q
      · exfalso
        have hq1 : -(m - 1) ≤ q.1 := by simp only [blocked] at hqblk; omega
        have hq2 : -(m - 1) ≤ q.2 := by simp only [blocked] at hqblk; omega
        rcases (h.blocked_pt_occ_in_B hj (by omega) (by omega) hqb.2.2.2.2.1 hqblk).2.2 with ⟨w, hw, hocc⟩
        exact hexpOut w (hsubB hw) (hdisj.1 w hw).2.2 hocc
      · have hu0 : (q, !v0.2) ∈ stepFrom blocked (B j) := by
          rw [mem_stepFrom_iff]; exact ⟨v0, hv0, hq, rfl, hqblk, hexp0⟩
        rw [h.step_B] at hu0
        simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hu0
        rcases hu0 with ⟨rfl, ho'⟩ | ⟨rfl, ho'⟩ | ⟨rfl, ho'⟩
        · exfalso
          rcases h.occ_right hj (y := -m) (by omega) (by omega) with ⟨w0, hw0, hocc⟩
          have hw_in : tNE m w0 ∈ B (j + 1) := hsubNE (mem_image_of_mem _ hw0)
          have hw_not : tNE m w0 ∉ (B j).image (tSE m) :=
            (hdisj.2.1 _ (mem_image_of_mem _ hw0)).2
          have hocc' : mapPt true false true (m - 1, -m) (-m, m) ∈ occupied (tNE m w0) := by
            rw [tNE, occupied_mapStick, mem_image]
            exact ⟨(m - 1, -m), hocc, by simp [mapPt, m]; try omega⟩
          exact hexpOut _ hw_in hw_not hocc'
        · simp [tSE, mapStick, mapPt, ho', m] <;> omega
        · exfalso
          simp only [mapPt, blocked, Bool.false_eq_true, ↓reduceIte] at hblkSE
          omega
  · exact hmem_corner u

/-- Main step-by-step recursion for `Q (2^j + t)` for `0 ≤ t ≤ 2^j - 2`. -/
lemma QInv.Q_add_eq {j : ℕ} (hj : 2 ≤ j) (h : QInv j) :
    ∀ t, t ≤ 2 ^ j - 2 →
      Q (2 ^ j + t) =
        B j ∪ (Q t).image (tNE (2 ^ (j - 1))) ∪
        (Q t).image (tNW (2 ^ (j - 1))) ∪ (Q (t + 1)).image (tSE (2 ^ (j - 1))) := by
  have hm2 : (2 : ℤ) ≤ 2 ^ (j - 1) := two_le_pow_sub_one hj
  have hn4 : 4 ≤ 2 ^ j := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  set m : ℤ := (2 : ℤ) ^ (j - 1) with hm_def
  have hcb := h.B_center_bounds hj
  have hdisj_t : ∀ t, t ≤ 2 ^ j - 2 →
      (∀ u ∈ B j, u ∉ (Q t).image (tNE m) ∧ u ∉ (Q t).image (tNW m) ∧ u ∉ (Q (t + 1)).image (tSE m)) ∧
      (∀ u ∈ (Q t).image (tNE m), u ∉ (Q t).image (tNW m) ∧ u ∉ (Q (t + 1)).image (tSE m)) ∧
      (∀ u ∈ (Q t).image (tNW m), u ∉ (Q (t + 1)).image (tSE m)) := by
    intro t ht
    have hqt : Q t ⊆ B j := (Q_mono (by omega : t ≤ 2 ^ j - 1)).trans h.q_sub
    have hqt1 : Q (t + 1) ⊆ B j := (Q_mono (by omega : t + 1 ≤ 2 ^ j - 1)).trans h.q_sub
    have hd := h.pieces_disjoint_B hj
    refine ⟨fun u hu => ⟨fun h1 => (hd.1 u hu).1 (image_subset_image hqt h1),
      fun h1 => (hd.1 u hu).2.1 (image_subset_image hqt h1),
      fun h1 => (hd.1 u hu).2.2 (image_subset_image hqt1 h1)⟩,
      fun u hu => ⟨fun h1 => (hd.2.1 u (image_subset_image hqt hu)).1 (image_subset_image hqt h1),
        fun h1 => (hd.2.1 u (image_subset_image hqt hu)).2 (image_subset_image hqt1 h1)⟩,
      fun u hu h1 => hd.2.2 u (image_subset_image hqt hu) (image_subset_image hqt1 h1)⟩
  intro t ht
  induction t with
  | zero =>
    simp only [Nat.add_zero, Q_zero, image_empty, union_empty, Q_one, image_singleton]
    rw [h.q_eq]
    ext u
    simp [Q_one, tSE, mapStick, mapPt, m, or_comm]
  | succ t ih =>
    have ht_le : t ≤ 2 ^ j - 2 := by omega
    have hprev := ih ht_le
    set S := B j ∪ (Q t).image (tNE m) ∪ (Q t).image (tNW m) ∪ (Q (t + 1)).image (tSE m)
    have hstep_lhs : Q (2 ^ j + (t + 1)) = S ∪ stepFrom blocked S := by
      have h1 : 2 ^ j + (t + 1) = (2 ^ j + t - 1) + 2 := by omega
      have h2 : 2 ^ j + t = (2 ^ j + t - 1) + 1 := by omega
      rw [h1, Q_succ_succ, ← h2, hprev, nextQ]
    rw [hstep_lhs]
    have hsubB : B j ⊆ S := fun x hx => by simp [S, hx]
    have hsubNE : (Q t).image (tNE m) ⊆ S := fun x hx => by simp [S, hx]
    have hsubNW : (Q t).image (tNW m) ⊆ S := fun x hx => by simp [S, hx]
    have hsubSE : (Q (t + 1)).image (tSE m) ⊆ S := fun x hx => by simp [S, hx]
    have hdt := hdisj_t t ht_le
    -- Pairwise occupancy bounds for Q t (t ≤ n - 3) and Q (t + 1) (t + 1 ≤ n - 2)
    have hoccNE : ∀ w ∈ (Q t).image (tNE m), ∀ p ∈ occupied w,
        1 ≤ p.1 ∧ p.1 ≤ 2 * m - 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 2 * m := by
      intro w hw p hp
      rcases mem_image.mp hw with ⟨w0, hw0, rfl⟩
      rw [tNE, occupied_mapStick, mem_image] at hp
      rcases hp with ⟨q, hq, rfl⟩
      have hb := h.q_bounds t (by omega) w0 hw0 q hq
      have h2 := hb.2.2.2.2.2.2 (by omega)
      simp only [mapPt, Bool.false_eq_true, ↓reduceIte]; omega
    have hoccNW : ∀ w ∈ (Q t).image (tNW m), ∀ p ∈ occupied w,
        -(2 * m - 1) ≤ p.1 ∧ p.1 ≤ -1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 2 * m := by
      intro w hw p hp
      rcases mem_image.mp hw with ⟨w0, hw0, rfl⟩
      rw [tNW, occupied_mapStick, mem_image] at hp
      rcases hp with ⟨q, hq, rfl⟩
      have hb := h.q_bounds t (by omega) w0 hw0 q hq
      have h2 := hb.2.2.2.2.2.2 (by omega)
      simp only [mapPt, Bool.false_eq_true, ↓reduceIte]; omega
    have hoccSE : ∀ w ∈ (Q (t + 1)).image (tSE m), ∀ p ∈ occupied w,
        0 ≤ p.1 ∧ p.1 ≤ 2 * m - 1 ∧ -(2 * m - 1) ≤ p.2 ∧ p.2 ≤ -1 := by
      intro w hw p hp
      rcases mem_image.mp hw with ⟨w0, hw0, rfl⟩
      rw [tSE, occupied_mapStick, mem_image] at hp
      rcases hp with ⟨q, hq, rfl⟩
      have hb := h.q_bounds (t + 1) (by omega) w0 hw0 q hq
      have h2 := hb.2.2.2.2.2.2 (by omega)
      simp only [mapPt, Bool.false_eq_true, ↓reduceIte]; omega
    -- Compute stepFrom blocked S!
    -- Wait: handle t = 0 vs t ≥ 1 cleanly inside ext u
    have hQt1 : Q (t + 1) = if t = 0 then {((0, 0), false)} else Q t ∪ stepFrom blocked (Q t) := by
      cases t with
      | zero => simp [Q_one]
      | succ t' => simp [Q_succ_succ, nextQ]
    have hQt2 : Q (t + 2) = Q (t + 1) ∪ stepFrom blocked (Q (t + 1)) := by
      simp [Q_succ_succ, nextQ]
    ext u
    constructor
    · intro hu
      rcases mem_union.mp hu with huS | huStep
      · -- u ∈ S ⊆ RHS
        simp only [S, mem_union] at huS
        rcases huS with ((h1 | h2) | h3) | h4
        · simp [h1]
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (image_subset_image (Q_mono (by omega)) h2)))
        · exact mem_union_left _ (mem_union_right _ (image_subset_image (Q_mono (by omega)) h3))
        · exact mem_union_right _ (image_subset_image (Q_mono (by omega)) h4)
      · rw [mem_stepFrom_iff] at huStep
        rcases huStep with ⟨v, hv, hend, ho, hblk, hexp⟩
        simp only [S, mem_union] at hv
        rcases hv with ((hvB | hvNE) | hvNW) | hvSE
        · -- v ∈ B j: can only spawn ((-m, m), false) or ((m, m), false), and only when t = 0
          have huB : u ∈ stepFrom blocked (B j) := by
            rw [mem_stepFrom_iff]
            exact ⟨v, hvB, hend, ho, hblk, fun w hw => hexp w (mem_erase.mpr ⟨(mem_erase.mp hw).1, hsubB (mem_erase.mp hw).2⟩)⟩
          rw [h.step_B] at huB
          simp only [mem_insert, mem_singleton] at huB
          rcases huB with rfl | rfl | rfl
          · have : ((0, 0), false) ∈ Q (t + 1) := mem_Q_one_of_pos (by omega)
            have hmem : tNW m ((0, 0), false) ∈ (Q (t + 1)).image (tNW m) := mem_image_of_mem _ this
            have heq : tNW m ((0, 0), false) = ((-m, m), false) := by simp [tNW, mapStick, mapPt]
            rw [heq] at hmem
            exact mem_union_left _ (mem_union_right _ hmem)
          · have : ((0, 0), false) ∈ Q (t + 1) := mem_Q_one_of_pos (by omega)
            have hmem : tNE m ((0, 0), false) ∈ (Q (t + 1)).image (tNE m) := mem_image_of_mem _ this
            have heq : tNE m ((0, 0), false) = ((m, m), false) := by simp [tNE, mapStick, mapPt]
            rw [heq] at hmem
            exact mem_union_left _ (mem_union_left _ (mem_union_right _ hmem))
          · exfalso
            have horig : ((0, 0), false) ∈ Q (t + 1) := mem_Q_one_of_pos (by omega)
            have hne : tSE m ((0, 0), false) ≠ v := fun hEq => (hdt.1 v hvB).2.2 (hEq ▸ mem_image_of_mem _ horig)
            exact hexp _ (mem_erase.mpr ⟨hne, hsubSE (mem_image_of_mem _ horig)⟩)
              (by simp [tSE, mapStick, mapPt, occupied, m])
        · -- v ∈ NE m (Q t)
          rcases mem_image.mp hvNE with ⟨v0, hv0, rfl⟩
          have hp := (piece_stepFrom_iff false false false (m, m) hsubNE hv0).mp ⟨hend, ho, hblk, hexp⟩
          rcases hp with ⟨q, hq, rfl, hblkNE, hexp0, hexpOut⟩
          have hqb := h.q_bounds t (by omega) v0 hv0 q (mem_insert_of_mem hq)
          have hq2 := hqb.2.2.2.2.2.2 (by omega)
          by_cases hqblk : blocked q
          · exfalso
            rcases (h.blocked_pt_occ_in_B hj hqb.1 (by omega) hqb.2.2.2.2.1 hqblk).1 with ⟨w, hw, hocc⟩
            exact hexpOut w (hsubB hw) (hdt.1 w hw).1 hocc
          · have hu0 : (q, !v0.2) ∈ stepFrom blocked (Q t) := by
              rw [mem_stepFrom_iff]; exact ⟨v0, hv0, hq, rfl, hqblk, hexp0⟩
            have ht0 : t ≠ 0 := by intro h0; subst h0; simp [Q_zero] at hv0
            have hu_in : (q, !v0.2) ∈ Q (t + 1) := by rw [hQt1, if_neg ht0]; exact mem_union_right _ hu0
            exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hu_in)))
        · -- v ∈ NW m (Q t)
          rcases mem_image.mp hvNW with ⟨v0, hv0, rfl⟩
          have hp := (piece_stepFrom_iff false true false (-m, m) hsubNW hv0).mp ⟨hend, ho, hblk, hexp⟩
          rcases hp with ⟨q, hq, rfl, hblkNW, hexp0, hexpOut⟩
          have hqb := h.q_bounds t (by omega) v0 hv0 q (mem_insert_of_mem hq)
          have hq2 := hqb.2.2.2.2.2.2 (by omega)
          by_cases hqblk : blocked q
          · exfalso
            rcases (h.blocked_pt_occ_in_B hj hqb.1 (by omega) hqb.2.2.2.2.1 hqblk).2.1 with ⟨w, hw, hocc⟩
            exact hexpOut w (hsubB hw) (hdt.1 w hw).2.1 hocc
          · have hu0 : (q, !v0.2) ∈ stepFrom blocked (Q t) := by
              rw [mem_stepFrom_iff]; exact ⟨v0, hv0, hq, rfl, hqblk, hexp0⟩
            have ht0 : t ≠ 0 := by intro h0; subst h0; simp [Q_zero] at hv0
            have hu_in : (q, !v0.2) ∈ Q (t + 1) := by rw [hQt1, if_neg ht0]; exact mem_union_right _ hu0
            exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hu_in))
        · -- v ∈ SE m (Q (t + 1))
          rcases mem_image.mp hvSE with ⟨v0, hv0, rfl⟩
          have hp := (piece_stepFrom_iff true false true (m - 1, -m) hsubSE hv0).mp ⟨hend, ho, hblk, hexp⟩
          rcases hp with ⟨q, hq, rfl, hblkSE, hexp0, hexpOut⟩
          have hqb := h.q_bounds (t + 1) (by omega) v0 hv0 q (mem_insert_of_mem hq)
          have hq2 := hqb.2.2.2.2.2.2 (by omega)
          by_cases hqblk : blocked q
          · exfalso
            rcases (h.blocked_pt_occ_in_B hj hqb.1 (by omega) hqb.2.2.2.2.1 hqblk).2.2 with ⟨w, hw, hocc⟩
            exact hexpOut w (hsubB hw) (hdt.1 w hw).2.2 hocc
          · have hu0 : (q, !v0.2) ∈ stepFrom blocked (Q (t + 1)) := by
              rw [mem_stepFrom_iff]; exact ⟨v0, hv0, hq, rfl, hqblk, hexp0⟩
            have hu_in : (q, !v0.2) ∈ Q (t + 2) := by rw [hQt2]; exact mem_union_right _ hu0
            exact mem_union_right _ (mem_image_of_mem _ hu_in)
    · -- RHS ⊆ S ∪ stepFrom blocked S
      intro hu
      simp only [mem_union] at hu
      rcases hu with ((huB | huNE) | huNW) | huSE
      · exact mem_union_left _ (hsubB huB)
      · rcases mem_image.mp huNE with ⟨u0, hu0, rfl⟩
        by_cases ht0 : t = 0
        · subst ht0
          simp only [Nat.zero_add, Q_one, mem_singleton] at hu0
          subst hu0
          -- tNE m ((0, 0), false) = ((m, m), false) spawns from B j!
          apply mem_union_right
          have hst : ((m, m), false) ∈ stepFrom blocked (B j) := by rw [h.step_B]; simp [m]
          rw [mem_stepFrom_iff] at hst
          rcases hst with ⟨v, hv, hend, ho, hblkB, hexpB⟩
          rw [mem_stepFrom_iff]
          refine ⟨v, hsubB hv, by simpa [tNE, mapStick, mapPt] using hend,
            by simpa [tNE, mapStick, mapPt] using ho,
            by simpa [tNE, mapStick, mapPt] using hblkB, ?_⟩
          intro w hw hocc
          have hne := (mem_erase.mp hw).1
          have hwS := (mem_erase.mp hw).2
          simp only [S, Q_zero, image_empty, union_empty, mem_union] at hwS
          rcases hwS with hwB | hwSE
          · exact hexpB w (mem_erase.mpr ⟨hne, hwB⟩) (by simpa [tNE, mapStick, mapPt] using hocc)
          · have := hoccSE w hwSE _ hocc
            simp only [tNE, mapStick, mapPt, Bool.false_eq_true, ↓reduceIte] at this
            omega
        · rw [hQt1, if_neg ht0, mem_union] at hu0
          rcases hu0 with hOld | hNew
          · exact mem_union_left _ (hsubNE (mem_image_of_mem _ hOld))
          · apply mem_union_right
            rw [mem_stepFrom_iff] at hNew
            rcases hNew with ⟨v0, hv0, hend, ho, hnb, hexp0⟩
            rw [mem_stepFrom_iff]
            refine ⟨tNE m v0, hsubNE (mem_image_of_mem _ hv0), ?_⟩
            dsimp only [tNE, tNW, tSE]; rw [piece_stepFrom_iff false false false (m, m) hsubNE hv0]
            have hqb := h.q_bounds t (by omega) v0 hv0 u0.1 (mem_insert_of_mem hend)
            have hq2 := hqb.2.2.2.2.2.2 (by omega)
            refine ⟨u0.1, hend, by rw [← ho], ?_, hexp0, ?_⟩
            · simp only [mapPt, blocked, Bool.false_eq_true, ↓reduceIte]; omega
            · intro w hwS hnot hocc
              simp only [S, mem_union] at hwS
              rcases hwS with ((hwB | hwNE) | hwNW) | hwSE
              · have hne0 := Q_stepFrom_ne_origin (by omega) hv0 hend hexp0
                have := h.b_bounds w hwB _ hocc
                simp [mapPt] at this
                simp only [blocked] at hnb
                have : u0.1.1 ≠ 0 ∨ u0.1.2 ≠ 0 := by by_contra h0; push Not at h0; exact hne0 (Prod.ext h0.1 h0.2)
                omega
              · exact hnot hwNE
              · have := hoccNW w hwNW _ hocc
                simp [mapPt] at this; omega
              · have := hoccSE w hwSE _ hocc
                simp [mapPt] at this; omega
      · rcases mem_image.mp huNW with ⟨u0, hu0, rfl⟩
        by_cases ht0 : t = 0
        · subst ht0
          simp only [Nat.zero_add, Q_one, mem_singleton] at hu0
          subst hu0
          apply mem_union_right
          have hst : ((-m, m), false) ∈ stepFrom blocked (B j) := by rw [h.step_B]; simp [m]
          rw [mem_stepFrom_iff] at hst
          rcases hst with ⟨v, hv, hend, ho, hblkB, hexpB⟩
          rw [mem_stepFrom_iff]
          refine ⟨v, hsubB hv, by simpa [tNW, mapStick, mapPt] using hend,
            by simpa [tNW, mapStick, mapPt] using ho,
            by simpa [tNW, mapStick, mapPt] using hblkB, ?_⟩
          intro w hw hocc
          have hne := (mem_erase.mp hw).1
          have hwS := (mem_erase.mp hw).2
          simp only [S, Q_zero, image_empty, union_empty, mem_union] at hwS
          rcases hwS with hwB | hwSE
          · exact hexpB w (mem_erase.mpr ⟨hne, hwB⟩) (by simpa [tNW, mapStick, mapPt] using hocc)
          · have := hoccSE w hwSE _ hocc
            simp only [tNW, mapStick, mapPt, Bool.false_eq_true, ↓reduceIte] at this
            omega
        · rw [hQt1, if_neg ht0, mem_union] at hu0
          rcases hu0 with hOld | hNew
          · exact mem_union_left _ (hsubNW (mem_image_of_mem _ hOld))
          · apply mem_union_right
            rw [mem_stepFrom_iff] at hNew
            rcases hNew with ⟨v0, hv0, hend, ho, hnb, hexp0⟩
            rw [mem_stepFrom_iff]
            refine ⟨tNW m v0, hsubNW (mem_image_of_mem _ hv0), ?_⟩
            dsimp only [tNE, tNW, tSE]; rw [piece_stepFrom_iff false true false (-m, m) hsubNW hv0]
            have hqb := h.q_bounds t (by omega) v0 hv0 u0.1 (mem_insert_of_mem hend)
            have hq2 := hqb.2.2.2.2.2.2 (by omega)
            refine ⟨u0.1, hend, by rw [← ho], ?_, hexp0, ?_⟩
            · simp only [mapPt, blocked, Bool.false_eq_true, ↓reduceIte]; omega
            · intro w hwS hnot hocc
              simp only [S, mem_union] at hwS
              rcases hwS with ((hwB | hwNE) | hwNW) | hwSE
              · have hne0 := Q_stepFrom_ne_origin (by omega) hv0 hend hexp0
                have := h.b_bounds w hwB _ hocc
                simp [mapPt] at this
                simp only [blocked] at hnb
                have : u0.1.1 ≠ 0 ∨ u0.1.2 ≠ 0 := by by_contra h0; push Not at h0; exact hne0 (Prod.ext h0.1 h0.2)
                omega
              · have := hoccNE w hwNE _ hocc
                simp [mapPt] at this; omega
              · exact hnot hwNW
              · have := hoccSE w hwSE _ hocc
                simp [mapPt] at this; omega
      · rcases mem_image.mp huSE with ⟨u0, hu0, rfl⟩
        rw [hQt2, mem_union] at hu0
        rcases hu0 with hOld | hNew
        · exact mem_union_left _ (hsubSE (mem_image_of_mem _ hOld))
        · apply mem_union_right
          rw [mem_stepFrom_iff] at hNew
          rcases hNew with ⟨v0, hv0, hend, ho, hnb, hexp0⟩
          rw [mem_stepFrom_iff]
          refine ⟨tSE m v0, hsubSE (mem_image_of_mem _ hv0), ?_⟩
          dsimp only [tNE, tNW, tSE]; rw [piece_stepFrom_iff true false true (m - 1, -m) hsubSE hv0]
          have hqb := h.q_bounds (t + 1) (by omega) v0 hv0 u0.1 (mem_insert_of_mem hend)
          have hq2 := hqb.2.2.2.2.2.2 (by omega)
          refine ⟨u0.1, hend, by rw [← ho], ?_, hexp0, ?_⟩
          · simp only [mapPt, blocked, Bool.false_eq_true, ↓reduceIte]; omega
          · intro w hwS hnot hocc
            simp only [S, mem_union] at hwS
            rcases hwS with ((hwB | hwNE) | hwNW) | hwSE
            · have hne0 := Q_stepFrom_ne_origin (by omega) hv0 hend hexp0
              have := h.b_bounds w hwB _ hocc
              simp [mapPt] at this
              simp only [blocked] at hnb
              have : u0.1.1 ≠ 0 ∨ u0.1.2 ≠ 0 := by by_contra h0; push Not at h0; exact hne0 (Prod.ext h0.1 h0.2)
              omega
            · have := hoccNE w hwNE _ hocc
              simp [mapPt] at this; omega
            · have := hoccNW w hwNW _ hocc
              simp [mapPt] at this; omega
            · exact hnot hwSE

lemma QInv.stepFrom_y_ne_neg_m {j : ℕ} (hj : 2 ≤ j) (h : QInv j) {u0 v0 : Stick}
    (hv0 : v0 ∈ Q (2 ^ j - 1)) (hend : u0.1 ∈ ends v0) (ho : u0.2 = !v0.2)
    (hne : u0 ≠ ((2 ^ (j - 1) - 1, -(2 ^ (j - 1))), true)) :
    u0.1.2 ≠ -(2 ^ (j - 1) : ℤ) := by
  rcases u0 with ⟨⟨ux, uy⟩, uo⟩
  rcases v0 with ⟨⟨vx, vy⟩, vo⟩
  intro hy; dsimp only at hy
  have hqb := h.q_bounds (2 ^ j - 1) le_rfl ((vx, vy), vo) hv0 (ux, uy) (mem_insert_of_mem hend)
  dsimp only at hqb
  have hx : ux = 2 ^ (j - 1) - 1 := hqb.2.2.2.2.2.1 hy
  cases uo
  · have hvo : vo = true := by cases vo <;> simp at ho ⊢
    subst hvo
    have hvc := h.q_bounds (2 ^ j - 1) le_rfl ((vx, vy), true) hv0 (vx, vy) (mem_insert_self _ _)
    dsimp only at hvc
    simp only [ends, ↓reduceIte, mem_insert, mem_singleton, Prod.mk.injEq] at hend
    have hm := two_le_pow_sub_one hj
    rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (have := hvc.2.2.2.2.2.1 (by omega); omega)
  · exact hne (by simp [hx, hy])

/-- Step `t = 2^j - 2 → 2^j - 1`: `Q (2^(j+1) - 1)`. -/
lemma QInv.Q_double_sub_one {j : ℕ} (hj : 2 ≤ j) (h : QInv j) :
    Q (2 ^ (j + 1) - 1) =
      B j ∪ (Q (2 ^ j - 1)).image (tNE (2 ^ (j - 1))) ∪
      (Q (2 ^ j - 1)).image (tNW (2 ^ (j - 1))) ∪ (B j).image (tSE (2 ^ (j - 1))) := by
  have hm2 : (2 : ℤ) ≤ 2 ^ (j - 1) := two_le_pow_sub_one hj
  have hn4 : 4 ≤ 2 ^ j := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  set m : ℤ := (2 : ℤ) ^ (j - 1) with hm_def
  have hprev := h.Q_add_eq hj (2 ^ j - 2) le_rfl
  set S := B j ∪ (Q (2 ^ j - 2)).image (tNE m) ∪
    (Q (2 ^ j - 2)).image (tNW m) ∪ (Q (2 ^ j - 1)).image (tSE m)
  have hS_eq : Q (2 ^ (j + 1) - 2) = S := by
    have h1 : 2 ^ (j + 1) - 2 = 2 ^ j + (2 ^ j - 2) := by rw [pow_succ]; omega
    have h2 : 2 ^ j - 2 + 1 = 2 ^ j - 1 := by omega
    rw [h1, hprev, h2]
  have hstep : Q (2 ^ (j + 1) - 1) = S ∪ stepFrom blocked S := by
    have h1 : 2 ^ (j + 1) - 1 = (2 ^ (j + 1) - 3) + 2 := by rw [pow_succ]; omega
    have h2 : 2 ^ (j + 1) - 2 = (2 ^ (j + 1) - 3) + 1 := by rw [pow_succ]; omega
    rw [h1, Q_succ_succ, ← h2, hS_eq, nextQ]
  rw [hstep]
  have hsubB : B j ⊆ S := fun x hx => by simp [S, hx]
  have hsubNE : (Q (2 ^ j - 2)).image (tNE m) ⊆ S := fun x hx => by simp [S, hx]
  have hsubNW : (Q (2 ^ j - 2)).image (tNW m) ⊆ S := fun x hx => by simp [S, hx]
  have hsubSE : (Q (2 ^ j - 1)).image (tSE m) ⊆ S := fun x hx => by simp [S, hx]
  have hd := h.pieces_disjoint_B hj
  have hq2_sub : Q (2 ^ j - 2) ⊆ B j := (Q_mono (by omega : 2 ^ j - 2 ≤ 2 ^ j - 1)).trans h.q_sub
  have hoccNE : ∀ w ∈ (Q (2 ^ j - 2)).image (tNE m), ∀ p ∈ occupied w,
      1 ≤ p.1 ∧ p.1 ≤ 2 * m - 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 2 * m := by
    intro w hw p hp
    rcases mem_image.mp hw with ⟨w0, hw0, rfl⟩
    rw [tNE, occupied_mapStick, mem_image] at hp
    rcases hp with ⟨q, hq, rfl⟩
    have hb := h.q_bounds (2 ^ j - 2) (by omega) w0 hw0 q hq
    have h2 := hb.2.2.2.2.2.2 le_rfl
    simp only [mapPt, Bool.false_eq_true, ↓reduceIte]; omega
  have hoccNW : ∀ w ∈ (Q (2 ^ j - 2)).image (tNW m), ∀ p ∈ occupied w,
      -(2 * m - 1) ≤ p.1 ∧ p.1 ≤ -1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 2 * m := by
    intro w hw p hp
    rcases mem_image.mp hw with ⟨w0, hw0, rfl⟩
    rw [tNW, occupied_mapStick, mem_image] at hp
    rcases hp with ⟨q, hq, rfl⟩
    have hb := h.q_bounds (2 ^ j - 2) (by omega) w0 hw0 q hq
    have h2 := hb.2.2.2.2.2.2 le_rfl
    simp only [mapPt, Bool.false_eq_true, ↓reduceIte]; omega
  have hoccSE : ∀ w ∈ (Q (2 ^ j - 1)).image (tSE m), ∀ p ∈ occupied w,
      -1 ≤ p.1 ∧ p.1 ≤ 2 * m - 1 ∧ -(2 * m - 1) ≤ p.2 ∧ p.2 ≤ -1 := by
    intro w hw p hp
    rcases mem_image.mp hw with ⟨w0, hw0, rfl⟩
    rw [tSE, occupied_mapStick, mem_image] at hp
    rcases hp with ⟨q, hq, rfl⟩
    have hb := h.q_bounds (2 ^ j - 1) le_rfl w0 hw0 q hq
    simp only [mapPt, Bool.false_eq_true, ↓reduceIte]; omega
  have hQnm1_step : Q (2 ^ j - 1) = Q (2 ^ j - 2) ∪ stepFrom blocked (Q (2 ^ j - 2)) := by
    have h1 : 2 ^ j - 1 = (2 ^ j - 3) + 2 := by omega
    have h2 : 2 ^ j - 2 = (2 ^ j - 3) + 1 := by omega
    rw [h1, h2, Q_succ_succ, nextQ]
  have hB_erase := h.B_eq_union_erase hj
  ext u
  constructor
  · intro hu
    rcases mem_union.mp hu with huS | huStep
    · simp only [S, mem_union] at huS
      rcases huS with ((h1 | h2) | h3) | h4
      · simp [h1]
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (image_subset_image (Q_mono (by omega)) h2)))
      · exact mem_union_left _ (mem_union_right _ (image_subset_image (Q_mono (by omega)) h3))
      · exact mem_union_right _ (image_subset_image h.q_sub h4)
    · rw [mem_stepFrom_iff] at huStep
      rcases huStep with ⟨v, hv, hend, ho, hblk, hexp⟩
      simp only [S, mem_union] at hv
      rcases hv with ((hvB | hvNE) | hvNW) | hvSE
      · exfalso
        have huB : u ∈ stepFrom blocked (B j) := by
          rw [mem_stepFrom_iff]
          exact ⟨v, hvB, hend, ho, hblk, fun w hw => hexp w (mem_erase.mpr ⟨(mem_erase.mp hw).1, hsubB (mem_erase.mp hw).2⟩)⟩
        rw [h.step_B] at huB
        simp only [mem_insert, mem_singleton] at huB
        have horig2 : ((0, 0), false) ∈ Q (2 ^ j - 2) := mem_Q_one_of_pos (by omega)
        have horig1 : ((0, 0), false) ∈ Q (2 ^ j - 1) := mem_Q_one_of_pos (by omega)
        rcases huB with rfl | rfl | rfl
        · have hne : tNW m ((0, 0), false) ≠ v := fun hEq =>
            (hd.1 v hvB).2.1 (hEq ▸ image_subset_image hq2_sub (mem_image_of_mem _ horig2))
          exact hexp _ (mem_erase.mpr ⟨hne, hsubNW (mem_image_of_mem _ horig2)⟩)
            (by simp [tNW, mapStick, mapPt, occupied, m])
        · have hne : tNE m ((0, 0), false) ≠ v := fun hEq =>
            (hd.1 v hvB).1 (hEq ▸ image_subset_image hq2_sub (mem_image_of_mem _ horig2))
          exact hexp _ (mem_erase.mpr ⟨hne, hsubNE (mem_image_of_mem _ horig2)⟩)
            (by simp [tNE, mapStick, mapPt, occupied, m])
        · have hne : tSE m ((0, 0), false) ≠ v := fun hEq =>
            (hd.1 v hvB).2.2 (hEq ▸ image_subset_image h.q_sub (mem_image_of_mem _ horig1))
          exact hexp _ (mem_erase.mpr ⟨hne, hsubSE (mem_image_of_mem _ horig1)⟩)
            (by simp [tSE, mapStick, mapPt, occupied, m])
      · rcases mem_image.mp hvNE with ⟨v0, hv0, rfl⟩
        have hp := (piece_stepFrom_iff false false false (m, m) hsubNE hv0).mp ⟨hend, ho, hblk, hexp⟩
        rcases hp with ⟨q, hq, rfl, _, hexp0, hexpOut⟩
        have hqb := h.q_bounds (2 ^ j - 2) (by omega) v0 hv0 q (mem_insert_of_mem hq)
        have hq2 := hqb.2.2.2.2.2.2 le_rfl
        by_cases hqblk : blocked q
        · exfalso
          rcases (h.blocked_pt_occ_in_B hj hqb.1 (by omega) hqb.2.2.2.2.1 hqblk).1 with ⟨w, hw, hocc⟩
          exact hexpOut w (hsubB hw) (fun h1 => (hd.1 w hw).1 (image_subset_image hq2_sub h1)) hocc
        · have hu0 : (q, !v0.2) ∈ Q (2 ^ j - 1) := by
            rw [hQnm1_step]; exact mem_union_right _ (mem_stepFrom_iff.mpr ⟨v0, hv0, hq, rfl, hqblk, hexp0⟩)
          exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hu0)))
      · rcases mem_image.mp hvNW with ⟨v0, hv0, rfl⟩
        have hp := (piece_stepFrom_iff false true false (-m, m) hsubNW hv0).mp ⟨hend, ho, hblk, hexp⟩
        rcases hp with ⟨q, hq, rfl, _, hexp0, hexpOut⟩
        have hqb := h.q_bounds (2 ^ j - 2) (by omega) v0 hv0 q (mem_insert_of_mem hq)
        have hq2 := hqb.2.2.2.2.2.2 le_rfl
        by_cases hqblk : blocked q
        · exfalso
          rcases (h.blocked_pt_occ_in_B hj hqb.1 (by omega) hqb.2.2.2.2.1 hqblk).2.1 with ⟨w, hw, hocc⟩
          exact hexpOut w (hsubB hw) (fun h1 => (hd.1 w hw).2.1 (image_subset_image hq2_sub h1)) hocc
        · have hu0 : (q, !v0.2) ∈ Q (2 ^ j - 1) := by
            rw [hQnm1_step]; exact mem_union_right _ (mem_stepFrom_iff.mpr ⟨v0, hv0, hq, rfl, hqblk, hexp0⟩)
          exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hu0))
      · rcases mem_image.mp hvSE with ⟨v0, hv0, rfl⟩
        have hp := (piece_stepFrom_iff true false true (m - 1, -m) hsubSE hv0).mp ⟨hend, ho, hblk, hexp⟩
        rcases hp with ⟨q, hq, rfl, hblkSE, hexp0, hexpOut⟩
        have hqb := h.q_bounds (2 ^ j - 1) le_rfl v0 hv0 q (mem_insert_of_mem hq)
        by_cases hqblk : blocked q
        · exfalso
          have hq2 : -(m - 1) ≤ q.2 := by simp only [blocked] at hqblk; omega
          rcases (h.blocked_pt_occ_in_B hj hqb.1 (by omega) hqb.2.2.2.2.1 hqblk).2.2 with ⟨w, hw, hocc⟩
          exact hexpOut w (hsubB hw) (fun h1 => (hd.1 w hw).2.2 (image_subset_image h.q_sub h1)) hocc
        · have hne : (q, !v0.2) ≠ ((m - 1, -m), true) := by
            intro hEq
            have hqeq : q = (m - 1, -m) := congrArg Prod.fst hEq
            rw [hqeq] at hblkSE
            simp only [mapPt, blocked, Bool.false_eq_true, ↓reduceIte] at hblkSE
            omega
          have hu0 : (q, !v0.2) ∈ B j := by
            rw [hB_erase]
            exact mem_union_right _ (mem_erase.mpr ⟨hne, mem_stepFrom_iff.mpr ⟨v0, hv0, hq, rfl, hqblk, hexp0⟩⟩)
          exact mem_union_right _ (mem_image_of_mem _ hu0)
  · intro hu
    simp only [mem_union] at hu
    rcases hu with ((huB | huNE) | huNW) | huSE
    · exact mem_union_left _ (hsubB huB)
    · rcases mem_image.mp huNE with ⟨u0, hu0, rfl⟩
      rw [hQnm1_step, mem_union] at hu0
      rcases hu0 with hOld | hNew
      · exact mem_union_left _ (hsubNE (mem_image_of_mem _ hOld))
      · apply mem_union_right
        rw [mem_stepFrom_iff] at hNew
        rcases hNew with ⟨v0, hv0, hend, ho, hnb, hexp0⟩
        rw [mem_stepFrom_iff]
        refine ⟨tNE m v0, hsubNE (mem_image_of_mem _ hv0), ?_⟩
        dsimp only [tNE, tNW, tSE]; rw [piece_stepFrom_iff false false false (m, m) hsubNE hv0]
        have hqb := h.q_bounds (2 ^ j - 2) (by omega) v0 hv0 u0.1 (mem_insert_of_mem hend)
        have hq2 := hqb.2.2.2.2.2.2 le_rfl
        refine ⟨u0.1, hend, by rw [← ho], ?_, hexp0, ?_⟩
        · simp only [mapPt, blocked, Bool.false_eq_true, ↓reduceIte]; omega
        · intro w hwS hnot hocc
          simp only [S, mem_union] at hwS
          rcases hwS with ((hwB | hwNE) | hwNW) | hwSE
          · have hne0 := Q_stepFrom_ne_origin (by omega) hv0 hend hexp0
            have := h.b_bounds w hwB _ hocc
            simp [mapPt] at this
            simp only [blocked] at hnb
            have : u0.1.1 ≠ 0 ∨ u0.1.2 ≠ 0 := by by_contra h0; push Not at h0; exact hne0 (Prod.ext h0.1 h0.2)
            omega
          · exact hnot hwNE
          · have := hoccNW w hwNW _ hocc
            simp [mapPt] at this; omega
          · have := hoccSE w hwSE _ hocc
            simp [mapPt] at this; omega
    · rcases mem_image.mp huNW with ⟨u0, hu0, rfl⟩
      rw [hQnm1_step, mem_union] at hu0
      rcases hu0 with hOld | hNew
      · exact mem_union_left _ (hsubNW (mem_image_of_mem _ hOld))
      · apply mem_union_right
        rw [mem_stepFrom_iff] at hNew
        rcases hNew with ⟨v0, hv0, hend, ho, hnb, hexp0⟩
        rw [mem_stepFrom_iff]
        refine ⟨tNW m v0, hsubNW (mem_image_of_mem _ hv0), ?_⟩
        dsimp only [tNE, tNW, tSE]; rw [piece_stepFrom_iff false true false (-m, m) hsubNW hv0]
        have hqb := h.q_bounds (2 ^ j - 2) (by omega) v0 hv0 u0.1 (mem_insert_of_mem hend)
        have hq2 := hqb.2.2.2.2.2.2 le_rfl
        refine ⟨u0.1, hend, by rw [← ho], ?_, hexp0, ?_⟩
        · simp only [mapPt, blocked, Bool.false_eq_true, ↓reduceIte]; omega
        · intro w hwS hnot hocc
          simp only [S, mem_union] at hwS
          rcases hwS with ((hwB | hwNE) | hwNW) | hwSE
          · have hne0 := Q_stepFrom_ne_origin (by omega) hv0 hend hexp0
            have := h.b_bounds w hwB _ hocc
            simp [mapPt] at this
            simp only [blocked] at hnb
            have : u0.1.1 ≠ 0 ∨ u0.1.2 ≠ 0 := by by_contra h0; push Not at h0; exact hne0 (Prod.ext h0.1 h0.2)
            omega
          · have := hoccNE w hwNE _ hocc
            simp [mapPt] at this; omega
          · exact hnot hwNW
          · have := hoccSE w hwSE _ hocc
            simp [mapPt] at this; omega
    · rcases mem_image.mp huSE with ⟨u0, hu0, rfl⟩
      rw [hB_erase, mem_union] at hu0
      rcases hu0 with hOld | hNew
      · exact mem_union_left _ (hsubSE (mem_image_of_mem _ hOld))
      · apply mem_union_right
        have hne := (mem_erase.mp hNew).1
        have hst := (mem_erase.mp hNew).2
        rw [mem_stepFrom_iff] at hst
        rcases hst with ⟨v0, hv0, hend, ho, hnb, hexp0⟩
        rw [mem_stepFrom_iff]
        refine ⟨tSE m v0, hsubSE (mem_image_of_mem _ hv0), ?_⟩
        dsimp only [tNE, tNW, tSE]; rw [piece_stepFrom_iff true false true (m - 1, -m) hsubSE hv0]
        have hqb := h.q_bounds (2 ^ j - 1) le_rfl v0 hv0 u0.1 (mem_insert_of_mem hend)
        have hqy_ne : u0.1.2 ≠ -m := h.stepFrom_y_ne_neg_m hj hv0 hend ho hne
        refine ⟨u0.1, hend, by rw [← ho], ?_, hexp0, ?_⟩
        · simp only [mapPt, blocked, Bool.false_eq_true, ↓reduceIte]; omega
        · intro w hwS hnot hocc
          simp only [S, mem_union] at hwS
          rcases hwS with ((hwB | hwNE) | hwNW) | hwSE
          · have hne0 := Q_stepFrom_ne_origin (by omega) hv0 hend hexp0
            have := h.b_bounds w hwB _ hocc
            simp [mapPt] at this
            simp only [blocked] at hnb
            have : u0.1.1 ≠ 0 ∨ u0.1.2 ≠ 0 := by by_contra h0; push Not at h0; exact hne0 (Prod.ext h0.1 h0.2)
            omega
          · have := hoccNE w hwNE _ hocc
            simp [mapPt] at this; omega
          · have := hoccNW w hwNW _ hocc
            simp [mapPt] at this; omega
          · exact hnot hwSE

/-- Step `t = 2^j - 1 → 2^j`: `Q (2^(j+1)) = insert ((2^j - 1, -2^j), true) (B (j + 1))`. -/
lemma QInv.Q_double {j : ℕ} (hj : 2 ≤ j) (h : QInv j) :
    Q (2 ^ (j + 1)) = insert ((2 ^ j - 1, -(2 ^ j)), true) (B (j + 1)) := by
  have hm2 : (2 : ℤ) ≤ 2 ^ (j - 1) := two_le_pow_sub_one hj
  have h2m : (2 : ℤ) ^ j = 2 * (2 : ℤ) ^ (j - 1) := pow_succ_eq_two_mul_int (by omega)
  have hn4 : 4 ≤ 2 ^ j := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  set m : ℤ := (2 : ℤ) ^ (j - 1) with hm_def
  have hprev := h.Q_double_sub_one hj
  set S := B j ∪ (Q (2 ^ j - 1)).image (tNE m) ∪ (Q (2 ^ j - 1)).image (tNW m) ∪ (B j).image (tSE m)
  have hstep : Q (2 ^ (j + 1)) = S ∪ stepFrom blocked S := by
    have h1 : 2 ^ (j + 1) = (2 ^ (j + 1) - 2) + 2 := by rw [pow_succ]; omega
    have h2 : 2 ^ (j + 1) - 1 = (2 ^ (j + 1) - 2) + 1 := by rw [pow_succ]; omega
    rw [h1, Q_succ_succ, ← h2, hprev, nextQ]
  rw [hstep, B_succ j (by omega), h2m]
  have hsubB : B j ⊆ S := fun x hx => by simp [S, hx]
  have hsubNE : (Q (2 ^ j - 1)).image (tNE m) ⊆ S := fun x hx => by simp [S, hx]
  have hsubNW : (Q (2 ^ j - 1)).image (tNW m) ⊆ S := fun x hx => by simp [S, hx]
  have hsubSE : (B j).image (tSE m) ⊆ S := fun x hx => by simp [S, hx]
  have hd := h.pieces_disjoint_B hj
  have hB_erase := h.B_eq_union_erase hj
  have hoccNE : ∀ w ∈ (Q (2 ^ j - 1)).image (tNE m), ∀ p ∈ occupied w,
      1 ≤ p.1 ∧ p.1 ≤ 2 * m - 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 * m ∧ (p.2 = 0 → p.1 = 2 * m - 1) := by
    intro w hw p hp
    rcases mem_image.mp hw with ⟨w0, hw0, rfl⟩
    rw [tNE, occupied_mapStick, mem_image] at hp
    rcases hp with ⟨q, hq, rfl⟩
    have hb := h.q_bounds (2 ^ j - 1) le_rfl w0 hw0 q hq
    simp only [mapPt, Bool.false_eq_true, ↓reduceIte]; omega
  have hoccNW : ∀ w ∈ (Q (2 ^ j - 1)).image (tNW m), ∀ p ∈ occupied w,
      -(2 * m - 1) ≤ p.1 ∧ p.1 ≤ -1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 * m ∧ (p.2 = 0 → p.1 = -(2 * m - 1)) := by
    intro w hw p hp
    rcases mem_image.mp hw with ⟨w0, hw0, rfl⟩
    rw [tNW, occupied_mapStick, mem_image] at hp
    rcases hp with ⟨q, hq, rfl⟩
    have hb := h.q_bounds (2 ^ j - 1) le_rfl w0 hw0 q hq
    simp only [mapPt, Bool.false_eq_true, ↓reduceIte]; omega
  have hoccSE : ∀ w ∈ (B j).image (tSE m), ∀ p ∈ occupied w,
      -1 ≤ p.1 ∧ p.1 ≤ 2 * m - 1 ∧ -(2 * m) ≤ p.2 ∧ p.2 ≤ 0 ∧
      (p.2 = 0 → p.1 = 2 * m - 1) ∧ (p.2 = -2 * m → p.1 = 2 * m - 1) ∧
      (p.1 = -1 → p.2 = -(2 * m - 1)) := by
    intro w hw p hp
    rcases mem_image.mp hw with ⟨w0, hw0, rfl⟩
    rw [tSE, occupied_mapStick, mem_image] at hp
    rcases hp with ⟨q, hq, rfl⟩
    have hb := h.b_bounds w0 hw0 q hq
    simp only [mapPt, Bool.false_eq_true, ↓reduceIte]; omega
  ext u
  constructor
  · intro hu
    rcases mem_union.mp hu with huS | huStep
    · simp only [S, mem_union] at huS
      rcases huS with ((h1 | h2) | h3) | h4
      · exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_union_left _ h1)))
      · exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_union_right _ (image_subset_image h.q_sub h2))))
      · exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ (image_subset_image h.q_sub h3)))
      · exact mem_insert_of_mem (mem_union_right _ h4)
    · rw [mem_stepFrom_iff] at huStep
      rcases huStep with ⟨v, hv, hend, ho, hblk, hexp⟩
      simp only [S, mem_union] at hv
      rcases hv with ((hvB | hvNE) | hvNW) | hvSE
      · exfalso
        have huB : u ∈ stepFrom blocked (B j) := by
          rw [mem_stepFrom_iff]
          exact ⟨v, hvB, hend, ho, hblk, fun w hw => hexp w (mem_erase.mpr ⟨(mem_erase.mp hw).1, hsubB (mem_erase.mp hw).2⟩)⟩
        rw [h.step_B] at huB
        simp only [mem_insert, mem_singleton] at huB
        have horig1 : ((0, 0), false) ∈ Q (2 ^ j - 1) := mem_Q_one_of_pos (by omega)
        have horigB : ((0, 0), false) ∈ B j := mem_B_origin (by omega)
        rcases huB with rfl | rfl | rfl
        · have hne : tNW m ((0, 0), false) ≠ v := fun hEq =>
            (hd.1 v hvB).2.1 (hEq ▸ image_subset_image h.q_sub (mem_image_of_mem _ horig1))
          exact hexp _ (mem_erase.mpr ⟨hne, hsubNW (mem_image_of_mem _ horig1)⟩)
            (by simp [tNW, mapStick, mapPt, occupied, m])
        · have hne : tNE m ((0, 0), false) ≠ v := fun hEq =>
            (hd.1 v hvB).1 (hEq ▸ image_subset_image h.q_sub (mem_image_of_mem _ horig1))
          exact hexp _ (mem_erase.mpr ⟨hne, hsubNE (mem_image_of_mem _ horig1)⟩)
            (by simp [tNE, mapStick, mapPt, occupied, m])
        · have hne : tSE m ((0, 0), false) ≠ v := fun hEq =>
            (hd.1 v hvB).2.2 (hEq ▸ mem_image_of_mem _ horigB)
          exact hexp _ (mem_erase.mpr ⟨hne, hsubSE (mem_image_of_mem _ horigB)⟩)
            (by simp [tSE, mapStick, mapPt, occupied, m])
      · rcases mem_image.mp hvNE with ⟨v0, hv0, rfl⟩
        have hp := (piece_stepFrom_iff false false false (m, m) hsubNE hv0).mp ⟨hend, ho, hblk, hexp⟩
        rcases hp with ⟨q, hq, rfl, _, hexp0, hexpOut⟩
        have hqb := h.q_bounds (2 ^ j - 1) le_rfl v0 hv0 q (mem_insert_of_mem hq)
        by_cases hqblk : blocked q
        · exfalso
          have hq2 : -(m - 1) ≤ q.2 := by simp only [blocked] at hqblk; omega
          rcases (h.blocked_pt_occ_in_B hj hqb.1 (by omega) hqb.2.2.2.2.1 hqblk).1 with ⟨w, hw, hocc⟩
          exact hexpOut w (hsubB hw) (fun h1 => (hd.1 w hw).1 (image_subset_image h.q_sub h1)) hocc
        · have hne : (q, !v0.2) ≠ ((m - 1, -m), true) := by
            intro hEq
            have hqeq : q = (m - 1, -m) := congrArg Prod.fst hEq
            rcases h.occ_top hj (x := -m) (by omega) (by omega) with ⟨w0, hw0, hocc⟩
            have hocc' : mapPt false false false (m, m) q ∈ occupied (tSE m w0) := by
              rw [hqeq, tSE, occupied_mapStick, mem_image]
              exact ⟨(-m, m), hocc, by simp [mapPt, m]; try omega⟩
            exact hexpOut (tSE m w0) (hsubSE (mem_image_of_mem _ hw0))
              (fun h1 => (hd.2.1 _ (image_subset_image h.q_sub h1)).2 (mem_image_of_mem _ hw0)) hocc'
          have hu0 : (q, !v0.2) ∈ B j := by
            rw [hB_erase]
            exact mem_union_right _ (mem_erase.mpr ⟨hne, mem_stepFrom_iff.mpr ⟨v0, hv0, hq, rfl, hqblk, hexp0⟩⟩)
          exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hu0))))
      · rcases mem_image.mp hvNW with ⟨v0, hv0, rfl⟩
        have hp := (piece_stepFrom_iff false true false (-m, m) hsubNW hv0).mp ⟨hend, ho, hblk, hexp⟩
        rcases hp with ⟨q, hq, rfl, hblkNW, hexp0, hexpOut⟩
        have hqb := h.q_bounds (2 ^ j - 1) le_rfl v0 hv0 q (mem_insert_of_mem hq)
        by_cases hqblk : blocked q
        · exfalso
          have hq2 : -(m - 1) ≤ q.2 := by simp only [blocked] at hqblk; omega
          rcases (h.blocked_pt_occ_in_B hj hqb.1 (by omega) hqb.2.2.2.2.1 hqblk).2.1 with ⟨w, hw, hocc⟩
          exact hexpOut w (hsubB hw) (fun h1 => (hd.1 w hw).2.1 (image_subset_image h.q_sub h1)) hocc
        · have hne : (q, !v0.2) ≠ ((m - 1, -m), true) := by
            intro hEq
            have hqeq : q = (m - 1, -m) := congrArg Prod.fst hEq
            rw [hqeq] at hblkNW
            simp only [mapPt, blocked, Bool.false_eq_true, ↓reduceIte] at hblkNW
            omega
          have hu0 : (q, !v0.2) ∈ B j := by
            rw [hB_erase]
            exact mem_union_right _ (mem_erase.mpr ⟨hne, mem_stepFrom_iff.mpr ⟨v0, hv0, hq, rfl, hqblk, hexp0⟩⟩)
          exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hu0)))
      · rcases mem_image.mp hvSE with ⟨v0, hv0, rfl⟩
        have hp := (piece_stepFrom_iff true false true (m - 1, -m) hsubSE hv0).mp ⟨hend, ho, hblk, hexp⟩
        rcases hp with ⟨q, hq, rfl, hblkSE, hexp0, hexpOut⟩
        have hqb := h.b_bounds v0 hv0 q (mem_insert_of_mem hq)
        by_cases hqblk : blocked q
        · exfalso
          have hq1 : -(m - 1) ≤ q.1 := by simp only [blocked] at hqblk; omega
          have hq2 : -(m - 1) ≤ q.2 := by simp only [blocked] at hqblk; omega
          rcases (h.blocked_pt_occ_in_B hj (by omega) (by omega) hqb.2.2.2.2.1 hqblk).2.2 with ⟨w, hw, hocc⟩
          exact hexpOut w (hsubB hw) (hd.1 w hw).2.2 hocc
        · have hu0 : (q, !v0.2) ∈ stepFrom blocked (B j) := by
            rw [mem_stepFrom_iff]; exact ⟨v0, hv0, hq, rfl, hqblk, hexp0⟩
          rw [h.step_B] at hu0
          simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hu0
          rcases hu0 with ⟨rfl, ho'⟩ | ⟨rfl, ho'⟩ | ⟨rfl, ho'⟩
          · exfalso
            rcases h.occ_extra_point hj with ⟨w0, hw0, hocc⟩
            have hocc' : mapPt true false true (m - 1, -m) (-m, m) ∈ occupied (tNE m w0) := by
              rw [tNE, occupied_mapStick, mem_image]
              exact ⟨(m - 1, -m), hocc, by simp [mapPt, m]; try omega⟩
            exact hexpOut (tNE m w0) (hsubNE (mem_image_of_mem _ hw0))
              (fun h1 => (hd.2.1 _ (image_subset_image h.q_sub (mem_image_of_mem _ hw0))).2 h1) hocc'
          · apply mem_insert.mpr; left
            simp [tSE, mapStick, mapPt, ho', m] <;> omega
          · exfalso
            simp only [mapPt, blocked, Bool.false_eq_true, ↓reduceIte] at hblkSE
            omega
  · intro hu
    rcases mem_insert.mp hu with rfl | huB1
    · -- ((2m - 1, -2m), true) spawns from SE m (B j)
      apply mem_union_right
      have hst : ((m, m), false) ∈ stepFrom blocked (B j) := by rw [h.step_B]; simp [m]
      rw [mem_stepFrom_iff] at hst
      rcases hst with ⟨v0, hv0, hend, ho, _, hexp0⟩
      rw [mem_stepFrom_iff]
      refine ⟨tSE m v0, hsubSE (mem_image_of_mem _ hv0), ?_⟩
      apply (piece_stepFrom_iff true false true (m - 1, -m) hsubSE hv0 (u := ((2 * m - 1, -2 * m), true))).mpr
      refine ⟨(m, m), hend, by simp [tSE, mapStick, mapPt, ← ho]; omega,
        by simp [mapPt, blocked]; omega, hexp0, ?_⟩
      intro w hwS hnot hocc
      have hp : mapPt true false true (m - 1, -m) (m, m) = (2 * m - 1, -2 * m) := by simp [mapPt, m]; try omega
      rw [hp] at hocc
      simp only [S, mem_union] at hwS
      rcases hwS with ((hwB | hwNE) | hwNW) | hwSE
      · have := h.b_bounds w hwB _ hocc; omega
      · have := hoccNE w hwNE _ hocc; omega
      · have := hoccNW w hwNW _ hocc; omega
      · exact hnot hwSE
    · simp only [mem_union] at huB1
      rcases huB1 with ((h1 | h2) | h3) | h4
      · exact mem_union_left _ (hsubB h1)
      · rcases mem_image.mp h2 with ⟨u0, hu0, rfl⟩
        rw [hB_erase, mem_union] at hu0
        rcases hu0 with hOld | hNew
        · exact mem_union_left _ (hsubNE (mem_image_of_mem _ hOld))
        · apply mem_union_right
          have hne := (mem_erase.mp hNew).1
          have hst := (mem_erase.mp hNew).2
          rw [mem_stepFrom_iff] at hst
          rcases hst with ⟨v0, hv0, hend, ho, hnb, hexp0⟩
          rw [mem_stepFrom_iff]
          refine ⟨tNE m v0, hsubNE (mem_image_of_mem _ hv0), ?_⟩
          dsimp only [tNE, tNW, tSE]; rw [piece_stepFrom_iff false false false (m, m) hsubNE hv0]
          have hqb := h.q_bounds (2 ^ j - 1) le_rfl v0 hv0 u0.1 (mem_insert_of_mem hend)
          have hqy_ne : u0.1.2 ≠ -m := h.stepFrom_y_ne_neg_m hj hv0 hend ho hne
          refine ⟨u0.1, hend, by rw [← ho], by simp [mapPt, blocked]; omega, hexp0, ?_⟩
          intro w hwS hnot hocc
          simp only [S, mem_union] at hwS
          rcases hwS with ((hwB | hwNE) | hwNW) | hwSE
          · have hne0 := Q_stepFrom_ne_origin (by omega) hv0 hend hexp0
            have := h.b_bounds w hwB _ hocc
            simp [mapPt] at this
            simp only [blocked] at hnb
            have : u0.1.1 ≠ 0 ∨ u0.1.2 ≠ 0 := by by_contra h0; push Not at h0; exact hne0 (Prod.ext h0.1 h0.2)
            omega
          · exact hnot hwNE
          · have := hoccNW w hwNW _ hocc
            simp [mapPt] at this; omega
          · have := hoccSE w hwSE _ hocc
            simp [mapPt] at this; omega
      · rcases mem_image.mp h3 with ⟨u0, hu0, rfl⟩
        rw [hB_erase, mem_union] at hu0
        rcases hu0 with hOld | hNew
        · exact mem_union_left _ (hsubNW (mem_image_of_mem _ hOld))
        · apply mem_union_right
          have hne := (mem_erase.mp hNew).1
          have hst := (mem_erase.mp hNew).2
          rw [mem_stepFrom_iff] at hst
          rcases hst with ⟨v0, hv0, hend, ho, hnb, hexp0⟩
          rw [mem_stepFrom_iff]
          refine ⟨tNW m v0, hsubNW (mem_image_of_mem _ hv0), ?_⟩
          dsimp only [tNE, tNW, tSE]; rw [piece_stepFrom_iff false true false (-m, m) hsubNW hv0]
          have hqb := h.q_bounds (2 ^ j - 1) le_rfl v0 hv0 u0.1 (mem_insert_of_mem hend)
          have hqy_ne : u0.1.2 ≠ -m := h.stepFrom_y_ne_neg_m hj hv0 hend ho hne
          refine ⟨u0.1, hend, by rw [← ho], by simp [mapPt, blocked]; omega, hexp0, ?_⟩
          intro w hwS hnot hocc
          simp only [S, mem_union] at hwS
          rcases hwS with ((hwB | hwNE) | hwNW) | hwSE
          · have hne0 := Q_stepFrom_ne_origin (by omega) hv0 hend hexp0
            have := h.b_bounds w hwB _ hocc
            simp [mapPt] at this
            simp only [blocked] at hnb
            have : u0.1.1 ≠ 0 ∨ u0.1.2 ≠ 0 := by by_contra h0; push Not at h0; exact hne0 (Prod.ext h0.1 h0.2)
            omega
          · have := hoccNE w hwNE _ hocc
            simp [mapPt] at this; omega
          · exact hnot hwNW
          · have := hoccSE w hwSE _ hocc
            simp [mapPt] at this; omega
      · exact mem_union_left _ (hsubSE h4)

lemma QInv_succ {j : ℕ} (hj : 2 ≤ j) (h : QInv j) : QInv (j + 1) := by
  have hm2 : (2 : ℤ) ≤ 2 ^ (j - 1) := two_le_pow_sub_one hj
  have h2m : (2 : ℤ) ^ j = 2 * (2 : ℤ) ^ (j - 1) := pow_succ_eq_two_mul_int (by omega)
  have hn4 : 4 ≤ 2 ^ j := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have hbb := h.b_bounds_succ hj
  have hw := h.walls_succ hj
  have hstepB := h.step_B_succ hj
  have hQdbl := h.Q_double hj
  have hQsub1 := h.Q_double_sub_one hj
  refine ⟨by simpa using hQdbl, ?_, ?_, by simpa using hbb, ?_,
    by simpa using hw.1, by simpa using hw.2.1, by simpa using hw.2.2.1, by simpa using hw.2.2.2,
    by simpa using hstepB⟩
  · -- q_sub : Q (2^(j+1) - 1) ⊆ B (j + 1)
    rw [hQsub1, B_succ j (by omega)]
    intro u hu
    simp only [mem_union] at hu ⊢
    rcases hu with ((h1 | h2) | h3) | h4
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inl (Or.inr (image_subset_image h.q_sub h2)))
    · exact Or.inl (Or.inr (image_subset_image h.q_sub h3))
    · exact Or.inr h4
  · -- q_extra_not_mem
    intro hmem
    have hpt := hbb _ hmem (2 ^ j, -(2 ^ j)) (by simp [occupied, ends])
    omega
  · -- q_bounds for j + 1
    intro t ht u hu p hp
    simp only [Nat.add_sub_cancel]
    by_cases ht_small : t ≤ 2 ^ j - 1
    · have hb := h.q_bounds t ht_small u hu p hp
      refine ⟨by omega, by omega, by omega, by omega, hb.2.2.2.2.1, by omega, fun _ => by omega⟩
    · by_cases ht_mid : t ≤ 2 ^ (j + 1) - 2
      · have hk : t - 2 ^ j ≤ 2 ^ j - 2 := by rw [pow_succ] at ht_mid; omega
        have ht_eq : t = 2 ^ j + (t - 2 ^ j) := by omega
        rw [ht_eq, h.Q_add_eq hj (t - 2 ^ j) hk] at hu
        simp only [mem_union, mem_image] at hu
        rcases hu with ((huB | ⟨u0, hu0, rfl⟩) | ⟨u0, hu0, rfl⟩) | ⟨u0, hu0, rfl⟩
        · have hb := h.b_bounds u huB p hp
          refine ⟨?_, ?_, ?_, ?_, hb.2.2.2.2.1, ?_, fun _ => ?_⟩ <;> omega
        · rw [tNE, occupied_mapStick, mem_image] at hp
          rcases hp with ⟨q, hq, rfl⟩
          have hb := h.q_bounds (t - 2 ^ j) (by omega) u0 hu0 q hq
          have hq2 := hb.2.2.2.2.2.2 hk
          simp only [mapPt, Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_⟩ <;> omega
        · rw [tNW, occupied_mapStick, mem_image] at hp
          rcases hp with ⟨q, hq, rfl⟩
          have hb := h.q_bounds (t - 2 ^ j) (by omega) u0 hu0 q hq
          have hq2 := hb.2.2.2.2.2.2 hk
          simp only [mapPt, Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_⟩ <;> omega
        · rw [tSE, occupied_mapStick, mem_image] at hp
          rcases hp with ⟨q, hq, rfl⟩
          have hb := h.q_bounds (t - 2 ^ j + 1) (by omega) u0 hu0 q hq
          simp only [mapPt, Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_⟩ <;> omega
      · have ht_top : t = 2 ^ (j + 1) - 1 := by omega
        subst ht_top
        rw [hQsub1] at hu
        simp only [mem_union, mem_image] at hu
        rcases hu with ((huB | ⟨u0, hu0, rfl⟩) | ⟨u0, hu0, rfl⟩) | ⟨u0, hu0, rfl⟩
        · have hb := h.b_bounds u huB p hp
          refine ⟨?_, ?_, ?_, ?_, hb.2.2.2.2.1, ?_, fun hle => ?_⟩ <;> omega
        · rw [tNE, occupied_mapStick, mem_image] at hp
          rcases hp with ⟨q, hq, rfl⟩
          have hb := h.q_bounds (2 ^ j - 1) le_rfl u0 hu0 q hq
          simp only [mapPt, Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun hle => ?_⟩ <;> omega
        · rw [tNW, occupied_mapStick, mem_image] at hp
          rcases hp with ⟨q, hq, rfl⟩
          have hb := h.q_bounds (2 ^ j - 1) le_rfl u0 hu0 q hq
          simp only [mapPt, Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun hle => ?_⟩ <;> omega
        · rw [tSE, occupied_mapStick, mem_image] at hp
          rcases hp with ⟨q, hq, rfl⟩
          have hb := h.b_bounds u0 hu0 q hq
          simp only [mapPt, Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun hle => ?_⟩ <;> omega

lemma QInv_all : ∀ j : ℕ, 2 ≤ j → QInv j := by
  intro j hj
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk; exact QInv_two
    · exact QInv_succ (by omega) (ih (by omega))

/-!
## Layer 3: Dyadic Self-Similarity of `stage (2^k)`
-/

/-- The four quadrant isometries around `(±m, ±m)` for `stage (2^(k+1)) \ stage (2^k)`. -/
def qNE (m : ℤ) : Stick → Stick := mapStick false false false (m, m)
def qNW (m : ℤ) : Stick → Stick := mapStick false true false (-m, m)
def qSE (m : ℤ) : Stick → Stick := mapStick false false true (m, -m)
def qSW (m : ℤ) : Stick → Stick := mapStick false true true (-m, -m)

def pqNE (m : ℤ) : Pt → Pt := mapPt false false false (m, m)
def pqNW (m : ℤ) : Pt → Pt := mapPt false true false (-m, m)
def pqSE (m : ℤ) : Pt → Pt := mapPt false false true (m, -m)
def pqSW (m : ℤ) : Pt → Pt := mapPt false true true (-m, -m)

/-- Inductive invariant for `stage (2^k)` (`k ≥ 2`, `m = 2^(k-1)`). -/
structure StageInv (k : ℕ) : Prop where
  s_bounds : ∀ u ∈ stage (2 ^ k), ∀ p ∈ occupied u,
    -(2 ^ (k - 1) : ℤ) ≤ p.1 ∧ p.1 ≤ 2 ^ (k - 1) ∧
    -(2 ^ (k - 1) : ℤ) ≤ p.2 ∧ p.2 ≤ 2 ^ (k - 1) ∧
    (p.1 = -(2 ^ (k - 1) : ℤ) → p.2 = -(2 ^ (k - 1) : ℤ) ∨ p.2 = 2 ^ (k - 1)) ∧
    (p.1 = 2 ^ (k - 1) → p.2 = -(2 ^ (k - 1) : ℤ) ∨ p.2 = 2 ^ (k - 1))
  wall_top : ∀ x : ℤ, -(2 ^ (k - 1) : ℤ) ≤ x → x < 2 ^ (k - 1) →
    ((x, 2 ^ (k - 1)), true) ∈ walls (stage (2 ^ k))
  wall_bot : ∀ x : ℤ, -(2 ^ (k - 1) : ℤ) ≤ x → x < 2 ^ (k - 1) →
    ((x, -(2 ^ (k - 1))), true) ∈ walls (stage (2 ^ k))
  wall_right : ∀ y : ℤ, -(2 ^ (k - 1) : ℤ) ≤ y → y < 2 ^ (k - 1) →
    ((2 ^ (k - 1) - 1, y), false) ∈ walls (stage (2 ^ k))
  wall_left : ∀ y : ℤ, -(2 ^ (k - 1) : ℤ) ≤ y → y < 2 ^ (k - 1) →
    ((-(2 ^ (k - 1) : ℤ) + 1, y), false) ∈ walls (stage (2 ^ k))
  step_stage : stepFrom (fun _ => False) (stage (2 ^ k)) =
    {((-(2 ^ (k - 1) : ℤ), -(2 ^ (k - 1) : ℤ)), false),
     ((-(2 ^ (k - 1) : ℤ), 2 ^ (k - 1)), false),
     ((2 ^ (k - 1), -(2 ^ (k - 1) : ℤ)), false),
     ((2 ^ (k - 1), 2 ^ (k - 1)), false)}

lemma StageInv.occ_top {k : ℕ} (hk : 2 ≤ k) (h : StageInv k) {x : ℤ}
    (hx1 : -(2 ^ (k - 1) : ℤ) ≤ x) (hx2 : x ≤ 2 ^ (k - 1)) :
    ∃ u ∈ stage (2 ^ k), (x, (2 ^ (k - 1) : ℤ)) ∈ occupied u := by
  have hm := two_le_pow_sub_one hk
  by_cases hlt : x < 2 ^ (k - 1)
  · exact (occupied_of_mem_walls_horiz (h.wall_top x hx1 hlt)).1
  · have hx : x = 2 ^ (k - 1) := by omega
    subst hx
    simpa [sub_add_cancel] using (occupied_of_mem_walls_horiz (h.wall_top (2 ^ (k - 1) - 1) (by omega) (by omega))).2

lemma StageInv.occ_bot {k : ℕ} (hk : 2 ≤ k) (h : StageInv k) {x : ℤ}
    (hx1 : -(2 ^ (k - 1) : ℤ) ≤ x) (hx2 : x ≤ 2 ^ (k - 1)) :
    ∃ u ∈ stage (2 ^ k), (x, -(2 ^ (k - 1) : ℤ)) ∈ occupied u := by
  have hm := two_le_pow_sub_one hk
  by_cases hlt : x < 2 ^ (k - 1)
  · exact (occupied_of_mem_walls_horiz (h.wall_bot x hx1 hlt)).1
  · have hx : x = 2 ^ (k - 1) := by omega
    subst hx
    simpa [sub_add_cancel] using (occupied_of_mem_walls_horiz (h.wall_bot (2 ^ (k - 1) - 1) (by omega) (by omega))).2

lemma StageInv.occ_right {k : ℕ} (hk : 2 ≤ k) (h : StageInv k) {y : ℤ}
    (hy1 : -(2 ^ (k - 1) : ℤ) ≤ y) (hy2 : y ≤ 2 ^ (k - 1)) :
    ∃ u ∈ stage (2 ^ k), ((2 ^ (k - 1) : ℤ) - 1, y) ∈ occupied u := by
  have hm := two_le_pow_sub_one hk
  by_cases hlt : y < 2 ^ (k - 1)
  · exact (occupied_of_mem_walls_vert (h.wall_right y hy1 hlt)).1
  · have hy : y = 2 ^ (k - 1) := by omega
    subst hy
    simpa [sub_add_cancel] using (occupied_of_mem_walls_vert (h.wall_right (2 ^ (k - 1) - 1) (by omega) (by omega))).2

lemma StageInv.occ_left {k : ℕ} (hk : 2 ≤ k) (h : StageInv k) {y : ℤ}
    (hy1 : -(2 ^ (k - 1) : ℤ) ≤ y) (hy2 : y ≤ 2 ^ (k - 1)) :
    ∃ u ∈ stage (2 ^ k), (-(2 ^ (k - 1) : ℤ) + 1, y) ∈ occupied u := by
  have hm := two_le_pow_sub_one hk
  by_cases hlt : y < 2 ^ (k - 1)
  · exact (occupied_of_mem_walls_vert (h.wall_left y hy1 hlt)).1
  · have hy : y = 2 ^ (k - 1) := by omega
    subst hy
    simpa [sub_add_cancel] using (occupied_of_mem_walls_vert (h.wall_left (2 ^ (k - 1) - 1) (by omega) (by omega))).2

lemma StageInv.blocked_pt_occ_in_stage {k : ℕ} (hk : 2 ≤ k) (h : StageInv k) {q : Pt}
    (hqx : -(2 ^ (k - 1) : ℤ) + 1 ≤ q.1) (hqy : -(2 ^ (k - 1) : ℤ) + 1 ≤ q.2)
    (hqL : ¬ (q.1 ≤ -2 ∧ q.2 ≤ -1)) (hblk : blocked q) :
    let m : ℤ := (2 : ℤ) ^ (k - 1)
    (∃ w ∈ stage (2 ^ k), pqNE m q ∈ occupied w) ∧
    (∃ w ∈ stage (2 ^ k), pqNW m q ∈ occupied w) ∧
    (∃ w ∈ stage (2 ^ k), pqSE m q ∈ occupied w) ∧
    (∃ w ∈ stage (2 ^ k), pqSW m q ∈ occupied w) := by
  have hm := two_le_pow_sub_one hk
  set m : ℤ := (2 : ℤ) ^ (k - 1) with hm_def
  have hcases : (q.2 = 0 ∧ -(m - 1) ≤ q.1 ∧ q.1 ≤ -1) ∨ (q.1 = -1 ∧ -(m - 1) ≤ q.2 ∧ q.2 ≤ 0) := by
    simp only [blocked] at hblk; omega
  rcases hcases with ⟨hy0, hx1, hx2⟩ | ⟨hx1, hy1, hy2⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rcases h.occ_top hk (x := m + q.1) (by omega) (by omega) with ⟨w, hw, hocc⟩
      exact ⟨w, hw, by simp [pqNE, mapPt, hy0]; exact hocc⟩
    · rcases h.occ_top hk (x := -m - q.1) (by omega) (by omega) with ⟨w, hw, hocc⟩
      exact ⟨w, hw, by simp [pqNW, mapPt, hy0]; convert hocc using 1; ext <;> dsimp <;> try omega⟩
    · rcases h.occ_bot hk (x := m + q.1) (by omega) (by omega) with ⟨w, hw, hocc⟩
      exact ⟨w, hw, by simp [pqSE, mapPt, hy0]; exact hocc⟩
    · rcases h.occ_bot hk (x := -m - q.1) (by omega) (by omega) with ⟨w, hw, hocc⟩
      exact ⟨w, hw, by simp [pqSW, mapPt, hy0]; convert hocc using 1; ext <;> dsimp <;> try omega⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rcases h.occ_right hk (y := m + q.2) (by omega) (by omega) with ⟨w, hw, hocc⟩
      exact ⟨w, hw, by simp only [pqNE, mapPt, hx1, Bool.false_eq_true, ↓reduceIte]; convert hocc using 1; ext <;> dsimp <;> omega⟩
    · rcases h.occ_left hk (y := m + q.2) (by omega) (by omega) with ⟨w, hw, hocc⟩
      exact ⟨w, hw, by simp only [pqNW, mapPt, hx1, Bool.false_eq_true, ↓reduceIte]; convert hocc using 1; ext <;> dsimp <;> omega⟩
    · rcases h.occ_right hk (y := -m - q.2) (by omega) (by omega) with ⟨w, hw, hocc⟩
      exact ⟨w, hw, by simp only [pqSE, mapPt, hx1, Bool.false_eq_true, ↓reduceIte]; convert hocc using 1; ext <;> dsimp <;> omega⟩
    · rcases h.occ_left hk (y := -m - q.2) (by omega) (by omega) with ⟨w, hw, hocc⟩
      exact ⟨w, hw, by simp only [pqSW, mapPt, hx1, Bool.false_eq_true, ↓reduceIte]; convert hocc using 1; ext <;> dsimp <;> omega⟩

lemma StageInv.center_bounds {k : ℕ} (hk : 2 ≤ k) (h : StageInv k) :
    ∀ u ∈ stage (2 ^ k),
      -((2 : ℤ) ^ (k - 1) - 1) ≤ u.1.1 ∧ u.1.1 ≤ (2 : ℤ) ^ (k - 1) - 1 ∧
      -(2 : ℤ) ^ (k - 1) ≤ u.1.2 ∧ u.1.2 ≤ (2 : ℤ) ^ (k - 1) := by
  have hm := two_le_pow_sub_one hk
  set m : ℤ := (2 : ℤ) ^ (k - 1) with hm_def
  intro u hu
  have hc := h.s_bounds u hu u.1 (mem_insert_self _ _)
  have hx1 : u.1.1 ≠ -m := by
    intro hx
    rcases hc.2.2.2.2.1 hx with hy | hy <;> cases ho : u.2
    · have := h.s_bounds u hu (u.1.1, u.1.2 - 1) (by simp [occupied, ends, ho]); omega
    · have := h.s_bounds u hu (u.1.1 - 1, u.1.2) (by simp [occupied, ends, ho]); omega
    · have := h.s_bounds u hu (u.1.1, u.1.2 + 1) (by simp [occupied, ends, ho]); omega
    · have := h.s_bounds u hu (u.1.1 - 1, u.1.2) (by simp [occupied, ends, ho]); omega
  have hx2 : u.1.1 ≠ m := by
    intro hx
    rcases hc.2.2.2.2.2 hx with hy | hy <;> cases ho : u.2
    · have := h.s_bounds u hu (u.1.1, u.1.2 - 1) (by simp [occupied, ends, ho]); omega
    · have := h.s_bounds u hu (u.1.1 + 1, u.1.2) (by simp [occupied, ends, ho]); omega
    · have := h.s_bounds u hu (u.1.1, u.1.2 + 1) (by simp [occupied, ends, ho]); omega
    · have := h.s_bounds u hu (u.1.1 + 1, u.1.2) (by simp [occupied, ends, ho]); omega
  exact ⟨by omega, by omega, hc.2.2.1, hc.2.2.2.1⟩

lemma StageInv.pieces_disjoint {k : ℕ} (hk : 2 ≤ k) (h : StageInv k) :
    let m : ℤ := (2 : ℤ) ^ (k - 1)
    (∀ u ∈ stage (2 ^ k),
      u ∉ (B k).image (qNE m) ∧ u ∉ (B k).image (qNW m) ∧
      u ∉ (B k).image (qSE m) ∧ u ∉ (B k).image (qSW m)) ∧
    (∀ u ∈ (B k).image (qNE m), u ∉ (B k).image (qNW m) ∧ u ∉ (B k).image (qSE m) ∧ u ∉ (B k).image (qSW m)) ∧
    (∀ u ∈ (B k).image (qNW m), u ∉ (B k).image (qSE m) ∧ u ∉ (B k).image (qSW m)) ∧
    (∀ u ∈ (B k).image (qSE m), u ∉ (B k).image (qSW m)) := by
  have hm := two_le_pow_sub_one hk
  set m : ℤ := (2 : ℤ) ^ (k - 1) with hm_def
  have hsc := h.center_bounds hk
  have hQ := QInv_all k hk
  have hBc := hQ.B_center_bounds hk
  have hqB : ∀ sw fx fy p, ∀ u ∈ (B k).image (mapStick sw fx fy p),
      ∃ v ∈ B k, u.1 = mapPt sw fx fy p v.1 := by
    intro sw fx fy p u hu
    rcases mem_image.mp hu with ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨ux, uy⟩, uo⟩ hu
    have hc := hsc _ hu; dsimp only at hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h1; rcases mem_image.mp h1 with ⟨⟨⟨vx, vy⟩, vo⟩, hv, hEq⟩
      have hv_c := hBc _ hv; dsimp only at hv_c; have hp := congrArg Prod.fst hEq.symm
      simp only [qNE, mapStick, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, blocked] at hp hv_c; omega
    · intro h1; rcases mem_image.mp h1 with ⟨⟨⟨vx, vy⟩, vo⟩, hv, hEq⟩
      have hv_c := hBc _ hv; dsimp only at hv_c; have hp := congrArg Prod.fst hEq.symm
      simp only [qNW, mapStick, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, blocked] at hp hv_c; omega
    · intro h1; rcases mem_image.mp h1 with ⟨⟨⟨vx, vy⟩, vo⟩, hv, hEq⟩
      have hv_c := hBc _ hv; dsimp only at hv_c; have hp := congrArg Prod.fst hEq.symm
      simp only [qSE, mapStick, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, blocked] at hp hv_c; omega
    · intro h1; rcases mem_image.mp h1 with ⟨⟨⟨vx, vy⟩, vo⟩, hv, hEq⟩
      have hv_c := hBc _ hv; dsimp only at hv_c; have hp := congrArg Prod.fst hEq.symm
      simp only [qSW, mapStick, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, blocked] at hp hv_c; omega
  · intro u hu
    rcases mem_image.mp hu with ⟨v1, hv1, rfl⟩
    have hv1_c := hBc v1 hv1
    refine ⟨?_, ?_, ?_⟩
    · intro h1; rcases mem_image.mp h1 with ⟨v2, hv2, hEq⟩
      have hv2_c := hBc v2 hv2; have hp := congrArg Prod.fst hEq.symm
      simp only [qNE, qNW, mapStick, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hp; omega
    · intro h1; rcases mem_image.mp h1 with ⟨v2, hv2, hEq⟩
      have hv2_c := hBc v2 hv2; have hp := congrArg Prod.fst hEq.symm
      simp only [qNE, qSE, mapStick, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hp; omega
    · intro h1; rcases mem_image.mp h1 with ⟨v2, hv2, hEq⟩
      have hv2_c := hBc v2 hv2; have hp := congrArg Prod.fst hEq.symm
      simp only [qNE, qSW, mapStick, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hp; omega
  · intro u hu
    rcases mem_image.mp hu with ⟨v1, hv1, rfl⟩
    have hv1_c := hBc v1 hv1
    refine ⟨?_, ?_⟩
    · intro h1; rcases mem_image.mp h1 with ⟨v2, hv2, hEq⟩
      have hv2_c := hBc v2 hv2; have hp := congrArg Prod.fst hEq.symm
      simp only [qNW, qSE, mapStick, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hp; omega
    · intro h1; rcases mem_image.mp h1 with ⟨v2, hv2, hEq⟩
      have hv2_c := hBc v2 hv2; have hp := congrArg Prod.fst hEq.symm
      simp only [qNW, qSW, mapStick, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hp; omega
  · intro u hu h1
    rcases mem_image.mp hu with ⟨v1, hv1, rfl⟩
    rcases mem_image.mp h1 with ⟨v2, hv2, hEq⟩
    have hv1_c := hBc v1 hv1; have hv2_c := hBc v2 hv2
    have hp := congrArg Prod.fst hEq.symm
    simp only [qSE, qSW, mapStick, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hp; omega

/-- Helper: one-step evolution of a single quadrant `C.image (mapStick false fx fy (sx*m, sy*m))`
inside `stage (2^k) ∪ 4 quadrants` for `0 ≤ t ≤ 2^k - 2`. -/
lemma StageInv.stage_add_eq {k : ℕ} (hk : 2 ≤ k) (h : StageInv k) :
    ∀ t, t ≤ 2 ^ k - 1 →
      stage (2 ^ k + t) =
        stage (2 ^ k) ∪
        (Q t).image (qNE (2 ^ (k - 1))) ∪ (Q t).image (qNW (2 ^ (k - 1))) ∪
        (Q t).image (qSE (2 ^ (k - 1))) ∪ (Q t).image (qSW (2 ^ (k - 1))) := by
  have hm := two_le_pow_sub_one hk
  have hn4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  set m : ℤ := (2 : ℤ) ^ (k - 1) with hm_def
  have hQ := QInv_all k hk
  have hd := h.pieces_disjoint hk
  intro t ht
  induction t with
  | zero => simp [Q_zero]
  | succ t ih =>
    have ht_le : t ≤ 2 ^ k - 2 := by omega
    have hprev := ih (by omega)
    set S := stage (2 ^ k) ∪ (Q t).image (qNE m) ∪ (Q t).image (qNW m) ∪
      (Q t).image (qSE m) ∪ (Q t).image (qSW m)
    have hstep : stage (2 ^ k + (t + 1)) = S ∪ stepFrom (fun _ => False) S := by
      have hne : 2 ^ k + t ≠ 0 := by omega
      change stage ((2 ^ k + t) + 1) = _
      simp only [stage, hne, ↓reduceIte, hprev, next_eq_union_stepFrom]
    rw [hstep]
    have hqt_sub : Q t ⊆ B k := (Q_mono (by omega : t ≤ 2 ^ k - 1)).trans hQ.q_sub
    have hsubS : stage (2 ^ k) ⊆ S := fun x hx => by simp [S, hx]
    have hsubNE : (Q t).image (qNE m) ⊆ S := fun x hx => by simp [S, hx]
    have hsubNW : (Q t).image (qNW m) ⊆ S := fun x hx => by simp [S, hx]
    have hsubSE : (Q t).image (qSE m) ⊆ S := fun x hx => by simp [S, hx]
    have hsubSW : (Q t).image (qSW m) ⊆ S := fun x hx => by simp [S, hx]
    have hoccNE : ∀ w ∈ (Q t).image (qNE m), ∀ p ∈ occupied w, 1 ≤ p.1 ∧ 1 ≤ p.2 := by
      intro w hw p hp
      rcases mem_image.mp hw with ⟨w0, hw0, rfl⟩
      rw [qNE, occupied_mapStick, mem_image] at hp
      rcases hp with ⟨q, hq, rfl⟩
      have hb := hQ.q_bounds t (by omega) w0 hw0 q hq
      have h2 := hb.2.2.2.2.2.2 ht_le
      simp only [mapPt, Bool.false_eq_true, ↓reduceIte]; omega
    have hoccNW : ∀ w ∈ (Q t).image (qNW m), ∀ p ∈ occupied w, p.1 ≤ -1 ∧ 1 ≤ p.2 := by
      intro w hw p hp
      rcases mem_image.mp hw with ⟨w0, hw0, rfl⟩
      rw [qNW, occupied_mapStick, mem_image] at hp
      rcases hp with ⟨q, hq, rfl⟩
      have hb := hQ.q_bounds t (by omega) w0 hw0 q hq
      have h2 := hb.2.2.2.2.2.2 ht_le
      simp only [mapPt, Bool.false_eq_true, ↓reduceIte]; omega
    have hoccSE : ∀ w ∈ (Q t).image (qSE m), ∀ p ∈ occupied w, 1 ≤ p.1 ∧ p.2 ≤ -1 := by
      intro w hw p hp
      rcases mem_image.mp hw with ⟨w0, hw0, rfl⟩
      rw [qSE, occupied_mapStick, mem_image] at hp
      rcases hp with ⟨q, hq, rfl⟩
      have hb := hQ.q_bounds t (by omega) w0 hw0 q hq
      have h2 := hb.2.2.2.2.2.2 ht_le
      simp only [mapPt, Bool.false_eq_true, ↓reduceIte]; omega
    have hoccSW : ∀ w ∈ (Q t).image (qSW m), ∀ p ∈ occupied w, p.1 ≤ -1 ∧ p.2 ≤ -1 := by
      intro w hw p hp
      rcases mem_image.mp hw with ⟨w0, hw0, rfl⟩
      rw [qSW, occupied_mapStick, mem_image] at hp
      rcases hp with ⟨q, hq, rfl⟩
      have hb := hQ.q_bounds t (by omega) w0 hw0 q hq
      have h2 := hb.2.2.2.2.2.2 ht_le
      simp only [mapPt, Bool.false_eq_true, ↓reduceIte]; omega
    have hQt1 : Q (t + 1) = if t = 0 then {((0, 0), false)} else Q t ∪ stepFrom blocked (Q t) := by
      cases t with
      | zero => simp [Q_one]
      | succ t' => simp [Q_succ_succ, nextQ]
    ext u
    constructor
    · intro hu
      rcases mem_union.mp hu with huS | huStep
      · simp only [S, mem_union] at huS
        rcases huS with (((h1 | h2) | h3) | h4) | h5
        · simp [h1]
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (image_subset_image (Q_mono (by omega)) h2))))
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (image_subset_image (Q_mono (by omega)) h3)))
        · exact mem_union_left _ (mem_union_right _ (image_subset_image (Q_mono (by omega)) h4))
        · exact mem_union_right _ (image_subset_image (Q_mono (by omega)) h5)
      · rw [mem_stepFrom_iff] at huStep
        rcases huStep with ⟨v, hv, hend, ho, _, hexp⟩
        simp only [S, mem_union] at hv
        rcases hv with (((hvS | hvNE) | hvNW) | hvSE) | hvSW
        · have huSt : u ∈ stepFrom (fun _ => False) (stage (2 ^ k)) := by
            rw [mem_stepFrom_iff]
            exact ⟨v, hvS, hend, ho, not_false, fun w hw => hexp w (mem_erase.mpr ⟨(mem_erase.mp hw).1, hsubS (mem_erase.mp hw).2⟩)⟩
          rw [h.step_stage] at huSt
          simp only [mem_insert, mem_singleton] at huSt
          have horig : ((0, 0), false) ∈ Q (t + 1) := mem_Q_one_of_pos (by omega)
          rcases huSt with rfl | rfl | rfl | rfl
          · have hmem : qSW m ((0, 0), false) ∈ (Q (t + 1)).image (qSW m) := mem_image_of_mem _ horig
            have heq : qSW m ((0, 0), false) = ((-m, -m), false) := by simp [qSW, mapStick, mapPt]
            rw [heq] at hmem; exact mem_union_right _ hmem
          · have hmem : qNW m ((0, 0), false) ∈ (Q (t + 1)).image (qNW m) := mem_image_of_mem _ horig
            have heq : qNW m ((0, 0), false) = ((-m, m), false) := by simp [qNW, mapStick, mapPt]
            rw [heq] at hmem; exact mem_union_left _ (mem_union_left _ (mem_union_right _ hmem))
          · have hmem : qSE m ((0, 0), false) ∈ (Q (t + 1)).image (qSE m) := mem_image_of_mem _ horig
            have heq : qSE m ((0, 0), false) = ((m, -m), false) := by simp [qSE, mapStick, mapPt]
            rw [heq] at hmem; exact mem_union_left _ (mem_union_right _ hmem)
          · have hmem : qNE m ((0, 0), false) ∈ (Q (t + 1)).image (qNE m) := mem_image_of_mem _ horig
            have heq : qNE m ((0, 0), false) = ((m, m), false) := by simp [qNE, mapStick, mapPt]
            rw [heq] at hmem; exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hmem)))
        · rcases mem_image.mp hvNE with ⟨v0, hv0, rfl⟩
          have hp := (piece_stepFrom_iff (blk := fun _ => False) false false false (m, m) hsubNE hv0).mp ⟨hend, ho, not_false, hexp⟩
          rcases hp with ⟨q, hq, rfl, _, hexp0, hexpOut⟩
          have hqb := hQ.q_bounds t (by omega) v0 hv0 q (mem_insert_of_mem hq)
          have hq2 := hqb.2.2.2.2.2.2 ht_le
          by_cases hqblk : blocked q
          · exfalso
            rcases (h.blocked_pt_occ_in_stage hk hqb.1 (by omega) hqb.2.2.2.2.1 hqblk).1 with ⟨w, hw, hocc⟩
            exact hexpOut w (hsubS hw) (fun h1 => (hd.1 w hw).1 (image_subset_image hqt_sub h1)) hocc
          · have ht0 : t ≠ 0 := by intro h0; subst h0; simp [Q_zero] at hv0
            have hu0 : (q, !v0.2) ∈ Q (t + 1) := by
              rw [hQt1, if_neg ht0]; exact mem_union_right _ (mem_stepFrom_iff.mpr ⟨v0, hv0, hq, rfl, hqblk, hexp0⟩)
            exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hu0))))
        · rcases mem_image.mp hvNW with ⟨v0, hv0, rfl⟩
          have hp := (piece_stepFrom_iff (blk := fun _ => False) false true false (-m, m) hsubNW hv0).mp ⟨hend, ho, not_false, hexp⟩
          rcases hp with ⟨q, hq, rfl, _, hexp0, hexpOut⟩
          have hqb := hQ.q_bounds t (by omega) v0 hv0 q (mem_insert_of_mem hq)
          have hq2 := hqb.2.2.2.2.2.2 ht_le
          by_cases hqblk : blocked q
          · exfalso
            rcases (h.blocked_pt_occ_in_stage hk hqb.1 (by omega) hqb.2.2.2.2.1 hqblk).2.1 with ⟨w, hw, hocc⟩
            exact hexpOut w (hsubS hw) (fun h1 => (hd.1 w hw).2.1 (image_subset_image hqt_sub h1)) hocc
          · have ht0 : t ≠ 0 := by intro h0; subst h0; simp [Q_zero] at hv0
            have hu0 : (q, !v0.2) ∈ Q (t + 1) := by
              rw [hQt1, if_neg ht0]; exact mem_union_right _ (mem_stepFrom_iff.mpr ⟨v0, hv0, hq, rfl, hqblk, hexp0⟩)
            exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hu0)))
        · rcases mem_image.mp hvSE with ⟨v0, hv0, rfl⟩
          have hp := (piece_stepFrom_iff (blk := fun _ => False) false false true (m, -m) hsubSE hv0).mp ⟨hend, ho, not_false, hexp⟩
          rcases hp with ⟨q, hq, rfl, _, hexp0, hexpOut⟩
          have hqb := hQ.q_bounds t (by omega) v0 hv0 q (mem_insert_of_mem hq)
          have hq2 := hqb.2.2.2.2.2.2 ht_le
          by_cases hqblk : blocked q
          · exfalso
            rcases (h.blocked_pt_occ_in_stage hk hqb.1 (by omega) hqb.2.2.2.2.1 hqblk).2.2.1 with ⟨w, hw, hocc⟩
            exact hexpOut w (hsubS hw) (fun h1 => (hd.1 w hw).2.2.1 (image_subset_image hqt_sub h1)) hocc
          · have ht0 : t ≠ 0 := by intro h0; subst h0; simp [Q_zero] at hv0
            have hu0 : (q, !v0.2) ∈ Q (t + 1) := by
              rw [hQt1, if_neg ht0]; exact mem_union_right _ (mem_stepFrom_iff.mpr ⟨v0, hv0, hq, rfl, hqblk, hexp0⟩)
            exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hu0))
        · rcases mem_image.mp hvSW with ⟨v0, hv0, rfl⟩
          have hp := (piece_stepFrom_iff (blk := fun _ => False) false true true (-m, -m) hsubSW hv0).mp ⟨hend, ho, not_false, hexp⟩
          rcases hp with ⟨q, hq, rfl, _, hexp0, hexpOut⟩
          have hqb := hQ.q_bounds t (by omega) v0 hv0 q (mem_insert_of_mem hq)
          have hq2 := hqb.2.2.2.2.2.2 ht_le
          by_cases hqblk : blocked q
          · exfalso
            rcases (h.blocked_pt_occ_in_stage hk hqb.1 (by omega) hqb.2.2.2.2.1 hqblk).2.2.2 with ⟨w, hw, hocc⟩
            exact hexpOut w (hsubS hw) (fun h1 => (hd.1 w hw).2.2.2 (image_subset_image hqt_sub h1)) hocc
          · have ht0 : t ≠ 0 := by intro h0; subst h0; simp [Q_zero] at hv0
            have hu0 : (q, !v0.2) ∈ Q (t + 1) := by
              rw [hQt1, if_neg ht0]; exact mem_union_right _ (mem_stepFrom_iff.mpr ⟨v0, hv0, hq, rfl, hqblk, hexp0⟩)
            exact mem_union_right _ (mem_image_of_mem _ hu0)
    · intro hu
      simp only [mem_union] at hu
      rcases hu with (((huS | huNE) | huNW) | huSE) | huSW
      · exact mem_union_left _ (hsubS huS)
      · rcases mem_image.mp huNE with ⟨u0, hu0, rfl⟩
        by_cases ht0 : t = 0
        · subst ht0
          simp only [Nat.zero_add, Q_one, mem_singleton] at hu0; subst hu0
          apply mem_union_right
          have hst : ((m, m), false) ∈ stepFrom (fun _ => False) (stage (2 ^ k)) := by rw [h.step_stage]; simp [m]
          simpa [S, Q_zero, qNE, mapStick, mapPt] using hst
        · rw [hQt1, if_neg ht0, mem_union] at hu0
          rcases hu0 with hOld | hNew
          · exact mem_union_left _ (hsubNE (mem_image_of_mem _ hOld))
          · apply mem_union_right
            rw [mem_stepFrom_iff] at hNew
            rcases hNew with ⟨v0, hv0, hend, ho, hnb, hexp0⟩
            rw [mem_stepFrom_iff]
            refine ⟨qNE m v0, hsubNE (mem_image_of_mem _ hv0), ?_⟩
            dsimp only [qNE, qNW, qSE, qSW]; rw [piece_stepFrom_iff (blk := fun _ => False) false false false (m, m) hsubNE hv0]
            have hqb := hQ.q_bounds t (by omega) v0 hv0 u0.1 (mem_insert_of_mem hend)
            have hq2 := hqb.2.2.2.2.2.2 ht_le
            refine ⟨u0.1, hend, by rw [← ho], not_false, hexp0, ?_⟩
            intro w hwS hnot hocc
            simp only [S, mem_union] at hwS
            rcases hwS with (((hwSt | hwNE) | hwNW) | hwSE) | hwSW
            · have hne0 := Q_stepFrom_ne_origin (by omega) hv0 hend hexp0
              have := h.s_bounds w hwSt _ hocc
              simp [mapPt] at this
              simp only [blocked] at hnb
              have : u0.1.1 ≠ 0 ∨ u0.1.2 ≠ 0 := by by_contra h0; push Not at h0; exact hne0 (Prod.ext h0.1 h0.2)
              omega
            · exact hnot hwNE
            · have := hoccNW w hwNW _ hocc; simp [mapPt] at this; omega
            · have := hoccSE w hwSE _ hocc; simp [mapPt] at this; omega
            · have := hoccSW w hwSW _ hocc; simp [mapPt] at this; omega
      · rcases mem_image.mp huNW with ⟨u0, hu0, rfl⟩
        by_cases ht0 : t = 0
        · subst ht0
          simp only [Nat.zero_add, Q_one, mem_singleton] at hu0; subst hu0
          apply mem_union_right
          have hst : ((-m, m), false) ∈ stepFrom (fun _ => False) (stage (2 ^ k)) := by rw [h.step_stage]; simp [m]
          simpa [S, Q_zero, qNW, mapStick, mapPt] using hst
        · rw [hQt1, if_neg ht0, mem_union] at hu0
          rcases hu0 with hOld | hNew
          · exact mem_union_left _ (hsubNW (mem_image_of_mem _ hOld))
          · apply mem_union_right
            rw [mem_stepFrom_iff] at hNew
            rcases hNew with ⟨v0, hv0, hend, ho, hnb, hexp0⟩
            rw [mem_stepFrom_iff]
            refine ⟨qNW m v0, hsubNW (mem_image_of_mem _ hv0), ?_⟩
            dsimp only [qNE, qNW, qSE, qSW]; rw [piece_stepFrom_iff (blk := fun _ => False) false true false (-m, m) hsubNW hv0]
            have hqb := hQ.q_bounds t (by omega) v0 hv0 u0.1 (mem_insert_of_mem hend)
            have hq2 := hqb.2.2.2.2.2.2 ht_le
            refine ⟨u0.1, hend, by rw [← ho], not_false, hexp0, ?_⟩
            intro w hwS hnot hocc
            simp only [S, mem_union] at hwS
            rcases hwS with (((hwSt | hwNE) | hwNW) | hwSE) | hwSW
            · have hne0 := Q_stepFrom_ne_origin (by omega) hv0 hend hexp0
              have := h.s_bounds w hwSt _ hocc
              simp [mapPt] at this
              simp only [blocked] at hnb
              have : u0.1.1 ≠ 0 ∨ u0.1.2 ≠ 0 := by by_contra h0; push Not at h0; exact hne0 (Prod.ext h0.1 h0.2)
              omega
            · have := hoccNE w hwNE _ hocc; simp [mapPt] at this; omega
            · exact hnot hwNW
            · have := hoccSE w hwSE _ hocc; simp [mapPt] at this; omega
            · have := hoccSW w hwSW _ hocc; simp [mapPt] at this; omega
      · rcases mem_image.mp huSE with ⟨u0, hu0, rfl⟩
        by_cases ht0 : t = 0
        · subst ht0
          simp only [Nat.zero_add, Q_one, mem_singleton] at hu0; subst hu0
          apply mem_union_right
          have hst : ((m, -m), false) ∈ stepFrom (fun _ => False) (stage (2 ^ k)) := by rw [h.step_stage]; simp [m]
          simpa [S, Q_zero, qSE, mapStick, mapPt] using hst
        · rw [hQt1, if_neg ht0, mem_union] at hu0
          rcases hu0 with hOld | hNew
          · exact mem_union_left _ (hsubSE (mem_image_of_mem _ hOld))
          · apply mem_union_right
            rw [mem_stepFrom_iff] at hNew
            rcases hNew with ⟨v0, hv0, hend, ho, hnb, hexp0⟩
            rw [mem_stepFrom_iff]
            refine ⟨qSE m v0, hsubSE (mem_image_of_mem _ hv0), ?_⟩
            dsimp only [qNE, qNW, qSE, qSW]; rw [piece_stepFrom_iff (blk := fun _ => False) false false true (m, -m) hsubSE hv0]
            have hqb := hQ.q_bounds t (by omega) v0 hv0 u0.1 (mem_insert_of_mem hend)
            have hq2 := hqb.2.2.2.2.2.2 ht_le
            refine ⟨u0.1, hend, by rw [← ho], not_false, hexp0, ?_⟩
            intro w hwS hnot hocc
            simp only [S, mem_union] at hwS
            rcases hwS with (((hwSt | hwNE) | hwNW) | hwSE) | hwSW
            · have hne0 := Q_stepFrom_ne_origin (by omega) hv0 hend hexp0
              have := h.s_bounds w hwSt _ hocc
              simp [mapPt] at this
              simp only [blocked] at hnb
              have : u0.1.1 ≠ 0 ∨ u0.1.2 ≠ 0 := by by_contra h0; push Not at h0; exact hne0 (Prod.ext h0.1 h0.2)
              omega
            · have := hoccNE w hwNE _ hocc; simp [mapPt] at this; omega
            · have := hoccNW w hwNW _ hocc; simp [mapPt] at this; omega
            · exact hnot hwSE
            · have := hoccSW w hwSW _ hocc; simp [mapPt] at this; omega
      · rcases mem_image.mp huSW with ⟨u0, hu0, rfl⟩
        by_cases ht0 : t = 0
        · subst ht0
          simp only [Nat.zero_add, Q_one, mem_singleton] at hu0; subst hu0
          apply mem_union_right
          have hst : ((-m, -m), false) ∈ stepFrom (fun _ => False) (stage (2 ^ k)) := by rw [h.step_stage]; simp [m]
          simpa [S, Q_zero, qSW, mapStick, mapPt] using hst
        · rw [hQt1, if_neg ht0, mem_union] at hu0
          rcases hu0 with hOld | hNew
          · exact mem_union_left _ (hsubSW (mem_image_of_mem _ hOld))
          · apply mem_union_right
            rw [mem_stepFrom_iff] at hNew
            rcases hNew with ⟨v0, hv0, hend, ho, hnb, hexp0⟩
            rw [mem_stepFrom_iff]
            refine ⟨qSW m v0, hsubSW (mem_image_of_mem _ hv0), ?_⟩
            dsimp only [qNE, qNW, qSE, qSW]; rw [piece_stepFrom_iff (blk := fun _ => False) false true true (-m, -m) hsubSW hv0]
            have hqb := hQ.q_bounds t (by omega) v0 hv0 u0.1 (mem_insert_of_mem hend)
            have hq2 := hqb.2.2.2.2.2.2 ht_le
            refine ⟨u0.1, hend, by rw [← ho], not_false, hexp0, ?_⟩
            intro w hwS hnot hocc
            simp only [S, mem_union] at hwS
            rcases hwS with (((hwSt | hwNE) | hwNW) | hwSE) | hwSW
            · have hne0 := Q_stepFrom_ne_origin (by omega) hv0 hend hexp0
              have := h.s_bounds w hwSt _ hocc
              simp [mapPt] at this
              simp only [blocked] at hnb
              have : u0.1.1 ≠ 0 ∨ u0.1.2 ≠ 0 := by by_contra h0; push Not at h0; exact hne0 (Prod.ext h0.1 h0.2)
              omega
            · have := hoccNE w hwNE _ hocc; simp [mapPt] at this; omega
            · have := hoccNW w hwNW _ hocc; simp [mapPt] at this; omega
            · have := hoccSE w hwSE _ hocc; simp [mapPt] at this; omega
            · exact hnot hwSW

/-- Exact decomposition `stage (2^(k+1)) = stage (2^k) ∪ 4 quadrant copies of B k`. -/
lemma StageInv.stage_double {k : ℕ} (hk : 2 ≤ k) (h : StageInv k) :
    stage (2 ^ (k + 1)) =
      stage (2 ^ k) ∪
      (B k).image (qNE (2 ^ (k - 1))) ∪ (B k).image (qNW (2 ^ (k - 1))) ∪
      (B k).image (qSE (2 ^ (k - 1))) ∪ (B k).image (qSW (2 ^ (k - 1))) := by
  have hm := two_le_pow_sub_one hk
  have hn4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  set m : ℤ := (2 : ℤ) ^ (k - 1) with hm_def
  have hQ := QInv_all k hk
  have hd := h.pieces_disjoint hk
  have hB_erase := hQ.B_eq_union_erase hk
  have hprev := h.stage_add_eq hk (2 ^ k - 1) le_rfl
  set S := stage (2 ^ k) ∪ (Q (2 ^ k - 1)).image (qNE m) ∪ (Q (2 ^ k - 1)).image (qNW m) ∪
    (Q (2 ^ k - 1)).image (qSE m) ∪ (Q (2 ^ k - 1)).image (qSW m)
  have hstep : stage (2 ^ (k + 1)) = S ∪ stepFrom (fun _ => False) S := by
    have h1 : 2 ^ (k + 1) = (2 ^ k + (2 ^ k - 1)) + 1 := by rw [pow_succ]; omega
    have hne : 2 ^ k + (2 ^ k - 1) ≠ 0 := by omega
    rw [h1]
    simp only [stage, hne, ↓reduceIte, hprev, next_eq_union_stepFrom]
  rw [hstep]
  have hsubS : stage (2 ^ k) ⊆ S := fun x hx => by simp [S, hx]
  have hsubNE : (Q (2 ^ k - 1)).image (qNE m) ⊆ S := fun x hx => by simp [S, hx]
  have hsubNW : (Q (2 ^ k - 1)).image (qNW m) ⊆ S := fun x hx => by simp [S, hx]
  have hsubSE : (Q (2 ^ k - 1)).image (qSE m) ⊆ S := fun x hx => by simp [S, hx]
  have hsubSW : (Q (2 ^ k - 1)).image (qSW m) ⊆ S := fun x hx => by simp [S, hx]
  have hoccNE : ∀ w ∈ (Q (2 ^ k - 1)).image (qNE m), ∀ p ∈ occupied w,
      1 ≤ p.1 ∧ 0 ≤ p.2 ∧ (p.2 = 0 → p.1 = 2 * m - 1) := by
    intro w hw p hp
    rcases mem_image.mp hw with ⟨w0, hw0, rfl⟩
    rw [qNE, occupied_mapStick, mem_image] at hp
    rcases hp with ⟨q, hq, rfl⟩
    have hb := hQ.q_bounds (2 ^ k - 1) le_rfl w0 hw0 q hq
    simp only [mapPt, Bool.false_eq_true, ↓reduceIte]; omega
  have hoccNW : ∀ w ∈ (Q (2 ^ k - 1)).image (qNW m), ∀ p ∈ occupied w,
      p.1 ≤ -1 ∧ 0 ≤ p.2 ∧ (p.2 = 0 → p.1 = -(2 * m - 1)) := by
    intro w hw p hp
    rcases mem_image.mp hw with ⟨w0, hw0, rfl⟩
    rw [qNW, occupied_mapStick, mem_image] at hp
    rcases hp with ⟨q, hq, rfl⟩
    have hb := hQ.q_bounds (2 ^ k - 1) le_rfl w0 hw0 q hq
    simp only [mapPt, Bool.false_eq_true, ↓reduceIte]; omega
  have hoccSE : ∀ w ∈ (Q (2 ^ k - 1)).image (qSE m), ∀ p ∈ occupied w,
      1 ≤ p.1 ∧ p.2 ≤ 0 ∧ (p.2 = 0 → p.1 = 2 * m - 1) := by
    intro w hw p hp
    rcases mem_image.mp hw with ⟨w0, hw0, rfl⟩
    rw [qSE, occupied_mapStick, mem_image] at hp
    rcases hp with ⟨q, hq, rfl⟩
    have hb := hQ.q_bounds (2 ^ k - 1) le_rfl w0 hw0 q hq
    simp only [mapPt, Bool.false_eq_true, ↓reduceIte]; omega
  have hoccSW : ∀ w ∈ (Q (2 ^ k - 1)).image (qSW m), ∀ p ∈ occupied w,
      p.1 ≤ -1 ∧ p.2 ≤ 0 ∧ (p.2 = 0 → p.1 = -(2 * m - 1)) := by
    intro w hw p hp
    rcases mem_image.mp hw with ⟨w0, hw0, rfl⟩
    rw [qSW, occupied_mapStick, mem_image] at hp
    rcases hp with ⟨q, hq, rfl⟩
    have hb := hQ.q_bounds (2 ^ k - 1) le_rfl w0 hw0 q hq
    simp only [mapPt, Bool.false_eq_true, ↓reduceIte]; omega
  have horig : ((0, 0), false) ∈ Q (2 ^ k - 1) := mem_Q_one_of_pos (by omega)
  ext u
  constructor
  · intro hu
    rcases mem_union.mp hu with huS | huStep
    · simp only [S, mem_union] at huS
      rcases huS with (((h1 | h2) | h3) | h4) | h5
      · simp [h1]
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (image_subset_image hQ.q_sub h2))))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (image_subset_image hQ.q_sub h3)))
      · exact mem_union_left _ (mem_union_right _ (image_subset_image hQ.q_sub h4))
      · exact mem_union_right _ (image_subset_image hQ.q_sub h5)
    · rw [mem_stepFrom_iff] at huStep
      rcases huStep with ⟨v, hv, hend, ho, _, hexp⟩
      simp only [S, mem_union] at hv
      rcases hv with (((hvS | hvNE) | hvNW) | hvSE) | hvSW
      · exfalso
        have huSt : u ∈ stepFrom (fun _ => False) (stage (2 ^ k)) := by
          rw [mem_stepFrom_iff]
          exact ⟨v, hvS, hend, ho, not_false, fun w hw => hexp w (mem_erase.mpr ⟨(mem_erase.mp hw).1, hsubS (mem_erase.mp hw).2⟩)⟩
        rw [h.step_stage] at huSt
        simp only [mem_insert, mem_singleton] at huSt
        rcases huSt with rfl | rfl | rfl | rfl
        · have hne : qSW m ((0, 0), false) ≠ v := fun hEq =>
            (hd.1 v hvS).2.2.2 (hEq ▸ image_subset_image hQ.q_sub (mem_image_of_mem _ horig))
          exact hexp _ (mem_erase.mpr ⟨hne, hsubSW (mem_image_of_mem _ horig)⟩) (by simp [qSW, mapStick, mapPt, occupied, m])
        · have hne : qNW m ((0, 0), false) ≠ v := fun hEq =>
            (hd.1 v hvS).2.1 (hEq ▸ image_subset_image hQ.q_sub (mem_image_of_mem _ horig))
          exact hexp _ (mem_erase.mpr ⟨hne, hsubNW (mem_image_of_mem _ horig)⟩) (by simp [qNW, mapStick, mapPt, occupied, m])
        · have hne : qSE m ((0, 0), false) ≠ v := fun hEq =>
            (hd.1 v hvS).2.2.1 (hEq ▸ image_subset_image hQ.q_sub (mem_image_of_mem _ horig))
          exact hexp _ (mem_erase.mpr ⟨hne, hsubSE (mem_image_of_mem _ horig)⟩) (by simp [qSE, mapStick, mapPt, occupied, m])
        · have hne : qNE m ((0, 0), false) ≠ v := fun hEq =>
            (hd.1 v hvS).1 (hEq ▸ image_subset_image hQ.q_sub (mem_image_of_mem _ horig))
          exact hexp _ (mem_erase.mpr ⟨hne, hsubNE (mem_image_of_mem _ horig)⟩) (by simp [qNE, mapStick, mapPt, occupied, m])
      · rcases mem_image.mp hvNE with ⟨v0, hv0, rfl⟩
        have hp := (piece_stepFrom_iff (blk := fun _ => False) false false false (m, m) hsubNE hv0).mp ⟨hend, ho, not_false, hexp⟩
        rcases hp with ⟨q, hq, rfl, _, hexp0, hexpOut⟩
        have hqb := hQ.q_bounds (2 ^ k - 1) le_rfl v0 hv0 q (mem_insert_of_mem hq)
        by_cases hqblk : blocked q
        · exfalso
          have hq2 : -(m - 1) ≤ q.2 := by simp only [blocked] at hqblk; omega
          rcases (h.blocked_pt_occ_in_stage hk hqb.1 (by omega) hqb.2.2.2.2.1 hqblk).1 with ⟨w, hw, hocc⟩
          exact hexpOut w (hsubS hw) (fun h1 => (hd.1 w hw).1 (image_subset_image hQ.q_sub h1)) hocc
        · have hne : (q, !v0.2) ≠ ((m - 1, -m), true) := by
            intro hEq
            have hqeq : q = (m - 1, -m) := congrArg Prod.fst hEq
            rcases hQ.occ_extra_point hk with ⟨w0, hw0, hocc⟩
            have hocc' : mapPt false false false (m, m) q ∈ occupied (qSE m w0) := by
              rw [hqeq, qSE, occupied_mapStick, mem_image]
              exact ⟨(m - 1, -m), hocc, by simp [mapPt, m]; try omega⟩
            exact hexpOut (qSE m w0) (hsubSE (mem_image_of_mem _ hw0))
              (fun h1 => (hd.2.1 _ (image_subset_image hQ.q_sub h1)).2.1 (image_subset_image hQ.q_sub (mem_image_of_mem _ hw0))) hocc'
          have hu0 : (q, !v0.2) ∈ B k := by
            rw [hB_erase]; exact mem_union_right _ (mem_erase.mpr ⟨hne, mem_stepFrom_iff.mpr ⟨v0, hv0, hq, rfl, hqblk, hexp0⟩⟩)
          exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hu0))))
      · rcases mem_image.mp hvNW with ⟨v0, hv0, rfl⟩
        have hp := (piece_stepFrom_iff (blk := fun _ => False) false true false (-m, m) hsubNW hv0).mp ⟨hend, ho, not_false, hexp⟩
        rcases hp with ⟨q, hq, rfl, _, hexp0, hexpOut⟩
        have hqb := hQ.q_bounds (2 ^ k - 1) le_rfl v0 hv0 q (mem_insert_of_mem hq)
        by_cases hqblk : blocked q
        · exfalso
          have hq2 : -(m - 1) ≤ q.2 := by simp only [blocked] at hqblk; omega
          rcases (h.blocked_pt_occ_in_stage hk hqb.1 (by omega) hqb.2.2.2.2.1 hqblk).2.1 with ⟨w, hw, hocc⟩
          exact hexpOut w (hsubS hw) (fun h1 => (hd.1 w hw).2.1 (image_subset_image hQ.q_sub h1)) hocc
        · have hne : (q, !v0.2) ≠ ((m - 1, -m), true) := by
            intro hEq
            have hqeq : q = (m - 1, -m) := congrArg Prod.fst hEq
            rcases hQ.occ_extra_point hk with ⟨w0, hw0, hocc⟩
            have hocc' : mapPt false true false (-m, m) q ∈ occupied (qSW m w0) := by
              rw [hqeq, qSW, occupied_mapStick, mem_image]
              exact ⟨(m - 1, -m), hocc, by simp [mapPt, m]; try omega⟩
            exact hexpOut (qSW m w0) (hsubSW (mem_image_of_mem _ hw0))
              (fun h1 => (hd.2.2.1 _ (image_subset_image hQ.q_sub h1)).2 (image_subset_image hQ.q_sub (mem_image_of_mem _ hw0))) hocc'
          have hu0 : (q, !v0.2) ∈ B k := by
            rw [hB_erase]; exact mem_union_right _ (mem_erase.mpr ⟨hne, mem_stepFrom_iff.mpr ⟨v0, hv0, hq, rfl, hqblk, hexp0⟩⟩)
          exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hu0)))
      · rcases mem_image.mp hvSE with ⟨v0, hv0, rfl⟩
        have hp := (piece_stepFrom_iff (blk := fun _ => False) false false true (m, -m) hsubSE hv0).mp ⟨hend, ho, not_false, hexp⟩
        rcases hp with ⟨q, hq, rfl, _, hexp0, hexpOut⟩
        have hqb := hQ.q_bounds (2 ^ k - 1) le_rfl v0 hv0 q (mem_insert_of_mem hq)
        by_cases hqblk : blocked q
        · exfalso
          have hq2 : -(m - 1) ≤ q.2 := by simp only [blocked] at hqblk; omega
          rcases (h.blocked_pt_occ_in_stage hk hqb.1 (by omega) hqb.2.2.2.2.1 hqblk).2.2.1 with ⟨w, hw, hocc⟩
          exact hexpOut w (hsubS hw) (fun h1 => (hd.1 w hw).2.2.1 (image_subset_image hQ.q_sub h1)) hocc
        · have hne : (q, !v0.2) ≠ ((m - 1, -m), true) := by
            intro hEq
            have hqeq : q = (m - 1, -m) := congrArg Prod.fst hEq
            rcases hQ.occ_extra_point hk with ⟨w0, hw0, hocc⟩
            have hocc' : mapPt false false true (m, -m) q ∈ occupied (qNE m w0) := by
              rw [hqeq, qNE, occupied_mapStick, mem_image]
              exact ⟨(m - 1, -m), hocc, by simp [mapPt, m]; try omega⟩
            exact hexpOut (qNE m w0) (hsubNE (mem_image_of_mem _ hw0))
              (fun h1 => (hd.2.1 _ (image_subset_image hQ.q_sub (mem_image_of_mem _ hw0))).2.1 (image_subset_image hQ.q_sub h1)) hocc'
          have hu0 : (q, !v0.2) ∈ B k := by
            rw [hB_erase]; exact mem_union_right _ (mem_erase.mpr ⟨hne, mem_stepFrom_iff.mpr ⟨v0, hv0, hq, rfl, hqblk, hexp0⟩⟩)
          exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hu0))
      · rcases mem_image.mp hvSW with ⟨v0, hv0, rfl⟩
        have hp := (piece_stepFrom_iff (blk := fun _ => False) false true true (-m, -m) hsubSW hv0).mp ⟨hend, ho, not_false, hexp⟩
        rcases hp with ⟨q, hq, rfl, _, hexp0, hexpOut⟩
        have hqb := hQ.q_bounds (2 ^ k - 1) le_rfl v0 hv0 q (mem_insert_of_mem hq)
        by_cases hqblk : blocked q
        · exfalso
          have hq2 : -(m - 1) ≤ q.2 := by simp only [blocked] at hqblk; omega
          rcases (h.blocked_pt_occ_in_stage hk hqb.1 (by omega) hqb.2.2.2.2.1 hqblk).2.2.2 with ⟨w, hw, hocc⟩
          exact hexpOut w (hsubS hw) (fun h1 => (hd.1 w hw).2.2.2 (image_subset_image hQ.q_sub h1)) hocc
        · have hne : (q, !v0.2) ≠ ((m - 1, -m), true) := by
            intro hEq
            have hqeq : q = (m - 1, -m) := congrArg Prod.fst hEq
            rcases hQ.occ_extra_point hk with ⟨w0, hw0, hocc⟩
            have hocc' : mapPt false true true (-m, -m) q ∈ occupied (qNW m w0) := by
              rw [hqeq, qNW, occupied_mapStick, mem_image]
              exact ⟨(m - 1, -m), hocc, by simp [mapPt, m]; try omega⟩
            exact hexpOut (qNW m w0) (hsubNW (mem_image_of_mem _ hw0))
              (fun h1 => (hd.2.2.1 _ (image_subset_image hQ.q_sub (mem_image_of_mem _ hw0))).2 (image_subset_image hQ.q_sub h1)) hocc'
          have hu0 : (q, !v0.2) ∈ B k := by
            rw [hB_erase]; exact mem_union_right _ (mem_erase.mpr ⟨hne, mem_stepFrom_iff.mpr ⟨v0, hv0, hq, rfl, hqblk, hexp0⟩⟩)
          exact mem_union_right _ (mem_image_of_mem _ hu0)
  · intro hu
    simp only [mem_union] at hu
    rcases hu with (((huS | huNE) | huNW) | huSE) | huSW
    · exact mem_union_left _ (hsubS huS)
    · rcases mem_image.mp huNE with ⟨u0, hu0, rfl⟩
      rw [hB_erase, mem_union] at hu0
      rcases hu0 with hOld | hNew
      · exact mem_union_left _ (hsubNE (mem_image_of_mem _ hOld))
      · apply mem_union_right
        have hne := (mem_erase.mp hNew).1
        have hst := (mem_erase.mp hNew).2
        rw [mem_stepFrom_iff] at hst
        rcases hst with ⟨v0, hv0, hend, ho, hnb, hexp0⟩
        rw [mem_stepFrom_iff]
        refine ⟨qNE m v0, hsubNE (mem_image_of_mem _ hv0), ?_⟩
        dsimp only [qNE, qNW, qSE, qSW]; rw [piece_stepFrom_iff (blk := fun _ => False) false false false (m, m) hsubNE hv0]
        have hqb := hQ.q_bounds (2 ^ k - 1) le_rfl v0 hv0 u0.1 (mem_insert_of_mem hend)
        have hqy_ne : u0.1.2 ≠ -m := hQ.stepFrom_y_ne_neg_m hk hv0 hend ho hne
        refine ⟨u0.1, hend, by rw [← ho], not_false, hexp0, ?_⟩
        intro w hwS hnot hocc
        simp only [S, mem_union] at hwS
        rcases hwS with (((hwSt | hwNE) | hwNW) | hwSE) | hwSW
        · have hne0 := Q_stepFrom_ne_origin (by omega) hv0 hend hexp0; have := h.s_bounds w hwSt _ hocc; simp [mapPt] at this; simp only [blocked] at hnb; have : u0.1.1 ≠ 0 ∨ u0.1.2 ≠ 0 := by { by_contra h0; push Not at h0; exact hne0 (Prod.ext h0.1 h0.2) }; omega
        · exact hnot hwNE
        · have := hoccNW w hwNW _ hocc; simp [mapPt] at this; omega
        · have := hoccSE w hwSE _ hocc; simp [mapPt] at this; omega
        · have := hoccSW w hwSW _ hocc; simp [mapPt] at this; omega
    · rcases mem_image.mp huNW with ⟨u0, hu0, rfl⟩
      rw [hB_erase, mem_union] at hu0
      rcases hu0 with hOld | hNew
      · exact mem_union_left _ (hsubNW (mem_image_of_mem _ hOld))
      · apply mem_union_right
        have hne := (mem_erase.mp hNew).1
        have hst := (mem_erase.mp hNew).2
        rw [mem_stepFrom_iff] at hst
        rcases hst with ⟨v0, hv0, hend, ho, hnb, hexp0⟩
        rw [mem_stepFrom_iff]
        refine ⟨qNW m v0, hsubNW (mem_image_of_mem _ hv0), ?_⟩
        dsimp only [qNE, qNW, qSE, qSW]; rw [piece_stepFrom_iff (blk := fun _ => False) false true false (-m, m) hsubNW hv0]
        have hqb := hQ.q_bounds (2 ^ k - 1) le_rfl v0 hv0 u0.1 (mem_insert_of_mem hend)
        have hqy_ne : u0.1.2 ≠ -m := hQ.stepFrom_y_ne_neg_m hk hv0 hend ho hne
        refine ⟨u0.1, hend, by rw [← ho], not_false, hexp0, ?_⟩
        intro w hwS hnot hocc
        simp only [S, mem_union] at hwS
        rcases hwS with (((hwSt | hwNE) | hwNW) | hwSE) | hwSW
        · have hne0 := Q_stepFrom_ne_origin (by omega) hv0 hend hexp0; have := h.s_bounds w hwSt _ hocc; simp [mapPt] at this; simp only [blocked] at hnb; have : u0.1.1 ≠ 0 ∨ u0.1.2 ≠ 0 := by { by_contra h0; push Not at h0; exact hne0 (Prod.ext h0.1 h0.2) }; omega
        · have := hoccNE w hwNE _ hocc; simp [mapPt] at this; omega
        · exact hnot hwNW
        · have := hoccSE w hwSE _ hocc; simp [mapPt] at this; omega
        · have := hoccSW w hwSW _ hocc; simp [mapPt] at this; omega
    · rcases mem_image.mp huSE with ⟨u0, hu0, rfl⟩
      rw [hB_erase, mem_union] at hu0
      rcases hu0 with hOld | hNew
      · exact mem_union_left _ (hsubSE (mem_image_of_mem _ hOld))
      · apply mem_union_right
        have hne := (mem_erase.mp hNew).1
        have hst := (mem_erase.mp hNew).2
        rw [mem_stepFrom_iff] at hst
        rcases hst with ⟨v0, hv0, hend, ho, hnb, hexp0⟩
        rw [mem_stepFrom_iff]
        refine ⟨qSE m v0, hsubSE (mem_image_of_mem _ hv0), ?_⟩
        dsimp only [qNE, qNW, qSE, qSW]; rw [piece_stepFrom_iff (blk := fun _ => False) false false true (m, -m) hsubSE hv0]
        have hqb := hQ.q_bounds (2 ^ k - 1) le_rfl v0 hv0 u0.1 (mem_insert_of_mem hend)
        have hqy_ne : u0.1.2 ≠ -m := hQ.stepFrom_y_ne_neg_m hk hv0 hend ho hne
        refine ⟨u0.1, hend, by rw [← ho], not_false, hexp0, ?_⟩
        intro w hwS hnot hocc
        simp only [S, mem_union] at hwS
        rcases hwS with (((hwSt | hwNE) | hwNW) | hwSE) | hwSW
        · have hne0 := Q_stepFrom_ne_origin (by omega) hv0 hend hexp0; have := h.s_bounds w hwSt _ hocc; simp [mapPt] at this; simp only [blocked] at hnb; have : u0.1.1 ≠ 0 ∨ u0.1.2 ≠ 0 := by { by_contra h0; push Not at h0; exact hne0 (Prod.ext h0.1 h0.2) }; omega
        · have := hoccNE w hwNE _ hocc; simp [mapPt] at this; omega
        · have := hoccNW w hwNW _ hocc; simp [mapPt] at this; omega
        · exact hnot hwSE
        · have := hoccSW w hwSW _ hocc; simp [mapPt] at this; omega
    · rcases mem_image.mp huSW with ⟨u0, hu0, rfl⟩
      rw [hB_erase, mem_union] at hu0
      rcases hu0 with hOld | hNew
      · exact mem_union_left _ (hsubSW (mem_image_of_mem _ hOld))
      · apply mem_union_right
        have hne := (mem_erase.mp hNew).1
        have hst := (mem_erase.mp hNew).2
        rw [mem_stepFrom_iff] at hst
        rcases hst with ⟨v0, hv0, hend, ho, hnb, hexp0⟩
        rw [mem_stepFrom_iff]
        refine ⟨qSW m v0, hsubSW (mem_image_of_mem _ hv0), ?_⟩
        dsimp only [qNE, qNW, qSE, qSW]; rw [piece_stepFrom_iff (blk := fun _ => False) false true true (-m, -m) hsubSW hv0]
        have hqb := hQ.q_bounds (2 ^ k - 1) le_rfl v0 hv0 u0.1 (mem_insert_of_mem hend)
        have hqy_ne : u0.1.2 ≠ -m := hQ.stepFrom_y_ne_neg_m hk hv0 hend ho hne
        refine ⟨u0.1, hend, by rw [← ho], not_false, hexp0, ?_⟩
        intro w hwS hnot hocc
        simp only [S, mem_union] at hwS
        rcases hwS with (((hwSt | hwNE) | hwNW) | hwSE) | hwSW
        · have hne0 := Q_stepFrom_ne_origin (by omega) hv0 hend hexp0; have := h.s_bounds w hwSt _ hocc; simp [mapPt] at this; simp only [blocked] at hnb; have : u0.1.1 ≠ 0 ∨ u0.1.2 ≠ 0 := by { by_contra h0; push Not at h0; exact hne0 (Prod.ext h0.1 h0.2) }; omega
        · have := hoccNE w hwNE _ hocc; simp [mapPt] at this; omega
        · have := hoccNW w hwNW _ hocc; simp [mapPt] at this; omega
        · have := hoccSE w hwSE _ hocc; simp [mapPt] at this; omega
        · exact hnot hwSW

lemma StageInv_two : StageInv 2 := by
  have hstep : stepFrom (fun _ => False) (stage 4) =
      {((-2, -2), false), ((-2, 2), false), ((2, -2), false), ((2, 2), false)} := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, by simpa using hstep⟩
  · have hb : ∀ u ∈ stage 4, ∀ p ∈ occupied u,
        (-2 : ℤ) ≤ p.1 ∧ p.1 ≤ 2 ∧ (-2 : ℤ) ≤ p.2 ∧ p.2 ≤ 2 ∧
        (p.1 = -2 → p.2 = -2 ∨ p.2 = 2) ∧ (p.1 = 2 → p.2 = -2 ∨ p.2 = 2) := by decide
    simpa using hb
  · intro x hx1 hx2
    have hw : ((-2, 2), true) ∈ walls (stage 4) ∧ ((-1, 2), true) ∈ walls (stage 4) ∧
        ((0, 2), true) ∈ walls (stage 4) ∧ ((1, 2), true) ∈ walls (stage 4) := by decide
    have hx : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 := by norm_num at hx1 hx2; omega
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> tauto
  · intro x hx1 hx2
    have hw : ((-2, -2), true) ∈ walls (stage 4) ∧ ((-1, -2), true) ∈ walls (stage 4) ∧
        ((0, -2), true) ∈ walls (stage 4) ∧ ((1, -2), true) ∈ walls (stage 4) := by decide
    have hx : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 := by norm_num at hx1 hx2; omega
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> tauto
  · intro y hy1 hy2
    have hw : ((1, -2), false) ∈ walls (stage 4) ∧ ((1, -1), false) ∈ walls (stage 4) ∧
        ((1, 0), false) ∈ walls (stage 4) ∧ ((1, 1), false) ∈ walls (stage 4) := by decide
    have hy : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 := by norm_num at hy1 hy2; omega
    rcases hy with rfl | rfl | rfl | rfl <;> norm_num <;> tauto
  · intro y hy1 hy2
    have hw : ((-1, -2), false) ∈ walls (stage 4) ∧ ((-1, -1), false) ∈ walls (stage 4) ∧
        ((-1, 0), false) ∈ walls (stage 4) ∧ ((-1, 1), false) ∈ walls (stage 4) := by decide
    have hy : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 := by norm_num at hy1 hy2; omega
    rcases hy with rfl | rfl | rfl | rfl <;> norm_num <;> tauto

lemma StageInv_succ {k : ℕ} (hk : 2 ≤ k) (h : StageInv k) : StageInv (k + 1) := by
  have hm := two_le_pow_sub_one hk
  have h2m : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := pow_succ_eq_two_mul_int (by omega)
  set m : ℤ := (2 : ℤ) ^ (k - 1) with hm_def
  have h2m1 : (2 : ℤ) ^ (k + 1 - 1) = 2 * m := by rw [Nat.add_sub_cancel]; exact h2m
  have hQ := QInv_all k hk
  have hdbl := h.stage_double hk
  have hd := h.pieces_disjoint hk
  have hsubSt : stage (2 ^ k) ⊆ stage (2 ^ (k + 1)) := by rw [hdbl]; intro x hx; simp [hx, m]
  have hsubNE : (B k).image (qNE m) ⊆ stage (2 ^ (k + 1)) := by rw [hdbl]; intro x hx; simp [hx, m]
  have hsubNW : (B k).image (qNW m) ⊆ stage (2 ^ (k + 1)) := by rw [hdbl]; intro x hx; simp [hx, m]
  have hsubSE : (B k).image (qSE m) ⊆ stage (2 ^ (k + 1)) := by rw [hdbl]; intro x hx; simp [hx, m]
  have hsubSW : (B k).image (qSW m) ⊆ stage (2 ^ (k + 1)) := by rw [hdbl]; intro x hx; simp [hx, m]
  have hW_NE : ((walls (B k)).image (mapWall false false false (m, m))) ⊆ walls (stage (2 ^ (k + 1))) := by
    rw [← walls_image_mapStick]; intro w hw; simp only [walls, mem_biUnion] at hw ⊢
    rcases hw with ⟨u, hu, hwu⟩; exact ⟨u, hsubNE hu, hwu⟩
  have hW_NW : ((walls (B k)).image (mapWall false true false (-m, m))) ⊆ walls (stage (2 ^ (k + 1))) := by
    rw [← walls_image_mapStick]; intro w hw; simp only [walls, mem_biUnion] at hw ⊢
    rcases hw with ⟨u, hu, hwu⟩; exact ⟨u, hsubNW hu, hwu⟩
  have hW_SE : ((walls (B k)).image (mapWall false false true (m, -m))) ⊆ walls (stage (2 ^ (k + 1))) := by
    rw [← walls_image_mapStick]; intro w hw; simp only [walls, mem_biUnion] at hw ⊢
    rcases hw with ⟨u, hu, hwu⟩; exact ⟨u, hsubSE hu, hwu⟩
  have hW_SW : ((walls (B k)).image (mapWall false true true (-m, -m))) ⊆ walls (stage (2 ^ (k + 1))) := by
    rw [← walls_image_mapStick]; intro w hw; simp only [walls, mem_biUnion] at hw ⊢
    rcases hw with ⟨u, hu, hwu⟩; exact ⟨u, hsubSW hu, hwu⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- s_bounds
    intro u hu p hp
    simp only [Nat.add_sub_cancel]
    rw [hdbl] at hu
    simp only [mem_union, mem_image] at hu
    rcases hu with (((huS | ⟨u0, hu0, rfl⟩) | ⟨u0, hu0, rfl⟩) | ⟨u0, hu0, rfl⟩) | ⟨u0, hu0, rfl⟩
    · have hb := h.s_bounds u huS p hp; omega
    · rw [qNE, occupied_mapStick, mem_image] at hp; rcases hp with ⟨q, hq, rfl⟩
      have hb := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte]; omega
    · rw [qNW, occupied_mapStick, mem_image] at hp; rcases hp with ⟨q, hq, rfl⟩
      have hb := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte]; omega
    · rw [qSE, occupied_mapStick, mem_image] at hp; rcases hp with ⟨q, hq, rfl⟩
      have hb := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte]; omega
    · rw [qSW, occupied_mapStick, mem_image] at hp; rcases hp with ⟨q, hq, rfl⟩
      have hb := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte]; omega
  · -- wall_top
    intro x hx1 hx2; simp only [Nat.add_sub_cancel] at hx1 hx2 ⊢
    by_cases hx0 : 0 ≤ x
    · have := hW_NE (mem_image_of_mem _ (hQ.wall_top (x - m) (by omega) (by omega)))
      convert this using 1; simp [mapWall, mapPt]; omega
    · have := hW_NW (mem_image_of_mem _ (hQ.wall_top (-m - x - 1) (by omega) (by omega)))
      convert this using 1; simp [mapWall, mapPt]; omega
  · -- wall_bot
    intro x hx1 hx2; simp only [Nat.add_sub_cancel] at hx1 hx2 ⊢
    by_cases hx0 : 0 ≤ x
    · have := hW_SE (mem_image_of_mem _ (hQ.wall_top (x - m) (by omega) (by omega)))
      convert this using 1; simp [mapWall, mapPt]; omega
    · have := hW_SW (mem_image_of_mem _ (hQ.wall_top (-m - x - 1) (by omega) (by omega)))
      convert this using 1; simp [mapWall, mapPt]; omega
  · -- wall_right
    intro y hy1 hy2; simp only [Nat.add_sub_cancel] at hy1 hy2 ⊢
    by_cases hy0 : 0 ≤ y
    · have := hW_NE (mem_image_of_mem _ (hQ.wall_right (y - m) (by omega) (by omega)))
      convert this using 1; simp [mapWall, mapPt]; omega
    · have := hW_SE (mem_image_of_mem _ (hQ.wall_right (-m - y - 1) (by omega) (by omega)))
      convert this using 1; simp [mapWall, mapPt]; omega
  · -- wall_left
    intro y hy1 hy2; simp only [Nat.add_sub_cancel] at hy1 hy2 ⊢
    by_cases hy0 : 0 ≤ y
    · have := hW_NW (mem_image_of_mem _ (hQ.wall_right (y - m) (by omega) (by omega)))
      convert this using 1; simp [mapWall, mapPt]; omega
    · have := hW_SW (mem_image_of_mem _ (hQ.wall_right (-m - y - 1) (by omega) (by omega)))
      convert this using 1; simp [mapWall, mapPt]; omega
  · -- step_stage
    simp only [Nat.add_sub_cancel, h2m]
    have horigB : ((0, 0), false) ∈ B k := mem_B_origin (by omega)
    have hocc_top_m := hQ.occ_top hk (x := -m) (by omega) (by omega)
    have hocc_bot_m := hQ.occ_right hk (y := -m) (by omega) (by omega)
    ext u
    constructor
    · intro hu
      rw [mem_stepFrom_iff] at hu
      rcases hu with ⟨v, hv, hend, ho, _, hexp⟩
      rw [hdbl] at hv
      simp only [mem_union] at hv
      rcases hv with (((hvSt | hvNE) | hvNW) | hvSE) | hvSW
      · exfalso
        have huSt : u ∈ stepFrom (fun _ => False) (stage (2 ^ k)) := by
          rw [mem_stepFrom_iff]
          exact ⟨v, hvSt, hend, ho, not_false, fun w hw => hexp w (mem_erase.mpr ⟨(mem_erase.mp hw).1, hsubSt (mem_erase.mp hw).2⟩)⟩
        rw [h.step_stage] at huSt
        simp only [mem_insert, mem_singleton] at huSt
        rcases huSt with rfl | rfl | rfl | rfl
        · exact hexp _ (mem_erase.mpr ⟨fun hEq => (hd.1 v hvSt).2.2.2 (hEq ▸ mem_image_of_mem _ horigB), hsubSW (mem_image_of_mem _ horigB)⟩) (by simp [qSW, mapStick, mapPt, occupied, m])
        · exact hexp _ (mem_erase.mpr ⟨fun hEq => (hd.1 v hvSt).2.1 (hEq ▸ mem_image_of_mem _ horigB), hsubNW (mem_image_of_mem _ horigB)⟩) (by simp [qNW, mapStick, mapPt, occupied, m])
        · exact hexp _ (mem_erase.mpr ⟨fun hEq => (hd.1 v hvSt).2.2.1 (hEq ▸ mem_image_of_mem _ horigB), hsubSE (mem_image_of_mem _ horigB)⟩) (by simp [qSE, mapStick, mapPt, occupied, m])
        · exact hexp _ (mem_erase.mpr ⟨fun hEq => (hd.1 v hvSt).1 (hEq ▸ mem_image_of_mem _ horigB), hsubNE (mem_image_of_mem _ horigB)⟩) (by simp [qNE, mapStick, mapPt, occupied, m])
      · rcases mem_image.mp hvNE with ⟨v0, hv0, rfl⟩
        have hp := (piece_stepFrom_iff (blk := fun _ => False) false false false (m, m) hsubNE hv0).mp ⟨hend, ho, not_false, hexp⟩
        rcases hp with ⟨q, hq, rfl, _, hexp0, hexpOut⟩
        have hqb := hQ.b_bounds v0 hv0 q (mem_insert_of_mem hq)
        by_cases hqblk : blocked q
        · exfalso
          have hq1 : -(m - 1) ≤ q.1 := by simp only [blocked] at hqblk; omega
          have hq2 : -(m - 1) ≤ q.2 := by simp only [blocked] at hqblk; omega
          rcases (h.blocked_pt_occ_in_stage hk (by omega) (by omega) hqb.2.2.2.2.1 hqblk).1 with ⟨w, hw, hocc⟩
          exact hexpOut w (hsubSt hw) (hd.1 w hw).1 hocc
        · have hu0 : (q, !v0.2) ∈ stepFrom blocked (B k) := mem_stepFrom_iff.mpr ⟨v0, hv0, hq, rfl, hqblk, hexp0⟩
          rw [hQ.step_B] at hu0; simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hu0
          rcases hu0 with ⟨rfl, ho'⟩ | ⟨rfl, ho'⟩ | ⟨rfl, ho'⟩
          · exfalso; rcases hocc_top_m with ⟨w0, hw0, hocc⟩
            exact hexpOut (qNW m w0) (hsubNW (mem_image_of_mem _ hw0)) (fun h1 => (hd.2.1 _ h1).1 (mem_image_of_mem _ hw0))
              (by rw [qNW, occupied_mapStick, mem_image]; exact ⟨(-m, m), hocc, by simp [mapPt, m]; try omega⟩)
          · simp [qNE, mapStick, mapPt, ho', m] <;> omega
          · exfalso; rcases hocc_bot_m with ⟨w0, hw0, hocc⟩
            exact hexpOut (qSE m w0) (hsubSE (mem_image_of_mem _ hw0)) (fun h1 => (hd.2.1 _ h1).2.1 (mem_image_of_mem _ hw0))
              (by rw [qSE, occupied_mapStick, mem_image]; exact ⟨(m - 1, -m), hocc, by simp [mapPt, m]; try omega⟩)
      · rcases mem_image.mp hvNW with ⟨v0, hv0, rfl⟩
        have hp := (piece_stepFrom_iff (blk := fun _ => False) false true false (-m, m) hsubNW hv0).mp ⟨hend, ho, not_false, hexp⟩
        rcases hp with ⟨q, hq, rfl, _, hexp0, hexpOut⟩
        have hqb := hQ.b_bounds v0 hv0 q (mem_insert_of_mem hq)
        by_cases hqblk : blocked q
        · exfalso
          have hq1 : -(m - 1) ≤ q.1 := by simp only [blocked] at hqblk; omega
          have hq2 : -(m - 1) ≤ q.2 := by simp only [blocked] at hqblk; omega
          rcases (h.blocked_pt_occ_in_stage hk (by omega) (by omega) hqb.2.2.2.2.1 hqblk).2.1 with ⟨w, hw, hocc⟩
          exact hexpOut w (hsubSt hw) (hd.1 w hw).2.1 hocc
        · have hu0 : (q, !v0.2) ∈ stepFrom blocked (B k) := mem_stepFrom_iff.mpr ⟨v0, hv0, hq, rfl, hqblk, hexp0⟩
          rw [hQ.step_B] at hu0; simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hu0
          rcases hu0 with ⟨rfl, ho'⟩ | ⟨rfl, ho'⟩ | ⟨rfl, ho'⟩
          · exfalso; rcases hocc_top_m with ⟨w0, hw0, hocc⟩
            exact hexpOut (qNE m w0) (hsubNE (mem_image_of_mem _ hw0)) (hd.2.1 _ (mem_image_of_mem _ hw0)).1
              (by rw [qNE, occupied_mapStick, mem_image]; exact ⟨(-m, m), hocc, by simp [mapPt, m]; try omega⟩)
          · simp [qNW, mapStick, mapPt, ho', m] <;> omega
          · exfalso; rcases hocc_bot_m with ⟨w0, hw0, hocc⟩
            exact hexpOut (qSW m w0) (hsubSW (mem_image_of_mem _ hw0)) (fun h1 => (hd.2.2.1 _ h1).2 (mem_image_of_mem _ hw0))
              (by rw [qSW, occupied_mapStick, mem_image]; exact ⟨(m - 1, -m), hocc, by simp [mapPt, m]; try omega⟩)
      · rcases mem_image.mp hvSE with ⟨v0, hv0, rfl⟩
        have hp := (piece_stepFrom_iff (blk := fun _ => False) false false true (m, -m) hsubSE hv0).mp ⟨hend, ho, not_false, hexp⟩
        rcases hp with ⟨q, hq, rfl, _, hexp0, hexpOut⟩
        have hqb := hQ.b_bounds v0 hv0 q (mem_insert_of_mem hq)
        by_cases hqblk : blocked q
        · exfalso
          have hq1 : -(m - 1) ≤ q.1 := by simp only [blocked] at hqblk; omega
          have hq2 : -(m - 1) ≤ q.2 := by simp only [blocked] at hqblk; omega
          rcases (h.blocked_pt_occ_in_stage hk (by omega) (by omega) hqb.2.2.2.2.1 hqblk).2.2.1 with ⟨w, hw, hocc⟩
          exact hexpOut w (hsubSt hw) (hd.1 w hw).2.2.1 hocc
        · have hu0 : (q, !v0.2) ∈ stepFrom blocked (B k) := mem_stepFrom_iff.mpr ⟨v0, hv0, hq, rfl, hqblk, hexp0⟩
          rw [hQ.step_B] at hu0; simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hu0
          rcases hu0 with ⟨rfl, ho'⟩ | ⟨rfl, ho'⟩ | ⟨rfl, ho'⟩
          · exfalso; rcases hocc_top_m with ⟨w0, hw0, hocc⟩
            exact hexpOut (qSW m w0) (hsubSW (mem_image_of_mem _ hw0)) (fun h1 => hd.2.2.2 _ h1 (mem_image_of_mem _ hw0))
              (by rw [qSW, occupied_mapStick, mem_image]; exact ⟨(-m, m), hocc, by simp [mapPt, m]; try omega⟩)
          · simp [qSE, mapStick, mapPt, ho', m] <;> omega
          · exfalso; rcases hocc_bot_m with ⟨w0, hw0, hocc⟩
            exact hexpOut (qNE m w0) (hsubNE (mem_image_of_mem _ hw0)) (hd.2.1 _ (mem_image_of_mem _ hw0)).2.1
              (by rw [qNE, occupied_mapStick, mem_image]; exact ⟨(m - 1, -m), hocc, by simp [mapPt, m]; try omega⟩)
      · rcases mem_image.mp hvSW with ⟨v0, hv0, rfl⟩
        have hp := (piece_stepFrom_iff (blk := fun _ => False) false true true (-m, -m) hsubSW hv0).mp ⟨hend, ho, not_false, hexp⟩
        rcases hp with ⟨q, hq, rfl, _, hexp0, hexpOut⟩
        have hqb := hQ.b_bounds v0 hv0 q (mem_insert_of_mem hq)
        by_cases hqblk : blocked q
        · exfalso
          have hq1 : -(m - 1) ≤ q.1 := by simp only [blocked] at hqblk; omega
          have hq2 : -(m - 1) ≤ q.2 := by simp only [blocked] at hqblk; omega
          rcases (h.blocked_pt_occ_in_stage hk (by omega) (by omega) hqb.2.2.2.2.1 hqblk).2.2.2 with ⟨w, hw, hocc⟩
          exact hexpOut w (hsubSt hw) (hd.1 w hw).2.2.2 hocc
        · have hu0 : (q, !v0.2) ∈ stepFrom blocked (B k) := mem_stepFrom_iff.mpr ⟨v0, hv0, hq, rfl, hqblk, hexp0⟩
          rw [hQ.step_B] at hu0; simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hu0
          rcases hu0 with ⟨rfl, ho'⟩ | ⟨rfl, ho'⟩ | ⟨rfl, ho'⟩
          · exfalso; rcases hocc_top_m with ⟨w0, hw0, hocc⟩
            exact hexpOut (qSE m w0) (hsubSE (mem_image_of_mem _ hw0)) (hd.2.2.2 _ (mem_image_of_mem _ hw0))
              (by rw [qSE, occupied_mapStick, mem_image]; exact ⟨(-m, m), hocc, by simp [mapPt, m]; try omega⟩)
          · simp [qSW, mapStick, mapPt, ho', m] <;> omega
          · exfalso; rcases hocc_bot_m with ⟨w0, hw0, hocc⟩
            exact hexpOut (qNW m w0) (hsubNW (mem_image_of_mem _ hw0)) (hd.2.2.1 _ (mem_image_of_mem _ hw0)).2
              (by rw [qNW, occupied_mapStick, mem_image]; exact ⟨(m - 1, -m), hocc, by simp [mapPt, m]; try omega⟩)
    · -- All 4 corners ((±2m, ±2m), false) are indeed in stepFrom
      intro hu
      have hst : ((m, m), false) ∈ stepFrom blocked (B k) := by rw [hQ.step_B]; simp [m]
      rw [mem_stepFrom_iff] at hst
      rcases hst with ⟨v0, hv0, hend, ho, _, hexp0⟩
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · rw [mem_stepFrom_iff]; refine ⟨qSW m v0, hsubSW (mem_image_of_mem _ hv0), ?_⟩
        apply (piece_stepFrom_iff (blk := fun _ => False) false true true (-m, -m) hsubSW hv0 (u := ((-2 * m, -2 * m), false))).mpr
        refine ⟨(m, m), hend, by simp [qSW, mapStick, mapPt, ← ho]; omega, not_false, hexp0, ?_⟩
        intro w hw hnot hocc; rw [hdbl] at hw; simp only [mem_union] at hw
        have hp : mapPt false true true (-m, -m) (m, m) = (-2 * m, -2 * m) := by simp [mapPt, m]; try omega
        rw [hp] at hocc
        rcases hw with (((hwSt | hwNE) | hwNW) | hwSE) | hwSW
        · have := h.s_bounds w hwSt _ hocc; omega
        · rcases mem_image.mp hwNE with ⟨w0, hw0, rfl⟩; rw [qNE, occupied_mapStick, mem_image] at hocc
          rcases hocc with ⟨q, hq, hEq⟩; have := hQ.b_bounds w0 hw0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hwNW with ⟨w0, hw0, rfl⟩; rw [qNW, occupied_mapStick, mem_image] at hocc
          rcases hocc with ⟨q, hq, hEq⟩; have := hQ.b_bounds w0 hw0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hwSE with ⟨w0, hw0, rfl⟩; rw [qSE, occupied_mapStick, mem_image] at hocc
          rcases hocc with ⟨q, hq, hEq⟩; have := hQ.b_bounds w0 hw0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · exact hnot hwSW
      · rw [mem_stepFrom_iff]; refine ⟨qNW m v0, hsubNW (mem_image_of_mem _ hv0), ?_⟩
        apply (piece_stepFrom_iff (blk := fun _ => False) false true false (-m, m) hsubNW hv0 (u := ((-2 * m, 2 * m), false))).mpr
        refine ⟨(m, m), hend, by simp [qNW, mapStick, mapPt, ← ho]; omega, not_false, hexp0, ?_⟩
        intro w hw hnot hocc; rw [hdbl] at hw; simp only [mem_union] at hw
        have hp : mapPt false true false (-m, m) (m, m) = (-2 * m, 2 * m) := by simp [mapPt, m]; try omega
        rw [hp] at hocc
        rcases hw with (((hwSt | hwNE) | hwNW) | hwSE) | hwSW
        · have := h.s_bounds w hwSt _ hocc; omega
        · rcases mem_image.mp hwNE with ⟨w0, hw0, rfl⟩; rw [qNE, occupied_mapStick, mem_image] at hocc
          rcases hocc with ⟨q, hq, hEq⟩; have := hQ.b_bounds w0 hw0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · exact hnot hwNW
        · rcases mem_image.mp hwSE with ⟨w0, hw0, rfl⟩; rw [qSE, occupied_mapStick, mem_image] at hocc
          rcases hocc with ⟨q, hq, hEq⟩; have := hQ.b_bounds w0 hw0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hwSW with ⟨w0, hw0, rfl⟩; rw [qSW, occupied_mapStick, mem_image] at hocc
          rcases hocc with ⟨q, hq, hEq⟩; have := hQ.b_bounds w0 hw0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
      · rw [mem_stepFrom_iff]; refine ⟨qSE m v0, hsubSE (mem_image_of_mem _ hv0), ?_⟩
        apply (piece_stepFrom_iff (blk := fun _ => False) false false true (m, -m) hsubSE hv0 (u := ((2 * m, -2 * m), false))).mpr
        refine ⟨(m, m), hend, by simp [qSE, mapStick, mapPt, ← ho]; omega, not_false, hexp0, ?_⟩
        intro w hw hnot hocc; rw [hdbl] at hw; simp only [mem_union] at hw
        have hp : mapPt false false true (m, -m) (m, m) = (2 * m, -2 * m) := by simp [mapPt, m]; try omega
        rw [hp] at hocc
        rcases hw with (((hwSt | hwNE) | hwNW) | hwSE) | hwSW
        · have := h.s_bounds w hwSt _ hocc; omega
        · rcases mem_image.mp hwNE with ⟨w0, hw0, rfl⟩; rw [qNE, occupied_mapStick, mem_image] at hocc
          rcases hocc with ⟨q, hq, hEq⟩; have := hQ.b_bounds w0 hw0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hwNW with ⟨w0, hw0, rfl⟩; rw [qNW, occupied_mapStick, mem_image] at hocc
          rcases hocc with ⟨q, hq, hEq⟩; have := hQ.b_bounds w0 hw0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · exact hnot hwSE
        · rcases mem_image.mp hwSW with ⟨w0, hw0, rfl⟩; rw [qSW, occupied_mapStick, mem_image] at hocc
          rcases hocc with ⟨q, hq, hEq⟩; have := hQ.b_bounds w0 hw0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
      · rw [mem_stepFrom_iff]; refine ⟨qNE m v0, hsubNE (mem_image_of_mem _ hv0), ?_⟩
        apply (piece_stepFrom_iff (blk := fun _ => False) false false false (m, m) hsubNE hv0 (u := ((2 * m, 2 * m), false))).mpr
        refine ⟨(m, m), hend, by simp [qNE, mapStick, mapPt, ← ho]; omega, not_false, hexp0, ?_⟩
        intro w hw hnot hocc; rw [hdbl] at hw; simp only [mem_union] at hw
        have hp : mapPt false false false (m, m) (m, m) = (2 * m, 2 * m) := by simp [mapPt, m]; try omega
        rw [hp] at hocc
        rcases hw with (((hwSt | hwNE) | hwNW) | hwSE) | hwSW
        · have := h.s_bounds w hwSt _ hocc; omega
        · exact hnot hwNE
        · rcases mem_image.mp hwNW with ⟨w0, hw0, rfl⟩; rw [qNW, occupied_mapStick, mem_image] at hocc
          rcases hocc with ⟨q, hq, hEq⟩; have := hQ.b_bounds w0 hw0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hwSE with ⟨w0, hw0, rfl⟩; rw [qSE, occupied_mapStick, mem_image] at hocc
          rcases hocc with ⟨q, hq, hEq⟩; have := hQ.b_bounds w0 hw0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hwSW with ⟨w0, hw0, rfl⟩; rw [qSW, occupied_mapStick, mem_image] at hocc
          rcases hocc with ⟨q, hq, hEq⟩; have := hQ.b_bounds w0 hw0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega

lemma StageInv_all : ∀ k : ℕ, 2 ≤ k → StageInv k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk1 : k = 1
    · subst hk1; exact StageInv_two
    · exact StageInv_succ (by omega) (ih (by omega))

/-!
## Layer 4: Cross Decomposition of `B j + Lwalls` and `stage (2^k)`
-/

/-- Unit cell `(x, y)` lies inside box `b` (representing `[x, x+1] × [y, y+1]`). -/
def inBox (b : Box) (c : Pt) : Prop :=
  b.x₀ ≤ c.1 ∧ c.1 < b.x₁ ∧ b.y₀ ≤ c.2 ∧ c.2 < b.y₁

/-- The L-shaped cell polygon tiled by `B j + Lwalls (2^(j-1))`. -/
def inLPoly (m : ℤ) (c : Pt) : Prop :=
  (-m + 1 ≤ c.1 ∧ c.1 < m - 1 ∧ 0 ≤ c.2 ∧ c.2 < m) ∨
  (-1 ≤ c.1 ∧ c.1 < m - 1 ∧ -m + 1 ≤ c.2 ∧ c.2 < 0)

/-- The outer rectangle of cells tiled by `stage (2^k)` (`m = 2^(k-1)`). -/
def inRect (m : ℤ) (c : Pt) : Prop :=
  -m + 1 ≤ c.1 ∧ c.1 < m - 1 ∧ -m ≤ c.2 ∧ c.2 < m

/-- The L-shaped boundary walls bordering `B j` along `y = 0` (`x < 0`) and `x = -1` (`y < 0`). -/
def Lwalls (m : ℤ) : Finset Stick :=
  ((Finset.range m.toNat).image fun i : ℕ => ((-(i : ℤ) - 1, 0), true)) ∪
  ((Finset.range m.toNat).image fun i : ℕ => ((-1, -(i : ℤ) - 1), false))

def BW (j : ℕ) : Finset Stick :=
  walls (B j) ∪ Lwalls ((2 : ℤ) ^ (j - 1))

lemma mem_Lwalls_iff {m : ℤ} {w : Stick} :
    w ∈ Lwalls m ↔
      (w.2 = true ∧ w.1.2 = 0 ∧ -m ≤ w.1.1 ∧ w.1.1 < 0) ∨
      (w.2 = false ∧ w.1.1 = -1 ∧ -m ≤ w.1.2 ∧ w.1.2 < 0) := by
  rcases w with ⟨⟨x, y⟩, o⟩
  simp only [Lwalls, mem_union, mem_image, mem_range, Prod.mk.injEq]
  cases o
  · constructor
    · rintro (⟨i, _, _, h⟩ | ⟨i, hi, ⟨rfl, rfl⟩, _⟩)
      · cases h
      · right; exact ⟨rfl, rfl, by omega, by omega⟩
    · rintro (⟨h, _⟩ | ⟨_, rfl, h1, h2⟩)
      · cases h
      · right; exact ⟨(-y - 1).toNat, by omega, ⟨rfl, by omega⟩, rfl⟩
  · constructor
    · rintro (⟨i, hi, ⟨rfl, rfl⟩, _⟩ | ⟨i, _, _, h⟩)
      · left; exact ⟨rfl, rfl, by omega, by omega⟩
      · cases h
    · rintro (⟨_, rfl, h1, h2⟩ | ⟨h, _⟩)
      · left; exact ⟨(-x - 1).toNat, by omega, ⟨by omega, rfl⟩, rfl⟩
      · cases h

lemma endpoints_of_mem_walls {s : Finset Stick} {w : Stick} (hw : w ∈ walls s) :
    ∃ u ∈ s, w.1 ∈ occupied u ∧
      (if w.2 then (w.1.1 + 1, w.1.2) else (w.1.1, w.1.2 + 1)) ∈ occupied u := by
  rcases w with ⟨⟨x, y⟩, o⟩
  rw [mem_walls_iff] at hw
  cases o
  · simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
    rcases hw with h1 | h2
    · exact ⟨((x, y + 1), false), h1, by simp [occupied, ends], by simp [occupied]⟩
    · exact ⟨((x, y), false), h2, by simp [occupied], by simp [occupied, ends]⟩
  · simp only [↓reduceIte] at hw ⊢
    rcases hw with h1 | h2
    · exact ⟨((x + 1, y), true), h1, by simp [occupied, ends], by simp [occupied]⟩
    · exact ⟨((x, y), true), h2, by simp [occupied], by simp [occupied, ends]⟩

/-- Box isometries corresponding to `tNE`, `tNW`, `tSE`, and `qNE`, `qNW`, `qSE`, `qSW`. -/
def bNE (m : ℤ) : Box → Box := place false false false (m, m)
def bNW (m : ℤ) : Box → Box := place false true false (-m, m)
def bSE (m : ℤ) : Box → Box := place true false true (m - 1, -m)

def bqNE (m : ℤ) : Box → Box := place false false false (m, m)
def bqNW (m : ℤ) : Box → Box := place false true false (-m, m)
def bqSE (m : ℤ) : Box → Box := place false false true (m, -m)
def bqSW (m : ℤ) : Box → Box := place false true true (-m, -m)

lemma inBox_bNE (m : ℤ) (b : Box) (c : Pt) :
    inBox (bNE m b) c ↔ inBox b (c.1 - m, c.2 - m) := by
  simp [inBox, bNE, place]; omega

lemma inBox_bNW (m : ℤ) (b : Box) (c : Pt) :
    inBox (bNW m b) c ↔ inBox b (-m - c.1 - 1, c.2 - m) := by
  simp [inBox, bNW, place]; omega

lemma inBox_bqNE (m : ℤ) (b : Box) (c : Pt) :
    inBox (bqNE m b) c ↔ inBox b (c.1 - m, c.2 - m) := by
  simp [inBox, bqNE, place]; omega

lemma inBox_bqNW (m : ℤ) (b : Box) (c : Pt) :
    inBox (bqNW m b) c ↔ inBox b (-m - c.1 - 1, c.2 - m) := by
  simp [inBox, bqNW, place]; omega

lemma inBox_bSE (m : ℤ) (b : Box) (c : Pt) :
    inBox (bSE m b) c ↔ inBox b (-m - c.2 - 1, c.1 - m + 1) := by
  simp [inBox, bSE, place]; omega

lemma inBox_bqSE (m : ℤ) (b : Box) (c : Pt) :
    inBox (bqSE m b) c ↔ inBox b (c.1 - m, -m - c.2 - 1) := by
  simp [inBox, bqSE, place]; omega

lemma inBox_bqSW (m : ℤ) (b : Box) (c : Pt) :
    inBox (bqSW m b) c ↔ inBox b (-m - c.1 - 1, -m - c.2 - 1) := by
  simp [inBox, bqSW, place]; omega

/-- The main hidden cross of `B j` (`j ≥ 2`, size `j - 1`). -/
def mainB (j : ℕ) : Finset Box :=
  ((range (j - 1)).biUnion hiddenLayer).image (place false false true (-1, 1))

/-- The single `i`-th layer of `mainB`. -/
def mainLayer (i : ℕ) : Finset Box :=
  (hiddenLayer i).image (place false false true (-1, 1))

lemma mainB_succ (j : ℕ) (hj : 1 ≤ j) :
    mainB (j + 1) = mainB j ∪ mainLayer (j - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simp [mainB, mainLayer, range_add_one, biUnion_insert, image_union, union_comm]

/-- Frozen hidden crosses inside `B j` (`j ≥ 2`, all crosses strictly smaller than `j - 1`). -/
def frozenB : ℕ → Finset (Finset Box)
  | 0 => ∅
  | 1 => ∅
  | 2 => ∅
  | j + 3 =>
    let m : ℤ := (2 : ℤ) ^ (j + 1)
    let prev := insert (mainB (j + 2)) (frozenB (j + 2))
    frozenB (j + 2) ∪
      prev.image (Finset.image (bNE m)) ∪
      prev.image (Finset.image (bNW m)) ∪
      prev.image (Finset.image (bSE m))

def groupsB (j : ℕ) : Finset (Finset Box) :=
  insert (mainB j) (frozenB j)

lemma frozenB_two : frozenB 2 = ∅ := rfl

lemma frozenB_succ (j : ℕ) (hj : 2 ≤ j) :
    frozenB (j + 1) =
      frozenB j ∪
      (groupsB j).image (Finset.image (bNE (2 ^ (j - 1)))) ∪
      (groupsB j).image (Finset.image (bNW (2 ^ (j - 1)))) ∪
      (groupsB j).image (Finset.image (bSE (2 ^ (j - 1)))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h1 : k + 2 + 1 = k + 3 := by omega
  have h2 : k + 2 - 1 = k + 1 := by omega
  rw [h1, h2]
  rfl

/-- All hidden crosses inside `stage (2^k)` (`k ≥ 2`). -/
def hiddenS : ℕ → Finset (Finset Box)
  | 0 => ∅
  | 1 => ∅
  | 2 => ∅
  | k + 3 =>
    let m : ℤ := (2 : ℤ) ^ (k + 1)
    hiddenS (k + 2) ∪
      (groupsB (k + 2)).image (Finset.image (bqNE m)) ∪
      (groupsB (k + 2)).image (Finset.image (bqNW m)) ∪
      (groupsB (k + 2)).image (Finset.image (bqSE m)) ∪
      (groupsB (k + 2)).image (Finset.image (bqSW m))

def groupsS (k : ℕ) : Finset (Finset Box) :=
  insert (central (k - 1)) (hiddenS k)

lemma hiddenS_two : hiddenS 2 = ∅ := rfl

lemma hiddenS_succ (k : ℕ) (hk : 2 ≤ k) :
    hiddenS (k + 1) =
      hiddenS k ∪
      (groupsB k).image (Finset.image (bqNE (2 ^ (k - 1)))) ∪
      (groupsB k).image (Finset.image (bqNW (2 ^ (k - 1)))) ∪
      (groupsB k).image (Finset.image (bqSE (2 ^ (k - 1)))) ∪
      (groupsB k).image (Finset.image (bqSW (2 ^ (k - 1)))) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 : r + 2 + 1 = r + 3 := by omega
  have h2 : r + 2 - 1 = r + 1 := by omega
  rw [h1, h2]
  rfl

/-- Cardinality of `central s` is `4 * s`, and cardinality of `hidden (s)` is `4 * s`. -/
lemma centralLayer_card (i : ℕ) : (centralLayer i).card = 4 := by
  have ht : (1 : ℤ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  simp only [centralLayer]
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  all_goals (simp only [mem_insert, mem_singleton, Box.mk.injEq]; omega)

lemma central_card (s : ℕ) : (central s).card = 4 * s := by
  induction s with
  | zero => simp [central]
  | succ s ih =>
    have hdisj : Disjoint (central s) (centralLayer s) := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      simp only [central, mem_biUnion, mem_range] at hb1
      rcases hb1 with ⟨i, hi, hbi⟩
      have hpow : (2 : ℤ) ^ i * 2 ≤ (2 : ℤ) ^ s := by
        have hle : i + 1 ≤ s := by omega
        calc (2 : ℤ) ^ i * 2 = (2 : ℤ) ^ (i + 1) := by rw [pow_succ]
          _ ≤ (2 : ℤ) ^ s := pow_le_pow_right₀ (by norm_num) hle
      have hti : (1 : ℤ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
      simp only [centralLayer, mem_insert, mem_singleton] at hbi hb2
      rcases hbi with rfl | rfl | rfl | rfl <;>
        rcases hb2 with h | h | h | h <;>
        simp only [Box.mk.injEq] at h <;> omega
    have hunion : central (s + 1) = central s ∪ centralLayer s := by
      simp [central, range_add_one, biUnion_insert, union_comm]
    rw [hunion, card_union_of_disjoint hdisj, ih, centralLayer_card]
    omega

lemma hiddenLayer_card (i : ℕ) : (hiddenLayer i).card = 4 := by
  have ht : (1 : ℤ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  simp only [hiddenLayer]
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  all_goals (simp only [mem_insert, mem_singleton, Box.mk.injEq]; omega)

lemma hidden_union_card (s : ℕ) : ((range s).biUnion hiddenLayer).card = 4 * s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hdisj : Disjoint ((range s).biUnion hiddenLayer) (hiddenLayer s) := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      simp only [mem_biUnion, mem_range] at hb1
      rcases hb1 with ⟨i, hi, hbi⟩
      have hpow : (2 : ℤ) ^ i * 2 ≤ (2 : ℤ) ^ s := by
        have hle : i + 1 ≤ s := by omega
        calc (2 : ℤ) ^ i * 2 = (2 : ℤ) ^ (i + 1) := by rw [pow_succ]
          _ ≤ (2 : ℤ) ^ s := pow_le_pow_right₀ (by norm_num) hle
      have hti : (1 : ℤ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
      simp only [hiddenLayer, mem_insert, mem_singleton] at hbi hb2
      rcases hbi with rfl | rfl | rfl | rfl <;>
        rcases hb2 with h | h | h | h <;>
        simp only [Box.mk.injEq] at h <;> omega
    rw [range_add_one, biUnion_insert, union_comm, card_union_of_disjoint hdisj, ih, hiddenLayer_card]
    omega

lemma mainB_card (j : ℕ) : (mainB j).card = 4 * (j - 1) := by
  rw [mainB, card_image_of_injective _ (place_injective false false true (-1, 1)), hidden_union_card]

lemma isHidden_mainB (j : ℕ) : IsHidden (j - 1) (mainB j) :=
  ⟨false, false, true, (-1, 1), rfl⟩

/-- Cell-level characterization of `mainLayer i` (`t = 2^i`). -/
lemma mem_mainLayer_iff {i : ℕ} {b : Box} :
    b ∈ mainLayer i ↔
      b = ⟨1 - 2 * 2 ^ i, 0, 1 - 2 ^ i, 1⟩ ∨
      b = ⟨-1, 1 - 2 * 2 ^ i, 0, 1 - 2 ^ i⟩ ∨
      b = ⟨-1, 2 ^ i, 1, 2 * 2 ^ i⟩ ∨
      b = ⟨2 ^ i - 1, -1, 2 * 2 ^ i - 1, 1⟩ := by
  rcases b with ⟨x0, y0, x1, y1⟩
  simp only [mainLayer, hiddenLayer, image_insert, image_singleton, place, Bool.false_eq_true,
    ↓reduceIte, mem_insert, mem_singleton, Box.mk.injEq]
  constructor <;> intro h <;> rcases h with h | h | h | h
  · left; omega
  · right; left; omega
  · right; right; left; omega
  · right; right; right; omega
  · left; omega
  · right; left; omega
  · right; right; left; omega
  · right; right; right; omega

/-- Every box in `mainLayer (j - 1)` is a face of `BW (j + 1)` (`j ≥ 2`). -/
lemma faceW_mainLayer_BW {j : ℕ} (hj : 2 ≤ j) {b : Box} (hb : b ∈ mainLayer (j - 1)) :
    faceW (BW (j + 1)) b := by
  have hm := two_le_pow_sub_one hj
  have h2m : (2 : ℤ) ^ j = 2 * (2 : ℤ) ^ (j - 1) := pow_succ_eq_two_mul_int (by omega)
  set m : ℤ := (2 : ℤ) ^ (j - 1) with hm_def
  have h2m1 : (2 : ℤ) ^ (j + 1 - 1) = 2 * m := by rw [Nat.add_sub_cancel]; exact h2m
  have hQ := QInv_all j hj
  have hQ1 := QInv_all (j + 1) (by omega)
  have hB1 : B (j + 1) = B j ∪ (B j).image (tNE m) ∪ (B j).image (tNW m) ∪ (B j).image (tSE m) :=
    B_succ j (by omega)
  have hsubB : walls (B j) ⊆ BW (j + 1) := by
    intro w hw; rw [BW]; apply mem_union_left; simp only [walls, mem_biUnion] at hw ⊢
    rcases hw with ⟨u, hu, hwu⟩; exact ⟨u, by rw [hB1]; simp only [tNE, tNW, tSE] at hu ⊢; simp [hu, m], hwu⟩
  have hsubNE : (walls (B j)).image (mapWall false false false (m, m)) ⊆ BW (j + 1) := by
    rw [← walls_image_mapStick]; intro w hw; rw [BW]; apply mem_union_left
    simp only [walls, mem_biUnion] at hw ⊢
    rcases hw with ⟨u, hu, hwu⟩; exact ⟨u, by rw [hB1]; simp only [tNE, tNW, tSE] at hu ⊢; simp [hu, m], hwu⟩
  have hsubNW : (walls (B j)).image (mapWall false true false (-m, m)) ⊆ BW (j + 1) := by
    rw [← walls_image_mapStick]; intro w hw; rw [BW]; apply mem_union_left
    simp only [walls, mem_biUnion] at hw ⊢
    rcases hw with ⟨u, hu, hwu⟩; exact ⟨u, by rw [hB1]; simp only [tNE, tNW, tSE] at hu ⊢; simp [hu, m], hwu⟩
  have hsubSE : (walls (B j)).image (mapWall true false true (m - 1, -m)) ⊆ BW (j + 1) := by
    rw [← walls_image_mapStick]; intro w hw; rw [BW]; apply mem_union_left
    simp only [walls, mem_biUnion] at hw ⊢
    rcases hw with ⟨u, hu, hwu⟩; exact ⟨u, by rw [hB1]; simp only [tNE, tNW, tSE] at hu ⊢; simp [hu, m], hwu⟩
  have hsubL : Lwalls (2 * m) ⊆ BW (j + 1) := by
    rw [BW, Nat.add_sub_cancel, h2m]; exact subset_union_right
  -- Helper: any wall in BW (j + 1) comes from B j, NE, NW, SE, or Lwalls (2m)
  have hno_int : ∀ w ∈ BW (j + 1),
      (∃ u ∈ B j, w.1 ∈ occupied u ∧ (if w.2 then (w.1.1 + 1, w.1.2) else (w.1.1, w.1.2 + 1)) ∈ occupied u) ∨
      (∃ u ∈ (B j).image (tNE m), w.1 ∈ occupied u ∧ (if w.2 then (w.1.1 + 1, w.1.2) else (w.1.1, w.1.2 + 1)) ∈ occupied u) ∨
      (∃ u ∈ (B j).image (tNW m), w.1 ∈ occupied u ∧ (if w.2 then (w.1.1 + 1, w.1.2) else (w.1.1, w.1.2 + 1)) ∈ occupied u) ∨
      (∃ u ∈ (B j).image (tSE m), w.1 ∈ occupied u ∧ (if w.2 then (w.1.1 + 1, w.1.2) else (w.1.1, w.1.2 + 1)) ∈ occupied u) ∨
      w ∈ Lwalls (2 * m) := by
    intro w hw
    rw [BW, Nat.add_sub_cancel, h2m, mem_union] at hw
    rcases hw with hwB | hwL
    · rcases endpoints_of_mem_walls hwB with ⟨u, hu, hp1, hp2⟩
      rw [hB1] at hu; simp only [mem_union] at hu
      rcases hu with ((h1 | h2) | h3) | h4
      · exact Or.inl ⟨u, h1, hp1, hp2⟩
      · exact Or.inr (Or.inl ⟨u, h2, hp1, hp2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨u, h3, hp1, hp2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, h4, hp1, hp2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hwL)))
  rw [mem_mainLayer_iff] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> dsimp only [faceW]
  · -- Box 1: ⟨1 - 2m, 0, 1 - m, 1⟩ (height 1, width m)
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro w hw; rw [mem_rim_iff] at hw; try dsimp only at hw
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw
      · rcases hw with ⟨hy1, hy2, hx | hx⟩
        · subst hx
          have := hQ1.wall_left y (by omega) (by omega)
          rw [BW]; apply mem_union_left; convert this using 1; simp [m]; omega
        · subst hx; convert hsubB (hQ.wall_left y (by omega) (by omega)) using 1; simp; omega
      · rcases hw with ⟨hx1, hx2, hy | hy⟩
        · subst hy; exact hsubL (mem_Lwalls_iff.mpr (Or.inl ⟨rfl, rfl, by dsimp; omega, by dsimp; omega⟩))
        · subst hy
          have := hsubNW (mem_image_of_mem _ (hQ.wall_bot (-m - x - 1) (by omega) (by omega)))
          convert this using 1; simp [mapWall, mapPt]; omega
    · rw [Finset.disjoint_left]; intro w hwin hwBW
      rw [mem_interiorWalls_iff] at hwin; try dsimp only at hwin
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] at hwin
      · rcases hno_int _ hwBW with ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | hwL
        · have hb1 := hQ.b_bounds u hu _ hp1; have hb2 := hQ.b_bounds u hu _ hp2; simp only [Bool.false_eq_true, ↓reduceIte] at hb1 hb2; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
          rw [tNE, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩
          have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
          rw [tNW, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩
          have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
          rw [tSE, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩
          have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rw [mem_Lwalls_iff] at hwL; simp at hwL; omega
      · omega
  · -- Box 2: ⟨-1, 1 - 2m, 0, 1 - m⟩ (width 1, height m)
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro w hw; rw [mem_rim_iff] at hw; try dsimp only at hw
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw
      · rcases hw with ⟨hy1, hy2, hx | hx⟩
        · subst hx; exact hsubL (mem_Lwalls_iff.mpr (Or.inr ⟨rfl, rfl, by dsimp; omega, by dsimp; omega⟩))
        · subst hx
          have := hsubSE (mem_image_of_mem _ (hQ.wall_bot (-m - y - 1) (by omega) (by omega)))
          convert this using 1; simp [mapWall, mapPt]; omega
      · rcases hw with ⟨hx1, hx2, hy | hy⟩
        · subst hy
          have := hQ1.wall_bot x (by omega) (by omega)
          rw [BW]; apply mem_union_left; convert this using 1; simp [m]; omega
        · subst hy; convert hsubB (hQ.wall_bot x (by omega) (by omega)) using 1; simp; omega
    · rw [Finset.disjoint_left]; intro w hwin hwBW
      rw [mem_interiorWalls_iff] at hwin; try dsimp only at hwin
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] at hwin
      · omega
      · rcases hno_int _ hwBW with ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | hwL
        · have hb1 := hQ.b_bounds u hu _ hp1; have hb2 := hQ.b_bounds u hu _ hp2; simp only [Bool.false_eq_true, ↓reduceIte] at hb1 hb2; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
          rw [tNE, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩
          have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
          rw [tNW, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩
          have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
          rw [tSE, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩
          have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rw [mem_Lwalls_iff] at hwL; simp at hwL; omega
  · -- Box 3: ⟨-1, m, 1, 2m⟩ (width 2, height m)
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro w hw; rw [mem_rim_iff] at hw; try dsimp only at hw
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw
      · rcases hw with ⟨hy1, hy2, hx | hx⟩
        · subst hx
          have := hsubNW (mem_image_of_mem _ (hQ.wall_left (y - m) (by omega) (by omega)))
          convert this using 1; simp [mapWall, mapPt]; omega
        · subst hx
          have := hsubNE (mem_image_of_mem _ (hQ.wall_left (y - m) (by omega) (by omega)))
          convert this using 1; simp [mapWall, mapPt]; omega
      · rcases hw with ⟨hx1, hx2, hy | hy⟩
        · subst hy; exact hsubB (hQ.wall_top x (by omega) (by omega))
        · subst hy
          have := hQ1.wall_top x (by omega) (by omega)
          rw [BW]; apply mem_union_left; convert this using 1; simp [m]; omega
    · rw [Finset.disjoint_left]; intro w hwin hwBW
      rw [mem_interiorWalls_iff] at hwin; try dsimp only at hwin
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] at hwin
      · -- Vertical wall at x = 0, m ≤ y < 2m: check endpoints (0, y) and (0, y + 1)!
        rcases hno_int _ hwBW with ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | hwL
        · have hb2 := hQ.b_bounds u hu _ hp2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
          rw [tNE, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩
          have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
          rw [tNW, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩
          have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
          rw [tSE, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩
          have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rw [mem_Lwalls_iff] at hwL; simp at hwL; omega
      · -- Horizontal wall at x ∈ {-1, 0}, m < y < 2m: either (0, y) is an endpoint!
        rcases hno_int _ hwBW with ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | hwL
        · have hb1 := hQ.b_bounds u hu _ hp1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
          rw [tNE, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩
          have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
          rw [tNW, occupied_mapStick, mem_image] at hp2; rcases hp2 with ⟨q, hq, hEq⟩
          have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
          rw [tSE, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩
          have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rw [mem_Lwalls_iff] at hwL; simp at hwL; omega
  · -- Box 4: ⟨m - 1, -1, 2m - 1, 1⟩ (width m, height 2)
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro w hw; rw [mem_rim_iff] at hw; try dsimp only at hw
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw
      · rcases hw with ⟨hy1, hy2, hx | hx⟩
        · subst hx; exact hsubB (hQ.wall_right y (by omega) (by omega))
        · subst hx
          have := hQ1.wall_right y (by omega) (by omega)
          rw [BW]; apply mem_union_left; convert this using 1; simp [m]; omega
      · rcases hw with ⟨hx1, hx2, hy | hy⟩
        · subst hy
          have := hsubSE (mem_image_of_mem _ (hQ.wall_left (x - m + 1) (by omega) (by omega)))
          convert this using 1; simp [mapWall, mapPt]; omega
        · subst hy
          have := hsubNE (mem_image_of_mem _ (hQ.wall_bot (x - m) (by omega) (by omega)))
          convert this using 1; simp [mapWall, mapPt]; omega
    · rw [Finset.disjoint_left]; intro w hwin hwBW
      rw [mem_interiorWalls_iff] at hwin; try dsimp only at hwin
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] at hwin
      · -- Vertical wall at m ≤ x < 2m - 1, y ∈ {-1, 0}
        rcases hno_int _ hwBW with ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | hwL
        · have hb1 := hQ.b_bounds u hu _ hp1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
          rw [tNE, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩
          have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
          rw [tNW, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩
          have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
          rw [tSE, occupied_mapStick, mem_image] at hp2; rcases hp2 with ⟨q, hq, hEq⟩
          have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rw [mem_Lwalls_iff] at hwL; simp at hwL; omega
      · -- Horizontal wall at y = 0, m - 1 ≤ x < 2m - 1
        rcases hno_int _ hwBW with ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | hwL
        · have hb2 := hQ.b_bounds u hu _ hp2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
          rw [tNE, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩
          have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
          rw [tNW, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩
          have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
          rw [tSE, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩
          have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rw [mem_Lwalls_iff] at hwL; simp at hwL; omega

/-- Face preservation for each of the four sub-blocks of `BW (j + 1)`. -/
lemma faceW_BW_lift {j : ℕ} (hj : 2 ≤ j) {b : Box}
    (hb : faceW (BW j) b) (hcells : ∀ c, inBox b c → inLPoly ((2 : ℤ) ^ (j - 1)) c) :
    let m : ℤ := (2 : ℤ) ^ (j - 1)
    faceW (BW (j + 1)) b ∧
    faceW (BW (j + 1)) (bNE m b) ∧
    faceW (BW (j + 1)) (bNW m b) ∧
    faceW (BW (j + 1)) (bSE m b) := by
  have hm := two_le_pow_sub_one hj
  have h2m : (2 : ℤ) ^ j = 2 * (2 : ℤ) ^ (j - 1) := pow_succ_eq_two_mul_int (by omega)
  set m : ℤ := (2 : ℤ) ^ (j - 1) with hm_def
  have h2m1 : (2 : ℤ) ^ (j + 1 - 1) = 2 * m := by rw [Nat.add_sub_cancel]; exact h2m
  have hQ := QInv_all j hj
  have hB1 : B (j + 1) = B j ∪ (B j).image (tNE m) ∪ (B j).image (tNW m) ∪ (B j).image (tSE m) :=
    B_succ j (by omega)
  have hbx := hb.1; have hby := hb.2.1
  have hbl := hcells (b.x₀, b.y₀) ⟨le_rfl, hbx, le_rfl, hby⟩
  have htr := hcells (b.x₁ - 1, b.y₁ - 1) ⟨by omega, by omega, by omega, by omega⟩
  have hb_box : -m + 1 ≤ b.x₀ ∧ b.x₁ ≤ m - 1 ∧ -m + 1 ≤ b.y₀ ∧ b.y₁ ≤ m ∧
      (b.y₀ < 0 → -1 ≤ b.x₀) ∧ (b.x₀ < -1 → 0 ≤ b.y₀) := by
    simp only [inLPoly] at hbl htr
    omega
  have hBW_sub : BW j ⊆ BW (j + 1) := by
    intro w hw; rw [BW, mem_union] at hw
    rw [BW, Nat.add_sub_cancel, h2m, mem_union]
    rcases hw with hwB | hwL
    · left; simp only [walls, mem_biUnion] at hwB ⊢
      rcases hwB with ⟨u, hu, hwu⟩; exact ⟨u, by rw [hB1]; simp only [tNE, tNW, tSE] at hu ⊢; simp [hu, m], hwu⟩
    · right; rw [mem_Lwalls_iff] at hwL ⊢
      rcases hwL with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · left; exact ⟨h1, h2, by omega, h4⟩
      · right; exact ⟨h1, h2, by omega, h4⟩
  have hBW_NE : (BW j).image (mapWall false false false (m, m)) ⊆ BW (j + 1) := by
    intro w hw; rcases mem_image.mp hw with ⟨w0, hw0, rfl⟩
    rw [BW, mem_union] at hw0
    rw [BW, Nat.add_sub_cancel, h2m, mem_union]; left
    rcases hw0 with hwB | hwL
    · have : mapWall false false false (m, m) w0 ∈ walls ((B j).image (tNE m)) := by
        rw [tNE, walls_image_mapStick]; exact mem_image_of_mem _ hwB
      simp only [walls, mem_biUnion] at this ⊢
      rcases this with ⟨u, hu, hwu⟩; exact ⟨u, by rw [hB1]; simp only [tNE, tNW, tSE] at hu ⊢; simp [hu, m], hwu⟩
    · rw [mem_Lwalls_iff] at hwL
      rcases w0 with ⟨⟨x, y⟩, o⟩
      dsimp only at hwL
      rcases hwL with ⟨rfl, rfl, hx1, hx2⟩ | ⟨rfl, rfl, hy1, hy2⟩
      · have hw1 := hQ.wall_top (m + x) (by omega) (by omega)
        simp only [walls, mem_biUnion] at hw1 ⊢
        rcases hw1 with ⟨u, hu, hwu⟩
        refine ⟨u, by rw [hB1]; simp [hu], ?_⟩
        convert hwu using 1; simp [mapWall, mapPt, m]
      · have hw1 := hQ.wall_right (m + y) (by omega) (by omega)
        simp only [walls, mem_biUnion] at hw1 ⊢
        rcases hw1 with ⟨u, hu, hwu⟩
        refine ⟨u, by rw [hB1]; simp [hu], ?_⟩
        convert hwu using 1; simp [mapWall, mapPt]; omega
  have hBW_NW : (BW j).image (mapWall false true false (-m, m)) ⊆ BW (j + 1) := by
    intro w hw; rcases mem_image.mp hw with ⟨w0, hw0, rfl⟩
    rw [BW, mem_union] at hw0
    rw [BW, Nat.add_sub_cancel, h2m, mem_union]; left
    rcases hw0 with hwB | hwL
    · have : mapWall false true false (-m, m) w0 ∈ walls ((B j).image (tNW m)) := by
        rw [tNW, walls_image_mapStick]; exact mem_image_of_mem _ hwB
      simp only [walls, mem_biUnion] at this ⊢
      rcases this with ⟨u, hu, hwu⟩; exact ⟨u, by rw [hB1]; simp only [tNE, tNW, tSE] at hu ⊢; simp [hu, m], hwu⟩
    · rw [mem_Lwalls_iff] at hwL
      rcases w0 with ⟨⟨x, y⟩, o⟩
      dsimp only at hwL
      rcases hwL with ⟨rfl, rfl, hx1, hx2⟩ | ⟨rfl, rfl, hy1, hy2⟩
      · have hw1 := hQ.wall_top (-m - x - 1) (by omega) (by omega)
        simp only [walls, mem_biUnion] at hw1 ⊢
        rcases hw1 with ⟨u, hu, hwu⟩
        refine ⟨u, by rw [hB1]; simp [hu], ?_⟩
        convert hwu using 1; simp [mapWall, mapPt]; omega
      · have hw1 := hQ.wall_left (m + y) (by omega) (by omega)
        simp only [walls, mem_biUnion] at hw1 ⊢
        rcases hw1 with ⟨u, hu, hwu⟩
        refine ⟨u, by rw [hB1]; simp [hu], ?_⟩
        convert hwu using 1; simp [mapWall, mapPt]; omega
  have hBW_SE : (BW j).image (mapWall true false true (m - 1, -m)) ⊆ BW (j + 1) := by
    intro w hw; rcases mem_image.mp hw with ⟨w0, hw0, rfl⟩
    rw [BW, mem_union] at hw0
    rw [BW, Nat.add_sub_cancel, h2m, mem_union]; left
    rcases hw0 with hwB | hwL
    · have : mapWall true false true (m - 1, -m) w0 ∈ walls ((B j).image (tSE m)) := by
        rw [tSE, walls_image_mapStick]; exact mem_image_of_mem _ hwB
      simp only [walls, mem_biUnion] at this ⊢
      rcases this with ⟨u, hu, hwu⟩; exact ⟨u, by rw [hB1]; simp only [tNE, tNW, tSE] at hu ⊢; simp [hu, m], hwu⟩
    · rw [mem_Lwalls_iff] at hwL
      rcases w0 with ⟨⟨x, y⟩, o⟩
      dsimp only at hwL
      rcases hwL with ⟨rfl, rfl, hx1, hx2⟩ | ⟨rfl, rfl, hy1, hy2⟩
      · have hw1 := hQ.wall_right (-m - x - 1) (by omega) (by omega)
        simp only [walls, mem_biUnion] at hw1 ⊢
        rcases hw1 with ⟨u, hu, hwu⟩
        refine ⟨u, by rw [hB1]; simp [hu], ?_⟩
        convert hwu using 1; simp [mapWall, mapPt]; omega
      · have hw1 := hQ.wall_bot (m - 1 + y) (by omega) (by omega)
        simp only [walls, mem_biUnion] at hw1 ⊢
        rcases hw1 with ⟨u, hu, hwu⟩
        refine ⟨u, by rw [hB1]; simp [hu], ?_⟩
        convert hwu using 1; simp [mapWall, mapPt]; omega
  -- Helper: split any wall in BW (j + 1) into its 5 sources
  have hsplit : ∀ w ∈ BW (j + 1),
      w ∈ walls (B j) ∨ w ∈ walls ((B j).image (tNE m)) ∨
      w ∈ walls ((B j).image (tNW m)) ∨ w ∈ walls ((B j).image (tSE m)) ∨
      w ∈ Lwalls (2 * m) := by
    intro w hw; rw [BW, Nat.add_sub_cancel, h2m, mem_union] at hw
    rcases hw with hwB | hwL
    · simp only [walls, mem_biUnion] at hwB
      rcases hwB with ⟨u, hu, hwu⟩
      rw [hB1] at hu; simp only [mem_union] at hu
      rcases hu with ((h1 | h2) | h3) | h4
      · exact Or.inl (mem_biUnion.mpr ⟨u, h1, hwu⟩)
      · exact Or.inr (Or.inl (mem_biUnion.mpr ⟨u, h2, hwu⟩))
      · exact Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨u, h3, hwu⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨u, h4, hwu⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hwL)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Inner b
    refine ⟨hb.1, hb.2.1, hb.2.2.1.trans hBW_sub, ?_⟩
    rw [Finset.disjoint_left]; intro w hwin hwBW
    rcases hsplit w hwBW with h1 | h2 | h3 | h4 | h5
    · exact Finset.disjoint_left.mp hb.2.2.2 hwin (mem_union_left _ h1)
    · rcases endpoints_of_mem_walls h2 with ⟨_, hu, hp1, _⟩
      rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
      rw [tNE, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩
      have := hQ.b_bounds u0 hu0 q hq
      rw [mem_interiorWalls_iff] at hwin; try dsimp only at hwin
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hwin hEq <;> omega
    · rcases endpoints_of_mem_walls h3 with ⟨_, hu, hp1, hp2⟩
      rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
      rw [tNW, occupied_mapStick, mem_image] at hp1 hp2
      rcases hp1 with ⟨q1, hq1, hEq1⟩; rcases hp2 with ⟨q2, hq2, hEq2⟩
      have := hQ.b_bounds u0 hu0 q1 hq1; have := hQ.b_bounds u0 hu0 q2 hq2
      rw [mem_interiorWalls_iff] at hwin; try dsimp only at hwin
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hwin hEq1 hEq2 <;> omega
    · rcases endpoints_of_mem_walls h4 with ⟨_, hu, hp1, hp2⟩
      rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
      rw [tSE, occupied_mapStick, mem_image] at hp1 hp2
      rcases hp1 with ⟨q1, hq1, hEq1⟩; rcases hp2 with ⟨q2, hq2, hEq2⟩
      have := hQ.b_bounds u0 hu0 q1 hq1; have := hQ.b_bounds u0 hu0 q2 hq2
      rw [mem_interiorWalls_iff] at hwin; try dsimp only at hwin
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hwin hEq1 hEq2 <;> omega
    · rw [mem_interiorWalls_iff] at hwin; rw [mem_Lwalls_iff] at h5
      rcases w with ⟨⟨x, y⟩, o⟩; cases o
      · simp at hwin h5
        exact Finset.disjoint_left.mp hb.2.2.2 (mem_interiorWalls_vert hwin.1 hwin.2.1 hwin.2.2.1 hwin.2.2.2)
          (mem_union_right _ (mem_Lwalls_iff.mpr (Or.inr ⟨rfl, h5.1, by dsimp; omega, h5.2.2⟩)))
      · simp at hwin h5
        exact Finset.disjoint_left.mp hb.2.2.2 (mem_interiorWalls_horiz hwin.1 hwin.2.1 hwin.2.2.1 hwin.2.2.2)
          (mem_union_right _ (mem_Lwalls_iff.mpr (Or.inl ⟨rfl, h5.1, by dsimp; omega, h5.2.2⟩)))
  · -- bNE m b
    have hmap := faceW_image_mapWall false false false (m, m) hb
    refine ⟨hmap.1, hmap.2.1, hmap.2.2.1.trans hBW_NE, ?_⟩
    rw [Finset.disjoint_left]; intro w hwin hwBW
    have hwin' : w ∈ interiorWalls (bNE m b) := hwin
    rw [mem_interiorWalls_iff] at hwin'
    rcases hsplit w hwBW with h1 | h2 | h3 | h4 | h5
    · by_cases hL : invWall false false false (m, m) w ∈ Lwalls m
      · exact Finset.disjoint_left.mp hmap.2.2.2 hwin
          (by rw [← mapWall_invWall false false false (m, m) w]; exact mem_image_of_mem _ (mem_union_right _ hL))
      · rw [mem_Lwalls_iff] at hL
        rcases endpoints_of_mem_walls h1 with ⟨u, hu, hp1, hp2⟩
        rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, invWall, invPt, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, true_and, false_and, or_false, false_or, eq_self] at hp1 hp2 hL <;> have hb1 := hQ.b_bounds u hu _ hp1 <;> have hb2 := hQ.b_bounds u hu _ hp2 <;> simp only [bNE, place, Bool.false_eq_true, ↓reduceIte] at hwin' <;> dsimp only at * <;> (rcases not_and_or.mp hL with hL | hL) <;> first | omega | (rcases not_and_or.mp hL with hL | hL <;> omega)
    · rw [tNE, walls_image_mapStick] at h2
      exact Finset.disjoint_left.mp hmap.2.2.2 hwin (image_subset_image subset_union_left h2)
    · rcases endpoints_of_mem_walls h3 with ⟨_, hu, hp1, _⟩
      rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
      rw [tNW, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩
      have := hQ.b_bounds u0 hu0 q hq
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [bNE, place, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hwin' hEq <;> omega
    · rcases endpoints_of_mem_walls h4 with ⟨_, hu, hp1, hp2⟩
      rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
      rw [tSE, occupied_mapStick, mem_image] at hp1 hp2
      rcases hp1 with ⟨q1, hq1, hEq1⟩; rcases hp2 with ⟨q2, hq2, hEq2⟩
      have := hQ.b_bounds u0 hu0 q1 hq1; have := hQ.b_bounds u0 hu0 q2 hq2
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [bNE, place, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hwin' hEq1 hEq2 <;> omega
    · rw [mem_Lwalls_iff] at h5
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [bNE, place, Bool.false_eq_true, ↓reduceIte] at hwin' h5 <;> omega
  · -- bNW m b
    have hmap := faceW_image_mapWall false true false (-m, m) hb
    refine ⟨hmap.1, hmap.2.1, hmap.2.2.1.trans hBW_NW, ?_⟩
    rw [Finset.disjoint_left]; intro w hwin hwBW
    have hwin' : w ∈ interiorWalls (bNW m b) := hwin
    rw [mem_interiorWalls_iff] at hwin'
    rcases hsplit w hwBW with h1 | h2 | h3 | h4 | h5
    · by_cases hL : invWall false true false (-m, m) w ∈ Lwalls m
      · exact Finset.disjoint_left.mp hmap.2.2.2 hwin
          (by rw [← mapWall_invWall false true false (-m, m) w]; exact mem_image_of_mem _ (mem_union_right _ hL))
      · rw [mem_Lwalls_iff] at hL
        rcases endpoints_of_mem_walls h1 with ⟨u, hu, hp1, hp2⟩
        rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, invWall, invPt, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, true_and, false_and, or_false, false_or, eq_self] at hp1 hp2 hL <;> have hb1 := hQ.b_bounds u hu _ hp1 <;> have hb2 := hQ.b_bounds u hu _ hp2 <;> simp only [bNW, place, Bool.false_eq_true, ↓reduceIte] at hwin' <;> dsimp only at * <;> (rcases not_and_or.mp hL with hL | hL) <;> first | omega | (rcases not_and_or.mp hL with hL | hL <;> omega)
    · rcases endpoints_of_mem_walls h2 with ⟨_, hu, hp1, _⟩
      rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
      rw [tNE, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩
      have := hQ.b_bounds u0 hu0 q hq
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [bNW, place, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hwin' hEq <;> omega
    · rw [tNW, walls_image_mapStick] at h3
      exact Finset.disjoint_left.mp hmap.2.2.2 hwin (image_subset_image subset_union_left h3)
    · rcases endpoints_of_mem_walls h4 with ⟨_, hu, hp1, hp2⟩
      rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
      rw [tSE, occupied_mapStick, mem_image] at hp1 hp2
      rcases hp1 with ⟨q1, hq1, hEq1⟩; rcases hp2 with ⟨q2, hq2, hEq2⟩
      have := hQ.b_bounds u0 hu0 q1 hq1; have := hQ.b_bounds u0 hu0 q2 hq2
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [bNW, place, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hwin' hEq1 hEq2 <;> omega
    · rw [mem_Lwalls_iff] at h5
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [bNW, place, Bool.false_eq_true, ↓reduceIte] at hwin' h5 <;> omega
  · -- bSE m b
    have hmap := faceW_image_mapWall true false true (m - 1, -m) hb
    refine ⟨hmap.1, hmap.2.1, hmap.2.2.1.trans hBW_SE, ?_⟩
    rw [Finset.disjoint_left]; intro w hwin hwBW
    have hwin' : w ∈ interiorWalls (bSE m b) := hwin
    rw [mem_interiorWalls_iff] at hwin'
    rcases hsplit w hwBW with h1 | h2 | h3 | h4 | h5
    · by_cases hL : invWall true false true (m - 1, -m) w ∈ Lwalls m
      · exact Finset.disjoint_left.mp hmap.2.2.2 hwin
          (by rw [← mapWall_invWall true false true (m - 1, -m) w]; exact mem_image_of_mem _ (mem_union_right _ hL))
      · rw [mem_Lwalls_iff] at hL
        rcases endpoints_of_mem_walls h1 with ⟨u, hu, hp1, hp2⟩
        rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, invWall, invPt, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, true_and, false_and, or_false, false_or, eq_self] at hp1 hp2 hL <;> have hb1 := hQ.b_bounds u hu _ hp1 <;> have hb2 := hQ.b_bounds u hu _ hp2 <;> simp only [bSE, place, Bool.false_eq_true, ↓reduceIte] at hwin' <;> dsimp only at * <;> (rcases not_and_or.mp hL with hL | hL) <;> first | omega | (rcases not_and_or.mp hL with hL | hL <;> omega)
    · rcases endpoints_of_mem_walls h2 with ⟨_, hu, hp1, hp2⟩
      rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
      rw [tNE, occupied_mapStick, mem_image] at hp1 hp2
      rcases hp1 with ⟨q1, hq1, hEq1⟩; rcases hp2 with ⟨q2, hq2, hEq2⟩
      have := hQ.b_bounds u0 hu0 q1 hq1; have := hQ.b_bounds u0 hu0 q2 hq2
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [bSE, place, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hwin' hEq1 hEq2 <;> omega
    · rcases endpoints_of_mem_walls h3 with ⟨_, hu, hp1, _⟩
      rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
      rw [tNW, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩
      have := hQ.b_bounds u0 hu0 q hq
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [bSE, place, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hwin' hEq <;> omega
    · rw [tSE, walls_image_mapStick] at h4
      exact Finset.disjoint_left.mp hmap.2.2.2 hwin (image_subset_image subset_union_left h4)
    · rw [mem_Lwalls_iff] at h5
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [bSE, place, Bool.false_eq_true, ↓reduceIte] at hwin' h5 <;> omega

/-- Inductive invariant for the cross decomposition of `B j + Lwalls (2^(j-1))` (`j ≥ 2`). -/
structure BDecompInv (j : ℕ) : Prop where
  all_faces : ∀ g ∈ groupsB j, ∀ b ∈ g, faceW (BW j) b
  all_cells_in : ∀ g ∈ groupsB j, ∀ b ∈ g, ∀ c, inBox b c → inLPoly ((2 : ℤ) ^ (j - 1)) c
  cover_cells : ∀ c, inLPoly ((2 : ℤ) ^ (j - 1)) c → ∃ g ∈ groupsB j, ∃ b ∈ g, inBox b c
  cell_disjoint_groups : ∀ g₁ ∈ groupsB j, ∀ g₂ ∈ groupsB j, g₁ ≠ g₂ →
    ∀ b₁ ∈ g₁, ∀ b₂ ∈ g₂, ∀ c, ¬ (inBox b₁ c ∧ inBox b₂ c)
  frozen_spec : ∀ g ∈ frozenB j, ∃ s : ℕ, 0 < s ∧ s < j - 1 ∧ g.card = 4 * s ∧ IsHidden s g
  main_not_mem_frozen : mainB j ∉ frozenB j
  card_filter : ∀ s : ℕ, 1 ≤ s → s ≤ j - 2 →
    ((groupsB j).filter fun g => g.card = 4 * s).card = 3 * 4 ^ (j - 2 - s)
  card_total : (groupsB j).card = 4 ^ (j - 2)

lemma BDecompInv_two : BDecompInv 2 := by
  have hmain : mainB 2 = {⟨-1, 0, 0, 1⟩, ⟨-1, -1, 0, 0⟩, ⟨-1, 1, 1, 2⟩, ⟨0, -1, 1, 1⟩} := by
    decide
  have hfaces : ∀ b ∈ mainB 2, faceW (BW 2) b := by
    intro b hb
    rw [hmain] at hb
    simp only [mem_insert, mem_singleton] at hb
    have hdec : faceW (BW 2) ⟨-1, 0, 0, 1⟩ ∧ faceW (BW 2) ⟨-1, -1, 0, 0⟩ ∧
        faceW (BW 2) ⟨-1, 1, 1, 2⟩ ∧ faceW (BW 2) ⟨0, -1, 1, 1⟩ := by
      refine ⟨⟨by decide, by decide, by decide, by decide⟩,
              ⟨by decide, by decide, by decide, by decide⟩,
              ⟨by decide, by decide, by decide, by decide⟩,
              ⟨by decide, by decide, by decide, by decide⟩⟩
    rcases hb with rfl | rfl | rfl | rfl <;> tauto
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg b hb
    simp only [groupsB, frozenB_two, insert_empty_eq, mem_singleton] at hg
    subst hg; exact hfaces b hb
  · intro g hg b hb c hc
    simp only [groupsB, frozenB_two, insert_empty_eq, mem_singleton] at hg
    subst hg; rw [hmain] at hb
    simp only [mem_insert, mem_singleton] at hb
    simp only [inBox, inLPoly] at hc ⊢
    rcases hb with rfl | rfl | rfl | rfl <;> dsimp only at hc <;> norm_num <;> omega
  · intro c hc
    simp only [inLPoly] at hc; norm_num at hc
    refine ⟨mainB 2, by simp [groupsB], ?_⟩
    by_cases hy0 : 0 ≤ c.2
    · by_cases hy1 : c.2 = 0
      · by_cases hx : c.1 = -1
        · exact ⟨⟨-1, 0, 0, 1⟩, by rw [hmain]; simp, by simp [inBox]; omega⟩
        · exact ⟨⟨0, -1, 1, 1⟩, by rw [hmain]; simp, by simp [inBox]; omega⟩
      · exact ⟨⟨-1, 1, 1, 2⟩, by rw [hmain]; simp, by simp [inBox]; omega⟩
    · by_cases hx : c.1 = -1
      · exact ⟨⟨-1, -1, 0, 0⟩, by rw [hmain]; simp, by simp [inBox]; omega⟩
      · exact ⟨⟨0, -1, 1, 1⟩, by rw [hmain]; simp, by simp [inBox]; omega⟩
  · intro g₁ hg₁ g₂ hg₂ hne
    simp only [groupsB, frozenB_two, insert_empty_eq, mem_singleton] at hg₁ hg₂
    exact absurd (hg₁.trans hg₂.symm) hne
  · intro g hg; simp [frozenB_two] at hg
  · simp [frozenB_two]
  · intro s hs1 hs2; omega
  · simp [groupsB, frozenB_two]

lemma BDecompInv_succ {j : ℕ} (hj : 2 ≤ j) (h : BDecompInv j) : BDecompInv (j + 1) := by
  have hm := two_le_pow_sub_one hj
  have h2m : (2 : ℤ) ^ j = 2 * (2 : ℤ) ^ (j - 1) := pow_succ_eq_two_mul_int (by omega)
  set m : ℤ := (2 : ℤ) ^ (j - 1) with hm_def
  have h2m1 : (2 : ℤ) ^ (j + 1 - 1) = 2 * m := by rw [Nat.add_sub_cancel]; exact h2m
  have hfrz := frozenB_succ j hj
  -- Cell disjointness among the 5 sub-regions of LPoly (2m)
  have hreg_disj : ∀ c : Pt,
      (inLPoly m c → ¬ inLPoly m (c.1 - m, c.2 - m) ∧ ¬ inLPoly m (-m - c.1 - 1, c.2 - m) ∧
        ¬ inLPoly m (-m - c.2 - 1, c.1 - m + 1) ∧ ∀ b ∈ mainLayer (j - 1), ¬ inBox b c) ∧
      (inLPoly m (c.1 - m, c.2 - m) → ¬ inLPoly m (-m - c.1 - 1, c.2 - m) ∧
        ¬ inLPoly m (-m - c.2 - 1, c.1 - m + 1) ∧ ∀ b ∈ mainLayer (j - 1), ¬ inBox b c) ∧
      (inLPoly m (-m - c.1 - 1, c.2 - m) →
        ¬ inLPoly m (-m - c.2 - 1, c.1 - m + 1) ∧ ∀ b ∈ mainLayer (j - 1), ¬ inBox b c) ∧
      (inLPoly m (-m - c.2 - 1, c.1 - m + 1) → ∀ b ∈ mainLayer (j - 1), ¬ inBox b c) := by
    intro c
    have hML : ∀ b ∈ mainLayer (j - 1), inBox b c →
        (1 - 2 * m ≤ c.1 ∧ c.1 < 1 - m ∧ c.2 = 0) ∨
        (c.1 = -1 ∧ 1 - 2 * m ≤ c.2 ∧ c.2 < 1 - m) ∨
        (-1 ≤ c.1 ∧ c.1 < 1 ∧ m ≤ c.2 ∧ c.2 < 2 * m) ∨
        (m - 1 ≤ c.1 ∧ c.1 < 2 * m - 1 ∧ -1 ≤ c.2 ∧ c.2 < 1) := by
      intro b hb hc; rw [mem_mainLayer_iff] at hb
      simp only [inBox] at hc
      rcases hb with rfl | rfl | rfl | rfl <;> dsimp only at hc <;> omega
    refine ⟨fun h1 => ⟨by simp only [inLPoly] at h1 ⊢; omega, by simp only [inLPoly] at h1 ⊢; omega,
        by simp only [inLPoly] at h1 ⊢; omega, fun b hb hc => by have := hML b hb hc; simp only [inLPoly] at h1; omega⟩,
      fun h2 => ⟨by simp only [inLPoly] at h2 ⊢; omega, by simp only [inLPoly] at h2 ⊢; omega,
        fun b hb hc => by have := hML b hb hc; simp only [inLPoly] at h2; omega⟩,
      fun h3 => ⟨by simp only [inLPoly] at h3 ⊢; omega,
        fun b hb hc => by have := hML b hb hc; simp only [inLPoly] at h3; omega⟩,
      fun h4 b hb hc => by have := hML b hb hc; simp only [inLPoly] at h4; omega⟩
  -- Helper: every group in groupsB j is nonempty (so it has at least one box with at least one cell!)
  have hgroup_cell : ∀ g ∈ groupsB j, ∃ b ∈ g, ∃ c, inBox b c := by
    intro g hg
    have hcard_pos : 0 < g.card := by
      rcases mem_insert.mp hg with rfl | hgf
      · rw [mainB_card]; omega
      · rcases h.frozen_spec g hgf with ⟨s, hs, _, hcard, _⟩; omega
    rcases Finset.card_pos.mp hcard_pos with ⟨b, hb⟩
    have hf := h.all_faces g hg b hb
    exact ⟨b, hb, (b.x₀, b.y₀), le_rfl, hf.1, le_rfl, hf.2.1⟩
  -- Pairwise disjointness of the 4 pieces of frozenB (j + 1)
  have hfrz_disj :
      Disjoint (frozenB j) ((groupsB j).image (Finset.image (bNE m))) ∧
      Disjoint (frozenB j) ((groupsB j).image (Finset.image (bNW m))) ∧
      Disjoint (frozenB j) ((groupsB j).image (Finset.image (bSE m))) ∧
      Disjoint ((groupsB j).image (Finset.image (bNE m))) ((groupsB j).image (Finset.image (bNW m))) ∧
      Disjoint ((groupsB j).image (Finset.image (bNE m))) ((groupsB j).image (Finset.image (bSE m))) ∧
      Disjoint ((groupsB j).image (Finset.image (bNW m))) ((groupsB j).image (Finset.image (bSE m))) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro g hg1 hg2
      rcases mem_image.mp hg2 with ⟨g0, hg0, rfl⟩
      rcases hgroup_cell g0 hg0 with ⟨b0, hb0, c0, hc0⟩
      have h1 := h.all_cells_in _ (mem_insert_of_mem hg1) (bNE m b0) (mem_image_of_mem _ hb0)
        (c0.1 + m, c0.2 + m) ((inBox_bNE m b0 _).mpr (by simpa using hc0))
      have h2 := h.all_cells_in g0 hg0 b0 hb0 c0 hc0
      have := (hreg_disj (c0.1 + m, c0.2 + m)).1 h1
      exact this.1 (by simpa using h2)
    · rw [Finset.disjoint_left]; intro g hg1 hg2
      rcases mem_image.mp hg2 with ⟨g0, hg0, rfl⟩
      rcases hgroup_cell g0 hg0 with ⟨b0, hb0, c0, hc0⟩
      have h1 := h.all_cells_in _ (mem_insert_of_mem hg1) (bNW m b0) (mem_image_of_mem _ hb0)
        (-m - c0.1 - 1, c0.2 + m) ((inBox_bNW m b0 _).mpr (by convert hc0 using 2 <;> omega))
      have h2 := h.all_cells_in g0 hg0 b0 hb0 c0 hc0
      have := (hreg_disj (-m - c0.1 - 1, c0.2 + m)).1 h1
      exact this.2.1 (by convert h2 using 2 <;> omega)
    · rw [Finset.disjoint_left]; intro g hg1 hg2
      rcases mem_image.mp hg2 with ⟨g0, hg0, rfl⟩
      rcases hgroup_cell g0 hg0 with ⟨b0, hb0, c0, hc0⟩
      have h1 := h.all_cells_in _ (mem_insert_of_mem hg1) (bSE m b0) (mem_image_of_mem _ hb0)
        (c0.2 + m - 1, -m - c0.1 - 1) ((inBox_bSE m b0 _).mpr (by convert hc0 using 2 <;> omega))
      have h2 := h.all_cells_in g0 hg0 b0 hb0 c0 hc0
      have := (hreg_disj (c0.2 + m - 1, -m - c0.1 - 1)).1 h1
      exact this.2.2.1 (by convert h2 using 2 <;> omega)
    · rw [Finset.disjoint_left]; intro g hg1 hg2
      rcases mem_image.mp hg1 with ⟨g1, hg1', rfl⟩
      rcases mem_image.mp hg2 with ⟨g2, hg2', hEq⟩
      rcases hgroup_cell g1 hg1' with ⟨b1, hb1, c1, hc1⟩
      have hmem : bNE m b1 ∈ g2.image (bNW m) := hEq ▸ mem_image_of_mem _ hb1
      rcases mem_image.mp hmem with ⟨b2, hb2, hbEq⟩
      have hc2 : inBox (bNW m b2) (c1.1 + m, c1.2 + m) := hbEq ▸ (inBox_bNE m b1 _).mpr (by simpa using hc1)
      have h1 := h.all_cells_in g1 hg1' b1 hb1 c1 hc1
      have h2 := h.all_cells_in g2 hg2' b2 hb2 _ ((inBox_bNW m b2 _).mp hc2)
      exact (hreg_disj (c1.1 + m, c1.2 + m)).2.1 (by simpa using h1) |>.1 h2
    · rw [Finset.disjoint_left]; intro g hg1 hg2
      rcases mem_image.mp hg1 with ⟨g1, hg1', rfl⟩
      rcases mem_image.mp hg2 with ⟨g2, hg2', hEq⟩
      rcases hgroup_cell g1 hg1' with ⟨b1, hb1, c1, hc1⟩
      have hmem : bNE m b1 ∈ g2.image (bSE m) := hEq ▸ mem_image_of_mem _ hb1
      rcases mem_image.mp hmem with ⟨b2, hb2, hbEq⟩
      have hc2 : inBox (bSE m b2) (c1.1 + m, c1.2 + m) := hbEq ▸ (inBox_bNE m b1 _).mpr (by simpa using hc1)
      have h1 := h.all_cells_in g1 hg1' b1 hb1 c1 hc1
      have h2 := h.all_cells_in g2 hg2' b2 hb2 _ ((inBox_bSE m b2 _).mp hc2)
      exact (hreg_disj (c1.1 + m, c1.2 + m)).2.1 (by simpa using h1) |>.2.1 h2
    · rw [Finset.disjoint_left]; intro g hg1 hg2
      rcases mem_image.mp hg1 with ⟨g1, hg1', rfl⟩
      rcases mem_image.mp hg2 with ⟨g2, hg2', hEq⟩
      rcases hgroup_cell g1 hg1' with ⟨b1, hb1, c1, hc1⟩
      have hmem : bNW m b1 ∈ g2.image (bSE m) := hEq ▸ mem_image_of_mem _ hb1
      rcases mem_image.mp hmem with ⟨b2, hb2, hbEq⟩
      have hc2 : inBox (bSE m b2) (-m - c1.1 - 1, c1.2 + m) :=
        hbEq ▸ (inBox_bNW m b1 _).mpr (by convert hc1 using 2 <;> omega)
      have h1 := h.all_cells_in g1 hg1' b1 hb1 c1 hc1
      have h2 := h.all_cells_in g2 hg2' b2 hb2 _ ((inBox_bSE m b2 _).mp hc2)
      exact (hreg_disj (-m - c1.1 - 1, c1.2 + m)).2.2.1 (by convert h1 using 2 <;> omega) |>.1 h2
  -- Frozen spec for j + 1
  have hfrz_spec : ∀ g ∈ frozenB (j + 1), ∃ s : ℕ, 0 < s ∧ s < j ∧ g.card = 4 * s ∧ IsHidden s g := by
    intro g hg
    rw [hfrz] at hg; simp only [mem_union, mem_image] at hg
    rcases hg with ((h1 | ⟨g0, hg0, rfl⟩) | ⟨g0, hg0, rfl⟩) | ⟨g0, hg0, rfl⟩
    · rcases h.frozen_spec g h1 with ⟨s, hs1, hs2, hcard, hhid⟩
      exact ⟨s, hs1, by omega, hcard, hhid⟩
    · rcases mem_insert.mp hg0 with rfl | hgf
      · exact ⟨j - 1, by omega, by omega, by dsimp only [bNE, bNW, bSE, bqNE, bqNW, bqSE, bqSW]; rw [card_image_of_injective _ (place_injective _ _ _ _), mainB_card],
          isHidden_image_place (isHidden_mainB j) _ _ _ _⟩
      · rcases h.frozen_spec g0 hgf with ⟨s, hs1, hs2, hcard, hhid⟩
        exact ⟨s, hs1, by omega, by dsimp only [bNE, bNW, bSE, bqNE, bqNW, bqSE, bqSW]; rw [card_image_of_injective _ (place_injective _ _ _ _), hcard],
          isHidden_image_place hhid _ _ _ _⟩
    · rcases mem_insert.mp hg0 with rfl | hgf
      · exact ⟨j - 1, by omega, by omega, by dsimp only [bNE, bNW, bSE, bqNE, bqNW, bqSE, bqSW]; rw [card_image_of_injective _ (place_injective _ _ _ _), mainB_card],
          isHidden_image_place (isHidden_mainB j) _ _ _ _⟩
      · rcases h.frozen_spec g0 hgf with ⟨s, hs1, hs2, hcard, hhid⟩
        exact ⟨s, hs1, by omega, by dsimp only [bNE, bNW, bSE, bqNE, bqNW, bqSE, bqSW]; rw [card_image_of_injective _ (place_injective _ _ _ _), hcard],
          isHidden_image_place hhid _ _ _ _⟩
    · rcases mem_insert.mp hg0 with rfl | hgf
      · exact ⟨j - 1, by omega, by omega, by dsimp only [bNE, bNW, bSE, bqNE, bqNW, bqSE, bqSW]; rw [card_image_of_injective _ (place_injective _ _ _ _), mainB_card],
          isHidden_image_place (isHidden_mainB j) _ _ _ _⟩
      · rcases h.frozen_spec g0 hgf with ⟨s, hs1, hs2, hcard, hhid⟩
        exact ⟨s, hs1, by omega, by dsimp only [bNE, bNW, bSE, bqNE, bqNW, bqSE, bqSW]; rw [card_image_of_injective _ (place_injective _ _ _ _), hcard],
          isHidden_image_place hhid _ _ _ _⟩
  have hmain_not_mem : mainB (j + 1) ∉ frozenB (j + 1) := by
    intro hmem
    rcases hfrz_spec _ hmem with ⟨s, _, hs2, hcard, _⟩
    rw [mainB_card] at hcard; omega
  have hinj_img : ∀ sw fx fy p, Function.Injective (Finset.image (place sw fx fy p)) :=
    fun sw fx fy p => Finset.image_injective (place_injective sw fx fy p)
  refine ⟨?_, ?_, ?_, ?_, by simpa using hfrz_spec, hmain_not_mem, ?_, ?_⟩
  · -- all_faces
    intro g hg b hb
    rcases mem_insert.mp hg with rfl | hgf
    · rw [mainB_succ j (by omega), mem_union] at hb
      rcases hb with hb1 | hb2
      · exact (faceW_BW_lift hj (h.all_faces _ (mem_insert_self _ _) b hb1)
          (h.all_cells_in _ (mem_insert_self _ _) b hb1)).1
      · exact faceW_mainLayer_BW hj hb2
    · rw [hfrz] at hgf; simp only [mem_union, mem_image] at hgf
      rcases hgf with ((h1 | ⟨g0, hg0, rfl⟩) | ⟨g0, hg0, rfl⟩) | ⟨g0, hg0, rfl⟩
      · exact (faceW_BW_lift hj (h.all_faces g (mem_insert_of_mem h1) b hb)
          (h.all_cells_in g (mem_insert_of_mem h1) b hb)).1
      · rcases mem_image.mp hb with ⟨b0, hb0, rfl⟩
        exact (faceW_BW_lift hj (h.all_faces g0 hg0 b0 hb0) (h.all_cells_in g0 hg0 b0 hb0)).2.1
      · rcases mem_image.mp hb with ⟨b0, hb0, rfl⟩
        exact (faceW_BW_lift hj (h.all_faces g0 hg0 b0 hb0) (h.all_cells_in g0 hg0 b0 hb0)).2.2.1
      · rcases mem_image.mp hb with ⟨b0, hb0, rfl⟩
        exact (faceW_BW_lift hj (h.all_faces g0 hg0 b0 hb0) (h.all_cells_in g0 hg0 b0 hb0)).2.2.2
  · -- all_cells_in
    intro g hg b hb c hc
    simp only [Nat.add_sub_cancel, h2m]
    rcases mem_insert.mp hg with rfl | hgf
    · rw [mainB_succ j (by omega), mem_union] at hb
      rcases hb with hb1 | hb2
      · have := h.all_cells_in _ (mem_insert_self _ _) b hb1 c hc
        simp only [inLPoly] at this ⊢; omega
      · rw [mem_mainLayer_iff] at hb2
        simp only [inBox, inLPoly] at hc ⊢
        rcases hb2 with rfl | rfl | rfl | rfl <;> dsimp only at hc <;> omega
    · rw [hfrz] at hgf; simp only [mem_union, mem_image] at hgf
      rcases hgf with ((h1 | ⟨g0, hg0, rfl⟩) | ⟨g0, hg0, rfl⟩) | ⟨g0, hg0, rfl⟩
      · have := h.all_cells_in g (mem_insert_of_mem h1) b hb c hc
        simp only [inLPoly] at this ⊢; omega
      · rcases mem_image.mp hb with ⟨b0, hb0, rfl⟩
        have := h.all_cells_in g0 hg0 b0 hb0 _ ((inBox_bNE m b0 c).mp hc)
        simp only [inLPoly] at this ⊢; omega
      · rcases mem_image.mp hb with ⟨b0, hb0, rfl⟩
        have := h.all_cells_in g0 hg0 b0 hb0 _ ((inBox_bNW m b0 c).mp hc)
        simp only [inLPoly] at this ⊢; omega
      · rcases mem_image.mp hb with ⟨b0, hb0, rfl⟩
        have := h.all_cells_in g0 hg0 b0 hb0 _ ((inBox_bSE m b0 c).mp hc)
        simp only [inLPoly] at this ⊢; omega
  · -- cover_cells
    intro c hc
    simp only [Nat.add_sub_cancel, h2m] at hc
    by_cases h1 : inLPoly m c
    · rcases h.cover_cells c h1 with ⟨g, hg, b, hb, hbc⟩
      rcases mem_insert.mp hg with rfl | hgf
      · exact ⟨mainB (j + 1), mem_insert_self _ _, b, by rw [mainB_succ j (by omega)]; exact mem_union_left _ hb, hbc⟩
      · exact ⟨g, mem_insert_of_mem (by rw [hfrz]; simp [hgf]), b, hb, hbc⟩
    · by_cases h2 : inLPoly m (c.1 - m, c.2 - m)
      · rcases h.cover_cells _ h2 with ⟨g, hg, b, hb, hbc⟩
        exact ⟨g.image (bNE m), mem_insert_of_mem (by rw [hfrz]; simp [mem_image_of_mem _ hg, m]),
          bNE m b, mem_image_of_mem _ hb, (inBox_bNE m b c).mpr hbc⟩
      · by_cases h3 : inLPoly m (-m - c.1 - 1, c.2 - m)
        · rcases h.cover_cells _ h3 with ⟨g, hg, b, hb, hbc⟩
          exact ⟨g.image (bNW m), mem_insert_of_mem (by rw [hfrz]; simp [mem_image_of_mem _ hg, m]),
            bNW m b, mem_image_of_mem _ hb, (inBox_bNW m b c).mpr hbc⟩
        · by_cases h4 : inLPoly m (-m - c.2 - 1, c.1 - m + 1)
          · rcases h.cover_cells _ h4 with ⟨g, hg, b, hb, hbc⟩
            exact ⟨g.image (bSE m), mem_insert_of_mem (by rw [hfrz]; simp [mem_image_of_mem _ hg, m]),
              bSE m b, mem_image_of_mem _ hb, (inBox_bSE m b c).mpr hbc⟩
          · -- Must lie in one of the 4 seam boxes of mainLayer (j - 1)!
            refine ⟨mainB (j + 1), mem_insert_self _ _, ?_⟩
            have h1a : ¬ (-m + 1 ≤ c.1 ∧ c.1 < m - 1 ∧ 0 ≤ c.2 ∧ c.2 < m) := fun h => h1 (Or.inl h)
            have h1b : ¬ (-1 ≤ c.1 ∧ c.1 < m - 1 ∧ -m + 1 ≤ c.2 ∧ c.2 < 0) := fun h => h1 (Or.inr h)
            have h2a : ¬ (1 ≤ c.1 ∧ c.1 < 2 * m - 1 ∧ m ≤ c.2 ∧ c.2 < 2 * m) := fun h => h2 (Or.inl (by omega))
            have h2b : ¬ (m - 1 ≤ c.1 ∧ c.1 < 2 * m - 1 ∧ 1 ≤ c.2 ∧ c.2 < m) := fun h => h2 (Or.inr (by omega))
            have h3a : ¬ (-(2 * m - 1) ≤ c.1 ∧ c.1 < -1 ∧ m ≤ c.2 ∧ c.2 < 2 * m) := fun h => h3 (Or.inl (by omega))
            have h3b : ¬ (-(2 * m - 1) ≤ c.1 ∧ c.1 < -(m - 1) ∧ 1 ≤ c.2 ∧ c.2 < m) := fun h => h3 (Or.inr (by omega))
            have h4a : ¬ (m - 1 ≤ c.1 ∧ c.1 < 2 * m - 1 ∧ -(2 * m - 1) ≤ c.2 ∧ c.2 < -1) := fun h => h4 (Or.inl (by omega))
            have h4b : ¬ (0 ≤ c.1 ∧ c.1 < m - 1 ∧ -(2 * m - 1) ≤ c.2 ∧ c.2 < -(m - 1)) := fun h => h4 (Or.inr (by omega))
            by_cases ha : 1 - 2 * m ≤ c.1 ∧ c.1 < 1 - m ∧ c.2 = 0
            · exact ⟨⟨1 - 2 * m, 0, 1 - m, 1⟩, by rw [mainB_succ j (by omega)]; exact mem_union_right _ (mem_mainLayer_iff.mpr (Or.inl rfl)), by simp [inBox]; omega⟩
            · by_cases hb' : c.1 = -1 ∧ 1 - 2 * m ≤ c.2 ∧ c.2 < 1 - m
              · exact ⟨⟨-1, 1 - 2 * m, 0, 1 - m⟩, by rw [mainB_succ j (by omega)]; exact mem_union_right _ (mem_mainLayer_iff.mpr (Or.inr (Or.inl rfl))), by simp [inBox]; omega⟩
              · by_cases hc' : -1 ≤ c.1 ∧ c.1 < 1 ∧ m ≤ c.2 ∧ c.2 < 2 * m
                · exact ⟨⟨-1, m, 1, 2 * m⟩, by rw [mainB_succ j (by omega)]; exact mem_union_right _ (mem_mainLayer_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))), by simp [inBox]; omega⟩
                · have hgoal : m - 1 ≤ c.1 ∧ c.1 < 2 * m - 1 ∧ -1 ≤ c.2 ∧ c.2 < 1 := by
                    rcases hc with hc | hc
                    · by_cases hy : c.2 < m
                      · by_cases hy0 : c.2 = 0
                        · by_cases hx : c.1 < 1 - m <;> [exact absurd ⟨by omega, hx, hy0⟩ ha; omega]
                        · by_cases hx1 : c.1 < 1 - m
                          · exact absurd ⟨by omega, by omega, by omega, hy⟩ h3b
                          · by_cases hx2 : c.1 < m - 1
                            · exact absurd ⟨by omega, hx2, by omega, hy⟩ h1a
                            · exact absurd ⟨by omega, by omega, by omega, hy⟩ h2b
                      · by_cases hx1 : c.1 < -1
                        · exact absurd ⟨by omega, hx1, by omega, by omega⟩ h3a
                        · by_cases hx2 : c.1 < 1
                          · exact absurd ⟨by omega, hx2, by omega, by omega⟩ hc'
                          · exact absurd ⟨by omega, by omega, by omega, by omega⟩ h2a
                    · by_cases hy : c.2 < 1 - m
                      · by_cases hx : c.1 = -1
                        · exact absurd ⟨hx, by omega, hy⟩ hb'
                        · by_cases hx2 : c.1 < m - 1
                          · exact absurd ⟨by omega, hx2, by omega, by omega⟩ h4b
                          · exact absurd ⟨by omega, by omega, by omega, by omega⟩ h4a
                      · by_cases hx2 : c.1 < m - 1
                        · exact absurd ⟨by omega, hx2, by omega, by omega⟩ h1b
                        · by_cases hy1 : c.2 < -1
                          · exact absurd ⟨by omega, by omega, by omega, hy1⟩ h4a
                          · omega
                  exact ⟨⟨m - 1, -1, 2 * m - 1, 1⟩, by rw [mainB_succ j (by omega)]; exact mem_union_right _ (mem_mainLayer_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))), by simp [inBox]; omega⟩
  · -- cell_disjoint_groups
    intro g1 hg1 g2 hg2 hne b1 hb1 b2 hb2 c ⟨hc1, hc2⟩
    -- Classify g1 and g2 into {main, frozen_old, NE, NW, SE}
    have hclass : ∀ g ∈ groupsB (j + 1), ∀ b ∈ g, inBox b c →
        (g = mainB (j + 1) ∧ (b ∈ mainB j ∧ inLPoly m c ∨ b ∈ mainLayer (j - 1))) ∨
        (g ∈ frozenB j ∧ inLPoly m c) ∨
        (∃ g0 ∈ groupsB j, g = g0.image (bNE m) ∧ inLPoly m (c.1 - m, c.2 - m) ∧ ∃ b0 ∈ g0, inBox b0 (c.1 - m, c.2 - m)) ∨
        (∃ g0 ∈ groupsB j, g = g0.image (bNW m) ∧ inLPoly m (-m - c.1 - 1, c.2 - m) ∧ ∃ b0 ∈ g0, inBox b0 (-m - c.1 - 1, c.2 - m)) ∨
        (∃ g0 ∈ groupsB j, g = g0.image (bSE m) ∧ inLPoly m (-m - c.2 - 1, c.1 - m + 1) ∧ ∃ b0 ∈ g0, inBox b0 (-m - c.2 - 1, c.1 - m + 1)) := by
      intro g hg b hb hc
      rcases mem_insert.mp hg with rfl | hgf
      · left; refine ⟨rfl, ?_⟩
        rw [mainB_succ j (by omega), mem_union] at hb
        rcases hb with hb1 | hb2
        · exact Or.inl ⟨hb1, h.all_cells_in _ (mem_insert_self _ _) b hb1 c hc⟩
        · exact Or.inr hb2
      · rw [hfrz] at hgf; simp only [mem_union, mem_image] at hgf
        rcases hgf with ((h1 | ⟨g0, hg0, rfl⟩) | ⟨g0, hg0, rfl⟩) | ⟨g0, hg0, rfl⟩
        · exact Or.inr (Or.inl ⟨h1, h.all_cells_in g (mem_insert_of_mem h1) b hb c hc⟩)
        · rcases mem_image.mp hb with ⟨b0, hb0, rfl⟩
          have hc0 := (inBox_bNE m b0 c).mp hc
          exact Or.inr (Or.inr (Or.inl ⟨g0, hg0, rfl, h.all_cells_in g0 hg0 b0 hb0 _ hc0, b0, hb0, hc0⟩))
        · rcases mem_image.mp hb with ⟨b0, hb0, rfl⟩
          have hc0 := (inBox_bNW m b0 c).mp hc
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨g0, hg0, rfl, h.all_cells_in g0 hg0 b0 hb0 _ hc0, b0, hb0, hc0⟩)))
        · rcases mem_image.mp hb with ⟨b0, hb0, rfl⟩
          have hc0 := (inBox_bSE m b0 c).mp hc
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨g0, hg0, rfl, h.all_cells_in g0 hg0 b0 hb0 _ hc0, b0, hb0, hc0⟩)))
    have hd := hreg_disj c
    rcases hclass g1 hg1 b1 hb1 hc1 with ⟨rfl, h1 | h1⟩ | ⟨hf1, hl1⟩ | ⟨a1, ha1, rfl, hl1, x1, hx1, hcx1⟩ | ⟨a1, ha1, rfl, hl1, x1, hx1, hcx1⟩ | ⟨a1, ha1, rfl, hl1, x1, hx1, hcx1⟩ <;>
    rcases hclass g2 hg2 b2 hb2 hc2 with ⟨rfl, h2 | h2⟩ | ⟨hf2, hl2⟩ | ⟨a2, ha2, rfl, hl2, x2, hx2, hcx2⟩ | ⟨a2, ha2, rfl, hl2, x2, hx2, hcx2⟩ | ⟨a2, ha2, rfl, hl2, x2, hx2, hcx2⟩
    · exact hne rfl
    · exact hne rfl
    · exact h.cell_disjoint_groups _ (mem_insert_self _ _) g2 (mem_insert_of_mem hf2)
        (fun hEq => h.main_not_mem_frozen (hEq ▸ hf2)) b1 h1.1 b2 hb2 c ⟨hc1, hc2⟩
    · exact (hd.1 h1.2).1 hl2
    · exact (hd.1 h1.2).2.1 hl2
    · exact (hd.1 h1.2).2.2.1 hl2
    · exact hne rfl
    · exact hne rfl
    · exact (hd.1 hl2).2.2.2 b1 h1 hc1
    · exact (hd.2.1 hl2).2.2 b1 h1 hc1
    · exact (hd.2.2.1 hl2).2 b1 h1 hc1
    · exact hd.2.2.2 hl2 b1 h1 hc1
    · exact h.cell_disjoint_groups g1 (mem_insert_of_mem hf1) _ (mem_insert_self _ _)
        (fun hEq => h.main_not_mem_frozen (hEq ▸ hf1)) b1 hb1 b2 h2.1 c ⟨hc1, hc2⟩
    · exact (hd.1 hl1).2.2.2 b2 h2 hc2
    · exact h.cell_disjoint_groups g1 (mem_insert_of_mem hf1) g2 (mem_insert_of_mem hf2) hne b1 hb1 b2 hb2 c ⟨hc1, hc2⟩
    · exact (hd.1 hl1).1 hl2
    · exact (hd.1 hl1).2.1 hl2
    · exact (hd.1 hl1).2.2.1 hl2
    · exact (hd.1 h2.2).1 hl1
    · exact (hd.2.1 hl1).2.2 b2 h2 hc2
    · exact (hd.1 hl2).1 hl1
    · exact h.cell_disjoint_groups a1 ha1 a2 ha2 (fun hEq => hne (by rw [hEq])) x1 hx1 x2 hx2 _ ⟨hcx1, hcx2⟩
    · exact (hd.2.1 hl1).1 hl2
    · exact (hd.2.1 hl1).2.1 hl2
    · exact (hd.1 h2.2).2.1 hl1
    · exact (hd.2.2.1 hl1).2 b2 h2 hc2
    · exact (hd.1 hl2).2.1 hl1
    · exact (hd.2.1 hl2).1 hl1
    · exact h.cell_disjoint_groups a1 ha1 a2 ha2 (fun hEq => hne (by rw [hEq])) x1 hx1 x2 hx2 _ ⟨hcx1, hcx2⟩
    · exact (hd.2.2.1 hl1).1 hl2
    · exact (hd.1 h2.2).2.2.1 hl1
    · exact hd.2.2.2 hl1 b2 h2 hc2
    · exact (hd.1 hl2).2.2.1 hl1
    · exact (hd.2.1 hl2).2.1 hl1
    · exact (hd.2.2.1 hl2).1 hl1
    · exact h.cell_disjoint_groups a1 ha1 a2 ha2 (fun hEq => hne (by rw [hEq])) x1 hx1 x2 hx2 _ ⟨hcx1, hcx2⟩
  · -- card_filter
    intro s hs1 hs2
    have hj12 : j + 1 - 2 = j - 1 := by omega
    rw [hj12] at hs2 ⊢
    have hfilt_main : (mainB (j + 1)).card ≠ 4 * s := by rw [mainB_card]; omega
    rw [groupsB, filter_insert, if_neg hfilt_main, hfrz]
    rw [filter_union, filter_union, filter_union]
    have hcard_union :
        (((frozenB j).filter fun g => g.card = 4 * s) ∪
          (((groupsB j).image (Finset.image (bNE m))).filter fun g => g.card = 4 * s) ∪
          (((groupsB j).image (Finset.image (bNW m))).filter fun g => g.card = 4 * s) ∪
          (((groupsB j).image (Finset.image (bSE m))).filter fun g => g.card = 4 * s)).card =
        ((frozenB j).filter fun g => g.card = 4 * s).card +
        (((groupsB j).image (Finset.image (bNE m))).filter fun g => g.card = 4 * s).card +
        (((groupsB j).image (Finset.image (bNW m))).filter fun g => g.card = 4 * s).card +
        (((groupsB j).image (Finset.image (bSE m))).filter fun g => g.card = 4 * s).card := by
      have hd12 : Disjoint ((frozenB j).filter fun g => g.card = 4 * s)
          (((groupsB j).image (Finset.image (bNE m))).filter fun g => g.card = 4 * s) :=
        hfrz_disj.1.mono (filter_subset (fun g : Finset Box => g.card = 4 * s) _) (filter_subset (fun g : Finset Box => g.card = 4 * s) _)
      have hd12_3 : Disjoint (((frozenB j).filter fun g => g.card = 4 * s) ∪
          (((groupsB j).image (Finset.image (bNE m))).filter fun g => g.card = 4 * s))
          (((groupsB j).image (Finset.image (bNW m))).filter fun g => g.card = 4 * s) :=
        Finset.disjoint_union_left.mpr ⟨hfrz_disj.2.1.mono (filter_subset (fun g : Finset Box => g.card = 4 * s) _) (filter_subset (fun g : Finset Box => g.card = 4 * s) _),
          hfrz_disj.2.2.2.1.mono (filter_subset (fun g : Finset Box => g.card = 4 * s) _) (filter_subset (fun g : Finset Box => g.card = 4 * s) _)⟩
      have hd123_4 : Disjoint ((((frozenB j).filter fun g => g.card = 4 * s) ∪
          (((groupsB j).image (Finset.image (bNE m))).filter fun g => g.card = 4 * s)) ∪
          (((groupsB j).image (Finset.image (bNW m))).filter fun g => g.card = 4 * s))
          (((groupsB j).image (Finset.image (bSE m))).filter fun g => g.card = 4 * s) :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
            ⟨hfrz_disj.2.2.1.mono (filter_subset (fun g : Finset Box => g.card = 4 * s) _) (filter_subset (fun g : Finset Box => g.card = 4 * s) _),
             hfrz_disj.2.2.2.2.1.mono (filter_subset (fun g : Finset Box => g.card = 4 * s) _) (filter_subset (fun g : Finset Box => g.card = 4 * s) _)⟩,
          hfrz_disj.2.2.2.2.2.mono (filter_subset (fun g : Finset Box => g.card = 4 * s) _) (filter_subset (fun g : Finset Box => g.card = 4 * s) _)⟩
      rw [card_union_of_disjoint hd123_4, card_union_of_disjoint hd12_3, card_union_of_disjoint hd12]
    rw [hcard_union]
    have himg_filt : ∀ sw fx fy p,
        (((groupsB j).image (Finset.image (place sw fx fy p))).filter fun g => g.card = 4 * s).card =
        ((groupsB j).filter fun g => g.card = 4 * s).card := by
      intro sw fx fy p
      rw [filter_image, card_image_of_injective _ (hinj_img sw fx fy p)]
      congr 1; ext g; simp [card_image_of_injective _ (place_injective sw fx fy p)]
    dsimp only [bNE, bNW, bSE]
    rw [himg_filt, himg_filt, himg_filt]
    by_cases htop : s = j - 1
    · subst htop
      have hfrz0 : ((frozenB j).filter fun g => g.card = 4 * (j - 1)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro g hg; rcases h.frozen_spec g hg with ⟨s', _, hs', hcard, _⟩; omega
      have hgrp1 : ((groupsB j).filter fun g => g.card = 4 * (j - 1)).card = 1 := by
        rw [groupsB, filter_insert, if_pos (mainB_card j)]
        have : (frozenB j).filter (fun g => g.card = 4 * (j - 1)) = ∅ := card_eq_zero.mp hfrz0
        rw [this]; simp
      rw [hfrz0, hgrp1, Nat.sub_self]; norm_num
    · have hs_le : s ≤ j - 2 := by omega
      have hfrz_eq : ((frozenB j).filter fun g => g.card = 4 * s).card =
          ((groupsB j).filter fun g => g.card = 4 * s).card := by
        rw [groupsB, filter_insert, if_neg (by rw [mainB_card]; omega)]
      rw [hfrz_eq, h.card_filter s hs1 hs_le]
      have hexp : j - 1 - s = (j - 2 - s) + 1 := by omega
      rw [hexp, pow_succ]
      ring
  · -- card_total
    rw [groupsB, card_insert_of_notMem hmain_not_mem, hfrz]
    have hd12_3 : Disjoint (frozenB j ∪ (groupsB j).image (Finset.image (bNE m)))
        ((groupsB j).image (Finset.image (bNW m))) :=
      Finset.disjoint_union_left.mpr ⟨hfrz_disj.2.1, hfrz_disj.2.2.2.1⟩
    have hd123_4 : Disjoint (frozenB j ∪ (groupsB j).image (Finset.image (bNE m)) ∪
        (groupsB j).image (Finset.image (bNW m)))
        ((groupsB j).image (Finset.image (bSE m))) :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hfrz_disj.2.2.1, hfrz_disj.2.2.2.2.1⟩,
        hfrz_disj.2.2.2.2.2⟩
    rw [card_union_of_disjoint hd123_4, card_union_of_disjoint hd12_3, card_union_of_disjoint hfrz_disj.1]
    dsimp only [bNE, bNW, bSE]
    rw [card_image_of_injective _ (hinj_img _ _ _ _),
        card_image_of_injective _ (hinj_img _ _ _ _),
        card_image_of_injective _ (hinj_img _ _ _ _)]
    have hfrz_card : (frozenB j).card + 1 = (groupsB j).card := by
      have := card_insert_of_notMem h.main_not_mem_frozen
      rw [← groupsB] at this; omega
    have htot := h.card_total
    have hexp : j + 1 - 2 = (j - 2) + 1 := by omega
    rw [hexp, pow_succ]; omega

lemma BDecompInv_all : ∀ j : ℕ, 2 ≤ j → BDecompInv j := by
  intro j hj
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk; exact BDecompInv_two
    · exact BDecompInv_succ (by omega) (ih (by omega))

/-- Every box in `centralLayer (k - 1)` is a face of `stage (2^(k + 1))` (`k ≥ 2`). -/
lemma face_centralLayer_stage {k : ℕ} (hk : 2 ≤ k) {b : Box} (hb : b ∈ centralLayer (k - 1)) :
    face (2 ^ (k + 1)) b := by
  have hm := two_le_pow_sub_one hk
  have h2m : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := pow_succ_eq_two_mul_int (by omega)
  set m : ℤ := (2 : ℤ) ^ (k - 1) with hm_def
  have h2m1 : (2 : ℤ) ^ (k + 1 - 1) = 2 * m := by rw [Nat.add_sub_cancel]; exact h2m
  have hQ := QInv_all k hk
  have hS := StageInv_all k hk
  have hS1 := StageInv_all (k + 1) (by omega)
  have hdbl := hS.stage_double hk
  have hsubSt : walls (stage (2 ^ k)) ⊆ walls (stage (2 ^ (k + 1))) := by
    intro w hw; simp only [walls, mem_biUnion] at hw ⊢
    rcases hw with ⟨u, hu, hwu⟩; exact ⟨u, by rw [hdbl]; simp only [qNE, qNW, qSE, qSW] at hu ⊢; simp [hu, m], hwu⟩
  have hsubNE : (walls (B k)).image (mapWall false false false (m, m)) ⊆ walls (stage (2 ^ (k + 1))) := by
    rw [← walls_image_mapStick]; intro w hw; simp only [walls, mem_biUnion] at hw ⊢
    rcases hw with ⟨u, hu, hwu⟩; exact ⟨u, by rw [hdbl]; simp only [qNE, qNW, qSE, qSW] at hu ⊢; simp [hu, m], hwu⟩
  have hsubNW : (walls (B k)).image (mapWall false true false (-m, m)) ⊆ walls (stage (2 ^ (k + 1))) := by
    rw [← walls_image_mapStick]; intro w hw; simp only [walls, mem_biUnion] at hw ⊢
    rcases hw with ⟨u, hu, hwu⟩; exact ⟨u, by rw [hdbl]; simp only [qNE, qNW, qSE, qSW] at hu ⊢; simp [hu, m], hwu⟩
  have hsubSE : (walls (B k)).image (mapWall false false true (m, -m)) ⊆ walls (stage (2 ^ (k + 1))) := by
    rw [← walls_image_mapStick]; intro w hw; simp only [walls, mem_biUnion] at hw ⊢
    rcases hw with ⟨u, hu, hwu⟩; exact ⟨u, by rw [hdbl]; simp only [qNE, qNW, qSE, qSW] at hu ⊢; simp [hu, m], hwu⟩
  have hsubSW : (walls (B k)).image (mapWall false true true (-m, -m)) ⊆ walls (stage (2 ^ (k + 1))) := by
    rw [← walls_image_mapStick]; intro w hw; simp only [walls, mem_biUnion] at hw ⊢
    rcases hw with ⟨u, hu, hwu⟩; exact ⟨u, by rw [hdbl]; simp only [qNE, qNW, qSE, qSW] at hu ⊢; simp [hu, m], hwu⟩
  have hno_int : ∀ w ∈ walls (stage (2 ^ (k + 1))),
      (∃ u ∈ stage (2 ^ k), w.1 ∈ occupied u ∧ (if w.2 then (w.1.1 + 1, w.1.2) else (w.1.1, w.1.2 + 1)) ∈ occupied u) ∨
      (∃ u ∈ (B k).image (qNE m), w.1 ∈ occupied u ∧ (if w.2 then (w.1.1 + 1, w.1.2) else (w.1.1, w.1.2 + 1)) ∈ occupied u) ∨
      (∃ u ∈ (B k).image (qNW m), w.1 ∈ occupied u ∧ (if w.2 then (w.1.1 + 1, w.1.2) else (w.1.1, w.1.2 + 1)) ∈ occupied u) ∨
      (∃ u ∈ (B k).image (qSE m), w.1 ∈ occupied u ∧ (if w.2 then (w.1.1 + 1, w.1.2) else (w.1.1, w.1.2 + 1)) ∈ occupied u) ∨
      (∃ u ∈ (B k).image (qSW m), w.1 ∈ occupied u ∧ (if w.2 then (w.1.1 + 1, w.1.2) else (w.1.1, w.1.2 + 1)) ∈ occupied u) := by
    intro w hw
    rcases endpoints_of_mem_walls hw with ⟨u, hu, hp1, hp2⟩
    rw [hdbl] at hu; simp only [mem_union] at hu
    rcases hu with (((h1 | h2) | h3) | h4) | h5
    · exact Or.inl ⟨u, h1, hp1, hp2⟩
    · exact Or.inr (Or.inl ⟨u, h2, hp1, hp2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨u, h3, hp1, hp2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, h4, hp1, hp2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u, h5, hp1, hp2⟩)))
  simp only [centralLayer, mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> dsimp only [face]
  · -- Top arm: ⟨-1, m, 1, 2m⟩
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro w hw; rw [mem_rim_iff] at hw; try dsimp only at hw
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw
      · rcases hw with ⟨hy1, hy2, hx | hx⟩
        · subst hx; have := hsubNW (mem_image_of_mem _ (hQ.wall_left (y - m) (by omega) (by omega)))
          convert this using 1; simp [mapWall, mapPt]; omega
        · subst hx; have := hsubNE (mem_image_of_mem _ (hQ.wall_left (y - m) (by omega) (by omega)))
          convert this using 1; simp [mapWall, mapPt]; omega
      · rcases hw with ⟨hx1, hx2, hy | hy⟩
        · subst hy; exact hsubSt (hS.wall_top x (by omega) (by omega))
        · subst hy; have := hS1.wall_top x (by omega) (by omega); convert this using 1; simp [m]; omega
    · rw [Finset.disjoint_left]; intro w hwin hwW
      rw [mem_interiorWalls_iff] at hwin; try dsimp only at hwin
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] at hwin
      · rcases hno_int _ hwW with ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩
        · have hb2 := hS.s_bounds u hu _ hp2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qNE, occupied_mapStick, mem_image] at hp1
          rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qNW, occupied_mapStick, mem_image] at hp1
          rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qSE, occupied_mapStick, mem_image] at hp1
          rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qSW, occupied_mapStick, mem_image] at hp1
          rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
      · rcases hno_int _ hwW with ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩
        · have hb1 := hS.s_bounds u hu _ hp1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qNE, occupied_mapStick, mem_image] at hp1
          rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qNW, occupied_mapStick, mem_image] at hp2
          rcases hp2 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qSE, occupied_mapStick, mem_image] at hp1
          rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qSW, occupied_mapStick, mem_image] at hp1
          rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
  · -- Bottom arm: ⟨-1, -2m, 1, -m⟩
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro w hw; rw [mem_rim_iff] at hw; try dsimp only at hw
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw
      · rcases hw with ⟨hy1, hy2, hx | hx⟩
        · subst hx; have := hsubSW (mem_image_of_mem _ (hQ.wall_left (-m - y - 1) (by omega) (by omega)))
          convert this using 1; simp [mapWall, mapPt]; omega
        · subst hx; have := hsubSE (mem_image_of_mem _ (hQ.wall_left (-m - y - 1) (by omega) (by omega)))
          convert this using 1; simp [mapWall, mapPt]; omega
      · rcases hw with ⟨hx1, hx2, hy | hy⟩
        · subst hy; have := hS1.wall_bot x (by omega) (by omega); convert this using 1; simp [m]; omega
        · subst hy; exact hsubSt (hS.wall_bot x (by omega) (by omega))
    · rw [Finset.disjoint_left]; intro w hwin hwW
      rw [mem_interiorWalls_iff] at hwin; try dsimp only at hwin
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] at hwin
      · rcases hno_int _ hwW with ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩
        · have hb1 := hS.s_bounds u hu _ hp1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qNE, occupied_mapStick, mem_image] at hp1
          rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qNW, occupied_mapStick, mem_image] at hp1
          rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qSE, occupied_mapStick, mem_image] at hp2
          rcases hp2 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qSW, occupied_mapStick, mem_image] at hp2
          rcases hp2 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
      · rcases hno_int _ hwW with ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩
        · have hb1 := hS.s_bounds u hu _ hp1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qNE, occupied_mapStick, mem_image] at hp1
          rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qNW, occupied_mapStick, mem_image] at hp1
          rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qSE, occupied_mapStick, mem_image] at hp1
          rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qSW, occupied_mapStick, mem_image] at hp2
          rcases hp2 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
  · -- Right arm: ⟨m - 1, -1, 2m - 1, 1⟩
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro w hw; rw [mem_rim_iff] at hw; try dsimp only at hw
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw
      · rcases hw with ⟨hy1, hy2, hx | hx⟩
        · subst hx; exact hsubSt (hS.wall_right y (by omega) (by omega))
        · subst hx; have := hS1.wall_right y (by omega) (by omega); convert this using 1; simp [m]; omega
      · rcases hw with ⟨hx1, hx2, hy | hy⟩
        · subst hy; have := hsubSE (mem_image_of_mem _ (hQ.wall_bot (x - m) (by omega) (by omega)))
          convert this using 1; simp [mapWall, mapPt]; omega
        · subst hy; have := hsubNE (mem_image_of_mem _ (hQ.wall_bot (x - m) (by omega) (by omega)))
          convert this using 1; simp [mapWall, mapPt]; omega
    · rw [Finset.disjoint_left]; intro w hwin hwW
      rw [mem_interiorWalls_iff] at hwin; try dsimp only at hwin
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] at hwin
      · rcases hno_int _ hwW with ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩
        · have hb1 := hS.s_bounds u hu _ hp1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qNE, occupied_mapStick, mem_image] at hp1
          rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qNW, occupied_mapStick, mem_image] at hp1
          rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qSE, occupied_mapStick, mem_image] at hp2
          rcases hp2 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qSW, occupied_mapStick, mem_image] at hp1
          rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
      · rcases hno_int _ hwW with ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩
        · have hb2 := hS.s_bounds u hu _ hp2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qNE, occupied_mapStick, mem_image] at hp1
          rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qNW, occupied_mapStick, mem_image] at hp1
          rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qSE, occupied_mapStick, mem_image] at hp1
          rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qSW, occupied_mapStick, mem_image] at hp1
          rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
  · -- Left arm: ⟨1 - 2m, -1, 1 - m, 1⟩
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro w hw; rw [mem_rim_iff] at hw; try dsimp only at hw
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw
      · rcases hw with ⟨hy1, hy2, hx | hx⟩
        · subst hx; have := hS1.wall_left y (by omega) (by omega); convert this using 1; simp [m]; omega
        · subst hx; convert hsubSt (hS.wall_left y (by omega) (by omega)) using 1; simp; omega
      · rcases hw with ⟨hx1, hx2, hy | hy⟩
        · subst hy; have := hsubSW (mem_image_of_mem _ (hQ.wall_bot (-m - x - 1) (by omega) (by omega)))
          convert this using 1; simp [mapWall, mapPt]; omega
        · subst hy; have := hsubNW (mem_image_of_mem _ (hQ.wall_bot (-m - x - 1) (by omega) (by omega)))
          convert this using 1; simp [mapWall, mapPt]; omega
    · rw [Finset.disjoint_left]; intro w hwin hwW
      rw [mem_interiorWalls_iff] at hwin; try dsimp only at hwin
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] at hwin
      · rcases hno_int _ hwW with ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩
        · have hb1 := hS.s_bounds u hu _ hp1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qNE, occupied_mapStick, mem_image] at hp1
          rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qNW, occupied_mapStick, mem_image] at hp1
          rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qSE, occupied_mapStick, mem_image] at hp1
          rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qSW, occupied_mapStick, mem_image] at hp2
          rcases hp2 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
      · rcases hno_int _ hwW with ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩ | ⟨u, hu, hp1, hp2⟩
        · have hb1 := hS.s_bounds u hu _ hp1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qNE, occupied_mapStick, mem_image] at hp1
          rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qNW, occupied_mapStick, mem_image] at hp2
          rcases hp2 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qSE, occupied_mapStick, mem_image] at hp1
          rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega
        · rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩; rw [qSW, occupied_mapStick, mem_image] at hp2
          rcases hp2 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq; simp only [mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq; omega

/-- Lifting faces of `BW k` into the four quadrants of `stage (2^(k + 1))`. -/
lemma face_BW_to_stage {k : ℕ} (hk : 2 ≤ k) {b : Box}
    (hb : faceW (BW k) b) (hcells : ∀ c, inBox b c → inLPoly ((2 : ℤ) ^ (k - 1)) c) :
    let m : ℤ := (2 : ℤ) ^ (k - 1)
    face (2 ^ (k + 1)) (bqNE m b) ∧
    face (2 ^ (k + 1)) (bqNW m b) ∧
    face (2 ^ (k + 1)) (bqSE m b) ∧
    face (2 ^ (k + 1)) (bqSW m b) := by
  have hm := two_le_pow_sub_one hk
  set m : ℤ := (2 : ℤ) ^ (k - 1) with hm_def
  have hQ := QInv_all k hk
  have hS := StageInv_all k hk
  have hdbl := hS.stage_double hk
  have hbx := hb.1; have hby := hb.2.1
  have hbl := hcells (b.x₀, b.y₀) ⟨le_rfl, hbx, le_rfl, hby⟩
  have htr := hcells (b.x₁ - 1, b.y₁ - 1) ⟨by omega, by omega, by omega, by omega⟩
  have hb_box : -m + 1 ≤ b.x₀ ∧ b.x₁ ≤ m - 1 ∧ -m + 1 ≤ b.y₀ ∧ b.y₁ ≤ m ∧
      (b.y₀ < 0 → -1 ≤ b.x₀) ∧ (b.x₀ < -1 → 0 ≤ b.y₀) := by
    simp only [inLPoly] at hbl htr; omega
  have hsplit : ∀ w ∈ walls (stage (2 ^ (k + 1))),
      w ∈ walls (stage (2 ^ k)) ∨ w ∈ walls ((B k).image (qNE m)) ∨
      w ∈ walls ((B k).image (qNW m)) ∨ w ∈ walls ((B k).image (qSE m)) ∨
      w ∈ walls ((B k).image (qSW m)) := by
    intro w hw; simp only [walls, mem_biUnion] at hw
    rcases hw with ⟨u, hu, hwu⟩; rw [hdbl] at hu; simp only [mem_union] at hu
    rcases hu with (((h1 | h2) | h3) | h4) | h5
    · exact Or.inl (mem_biUnion.mpr ⟨u, h1, hwu⟩)
    · exact Or.inr (Or.inl (mem_biUnion.mpr ⟨u, h2, hwu⟩))
    · exact Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨u, h3, hwu⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨u, h4, hwu⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (mem_biUnion.mpr ⟨u, h5, hwu⟩))))
  have hsubSt : walls (stage (2 ^ k)) ⊆ walls (stage (2 ^ (k + 1))) := by
    intro w hw; simp only [walls, mem_biUnion] at hw ⊢
    rcases hw with ⟨u, hu, hwu⟩; exact ⟨u, by rw [hdbl]; simp only [qNE, qNW, qSE, qSW] at hu ⊢; simp [hu, m], hwu⟩
  have hBW_NE : (BW k).image (mapWall false false false (m, m)) ⊆ walls (stage (2 ^ (k + 1))) := by
    intro w hw; rcases mem_image.mp hw with ⟨w0, hw0, rfl⟩; rw [BW, mem_union] at hw0
    rcases hw0 with hwB | hwL
    · have : mapWall false false false (m, m) w0 ∈ walls ((B k).image (qNE m)) := by
        rw [qNE, walls_image_mapStick]; exact mem_image_of_mem _ hwB
      simp only [walls, mem_biUnion] at this ⊢; rcases this with ⟨u, hu, hwu⟩; exact ⟨u, by rw [hdbl]; simp only [qNE, qNW, qSE, qSW] at hu ⊢; simp [hu, m], hwu⟩
    · rw [mem_Lwalls_iff] at hwL; rcases w0 with ⟨⟨x, y⟩, o⟩; dsimp only at hwL
      rcases hwL with ⟨rfl, rfl, hx1, hx2⟩ | ⟨rfl, rfl, hy1, hy2⟩
      · have := hsubSt (hS.wall_top (m + x) (by omega) (by omega)); convert this using 1; simp [mapWall, mapPt, m]
      · have := hsubSt (hS.wall_right (m + y) (by omega) (by omega)); convert this using 1; simp [mapWall, mapPt]; omega
  have hBW_NW : (BW k).image (mapWall false true false (-m, m)) ⊆ walls (stage (2 ^ (k + 1))) := by
    intro w hw; rcases mem_image.mp hw with ⟨w0, hw0, rfl⟩; rw [BW, mem_union] at hw0
    rcases hw0 with hwB | hwL
    · have : mapWall false true false (-m, m) w0 ∈ walls ((B k).image (qNW m)) := by
        rw [qNW, walls_image_mapStick]; exact mem_image_of_mem _ hwB
      simp only [walls, mem_biUnion] at this ⊢; rcases this with ⟨u, hu, hwu⟩; exact ⟨u, by rw [hdbl]; simp only [qNE, qNW, qSE, qSW] at hu ⊢; simp [hu, m], hwu⟩
    · rw [mem_Lwalls_iff] at hwL; rcases w0 with ⟨⟨x, y⟩, o⟩; dsimp only at hwL
      rcases hwL with ⟨rfl, rfl, hx1, hx2⟩ | ⟨rfl, rfl, hy1, hy2⟩
      · have := hsubSt (hS.wall_top (-m - x - 1) (by omega) (by omega)); convert this using 1; simp [mapWall, mapPt]; omega
      · have := hsubSt (hS.wall_left (m + y) (by omega) (by omega)); convert this using 1; simp [mapWall, mapPt]; omega
  have hBW_SE : (BW k).image (mapWall false false true (m, -m)) ⊆ walls (stage (2 ^ (k + 1))) := by
    intro w hw; rcases mem_image.mp hw with ⟨w0, hw0, rfl⟩; rw [BW, mem_union] at hw0
    rcases hw0 with hwB | hwL
    · have : mapWall false false true (m, -m) w0 ∈ walls ((B k).image (qSE m)) := by
        rw [qSE, walls_image_mapStick]; exact mem_image_of_mem _ hwB
      simp only [walls, mem_biUnion] at this ⊢; rcases this with ⟨u, hu, hwu⟩; exact ⟨u, by rw [hdbl]; simp only [qNE, qNW, qSE, qSW] at hu ⊢; simp [hu, m], hwu⟩
    · rw [mem_Lwalls_iff] at hwL; rcases w0 with ⟨⟨x, y⟩, o⟩; dsimp only at hwL
      rcases hwL with ⟨rfl, rfl, hx1, hx2⟩ | ⟨rfl, rfl, hy1, hy2⟩
      · have := hsubSt (hS.wall_bot (m + x) (by omega) (by omega)); convert this using 1; simp [mapWall, mapPt, m]
      · have := hsubSt (hS.wall_right (-m - y - 1) (by omega) (by omega)); convert this using 1; simp [mapWall, mapPt]; omega
  have hBW_SW : (BW k).image (mapWall false true true (-m, -m)) ⊆ walls (stage (2 ^ (k + 1))) := by
    intro w hw; rcases mem_image.mp hw with ⟨w0, hw0, rfl⟩; rw [BW, mem_union] at hw0
    rcases hw0 with hwB | hwL
    · have : mapWall false true true (-m, -m) w0 ∈ walls ((B k).image (qSW m)) := by
        rw [qSW, walls_image_mapStick]; exact mem_image_of_mem _ hwB
      simp only [walls, mem_biUnion] at this ⊢; rcases this with ⟨u, hu, hwu⟩; exact ⟨u, by rw [hdbl]; simp only [qNE, qNW, qSE, qSW] at hu ⊢; simp [hu, m], hwu⟩
    · rw [mem_Lwalls_iff] at hwL; rcases w0 with ⟨⟨x, y⟩, o⟩; dsimp only at hwL
      rcases hwL with ⟨rfl, rfl, hx1, hx2⟩ | ⟨rfl, rfl, hy1, hy2⟩
      · have := hsubSt (hS.wall_bot (-m - x - 1) (by omega) (by omega)); convert this using 1; simp [mapWall, mapPt]; omega
      · have := hsubSt (hS.wall_left (-m - y - 1) (by omega) (by omega)); convert this using 1; simp [mapWall, mapPt]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmap := faceW_image_mapWall false false false (m, m) hb
    refine ⟨hmap.1, hmap.2.1, hmap.2.2.1.trans hBW_NE, ?_⟩
    rw [Finset.disjoint_left]; intro w hwin hwW
    have hwin' := hwin; rw [mem_interiorWalls_iff] at hwin'
    rcases hsplit w hwW with h1 | h2 | h3 | h4 | h5
    · by_cases hL : invWall false false false (m, m) w ∈ Lwalls m
      · exact Finset.disjoint_left.mp hmap.2.2.2 hwin
          (by rw [← mapWall_invWall false false false (m, m) w]; exact mem_image_of_mem _ (mem_union_right _ hL))
      · rw [mem_Lwalls_iff] at hL
        rcases endpoints_of_mem_walls h1 with ⟨u, hu, hp1, hp2⟩
        rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, invWall, invPt, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, true_and, false_and, or_false, false_or, eq_self] at hp1 hp2 hL <;> have hb1 := hS.s_bounds u hu _ hp1 <;> have hb2 := hS.s_bounds u hu _ hp2 <;> simp only [bqNE, place, Bool.false_eq_true, ↓reduceIte] at hwin' <;> dsimp only at * <;> (rcases not_and_or.mp hL with hL | hL) <;> first | omega | (rcases not_and_or.mp hL with hL | hL <;> omega)
    · rw [qNE, walls_image_mapStick] at h2
      exact Finset.disjoint_left.mp hmap.2.2.2 hwin (image_subset_image subset_union_left h2)
    · rcases endpoints_of_mem_walls h3 with ⟨_, hu, hp1, _⟩; rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
      rw [qNW, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [bqNE, place, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hwin' hEq <;> omega
    · rcases endpoints_of_mem_walls h4 with ⟨_, hu, hp1, hp2⟩; rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
      rw [qSE, occupied_mapStick, mem_image] at hp1 hp2; rcases hp1 with ⟨q1, hq1, hEq1⟩; rcases hp2 with ⟨q2, hq2, hEq2⟩
      have := hQ.b_bounds u0 hu0 q1 hq1; have := hQ.b_bounds u0 hu0 q2 hq2
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [bqNE, place, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hwin' hEq1 hEq2 <;> omega
    · rcases endpoints_of_mem_walls h5 with ⟨_, hu, hp1, _⟩; rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
      rw [qSW, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [bqNE, place, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hwin' hEq <;> omega
  · have hmap := faceW_image_mapWall false true false (-m, m) hb
    refine ⟨hmap.1, hmap.2.1, hmap.2.2.1.trans hBW_NW, ?_⟩
    rw [Finset.disjoint_left]; intro w hwin hwW
    have hwin' := hwin; rw [mem_interiorWalls_iff] at hwin'
    rcases hsplit w hwW with h1 | h2 | h3 | h4 | h5
    · by_cases hL : invWall false true false (-m, m) w ∈ Lwalls m
      · exact Finset.disjoint_left.mp hmap.2.2.2 hwin
          (by rw [← mapWall_invWall false true false (-m, m) w]; exact mem_image_of_mem _ (mem_union_right _ hL))
      · rw [mem_Lwalls_iff] at hL
        rcases endpoints_of_mem_walls h1 with ⟨u, hu, hp1, hp2⟩
        rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, invWall, invPt, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, true_and, false_and, or_false, false_or, eq_self] at hp1 hp2 hL <;> have hb1 := hS.s_bounds u hu _ hp1 <;> have hb2 := hS.s_bounds u hu _ hp2 <;> simp only [bqNW, place, Bool.false_eq_true, ↓reduceIte] at hwin' <;> dsimp only at * <;> (rcases not_and_or.mp hL with hL | hL) <;> first | omega | (rcases not_and_or.mp hL with hL | hL <;> omega)
    · rcases endpoints_of_mem_walls h2 with ⟨_, hu, hp1, _⟩; rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
      rw [qNE, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [bqNW, place, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hwin' hEq <;> omega
    · rw [qNW, walls_image_mapStick] at h3
      exact Finset.disjoint_left.mp hmap.2.2.2 hwin (image_subset_image subset_union_left h3)
    · rcases endpoints_of_mem_walls h4 with ⟨_, hu, hp1, _⟩; rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
      rw [qSE, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [bqNW, place, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hwin' hEq <;> omega
    · rcases endpoints_of_mem_walls h5 with ⟨_, hu, hp1, hp2⟩; rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
      rw [qSW, occupied_mapStick, mem_image] at hp1 hp2; rcases hp1 with ⟨q1, hq1, hEq1⟩; rcases hp2 with ⟨q2, hq2, hEq2⟩
      have := hQ.b_bounds u0 hu0 q1 hq1; have := hQ.b_bounds u0 hu0 q2 hq2
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [bqNW, place, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hwin' hEq1 hEq2 <;> omega
  · have hmap := faceW_image_mapWall false false true (m, -m) hb
    refine ⟨hmap.1, hmap.2.1, hmap.2.2.1.trans hBW_SE, ?_⟩
    rw [Finset.disjoint_left]; intro w hwin hwW
    have hwin' := hwin; rw [mem_interiorWalls_iff] at hwin'
    rcases hsplit w hwW with h1 | h2 | h3 | h4 | h5
    · by_cases hL : invWall false false true (m, -m) w ∈ Lwalls m
      · exact Finset.disjoint_left.mp hmap.2.2.2 hwin
          (by rw [← mapWall_invWall false false true (m, -m) w]; exact mem_image_of_mem _ (mem_union_right _ hL))
      · rw [mem_Lwalls_iff] at hL
        rcases endpoints_of_mem_walls h1 with ⟨u, hu, hp1, hp2⟩
        rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, invWall, invPt, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, true_and, false_and, or_false, false_or, eq_self] at hp1 hp2 hL <;> have hb1 := hS.s_bounds u hu _ hp1 <;> have hb2 := hS.s_bounds u hu _ hp2 <;> simp only [bqSE, place, Bool.false_eq_true, ↓reduceIte] at hwin' <;> dsimp only at * <;> (rcases not_and_or.mp hL with hL | hL) <;> first | omega | (rcases not_and_or.mp hL with hL | hL <;> omega)
    · rcases endpoints_of_mem_walls h2 with ⟨_, hu, hp1, hp2⟩; rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
      rw [qNE, occupied_mapStick, mem_image] at hp1 hp2; rcases hp1 with ⟨q1, hq1, hEq1⟩; rcases hp2 with ⟨q2, hq2, hEq2⟩
      have := hQ.b_bounds u0 hu0 q1 hq1; have := hQ.b_bounds u0 hu0 q2 hq2
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [bqSE, place, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hwin' hEq1 hEq2 <;> omega
    · rcases endpoints_of_mem_walls h3 with ⟨_, hu, hp1, _⟩; rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
      rw [qNW, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [bqSE, place, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hwin' hEq <;> omega
    · rw [qSE, walls_image_mapStick] at h4
      exact Finset.disjoint_left.mp hmap.2.2.2 hwin (image_subset_image subset_union_left h4)
    · rcases endpoints_of_mem_walls h5 with ⟨_, hu, hp1, _⟩; rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
      rw [qSW, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [bqSE, place, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hwin' hEq <;> omega
  · have hmap := faceW_image_mapWall false true true (-m, -m) hb
    refine ⟨hmap.1, hmap.2.1, hmap.2.2.1.trans hBW_SW, ?_⟩
    rw [Finset.disjoint_left]; intro w hwin hwW
    have hwin' := hwin; rw [mem_interiorWalls_iff] at hwin'
    rcases hsplit w hwW with h1 | h2 | h3 | h4 | h5
    · by_cases hL : invWall false true true (-m, -m) w ∈ Lwalls m
      · exact Finset.disjoint_left.mp hmap.2.2.2 hwin
          (by rw [← mapWall_invWall false true true (-m, -m) w]; exact mem_image_of_mem _ (mem_union_right _ hL))
      · rw [mem_Lwalls_iff] at hL
        rcases endpoints_of_mem_walls h1 with ⟨u, hu, hp1, hp2⟩
        rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, invWall, invPt, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, true_and, false_and, or_false, false_or, eq_self] at hp1 hp2 hL <;> have hb1 := hS.s_bounds u hu _ hp1 <;> have hb2 := hS.s_bounds u hu _ hp2 <;> simp only [bqSW, place, Bool.false_eq_true, ↓reduceIte] at hwin' <;> dsimp only at * <;> (rcases not_and_or.mp hL with hL | hL) <;> first | omega | (rcases not_and_or.mp hL with hL | hL <;> omega)
    · rcases endpoints_of_mem_walls h2 with ⟨_, hu, hp1, _⟩; rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
      rw [qNE, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [bqSW, place, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hwin' hEq <;> omega
    · rcases endpoints_of_mem_walls h3 with ⟨_, hu, hp1, hp2⟩; rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
      rw [qNW, occupied_mapStick, mem_image] at hp1 hp2; rcases hp1 with ⟨q1, hq1, hEq1⟩; rcases hp2 with ⟨q2, hq2, hEq2⟩
      have := hQ.b_bounds u0 hu0 q1 hq1; have := hQ.b_bounds u0 hu0 q2 hq2
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [bqSW, place, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hwin' hEq1 hEq2 <;> omega
    · rcases endpoints_of_mem_walls h4 with ⟨_, hu, hp1, _⟩; rcases mem_image.mp hu with ⟨u0, hu0, rfl⟩
      rw [qSE, occupied_mapStick, mem_image] at hp1; rcases hp1 with ⟨q, hq, hEq⟩; have := hQ.b_bounds u0 hu0 q hq
      rcases w with ⟨⟨x, y⟩, o⟩; cases o <;> simp only [bqSW, place, mapPt, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hwin' hEq <;> omega
    · rw [qSW, walls_image_mapStick] at h5
      exact Finset.disjoint_left.mp hmap.2.2.2 hwin (image_subset_image subset_union_left h5)

/-- Full inductive invariant for the cross decomposition of `stage (2^k)` (`k ≥ 2`). -/
structure SDecompInv (k : ℕ) : Prop where
  all_faces : ∀ g ∈ groupsS k, ∀ b ∈ g, face (2 ^ k) b
  all_cells_in : ∀ g ∈ groupsS k, ∀ b ∈ g, ∀ c, inBox b c → inRect ((2 : ℤ) ^ (k - 1)) c
  cover_cells : ∀ c, inRect ((2 : ℤ) ^ (k - 1)) c → ∃ g ∈ groupsS k, ∃ b ∈ g, inBox b c
  cell_disjoint_groups : ∀ g₁ ∈ groupsS k, ∀ g₂ ∈ groupsS k, g₁ ≠ g₂ →
    ∀ b₁ ∈ g₁, ∀ b₂ ∈ g₂, ∀ c, ¬ (inBox b₁ c ∧ inBox b₂ c)
  hidden_spec : ∀ g ∈ hiddenS k, ∃ s : ℕ, 0 < s ∧ s < k - 1 ∧ g.card = 4 * s ∧ IsHidden s g
  central_not_mem_hidden : central (k - 1) ∉ hiddenS k
  card_filter : ∀ m : ℕ, 1 ≤ m → m ≤ k - 1 →
    ((groupsS k).filter fun g => g.card = 4 * (k - m)).card = 4 ^ (m - 1)
  card_total : (groupsS k).card = (4 ^ (k - 1) - 1) / 3

lemma SDecompInv_two : SDecompInv 2 := by
  have hcent : central 1 = {⟨-1, 1, 1, 2⟩, ⟨-1, -2, 1, -1⟩, ⟨0, -1, 1, 1⟩, ⟨-1, -1, 0, 1⟩} := by
    decide
  have hfaces : ∀ b ∈ central 1, face 4 b := by
    intro b hb; rw [hcent] at hb; simp only [mem_insert, mem_singleton] at hb
    have hdec : face 4 ⟨-1, 1, 1, 2⟩ ∧ face 4 ⟨-1, -2, 1, -1⟩ ∧
        face 4 ⟨0, -1, 1, 1⟩ ∧ face 4 ⟨-1, -1, 0, 1⟩ := by
      refine ⟨⟨by decide, by decide, by decide, by decide⟩,
              ⟨by decide, by decide, by decide, by decide⟩,
              ⟨by decide, by decide, by decide, by decide⟩,
              ⟨by decide, by decide, by decide, by decide⟩⟩
    rcases hb with rfl | rfl | rfl | rfl <;> tauto
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg b hb
    simp only [groupsS, hiddenS_two, insert_empty_eq, mem_singleton] at hg
    subst hg; exact hfaces b hb
  · intro g hg b hb c hc
    simp only [groupsS, hiddenS_two, insert_empty_eq, mem_singleton] at hg
    subst hg; rw [hcent] at hb; simp only [mem_insert, mem_singleton] at hb
    simp only [inBox, inRect] at hc ⊢
    rcases hb with rfl | rfl | rfl | rfl <;> dsimp only at hc <;> norm_num <;> omega
  · intro c hc
    simp only [inRect] at hc; norm_num at hc
    refine ⟨central 1, by simp [groupsS], ?_⟩
    by_cases hy1 : 1 ≤ c.2
    · exact ⟨⟨-1, 1, 1, 2⟩, by rw [hcent]; simp, by simp [inBox]; omega⟩
    · by_cases hy2 : c.2 < -1
      · exact ⟨⟨-1, -2, 1, -1⟩, by rw [hcent]; simp, by simp [inBox]; omega⟩
      · by_cases hx : 0 ≤ c.1
        · exact ⟨⟨0, -1, 1, 1⟩, by rw [hcent]; simp, by simp [inBox]; omega⟩
        · exact ⟨⟨-1, -1, 0, 1⟩, by rw [hcent]; simp, by simp [inBox]; omega⟩
  · intro g₁ hg₁ g₂ hg₂ hne
    simp only [groupsS, hiddenS_two, insert_empty_eq, mem_singleton] at hg₁ hg₂
    exact absurd (hg₁.trans hg₂.symm) hne
  · intro g hg; simp [hiddenS_two] at hg
  · simp [hiddenS_two]
  · intro m hm1 hm2
    have hm : m = 1 := by omega
    subst hm; simp [groupsS, hiddenS_two, filter_singleton, central_card]
  · simp [groupsS, hiddenS_two]

lemma SDecompInv_succ {k : ℕ} (hk : 2 ≤ k) (h : SDecompInv k) : SDecompInv (k + 1) := by
  have hm := two_le_pow_sub_one hk
  have h2m : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := pow_succ_eq_two_mul_int (by omega)
  set m : ℤ := (2 : ℤ) ^ (k - 1) with hm_def
  have h2m1 : (2 : ℤ) ^ (k + 1 - 1) = 2 * m := by rw [Nat.add_sub_cancel]; exact h2m
  have hB := BDecompInv_all k hk
  have hhid := hiddenS_succ k hk
  have hcent_succ : central k = central (k - 1) ∪ centralLayer (k - 1) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [central, range_add_one, biUnion_insert, union_comm]
  -- Pairwise cell disjointness among the 6 sub-regions of Rect (2m)
  have hreg_disj : ∀ c : Pt,
      (inRect m c → ¬ inLPoly m (c.1 - m, c.2 - m) ∧ ¬ inLPoly m (-m - c.1 - 1, c.2 - m) ∧
        ¬ inLPoly m (c.1 - m, -m - c.2 - 1) ∧ ¬ inLPoly m (-m - c.1 - 1, -m - c.2 - 1) ∧
        ∀ b ∈ centralLayer (k - 1), ¬ inBox b c) ∧
      (inLPoly m (c.1 - m, c.2 - m) → ¬ inLPoly m (-m - c.1 - 1, c.2 - m) ∧
        ¬ inLPoly m (c.1 - m, -m - c.2 - 1) ∧ ¬ inLPoly m (-m - c.1 - 1, -m - c.2 - 1) ∧
        ∀ b ∈ centralLayer (k - 1), ¬ inBox b c) ∧
      (inLPoly m (-m - c.1 - 1, c.2 - m) → ¬ inLPoly m (c.1 - m, -m - c.2 - 1) ∧
        ¬ inLPoly m (-m - c.1 - 1, -m - c.2 - 1) ∧ ∀ b ∈ centralLayer (k - 1), ¬ inBox b c) ∧
      (inLPoly m (c.1 - m, -m - c.2 - 1) → ¬ inLPoly m (-m - c.1 - 1, -m - c.2 - 1) ∧
        ∀ b ∈ centralLayer (k - 1), ¬ inBox b c) ∧
      (inLPoly m (-m - c.1 - 1, -m - c.2 - 1) → ∀ b ∈ centralLayer (k - 1), ¬ inBox b c) := by
    intro c
    have hCL : ∀ b ∈ centralLayer (k - 1), inBox b c →
        (-1 ≤ c.1 ∧ c.1 < 1 ∧ m ≤ c.2 ∧ c.2 < 2 * m) ∨
        (-1 ≤ c.1 ∧ c.1 < 1 ∧ -2 * m ≤ c.2 ∧ c.2 < -m) ∨
        (m - 1 ≤ c.1 ∧ c.1 < 2 * m - 1 ∧ -1 ≤ c.2 ∧ c.2 < 1) ∨
        (1 - 2 * m ≤ c.1 ∧ c.1 < 1 - m ∧ -1 ≤ c.2 ∧ c.2 < 1) := by
      intro b hb hc; simp only [centralLayer, mem_insert, mem_singleton] at hb
      simp only [inBox] at hc
      rcases hb with rfl | rfl | rfl | rfl <;> dsimp only at hc <;> omega
    refine ⟨fun h1 => ⟨by simp only [inRect, inLPoly] at h1 ⊢; omega, by simp only [inRect, inLPoly] at h1 ⊢; omega,
        by simp only [inRect, inLPoly] at h1 ⊢; omega, by simp only [inRect, inLPoly] at h1 ⊢; omega,
        fun b hb hc => by have := hCL b hb hc; simp only [inRect] at h1; omega⟩,
      fun h2 => ⟨by simp only [inLPoly] at h2 ⊢; omega, by simp only [inLPoly] at h2 ⊢; omega,
        by simp only [inLPoly] at h2 ⊢; omega, fun b hb hc => by have := hCL b hb hc; simp only [inLPoly] at h2; omega⟩,
      fun h3 => ⟨by simp only [inLPoly] at h3 ⊢; omega, by simp only [inLPoly] at h3 ⊢; omega,
        fun b hb hc => by have := hCL b hb hc; simp only [inLPoly] at h3; omega⟩,
      fun h4 => ⟨by simp only [inLPoly] at h4 ⊢; omega,
        fun b hb hc => by have := hCL b hb hc; simp only [inLPoly] at h4; omega⟩,
      fun h5 b hb hc => by have := hCL b hb hc; simp only [inLPoly] at h5; omega⟩
  have hBcell : ∀ g ∈ groupsB k, ∃ b ∈ g, ∃ c, inBox b c := by
    intro g hg
    have hpos : 0 < g.card := by
      rcases mem_insert.mp hg with rfl | hgf
      · rw [mainB_card]; omega
      · rcases hB.frozen_spec g hgf with ⟨s, hs, _, hcard, _⟩; omega
    rcases Finset.card_pos.mp hpos with ⟨b, hb⟩
    have hf := hB.all_faces g hg b hb
    exact ⟨b, hb, (b.x₀, b.y₀), le_rfl, hf.1, le_rfl, hf.2.1⟩
  -- Pairwise disjointness of the 5 pieces of hiddenS (k + 1)
  have hhid_disj :
      Disjoint (hiddenS k) ((groupsB k).image (Finset.image (bqNE m))) ∧
      Disjoint (hiddenS k) ((groupsB k).image (Finset.image (bqNW m))) ∧
      Disjoint (hiddenS k) ((groupsB k).image (Finset.image (bqSE m))) ∧
      Disjoint (hiddenS k) ((groupsB k).image (Finset.image (bqSW m))) ∧
      Disjoint ((groupsB k).image (Finset.image (bqNE m))) ((groupsB k).image (Finset.image (bqNW m))) ∧
      Disjoint ((groupsB k).image (Finset.image (bqNE m))) ((groupsB k).image (Finset.image (bqSE m))) ∧
      Disjoint ((groupsB k).image (Finset.image (bqNE m))) ((groupsB k).image (Finset.image (bqSW m))) ∧
      Disjoint ((groupsB k).image (Finset.image (bqNW m))) ((groupsB k).image (Finset.image (bqSE m))) ∧
      Disjoint ((groupsB k).image (Finset.image (bqNW m))) ((groupsB k).image (Finset.image (bqSW m))) ∧
      Disjoint ((groupsB k).image (Finset.image (bqSE m))) ((groupsB k).image (Finset.image (bqSW m))) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro g hg1 hg2; rcases mem_image.mp hg2 with ⟨g0, hg0, rfl⟩
      rcases hBcell g0 hg0 with ⟨b0, hb0, c0, hc0⟩
      have h1 := h.all_cells_in _ (mem_insert_of_mem hg1) (bqNE m b0) (mem_image_of_mem _ hb0)
        (c0.1 + m, c0.2 + m) ((inBox_bqNE m b0 _).mpr (by simpa using hc0))
      exact (hreg_disj _).1 h1 |>.1 (by simpa using hB.all_cells_in g0 hg0 b0 hb0 c0 hc0)
    · rw [Finset.disjoint_left]; intro g hg1 hg2; rcases mem_image.mp hg2 with ⟨g0, hg0, rfl⟩
      rcases hBcell g0 hg0 with ⟨b0, hb0, c0, hc0⟩
      have h1 := h.all_cells_in _ (mem_insert_of_mem hg1) (bqNW m b0) (mem_image_of_mem _ hb0)
        (-m - c0.1 - 1, c0.2 + m) ((inBox_bqNW m b0 _).mpr (by convert hc0 using 2 <;> omega))
      exact (hreg_disj _).1 h1 |>.2.1 (by convert hB.all_cells_in g0 hg0 b0 hb0 c0 hc0 using 2 <;> omega)
    · rw [Finset.disjoint_left]; intro g hg1 hg2; rcases mem_image.mp hg2 with ⟨g0, hg0, rfl⟩
      rcases hBcell g0 hg0 with ⟨b0, hb0, c0, hc0⟩
      have h1 := h.all_cells_in _ (mem_insert_of_mem hg1) (bqSE m b0) (mem_image_of_mem _ hb0)
        (c0.1 + m, -m - c0.2 - 1) ((inBox_bqSE m b0 _).mpr (by convert hc0 using 2 <;> omega))
      exact (hreg_disj _).1 h1 |>.2.2.1 (by convert hB.all_cells_in g0 hg0 b0 hb0 c0 hc0 using 2 <;> omega)
    · rw [Finset.disjoint_left]; intro g hg1 hg2; rcases mem_image.mp hg2 with ⟨g0, hg0, rfl⟩
      rcases hBcell g0 hg0 with ⟨b0, hb0, c0, hc0⟩
      have h1 := h.all_cells_in _ (mem_insert_of_mem hg1) (bqSW m b0) (mem_image_of_mem _ hb0)
        (-m - c0.1 - 1, -m - c0.2 - 1) ((inBox_bqSW m b0 _).mpr (by convert hc0 using 2 <;> omega))
      exact (hreg_disj _).1 h1 |>.2.2.2.1 (by convert hB.all_cells_in g0 hg0 b0 hb0 c0 hc0 using 2 <;> omega)
    · rw [Finset.disjoint_left]; intro g hg1 hg2; rcases mem_image.mp hg1 with ⟨g1, hg1', rfl⟩
      rcases mem_image.mp hg2 with ⟨g2, hg2', hEq⟩; rcases hBcell g1 hg1' with ⟨b1, hb1, c1, hc1⟩
      rcases mem_image.mp (hEq ▸ mem_image_of_mem _ hb1) with ⟨b2, hb2, hbEq⟩
      have hc2 := (inBox_bqNW m b2 (c1.1 + m, c1.2 + m)).mp (hbEq ▸ (inBox_bqNE m b1 _).mpr (by simpa using hc1))
      exact (hreg_disj _).2.1 (by simpa using hB.all_cells_in g1 hg1' b1 hb1 c1 hc1) |>.1 (hB.all_cells_in g2 hg2' b2 hb2 _ hc2)
    · rw [Finset.disjoint_left]; intro g hg1 hg2; rcases mem_image.mp hg1 with ⟨g1, hg1', rfl⟩
      rcases mem_image.mp hg2 with ⟨g2, hg2', hEq⟩; rcases hBcell g1 hg1' with ⟨b1, hb1, c1, hc1⟩
      rcases mem_image.mp (hEq ▸ mem_image_of_mem _ hb1) with ⟨b2, hb2, hbEq⟩
      have hc2 := (inBox_bqSE m b2 (c1.1 + m, c1.2 + m)).mp (hbEq ▸ (inBox_bqNE m b1 _).mpr (by simpa using hc1))
      exact (hreg_disj _).2.1 (by simpa using hB.all_cells_in g1 hg1' b1 hb1 c1 hc1) |>.2.1 (hB.all_cells_in g2 hg2' b2 hb2 _ hc2)
    · rw [Finset.disjoint_left]; intro g hg1 hg2; rcases mem_image.mp hg1 with ⟨g1, hg1', rfl⟩
      rcases mem_image.mp hg2 with ⟨g2, hg2', hEq⟩; rcases hBcell g1 hg1' with ⟨b1, hb1, c1, hc1⟩
      rcases mem_image.mp (hEq ▸ mem_image_of_mem _ hb1) with ⟨b2, hb2, hbEq⟩
      have hc2 := (inBox_bqSW m b2 (c1.1 + m, c1.2 + m)).mp (hbEq ▸ (inBox_bqNE m b1 _).mpr (by simpa using hc1))
      exact (hreg_disj _).2.1 (by simpa using hB.all_cells_in g1 hg1' b1 hb1 c1 hc1) |>.2.2.1 (hB.all_cells_in g2 hg2' b2 hb2 _ hc2)
    · rw [Finset.disjoint_left]; intro g hg1 hg2; rcases mem_image.mp hg1 with ⟨g1, hg1', rfl⟩
      rcases mem_image.mp hg2 with ⟨g2, hg2', hEq⟩; rcases hBcell g1 hg1' with ⟨b1, hb1, c1, hc1⟩
      rcases mem_image.mp (hEq ▸ mem_image_of_mem _ hb1) with ⟨b2, hb2, hbEq⟩
      have hc2 := (inBox_bqSE m b2 (-m - c1.1 - 1, c1.2 + m)).mp (hbEq ▸ (inBox_bqNW m b1 _).mpr (by convert hc1 using 2 <;> omega))
      exact (hreg_disj _).2.2.1 (by convert hB.all_cells_in g1 hg1' b1 hb1 c1 hc1 using 2 <;> omega) |>.1 (hB.all_cells_in g2 hg2' b2 hb2 _ hc2)
    · rw [Finset.disjoint_left]; intro g hg1 hg2; rcases mem_image.mp hg1 with ⟨g1, hg1', rfl⟩
      rcases mem_image.mp hg2 with ⟨g2, hg2', hEq⟩; rcases hBcell g1 hg1' with ⟨b1, hb1, c1, hc1⟩
      rcases mem_image.mp (hEq ▸ mem_image_of_mem _ hb1) with ⟨b2, hb2, hbEq⟩
      have hc2 := (inBox_bqSW m b2 (-m - c1.1 - 1, c1.2 + m)).mp (hbEq ▸ (inBox_bqNW m b1 _).mpr (by convert hc1 using 2 <;> omega))
      exact (hreg_disj _).2.2.1 (by convert hB.all_cells_in g1 hg1' b1 hb1 c1 hc1 using 2 <;> omega) |>.2.1 (hB.all_cells_in g2 hg2' b2 hb2 _ hc2)
    · rw [Finset.disjoint_left]; intro g hg1 hg2; rcases mem_image.mp hg1 with ⟨g1, hg1', rfl⟩
      rcases mem_image.mp hg2 with ⟨g2, hg2', hEq⟩; rcases hBcell g1 hg1' with ⟨b1, hb1, c1, hc1⟩
      rcases mem_image.mp (hEq ▸ mem_image_of_mem _ hb1) with ⟨b2, hb2, hbEq⟩
      have hc2 := (inBox_bqSW m b2 (c1.1 + m, -m - c1.2 - 1)).mp (hbEq ▸ (inBox_bqSE m b1 _).mpr (by convert hc1 using 2 <;> omega))
      exact (hreg_disj _).2.2.2.1 (by convert hB.all_cells_in g1 hg1' b1 hb1 c1 hc1 using 2 <;> omega) |>.1 (hB.all_cells_in g2 hg2' b2 hb2 _ hc2)
  have hhid_spec : ∀ g ∈ hiddenS (k + 1), ∃ s : ℕ, 0 < s ∧ s < k ∧ g.card = 4 * s ∧ IsHidden s g := by
    intro g hg; rw [hhid] at hg; simp only [mem_union, mem_image] at hg
    rcases hg with (((h1 | ⟨g0, hg0, rfl⟩) | ⟨g0, hg0, rfl⟩) | ⟨g0, hg0, rfl⟩) | ⟨g0, hg0, rfl⟩
    · rcases h.hidden_spec g h1 with ⟨s, hs1, hs2, hcard, hhid'⟩; exact ⟨s, hs1, by omega, hcard, hhid'⟩
    · rcases mem_insert.mp hg0 with rfl | hgf
      · exact ⟨k - 1, by omega, by omega, by dsimp only [bNE, bNW, bSE, bqNE, bqNW, bqSE, bqSW]; rw [card_image_of_injective _ (place_injective _ _ _ _), mainB_card], isHidden_image_place (isHidden_mainB k) _ _ _ _⟩
      · rcases hB.frozen_spec g0 hgf with ⟨s, hs1, hs2, hcard, hhid'⟩
        exact ⟨s, hs1, by omega, by dsimp only [bNE, bNW, bSE, bqNE, bqNW, bqSE, bqSW]; rw [card_image_of_injective _ (place_injective _ _ _ _), hcard], isHidden_image_place hhid' _ _ _ _⟩
    · rcases mem_insert.mp hg0 with rfl | hgf
      · exact ⟨k - 1, by omega, by omega, by dsimp only [bNE, bNW, bSE, bqNE, bqNW, bqSE, bqSW]; rw [card_image_of_injective _ (place_injective _ _ _ _), mainB_card], isHidden_image_place (isHidden_mainB k) _ _ _ _⟩
      · rcases hB.frozen_spec g0 hgf with ⟨s, hs1, hs2, hcard, hhid'⟩
        exact ⟨s, hs1, by omega, by dsimp only [bNE, bNW, bSE, bqNE, bqNW, bqSE, bqSW]; rw [card_image_of_injective _ (place_injective _ _ _ _), hcard], isHidden_image_place hhid' _ _ _ _⟩
    · rcases mem_insert.mp hg0 with rfl | hgf
      · exact ⟨k - 1, by omega, by omega, by dsimp only [bNE, bNW, bSE, bqNE, bqNW, bqSE, bqSW]; rw [card_image_of_injective _ (place_injective _ _ _ _), mainB_card], isHidden_image_place (isHidden_mainB k) _ _ _ _⟩
      · rcases hB.frozen_spec g0 hgf with ⟨s, hs1, hs2, hcard, hhid'⟩
        exact ⟨s, hs1, by omega, by dsimp only [bNE, bNW, bSE, bqNE, bqNW, bqSE, bqSW]; rw [card_image_of_injective _ (place_injective _ _ _ _), hcard], isHidden_image_place hhid' _ _ _ _⟩
    · rcases mem_insert.mp hg0 with rfl | hgf
      · exact ⟨k - 1, by omega, by omega, by dsimp only [bNE, bNW, bSE, bqNE, bqNW, bqSE, bqSW]; rw [card_image_of_injective _ (place_injective _ _ _ _), mainB_card], isHidden_image_place (isHidden_mainB k) _ _ _ _⟩
      · rcases hB.frozen_spec g0 hgf with ⟨s, hs1, hs2, hcard, hhid'⟩
        exact ⟨s, hs1, by omega, by dsimp only [bNE, bNW, bSE, bqNE, bqNW, bqSE, bqSW]; rw [card_image_of_injective _ (place_injective _ _ _ _), hcard], isHidden_image_place hhid' _ _ _ _⟩
  have hcent_not_mem : central k ∉ hiddenS (k + 1) := by
    intro hmem; rcases hhid_spec _ hmem with ⟨s, _, hs2, hcard, _⟩; rw [central_card] at hcard; omega
  have hinj_img : ∀ sw fx fy p, Function.Injective (Finset.image (place sw fx fy p)) :=
    fun sw fx fy p => Finset.image_injective (place_injective sw fx fy p)
  have hpow_le : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
  refine ⟨?_, ?_, ?_, ?_, by simpa using hhid_spec, by simpa using hcent_not_mem, ?_, ?_⟩
  · -- all_faces
    intro g hg b hb
    simp only [groupsS, Nat.add_sub_cancel, mem_insert] at hg
    rcases hg with rfl | hgh
    · rw [hcent_succ, mem_union] at hb
      rcases hb with hb1 | hb2
      · exact face_mono hpow_le (h.all_faces _ (mem_insert_self _ _) b hb1)
      · exact face_centralLayer_stage hk hb2
    · rw [hhid] at hgh; simp only [mem_union, mem_image] at hgh
      rcases hgh with (((h1 | ⟨g0, hg0, rfl⟩) | ⟨g0, hg0, rfl⟩) | ⟨g0, hg0, rfl⟩) | ⟨g0, hg0, rfl⟩
      · exact face_mono hpow_le (h.all_faces g (mem_insert_of_mem h1) b hb)
      · rcases mem_image.mp hb with ⟨b0, hb0, rfl⟩
        exact (face_BW_to_stage hk (hB.all_faces g0 hg0 b0 hb0) (hB.all_cells_in g0 hg0 b0 hb0)).1
      · rcases mem_image.mp hb with ⟨b0, hb0, rfl⟩
        exact (face_BW_to_stage hk (hB.all_faces g0 hg0 b0 hb0) (hB.all_cells_in g0 hg0 b0 hb0)).2.1
      · rcases mem_image.mp hb with ⟨b0, hb0, rfl⟩
        exact (face_BW_to_stage hk (hB.all_faces g0 hg0 b0 hb0) (hB.all_cells_in g0 hg0 b0 hb0)).2.2.1
      · rcases mem_image.mp hb with ⟨b0, hb0, rfl⟩
        exact (face_BW_to_stage hk (hB.all_faces g0 hg0 b0 hb0) (hB.all_cells_in g0 hg0 b0 hb0)).2.2.2
  · -- all_cells_in
    intro g hg b hb c hc
    simp only [groupsS, Nat.add_sub_cancel, h2m, mem_insert] at hg ⊢
    rcases hg with rfl | hgh
    · rw [hcent_succ, mem_union] at hb
      rcases hb with hb1 | hb2
      · have := h.all_cells_in _ (mem_insert_self _ _) b hb1 c hc; simp only [inRect] at this ⊢; omega
      · simp only [centralLayer, mem_insert, mem_singleton] at hb2
        simp only [inBox, inRect] at hc ⊢; rcases hb2 with rfl | rfl | rfl | rfl <;> dsimp only at hc <;> omega
    · rw [hhid] at hgh; simp only [mem_union, mem_image] at hgh
      rcases hgh with (((h1 | ⟨g0, hg0, rfl⟩) | ⟨g0, hg0, rfl⟩) | ⟨g0, hg0, rfl⟩) | ⟨g0, hg0, rfl⟩
      · have := h.all_cells_in g (mem_insert_of_mem h1) b hb c hc; simp only [inRect] at this ⊢; omega
      · rcases mem_image.mp hb with ⟨b0, hb0, rfl⟩
        have := hB.all_cells_in g0 hg0 b0 hb0 _ ((inBox_bqNE m b0 c).mp hc); simp only [inLPoly, inRect] at this ⊢; omega
      · rcases mem_image.mp hb with ⟨b0, hb0, rfl⟩
        have := hB.all_cells_in g0 hg0 b0 hb0 _ ((inBox_bqNW m b0 c).mp hc); simp only [inLPoly, inRect] at this ⊢; omega
      · rcases mem_image.mp hb with ⟨b0, hb0, rfl⟩
        have := hB.all_cells_in g0 hg0 b0 hb0 _ ((inBox_bqSE m b0 c).mp hc); simp only [inLPoly, inRect] at this ⊢; omega
      · rcases mem_image.mp hb with ⟨b0, hb0, rfl⟩
        have := hB.all_cells_in g0 hg0 b0 hb0 _ ((inBox_bqSW m b0 c).mp hc); simp only [inLPoly, inRect] at this ⊢; omega
  · -- cover_cells
    intro c hc
    simp only [Nat.add_sub_cancel, h2m] at hc
    by_cases h1 : inRect m c
    · rcases h.cover_cells c h1 with ⟨g, hg, b, hb, hbc⟩
      rcases mem_insert.mp hg with rfl | hgh
      · exact ⟨central k, by simp [groupsS], b, by rw [hcent_succ]; exact mem_union_left _ hb, hbc⟩
      · exact ⟨g, by simp [groupsS]; right; rw [hhid]; simp [hgh], b, hb, hbc⟩
    · by_cases h2 : inLPoly m (c.1 - m, c.2 - m)
      · rcases hB.cover_cells _ h2 with ⟨g, hg, b, hb, hbc⟩
        exact ⟨g.image (bqNE m), by simp [groupsS]; right; rw [hhid]; simp [mem_image_of_mem _ hg, m],
          bqNE m b, mem_image_of_mem _ hb, (inBox_bqNE m b c).mpr hbc⟩
      · by_cases h3 : inLPoly m (-m - c.1 - 1, c.2 - m)
        · rcases hB.cover_cells _ h3 with ⟨g, hg, b, hb, hbc⟩
          exact ⟨g.image (bqNW m), by simp [groupsS]; right; rw [hhid]; simp [mem_image_of_mem _ hg, m],
            bqNW m b, mem_image_of_mem _ hb, (inBox_bqNW m b c).mpr hbc⟩
        · by_cases h4 : inLPoly m (c.1 - m, -m - c.2 - 1)
          · rcases hB.cover_cells _ h4 with ⟨g, hg, b, hb, hbc⟩
            exact ⟨g.image (bqSE m), by simp [groupsS]; right; rw [hhid]; simp [mem_image_of_mem _ hg, m],
              bqSE m b, mem_image_of_mem _ hb, (inBox_bqSE m b c).mpr hbc⟩
          · by_cases h5 : inLPoly m (-m - c.1 - 1, -m - c.2 - 1)
            · rcases hB.cover_cells _ h5 with ⟨g, hg, b, hb, hbc⟩
              exact ⟨g.image (bqSW m), by simp [groupsS]; right; rw [hhid]; simp [mem_image_of_mem _ hg, m],
                bqSW m b, mem_image_of_mem _ hb, (inBox_bqSW m b c).mpr hbc⟩
            · refine ⟨central k, by simp [groupsS], ?_⟩
              simp only [inRect] at hc h1
              have h2a : ¬ (1 ≤ c.1 ∧ c.1 < 2 * m - 1 ∧ m ≤ c.2 ∧ c.2 < 2 * m) := fun h => h2 (Or.inl (by omega))
              have h2b : ¬ (m - 1 ≤ c.1 ∧ c.1 < 2 * m - 1 ∧ 1 ≤ c.2 ∧ c.2 < m) := fun h => h2 (Or.inr (by omega))
              have h3a : ¬ (-(2 * m - 1) ≤ c.1 ∧ c.1 < -1 ∧ m ≤ c.2 ∧ c.2 < 2 * m) := fun h => h3 (Or.inl (by omega))
              have h3b : ¬ (-(2 * m - 1) ≤ c.1 ∧ c.1 < -(m - 1) ∧ 1 ≤ c.2 ∧ c.2 < m) := fun h => h3 (Or.inr (by omega))
              have h4a : ¬ (1 ≤ c.1 ∧ c.1 < 2 * m - 1 ∧ -2 * m ≤ c.2 ∧ c.2 < -m) := fun h => h4 (Or.inl (by omega))
              have h4b : ¬ (m - 1 ≤ c.1 ∧ c.1 < 2 * m - 1 ∧ -m ≤ c.2 ∧ c.2 < -1) := fun h => h4 (Or.inr (by omega))
              have h5a : ¬ (-(2 * m - 1) ≤ c.1 ∧ c.1 < -1 ∧ -2 * m ≤ c.2 ∧ c.2 < -m) := fun h => h5 (Or.inl (by omega))
              have h5b : ¬ (-(2 * m - 1) ≤ c.1 ∧ c.1 < -(m - 1) ∧ -m ≤ c.2 ∧ c.2 < -1) := fun h => h5 (Or.inr (by omega))
              by_cases ha : -1 ≤ c.1 ∧ c.1 < 1 ∧ m ≤ c.2 ∧ c.2 < 2 * m
              · exact ⟨⟨-1, m, 1, 2 * m⟩, by rw [hcent_succ]; exact mem_union_right _ (by simp [centralLayer, m]), by simp [inBox]; omega⟩
              · by_cases hb' : -1 ≤ c.1 ∧ c.1 < 1 ∧ -2 * m ≤ c.2 ∧ c.2 < -m
                · exact ⟨⟨-1, -2 * m, 1, -m⟩, by rw [hcent_succ]; exact mem_union_right _ (by simp [centralLayer, m]), by simp [inBox]; omega⟩
                · by_cases hc' : m - 1 ≤ c.1 ∧ c.1 < 2 * m - 1 ∧ -1 ≤ c.2 ∧ c.2 < 1
                  · exact ⟨⟨m - 1, -1, 2 * m - 1, 1⟩, by rw [hcent_succ]; exact mem_union_right _ (by simp [centralLayer, m]), by simp [inBox]; omega⟩
                  · have hgoal : 1 - 2 * m ≤ c.1 ∧ c.1 < 1 - m ∧ -1 ≤ c.2 ∧ c.2 < 1 := by
                      by_cases hy1 : m ≤ c.2
                      · by_cases hx1 : c.1 < -1
                        · exact absurd ⟨by omega, hx1, hy1, by omega⟩ h3a
                        · by_cases hx2 : c.1 < 1
                          · exact absurd ⟨by omega, hx2, hy1, by omega⟩ ha
                          · exact absurd ⟨by omega, by omega, hy1, by omega⟩ h2a
                      · by_cases hy2 : c.2 < -m
                        · by_cases hx1 : c.1 < -1
                          · exact absurd ⟨by omega, hx1, by omega, hy2⟩ h5a
                          · by_cases hx2 : c.1 < 1
                            · exact absurd ⟨by omega, hx2, by omega, hy2⟩ hb'
                            · exact absurd ⟨by omega, by omega, by omega, hy2⟩ h4a
                        · by_cases hx1 : c.1 < 1 - m
                          · by_cases hy3 : 1 ≤ c.2
                            · exact absurd ⟨by omega, by omega, hy3, by omega⟩ h3b
                            · by_cases hy4 : c.2 < -1
                              · exact absurd ⟨by omega, by omega, by omega, hy4⟩ h5b
                              · omega
                          · by_cases hx2 : c.1 < m - 1
                            · exact absurd ⟨by omega, hx2, by omega, by omega⟩ h1
                            · by_cases hy3 : 1 ≤ c.2
                              · exact absurd ⟨by omega, by omega, hy3, by omega⟩ h2b
                              · by_cases hy4 : c.2 < -1
                                · exact absurd ⟨by omega, by omega, by omega, hy4⟩ h4b
                                · exact absurd ⟨by omega, by omega, by omega, by omega⟩ hc'
                    exact ⟨⟨1 - 2 * m, -1, 1 - m, 1⟩, by rw [hcent_succ]; exact mem_union_right _ (by simp [centralLayer, m]), by simp [inBox]; omega⟩
  · -- cell_disjoint_groups
    intro g1 hg1 g2 hg2 hne b1 hb1 b2 hb2 c ⟨hc1, hc2⟩
    have hclass : ∀ g ∈ groupsS (k + 1), ∀ b ∈ g, inBox b c →
        (g = central k ∧ (b ∈ central (k - 1) ∧ inRect m c ∨ b ∈ centralLayer (k - 1))) ∨
        (g ∈ hiddenS k ∧ inRect m c) ∨
        (∃ g0 ∈ groupsB k, g = g0.image (bqNE m) ∧ inLPoly m (c.1 - m, c.2 - m) ∧ ∃ b0 ∈ g0, inBox b0 (c.1 - m, c.2 - m)) ∨
        (∃ g0 ∈ groupsB k, g = g0.image (bqNW m) ∧ inLPoly m (-m - c.1 - 1, c.2 - m) ∧ ∃ b0 ∈ g0, inBox b0 (-m - c.1 - 1, c.2 - m)) ∨
        (∃ g0 ∈ groupsB k, g = g0.image (bqSE m) ∧ inLPoly m (c.1 - m, -m - c.2 - 1) ∧ ∃ b0 ∈ g0, inBox b0 (c.1 - m, -m - c.2 - 1)) ∨
        (∃ g0 ∈ groupsB k, g = g0.image (bqSW m) ∧ inLPoly m (-m - c.1 - 1, -m - c.2 - 1) ∧ ∃ b0 ∈ g0, inBox b0 (-m - c.1 - 1, -m - c.2 - 1)) := by
      intro g hg b hb hc
      simp only [groupsS, Nat.add_sub_cancel, mem_insert] at hg
      rcases hg with rfl | hgh
      · left; refine ⟨rfl, ?_⟩; rw [hcent_succ, mem_union] at hb
        rcases hb with hb1' | hb2'
        · exact Or.inl ⟨hb1', h.all_cells_in _ (mem_insert_self _ _) b hb1' c hc⟩
        · exact Or.inr hb2'
      · rw [hhid] at hgh; simp only [mem_union, mem_image] at hgh
        rcases hgh with (((h1 | ⟨g0, hg0, rfl⟩) | ⟨g0, hg0, rfl⟩) | ⟨g0, hg0, rfl⟩) | ⟨g0, hg0, rfl⟩
        · exact Or.inr (Or.inl ⟨h1, h.all_cells_in g (mem_insert_of_mem h1) b hb c hc⟩)
        · rcases mem_image.mp hb with ⟨b0, hb0, rfl⟩; have hc0 := (inBox_bqNE m b0 c).mp hc
          exact Or.inr (Or.inr (Or.inl ⟨g0, hg0, rfl, hB.all_cells_in g0 hg0 b0 hb0 _ hc0, b0, hb0, hc0⟩))
        · rcases mem_image.mp hb with ⟨b0, hb0, rfl⟩; have hc0 := (inBox_bqNW m b0 c).mp hc
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨g0, hg0, rfl, hB.all_cells_in g0 hg0 b0 hb0 _ hc0, b0, hb0, hc0⟩)))
        · rcases mem_image.mp hb with ⟨b0, hb0, rfl⟩; have hc0 := (inBox_bqSE m b0 c).mp hc
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g0, hg0, rfl, hB.all_cells_in g0 hg0 b0 hb0 _ hc0, b0, hb0, hc0⟩))))
        · rcases mem_image.mp hb with ⟨b0, hb0, rfl⟩; have hc0 := (inBox_bqSW m b0 c).mp hc
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨g0, hg0, rfl, hB.all_cells_in g0 hg0 b0 hb0 _ hc0, b0, hb0, hc0⟩))))
    have hd := hreg_disj c
    rcases hclass g1 hg1 b1 hb1 hc1 with ⟨rfl, h1 | h1⟩ | ⟨hf1, hl1⟩ | ⟨a1, ha1, rfl, hl1, x1, hx1, hcx1⟩ | ⟨a1, ha1, rfl, hl1, x1, hx1, hcx1⟩ | ⟨a1, ha1, rfl, hl1, x1, hx1, hcx1⟩ | ⟨a1, ha1, rfl, hl1, x1, hx1, hcx1⟩ <;>
    rcases hclass g2 hg2 b2 hb2 hc2 with ⟨rfl, h2 | h2⟩ | ⟨hf2, hl2⟩ | ⟨a2, ha2, rfl, hl2, x2, hx2, hcx2⟩ | ⟨a2, ha2, rfl, hl2, x2, hx2, hcx2⟩ | ⟨a2, ha2, rfl, hl2, x2, hx2, hcx2⟩ | ⟨a2, ha2, rfl, hl2, x2, hx2, hcx2⟩
    · exact hne rfl
    · exact hne rfl
    · exact h.cell_disjoint_groups _ (mem_insert_self _ _) g2 (mem_insert_of_mem hf2) (fun hEq => h.central_not_mem_hidden (hEq ▸ hf2)) b1 h1.1 b2 hb2 c ⟨hc1, hc2⟩
    · exact (hd.1 h1.2).1 hl2
    · exact (hd.1 h1.2).2.1 hl2
    · exact (hd.1 h1.2).2.2.1 hl2
    · exact (hd.1 h1.2).2.2.2.1 hl2
    · exact hne rfl
    · exact hne rfl
    · exact (hd.1 hl2).2.2.2.2 b1 h1 hc1
    · exact (hd.2.1 hl2).2.2.2 b1 h1 hc1
    · exact (hd.2.2.1 hl2).2.2 b1 h1 hc1
    · exact (hd.2.2.2.1 hl2).2 b1 h1 hc1
    · exact hd.2.2.2.2 hl2 b1 h1 hc1
    · exact h.cell_disjoint_groups g1 (mem_insert_of_mem hf1) _ (mem_insert_self _ _) (fun hEq => h.central_not_mem_hidden (hEq ▸ hf1)) b1 hb1 b2 h2.1 c ⟨hc1, hc2⟩
    · exact (hd.1 hl1).2.2.2.2 b2 h2 hc2
    · exact h.cell_disjoint_groups g1 (mem_insert_of_mem hf1) g2 (mem_insert_of_mem hf2) hne b1 hb1 b2 hb2 c ⟨hc1, hc2⟩
    · exact (hd.1 hl1).1 hl2
    · exact (hd.1 hl1).2.1 hl2
    · exact (hd.1 hl1).2.2.1 hl2
    · exact (hd.1 hl1).2.2.2.1 hl2
    · exact (hd.1 h2.2).1 hl1
    · exact (hd.2.1 hl1).2.2.2 b2 h2 hc2
    · exact (hd.1 hl2).1 hl1
    · exact hB.cell_disjoint_groups a1 ha1 a2 ha2 (fun hEq => hne (by rw [hEq])) x1 hx1 x2 hx2 _ ⟨hcx1, hcx2⟩
    · exact (hd.2.1 hl1).1 hl2
    · exact (hd.2.1 hl1).2.1 hl2
    · exact (hd.2.1 hl1).2.2.1 hl2
    · exact (hd.1 h2.2).2.1 hl1
    · exact (hd.2.2.1 hl1).2.2 b2 h2 hc2
    · exact (hd.1 hl2).2.1 hl1
    · exact (hd.2.1 hl2).1 hl1
    · exact hB.cell_disjoint_groups a1 ha1 a2 ha2 (fun hEq => hne (by rw [hEq])) x1 hx1 x2 hx2 _ ⟨hcx1, hcx2⟩
    · exact (hd.2.2.1 hl1).1 hl2
    · exact (hd.2.2.1 hl1).2.1 hl2
    · exact (hd.1 h2.2).2.2.1 hl1
    · exact (hd.2.2.2.1 hl1).2 b2 h2 hc2
    · exact (hd.1 hl2).2.2.1 hl1
    · exact (hd.2.1 hl2).2.1 hl1
    · exact (hd.2.2.1 hl2).1 hl1
    · exact hB.cell_disjoint_groups a1 ha1 a2 ha2 (fun hEq => hne (by rw [hEq])) x1 hx1 x2 hx2 _ ⟨hcx1, hcx2⟩
    · exact (hd.2.2.2.1 hl1).1 hl2
    · exact (hd.1 h2.2).2.2.2.1 hl1
    · exact hd.2.2.2.2 hl1 b2 h2 hc2
    · exact (hd.1 hl2).2.2.2.1 hl1
    · exact (hd.2.1 hl2).2.2.1 hl1
    · exact (hd.2.2.1 hl2).2.1 hl1
    · exact (hd.2.2.2.1 hl2).1 hl1
    · exact hB.cell_disjoint_groups a1 ha1 a2 ha2 (fun hEq => hne (by rw [hEq])) x1 hx1 x2 hx2 _ ⟨hcx1, hcx2⟩
  · -- card_filter
    intro m' hm1 hm2
    simp only [Nat.add_sub_cancel] at hm2 ⊢
    by_cases hm_one : m' = 1
    · subst hm_one
      have hhid0 : ((hiddenS (k + 1)).filter fun g => g.card = 4 * k).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro g hg; rcases hhid_spec g hg with ⟨s, _, hs2, hcard, _⟩; omega
      rw [groupsS, Nat.add_sub_cancel, filter_insert, if_pos (central_card k)]
      have : (hiddenS (k + 1)).filter (fun g => g.card = 4 * k) = ∅ := card_eq_zero.mp hhid0
      rw [this]; simp
    · set s := k + 1 - m'
      have hs1 : 1 ≤ s := by omega
      have hs_lt : s < k := by omega
      have hfilt_cent : (central k).card ≠ 4 * s := by rw [central_card]; omega
      rw [groupsS, Nat.add_sub_cancel, filter_insert, if_neg hfilt_cent, hhid]
      rw [filter_union, filter_union, filter_union, filter_union]
      have hcard_u :
          (((hiddenS k).filter fun g => g.card = 4 * s) ∪
            (((groupsB k).image (Finset.image (bqNE m))).filter fun g => g.card = 4 * s) ∪
            (((groupsB k).image (Finset.image (bqNW m))).filter fun g => g.card = 4 * s) ∪
            (((groupsB k).image (Finset.image (bqSE m))).filter fun g => g.card = 4 * s) ∪
            (((groupsB k).image (Finset.image (bqSW m))).filter fun g => g.card = 4 * s)).card =
          ((hiddenS k).filter fun g => g.card = 4 * s).card +
          (((groupsB k).image (Finset.image (bqNE m))).filter fun g => g.card = 4 * s).card +
          (((groupsB k).image (Finset.image (bqNW m))).filter fun g => g.card = 4 * s).card +
          (((groupsB k).image (Finset.image (bqSE m))).filter fun g => g.card = 4 * s).card +
          (((groupsB k).image (Finset.image (bqSW m))).filter fun g => g.card = 4 * s).card := by
        have d12 := hhid_disj.1.mono (filter_subset (fun g : Finset Box => g.card = 4 * s) _) (filter_subset (fun g : Finset Box => g.card = 4 * s) _)
        have d12_3 := Finset.disjoint_union_left.mpr ⟨hhid_disj.2.1.mono (filter_subset (fun g : Finset Box => g.card = 4 * s) _) (filter_subset (fun g : Finset Box => g.card = 4 * s) _),
          hhid_disj.2.2.2.2.1.mono (filter_subset (fun g : Finset Box => g.card = 4 * s) _) (filter_subset (fun g : Finset Box => g.card = 4 * s) _)⟩
        have d123_4 := Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
            ⟨hhid_disj.2.2.1.mono (filter_subset (fun g : Finset Box => g.card = 4 * s) _) (filter_subset (fun g : Finset Box => g.card = 4 * s) _),
             hhid_disj.2.2.2.2.2.1.mono (filter_subset (fun g : Finset Box => g.card = 4 * s) _) (filter_subset (fun g : Finset Box => g.card = 4 * s) _)⟩,
          hhid_disj.2.2.2.2.2.2.2.1.mono (filter_subset (fun g : Finset Box => g.card = 4 * s) _) (filter_subset (fun g : Finset Box => g.card = 4 * s) _)⟩
        have d1234_5 := Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_left.mpr
              ⟨hhid_disj.2.2.2.1.mono (filter_subset (fun g : Finset Box => g.card = 4 * s) _) (filter_subset (fun g : Finset Box => g.card = 4 * s) _),
               hhid_disj.2.2.2.2.2.2.1.mono (filter_subset (fun g : Finset Box => g.card = 4 * s) _) (filter_subset (fun g : Finset Box => g.card = 4 * s) _)⟩,
             hhid_disj.2.2.2.2.2.2.2.2.1.mono (filter_subset (fun g : Finset Box => g.card = 4 * s) _) (filter_subset (fun g : Finset Box => g.card = 4 * s) _)⟩,
          hhid_disj.2.2.2.2.2.2.2.2.2.mono (filter_subset (fun g : Finset Box => g.card = 4 * s) _) (filter_subset (fun g : Finset Box => g.card = 4 * s) _)⟩
        rw [card_union_of_disjoint d1234_5, card_union_of_disjoint d123_4, card_union_of_disjoint d12_3, card_union_of_disjoint d12]
      rw [hcard_u]
      have himg_filt : ∀ sw fx fy p,
          (((groupsB k).image (Finset.image (place sw fx fy p))).filter fun g => g.card = 4 * s).card =
          ((groupsB k).filter fun g => g.card = 4 * s).card := by
        intro sw fx fy p
        rw [filter_image, card_image_of_injective _ (hinj_img sw fx fy p)]
        congr 1; ext g; simp [card_image_of_injective _ (place_injective sw fx fy p)]
      dsimp only [bqNE, bqNW, bqSE, bqSW]
      rw [himg_filt, himg_filt, himg_filt, himg_filt]
      by_cases hm_two : m' = 2
      · subst hm_two
        have hs_eq : s = k - 1 := by omega
        have hhid0 : ((hiddenS k).filter fun g => g.card = 4 * s).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]
          intro g hg; rcases h.hidden_spec g hg with ⟨s', _, hs', hcard, _⟩; omega
        have hB1 : ((groupsB k).filter fun g => g.card = 4 * s).card = 1 := by
          rw [groupsB, filter_insert, if_pos (by rw [mainB_card, hs_eq])]
          have hf0 : (frozenB k).filter (fun g => g.card = 4 * s) = ∅ := by
            rw [filter_eq_empty_iff]; intro g hg; rcases hB.frozen_spec g hg with ⟨s', _, hs', hcard, _⟩; omega
          rw [hf0]; simp
        rw [hhid0, hB1]; norm_num
      · have hs_le : s ≤ k - 2 := by omega
        have hhid_eq : ((hiddenS k).filter fun g => g.card = 4 * s).card =
            ((groupsS k).filter fun g => g.card = 4 * (k - (m' - 1))).card := by
          have hs_m : k - (m' - 1) = s := by omega
          rw [hs_m, groupsS, filter_insert, if_neg (by rw [central_card]; omega)]
        rw [hhid_eq, h.card_filter (m' - 1) (by omega) (by omega), hB.card_filter s hs1 hs_le]
        have he1 : k - 2 - s = m' - 3 := by omega
        have he2 : m' - 1 - 1 = m' - 2 := by omega
        have he3 : m' - 1 = (m' - 2) + 1 := by omega
        have he4 : m' - 2 = (m' - 3) + 1 := by omega
        rw [he1, he2, he3, he4, pow_succ, pow_succ]
        ring
  · -- card_total
    rw [groupsS, Nat.add_sub_cancel, card_insert_of_notMem hcent_not_mem, hhid]
    have d12_3 := Finset.disjoint_union_left.mpr ⟨hhid_disj.2.1, hhid_disj.2.2.2.2.1⟩
    have d123_4 := Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hhid_disj.2.2.1, hhid_disj.2.2.2.2.2.1⟩,
      hhid_disj.2.2.2.2.2.2.2.1⟩
    have d1234_5 := Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hhid_disj.2.2.2.1, hhid_disj.2.2.2.2.2.2.1⟩,
         hhid_disj.2.2.2.2.2.2.2.2.1⟩,
      hhid_disj.2.2.2.2.2.2.2.2.2⟩
    rw [card_union_of_disjoint d1234_5, card_union_of_disjoint d123_4, card_union_of_disjoint d12_3,
        card_union_of_disjoint hhid_disj.1]
    dsimp only [bqNE, bqNW, bqSE, bqSW]
    rw [card_image_of_injective _ (hinj_img _ _ _ _), card_image_of_injective _ (hinj_img _ _ _ _),
        card_image_of_injective _ (hinj_img _ _ _ _), card_image_of_injective _ (hinj_img _ _ _ _)]
    have hhid_card : (hiddenS k).card + 1 = (groupsS k).card := by
      have := card_insert_of_notMem h.central_not_mem_hidden
      rw [← groupsS] at this; omega
    have hBtot := hB.card_total
    have hStot := h.card_total
    have hpow_div : 3 ∣ 4 ^ (k - 1) - 1 := by
      have h1 : (4 : ℕ) ^ (k - 1) % 3 = 1 := by
        induction (k - 1) with
        | zero => simp
        | succ r ih => rw [pow_succ]; omega
      have hpos : 1 ≤ 4 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hpow_eq : 4 ^ k = 4 * 4 ^ (k - 1) := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp [pow_succ, mul_comm]
    have hpow2 : 4 ^ (k - 1) = 4 * 4 ^ (k - 2) := by
      have : k - 1 = (k - 2) + 1 := by omega
      rw [this, pow_succ, mul_comm]
    omega

lemma SDecompInv_all : ∀ k : ℕ, 2 ≤ k → SDecompInv k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk1 : k = 1
    · subst hk1; exact SDecompInv_two
    · exact SDecompInv_succ (by omega) (ih (by omega))

/-- Every face of `stage (2^k)` has its bottom-left cell inside `inRect (2^(k-1))`. -/
lemma face_cell_inRect {k : ℕ} (hk : 2 ≤ k) {b : Box} (hb : face (2 ^ k) b) :
    inRect ((2 : ℤ) ^ (k - 1)) (b.x₀, b.y₀) := by
  have hm := two_le_pow_sub_one hk
  have hS := StageInv_all k hk
  have hwL : ((b.x₀, b.y₀), false) ∈ walls (stage (2 ^ k)) :=
    hb.2.2.1 (mem_rim_vert le_rfl hb.2.1 (Or.inl rfl))
  have hwR : ((b.x₁, b.y₀), false) ∈ walls (stage (2 ^ k)) :=
    hb.2.2.1 (mem_rim_vert le_rfl hb.2.1 (Or.inr rfl))
  rcases endpoints_of_mem_walls hwL with ⟨uL, huL, hpL1, hpL2⟩
  rcases endpoints_of_mem_walls hwR with ⟨uR, huR, hpR1, hpR2⟩
  have hL1 := hS.s_bounds uL huL _ hpL1
  have hL2 := hS.s_bounds uL huL _ hpL2
  have hR1 := hS.s_bounds uR huR _ hpR1
  have hR2 := hS.s_bounds uR huR _ hpR2
  simp only [Bool.false_eq_true, ↓reduceIte] at hL2 hR2
  dsimp only at hL1 hL2 hR1 hR2
  simp only [inRect]
  have hx0 : -(2 ^ (k - 1) : ℤ) + 1 ≤ b.x₀ := by
    by_contra hlt
    have heq : b.x₀ = -(2 ^ (k - 1) : ℤ) := by omega
    have c1 := hL1.2.2.2.2.1 heq
    have c2 := hL2.2.2.2.2.1 heq
    omega
  have hx1 : b.x₁ ≤ 2 ^ (k - 1) - 1 := by
    by_contra hgt
    have heq : b.x₁ = 2 ^ (k - 1) := by omega
    have c1 := hR1.2.2.2.2.2 heq
    have c2 := hR2.2.2.2.2.2 heq
    omega
  have hx_lt : b.x₀ < b.x₁ := hb.1
  omega

/-- Part 2 of the main theorem: `groupsS k` is a valid `CrossDecomposition` with exact counts. -/
lemma main_part2 (k : ℕ) (hk : 2 ≤ k) :
    ∃ groups : Finset (Finset Box), CrossDecomposition k groups ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ k - 1 →
        (groups.filter fun g => g.card = 4 * (k - m)).card = 4 ^ (m - 1)) ∧
      groups.card = (4 ^ (k - 1) - 1) / 3 := by
  have hD := SDecompInv_all k hk
  refine ⟨groupsS k, ⟨?_, ?_, ?_, ?_⟩, hD.card_filter, hD.card_total⟩
  · exact mem_insert_self _ _
  · intro b
    constructor
    · intro hb
      have hcell := face_cell_inRect hk hb
      rcases hD.cover_cells (b.x₀, b.y₀) hcell with ⟨g, hg, b', hb', hbox⟩
      have hb'face := hD.all_faces g hg b' hb'
      have hEq : b = b' :=
        faceW_eq_of_shared_cell hb hb'face le_rfl hb.1 le_rfl hb.2.1 hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2
      exact ⟨g, hg, hEq ▸ hb'⟩
    · rintro ⟨g, hg, hb⟩
      exact hD.all_faces g hg b hb
  · intro g₁ hg₁ g₂ hg₂ hne
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    have hf := hD.all_faces g₁ hg₁ b hb₁
    exact hD.cell_disjoint_groups g₁ hg₁ g₂ hg₂ hne b hb₁ b hb₂ (b.x₀, b.y₀)
      ⟨⟨le_rfl, hf.1, le_rfl, hf.2.1⟩, ⟨le_rfl, hf.1, le_rfl, hf.2.1⟩⟩
  · intro g hg
    rcases mem_insert.mp hg with rfl | hgh
    · exact ⟨k - 1, by omega, central_card (k - 1), Or.inl ⟨rfl, rfl⟩⟩
    · rcases hD.hidden_spec g hgh with ⟨s, hs1, _, hcard, hhid⟩
      exact ⟨s, hs1, hcard, Or.inr hhid⟩

/-!
## Layer 5: Part 1 (Dimensions of Arbitrary-Stage Faces) and Final Theorem
-/

def GoodDims (b : Box) : Prop :=
  (∃ u : ℕ, width b = 2 ^ u) ∧ (∃ v : ℕ, height b = 2 ^ v) ∧
  (∃ w : ℕ, width b * height b = 2 ^ w) ∧ (width b ≤ 2 ∨ height b ≤ 2)

lemma goodDims_place (sw fx fy : Bool) (p : Pt) {b : Box}
    (hx : b.x₀ < b.x₁) (hy : b.y₀ < b.y₁) (hg : GoodDims b) :
    GoodDims (place sw fx fy p b) := by
  have hw_eq : width (place sw fx fy p b) = if sw then height b else width b := by
    cases sw <;> cases fx <;> cases fy <;> simp [place, width, height] <;> omega
  have hh_eq : height (place sw fx fy p b) = if sw then width b else height b := by
    cases sw <;> cases fx <;> cases fy <;> simp [place, width, height] <;> omega
  rcases hg with ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩, hle⟩
  cases sw
  · simp only [Bool.false_eq_true, ↓reduceIte] at hw_eq hh_eq
    exact ⟨⟨u, by rw [hw_eq, hu]⟩, ⟨v, by rw [hh_eq, hv]⟩, ⟨w, by rw [hw_eq, hh_eq, hw]⟩, by rwa [hw_eq, hh_eq]⟩
  · simp only [↓reduceIte] at hw_eq hh_eq
    exact ⟨⟨v, by rw [hw_eq, hv]⟩, ⟨u, by rw [hh_eq, hu]⟩, ⟨w, by rw [hw_eq, hh_eq, mul_comm, hw]⟩,
      by rw [hw_eq, hh_eq]; exact hle.symm⟩

lemma toNat_two_pow (i : ℕ) : ((2 : ℤ) ^ i).toNat = 2 ^ i := by
  have h : ((2 : ℤ) ^ i) = ((2 ^ i : ℕ) : ℤ) := by norm_cast
  rw [h, Int.toNat_natCast]

lemma goodDims_centralLayer (i : ℕ) {b : Box} (hb : b ∈ centralLayer i) : GoodDims b := by
  have ht : (1 : ℤ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have htoNat := toNat_two_pow i
  simp only [centralLayer, mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> dsimp only [GoodDims, width, height]
  · have h1 : (1 - (-1 : ℤ)).toNat = 2 := by decide
    have h2 : (2 * (2 : ℤ) ^ i - 2 ^ i).toNat = 2 ^ i := by
      have : 2 * (2 : ℤ) ^ i - 2 ^ i = 2 ^ i := by ring
      rw [this, htoNat]
    exact ⟨⟨1, by rw [h1]; rfl⟩, ⟨i, h2⟩, ⟨i + 1, by rw [h1, h2, pow_succ]; ring⟩, Or.inl (by rw [h1])⟩
  · have h1 : (1 - (-1 : ℤ)).toNat = 2 := by decide
    have h2 : (-(2 : ℤ) ^ i - -(2 * 2 ^ i)).toNat = 2 ^ i := by
      have : -(2 : ℤ) ^ i - -(2 * 2 ^ i) = 2 ^ i := by ring
      rw [this, htoNat]
    exact ⟨⟨1, by rw [h1]; rfl⟩, ⟨i, by convert h2 using 2; ring⟩,
      ⟨i + 1, by rw [h1]; convert (show 2 * 2 ^ i = 2 ^ (i + 1) by rw [pow_succ]; ring) using 2; convert h2 using 2; ring⟩,
      Or.inl (by rw [h1])⟩
  · have h1 : (1 - (-1 : ℤ)).toNat = 2 := by decide
    have h2 : (2 * (2 : ℤ) ^ i - 1 - (2 ^ i - 1)).toNat = 2 ^ i := by
      have : 2 * (2 : ℤ) ^ i - 1 - (2 ^ i - 1) = 2 ^ i := by ring
      rw [this, htoNat]
    exact ⟨⟨i, h2⟩, ⟨1, by rw [h1]; rfl⟩, ⟨i + 1, by rw [h1, h2, pow_succ]⟩, Or.inr (by rw [h1])⟩
  · have h1 : (1 - (-1 : ℤ)).toNat = 2 := by decide
    have h2 : (1 - (2 : ℤ) ^ i - (1 - 2 * 2 ^ i)).toNat = 2 ^ i := by
      have : 1 - (2 : ℤ) ^ i - (1 - 2 * 2 ^ i) = 2 ^ i := by ring
      rw [this, htoNat]
    exact ⟨⟨i, h2⟩, ⟨1, by rw [h1]; rfl⟩, ⟨i + 1, by rw [h1, h2, pow_succ]⟩, Or.inr (by rw [h1])⟩

lemma goodDims_hiddenLayer (i : ℕ) {b : Box} (hb : b ∈ hiddenLayer i) :
    b.x₀ < b.x₁ ∧ b.y₀ < b.y₁ ∧ GoodDims b := by
  have ht : (1 : ℤ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have htoNat := toNat_two_pow i
  simp only [hiddenLayer, mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> dsimp only [GoodDims, width, height]
  · have h1 : (1 - (0 : ℤ)).toNat = 1 := by decide
    have h2 : (2 - (2 : ℤ) ^ i - (2 - 2 * 2 ^ i)).toNat = 2 ^ i := by
      have : 2 - (2 : ℤ) ^ i - (2 - 2 * 2 ^ i) = 2 ^ i := by ring
      rw [this, htoNat]
    exact ⟨by omega, by omega, ⟨i, h2⟩, ⟨0, by rw [h1]; rfl⟩, ⟨i, by rw [h1, h2, mul_one]⟩, Or.inr (by rw [h1]; omega)⟩
  · have h1 : (1 - (0 : ℤ)).toNat = 1 := by decide
    have h2 : (2 * (2 : ℤ) ^ i - 2 ^ i).toNat = 2 ^ i := by
      have : 2 * (2 : ℤ) ^ i - 2 ^ i = 2 ^ i := by ring
      rw [this, htoNat]
    exact ⟨by omega, by omega, ⟨0, by rw [h1]; rfl⟩, ⟨i, h2⟩, ⟨i, by rw [h1, h2, one_mul]⟩, Or.inl (by rw [h1]; omega)⟩
  · have h1 : (2 - (0 : ℤ)).toNat = 2 := by decide
    have h2 : (1 - (2 : ℤ) ^ i - (1 - 2 * 2 ^ i)).toNat = 2 ^ i := by
      have : 1 - (2 : ℤ) ^ i - (1 - 2 * 2 ^ i) = 2 ^ i := by ring
      rw [this, htoNat]
    exact ⟨by omega, by omega, ⟨1, by rw [h1]; rfl⟩, ⟨i, h2⟩, ⟨i + 1, by rw [h1, h2, pow_succ]; ring⟩, Or.inl (by rw [h1])⟩
  · have h1 : (2 - (0 : ℤ)).toNat = 2 := by decide
    have h2 : (2 * (2 : ℤ) ^ i - 2 ^ i).toNat = 2 ^ i := by
      have : 2 * (2 : ℤ) ^ i - 2 ^ i = 2 ^ i := by ring
      rw [this, htoNat]
    exact ⟨by omega, by omega, ⟨i, h2⟩, ⟨1, by rw [h1]; rfl⟩, ⟨i + 1, by rw [h1, h2, pow_succ]⟩, Or.inr (by rw [h1])⟩

lemma main_part1 (n : ℕ) (b : Box) (hb : face n b) : GoodDims b := by
  let k := max 2 n
  have hk : 2 ≤ k := le_max_left 2 n
  have hnk : n ≤ 2 ^ k := by
    have h1 : n ≤ k := le_max_right 2 n
    have h2 : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
    omega
  have hb2 : face (2 ^ k) b := face_mono hnk hb
  rcases main_part2 k hk with ⟨groups, hcd, _, _⟩
  rcases hcd.2.1 b |>.mp hb2 with ⟨g, hg, hbg⟩
  rcases hcd.2.2.2 g hg with ⟨s, _, _, ⟨rfl, _⟩ | ⟨u, v, w, p, rfl⟩⟩
  · simp only [central, mem_biUnion, mem_range] at hbg
    rcases hbg with ⟨i, _, hbi⟩
    exact goodDims_centralLayer i hbi
  · simp only [mem_image, mem_biUnion, mem_range] at hbg
    rcases hbg with ⟨b0, ⟨i, _, hbi⟩, rfl⟩
    rcases goodDims_hiddenLayer i hbi with ⟨hx, hy, hgd⟩
    exact goodDims_place u v w p hx hy hgd

end OMA.S_oeis_a139250

theorem OMA.solution : type_of% @OMA.S_oeis_a139250.main :=
  ⟨OMA.S_oeis_a139250.main_part1, OMA.S_oeis_a139250.main_part2⟩

