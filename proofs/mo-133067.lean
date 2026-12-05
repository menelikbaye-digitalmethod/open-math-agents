import OMAStatements.S_mo_133067
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.EquivFin

namespace OMA.S_mo_133067

private theorem entry_mem_weight {outer inner weight : YoungDiagram}
    (T : Tableau outer inner weight.rowLen) (a : SkewCells outer inner) :
    (T.val a, 0) ∈ weight := by
  have h : 0 < countLabel Finset.univ T.val (T.val a) :=
    Finset.card_pos.mpr ⟨a, by simp⟩
  exact YoungDiagram.mem_iff_lt_rowLen.mpr (T.property.2 (T.val a) ▸ h)

private noncomputable def partitionWeight (weight : YoungDiagram) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.range (weight.colLen 0)) weight.rowLen fun _ hi =>
    Finset.mem_range.mpr
      (YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hi)))

private theorem finiteLR (outer inner weight : YoungDiagram) :
    Finite (LRTableau outer inner weight) := by
  let encode (T : LRTableau outer inner weight) (a : SkewCells outer inner) :
      Fin (weight.colLen 0) :=
    ⟨T.val.val a, YoungDiagram.mem_iff_lt_colLen.mp (entry_mem_weight T.val a)⟩
  apply Finite.of_injective encode
  intro T U h
  exact Subtype.ext (Subtype.ext (funext fun a => congrArg (fun f => (f a).val) h))

private def rectangle (rows cols : ℕ) : YoungDiagram where
  cells := Finset.range rows ×ˢ Finset.range cols
  isLowerSet := by
    intro b a hab hb
    have hb' : b.1 < rows ∧ b.2 < cols := by
      simpa only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] using hb
    simpa only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] using
      And.intro (lt_of_le_of_lt hab.1 hb'.1) (lt_of_le_of_lt hab.2 hb'.2)

private theorem mem_rectangle {rows cols : ℕ} {c : ℕ × ℕ} :
    c ∈ rectangle rows cols ↔ c.1 < rows ∧ c.2 < cols := by
  change c ∈ Finset.range rows ×ˢ Finset.range cols ↔ _
  simp

private def triangle (n : ℕ) : YoungDiagram where
  cells := (Finset.range n ×ˢ Finset.range n).filter fun c => c.1 + c.2 < n
  isLowerSet := by
    intro b a hab hb
    have hsum : b.1 + b.2 < n := (Finset.mem_filter.mp hb).2
    have hr : a.1 ≤ b.1 := hab.1
    have hc : a.2 ≤ b.2 := hab.2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩, by omega⟩

private theorem mem_triangle {n : ℕ} {c : ℕ × ℕ} :
    c ∈ triangle n ↔ c.1 + c.2 < n := by
  change c ∈ (Finset.range n ×ˢ Finset.range n).filter (fun a => a.1 + a.2 < n) ↔ _
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private theorem triangle_le (n : ℕ) : triangle n ≤ triangle (n + 1) := by
  intro c hc
  exact mem_triangle.mpr (Nat.lt_succ_of_lt (mem_triangle.mp hc))

private theorem mem_diagonal {n : ℕ} {c : ℕ × ℕ} :
    c ∈ (triangle (n + 1)).cells \ (triangle n).cells ↔ c.1 + c.2 = n := by
  simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, mem_triangle]
  omega

private def diagonalRows (n : ℕ) : SkewCells (triangle (n + 1)) (triangle n) ≃ Fin (n + 1) where
  toFun a := ⟨a.val.1, by have := mem_diagonal.mp a.property; omega⟩
  invFun i := ⟨(i.val, n - i.val), mem_diagonal.mpr (by have := i.isLt; dsimp; omega)⟩
  left_inv a := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have := mem_diagonal.mp a.property
      change n - a.val.1 = a.val.2
      omega
  right_inv i := rfl

private theorem diagonalSemistandard (n : ℕ) (entry : SkewCells (triangle (n + 1))
    (triangle n) → ℕ) : Semistandard entry := by
  constructor
  · intro a b hrow hcol
    have ha := mem_diagonal.mp a.property
    have hb := mem_diagonal.mp b.property
    omega
  · intro a b hcol hrow
    have ha := mem_diagonal.mp a.property
    have hb := mem_diagonal.mp b.property
    omega

private theorem rowLen_eq_of_mem {weight : YoungDiagram} {i k : ℕ}
    (h : ∀ j, (i, j) ∈ weight ↔ j < k) : weight.rowLen i = k := by
  simp only [YoungDiagram.mem_iff_lt_rowLen] at h
  have ha := h (weight.rowLen i)
  have hb := h k
  omega

private def twoRowWeight (n : ℕ) : YoungDiagram := rectangle 1 (n + 1) ⊔ rectangle 2 1

private theorem twoRowWeight_len (n i : ℕ) :
    (twoRowWeight n).rowLen i = if i = 0 then n + 1 else if i = 1 then 1 else 0 := by
  apply rowLen_eq_of_mem
  intro j
  simp only [twoRowWeight, YoungDiagram.mem_sup, mem_rectangle]
  split_ifs <;> omega

private theorem rectangle_len (rows cols i : ℕ) :
    (rectangle rows cols).rowLen i = if i < rows then cols else 0 := by
  apply rowLen_eq_of_mem
  intro j
  simp only [mem_rectangle]
  split_ifs <;> omega

-- A column of height two cannot have two equal entries.
private theorem emptyTarget :
    Nonempty (Fin 0 ≃ Tableau (rectangle 2 1) ⊥ (rectangle 1 2).rowLen) := by
  let : IsEmpty (Tableau (rectangle 2 1) ⊥ (rectangle 1 2).rowLen) := ⟨by
    intro T
    let a : SkewCells (rectangle 2 1) ⊥ :=
      ⟨(0, 0), by simp [mem_rectangle]⟩
    let b : SkewCells (rectangle 2 1) ⊥ :=
      ⟨(1, 0), by simp [mem_rectangle]⟩
    have ha := (mem_rectangle.mp (entry_mem_weight T a)).1
    have hb := (mem_rectangle.mp (entry_mem_weight T b)).1
    have hlt := T.property.1.2 a b rfl (by decide)
    change T.val a < 1 at ha
    change T.val b < 1 at hb
    omega⟩
  exact ⟨Equiv.equivOfIsEmpty _ _⟩

private theorem singletonTarget :
    Nonempty (Fin 1 ≃ Tableau (triangle 1) (triangle 0) (rectangle 1 1).rowLen) := by
  have hcard : Fintype.card (SkewCells (triangle 1) (triangle 0)) = 1 :=
    (Fintype.card_congr (diagonalRows 0)).trans (Fintype.card_fin 1)
  let T : Tableau (triangle 1) (triangle 0) (rectangle 1 1).rowLen :=
    ⟨fun _ => 0, diagonalSemistandard 0 _, by
      intro i
      rw [rectangle_len]
      cases i with
      | zero => simpa [countLabel] using hcard
      | succ i => simp [countLabel]⟩
  let : Unique (Tableau (triangle 1) (triangle 0) (rectangle 1 1).rowLen) :=
    ⟨⟨T⟩, fun U => Subtype.ext (funext fun x => by
      have hx := (mem_rectangle.mp (entry_mem_weight U x)).1
      change U.val x = 0
      omega)⟩
  exact ⟨Equiv.ofUnique _ _⟩

-- Each row and column of the skew staircase contains one cell. Choose where the 2 goes.
private def tableauAt (n : ℕ) (exception : SkewCells (triangle (n + 2))
    (triangle (n + 1))) : Tableau (triangle (n + 2)) (triangle (n + 1))
      (twoRowWeight n).rowLen := by
  let entry x := if x = exception then 1 else 0
  refine ⟨entry, diagonalSemistandard (n + 1) entry, ?_⟩
  intro i
  rw [twoRowWeight_len]
  cases i with
  | zero =>
    have hfilter : Finset.univ.filter (fun x => entry x = 0) = Finset.univ.erase exception := by
      ext x
      by_cases h : x = exception <;> simp [entry, h]
    have hcard : Fintype.card (SkewCells (triangle (n + 2)) (triangle (n + 1))) = n + 2 :=
      (Fintype.card_congr (diagonalRows (n + 1))).trans (Fintype.card_fin (n + 2))
    rw [countLabel, hfilter, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    simp
  | succ i =>
    cases i with
    | zero =>
      have hfilter : Finset.univ.filter (fun x => entry x = 1) = {exception} := by
        ext x
        by_cases h : x = exception <;> simp [entry, h]
      rw [countLabel, hfilter]
      simp
    | succ i =>
      have hfilter : Finset.univ.filter (fun x => entry x = i + 2) = ∅ := by
        ext x
        by_cases h : x = exception <;> simp [entry, h]
      rw [countLabel, hfilter]
      simp

private theorem tableauAt_bijective (n : ℕ) : Function.Bijective (tableauAt n) := by
  classical
  constructor
  · intro a b hab
    by_contra hne
    have h := congrArg (fun T : Tableau _ _ _ => T.val a) hab
    simp [tableauAt, hne] at h
  · intro T
    have hone : countLabel Finset.univ T.val 1 = 1 := by simpa [twoRowWeight_len] using T.property.2 1
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hone
    refine ⟨a, Subtype.ext (funext fun x => ?_)⟩
    have hentry : T.val x = 1 ↔ x = a := by
      have hx := Finset.ext_iff.mp ha x
      simpa using hx
    have hlt : T.val x < 2 := by
      have hx := entry_mem_weight T x
      simp only [twoRowWeight, YoungDiagram.mem_sup, mem_rectangle] at hx
      omega
    change (if x = a then 1 else 0) = T.val x
    by_cases h : x = a
    · rw [if_pos h]
      exact (hentry.mpr h).symm
    · simp only [if_neg h]
      have hne : T.val x ≠ 1 := fun he => h (hentry.mp he)
      omega

private theorem realize (k : ℕ) :
    ∃ outer inner weight : YoungDiagram, inner ≤ outer ∧
      Nonempty (Fin k ≃ Tableau outer inner weight.rowLen) := by
  cases k with
  | zero => exact ⟨rectangle 2 1, ⊥, rectangle 1 2, bot_le, emptyTarget⟩
  | succ k =>
    cases k with
    | zero => exact ⟨triangle 1, triangle 0, rectangle 1 1, triangle_le 0, singletonTarget⟩
    | succ n =>
      exact ⟨triangle (n + 2), triangle (n + 1), twoRowWeight n, triangle_le (n + 1),
        ⟨(diagonalRows (n + 1)).symm.trans (Equiv.ofBijective _ (tableauAt_bijective n))⟩⟩

end OMA.S_mo_133067

open OMA.S_mo_133067

theorem OMA.solution : type_of% @OMA.S_mo_133067.main := by
  intro tau sigma rho _
  let : Finite (LRTableau tau sigma rho) := finiteLR tau sigma rho
  let : Fintype (LRTableau tau sigma rho) := Fintype.ofFinite (LRTableau tau sigma rho)
  obtain ⟨outer, inner, weight, hshape, ⟨e⟩⟩ := realize (Fintype.card (LRTableau tau sigma rho))
  exact ⟨outer, inner, partitionWeight weight, hshape, ⟨(Fintype.equivFin _).trans e⟩⟩
