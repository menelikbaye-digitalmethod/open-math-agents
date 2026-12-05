import OMAReductions.R_mo_314229_R1

namespace Oblongs314229
open OMA.S_mo_314229

/-- Finite footprint of an oblong in the integer lattice. -/
def cells (x y : ℕ → ℕ) (r : ℕ → Bool) (k : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Ico (x k) (x k + wd k (r k)) ×ˢ Finset.Ico (y k) (y k + ht k (r k))

theorem mem_cells {x y : ℕ → ℕ} {r : ℕ → Bool} {i j k : ℕ} :
    (i,j) ∈ cells x y r k ↔ x k ≤ i ∧ i < x k + wd k (r k) ∧ y k ≤ j ∧ j < y k + ht k (r k) := by
  simp [cells, and_assoc]

theorem area_cells (x y : ℕ → ℕ) (r : ℕ → Bool) (k : ℕ) :
    (cells x y r k).card = k * (k + 1) := by
  cases h : r k <;> simp [cells, Finset.card_product, wd, ht, h, Nat.mul_comm]

/-- At fixed total area, pairwise nonoverlap and containment imply exact coverage.
The cost of checking a placement then depends on the number of rectangles,
rather than the number of cells in the square. -/
theorem tiles_of_packing {s : ℕ} (hs : 0 < s) (A : Finset ℕ) (x y : ℕ → ℕ) (r : ℕ → Bool)
    (bounds : ∀ k ∈ A, x k + wd k (r k) ≤ s ∧ y k + ht k (r k) ≤ s)
    (sep : ∀ k ∈ A, ∀ l ∈ A, k ≠ l →
      x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
      y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k)
    (area : ∑ k ∈ A, k * (k+1) = s * s) : Tiles A := by
  have disj : (A : Set ℕ).PairwiseDisjoint (cells x y r) := by
    intro k hk l hl hne
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ h1 h2
    have := (mem_cells.mp h1)
    have := (mem_cells.mp h2)
    rcases sep k hk l hl hne with h | h | h | h <;> omega
  let board := Finset.range s ×ˢ Finset.range s
  have inside : A.biUnion (cells x y r) ⊆ board := by
    rintro ⟨i,j⟩ h
    obtain ⟨k,hk,hmem⟩ := Finset.mem_biUnion.mp h
    have := mem_cells.mp hmem
    have := bounds k hk
    simpa [board] using (show i<s ∧ j<s by omega)
  have covers : A.biUnion (cells x y r) = board := by
    apply Finset.eq_of_subset_of_card_le inside
    rw [Finset.card_biUnion disj]
    simp [board, Finset.card_product, area_cells, area]
  refine ⟨s,hs,x,y,r,bounds,?_⟩
  intro i hi j hj
  have m : (i,j) ∈ A.biUnion (cells x y r) := by simpa [covers,board] using And.intro hi hj
  obtain ⟨k,hk,hcell⟩ := Finset.mem_biUnion.mp m
  refine ⟨k,⟨hk,mem_cells.mp hcell⟩,?_⟩
  rintro l ⟨hl,hm⟩
  by_contra hne
  exact Finset.disjoint_left.mp (disj hl hk hne) (mem_cells.mpr hm) hcell

end Oblongs314229

theorem OMA.solution : OMA.R_mo_314229_R1.H1 := by
  intro s A x y r hs bounds sep area
  exact Oblongs314229.tiles_of_packing hs A x y r bounds sep area
