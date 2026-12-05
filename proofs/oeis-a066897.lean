import OMAStatements.S_oeis_a066897

open Finset YoungDiagram OMA.S_oeis_a066897

theorem L (f : ℕ → ℕ) n : ((List.range n).map f).sum = ∑ i ∈ range n, f i := rfl

theorem S {R} [AddCommMonoid R] (D : YoungDiagram) (f : ℕ → ℕ → R) :
    ∑ j ∈ range (D.rowLen 0), ∑ i ∈ range (D.colLen j), f i j =
      ∑ i ∈ range (D.colLen 0), ∑ j ∈ range (D.rowLen i), f i j := by
  rw [← sum_finset_product_right' D.cells, sum_finset_product'] <;>
    simp [← mem_iff_lt_colLen, ← mem_iff_lt_rowLen] <;> exact fun _ _ => D.up_left_mem (by simp) (by simp)

theorem A (f : ℕ → ℕ) n : altSum ((List.range n).map f) = ∑ i ∈ range n, ∑ _ ∈ range (f i), (-1 : ℤ) ^ i := by
  induction n generalizing f <;> simp_all [altSum, List.range_succ_eq_map, sum_range_succ', pow_succ]
  ring

def G {n} (p : Nat.Partition n) :=
  equivListRowLens.symm ⟨sortedParts p, (Multiset.pairwise_sort _ _).sortedGE, fun _ => p.parts_pos ∘ (Multiset.mem_sort _).1⟩

theorem R {n} (p : Nat.Partition n) : (G p).rowLens = sortedParts p :=
  congr_arg Subtype.val (equivListRowLens.apply_symm_apply _)

def C {n} (p : Nat.Partition n) : Nat.Partition n where
  parts := (G p).transpose.rowLens
  parts_pos := pos_of_mem_rowLens _ _
  parts_sum := .trans (by
    rw [← Multiset.sort_eq p.parts (· ≥ ·), ← sortedParts, ← R]
    simpa [rowLens, L, rowLen_transpose] using S (G p) fun _ _ => (1:ℕ)) p.parts_sum

theorem I {n} : Function.Involutive (@C n) := fun p => by
  have : G (C p) = (G p).transpose :=
    equivListRowLens.symm_apply_eq.2 (Subtype.ext (List.mergeSort_eq_self _ (rowLens_sorted _).pairwise))
  ext1
  change ((G (C p)).transpose.rowLens : Multiset ℕ) = _
  rw [this, transpose_transpose, R, sortedParts, Multiset.sort_eq]

theorem OMA.solution : type_of% @OMA.S_oeis_a066897.main := fun n _ =>
  (Fintype.sum_bijective _ I.bijective _ _ fun p => by
    rw [← R p, rowLens, A, ← S]
    simp [C, rowLens, neg_one_geom_sum, Nat.even_iff, rowLen_transpose, List.filter_map, Function.comp_def]
    exact (sum_congr rfl fun x _ => by split_ifs <;> omega).trans (sum_boole _ _)).trans (Nat.cast_sum _ _).symm
