import OMAStatements.S_mo_181224

-- Credit: @pmcao
open Finset OMA.S_mo_181224

private def edges {n k : ℕ} (w : Fin (k+1) → Fin n) :=
  Finset.univ.image (adjacentPair w)

private lemma edges_cons {n k : ℕ} (i : Fin n) (w : Fin (k+1) → Fin n) :
    edges (Fin.cons i w) = insert (i, w 0) (edges w) := by
  ext e
  simp [edges, adjacentPair, Fin.exists_fin_succ, Fin.castSucc_succ, eq_comm]

-- Matrix powers count words whose adjacent pairs all lie in E. Weighting the first
-- letter lets us prepend one letter and apply the induction hypothesis to the tail.
private lemma walks {n : ℕ} (E : Finset (Fin n × Fin n)) (k : ℕ) (g : Fin n → ℤ) :
    (∑ w : Fin (k+1) → Fin n, if edges w ⊆ E then g (w 0) else 0) =
      ∑ i : Fin n, ∑ j : Fin n, g i * (pairAdjacency E ^ k) i j := by
  classical
  induction k generalizing g with
  | zero =>
    simp only [edges, Finset.univ_eq_empty (α := Fin 0), Finset.image_empty,
      Finset.empty_subset, if_true, pow_zero, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    simpa using (Equiv.funUnique (Fin 1) (Fin n)).sum_comp g
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+2) => Fin n)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    change (∑ i : Fin n, ∑ w : Fin (k+1) → Fin n,
      if edges (Fin.cons i w) ⊆ E then g i else 0) = _
    simp_rw [edges_cons, Finset.insert_subset_iff]
    rw [pow_succ']
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = ∑ w : Fin (k+1) → Fin n,
          if edges w ⊆ E then g i * pairAdjacency E i (w 0) else 0 := by
        apply Finset.sum_congr rfl
        intro w _
        by_cases h : (i, w 0) ∈ E <;> simp [pairAdjacency, h]
      _ = _ := by
        rw [ih (fun j => g i * pairAdjacency E i j)]
        simp only [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]

private lemma cancel {α : Type*} [DecidableEq α] (S T : Finset α) :
    (∑ D ∈ T.powerset, if S ⊆ T \ D then (-1 : ℤ)^D.card else 0) =
      if S = T then 1 else 0 := by
  classical
  by_cases h : S ⊆ T
  · have hfilter : T.powerset.filter (fun D => S ⊆ T \ D) = (T \ S).powerset := by
      ext D
      simp [Finset.subset_sdiff, h, disjoint_comm]
    have he : T \ S = ∅ ↔ S = T := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun ht => Finset.Subset.antisymm h ht, fun e => e.symm.le⟩
    rw [← Finset.sum_filter, hfilter, Finset.sum_powerset_neg_one_pow_card]
    simp only [he]
  · rw [if_neg (fun e => h e.le)]
    exact Finset.sum_eq_zero fun D _ => if_neg (fun hs => h (hs.trans Finset.sdiff_subset))

private lemma exact_edges {n k : ℕ} (T : Finset (Fin n × Fin n)) :
    (∑ D ∈ T.powerset, (-1 : ℤ)^D.card *
      ∑ i : Fin n, ∑ j : Fin n, (pairAdjacency (T \ D)^k) i j) =
        ∑ w : Fin (k+1) → Fin n, if edges w = T then (1 : ℤ) else 0 := by
  classical
  have counts (D : Finset (Fin n × Fin n)) := walks (T \ D) k (fun _ => (1 : ℤ))
  simp only [one_mul] at counts
  simp_rw [← counts, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => cancel (edges w) T

theorem OMA.solution : type_of% @OMA.S_mo_181224.main := by
  classical
  intro n
  unfold wordCount
  push_cast
  congr 1
  rw [Finset.sum_powerset]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = ∑ w : Fin (k+1) → Fin n, if Function.Injective (adjacentPair w) then (1 : ℤ) else 0 := by
      rw [Finset.card_filter]
      push_cast
      rfl
    _ = ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n)),
        ∑ w : Fin (k+1) → Fin n, if edges w = T then (1 : ℤ) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      have hi : (edges w).card = k ↔ Function.Injective (adjacentPair w) := by
        simpa [edges] using (Finset.card_image_iff (s := Finset.univ) (f := adjacentPair w))
      simp [Finset.mem_powersetCard, hi]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro T hT
      rw [(Finset.mem_powersetCard.mp hT).2, exact_edges]
