import OMAStatements.S_mo_426999
import Mathlib

namespace OMA.S_mo_426999

open Finset Polynomial

private lemma rowPrefix_length (bound k : ℕ) (mon acc : Polynomial ℕ) (vs : List (Polynomial ℕ)) :
    (rowPrefix bound k mon acc vs).length = vs.length := by
  induction vs generalizing k mon acc with
  | nil => rfl
  | cons v vs ih => simp [rowPrefix, ih]

private lemma rowPrefix_getD (bound k : ℕ) (acc : Polynomial ℕ) (vs : List (Polynomial ℕ))
    (f : ℕ → Polynomial ℕ)
    (hvs : ∀ j < vs.length, vs.getD j 0 = f (k + j))
    (j : ℕ) (hj : j < vs.length) :
    (rowPrefix bound k (X ^ k) acc vs).getD j 0 =
      acc + ∑ i ∈ range (j + 1), if k + i ≤ bound then X ^ (k + i) * f (k + i) else 0 := by
  induction vs generalizing k acc j with
  | nil => simp at hj
  | cons v vs ih =>
    have hv : v = f k := by
      simpa using hvs 0 (by simp)
    cases j with
    | zero =>
      simp [rowPrefix, hv]
    | succ j =>
      have hvs' : ∀ j' < vs.length, vs.getD j' 0 = f (k + 1 + j') := by
        intro j' hj'
        have := hvs (j' + 1) (by simpa using Nat.succ_lt_succ hj')
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      simp only [rowPrefix, List.getD_cons_succ, ← pow_succ]
      rw [ih (k + 1) (acc + if k ≤ bound then X ^ k * v else 0) hvs' j (by simpa using hj)]
      rw [hv, add_assoc]
      congr 1
      symm
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have : k + (i + 1) = k + 1 + i := by omega
      rw [this]

private lemma areaTable_spec (bs : List ℕ) (width : ℕ) :
    (areaTable bs width).length = width + 1 ∧
    ∀ j ≤ width, (areaTable bs width).getD j 0 = rowPolynomial bs j := by
  induction bs with
  | nil =>
    refine ⟨by simp [areaTable], fun j hj => ?_⟩
    simp [areaTable, rowPolynomial, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hj]
  | cons b bs ih =>
    obtain ⟨hlen, hget⟩ := ih
    refine ⟨by simp [areaTable, rowPrefix_length, hlen], fun j hj => ?_⟩
    simp only [areaTable]
    have hvs : ∀ i < (areaTable bs width).length,
        (areaTable bs width).getD i 0 = rowPolynomial bs (0 + i) := by
      intro i hi
      rw [zero_add]
      exact hget i (by omega)
    have h0 := rowPrefix_getD b 0 0 (areaTable bs width) (rowPolynomial bs) hvs j (by omega)
    simp only [pow_zero, zero_add] at h0
    rw [h0, rowPolynomial]
    have hsub : range (min b j + 1) ⊆ range (j + 1) := by
      intro t ht
      simp only [mem_range] at ht ⊢
      omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun t ht => ?_
      simp only [mem_range] at ht
      rw [if_pos (by omega)]
    · intro t ht hnt
      simp only [mem_range] at ht hnt
      rw [if_neg (by omega)]

private lemma fits_cons_iff (b : ℕ) (bs : List ℕ) (cap : ℕ) (w : List ℕ) :
    Fits (b :: bs) cap w ↔ ∃ t w', w = t :: w' ∧ t ≤ min b cap ∧ Fits bs t w' := by
  constructor
  · rintro ⟨hfa, hpw⟩
    cases hfa with
    | cons htb hfa' =>
      rename_i t w'
      rw [List.pairwise_cons] at hpw
      refine ⟨t, w', rfl, le_min htb (hpw.1 t (by simp)), hfa', hpw.2⟩
  · rintro ⟨t, w', rfl, ht, hfa', hpw'⟩
    refine ⟨List.Forall₂.cons (le_trans ht (min_le_left b cap)) hfa', ?_⟩
    rw [List.pairwise_cons]
    refine ⟨?_, hpw'⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact le_trans ht (min_le_right b cap)
    · exact le_trans ((List.pairwise_cons.mp hpw').1 y hy') (le_trans ht (min_le_right b cap))

private lemma ncard_biUnion_finset_disjoint {α β : Type*} [DecidableEq α]
    (s : Finset α) (f : α → Set β)
    (hfin : ∀ a ∈ s, (f a).Finite)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (f a) (f b)) :
    (⋃ a ∈ s, f a).Finite ∧ (⋃ a ∈ s, f a).ncard = ∑ a ∈ s, (f a).ncard := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfin' : ∀ x ∈ s, (f x).Finite := fun x hx => hfin x (Finset.mem_insert_of_mem hx)
    have hdisj' : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (f x) (f y) :=
      fun x hx y hy hne => hdisj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hne
    obtain ⟨hfs, hcs⟩ := ih hfin' hdisj'
    have hfa : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hdj : Disjoint (f a) (⋃ x ∈ s, f x) := by
      rw [Set.disjoint_iUnion₂_right]
      intro x hx
      exact hdisj a (Finset.mem_insert_self a s) x (Finset.mem_insert_of_mem hx) (fun h => ha (h ▸ hx))
    have hun : (⋃ x ∈ insert a s, f x) = f a ∪ ⋃ x ∈ s, f x := by
      ext y; simp
    rw [hun, Finset.sum_insert ha]
    exact ⟨hfa.union hfs, by rw [Set.ncard_union_eq hdj hfa hfs, hcs]⟩

private lemma rowPolynomial_coeff_eq (bs : List ℕ) :
    ∀ cap x : ℕ,
      {w : List ℕ | Fits bs cap w ∧ w.sum = x}.Finite ∧
      (rowPolynomial bs cap).coeff x = shapeCount bs cap x := by
  induction bs with
  | nil =>
    intro cap x
    have hset : {w : List ℕ | Fits [] cap w ∧ w.sum = x} = if x = 0 then {[]} else ∅ := by
      ext w
      by_cases hx : x = 0
      · subst hx
        constructor
        · rintro ⟨⟨hfa, -⟩, -⟩; exact List.forall₂_nil_right_iff.mp hfa
        · rintro rfl; exact ⟨⟨List.Forall₂.nil, by simp⟩, rfl⟩
      · simp only [if_neg hx, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hfa, -⟩, hsum⟩
        have hw : w = [] := List.forall₂_nil_right_iff.mp hfa
        subst hw
        exact hx hsum.symm
    rw [shapeCount, hset, rowPolynomial, Polynomial.coeff_one]
    split_ifs with hx
    · exact ⟨Set.finite_singleton [], by simp⟩
    · exact ⟨Set.finite_empty, by simp⟩
  | cons b bs ih =>
    intro cap x
    let T : ℕ → Set (List ℕ) := fun t =>
      if t ≤ x then (List.cons t) '' {w' : List ℕ | Fits bs t w' ∧ w'.sum = x - t} else ∅
    have hset : {w : List ℕ | Fits (b :: bs) cap w ∧ w.sum = x} =
        ⋃ t ∈ range (min b cap + 1), T t := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, mem_range, exists_prop, fits_cons_iff]
      constructor
      · rintro ⟨⟨t, w', rfl, ht, hfits⟩, hsum⟩
        have htx : t ≤ x := by simp at hsum; omega
        refine ⟨t, by omega, ?_⟩
        simp only [T, if_pos htx, Set.mem_image, Set.mem_setOf_eq]
        exact ⟨w', ⟨hfits, by simp at hsum; omega⟩, rfl⟩
      · rintro ⟨t, ht, hmem⟩
        by_cases htx : t ≤ x
        · simp only [T, if_pos htx, Set.mem_image, Set.mem_setOf_eq] at hmem
          obtain ⟨w', ⟨hfits, hsum⟩, rfl⟩ := hmem
          exact ⟨⟨t, w', rfl, by omega, hfits⟩, by simp; omega⟩
        · simp [T, if_neg htx] at hmem
    have hfin : ∀ t ∈ range (min b cap + 1), (T t).Finite := by
      intro t _
      dsimp [T]
      split_ifs with htx
      · exact (ih t (x - t)).1.image _
      · exact Set.finite_empty
    have hdisj : ∀ t1 ∈ range (min b cap + 1), ∀ t2 ∈ range (min b cap + 1),
        t1 ≠ t2 → Disjoint (T t1) (T t2) := by
      intro t1 _ t2 _ hne
      rw [Set.disjoint_left]
      intro w hw1 hw2
      dsimp [T] at hw1 hw2
      split_ifs at hw1 with h1 <;> split_ifs at hw2 with h2
      · obtain ⟨w1, -, rfl⟩ := hw1
        obtain ⟨w2, -, hEq⟩ := hw2
        exact hne (List.cons.inj hEq).1.symm
      · exact hw2
      · exact hw1
      · exact hw1
    obtain ⟨hfunion, hcunion⟩ := ncard_biUnion_finset_disjoint (range (min b cap + 1)) T hfin hdisj
    refine ⟨hset ▸ hfunion, ?_⟩
    rw [shapeCount, hset, hcunion, rowPolynomial, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Polynomial.coeff_X_pow_mul']
    dsimp [T]
    split_ifs with htx
    · rw [(ih t (x - t)).2, shapeCount]
      exact (Set.ncard_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)).symm
    · simp

private lemma proof_main : ∀ (m n : ℕ), 0 < m → m < n → m.Coprime n → ∀ x : ℕ,
    (areaPolynomial (diagonalBounds m n) n).coeff x =
      shapeCount (diagonalBounds m n) n x := by
  intro m n _ _ _ x
  rw [areaPolynomial, (areaTable_spec (diagonalBounds m n) n).2 n le_rfl]
  exact (rowPolynomial_coeff_eq (diagonalBounds m n) n x).2

end OMA.S_mo_426999

theorem OMA.solution : type_of% @OMA.S_mo_426999.main := OMA.S_mo_426999.proof_main
