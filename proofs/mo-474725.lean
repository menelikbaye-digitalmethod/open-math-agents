import OMAStatements.S_mo_474725
import Mathlib

open Finset OMA.S_mo_474725

private lemma exists_split_of_mem_support {m : ℕ} (h : Fin m → ℕ) (s : Finset (Fin m)) :
    ∀ {p : (ℕ → ℕ) × (ℕ → ℕ)}, p ∈ (∏ j ∈ s, splitColumn (h j)).coeff.support →
      ∃ i : Fin m → ℕ, (∀ j ∈ s, i j ≤ h j) ∧
        p.1 = ∑ j ∈ s, column (i j) ∧ p.2 = ∑ j ∈ s, column (h j - i j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro p hp
    simp only [Finset.prod_empty, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hp
    have hp0 : p = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
    subst hp0
    exact ⟨fun _ => 0, fun _ hmem => (Finset.notMem_empty _ hmem).elim, by simp, by simp⟩
  | @insert a s ha ih =>
    intro p hp
    rw [Finset.prod_insert ha] at hp
    obtain ⟨x, hx, y, hy, rfl⟩ :=
      Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hp)
    have hx' : ∃ k : Fin (h a + 1), x = (column k.val, column (h a - k.val)) := by
      unfold splitColumn at hx
      have hsum : (∑ k : Fin (h a + 1),
          (AddMonoidAlgebra.single (column k.val, column (h a - k.val)) (1 : ℤ) : BasisAlgebra)).coeff =
          ∑ k : Fin (h a + 1),
            (AddMonoidAlgebra.single (column k.val, column (h a - k.val)) (1 : ℤ) : BasisAlgebra).coeff :=
        map_sum (AddMonoidAlgebra.coeffAddEquiv (R := ℤ) (M := (ℕ → ℕ) × (ℕ → ℕ))) _ _
      rw [hsum] at hx
      have hmem := Finsupp.support_finsetSum (s := Finset.univ)
        (f := fun k : Fin (h a + 1) =>
          (AddMonoidAlgebra.single (column k.val, column (h a - k.val)) (1 : ℤ) : BasisAlgebra).coeff)
        hx
      obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp hmem
      rw [AddMonoidAlgebra.coeff_single] at hk
      exact ⟨k, Finset.mem_singleton.mp (Finsupp.support_single_subset hk)⟩
    obtain ⟨k, rfl⟩ := hx'
    obtain ⟨i, hi, hy1, hy2⟩ := ih hy
    refine ⟨Function.update i a k.val, ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · simp only [Function.update_self]
        exact Nat.lt_succ_iff.mp k.isLt
      · have hne : j ≠ a := fun hja => ha (hja ▸ hjs)
        rw [Function.update_of_ne hne]
        exact hi j hjs
    · simp only [Prod.fst_add, Finset.sum_insert ha, Function.update_self, hy1]
      congr 1
      refine Finset.sum_congr rfl fun j hjs => ?_
      have hne : j ≠ a := fun hja => ha (hja ▸ hjs)
      rw [Function.update_of_ne hne]
    · simp only [Prod.snd_add, Finset.sum_insert ha, Function.update_self, hy2]
      congr 1
      refine Finset.sum_congr rfl fun j hjs => ?_
      have hne : j ≠ a := fun hja => ha (hja ▸ hjs)
      rw [Function.update_of_ne hne]

theorem OMA.solution : type_of% @OMA.S_mo_474725.main := by
  intro m h μ ν hne
  have hmem : (μ, ν) ∈ (∏ j : Fin m, splitColumn (h j)).coeff.support :=
    Finsupp.mem_support_iff.mpr hne
  obtain ⟨i, hi, hμ, hν⟩ := exists_split_of_mem_support h Finset.univ hmem
  dsimp only at hμ hν
  have hi' : ∀ j : Fin m, i j ≤ h j := fun j => hi j (Finset.mem_univ j)
  let M : ℕ := Finset.univ.sup h + 1
  have hM : ∀ j : Fin m, h j < M := fun j =>
    Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j))
  let A : ℕ → ℕ → ℕ := fun r t => ∑ j : Fin m, if i j + t = r ∧ r < h j then 1 else 0
  have hAt : ∀ r k : ℕ, ∑ t ∈ range k, A r t =
      ∑ j : Fin m, if i j ≤ r ∧ r < i j + k ∧ r < h j then 1 else 0 := by
    intro r k
    change ∑ t ∈ range k, ∑ j : Fin m, (if i j + t = r ∧ r < h j then 1 else 0) = _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : i j ≤ r ∧ r < i j + k ∧ r < h j
    · rw [if_pos hj, Finset.sum_eq_single (r - i j)]
      · rw [if_pos (by omega)]
      · intro t _ ht; rw [if_neg (by omega)]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    · rw [if_neg hj]
      exact Finset.sum_eq_zero fun t ht =>
        if_neg (by have := Finset.mem_range.mp ht; omega)
  have hμA : ∀ r k : ℕ, μ r + ∑ t ∈ range k, A r t =
      ∑ j : Fin m, if r < i j + k ∧ r < h j then 1 else 0 := by
    intro r k
    rw [hμ, Finset.sum_apply, hAt, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hi' j
    unfold column
    split_ifs <;> omega
  have hAr : ∀ k t : ℕ, ∑ r ∈ range k, A r t =
      ∑ j : Fin m, if i j + t < k ∧ i j + t < h j then 1 else 0 := by
    intro k t
    change ∑ r ∈ range k, ∑ j : Fin m, (if i j + t = r ∧ r < h j then 1 else 0) = _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : i j + t < k ∧ i j + t < h j
    · rw [if_pos hj, Finset.sum_eq_single (i j + t)]
      · rw [if_pos (by omega)]
      · intro r _ hr; rw [if_neg (by omega)]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    · rw [if_neg hj]
      exact Finset.sum_eq_zero fun r hr =>
        if_neg (by have := Finset.mem_range.mp hr; omega)
  refine ⟨M, M, A, ?_, ?_, ?_, ?_, ?_⟩
  · intro r t hrt
    exact Finset.sum_eq_zero fun j _ => if_neg (by have := hM j; omega)
  · intro r
    rw [hμA r M]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hM j
    split_ifs <;> omega
  · intro t
    rw [hAr M t, hν, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hM j
    unfold column
    split_ifs <;> omega
  · intro r t
    rw [hμA (r + 1) (t + 1), hμA r t]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs <;> omega
  · intro r t
    rw [hAr (r + 1) (t + 1), hAr r t]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs <;> omega
