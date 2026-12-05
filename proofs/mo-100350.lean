import OMAStatements.S_mo_100350

open OMA.S_mo_100350
open scoped BigOperators

theorem dotUpdate {K : Type*} [Field K] {n : ℕ}
    (a x : Fin n → K) (j : Fin n) (v : K) :
    dot a (Function.update x j v) = dot a x + a j * (v - x j) := by
  have h : dot a (Function.update x j v) - dot a x = a j * (v - x j) := by
    unfold dot
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j]
    · simp [mul_sub]
    · intro k _ hk
      simp [Function.update_of_ne hk]
    · simp
  linear_combination h

theorem lowerDot {K : Type*} [Field K] {m n : ℕ}
    (A : Fin (m+1) → Fin n → K) (j : Fin n) (i : Fin m) (x : Fin n → K) :
    dot (lowerRows A j i) x = dot (A i.succ) x - (A i.succ j / A 0 j) * dot (A 0) x := by
  simp [dot, lowerRows, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

theorem OMA.solution : type_of% @OMA.S_mo_100350.main := by
  intro K instField instDecEq m n
  induction m with
  | zero =>
    intro A b
    change ∀ i : Fin 0, dot (A i) (fun _ => 0) = b i
    intro i
    exact Fin.elim0 i
  | succ m ih =>
    intro A b
    cases h : (List.finRange n).find? (fun j => decide (A 0 j ≠ 0)) with
    | none =>
      rw [solve, h]
      have hz (j : Fin n) : A 0 j = 0 := by
        by_contra hne
        have hw := List.find?_eq_none.mp h j (List.mem_finRange j)
        simpa [hne] using hw
      by_cases hb : b 0 = 0
      · rw [if_pos hb]
        have hs := ih (fun i => A i.succ) (fun i => b i.succ)
        cases he : solve n m (fun i => A i.succ) (fun i => b i.succ) with
        | none =>
          simp only [he] at hs ⊢
          rintro ⟨x,hx⟩
          exact hs ⟨x, fun i => hx i.succ⟩
        | some x =>
          simp only [he] at hs ⊢
          intro i
          refine Fin.cases ?_ (fun j => hs j) i
          simp [dot, hz, hb]
      · rw [if_neg hb]
        rintro ⟨x,hx⟩
        apply hb
        simpa [dot, hz] using (hx 0).symm
    | some j =>
      rw [solve, h]
      have hp : A 0 j ≠ 0 := by
        simpa using List.find?_some h
      have hvec {k : ℕ} (f : Fin k → K) : (Vector.ofFn f).get = f := by
        funext i
        simp
      simp only [hvec, Vector.get_ofFn]
      have hs := ih (lowerRows A j) (lowerRhs A b j)
      cases he : solve n m (lowerRows A j) (lowerRhs A b j) with
      | none =>
        simp only [he] at hs
        change ¬ ∃ x, ∀ i, dot (A i) x = b i
        rintro ⟨x,hx⟩
        apply hs
        exact ⟨x, fun i => by rw [lowerDot, hx i.succ, hx 0]; rfl⟩
      | some x =>
        simp only [he] at hs
        let v := x j + (b 0 - dot (A 0) x) / A 0 j
        let y := Function.update x j v
        change ∀ i, dot (A i) y = b i
        have hy0 : dot (A 0) y = b 0 := by
          dsimp [y, v]
          rw [dotUpdate, add_sub_cancel_left]
          field_simp
          ring
        intro i
        refine Fin.cases hy0 (fun k => ?_) i
        have hzero : lowerRows A j k j = 0 := by
          simp [lowerRows, hp]
        have hyr : dot (lowerRows A j k) y = lowerRhs A b j k := by
          dsimp [y]
          rw [dotUpdate, hzero, zero_mul, add_zero]
          exact hs k
        rw [lowerDot, hy0] at hyr
        unfold lowerRhs at hyr
        linear_combination hyr
