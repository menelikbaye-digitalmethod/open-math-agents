import OMAStatements.S_oeis_a386994

namespace OMA.P_oeis_a386994

open OMA.S_oeis_a386994

private abbrev isRunHead (D : Finset ℕ) (d : ℕ) : Prop :=
  ∀ j ∈ D, j < d → 2 * j < d

private lemma splitBy_loop_length (D : Finset ℕ) (xs : List ℕ) (b : ℕ)
    (g : List ℕ) (acc : List (List ℕ)) (hb : b ∈ D)
    (hxs : ∀ j ∈ xs, j ∈ D) (hcov : ∀ j ∈ D, j ≤ b ∨ j ∈ xs)
    (hord : (b :: xs).Pairwise (· < ·)) :
    (List.splitBy.loop (fun d e : ℕ => decide (e ≤ 2 * d)) xs b g acc).length =
      acc.length + 1 + xs.countP (fun d => decide (isRunHead D d)) := by
  induction xs generalizing b g acc with
  | nil => simp [List.splitBy.loop]
  | cons d t ih =>
    obtain ⟨hhead, ht⟩ := List.pairwise_cons.mp hord
    have hbd : b < d := hhead d (by simp)
    have hd : d ∈ D := hxs d (by simp)
    have hcov' : ∀ j ∈ D, j ≤ d ∨ j ∈ t := by
      intro j hj
      rcases hcov j hj with h | h
      · exact Or.inl (by omega)
      · rcases List.mem_cons.mp h with rfl | hmem
        · exact Or.inl le_rfl
        · exact Or.inr hmem
    have hcrit : isRunHead D d ↔ 2 * b < d := by
      constructor
      · intro h; exact h b hb hbd
      · intro h j hj hjd
        rcases hcov j hj with hle | hmem
        · omega
        · rcases List.mem_cons.mp hmem with rfl | hmt
          · omega
          · have := (List.pairwise_cons.mp ht).1 j hmt
            omega
    rw [List.splitBy.loop, List.countP_cons]
    by_cases hle : d ≤ 2 * b
    · have hnot : ¬ isRunHead D d := fun h => by have := hcrit.mp h; omega
      simp only [decide_eq_true hle, ↓reduceIte, decide_eq_false hnot, Bool.false_eq_true, add_zero]
      exact ih d (b :: g) acc hd (fun j hj => hxs j (by simp [hj])) hcov' ht
    · have hyes : isRunHead D d := hcrit.mpr (by omega)
      simp only [decide_eq_false hle, ↓reduceIte, decide_eq_true hyes]
      rw [ih d [] ((b :: g).reverse :: acc) hd (fun j hj => hxs j (by simp [hj])) hcov' ht]
      simp; omega

private lemma blockCount_eq_countP_runHead (D : Finset ℕ) :
    (D.sort.splitBy (fun d e => decide (e ≤ 2 * d))).length =
      D.sort.countP (fun d => decide (isRunHead D d)) := by
  have hsort : D.sort.Pairwise (· < ·) := D.sortedLT_sort.pairwise
  have hmem : ∀ j, j ∈ D.sort ↔ j ∈ D := fun j => Finset.mem_sort _
  cases hL : D.sort with
  | nil => simp
  | cons d t =>
    rw [hL] at hsort hmem
    have hd : d ∈ D := (hmem d).mp (by simp)
    have hcov : ∀ j ∈ D, j ≤ d ∨ j ∈ t := by
      intro j hj
      rcases List.mem_cons.mp ((hmem j).mpr hj) with rfl | ht
      · exact Or.inl le_rfl
      · exact Or.inr ht
    have hhd : isRunHead D d := by
      intro j hj hjd
      rcases List.mem_cons.mp ((hmem j).mpr hj) with rfl | ht
      · omega
      · have := (List.pairwise_cons.mp hsort).1 j ht
        omega
    rw [List.splitBy, splitBy_loop_length D t d [] [] hd (fun j hj => (hmem j).mp (by simp [hj]))
      hcov hsort, List.countP_cons]
    simp
    rw [if_pos hhd, Nat.add_comm]

private lemma isRunHead_iff_odd_weak (k d : ℕ) (hd : d ∈ k.divisors) :
    isRunHead k.divisors d ↔ Odd d ∧ ∀ j ∈ k.divisors, j < d → 2 * j ≤ d := by
  have hpos : 0 < d := Nat.pos_of_mem_divisors hd
  constructor
  · intro h
    refine ⟨Nat.not_even_iff_odd.mp ?_, fun j hj hlt => (h j hj hlt).le⟩
    rintro ⟨u, hu⟩
    obtain ⟨hdk, hk⟩ := Nat.mem_divisors.mp hd
    have huk : u ∈ k.divisors := Nat.mem_divisors.mpr ⟨dvd_trans ⟨2, by omega⟩ hdk, hk⟩
    have := h u huk (by omega)
    omega
  · rintro ⟨⟨m, hm⟩, hw⟩ j hj hlt
    have := hw j hj hlt
    omega

private lemma blockCount_eq_sigmaParts (k : ℕ) : blockCount k = sigmaParts k := by
  unfold blockCount sigmaParts
  rw [blockCount_eq_countP_runHead]
  apply List.countP_congr
  intro d hd
  simpa only [decide_eq_true_eq] using isRunHead_iff_odd_weak k d ((Finset.mem_sort _).mp hd)

lemma main_proof : ∀ n : ℕ, 1 ≤ n → a n = sigmaParts (Nat.fib n) :=
  fun n _ => blockCount_eq_sigmaParts (Nat.fib n)

end OMA.P_oeis_a386994

theorem OMA.solution : type_of% @OMA.S_oeis_a386994.main :=
  OMA.P_oeis_a386994.main_proof
