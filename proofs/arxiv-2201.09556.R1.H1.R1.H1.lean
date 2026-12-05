import OMAReductions.R_arxiv_2201_09556_R1_H1_R1

-- Credit: @DTitovAI

/-!
Removing the first letter of a nonempty palindrome leaves a palindromic
interior followed by the matching last letter. Omitting an empty interior
gives at most two factors, so dropping a letter increases a uniform prefix
bound by at most one.
-/

open OMA.S_arxiv_2201_09556

private theorem palindrome_tail {α : Type} (a : α) (s : List α)
    (h : (a :: s).reverse = a :: s) : HasPalFactorization 2 s := by
  rcases List.eq_nil_or_concat' s with rfl | ⟨middle, b, rfl⟩
  · exact ⟨[], by simp, by simp, by simp⟩
  · have hcons : b :: (middle.reverse ++ [a]) = a :: (middle ++ [b]) := by
      simpa [List.reverse_cons, List.reverse_append, List.cons_append] using h
    have heads : b = a := (List.cons.inj hcons).1
    subst b
    have hmiddle : middle.reverse = middle :=
      List.append_cancel_right (List.cons.inj hcons).2
    by_cases hempty : middle = []
    · subst middle
      exact ⟨[[a]], by simp, by simp, by simp⟩
    · refine ⟨[middle, [a]], by simp, ?_, by simp⟩
      intro w hw
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨hempty, hmiddle⟩
      · simp

theorem OMA.solution : OMA.R_arxiv_2201_09556_R1_H1_R1.H1 := by
  intro α u hu
  obtain ⟨C, hC⟩ := hu
  refine ⟨C + 1, fun n => ?_⟩
  obtain ⟨blocks, hlen, hpal, hflat⟩ := hC (n + 1)
  have hprefix : blocks.flatten = u 0 :: List.ofFn (fun i : Fin n => u (1 + i)) := by
    simpa only [List.ofFn_succ, Fin.val_zero, Fin.val_succ, Nat.add_comm] using hflat
  cases blocks with
  | nil => simp at hprefix
  | cons first rest =>
      obtain ⟨hne, hrev⟩ := hpal first List.mem_cons_self
      cases first with
      | nil => exact (hne rfl).elim
      | cons a s =>
          obtain ⟨tailBlocks, htailLen, htailPal, htailFlat⟩ := palindrome_tail a s hrev
          refine ⟨tailBlocks ++ rest, ?_, ?_, ?_⟩
          · simp only [List.length_cons] at hlen
            rw [List.length_append]
            omega
          · intro w hw
            rcases List.mem_append.mp hw with hw | hw
            · exact htailPal w hw
            · exact hpal w (List.mem_cons_of_mem _ hw)
          · simp only [List.flatten_cons, List.cons_append] at hprefix
            rw [List.flatten_append, htailFlat]
            exact (List.cons.inj hprefix).2
