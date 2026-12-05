import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H2
-- Credit: @trnorga

open EuclideanGeometry

lemma OMA.hor_mem {x y w : ℝ²} (hxy : x 0 ≠ y 0) (h : x 1 = y 1)
    (hw : w 1 = x 1) : w ∈ line[ℝ, x, y] := by
  have h0 : y 0 - x 0 ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  convert AffineMap.lineMap_mem_affineSpan_pair ((w 0 - x 0) / (y 0 - x 0)) x y
  ext i; fin_cases i
  · simp [AffineMap.lineMap_apply]; field_simp; ring
  · simp [AffineMap.lineMap_apply, ← h, hw]

lemma OMA.flat {a b c : ℝ²} (hab : a 0 ≠ b 0) (hac : a 0 ≠ c 0) (hbc : b 0 ≠ c 0)
    (hcol : Collinear ℝ ({a, b, c} : Set ℝ²)) (h : a 1 = b 1 ∨ a 1 = c 1 ∨ b 1 = c 1) :
    a 1 = b 1 := by
  have hne : a ≠ b := fun e => hab (by rw [e])
  have hc : c ∈ line[ℝ, a, b] := hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne
  obtain ⟨r, hr⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).1 hc
  have h0 : c 0 = a 0 + r * (b 0 - a 0) := by
    rw [← hr]; simp [AffineMap.lineMap_apply]; ring
  have h1 : c 1 = a 1 + r * (b 1 - a 1) := by
    rw [← hr]; simp [AffineMap.lineMap_apply]; ring
  rcases h with h | h | h
  · exact h
  · have : r * (b 1 - a 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd (by rw [h0, h']; ring) hac
    · linarith
  · have : (r - 1) * (b 1 - a 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd (by rw [h0, show r = 1 by linarith]; ring) hbc
    · linarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3.H2 := by
  intro S T hinj hT
  have key : ∀ t ∈ T.filter (fun t : S × S × S => (t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 1 ∨
      (t.1 : ℝ²) 1 = (t.2.2 : ℝ²) 1 ∨ (t.2.1 : ℝ²) 1 = (t.2.2 : ℝ²) 1),
      t ∈ T ∧ (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 1 = (t.2.1 : ℝ²) 1 := by
    intro t ht
    obtain ⟨htT, hh⟩ := Finset.mem_filter.1 ht
    obtain ⟨h1, h2, h3, hc⟩ := hT t htT
    exact ⟨htT, h1, OMA.flat h1 h2 h3 hc hh⟩
  calc _ ≤ (Finset.univ : Finset S).card := by
        refine Finset.card_le_card_of_injOn (fun t => t.1) (by intro _ _; exact Finset.mem_univ _) ?_
        intro t ht t' ht' he
        obtain ⟨hT1, hx, hy⟩ := key t ht
        obtain ⟨hT2, hx', hy'⟩ := key t' ht'
        have he' : (t.1 : ℝ²) = (t'.1 : ℝ²) := congrArg Subtype.val he
        apply hinj hT1 hT2
        show line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] = line[ℝ, (t'.1 : ℝ²), (t'.2.1 : ℝ²)]
        rw [he'] at hx hy ⊢
        apply le_antisymm
        · exact affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair _ _ _)
            (OMA.hor_mem hx' hy' hy.symm)
        · exact affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair _ _ _)
            (OMA.hor_mem hx hy hy'.symm)
    _ = S.card := by simp
