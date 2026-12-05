import OMAReductions.R_Erdos107_variants_hmpt_bound_R1_H1_R1

/-! The directed edge from a vertex to its cyclic successor has every other
vertex strictly to its left. The open half-plane together with the successor
is convex, so the same edge proves distinctness and excludes the vertex
from the convex hull of the other points. -/

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def orient (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private lemma orient_rotate (a b c : Plane) : orient a b c = orient b c a := by
  unfold orient
  ring

private lemma orient_end (a b : Plane) : orient a b b = 0 := by
  unfold orient
  ring

theorem OMA.solution : OMA.R_Erdos107_variants_hmpt_bound_R1_H1_R1.H1 := by
  intro k hk g hpos
  change ∀ a b c : Fin k, a < b → b < c → 0 < orient (g a) (g b) (g c) at hpos
  have edge (i : Fin k) : ∃ j : Fin k, g j ≠ g i ∧
      ∀ l : Fin k, l ≠ i → l ≠ j → 0 < orient (g i) (g j) (g l) := by
    have hi := i.isLt
    obtain ⟨j, hj⟩ : ∃ j : Fin k, j.val = i.val + 1 ∨
        (i.val + 1 = k ∧ j.val = 0) := by
      by_cases h : i.val + 1 < k
      · exact ⟨⟨i.val + 1, h⟩, Or.inl rfl⟩
      · exact ⟨⟨0, by omega⟩, Or.inr ⟨by omega, rfl⟩⟩
    have hjk := j.isLt
    have left (l : Fin k) (hli : l ≠ i) (hlj : l ≠ j) :
        0 < orient (g i) (g j) (g l) := by
      have hli' : l.val ≠ i.val := fun h => hli (Fin.ext h)
      have hlj' : l.val ≠ j.val := fun h => hlj (Fin.ext h)
      have hl := l.isLt
      have h : (i.val < j.val ∧ j.val < l.val) ∨
          (j.val < l.val ∧ l.val < i.val) ∨ (l.val < i.val ∧ i.val < j.val) := by omega
      rcases h with ⟨hab, hbc⟩ | ⟨hab, hbc⟩ | ⟨hab, hbc⟩
      · exact hpos i j l hab hbc
      · rw [orient_rotate]
        exact hpos j l i hab hbc
      · rw [← orient_rotate]
        exact hpos l i j hab hbc
    obtain ⟨l, hl⟩ : ∃ l : Fin k, l.val = i.val + 2 ∨
        (k ≤ i.val + 2 ∧ l.val = i.val + 2 - k) := by
      by_cases h : i.val + 2 < k
      · exact ⟨⟨i.val + 2, h⟩, Or.inl rfl⟩
      · exact ⟨⟨i.val + 2 - k, by omega⟩, Or.inr ⟨by omega, rfl⟩⟩
    have hleft := left l
      (fun h => by have := congrArg Fin.val h; omega)
      (fun h => by have := congrArg Fin.val h; omega)
    refine ⟨j, fun he => ?_, left⟩
    simp [he, orient] at hleft
  constructor
  · intro i l he
    by_contra hli
    obtain ⟨j, hji, hleft⟩ := edge i
    have hlj : l ≠ j := fun h => hji ((congrArg g h).symm.trans he.symm)
    have h := hleft l (fun h => hli h.symm) hlj
    simp [← he, orient] at h
  · rintro a ⟨i, rfl⟩ hmem
    obtain ⟨j, hji, hleft⟩ := edge i
    let S : Set Plane := {x | x = g j ∨ 0 < orient (g i) (g j) x}
    have hsub : Set.range g \ {g i} ⊆ S := by
      rintro _ ⟨⟨l, rfl⟩, hli⟩
      by_cases h : l = j
      · exact Or.inl (congrArg g h)
      · exact Or.inr (hleft l (fun e => hli (congrArg g e)) h)
    have hconv : Convex ℝ S := by
      intro x hx y hy s t hs ht hst
      change x = g j ∨ 0 < orient (g i) (g j) x at hx
      change y = g j ∨ 0 < orient (g i) (g j) y at hy
      change s • x + t • y = g j ∨ 0 < orient (g i) (g j) (s • x + t • y)
      rcases eq_or_lt_of_le hs with h | hs'
      · simpa [← h, show t = 1 by linarith] using hy
      rcases eq_or_lt_of_le ht with h | ht'
      · simpa [← h, show s = 1 by linarith] using hx
      have hmix : orient (g i) (g j) (s • x + t • y) =
          s * orient (g i) (g j) x + t * orient (g i) (g j) y := by
        rw [show t = 1 - s by linarith]
        simp only [orient, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact Or.inl (by rw [← add_smul, hst, one_smul])
      · exact Or.inr (by rw [hmix, orient_end, mul_zero, zero_add]; exact mul_pos ht' hy)
      · exact Or.inr (by rw [hmix, orient_end, mul_zero, add_zero]; exact mul_pos hs' hx)
      · exact Or.inr (by rw [hmix]; exact add_pos (mul_pos hs' hx) (mul_pos ht' hy))
    have hs := convexHull_min hsub hconv hmem
    rcases hs with h | h
    · exact hji h.symm
    · simp [orient] at h
