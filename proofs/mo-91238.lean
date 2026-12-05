import OMAStatements.S_mo_91238

open OMA.S_mo_91238

theorem OMA.solution : type_of% @OMA.S_mo_91238.main := by
  classical
  have inc {d : ℕ} {r : ℚ} (hr : Multiple d r) : Multiple d (r + d) := by
    obtain ⟨k, rfl⟩ := hr
    refine ⟨k + 1, ?_⟩
    push_cast
    ring
  have posInt {d : ℕ} (hd : 0 < d) {r : ℚ} (hr : Multiple d r) : Multiple 1 r := by
    obtain ⟨k, rfl⟩ := hr
    obtain ⟨j, hj⟩ : ∃ j, (k + 1) * d = j + 1 := by
      have hprod : 0 < (k + 1) * d := Nat.mul_pos (Nat.succ_pos k) hd
      exact ⟨(k + 1) * d - 1, (Nat.sub_add_cancel (by exact hprod)).symm⟩
    refine ⟨j, ?_⟩
    simp only [Nat.cast_one, mul_one]
    exact_mod_cast hj
  have leCut (d : ℕ) {x : List ℚ} {r : ℚ} (hr : r ∈ x) : mark d r ≤ threshold d x := by
    induction x with
    | nil => simp at hr
    | cons a x ih =>
      change mark d r ≤ max (mark d a) (threshold d x)
      rcases List.mem_cons.mp hr with rfl | hp
      · exact le_max_left _ _
      · exact (ih hp).trans (le_max_right _ _)
  constructor
  · intro d hd x
    let c := threshold d x
    let g := move d c
    have good {r : ℚ} (hr : r ∈ x) (h : c < r) : Multiple d r := by
      by_contra hh
      have le := leCut d hr
      rw [mark, if_neg hh] at le
      exact (not_lt_of_ge ((le_max_right 0 r).trans le)) h
    have invariant : threshold d (upperShift d x) = c := by
      unfold upperShift threshold
      rw [List.map_map]
      apply congrArg (List.foldr max 0)
      apply List.map_congr_left
      intro r hr
      change mark d (move d c r) = mark d r
      by_cases h : c < r
      · simp [move, h, mark, good hr h, inc (good hr h)]
      · simp [move, h]
    have mono : StrictMono g := by
      intro a b hab
      dsimp [g, move]
      split_ifs <;> linarith [show (0 : ℚ) ≤ d by positivity]
    let l := x ++ upperShift d x
    have lgood {r : ℚ} (hr : r ∈ l) (h : c < r) : Multiple d r := by
      rcases List.mem_append.mp hr with hx | hx
      · exact good hx h
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
        by_cases hh : c < s
        · simpa [move, hh, c] using inc (good hs hh)
        · simpa [move, hh, c] using good hs (by simpa [move, hh, c] using h)
    have target : upperShift d x ++ upperShift d (upperShift d x) = l.map g := by
      simp only [l, List.map_append]
      change x.map g ++ (upperShift d x).map (move d (threshold d (upperShift d x))) = _
      rw [invariant]
    rw [target]
    change Related l (l.map g)
    simp only [Related, List.forall₂_map_right_iff, List.forall₂_same]
    intro r hr
    refine ⟨?_, ?_, fun u _ => mono.lt_iff_lt.symm⟩
    · intro hp
      by_cases h : c < r
      · simpa [g, move, h] using posInt hd (inc (lgood hr h))
      · simpa [g, move, h] using hp
    · intro hn
      have hh : ¬ c < r := fun h => hn (posInt hd (lgood hr h))
      simp [g, move, hh]
  · intro eq
    have a : Multiple 1 2 := ⟨1, by norm_num⟩
    have b : Multiple 2 2 := ⟨0, by norm_num⟩
    have h := congrFun eq [2]
    norm_num [upperShift, threshold, mark, a, b, move] at h
