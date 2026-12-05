import OMAStatements.S_mo_186949

open OMA.S_mo_186949

theorem OMA.solution : type_of% @OMA.S_mo_186949.main := by
  intro x y hx hy hzero
  funext t
  by_contra hne
  let r := dist (x t) (y t) / 3
  have hr : 0 < r := div_pos (dist_pos.mpr hne) (by norm_num)
  obtain ⟨a, ha, hxa⟩ := Metric.continuousWithinAt_iff.mp (hx.1 t) r hr
  obtain ⟨b, hb, hyb⟩ := Metric.continuousWithinAt_iff.mp (hy.1 t) r hr
  let d := min (min a b) r
  have hd : 0 < d := lt_min (lt_min ha hb) hr
  obtain ⟨l, hl⟩ := iInf_lt_iff.mp (hzero ▸ ENNReal.ofReal_pos.mpr hd)
  have htime s : dist (l.val s) s < d :=
    edist_lt_ofReal.mp ((le_iSup (fun t => edist (l.val t) t) s).trans_lt ((le_max_right _ _).trans_lt hl))
  obtain ⟨u, hu⟩ := l.property.2.2 t
  -- Both times are at or after t, and one of them equals t.
  let s := max t u
  have hs : dist (l.val s) t < d ∧ dist s t < d := by
    rcases le_total t u with h | h
    · simpa [s, max_eq_right h, hu, dist_comm u t, hd] using htime u
    · simpa [s, max_eq_left h, hd] using htime t
  have L := hxa (hu.ge.trans (l.property.1 (le_max_right t u)))
    (hs.1.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have R := hyb (le_max_left t u)
    (hs.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have M : dist (x (l.val s)) (y s) < d :=
    edist_lt_ofReal.mp ((le_iSup (fun t => edist (x (l.val t)) (y t)) s).trans_lt ((le_max_left _ _).trans_lt hl))
  have tri := dist_triangle4_right (x t) (y t) (x (l.val s)) (y s)
  rw [dist_comm (x t) (x (l.val s)), dist_comm (y t) (y s)] at tri
  change dist (x (l.val s)) (x t) < r at L
  change dist (y s) (y t) < r at R
  have Mr := M.trans_le (min_le_right (min a b) r)
  dsimp [r] at L R Mr
  linarith
