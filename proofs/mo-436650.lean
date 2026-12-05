import OMAStatements.S_mo_436650

open Filter Topology OMA.S_mo_436650

private noncomputable def fEx (x y : ℝ) : ℝ :=
  if |x| < 1 ∧ |y| < 1 then (if x < 0 then 0 else 1) else x

private lemma fEx_surj : ∀ t : ℝ, ∃ x y : ℝ, fEx x y = t := by
  intro t
  refine ⟨t, 2, ?_⟩
  unfold fEx
  have h2 : ¬ (|t| < 1 ∧ |(2 : ℝ)| < 1) := by norm_num
  rw [if_neg h2]

theorem OMA.solution : type_of% @OMA.S_mo_436650.main := by
  intro hEq
  let z0 : Line := ((0 : ℝ) : Line)
  let z1 : Line := ((1 : ℝ) : Line)
  let z2 : Line := ((2 : ℝ) : Line)
  let X : Set Line := extend fEx {z0} {z0}
  have hNum : Number X := Number.apply fEx fEx_surj (Number.point z0) (Number.point z0)
  have hz0 : z0 ∈ X := by
    refine ⟨z0, Set.mem_singleton z0, z0, Set.mem_singleton z0,
      fun n => - (1 / ((n : ℝ) + 1 + 1)), fun _ => 0, ?_, ?_, ?_⟩
    · have h0 : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1 + 1))) atTop (𝓝 (0 : ℝ)) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) + 1)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        have h2 : Tendsto (fun n : ℕ => -((1 : ℝ) / ((n + 1 : ℕ) + 1))) atTop (𝓝 (0 : ℝ)) := by
          simpa using h1.neg
        simpa [Nat.cast_add, Nat.cast_one] using h2
      exact (OnePoint.continuous_coe.tendsto 0).comp h0
    · exact tendsto_const_nhds
    · have hfeq : ∀ n : ℕ, fEx (-(1 / ((n : ℝ) + 1 + 1))) 0 = 0 := by
        intro n
        unfold fEx
        have hpos : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
        have hlt1 : (1 : ℝ) / ((n : ℝ) + 1 + 1) < 1 := by
          rw [div_lt_one hpos]
          linarith
        have hneg : -(1 / ((n : ℝ) + 1 + 1)) < 0 := by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1 + 1) := by positivity
          linarith
        have habs : |-(1 / ((n : ℝ) + 1 + 1))| < 1 := by
          rw [abs_neg, abs_of_pos (by positivity)]
          exact hlt1
        have hy : |(0 : ℝ)| < 1 := by norm_num
        rw [if_pos ⟨habs, hy⟩, if_pos hneg]
      simp_rw [hfeq]
      exact tendsto_const_nhds
  have hz1 : z1 ∈ X := by
    refine ⟨z0, Set.mem_singleton z0, z0, Set.mem_singleton z0,
      fun _ => 0, fun _ => 0, tendsto_const_nhds, tendsto_const_nhds, ?_⟩
    have hfeq : fEx 0 0 = 1 := by unfold fEx; norm_num
    simp_rw [hfeq]
    exact tendsto_const_nhds
  have hNotSing : ¬ ∃ a : Line, X = {a} := by
    rintro ⟨a, ha⟩
    have h0a : z0 = a := by
      have := hz0; rw [ha] at this; exact Set.mem_singleton_iff.mp this
    have h1a : z1 = a := by
      have := hz1; rw [ha] at this; exact Set.mem_singleton_iff.mp this
    have h01 : z0 = z1 := h0a.trans h1a.symm
    have h01' : (0 : ℝ) = 1 := OnePoint.coe_eq_coe.mp h01
    norm_num at h01'
  have hMem : X ∈ {Y : Set Line | Number Y ∧ ¬ ∃ a : Line, Y = {a}} := ⟨hNum, hNotSing⟩
  rw [hEq, Set.mem_singleton_iff] at hMem
  have hz2 : z2 ∈ X := by rw [hMem]; trivial
  rcases hz2 with ⟨a, ha, b, hb, u, v, hu, hv, hf⟩
  rw [Set.mem_singleton_iff] at ha hb
  subst ha hb
  have hU : IsOpen ((↑) '' Set.Ioo (-1 : ℝ) 1 : Set Line) :=
    OnePoint.isOpenMap_coe _ isOpen_Ioo
  have h0U : z0 ∈ ((↑) '' Set.Ioo (-1 : ℝ) 1 : Set Line) :=
    ⟨0, by norm_num, rfl⟩
  have huEv : ∀ᶠ n in atTop, |u n| < 1 := by
    filter_upwards [hu.eventually (hU.mem_nhds h0U)] with n hn
    rcases hn with ⟨x, hx, hxe⟩
    have := OnePoint.coe_eq_coe.mp hxe
    subst this
    exact abs_lt.mpr hx
  have hvEv : ∀ᶠ n in atTop, |v n| < 1 := by
    filter_upwards [hv.eventually (hU.mem_nhds h0U)] with n hn
    rcases hn with ⟨x, hx, hxe⟩
    have := OnePoint.coe_eq_coe.mp hxe
    subst this
    exact abs_lt.mpr hx
  have hV : IsOpen ((↑) '' Set.Ioi (3 / 2 : ℝ) : Set Line) :=
    OnePoint.isOpenMap_coe _ isOpen_Ioi
  have h2V : z2 ∈ ((↑) '' Set.Ioi (3 / 2 : ℝ) : Set Line) :=
    ⟨2, by norm_num, rfl⟩
  have hfEv : ∀ᶠ n in atTop, (3 / 2 : ℝ) < fEx (u n) (v n) := by
    filter_upwards [hf.eventually (hV.mem_nhds h2V)] with n hn
    rcases hn with ⟨x, hx, hxe⟩
    have := OnePoint.coe_eq_coe.mp hxe
    subst this
    exact hx
  obtain ⟨n, h1, h2, h3⟩ := (huEv.and (hvEv.and hfEv)).exists
  unfold fEx at h3
  rw [if_pos ⟨h1, h2⟩] at h3
  split_ifs at h3 <;> norm_num at h3
