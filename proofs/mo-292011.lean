import OMAStatements.S_mo_292011

open OMA.S_mo_292011

private def frame (N : ℕ) : Fin 1 → Fin 3 → ℝ := fun _ => ![(N : ℝ),1,0]

private def coord (r : ℝ) : Fin 1 → ℝ := fun _ => r

private lemma inCell (N : ℕ) (a r : ℝ) :
    coord r ∈ images (frame N) a 1 ↔
    (0 ≤ r ∧ r ≤ 1) ∧ ∃ z : Fin 3 → ℤ,
      (z 0 - r * N : ℝ) * N + (z 1 - r : ℝ) = 0 ∧
      (z 0 - r * N : ℝ)^2 + (z 1 - r : ℝ)^2 + (z 2 : ℝ)^2 ≤ a^2 := by
  simp [images, point, frame, coord, Fin.sum_univ_three]

private lemma coordeq (s : Fin 1 → ℝ) : coord (s 0) = s := by
  funext j; fin_cases j; rfl

private lemma endpoint (N : ℕ) (a : ℝ) (r : ℝ) (h : r = 0 ∨ r = 1) :
    coord r ∈ images (frame N) a 1 := by
  apply (inCell N a r).mpr
  rcases h with rfl|rfl
  · exact ⟨by norm_num,0,by simp [sq_nonneg]⟩
  · exact ⟨by norm_num,![(N : ℤ),1,0],by simp [sq_nonneg]⟩

private lemma baseline (N : ℕ) : (images (frame N) 0 1).ncard = 2 := by
  classical
  have he : images (frame N) 0 1 = {coord 0, coord 1} := by
    ext s
    rw [← coordeq s]
    constructor
    · intro h
      obtain ⟨⟨h1,h2⟩,z,_,hz⟩ := (inCell N 0 _).mp h
      have e : (z 1 : ℝ) = s 0 := by
        nlinarith [sq_nonneg ((z 0 : ℝ) - s 0 * N), sq_nonneg (z 2 : ℝ),
          sq_nonneg ((z 1 : ℝ)-s 0)]
      rw [← e] at h1 h2 ⊢
      have h1' : 0 ≤ z 1 := by exact_mod_cast h1
      have h2' : z 1 ≤ 1 := by exact_mod_cast h2
      rcases (show z 1 = 0 ∨ z 1 = 1 by omega) with h|h <;> simp [h]
    · intro h
      rcases h with h|h
      · rw [h]; exact endpoint _ _ _ (.inl rfl)
      · have he' : coord (s 0) = coord 1 := h
        rw [he']; exact endpoint _ _ _ (.inr rfl)
  rw [he, Set.ncard_pair]
  intro e
  have := congrFun e 0
  norm_num [coord] at this

private lemma finiteCell (N : ℕ) (a : ℝ) : (images (frame N) a 1).Finite := by
  let D : ℤ := (N : ℤ)^2 + 1
  have hd : 0 < (D : ℝ) := by dsimp [D]; push_cast; positivity
  apply ((Set.finite_Icc (0 : ℤ) D).image (fun k : ℤ => coord ((k : ℝ)/D))).subset
  intro s hs
  obtain ⟨⟨h1,h2⟩,z,hz,_⟩ := (inCell N a (s 0)).mp (coordeq s ▸ hs)
  let k : ℤ := z 0 * N + z 1
  have hk : (k : ℝ) = s 0 * D := by dsimp [k,D]; push_cast; linarith only [hz]
  have hk0 : (0 : ℝ) ≤ k := by rw [hk]; positivity
  have hkD : (k : ℝ) ≤ D := by rw [hk]; nlinarith
  exact ⟨k, ⟨by exact_mod_cast hk0, by exact_mod_cast hkD⟩,
    by change coord ((k:ℝ)/D) = s; rw [(div_eq_iff hd.ne').mpr hk, coordeq]⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292011.main) := by
  classical
  rintro ⟨C,hC,h⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (C+1)
  have hN' : (0 : ℝ) < N := by linarith
  let D : ℝ := (N : ℝ)^2 + 1
  have hD : 0 < D := by dsimp [D]; positivity
  let L := Real.sqrt D
  have hL : 0 < L := Real.sqrt_pos.mpr hD
  have hL2 : L^2 = D := Real.sq_sqrt hD.le
  have hlN : (N : ℝ) < L := by dsimp [D] at hL2; nlinarith
  let r : ℝ := N/D
  let a : ℝ := 1/L
  have hr : 0 < r := div_pos hN' hD
  have hr' : r < 1 := by apply (div_lt_one hD).mpr; dsimp [D]; nlinarith [sq_nonneg ((N:ℝ)-1)]
  have ha : 0 ≤ a := (div_pos one_pos hL).le
  have ha2 : a^2 = 1/D := by dsimp [a]; rw [div_pow,hL2,one_pow]
  have hv : coord r ∈ images (frame N) a 1 := by
    apply (inCell _ _ _).mpr
    refine ⟨⟨hr.le,hr'.le⟩,![(1 : ℤ),0,0],?_⟩
    have e0 : (![(1 : ℤ),0,0] : Fin 3 → ℤ) 0 = 1 := rfl
    have e1 : (![(1 : ℤ),0,0] : Fin 3 → ℤ) 1 = 0 := rfl
    have e2 : (![(1 : ℤ),0,0] : Fin 3 → ℤ) 2 = 0 := rfl
    simp only [e0,e1,e2,Int.cast_one,Int.cast_zero]
    rw [ha2]
    dsimp [r]
    constructor
    · field_simp; dsimp [D]; ring
    · apply le_of_eq
      field_simp; dsimp [D]; ring
  have hthree : 3 ≤ (images (frame N) a 1).ncard := by
    have hsub : ({coord 0,coord 1,coord r} : Set (Fin 1 → ℝ)) ⊆ images (frame N) a 1 := by
      simpa only [Set.insert_subset_iff,Set.singleton_subset_iff] using
        And.intro (endpoint N a 0 (.inl rfl)) (And.intro (endpoint N a 1 (.inr rfl)) hv)
    have hn := Set.ncard_le_ncard hsub (finiteCell N a)
    have hdiff {x y : ℝ} (hh : x ≠ y) : coord x ≠ coord y := fun he => hh (congrFun he 0)
    have hnot : coord 0 ∉ ({coord 1, coord r} : Set _) := by
      simp [hdiff zero_ne_one, hdiff hr.ne]
    rw [Set.ncard_insert_of_notMem hnot, Set.ncard_pair (hdiff hr'.ne')] at hn
    exact hn
  have hi : integralFrame (frame N) := by
    intro j i; fin_cases i
    · exact ⟨(N:ℤ),by simp [frame]⟩
    · exact ⟨1,by simp [frame]⟩
    · exact ⟨0,by simp [frame]⟩
  have hvL : cellVolume (frame N) = L := by
    apply congrArg Real.sqrt
    calc
      _ = ∑ i, frame N 0 i * frame N 0 i := Matrix.det_fin_one _
      _ = D := by rw [Fin.sum_univ_three]; change (N:ℝ)*N+1*1+0*0 = (N:ℝ)^2+1; ring
  have hli : LinearIndependent ℝ (frame N) := by
    apply linearIndependent_unique_iff.mpr
    intro he
    have e := congrFun he 1
    norm_num [frame] at e
  have hbound := h 1 3 (by decide) (by decide) (frame N) hli a ha _ _
    (by simp [hasDensity,hi] : hasDensity (frame N) a ((images (frame N) a 1).ncard / cellVolume (frame N)))
    (by simp [hasDensity,hi] : hasDensity (frame N) 0 ((images (frame N) 0 1).ncard / cellVolume (frame N)))
  rw [baseline, hvL, ha2] at hbound
  norm_num at hbound
  have hc : (3 : ℝ) ≤ (images (frame N) a 1).ncard := by exact_mod_cast hthree
  have hb : (((images (frame N) a 1).ncard : ℝ)-2)/L ≤ C * D⁻¹ / 2 := by
    rw [sub_div]; linarith only [hbound]
  rw [div_le_iff₀ hL] at hb
  have h1 : 1 ≤ (C * (1/D) / 2) * L := by rw [one_div]; linarith
  field_simp at h1
  nlinarith [mul_pos hL (show 0 < 2*L-C by linarith)]
