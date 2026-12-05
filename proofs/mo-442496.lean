import OMAStatements.S_mo_442496

open OMA.S_mo_442496
namespace OMA.Mo442496

private def oct : Finset (Finset (Fin 6)) :=
  {{0,2,4},{0,2,5},{0,3,4},{0,3,5},{1,2,4},{1,2,5},{1,3,4},{1,3,5}}

private theorem surface : ClosedSurface oct := by
  refine ⟨⟨{0,2,4}, by decide +kernel⟩, by decide +kernel, ?_⟩
  intro v
  fin_cases v
  · exact ⟨[2,4,3,5], by decide +kernel⟩
  · exact ⟨[2,4,3,5], by decide +kernel⟩
  · exact ⟨[0,4,1,5], by decide +kernel⟩
  · exact ⟨[0,4,1,5], by decide +kernel⟩
  · exact ⟨[0,2,1,3], by decide +kernel⟩
  · exact ⟨[0,2,1,3], by decide +kernel⟩

private noncomputable def h (x : Coord 6) : ℝ := max 0 (min (x 0 - 1/8) (x 2 - 1/8))
private noncomputable def moveMass (x : Coord 6) (t : ℝ) : Coord 6 :=
  ![x 0 - t, x 1, x 2 + t, x 3, x 4, x 5]
private noncomputable def emb (x : Coord 6) : Coord 3 :=
  ![x 0 - x 1, x 2 - x 3, x 4 - x 5]
private noncomputable def fold (x : Coord 6) : Coord 3 := emb (moveMass x (h x))

private noncomputable def H (i : Fin 4) (j : Fin 2) (x : Coord 6) : ℝ :=
  ![![x 0 - 1/8, (0:ℝ)], ![x 2 - 1/8, 0], ![1/8 - x 0, x 0 - x 2], ![1/8 - x 2, x 2 - x 0]] i j
private noncomputable def t (i : Fin 4) (x : Coord 6) : ℝ := ![(0:ℝ), 0, x 0 - 1/8, x 2 - 1/8] i
private theorem pl : PiecewiseLinear oct fold := by
  refine ⟨4, fun _ => 2, H, fun i x => emb (moveMass x (t i x)), ?_, ?_, ?_, ?_⟩
  · intro i j x y r
    fin_cases i <;> fin_cases j <;> simp [H] <;> ring
  · intro i j x y r
    fin_cases i <;> fin_cases j <;> simp [emb, moveMass, t] <;> ring
  · intro x _
    by_cases hx : x 0 ≤ 1/8
    · exact ⟨0, fun j => by fin_cases j <;> simp [H] <;> linarith⟩
    by_cases hy : x 2 ≤ 1/8
    · exact ⟨1, fun j => by fin_cases j <;> simp [H] <;> linarith⟩
    by_cases hz : x 0 ≤ x 2
    · exact ⟨2, fun j => by fin_cases j <;> simp [H] <;> linarith⟩
    · exact ⟨3, fun j => by fin_cases j <;> simp [H] <;> linarith⟩
  · intro x _ i hi
    have ha := hi 0
    have hb := hi 1
    change emb (moveMass x (h x)) = emb (moveMass x (t i x))
    congr 2
    fin_cases i
    · simp [H] at ha
      rw [h, max_eq_left (show min (x 0 - 1/8) (x 2 - 1/8) ≤ 0 by exact le_trans (min_le_left ..) (by linarith))]
      simp [t]
    · simp [H] at ha
      rw [h, max_eq_left (show min (x 0 - 1/8) (x 2 - 1/8) ≤ 0 by exact le_trans (min_le_right ..) (by linarith))]
      simp [t]
    · simp [H] at ha hb
      rw [h, min_eq_left (by linarith), max_eq_right (by linarith)]
      simp [t]
    · simp [H] at ha hb
      rw [h, min_eq_right (by linarith), max_eq_right (by linarith)]
      simp [t]

private theorem min_bound (x : Coord 6) : 0 ≤ h x ∧ h x ≤ max 0 (x 0 - 1/8) :=
  ⟨le_max_left .., max_le_max le_rfl (min_le_left ..)⟩

private theorem stable {s : Finset (Fin 6)} {x : Coord 6} (hx : x ∈ simplex s) :
    moveMass x (h x) ∈ simplex s := by
  obtain ⟨hn, hs, hz⟩ := hx
  obtain ⟨hlo,hhi⟩ := min_bound x
  have h0 : h x ≤ x 0 := le_trans hhi (max_le (hn 0) (by linarith))
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [moveMass] <;> linarith [hn 0,hn 1,hn 2,hn 3,hn 4,hn 5]
  · simp [Fin.sum_univ_succ] at hs ⊢
    simp [moveMass]
    linarith
  · intro i hi
    have hx0 := hz i hi
    fin_cases i <;> simp only [Fin.reduceFinMk] at hx0 ⊢
    · have hh : h x = 0 := by linarith
      simpa [moveMass, hh] using hx0
    · simpa [moveMass] using hx0
    · have hh : h x = 0 := by
        unfold h
        rw [max_eq_left]
        exact le_trans (min_le_right ..) (by linarith)
      simpa [moveMass, hh] using hx0
    · simpa [moveMass] using hx0
    · simpa [moveMass] using hx0
    · simpa [moveMass] using hx0

private theorem noOpp : ∀ s ∈ oct, (0 ∉ s ∨ 1 ∉ s) ∧ (2 ∉ s ∨ 3 ∉ s) ∧ (4 ∉ s ∨ 5 ∉ s) := by
  intro s hs
  fin_cases hs <;> decide +kernel

private theorem separatedMass (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : a = 0 ∨ b = 0) :
    a = max 0 (a-b) ∧ b = max 0 (b-a) := by
  rcases hz with (rfl|rfl)
  · simp [hb]
  · simp [ha]

private theorem embedInjective {x y : Coord 6} (hx : x ∈ carrier oct) (hy : y ∈ carrier oct) (hxy : emb x = emb y) : x = y := by
  obtain ⟨s,hs,hxn,_,hxz⟩ := hx
  obtain ⟨u,hu,hyn,_,hyz⟩ := hy
  have he (j : Fin 3) := congrFun hxy j
  have hsplit (z : Coord 6) (s : Finset (Fin 6)) (hs : s ∈ oct)
      (hn : ∀ i, 0 ≤ z i) (hz : ∀ i ∉ s, z i = 0) :
      (z 0 = max 0 (z 0-z 1) ∧ z 1 = max 0 (z 1-z 0)) ∧
      (z 2 = max 0 (z 2-z 3) ∧ z 3 = max 0 (z 3-z 2)) ∧
      (z 4 = max 0 (z 4-z 5) ∧ z 5 = max 0 (z 5-z 4)) := by
    obtain ⟨h01,h23,h45⟩ := noOpp s hs
    exact ⟨separatedMass _ _ (hn 0) (hn 1) (h01.imp (hz 0) (hz 1)),
      separatedMass _ _ (hn 2) (hn 3) (h23.imp (hz 2) (hz 3)),
      separatedMass _ _ (hn 4) (hn 5) (h45.imp (hz 4) (hz 5))⟩
  obtain ⟨⟨x0,x1⟩,⟨x2,x3⟩,x4,x5⟩ := hsplit x s hs hxn hxz
  obtain ⟨⟨y0,y1⟩,⟨y2,y3⟩,y4,y5⟩ := hsplit y u hu hyn hyz
  have e0 := he 0
  have e1 := he 1
  have e2 := he 2
  simp [emb] at e0 e1 e2
  funext j
  fin_cases j
  · exact x0.trans ((congrArg (max 0) e0).trans y0.symm)
  · exact x1.trans ((congrArg (max 0) (by linarith only [e0] : x 1-x 0 = y 1-y 0)).trans y1.symm)
  · exact x2.trans ((congrArg (max 0) e1).trans y2.symm)
  · exact x3.trans ((congrArg (max 0) (by linarith only [e1] : x 3-x 2 = y 3-y 2)).trans y3.symm)
  · exact x4.trans ((congrArg (max 0) e2).trans y4.symm)
  · exact x5.trans ((congrArg (max 0) (by linarith only [e2] : x 5-x 4 = y 5-y 4)).trans y5.symm)

private theorem monoS {s u : Finset (Fin 6)} (hs : s ⊆ u) {x : Coord 6} (hx : x ∈ simplex s) : x ∈ simplex u :=
  ⟨hx.1,hx.2.1,fun i hi => hx.2.2 i (fun h => hi (hs h))⟩

private theorem disjointImages : ∀ s t : Finset (Fin 6), (∃ u ∈ oct, s ⊆ u) → (∃ v ∈ oct, t ⊆ v) → Disjoint s t →
    Disjoint (fold '' simplex s) (fold '' simplex t) := by
  rintro s t ⟨u,hu,hsu⟩ ⟨v,hv,htv⟩ hst
  apply Set.disjoint_left.mpr
  rintro w ⟨x,hx,rfl⟩ ⟨y,hy,hw⟩
  have hx' := stable hx
  have hy' := stable hy
  have he := embedInjective ⟨v,hv,monoS htv hy'⟩ ⟨u,hu,monoS hsu hx'⟩ hw
  rw [he] at hy'
  have hz (i : Fin 6) : moveMass x (h x) i = 0 := by
    by_cases hi : i ∈ s
    · exact hy'.2.2 i (fun hj => (Finset.disjoint_left.mp hst) hi hj)
    · exact hx'.2.2 i hi
  have ht := hx'.2.1
  simp only [hz, Finset.sum_const_zero] at ht
  norm_num at ht

private noncomputable def a : Coord 6 := ![(1/4:ℝ),0,1/2,0,1/4,0]
private noncomputable def b : Coord 6 := ![(3/8:ℝ),0,3/8,0,1/4,0]
private theorem aIn : a ∈ carrier oct := by
  refine ⟨{0,2,4}, by decide +kernel, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [a]
  · norm_num [a, Fin.sum_univ_succ]
  · intro i hi; fin_cases i <;> simp_all [a]
private theorem bIn : b ∈ carrier oct := by
  refine ⟨{0,2,4}, by decide +kernel, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [b]
  · norm_num [b, Fin.sum_univ_succ]
  · intro i hi; fin_cases i <;> simp_all [b]

end OMA.Mo442496
open OMA.Mo442496 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442496.main) := by
  intro all
  have hbad := all 6 oct fold surface pl disjointImages aIn bIn
  have ha : h a = 1/8 := by
    change max 0 (min ((1:ℝ)/4 - 1/8) ((1:ℝ)/2 - 1/8)) = 1/8
    norm_num [min_def, max_def]
  have hb : h b = 1/4 := by
    change max 0 (min ((3:ℝ)/8 - 1/8) ((3:ℝ)/8 - 1/8)) = 1/4
    norm_num [min_def, max_def]
  have he : fold a = fold b := by
    unfold fold
    rw [ha, hb]
    funext i
    fin_cases i
    · change (1:ℝ)/4 - 1/8 - 0 = 3/8 - 1/4 - 0
      norm_num
    · change (1:ℝ)/2 + 1/8 - 0 = 3/8 + 1/4 - 0
      norm_num
    · rfl
  have hh := congrFun (hbad he) 0
  norm_num [a,b] at hh
