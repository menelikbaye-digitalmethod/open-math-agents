import OMAStatements.S_mo_439787

open OMA.S_mo_439787
namespace OMA.Mo439787

private abbrev X := Fin 10
private abbrev ZPoint := Fin 4 → ℤ
private def ZV : X → ZPoint := ![
  ![-3, 2, 3, -1],
  ![-3, 0, -2, 0],
  ![-3, 1, -2, -3],
  ![0, 1, -3, -1],
  ![2, -2, 2, 0],
  ![3, -2, -3, 1],
  ![3, 0, 2, 0],
  ![3, -1, 2, 3],
  ![0, -1, 3, 1],
  ![-2, 2, -2, 0]]
private def V (i : X) : Point 4 := fun k => (ZV i k : ℝ)
private def zdot (c x : ZPoint) : ℤ := ∑ k, c k * x k

private theorem castDot (c : ZPoint) (i : X) :
    dot (fun k => (c k : ℝ)) (V i) = (zdot c (ZV i) : ℝ) := by
  simp [dot, V, zdot]

private def antipode : Equiv.Perm X where
  toFun := ![5,6,7,8,9,0,1,2,3,4]
  invFun := ![5,6,7,8,9,0,1,2,3,4]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem centerOK : ∀ i k, ZV (antipode i) k = -ZV i k := by decide +kernel
private def normalsV : X → ZPoint := ![
  ![0, 200, 120, 0],
  ![-200, -200, -80, 200],
  ![24, -112, -16, -304],
  ![108, 196, -92, -68],
  ![-22, -264, 68, -188],
  ![0, -200, -120, 0],
  ![200, 200, 80, -200],
  ![-24, 112, 16, 304],
  ![-108, -196, 92, 68],
  ![22, 264, -68, 188]]
private theorem vCheck : ∀ i j : X, j ≠ i → zdot (normalsV i) (ZV j) < zdot (normalsV i) (ZV i) := by decide +kernel

private def poly : Polytope 10 4 where
  vertex := V
  opposite := antipode
  central := by intro i; funext k; change (ZV (antipode i) k : ℝ) = -(ZV i k : ℝ); rw [centerOK, Int.cast_neg]
  extreme := by
    intro i
    refine ⟨fun k => (normalsV i k : ℝ), fun j h => ?_⟩
    rw [castDot, castDot]
    exact_mod_cast vCheck i j h

private def mask : X → Nat := ![990, 957, 891, 743, 487, 990, 957, 891, 247, 239]
private def edgeB (i j : X) : Bool := (mask i).testBit j.val
private def normalsE : X → X → ZPoint := ![
  ![![0, 0, 0, 0], ![-82, 16, 18, 122], ![16, 42, 46, -136], ![48, 126, 3, -58], ![1, -38, 61, -96], ![0, 0, 0, 0], ![90, 180, 90, -90], ![-36, 118, 54, 156], ![-44, -28, 71, 24], ![7, 184, 17, 78]],
  ![![0, 0, 0, 0], ![0, 0, 0, 0], ![-74, -138, -44, -46], ![-17, -4, -62, 7], ![-64, -168, -4, -31], ![-90, -180, -90, 90], ![0, 0, 0, 0], ![-106, -22, -16, 226], ![-99, -138, 16, 79], ![-68, 34, -58, 153]],
  ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![50, 75, -50, -100], ![-13, -181, 32, -202], ![36, -118, -54, -156], ![106, 22, 16, -226], ![0, 0, 0, 0], ![-46, -77, 24, -34], ![-3, 39, -18, -12]],
  ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![44, 28, -71, -24], ![99, 138, -16, -79], ![46, 77, -24, 34], ![0, 0, 0, 0], ![54, 148, -56, 16]],
  ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![-7, -184, -17, -78], ![68, -34, 58, -153], ![3, -39, 18, 12], ![-54, -148, 56, -16], ![0, 0, 0, 0]],
  ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![82, -16, -18, -122], ![-16, -42, -46, 136], ![-48, -126, -3, 58], ![-1, 38, -61, 96]],
  ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![74, 138, 44, 46], ![17, 4, 62, -7], ![64, 168, 4, 31]],
  ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![-50, -75, 50, 100], ![13, 181, -32, 202]],
  ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
  ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]]

private theorem eCheck : ∀ i j : X, i < j → edgeB i j = true →
    zdot (normalsE i j) (ZV i) = zdot (normalsE i j) (ZV j) ∧
      ∀ k, k ≠ i → k ≠ j → zdot (normalsE i j) (ZV k) < zdot (normalsE i j) (ZV i) := by
  decide +kernel

private theorem edgeOfData (i j : X) (hij : i < j) (h : edgeB i j = true) : edge V i j := by
  obtain ⟨he, hs⟩ := eCheck i j hij h
  refine ⟨ne_of_lt hij, fun k => (normalsE i j k : ℝ), ?_, ?_⟩
  · rw [castDot, castDot, he]
  · intro k hki hkj
    rw [castDot, castDot]
    exact_mod_cast hs k hki hkj

private theorem edgeSymm {i j : X} (h : edge V i j) : edge V j i := by
  obtain ⟨hn,c,he,hs⟩ := h
  exact ⟨hn.symm,c,he.symm, fun k hk h' => he ▸ hs k h' hk⟩

private theorem lin0 (c : Point 4) : dot c (V 0) = c 0 * (-3 : ℝ) + (c 1 * (2 : ℝ) + (c 2 * (3 : ℝ) + c 3 * (-1 : ℝ))) := by
  have h0 : ZV 0 0 = -3 := by decide +kernel
  have h1 : ZV 0 1 = 2 := by decide +kernel
  have h2 : ZV 0 2 = 3 := by decide +kernel
  have h3 : ZV 0 3 = -1 := by decide +kernel
  simp only [dot, V, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change c 0 * (ZV 0 0 : ℝ) + (c 1 * (ZV 0 1 : ℝ) + (c 2 * (ZV 0 2 : ℝ) + c 3 * (ZV 0 3 : ℝ))) = _
  rw [h0, h1, h2, h3]
  norm_num

private theorem lin1 (c : Point 4) : dot c (V 1) = c 0 * (-3 : ℝ) + (c 1 * (0 : ℝ) + (c 2 * (-2 : ℝ) + c 3 * (0 : ℝ))) := by
  have h0 : ZV 1 0 = -3 := by decide +kernel
  have h1 : ZV 1 1 = 0 := by decide +kernel
  have h2 : ZV 1 2 = -2 := by decide +kernel
  have h3 : ZV 1 3 = 0 := by decide +kernel
  simp only [dot, V, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change c 0 * (ZV 1 0 : ℝ) + (c 1 * (ZV 1 1 : ℝ) + (c 2 * (ZV 1 2 : ℝ) + c 3 * (ZV 1 3 : ℝ))) = _
  rw [h0, h1, h2, h3]
  norm_num

private theorem lin2 (c : Point 4) : dot c (V 2) = c 0 * (-3 : ℝ) + (c 1 * (1 : ℝ) + (c 2 * (-2 : ℝ) + c 3 * (-3 : ℝ))) := by
  have h0 : ZV 2 0 = -3 := by decide +kernel
  have h1 : ZV 2 1 = 1 := by decide +kernel
  have h2 : ZV 2 2 = -2 := by decide +kernel
  have h3 : ZV 2 3 = -3 := by decide +kernel
  simp only [dot, V, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change c 0 * (ZV 2 0 : ℝ) + (c 1 * (ZV 2 1 : ℝ) + (c 2 * (ZV 2 2 : ℝ) + c 3 * (ZV 2 3 : ℝ))) = _
  rw [h0, h1, h2, h3]
  norm_num

private theorem lin3 (c : Point 4) : dot c (V 3) = c 0 * (0 : ℝ) + (c 1 * (1 : ℝ) + (c 2 * (-3 : ℝ) + c 3 * (-1 : ℝ))) := by
  have h0 : ZV 3 0 = 0 := by decide +kernel
  have h1 : ZV 3 1 = 1 := by decide +kernel
  have h2 : ZV 3 2 = -3 := by decide +kernel
  have h3 : ZV 3 3 = -1 := by decide +kernel
  simp only [dot, V, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change c 0 * (ZV 3 0 : ℝ) + (c 1 * (ZV 3 1 : ℝ) + (c 2 * (ZV 3 2 : ℝ) + c 3 * (ZV 3 3 : ℝ))) = _
  rw [h0, h1, h2, h3]
  norm_num

private theorem lin4 (c : Point 4) : dot c (V 4) = c 0 * (2 : ℝ) + (c 1 * (-2 : ℝ) + (c 2 * (2 : ℝ) + c 3 * (0 : ℝ))) := by
  have h0 : ZV 4 0 = 2 := by decide +kernel
  have h1 : ZV 4 1 = -2 := by decide +kernel
  have h2 : ZV 4 2 = 2 := by decide +kernel
  have h3 : ZV 4 3 = 0 := by decide +kernel
  simp only [dot, V, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change c 0 * (ZV 4 0 : ℝ) + (c 1 * (ZV 4 1 : ℝ) + (c 2 * (ZV 4 2 : ℝ) + c 3 * (ZV 4 3 : ℝ))) = _
  rw [h0, h1, h2, h3]
  norm_num

private theorem lin5 (c : Point 4) : dot c (V 5) = c 0 * (3 : ℝ) + (c 1 * (-2 : ℝ) + (c 2 * (-3 : ℝ) + c 3 * (1 : ℝ))) := by
  have h0 : ZV 5 0 = 3 := by decide +kernel
  have h1 : ZV 5 1 = -2 := by decide +kernel
  have h2 : ZV 5 2 = -3 := by decide +kernel
  have h3 : ZV 5 3 = 1 := by decide +kernel
  simp only [dot, V, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change c 0 * (ZV 5 0 : ℝ) + (c 1 * (ZV 5 1 : ℝ) + (c 2 * (ZV 5 2 : ℝ) + c 3 * (ZV 5 3 : ℝ))) = _
  rw [h0, h1, h2, h3]
  norm_num

private theorem lin6 (c : Point 4) : dot c (V 6) = c 0 * (3 : ℝ) + (c 1 * (0 : ℝ) + (c 2 * (2 : ℝ) + c 3 * (0 : ℝ))) := by
  have h0 : ZV 6 0 = 3 := by decide +kernel
  have h1 : ZV 6 1 = 0 := by decide +kernel
  have h2 : ZV 6 2 = 2 := by decide +kernel
  have h3 : ZV 6 3 = 0 := by decide +kernel
  simp only [dot, V, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change c 0 * (ZV 6 0 : ℝ) + (c 1 * (ZV 6 1 : ℝ) + (c 2 * (ZV 6 2 : ℝ) + c 3 * (ZV 6 3 : ℝ))) = _
  rw [h0, h1, h2, h3]
  norm_num

private theorem lin7 (c : Point 4) : dot c (V 7) = c 0 * (3 : ℝ) + (c 1 * (-1 : ℝ) + (c 2 * (2 : ℝ) + c 3 * (3 : ℝ))) := by
  have h0 : ZV 7 0 = 3 := by decide +kernel
  have h1 : ZV 7 1 = -1 := by decide +kernel
  have h2 : ZV 7 2 = 2 := by decide +kernel
  have h3 : ZV 7 3 = 3 := by decide +kernel
  simp only [dot, V, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change c 0 * (ZV 7 0 : ℝ) + (c 1 * (ZV 7 1 : ℝ) + (c 2 * (ZV 7 2 : ℝ) + c 3 * (ZV 7 3 : ℝ))) = _
  rw [h0, h1, h2, h3]
  norm_num

private theorem lin8 (c : Point 4) : dot c (V 8) = c 0 * (0 : ℝ) + (c 1 * (-1 : ℝ) + (c 2 * (3 : ℝ) + c 3 * (1 : ℝ))) := by
  have h0 : ZV 8 0 = 0 := by decide +kernel
  have h1 : ZV 8 1 = -1 := by decide +kernel
  have h2 : ZV 8 2 = 3 := by decide +kernel
  have h3 : ZV 8 3 = 1 := by decide +kernel
  simp only [dot, V, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change c 0 * (ZV 8 0 : ℝ) + (c 1 * (ZV 8 1 : ℝ) + (c 2 * (ZV 8 2 : ℝ) + c 3 * (ZV 8 3 : ℝ))) = _
  rw [h0, h1, h2, h3]
  norm_num

private theorem lin9 (c : Point 4) : dot c (V 9) = c 0 * (-2 : ℝ) + (c 1 * (2 : ℝ) + (c 2 * (-2 : ℝ) + c 3 * (0 : ℝ))) := by
  have h0 : ZV 9 0 = -2 := by decide +kernel
  have h1 : ZV 9 1 = 2 := by decide +kernel
  have h2 : ZV 9 2 = -2 := by decide +kernel
  have h3 : ZV 9 3 = 0 := by decide +kernel
  simp only [dot, V, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change c 0 * (ZV 9 0 : ℝ) + (c 1 * (ZV 9 1 : ℝ) + (c 2 * (ZV 9 2 : ℝ) + c 3 * (ZV 9 3 : ℝ))) = _
  rw [h0, h1, h2, h3]
  norm_num

private theorem ne0_5 : ¬ edge V 0 5 := by
  rintro ⟨_,c,he,hs⟩
  have h1 := hs 1 (by decide) (by decide)
  have h6 := hs 6 (by decide) (by decide)
  simp only [lin0, lin5, lin1, lin6] at he h1 h6
  linarith only [he, h1, h6]

private theorem ne1_6 : ¬ edge V 1 6 := by
  rintro ⟨_,c,he,hs⟩
  have h0 := hs 0 (by decide) (by decide)
  have h5 := hs 5 (by decide) (by decide)
  simp only [lin1, lin6, lin0, lin5] at he h0 h5
  linarith only [he, h0, h5]

private theorem ne2_7 : ¬ edge V 2 7 := by
  rintro ⟨_,c,he,hs⟩
  have h0 := hs 0 (by decide) (by decide)
  have h5 := hs 5 (by decide) (by decide)
  simp only [lin2, lin7, lin0, lin5] at he h0 h5
  linarith only [he, h0, h5]

private theorem ne3_4 : ¬ edge V 3 4 := by
  rintro ⟨_,c,he,hs⟩
  have h0 := hs 0 (by decide) (by decide)
  have h2 := hs 2 (by decide) (by decide)
  have h5 := hs 5 (by decide) (by decide)
  have h6 := hs 6 (by decide) (by decide)
  simp only [lin3, lin4, lin0, lin2, lin5, lin6] at he h0 h2 h5 h6
  linarith only [he, h0, h2, h5, h6]

private theorem ne3_8 : ¬ edge V 3 8 := by
  rintro ⟨_,c,he,hs⟩
  have h0 := hs 0 (by decide) (by decide)
  have h5 := hs 5 (by decide) (by decide)
  simp only [lin3, lin8, lin0, lin5] at he h0 h5
  linarith only [he, h0, h5]

private theorem ne4_9 : ¬ edge V 4 9 := by
  rintro ⟨_,c,he,hs⟩
  have h0 := hs 0 (by decide) (by decide)
  have h5 := hs 5 (by decide) (by decide)
  simp only [lin4, lin9, lin0, lin5] at he h0 h5
  linarith only [he, h0, h5]

private theorem ne8_9 : ¬ edge V 8 9 := by
  rintro ⟨_,c,he,hs⟩
  have h0 := hs 0 (by decide) (by decide)
  have h1 := hs 1 (by decide) (by decide)
  have h2 := hs 2 (by decide) (by decide)
  have h7 := hs 7 (by decide) (by decide)
  simp only [lin8, lin9, lin0, lin1, lin2, lin7] at he h0 h1 h2 h7
  linarith only [he, h0, h1, h2, h7]

private theorem nonedgeCases : ∀ i j : X, i < j → edgeB i j = false →
    (i = 0 ∧ j = 5) ∨
    (i = 1 ∧ j = 6) ∨
    (i = 2 ∧ j = 7) ∨
    (i = 3 ∧ j = 4) ∨
    (i = 3 ∧ j = 8) ∨
    (i = 4 ∧ j = 9) ∨
    (i = 8 ∧ j = 9) := by decide +kernel

private theorem table_lt (i j : X) (hij : i < j) : edge V i j ↔ edgeB i j = true := by
  cases h : edgeB i j with
  | true => exact ⟨fun _ => rfl, fun _ => edgeOfData i j hij h⟩
  | false =>
    have hh := nonedgeCases i j hij h
    simp only [Bool.false_eq_true, iff_false]
    rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ne0_5
    · exact ne1_6
    · exact ne2_7
    · exact ne3_4
    · exact ne3_8
    · exact ne4_9
    · exact ne8_9

private theorem bSym : ∀ i j, edgeB i j = edgeB j i := by decide +kernel
private theorem bIrr : ∀ i, edgeB i i = false := by decide +kernel
private theorem table (i j : X) : edge V i j ↔ edgeB i j = true := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact table_lt i j h
  · rw [bIrr]
    simp [edge]
  · rw [bSym i j, ← table_lt j i h]
    exact ⟨edgeSymm,edgeSymm⟩

private def sigma : Equiv.Perm X := Equiv.swap 4 8
private theorem bIso : ∀ i j, edgeB i j = edgeB (sigma i) (sigma j) := by decide +kernel
private theorem iso : ∀ i j, edge poly.vertex i j ↔ edge poly.vertex (sigma i) (sigma j) := by
  intro i j
  change edge V i j ↔ edge V (sigma i) (sigma j)
  rw [table, table, bIso i j]

end OMA.Mo439787

open OMA.Mo439787 in
/-- A ten-vertex centrally symmetric four-polytope has a graph automorphism
swapping two vertices while fixing their antipodes. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439787.main) := by
  intro h
  exact (by decide +kernel : sigma (poly.opposite 4) ≠ poly.opposite (sigma 4))
    (h 10 4 4 poly poly sigma iso 4)
