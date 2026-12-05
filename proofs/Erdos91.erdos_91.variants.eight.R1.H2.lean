import OMAReductions.R_Erdos91_erdos_91_variants_eight_R1

/-! Two eight-p3 configurations in the triangular p4. -/


open EuclideanGeometry Finset Erdos91

private def p1 : Finset (ℤ × ℤ) :=
  {(-1, 0), (-1, 1), (0, 0), (0, 1), (0, 2), (1, -1), (1, 1), (2, -1)}

private def p2 : Finset (ℤ × ℤ) :=
  {(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0)}

private noncomputable def p3 (p : ℤ × ℤ) : ℝ² :=
  !₂[(p.1 : ℝ) + (p.2 : ℝ) / 2, (p.2 : ℝ) * Real.sqrt 3 / 2]

private noncomputable def p4 : (ℤ × ℤ) ↪ ℝ² where
  toFun := p3
  inj' := by
    intro p q h
    have hx := congrArg (fun x : ℝ² => x 0) h
    have hy := congrArg (fun x : ℝ² => x 1) h
    simp only [p3, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
    have hp : (p.2 : ℝ) = q.2 := by
      apply mul_right_cancel₀ (by positivity : Real.sqrt (3 : ℝ) ≠ 0)
      linarith
    exact Prod.ext (by exact_mod_cast (show (p.1 : ℝ) = q.1 by linarith)) (by exact_mod_cast hp)

private def p5 (p q : ℤ × ℤ) : ℤ :=
  let x := p.1 - q.1
  let y := p.2 - q.2
  x ^ 2 + x * y + y ^ 2

private theorem p6 (p q : ℤ × ℤ) :
    dist (p4 p) (p4 q) ^ 2 = (p5 p q : ℝ) := by
  change dist (p3 p) (p3 q) ^ 2 = _
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [p3, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs,
    p5, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_mul]
  calc
    _ = ((p.1 : ℝ) - q.1 + ((p.2 : ℝ) - q.2) / 2) ^ 2 +
        ((p.2 : ℝ) - q.2) ^ 2 * (Real.sqrt 3) ^ 2 / 4 := by ring
    _ = _ := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring

private def p7 : Finset ℤ := {1, 3, 4, 7}

private theorem p8 :
    p1.offDiag.image (fun p => p5 p.1 p.2) = p7 := by decide

private theorem p9 :
    p2.offDiag.image (fun p => p5 p.1 p.2) = p7 := by decide

private theorem p10 {α β : Type} (e : α ↪ β) (S : Finset α) :
    (S.map e).offDiag = S.offDiag.map (e.prodMap e) := by
  ext p
  rcases p with ⟨p, q⟩
  simp only [mem_offDiag, mem_map]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hxy⟩
    exact ⟨(x, y), ⟨hx, hy, fun h => hxy (congrArg e h)⟩, rfl⟩
  · rintro ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, h⟩
    have h' : (e x, e y) = (p, q) := h
    cases h'
    exact ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, fun he => hxy (e.injective he)⟩

private theorem p11 (S : Finset (ℤ × ℤ))
    (hc : S.offDiag.image (fun p => p5 p.1 p.2) = p7) :
    distinctDistances (S.map p4) ≤ 4 := by
  classical
  unfold distinctDistances distanceSet
  apply le_trans (card_le_card (t := p7.image (fun z : ℤ => Real.sqrt (z : ℝ))) ?_)
    ((card_image_le).trans (by decide))
  intro d hd
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
  rw [p10] at hp
  obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
  refine mem_image.mpr ⟨p5 q.1 q.2, ?_, ?_⟩
  · rw [← hc]
    exact mem_image.mpr ⟨q, hq, rfl⟩
  · change Real.sqrt (p5 q.1 q.2 : ℝ) = dist (p4 q.1) (p4 q.2)
    rw [← p6, Real.sqrt_sq dist_nonneg]

private theorem p12 (S : Finset (ℤ × ℤ))
    (hc : S.offDiag.image (fun p => p5 p.1 p.2) = p7) :
    (∀ z ∈ (S.map p4).offDiag, (1 : ℝ) ≤ dist z.1 z.2 ^ 2) ∧
      ∃ z ∈ (S.map p4).offDiag, dist z.1 z.2 ^ 2 = (1 : ℝ) := by
  rw [p10]
  constructor
  · intro z hz
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hz
    change (1 : ℝ) ≤ dist (p4 q.1) (p4 q.2) ^ 2
    rw [p6]
    have h : p5 q.1 q.2 ∈ p7 := by
      rw [← hc]
      exact mem_image.mpr ⟨q, hq, rfl⟩
    simp only [p7, mem_insert, mem_singleton] at h
    rcases h with h | h | h | h <;> rw [h] <;> norm_num
  · have h : (1 : ℤ) ∈ S.offDiag.image (fun p => p5 p.1 p.2) := by
      rw [hc]
      decide
    obtain ⟨q, hq, h1⟩ := mem_image.mp h
    refine ⟨(p4.prodMap p4) q, mem_map.mpr ⟨q, hq, rfl⟩, ?_⟩
    change dist (p4 q.1) (p4 q.2) ^ 2 = 1
    rw [p6, h1, Int.cast_one]

private noncomputable def p13 (S : Finset ℝ²) : ℕ :=
  S.offDiag.filter (fun z => dist z.1 z.2 ^ 2 = (1 : ℝ)) |>.card

private theorem p14 (S : Finset (ℤ × ℤ)) :
    p13 (S.map p4) = (S.offDiag.filter fun z => p5 z.1 z.2 = 1).card := by
  classical
  rw [p13, p10, filter_map, card_map]
  congr 1
  ext z
  simp only [mem_filter, Function.comp_apply]
  change (z ∈ S.offDiag ∧ dist (p4 z.1) (p4 z.2) ^ 2 = 1) ↔
    z ∈ S.offDiag ∧ p5 z.1 z.2 = 1
  rw [p6, ← Int.cast_one (R := ℝ), Int.cast_inj]

private theorem p15 : (p1.offDiag.filter
    fun z => p5 z.1 z.2 = 1).card = 20 := by decide

private theorem p16 : (p2.offDiag.filter
    fun z => p5 z.1 z.2 = 1).card = 28 := by decide

private theorem p17 (A B : Finset ℝ²)
    (hA : (∀ z ∈ A.offDiag, (1 : ℝ) ≤ dist z.1 z.2 ^ 2) ∧
      ∃ z ∈ A.offDiag, dist z.1 z.2 ^ 2 = (1 : ℝ))
    (hB : (∀ z ∈ B.offDiag, (1 : ℝ) ≤ dist z.1 z.2 ^ 2) ∧
      ∃ z ∈ B.offDiag, dist z.1 z.2 ^ 2 = (1 : ℝ))
    (hs : DilationEquivSimilar A B) : p13 A = p13 B := by
  classical
  obtain ⟨f, hf⟩ := hs
  let e : ℝ² ↪ ℝ² := ⟨f, f.injective⟩
  have hmap : A.map e = B := by
    ext p
    rw [mem_map]
    change (∃ q ∈ (A : Set ℝ²), f q = p) ↔ p ∈ (B : Set ℝ²)
    rw [← hf]
    rfl
  have hpair : A.offDiag.map (e.prodMap e) = B.offDiag :=
    (p10 e A).symm.trans (congrArg Finset.offDiag hmap)
  have hsquare (z : ℝ² × ℝ²) :
      dist ((e.prodMap e) z).1 ((e.prodMap e) z).2 ^ 2 =
        (Dilation.ratio f : ℝ) ^ 2 * dist z.1 z.2 ^ 2 := by
    change dist (f z.1) (f z.2) ^ 2 = _
    rw [Dilation.dist_eq, mul_pow]
  have hratio : (Dilation.ratio f : ℝ) ^ 2 = 1 := by
    apply le_antisymm
    · obtain ⟨z, hz, hd⟩ := hB.2
      rw [← hpair] at hz
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hz
      rw [hsquare] at hd
      calc
        (Dilation.ratio f : ℝ) ^ 2 = (Dilation.ratio f : ℝ) ^ 2 * 1 := by ring
        _ ≤ (Dilation.ratio f : ℝ) ^ 2 * dist u.1 u.2 ^ 2 :=
          mul_le_mul_of_nonneg_left (hA.1 u hu) (sq_nonneg _)
        _ = 1 := hd
    · obtain ⟨z, hz, hd⟩ := hA.2
      have hzB : (e.prodMap e) z ∈ B.offDiag := by
        rw [← hpair]
        exact mem_map.mpr ⟨z, hz, rfl⟩
      have hh := hB.1 _ hzB
      rwa [hsquare, hd, mul_one] at hh
  unfold p13
  rw [← hpair, filter_map, card_map]
  congr 1
  ext z
  simp only [mem_filter, Function.comp_apply, hsquare, hratio, one_mul]

theorem witnesses :
    ∃ A B : Finset ℝ², A.card = 8 ∧ B.card = 8 ∧
      distinctDistances A ≤ 4 ∧ distinctDistances B ≤ 4 ∧ ¬DilationEquivSimilar A B := by
  refine ⟨p1.map p4, p2.map p4, ?_, ?_,
    p11 _ p8, p11 _ p9, ?_⟩
  · rw [card_map]
    decide
  · rw [card_map]
    decide
  · intro h
    have hc := p17 _ _ (p12 _ p8) (p12 _ p9) h
    rw [p14, p14, p15, p16] at hc
    omega


theorem OMA.solution : OMA.R_Erdos91_erdos_91_variants_eight_R1.H2 := by
  exact witnesses
