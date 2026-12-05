import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R3

open EuclideanGeometry
open scoped BigOperators Classical

private theorem maximum_incidence_degree
    {η : ℝ} (hη : 0 < η) {n : ℕ} (X : Finset ℝ²)
    (B : Finset (AffineSubspace ℝ ℝ²)) (hXn : X.card ≤ n)
    (hcover : B.card ≤ ∑ x ∈ X, (B.filter (fun L => x ∈ L)).card)
    (hdense : η * (n : ℝ)^2 < (B.card : ℝ)) :
    ∃ x ∈ X, η * (n : ℝ) < ((B.filter (fun L => x ∈ L)).card : ℝ) ∧
      B.card ≤ (B.filter (fun L => x ∈ L)).card * X.card := by
  classical
  let deg := fun x : ℝ² => (B.filter (fun L => x ∈ L)).card
  have hX : X.Nonempty := by
    by_contra h
    have he : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hB : B.card = 0 := by simpa [he] using hcover
    rw [hB, Nat.cast_zero] at hdense
    exact (not_lt_of_ge (mul_nonneg hη.le (sq_nonneg (n : ℝ)))) hdense
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image X deg hX
  have hcount : B.card ≤ deg x * X.card := calc
    _ ≤ ∑ y ∈ X, deg y := hcover
    _ ≤ ∑ _y ∈ X, deg x := Finset.sum_le_sum (fun y hy => hmax y hy)
    _ = _ := by simp [mul_comm]
  refine ⟨x, hx, ?_, hcount⟩
  change η * (n : ℝ) < (deg x : ℝ)
  by_contra! h
  have hXn' : (X.card : ℝ) ≤ n := by exact_mod_cast hXn
  have hcount' : (B.card : ℝ) ≤ (deg x : ℝ) * X.card := by exact_mod_cast hcount
  have hprod : (deg x : ℝ) * X.card ≤ (η * (n : ℝ)) * n :=
    mul_le_mul h hXn' (Nat.cast_nonneg _) (mul_nonneg hη.le (Nat.cast_nonneg _))
  have hu : (η * (n : ℝ)) * n = η * (n : ℝ)^2 := by ring
  exact (not_lt_of_ge (hcount'.trans (hprod.trans_eq hu))) hdense

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R3.H2 := by
  classical
  intro η hη n S X Y Z hS hX hY hZ B hcoverX hcoverY hcoverZ hdense
  exact ⟨maximum_incidence_degree hη X B ((Finset.card_le_card hX).trans hS) hcoverX hdense,
    maximum_incidence_degree hη Y B ((Finset.card_le_card hY).trans hS) hcoverY hdense,
    maximum_incidence_degree hη Z B ((Finset.card_le_card hZ).trans hS) hcoverZ hdense⟩
