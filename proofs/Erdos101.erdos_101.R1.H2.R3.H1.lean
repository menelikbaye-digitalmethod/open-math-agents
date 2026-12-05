import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3
import Mathlib

-- At most 4 d points of S lie on lines contained in a curve of degree at most d:
-- the curve contains at most d lines (restrict it to a line through a non-zero of it with a
-- generic slope; distinct lines give distinct roots of a nonzero univariate polynomial of
-- degree at most d), and each line carries at most four points of S.

namespace OMA.Helpers

open EuclideanGeometry MvPolynomial
open scoped Classical Polynomial

theorem comp101_mem_line_iff (x y p : EuclideanSpace ℝ (Fin 2)) (hxy : x ≠ y) :
    p ∈ line[ℝ, x, y] ↔
      (y 1 - x 1) * (p 0 - x 0) - (y 0 - x 0) * (p 1 - x 1) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    simp [AffineMap.lineMap_apply]
    ring
  · intro h
    by_cases hu : y 0 - x 0 = 0
    · have hw : y 1 - x 1 ≠ 0 := by
        intro hw
        apply hxy
        ext i
        fin_cases i
        · simp; linarith
        · simp; linarith
      refine ⟨(p 1 - x 1) / (y 1 - x 1), ?_⟩
      ext i
      fin_cases i
      · simp [AffineMap.lineMap_apply]
        rw [hu] at h
        have : p 0 - x 0 = 0 := by
          rcases mul_eq_zero.mp (by linarith : (y 1 - x 1) * (p 0 - x 0) = 0) with h1 | h1
          · exact absurd h1 hw
          · exact h1
        rw [hu]; simp; linarith
      · simp [AffineMap.lineMap_apply]
        field_simp
        ring
    · refine ⟨(p 0 - x 0) / (y 0 - x 0), ?_⟩
      ext i
      fin_cases i
      · simp [AffineMap.lineMap_apply]
        field_simp
        ring
      · simp [AffineMap.lineMap_apply]
        field_simp
        linear_combination h

theorem comp101_eval_restrict (F : MvPolynomial (Fin 2) ℝ) (g : Fin 2 → ℝ[X]) (t : ℝ) :
    (aeval g F).eval t = eval (fun i => (g i).eval t) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]


theorem comp101_forms_eq (a0 a1 u w b0 b1 u' w' P0 P1 l l' : ℝ)
    (hl : l = w * (P0 - a0) - u * (P1 - a1)) (hl' : l' = w' * (P0 - b0) - u' * (P1 - b1))
    (h1 : l * u' = l' * u) (h2 : l * w' = l' * w) (p0 p1 : ℝ) :
    l * (w' * (p0 - b0) - u' * (p1 - b1)) = l' * (w * (p0 - a0) - u * (p1 - a1)) := by
  have e : l' * (w * (a0 - b0) - u * (a1 - b1)) = 0 := by
    linear_combination -(P0 - b0) * h2 + (P1 - b1) * h1 - l * hl' + l' * hl
  linear_combination (p0 - b0) * h2 - (p1 - b1) * h1 + e


theorem comp101_line_eq (x y x' y' : EuclideanSpace ℝ (Fin 2)) (hxy : x ≠ y) (hxy' : x' ≠ y')
    (P : Fin 2 → ℝ)
    (hl0 : (y 1 - x 1) * (P 0 - x 0) - (y 0 - x 0) * (P 1 - x 1) ≠ 0)
    (hl0' : (y' 1 - x' 1) * (P 0 - x' 0) - (y' 0 - x' 0) * (P 1 - x' 1) ≠ 0)
    (h1 : ((y 1 - x 1) * (P 0 - x 0) - (y 0 - x 0) * (P 1 - x 1)) * (y' 0 - x' 0) =
      ((y' 1 - x' 1) * (P 0 - x' 0) - (y' 0 - x' 0) * (P 1 - x' 1)) * (y 0 - x 0))
    (h2 : ((y 1 - x 1) * (P 0 - x 0) - (y 0 - x 0) * (P 1 - x 1)) * (y' 1 - x' 1) =
      ((y' 1 - x' 1) * (P 0 - x' 0) - (y' 0 - x' 0) * (P 1 - x' 1)) * (y 1 - x 1)) :
    line[ℝ, x, y] = line[ℝ, x', y'] := by
  ext p
  rw [comp101_mem_line_iff x y p hxy, comp101_mem_line_iff x' y' p hxy']
  have key := comp101_forms_eq (x 0) (x 1) (y 0 - x 0) (y 1 - x 1) (x' 0) (x' 1)
    (y' 0 - x' 0) (y' 1 - x' 1) (P 0) (P 1) _ _ rfl rfl h1 h2 (p 0) (p 1)
  constructor
  · intro h
    rw [h, mul_zero] at key
    exact (mul_eq_zero.mp key).resolve_left hl0
  · intro h
    rw [h, mul_zero] at key
    exact (mul_eq_zero.mp key.symm).resolve_left hl0'

theorem comp101_subsingleton_slope (u w : ℝ) (h : ¬ (u = 0 ∧ w = 0)) :
    ({m : ℝ | m * u = w} : Set ℝ).Subsingleton := by
  intro m1 hm1 m2 hm2
  simp only [Set.mem_setOf_eq] at hm1 hm2
  by_cases hu : u = 0
  · exact absurd ⟨hu, by rw [← hm1, hu, mul_zero]⟩ h
  · have : (m1 - m2) * u = 0 := by linear_combination hm1 - hm2
    have := (mul_eq_zero.mp this).resolve_right hu
    linarith

theorem comp101_lines_le (d : ℕ) (F : MvPolynomial (Fin 2) ℝ) (hF : F ≠ 0)
    (hdeg : F.totalDegree ≤ d) (A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hA : ∀ L ∈ A, (∃ x y : EuclideanSpace ℝ (Fin 2), x ≠ y ∧ L = line[ℝ, x, y]) ∧
      ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ L → eval (fun i => p i) F = 0) :
    A.card ≤ d := by
  choose! X Y hXY hLeq using fun L hL => (hA L hL).1
  have hvan : ∀ L ∈ A, ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ L → eval (fun i => p i) F = 0 :=
    fun L hL => (hA L hL).2
  obtain ⟨P, hP⟩ : ∃ P : Fin 2 → ℝ, eval P F ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hF (MvPolynomial.funext fun x => by simpa using hcon x)
  set u : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ := fun L => Y L 0 - X L 0 with hu
  set w : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ := fun L => Y L 1 - X L 1 with hw
  set ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ :=
    fun L => w L * (P 0 - X L 0) - u L * (P 1 - X L 1) with hℓ
  have huw : ∀ L ∈ A, ¬ (u L = 0 ∧ w L = 0) := by
    rintro L hL ⟨h0, h1⟩
    apply hXY L hL
    ext i
    fin_cases i
    · simp only [hu] at h0; simp; linarith
    · simp only [hw] at h1; simp; linarith
  have hℓ0 : ∀ L ∈ A, ℓ L ≠ 0 := by
    intro L hL h0
    have hmem : WithLp.toLp 2 P ∈ L := by
      rw [hLeq L hL, comp101_mem_line_iff _ _ _ (hXY L hL)]
      simpa [hℓ, hu, hw] using h0
    exact hP (by simpa using hvan L hL _ hmem)
  -- the bad slopes
  set B : Set ℝ := (⋃ L ∈ A, {m : ℝ | m * u L = w L}) ∪
    ⋃ L ∈ A, ⋃ L' ∈ A, {m : ℝ | L ≠ L' ∧ ℓ L * (w L' - u L' * m) = ℓ L' * (w L - u L * m)}
    with hB
  have hBfin : B.Finite := by
    refine Set.Finite.union ?_ ?_
    · exact Set.Finite.biUnion A.finite_toSet fun L hL =>
        (comp101_subsingleton_slope (u L) (w L) (huw L hL)).finite
    · refine Set.Finite.biUnion A.finite_toSet fun L hL => ?_
      refine Set.Finite.biUnion A.finite_toSet fun L' hL' => ?_
      refine Set.Subsingleton.finite ?_
      rintro m1 ⟨hne, hm1⟩ m2 ⟨-, hm2⟩
      by_contra hm
      have hα : ℓ L' * u L - ℓ L * u L' = 0 := by
        have : (m1 - m2) * (ℓ L' * u L - ℓ L * u L') = 0 := by
          linear_combination hm1 - hm2
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hm)
      have hβ : ℓ L * w L' = ℓ L' * w L := by linear_combination hm1 - m1 * hα
      apply hne
      rw [hLeq L hL, hLeq L' hL']
      exact comp101_line_eq _ _ _ _ (hXY L hL) (hXY L' hL') P (hℓ0 L hL) (hℓ0 L' hL')
        (by linear_combination -hα) hβ
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset hBfin.toFinset
  rw [Set.Finite.mem_toFinset] at hm
  have hc : ∀ L ∈ A, w L - u L * m ≠ 0 := by
    intro L hL h0
    apply hm
    left
    exact Set.mem_biUnion hL (by simp only [Set.mem_setOf_eq]; linarith)
  set v : Fin 2 → ℝ := ![1, m] with hv
  set g : Fin 2 → ℝ[X] := fun i => Polynomial.C (v i) * Polynomial.X + Polynomial.C (P i) with hg
  set G : ℝ[X] := aeval g F with hG
  have hGeval : ∀ t, G.eval t = eval (fun i => P i + v i * t) F := by
    intro t
    rw [hG, comp101_eval_restrict]
    have hfun : (fun i => (g i).eval t) = fun i => P i + v i * t := by
      funext i
      simp [hg]
      ring
    rw [hfun]
  have hG0 : G ≠ 0 := by
    intro h0
    apply hP
    have := hGeval 0
    rw [h0] at this
    simpa using this.symm
  have hGdeg : G.natDegree ≤ d := by
    have := aeval_natDegree_le F hdeg g (fun i => Polynomial.natDegree_linear_le)
    simpa using this
  set t : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ := fun L => -ℓ L / (w L - u L * m)
    with ht
  have hroot : ∀ L ∈ A, t L ∈ G.roots.toFinset := by
    intro L hL
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hG0, Polynomial.IsRoot, hGeval]
    have hmem : WithLp.toLp 2 (fun i => P i + v i * t L) ∈ line[ℝ, X L, Y L] := by
      rw [comp101_mem_line_iff _ _ _ (hXY L hL)]
      have hcL := hc L hL
      simp only [hv, ht, Matrix.cons_val_zero, Matrix.cons_val_one]
      simp only [hℓ, hu, hw] at hcL ⊢
      field_simp
      ring
    rw [← hLeq L hL] at hmem
    simpa using hvan L hL _ hmem
  have hinj : Set.InjOn t A := by
    intro L hL L' hL' heq
    by_contra hne
    apply hm
    right
    refine Set.mem_biUnion hL (Set.mem_biUnion hL' ⟨hne, ?_⟩)
    have hcL := hc L hL
    have hcL' := hc L' hL'
    simp only [ht] at heq
    rw [div_eq_div_iff hcL hcL'] at heq
    linear_combination -heq
  calc A.card ≤ G.roots.toFinset.card := Finset.card_le_card_of_injOn t hroot hinj
    _ ≤ G.roots.card := Multiset.toFinset_card_le _
    _ ≤ G.natDegree := Polynomial.card_roots' G
    _ ≤ d := hGdeg

theorem comp101_collinear_of_sub_line (x y : EuclideanSpace ℝ (Fin 2))
    (U : Set (EuclideanSpace ℝ (Fin 2))) (hU : U ⊆ line[ℝ, x, y]) : Collinear ℝ U := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨x, y -ᵥ x, fun p hp => ?_⟩
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hU hp)
  exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩

theorem comp101_four_on_line (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hNC : NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))))
    (x y : EuclideanSpace ℝ (Fin 2)) : (S.filter (fun p => p ∈ line[ℝ, x, y])).card ≤ 4 := by
  by_contra h
  obtain ⟨U, hU, hUc⟩ := Finset.exists_subset_card_eq (show 5 ≤ (S.filter
    (fun p => p ∈ line[ℝ, x, y])).card by omega)
  apply hNC (U : Set (EuclideanSpace ℝ (Fin 2)))
    (fun p hp => (Finset.mem_filter.mp (hU hp)).1) U.finite_toSet
    (by rw [Set.ncard_coe_finset]; exact hUc)
  exact comp101_collinear_of_sub_line x y _ (fun p hp => (Finset.mem_filter.mp (hU hp)).2)

end OMA.Helpers

open EuclideanGeometry MvPolynomial OMA.Helpers
open scoped Classical Polynomial

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3.H1 := by
  intro d F hF hd S hNC
  set T := S.filter (fun p => ∃ x y : EuclideanSpace ℝ (Fin 2), x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
    ∀ q : EuclideanSpace ℝ (Fin 2), q ∈ line[ℝ, x, y] → eval (fun i => q i) F = 0) with hT
  choose! X Y hXY hpL hvan using fun p (hp : p ∈ T) => (Finset.mem_filter.mp hp).2
  set M := T.image (fun p => line[ℝ, X p, Y p]) with hMdef
  have hM : M.card ≤ d := by
    apply comp101_lines_le d F hF hd M
    intro L hL
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hL
    exact ⟨⟨X p, Y p, hXY p hp, rfl⟩, hvan p hp⟩
  have hcover : T ⊆ M.biUnion (fun L => S.filter (fun p => p ∈ L)) := by
    intro p hp
    rw [Finset.mem_biUnion]
    exact ⟨line[ℝ, X p, Y p], Finset.mem_image_of_mem _ hp,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, hpL p hp⟩⟩
  have hfour : ∀ L ∈ M, (S.filter (fun p => p ∈ L)).card ≤ 4 := by
    intro L hL
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hL
    exact comp101_four_on_line S hNC (X p) (Y p)
  calc T.card ≤ (M.biUnion (fun L => S.filter (fun p => p ∈ L))).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ L ∈ M, (S.filter (fun p => p ∈ L)).card := Finset.card_biUnion_le
    _ ≤ M.card • 4 := Finset.sum_le_card_nsmul _ _ _ hfour
    _ ≤ 4 * d := by rw [smul_eq_mul]; omega
-- Re-run after the statement or reduction merged upstream.
