import OMAReductions.R_Erdos101_erdos_101_R41
import Mathlib

-- Step Erdos101.erdos_101.R41.H1: polar coordinates of the lines of B about a centre o off all
-- lines and points, concurrency as collinearity of poles, and Kelvin inversion.
-- Credit: @faddat

/-!
Each line of `B` is `{X | n0 X0 + n1 X1 = c}` with `(n0, n1) ≠ 0`, a proper affine subspace, hence
of Lebesgue measure zero; so is the finite set `S`. Pick `o` outside all of them. A line not
through `o` is `{p | u (p0 - o0) + v (p1 - o1) = 1}` for unique `(u, v)`; three lines through one
point `p ≠ o` have collinear poles (both differences are orthogonal to `p - o ≠ 0`). Inversion
`a ↦ a / |a|^2` is injective, and it maps the line to the circle through `o` with centre `(u, v)/2`.
-/

namespace OMA.R41H1Proof

open EuclideanGeometry MeasureTheory

lemma lm (P Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q t) i = P i + t * (Q i - P i) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma pt_eq {X Y : EuclideanSpace ℝ (Fin 2)} (h0 : X 0 = Y 0) (h1 : X 1 = Y 1) : X = Y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma mkpt (x y : ℝ) : ∃ R : EuclideanSpace ℝ (Fin 2), R 0 = x ∧ R 1 = y :=
  ⟨!₂[x, y], by simp, by simp⟩

lemma axis {S : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    {U V : EuclideanSpace ℝ (Fin 2)} (hUV : U ≠ V) (hU : U ∈ L) (hV : V ∈ L) {n0 n1 c : ℝ}
    (hn : n0 ≠ 0 ∨ n1 ≠ 0) (eU : n0 * U 0 + n1 * U 1 = c) (eV : n0 * V 0 + n1 * V 1 = c)
    (X : EuclideanSpace ℝ (Fin 2)) : X ∈ L ↔ n0 * X 0 + n1 * X 1 = c := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hU hV hUV, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    rw [lm, lm]
    linear_combination (1 - t) * eU + t * eV
  · intro eX
    have cross : (X 0 - U 0) * (V 1 - U 1) - (X 1 - U 1) * (V 0 - U 0) = 0 := by
      rcases hn with hn | hn
      · refine (mul_eq_zero.mp ?_).resolve_left hn
        linear_combination (V 1 - U 1) * (eX - eU) - (X 1 - U 1) * (eV - eU)
      · refine (mul_eq_zero.mp ?_).resolve_left hn
        linear_combination (X 0 - U 0) * (eV - eU) - (V 0 - U 0) * (eX - eU)
    have hw : (V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2 ≠ 0 := by
      intro h
      apply hUV
      have h0 : (V 0 - U 0) ^ 2 = 0 := by linarith [sq_nonneg (V 0 - U 0), sq_nonneg (V 1 - U 1)]
      have h1 : (V 1 - U 1) ^ 2 = 0 := by linarith [sq_nonneg (V 0 - U 0), sq_nonneg (V 1 - U 1)]
      have h0' := (pow_eq_zero_iff two_ne_zero).mp h0
      have h1' := (pow_eq_zero_iff two_ne_zero).mp h1
      exact pt_eq (by linarith) (by linarith)
    have hinv := mul_inv_cancel₀ hw
    refine ⟨((X 0 - U 0) * (V 0 - U 0) + (X 1 - U 1) * (V 1 - U 1)) *
      ((V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2)⁻¹, pt_eq ?_ ?_⟩
    · rw [lm]
      linear_combination (X 0 - U 0) * hinv - ((V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2)⁻¹ *
        (V 1 - U 1) * cross
    · rw [lm]
      linear_combination (X 1 - U 1) * hinv + ((V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2)⁻¹ *
        (V 0 - U 0) * cross


lemma lineEq {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ n0 n1 c : ℝ, (n0 ≠ 0 ∨ n1 ≠ 0) ∧
      ∀ X : EuclideanSpace ℝ (Fin 2), X ∈ L ↔ n0 * X 0 + n1 * X 1 = c := by
  have hL' := hL
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL'
  have hn : b 1 - a 1 ≠ 0 ∨ a 0 - b 0 ≠ 0 := by
    by_contra h
    push_neg at h
    exact hab (pt_eq (by linarith [h.2]) (by linarith [h.1]))
  refine ⟨b 1 - a 1, a 0 - b 0, (b 1 - a 1) * a 0 + (a 0 - b 0) * a 1, hn, ?_⟩
  exact axis hL hab (left_mem_affineSpan_pair ℝ a b) (right_mem_affineSpan_pair ℝ a b) hn rfl
    (by ring)

lemma ne_top {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) : L ≠ ⊤ := by
  obtain ⟨n0, n1, c, hn, hX⟩ := lineEq hL
  intro htop
  obtain ⟨P, hP0, hP1⟩ := mkpt 0 0
  obtain ⟨Q, hQ0, hQ1⟩ := mkpt n0 n1
  have e1 := (hX P).mp (by rw [htop]; exact AffineSubspace.mem_top _ _ _)
  have e2 := (hX Q).mp (by rw [htop]; exact AffineSubspace.mem_top _ _ _)
  rw [hP0, hP1] at e1
  rw [hQ0, hQ1] at e2
  have : n0 ^ 2 + n1 ^ 2 = 0 := by linear_combination e2 - e1
  rcases hn with hn | hn
  · exact hn (by nlinarith [sq_nonneg n0, sq_nonneg n1])
  · exact hn (by nlinarith [sq_nonneg n0, sq_nonneg n1])

lemma exists_center (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (B : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ o : EuclideanSpace ℝ (Fin 2), o ∉ (S : Set (EuclideanSpace ℝ (Fin 2))) ∧ ∀ L ∈ B, o ∉ L := by
  have hnull : volume ((S : Set (EuclideanSpace ℝ (Fin 2))) ∪
      ⋃ L ∈ (B : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))),
        (L : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
    apply measure_union_null (S.finite_toSet.measure_zero _)
    rw [measure_biUnion_null_iff B.countable_toSet]
    intro L hL
    exact Measure.addHaar_affineSubspace _ L (ne_top (hB L hL))
  by_contra h
  push_neg at h
  have hU : ((S : Set (EuclideanSpace ℝ (Fin 2))) ∪
      ⋃ L ∈ (B : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))),
        (L : Set (EuclideanSpace ℝ (Fin 2)))) = Set.univ := by
    ext o
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true, Finset.mem_coe,
      SetLike.mem_coe, exists_prop]
    by_cases ho : o ∈ (S : Set (EuclideanSpace ℝ (Fin 2)))
    · exact Or.inl ho
    · obtain ⟨L, hL, hoL⟩ := h o ho
      exact Or.inr ⟨L, hL, hoL⟩
  rw [hU] at hnull
  exact (isOpen_univ.measure_pos volume Set.univ_nonempty).ne' hnull

lemma polar {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    {o : EuclideanSpace ℝ (Fin 2)} (ho : o ∉ L) :
    ∃ uv : ℝ × ℝ, ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ L ↔ uv.1 * (p 0 - o 0) + uv.2 * (p 1 - o 1) = 1 := by
  obtain ⟨n0, n1, c, _, hX⟩ := lineEq hL
  have hc : c - (n0 * o 0 + n1 * o 1) ≠ 0 := by
    intro h
    apply ho
    rw [hX]
    linarith
  refine ⟨(n0 / (c - (n0 * o 0 + n1 * o 1)), n1 / (c - (n0 * o 0 + n1 * o 1))), fun p => ?_⟩
  rw [hX]
  have e : n0 / (c - (n0 * o 0 + n1 * o 1)) * (p 0 - o 0) +
      n1 / (c - (n0 * o 0 + n1 * o 1)) * (p 1 - o 1) =
      (n0 * (p 0 - o 0) + n1 * (p 1 - o 1)) / (c - (n0 * o 0 + n1 * o 1)) := by ring
  simp only
  rw [e, div_eq_one_iff_eq hc]
  constructor <;> intro h <;> linarith

end OMA.R41H1Proof

open OMA.R41H1Proof in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R41.H1 := by
  intro S B hB
  obtain ⟨o, hoS, hoB⟩ := exists_center S B hB
  have hex : ∀ L ∈ B, ∃ uv : ℝ × ℝ, ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ L ↔ uv.1 * (p 0 - o 0) + uv.2 * (p 1 - o 1) = 1 :=
    fun L hL => polar (hB L hL) (hoB L hL)
  classical
  let F : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ × ℝ :=
    fun L => if h : L ∈ B then Classical.choose (hex L h) else (0, 0)
  have hF : ∀ L ∈ B, ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ L ↔ (F L).1 * (p 0 - o 0) + (F L).2 * (p 1 - o 1) = 1 := by
    intro L hL
    have := Classical.choose_spec (hex L hL)
    simp only [F, dif_pos hL]
    exact this
  have pos : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ o → (x 0 - o 0) ^ 2 + (x 1 - o 1) ^ 2 ≠ 0 := by
    intro x hx h
    apply hx
    have h0 : (x 0 - o 0) ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 - o 0), sq_nonneg (x 1 - o 1)]
    have h1 : (x 1 - o 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 - o 0), sq_nonneg (x 1 - o 1)]
    have h0' := (pow_eq_zero_iff two_ne_zero).mp h0
    have h1' := (pow_eq_zero_iff two_ne_zero).mp h1
    exact pt_eq (by linarith) (by linarith)
  refine ⟨o, fun L => (F L).1, fun L => (F L).2, ?_, hoB, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have : p ≠ o := fun h => hoS (h ▸ hp)
    by_contra hle
    push_neg at hle
    apply this
    have h0 : (p 0 - o 0) ^ 2 = 0 := by nlinarith [sq_nonneg (p 0 - o 0), sq_nonneg (p 1 - o 1)]
    have h1 : (p 1 - o 1) ^ 2 = 0 := by nlinarith [sq_nonneg (p 0 - o 0), sq_nonneg (p 1 - o 1)]
    have h0' := (pow_eq_zero_iff two_ne_zero).mp h0
    have h1' := (pow_eq_zero_iff two_ne_zero).mp h1
    exact pt_eq (by linarith) (by linarith)
  · intro L hL
    refine ⟨?_, hF L hL⟩
    obtain ⟨n0, n1, c, _, hX⟩ := lineEq (hB L hL)
    have hLne : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
      obtain ⟨⟨a, _, b, _, _, hab⟩, _⟩ := hB L hL
      exact ⟨a, hab ▸ left_mem_affineSpan_pair ℝ a b⟩
    obtain ⟨a, ha⟩ := hLne
    have e := (hF L hL a).mp ha
    by_contra hle
    push_neg at hle
    have hu : (F L).1 = 0 := by nlinarith [sq_nonneg (F L).1, sq_nonneg (F L).2]
    have hv : (F L).2 = 0 := by nlinarith [sq_nonneg (F L).1, sq_nonneg (F L).2]
    rw [hu, hv] at e
    norm_num at e
  · intro L₁ h1 L₂ h2 hu hv
    ext p
    rw [hF L₁ h1, hF L₂ h2]
    simp only at hu hv
    rw [hu, hv]
  · intro L₁ h1 L₂ h2 L₃ h3 p hp1 hp2 hp3
    have e1 := (hF L₁ h1 p).mp hp1
    have e2 := (hF L₂ h2 p).mp hp2
    have e3 := (hF L₃ h3 p).mp hp3
    have hA := pos p (fun h => hoB L₁ h1 (h ▸ hp1))
    simp only
    have k0 : (p 0 - o 0) * (((F L₂).1 - (F L₁).1) * ((F L₃).2 - (F L₁).2) -
        ((F L₂).2 - (F L₁).2) * ((F L₃).1 - (F L₁).1)) = 0 := by
      linear_combination ((F L₃).2 - (F L₁).2) * (e2 - e1) - ((F L₂).2 - (F L₁).2) * (e3 - e1)
    have k1 : (p 1 - o 1) * (((F L₂).1 - (F L₁).1) * ((F L₃).2 - (F L₁).2) -
        ((F L₂).2 - (F L₁).2) * ((F L₃).1 - (F L₁).1)) = 0 := by
      linear_combination ((F L₂).1 - (F L₁).1) * (e3 - e1) - ((F L₃).1 - (F L₁).1) * (e2 - e1)
    rcases mul_eq_zero.mp k0 with z0 | z0
    · rcases mul_eq_zero.mp k1 with z1 | z1
      · exact absurd (by rw [z0, z1]; ring) hA
      · exact z1
    · exact z0
  · intro p hp q hq h0 h1
    have hpo : p ≠ o := fun h => hoS (h ▸ hp)
    have hqo : q ≠ o := fun h => hoS (h ▸ hq)
    have hA := pos p hpo
    have hB' := pos q hqo
    rw [div_eq_div_iff hA hB'] at h0 h1
    have k : ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) * ((q 0 - o 0) ^ 2 + (q 1 - o 1) ^ 2) *
        (((q 0 - o 0) ^ 2 + (q 1 - o 1) ^ 2) - ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2)) = 0 := by
      linear_combination ((p 0 - o 0) * ((q 0 - o 0) ^ 2 + (q 1 - o 1) ^ 2) +
          (q 0 - o 0) * ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2)) * h0 +
        ((p 1 - o 1) * ((q 0 - o 0) ^ 2 + (q 1 - o 1) ^ 2) +
          (q 1 - o 1) * ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2)) * h1
    have hAB : (q 0 - o 0) ^ 2 + (q 1 - o 1) ^ 2 = (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 := by
      rcases mul_eq_zero.mp k with k | k
      · rcases mul_eq_zero.mp k with k | k
        · exact absurd k hA
        · exact absurd k hB'
      · linarith
    rw [hAB] at h0 h1
    have z0 := mul_right_cancel₀ hA h0
    have z1 := mul_right_cancel₀ hA h1
    exact pt_eq (by linarith) (by linarith)
  · intro L hL p hp
    rw [hF L hL]
    simp only
    have hA := hp.ne'
    have key : ((p 0 - o 0) / ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) - (F L).1 / 2) ^ 2 +
        ((p 1 - o 1) / ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) - (F L).2 / 2) ^ 2 -
        ((F L).1 ^ 2 + (F L).2 ^ 2) / 4 =
        (1 - ((F L).1 * (p 0 - o 0) + (F L).2 * (p 1 - o 1))) /
          ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) := by
      field_simp
      ring
    constructor
    · intro h
      have z : (1 - ((F L).1 * (p 0 - o 0) + (F L).2 * (p 1 - o 1))) /
          ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) = 0 := by
        rw [div_eq_zero_iff]; left; linarith
      rw [← key] at z
      linarith
    · intro h
      rw [h, sub_self] at key
      rcases div_eq_zero_iff.mp key.symm with z | z
      · linarith
      · exact absurd z hA
