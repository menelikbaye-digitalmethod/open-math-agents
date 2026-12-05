import OMAStatements.S_arxiv_2509_08190
import Mathlib

namespace OMASol
open Real Matrix
open OMA.S_arxiv_2509_08190 (Mproj Rot mu nieuwland tetrahedron)

noncomputable def Tet (a b : ℝ) : Set (Fin 3 → ℝ) :=
  convexHull ℝ {![0, 1, -(a / 4)], ![b / 2, -1 / 2, -(a / 4)], ![-(b / 2), -1 / 2, -(a / 4)],
    ![0, 0, 3 * a / 4]}

lemma tet_eq : tetrahedron = Tet √2 √3 := by
  have e1 : √(1 / 8 : ℝ) = √2 / 4 := by
    rw [show (1 / 8 : ℝ) = (√2 / 4) ^ 2 by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]
    exact Real.sqrt_sq (by positivity)
  have e2 : √(3 / 4 : ℝ) = √3 / 2 := by
    rw [show (3 / 4 : ℝ) = (√3 / 2) ^ 2 by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]
    exact Real.sqrt_sq (by positivity)
  have e3 : √(9 / 8 : ℝ) = 3 * √2 / 4 := by
    rw [show (9 / 8 : ℝ) = (3 * √2 / 4) ^ 2 by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num]
    exact Real.sqrt_sq (by positivity)
  unfold tetrahedron Tet
  rw [e1, e2, e3]

lemma angle_exists (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : ∃ t, cos t = c ∧ sin t = s := by
  have hc1 : -1 ≤ c := by nlinarith [sq_nonneg (c + 1), sq_nonneg s]
  have hc2 : c ≤ 1 := by nlinarith [sq_nonneg (c - 1), sq_nonneg s]
  have hs : √(1 - c ^ 2) = |s| := by
    rw [show 1 - c ^ 2 = s ^ 2 by linarith]; exact Real.sqrt_sq_eq_abs s
  rcases le_or_gt 0 s with h0 | h0
  · exact ⟨arccos c, cos_arccos hc1 hc2, by rw [sin_arccos, hs, abs_of_nonneg h0]⟩
  · exact ⟨-arccos c, by rw [cos_neg, cos_arccos hc1 hc2],
      by rw [sin_neg, sin_arccos, hs, abs_of_neg h0, neg_neg]⟩

lemma angles (a b S : ℝ) (ha : a ^ 2 = 2) (hb : b ^ 2 = 3) (hS : S ^ 2 = 5 / 6) :
    ∃ θ φ α : ℝ, cos φ = -(a * b) / 6 ∧ sin φ = S ∧
      cos θ = 2 / 5 * S - 2 / 5 * a * S ∧ sin θ = -4 / 5 * S - 1 / 5 * a * S ∧
      cos α = 1 / 5 * b * S - 3 / 10 * a * b * S ∧ sin α = -3 / 5 * S - 3 / 10 * a * S := by
  obtain ⟨φ, h1, h2⟩ := angle_exists (-(a * b) / 6) S (by linear_combination ((1/36:ℝ)*b^2) * ha + ((1/18:ℝ)) * hb + ((1:ℝ)) * hS)
  obtain ⟨θ, h3, h4⟩ := angle_exists (2 / 5 * S - 2 / 5 * a * S) (-4 / 5 * S - 1 / 5 * a * S)
    (by linear_combination ((1/5:ℝ)*S^2) * ha + ((6/5:ℝ)) * hS)
  obtain ⟨α, h5, h6⟩ := angle_exists (1 / 5 * b * S - 3 / 10 * a * b * S)
    (-3 / 5 * S - 3 / 10 * a * S) (by linear_combination ((9/100:ℝ)*S^2 + (9/100:ℝ)*b^2*S^2) * ha + ((11/50:ℝ)*S^2 + (-3/25:ℝ)*a*S^2) * hb + ((6/5:ℝ)) * hS)
  exact ⟨θ, φ, α, h1, h2, h3, h4, h5, h6⟩

lemma vec2_eq {x0 x1 y0 y1 : ℝ} (h0 : x0 = y0) (h1 : x1 = y1) :
    (![x0, x1] : Fin 2 → ℝ) = ![y0, y1] := by rw [h0, h1]

lemma mq_apply (p0 p1 p2 : ℝ) : Mproj 0 (π / 2) *ᵥ ![p0, p1, p2] = ![p0, p1] := by
  ext i; fin_cases i <;> simp [Mproj, mulVec, dotProduct, Fin.sum_univ_three]

noncomputable def F (μ u v θ φ α : ℝ) (p : Fin 3 → ℝ) : Fin 2 → ℝ :=
  μ • OMA.S_arxiv_2509_08190.Trans u v (Rot α *ᵥ (Mproj θ φ *ᵥ p))

lemma f_apply (μ u v θ φ α p0 p1 p2 : ℝ) : F μ u v θ φ α ![p0, p1, p2] =
    ![μ * (cos α * (sin φ * p0 + sin θ * cos φ * p1 + cos θ * cos φ * p2)
        - sin α * (cos θ * p1 - sin θ * p2) + u),
      μ * (sin α * (sin φ * p0 + sin θ * cos φ * p1 + cos θ * cos φ * p2)
        + cos α * (cos θ * p1 - sin θ * p2) + v)] := by
  ext i; fin_cases i <;>
    simp [F, OMA.S_arxiv_2509_08190.Trans, Rot, Mproj, mulVec, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_two] <;> (try ring_nf) <;> (try simp)

lemma F_comb (μ u v θ φ α s : ℝ) (p q : Fin 3 → ℝ) :
    F μ u v θ φ α (s • p + (1 - s) • q) = s • F μ u v θ φ α p + (1 - s) • F μ u v θ φ α q := by
  ext i
  simp only [F, OMA.S_arxiv_2509_08190.Trans, mulVec_add, mulVec_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

lemma contain (a b S θ φ α : ℝ) (ha : a ^ 2 = 2) (hb : b ^ 2 = 3) (hS : S ^ 2 = 5 / 6)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 3 / 2)
    (hcφ : cos φ = -(a * b) / 6) (hsφ : sin φ = S)
    (hcθ : cos θ = 2 / 5 * S - 2 / 5 * a * S) (hsθ : sin θ = -4 / 5 * S - 1 / 5 * a * S)
    (hcα : cos α = 1 / 5 * b * S - 3 / 10 * a * b * S) (hsα : sin α = -3 / 5 * S - 3 / 10 * a * S) :
    F (2 * b - a * b) ((1 - a) / 4) ((b - a * b) / 12) θ φ α '' Tet a b ⊆
      (fun p => Mproj 0 (π / 2) *ᵥ p) '' Tet a b := by
  have hC : Convex ℝ ((fun p => Mproj 0 (π / 2) *ᵥ p) '' Tet a b) :=
    (convex_convexHull ℝ _).linear_image (Matrix.mulVecLin (Mproj 0 (π / 2)))
  have m0 : ![0, 1, -(a / 4)] ∈ Tet a b := subset_convexHull ℝ _ (by simp)
  have m1 : ![b / 2, -1 / 2, -(a / 4)] ∈ Tet a b := subset_convexHull ℝ _ (by simp)
  have m2 : ![-(b / 2), -1 / 2, -(a / 4)] ∈ Tet a b := subset_convexHull ℝ _ (by simp)
  have hl1 : 0 ≤ 3 - 2 * a := by linarith
  have hl2 : 0 ≤ 2 * a - 2 := by nlinarith
  have hsub : Tet a b ⊆ F (2 * b - a * b) ((1 - a) / 4) ((b - a * b) / 12) θ φ α ⁻¹'
      ((fun p => Mproj 0 (π / 2) *ᵥ p) '' Tet a b) := by
    apply convexHull_min
    · intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · refine ⟨![(3 - 2 * a) * 0 + (2 * a - 2) * (-(b / 2)), (3 - 2 * a) * 1 + (2 * a - 2) * (-1 / 2),
          (3 - 2 * a) * (-(a / 4)) + (2 * a - 2) * (-(a / 4))], ?_, ?_⟩
        · have e : (![(3 - 2 * a) * 0 + (2 * a - 2) * (-(b / 2)), (3 - 2 * a) * 1 + (2 * a - 2) * (-1 / 2),
              (3 - 2 * a) * (-(a / 4)) + (2 * a - 2) * (-(a / 4))] : Fin 3 → ℝ) =
              (3 - 2 * a) • ![0, 1, -(a / 4)] + (2 * a - 2) • ![-(b / 2), -1 / 2, -(a / 4)] := by
            ext i; fin_cases i <;> simp
          rw [e]; exact (convex_convexHull ℝ _) m0 m2 hl1 hl2 (by ring)
        · show Mproj 0 (π / 2) *ᵥ _ = _
          rw [mq_apply, f_apply, hcα, hsα, hcθ, hsθ, hcφ, hsφ]
          apply vec2_eq
          · linear_combination ((-1/4:ℝ)*b + (3/20:ℝ)*b*S^2 + (3/100:ℝ)*b^3*S^2 + (-9/50:ℝ)*a*b*S^2 + (1/60:ℝ)*a*b^3*S^2 + (-3/200:ℝ)*a^2*b*S^2 + (-17/600:ℝ)*a^2*b^3*S^2 + (1/200:ℝ)*a^3*b^3*S^2) * ha + ((3/50:ℝ)*b*S^2 + (-1/50:ℝ)*a*b*S^2) * hb + ((3/10:ℝ)*a*b) * hS
          · linear_combination ((-1/12:ℝ)*b^2 + (-13/25:ℝ)*b^2*S^2 + (9/100:ℝ)*a*b^2*S^2 + (1/200:ℝ)*a^3*b^2*S^2) * ha + ((-1/3:ℝ) + (-6/5:ℝ)*S^2 + (1/4:ℝ)*a + (9/10:ℝ)*a*S^2) * hb + ((-18/5:ℝ) + (27/10:ℝ)*a) * hS
      · refine ⟨![(3 - 2 * a) * (b / 2) + (2 * a - 2) * (-(b / 2)),
          (3 - 2 * a) * (-1 / 2) + (2 * a - 2) * (-1 / 2),
          (3 - 2 * a) * (-(a / 4)) + (2 * a - 2) * (-(a / 4))], ?_, ?_⟩
        · have e : (![(3 - 2 * a) * (b / 2) + (2 * a - 2) * (-(b / 2)),
              (3 - 2 * a) * (-1 / 2) + (2 * a - 2) * (-1 / 2),
              (3 - 2 * a) * (-(a / 4)) + (2 * a - 2) * (-(a / 4))] : Fin 3 → ℝ) =
              (3 - 2 * a) • ![b / 2, -1 / 2, -(a / 4)] + (2 * a - 2) • ![-(b / 2), -1 / 2, -(a / 4)] := by
            ext i; fin_cases i <;> simp
          rw [e]; exact (convex_convexHull ℝ _) m1 m2 hl1 hl2 (by ring)
        · show Mproj 0 (π / 2) *ᵥ _ = _
          rw [mq_apply, f_apply, hcα, hsα, hcθ, hsθ, hcφ, hsφ]
          apply vec2_eq
          · linear_combination ((-1/4:ℝ)*b + (-3/100:ℝ)*b*S^2 + (-23/100:ℝ)*b^3*S^2 + (11/300:ℝ)*a*b^3*S^2 + (-3/200:ℝ)*a^2*b*S^2 + (-1/75:ℝ)*a^2*b^3*S^2 + (1/200:ℝ)*a^3*b^3*S^2) * ha + ((-33/50:ℝ)*b*S^2 + (1/2:ℝ)*a*b*S^2) * hb + ((-9/5:ℝ)*b + (3/2:ℝ)*a*b) * hS
          · linear_combination ((-1/12:ℝ)*b^2 + (-1/25:ℝ)*b^2*S^2 + (-3/100:ℝ)*a*b^2*S^2 + (3/200:ℝ)*a^2*b^2*S^2 + (1/200:ℝ)*a^3*b^2*S^2) * ha + ((-1/3:ℝ) + (3/5:ℝ)*S^2 + (1/4:ℝ)*a + (-3/10:ℝ)*a*S^2) * hb + ((9/5:ℝ) + (-9/10:ℝ)*a) * hS
      · refine ⟨_, m0, ?_⟩
        show Mproj 0 (π / 2) *ᵥ _ = _
        rw [mq_apply, f_apply, hcα, hsα, hcθ, hsθ, hcφ, hsφ]
        apply vec2_eq
        · linear_combination ((-1/4:ℝ)*b + (-3/100:ℝ)*b*S^2 + (7/100:ℝ)*b^3*S^2 + (11/300:ℝ)*a*b^3*S^2 + (-3/200:ℝ)*a^2*b*S^2 + (-1/75:ℝ)*a^2*b^3*S^2 + (1/200:ℝ)*a^3*b^3*S^2) * ha + ((17/50:ℝ)*b*S^2 + (-3/10:ℝ)*a*b*S^2) * hb + ((6/5:ℝ)*b + (-9/10:ℝ)*a*b) * hS
        · linear_combination ((-1/12:ℝ)*b^2 + (13/50:ℝ)*b^2*S^2 + (-3/100:ℝ)*a*b^2*S^2 + (3/200:ℝ)*a^2*b^2*S^2 + (1/200:ℝ)*a^3*b^2*S^2) * ha + ((-1/3:ℝ) + (1/4:ℝ)*a + (-3/10:ℝ)*a*S^2) * hb + ((-9/10:ℝ)*a) * hS
      · refine ⟨_, m1, ?_⟩
        show Mproj 0 (π / 2) *ᵥ _ = _
        rw [mq_apply, f_apply, hcα, hsα, hcθ, hsθ, hcφ, hsφ]
        apply vec2_eq
        · linear_combination ((-1/4:ℝ)*b + (-9/100:ℝ)*b*S^2 + (13/100:ℝ)*b^3*S^2 + (9/50:ℝ)*a*b*S^2 + (-9/100:ℝ)*a*b^3*S^2 + (9/200:ℝ)*a^2*b*S^2 + (11/200:ℝ)*a^2*b^3*S^2 + (-3/200:ℝ)*a^3*b^3*S^2) * ha + ((13/50:ℝ)*b*S^2 + (-9/50:ℝ)*a*b*S^2) * hb + ((3/5:ℝ)*b + (-9/10:ℝ)*a*b) * hS
        · linear_combination ((-1/12:ℝ)*b^2 + (3/10:ℝ)*b^2*S^2 + (-3/100:ℝ)*a*b^2*S^2 + (-3/100:ℝ)*a^2*b^2*S^2 + (-3/200:ℝ)*a^3*b^2*S^2) * ha + ((-1/3:ℝ) + (3/5:ℝ)*S^2 + (1/4:ℝ)*a + (-3/10:ℝ)*a*S^2) * hb + ((9/5:ℝ) + (-9/10:ℝ)*a) * hS
    · intro p hp q hq s t hs ht hst
      obtain rfl : t = 1 - s := by linarith
      rw [Set.mem_preimage, F_comb]
      exact hC hp hq hs ht hst
  rintro _ ⟨p, hp, rfl⟩
  exact hsub hp

lemma pb (s w : ℝ) (hs1 : -1 ≤ s) (hs2 : s ≤ 1) (hw1 : -2 ≤ w) (hw2 : w ≤ 2) :
    -2 ≤ s * w ∧ s * w ≤ 2 := by constructor <;> nlinarith

lemma boxmem (x y z : ℝ) (h1 : -2 ≤ x) (h2 : x ≤ 2) (h3 : -2 ≤ y) (h4 : y ≤ 2) (h5 : -2 ≤ z)
    (h6 : z ≤ 2) :
    ![x, y, z] ∈ {w : Fin 3 → ℝ | -2 ≤ w 0 ∧ w 0 ≤ 2 ∧ -2 ≤ w 1 ∧ w 1 ≤ 2 ∧ -2 ≤ w 2 ∧ w 2 ≤ 2} :=
  ⟨h1, h2, h3, h4, h5, h6⟩

lemma kbound (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 3 / 2) (hb0 : 0 ≤ b) (hb1 : b ≤ 2)
    (θ φ : ℝ) (w : Fin 3 → ℝ) (hw : w ∈ Tet a b) : |(Mproj θ φ *ᵥ w) 0| ≤ 6 := by
  have hbox : Tet a b ⊆
      {w : Fin 3 → ℝ | -2 ≤ w 0 ∧ w 0 ≤ 2 ∧ -2 ≤ w 1 ∧ w 1 ≤ 2 ∧ -2 ≤ w 2 ∧ w 2 ≤ 2} := by
    apply convexHull_min
    · intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        refine boxmem _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith
    · intro p hp q hq s t hs ht hst
      simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp hq ⊢
      obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hp
      obtain ⟨q0, q1, q2, q3, q4, q5⟩ := hq
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg hs ht]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hbox hw
  have e : (Mproj θ φ *ᵥ w) 0 = sin φ * w 0 + sin θ * cos φ * w 1 + cos θ * cos φ * w 2 := by
    simp [Mproj, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  rw [e]
  have k0 := abs_sin_le_one φ
  have k1 : |sin θ * cos φ| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (sin θ), abs_nonneg (cos φ), abs_sin_le_one θ, abs_cos_le_one φ]
  have k2 : |cos θ * cos φ| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (cos θ), abs_nonneg (cos φ), abs_cos_le_one θ, abs_cos_le_one φ]
  rw [abs_le] at k0 k1 k2
  have q0 := pb _ _ k0.1 k0.2 h0 h1
  have q1 := pb _ _ k1.1 k1.2 h2 h3
  have q2 := pb _ _ k2.1 k2.2 h4 h5
  rw [abs_le]; constructor <;> linarith [q0.1, q0.2, q1.1, q1.2, q2.1, q2.2]

lemma gform (x : Fin 7 → ℝ) (p0 p1 p2 : ℝ) :
    (Rot (x 4) *ᵥ (Mproj (x 2) (x 3) *ᵥ ![p0, p1, p2])) 0 =
      (cos (x 4) * sin (x 3)) * p0 +
      (cos (x 4) * (sin (x 2) * cos (x 3)) - sin (x 4) * cos (x 2)) * p1 +
      (cos (x 4) * (cos (x 2) * cos (x 3)) + sin (x 4) * sin (x 2)) * p2 := by
  simp [Rot, Mproj, mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two] <;> ring

lemma sqb (K L : ℝ) (h1 : -6 ≤ K) (h2 : K ≤ 6) (h3 : -6 ≤ L) (h4 : L ≤ 6) :
    (K - L) ^ 2 ≤ 144 := by
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 12 - (K - L)) (by linarith : (0:ℝ) ≤ 12 + (K - L))]

lemma fin12 (μ : ℝ) (h0 : 0 ≤ μ) (h : μ ^ 2 * 6 ≤ 864) : μ ≤ 12 := by nlinarith

lemma bound (a b : ℝ) (ha : a ^ 2 = 2) (hb : b ^ 2 = 3) (ha0 : 0 ≤ a) (ha1 : a ≤ 3 / 2)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 2) (x : Fin 7 → ℝ) (μ : ℝ) (hμ0 : 0 ≤ μ)
    (h : (fun p => μ • OMA.S_arxiv_2509_08190.Trans (x 0) (x 1)
        (Rot (x 4) *ᵥ (Mproj (x 2) (x 3) *ᵥ p))) '' Tet a b ⊆
      (fun p => Mproj (x 5) (x 6) *ᵥ p) '' Tet a b) : μ ≤ 12 := by
  have hr : (cos (x 4) * sin (x 3)) ^ 2 +
      (cos (x 4) * (sin (x 2) * cos (x 3)) - sin (x 4) * cos (x 2)) ^ 2 +
      (cos (x 4) * (cos (x 2) * cos (x 3)) + sin (x 4) * sin (x 2)) ^ 2 = 1 := by
    linear_combination (cos (x 4) ^ 2 * cos (x 3) ^ 2 + sin (x 4) ^ 2) * sin_sq_add_cos_sq (x 2) +
      cos (x 4) ^ 2 * sin_sq_add_cos_sq (x 3) + sin_sq_add_cos_sq (x 4)
  obtain ⟨r0, r1, r2, hr, hg⟩ : ∃ r0 r1 r2 : ℝ, r0 ^ 2 + r1 ^ 2 + r2 ^ 2 = 1 ∧
      ∀ p0 p1 p2 : ℝ, (Rot (x 4) *ᵥ (Mproj (x 2) (x 3) *ᵥ ![p0, p1, p2])) 0 =
        r0 * p0 + r1 * p1 + r2 * p2 := ⟨_, _, _, hr, gform x⟩
  have key : ∀ p0 p1 p2 : ℝ, ![p0, p1, p2] ∈ Tet a b → ∃ K : ℝ, |K| ≤ 6 ∧
      K = μ * (r0 * p0 + r1 * p1 + r2 * p2 + x 0) := by
    intro p0 p1 p2 hp
    obtain ⟨w, hw, hwe⟩ := h ⟨_, hp, rfl⟩
    refine ⟨(Mproj (x 5) (x 6) *ᵥ w) 0, kbound a b ha0 ha1 hb0 hb1 _ _ w hw, ?_⟩
    have := congrFun hwe 0
    simp only at this
    rw [this, ← hg]
    simp only [OMA.S_arxiv_2509_08190.Trans, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Matrix.cons_val_zero]
  have m0 : ![0, 1, -(a / 4)] ∈ Tet a b := subset_convexHull ℝ _ (by simp)
  have m1 : ![b / 2, -1 / 2, -(a / 4)] ∈ Tet a b := subset_convexHull ℝ _ (by simp)
  have m2 : ![-(b / 2), -1 / 2, -(a / 4)] ∈ Tet a b := subset_convexHull ℝ _ (by simp)
  have m3 : ![0, 0, 3 * a / 4] ∈ Tet a b := subset_convexHull ℝ _ (by simp)
  obtain ⟨K0, hK0, e0⟩ := key _ _ _ m0
  obtain ⟨K1, hK1, e1⟩ := key _ _ _ m1
  obtain ⟨K2, hK2, e2⟩ := key _ _ _ m2
  obtain ⟨K3, hK3, e3⟩ := key _ _ _ m3
  rw [abs_le] at hK0 hK1 hK2 hK3
  have S6 : (r1 - (r0 * (b / 2) + r1 * (-1 / 2))) ^ 2 + (r1 - (r0 * (-(b / 2)) + r1 * (-1 / 2))) ^ 2
      + (r1 + r2 * (-(a / 4)) - r2 * (3 * a / 4)) ^ 2 + (r0 * b) ^ 2
      + (r0 * (b / 2) + r1 * (-1 / 2) + r2 * (-(a / 4)) - r2 * (3 * a / 4)) ^ 2
      + (r0 * (-(b / 2)) + r1 * (-1 / 2) + r2 * (-(a / 4)) - r2 * (3 * a / 4)) ^ 2 = 6 := by
    linear_combination (2 * r0 ^ 2) * hb + (3 * r2 ^ 2) * ha + 6 * hr
  have d01 := sqb K0 K1 hK0.1 hK0.2 hK1.1 hK1.2
  have d02 := sqb K0 K2 hK0.1 hK0.2 hK2.1 hK2.2
  have d03 := sqb K0 K3 hK0.1 hK0.2 hK3.1 hK3.2
  have d12 := sqb K1 K2 hK1.1 hK1.2 hK2.1 hK2.2
  have d13 := sqb K1 K3 hK1.1 hK1.2 hK3.1 hK3.2
  have d23 := sqb K2 K3 hK2.1 hK2.2 hK3.1 hK3.2
  have hsum : μ ^ 2 * 6 = (K0 - K1) ^ 2 + (K0 - K2) ^ 2 + (K0 - K3) ^ 2 + (K1 - K2) ^ 2
      + (K1 - K3) ^ 2 + (K2 - K3) ^ 2 := by
    subst e0 e1 e2 e3
    linear_combination (-μ ^ 2) * S6
  exact fin12 μ hμ0 (by rw [hsum]; linarith)

end OMASol

open OMASol Real in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_08190.main := by
  have ha : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hS : √(5 / 6) ^ 2 = 5 / 6 := Real.sq_sqrt (by norm_num)
  have ha0 : 0 ≤ √2 := Real.sqrt_nonneg _
  have hb0 : 0 ≤ √3 := Real.sqrt_nonneg _
  have ha1 : √2 ≤ 3 / 2 := by nlinarith
  have hb1 : √3 ≤ 2 := by nlinarith
  have h6 : √6 / (1 + √2) = 2 * √3 - √2 * √3 := by
    have h23 : √6 = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
    rw [div_eq_iff (by positivity), h23]
    linear_combination √3 * ha
  obtain ⟨θ, φ, α, h1, h2, h3, h4, h5, h6'⟩ := angles √2 √3 √(5 / 6) ha hb hS
  have hbdd : BddAbove (Set.range (OMA.S_arxiv_2509_08190.mu OMA.S_arxiv_2509_08190.tetrahedron)) := by
    refine ⟨12, ?_⟩
    rintro _ ⟨x, rfl⟩
    unfold OMA.S_arxiv_2509_08190.mu
    refine Real.sSup_le (fun μ hμ => ?_) (by norm_num)
    have h2 := hμ.2
    rw [tet_eq] at h2
    exact bound √2 √3 ha hb ha0 ha1 hb0 hb1 x μ hμ.1 h2
  unfold OMA.S_arxiv_2509_08190.nieuwland
  rw [h6]
  refine le_trans ?_ (le_csSup hbdd ⟨![(1 - √2) / 4, (√3 - √2 * √3) / 12, θ, φ, α, 0, π / 2], rfl⟩)
  unfold OMA.S_arxiv_2509_08190.mu
  apply le_csSup
  · refine ⟨12, fun μ hμ => ?_⟩
    have h2 := hμ.2
    rw [tet_eq] at h2
    exact bound √2 √3 ha hb ha0 ha1 hb0 hb1 _ μ hμ.1 h2
  · have hpos : 0 ≤ √3 * (2 - √2) := mul_nonneg hb0 (by linarith)
    refine ⟨by linarith, ?_⟩
    rw [tet_eq]
    exact contain √2 √3 √(5 / 6) θ φ α ha hb hS ha0 ha1 h1 h2 h3 h4 h5 h6'
