import OMAStatements.S_mo_314154

/-
Crux. For every p q r tD tE tF tG tH tI : ℝ with p + q + r = π / 3,
put a = sin (3*p), b = sin (3*q), c = sin (3*r),
d = sin (2*q+r), g = sin (2*r+q), e = sin (2*q+p),
h = sin (2*p+q), f = sin (2*r+p), j = sin (2*p+r).
If d*e ≠ 0 and
  g*(b*(1-tE)) = d*(c*tD),
  h*(a*tF) = e*(b*tE),
  j*(c*(1-tG)) = f*(a*(1-tF)),
  d*(b*(1-tH)) = g*(c*tG),
  e*(a*tI) = h*(b*tH),
then f*(c*(1-tD)) = j*(a*(1-tI)).
This closes the six chord relations. For each cyclic vertex the lines of
its two adjacent chords then eliminate to a single barycentric ratio.

The chord ratios implement the alternate-chord construction in Floor van
Lamoen, Equilateral Chordal Triangles, Propositions 3 and 4.
-/

open OMA.S_mo_314154
open EuclideanGeometry

private noncomputable def chordSin (p q : ℝ) : ℝ := Real.sin (2 * p + q)

private lemma side_sine_difference (p q r : ℝ) (hs : p + q + r = Real.pi / 3) :
    chordSin p q * Real.sin (3 * q) - chordSin q p * Real.sin (3 * p) =
      Real.sin (3 * r) * Real.sin (q - p) := by
  unfold chordSin
  have h₁ := Real.two_mul_sin_mul_sin (2 * p + q) (3 * q)
  have h₂ := Real.two_mul_sin_mul_sin (2 * q + p) (3 * p)
  have h₃ := Real.two_mul_sin_mul_sin (3 * r) (q - p)
  rw [show 2 * p + q - 3 * q = -(2 * q + p - 3 * p) by ring, Real.cos_neg,
      show 2 * p + q + 3 * q = 2 * p + 4 * q by ring] at h₁
  rw [show 2 * q + p + 3 * p = 4 * p + 2 * q by ring] at h₂
  rw [show 3 * r - (q - p) = Real.pi - (2 * p + 4 * q) by linarith,
      show 3 * r + (q - p) = Real.pi - (4 * p + 2 * q) by linarith,
      Real.cos_pi_sub, Real.cos_pi_sub] at h₃
  linear_combination (h₁ - h₂ - h₃) / 2

private lemma corner_sine_product (p q r : ℝ) (hs : p + q + r = Real.pi / 3) :
    chordSin r q * chordSin p q - chordSin q r * Real.sin (q - p) =
      Real.sin (3 * p) * chordSin r p := by
  unfold chordSin
  have h₁ := Real.two_mul_sin_mul_sin (2 * r + q) (2 * p + q)
  have h₂ := Real.two_mul_sin_mul_sin (2 * q + r) (q - p)
  have h₃ := Real.two_mul_sin_mul_sin (3 * p) (2 * r + p)
  rw [show 2 * r + q - (2 * p + q) = -(3 * p - (2 * r + p)) by ring,
      Real.cos_neg, show 2 * r + q + (2 * p + q) = 2 * Real.pi / 3 by linarith,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three] at h₁
  rw [show 2 * q + r - (q - p) = Real.pi / 3 by linarith, Real.cos_pi_div_three,
      show 2 * q + r + (q - p) = 3 * q + r - p by ring] at h₂
  rw [show 3 * p + (2 * r + p) = Real.pi - (3 * q + r - p) by linarith,
      Real.cos_pi_sub] at h₃
  linear_combination (h₁ - h₂ - h₃) / 2

private lemma closure_sine_product (p q r : ℝ) (hs : p + q + r = Real.pi / 3) :
    Real.sin (3 * q) * Real.sin (r - p) =
      chordSin q r * Real.sin (q - p) + chordSin q p * Real.sin (r - q) := by
  unfold chordSin
  have h₁ := Real.two_mul_sin_mul_sin (3 * q) (r - p)
  have h₂ := Real.two_mul_sin_mul_sin (2 * q + r) (q - p)
  have h₃ := Real.two_mul_sin_mul_sin (2 * q + p) (r - q)
  rw [show 2 * q + r - (q - p) = Real.pi / 3 by linarith,
      show 2 * q + r + (q - p) = 3 * q + (r - p) by ring] at h₂
  rw [show 2 * q + p + (r - q) = Real.pi / 3 by linarith,
      show 2 * q + p - (r - q) = 3 * q - (r - p) by ring] at h₃
  linear_combination (h₁ - h₂ - h₃) / 2

private lemma sixth_chord (p q r tD tE tF tG tH tI : ℝ)
    (hs : p + q + r = Real.pi / 3) :
    let a := Real.sin (3 * p)
    let b := Real.sin (3 * q)
    let c := Real.sin (3 * r)
    let d := chordSin q r
    let g := chordSin r q
    let e := chordSin q p
    let h := chordSin p q
    let f := chordSin r p
    let j := chordSin p r
    d * e ≠ 0 →
    g * (b * (1 - tE)) = d * (c * tD) →
    h * (a * tF) = e * (b * tE) →
    j * (c * (1 - tG)) = f * (a * (1 - tF)) →
    d * (b * (1 - tH)) = g * (c * tG) →
    e * (a * tI) = h * (b * tH) →
    f * (c * (1 - tD)) = j * (a * (1 - tI)) := by
  intro a b c d g e h f j hde hDE hEF hFG hGH hHI
  have h₁ : h * b - e * a = c * Real.sin (q - p) :=
    side_sine_difference p q r hs
  have h₂ : d * c - g * b = a * Real.sin (r - q) :=
    side_sine_difference q r p (by linarith)
  have h₃ : j * c - f * a = b * Real.sin (r - p) :=
    side_sine_difference p r q (by linarith)
  have h₄ : g * h - d * Real.sin (q - p) = a * f :=
    corner_sine_product p q r hs
  have h₅ : b * Real.sin (r - p) = d * Real.sin (q - p) + e * Real.sin (r - q) :=
    closure_sine_product p q r hs
  have hconstant : (e*d*j-h*g*f)*a + (e*g*f-d*j*h)*b + (j*h*g-e*d*f)*c = 0 := by
    linear_combination -d*j*h₁ - e*f*h₂ + (g*h - d*Real.sin (q-p))*h₃ +
      b*Real.sin (r-p)*h₄ + a*f*h₅
  apply mul_left_cancel₀ hde
  linear_combination e*f*hDE - g*f*hEF + g*h*hFG - j*h*hGH + d*j*hHI - hconstant

private lemma corner_ratio (p q r : ℝ) (hs : p + q + r = Real.pi / 3)
    (ha : Real.sin (3*p) ≠ 0) (X Y Z tG tH : ℝ) (ht : X + Y + Z = 1) :
    let a := Real.sin (3*p)
    let b := Real.sin (3*q)
    let c := Real.sin (3*r)
    let d := chordSin q r
    let g := chordSin r q
    let e := chordSin q p
    let h := chordSin p q
    let f := chordSin r p
    let j := chordSin p r
    j*c*X + f*a*Z = j*c*(1-tG) →
    h*b*X + e*a*Y = h*b*tH →
    d*b*(1-tH) = g*c*tG →
    j*c*f*Y = h*b*e*Z := by
  intro a b c d g e h f j hFG hHI hGH
  have h₁ : h*b - e*a = c*Real.sin (q-p) := side_sine_difference p q r hs
  have h₂ : j*c - f*a = b*Real.sin (r-p) := side_sine_difference p r q (by linarith)
  have h₃ : g*h - d*Real.sin (q-p) = a*f := corner_sine_product p q r hs
  have h₄ : d*j - g*Real.sin (r-p) = a*e := corner_sine_product p r q (by linarith)
  have hFG' : j*c*Y + (j*c-f*a)*Z = j*c*tG := by
    linear_combination j*c*ht - hFG
  have hHI' : (h*b-e*a)*Y + h*b*Z = h*b*(1-tH) := by
    linear_combination h*b*ht - hHI
  apply mul_left_cancel₀ ha
  linear_combination g*h*hFG' - d*j*hHI' - j*h*hGH +
    d*j*Y*h₁ - j*c*Y*h₃ - g*h*Z*h₂ + h*b*Z*h₄

private lemma chord_sine_pos {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hs : p + q + r = Real.pi / 3) : 0 < chordSin p q := by
  unfold chordSin
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)

private lemma unit_reverse {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 - t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

private lemma chord_sine_rule (O U V X Y : Plane) {s t p q r k a b : ℝ}
    (hX : AffineMap.lineMap O U s = X) (hY : AffineMap.lineMap O V t = Y)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hk : k ≠ 0) (hu : dist O U = k*a) (hv : dist O V = k*b)
    (hO : angle U O V = 3*p) (hpqr : p + q + r = Real.pi / 3)
    (hpos : 0 < 2*q+r) (h : AngleEq Y X O (2*q+r)) :
    chordSin r q * (b*t) = chordSin q r * (a*s) := by
  obtain ⟨hYX, hOX, hangle⟩ := h
  have hYO : Y ≠ O := by
    intro he
    rw [he, angle_self_of_ne hOX] at hangle
    linarith
  have hOXU : Wbtw ℝ O X U := by
    rw [← hX]
    exact mem_segment_iff_wbtw.mp (lineMap_mem_segment ℝ _ _ hs)
  have hOYV : Wbtw ℝ O Y V := by
    rw [← hY]
    exact mem_segment_iff_wbtw.mp (lineMap_mem_segment ℝ _ _ ht)
  have hcenter : angle Y O X = 3*p := by
    rw [hOYV.angle_eq_left X hYO, hOXU.angle_eq_right V hOX.symm,
      angle_comm, hO]
  have hx : angle X Y O = Real.pi - (3*p + (2*q+r)) := by
    linarith [angle_add_angle_add_angle_eq_pi O hYX, angle_comm O X Y]
  have hy : Real.sin (angle X Y O) = chordSin r q := by
    unfold chordSin
    rw [hx]
    congr 1
    linarith
  have hdistX : dist O X = s * (k*a) := by
    rw [← hX, dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg hs.1, hu]
  have hdistY : dist Y O = t * (k*b) := by
    rw [← hY, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht.1, hv]
  have hsin := law_sin X Y O
  rw [hy, angle_comm O X Y, hangle, hdistX, hdistY, ← chordSin] at hsin
  apply mul_left_cancel₀ hk
  linear_combination hsin

private lemma coord_lineMap (b : AffineBasis (Fin 3) ℝ Plane) (i : Fin 3)
    (P Q : Plane) (t : ℝ) :
    b.coord i (AffineMap.lineMap P Q t) = (1-t)*b.coord i P + t*b.coord i Q := by
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
  rfl

private lemma chord_line_equation (b : AffineBasis (Fin 3) ℝ Plane) {i j k : Fin 3}
    (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k)
    {P Q T : Plane} {s t L R : ℝ}
    (hP : AffineMap.lineMap (b i) (b j) s = P)
    (hQ : AffineMap.lineMap (b i) (b k) t = Q)
    (h : L*s = R*t) (hT : T ∈ line P Q) :
    L*b.coord j T + R*b.coord k T = L*s := by
  have hPj : b.coord j P = s := by
    rw [← hP, coord_lineMap]
    simp [b.coord_apply, hji]
  have hPk : b.coord k P = 0 := by
    rw [← hP, coord_lineMap]
    simp [b.coord_apply, hki, hjk.symm]
  have hQj : b.coord j Q = 0 := by
    rw [← hQ, coord_lineMap]
    simp [b.coord_apply, hji, hjk]
  have hQk : b.coord k Q = t := by
    rw [← hQ, coord_lineMap]
    simp [b.coord_apply, hki]
  obtain ⟨u, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hT
  rw [coord_lineMap, coord_lineMap, hPj, hPk, hQj, hQk]
  linear_combination -u*h

private lemma sum_coords (b : AffineBasis (Fin 3) ℝ Plane) (P : Plane) :
    b.coord 0 P + b.coord 1 P + b.coord 2 P = 1 := by
  simpa only [Fin.sum_univ_three] using b.sum_coord_apply_eq_one P

private lemma cevian_iff (b : AffineBasis (Fin 3) ℝ Plane) {i j k : Fin 3}
    (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k)
    (hsum : ∀ P, b.coord i P + b.coord j P + b.coord k P = 1)
    {T P : Plane} (hT : b i ≠ T) {L R : ℝ} (hR : R ≠ 0)
    (h : L*b.coord j T = R*b.coord k T) :
    Collinear ℝ ({b i, T, P} : Set Plane) ↔ L*b.coord j P = R*b.coord k P := by
  have hExt {U V : Plane} (hj : b.coord j U = b.coord j V)
      (hk : b.coord k U = b.coord k V) : U = V := by
    apply b.ext_elem
    intro m
    have hm : m = i ∨ m = j ∨ m = k := by omega
    rcases hm with rfl | rfl | rfl
    · linarith [hsum U, hsum V]
    · exact hj
    · exact hk
  have hj0 : b.coord j (b i) = 0 := b.coord_apply_ne hji
  have hk0 : b.coord k (b i) = 0 := b.coord_apply_ne hki
  have hjT : b.coord j T ≠ 0 := by
    intro hjT
    have hkT : b.coord k T = 0 := by
      apply mul_left_cancel₀ hR
      rw [← h, hjT, mul_zero, mul_zero]
    exact hT (hExt (hj0.trans hjT.symm) (hk0.trans hkT.symm))
  constructor
  · intro hP
    have hline := hP.mem_affineSpan_of_mem_of_ne (by simp : b i ∈ ({b i,T,P} : Set Plane))
      (by simp : T ∈ ({b i,T,P} : Set Plane)) (by simp : P ∈ ({b i,T,P} : Set Plane)) hT
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hline
    rw [coord_lineMap, coord_lineMap, hj0, hk0]
    linear_combination t*h
  · intro hP
    let t := b.coord j P / b.coord j T
    have ht : t*b.coord j T = b.coord j P := div_mul_cancel₀ _ hjT
    have ht' : t*b.coord k T = b.coord k P := by
      apply mul_left_cancel₀ hR
      linear_combination -t*h + L*ht + hP
    have hP' : AffineMap.lineMap (b i) T t = P := by
      apply hExt
      · rw [coord_lineMap, hj0, mul_zero, zero_add, ht]
      · rw [coord_lineMap, hk0, mul_zero, zero_add, ht']
    have hline := mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t, hP'⟩
    refine (collinear_insert_of_mem_affineSpan_pair hline).subset ?_
    intro U hU
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hU ⊢
    tauto

private lemma barycentric_coords (b : AffineBasis (Fin 3) ℝ Plane)
    (x y z : ℝ) (hs : x+y+z ≠ 0) :
    let P := barycentricPoint (b 0) (b 1) (b 2) x y z
    b.coord 0 P = x/(x+y+z) ∧ b.coord 1 P = y/(x+y+z) ∧
      b.coord 2 P = z/(x+y+z) := by
  intro P
  let w : Fin 3 → ℝ := ![x/(x+y+z), y/(x+y+z), z/(x+y+z)]
  have hw : Finset.univ.sum w = 1 := by
    rw [Fin.sum_univ_three]
    change x/(x+y+z) + y/(x+y+z) + z/(x+y+z) = 1
    rw [← add_div, ← add_div, div_self hs]
  have hP : Finset.univ.affineCombination ℝ b w = P := by
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw]
    simp [Fin.sum_univ_three, P, barycentricPoint]
  have hc (i : Fin 3) : b.coord i P = w i := by
    rw [← hP]
    exact b.coord_apply_combination_of_mem (Finset.mem_univ i) hw
  exact ⟨hc 0, hc 1, hc 2⟩

private lemma normalized_ratio {b c D E Y Z : ℝ} (k : ℝ)
    (hD : D ≠ 0) (hE : E ≠ 0) (h : D*c*Y = E*b*Z) :
    (k*c/E)*Y = (k*b/D)*Z := by
  field_simp
  linear_combination k*h

private lemma weight_thirds (side p q : ℝ) :
    weight side (3*p) (3*q) = side / (chordSin p q * chordSin q p) := by
  unfold weight chordSin
  rw [show (2*(3*p)+3*q)/3 = 2*p+q by ring,
      show (3*p+2*(3*q))/3 = 2*q+p by ring]

private lemma intersection_members {U V W X T : Plane}
    (h : line U V ∩ line W X = {T}) :
    T ∈ line U V ∧ T ∈ line W X := by
  have hT : T ∈ line U V ∩ line W X := by rw [h]; exact Set.mem_singleton _
  exact hT

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_314154.main := by
  intro A B C D E F G H I A₁ B₁ C₁ hABC hD hG hI hF hE hH hangles
    hA₁ hB₁ hC₁ _ hAA₁ hBB₁ hCC₁
  dsimp only at hangles ⊢
  obtain ⟨hDAng, hEAng, hFAng, hGAng, hHAng⟩ := hangles
  let p := angle B A C / 3
  let q := angle C B A / 3
  let r := angle A C B / 3
  have hp3 : angle B A C = 3*p := by dsimp [p]; ring
  have hq3 : angle C B A = 3*q := by dsimp [q]; ring
  have hr3 : angle A C B = 3*r := by dsimp [r]; ring
  have hAB : A ≠ B := ne₁₂_of_not_collinear hABC
  have hBC : B ≠ C := ne₂₃_of_not_collinear hABC
  have hpqr : p+q+r = Real.pi/3 := by
    have h := angle_add_angle_add_angle_eq_pi C hAB.symm
    rw [angle_comm A B C, angle_comm B C A, angle_comm C A B, hp3, hq3, hr3] at h
    linarith only [h]
  have hp : 0 < p := by
    have h : ¬Collinear ℝ ({B,A,C} : Set Plane) := by rwa [Set.insert_comm B A]
    exact div_pos (angle_pos_of_not_collinear h) (by norm_num)
  have hq : 0 < q := by
    have heq : ({C,B,A} : Set Plane) = {A,B,C} := by
      ext T
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    exact div_pos (angle_pos_of_not_collinear (heq ▸ hABC)) (by norm_num)
  have hr : 0 < r := by
    have h : ¬Collinear ℝ ({A,C,B} : Set Plane) := by rwa [Set.pair_comm C B]
    exact div_pos (angle_pos_of_not_collinear h) (by norm_num)
  let a := Real.sin (3*p)
  let b := Real.sin (3*q)
  let c := Real.sin (3*r)
  let d := chordSin q r
  let g := chordSin r q
  let e := chordSin q p
  let h := chordSin p q
  let f := chordSin r p
  let j := chordSin p r
  have ha : 0 < a := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith only [hpqr,hq,hr])
  have hd : 0 < d := chord_sine_pos hq hr hp (by linarith only [hpqr])
  have hg : 0 < g := chord_sine_pos hr hq hp (by linarith only [hpqr])
  have he : 0 < e := chord_sine_pos hq hp hr (by linarith only [hpqr])
  have hh : 0 < h := chord_sine_pos hp hq hr hpqr
  have hf : 0 < f := chord_sine_pos hr hp hq (by linarith only [hpqr])
  have hj : 0 < j := chord_sine_pos hp hr hq (by linarith only [hpqr])
  let κ := dist B C / a
  have hκ : 0 < κ := div_pos (dist_pos.mpr hBC) ha
  have haDist : dist B C = κ*a := (div_mul_cancel₀ _ ha.ne').symm
  have hbDist : dist C A = κ*b := by
    have hs := law_sin A B C
    rw [angle_comm A B C, angle_comm C A B, hp3, hq3] at hs
    change b * dist B C = a * dist C A at hs
    rw [haDist] at hs
    apply mul_left_cancel₀ ha.ne'
    linear_combination -hs
  have hcDist : dist A B = κ*c := by
    have hs := law_sin C A B
    rw [angle_comm C A B, angle_comm B C A, hp3, hr3] at hs
    change a * dist A B = c * dist B C at hs
    rw [haDist] at hs
    apply mul_left_cancel₀ ha.ne'
    linear_combination hs
  have haDist' : dist C B = κ*a := by rw [dist_comm C B, haDist]
  have hbDist' : dist A C = κ*b := by rw [dist_comm A C, hbDist]
  have hcDist' : dist B A = κ*c := by rw [dist_comm B A, hcDist]
  rw [segment_eq_image_lineMap] at hD hG hE hH
  rw [segment_symm ℝ B C, segment_eq_image_lineMap] at hF hI
  obtain ⟨tD, htD, hLD⟩ := hD
  obtain ⟨tE, htE, hLE⟩ := hE
  obtain ⟨tF, htF, hLF⟩ := hF
  obtain ⟨tG, htG, hLG⟩ := hG
  obtain ⟨tH, htH, hLH⟩ := hH
  obtain ⟨tI, htI, hLI⟩ := hI
  have hLE' : AffineMap.lineMap A C (1-tE) = E := by
    rw [AffineMap.lineMap_apply_one_sub, hLE]
  have hLF' : AffineMap.lineMap B C (1-tF) = F := by
    rw [AffineMap.lineMap_apply_one_sub, hLF]
  have hLG' : AffineMap.lineMap B A (1-tG) = G := by
    rw [AffineMap.lineMap_apply_one_sub, hLG]
  have hLH' : AffineMap.lineMap A C (1-tH) = H := by
    rw [AffineMap.lineMap_apply_one_sub, hLH]
  have hDAng' : AngleEq E D A (2*q+r) := by
    convert hDAng using 1 <;> dsimp [q,r] <;> ring
  have hEAng' : AngleEq F E C (2*q+p) := by
    convert hEAng using 1 <;> dsimp [q,p] <;> ring
  have hFAng' : AngleEq G F B (2*r+p) := by
    convert hFAng using 1 <;> dsimp [r,p] <;> ring
  have hGAng' : AngleEq H G A (2*r+q) := by
    convert hGAng using 1 <;> dsimp [r,q] <;> ring
  have hHAng' : AngleEq I H C (2*p+q) := by
    convert hHAng using 1 <;> dsimp [p,q] <;> ring
  have hDE : g*(b*(1-tE)) = d*(c*tD) :=
    chord_sine_rule A B C D E hLD hLE' htD (unit_reverse htE) hκ.ne' hcDist hbDist'
      hp3 hpqr (by positivity) hDAng'
  have hEF : h*(a*tF) = e*(b*tE) :=
    chord_sine_rule C A B E F hLE hLF htE htF hκ.ne' hbDist haDist'
      hr3 (by linarith only [hpqr]) (by positivity) hEAng'
  have hFG : j*(c*(1-tG)) = f*(a*(1-tF)) :=
    chord_sine_rule B C A F G hLF' hLG' (unit_reverse htF) (unit_reverse htG) hκ.ne'
      haDist hcDist' hq3 (by linarith only [hpqr]) (by positivity) hFAng'
  have hGH : d*(b*(1-tH)) = g*(c*tG) :=
    chord_sine_rule A B C G H hLG hLH' htG (unit_reverse htH) hκ.ne'
      hcDist hbDist' hp3 (by linarith only [hpqr]) (by positivity) hGAng'
  have hHI : e*(a*tI) = h*(b*tH) :=
    chord_sine_rule C A B H I hLH hLI htH htI hκ.ne' hbDist haDist'
      hr3 (by linarith only [hpqr]) (by positivity) hHAng'
  have hID : f*(c*(1-tD)) = j*(a*(1-tI)) :=
    sixth_chord p q r tD tE tF tG tH tI hpqr (mul_ne_zero hd.ne' he.ne')
      hDE hEF hFG hGH hHI

  have hAffine : AffineIndependent ℝ ![A,B,C] := affineIndependent_iff_not_collinear_set.mpr hABC
  let base : AffineBasis (Fin 3) ℝ Plane :=
    ⟨![A,B,C], hAffine, hAffine.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Plane])⟩
  let X (P : Plane) := base.coord 0 P
  let Y (P : Plane) := base.coord 1 P
  let Z (P : Plane) := base.coord 2 P
  have hsum (P : Plane) : X P + Y P + Z P = 1 := sum_coords base P
  have hsumB (P : Plane) : Y P + Z P + X P = 1 := by linarith only [hsum P]
  have hsumC (P : Plane) : Z P + X P + Y P = 1 := by linarith only [hsum P]
  have lineDE (P : Plane) (hP : P ∈ line D E) :
      d*c*Y P + g*b*Z P = d*c*tD :=
    chord_line_equation base (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) hLD hLE' (by linear_combination -hDE) hP
  have lineFG (P : Plane) (hP : P ∈ line F G) :
      j*c*X P + f*a*Z P = j*c*(1-tG) := by
    have hP' : P ∈ line G F := by simpa only [line, Set.pair_comm G F] using hP
    exact chord_line_equation base (i := 1) (j := 0) (k := 2)
      (by decide) (by decide) (by decide) hLG' hLF' (by linear_combination hFG) hP'
  have lineHI (P : Plane) (hP : P ∈ line H I) :
      h*b*X P + e*a*Y P = h*b*tH :=
    chord_line_equation base (i := 2) (j := 0) (k := 1)
      (by decide) (by decide) (by decide) hLH hLI (by linear_combination -hHI) hP
  have hA₁' := intersection_members hA₁
  have hB₁' := intersection_members hB₁
  have hC₁' := intersection_members hC₁
  have hRatioA : j*c*f*Y A₁ = h*b*e*Z A₁ :=
    corner_ratio p q r hpqr ha.ne' (X A₁) (Y A₁) (Z A₁) tG tH (hsum A₁)
      (lineFG A₁ hA₁'.2) (lineHI A₁ hA₁'.1) (by linear_combination hGH)
  have hb : 0 < b := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith only [hpqr,hp,hr])
  have hc : 0 < c := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith only [hpqr,hp,hq])
  have hRatioB : e*a*h*Z B₁ = d*c*g*X B₁ :=
    corner_ratio q r p (by linarith only [hpqr]) hb.ne' (Y B₁) (Z B₁) (X B₁)
      (1-tI) tD (hsumB B₁) (by linear_combination lineHI B₁ hB₁'.2 - hHI)
      (lineDE B₁ hB₁'.1) (by linear_combination hID)
  have hRatioC : g*b*d*X C₁ = f*a*j*Y C₁ :=
    corner_ratio r p q (by linarith only [hpqr]) hc.ne' (Z C₁) (X C₁) (Y C₁)
      tE (1-tF) (hsumC C₁) (by linear_combination lineDE C₁ hC₁'.2 - hDE)
      (by linear_combination lineFG C₁ hC₁'.1 + hFG) (by linear_combination hEF)

  let x := κ*a/(d*g)
  let y := κ*b/(j*f)
  let z := κ*c/(h*e)
  have hx : 0 < x := div_pos (mul_pos hκ ha) (mul_pos hd hg)
  have hy : 0 < y := div_pos (mul_pos hκ hb) (mul_pos hj hf)
  have hz : 0 < z := div_pos (mul_pos hκ hc) (mul_pos hh he)
  have hxWeight : weight (dist B C) (angle C B A) (angle A C B) = x := by
    rw [hq3, hr3, weight_thirds, haDist]
  have hyWeight : weight (dist C A) (angle B A C) (angle A C B) = y := by
    rw [hp3, hr3, weight_thirds, hbDist]
  have hzWeight : weight (dist A B) (angle B A C) (angle C B A) = z := by
    rw [hp3, hq3, weight_thirds, hcDist]
  rw [hxWeight, hyWeight, hzWeight]
  have hAz : z*Y A₁ = y*Z A₁ :=
    normalized_ratio κ (mul_ne_zero hj.ne' hf.ne') (mul_ne_zero hh.ne' he.ne')
      (by linear_combination hRatioA)
  have hBx : x*Z B₁ = z*X B₁ :=
    normalized_ratio κ (mul_ne_zero hh.ne' he.ne') (mul_ne_zero hd.ne' hg.ne')
      (by linear_combination hRatioB)
  have hCy : y*X C₁ = x*Y C₁ :=
    normalized_ratio κ (mul_ne_zero hd.ne' hg.ne') (mul_ne_zero hj.ne' hf.ne')
      (by linear_combination hRatioC)
  have hsumw : x+y+z ≠ 0 := (add_pos (add_pos hx hy) hz).ne'
  obtain ⟨hPX, hPY, hPZ⟩ := barycentric_coords base x y z hsumw
  ext P
  change perspector A B C A₁ B₁ C₁ P ↔ P = barycentricPoint A B C x y z
  unfold perspector
  change (Collinear ℝ ({base 0, A₁, P} : Set Plane) ∧
    Collinear ℝ ({base 1, B₁, P} : Set Plane) ∧
    Collinear ℝ ({base 2, C₁, P} : Set Plane)) ↔
    P = barycentricPoint (base 0) (base 1) (base 2) x y z
  rw [cevian_iff base (i := 0) (j := 1) (k := 2) (P := P)
        (by decide) (by decide) (by decide) hsum hAA₁ hy.ne' hAz,
      cevian_iff base (i := 1) (j := 2) (k := 0) (P := P)
        (by decide) (by decide) (by decide) hsumB hBB₁ hz.ne' hBx,
      cevian_iff base (i := 2) (j := 0) (k := 1) (P := P)
        (by decide) (by decide) (by decide) hsumC hCC₁ hx.ne' hCy]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have hXP : X P = x / (x + y + z) := by
      apply (eq_div_iff hsumw).mpr
      linear_combination x * hsum P + h₃ - h₂
    have hYP : Y P = y / (x + y + z) := by
      apply (eq_div_iff hsumw).mpr
      linear_combination y * hsum P + h₁ - h₃
    have hZP : Z P = z / (x + y + z) := by
      apply (eq_div_iff hsumw).mpr
      linear_combination z * hsum P + h₂ - h₁
    apply base.ext_elem
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · exact hXP.trans hPX.symm
    · exact hYP.trans hPY.symm
    · exact hZP.trans hPZ.symm
  · rintro rfl
    rw [hPX, hPY, hPZ]
    refine ⟨?_, ?_, ?_⟩
    · rw [← mul_div_assoc z y, ← mul_div_assoc y z, mul_comm z y]
    · rw [← mul_div_assoc x z, ← mul_div_assoc z x, mul_comm x z]
    · rw [← mul_div_assoc y x, ← mul_div_assoc x y, mul_comm y x]

