import OMAStatements.S_mo_488809

open OMA.S_mo_488809 Complex
open scoped ComplexConjugate Affine

noncomputable section

-- Coordinates are (z, conj z / R), where R is the squared radius.
private def dual (R z : ℂ) := conj z / R

private lemma unit_product {r : ℝ} (hr : 0 < r) {a : ℂ} (ha : ‖a‖ = r) :
    a * dual (r ^ 2) a = 1 := by
  rw [dual, ← mul_div_assoc, mul_conj, normSq_eq_norm_sq, ha, ofReal_pow]
  exact div_self (pow_ne_zero _ (ofReal_ne_zero.mpr hr.ne'))

private lemma equal_products {p q u : ℂ} (R : ℂ) (h : dist p u = dist q u) :
    (p-u) * (dual R p-dual R u) = (q-u) * (dual R q-dual R u) := by
  simp only [dual, ← sub_div, ← map_sub, ← mul_div_assoc, mul_conj,
    normSq_eq_norm_sq, ← dist_eq_norm, h]

private lemma bisector {a b u R : ℂ} (hab : a ≠ b)
    (ha : a * dual R a = 1) (hb : b * dual R b = 1)
    (h : dist a u = dist b u) : u = a*b*dual R u := by
  have eqn := equal_products R h
  apply (mul_right_inj' (sub_ne_zero.mpr hab)).mp
  linear_combination a*b*eqn + (b*u - a*b)*ha + (a*b - a*u)*hb

private lemma odd_center {a b u R : ℂ} (hab : a ≠ b)
    (ha : a * dual R a = 1) (hb : b * dual R b = 1)
    (h : IsCircumcenter u 0 a b) :
    u = a*b*dual R u ∧ (a+b)*dual R u = 1 := by
  have hu := bisector hab ha hb (h.1.symm.trans h.2)
  refine ⟨hu, ?_⟩
  have eqn := equal_products R h.1
  simp only [dual, map_zero, zero_div, zero_sub, neg_mul_neg] at eqn
  change u * dual R u = (a-u) * (dual R a-dual R u) at eqn
  linear_combination eqn + (1-b*dual R u)*ha - dual R a * hu

private lemma intersection_eq {a b u x R : ℂ}
    (hu : u = a*b*dual R u ∧ (a+b)*dual R u = 1)
    (hx : dist x u = dist 0 u) :
    (a+b)*x*dual R x = x + a*b*dual R x := by
  have eqn := equal_products R hx
  simp only [dual, map_zero, zero_div, zero_sub, neg_mul_neg] at eqn
  change (x-u) * (dual R x-dual R u) = u * dual R u at eqn
  linear_combination (a+b)*eqn + (a+b)*dual R x*hu.1 +
    (x+a*b*dual R x)*hu.2

private lemma even_center {a b c d u v w x R : ℂ} (hR : R ≠ 0)
    (hac : a ≠ c) (hbc : b ≠ c) (hbd : b ≠ d)
    (hb : b * dual R b = 1) (hc : c * dual R c = 1)
    (hu : u = a*b*dual R u ∧ (a+b)*dual R u = 1)
    (hv : v = c*d*dual R v ∧ (c+d)*dual R v = 1)
    (hx : IsSecondIntersection x u v) (hw : IsCircumcenter w b c x) :
    w = b*c*dual R w ∧ (a*c-b*d)*dual R w = a-d := by
  have hw₁ := bisector hbc hb hc hw.1
  refine ⟨hw₁, ?_⟩
  have h₁ := intersection_eq hu hx.2.1
  have h₂ := intersection_eq hv hx.2.2
  have hy : dual R x ≠ 0 := div_ne_zero (by simpa using hx.1) hR
  have chord : (c+d-a-b)*x = c*d-a*b := by
    apply (mul_left_inj' hy).mp
    linear_combination h₂ - h₁
  have hxb : x ≠ b := by
    rintro rfl
    apply mul_ne_zero (sub_ne_zero.mpr hbc) (sub_ne_zero.mpr hbd)
    linear_combination -chord
  have eqn := equal_products R hw.2.symm
  have circle : x*dual R x-1 = dual R w*(x+b*c*dual R x-b-c) := by
    linear_combination eqn + (1-c*dual R w)*hb + (dual R x-dual R b)*hw₁
  have reduced : x-a = dual R w*((a+b)*x-a*(b+c)) := by
    apply (mul_right_inj' (sub_ne_zero.mpr hxb)).mp
    linear_combination ((a+b)*x-a*b)*circle - (x-b*c*dual R w)*h₁
  apply (mul_right_inj' (sub_ne_zero.mpr hac)).mp
  linear_combination -(c+d-a-b)*reduced + (1-(a+b)*dual R w)*chord

private structure Triple where
  x : ℂ
  y : ℂ
  z : ℂ

private def scale (k : ℂ) (p : Triple) : Triple := ⟨k*p.x, k*p.y, k*p.z⟩

private def join (p q : Triple) : Triple :=
  ⟨p.y*q.z-p.z*q.y, p.z*q.x-p.x*q.z, p.x*q.y-p.y*q.x⟩

private def det (l m n : Triple) : ℂ :=
  l.z*(m.x*n.y-m.y*n.x) + m.z*(n.x*l.y-n.y*l.x) + n.z*(l.x*m.y-l.y*m.x)

private def point (R u : ℂ) : Triple := ⟨u, dual R u, 1⟩

private def oddPoint (a b : ℂ) : Triple := ⟨a*b, 1, a+b⟩

private def evenPoint (a b c d : ℂ) : Triple := ⟨b*c*(a-d), a-d, a*c-b*d⟩

private lemma join_scales (p q : Triple) (h k : ℂ) :
    join (scale h p) (scale k q) = scale (h*k) (join p q) := by
  unfold join scale
  congr 1 <;> ring

private lemma det_scales (l m n : Triple) (h k s : ℂ) :
    det (scale h l) (scale k m) (scale s n) = h*k*s*det l m n := by
  unfold det scale
  ring

private lemma odd_rep {a b u R : ℂ}
    (h : u = a*b*dual R u ∧ (a+b)*dual R u = 1) :
    ∃ k : ℂ, k ≠ 0 ∧ scale k (point R u) = oddPoint a b := by
  refine ⟨a+b, fun hz => by simpa [hz] using h.2, ?_⟩
  unfold scale point oddPoint
  congr 1
  · linear_combination (a+b)*h.1 + a*b*h.2
  · exact h.2
  · ring

private lemma even_rep {a b c d u R : ℂ} (had : a ≠ d)
    (h : u = b*c*dual R u ∧ (a*c-b*d)*dual R u = a-d) :
    ∃ k : ℂ, k ≠ 0 ∧ scale k (point R u) = evenPoint a b c d := by
  refine ⟨a*c-b*d, fun hz => (sub_ne_zero.mpr had) (by simpa [hz] using h.2.symm), ?_⟩
  unfold scale point evenPoint
  congr 1
  · linear_combination (a*c-b*d)*h.1 + b*c*h.2
  · exact h.2
  · ring

-- Substituting the homogeneous coordinates of the six centers makes the
-- determinant of the three opposite-center lines vanish identically.
private lemma six_center_identity (a b c d e f : ℂ) :
    det (join (oddPoint a b) (evenPoint c d e f))
      (join (evenPoint a b c d) (oddPoint e f))
      (join (oddPoint c d) (evenPoint e f a b)) = 0 := by
  unfold det join oddPoint evenPoint
  ring

private def wedge (R p q : ℂ) := p*dual R q-q*dual R p

private lemma wedge_cross (R p q : ℂ) :
    wedge R p q = (-2*I/R)*(cross p q : ℂ) := by
  have h : p*conj q-q*conj p = -2*I*(cross p q : ℂ) := by
    apply Complex.ext <;> simp [cross, mul_re, mul_im] <;> ring
  unfold wedge dual
  linear_combination R⁻¹*h

private def lineDet (a b c d e f : ℂ) : ℝ :=
  cross a b * cross (d-c) (f-e) + cross c d * cross (f-e) (b-a) +
    cross e f * cross (b-a) (d-c)

private lemma real_det {R a b c d e f : ℂ} (hR : R ≠ 0)
    (h : det (join (point R a) (point R b)) (join (point R c) (point R d))
      (join (point R e) (point R f)) = 0) :
    lineDet a b c d e f = 0 := by
  have id : det (join (point R a) (point R b)) (join (point R c) (point R d))
      (join (point R e) (point R f)) =
      wedge R a b * wedge R (d-c) (f-e) + wedge R c d * wedge R (f-e) (b-a) +
        wedge R e f * wedge R (b-a) (d-c) := by
    simp only [det, join, point, wedge, dual, map_sub]
    ring
  rw [id] at h
  simp only [wedge_cross] at h
  have k : -2*I/R ≠ 0 := by exact div_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hR
  apply ofReal_eq_zero.mp
  apply (mul_eq_zero.mp (show (-2*I/R)^2 * (lineDet a b c d e f : ℂ) = 0 from ?_)).resolve_left
    (pow_ne_zero _ k)
  unfold lineDet
  push_cast
  linear_combination h

private lemma mem_line {u v p : ℂ} (huv : u ≠ v) (h : cross (v-u) (p-u) = 0) :
    p ∈ line[ℝ, u, v] := by
  have proportional {d e : ℂ} (hd : d ≠ 0) (he : cross d e = 0) :
      ∃ t : ℝ, t • d = e := by
    unfold cross at he
    by_cases hx : d.re = 0
    · have hy : d.im ≠ 0 := fun hy => hd (Complex.ext hx hy)
      have ex : e.re = 0 := (mul_eq_zero.mp (by simpa [hx] using he : d.im*e.re = 0)).resolve_left hy
      refine ⟨e.im/d.im, Complex.ext ?_ ?_⟩ <;> simp [hx, ex, hy]
    · refine ⟨e.re/d.re, Complex.ext ?_ ?_⟩
      · simp [hx]
      · simp only [smul_im, smul_eq_mul]
        field_simp
        linear_combination -he
  obtain ⟨t, ht⟩ := proportional (sub_ne_zero.mpr huv.symm) h
  have hm := AffineMap.lineMap_mem_affineSpan_pair t u v
  simpa [AffineMap.lineMap_apply_module', ht] using hm

private lemma solve_lines {x₁ y₁ s₁ x₂ y₂ s₂ x₃ y₃ s₃ : ℝ}
    (hn : x₁*y₂-y₁*x₂ ≠ 0)
    (h : s₁*(x₂*y₃-y₂*x₃) + s₂*(x₃*y₁-y₃*x₁) + s₃*(x₁*y₂-y₁*x₂) = 0) :
    ∃ X Y : ℝ, x₁*Y-y₁*X+s₁ = 0 ∧ x₂*Y-y₂*X+s₂ = 0 ∧ x₃*Y-y₃*X+s₃ = 0 := by
  let k := (x₁*y₂-y₁*x₂)⁻¹
  have hk : (x₁*y₂-y₁*x₂)*k = 1 := mul_inv_cancel₀ hn
  refine ⟨(x₁*s₂-x₂*s₁)*k, (y₁*s₂-y₂*s₁)*k, ?_, ?_, ?_⟩
  · linear_combination -s₁*hk
  · linear_combination -s₂*hk
  · linear_combination k*h - s₃*hk

private lemma meet {a b c d e f : ℂ} (hab : a ≠ b) (hcd : c ≠ d) (hef : e ≠ f)
    (hn : cross (b-a) (d-c) ≠ 0) (h : lineDet a b c d e f = 0) :
    ∃ p : ℂ, p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d] ∧ p ∈ line[ℝ, e, f] := by
  obtain ⟨X, Y, h₁, h₂, h₃⟩ := solve_lines hn h
  have inc {u v : ℂ} (hnv : u ≠ v)
      (hh : (v-u).re*Y-(v-u).im*X+cross u v = 0) : (⟨X,Y⟩ : ℂ) ∈ line[ℝ, u, v] := by
    apply mem_line hnv
    simp only [cross, sub_re, sub_im] at hh ⊢
    linear_combination hh
  exact ⟨⟨X,Y⟩, inc hab h₁, inc hcd h₂, inc hef h₃⟩

theorem OMA.solution : type_of% @OMA.S_mo_488809.main := by
  intro A r x y z u v w s t m hinj hr hA hu hw ht hx hy hz hv hs hm hus hvt hwm hgen
  let R : ℂ := (r : ℂ)^2
  have hR : R ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.mpr hr.ne')
  have unit (i : Fin 6) : A i * dual R (A i) = 1 := unit_product hr (hA i)
  have h₁ := odd_center (hinj.ne (by decide : (0 : Fin 6) ≠ 1)) (unit 0) (unit 1) hu
  have h₃ := odd_center (hinj.ne (by decide : (2 : Fin 6) ≠ 3)) (unit 2) (unit 3) hw
  have h₅ := odd_center (hinj.ne (by decide : (4 : Fin 6) ≠ 5)) (unit 4) (unit 5) ht
  have h₂ := even_center hR (hinj.ne (by decide : (0 : Fin 6) ≠ 2))
    (hinj.ne (by decide : (1 : Fin 6) ≠ 2)) (hinj.ne (by decide : (1 : Fin 6) ≠ 3))
    (unit 1) (unit 2) h₁ h₃ hx hv
  have h₄ := even_center hR (hinj.ne (by decide : (2 : Fin 6) ≠ 4))
    (hinj.ne (by decide : (3 : Fin 6) ≠ 4)) (hinj.ne (by decide : (3 : Fin 6) ≠ 5))
    (unit 3) (unit 4) h₃ h₅ hy hs
  have h₆ := even_center hR (hinj.ne (by decide : (4 : Fin 6) ≠ 0))
    (hinj.ne (by decide : (5 : Fin 6) ≠ 0)) (hinj.ne (by decide : (5 : Fin 6) ≠ 1))
    (unit 5) (unit 0) h₅ h₁ hz hm
  obtain ⟨k₁, n₁, p₁⟩ := odd_rep h₁
  obtain ⟨k₂, n₂, p₂⟩ := even_rep (hinj.ne (by decide : (0 : Fin 6) ≠ 3)) h₂
  obtain ⟨k₃, n₃, p₃⟩ := odd_rep h₃
  obtain ⟨k₄, n₄, p₄⟩ := even_rep (hinj.ne (by decide : (2 : Fin 6) ≠ 5)) h₄
  obtain ⟨k₅, n₅, p₅⟩ := odd_rep h₅
  obtain ⟨k₆, n₆, p₆⟩ := even_rep (hinj.ne (by decide : (4 : Fin 6) ≠ 1)) h₆
  have identity := six_center_identity (A 0) (A 1) (A 2) (A 3) (A 4) (A 5)
  rw [← p₁, ← p₂, ← p₃, ← p₄, ← p₅, ← p₆, join_scales, join_scales, join_scales,
    det_scales] at identity
  have D := real_det hR ((mul_eq_zero.mp identity).resolve_left (by
    simp [n₁, n₂, n₃, n₄, n₅, n₆]))
  rcases hgen with h | h | h
  · exact meet hus hvt hwm h D
  · have D' : lineDet v t w m u s = 0 := by unfold lineDet at D ⊢; linear_combination D
    obtain ⟨p, hp₂, hp₃, hp₁⟩ := meet hvt hwm hus h D'
    exact ⟨p, hp₁, hp₂, hp₃⟩
  · have D' : lineDet w m u s v t = 0 := by unfold lineDet at D ⊢; linear_combination D
    obtain ⟨p, hp₃, hp₁, hp₂⟩ := meet hwm hus hvt h D'
    exact ⟨p, hp₁, hp₂, hp₃⟩
