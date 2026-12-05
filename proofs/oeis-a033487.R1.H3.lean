import OMAReductions.R_oeis_a033487_R1

/-!
# Crossing bound for the cocktail-party graph

Bojan Mohar, *On a conjecture by Anthony Hill*, Theorem 3 (arXiv:2009.03418),
uses the great circles determined by pairs of antipodal vertices. We implement
the construction directly in the plane. For each parameter a the two vertices
are (a,1) and −(a,1)/(1+a²). For each pair a,b the four edges occupy four
open sectors of the circle x²+y²−(a+b)x+ab y=1. Radially projecting a segment
onto this circle gives each edge a continuous, injective parametrization.

The difference of two circle equations is linear. A determinant condition
prevents triple intersections away from vertices. At a crossing the two circle
equations give local coordinates by the inverse function theorem. Four distinct
parts, one of their three pairings, and one of two intersection points then
give the required injective label.
-/

namespace MoharRadial

abbrev Plane := ℝ × ℝ

def quad (u : Plane) : ℝ := u.1 ^ 2 + u.2 ^ 2

def lin (a b : ℝ) (u : Plane) : ℝ := -(a + b) * u.1 + a*b*u.2

def carrier (a b : ℝ) : Set Plane := {u | quad u + lin a b u = 1}

noncomputable def scale (a b : ℝ) (u : Plane) : ℝ :=
  (-lin a b u + Real.sqrt ((lin a b u)^2 + 4 * quad u)) / (2 * quad u)

noncomputable def proj (a b : ℝ) (u : Plane) : Plane := scale a b u • u

theorem quad_pos {u : Plane} (hu : u ≠ 0) : 0 < quad u := by
  rcases u with ⟨x,y⟩
  change 0 < x^2 + y^2
  by_contra! h
  apply hu
  have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  simp [hx, hy]

theorem scale_pos (a b : ℝ) {u : Plane} (hu : u ≠ 0) : 0 < scale a b u := by
  have hq := quad_pos hu
  have hdisc : 0 ≤ (lin a b u)^2 + 4*quad u := by positivity
  have hs := Real.sq_sqrt hdisc
  have hn := Real.sqrt_nonneg ((lin a b u)^2 + 4*quad u)
  have hlt : lin a b u < Real.sqrt ((lin a b u)^2+4*quad u) := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ lin a b u + Real.sqrt ((lin a b u)^2 + 4*quad u) by linarith)]
  exact div_pos (by linarith) (by positivity)

theorem continuousAt_scale (a b : ℝ) {u : Plane} (hu : u ≠ 0) : ContinuousAt (scale a b) u := by
  have hq : quad u ≠ 0 := (quad_pos hu).ne'
  unfold scale
  apply ContinuousAt.div
  · unfold lin quad
    fun_prop
  · unfold quad
    fun_prop
  · exact mul_ne_zero (by norm_num) hq

theorem continuousAt_proj (a b : ℝ) {u : Plane} (hu : u ≠ 0) : ContinuousAt (proj a b) u :=
  (continuousAt_scale a b hu).smul continuousAt_id

theorem quad_smul (s : ℝ) (u : Plane) : quad (s • u) = s^2 * quad u := by
  simp [quad, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem lin_smul (a b s : ℝ) (u : Plane) : lin a b (s • u) = s * lin a b u := by
  simp [lin, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem proj_mem (a b : ℝ) {u : Plane} (hu : u ≠ 0) : proj a b u ∈ carrier a b := by
  have hq := quad_pos hu
  have hdisc : 0 ≤ (lin a b u)^2 + 4*quad u := by positivity
  have hd := Real.sq_sqrt hdisc
  change quad (scale a b u • u) + lin a b (scale a b u • u) = 1
  rw [quad_smul, lin_smul]
  unfold scale
  field_simp [hq.ne']
  linear_combination (norm := ring) hd

theorem unique_on_ray {a b : ℝ} {u : Plane} {s t : ℝ} (hu : u ≠ 0)
    (hs : 0 < s) (ht : 0 < t) (hsC : s • u ∈ carrier a b) (htC : t • u ∈ carrier a b) :
    s = t := by
  change quad (s • u) + lin a b (s • u) = 1 at hsC
  change quad (t • u) + lin a b (t • u) = 1 at htC
  rw [quad_smul, lin_smul] at hsC htC
  have hz : (s-t) * (quad u*s*t+1) = 0 := by linear_combination t*hsC - s*htC
  have hq := quad_pos hu
  have hfactor : 0 < quad u*s*t+1 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hfactor.ne')

theorem proj_eq_self {a b : ℝ} {u : Plane} (hc : u ∈ carrier a b) : proj a b u = u := by
  have hu : u ≠ 0 := by
    rintro rfl
    simp [carrier, quad, lin] at hc
  have he := unique_on_ray hu (scale_pos a b hu) zero_lt_one (proj_mem a b hu) (by simpa using hc)
  simp [proj, he]

theorem proj_pos_smul (a b : ℝ) {u : Plane} (hu : u ≠ 0) {t : ℝ} (ht : 0 < t) :
    proj a b (t • u) = proj a b u := by
  have htu : t • u ≠ 0 := smul_ne_zero ht.ne' hu
  have hmem : (scale a b (t • u)*t) • u ∈ carrier a b := by
    simpa only [proj, smul_smul] using proj_mem a b htu
  have he := unique_on_ray hu (mul_pos (scale_pos a b htu) ht) (scale_pos a b hu) hmem (proj_mem a b hu)
  simp [proj, smul_smul, he]

end MoharRadial

namespace MoharIncidence

def C (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 - (a + b) * p.1 + a * b * p.2 - 1 = 0}

def P (a : ℝ) : ℝ × ℝ := (a, 1)
noncomputable def Q (a : ℝ) : ℝ × ℝ := (-a / (1 + a ^ 2), -1 / (1 + a ^ 2))

theorem C_comm (a b : ℝ) : C a b = C b a := by
  unfold C
  rw [add_comm a b, mul_comm a b]

theorem P_mem_iff (a b l : ℝ) : P l ∈ C a b ↔ l = a ∨ l = b := by
  change l ^ 2 + 1 ^ 2 - (a + b) * l + a * b * 1 - 1 = 0 ↔ _
  rw [show l ^ 2 + (1 : ℝ) ^ 2 - (a + b) * l + a * b * 1 - 1 =
    (l - a) * (l - b) by ring, mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem Q_mem_iff (a b l : ℝ) : Q l ∈ C a b ↔ l = a ∨ l = b := by
  have h : (1 : ℝ) + l ^ 2 ≠ 0 := by positivity
  change (-l / (1 + l ^ 2)) ^ 2 + (-1 / (1 + l ^ 2)) ^ 2 -
    (a + b) * (-l / (1 + l ^ 2)) + a * b * (-1 / (1 + l ^ 2)) - 1 = 0 ↔ _
  have hfactor : (-l / (1 + l ^ 2)) ^ 2 + (-1 / (1 + l ^ 2)) ^ 2 -
      (a + b) * (-l / (1 + l ^ 2)) + a * b * (-1 / (1 + l ^ 2)) - 1 =
      -((l - a) * (l - b)) / (1 + l ^ 2) := by
    field_simp
    ring
  rw [hfactor, div_eq_zero_iff, or_iff_left h, neg_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem shared_line {a b c : ℝ} {p : ℝ × ℝ} (hbc : b ≠ c)
    (h : p ∈ C a b) (h' : p ∈ C a c) : p.1 = a * p.2 := by
  change _ + _ - _ * _ + _ * _ - 1 = 0 at h h'
  have z : (b - c) * (p.1 - a * p.2) = 0 := by linear_combination h' - h
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr hbc))

private noncomputable def signCode (x : ℝ) : Fin 2 := if 0 < x then 1 else 0

private theorem root_unique {A B u v : ℝ} (hA : 0 < A)
    (hu : A * u ^ 2 + B * u - 1 = 0) (hv : A * v ^ 2 + B * v - 1 = 0)
    (side : signCode u = signCode v) : u = v := by
  have hprod : 0 ≤ u * v := by
    by_cases u0 : 0 < u <;> by_cases v0 : 0 < v
    · exact mul_nonneg u0.le v0.le
    · simp [signCode, u0, v0] at side
    · simp [signCode, u0, v0] at side
    · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt u0) (le_of_not_gt v0)
  have hnonzero : A * (u * v) + 1 ≠ 0 := by nlinarith [mul_nonneg hA.le hprod]
  have h : (u - v) * (A * (u * v) + 1) = 0 := by linear_combination v * hu - u * hv
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hnonzero)

private theorem diff_equation {a b c d : ℝ} {p : ℝ × ℝ} (h : p ∈ C a b ∩ C c d) :
    (a + b - (c + d)) * p.1 = (a * b - c * d) * p.2 := by
  rcases h with ⟨h,h'⟩
  change _ + _ - _ * _ + _ * _ - 1 = 0 at h h'
  linear_combination h' - h

theorem coefficients_distinct {a b c d : ℝ} (hac : a ≠ c) (had : a ≠ d) :
    a + b ≠ c + d ∨ a * b ≠ c * d := by
  by_contra! eqs
  have z : (a - c) * (a - d) = 0 := by linear_combination a * eqs.1 - eqs.2
  exact (mul_ne_zero (sub_ne_zero.mpr hac) (sub_ne_zero.mpr had)) z

theorem exists_inter_injection_of_coefficients {a b c d : ℝ}
    (hne : a + b ≠ c + d ∨ a * b ≠ c * d) :
    ∃ f : (C a b ∩ C c d : Set (ℝ × ℝ)) → Fin 2, Function.Injective f := by
  by_cases hs : a + b = c + d
  · have hp := hne.resolve_left (not_not_intro hs)
    have hy {p : ℝ × ℝ} (h : p ∈ C a b ∩ C c d) : p.2 = 0 := by
      have hd := diff_equation h
      rw [hs, sub_self, zero_mul, eq_comm] at hd
      exact (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hp)
    refine ⟨fun p => signCode p.val.1, ?_⟩
    intro p q ce
    have hx {w : ℝ × ℝ} (h : w ∈ C a b ∩ C c d) :
        1 * w.1 ^ 2 + (-(a+b)) * w.1 - 1 = 0 := by
      have e := h.1
      change _ + _ - _ * _ + _ * _ - 1 = 0 at e
      rw [hy h] at e
      linear_combination e
    apply Subtype.ext
    exact Prod.ext (root_unique zero_lt_one (hx p.property) (hx q.property) ce)
      ((hy p.property).trans (hy q.property).symm)
  · let k : ℝ := (a*b-c*d)/(a+b-(c+d))
    have nonzero := sub_ne_zero.mpr hs
    have line {p : ℝ × ℝ} (h : p ∈ C a b ∩ C c d) : p.1 = k * p.2 := by
      have hd := diff_equation h
      dsimp [k]
      field_simp
      linarith
    have eqn {p : ℝ × ℝ} (h : p ∈ C a b ∩ C c d) :
        (1 + k ^ 2) * p.2 ^ 2 + (a*b - (a+b)*k)*p.2 - 1 = 0 := by
      have e := h.1
      change _ + _ - _ * _ + _ * _ - 1 = 0 at e
      rw [line h] at e
      linear_combination e
    refine ⟨fun p => signCode p.val.2, ?_⟩
    intro p q ce
    have y := root_unique (by positivity : 0 < 1 + k ^ 2) (eqn p.property) (eqn q.property) ce
    apply Subtype.ext
    exact Prod.ext (by rw [line p.property, line q.property, y]) y

theorem exists_inter_injection {a b c d : ℝ} (hac : a ≠ c) (had : a ≠ d) :
    ∃ f : (C a b ∩ C c d : Set (ℝ × ℝ)) → Fin 2, Function.Injective f :=
  exists_inter_injection_of_coefficients (coefficients_distinct hac had)

end MoharIncidence

namespace MoharGeneric

/-- Determinant of the two radical axes for the three circles. -/
def nextDet {R : Type*} [CommRing R] (a b c d e f : R) : R :=
  (a + b - c - d) * (a * b - e * f) - (a + b - e - f) * (a * b - c * d)

private noncomputable def edgePolynomial {n : ℕ} (e : Fin 6 ↪ Fin n) : MvPolynomial (Fin n) ℝ :=
  nextDet (MvPolynomial.X (e 0)) (MvPolynomial.X (e 1))
    (MvPolynomial.X (e 2)) (MvPolynomial.X (e 3))
    (MvPolynomial.X (e 4)) (MvPolynomial.X (e 5))

private theorem edgePolynomial_ne_zero {n : ℕ} (e : Fin 6 ↪ Fin n) :
    edgePolynomial e ≠ 0 := by
  intro h
  let v : Fin 6 → ℝ := fun j => j.val
  let t : Fin n → ℝ := Function.extend e v 0
  have ht (j : Fin 6) : t (e j) = v j := e.injective.extend_apply v 0 j
  have h0 := congrArg (MvPolynomial.eval t) h
  norm_num [edgePolynomial, nextDet, ht, v] at h0

/-- Each parameter belongs to its own positive open interval. The determinant never
vanishes on three pairwise vertex-disjoint index pairs. -/
theorem exists_generic_parameters (n : ℕ) :
    ∃ t : Fin n → ℝ, (∀ i, 0 < t i) ∧ Function.Injective t ∧
      ∀ e : Fin 6 ↪ Fin n,
        nextDet (t (e 0)) (t (e 1)) (t (e 2)) (t (e 3)) (t (e 4)) (t (e 5)) ≠ 0 := by
  classical
  let J (i : Fin n) := Set.Ioo (i.val : ℝ) ((i.val : ℝ) + 1)
  let P : MvPolynomial (Fin n) ℝ := ∏ e : Fin 6 ↪ Fin n, edgePolynomial e
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ => edgePolynomial_ne_zero e
  obtain ⟨t, ht, h⟩ : ∃ t : Fin n → ℝ, t ∈ Set.pi Set.univ J ∧
      MvPolynomial.eval t P ≠ 0 := by
    by_contra! hall
    apply hP
    apply MvPolynomial.funext_set J (fun i => Set.Ioo_infinite (by linarith : (i.val : ℝ) < i.val + 1))
    intro t ht
    simpa using hall t ht
  have bounds (i : Fin n) : (i.val : ℝ) < t i ∧ t i < i.val + 1 := ht i (Set.mem_univ i)
  have increasing : StrictMono t := by
    intro i j hij
    have hij' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    exact ((bounds i).2.trans_le hij').trans (bounds j).1
  refine ⟨t, fun i => (Nat.cast_nonneg i.val).trans_lt (bounds i).1, increasing.injective, ?_⟩
  have h' : (∏ e : Fin 6 ↪ Fin n, MvPolynomial.eval t (edgePolynomial e)) ≠ 0 := by
    simpa [P] using h
  intro e
  have hit := Finset.prod_ne_zero_iff.mp h' e (Finset.mem_univ e)
  simpa [edgePolynomial, nextDet] using hit

/-- At any common point, both coordinates are killed by the determinant.
When the determinant is nonzero this forces the origin, which is on none of the circles. -/
theorem no_triple_of_det {a b c d e f x y : ℝ} (h : nextDet a b c d e f ≠ 0)
    (hab : x^2 + y^2 - (a+b)*x + a*b*y - 1 = 0)
    (hcd : x^2 + y^2 - (c+d)*x + c*d*y - 1 = 0)
    (hef : x^2 + y^2 - (e+f)*x + e*f*y - 1 = 0) : False := by
  have h1 : (a+b-c-d)*x = (a*b-c*d)*y := by linear_combination hcd - hab
  have h2 : (a+b-e-f)*x = (a*b-e*f)*y := by linear_combination hef - hab
  have hx : nextDet a b c d e f * x = 0 := by
    unfold nextDet
    linear_combination (a*b-e*f)*h1 - (a*b-c*d)*h2
  have hy : nextDet a b c d e f * y = 0 := by
    unfold nextDet
    linear_combination (a+b-e-f)*h1 - (a+b-c-d)*h2
  have x0 := (mul_eq_zero.mp hx).resolve_left h
  have y0 := (mul_eq_zero.mp hy).resolve_left h
  norm_num [x0, y0] at hab

end MoharGeneric

namespace MoharCone

def sign (s : Bool) : ℝ := if s then -1 else 1

def dir (s : Bool) (a : ℝ) : ℝ × ℝ := sign s • (a, (1 : ℝ))

noncomputable def c0 (a b : ℝ) (w : ℝ × ℝ) : ℝ := (w.1 - b*w.2)/(a-b)

noncomputable def c1 (a b : ℝ) (w : ℝ × ℝ) : ℝ := (a*w.2 - w.1)/(a-b)

def cone (a b : ℝ) (s t : Bool) : Set (ℝ × ℝ) :=
  {w | 0 < sign s * c0 a b w ∧ 0 < sign t * c1 a b w}

private theorem twice (s : Bool) (x : ℝ) : sign s * (x * sign s) = x := by
  cases s <;> simp [sign]

theorem c0_combo {a b : ℝ} (hab : a ≠ b) (s t : Bool) (A B : ℝ) :
    c0 a b (A • dir s a + B • dir t b) = A * sign s := by
  change (A*(sign s*a) + B*(sign t*b) - b*(A*(sign s*1)+B*(sign t*1)))/(a-b) = _
  field_simp [sub_ne_zero.mpr hab]
  ring

theorem c1_combo {a b : ℝ} (hab : a ≠ b) (s t : Bool) (A B : ℝ) :
    c1 a b (A • dir s a + B • dir t b) = B * sign t := by
  change (a*(A*(sign s*1)+B*(sign t*1)) - (A*(sign s*a) + B*(sign t*b)))/(a-b) = _
  field_simp [sub_ne_zero.mpr hab]
  ring

theorem coeff_inj {a b : ℝ} (hab : a ≠ b) (s t : Bool) {A B C D : ℝ}
    (eq : A • dir s a + B • dir t b = C • dir s a + D • dir t b) : A=C ∧ B=D := by
  have h0 := congrArg (fun w => sign s * c0 a b w) eq
  have h1 := congrArg (fun w => sign t * c1 a b w) eq
  exact ⟨by simpa only [c0_combo hab, twice] using h0,
    by simpa only [c1_combo hab, twice] using h1⟩

theorem combo_of_coords {a b : ℝ} (hab : a ≠ b) (s t : Bool) (w : ℝ × ℝ) :
    w = (sign s*c0 a b w) • dir s a + (sign t*c1 a b w) • dir t b := by
  have hcan (r : Bool) (x : ℝ) : (sign r * x) * sign r = x := by
    cases r <;> simp [sign]
  simp only [dir, smul_smul, hcan]
  apply Prod.ext
  · change w.1 = ((w.1-b*w.2)/(a-b))*a + ((a*w.2-w.1)/(a-b))*b
    field_simp [sub_ne_zero.mpr hab]
    ring
  · change w.2 = ((w.1-b*w.2)/(a-b))*1 + ((a*w.2-w.1)/(a-b))*1
    field_simp [sub_ne_zero.mpr hab]
    ring

theorem cone_iff {a b : ℝ} (hab : a ≠ b) {s t : Bool} {w : ℝ × ℝ} :
    w ∈ cone a b s t ↔ ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ w = A • dir s a + B • dir t b := by
  constructor
  · intro h
    exact ⟨_,_,h.1,h.2,combo_of_coords hab s t w⟩
  · rintro ⟨A,B,hA,hB,rfl⟩
    simpa only [cone, Set.mem_ofPred_eq, c0_combo hab, c1_combo hab, twice] using And.intro hA hB

theorem isOpen_cone (a b : ℝ) (s t : Bool) : IsOpen (cone a b s t) := by
  have h0 : Continuous (fun w : ℝ × ℝ => sign s * c0 a b w) := by unfold c0; fun_prop
  have h1 : Continuous (fun w : ℝ × ℝ => sign t * c1 a b w) := by unfold c1; fun_prop
  exact (isOpen_lt continuous_const h0).inter (isOpen_lt continuous_const h1)

theorem cone_disjoint (a b : ℝ) {s t s' t' : Bool} (hne : (s,t) ≠ (s',t')) :
    Disjoint (cone a b s t) (cone a b s' t') := by
  refine Set.disjoint_left.mpr ?_
  intro w h h'
  have uniqueSign (u v : Bool) (x : ℝ) (hu : 0 < sign u*x) (hv : 0 < sign v*x) : u=v := by
    cases u <;> cases v <;> simp_all [sign] <;> linarith
  exact hne (Prod.ext (uniqueSign s s' _ h.1 h'.1) (uniqueSign t t' _ h.2 h'.2))

theorem left_not_mem {a b : ℝ} (hab : a ≠ b) (s t u : Bool) (R : ℝ) :
    R • dir u a ∉ cone a b s t := by
  intro h
  have z : c1 a b (R • dir u a) = 0 := by simpa using c1_combo hab u t R 0
  have n := h.2
  simp [z] at n

theorem right_not_mem {a b : ℝ} (hab : a ≠ b) (s t u : Bool) (R : ℝ) :
    R • dir u b ∉ cone a b s t := by
  intro h
  have z : c0 a b (R • dir u b) = 0 := by simpa using c0_combo hab s u 0 R
  have n := h.1
  simp [z] at n

end MoharCone

namespace MoharArc

abbrev Pt := ℝ × ℝ

/-- Uniqueness of the two coordinates in the ordered pair of directions. -/
def Independent (u v : Pt) : Prop :=
  ∀ ⦃A B C D : ℝ⦄, A • u + B • v = C • u + D • v → A = C ∧ B = D

def mix (u v : Pt) (t : ℝ) : Pt := (1-t) • u + t • v

theorem mix_ne_zero {u v : Pt} (ind : Independent u v) (t : ℝ) :
    mix u v t ≠ 0 := by
  intro e
  have z : (1-t) • u+t • v = (0:ℝ) • u+(0:ℝ) • v := by simpa [mix] using e
  obtain ⟨h₁,h₂⟩ := ind z
  linarith

theorem continuous_mix (u v : Pt) : Continuous (mix u v) := by
  unfold mix
  fun_prop

abbrev RadialScale (F : Pt → Pt) : Prop :=
  ∀ z, z ≠ 0 → ∃ r : ℝ, 0 < r ∧ F z = r • z

/-- Project the ordinary segment between independent directions onto a radial curve. -/
def arcPath (F : Pt → Pt) (u v : Pt) (ind : Independent u v)
    (hc : ∀ z, z ≠ 0 → ContinuousAt F z) : Path (F u) (F v) where
  toFun t := F (mix u v (t:ℝ))
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((hc _ (mix_ne_zero ind (t:ℝ))).comp (continuous_mix u v).continuousAt).comp
      continuous_subtype_val.continuousAt
  source' := by simp [mix]
  target' := by simp [mix]

theorem arc_injective {F : Pt → Pt} {u v : Pt} (ind : Independent u v)
    (hc : ∀ z, z ≠ 0 → ContinuousAt F z) (hs : RadialScale F) :
    Function.Injective (arcPath F u v ind hc) := by
  intro s t eq
  change F (mix u v (s:ℝ)) = F (mix u v (t:ℝ)) at eq
  obtain ⟨A,hA,ha⟩ := hs _ (mix_ne_zero ind (s:ℝ))
  obtain ⟨B,hB,hb⟩ := hs _ (mix_ne_zero ind (t:ℝ))
  rw [ha,hb] at eq
  simp only [mix, smul_add, smul_smul] at eq
  obtain ⟨h₁,h₂⟩ := ind eq
  have AB : A = B := by nlinarith [h₁, h₂]
  apply Subtype.ext
  rw [← AB] at h₂
  exact (mul_left_cancel₀ hA.ne' h₂)

def cone (u v : Pt) : Set Pt := {z | ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ z = A • u + B • v}

/-- The open arc is exactly the part of the radial curve inside its open positive cone. -/
theorem interior_eq {F : Pt → Pt} {u v : Pt} {C : Set Pt}
    (ind : Independent u v) (hc : ∀ z, z ≠ 0 → ContinuousAt F z)
    (hs : RadialScale F) (hon : ∀ z, z ≠ 0 → F z ∈ C)
    (hfix : ∀ z ∈ C, F z = z)
    (hhom : ∀ (r : ℝ) (z : Pt), 0 < r → z ≠ 0 → F (r • z) = F z) :
    (arcPath F u v ind hc '' Set.Ioo (0 : unitInterval) 1) = C ∩ cone u v := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    have ht0 : 0 < (t:ℝ) := ht.1
    have ht1 : (t:ℝ) < 1 := ht.2
    change F (mix u v (t:ℝ)) ∈ _
    obtain ⟨r,hr,hp⟩ := hs _ (mix_ne_zero ind (t:ℝ))
    refine ⟨hon _ (mix_ne_zero ind _),r*(1-(t:ℝ)),r*(t:ℝ),
      mul_pos hr (sub_pos.mpr ht1),mul_pos hr ht0,?_⟩
    simpa [mix, smul_add, smul_smul] using hp
  · rintro ⟨hz,A,B,hA,hB,eq⟩
    have hsum : 0 < A+B := add_pos hA hB
    let t : ℝ := B/(A+B)
    have ht₀ : 0 < t := div_pos hB hsum
    have ht₁ : t < 1 := (div_lt_one hsum).mpr (by linarith)
    let s : unitInterval := ⟨t,ht₀.le,ht₁.le⟩
    have hA' : (A+B)*(1-t) = A := by dsimp [t]; field_simp; ring
    have hB' : (A+B)*t = B := by dsimp [t]; field_simp
    have heq : (A+B) • mix u v t = z := by
      rw [mix, smul_add, smul_smul, smul_smul, hA', hB', eq]
    refine ⟨s,⟨ht₀,ht₁⟩,?_⟩
    change F (mix u v t) = z
    calc
      F (mix u v t) = F ((A+B) • mix u v t) := (hhom _ _ hsum (mix_ne_zero ind t)).symm
      _ = z := by rw [heq, hfix z hz]

end MoharArc

namespace MoharDrawing
open OMA.S_oeis_a033487

noncomputable def pos {k : ℕ} (t : Fin k → ℝ) (v : Vertex k) : Plane :=
  if v.2 then MoharIncidence.Q (t v.1) else MoharIncidence.P (t v.1)

theorem pos_mem_iff {k : ℕ} (t : Fin k → ℝ) (v : Vertex k) (a b : ℝ) :
    pos t v ∈ MoharIncidence.C a b ↔ t v.1 = a ∨ t v.1 = b := by
  cases h : v.2 <;> simp [pos, h, MoharIncidence.P_mem_iff, MoharIncidence.Q_mem_iff]

theorem pos_scale {k : ℕ} (t : Fin k → ℝ) (v : Vertex k) :
    ∃ R : ℝ, 0 < R ∧ pos t v = R • MoharCone.dir v.2 (t v.1) := by
  cases h : v.2 with
  | false =>
    refine ⟨1,by norm_num,?_⟩
    simp [pos, h, MoharCone.dir, MoharCone.sign, MoharIncidence.P]
  | true =>
    refine ⟨(1 + (t v.1)^2)⁻¹, by positivity, ?_⟩
    simp [pos, h, MoharCone.dir, MoharCone.sign, MoharIncidence.Q, Prod.smul_mk,
      smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem dir_ne_zero (s : Bool) (a : ℝ) : MoharCone.dir s a ≠ 0 := by
  intro h
  have := congrArg Prod.snd h
  cases s <;> simp [MoharCone.dir, MoharCone.sign] at this

theorem pos_inj {k : ℕ} (t : Fin k → ℝ) (ht : Function.Injective t) : Function.Injective (pos t) := by
  have slope (v : Vertex k) : (pos t v).1 / (pos t v).2 = t v.1 := by
    cases h : v.2 with
    | false => simp [pos, h, MoharIncidence.P]
    | true =>
      simp only [pos, h, if_true, MoharIncidence.Q]
      have hn : 1 + (t v.1)^2 ≠ 0 := by positivity
      field_simp [hn]
  have positive (v : Vertex k) : 0 < (pos t v).2 ↔ v.2 = false := by
    cases h : v.2 with
    | false => simp [pos, h, MoharIncidence.P]
    | true =>
      simp only [pos, h, if_true, MoharIncidence.Q, Bool.true_eq_false, iff_false]
      have neg : (-1 : ℝ) / (1 + (t v.1)^2) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
      exact not_lt_of_gt neg
  intro v w eq
  refine Prod.ext (ht ?_) ?_
  · rw [← slope v, eq, slope]
  · have iff : v.2 = false ↔ w.2 = false := by
      rw [← positive, eq, positive]
    cases h : v.2 <;> cases h' : w.2 <;> simp_all


private theorem radial_carrier (a b : ℝ) : MoharRadial.carrier a b = MoharIncidence.C a b := by
  ext z
  change z.1^2 + z.2^2 + (-(a+b)*z.1 + a*b*z.2) = 1 ↔
    z.1^2 + z.2^2-(a+b)*z.1 + a*b*z.2 - 1 = 0
  constructor <;> intro h <;> linarith

private theorem radial_scale (a b : ℝ) : MoharArc.RadialScale (MoharRadial.proj a b) := by
  intro z hz
  exact ⟨_, MoharRadial.scale_pos a b hz, rfl⟩

private theorem radial_cont (a b : ℝ) (z : Plane) (hz : z ≠ 0) :
    ContinuousAt (MoharRadial.proj a b) z := MoharRadial.continuousAt_proj a b hz

private theorem edge_distinct {k : ℕ} (t : Fin k → ℝ) (ht : Function.Injective t) (e : Edge k) :
    t e.1.1.1 ≠ t e.1.2.1 := ht.ne (ne_of_lt e.2)

private theorem edge_ind {k : ℕ} (t : Fin k → ℝ) (ht : Function.Injective t) (e : Edge k) :
    MoharArc.Independent (MoharCone.dir e.1.1.2 (t e.1.1.1))
      (MoharCone.dir e.1.2.2 (t e.1.2.1)) := by
  intro A B C D h
  exact MoharCone.coeff_inj (edge_distinct t ht e) _ _ h

private theorem endpoint_eq_proj {k : ℕ} (t : Fin k → ℝ) (v : Vertex k) (a b : ℝ)
    (hs : t v.1 = a ∨ t v.1 = b) :
    pos t v = MoharRadial.proj a b (MoharCone.dir v.2 (t v.1)) := by
  have hm := (pos_mem_iff t v a b).2 hs
  rw [← radial_carrier] at hm
  obtain ⟨r,hr,he⟩ := pos_scale t v
  calc
    pos t v = MoharRadial.proj a b (pos t v) := (MoharRadial.proj_eq_self hm).symm
    _ = _ := by rw [he, MoharRadial.proj_pos_smul a b (dir_ne_zero _ _) hr]

noncomputable def edgePath {k : ℕ} (t : Fin k → ℝ) (ht : Function.Injective t) (e : Edge k) :
    Path (pos t e.1.1) (pos t e.1.2) :=
  (MoharArc.arcPath (MoharRadial.proj (t e.1.1.1) (t e.1.2.1)) _ _ (edge_ind t ht e)
    (radial_cont _ _)).cast (endpoint_eq_proj t _ _ _ (Or.inl rfl))
      (endpoint_eq_proj t _ _ _ (Or.inr rfl))

private theorem edge_inj {k : ℕ} (t : Fin k → ℝ) (ht : Function.Injective t) (e : Edge k) :
    Function.Injective (edgePath t ht e) :=
  MoharArc.arc_injective (edge_ind t ht e) (radial_cont _ _) (radial_scale _ _)

private theorem edge_image {k : ℕ} (t : Fin k → ℝ) (ht : Function.Injective t) (e : Edge k) :
    edgePath t ht e '' Set.Ioo (0 : unitInterval) 1 =
    MoharIncidence.C (t e.1.1.1) (t e.1.2.1) ∩
      MoharCone.cone (t e.1.1.1) (t e.1.2.1) e.1.1.2 e.1.2.2 := by
  let a := t e.1.1.1
  let b := t e.1.2.1
  let s := e.1.1.2
  let r := e.1.2.2
  change MoharArc.arcPath (MoharRadial.proj a b) (MoharCone.dir s a) (MoharCone.dir r b)
    (edge_ind t ht e) (radial_cont a b) '' _ = MoharIncidence.C a b ∩ MoharCone.cone a b s r
  rw [MoharArc.interior_eq (C := MoharRadial.carrier a b) (edge_ind t ht e) (radial_cont a b)
    (radial_scale a b) (fun _ hz => MoharRadial.proj_mem a b hz)
    (fun _ hz => MoharRadial.proj_eq_self hz)
    (fun _ _ hr hz => MoharRadial.proj_pos_smul a b hz hr), radial_carrier]
  exact congrArg (fun X => MoharIncidence.C a b ∩ X)
    (Set.ext fun _ => (MoharCone.cone_iff (s := s) (t := r) (edge_distinct t ht e)).symm)

private theorem edge_avoids {k : ℕ} (t : Fin k → ℝ) (ht : Function.Injective t) (e : Edge k)
    (u : unitInterval) (hu : u ∈ Set.Ioo 0 1) (v : Vertex k) :
    edgePath t ht e u ≠ pos t v := by
  intro he
  have h : pos t v ∈ edgePath t ht e '' Set.Ioo 0 1 := ⟨u,hu,he⟩
  rw [edge_image] at h
  obtain ⟨r,hr,eq⟩ := pos_scale t v
  rcases (pos_mem_iff t v _ _).1 h.1 with ha | hb
  · have hs := h.2
    rw [eq,ha] at hs
    exact MoharCone.left_not_mem (edge_distinct t ht e) _ _ _ _ hs
  · have hs := h.2
    rw [eq,hb] at hs
    exact MoharCone.right_not_mem (edge_distinct t ht e) _ _ _ _ hs

noncomputable def drawing {k : ℕ} (t : Fin k → ℝ) (ht : Function.Injective t) : Drawing k where
  pos := pos t
  pos_injective := pos_inj t ht
  arc := edgePath t ht
  arc_injective := edge_inj t ht
  avoids_vertices := edge_avoids t ht

theorem arcInterior_eq {k : ℕ} (t : Fin k → ℝ) (ht : Function.Injective t) (e : Edge k) :
    arcInterior (drawing t ht) e = MoharIncidence.C (t e.1.1.1) (t e.1.2.1) ∩
      MoharCone.cone (t e.1.1.1) (t e.1.2.1) e.1.1.2 e.1.2.2 :=
  edge_image t ht e

end MoharDrawing

namespace MoharFour

open OMA.S_oeis_a033487 MoharIncidence MoharCone

private theorem cone_off_lines {a b : ℝ} {s t : Bool} {p : Plane}
    (hp : p ∈ cone a b s t) : p.1 ≠ a * p.2 ∧ p.1 ≠ b * p.2 := by
  constructor
  · intro h
    have h0 : c1 a b p = 0 := by simp [c1, h]
    simpa [h0] using hp.2
  · intro h
    have h0 : c0 a b p = 0 := by simp [c0, h]
    simpa [h0] using hp.1

private theorem other_eq {a b c : ℝ} {p : Plane} (hoff : p.1 ≠ a * p.2)
    (he : p ∈ C a b) (hf : p ∈ C a c) : b = c := by
  by_contra hbc
  exact hoff (shared_line hbc he hf)

/-- Two different edge interiors meeting at a point have no vertex part in common. -/
theorem four {k : ℕ} (D : Drawing k) (t : Fin k → ℝ) (hi : Function.Injective t)
    (ints : ∀ e : Edge k, arcInterior D e =
      C (t e.val.1.1) (t e.val.2.1) ∩ cone (t e.val.1.1) (t e.val.2.1) e.val.1.2 e.val.2.2)
    (e f : Edge k) (hef : e ≠ f) (p : Plane) (hp : p ∈ arcInterior D e ∩ arcInterior D f) :
    e.val.1.1 ≠ f.val.1.1 ∧ e.val.1.1 ≠ f.val.2.1 ∧
      e.val.2.1 ≠ f.val.1.1 ∧ e.val.2.1 ≠ f.val.2.1 := by
  obtain ⟨he, hf⟩ := hp
  rw [ints] at he hf
  obtain ⟨hce, hxe⟩ := he
  obtain ⟨hcf, hxf⟩ := hf
  have diff : ¬ (e.val.1.1 = f.val.1.1 ∧ e.val.2.1 = f.val.2.1) := by
    rintro ⟨h1, h2⟩
    have hs : (e.val.1.2, e.val.2.2) ≠ (f.val.1.2, f.val.2.2) := by
      intro hs
      exact hef (Subtype.ext (Prod.ext (Prod.ext h1 (congrArg (Prod.fst : Bool × Bool → Bool) hs))
        (Prod.ext h2 (congrArg (Prod.snd : Bool × Bool → Bool) hs))))
    rw [h1,h2] at hxe
    exact Set.disjoint_left.mp (cone_disjoint _ _ hs) hxe hxf
  have off := cone_off_lines hxe
  have ec : p ∈ C (t e.val.2.1) (t e.val.1.1) := by rwa [C_comm]
  have fc : p ∈ C (t f.val.2.1) (t f.val.1.1) := by rwa [C_comm]
  have ordered := e.property
  have ordered' := f.property
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    exact diff ⟨h, hi (other_eq off.1 hce (h.symm ▸ hcf))⟩
  · intro h
    have h' := hi (other_eq off.1 hce (h.symm ▸ fc))
    exact (lt_asymm ordered) (by simpa only [h, h'] using ordered')
  · intro h
    have h' := hi (other_eq off.2 ec (h.symm ▸ hcf))
    exact (lt_asymm ordered) (by simpa only [h, h'] using ordered')
  · intro h
    exact diff ⟨hi (other_eq off.2 ec (h.symm ▸ fc)), h⟩

end MoharFour

noncomputable section
open Set Filter Topology

namespace MoharChart

abbrev Plane := ℝ × ℝ

abbrev crossesAt := OMA.S_oeis_a033487.crossesAt

/-- The defining polynomial of a circle, with an arbitrary constant term. -/
def circle (a b k : ℝ) (z : Plane) : ℝ :=
  z.1 * z.1 + z.2 * z.2 + z.1 * a + z.2 * b + k

private def row (a b : ℝ) : Plane →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem circle_deriv (a b k : ℝ) (p : Plane) :
    HasStrictFDerivAt (circle a b k) (row (2*p.1+a) (2*p.2+b)) p := by
  have hx : HasStrictFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasStrictFDerivAt_fst
  have hy : HasStrictFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasStrictFDerivAt_snd
  have h := ((((hx.mul hx).add (hy.mul hy)).add (hx.mul_const a)).add (hy.mul_const b)).add
    (hasStrictFDerivAt_const (𝕜 := ℝ) k p)
  convert h using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro v
  simp [row, smul_eq_mul]
  ring

private def matrix (a b c d : ℝ) := (row a b).prod (row c d)

private theorem matrix_bij (a b c d : ℝ) (hd : a*d-b*c ≠ 0) :
    Function.Bijective (matrix a b c d).toLinearMap := by
  suffices hi : Function.Injective (matrix a b c d).toLinearMap from
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  intro u v h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change a*u.1+b*u.2 = a*v.1+b*v.2 at h₁
  change c*u.1+d*u.2 = c*v.1+d*v.2 at h₂
  apply Prod.ext
  · have hzero : (a*d-b*c)*(u.1-v.1) = 0 := by linear_combination d*h₁-b*h₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hd)
  · have hzero : (a*d-b*c)*(u.2-v.2) = 0 := by linear_combination a*h₂-c*h₁
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hd)

private def matrixEquiv (a b c d : ℝ) (hd : a*d-b*c ≠ 0) : Plane ≃L[ℝ] Plane :=
  (LinearEquiv.ofBijective _ (matrix_bij a b c d hd)).toContinuousLinearEquiv

private theorem chart_image_eq (e : OpenPartialHomeomorph Plane Plane) (S T : Set Plane)
    (h : ∀ z ∈ e.source, z ∈ S ↔ e z ∈ T) : e '' (e.source ∩ S) = e.target ∩ T := by
  ext y
  constructor
  · rintro ⟨z, ⟨hz, hzS⟩, rfl⟩
    exact ⟨e.map_source hz, (h z hz).mp hzS⟩
  · rintro ⟨hy, hyT⟩
    have hz := e.map_target hy
    exact ⟨e.symm y, ⟨hz, (h _ hz).mpr (by simpa only [e.right_inv hy] using hyT)⟩, e.right_inv hy⟩

/-- At a transverse meeting, the two defining functions themselves are local coordinates. -/
theorem circleChart_of_det {p : Plane} {A B : Set Plane} {a b k c d l : ℝ}
    (h₁ : circle a b k p = 0) (h₂ : circle c d l p = 0)
    (hd : (2*p.1+c)*(2*p.2+b) - (2*p.2+d)*(2*p.1+a) ≠ 0)
    (hA : A =ᶠ[𝓝 p] {z | circle a b k z = 0})
    (hB : B =ᶠ[𝓝 p] {z | circle c d l z = 0}) : crossesAt A B p := by
  let F : Plane → Plane := fun z => (circle c d l z, circle a b k z)
  let M := matrixEquiv _ _ _ _ hd
  have hF : HasStrictFDerivAt F (M : Plane →L[ℝ] Plane) p :=
    (circle_deriv c d l p).prodMk (circle_deriv a b k p)
  let e := hF.toOpenPartialHomeomorph F
  have hU := hA.mem_iff.and hB.mem_iff
  obtain ⟨U, hsub, hopen, hpU⟩ := mem_nhds_iff.mp hU
  let E := e.restrOpen U hopen
  refine ⟨E, ⟨hF.mem_toOpenPartialHomeomorph_source, hpU⟩, Prod.ext h₂ h₁, ?_, ?_⟩
  · apply chart_image_eq
    intro z hz
    exact (hsub hz.2).1
  · apply chart_image_eq
    intro z hz
    exact (hsub hz.2).2

private theorem det_of_equal_dot {A B C D x y u : ℝ}
    (hF : A*x+B*y=u) (hG : C*x+D*y=u) (hu : u≠0) (hne : (A,B) ≠ (C,D)) :
    A*D-B*C≠0 := by
  intro hdet
  have h₁ : (A-C)*u = 0 := by linear_combination C*hF-A*hG+y*hdet
  have h₂ : (B-D)*u = 0 := by linear_combination D*hF-B*hG-x*hdet
  exact hne (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right hu))
    (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right hu)))

/-- Normalized stereographic carriers have constant term -1. Their radial gradient
component at a common point is its squared norm plus one, so distinct carriers cross. -/
theorem circleChart_of_local_eq {p : Plane} {A B : Set Plane} {a b c d : ℝ}
    (hne : (a,b) ≠ (c,d))
    (h₁ : circle a b (-1) p = 0) (h₂ : circle c d (-1) p = 0)
    (hA : A =ᶠ[𝓝 p] {z | circle a b (-1) z = 0})
    (hB : B =ᶠ[𝓝 p] {z | circle c d (-1) z = 0}) : crossesAt A B p := by
  apply circleChart_of_det h₁ h₂ _ hA hB
  apply det_of_equal_dot (x:=p.1) (y:=p.2) (u:=p.1^2+p.2^2+1)
  · dsimp [circle] at h₂
    linear_combination h₂
  · dsimp [circle] at h₁
    linear_combination h₁
  · positivity
  · intro h
    exact hne (Prod.ext (by linarith [congrArg Prod.fst h]) (by linarith [congrArg Prod.snd h]))

/-- Relative interiors cut out by open cones agree locally with their whole carrier. -/
theorem open_inter_carrier {p : Plane} {C U : Set Plane}
    (ho : IsOpen U) (hu : p ∈ U) : (C ∩ U : Set Plane) =ᶠ[𝓝 p] C := by
  apply Filter.eventuallyEq_set.mpr
  filter_upwards [ho.mem_nhds hu] with z hz
  exact ⟨fun h => h.1, fun h => ⟨h,hz⟩⟩

end MoharChart

end

namespace MoharLabels
open OMA.S_oeis_a033487

abbrev Quad (k : ℕ) := Fin 4 ↪o Fin k
abbrev Four (k : ℕ) :=
  ↥((Finset.univ : Finset (Fin k)).powersetCard 4)

def ordered {k : ℕ} (a b c d : Fin k) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Quad k :=
  OrderEmbedding.ofStrictMono ![a, b, c, d] <| Fin.strictMono_iff_lt_succ.mpr (by
    intro i
    fin_cases i <;> assumption)

def indices {k : ℕ} (q : Quad k) : Four k :=
  let s := Set.powersetCard.ofFinEmbEquiv q
  ⟨s.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.prop⟩⟩

theorem indices_injective {k : ℕ} : Function.Injective (@indices k) := by
  intro q r h
  apply Set.powersetCard.ofFinEmbEquiv.injective
  exact Subtype.ext (congrArg (fun x : Four k => x.val) h)

def cell {k : ℕ} (C : Fin k → Fin k → Set Plane) (q : Quad k) (i : Fin 3) : Set Plane :=
  ![C (q 0) (q 1) ∩ C (q 2) (q 3),
    C (q 0) (q 2) ∩ C (q 1) (q 3),
    C (q 0) (q 3) ∩ C (q 1) (q 2)] i

theorem sorted_cover {k : ℕ} {C : Fin k → Fin k → Set Plane} {p : Plane}
    {a b c d : Fin k} (hab : a < b) (hcd : c < d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hp : p ∈ C a b ∩ C c d) :
    ∃ (q : Quad k) (i : Fin 3), p ∈ cell C q i := by
  have step {u v w x : Fin k} (huv : u < v) (hwx : w < x)
      (huw : u < w) (hvw : v ≠ w) (hvx : v ≠ x) (h : p ∈ C u v ∩ C w x) :
      ∃ (q : Quad k) (i : Fin 3), p ∈ cell C q i := by
    rcases lt_or_gt_of_ne hvw with hvw | hwv
    · exact ⟨ordered u v w x huv hvw hwx, 0, h⟩
    rcases lt_or_gt_of_ne hvx with hvx | hxv
    · exact ⟨ordered u w v x huw hwv hvx, 1, h⟩
    · exact ⟨ordered u w x v huw hwx hxv, 2, h⟩
  rcases lt_or_gt_of_ne hac with h | h
  · exact step hab hcd h hbc hbd hp
  · exact step hcd hab h had.symm hbd.symm ⟨hp.2, hp.1⟩

abbrev TwoSlots (S : Set Plane) := Nonempty (S ↪ Fin 2)

theorem slotEmbedding {k : ℕ} (C : Fin k → Fin k → Set Plane)
    (cap : ∀ a b c d : Fin k, a < b → c < d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      TwoSlots (C a b ∩ C c d)) (q : Quad k) (i : Fin 3) :
    TwoSlots (cell C q i) := by
  fin_cases i <;> dsimp [cell] <;> apply cap <;>
    first | exact q.strictMono (by decide) | exact q.injective.ne (by decide)

theorem label_of_cover {k : ℕ} (S : Set Plane) (C : Fin k → Fin k → Set Plane)
    (cover : ∀ p : S, ∃ (q : Quad k) (i : Fin 3), p.val ∈ cell C q i)
    (bound : ∀ (q : Quad k) (i : Fin 3), TwoSlots (cell C q i)) :
    ∃ label : S → Four k × Fin 6, Function.Injective label := by
  classical
  choose q i hm using cover
  let slot (q : Quad k) (i : Fin 3) := (bound q i).some
  let label (p : S) : Four k × Fin 6 :=
    (indices (q p), finProdFinEquiv (i p, slot (q p) (i p) ⟨p.val, hm p⟩))
  have decode {q r : Quad k} {i j : Fin 3} {x y : Plane}
      (hx : x ∈ cell C q i) (hy : y ∈ cell C r j) (hqr : q = r) (hij : i = j)
      (heq : slot q i ⟨x, hx⟩ = slot r j ⟨y, hy⟩) : x = y := by
    subst r j
    exact congrArg Subtype.val ((slot q i).injective heq)
  refine ⟨label, ?_⟩
  intro p r h
  apply Subtype.ext
  have hq := indices_injective (congrArg Prod.fst h)
  have hs := finProdFinEquiv.injective (congrArg Prod.snd h)
  exact decode (hm p) (hm r) hq (congrArg Prod.fst hs) (congrArg Prod.snd hs)

abbrev left {k : ℕ} (e : Edge k) := e.val.1.1
abbrev right {k : ℕ} (e : Edge k) := e.val.2.1

theorem no_triple {k : ℕ} (D : Drawing k) (C : Fin k → Fin k → Set Plane)
    (lies : ∀ e : Edge k, arcInterior D e ⊆ C (left e) (right e))
    (four : ∀ e f : Edge k, e ≠ f → ∀ p ∈ arcInterior D e ∩ arcInterior D f,
      left e ≠ left f ∧ left e ≠ right f ∧ right e ≠ left f ∧ right e ≠ right f)
    (separate : ∀ u : Fin 6 ↪ Fin k, ∀ p : Plane,
      p ∈ C (u 0) (u 1) → p ∈ C (u 2) (u 3) → p ∈ C (u 4) (u 5) → False)
    (e f g : Edge k) (hef : e ≠ f) (hfg : f ≠ g) (heg : e ≠ g) :
    arcInterior D e ∩ arcInterior D f ∩ arcInterior D g = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro p ⟨⟨he, hf⟩, hg⟩
  obtain ⟨hac, had, hbc, hbd⟩ := four e f hef p ⟨he, hf⟩
  obtain ⟨hae, haf, hbe, hbf⟩ := four e g heg p ⟨he, hg⟩
  obtain ⟨hce, hcf, hde, hdf⟩ := four f g hfg p ⟨hf, hg⟩
  let L := [left e, right e, left f, right f, left g, right g]
  have distinct : L.Nodup := by
    simp [L, ne_of_lt e.property, ne_of_lt f.property, ne_of_lt g.property,
      hac, had, hbc, hbd, hae, haf, hbe, hbf, hce, hcf, hde, hdf]
  let u : Fin 6 ↪ Fin k := ⟨L.get, distinct.injective_get⟩
  exact separate u p (lies e he) (lies f hf) (lies g hg)

theorem assemble {k : ℕ} (D : Drawing k) (C : Fin k → Fin k → Set Plane)
    (lies : ∀ e : Edge k, arcInterior D e ⊆ C (left e) (right e))
    (four : ∀ e f : Edge k, e ≠ f → ∀ p ∈ arcInterior D e ∩ arcInterior D f,
      left e ≠ left f ∧ left e ≠ right f ∧ right e ≠ left f ∧ right e ≠ right f)
    (cap : ∀ a b c d : Fin k, a < b → c < d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      TwoSlots (C a b ∩ C c d))
    (proper : ∀ e f : Edge k, e ≠ f → ∀ p ∈ arcInterior D e ∩ arcInterior D f,
      crossesAt (arcInterior D e) (arcInterior D f) p)
    (triple : ∀ e f g : Edge k, e ≠ f → f ≠ g → e ≠ g →
      arcInterior D e ∩ arcInterior D f ∩ arcInterior D g = ∅) :
    Admissible D ∧ ∃ label : crossingPoints D → Four k × Fin 6, Function.Injective label := by
  have cover (p : crossingPoints D) : ∃ (q : Quad k) (i : Fin 3), p.val ∈ cell C q i := by
    obtain ⟨e, f, hef, he, hf⟩ := p.property
    obtain ⟨hac, had, hbc, hbd⟩ := four e f hef p.val ⟨he, hf⟩
    exact sorted_cover e.property f.property hac had hbc hbd ⟨lies e he, lies f hf⟩
  obtain ⟨label, hinj⟩ := label_of_cover _ _ cover (slotEmbedding C cap)
  exact ⟨⟨Set.finite_coe_iff.mp (Finite.of_injective label hinj), proper, triple⟩, label, hinj⟩

end MoharLabels

namespace MoharJoin

open OMA.S_oeis_a033487
open MoharLabels (left right)
open Filter Topology

private theorem carrier_as_zero (a b : ℝ) :
    MoharIncidence.C a b = {z | MoharChart.circle (-(a+b)) (a*b) (-1) z = 0} := by
  ext z
  change (_ = 0) ↔ (_ = 0)
  simp only [MoharChart.circle]
  constructor <;> intro h <;> linear_combination h

theorem admissible_and_labels {k : ℕ} (t : Fin k → ℝ) (hi : Function.Injective t)
    (hg : ∀ u : Fin 6 ↪ Fin k, MoharGeneric.nextDet (t (u 0)) (t (u 1))
      (t (u 2)) (t (u 3)) (t (u 4)) (t (u 5)) ≠ 0)
    (D : Drawing k)
    (ints : ∀ e : Edge k, arcInterior D e =
      MoharIncidence.C (t (left e)) (t (right e)) ∩
      MoharCone.cone (t (left e)) (t (right e)) e.val.1.2 e.val.2.2)
    (four : ∀ e f : Edge k, e ≠ f → ∀ p ∈ arcInterior D e ∩ arcInterior D f,
      left e ≠ left f ∧ left e ≠ right f ∧ right e ≠ left f ∧ right e ≠ right f) :
    Admissible D ∧ ∃ label : crossingPoints D → MoharLabels.Four k × Fin 6,
      Function.Injective label := by
  let C := fun i j => MoharIncidence.C (t i) (t j)
  have lies (e : Edge k) : arcInterior D e ⊆ C (left e) (right e) :=
    (ints e) ▸ Set.inter_subset_left
  have localEq (e : Edge k) (p : Plane) (h : p ∈ arcInterior D e) :
      arcInterior D e =ᶠ[𝓝 p] {z | MoharChart.circle (-(t (left e)+t (right e)))
        (t (left e)*t (right e)) (-1) z = 0} := by
    rw [ints e] at h ⊢
    rw [← carrier_as_zero]
    exact MoharChart.open_inter_carrier (MoharCone.isOpen_cone ..) h.2
  apply MoharLabels.assemble D C lies four
  · intro a b c d _ _ hac had _ _
    obtain ⟨f, hf⟩ := MoharIncidence.exists_inter_injection (b := t b) (hi.ne hac) (hi.ne had)
    exact ⟨⟨f, hf⟩⟩
  · intro e f hef p hp
    obtain ⟨hac, had, _, _⟩ := four e f hef p hp
    have hd := MoharIncidence.coefficients_distinct (b := t (right e)) (hi.ne hac) (hi.ne had)
    have hne : (-(t (left e) + t (right e)), t (left e)*t (right e)) ≠
        (-(t (left f)+t (right f)),t (left f)*t (right f)) := by
      intro he
      rcases hd with h | h
      · exact h (neg_inj.mp (congrArg Prod.fst he))
      · exact h (congrArg Prod.snd he)
    have q (e : Edge k) (h : p ∈ arcInterior D e) :
        MoharChart.circle (-(t (left e)+t (right e))) (t (left e)*t (right e)) (-1) p = 0 := by
      have hm : p ∈ MoharIncidence.C (t (left e)) (t (right e)) := lies e h
      rw [carrier_as_zero] at hm
      exact hm
    exact MoharChart.circleChart_of_local_eq hne
      (q e hp.1) (q f hp.2) (localEq e p hp.1) (localEq f p hp.2)
  · apply MoharLabels.no_triple D C lies four
    intro u p h1 h2 h3
    exact MoharGeneric.no_triple_of_det (hg u) h1 h2 h3

end MoharJoin

theorem OMA.solution : OMA.R_oeis_a033487_R1.H3 := by
  intro n
  obtain ⟨t, _, hi, hg⟩ := MoharGeneric.exists_generic_parameters (n+3)
  let D := MoharDrawing.drawing t hi
  have ints := MoharDrawing.arcInterior_eq t hi
  exact ⟨D, MoharJoin.admissible_and_labels t hi hg D ints (MoharFour.four D t hi ints)⟩
