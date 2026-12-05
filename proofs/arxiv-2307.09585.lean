import OMAStatements.S_arxiv_2307_09585

open OMA.S_arxiv_2307_09585

namespace OMA.Aux2307

abbrev E := EuclideanSpace ℝ (Fin 4)

/-- The counterexample body: (unit disc) x (parallelogram) in R^4. -/
def KK : Set E := {x | x 0 ^ 2 + x 1 ^ 2 ≤ 1 ∧ |x 2| ≤ 1 ∧ |x 3 - x 2| ≤ 1}

theorem mem_KK (x : E) : x ∈ KK ↔ x 0 ^ 2 + x 1 ^ 2 ≤ 1 ∧ |x 2| ≤ 1 ∧ |x 3 - x 2| ≤ 1 := Iff.rfl

abbrev vec (a b c d : ℝ) : E := WithLp.toLp 2 ![a, b, c, d]

theorem inner4 (x y : E) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four]
  ring

theorem norm4 (x : E) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner4]
  ring

theorem norm_one_of (x : E) (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1) : ‖x‖ = 1 := by
  have h1 : ‖x‖ ^ 2 = 1 := by rw [norm4, h]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero).mp h1

/-- The parallelogram `|y2| ≤ 1, |y3 - y2| ≤ 1` has no reflection symmetry through the origin. -/
theorem noSym (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1)
    (H : ∀ y2 y3 : ℝ, |y2| ≤ 1 → |y3 - y2| ≤ 1 →
      |y2 - 2 * (y2 * c + y3 * s) * c| ≤ 1 ∧
        |(y3 - 2 * (y2 * c + y3 * s) * s) - (y2 - 2 * (y2 * c + y3 * s) * c)| ≤ 1) : False := by
  have h1 := (H 1 0 (by norm_num) (by norm_num)).2
  have h2 := (H 1 2 (by norm_num) (by norm_num)).1
  have h3 := (H 1 2 (by norm_num) (by norm_num)).2
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 * c ^ 2 - 1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 * c * s := ⟨_, rfl⟩
  have hCS : C ^ 2 + S ^ 2 = 1 := by
    subst hC hS
    linear_combination (4 * c ^ 2) * h
  have e1 : (C - S) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]
    have : C - S = (0 - 2 * (1 * c + 0 * s) * s) - (1 - 2 * (1 * c + 0 * s) * c) := by
      subst hC hS; ring
    rw [this]; exact h1
  have e2 : (C + 2 * S) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]
    have : C + 2 * S = -(1 - 2 * (1 * c + 2 * s) * c) := by
      subst hC hS; ring
    rw [this, abs_neg]; exact h2
  have e3 : (3 * C + S) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]
    have : 3 * C + S = (2 - 2 * (1 * c + 2 * s) * s) - (1 - 2 * (1 * c + 2 * s) * c) := by
      subst hC hS; linear_combination 4 * h
    rw [this]; exact h3
  have hcs : 0 ≤ C * S := by nlinarith
  have hS0 : S ^ 2 = 0 := by nlinarith [sq_nonneg S]
  nlinarith

theorem perp (α β : ℝ) : ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ c * α + s * β = 0 := by
  by_cases h : α ^ 2 + β ^ 2 = 0
  · have ha : α = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    have hb : β = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    exact ⟨1, 0, by norm_num, by simp [ha]⟩
  · have hpos : 0 < α ^ 2 + β ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    have hr : 0 < Real.sqrt (α ^ 2 + β ^ 2) := Real.sqrt_pos.mpr hpos
    have hr2 : Real.sqrt (α ^ 2 + β ^ 2) ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨β / Real.sqrt (α ^ 2 + β ^ 2), -α / Real.sqrt (α ^ 2 + β ^ 2), ?_, ?_⟩
    · rw [div_pow, div_pow, hr2]
      field_simp
      ring
    · field_simp
      ring

/-- A bounded centrally symmetric set has no affine reflection symmetry off its centre. -/
theorem centre {S : Set E} {q u : E} (hu : ‖u‖ = 1) (h0 : (0 : E) ∈ S)
    (hneg : ∀ x ∈ S, -x ∈ S) (M : ℝ) (hM : ∀ x ∈ S, ‖x‖ ≤ M)
    (hR : ∀ x ∈ S, x - (2 * inner ℝ (x - q) u) • u ∈ S) : inner ℝ q u = 0 := by
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have tr : ∀ x ∈ S, x + (4 * inner ℝ q u) • u ∈ S := by
    intro x hx
    have h1 := hneg _ (hR _ (hneg x hx))
    have h2 := hR _ h1
    convert h2 using 1
    simp only [inner_sub_left, inner_neg_left, real_inner_smul_left, huu]
    module
  have ind : ∀ n : ℕ, ((n : ℝ) * (4 * inner ℝ q u)) • u ∈ S := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ k ih =>
      convert tr _ ih using 1
      push_cast
      module
  by_contra hne
  have hpos : 0 < |4 * inner ℝ q u| := abs_pos.mpr (by simpa using hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (M / |4 * inner ℝ q u|)
  have hb := hM _ (ind n)
  rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_mul, Nat.abs_cast] at hb
  rw [div_lt_iff₀ hpos] at hn
  linarith

theorem absconv (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |a * u + b * v| ≤ 1 := by
  rw [abs_le] at *
  constructor
  · nlinarith [mul_nonneg ha (sub_nonneg.2 hu.1), mul_nonneg hb (sub_nonneg.2 hv.1)]
  · nlinarith [mul_nonneg ha (sub_nonneg.2 hu.2), mul_nonneg hb (sub_nonneg.2 hv.2)]

theorem contc (i : Fin 4) : Continuous fun x : E => x i := by fun_prop

theorem KK_zero : (0 : E) ∈ KK := by simp [mem_KK]

theorem KK_neg (x : E) (hx : x ∈ KK) : -x ∈ KK := by
  rw [mem_KK] at *
  refine ⟨by simpa using hx.1, by simpa using hx.2.1, ?_⟩
  have : (-x) 3 - (-x) 2 = -(x 3 - x 2) := by simp; ring
  rw [this, abs_neg]; exact hx.2.2

theorem KK_bdd (x : E) (hx : x ∈ KK) : ‖x‖ ≤ 3 := by
  rw [mem_KK] at hx
  obtain ⟨h1, h2, h3⟩ := hx
  rw [abs_le] at h2 h3
  have h := norm4 x
  have : x 2 ^ 2 ≤ 1 := by nlinarith
  have : x 3 ^ 2 ≤ 4 := by nlinarith
  nlinarith [norm_nonneg x]

theorem KK_convexBody : IsConvexBody KK := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    rw [mem_KK] at *
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨?_, absconv _ _ _ _ ha hb hab hx.2.1 hy.2.1, ?_⟩
    · have hab' : (a + b) ^ 2 = 1 := by rw [hab]; norm_num
      nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.2 hx.1),
        mul_nonneg (sq_nonneg b) (sub_nonneg.2 hy.1),
        mul_nonneg (mul_nonneg ha hb) (sub_nonneg.2 hx.1),
        mul_nonneg (mul_nonneg ha hb) (sub_nonneg.2 hy.1),
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0)),
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 1 - y 1))]
    · have : a * x 3 + b * y 3 - (a * x 2 + b * y 2) = a * (x 3 - x 2) + b * (y 3 - y 2) := by
        ring
      rw [this]
      exact absconv _ _ _ _ ha hb hab hx.2.2 hy.2.2
  · apply Metric.isCompact_of_isClosed_isBounded
    · show IsClosed ({x : E | x 0 ^ 2 + x 1 ^ 2 ≤ 1} ∩
        ({x : E | |x 2| ≤ 1} ∩ {x : E | |x 3 - x 2| ≤ 1}))
      have c0 := contc 0
      have c1 := contc 1
      have c2 := contc 2
      have c3 := contc 3
      exact (isClosed_le (by fun_prop) continuous_const).inter
        ((isClosed_le (by fun_prop) continuous_const).inter
          (isClosed_le (by fun_prop) continuous_const))
    · refine (Metric.isBounded_closedBall (x := (0 : E)) (r := 3)).subset ?_
      intro x hx
      rw [mem_closedBall_zero_iff]
      exact KK_bdd x hx
  · refine ⟨0, interior_maximal (t := {x : E | x 0 ^ 2 + x 1 ^ 2 < 1} ∩
        ({x : E | |x 2| < 1} ∩ {x : E | |x 3 - x 2| < 1})) ?_ ?_ ?_⟩
    · intro x hx
      exact ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩
    · have c0 := contc 0
      have c1 := contc 1
      have c2 := contc 2
      have c3 := contc 3
      exact (isOpen_lt (by fun_prop) continuous_const).inter
        ((isOpen_lt (by fun_prop) continuous_const).inter
          (isOpen_lt (by fun_prop) continuous_const))
    · refine ⟨?_, ?_, ?_⟩ <;> simp

theorem refl_apply (u x : E) (hu : ‖u‖ = 1) :
    (ℝ ∙ u)ᗮ.reflection x = x - (2 * inner ℝ x u) • u := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hu,
    real_inner_comm]
  simp
  module

/-- Membership of the plane vectors `(0, 0, y2, y3)`. -/
theorem vec_mem (y2 y3 : ℝ) (h2 : |y2| ≤ 1) (h3 : |y3 - y2| ≤ 1) : vec 0 0 y2 y3 ∈ KK := by
  rw [mem_KK]
  simpa using ⟨h2, h3⟩

theorem not_ellipsoid : ¬ IsEllipsoid KK := by
  rintro ⟨c, A, hK⟩
  have hmem : ∀ x : E, x ∈ KK ↔ ‖A (x - c)‖ ≤ 1 := fun x => by
    conv_lhs => rw [hK]
    rfl
  obtain ⟨P, hP⟩ : ∃ P : E, P = vec 0 0 1 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : E, Q = vec 0 0 1 0 := ⟨_, rfl⟩
  have hPK : P ∈ KK := by
    rw [hP]; exact vec_mem 1 2 (by norm_num) (by norm_num)
  have hQK : Q ∈ KK := by
    rw [hQ]; exact vec_mem 1 0 (by norm_num) (by norm_num)
  have hPQ : P ≠ Q := by
    intro h
    have := congrArg (fun x : E => x 3) h
    simp [hP, hQ] at this
  have ha := (hmem P).1 hPK
  have hb := (hmem Q).1 hQK
  have hab : A (P - c) ≠ A (Q - c) := by
    intro h
    exact hPQ (sub_left_injective (A.injective h))
  have hpos : 0 < ‖A (P - c) - A (Q - c)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hpar := parallelogram_law_with_norm ℝ (A (P - c)) (A (Q - c))
  have hsum : ‖A (P - c) + A (Q - c)‖ < 2 := by
    nlinarith [norm_nonneg (A (P - c)), norm_nonneg (A (Q - c)),
      norm_nonneg (A (P - c) + A (Q - c))]
  obtain ⟨m, hm⟩ : ∃ m : E, m = (1 / 2 : ℝ) • (A (P - c) + A (Q - c)) := ⟨_, rfl⟩
  have hmn : ‖m‖ < 1 := by
    rw [hm, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1 - ‖m‖) / (‖A Q‖ + 1) := ⟨_, rfl⟩
  have hden : 0 < ‖A Q‖ + 1 := by positivity
  have htpos : 0 < t := by rw [ht]; exact div_pos (by linarith) hden
  have htb : t * ‖A Q‖ < 1 - ‖m‖ := by
    rw [ht, div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [norm_nonneg (A Q)]
  have hx : (1 / 2 : ℝ) • (P + Q) + t • Q ∈ KK := by
    rw [hmem]
    have e : (1 / 2 : ℝ) • (P + Q) + t • Q - c
        = (1 / 2 : ℝ) • ((P - c) + (Q - c)) + t • Q := by module
    rw [e, map_add, map_smul, map_add, map_smul, ← hm]
    calc ‖m + t • A Q‖ ≤ ‖m‖ + ‖t • A Q‖ := norm_add_le _ _
      _ = ‖m‖ + t * ‖A Q‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
      _ ≤ 1 := by linarith
  rw [mem_KK] at hx
  have h2 := hx.2.1
  simp [hP, hQ] at h2
  rw [abs_le] at h2
  norm_num at h2
  linarith

theorem not_revolution : ¬ IsBodyOfRevolution KK := by
  rintro ⟨a, w, hw, hT⟩
  obtain ⟨c, s, hcs, hperp⟩ := perp (w 2) (w 3)
  obtain ⟨u, hu⟩ : ∃ u : E, u = vec 0 0 c s := ⟨_, rfl⟩
  have hu0 : u 0 = 0 := by simp [hu]
  have hu1 : u 1 = 0 := by simp [hu]
  have hu2 : u 2 = c := by simp [hu]
  have hu3 : u 3 = s := by simp [hu]
  have hun : ‖u‖ = 1 := norm_one_of u (by rw [hu0, hu1, hu2, hu3]; linarith)
  have hwu : inner ℝ w u = 0 := by
    rw [inner4, hu0, hu1, hu2, hu3]; linarith
  have hTw : (ℝ ∙ u)ᗮ.reflection w = w := by
    rw [refl_apply u w hun, hwu]; simp
  have hsym : ∀ x ∈ KK, x - (2 * inner ℝ (x - a) u) • u ∈ KK := by
    intro x hx
    have := (hT _ hTw x).1 hx
    rw [refl_apply u _ hun] at this
    convert this using 1
    module
  have hau : inner ℝ a u = 0 := centre hun KK_zero KK_neg 3 KK_bdd hsym
  refine noSym c s hcs ?_
  intro y2 y3 h2 h3
  have hx := hsym _ (vec_mem y2 y3 h2 h3)
  have hd : inner ℝ (vec 0 0 y2 y3 - a) u = y2 * c + y3 * s := by
    rw [inner_sub_left, hau, inner4, hu0, hu1, hu2, hu3]
    simp
  rw [hd, mem_KK] at hx
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hu2, hu3] at hx
  simpa using hx.2

theorem larman : IsLarman KK (vec (1 / 2) 0 0 0) := by
  refine ⟨interior_maximal (t := {x : E | x 0 ^ 2 + x 1 ^ 2 < 1} ∩
        ({x : E | |x 2| < 1} ∩ {x : E | |x 3 - x 2| < 1})) ?_ ?_ ?_, ?_⟩
  · intro x hx
    exact ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩
  · have c0 := contc 0
    have c1 := contc 1
    have c2 := contc 2
    have c3 := contc 3
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter
        (isOpen_lt (by fun_prop) continuous_const))
  · refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num
  · intro v _
    obtain ⟨c, s, hcs, hperp⟩ := perp (v 0) (v 1)
    obtain ⟨u, hu⟩ : ∃ u : E, u = vec c s 0 0 := ⟨_, rfl⟩
    have hu0 : u 0 = c := by simp [hu]
    have hu1 : u 1 = s := by simp [hu]
    have hu2 : u 2 = 0 := by simp [hu]
    have hu3 : u 3 = 0 := by simp [hu]
    have hun : ‖u‖ = 1 := norm_one_of u (by rw [hu0, hu1, hu2, hu3]; linarith)
    have huv : inner ℝ u v = 0 := by
      rw [inner4, hu0, hu1, hu2, hu3]; linarith
    have hpu : inner ℝ (vec (1 / 2) 0 0 0) u = c / 2 := by
      rw [inner4, hu0, hu1, hu2, hu3]; simp; ring
    refine ⟨u, vec (1 / 2) 0 0 0 - (c / 2) • u, hun, huv, ?_, ?_⟩
    · rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, huv]; simp
    · intro x hx _
      have hd : inner ℝ (x - (vec (1 / 2) 0 0 0 - (c / 2) • u)) u = x 0 * c + x 1 * s := by
        have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hun]; norm_num
        rw [inner_sub_left, inner_sub_left, real_inner_smul_left, hpu, huu, inner4,
          hu0, hu1, hu2, hu3]
        ring
      rw [hd]
      rw [mem_KK] at *
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hu0, hu1, hu2, hu3]
      refine ⟨?_, by simpa using hx.2.1, by simpa using hx.2.2⟩
      have : (x 0 - 2 * (x 0 * c + x 1 * s) * c) ^ 2 + (x 1 - 2 * (x 0 * c + x 1 * s) * s) ^ 2
          = x 0 ^ 2 + x 1 ^ 2 := by
        linear_combination (4 * (x 0 * c + x 1 * s) ^ 2) * hcs
      rw [this]; exact hx.1

theorem not_revPt : ¬ IsRevolutionPt KK (vec (1 / 2) 0 0 0) := by
  rintro ⟨_, h⟩
  have hv : ‖vec 0 1 0 0‖ = 1 := norm_one_of _ (by simp)
  obtain ⟨u, hun, huv, _, hsym⟩ := h (vec 0 1 0 0) hv
  have hu1 : u 1 = 0 := by
    rw [inner4] at huv
    simpa using huv
  have hin : ∀ x : E, inner ℝ (x - vec (1 / 2) 0 0 0) (vec 0 1 0 0) = x 1 := by
    intro x
    rw [inner4]; simp
  have hpu : inner ℝ (vec (1 / 2) 0 0 0) u = 0 := by
    refine centre (S := {x : E | x ∈ KK ∧ x 1 = 0}) hun ⟨KK_zero, by simp⟩ ?_ 3 ?_ ?_
    · intro x hx
      exact ⟨KK_neg x hx.1, by simp [hx.2]⟩
    · intro x hx
      exact KK_bdd x hx.1
    · intro x hx
      refine ⟨hsym x hx.1 (by rw [hin]; exact hx.2), ?_⟩
      simp [hx.2, hu1]
  have hu0 : u 0 = 0 := by
    rw [inner4] at hpu
    simpa using hpu
  have hcs : u 2 ^ 2 + u 3 ^ 2 = 1 := by
    have := norm4 u
    rw [hun, hu0, hu1] at this
    linarith
  refine noSym (u 2) (u 3) hcs ?_
  intro y2 y3 h2 h3
  have hx := hsym _ (vec_mem y2 y3 h2 h3) (by rw [hin]; simp)
  have hd : inner ℝ (vec 0 0 y2 y3 - vec (1 / 2) 0 0 0) u = y2 * u 2 + y3 * u 3 := by
    rw [inner4, hu0, hu1]
    simp
  rw [hd, mem_KK] at hx
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hx
  simpa using hx.2

end OMA.Aux2307

open OMA.Aux2307 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2307_09585.main) := by
  intro h
  rcases h 4 (by norm_num) KK KK_convexBody _ larman not_revPt with h1 | h1
  · exact not_ellipsoid h1
  · exact not_revolution h1
