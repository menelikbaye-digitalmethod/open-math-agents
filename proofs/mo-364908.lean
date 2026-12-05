import OMAStatements.S_mo_364908

-- Problem: On integrals of products of Laguerre polynomials (MathOverflow 364908)
-- Upstream: statements/mo-364908.lean (declaration OMA.S_mo_364908.main)
-- Credit: @tmarkovich

/-!
The inequality `K ≥ 0` is a conjecture of Nicolas Lerner ("Integrating the Wigner distribution on subsets of
the phase space, a survey", arXiv:2102.08090, section 3.4): the Weyl quantization of the indicator of an
anisotropic ellipsoid of phase space is at most the identity.

Proof outline.  Let `A_a y = 2a e^{-a·} * y - y` (the all-pass section `(a - D)/(a + D)`).  Laguerre functions are
obtained by iterating `A_1`, and `1 - K(j,k)` is the average, over `ε, δ ∈ {0,1}`, of the step responses
`(A_{a₁}^{j+ε} A_{a₂}^{k+δ} 1)(1)`.  So it suffices that the step response `Y_n = A_{a_{n-1}} ⋯ A_{a_0} 1` of any
cascade of all-pass sections with positive real poles satisfies `|Y_n(T)| ≤ 1` (`allpass_bound`).
Put `f = ∑_{i<n} (Y_i(T) + Y_{i+1}(T))/2 · (Y_i - Y_{i+1})`, so `f(T) = (1 - Y_n(T)²)/2`.  Feeding the
time-reversed truncated response `Y_n(T - ·) 1_{[0,T)}` through the cascade gives `r = 1_{[0,T)} - f`.
Writing each section as `(a - D)(a + D)^{-1}` and applying Rolle's theorem `n` times (zeros at `0` and `∞`) shows
that `r` takes `n + 1` alternating signs.  If `f(T) < 0`, the jump of `r` at `T` costs nothing, and one more use of
Rolle gives `n + 1` alternating signs of `f'`.  But `f'` is killed by `∏ (D + a_i)`, so it takes at most `n`.

The argument is elementary; Rolle-type zero counting for exponential polynomials is classical.  The proof was found
and formalized by Claude Code (claude-opus-5-5) for @tmarkovich.
-/

namespace OMA.Lerner
section PA
open MeasureTheory Set Filter Topology

/-- Right-continuous, locally integrable functions on the line. -/
def R : Submodule ℝ (ℝ → ℝ) where
  carrier := {h | (∀ t, ContinuousWithinAt h (Ici t) t) ∧ ∀ x y, IntervalIntegrable h volume x y}
  add_mem' := fun ha hb => ⟨fun t => (ha.1 t).add (hb.1 t), fun x y => (ha.2 x y).add (hb.2 x y)⟩
  zero_mem' := ⟨fun _ => continuousWithinAt_const, fun _ _ => intervalIntegrable_const⟩
  smul_mem' := fun c h hh => ⟨fun t => (hh.1 t).const_smul c, fun x y => (hh.2 x y).const_mul c⟩

lemma R_of_cont {h : ℝ → ℝ} (hc : Continuous h) : h ∈ R :=
  ⟨fun _ => hc.continuousWithinAt, fun _ _ => hc.intervalIntegrable _ _⟩

lemma ii_exp {h : ℝ → ℝ} (hh : h ∈ R) (a x y : ℝ) :
    IntervalIntegrable (fun s => Real.exp (a * s) * h s) volume x y :=
  (hh.2 x y).continuousOn_mul (by fun_prop)

noncomputable def Ef (a : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(a * t)) * ∫ s in (0:ℝ)..t, Real.exp (a * s) * h s

lemma Ef_zero (a : ℝ) (h : ℝ → ℝ) : Ef a h 0 = 0 := by simp [Ef]

lemma Ef_cont {h : ℝ → ℝ} (hh : h ∈ R) (a : ℝ) : Continuous (Ef a h) := by
  unfold Ef
  exact (by fun_prop : Continuous fun t => Real.exp (-(a*t))).mul
    (intervalIntegral.continuous_primitive (fun x y => ii_exp hh a x y) 0)

lemma Ef_deriv {h : ℝ → ℝ} (hh : h ∈ R) (a t : ℝ) :
    HasDerivWithinAt (Ef a h) (h t - a * Ef a h t) (Ici t) t := by
  have h1 : HasDerivWithinAt (fun u => ∫ s in (0:ℝ)..u, Real.exp (a * s) * h s)
      (Real.exp (a * t) * h t) (Ici t) t := by
    refine intervalIntegral.integral_hasDerivWithinAt_right (ii_exp hh a 0 t)
      (t := Ioi t) ⟨Ioc t (t+1), Ioc_mem_nhdsGT (by linarith), ?_⟩ ?_
    · exact (ii_exp hh a t (t+1)).1.aestronglyMeasurable
    · exact (Continuous.continuousWithinAt (by fun_prop)).mul ((hh.1 t).mono Ioi_subset_Ici_self)
  have h2 : HasDerivAt (fun u => Real.exp (-(a * u))) (Real.exp (-(a*t)) * (-a)) t := by
    have := ((hasDerivAt_id t).const_mul a).neg.exp
    simpa using this
  have h3 := h2.hasDerivWithinAt.mul h1
  refine h3.congr_deriv ?_
  have e : Real.exp (-(a*t)) * Real.exp (a*t) = 1 := by rw [← Real.exp_add]; simp
  unfold Ef
  linear_combination (h t) * e

lemma const_of_right {f : ℝ → ℝ} (hc : Continuous f)
    (hd : ∀ t, HasDerivWithinAt f 0 (Ici t) t) (t : ℝ) : f t = f 0 := by
  rcases le_total 0 t with h | h
  · exact constant_of_has_deriv_right_zero (a := 0) (b := t) hc.continuousOn (fun x _ => hd x) t
      ⟨h, le_rfl⟩
  · exact (constant_of_has_deriv_right_zero (a := t) (b := 0) hc.continuousOn (fun x _ => hd x) 0
      ⟨h, le_rfl⟩).symm

lemma Ef_unique {u w : ℝ → ℝ} (hu : u ∈ R) (a : ℝ) (hw : Continuous w) (h0 : w 0 = 0)
    (hd : ∀ t, HasDerivWithinAt w (u t - a * w t) (Ici t) t) : w = Ef a u := by
  have key := const_of_right (f := fun t => Real.exp (a * t) * (w t - Ef a u t))
    ((by fun_prop : Continuous fun t => Real.exp (a*t)).mul (hw.sub (Ef_cont hu a))) (by
      intro t
      have h2 : HasDerivAt (fun u => Real.exp (a * u)) (Real.exp (a*t) * a) t := by
        simpa using ((hasDerivAt_id t).const_mul a).exp
      refine (h2.hasDerivWithinAt.mul ((hd t).sub (Ef_deriv hu a t))).congr_deriv ?_
      simp only [Pi.sub_apply]
      ring)
  funext t
  have := key t
  simp [h0, Ef_zero, Real.exp_ne_zero] at this
  linarith

noncomputable def E (a : ℝ) : Module.End ℝ R where
  toFun h := ⟨Ef a h, R_of_cont (Ef_cont h.2 a)⟩
  map_add' f g := by
    ext t
    simp only [Ef, Submodule.coe_add, Pi.add_apply, mul_add]
    rw [intervalIntegral.integral_add (ii_exp f.2 a 0 t) (ii_exp g.2 a 0 t)]
    ring
  map_smul' c f := by
    ext t
    simp only [Ef, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [show (fun s => Real.exp (a*s) * (c * (f:ℝ→ℝ) s)) = fun s => c * (Real.exp (a*s) * (f:ℝ→ℝ) s)
      from by funext s; ring, intervalIntegral.integral_const_mul]
    ring

lemma E_apply (a : ℝ) (h : R) : ((E a h : R) : ℝ → ℝ) = Ef a h := rfl

lemma E_resolvent (a b : ℝ) (h : R) : E a h - E b h = (b - a) • E a (E b h) := by
  rw [← map_smul]
  apply Subtype.ext
  rw [E_apply]
  refine Ef_unique (Submodule.coe_mem _) a ((Ef_cont h.2 a).sub (Ef_cont h.2 b)) ?_ ?_
  · simp [E_apply, Ef_zero]
  · intro t
    refine ((Ef_deriv h.2 a t).sub (Ef_deriv h.2 b t)).congr_deriv ?_
    simp [E_apply]
    ring

lemma E_comm (a b : ℝ) : Commute (E a) (E b) := by
  rcases eq_or_ne a b with rfl | hab
  · exact Commute.refl _
  · have hne : b - a ≠ 0 := sub_ne_zero.2 hab.symm
    ext1 h
    show E a (E b h) = E b (E a h)
    have h1 := E_resolvent a b h
    have h2 := E_resolvent b a h
    have : (b - a) • E a (E b h) = (b - a) • E b (E a h) := by
      rw [← h1]
      have h3 : (b - a) • E b (E a h) = -((a - b) • E b (E a h)) := by
        module
      rw [h3, ← h2]; abel
    exact smul_right_injective _ hne this

/-- all-pass section -/
noncomputable def A (a : ℝ) : Module.End ℝ R := (2 * a) • E a - 1

lemma A_apply (a : ℝ) (h : R) (t : ℝ) :
    ((A a h : R) : ℝ → ℝ) t = 2 * a * Ef a h t - (h : ℝ → ℝ) t := by
  simp [A, E_apply]

lemma A_E_comm (a b : ℝ) : Commute (A a) (E b) := by
  show A a * E b = E b * A a
  refine LinearMap.ext fun h => ?_
  have e : E a (E b h) = E b (E a h) := LinearMap.congr_fun (E_comm a b).eq h
  show (2 * a) • E a (E b h) - E b h = E b ((2 * a) • E a h - h)
  rw [map_sub, map_smul, e]

noncomputable def P (a : ℕ → ℝ) : ℕ → Module.End ℝ R
  | 0 => 1
  | n + 1 => A (a n) * P a n

lemma P_E_comm (a : ℕ → ℝ) (n : ℕ) (b : ℝ) : Commute (P a n) (E b) := by
  induction n with
  | zero => exact Commute.one_left _
  | succ n ih => exact (A_E_comm _ _).mul_left ih

lemma P_A_comm (a : ℕ → ℝ) (n : ℕ) (b : ℝ) : Commute (P a n) (A b) := by
  show P a n * A b = A b * P a n
  refine LinearMap.ext fun h => ?_
  have e : P a n (E b h) = E b (P a n h) := LinearMap.congr_fun (P_E_comm a n b).eq h
  show P a n ((2 * b) • E b h - h) = (2 * b) • E b (P a n h) - P a n h
  rw [map_sub, map_smul, e]

end PA
end OMA.Lerner

namespace OMA.Lerner
section PB
open MeasureTheory Set Filter Topology

/-- `m` alternating signs, starting with the sign of `s`, after `x`. -/
def AF (ρ : ℝ → ℝ) : ℕ → ℝ → ℝ → Prop
  | 0, _, _ => True
  | m + 1, s, x => ∃ z, x ≤ z ∧ 0 < s * ρ z ∧ AF ρ m (-s) z

lemma AF_mono {ρ : ℝ → ℝ} {m : ℕ} {s x y : ℝ} (hxy : x ≤ y) (h : AF ρ m s y) : AF ρ m s x := by
  cases m with
  | zero => trivial
  | succ m => obtain ⟨z, hz, h⟩ := h; exact ⟨z, hxy.trans hz, h⟩

lemma AF_neg {ρ : ℝ → ℝ} (m : ℕ) : ∀ s x : ℝ, AF ρ m s x → AF (fun t => -ρ t) m (-s) x := by
  induction m with
  | zero => intros; trivial
  | succ m ih =>
    rintro s x ⟨z, hz, h, h'⟩
    exact ⟨z, hz, by linarith, ih _ _ h'⟩

lemma AF_congr {ρ σ : ℝ → ℝ} (hρ : ∀ t, 0 ≤ t → ρ t = σ t) (m : ℕ) :
    ∀ s x : ℝ, 0 ≤ x → AF ρ m s x → AF σ m s x := by
  induction m with
  | zero => intros; trivial
  | succ m ih =>
    rintro s x hx ⟨z, hz, h, h'⟩
    exact ⟨z, hz, by rw [← hρ z (hx.trans hz)]; exact h, ih _ _ (hx.trans hz) h'⟩

lemma rolle_mid {G ρ : ℝ → ℝ}
    (hb : ∀ s x y, 0 ≤ x → x < y → s * G x < 0 → 0 < s * G y → ∃ z, x ≤ z ∧ z ≤ y ∧ 0 < s * ρ z)
    (m : ℕ) : ∀ s x, 0 ≤ x → 0 < s * G x → AF G m (-s) x → AF ρ m (-s) x := by
  induction m with
  | zero => intros; trivial
  | succ m ih =>
    rintro s x hx hG ⟨y, hy, h, h'⟩
    have hne : x ≠ y := by rintro rfl; linarith
    obtain ⟨z, hz, hzy, hρ⟩ := hb (-s) x y hx (lt_of_le_of_ne hy hne) (by linarith) h
    exact ⟨z, hz, hρ, AF_mono hzy (ih _ _ (hx.trans hy) h h')⟩

lemma rolle_end {G ρ : ℝ → ℝ}
    (hb : ∀ s x y, 0 ≤ x → x < y → s * G x < 0 → 0 < s * G y → ∃ z, x ≤ z ∧ z ≤ y ∧ 0 < s * ρ z)
    (he : ∀ s x, 0 ≤ x → 0 < s * G x → ∃ z, x ≤ z ∧ 0 < (-s) * ρ z)
    (m : ℕ) : ∀ s x, 0 ≤ x → 0 < s * G x → AF G m (-s) x → AF ρ (m + 1) (-s) x := by
  induction m with
  | zero =>
    intro s x hx hG _
    obtain ⟨z, hz, h⟩ := he s x hx hG
    exact ⟨z, hz, h, trivial⟩
  | succ m ih =>
    rintro s x hx hG ⟨y, hy, h, h'⟩
    have hne : x ≠ y := by rintro rfl; linarith
    obtain ⟨z, hz, hzy, hρ⟩ := hb (-s) x y hx (lt_of_le_of_ne hy hne) (by linarith) h
    exact ⟨z, hz, hρ, AF_mono hzy (ih _ _ (hx.trans hy) h h')⟩

/-- Weighted mean value inequality for right derivatives. -/
lemma mvt_right {w w' : ℝ → ℝ} (hc : Continuous w)
    (hd : ∀ t, HasDerivWithinAt w (w' t) (Ici t) t) (c s x y : ℝ) (hxy : x ≤ y)
    (h : s * (Real.exp (c * x) * w x) < s * (Real.exp (c * y) * w y)) :
    ∃ z, x ≤ z ∧ z ≤ y ∧ 0 < s * (w' z + c * w z) := by
  by_contra hcon
  push Not at hcon
  have hg : ∀ t, HasDerivWithinAt (fun t => s * (Real.exp (c * t) * w t))
      (Real.exp (c * t) * (s * (w' t + c * w t))) (Ici t) t := by
    intro t
    have h2 : HasDerivAt (fun u => Real.exp (c * u)) (Real.exp (c*t) * c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).exp
    refine ((h2.hasDerivWithinAt.mul (hd t)).const_mul s).congr_deriv ?_
    ring
  have := image_le_of_deriv_right_le_deriv_boundary
    (f := fun t => s * (Real.exp (c * t) * w t)) (a := x) (b := y)
    (B := fun _ => s * (Real.exp (c * x) * w x)) (B' := fun _ => 0)
    (by fun_prop) (fun t _ => hg t) le_rfl continuousOn_const
    (fun t _ => hasDerivWithinAt_const _ _ _)
    (fun t ht => by
      have h1 := hcon t ht.1 ht.2.le
      have h2 := Real.exp_pos (c * t)
      nlinarith) (show y ∈ Icc x y from ⟨hxy, le_rfl⟩)
  linarith

lemma mvt_between {w w' : ℝ → ℝ} (hc : Continuous w)
    (hd : ∀ t, HasDerivWithinAt w (w' t) (Ici t) t) (c s x y : ℝ) (hxy : x < y)
    (hx : s * w x < 0) (hy : 0 < s * w y) :
    ∃ z, x ≤ z ∧ z ≤ y ∧ 0 < s * (w' z + c * w z) := by
  refine mvt_right hc hd c s x y hxy.le ?_
  have h1 := Real.exp_pos (c * x)
  have h2 := Real.exp_pos (c * y)
  have h3 := mul_pos h2 hy
  have h4 := mul_neg_of_pos_of_neg h1 hx
  nlinarith

lemma mvt_end {w w' : ℝ → ℝ} (hc : Continuous w)
    (hd : ∀ t, HasDerivWithinAt w (w' t) (Ici t) t) (c s x : ℝ)
    (hl : Tendsto (fun t => Real.exp (c * t) * w t) atTop (𝓝 0))
    (hx : 0 < s * w x) :
    ∃ z, x ≤ z ∧ 0 < (-s) * (w' z + c * w z) := by
  have h0 : 0 < s * (Real.exp (c * x) * w x) := by
    have := mul_pos (Real.exp_pos (c * x)) hx
    nlinarith
  have hl' := hl.const_mul s
  rw [mul_zero] at hl'
  obtain ⟨y, hy1, hy2⟩ := ((hl'.eventually (gt_mem_nhds h0)).and (eventually_ge_atTop x)).exists
  obtain ⟨z, h1, _, h3⟩ := mvt_right hc hd c (-s) x y hy2 (by linarith)
  exact ⟨z, h1, h3⟩

/-- One Rolle step with both ends. -/
lemma AF_step {w w' : ℝ → ℝ} (hc : Continuous w)
    (hd : ∀ t, HasDerivWithinAt w (w' t) (Ici t) t) (h0 : w 0 = 0) (c : ℝ)
    (hl : Tendsto (fun t => Real.exp (c * t) * w t) atTop (𝓝 0)) (m : ℕ) (s : ℝ)
    (h : AF w (m + 1) s 0) : AF (fun t => w' t + c * w t) (m + 2) s 0 := by
  obtain ⟨y, hy, hs, h'⟩ := h
  obtain ⟨z, hz, hzy, hρ⟩ := mvt_right hc hd c s 0 y hy (by
    rw [h0]
    have := mul_pos (Real.exp_pos (c * y)) hs
    nlinarith)
  refine ⟨z, hz, hρ, AF_mono hzy ?_⟩
  exact rolle_end (fun s x y _ hxy => mvt_between hc hd c s x y hxy)
    (fun s x _ => mvt_end hc hd c s x hl) m s y hy hs h'

/-- Smooth functions. -/
def Sm : Submodule ℝ (ℝ → ℝ) where
  carrier := {h | ContDiff ℝ (⊤ : ℕ∞) h}
  add_mem' := by
    intro f g ha hb
    have ha : ContDiff ℝ (⊤ : ℕ∞) f := ha
    have hb : ContDiff ℝ (⊤ : ℕ∞) g := hb
    exact ha.add hb
  zero_mem' := by
    show ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => (0:ℝ))
    exact contDiff_const
  smul_mem' := by
    intro c f ha
    have ha : ContDiff ℝ (⊤ : ℕ∞) f := ha
    exact ha.const_smul c

lemma Sm_diff {h : ℝ → ℝ} (hh : h ∈ Sm) : Differentiable ℝ h :=
  ContDiff.differentiable (n := (⊤ : ℕ∞)) hh (by simp)

lemma Sm_deriv {h : ℝ → ℝ} (hh : h ∈ Sm) : deriv h ∈ Sm :=
  (contDiff_infty_iff_deriv.1 hh).2

noncomputable def D : Module.End ℝ Sm where
  toFun h := ⟨deriv h, Sm_deriv h.2⟩
  map_add' f g := by
    ext t
    exact deriv_add (Sm_diff f.2 t) (Sm_diff g.2 t)
  map_smul' c f := by
    ext t
    exact deriv_const_mul c (Sm_diff f.2 t)

lemma D_apply (h : Sm) : ((D h : Sm) : ℝ → ℝ) = deriv h := rfl

noncomputable def F (a : ℝ) : Module.End ℝ Sm := D + a • 1

lemma F_apply (a : ℝ) (h : Sm) (t : ℝ) :
    ((F a h : Sm) : ℝ → ℝ) t = deriv h t + a * (h : ℝ → ℝ) t := by
  simp [F, D_apply]

noncomputable def Q (a : ℕ → ℝ) : ℕ → Module.End ℝ Sm
  | 0 => 1
  | n + 1 => Q a n * F (a n)

lemma Q_D_comm (a : ℕ → ℝ) (n : ℕ) : Commute (Q a n) D := by
  induction n with
  | zero => exact Commute.one_left _
  | succ n ih =>
    refine ih.mul_left ?_
    show F (a n) * D = D * F (a n)
    refine LinearMap.ext fun h => ?_
    show D (D h) + a n • D h = D (D h + a n • h)
    rw [map_add, map_smul]

lemma zero_bound (a : ℕ → ℝ) (n : ℕ) : ∀ (φ : Sm) (s x : ℝ), 0 ≤ x → Q a n φ = 0 →
    ¬ AF (φ : ℝ → ℝ) (n + 1) s x := by
  induction n with
  | zero =>
    rintro φ s x hx h ⟨z, _, hz, _⟩
    have : φ = 0 := h
    simp [this] at hz
  | succ n ih =>
    rintro φ s x hx h ⟨y, hy, hs, h'⟩
    refine ih (F (a n) φ) (-s) y (hx.trans hy) h ?_
    have e : ((F (a n) φ : Sm) : ℝ → ℝ) = fun t => deriv φ t + a n * (φ : ℝ → ℝ) t := by
      funext t; exact F_apply _ _ _
    rw [e]
    exact rolle_mid (fun s x y _ hxy => mvt_between (Sm_diff φ.2).continuous
      (fun t => (Sm_diff φ.2 t).hasDerivAt.hasDerivWithinAt) (a n) s x y hxy) (n+1) s y
      (hx.trans hy) hs h'

end PB
end OMA.Lerner

namespace OMA.Lerner
section PC
open MeasureTheory Set Filter Topology

lemma Ef_hasDerivAt {h : ℝ → ℝ} (hh : Continuous h) (a t : ℝ) :
    HasDerivAt (Ef a h) (h t - a * Ef a h t) t := by
  have h1 : HasDerivAt (fun u => ∫ s in (0:ℝ)..u, Real.exp (a * s) * h s)
      (Real.exp (a * t) * h t) t := by
    have hc : Continuous fun s => Real.exp (a * s) * h s := by fun_prop
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have h2 : HasDerivAt (fun u => Real.exp (-(a * u))) (Real.exp (-(a*t)) * (-a)) t := by
    have := ((hasDerivAt_id t).const_mul a).neg.exp
    simpa using this
  refine (h2.mul h1).congr_deriv ?_
  have e : Real.exp (-(a*t)) * Real.exp (a*t) = 1 := by rw [← Real.exp_add]; simp
  unfold Ef
  linear_combination (h t) * e

lemma Ef_smooth {h : ℝ → ℝ} (hh : h ∈ Sm) (a : ℝ) : Ef a h ∈ Sm := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) h := hh
  have hg : ContDiff ℝ (⊤ : ℕ∞) fun s => Real.exp (a * s) * h s := by fun_prop
  have hi : ContDiff ℝ (⊤ : ℕ∞) (fun u => ∫ s in (0:ℝ)..u, Real.exp (a * s) * h s) := by
    rw [contDiff_infty_iff_deriv]
    have hd : ∀ t, HasDerivAt (fun u => ∫ s in (0:ℝ)..u, Real.exp (a * s) * h s)
        (Real.exp (a * t) * h t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
        (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt
    refine ⟨fun t => (hd t).differentiableAt, ?_⟩
    rw [funext fun t => (hd t).deriv]
    exact hg
  show ContDiff ℝ (⊤ : ℕ∞) (fun t => Real.exp (-(a * t)) * ∫ s in (0:ℝ)..t, Real.exp (a * s) * h s)
  exact (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun t => Real.exp (-(a * t))).mul hi

def one : R := ⟨fun _ => 1, R_of_cont continuous_const⟩

noncomputable def Y (a : ℕ → ℝ) (n : ℕ) : R := P a n one

lemma Y_succ (a : ℕ → ℝ) (n : ℕ) : Y a (n+1) = A (a n) (Y a n) := rfl

lemma Y_succ_apply (a : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    (Y a (n+1) : ℝ → ℝ) t = 2 * a n * Ef (a n) (Y a n) t - (Y a n : ℝ → ℝ) t := A_apply _ _ _

lemma Y_smooth (a : ℕ → ℝ) (n : ℕ) : (Y a n : ℝ → ℝ) ∈ Sm := by
  induction n with
  | zero =>
    show ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => (1:ℝ))
    exact contDiff_const
  | succ n ih =>
    have : (Y a (n+1) : ℝ → ℝ) = (2 * a n) • Ef (a n) (Y a n) - (Y a n : ℝ → ℝ) := by
      funext t; rw [Y_succ_apply]; simp
    rw [this]
    exact Sm.sub_mem (Sm.smul_mem _ (Ef_smooth ih _)) ih

noncomputable def YS (a : ℕ → ℝ) (n : ℕ) : Sm := ⟨Y a n, Y_smooth a n⟩

lemma F_YS (a : ℕ → ℝ) (n : ℕ) : F (a n) (YS a (n+1)) = a n • YS a n - D (YS a n) := by
  apply Subtype.ext
  funext t
  rw [F_apply]
  have hd := (Ef_hasDerivAt (Sm_diff (Y_smooth a n)).continuous (a n) t)
  have hy := (Sm_diff (Y_smooth a n) t).hasDerivAt
  have h1 : HasDerivAt (fun t => 2 * a n * Ef (a n) (Y a n) t - (Y a n : ℝ → ℝ) t)
    (2 * a n * ((Y a n : ℝ → ℝ) t - a n * Ef (a n) (Y a n) t) - deriv (Y a n : ℝ → ℝ) t) t :=
    (hd.const_mul (2 * a n)).sub hy
  have e : ((YS a (n+1) : Sm) : ℝ → ℝ) = fun t => 2 * a n * Ef (a n) (Y a n) t - (Y a n : ℝ → ℝ) t :=
    funext fun t => Y_succ_apply a n t
  rw [e, h1.deriv]
  show _ = a n * (Y a n : ℝ → ℝ) t - deriv (Y a n : ℝ → ℝ) t
  ring

lemma Q_succ (a : ℕ → ℝ) (n : ℕ) (φ : Sm) : Q a (n+1) φ = Q a n (F (a n) φ) := rfl

lemma Q_D (a : ℕ → ℝ) (n : ℕ) (φ : Sm) : Q a n (D φ) = D (Q a n φ) :=
  LinearMap.congr_fun (Q_D_comm a n).eq φ

lemma Q_YS (a : ℕ → ℝ) (n : ℕ) : Q a n (D (YS a n)) = 0 := by
  induction n with
  | zero =>
    show D (YS a 0) = 0
    apply Subtype.ext
    show deriv (fun _ : ℝ => (1:ℝ)) = 0
    funext t; simp
  | succ n ih =>
    rw [Q_D, Q_succ, F_YS, map_sub, map_smul, map_sub, map_smul, ← Q_D, ← Q_D, ih, Q_D, ih]
    simp

lemma Q_mono (a : ℕ → ℝ) (n : ℕ) (φ : Sm) (h : Q a n φ = 0) : Q a (n+1) φ = 0 := by
  rw [Q_succ]
  show Q a n (D φ + a n • φ) = 0
  rw [map_add, map_smul, Q_D, h]; simp

lemma Q_YS' (a : ℕ → ℝ) {i n : ℕ} (h : i ≤ n) : Q a n (D (YS a i)) = 0 := by
  induction n, h using Nat.le_induction with
  | base => exact Q_YS a i
  | succ n _ ih => exact Q_mono _ _ _ ih

noncomputable def f (a : ℕ → ℝ) (T : ℝ) (n : ℕ) : Sm :=
  ∑ i ∈ Finset.range n, (((Y a i : ℝ → ℝ) T + (Y a (i+1) : ℝ → ℝ) T) / 2) • (YS a i - YS a (i+1))

lemma f_Q (a : ℕ → ℝ) (T : ℝ) (n : ℕ) : Q a n (D (f a T n)) = 0 := by
  unfold f
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [map_smul, map_smul, map_sub, map_sub, Q_YS' a (by omega), Q_YS' a (by omega)]
  simp

lemma f_T (a : ℕ → ℝ) (T : ℝ) (n : ℕ) :
    ((f a T n : Sm) : ℝ → ℝ) T = (1 - (Y a n : ℝ → ℝ) T ^ 2) / 2 := by
  induction n with
  | zero => show (0:ℝ) = (1 - (1:ℝ)^2) / 2; norm_num
  | succ n ih =>
    have e : f a T (n+1) = f a T n +
      (((Y a n : ℝ → ℝ) T + (Y a (n+1) : ℝ → ℝ) T) / 2) • (YS a n - YS a (n+1)) :=
      Finset.sum_range_succ _ _
    have e2 : ((f a T (n+1) : Sm) : ℝ → ℝ) T = ((f a T n : Sm) : ℝ → ℝ) T +
      (((Y a n : ℝ → ℝ) T + (Y a (n+1) : ℝ → ℝ) T) / 2) * ((Y a n : ℝ → ℝ) T - (Y a (n+1) : ℝ → ℝ) T) := by
      rw [e]; rfl
    rw [e2, ih]; ring

/-- reversed and truncated -/
noncomputable def cutf (g : ℝ → ℝ) (T t : ℝ) : ℝ := if t < T then g (T - t) else 0

lemma cutf_mem {g : ℝ → ℝ} (hg : Continuous g) (T : ℝ) : cutf g T ∈ R := by
  have hc : Continuous fun t => g (T - t) := by fun_prop
  constructor
  · intro t
    rcases lt_or_ge t T with h | h
    · have : cutf g T =ᶠ[𝓝 t] fun t => g (T - t) := by
        filter_upwards [gt_mem_nhds h] with x hx
        simp [cutf, show x < T from hx]
      exact (hc.continuousAt.congr this.symm).continuousWithinAt
    · refine (continuousWithinAt_const (b := (0:ℝ))).congr (fun x hx => ?_) ?_
      · have : T ≤ x := h.trans hx
        simp [cutf, this.not_gt]
      · simp [cutf, h.not_gt]
  · intro x y
    have : cutf g T = (Iio T).indicator fun t => g (T - t) := by
      funext t; simp [cutf, indicator, mem_Iio]
    rw [this]
    have hi := hc.intervalIntegrable (μ := volume) x y
    exact ⟨hi.1.indicator measurableSet_Iio, hi.2.indicator measurableSet_Iio⟩

lemma Y_cont (a : ℕ → ℝ) (n : ℕ) : Continuous (Y a n : ℝ → ℝ) := (Sm_diff (Y_smooth a n)).continuous

noncomputable def cut (a : ℕ → ℝ) (n : ℕ) (T : ℝ) : R := ⟨cutf (Y a n) T, cutf_mem (Y_cont a n) T⟩

noncomputable def ex (b : ℝ) : R := ⟨fun t => Real.exp (-(b * t)), R_of_cont (by fun_prop)⟩

lemma ex_eq (b : ℝ) : ex b = one - b • E b one := by
  have h : one - ex b = E b (b • one) := by
    apply Subtype.ext
    rw [E_apply]
    refine Ef_unique (Submodule.coe_mem _) b ?_ ?_ ?_
    · show Continuous fun t => (1:ℝ) - Real.exp (-(b*t)); fun_prop
    · show (1:ℝ) - Real.exp (-(b*0)) = 0; simp
    · intro t
      have h2 : HasDerivAt (fun u => Real.exp (-(b * u))) (Real.exp (-(b*t)) * (-b)) t := by
        have := ((hasDerivAt_id t).const_mul b).neg.exp
        simpa using this
      have h3 : HasDerivAt (fun u => (1:ℝ) - Real.exp (-(b * u))) (0 - Real.exp (-(b*t)) * (-b)) t :=
        (hasDerivAt_const t 1).sub h2
      refine h3.hasDerivWithinAt.congr_deriv ?_
      show _ = b * 1 - b * (1 - Real.exp (-(b*t)))
      ring
  rw [← map_smul, ← h]; abel

lemma P_ex (a : ℕ → ℝ) (n : ℕ) : P a n (ex (a n)) = (1/2 : ℝ) • (Y a n - Y a (n+1)) := by
  have e : P a n (E (a n) one) = E (a n) (P a n one) := LinearMap.congr_fun (P_E_comm a n (a n)).eq one
  have e2 : Y a (n+1) = (2 * a n) • E (a n) (Y a n) - Y a n := rfl
  rw [ex_eq, map_sub, map_smul, e, e2]
  show Y a n - a n • E (a n) (Y a n) = _
  module

lemma A_cut (a : ℕ → ℝ) (n : ℕ) {T : ℝ} (hT : 0 < T) :
    A (a n) (cut a (n+1) T) = cut a n T -
      ((Y a n : ℝ → ℝ) T + (Y a (n+1) : ℝ → ℝ) T) • ex (a n) := by
  set p : ℝ → ℝ := fun t => (Y a n : ℝ → ℝ) t + (Y a (n+1) : ℝ → ℝ) t with hp
  have hpE : ∀ t, p t = 2 * a n * Ef (a n) (Y a n) t := fun t => by
    simp only [hp, Y_succ_apply]; ring
  have hp0 : p 0 = 0 := by rw [hpE, Ef_zero, mul_zero]
  have hpd : ∀ t, HasDerivAt p (a n * ((Y a n : ℝ → ℝ) t - (Y a (n+1) : ℝ → ℝ) t)) t := by
    intro t
    rw [funext hpE]
    refine ((Ef_hasDerivAt (Y_cont a n) (a n) t).const_mul (2 * a n)).congr_deriv ?_
    rw [Y_succ_apply]; ring
  have hpc : Continuous p := (Y_cont a n).add (Y_cont a (n+1))
  have hkey : (fun t => (if t < T then p (T - t) else 0) - p T * Real.exp (-(a n * t))) =
      Ef (a n) ((2 * a n) • cut a (n+1) T : R) := by
    refine Ef_unique (Submodule.coe_mem _) (a n) ?_ ?_ ?_
    · refine Continuous.sub ?_ (by fun_prop)
      refine Continuous.if (fun x hx => ?_) (by fun_prop) continuous_const
      have : x = T := by
        have := frontier_lt_subset_eq continuous_id continuous_const hx
        simpa using this
      simp [this, hp0]
    · simp [hT]
    · intro t
      have h2 : HasDerivAt (fun u => p T * Real.exp (-(a n * u)))
          (p T * (Real.exp (-(a n*t)) * (-a n))) t := by
        have := ((hasDerivAt_id t).const_mul (a n)).neg.exp.const_mul (p T)
        simpa using this
      rcases lt_or_ge t T with h | h
      · have h3 : HasDerivAt (fun u => p (T - u)) (a n * ((Y a n : ℝ → ℝ) (T-t) - (Y a (n+1) : ℝ → ℝ) (T-t)) * (-1)) t := by
          have h4 : HasDerivAt (fun u => T - u) (-1) t := by
            simpa using (hasDerivAt_id t).const_sub T
          exact (hpd (T - t)).comp t h4
        have h5 : (fun u => if u < T then p (T - u) else 0) =ᶠ[𝓝 t] fun u => p (T - u) := by
          filter_upwards [gt_mem_nhds h] with x hx
          simp [show x < T from hx]
        refine ((h3.congr_of_eventuallyEq h5).sub h2).hasDerivWithinAt.congr_deriv ?_
        show _ = 2 * a n * cutf (Y a (n+1)) T t - _
        simp only [cutf, if_pos h, hp]
        ring
      · have h3 : HasDerivWithinAt (fun u => if u < T then p (T - u) else 0) 0 (Ici t) t := by
          refine (hasDerivWithinAt_const t (Ici t) (0:ℝ)).congr (fun x hx => ?_) ?_
          · have : T ≤ x := h.trans hx
            simp [this.not_gt]
          · simp [h.not_gt]
        refine (h3.sub h2.hasDerivWithinAt).congr_deriv ?_
        show _ = 2 * a n * cutf (Y a (n+1)) T t - _
        simp only [cutf, if_neg h.not_gt]
        ring
  apply Subtype.ext
  funext t
  have h1 : ((A (a n) (cut a (n+1) T) : R) : ℝ → ℝ) t =
    Ef (a n) ((2 * a n) • cut a (n+1) T : R) t - cutf (Y a (n+1)) T t := by
    rw [← E_apply, map_smul]; rfl
  rw [h1, ← hkey]
  show _ = cutf (Y a n) T t - p T * Real.exp (-(a n * t))
  simp only [cutf]
  split_ifs
  · simp only [hp]; ring
  · ring

lemma P_cut (a : ℕ → ℝ) (n : ℕ) {T : ℝ} (hT : 0 < T) :
    ((P a n (cut a n T) : R) : ℝ → ℝ) =
      fun t => (if t < T then 1 else 0) - ((f a T n : Sm) : ℝ → ℝ) t := by
  induction n with
  | zero =>
    funext t
    show cutf (fun _ => 1) T t = _ - ((0 : Sm) : ℝ → ℝ) t
    simp [cutf]
  | succ n ih =>
    have e : P a (n+1) (cut a (n+1) T) = P a n (A (a n) (cut a (n+1) T)) :=
      (LinearMap.congr_fun (P_A_comm a n (a n)).eq (cut a (n+1) T)).symm
    rw [e, A_cut a n hT, map_sub, map_smul, P_ex]
    funext t
    have e2 : ((f a T (n+1) : Sm) : ℝ → ℝ) t = ((f a T n : Sm) : ℝ → ℝ) t +
      (((Y a n : ℝ → ℝ) T + (Y a (n+1) : ℝ → ℝ) T) / 2) * ((Y a n : ℝ → ℝ) t - (Y a (n+1) : ℝ → ℝ) t) := by
      rw [show f a T (n+1) = _ from Finset.sum_range_succ _ _]; rfl
    show ((P a n (cut a n T) : R) : ℝ → ℝ) t - ((Y a n : ℝ → ℝ) T + (Y a (n+1) : ℝ → ℝ) T) * 
      (1/2 * ((Y a n : ℝ → ℝ) t - (Y a (n+1) : ℝ → ℝ) t)) = _
    rw [ih, e2]; ring

end PC
end OMA.Lerner

namespace OMA.Lerner
section PD
open MeasureTheory Set Filter Topology

def Dec (ε : ℝ) (h : ℝ → ℝ) : Prop := ∃ C : ℝ, ∀ t, 0 ≤ t → |h t| ≤ C * Real.exp (-(ε * t))

lemma Dec_E {ε a : ℝ} (hε : ε < a) (h : R) (hd : Dec ε h) : Dec ε (E a h : R) := by
  obtain ⟨C, hC⟩ := hd
  have hC0 : 0 ≤ C := by
    have := hC 0 le_rfl
    simp at this
    exact (abs_nonneg _).trans this
  have hpos : 0 < a - ε := by linarith
  refine ⟨C / (a - ε), fun t ht => ?_⟩
  rw [E_apply, Ef, abs_mul, Real.abs_exp]
  have hint : ∫ s in (0:ℝ)..t, C * Real.exp ((a - ε) * s) =
      C / (a-ε) * Real.exp ((a-ε) * t) - C / (a-ε) * Real.exp ((a-ε) * 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => C / (a-ε) * Real.exp ((a-ε) * s)) (fun s _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h2 : HasDerivAt (fun u => Real.exp ((a-ε) * u)) (Real.exp ((a-ε)*s) * (a-ε)) s := by
      simpa using ((hasDerivAt_id s).const_mul (a-ε)).exp
    refine (h2.const_mul (C / (a-ε))).congr_deriv ?_
    field_simp
  have hb : |∫ s in (0:ℝ)..t, Real.exp (a * s) * (h : ℝ → ℝ) s| ≤
      ∫ s in (0:ℝ)..t, C * Real.exp ((a - ε) * s) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le ht ?_
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    refine Eventually.of_forall fun s hs => ?_
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    calc Real.exp (a*s) * |(h : ℝ → ℝ) s| ≤ Real.exp (a*s) * (C * Real.exp (-(ε*s))) :=
          mul_le_mul_of_nonneg_left (hC s hs.1.le) (Real.exp_pos _).le
      _ = C * Real.exp ((a-ε)*s) := by
          rw [show (a-ε)*s = a*s + -(ε*s) by ring, Real.exp_add]; ring
  rw [hint] at hb
  have hq : 0 ≤ C / (a-ε) := by positivity
  have hb2 : |∫ s in (0:ℝ)..t, Real.exp (a * s) * (h : ℝ → ℝ) s| ≤ C / (a-ε) * Real.exp ((a-ε) * t) := by
    have : 0 ≤ C / (a-ε) * Real.exp ((a-ε) * 0) := by positivity
    linarith
  calc _ ≤ Real.exp (-(a*t)) * (C / (a-ε) * Real.exp ((a-ε) * t)) :=
        mul_le_mul_of_nonneg_left hb2 (Real.exp_pos _).le
    _ = _ := by
        rw [show -(ε*t) = -(a*t) + (a-ε)*t by ring, Real.exp_add]; ring

lemma Dec_A {ε a : ℝ} (hε : ε < a) (h : R) (hd : Dec ε h) : Dec ε (A a h : R) := by
  obtain ⟨C, hC⟩ := hd
  obtain ⟨C', hC'⟩ := Dec_E hε h ⟨C, hC⟩
  refine ⟨|2 * a| * C' + C, fun t ht => ?_⟩
  rw [A_apply]
  have h1 := hC t ht
  have h2 := hC' t ht
  rw [E_apply] at h2
  calc _ ≤ |2 * a * Ef a h t| + |(h : ℝ → ℝ) t| := abs_sub _ _
    _ = |2 * a| * |Ef a h t| + |(h : ℝ → ℝ) t| := by rw [abs_mul]
    _ ≤ |2*a| * (C' * Real.exp (-(ε*t))) + C * Real.exp (-(ε*t)) :=
        add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) h1
    _ = _ := by ring

lemma Dec_P {ε : ℝ} {a : ℕ → ℝ} (hε : ∀ i, ε < a i) (n : ℕ) (h : R) (hd : Dec ε h) :
    Dec ε (P a n h : R) := by
  induction n with
  | zero => exact hd
  | succ n ih => exact Dec_A (hε n) _ ih

lemma Dec_tendsto {c ε : ℝ} {h : ℝ → ℝ} (hc : c < ε) (hd : Dec ε h) :
    Tendsto (fun t => Real.exp (c * t) * h t) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hd
  have h1 : Tendsto (fun t => C * Real.exp (-((ε - c) * t))) atTop (𝓝 (C * 0)) := by
    refine Tendsto.const_mul _ (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
    exact tendsto_id.const_mul_atTop (by linarith)
  rw [mul_zero] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
  calc _ ≤ Real.exp (c*t) * (C * Real.exp (-(ε*t))) :=
        mul_le_mul_of_nonneg_left (hC t ht) (Real.exp_pos _).le
    _ = _ := by rw [show -((ε - c)*t) = c*t + -(ε*t) by ring, Real.exp_add]; ring

lemma E_ne {a : ℝ} (H : R) (h : ∃ t, 0 ≤ t ∧ (H : ℝ → ℝ) t ≠ 0) :
    ∃ t, 0 ≤ t ∧ (E a H : R).1 t ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht, hH⟩ := h
  have h0 : ∀ x, 0 ≤ x → Ef a H x = 0 := hcon
  have h1 := Ef_deriv H.2 a t
  have h2 : HasDerivWithinAt (Ef a H) 0 (Ici t) t :=
    (hasDerivWithinAt_const t (Ici t) (0:ℝ)).congr (fun x hx => h0 x (ht.trans hx)) (h0 t ht)
  have h3 := (uniqueDiffWithinAt_Ici t).eq_deriv _ h1 h2
  rw [h0 t ht] at h3
  exact hH (by linarith)

lemma AF_P {ε : ℝ} (hε0 : 0 < ε) {a : ℕ → ℝ} (hε : ∀ i, ε < a i) (n : ℕ) :
    ∀ H : R, Dec ε H → (∃ t, 0 ≤ t ∧ (H : ℝ → ℝ) t ≠ 0) →
      ∃ s, AF (P a n H : R) (n + 1) s 0 := by
  induction n with
  | zero =>
    rintro H _ ⟨t, ht, h⟩
    exact ⟨(H : ℝ → ℝ) t, t, ht, mul_self_pos.2 h, trivial⟩
  | succ n ih =>
    intro H hd hne
    have hdE := Dec_E (hε n) H hd
    obtain ⟨s, hs⟩ := ih (E (a n) H) hdE (E_ne H hne)
    have e : P a n (E (a n) H) = E (a n) (P a n H) := LinearMap.congr_fun (P_E_comm a n (a n)).eq H
    have hdw := Dec_P hε n _ hdE
    rw [e] at hs hdw
    refine ⟨-s, ?_⟩
    have := AF_step (w := Ef (a n) (P a n H)) (Ef_cont (P a n H).2 (a n))
      (fun t => Ef_deriv (P a n H).2 (a n) t) (Ef_zero _ _) (-(a n))
      (Dec_tendsto (by linarith [hε n]) hdw) n s hs
    refine AF_congr (fun t _ => ?_) _ _ _ le_rfl (AF_neg _ _ _ this)
    show _ = ((A (a n) (P a n H) : R) : ℝ → ℝ) t
    rw [A_apply]; ring

theorem allpass_bound {ε : ℝ} (hε0 : 0 < ε) {a : ℕ → ℝ} (hε : ∀ i, ε < a i) (n : ℕ) {T : ℝ}
    (hT : 0 < T) : (Y a n : ℝ → ℝ) T ^ 2 ≤ 1 := by
  by_contra hcon
  push Not at hcon
  set φ : ℝ → ℝ := ((f a T n : Sm) : ℝ → ℝ) with hφ
  have hfT : φ T < 0 := by
    rw [hφ, f_T]; linarith
  set r : ℝ → ℝ := ((P a n (cut a n T) : R) : ℝ → ℝ) with hr
  have hrt : ∀ t, r t = (if t < T then 1 else 0) - φ t := fun t => by
    rw [hr, P_cut a n hT]
  have hdec : Dec ε (cut a n T) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
      (Y_cont a n).continuousOn
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hT.le⟩)
    refine ⟨C * Real.exp (ε * T), fun t ht => ?_⟩
    show |cutf (Y a n) T t| ≤ _
    unfold cutf
    split_ifs with h
    · have h1 := hC (T - t) ⟨by linarith, by linarith⟩
      rw [Real.norm_eq_abs] at h1
      rw [mul_assoc, ← Real.exp_add]
      have : 1 ≤ Real.exp (ε * T + -(ε * t)) := Real.one_le_exp (by nlinarith)
      nlinarith
    · rw [abs_zero]; positivity
  obtain ⟨s, hs⟩ := AF_P hε0 hε n (cut a n T) hdec ⟨0, le_rfl, by
    show cutf (Y a n) T 0 ≠ 0
    simp only [cutf, if_pos hT, sub_zero]
    intro h; rw [h] at hcon; norm_num at hcon⟩
  have hrdec : Dec ε r := Dec_P hε n _ hdec
  have hlim : Tendsto (fun t => Real.exp (0 * t) * (-φ t)) atTop (𝓝 0) := by
    refine (Dec_tendsto hε0 hrdec).congr' ?_
    filter_upwards [eventually_ge_atTop T] with t ht
    rw [hrt, if_neg ht.not_gt, zero_sub]
  have hsm : (-f a T n : Sm).1 = fun t => -φ t := rfl
  have hc : Continuous fun t => -φ t := (Sm_diff (-f a T n : Sm).2).continuous
  have hd : ∀ t, HasDerivWithinAt (fun t => -φ t) (-deriv φ t) (Ici t) t := fun t =>
    (Sm_diff (f a T n).2 t).hasDerivAt.neg.hasDerivWithinAt
  -- between
  have hb : ∀ s x y, 0 ≤ x → x < y → s * r x < 0 → 0 < s * r y →
      ∃ z, x ≤ z ∧ z ≤ y ∧ 0 < s * (-deriv φ z) := by
    intro s x y _ hxy hx hy
    have fin : ∀ p q, x ≤ p → p ≤ q → q ≤ y → s * (-φ p) < s * (-φ q) →
        ∃ z, x ≤ z ∧ z ≤ y ∧ 0 < s * (-deriv φ z) := by
      intro p q hp hpq hq h
      obtain ⟨z, h1, h2, h3⟩ := mvt_right hc hd 0 s p q hpq (by simpa using h)
      exact ⟨z, hp.trans h1, h2.trans hq, by simpa using h3⟩
    rw [hrt] at hx hy
    rcases lt_or_ge y T with hyT | hyT
    · rw [if_pos hyT] at hy
      rw [if_pos (hxy.trans hyT)] at hx
      exact fin x y le_rfl hxy.le le_rfl (by linarith)
    · rw [if_neg hyT.not_gt] at hy
      rcases lt_or_ge x T with hxT | hxT
      · rw [if_pos hxT] at hx
        rcases lt_trichotomy s 0 with h | h | h
        · exact fin T y hxT.le hyT le_rfl (by nlinarith)
        · simp [h] at hy
        · exact fin x y le_rfl hxy.le le_rfl (by nlinarith)
      · rw [if_neg hxT.not_gt] at hx
        exact fin x y le_rfl hxy.le le_rfl (by linarith)
  have he : ∀ s x, 0 ≤ x → 0 < s * r x → ∃ z, x ≤ z ∧ 0 < (-s) * (-deriv φ z) := by
    intro s x _ hx
    have fin : ∀ p, x ≤ p → 0 < s * (-φ p) → ∃ z, x ≤ z ∧ 0 < (-s) * (-deriv φ z) := by
      intro p hp h
      obtain ⟨z, h1, h2⟩ := mvt_end hc hd 0 s p hlim h
      exact ⟨z, hp.trans h1, by simpa using h2⟩
    rw [hrt] at hx
    rcases lt_or_ge x T with hxT | hxT
    · rw [if_pos hxT] at hx
      rcases lt_trichotomy s 0 with h | h | h
      · exact fin x le_rfl (by nlinarith)
      · simp [h] at hx
      · exact fin T hxT.le (by nlinarith)
    · rw [if_neg hxT.not_gt] at hx
      exact fin x le_rfl (by linarith)
  obtain ⟨x, hx, h1, h2⟩ := hs
  have key := rolle_end hb he n s x hx h1 h2
  refine zero_bound a n (-(D (f a T n))) (-s) x hx ?_ key
  rw [map_neg, f_Q, neg_zero]

end PD
end OMA.Lerner

namespace OMA.Lerner
section PG
open MeasureTheory Set Filter Topology
open OMA.S_mo_364908

section laguerre
open Polynomial

noncomputable def op (p : ℝ[X]) : ℝ[X] := derivative p - p
noncomputable def mono (k : ℕ) : ℝ[X] := C (1 / (k.factorial : ℝ)) * X ^ k

lemma lag_eq (k : ℕ) : laguerre k = op^[k] (mono k) := rfl

lemma op_comm : Function.Commute (fun p : ℝ[X] => derivative p) op := by
  intro p; simp [op]

lemma deriv_mono (k : ℕ) : derivative (mono (k+1)) = mono k := by
  have h : ((k+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
  simp only [mono, derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel]
  rw [← mul_assoc, ← C_mul]
  congr 2
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp

lemma deriv_iter (n k : ℕ) : derivative (op^[n] (mono (k+1))) = op^[n] (mono k) := by
  have := (op_comm.iterate_right n) (mono (k+1))
  rw [this, deriv_mono]

lemma deriv_lag (k : ℕ) : derivative (laguerre (k+1)) = derivative (laguerre k) - laguerre k := by
  rw [lag_eq, deriv_iter, Function.iterate_succ_apply', ← lag_eq]; rfl

lemma eval_iter (n : ℕ) : ∀ m, n ≤ m → (op^[n] (mono m)).eval 0 = if n = m then 1 else 0 := by
  induction n with
  | zero =>
    intro m _
    cases m with
    | zero => simp [mono]
    | succ m => simp [mono]
  | succ n ih =>
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Function.iterate_succ_apply']
    show (derivative (op^[n] (mono (m+1))) - op^[n] (mono (m+1))).eval 0 = _
    rw [eval_sub, deriv_iter, ih m (by omega), ih (m+1) (by omega), if_neg (by omega : ¬ n = m+1)]
    simp

lemma lag_zero (k : ℕ) : (laguerre k).eval 0 = 1 := by
  rw [lag_eq, eval_iter k k le_rfl]; simp

lemma lag0 : laguerre 0 = 1 := by simp [laguerre]

end laguerre

noncomputable def g (k : ℕ) (t : ℝ) : ℝ := Real.exp (-t) * (-1) ^ k * (laguerre k).eval (2 * t)

noncomputable def g' (k : ℕ) (t : ℝ) : ℝ :=
  - g k t + Real.exp (-t) * (-1) ^ k * ((Polynomial.derivative (laguerre k)).eval (2 * t) * 2)

lemma g_deriv (k : ℕ) (t : ℝ) : HasDerivAt (g k) (g' k t) t := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  have h2 : HasDerivAt (fun t : ℝ => (laguerre k).eval (2 * t))
      ((Polynomial.derivative (laguerre k)).eval (2 * t) * 2) t := by
    have h3 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2:ℝ)
    exact ((laguerre k).hasDerivAt (2*t)).comp t h3
  refine ((h1.mul_const ((-1)^k)).mul h2).congr_deriv ?_
  simp only [g', g]; ring

lemma g'_add (k : ℕ) (t : ℝ) : g' (k+1) t + g' k t = g k t - g (k+1) t := by
  simp only [g', g, deriv_lag, Polynomial.eval_sub]; ring

lemma g_zero_add (k : ℕ) : g (k+1) 0 + g k 0 = 0 := by
  simp only [g, mul_zero, lag_zero]; ring

lemma g0 (t : ℝ) : g 0 t = Real.exp (-t) := by simp [g, lag0]

lemma g_cont (k : ℕ) : Continuous (g k) :=
  continuous_iff_continuousAt.2 fun t => (g_deriv k t).continuousAt

noncomputable def gR (k : ℕ) : R := ⟨g k, R_of_cont (g_cont k)⟩

lemma gR_succ (k : ℕ) : gR (k+1) = A 1 (gR k) := by
  apply Subtype.ext
  have h := Ef_unique (u := ((2:ℝ) • gR k : R)) (w := fun t => g (k+1) t + g k t)
    (Submodule.coe_mem _) 1 ((g_cont _).add (g_cont _)) (g_zero_add k) (by
      intro t
      refine ((g_deriv (k+1) t).add (g_deriv k t)).hasDerivWithinAt.congr_deriv ?_
      rw [g'_add]
      show _ = 2 * g k t - 1 * (g (k+1) t + g k t)
      ring)
  funext t
  rw [A_apply]
  have h1 := congrFun h t
  have h2 : Ef 1 ((2:ℝ) • gR k : R) t = 2 * Ef 1 (gR k) t := by
    rw [← E_apply, map_smul]; rfl
  rw [h2] at h1
  show g (k+1) t = 2 * 1 * Ef 1 (gR k) t - g k t
  linarith

lemma g_dec (k : ℕ) : Dec (1/2) (g k) := by
  induction k with
  | zero =>
    refine ⟨1, fun t ht => ?_⟩
    rw [g0, Real.abs_exp, one_mul, Real.exp_le_exp]; linarith
  | succ k ih =>
    have := Dec_A (a := 1) (by norm_num) (gR k) ih
    rw [← gR_succ] at this
    exact this

lemma g_int (k : ℕ) : IntegrableOn (g k) (Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  obtain ⟨C, hC⟩ := g_dec k
  refine integrable_of_isBigO_exp_neg (b := 1/2) (by norm_num) (g_cont k).continuousOn ?_
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
  have := hC t ht
  rwa [neg_mul]

lemma tail (k : ℕ) : ∃ F : ℝ → ℝ, F 0 = 1 ∧ Dec (1/2) F ∧ ∀ t, HasDerivAt F (-g k t) t := by
  induction k with
  | zero =>
    refine ⟨g 0, by simp [g0], g_dec 0, fun t => (g_deriv 0 t).congr_deriv ?_⟩
    simp [g', lag0]
  | succ k ih =>
    obtain ⟨F, h0, ⟨C, hC⟩, hd⟩ := ih
    obtain ⟨C1, hC1⟩ := g_dec k
    obtain ⟨C2, hC2⟩ := g_dec (k+1)
    refine ⟨fun t => F t + (g (k+1) t + g k t), by simp only [h0, g_zero_add]; norm_num,
      ⟨C + (C2 + C1), fun t ht => ?_⟩, fun t => ?_⟩
    · have a1 := hC t ht
      have a2 := hC1 t ht
      have a3 := hC2 t ht
      have b1 := abs_add_le (F t) (g (k+1) t + g k t)
      have b2 := abs_add_le (g (k+1) t) (g k t)
      nlinarith
    · refine ((hd t).add ((g_deriv (k+1) t).add (g_deriv k t))).congr_deriv ?_
      rw [g'_add]; ring

lemma g_total (k : ℕ) : ∫ t in Ici (0:ℝ), g k t = 1 := by
  rw [integral_Ici_eq_integral_Ioi]
  obtain ⟨F, h0, hdec, hd⟩ := tail k
  have hl : Tendsto F atTop (𝓝 0) := by
    simpa using Dec_tendsto (c := 0) (by norm_num) hdec
  have := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (f := F) (f' := fun t => -g k t)
    (fun t _ => hd t) ((g_int k).mono_set Ioi_subset_Ici_self).neg hl
  rw [integral_neg, h0] at this
  linarith

noncomputable def I (a : ℝ) (k : ℕ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ v in (0:ℝ)..x, a * g k (a * (x - v)) * h v

lemma I_zero (a : ℝ) (h : R) (x : ℝ) : I a 0 h x = a * Ef a h x := by
  unfold I Ef
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v _ => ?_
  simp only [g0]
  rw [show -(a * (x - v)) = -(a*x) + a * v by ring, Real.exp_add]; ring

lemma A_cont {a : ℝ} {h : R} (hc : Continuous (h : ℝ → ℝ)) : Continuous (A a h : R).1 := by
  have : (A a h : R).1 = fun t => 2 * a * Ef a h t - (h : ℝ → ℝ) t := funext fun t => A_apply _ _ _
  rw [this]
  exact (continuous_const.mul (Ef_cont h.2 a)).sub hc

lemma I_succ (a : ℝ) (k : ℕ) (h : R) (hc : Continuous (h : ℝ → ℝ)) (x : ℝ) :
    I a (k+1) h x = I a k (A a h : R) x := by
  have hw := Ef_hasDerivAt hc a
  have hwc := Ef_cont h.2 a
  have g1 := g_cont k
  have g2 := g_cont (k+1)
  have hκ : ∀ v, HasDerivAt (fun v => g (k+1) (a * (x - v)) + g k (a * (x - v)))
      ((g' (k+1) (a*(x-v)) + g' k (a*(x-v))) * (-a)) v := by
    intro v
    have h4 : HasDerivAt (fun u => a * (x - u)) (-a) v := by
      simpa using ((hasDerivAt_id v).const_sub x).const_mul a
    have h5 := ((g_deriv (k+1) (a*(x-v))).comp v h4).add ((g_deriv k (a*(x-v))).comp v h4)
    refine h5.congr_deriv ?_
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (f := fun v => (g (k+1) (a * (x - v)) + g k (a * (x - v))) * Ef a h v)
    (f' := fun v => ((g k (a*(x-v)) - g (k+1) (a*(x-v))) * (-a)) * Ef a h v +
      (g (k+1) (a * (x - v)) + g k (a * (x - v))) * ((h : ℝ → ℝ) v - a * Ef a h v))
    (fun v _ => by
      have := (hκ v).mul (hw v)
      rw [g'_add] at this
      exact this)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [sub_self, mul_zero, sub_zero, g_zero_add, zero_mul, Ef_zero] at hint
  have hfin : I a (k+1) h x - I a k (A a h : R) x = a * ∫ v in (0:ℝ)..x,
      (((g k (a*(x-v)) - g (k+1) (a*(x-v))) * (-a)) * Ef a h v +
      (g (k+1) (a * (x - v)) + g k (a * (x - v))) * ((h : ℝ → ℝ) v - a * Ef a h v)) := by
    unfold I
    have hA := A_cont (a := a) hc
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    simp only [A_apply]
    ring
  rw [hint, mul_zero] at hfin
  linarith

lemma I_eq (a : ℝ) (k : ℕ) : ∀ (h : R), Continuous (h : ℝ → ℝ) → ∀ x,
    I a k h x = (((A a) ^ k) h : R).1 x / 2 + (((A a) ^ (k+1)) h : R).1 x / 2 := by
  induction k with
  | zero =>
    intro h _ x
    rw [I_zero]
    have : (((A a) ^ (0+1)) h : R).1 x = 2 * a * Ef a h x - h.1 x := by
      rw [zero_add, pow_one]; exact A_apply _ _ _
    rw [this]
    show _ = h.1 x / 2 + _
    ring
  | succ k ih =>
    intro h hc x
    rw [I_succ a k h hc x, ih _ (A_cont hc) x]
    rfl

lemma P_const (a : ℕ → ℝ) (b : ℝ) (k : ℕ) (h : ∀ i < k, a i = b) : P a k = (A b) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', ← ih fun i hi => h i (by omega), ← h k (by omega)]; rfl

lemma P_add (a : ℕ → ℝ) (b : ℝ) (k j : ℕ) (h : ∀ i, k ≤ i → a i = b) :
    P a (k + j) = (A b) ^ j * P a k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, ← ih, ← h (k+j) (by omega)]; rfl

lemma word_bound {a₁ a₂ : ℝ} (h1 : 0 < a₁) (h2 : 0 < a₂) (j k : ℕ) :
    (((A a₁) ^ j) (((A a₂) ^ k) one) : R).1 1 ≤ 1 := by
  set a : ℕ → ℝ := fun i => if i < k then a₂ else a₁ with ha
  have hP : P a (k + j) = (A a₁)^j * (A a₂)^k := by
    rw [P_add a a₁ k j (fun i hi => by simp [ha, hi.not_gt]),
      P_const a a₂ k (fun i hi => by simp [ha, hi])]
  have hb := allpass_bound (ε := min a₁ a₂ / 2) (by positivity) (a := a) (fun i => by
    have : 0 < min a₁ a₂ := lt_min h1 h2
    simp only [ha]
    split_ifs
    · linarith [min_le_right a₁ a₂]
    · linarith [min_le_left a₁ a₂]) (k + j) (T := 1) one_pos
  unfold Y at hb
  rw [hP] at hb
  exact (abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hb)).2

end PG
end OMA.Lerner

namespace OMA.Lerner
section PH
open MeasureTheory Set Filter Topology
open OMA.S_mo_364908

lemma pow_cont (a : ℝ) (k : ℕ) (h : R) (hc : Continuous (h : ℝ → ℝ)) :
    Continuous (((A a)^k) h : R).1 := by
  induction k with
  | zero => exact hc
  | succ k ih => rw [pow_succ']; exact A_cont ih

lemma tri_le {a₁ a₂ : ℝ} (h1 : 0 < a₁) (h2 : 0 < a₂) (j k : ℕ) :
    I a₁ j (I a₂ k (fun _ => 1)) 1 ≤ 1 := by
  set u : R := ((A a₂)^k) one with hu
  set w : R := ((A a₂)^(k+1)) one with hw
  have hone : Continuous (one : ℝ → ℝ) := continuous_const
  have hcu : Continuous (u : ℝ → ℝ) := pow_cont _ _ _ hone
  have hcw : Continuous (w : ℝ → ℝ) := pow_cont _ _ _ hone
  have hI : I a₂ k (fun _ => 1) = ((1/2:ℝ) • u + (1/2:ℝ) • w : R).1 := by
    funext x
    have := I_eq a₂ k one hone x
    refine this.trans ?_
    show u.1 x / 2 + w.1 x / 2 = 1/2 * u.1 x + 1/2 * w.1 x
    ring
  rw [hI, I_eq a₁ j _ (by
    show Continuous fun x => (1/2:ℝ) * u.1 x + (1/2:ℝ) * w.1 x
    exact (continuous_const.mul hcu).add (continuous_const.mul hcw)) 1]
  have key : ∀ m, (((A a₁) ^ m) ((1/2:ℝ) • u + (1/2:ℝ) • w) : R).1 1 ≤ 1 := by
    intro m
    have e : ((A a₁) ^ m) ((1/2:ℝ) • u + (1/2:ℝ) • w) =
      (1/2:ℝ) • ((A a₁) ^ m) u + (1/2:ℝ) • ((A a₁) ^ m) w := by
      rw [map_add, map_smul, map_smul]
    rw [e]
    show 1/2 * (((A a₁) ^ m) u : R).1 1 + 1/2 * (((A a₁) ^ m) w : R).1 1 ≤ 1
    have b1 := word_bound h1 h2 m k
    have b2 := word_bound h1 h2 m (k+1)
    linarith
  linarith [key j, key (j+1)]

/-- The triangle integral as an iterated convolution. -/
lemma slice {a₂ : ℝ} (h2 : 0 < a₂) (k : ℕ) (v : ℝ) :
    ∫ t in (0:ℝ)..(a₂ * v), g k t = I a₂ k (fun _ => 1) v := by
  unfold I
  have hsub := intervalIntegral.integral_comp_sub_mul (a := 0) (b := v) (g k) h2.ne' (a₂ * v)
  have e : ∀ x, a₂ * g k (a₂ * (v - x)) * 1 = a₂ * g k (a₂ * v - a₂ * x) := fun x => by
    rw [mul_one, mul_sub]
  simp only [e]
  rw [intervalIntegral.integral_const_mul, hsub]
  simp [h2.ne']

lemma tri_eq {a₁ a₂ : ℝ} (h1 : 0 < a₁) (h2 : 0 < a₂) (j k : ℕ) :
    ∫ t in {t : ℝ × ℝ | (0 ≤ t.1 ∧ 0 ≤ t.2) ∧ t.1 / a₁ + t.2 / a₂ < 1}, g j t.1 * g k t.2 =
      I a₁ j (I a₂ k (fun _ => 1)) 1 := by
  set S : Set (ℝ × ℝ) := {t | t.1 / a₁ + t.2 / a₂ < 1} with hS
  have hSm : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  have hset : {t : ℝ × ℝ | (0 ≤ t.1 ∧ 0 ≤ t.2) ∧ t.1 / a₁ + t.2 / a₂ < 1} =
      (Ici 0 ×ˢ Ici 0) ∩ S := by
    ext t; exact ⟨fun h => ⟨⟨h.1.1, h.1.2⟩, h.2⟩, fun h => ⟨⟨h.1.1, h.1.2⟩, h.2⟩⟩
  have hF : IntegrableOn (fun t : ℝ × ℝ => g j t.1 * g k t.2) (Ici 0 ×ˢ Ici 0) := by
    unfold IntegrableOn
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (g_int j).mul_prod (g_int k)
  rw [hset, ← setIntegral_indicator hSm, Measure.volume_eq_prod,
    setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact hF.indicator hSm)]
  have hinner : ∀ x ∈ Ici (0:ℝ), (∫ y in Ici (0:ℝ), S.indicator (fun t : ℝ × ℝ => g j t.1 * g k t.2) (x, y))
      = (Ico 0 a₁).indicator (fun x => g j x * I a₂ k (fun _ => 1) (1 - x / a₁)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have e : ∀ y, S.indicator (fun t : ℝ × ℝ => g j t.1 * g k t.2) (x, y) =
        (Iio (a₂ * (1 - x / a₁))).indicator (fun y => g j x * g k y) y := by
      intro y
      have : (x, y) ∈ S ↔ y ∈ Iio (a₂ * (1 - x / a₁)) := by
        simp only [hS, mem_ofPred_eq, mem_Iio]
        rw [← lt_sub_iff_add_lt', div_lt_iff₀' h2]
      by_cases hy : y ∈ Iio (a₂ * (1 - x / a₁))
      · rw [indicator_of_mem (this.2 hy), indicator_of_mem hy]
      · rw [indicator_of_notMem (fun h => hy (this.1 h)), indicator_of_notMem hy]
    simp only [e]
    rw [setIntegral_indicator measurableSet_Iio, Ici_inter_Iio, integral_const_mul]
    by_cases hxa : x < a₁
    · have hm : x ∈ Ico 0 a₁ := ⟨hx0, hxa⟩
      rw [indicator_of_mem hm, ← slice h2]
      have hp : 0 ≤ a₂ * (1 - x / a₁) := by
        have : x / a₁ ≤ 1 := by rw [div_le_one h1]; exact hxa.le
        exact mul_nonneg h2.le (by linarith)
      rw [intervalIntegral.integral_of_le hp, integral_Ico_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
    · rw [indicator_of_notMem (fun h => hxa h.2)]
      have hp : a₂ * (1 - x / a₁) ≤ 0 := by
        have : 1 ≤ x / a₁ := by rw [le_div_iff₀ h1]; linarith
        exact mul_nonpos_of_nonneg_of_nonpos h2.le (by linarith)
      rw [Ico_eq_empty (by simpa using hp)]; simp
  rw [setIntegral_congr_fun measurableSet_Ici hinner, setIntegral_indicator measurableSet_Ico,
    show Ici (0:ℝ) ∩ Ico 0 a₁ = Ico 0 a₁ from inter_eq_right.2 Ico_subset_Ici_self,
    integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1.le]
  generalize I a₂ k (fun _ => 1) = Φ
  have hsub := intervalIntegral.integral_comp_sub_mul (a := 0) (b := 1)
    (fun x => g j x * Φ (1 - x / a₁)) h1.ne' a₁
  simp only [mul_one, sub_self, mul_zero, sub_zero, smul_eq_mul] at hsub
  have : I a₁ j Φ 1 = a₁ * ∫ x in (0:ℝ)..1, g j (a₁ - a₁ * x) * Φ (1 - (a₁ - a₁ * x) / a₁) := by
    unfold I
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    have e1 : 1 - (a₁ - a₁ * v) / a₁ = v := by field_simp; ring
    simp only [e1, mul_sub a₁, mul_one, mul_assoc]
  rw [this, hsub, mul_inv_cancel_left₀ h1.ne']

theorem K_nonneg (j k : ℕ) (a₁ a₂ : ℝ) (h1 : 0 < a₁) (h2 : 0 < a₂) : 0 ≤ K j k a₁ a₂ := by
  set B : Set (ℝ × ℝ) := {t | (0 ≤ t.1 ∧ 0 ≤ t.2) ∧ t.1 / a₁ + t.2 / a₂ < 1} with hB
  have hBm : MeasurableSet B := by
    have hm : Measurable fun t : ℝ × ℝ => t.1 / a₁ + t.2 / a₂ := by fun_prop
    refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_
    · exact measurableSet_le measurable_const measurable_fst
    · exact measurableSet_le measurable_const measurable_snd
    · exact measurableSet_lt hm measurable_const
  have hF : IntegrableOn (fun t : ℝ × ℝ => g j t.1 * g k t.2) (Ici 0 ×ˢ Ici 0) := by
    unfold IntegrableOn
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (g_int j).mul_prod (g_int k)
  have hK : K j k a₁ a₂ = ∫ t in (Ici 0 ×ˢ Ici 0) \ B, g j t.1 * g k t.2 := by
    unfold K
    have hset : {t : ℝ × ℝ | 0 ≤ t.1 ∧ 0 ≤ t.2 ∧ 1 ≤ t.1 / a₁ + t.2 / a₂} = (Ici 0 ×ˢ Ici 0) \ B := by
      ext t
      simp only [hB, mem_ofPred_eq, Set.mem_sdiff, mem_prod, mem_Ici, not_and, not_lt]
      constructor
      · rintro ⟨p, q, r⟩; exact ⟨⟨p, q⟩, fun _ => r⟩
      · rintro ⟨p, r⟩; exact ⟨p.1, p.2, r p⟩
    rw [hset]
    congr 1
    funext t
    simp only [g]
    rw [show -t.1 - t.2 = -t.1 + -t.2 by ring, Real.exp_add]
    ring
  have hsub : B ⊆ Ici 0 ×ˢ Ici 0 := fun t ht => ⟨ht.1.1, ht.1.2⟩
  rw [hK, setIntegral_sdiff hBm hF hsub, tri_eq h1 h2]
  have htot : ∫ t in (Ici (0:ℝ) ×ˢ Ici (0:ℝ)), g j t.1 * g k t.2 = 1 := by
    rw [Measure.volume_eq_prod, setIntegral_prod_mul, g_total, g_total, mul_one]
  rw [htot]
  linarith [tri_le h1 h2 j k]

end PH
end OMA.Lerner

theorem OMA.solution : type_of% @OMA.S_mo_364908.main :=
  fun j k a₁ a₂ h1 h2 => OMA.Lerner.K_nonneg j k a₁ a₂ h1 h2
