import OMAStatements.S_mo_325928

-- Problem: Every metrically Ramsey ultrafilter on the naturals is Ramsey
-- Upstream: statements/mo-325928.lean (declaration OMA.S_mo_325928.main)
-- Credit: @oddscope11


open Filter Topology

namespace OMA.K325928

open OMA.S_mo_325928

abbrev Z := ℤ_[3]

/-- `z = 3^n (e + 3q)` -/
def H (z : Z) (n : ℕ) (e : ℤ) : Prop := ∃ q : Z, z = 3 ^ n * ((e : Z) + 3 * q)

theorem three_not_dvd {e : ℤ} (he : e = 1 ∨ e = -1) : ¬ ∃ q : Z, (e : Z) = 3 * q := by
  rintro ⟨q, hq⟩
  have h3 : ‖(3 : Z)‖ < 1 := by
    have := PadicInt.norm_p (p := 3)
    have h : ((3 : ℕ) : Z) = 3 := by norm_num
    rw [h] at this
    rw [this]; norm_num
  have h1 : ‖(e : Z)‖ = 1 := by
    rcases he with rfl | rfl <;> simp
  rw [hq, norm_mul] at h1
  have h2 : ‖q‖ ≤ 1 := PadicInt.norm_le_one q
  nlinarith [norm_nonneg q, norm_nonneg (3 : Z)]

theorem three_ne : (3 : Z) ≠ 0 := by
  have : ((3 : ℕ) : Z) ≠ 0 := by exact_mod_cast (by norm_num : (3:ℕ) ≠ 0)
  exact_mod_cast this

theorem pow_ne (n : ℕ) : (3 : Z) ^ n ≠ 0 := pow_ne_zero n three_ne

theorem H_not_dvd {z : Z} {n : ℕ} {e : ℤ} (he : e = 1 ∨ e = -1) (h : H z n e) : ¬ (3 : Z) ^ (n + 1) ∣ z := by
  rintro ⟨k, hk⟩
  obtain ⟨q, hq⟩ := h
  rw [hq, pow_succ, mul_assoc] at hk
  have := mul_left_cancel₀ (pow_ne n) hk
  exact three_not_dvd he ⟨k - q, by linear_combination this⟩

theorem H_le {z : Z} {n m : ℕ} {e d : ℤ} (he : e = 1 ∨ e = -1) (h : H z n e) (h' : H z m d) : m ≤ n := by
  by_contra hcon
  push Not at hcon
  obtain ⟨q, hq⟩ := h'
  exact H_not_dvd he h ((pow_dvd_pow 3 hcon).trans ⟨_, hq⟩)

theorem H_unique {z : Z} {n m : ℕ} {e d : ℤ} (he : e = 1 ∨ e = -1) (hd : d = 1 ∨ d = -1)
    (h : H z n e) (h' : H z m d) : n = m ∧ e = d := by
  have hnm : n = m := le_antisymm (H_le hd h' h) (H_le he h h')
  refine ⟨hnm, ?_⟩
  subst hnm
  obtain ⟨q, hq⟩ := h
  obtain ⟨q', hq'⟩ := h'
  rw [hq] at hq'
  have := mul_left_cancel₀ (pow_ne n) hq'
  rcases he with rfl | rfl <;> rcases hd with rfl | rfl
  · rfl
  · exfalso
    refine three_not_dvd (e := -1) (Or.inr rfl) ⟨q' - q - 1, ?_⟩
    push_cast at this ⊢
    linear_combination this
  · exfalso
    refine three_not_dvd (e := 1) (Or.inl rfl) ⟨1 + q' - q, ?_⟩
    push_cast at this ⊢
    linear_combination this
  · rfl

theorem H_exists {z : Z} (hz : z ≠ 0) : ∃ (n : ℕ) (e : ℤ), (e = 1 ∨ e = -1) ∧ H z n e := by
  have hu := PadicInt.unitCoeff_spec hz
  set u := PadicInt.unitCoeff hz
  have hmod : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∃ q : Z, (u : Z) = (e : Z) + 3 * q := by
    have hker : ∀ w : Z, PadicInt.toZMod (p := 3) w = 0 → ∃ q : Z, w = 3 * q := by
      intro w hw
      have h1 : w ∈ RingHom.ker (PadicInt.toZMod (p := 3)) := hw
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h1
      obtain ⟨q, hq⟩ := h1
      exact ⟨q, by rw [hq]; norm_num⟩
    have hcase : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = -1 := by decide
    rcases hcase (PadicInt.toZMod (p := 3) (u : Z)) with h | h | h
    · exfalso
      have : IsUnit (PadicInt.toZMod (p := 3) (u : Z)) := u.isUnit.map _
      rw [h] at this
      exact not_isUnit_zero this
    · obtain ⟨q, hq⟩ := hker ((u : Z) - 1) (by rw [map_sub, h, map_one, sub_self])
      exact ⟨1, Or.inl rfl, q, by push_cast; linear_combination hq⟩
    · obtain ⟨q, hq⟩ := hker ((u : Z) + 1) (by rw [map_add, h, map_one, neg_add_cancel])
      exact ⟨-1, Or.inr rfl, q, by push_cast; linear_combination hq⟩
  obtain ⟨e, he, q, hq⟩ := hmod
  refine ⟨z.valuation, e, he, q, ?_⟩
  rw [← hq, mul_comm]
  have h3 : ((3 : ℕ) : Z) = 3 := by norm_num
  rw [h3] at hu
  exact hu

/-- the limit of the ultrafilter in the 3-adic integers -/
theorem exists_limit (U : Ultrafilter ℕ) : ∃ α : Z, ∀ m : ℕ, ∀ᶠ y : ℕ in U.toFilter, (3 : Z) ^ m ∣ (y : Z) - α := by
  let α : Z := (U.map (fun y : ℕ => (y : Z))).lim
  have hα : ((U.map (fun y : ℕ => (y : Z))) : Filter Z) ≤ 𝓝 α := Ultrafilter.le_nhds_lim _
  refine ⟨α, fun m => ?_⟩
  have hball : Metric.closedBall α ((3:ℝ) ^ (-(m:ℤ))) ∈ 𝓝 α := Metric.closedBall_mem_nhds _ (by positivity)
  have := hα hball
  rw [Ultrafilter.coe_map] at this
  have h2 : ∀ᶠ y : ℕ in U.toFilter, (y : Z) ∈ Metric.closedBall α ((3:ℝ) ^ (-(m:ℤ))) := this
  filter_upwards [h2] with y hy
  rw [mem_closedBall_iff_norm] at hy
  have h3 : ‖(y : Z) - α‖ ≤ ((3:ℕ):ℝ) ^ (-(m:ℤ)) := by exact_mod_cast hy
  have h4 := (PadicInt.norm_le_pow_iff_mem_span_pow _ m).1 h3
  rw [Ideal.mem_span_singleton] at h4
  exact_mod_cast h4

theorem dist_cast {x y : ℕ} (h : x < y) (α : Z) : ((Nat.dist x y : ℕ) : Z) = ((y : Z) - α) - ((x : Z) - α) := by
  rw [Nat.dist_eq_sub_of_le h.le, Nat.cast_sub h.le]; ring

/-- far pairs: `n < m` -/
theorem H_far {a b : Z} {n : ℕ} {e : ℤ} (h : H a n e) (hb : (3 : Z) ^ (n + 1) ∣ b) : H (b - a) n (-e) := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨k, hk⟩ := hb
  refine ⟨k - q, ?_⟩
  rw [hq, hk]; push_cast; ring

theorem H_far' {a b : Z} {n : ℕ} {e : ℤ} (h : H b n e) (ha : (3 : Z) ^ (n + 1) ∣ a) : H (b - a) n e := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨k, hk⟩ := ha
  refine ⟨q - k, ?_⟩
  rw [hq, hk]; ring

theorem H_dvd {z : Z} {n m : ℕ} {e : ℤ} (h : H z n e) (hm : m ≤ n) : (3 : Z) ^ m ∣ z := by
  obtain ⟨q, hq⟩ := h
  exact (pow_dvd_pow 3 hm).trans ⟨_, hq⟩

theorem final : type_of% @OMA.S_mo_325928.main := by
  classical
  intro U hU hdist c hc
  obtain ⟨α, hα⟩ := exists_limit U
  have hUne : ∀ a : ℕ, ∀ᶠ x : ℕ in U.toFilter, a < x := fun a =>
    hU (by rw [Nat.cofinite_eq_atTop]; exact Ioi_mem_atTop a)
  have hne : ∀ᶠ x : ℕ in U.toFilter, (x : Z) - α ≠ 0 := by
    by_cases h : ∃ a : ℕ, (a : Z) = α
    · obtain ⟨a, ha⟩ := h
      filter_upwards [hUne a] with x hx hzero
      have : (x : Z) = (a : Z) := by rw [ha]; linear_combination hzero
      have : x = a := by exact_mod_cast this
      omega
    · push Not at h
      exact Eventually.of_forall fun x hx => h x (by linear_combination hx)
  -- valuation data
  have hdata : ∃ (n : ℕ → ℕ) (e : ℕ → ℤ), ∀ x : ℕ, (x : Z) - α ≠ 0 → (e x = 1 ∨ e x = -1) ∧ H ((x : Z) - α) (n x) (e x) := by
    have : ∀ x : ℕ, ∃ p : ℕ × ℤ, (x : Z) - α ≠ 0 → (p.2 = 1 ∨ p.2 = -1) ∧ H ((x : Z) - α) p.1 p.2 := by
      intro x
      by_cases hx : (x : Z) - α = 0
      · exact ⟨(0, 0), fun h => absurd hx h⟩
      · obtain ⟨n, e, he, hH⟩ := H_exists hx
        exact ⟨(n, e), fun _ => ⟨he, hH⟩⟩
    choose p hp using this
    exact ⟨fun x => (p x).1, fun x => (p x).2, hp⟩
  obtain ⟨n, e, hne'⟩ := hdata
  -- a set with constant lowest digit
  obtain ⟨E, hE, S0, hS0, hS0d⟩ : ∃ E : ℤ, (E = 1 ∨ E = -1) ∧ ∃ S0 ∈ U.toFilter,
      ∀ x ∈ S0, H ((x : Z) - α) (n x) E := by
    have hor : ∀ᶠ x in U.toFilter, e x = 1 ∨ e x = -1 := hne.mono fun x hx => (hne' x hx).1
    rcases Ultrafilter.eventually_or.1 hor with h | h
    · refine ⟨1, Or.inl rfl, {x | H ((x : Z) - α) (n x) 1}, ?_, fun x hx => hx⟩
      filter_upwards [h, hne] with x hx hx'
      have := (hne' x hx').2
      rwa [hx] at this
    · refine ⟨-1, Or.inr rfl, {x | H ((x : Z) - α) (n x) (-1)}, ?_, fun x hx => hx⟩
      filter_upwards [h, hne] with x hx hx'
      have := (hne' x hx').2
      rwa [hx] at this
  have hE' : -E = 1 ∨ -E = -1 := by rcases hE with rfl | rfl <;> simp
  have hEne : E ≠ -E := by rcases hE with rfl | rfl <;> norm_num
  have hfar : ∀ x : ℕ, ∀ᶠ y : ℕ in U.toFilter, (3 : Z) ^ (n x + 1) ∣ (y : Z) - α := fun x => hα _
  -- first colouring
  obtain ⟨S1', hS1', b1, hb1⟩ := hdist fun d => decide (∃ m, H (d : Z) m (-E))
  let S1 := S0 ∩ S1'
  have hS1 : S1 ∈ U.toFilter := inter_mem hS0 hS1'
  have hb1t : b1 = true := by
    obtain ⟨x, hx⟩ := U.nonempty_of_mem hS1
    obtain ⟨y, ⟨hy, hy1⟩, hy2⟩ := U.nonempty_of_mem (inter_mem (inter_mem hS1 (hUne x)) (hfar x))
    have h1 := hb1 x hx.2 y hy.2 (ne_of_lt hy1)
    rw [← h1, decide_eq_true_eq, dist_cast hy1 α]
    exact ⟨n x, H_far (hS0d x hx.1) hy2⟩
  have hmono : ∀ x ∈ S1, ∀ y ∈ S1, x < y → n x ≤ n y := by
    intro x hx y hy hxy
    by_contra hcon
    push Not at hcon
    have h1 := hb1 x hx.2 y hy.2 (ne_of_lt hxy)
    rw [hb1t, decide_eq_true_eq, dist_cast hxy α] at h1
    obtain ⟨m, hm⟩ := h1
    have h2 := H_far' (hS0d y hy.1) (H_dvd (hS0d x hx.1) hcon)
    exact hEne (H_unique hE hE' h2 hm).2
  -- second colouring
  obtain ⟨S2', hS2', b2, hb2⟩ := hdist fun d => decide (∃ x ∈ S1, ∃ y ∈ S1, 2 * x < y ∧
    (3 : Z) ^ (n x + 1) ∣ (y : Z) - α ∧ y = x + d)
  let S2 := S1 ∩ S2'
  have hS2 : S2 ∈ U.toFilter := inter_mem hS1 hS2'
  have hb2t : b2 = true := by
    obtain ⟨x, hx⟩ := U.nonempty_of_mem hS2
    obtain ⟨y, ⟨hy, hy1⟩, hy2⟩ := U.nonempty_of_mem (inter_mem (inter_mem hS2 (hUne (2 * x))) (hfar x))
    have hy1' : 2 * x < y := hy1
    have hxy : x < y := by omega
    have h1 := hb2 x hx.2 y hy.2 (ne_of_lt hxy)
    rw [← h1, decide_eq_true_eq]
    refine ⟨x, hx.1, y, hy.1, hy1', hy2, ?_⟩
    rw [Nat.dist_eq_sub_of_le hxy.le]; omega
  have hstrict : ∀ x ∈ S2, ∀ y ∈ S2, x < y → n x < n y := by
    intro x hx y hy hxy
    by_contra hcon
    have heq : n x = n y := le_antisymm (hmono x hx.1 y hy.1 hxy) (not_lt.1 hcon)
    have h1 := hb2 x hx.2 y hy.2 (ne_of_lt hxy)
    rw [hb2t, decide_eq_true_eq] at h1
    obtain ⟨x', hx', y', hy', h2, h3, h4⟩ := h1
    rw [Nat.dist_eq_sub_of_le hxy.le] at h4
    -- valuation of the distance, computed with `x', y'`
    have hx'y' : x' < y' := by omega
    have hd1 : H (((y' : Z) - α) - ((x' : Z) - α)) (n x') (-E) := H_far (hS0d x' hx'.1) h3
    have hcast : ((y' : Z) - α) - ((x' : Z) - α) = ((y : Z) - α) - ((x : Z) - α) := by
      have : y' + x = y + x' := by omega
      have : (y' : Z) + x = y + x' := by exact_mod_cast this
      linear_combination this
    have hdvd : (3 : Z) ^ (n x + 1) ∣ ((y : Z) - α) - ((x : Z) - α) := by
      obtain ⟨q, hq⟩ := hS0d x hx.1.1
      obtain ⟨q', hq'⟩ := hS0d y hy.1.1
      rw [← heq] at hq'
      exact ⟨q' - q, by rw [hq, hq']; ring⟩
    have hlt : n x < n x' := by
      by_contra hc
      push Not at hc
      refine H_not_dvd hE' hd1 ?_
      rw [hcast]
      exact (pow_dvd_pow 3 (by omega)).trans hdvd
    have hxx' : x < x' := by
      by_contra hc
      push Not at hc
      rcases eq_or_lt_of_le hc with h | h
      · rw [h] at hlt; omega
      · have := hmono x' hx' x hx.1 h
        omega
    have hx'y : x' < y := by omega
    have := hmono x' hx' y hy.1 hx'y
    omega
  -- third colouring
  let χ : ℕ → Bool := fun d => if h : ∃ x ∈ S2, H (d : Z) (n x) (-E) then c h.choose (h.choose + d) else false
  obtain ⟨S3, hS3, b, hb⟩ := hdist χ
  have hdec : ∀ x ∈ S2, ∀ y ∈ S2, x < y → χ (Nat.dist x y) = c x y := by
    intro x hx y hy hxy
    have hH : H ((Nat.dist x y : ℕ) : Z) (n x) (-E) := by
      rw [dist_cast hxy α]
      exact H_far (hS0d x hx.1.1) (H_dvd (hS0d y hy.1.1) (hstrict x hx y hy hxy))
    have hex : ∃ x' ∈ S2, H ((Nat.dist x y : ℕ) : Z) (n x') (-E) := ⟨x, hx, hH⟩
    have hsp := hex.choose_spec
    have hn : n hex.choose = n x := (H_unique hE' hE' hsp.2 hH).1
    have hx0 : hex.choose = x := by
      rcases lt_trichotomy hex.choose x with h | h | h
      · have := hstrict _ hsp.1 x hx h; omega
      · exact h
      · have := hstrict x hx _ hsp.1 h; omega
    show (if h : ∃ x' ∈ S2, H ((Nat.dist x y : ℕ) : Z) (n x') (-E) then c h.choose (h.choose + Nat.dist x y) else false) = c x y
    rw [dif_pos hex, hx0]
    congr 1
    rw [Nat.dist_eq_sub_of_le hxy.le]; omega
  refine ⟨S2 ∩ S3, inter_mem hS2 hS3, b, fun x hx y hy hxy => ?_⟩
  rcases lt_or_gt_of_ne hxy with h | h
  · rw [← hdec x hx.1 y hy.1 h]
    exact hb x hx.2 y hy.2 hxy
  · rw [hc, ← hdec y hy.1 x hx.1 h]
    exact hb y hy.2 x hx.2 hxy.symm

end OMA.K325928

theorem OMA.solution : type_of% @OMA.S_mo_325928.main := OMA.K325928.final
