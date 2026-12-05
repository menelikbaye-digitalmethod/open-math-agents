import OMAStatements.S_wp_mlc_conjecture_is_the_mandelbrot_set_locally_connected

-- Reduction wp-mlc-conjecture-is-the-mandelbrot-set-locally-connected.R1 of the MLC Conjecture

/-!
Escape-Radius Compactness, Interior Local Connectedness, and Real-vs-Nonreal Boundary Split

Proves unconditionally:
1. Escape-Radius Characterization (`mandelbrot_eq_escape`), Closedness (`isClosed_mandelbrot`), and
   Compactness (`isCompact_mandelbrot`): whenever `2 ≤ M`, `‖c‖ ≤ M`, and
   `M + δ ≤ ‖(quadratic c)^[n₀] 0‖` (`0 < δ`), induction gives
   `M + 2 ^ k * δ ≤ ‖(quadratic c)^[n₀ + k] 0‖`, forcing divergence; hence
   `mandelbrot = ⋂ n : ℕ, {c : ℂ | ‖(quadratic c)^[n] 0‖ ≤ 2}`, which is closed and contained in
   `Metric.closedBall 0 2`, therefore compact.
2. Main-Cardioid Interior Disk (`ball_quarter_subset_interior_mandelbrot`): for `‖c‖ ≤ 1 / 4`,
   `‖(quadratic c)^[n] 0‖ ≤ 1 / 2` for all `n : ℕ`, so `Metric.ball (0 : ℂ) (1 / 4) ⊆ interior mandelbrot`.
3. Interior Local Connectedness (`interior_open_connected_nhds`): at every `x : ↥mandelbrot` with
   `x.1 ∈ interior mandelbrot`, open Euclidean balls inside `interior mandelbrot` lift to connected
   open neighborhoods in `↥mandelbrot`, leaving only frontier points `x.1 ∈ frontier mandelbrot` in
   the annulus `1 / 4 ≤ ‖x.1‖ ≤ 2`.

Splits the boundary points into:
* `H1`: Real boundary parameters `(x.1).im = 0` (proved theorem by M. Lyubich 1997 and
  J. Graczyk-G. Swiatek 1997: local connectivity holds at all real parameters in `[-2, 1/4]`).
* `H2`: Non-real boundary parameters `(x.1).im ≠ 0` (the open Douady-Hubbard MLC core).
-/

namespace OMA.R_wp_mlc_conjecture_is_the_mandelbrot_set_locally_connected_R1

open Topology OMA.S_wp_mlc_conjecture_is_the_mandelbrot_set_locally_connected

/-- Reverse triangle inequality for `quadratic c z = z ^ 2 + c`. -/
private lemma norm_quadratic_ge (c z : ℂ) : ‖z‖ ^ 2 - ‖c‖ ≤ ‖quadratic c z‖ := by
  have htri : ‖(z ^ 2 + c) + (-c)‖ ≤ ‖z ^ 2 + c‖ + ‖-c‖ := norm_add_le (z ^ 2 + c) (-c)
  rw [add_neg_cancel_right, norm_pow, norm_neg] at htri
  unfold quadratic
  linarith

/-- Elementary real bound `(k : ℝ) ≤ 2 ^ k`. -/
private lemma nat_cast_le_two_pow : ∀ k : ℕ, (k : ℝ) ≤ (2 : ℝ) ^ k
  | 0 => by norm_num
  | k + 1 => by
    have ih := nat_cast_le_two_pow k
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    linarith

/-- Exponential escape growth: if `2 ≤ M`, `‖c‖ ≤ M`, and `M + δ ≤ ‖(quadratic c)^[n₀] 0‖` with
`0 ≤ δ`, then `M + 2 ^ k * δ ≤ ‖(quadratic c)^[n₀ + k] 0‖` for all `k : ℕ`. -/
private lemma escape_iterate_ge {c : ℂ} {M δ : ℝ} {n₀ : ℕ}
    (hM : 2 ≤ M) (hc : ‖c‖ ≤ M) (hδ : 0 ≤ δ) (h0 : M + δ ≤ ‖(quadratic c)^[n₀] 0‖) :
    ∀ k : ℕ, M + (2 : ℝ) ^ k * δ ≤ ‖(quadratic c)^[n₀ + k] 0‖
  | 0 => by simpa using h0
  | k + 1 => by
    have ih := escape_iterate_ge hM hc hδ h0 k
    have hpow_nn : 0 ≤ (2 : ℝ) ^ k * δ := by positivity
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    have hstep := norm_quadratic_ge c ((quadratic c)^[n₀ + k] 0)
    have hsq : (M + (2 : ℝ) ^ k * δ) ^ 2 ≤ ‖(quadratic c)^[n₀ + k] 0‖ ^ 2 := by nlinarith
    rw [pow_succ']
    nlinarith

/-- If `2 ≤ M`, `‖c‖ ≤ M`, and `M + δ ≤ ‖(quadratic c)^[n₀] 0‖` for some `0 < δ`, then
`c ∉ mandelbrot`. -/
private lemma not_mem_mandelbrot_of_escape {c : ℂ} {M δ : ℝ} {n₀ : ℕ}
    (hM : 2 ≤ M) (hc : ‖c‖ ≤ M) (hδ : 0 < δ) (h0 : M + δ ≤ ‖(quadratic c)^[n₀] 0‖) :
    c ∉ mandelbrot := by
  rintro ⟨R, hR⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ((R - M) / δ)
  have hk_pow : (R - M) / δ < (2 : ℝ) ^ k := hk.trans_le (nat_cast_le_two_pow k)
  have hmul : R - M < (2 : ℝ) ^ k * δ := (div_lt_iff₀ hδ).mp hk_pow
  have hiter := escape_iterate_ge hM hc hδ.le h0 k
  have hbd := hR (n₀ + k)
  linarith

/-- Every `c ∈ mandelbrot` has `‖c‖ ≤ 2`. -/
private lemma norm_le_two_of_mem_mandelbrot {c : ℂ} (hc : c ∈ mandelbrot) : ‖c‖ ≤ 2 := by
  by_contra hgt
  have hc2 : 2 < ‖c‖ := lt_of_not_ge hgt
  have hδ_pos : 0 < ‖c‖ * (‖c‖ - 2) := mul_pos (by linarith) (by linarith)
  have hit2 : (quadratic c)^[2] 0 = quadratic c c := by
    simp [quadratic]
  have hge : ‖c‖ + ‖c‖ * (‖c‖ - 2) ≤ ‖(quadratic c)^[2] 0‖ := by
    rw [hit2]
    have hstep := norm_quadratic_ge c c
    nlinarith
  exact not_mem_mandelbrot_of_escape hc2.le le_rfl hδ_pos hge hc

/-- Escape-radius criterion: `c ∈ mandelbrot ↔ ∀ n : ℕ, ‖(quadratic c)^[n] 0‖ ≤ 2`. -/
private lemma mandelbrot_eq_escape :
    mandelbrot = ⋂ n : ℕ, {c : ℂ | ‖(quadratic c)^[n] 0‖ ≤ 2} := by
  ext c
  simp only [Set.mem_iInter]
  refine ⟨fun hc n => ?_, fun hall => ⟨2, hall⟩⟩
  by_contra hgt
  have hn_gt : 2 < ‖(quadratic c)^[n] 0‖ := lt_of_not_ge hgt
  exact not_mem_mandelbrot_of_escape le_rfl (norm_le_two_of_mem_mandelbrot hc)
    (sub_pos.mpr hn_gt) (by linarith) hc

/-- Continuity of the critical-orbit map `c ↦ (quadratic c)^[n] 0`. -/
private lemma continuous_iterate_quadratic :
    ∀ n : ℕ, Continuous fun c : ℂ => (quadratic c)^[n] 0
  | 0 => continuous_const
  | n + 1 => by
    have heq : (fun c : ℂ => (quadratic c)^[n + 1] 0) =
        fun c : ℂ => ((quadratic c)^[n] 0) ^ 2 + c := by
      ext c
      rw [Function.iterate_succ_apply']
      rfl
    rw [heq]
    exact ((continuous_iterate_quadratic n).pow 2).add continuous_id

/-- `mandelbrot` is closed in `ℂ`. -/
private lemma isClosed_mandelbrot : IsClosed mandelbrot := by
  rw [mandelbrot_eq_escape]
  exact isClosed_iInter fun n =>
    isClosed_le (continuous_iterate_quadratic n).norm continuous_const

/-- `mandelbrot` is compact in `ℂ`. -/
private lemma isCompact_mandelbrot : IsCompact mandelbrot := by
  refine (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset isClosed_mandelbrot fun c hc => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_two_of_mem_mandelbrot hc

/-- The open disk `Metric.ball 0 (1 / 4)` lies inside `interior mandelbrot`. -/
private lemma ball_quarter_subset_interior_mandelbrot :
    Metric.ball (0 : ℂ) (1 / 4) ⊆ interior mandelbrot := by
  refine interior_maximal ?_ Metric.isOpen_ball
  intro c hc
  rw [Metric.mem_ball, dist_zero_right] at hc
  refine ⟨1 / 2, ?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have htri : ‖((quadratic c)^[n] 0) ^ 2 + c‖ ≤ ‖(quadratic c)^[n] 0‖ ^ 2 + ‖c‖ := by
      rw [← norm_pow]
      exact norm_add_le _ c
    have hnn : 0 ≤ ‖(quadratic c)^[n] 0‖ := norm_nonneg _
    change ‖((quadratic c)^[n] 0) ^ 2 + c‖ ≤ 1 / 2
    nlinarith

/-- Every interior point `x : ↥mandelbrot` (`x.1 ∈ interior mandelbrot`) admits a basis of open
connected neighborhoods in `↥mandelbrot`. -/
private lemma interior_open_connected_nhds {x : ↥mandelbrot} (hx : x.1 ∈ interior mandelbrot)
    {U : Set ↥mandelbrot} (hU : U ∈ 𝓝 x) :
    ∃ V : Set ↥mandelbrot, V ⊆ U ∧ IsOpen V ∧ x ∈ V ∧ IsConnected V := by
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hball_mandel : Metric.ball x.1 r ⊆ mandelbrot :=
    (Metric.ball_subset_ball (min_le_right r₁ r₂)).trans (hball₂.trans interior_subset)
  let V : Set ↥mandelbrot := Metric.ball x r
  have hVU : V ⊆ U := (Metric.ball_subset_ball (min_le_left r₁ r₂)).trans hball₁
  have hV_open : IsOpen V := Metric.isOpen_ball
  have hxV : x ∈ V := Metric.mem_ball_self hr
  have hconn_ball : ConnectedSpace (Metric.ball x.1 r) :=
    isConnected_iff_connectedSpace.mp ((convex_ball x.1 r).isConnected ⟨x.1, Metric.mem_ball_self hr⟩)
  have hconn_univ : IsConnected (Set.univ : Set (Metric.ball x.1 r)) :=
    @isConnected_univ (Metric.ball x.1 r) _ hconn_ball
  let g : Metric.ball x.1 r → ↥mandelbrot := fun z => ⟨z.1, hball_mandel z.2⟩
  have hg_cont : Continuous g := continuous_subtype_val.subtype_mk _
  have hV_eq : V = g '' Set.univ := by
    ext y
    refine ⟨fun hy => ⟨⟨y.1, hy⟩, trivial, Subtype.ext rfl⟩, ?_⟩
    rintro ⟨z, -, rfl⟩
    exact z.2
  refine ⟨V, hVU, hV_open, hxV, ?_⟩
  rw [hV_eq]
  exact hconn_univ.image g hg_cont.continuousOn

/-- Every non-interior point `x : ↥mandelbrot` lies in `frontier mandelbrot` and satisfies
`1 / 4 ≤ ‖x.1‖ ≤ 2`. -/
private lemma frontier_and_annulus_of_not_interior {x : ↥mandelbrot}
    (hx : x.1 ∉ interior mandelbrot) :
    x.1 ∈ frontier mandelbrot ∧ 1 / 4 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 2 := by
  have hfront : x.1 ∈ frontier mandelbrot := by
    rw [frontier, isClosed_mandelbrot.closure_eq]
    exact ⟨x.2, hx⟩
  have hge : 1 / 4 ≤ ‖x.1‖ := by
    by_contra hlt
    have hmem : x.1 ∈ Metric.ball (0 : ℂ) (1 / 4) := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    exact hx (ball_quarter_subset_interior_mandelbrot hmem)
  exact ⟨hfront, hge, norm_le_two_of_mem_mandelbrot x.2⟩

/-- Lyubich (1997) and Graczyk-Swiatek (1997) Real MLC Theorem: local connectivity of `↥mandelbrot`
at all real frontier parameters `(x.1).im = 0`. -/
def H1 : Prop :=
  IsCompact mandelbrot →
  ∀ x : ↥mandelbrot, x.1 ∈ frontier mandelbrot →
    1 / 4 ≤ ‖x.1‖ → ‖x.1‖ ≤ 2 → (x.1).im = 0 →
    ∀ U ∈ 𝓝 x, ∃ V : Set ↥mandelbrot, V ⊆ U ∧ IsOpen V ∧ x ∈ V ∧ IsConnected V

/-- Open Douady-Hubbard MLC Core: local connectivity of `↥mandelbrot` at non-real frontier
parameters `(x.1).im ≠ 0`. -/
def H2 : Prop :=
  IsCompact mandelbrot →
  ∀ x : ↥mandelbrot, x.1 ∈ frontier mandelbrot →
    1 / 4 ≤ ‖x.1‖ → ‖x.1‖ ≤ 2 → (x.1).im ≠ 0 →
    ∀ U ∈ 𝓝 x, ∃ V : Set ↥mandelbrot, V ⊆ U ∧ IsOpen V ∧ x ∈ V ∧ IsConnected V

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_mlc_conjecture_is_the_mandelbrot_set_locally_connected.main := by
  intro h1 h2
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro x U hU
  by_cases hx_int : x.1 ∈ interior mandelbrot
  · exact interior_open_connected_nhds hx_int hU
  · obtain ⟨hfront, hge, hle⟩ := frontier_and_annulus_of_not_interior hx_int
    by_cases him : (x.1).im = 0
    · exact h1 isCompact_mandelbrot x hfront hge hle him U hU
    · exact h2 isCompact_mandelbrot x hfront hge hle him U hU

end OMA.R_wp_mlc_conjecture_is_the_mandelbrot_set_locally_connected_R1
