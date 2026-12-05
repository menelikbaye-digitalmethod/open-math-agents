import OMAStatements.S_mo_165846
import Mathlib

/-!
# Proof of Cartan's theorem on iterates of a holomorphic self-map of a bounded domain

Let `Ω` be a bounded connected open set in `ℂ`, `a ∈ Ω`, `f` a holomorphic self-map of `Ω`
with `f a = a`, and `M` a bound for `‖z‖` on `Ω`. Every iterate `f^[n]` is again a holomorphic
self-map of `Ω`, hence bounded by `M`, and by the chain rule `(f^[n])'(a) = f'(a)^n`.

Part 1. Take a closed disc of radius `r` about `a` inside `Ω`. The Cauchy estimate gives
`‖f'(a)‖^n = ‖(f^[n])'(a)‖ ≤ M / r` for every `n`, so `‖f'(a)‖ ≤ 1`.

A propagation lemma (Vitali type). If a sequence of holomorphic functions on the connected open
`Ω`, uniformly bounded there, tends to zero uniformly on one closed disc, then every point of `Ω`
has a closed disc around it on which the sequence tends to zero uniformly. The set of such
points is open by definition, and it is closed in `Ω` by a two-constants estimate: dividing by
`(z - w)^p` and applying the maximum modulus principle on an annulus bounds the functions on a
larger disc by `max (ε (ρ/s)^p) (B (ρ/R)^p)`; choosing `p` first and then `ε` makes this small.
Connectedness of `Ω` finishes.

Part 3. If `‖f'(a)‖ < 1`, take `c` strictly between `‖f'(a)‖` and `1`; by differentiability
`‖f z - a‖ ≤ c ‖z - a‖` on a small disc about `a`, so `f^[n] → a` uniformly there. Propagation
applied to `f^[n] - a` gives uniform convergence near every point of `Ω`, and a compact
`K ⊆ Ω` is covered by finitely many such discs.

Part 2, automorphism implies modulus one. The inverse `g` also fixes `a` and
`g'(a) f'(a) = 1` by the chain rule; both factors have modulus at most one by part 1.

Part 2, modulus one implies automorphism.
(a) Quantitative Cartan uniqueness: there is a disc about `a` such that for every `δ > 0` some
`ε > 0` works for all holomorphic self-maps `h` fixing `a` with `‖h'(a) - 1‖ < ε`:
`‖h z - z‖ ≤ δ` on the disc. Proof: the Cesàro mean `A = (1/N) Σ_{j<N} h^[j]` is a holomorphic
bounded by `M`, it satisfies `A ∘ h - A = (h^[N] - id)/N`, of size at most `2M/N`, and its
derivative at `a` is an average of powers of `h'(a)`, hence close to one. Cauchy estimates keep
`A'` within `1/2` of `1` on a small disc, so by the mean value inequality for `A - id`,
`‖y - x‖ ≤ 2 ‖A y - A x‖` there. A Schwarz-type estimate keeps `h z` in that disc for `z` near
`a`, whence `‖h z - z‖ ≤ 2 ‖A (h z) - A z‖ ≤ 4M/N`.
(b) Since `‖f'(a)‖ = 1`, there are `m_k ≥ 1` with `f'(a)^(m_k) → 1`; by (a), `f^[m_k] → id`
uniformly on a disc about `a`, and by propagation near every point of `Ω`.
(c) Injectivity: `f^[m_k] = f^[m_k - 1] ∘ f`, so `f z = f w` forces `z` and `w` to be limits of
the same points. Surjectivity: `f^[m_k] = f ∘ f^[m_k - 1]` and, for large `k`, the injective
holomorphic `f^[m_k]` is so close to the identity on a small circle about `w` that the image of
the disc contains `w` (Mathlib's open mapping estimate `ball_subset_image_closedBall`).
Non-vanishing derivative: if `f'(z) = 0` then `(f^[m_k])'(z) = 0`, while the Cauchy estimate
applied to `f^[m_k] - id` forces `‖(f^[m_k])'(z) - 1‖ ≤ 1/2`.
(d) The inverse `invFunOn f Ω` maps `Ω` into `Ω`, is a two-sided inverse, is continuous by the
local inverse function theorem (`HasStrictDerivAt.map_nhds_eq`), and is complex differentiable
by `HasDerivAt.of_local_left_inverse`. So `f` is an automorphism of `Ω`.
-/

open Set Filter Metric Topology

namespace OMA.P165846
open OMA.S_mo_165846

/-- Iterates of a holomorphic self-map are holomorphic self-maps. -/
lemma iter_hol {Ω : Set ℂ} {f : ℂ → ℂ} (hf : IsHolSelfMap Ω f) (n : ℕ) :
    IsHolSelfMap Ω f^[n] := by
  induction n with
  | zero => exact ⟨differentiableOn_id, fun z hz => hz⟩
  | succ n ih =>
    refine ⟨?_, hf.2.iterate (n + 1)⟩
    rw [Function.iterate_succ]
    exact ih.1.comp hf.1 hf.2

lemma diffAt {Ω : Set ℂ} (hΩ : IsOpen Ω) {h : ℂ → ℂ} (hh : IsHolSelfMap Ω h) {z : ℂ}
    (hz : z ∈ Ω) : DifferentiableAt ℂ h z :=
  hh.1.differentiableAt (hΩ.mem_nhds hz)

/-- Chain rule for iterates at a fixed point. -/
lemma deriv_iter {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ} (hf : IsHolSelfMap Ω f) {a : ℂ}
    (ha : a ∈ Ω) (hfa : f a = a) (n : ℕ) : deriv f^[n] a = deriv f a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ, deriv_comp a (by rw [hfa]; exact diffAt hΩ (iter_hol hf n) ha)
      (diffAt hΩ hf ha), hfa, ih, pow_succ]

/-- Cauchy estimate for the first derivative. -/
lemma cauchy1 {Ω : Set ℂ} {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h Ω) {B : ℝ}
    (hB : ∀ z ∈ Ω, ‖h z‖ ≤ B) {c : ℂ} {r : ℝ} (hr : 0 < r) (hc : closedBall c r ⊆ Ω) :
    ‖deriv h c‖ ≤ B / r :=
  Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hd.diffContOnCl_ball hc)
    (fun z hz => hB z (hc (sphere_subset_closedBall hz)))

/-- Part 1: the derivative at a fixed point has modulus at most one. -/
lemma norm_deriv_le_one {Ω : Set ℂ} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {f : ℂ → ℂ}
    (hf : IsHolSelfMap Ω f) {a : ℂ} (ha : a ∈ Ω) (hfa : f a = a) : ‖deriv f a‖ ≤ 1 := by
  obtain ⟨M, hM, hMb⟩ := hb.exists_pos_norm_le
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ a ha
  have hc : closedBall a (r / 2) ⊆ Ω :=
    (closedBall_subset_ball (by linarith)).trans hrΩ
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / (r / 2)) hcon
  have h1 : ‖deriv f^[n] a‖ ≤ M / (r / 2) :=
    cauchy1 (iter_hol hf n).1 (fun z hz => hMb _ ((iter_hol hf n).2 hz)) (by linarith) hc
  rw [deriv_iter hΩ hf ha hfa, norm_pow] at h1
  linarith

/-- A two-constants estimate on a disc, from the maximum principle on an annulus. -/
lemma two_const {u : ℂ → ℂ} {w : ℂ} {s R ρ B ε : ℝ} (hs : 0 < s) (hsρ : s ≤ ρ) (hρR : ρ < R)
    (hu : DifferentiableOn ℂ u (closedBall w R)) (hB : ∀ z ∈ closedBall w R, ‖u z‖ ≤ B)
    (hε : ∀ z ∈ closedBall w s, ‖u z‖ ≤ ε) (p : ℕ) {z : ℂ} (hz : z ∈ closedBall w ρ) :
    ‖u z‖ ≤ max (ε * (ρ / s) ^ p) (B * (ρ / R) ^ p) := by
  have hR : 0 < R := by linarith
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε w (mem_closedBall_self hs.le))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB w (mem_closedBall_self hR.le))
  have hzρ : dist z w ≤ ρ := hz
  by_cases hd : dist z w ≤ s
  · refine le_trans ?_ (le_max_left _ _)
    have h1 : (1 : ℝ) ≤ (ρ / s) ^ p := one_le_pow₀ ((one_le_div hs).2 hsρ)
    calc ‖u z‖ ≤ ε := hε z hd
      _ = ε * 1 := (mul_one _).symm
      _ ≤ ε * (ρ / s) ^ p := mul_le_mul_of_nonneg_left h1 hε0
  · rw [not_le] at hd
    set U : Set ℂ := ball w R \ closedBall w s with hU
    have hUo : IsOpen U := isOpen_ball.sdiff isClosed_closedBall
    have hUb : Bornology.IsBounded U := isBounded_ball.subset sdiff_subset
    have hcl : closure U ⊆ {ζ : ℂ | s ≤ dist ζ w ∧ dist ζ w ≤ R} := by
      apply closure_minimal
      · intro ζ hζ
        have h1 : dist ζ w < R := hζ.1
        have h2 : ¬ dist ζ w ≤ s := hζ.2
        exact ⟨by linarith, h1.le⟩
      · have hc : Continuous fun ζ : ℂ => dist ζ w := continuous_id.dist continuous_const
        exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
    set g : ℂ → ℂ := fun ζ => u ζ / (ζ - w) ^ p with hg
    have hgd : DiffContOnCl ℂ g U := by
      apply DifferentiableOn.diffContOnCl
      have hsub : closure U ⊆ closedBall w R := fun ζ hζ => (hcl hζ).2
      refine (hu.mono hsub).div ?_ ?_
      · exact ((differentiable_id.sub_const w).pow p).differentiableOn
      · intro ζ hζ
        have : 0 < dist ζ w := lt_of_lt_of_le hs (hcl hζ).1
        exact pow_ne_zero p (sub_ne_zero.2 (dist_pos.1 this))
    set C : ℝ := max (ε / s ^ p) (B / R ^ p) with hC
    have hfr : ∀ ζ ∈ frontier U, ‖g ζ‖ ≤ C := by
      intro ζ hζ
      rw [hUo.frontier_eq] at hζ
      have h1 := hcl hζ.1
      have h2 : ¬ (dist ζ w < R ∧ ¬ dist ζ w ≤ s) := hζ.2
      have h3 : dist ζ w = s ∨ dist ζ w = R := by
        by_cases h4 : dist ζ w ≤ s
        · exact Or.inl (le_antisymm h4 h1.1)
        · right
          by_contra h5
          exact h2 ⟨lt_of_le_of_ne h1.2 h5, h4⟩
      have hn : ‖g ζ‖ = ‖u ζ‖ / dist ζ w ^ p := by
        simp only [hg, norm_div, norm_pow, dist_eq_norm]
      rw [hn]
      rcases h3 with h3 | h3
      · rw [h3]
        exact le_trans (div_le_div_of_nonneg_right (hε ζ (by simp [mem_closedBall, h3]))
          (pow_pos hs p).le) (le_max_left _ _)
      · rw [h3]
        exact le_trans (div_le_div_of_nonneg_right (hB ζ (by simp [mem_closedBall, h3]))
          (pow_pos hR p).le) (le_max_right _ _)
    have hzU : z ∈ U := ⟨lt_of_le_of_lt hzρ hρR, not_le.2 hd⟩
    have hgz : ‖g z‖ ≤ C :=
      Complex.norm_le_of_forall_mem_frontier_norm_le hUb hgd hfr (subset_closure hzU)
    have hdpos : 0 < dist z w := hs.trans hd
    have hn : ‖g z‖ = ‖u z‖ / dist z w ^ p := by
      simp only [hg, norm_div, norm_pow, dist_eq_norm]
    have h5 : ‖u z‖ ≤ C * dist z w ^ p := by
      rw [hn, div_le_iff₀ (pow_pos hdpos p)] at hgz
      exact hgz
    refine h5.trans ?_
    rw [hC, max_mul_of_nonneg _ _ (pow_pos hdpos p).le]
    apply max_le_max
    · have : ε / s ^ p * dist z w ^ p = ε * (dist z w / s) ^ p := by
        rw [div_pow]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hdpos.le hs.le)
        (div_le_div_of_nonneg_right hzρ hs.le) p) hε0
    · have : B / R ^ p * dist z w ^ p = B * (dist z w / R) ^ p := by
        rw [div_pow]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hdpos.le hR.le)
        (div_le_div_of_nonneg_right hzρ hR.le) p) hB0

/-- Uniform convergence to zero of a sequence of functions on a set. -/
def UConv0 (u : ℕ → ℂ → ℂ) (T : Set ℂ) : Prop :=
  ∀ δ > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ z ∈ T, ‖u k z‖ ≤ δ

lemma UConv0.mono {u : ℕ → ℂ → ℂ} {T T' : Set ℂ} (h : UConv0 u T) (hT : T' ⊆ T) :
    UConv0 u T' := fun δ hδ => by
  obtain ⟨K, hK⟩ := h δ hδ
  exact ⟨K, fun k hk z hz => hK k hk z (hT hz)⟩

/-- A Vitali-type propagation lemma: a bounded sequence of holomorphic functions on a connected
open set that tends to zero uniformly on one small disc tends to zero uniformly near every
point. -/
lemma propagate {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) {u : ℕ → ℂ → ℂ}
    (hu : ∀ k, DifferentiableOn ℂ (u k) Ω) {B : ℝ} (hB : ∀ k, ∀ z ∈ Ω, ‖u k z‖ ≤ B)
    {a : ℂ} {r : ℝ} (hr : 0 < r) (har : closedBall a r ⊆ Ω) (h0 : UConv0 u (closedBall a r)) :
    ∀ z ∈ Ω, ∃ t > 0, closedBall z t ⊆ Ω ∧ UConv0 u (closedBall z t) := by
  set S : Set ℂ := {z | ∃ t > 0, closedBall z t ⊆ Ω ∧ UConv0 u (closedBall z t)} with hS
  have haΩ : a ∈ Ω := har (mem_closedBall_self hr.le)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 a haΩ)
  have hSo : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro z ⟨t, ht, htΩ, htu⟩
    refine ⟨t / 2, by linarith, fun z' hz' => ?_⟩
    have hsub : closedBall z' (t / 2) ⊆ closedBall z t := by
      intro ζ hζ
      have h1 : dist ζ z' ≤ t / 2 := hζ
      have h2 : dist z' z < t / 2 := hz'
      have : dist ζ z ≤ dist ζ z' + dist z' z := dist_triangle _ _ _
      exact mem_closedBall.2 (by linarith)
    exact ⟨t / 2, by linarith, hsub.trans htΩ, htu.mono hsub⟩
  have hsub : Ω ⊆ S := by
    apply hc.subset_of_closure_inter_subset hSo ⟨a, haΩ, r, hr, har, h0⟩
    rintro z0 ⟨hz0cl, hz0Ω⟩
    obtain ⟨R0, hR0, hR0Ω⟩ := Metric.isOpen_iff.1 hΩ z0 hz0Ω
    set R : ℝ := R0 / 4 with hRdef
    have hR : 0 < R := by positivity
    obtain ⟨w, hwS, hw⟩ := Metric.mem_closure_iff.1 hz0cl R hR
    obtain ⟨t, ht, htΩ, htu⟩ := hwS
    set s : ℝ := min t R with hsdef
    have hs : 0 < s := lt_min ht hR
    have hsR : s ≤ R := min_le_right _ _
    have hbig : closedBall w (2 * R) ⊆ Ω := by
      intro ζ hζ
      apply hR0Ω
      have h1 : dist ζ w ≤ 2 * R := hζ
      have h2 : dist ζ z0 ≤ dist ζ w + dist w z0 := dist_triangle _ _ _
      rw [dist_comm] at hw
      exact mem_ball.2 (by rw [hRdef] at *; linarith)
    have hmid : closedBall z0 (R / 2) ⊆ closedBall w (3 / 2 * R) := by
      intro ζ hζ
      have h1 : dist ζ z0 ≤ R / 2 := hζ
      have h2 : dist ζ w ≤ dist ζ z0 + dist z0 w := dist_triangle _ _ _
      exact mem_closedBall.2 (by linarith)
    have hmidΩ : closedBall w (3 / 2 * R) ⊆ Ω :=
      (closedBall_subset_closedBall (by linarith)).trans hbig
    refine ⟨R / 2, by linarith, hmid.trans hmidΩ, UConv0.mono ?_ hmid⟩
    intro δ hδ
    obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one (x := δ / (B + 1)) (y := (3 / 4 : ℝ))
      (by positivity) (by norm_num)
    have hq : (3 / 2 * R) / (2 * R) = 3 / 4 := by field_simp; norm_num
    have hT : 0 < (3 / 2 * R / s) ^ p := by positivity
    obtain ⟨K, hK⟩ := htu (δ / (3 / 2 * R / s) ^ p) (by positivity)
    refine ⟨K, fun k hk z hz => ?_⟩
    have h1 := two_const (u := u k) (w := w) (s := s) (R := 2 * R) (ρ := 3 / 2 * R) (B := B)
      (ε := δ / (3 / 2 * R / s) ^ p) hs (by linarith) (by linarith) ((hu k).mono hbig)
      (fun ζ hζ => hB k ζ (hbig hζ))
      (fun ζ hζ => hK k hk ζ (closedBall_subset_closedBall (min_le_left _ _) hζ)) p hz
    refine h1.trans (max_le ?_ ?_)
    · rw [div_mul_cancel₀ _ hT.ne']
    · rw [hq]
      have h2 : (3 / 4 : ℝ) ^ p * (B + 1) < δ := by
        rwa [lt_div_iff₀ (by linarith)] at hp
      have h3 : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ p := by positivity
      nlinarith
  exact fun z hz => hsub hz


/-- Near a fixed point with derivative of modulus less than one the iterates converge to the
fixed point uniformly on a small disc. -/
lemma contract {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ} (hf : IsHolSelfMap Ω f) {a : ℂ}
    (ha : a ∈ Ω) (hfa : f a = a) (hlt : ‖deriv f a‖ < 1) :
    ∃ ρ > 0, closedBall a ρ ⊆ Ω ∧ UConv0 (fun n z => f^[n] z - a) (closedBall a ρ) := by
  set c : ℝ := (1 + ‖deriv f a‖) / 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c < 1 := by rw [hc]; linarith
  have hda : HasDerivAt f (deriv f a) a := (diffAt hΩ hf ha).hasDerivAt
  have hev := hda.isLittleO.bound (c := (1 - ‖deriv f a‖) / 2) (by linarith)
  have hev2 : ∀ᶠ x in 𝓝 a, ‖f x - a‖ ≤ c * ‖x - a‖ := by
    filter_upwards [hev] with x hx
    rw [hfa] at hx
    have h1 : f x - a = (f x - a - (x - a) • deriv f a) + (x - a) * deriv f a := by
      simp [smul_eq_mul]
    calc ‖f x - a‖ = ‖(f x - a - (x - a) • deriv f a) + (x - a) * deriv f a‖ := by rw [← h1]
      _ ≤ ‖f x - a - (x - a) • deriv f a‖ + ‖(x - a) * deriv f a‖ := norm_add_le _ _
      _ ≤ (1 - ‖deriv f a‖) / 2 * ‖x - a‖ + ‖x - a‖ * ‖deriv f a‖ := by
          rw [norm_mul]; linarith
      _ = c * ‖x - a‖ := by rw [hc]; ring
  obtain ⟨ρ0, hρ0, hρ0b⟩ := Metric.eventually_nhds_iff_ball.1 hev2
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ a ha
  set ρ : ℝ := min ρ0 r / 2 with hρ
  have hmpos : 0 < min ρ0 r := lt_min hρ0 hr
  have hρpos : 0 < ρ := by rw [hρ]; linarith
  have hsub1 : closedBall a ρ ⊆ ball a ρ0 :=
    closedBall_subset_ball (by have := min_le_left ρ0 r; rw [hρ]; linarith)
  have hsub2 : closedBall a ρ ⊆ Ω :=
    (closedBall_subset_ball (by have := min_le_right ρ0 r; rw [hρ]; linarith)).trans hrΩ
  have key : ∀ n : ℕ, ∀ z ∈ closedBall a ρ, ‖f^[n] z - a‖ ≤ c ^ n * ‖z - a‖ := by
    intro n
    induction n with
    | zero => intro z hz; simp
    | succ n ih =>
      intro z hz
      have h1 := ih z hz
      have hzn : ‖z - a‖ ≤ ρ := by simpa [dist_eq_norm] using hz
      have h2 : f^[n] z ∈ closedBall a ρ := by
        rw [mem_closedBall, dist_eq_norm]
        have h3 : c ^ n ≤ 1 := pow_le_one₀ hc0 hc1.le
        have h4 : c ^ n * ‖z - a‖ ≤ 1 * ‖z - a‖ :=
          mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
        linarith
      rw [Function.iterate_succ_apply']
      calc ‖f (f^[n] z) - a‖ ≤ c * ‖f^[n] z - a‖ := hρ0b _ (hsub1 h2)
        _ ≤ c * (c ^ n * ‖z - a‖) := mul_le_mul_of_nonneg_left h1 hc0
        _ = c ^ (n + 1) * ‖z - a‖ := by ring
  refine ⟨ρ, hρpos, hsub2, fun δ hδ => ?_⟩
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (x := δ / ρ) (y := c) (by positivity) hc1
  refine ⟨K, fun k hk z hz => ?_⟩
  have hzn : ‖z - a‖ ≤ ρ := by simpa [dist_eq_norm] using hz
  have h1 : c ^ k ≤ c ^ K := pow_le_pow_of_le_one hc0 hc1.le hk
  have h2 : c ^ K * ρ < δ := by rwa [lt_div_iff₀ hρpos] at hK
  have h3 : 0 ≤ c ^ k := pow_nonneg hc0 k
  calc ‖f^[k] z - a‖ ≤ c ^ k * ‖z - a‖ := key k z hz
    _ ≤ c ^ k * ρ := mul_le_mul_of_nonneg_left hzn h3
    _ ≤ c ^ K * ρ := mul_le_mul_of_nonneg_right h1 hρpos.le
    _ ≤ δ := h2.le

/-- Part 3. -/
lemma part3 {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (hb : Bornology.IsBounded Ω)
    {f : ℂ → ℂ} (hf : IsHolSelfMap Ω f) {a : ℂ} (ha : a ∈ Ω) (hfa : f a = a)
    (hlt : ‖deriv f a‖ < 1) (K : Set ℂ) (hK : K ⊆ Ω) (hKc : IsCompact K) :
    TendstoUniformlyOn (fun n : ℕ => f^[n]) (fun _ : ℂ => a) atTop K := by
  obtain ⟨M, hM, hMb⟩ := hb.exists_pos_norm_le
  obtain ⟨ρ, hρ, hρΩ, hρu⟩ := contract hΩ hf ha hfa hlt
  have hloc := propagate hΩ hc (u := fun n z => f^[n] z - a)
    (fun k => (iter_hol hf k).1.sub_const a) (B := 2 * M)
    (fun k z hz => by
      have h1 := hMb _ ((iter_hol hf k).2 hz)
      have h2 := hMb a ha
      calc ‖f^[k] z - a‖ ≤ ‖f^[k] z‖ + ‖a‖ := norm_sub_le _ _
        _ ≤ 2 * M := by linarith) hρ hρΩ hρu
  have hlu : TendstoLocallyUniformlyOn (fun n : ℕ => f^[n]) (fun _ : ℂ => a) atTop Ω := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    obtain ⟨t, ht, htΩ, htu⟩ := hloc x hx
    refine ⟨closedBall x t, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x ht), ?_⟩
    obtain ⟨K0, hK0⟩ := htu (ε / 2) (by linarith)
    filter_upwards [eventually_ge_atTop K0] with n hn y hy
    have h1 := hK0 n hn y hy
    rw [dist_comm, dist_eq_norm]
    linarith
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).1 hlu K hK hKc

/-- Part 2, easy direction. -/
lemma aut_norm_one {Ω : Set ℂ} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {f : ℂ → ℂ}
    {a : ℂ} (ha : a ∈ Ω) (hfa : f a = a) (hA : IsAut Ω f) : ‖deriv f a‖ = 1 := by
  obtain ⟨hf, g, hg, hgf, hfg⟩ := hA
  have hga : g a = a := by have := hgf a ha; rwa [hfa] at this
  have h1 : deriv (g ∘ f) a = deriv g a * deriv f a := by
    rw [deriv_comp a (by rw [hfa]; exact diffAt hΩ hg ha) (diffAt hΩ hf ha), hfa]
  have h2 : deriv (g ∘ f) a = 1 := by
    have : (g ∘ f) =ᶠ[𝓝 a] id := by
      filter_upwards [hΩ.mem_nhds ha] with z hz
      exact hgf z hz
    rw [this.deriv_eq, deriv_id]
  have h3 : ‖deriv g a‖ * ‖deriv f a‖ = 1 := by rw [← norm_mul, ← h1, h2, norm_one]
  have h4 := norm_deriv_le_one hΩ hb hg ha hga
  have h5 := norm_deriv_le_one hΩ hb hf ha hfa
  have h6 := mul_le_mul_of_nonneg_right h4 (norm_nonneg (deriv f a))
  exact le_antisymm h5 (by linarith)

/-- Powers of a unimodular number come arbitrarily close to one. -/
lemma exists_pow_near_one {μ : ℂ} (hμ : ‖μ‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ ‖μ ^ m - 1‖ < ε := by
  have hmem : ∀ n : ℕ, μ ^ n ∈ closedBall (0 : ℂ) 1 := fun n => by
    simp [hμ]
  obtain ⟨c, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hmem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq ε hε
  have h1 := hN (N + 1) (by omega) N le_rfl
  have hlt : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  refine ⟨φ (N + 1) - φ N, by omega, ?_⟩
  have h2 : μ ^ φ (N + 1) = μ ^ φ N * μ ^ (φ (N + 1) - φ N) := by
    rw [← pow_add]; congr 1; omega
  simp only [Function.comp_apply, dist_eq_norm] at h1
  rw [h2] at h1
  have h3 : μ ^ φ N * μ ^ (φ (N + 1) - φ N) - μ ^ φ N =
      μ ^ φ N * (μ ^ (φ (N + 1) - φ N) - 1) := by ring
  rw [h3, norm_mul, norm_pow, hμ, one_pow, one_mul] at h1
  exact h1

/-- Cesàro mean of the first `N` iterates. -/
noncomputable def cesaro (h : ℂ → ℂ) (N : ℕ) (z : ℂ) : ℂ := (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, h^[j] z

lemma cesaro_diff {Ω : Set ℂ} {h : ℂ → ℂ} (hh : IsHolSelfMap Ω h) (N : ℕ) :
    DifferentiableOn ℂ (cesaro h N) Ω := by
  show DifferentiableOn ℂ (fun z => (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, h^[j] z) Ω
  exact (DifferentiableOn.fun_sum (fun j _ => (iter_hol hh j).1)).const_mul _

lemma cesaro_bound {Ω : Set ℂ} {h : ℂ → ℂ} (hh : IsHolSelfMap Ω h) {M : ℝ}
    (hM : ∀ z ∈ Ω, ‖z‖ ≤ M) {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : z ∈ Ω) :
    ‖cesaro h N z‖ ≤ M := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ‖∑ j ∈ Finset.range N, h^[j] z‖ ≤ N * M := by
    calc ‖∑ j ∈ Finset.range N, h^[j] z‖ ≤ ∑ j ∈ Finset.range N, ‖h^[j] z‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range N, M :=
          Finset.sum_le_sum (fun j _ => hM _ ((iter_hol hh j).2 hz))
      _ = N * M := by simp
  unfold cesaro
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hNpos]
  exact h1

lemma cesaro_tele (h : ℂ → ℂ) (N : ℕ) (z : ℂ) :
    cesaro h N (h z) - cesaro h N z = (N : ℂ)⁻¹ * (h^[N] z - z) := by
  unfold cesaro
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  have := Finset.sum_range_sub (fun j => h^[j] z) N
  simpa [Function.iterate_succ_apply] using this

lemma cesaro_deriv {Ω : Set ℂ} (hΩ : IsOpen Ω) {h : ℂ → ℂ} (hh : IsHolSelfMap Ω h) {a : ℂ}
    (ha : a ∈ Ω) (hha : h a = a) (N : ℕ) :
    deriv (cesaro h N) a = (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, deriv h a ^ j := by
  have h1 : ∀ j ∈ Finset.range N, HasDerivAt (fun z => h^[j] z) (deriv h a ^ j) a := by
    intro j _
    have := (diffAt hΩ (iter_hol hh j) ha).hasDerivAt
    rwa [deriv_iter hΩ hh ha hha] at this
  exact ((HasDerivAt.fun_sum h1).const_mul _).deriv

lemma norm_pow_sub_one_le {μ : ℂ} (hμ : ‖μ‖ ≤ 1) (j : ℕ) : ‖μ ^ j - 1‖ ≤ j * ‖μ - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  have : ‖∑ i ∈ Finset.range j, μ ^ i‖ ≤ j := by
    calc ‖∑ i ∈ Finset.range j, μ ^ i‖ ≤ ∑ i ∈ Finset.range j, ‖μ ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range j, (1 : ℝ) := Finset.sum_le_sum (fun i _ => by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hμ)
      _ = j := by simp
  exact mul_le_mul_of_nonneg_right this (norm_nonneg _)

lemma cesaro_deriv_near {μ : ℂ} (hμ : ‖μ‖ ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    ‖(N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, μ ^ j - 1‖ ≤ N * ‖μ - 1‖ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h1 : (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, μ ^ j - 1 =
      (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, (μ ^ j - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      mul_sub, inv_mul_cancel₀ hNne]
  rw [h1, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hNpos]
  calc ‖∑ j ∈ Finset.range N, (μ ^ j - 1)‖ ≤ ∑ j ∈ Finset.range N, ‖μ ^ j - 1‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range N, ((N : ℝ) * ‖μ - 1‖) := Finset.sum_le_sum (fun j hj => by
        have h2 := norm_pow_sub_one_le hμ j
        have hjN : (j : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hj).le
        have h3 := mul_le_mul_of_nonneg_right hjN (norm_nonneg (μ - 1))
        linarith)
    _ = N * (N * ‖μ - 1‖) := by simp


/-- A quantitative form of Cartan's uniqueness theorem: a holomorphic self-map fixing `a` whose
derivative at `a` is close to one is uniformly close to the identity on a fixed disc. -/
lemma near_id {Ω : Set ℂ} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {a : ℂ} (ha : a ∈ Ω) :
    ∃ ρ > 0, closedBall a ρ ⊆ Ω ∧ ∀ δ > 0, ∃ ε > 0, ∀ h : ℂ → ℂ, IsHolSelfMap Ω h → h a = a →
      ‖deriv h a - 1‖ < ε → ∀ z ∈ closedBall a ρ, ‖h z - z‖ ≤ δ := by
  obtain ⟨M, hM, hMb⟩ := hb.exists_pos_norm_le
  obtain ⟨r0, hr0, hr0Ω⟩ := Metric.isOpen_iff.1 hΩ a ha
  set r : ℝ := r0 / 2 with hr
  have hrpos : 0 < r := by positivity
  have hrΩ : closedBall a r ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hr0Ω
  set ρ1 : ℝ := min (r / 2) (r ^ 2 / (40 * M)) with hρ1
  have hρ1pos : 0 < ρ1 := lt_min (by positivity) (by positivity)
  have hρ1r : ρ1 ≤ r / 2 := min_le_left _ _
  have hρ2pos : 0 < ρ1 * r / (3 * M) := by positivity
  set ρ : ℝ := min ρ1 (ρ1 * r / (3 * M)) / 2 with hρ
  have hρpos : 0 < ρ := by
    have : 0 < min ρ1 (ρ1 * r / (3 * M)) := lt_min hρ1pos hρ2pos
    rw [hρ]; linarith
  have hρ_lt1 : ρ < ρ1 := by
    have := min_le_left ρ1 (ρ1 * r / (3 * M))
    rw [hρ]; linarith
  have hρ_lt2 : 3 * M / r * ρ < ρ1 := by
    have h1 : ρ ≤ ρ1 * r / (3 * M) / 2 := by
      have := min_le_right ρ1 (ρ1 * r / (3 * M))
      rw [hρ]; linarith
    have h2 : 3 * M / r * (ρ1 * r / (3 * M) / 2) = ρ1 / 2 := by field_simp
    have h3 : 0 ≤ 3 * M / r := by positivity
    have h4 := mul_le_mul_of_nonneg_left h1 h3
    linarith
  refine ⟨ρ, hρpos, (closedBall_subset_closedBall (by linarith)).trans hrΩ, fun δ hδ => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * M / δ)
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hN1 : 1 ≤ N := by
    have : (0 : ℕ) < N := by exact_mod_cast hNpos
    omega
  refine ⟨1 / (4 * N), by positivity, fun h hh hha hε z hz => ?_⟩
  have hμ : ‖deriv h a‖ ≤ 1 := norm_deriv_le_one hΩ hb hh ha hha
  have hAd : DifferentiableOn ℂ (cesaro h N) Ω := cesaro_diff hh N
  have hAb : ∀ ζ ∈ Ω, ‖cesaro h N ζ‖ ≤ M := fun ζ hζ => cesaro_bound hh hMb hN1 hζ
  have hball : ball a (r / 2) ⊆ Ω :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hrΩ
  have hd1 : ∀ ζ ∈ ball a (r / 2), ‖deriv (cesaro h N) ζ‖ ≤ 2 * M / r := by
    intro ζ hζ
    have hsub : closedBall ζ (r / 2) ⊆ Ω := by
      refine Subset.trans ?_ hrΩ
      intro y hy
      have h1 : dist y ζ ≤ r / 2 := hy
      have h2 : dist ζ a < r / 2 := hζ
      have h3 := dist_triangle y ζ a
      exact mem_closedBall.2 (by linarith)
    have h4 := cauchy1 hAd hAb (by linarith : 0 < r / 2) hsub
    calc ‖deriv (cesaro h N) ζ‖ ≤ M / (r / 2) := h4
      _ = 2 * M / r := by field_simp
  have hd2 : ∀ ζ ∈ ball a (r / 2),
      ‖deriv (cesaro h N) ζ - deriv (cesaro h N) a‖ ≤ 8 * M / r ^ 2 * ‖ζ - a‖ := by
    intro ζ hζ
    have hmaps : MapsTo (deriv (cesaro h N)) (ball a (r / 2))
        (closedBall (deriv (cesaro h N) a) (4 * M / r)) := by
      intro y hy
      rw [mem_closedBall, dist_eq_norm]
      have h1 := hd1 y hy
      have h2 := hd1 a (mem_ball_self (by linarith))
      calc ‖deriv (cesaro h N) y - deriv (cesaro h N) a‖
          ≤ ‖deriv (cesaro h N) y‖ + ‖deriv (cesaro h N) a‖ := norm_sub_le _ _
        _ ≤ 2 * M / r + 2 * M / r := by linarith
        _ = 4 * M / r := by ring
    have h3 := Complex.dist_le_div_mul_dist_of_mapsTo_ball
      ((hAd.mono hball).deriv isOpen_ball) hmaps hζ
    rw [dist_eq_norm, dist_eq_norm] at h3
    calc ‖deriv (cesaro h N) ζ - deriv (cesaro h N) a‖
        ≤ 4 * M / r / (r / 2) * ‖ζ - a‖ := h3
      _ = 8 * M / r ^ 2 * ‖ζ - a‖ := by field_simp; ring
  have hd3 : ‖deriv (cesaro h N) a - 1‖ ≤ 1 / 4 := by
    rw [cesaro_deriv hΩ hh ha hha N]
    have h1 := cesaro_deriv_near hμ hN1
    have h2 : (N : ℝ) * ‖deriv h a - 1‖ ≤ N * (1 / (4 * N)) :=
      mul_le_mul_of_nonneg_left hε.le hNpos.le
    have h3 : (N : ℝ) * (1 / (4 * N)) = 1 / 4 := by field_simp
    linarith
  have hd4 : ∀ ζ ∈ ball a ρ1, ‖deriv (fun y => cesaro h N y - y) ζ‖ ≤ 1 / 2 := by
    intro ζ hζ
    have hζ' : ζ ∈ ball a (r / 2) := ball_subset_ball hρ1r hζ
    have hdA : DifferentiableAt ℂ (cesaro h N) ζ := hAd.differentiableAt (hΩ.mem_nhds (hball hζ'))
    have h1 : deriv (fun y => cesaro h N y - y) ζ = deriv (cesaro h N) ζ - 1 := by
      rw [deriv_fun_sub hdA differentiableAt_fun_id, deriv_id'']
    rw [h1]
    have h2 := hd2 ζ hζ'
    have h3 : ‖ζ - a‖ < ρ1 := by simpa [dist_eq_norm] using hζ
    have h4 : 8 * M / r ^ 2 * ‖ζ - a‖ ≤ 1 / 4 := by
      have h5 : ρ1 ≤ r ^ 2 / (40 * M) := min_le_right _ _
      have h6 : 8 * M / r ^ 2 * (r ^ 2 / (40 * M)) = 1 / 5 := by field_simp; norm_num
      have h7 : 0 ≤ 8 * M / r ^ 2 := by positivity
      have h8 := mul_le_mul_of_nonneg_left (h3.le.trans h5) h7
      linarith
    calc ‖deriv (cesaro h N) ζ - 1‖
        = ‖(deriv (cesaro h N) ζ - deriv (cesaro h N) a) + (deriv (cesaro h N) a - 1)‖ := by
          congr 1; ring
      _ ≤ ‖deriv (cesaro h N) ζ - deriv (cesaro h N) a‖ + ‖deriv (cesaro h N) a - 1‖ :=
          norm_add_le _ _
      _ ≤ 1 / 2 := by linarith
  have hmv : ∀ x ∈ ball a ρ1, ∀ y ∈ ball a ρ1,
      ‖y - x‖ ≤ 2 * ‖cesaro h N y - cesaro h N x‖ := by
    intro x hx y hy
    have hdiff : ∀ ζ ∈ ball a ρ1, DifferentiableAt ℂ (fun y => cesaro h N y - y) ζ :=
      fun ζ hζ => (hAd.differentiableAt
        (hΩ.mem_nhds (hball (ball_subset_ball hρ1r hζ)))).sub differentiableAt_id
    have h1 := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hd4 (convex_ball a ρ1) hx hy
    have h2 : y - x = (cesaro h N y - cesaro h N x) -
        ((cesaro h N y - y) - (cesaro h N x - x)) := by ring
    have h3 : ‖y - x‖ ≤ ‖cesaro h N y - cesaro h N x‖ +
        ‖(cesaro h N y - y) - (cesaro h N x - x)‖ := by
      calc ‖y - x‖ = ‖(cesaro h N y - cesaro h N x) -
            ((cesaro h N y - y) - (cesaro h N x - x))‖ := by rw [← h2]
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hzn : ‖z - a‖ ≤ ρ := by simpa [dist_eq_norm] using hz
  have hz1 : z ∈ ball a ρ1 := by rw [mem_ball, dist_eq_norm]; linarith
  have hzr : z ∈ ball a r := ball_subset_ball (by linarith) hz1
  have hmaps : MapsTo h (ball a r) (closedBall (h a) (3 * M)) := by
    intro y hy
    have hyΩ : y ∈ Ω := hrΩ (ball_subset_closedBall hy)
    rw [mem_closedBall, dist_eq_norm, hha]
    have h1 := hMb _ (hh.2 hyΩ)
    have h2 := hMb a ha
    calc ‖h y - a‖ ≤ ‖h y‖ + ‖a‖ := norm_sub_le _ _
      _ ≤ 3 * M := by linarith
  have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (hh.1.mono (ball_subset_closedBall.trans hrΩ)) hmaps hzr
  rw [hha, dist_eq_norm, dist_eq_norm] at hsch
  have hhz1 : h z ∈ ball a ρ1 := by
    rw [mem_ball, dist_eq_norm]
    calc ‖h z - a‖ ≤ 3 * M / r * ‖z - a‖ := hsch
      _ ≤ 3 * M / r * ρ := mul_le_mul_of_nonneg_left hzn (by positivity)
      _ < ρ1 := hρ_lt2
  have h1 := hmv z hz1 (h z) hhz1
  rw [cesaro_tele] at h1
  have hzΩ : z ∈ Ω := hrΩ (ball_subset_closedBall hzr)
  have h2 : ‖h^[N] z - z‖ ≤ 2 * M := by
    calc ‖h^[N] z - z‖ ≤ ‖h^[N] z‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hMb _ ((iter_hol hh N).2 hzΩ), hMb z hzΩ]
  rw [norm_mul, norm_inv, Complex.norm_natCast] at h1
  have h3 : (N : ℝ)⁻¹ * ‖h^[N] z - z‖ ≤ (N : ℝ)⁻¹ * (2 * M) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : (N : ℝ)⁻¹ * (2 * M) * 2 ≤ δ := by
    rw [div_lt_iff₀ hδ] at hN
    rw [inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ hNpos]
    linarith
  linarith

/-- If the derivative at the fixed point has modulus one, some sequence of iterates converges
to the identity locally uniformly. -/
lemma approx_id {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω)
    (hb : Bornology.IsBounded Ω) {f : ℂ → ℂ} (hf : IsHolSelfMap Ω f) {a : ℂ} (ha : a ∈ Ω)
    (hfa : f a = a) (h1 : ‖deriv f a‖ = 1) :
    ∃ m : ℕ → ℕ, (∀ k, 1 ≤ m k) ∧ ∀ z ∈ Ω, ∃ t > 0, closedBall z t ⊆ Ω ∧
      UConv0 (fun k ζ => f^[m k] ζ - ζ) (closedBall z t) := by
  obtain ⟨M, hM, hMb⟩ := hb.exists_pos_norm_le
  have hex : ∀ k : ℕ, ∃ m : ℕ, 1 ≤ m ∧ ‖deriv f a ^ m - 1‖ < 1 / ((k : ℝ) + 1) := fun k =>
    exists_pow_near_one h1 (by positivity)
  choose m hm1 hm2 using hex
  refine ⟨m, hm1, ?_⟩
  obtain ⟨ρ, hρ, hρΩ, hρq⟩ := near_id hΩ hb ha
  have h0 : UConv0 (fun k ζ => f^[m k] ζ - ζ) (closedBall a ρ) := by
    intro δ hδ
    obtain ⟨ε, hε, hεq⟩ := hρq δ hδ
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun k hk z hz => ?_⟩
    apply hεq (f^[m k]) (iter_hol hf (m k)) (Function.iterate_fixed hfa _) _ z hz
    rw [deriv_iter hΩ hf ha hfa]
    calc ‖deriv f a ^ m k - 1‖ < 1 / ((k : ℝ) + 1) := hm2 k
      _ ≤ 1 / ((K : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          have : (K : ℝ) ≤ k := by exact_mod_cast hk
          linarith
      _ < ε := hK
  exact propagate hΩ hc (fun k => (iter_hol hf (m k)).1.sub differentiableOn_id) (B := 2 * M)
    (fun k z hz => by
      calc ‖f^[m k] z - z‖ ≤ ‖f^[m k] z‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ 2 * M := by linarith [hMb _ ((iter_hol hf (m k)).2 hz), hMb z hz]) hρ hρΩ h0

/-- Part 2, main direction. -/
lemma norm_one_aut {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω)
    (hb : Bornology.IsBounded Ω) {f : ℂ → ℂ} (hf : IsHolSelfMap Ω f) {a : ℂ} (ha : a ∈ Ω)
    (hfa : f a = a) (h1 : ‖deriv f a‖ = 1) : IsAut Ω f := by
  obtain ⟨m, hm1, hloc⟩ := approx_id hΩ hc hb hf ha hfa h1
  have hpt : ∀ z ∈ Ω, ∀ δ > 0, ∃ K, ∀ k ≥ K, ‖f^[m k] z - z‖ ≤ δ := by
    intro z hz δ hδ
    obtain ⟨t, ht, -, htu⟩ := hloc z hz
    obtain ⟨K, hK⟩ := htu δ hδ
    exact ⟨K, fun k hk => hK k hk z (mem_closedBall_self ht.le)⟩
  have hsucc : ∀ k z, f^[m k] z = f^[m k - 1] (f z) := by
    intro k z
    have hmk : m k = (m k - 1) + 1 := by have := hm1 k; omega
    conv_lhs => rw [hmk]
    rw [Function.iterate_succ_apply]
  have hsucc' : ∀ k z, f^[m k] z = f (f^[m k - 1] z) := by
    intro k z
    have hmk : m k = (m k - 1) + 1 := by have := hm1 k; omega
    conv_lhs => rw [hmk]
    rw [Function.iterate_succ_apply']
  have hinj : InjOn f Ω := by
    intro z hz w hw hzw
    by_contra hne
    have hpos : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨K1, hK1⟩ := hpt z hz (‖z - w‖ / 3) (by positivity)
    obtain ⟨K2, hK2⟩ := hpt w hw (‖z - w‖ / 3) (by positivity)
    have e1 := hK1 (max K1 K2) (le_max_left _ _)
    have e2 := hK2 (max K1 K2) (le_max_right _ _)
    have e3 : f^[m (max K1 K2)] z = f^[m (max K1 K2)] w := by rw [hsucc, hsucc, hzw]
    rw [e3] at e1
    have e4 : z - w = (f^[m (max K1 K2)] w - w) - (f^[m (max K1 K2)] w - z) := by ring
    have e5 : ‖z - w‖ ≤ ‖f^[m (max K1 K2)] w - w‖ + ‖f^[m (max K1 K2)] w - z‖ := by
      calc ‖z - w‖ = ‖(f^[m (max K1 K2)] w - w) - (f^[m (max K1 K2)] w - z)‖ := by rw [← e4]
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hsurj : ∀ w ∈ Ω, ∃ z ∈ Ω, f z = w := by
    intro w hw
    obtain ⟨t, ht, htΩ, htu⟩ := hloc w hw
    obtain ⟨K, hK⟩ := htu (t / 8) (by positivity)
    have hhol := iter_hol hf (m K)
    have hclose : ∀ ζ ∈ closedBall w t, ‖f^[m K] ζ - ζ‖ ≤ t / 8 := fun ζ hζ => hK K le_rfl ζ hζ
    have hsph : ∀ ζ ∈ sphere w t, 3 * t / 4 ≤ ‖f^[m K] ζ - f^[m K] w‖ := by
      intro ζ hζ
      have e1 := hclose ζ (sphere_subset_closedBall hζ)
      have e2 := hclose w (mem_closedBall_self ht.le)
      have e3 : ‖ζ - w‖ = t := by simpa [dist_eq_norm] using hζ
      have e4 : ζ - w = (f^[m K] ζ - f^[m K] w) - (f^[m K] ζ - ζ) + (f^[m K] w - w) := by ring
      have e5 : ‖ζ - w‖ ≤ ‖f^[m K] ζ - f^[m K] w‖ + ‖f^[m K] ζ - ζ‖ + ‖f^[m K] w - w‖ := by
        calc ‖ζ - w‖ = ‖(f^[m K] ζ - f^[m K] w) - (f^[m K] ζ - ζ) + (f^[m K] w - w)‖ := by
              rw [← e4]
          _ ≤ ‖(f^[m K] ζ - f^[m K] w) - (f^[m K] ζ - ζ)‖ + ‖f^[m K] w - w‖ := norm_add_le _ _
          _ ≤ _ := add_le_add_left (norm_sub_le _ _) _
      linarith
    have hfreq : ∃ᶠ ζ in 𝓝 w, f^[m K] ζ ≠ f^[m K] w := by
      have hinjh : InjOn f^[m K] Ω := hinj.iterate hf.2 (m K)
      have hev : ∀ᶠ ζ in 𝓝[≠] w, f^[m K] ζ ≠ f^[m K] w := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hΩ.mem_nhds hw), self_mem_nhdsWithin]
          with ζ hζ hζne
        exact fun heq => hζne (hinjh hζ hw heq)
      exact hev.frequently.filter_mono nhdsWithin_le_nhds
    have himg := DiffContOnCl.ball_subset_image_closedBall (hhol.1.diffContOnCl_ball htΩ) ht
      hsph hfreq
    have hwin : w ∈ ball (f^[m K] w) (3 * t / 4 / 2) := by
      rw [mem_ball, dist_eq_norm, ← norm_neg, neg_sub]
      have := hclose w (mem_closedBall_self ht.le)
      linarith
    obtain ⟨ζ, hζ, hζw⟩ := himg hwin
    refine ⟨f^[m K - 1] ζ, (iter_hol hf _).2 (htΩ hζ), ?_⟩
    rw [← hsucc', hζw]
  have hder : ∀ z ∈ Ω, deriv f z ≠ 0 := by
    intro z hz hzero
    obtain ⟨t, ht, htΩ, htu⟩ := hloc z hz
    obtain ⟨K, hK⟩ := htu (t / 2) (by positivity)
    have hhol := iter_hol hf (m K)
    have hdiff : DifferentiableOn ℂ (fun ζ => f^[m K] ζ - ζ) Ω := hhol.1.sub differentiableOn_id
    have e1 : ‖deriv (fun ζ => f^[m K] ζ - ζ) z‖ ≤ t / 2 / t :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le ht (hdiff.diffContOnCl_ball htΩ)
        (fun ζ hζ => hK K le_rfl ζ (sphere_subset_closedBall hζ))
    have e2 : deriv (fun ζ => f^[m K] ζ - ζ) z = deriv f^[m K] z - 1 := by
      rw [deriv_fun_sub (diffAt hΩ hhol hz) differentiableAt_fun_id, deriv_id'']
    have e3 : deriv f^[m K] z = 0 := by
      have hcomp : f^[m K] = f^[m K - 1] ∘ f := by
        have hmk : m K = (m K - 1) + 1 := by have := hm1 K; omega
        conv_lhs => rw [hmk]
        rw [Function.iterate_succ]
      rw [hcomp, deriv_comp z (diffAt hΩ (iter_hol hf _) (hf.2 hz)) (diffAt hΩ hf hz), hzero,
        mul_zero]
    rw [e2, e3, zero_sub, norm_neg, norm_one] at e1
    have e4 : t / 2 / t = 1 / 2 := by field_simp
    linarith
  have hgΩ : ∀ w ∈ Ω, Function.invFunOn f Ω w ∈ Ω :=
    fun w hw => Function.invFunOn_mem (hsurj w hw)
  have hfg : ∀ w ∈ Ω, f (Function.invFunOn f Ω w) = w :=
    fun w hw => Function.invFunOn_eq (hsurj w hw)
  have hgf : ∀ z ∈ Ω, Function.invFunOn f Ω (f z) = z := fun z hz =>
    hinj (hgΩ _ (hf.2 hz)) hz (hfg _ (hf.2 hz))
  refine ⟨hf, Function.invFunOn f Ω, ⟨?_, hgΩ⟩, hgf, hfg⟩
  intro w hw
  have hzΩ := hgΩ w hw
  have hstrict : HasStrictDerivAt f (deriv f (Function.invFunOn f Ω w))
      (Function.invFunOn f Ω w) :=
    (hf.1.analyticAt (hΩ.mem_nhds hzΩ)).hasStrictDerivAt
  have hcont : ContinuousAt (Function.invFunOn f Ω) w := by
    intro V hV
    have hV' : V ∩ Ω ∈ 𝓝 (Function.invFunOn f Ω w) := inter_mem hV (hΩ.mem_nhds hzΩ)
    have himg : f '' (V ∩ Ω) ∈ 𝓝 w := by
      have hmap := hstrict.map_nhds_eq (hder _ hzΩ)
      rw [hfg w hw] at hmap
      rw [← hmap]
      exact image_mem_map hV'
    rw [Filter.mem_map]
    refine mem_of_superset himg ?_
    rintro _ ⟨v, ⟨hvV, hvΩ⟩, rfl⟩
    show Function.invFunOn f Ω (f v) ∈ V
    rw [hgf v hvΩ]; exact hvV
  have hev : ∀ᶠ y in 𝓝 w, f (Function.invFunOn f Ω y) = y := by
    filter_upwards [hΩ.mem_nhds hw] with y hy using hfg y hy
  exact (HasDerivAt.of_local_left_inverse hcont hstrict.hasDerivAt (hder _ hzΩ)
    hev).differentiableAt.differentiableWithinAt

end OMA.P165846

open OMA.P165846 in
theorem OMA.solution : type_of% @OMA.S_mo_165846.main := by
  intro Ω hΩo hΩc hΩb a ha f hf hfa
  exact ⟨norm_deriv_le_one hΩo hΩb hf ha hfa,
    ⟨fun h1 => norm_one_aut hΩo hΩc.isPreconnected hΩb hf ha hfa h1,
      fun hA => aut_norm_one hΩo hΩb ha hfa hA⟩,
    fun hlt K hK hKc => part3 hΩo hΩc.isPreconnected hΩb hf ha hfa hlt K hK hKc⟩
