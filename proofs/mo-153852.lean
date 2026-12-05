import OMAStatements.S_mo_153852

open Filter Topology OnePoint

open OMA.S_mo_153852

namespace OMA.S_mo_153852
section
open Filter Topology
def ClosedTests : Prop := ∀ A B : Set ℂ, IsClosed A → IsClosed B → Disjoint A B → ∃ (s t : Finset (Set ℂ)), A ⊆ ⋃ a ∈ s, a ∧ B ⊆ ⋃ b ∈ t, b ∧ ∀ a ∈ s, ∀ b ∈ t, ∃ (f : ℂ → OnePoint ℂ) (_hf : Continuous f), IsMeromorphicSphere f ∧ Disjoint (closure (f '' a)) (closure (f '' b))
end
end OMA.S_mo_153852

namespace OMA.S_mo_153852
section
open Filter Topology
theorem unit_near {p : StoneCech ℂ} {u : Set (StoneCech ℂ)} (hu : u ∈ 𝓝 p) : p ∈ closure (stoneCechUnit '' (stoneCechUnit ⁻¹' u)) := by
  rw [mem_closure_iff_nhds]
  intro v hv
  obtain ⟨y, ⟨hyv, hyu⟩, x, rfl⟩ := (mem_closure_iff_nhds.mp (denseRange_stoneCechUnit p)) (v ∩ u) (inter_mem hv hu)
  exact ⟨_, hyv, x, hyu, rfl⟩
end
end OMA.S_mo_153852

open Filter Topology OnePoint

open OMA.S_mo_153852

namespace OMA.S_mo_153852
section
open Filter Topology
open Filter Topology Set
theorem finite_trace {p : StoneCech ℂ} {u : Set (StoneCech ℂ)} (hu : u ∈ 𝓝 p) {s : Finset (Set ℂ)} (hs : stoneCechUnit ⁻¹' u ⊆ ⋃ a ∈ s, a) : ∃ a ∈ s, p ∈ closure (stoneCechUnit '' a) := by
  have hp := closure_mono (image_mono hs) (unit_near hu)
  simp only [image_iUnion] at hp
  have he := s.finite_toSet.closure_biUnion (fun a => stoneCechUnit '' a)
  simp only [Finset.mem_coe] at he
  rw [he] at hp
  simpa using hp
end
end OMA.S_mo_153852

namespace OMA.S_mo_153852
section
open Filter Topology
open Filter Topology Set
theorem extend_trace {f : ℂ → OnePoint ℂ} (hf : Continuous f) {a : Set ℂ} {p : StoneCech ℂ} (hp : p ∈ closure (stoneCechUnit '' a)) : stoneCechExtend hf p ∈ closure (f '' a) := by
  apply closure_minimal (s := stoneCechUnit '' a) (t := stoneCechExtend hf ⁻¹' closure (f '' a)) _ (isClosed_closure.preimage (continuous_stoneCechExtend hf)) hp
  rintro _ ⟨x,hx,rfl⟩
  change (stoneCechExtend hf ∘ stoneCechUnit) x ∈ closure (f '' a)
  rw [stoneCechExtend_extends]
  exact subset_closure ⟨x,hx,rfl⟩
end
end OMA.S_mo_153852

open Filter Topology OnePoint OMA.S_mo_153852

theorem sphere_analytic_cont {f : ℂ → OnePoint ℂ} (hf : IsMeromorphicSphere f) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : f z = ∞
  · obtain ⟨h, hh, h0, he⟩ := (hf z).2 hz
    change Tendsto f (𝓝 z) (𝓝 (f z))
    rw [hz, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    intro s hs
    obtain ⟨r, hr, hsub⟩ := hs.2.isBounded.subset_ball_lt 0 (0 : ℂ)
    have ht := hh.continuousAt.tendsto
    rw [h0] at ht
    filter_upwards [he, Metric.tendsto_nhds.mp ht r⁻¹ (inv_pos.mpr hr)] with w hw hsmall
    by_cases hzero : h w = 0
    · exact Or.inr (by simpa using hw.1 hzero)
    · rw [hw.2 hzero]
      apply Or.inl
      refine ⟨_, ?_, rfl⟩
      intro hin
      have hlt := hsub hin
      rw [Metric.mem_ball, dist_zero_right, norm_inv] at hlt
      rw [dist_zero_right] at hsmall
      exact (not_lt_of_ge (le_of_lt ((lt_inv_comm₀ hr (norm_pos_iff.mpr hzero)).mpr (by simpa [inv_inv] using hsmall)))) hlt
  · obtain ⟨h, hh, he⟩ := (hf z).1 hz
    exact (OnePoint.continuous_coe.continuousAt.comp hh.continuousAt).congr_of_eventuallyEq he

open Filter Topology OnePoint OMA.S_mo_153852

noncomputable def diskCut (c : ℂ) (r : ℝ) (n : ℕ) (w : ℂ) : ℂ := (1 + ((w-c)/(r : ℂ))^n)⁻¹

theorem diskCut_small {x : ℂ} {e : ℝ} (hx : ‖x‖ ≤ e) (he : e ≤ 1/2) :
    ‖(1+x)⁻¹ - 1‖ ≤ 2*e := by
  have hle := norm_add_le (1 + x) (-x)
  simp at hle
  have hd : 1/2 ≤ ‖1+x‖ := by linarith
  have hn : 1+x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hh : (1+x)⁻¹ - 1 = -x/(1+x) := by field_simp; ring
  rw [hh, norm_div, norm_neg, div_le_iff₀ (norm_pos_iff.mpr hn)]
  nlinarith [mul_nonneg (show 0 ≤ e by linarith [norm_nonneg x]) (show 0 ≤ ‖1+x‖ - 1/2 by linarith)]

theorem diskCut_large {x : ℂ} {M : ℝ} (hx : M ≤ ‖x‖) (hM : 2 ≤ M) :
    ‖(1+x)⁻¹‖ ≤ 2/M := by
  have hle := norm_add_le (1 + x) (-1 : ℂ)
  simp at hle
  rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith : 0 < ‖1+x‖) (by linarith : 0 < M)]
  linarith

namespace OMA.S_mo_153852
section
open Filter Topology
open Filter Topology Set
theorem main_of_core_bridge (h_core_bridge : ClosedTests) (p q : StoneCech ℂ) (hpq : p ≠ q) : ∃ (f : ℂ → OnePoint ℂ) (hf : Continuous f), IsMeromorphicSphere f ∧ stoneCechExtend hf p ≠ stoneCechExtend hf q := by
  obtain ⟨u,v,hu,hv,hd⟩ := t2_separation_nhds hpq
  obtain ⟨U,hU,cU,sU⟩ := exists_mem_nhds_isClosed_subset hu
  obtain ⟨V,hV,cV,sV⟩ := exists_mem_nhds_isClosed_subset hv
  obtain ⟨s,t,hs,ht,H⟩ := h_core_bridge _ _ (cU.preimage continuous_stoneCechUnit) (cV.preimage continuous_stoneCechUnit) ((hd.mono sU sV).preimage stoneCechUnit)
  obtain ⟨a,ha,hpa⟩ := finite_trace hU hs
  obtain ⟨b,hb,hqb⟩ := finite_trace hV ht
  obtain ⟨f,hf,hm,hdis⟩ := H a ha b hb
  refine ⟨f,hf,hm,fun he => ?_⟩
  exact Set.disjoint_left.mp hdis (extend_trace hf hpa) (he.symm ▸ extend_trace hf hqb)
end
end OMA.S_mo_153852

namespace OMA.S_mo_153852
section
open Filter Topology
open Filter Topology Set
end
end OMA.S_mo_153852

namespace OMA.S_mo_153852
section
open Filter Topology
open Filter Topology Set
end
end OMA.S_mo_153852

open Filter Topology OnePoint OMA.S_mo_153852

theorem diskCut_inner {w c : ℂ} {r : ℝ} (hr : 0 < r) (h : ‖w-c‖ ≤ r/2) (n : ℕ) :
    ‖diskCut c r (n+1) w - 1‖ ≤ (1/2:ℝ)^n := by
  have ht : ‖(w-c)/(r:ℂ)‖ ≤ 1/2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_le_iff₀ hr]; linarith
  have hh : (1/2:ℝ)^(n+1) ≤ 1/2 := by
    rw [pow_succ]; have := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (n:=n); linarith
  unfold diskCut
  calc
    _ ≤ 2*((1/2:ℝ)^(n+1)) := diskCut_small (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ht _) hh
    _ = _ := by rw [pow_succ]; ring

theorem diskCut_outer {w c : ℂ} {r : ℝ} (hr : 0 < r) (h : 2*r ≤ ‖w-c‖) (n : ℕ) :
    ‖diskCut c r (n+1) w‖ ≤ (1/2:ℝ)^n := by
  have ht : 2 ≤ ‖(w-c)/(r:ℂ)‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, le_div_iff₀ hr]; exact h
  unfold diskCut
  calc
    _ ≤ 2 / (2:ℝ)^(n+1) := diskCut_large (by rw [norm_pow]; exact pow_le_pow_left₀ (by norm_num) ht _) (by rw [pow_succ]; have := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n); linarith)
    _ = _ := by rw [pow_succ, div_pow]; field_simp <;> simp

open Filter Topology OnePoint OMA.S_mo_153852

noncomputable def sphereQuot (a b : ℂ → ℂ) (z : ℂ) : OnePoint ℂ :=
  if b z = 0 then ∞ else ↑(a z / b z)

namespace OMA.S_mo_153852
section
open Filter Topology
open Filter Topology Set
open Set Metric
theorem bounded_layer_radius {A B : Set ℂ} (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) (R : ℝ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧ ∀ x ∈ A, ‖x‖ ≤ R → ∀ y ∈ B, 10 * δ ≤ dist y x := by
  let K := closedBall (0:ℂ) R ∩ A
  have hc : IsCompact K := (isCompact_closedBall _ _).inter_right hA
  obtain ⟨ε,hε,h⟩ := hc.exists_thickening_subset_open hB.isOpen_compl (show K ⊆ Bᶜ from fun _ hx => Set.disjoint_left.mp hd hx.2)
  refine ⟨min (ε/10) (1/100), lt_min (by positivity) (by norm_num), min_le_right .., ?_⟩
  intro x hx hR y hy
  have hK : x ∈ K := ⟨by simpa [mem_closedBall] using hR, hx⟩
  have hs : ε ≤ dist y x := le_of_not_gt (fun hh => h (mem_thickening_iff.mpr ⟨x,hK,hh⟩) hy)
  linarith [min_le_left (ε/10) (1/100:ℝ)]
end
end OMA.S_mo_153852

open Filter Topology OnePoint OMA.S_mo_153852

theorem sphereQuot_local {a b : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ a z)
    (hb : AnalyticAt ℂ b z) (hab : b z = 0 → a z ≠ 0) :
    ((sphereQuot a b z ≠ ∞ → ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ ∀ᶠ w in 𝓝 z, sphereQuot a b w = (h w : OnePoint ℂ)) ∧
     (sphereQuot a b z = ∞ → ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ h z = 0 ∧ ∀ᶠ w in 𝓝 z, (h w = 0 → sphereQuot a b w = ∞) ∧ (h w ≠ 0 → sphereQuot a b w = ((h w)⁻¹ : ℂ)))) := by
  constructor
  · intro hz
    have h : b z ≠ 0 := by intro e; simp [sphereQuot,e] at hz
    refine ⟨_, ha.div hb h, ?_⟩
    filter_upwards [hb.continuousAt.eventually_ne h] with w hw
    simp [sphereQuot,hw]
  · intro hz
    have h : b z = 0 := by by_contra e; simp [sphereQuot,e] at hz
    have h' := hab h
    refine ⟨_, hb.div ha h', by simp [h], ?_⟩
    filter_upwards [ha.continuousAt.eventually_ne h'] with w hw
    by_cases hwb : b w = 0 <;> simp [sphereQuot,hwb,hw]

theorem localQuotients_meromorphic {f : ℂ → OnePoint ℂ}
    (hf : ∀ z, ∃ a b : ℂ → ℂ, AnalyticAt ℂ a z ∧ AnalyticAt ℂ b z ∧ (b z = 0 → a z ≠ 0) ∧ f =ᶠ[𝓝 z] sphereQuot a b) :
    IsMeromorphicSphere f := by
  intro z
  obtain ⟨a,b,ha,hb,hab,he⟩ := hf z
  obtain ⟨h1,h2⟩ := sphereQuot_local ha hb hab
  have hz := he.eq_of_nhds
  rw [hz]
  constructor
  · intro h
    obtain ⟨g,hg,heq⟩ := h1 h
    exact ⟨g,hg,he.trans heq⟩
  · intro h
    obtain ⟨g,hg,h0,heq⟩ := h2 h
    refine ⟨g,hg,h0,?_⟩
    filter_upwards [he,heq] with w hw hg'
    rwa [hw]

namespace OMA.S_mo_153852
section
open Filter Topology
open Filter Topology Set
open Set Metric
noncomputable def gridPt (d : ℝ) (i j : ℤ) : ℂ := ⟨d*i,d*j⟩
end
end OMA.S_mo_153852

namespace OMA.S_mo_153852
section
open Filter Topology
open Filter Topology Set
open Set Metric
theorem grid_cover (z : ℂ) {d : ℝ} (hd : 0 < d) : ∃ i j : ℤ, ‖z-gridPt d i j‖ ≤ 2*d := by
  let i := ⌊z.re / d⌋
  let j := ⌊z.im / d⌋
  have hi := (le_div_iff₀ hd).mp (Int.floor_le (z.re / d))
  have hi' := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (z.re / d))
  have hj := (le_div_iff₀ hd).mp (Int.floor_le (z.im / d))
  have hj' := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (z.im / d))
  refine ⟨i,j,(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  change |z.re-d*(i:ℝ)| + |z.im-d*(j:ℝ)| ≤ 2*d
  dsimp [i,j]
  rw [abs_of_nonneg (by linarith : 0 ≤ z.re-d*(⌊z.re / d⌋:ℤ)),abs_of_nonneg (by linarith : 0 ≤ z.im-d*(⌊z.im / d⌋:ℤ))]
  linarith
end
end OMA.S_mo_153852

namespace OMA.S_mo_153852
section
open Filter Topology
open Filter Topology Set
open Set Metric
theorem lattice_gap {i k : ℤ} (h : i % 20 = k % 20) (hn : i ≠ k) : 20 ≤ |(i:ℝ)-k| := by
  rw [le_abs']
  have H : 20 ≤ k-i ∨ 20 ≤ i-k := by omega
  rcases H with H | H
  · left
    linarith [show (20:ℝ) ≤ (k:ℝ)-i by exact_mod_cast H]
  · right
    exact_mod_cast H
end
end OMA.S_mo_153852

namespace OMA.S_mo_153852
section
open Filter Topology
open Filter Topology Set
open Set Metric
theorem grid_gap {d : ℝ} (hd : 0 < d) {i j k l : ℤ} (h1 : i % 20 = k % 20) (h2 : j % 20 = l % 20) (hn : i ≠ k ∨ j ≠ l) : 20*d ≤ ‖gridPt d i j-gridPt d k l‖ := by
  rcases hn with h | h
  · apply le_trans _ (Complex.abs_re_le_norm _)
    change 20*d ≤ |d*(i:ℝ)-d*k|
    rw [←mul_sub,abs_mul,abs_of_pos hd,mul_comm 20]
    exact mul_le_mul_of_nonneg_left (lattice_gap h1 h) hd.le
  · apply le_trans _ (Complex.abs_im_le_norm _)
    change 20*d ≤ |d*(j:ℝ)-d*l|
    rw [←mul_sub,abs_mul,abs_of_pos hd,mul_comm 20]
    exact mul_le_mul_of_nonneg_left (lattice_gap h2 h) hd.le
end
end OMA.S_mo_153852

namespace OMA.S_mo_153852
section
open Filter Topology
open Filter Topology Set
open Set Metric
abbrev DiskKey := ℕ × ℤ × ℤ
end
end OMA.S_mo_153852

namespace OMA.S_mo_153852
section
open Filter Topology
open Filter Topology Set
open Set Metric
def diskColor (k : DiskKey) : Fin 3 × Fin 20 × Fin 20 := (Fin.ofNat 3 k.1, ⟨(k.2.1 % 20).toNat, by omega⟩, ⟨(k.2.2 % 20).toNat, by omega⟩)
end
end OMA.S_mo_153852

namespace OMA.S_mo_153852
section
open Filter Topology
open Filter Topology Set
open Set Metric
noncomputable def diskCenter (d : ℕ → ℝ) (k : DiskKey) := gridPt (d k.1) k.2.1 k.2.2
end
end OMA.S_mo_153852

namespace OMA.S_mo_153852
section
open Filter Topology
open Filter Topology Set
open Set Metric
def liveDisk (A : Set ℂ) (d : ℕ → ℝ) (k : DiskKey) : Prop := ∃ x ∈ A, (k.1:ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ k.1+1 ∧ ‖x-diskCenter d k‖ ≤ 2*d k.1
end
end OMA.S_mo_153852

open Filter Topology OnePoint OMA.S_mo_153852

theorem analytic_tsum_of_bound {U : Set ℂ} (ho : IsOpen U) {z : ℂ} (hz : z ∈ U)
    {u : ℕ → ℂ → ℂ} {M : ℕ → ℝ} (hM : Summable M)
    (hu : ∀ n, DifferentiableOn ℂ (u n) U) (hbd : ∀ n, ∀ x ∈ U, ‖u n x‖ ≤ M n) :
    AnalyticAt ℂ (fun w => ∑' n, u n w) z := by
  have hlim := tendstoUniformlyOn_tsum_nat hM hbd
  have hl := hlim.tendstoLocallyUniformlyOn
  have hd : DifferentiableOn ℂ (fun w => ∑' n, u n w) U := by
    apply hl.differentiableOn
    · filter_upwards [] with N
      exact DifferentiableOn.fun_sum fun i hi => hu i
    · exact ho
  exact hd.analyticAt (ho.mem_nhds hz)

namespace OMA.S_mo_153852
section
open Filter Topology
open Filter Topology Set
open Set Metric
theorem live_cover {A : Set ℂ} {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) {x : ℂ} (hx : x ∈ A) : ∃ k, liveDisk A d k ∧ ‖x-diskCenter d k‖ ≤ 2*d k.1 := by
  let n := ⌊‖x‖⌋₊
  obtain ⟨i,j,hh⟩ := grid_cover x (hd n)
  exact ⟨(n,i,j),⟨x,hx,Nat.floor_le (norm_nonneg _),(Nat.lt_floor_add_one _).le,hh⟩,hh⟩
end
end OMA.S_mo_153852

namespace OMA.S_mo_153852
section
open Filter Topology
open Filter Topology Set
open Set Metric
theorem live_avoids {A B : Set ℂ} {d : ℕ → ℝ} (hs : ∀ (n : ℕ) x, x ∈ A → ‖x‖ ≤ (n:ℝ)+1 → ∀ y ∈ B, 10*d n ≤ dist y x) {k : DiskKey} (hk : liveDisk A d k) {y : ℂ} (hy : y ∈ B) : 8*d k.1 ≤ ‖y-diskCenter d k‖ := by
  obtain ⟨x,hx,_,hR,hh⟩ := hk
  have h := dist_triangle y (diskCenter d k) x
  rw [dist_comm (diskCenter d k) x] at h
  simp only [dist_eq_norm] at h
  have H := hs k.1 x hx hR y hy
  rw [dist_eq_norm] at H
  linarith
end
end OMA.S_mo_153852

open Filter Topology OnePoint OMA.S_mo_153852

theorem diskDen_outer_ne {w c : ℂ} {r : ℝ} (hr : 0 < r) (h : 2*r ≤ ‖w-c‖) (n : ℕ) :
    1 + ((w-c)/(r : ℂ))^(n+1) ≠ 0 := by
  have ht : 2 ≤ ‖(w-c)/(r:ℂ)‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, le_div_iff₀ hr]; exact h
  intro he
  have he' : ((w-c)/(r:ℂ))^(n+1) = -1 := by linear_combination he
  have hh := congrArg norm he'
  rw [norm_pow, norm_neg, norm_one, pow_succ] at hh
  nlinarith [one_le_pow₀ (show 1 ≤ ‖(w-c)/(r:ℂ)‖ by linarith) (n:=n)]

theorem diskDen_inner_ne {w c : ℂ} {r : ℝ} (hr : 0 < r) (h : ‖w-c‖ ≤ r/2) (n : ℕ) :
    1 + ((w-c)/(r : ℂ))^(n+1) ≠ 0 := by
  have ht : ‖(w-c)/(r:ℂ)‖ ≤ 1/2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_le_iff₀ hr]; linarith
  intro he
  have he' : ((w-c)/(r:ℂ))^(n+1) = -1 := by linear_combination he
  have hh := congrArg norm he'
  rw [norm_pow, norm_neg, norm_one, pow_succ] at hh
  have hp := pow_le_one₀ (norm_nonneg ((w-c)/(r:ℂ))) (by linarith : ‖(w-c)/(r:ℂ)‖ ≤ 1) (n:=n)
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (norm_nonneg ((w-c)/(r:ℂ)))]

open Filter Topology OnePoint OMA.S_mo_153852

theorem geometric_half_summable : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) := by
  apply summable_geometric_of_norm_lt_one
  norm_num

section
open Filter Topology OnePoint
open OMA.S_mo_153852
open Filter Topology OnePoint OMA.S_mo_153852
theorem geometric_half_sum : ∑' n : ℕ, (1 / 2 : ℝ) ^ n = 2 := by
  rw [tsum_geometric_of_norm_lt_one]
  norm_num
  all_goals ((try intros) <;> (try gcongr) <;> first | (first | (assumption; done) | (rfl; done) | (exact le_rfl; done) | (gcongr; done) | (omega; done) | (linarith; done) | (nlinarith; done) | (positivity; done) | (ring; done) | (norm_num; done) | (grind; done)) | (simp_all [diskDen_inner_ne, geometric_half_summable, diskDen_outer_ne, live_avoids, live_cover]; done) | (aesop (add safe [diskDen_inner_ne, geometric_half_summable, diskDen_outer_ne, live_avoids, live_cover]); done))
end

open Filter Topology OnePoint OMA.S_mo_153852

open Filter Topology OnePoint OMA.S_mo_153852

namespace OMA.S_mo_153852
section
open Filter Topology
open Filter Topology Set
end
end OMA.S_mo_153852

namespace OMA.S_mo_153852
section
open Filter Topology
open Filter Topology Set
open Set Metric
end
end OMA.S_mo_153852

namespace OMA.S_mo_153852
section
open Filter Topology OnePoint
open OMA.S_mo_153852
open Filter Topology OnePoint OMA.S_mo_153852
noncomputable def indexedCut {ι : Type*} (D : ι → ℂ → ℂ) (z : ℂ) : OnePoint ℂ := by
  classical
  exact if ∃ i, D i z = 0 then ∞ else ↑(∑' i, (D i z)⁻¹)
end
end OMA.S_mo_153852

namespace OMA.S_mo_153852
section
open Filter Topology OnePoint
open OMA.S_mo_153852
open Filter Topology OnePoint OMA.S_mo_153852
theorem indexedCut_local {ι : Type*} [DecidableEq ι] {D : ι → ℂ → ℂ} {z : ℂ} (j : ι)
    (hD : AnalyticAt ℂ (D j) z)
    (hR : AnalyticAt ℂ (fun w => ∑' i, if i = j then 0 else (D i w)⁻¹) z)
    (hs : ∀ᶠ w in 𝓝 z, Summable (fun i => (D i w)⁻¹))
    (hn : ∀ᶠ w in 𝓝 z, ∀ i, i ≠ j → D i w ≠ 0) :
    ∃ a b : ℂ → ℂ, AnalyticAt ℂ a z ∧ AnalyticAt ℂ b z ∧ (b z = 0 → a z ≠ 0) ∧ indexedCut D =ᶠ[𝓝 z] sphereQuot a b := by
  classical
  let R := fun w => ∑' i, if i = j then 0 else (D i w)⁻¹
  refine ⟨fun w => 1 + R w * D j w,D j,analyticAt_const.add (hR.mul hD),hD,?_,?_⟩
  · intro h; simp [h]
  · filter_upwards [hs,hn] with w hs' hn'
    by_cases hj : D j w = 0
    · simp [indexedCut, sphereQuot, hj, show ∃ i, D i w = 0 from ⟨j,hj⟩]
    · have hne : ¬ ∃ i, D i w = 0 := by
        rintro ⟨i,hi⟩; by_cases e : i = j
        · subst i; exact hj hi
        · exact hn' i e hi
      simp only [indexedCut, sphereQuot, if_neg hne, if_neg hj, OnePoint.coe_eq_coe]
      rw [hs'.tsum_eq_add_tsum_ite j]
      change (D j w)⁻¹ + _ = (1 + _ * D j w) / D j w
      dsimp [R]; field_simp
end
end OMA.S_mo_153852

open Filter Topology

open OMA.S_mo_153852

open Filter Topology OMA.S_mo_153852

noncomputable def cutWeight (n : ℕ) : ℝ := (1/2:ℝ)^(n+4)

open Filter Topology OMA.S_mo_153852

theorem cutWeight_sum : HasSum cutWeight (1/8:ℝ) := by
  have h := geometric_half_summable.hasSum.mul_right ((1/2:ℝ)^4)
  rw [geometric_half_sum] at h
  norm_num at h ⊢
  apply h.congr
  intro n
  norm_num [cutWeight,pow_add]

theorem natCut_meromorphic {D : ℕ → ℂ → ℂ} (hD : ∀ i z, AnalyticAt ℂ (D i) z)
    (h : ∀ z, ∃ (j : ℕ) (U : Set ℂ), IsOpen U ∧ z ∈ U ∧ ∀ i, i ≠ j → ∀ w ∈ U, D i w ≠ 0 ∧ ‖(D i w)⁻¹‖ ≤ cutWeight i) : IsMeromorphicSphere (indexedCut D) := by
  apply localQuotients_meromorphic
  intro z
  obtain ⟨j,U,ho,hz,H⟩ := h z
  apply indexedCut_local j (hD j z)
  · apply analytic_tsum_of_bound ho hz cutWeight_sum.summable
    · intro n; by_cases e : n = j
      · simpa [e] using (differentiableOn_const : DifferentiableOn ℂ (fun _ : ℂ => (0:ℂ)) U)
      · simp only [if_neg e]; intro w hw; exact ((hD n w).inv (H n e w hw).1).differentiableAt.differentiableWithinAt
    · intro n w hw; by_cases e : n = j
      · simp [e,cutWeight]
      · simpa [e] using (H n e w hw).2
  · filter_upwards [ho.mem_nhds hz] with w hw
    apply cutWeight_sum.summable.of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ne_atTop j] with i hi
    exact (H i hi w hw).2
  · filter_upwards [ho.mem_nhds hz] with w hw i hi using (H i hi w hw).1

namespace OMA.S_mo_153852
section
open Filter Topology OnePoint
open OMA.S_mo_153852
open Filter Topology OnePoint OMA.S_mo_153852
open Set Filter Topology
theorem live_gap {A : Set ℂ} {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hle : ∀ n, d n ≤ 1/100) {k l : DiskKey} (hk : liveDisk A d k) (hl : liveDisk A d l) (hc : diskColor k = diskColor l) (hne : k ≠ l) : 9*d k.1 + 9*d l.1 ≤ ‖diskCenter d k - diskCenter d l‖ := by
  obtain ⟨n,i,j⟩ := k; obtain ⟨m,u,v⟩ := l
  have hn := congrArg (fun t : Fin 3 × Fin 20 × Fin 20 => t.1.val) hc
  change n % 3 = m % 3 at hn
  by_cases he : n = m
  · subst m
    have h1 := congrArg (fun t : Fin 3 × Fin 20 × Fin 20 => t.2.1.val) hc
    have h2 := congrArg (fun t : Fin 3 × Fin 20 × Fin 20 => t.2.2.val) hc
    change (i % 20).toNat = (u % 20).toNat at h1
    change (j % 20).toNat = (v % 20).toNat at h2
    have h3 : i ≠ u ∨ j ≠ v := by by_contra! h; obtain ⟨rfl,rfl⟩ := h; exact hne rfl
    have hg := grid_gap (hd n) (show i % 20 = u % 20 by omega) (show j % 20 = v % 20 by omega) h3
    change 9*d n + 9*d n ≤ ‖gridPt (d n) i j - gridPt (d n) u v‖
    linarith [hd n]
  · obtain ⟨x,hx,hxn,hxn',hxc⟩ := hk; obtain ⟨y,hy,hym,hym',hyc⟩ := hl
    dsimp only at hxn hxn' hym hym' hxc hyc ⊢
    let a := diskCenter d (n,i,j); let b := diskCenter d (m,u,v)
    have ht : ‖x-y‖ ≤ ‖x-a‖ + ‖a-b‖ + ‖y-b‖ := by
      have hxy : dist x y ≤ dist x a + dist a b + dist b y := by linarith [dist_triangle x a y, dist_triangle a b y]
      simpa [dist_eq_norm, norm_sub_rev b y] using hxy
    change 9*d n + 9*d m ≤ ‖a-b‖
    change ‖x-a‖ ≤ _ at hxc; change ‖y-b‖ ≤ _ at hyc
    have hnm : n+3 ≤ m ∨ m+3 ≤ n := by omega
    rcases hnm with h|h
    · have hh : (n:ℝ)+3 ≤ m := by exact_mod_cast h
      linarith [norm_sub_norm_le y x, norm_sub_rev y x, hle n, hle m]
    · have hh : (m:ℝ)+3 ≤ n := by exact_mod_cast h
      linarith [norm_sub_norm_le x y, hle n, hle m]
end
end OMA.S_mo_153852

namespace OMA.S_mo_153852
section
open Filter Topology OnePoint
open OMA.S_mo_153852
open Filter Topology OnePoint OMA.S_mo_153852
open Set Filter Topology
noncomputable def keyEquiv : ℕ ≃ DiskKey := (Denumerable.eqv _).symm
end
end OMA.S_mo_153852

namespace OMA.S_mo_153852
section
open Filter Topology OnePoint
open OMA.S_mo_153852
open Filter Topology OnePoint OMA.S_mo_153852
open Set Filter Topology
abbrev ColorCode := Fin 3 × Fin 20 × Fin 20
end
end OMA.S_mo_153852

namespace OMA.S_mo_153852
section
open Filter Topology OnePoint
open OMA.S_mo_153852
open Filter Topology OnePoint OMA.S_mo_153852
open Set Filter Topology
noncomputable def colorDen (A : Set ℂ) (d : ℕ → ℝ) (c : ColorCode) (n : ℕ) (z : ℂ) : ℂ := by
  classical
  let k := keyEquiv n
  exact if liveDisk A d k ∧ diskColor k = c then 1 + ((z-diskCenter d k)/((4*d k.1:ℝ):ℂ))^(n+4+1) else (2:ℂ)^(n+4)
end
end OMA.S_mo_153852

namespace OMA.S_mo_153852
section
open Filter Topology OnePoint
open OMA.S_mo_153852
open Filter Topology OnePoint OMA.S_mo_153852
theorem colorDen_analytic (A : Set ℂ) (d : ℕ → ℝ) (c : ColorCode) (n : ℕ) (z : ℂ) : AnalyticAt ℂ (colorDen A d c n) z := by
  classical
  unfold colorDen
  dsimp only
  split <;> fun_prop
end
end OMA.S_mo_153852

namespace OMA.S_mo_153852
section
open Filter Topology OnePoint
open OMA.S_mo_153852
open Filter Topology OnePoint OMA.S_mo_153852
theorem colorDen_outer {A : Set ℂ} {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) {c : ColorCode} {n : ℕ} {w : ℂ} (h : liveDisk A d (keyEquiv n) → diskColor (keyEquiv n) = c → 8*d (keyEquiv n).1 ≤ ‖w-diskCenter d (keyEquiv n)‖) : colorDen A d c n w ≠ 0 ∧ ‖(colorDen A d c n w)⁻¹‖ ≤ cutWeight n := by
  classical
  unfold colorDen
  dsimp only
  split
  next ha =>
    have hr : 0 < 4*d (keyEquiv n).1 := by simp_all
    have hb : 2*(4*d (keyEquiv n).1) ≤ ‖w-diskCenter d (keyEquiv n)‖ := by linarith [h ha.1 ha.2]
    exact ⟨diskDen_outer_ne hr hb _,diskCut_outer hr hb _⟩
  next =>
    constructor
    · simp
    · simp [cutWeight, one_div, inv_pow]
end
end OMA.S_mo_153852

namespace OMA.S_mo_153852
section
open Filter Topology OnePoint
open OMA.S_mo_153852
open Filter Topology OnePoint OMA.S_mo_153852
theorem colorDen_inner {A : Set ℂ} {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) {c : ColorCode} {n : ℕ} {w : ℂ} (hl : liveDisk A d (keyEquiv n)) (hc : diskColor (keyEquiv n) = c) (hw : ‖w-diskCenter d (keyEquiv n)‖ ≤ 2*d (keyEquiv n).1) : colorDen A d c n w ≠ 0 ∧ ‖(colorDen A d c n w)⁻¹-1‖ ≤ cutWeight n := by
  classical
  simp only [colorDen, if_pos (And.intro hl hc)]
  have hr : 0 < 4*d (keyEquiv n).1 := by simp_all
  have hb : ‖w-diskCenter d (keyEquiv n)‖ ≤ (4*d (keyEquiv n).1)/2 := by linarith
  exact ⟨diskDen_inner_ne hr hb _,diskCut_inner hr hb _⟩
end
end OMA.S_mo_153852

namespace OMA.S_mo_153852
section
open Filter Topology OnePoint
open OMA.S_mo_153852
open Filter Topology OnePoint OMA.S_mo_153852
open Set Metric Topology
end
end OMA.S_mo_153852

namespace OMA.S_mo_153852
section
open Filter Topology OnePoint
open OMA.S_mo_153852
open Filter Topology OnePoint OMA.S_mo_153852
open Set Metric Topology
theorem local_margin {A : Set ℂ} {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hle : ∀ n, d n ≤ 1/100) (z : ℂ) : ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ ball z ε, ∀ k, liveDisk A d k → 9*d k.1 ≤ ‖z-diskCenter d k‖ → 8*d k.1 ≤ ‖w-diskCenter d k‖ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (‖z‖+2)
  obtain ⟨m,hm,hmin⟩ := Finset.exists_min_image (Finset.range (N+1)) d ⟨0,by simp⟩
  refine ⟨d m,hd m,?_⟩
  intro w hw k hk h9
  have hzw := Metric.mem_ball.mp hw
  rw [dist_comm,dist_eq_norm] at hzw
  have ht := dist_triangle z w (diskCenter d k)
  simp only [dist_eq_norm] at ht
  by_cases hh : k.1 ≤ N
  · have he := hmin k.1 (Finset.mem_range.mpr (by omega))
    linarith
  · obtain ⟨x,hx,hx1,hx2,hxc⟩ := hk
    have hlt : (N:ℝ) < k.1 := by exact_mod_cast (lt_of_not_ge hh)
    have ht' := dist_triangle x (diskCenter d k) z
    rw [dist_comm (diskCenter d k) z] at ht'
    simp only [dist_eq_norm] at ht'
    linarith [norm_sub_norm_le x z, hle m, hle k.1]
end
end OMA.S_mo_153852

open OMA.S_mo_153852 Metric Set

theorem cut_value_mem {D : ℕ → ℂ → ℂ} {w c : ℂ} {g : ℕ → ℂ} (hg : HasSum g c) (hn : ∀ i, D i w ≠ 0) (h : ∀ i, ‖(D i w)⁻¹ - g i‖ ≤ cutWeight i) : indexedCut D w ∈ ((↑) : ℂ → OnePoint ℂ) '' closedBall c (1/8) := by
  let r := fun i => (D i w)⁻¹ - g i
  have hr : Summable r := cutWeight_sum.summable.of_norm_bounded h
  have hb : ‖∑' i, r i‖ ≤ 1/8 := tsum_of_norm_bounded cutWeight_sum h
  have hv : HasSum (fun i => (D i w)⁻¹) ((∑' i, r i) + c) := (hr.hasSum.add hg).congr (by intro i; simp [r])
  refine ⟨(∑' i, r i) + c, ?_, ?_⟩
  · change dist ((∑' i, r i) + c) c ≤ 1/8
    simpa [dist_eq_norm] using hb
  · simp [indexedCut, not_exists.mpr hn,hv.tsum_eq]

theorem cut_images_disjoint {f : ℂ → OnePoint ℂ} {a b : Set ℂ}
    (h1 : ∀ x ∈ a, f x ∈ ((↑) : ℂ → OnePoint ℂ) '' closedBall (1:ℂ) (1/8))
    (h0 : ∀ x ∈ b, f x ∈ ((↑) : ℂ → OnePoint ℂ) '' closedBall (0:ℂ) (1/8)) : Disjoint (closure (f '' a)) (closure (f '' b)) := by
  have H (c : ℂ) : IsClosed (((↑) : ℂ → OnePoint ℂ) '' closedBall c (1/8)) := ((isCompact_closedBall c _).image OnePoint.continuous_coe).isClosed
  apply Disjoint.mono (closure_minimal (by rintro _ ⟨x,hx,rfl⟩; exact h1 x hx) (H 1)) (closure_minimal (by rintro _ ⟨x,hx,rfl⟩; exact h0 x hx) (H 0))
  rw [Set.disjoint_image_iff OnePoint.coe_injective]
  apply closedBall_disjoint_closedBall
  norm_num [dist_eq_norm]

open OMA.S_mo_153852 Metric Set

theorem color_inside_value {A : Set ℂ} {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hle : ∀ n, d n ≤ 1/100) {c : ColorCode} {w : ℂ} {j : ℕ} (hj : liveDisk A d (keyEquiv j)) (hc : diskColor (keyEquiv j) = c) (hw : ‖w-diskCenter d (keyEquiv j)‖ ≤ 2*d (keyEquiv j).1) : indexedCut (colorDen A d c) w ∈ ((↑) : ℂ → OnePoint ℂ) '' closedBall (1:ℂ) (1/8) := by
  have H := colorDen_inner hd hj hc hw
  have H' (i : ℕ) (hi : i ≠ j) := @colorDen_outer A d hd c i w (by
    intro hl hlc
    have gap := live_gap hd hle hj hl (hc.trans hlc.symm) (keyEquiv.injective.ne hi.symm)
    have T := dist_triangle (diskCenter d (keyEquiv j)) w (diskCenter d (keyEquiv i))
    rw [dist_comm (diskCenter d (keyEquiv j)) w] at T
    simp only [dist_eq_norm] at T
    linarith [hd (keyEquiv i).1, hd (keyEquiv j).1])
  apply cut_value_mem (hasSum_ite_eq j (1:ℂ))
  · intro i; by_cases e : i = j
    · subst i; exact H.1
    · exact (H' i e).1
  · intro i; by_cases e : i = j
    · subst i; simpa using H.2
    · simpa [e] using (H' i e).2

theorem color_outside_value {A B : Set ℂ} {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hs : ∀ (n : ℕ) x, x ∈ A → ‖x‖ ≤ (n:ℝ)+1 → ∀ y ∈ B, 10*d n ≤ dist y x) (c : ColorCode) {w : ℂ} (hw : w ∈ B) : indexedCut (colorDen A d c) w ∈ ((↑) : ℂ → OnePoint ℂ) '' closedBall (0:ℂ) (1/8) := by
  have H (i : ℕ) := @colorDen_outer A d hd c i w (fun hl _ => live_avoids hs hl hw)
  apply cut_value_mem (g := fun _ => 0) hasSum_zero (fun i => (H i).1)
  intro i; simpa using (H i).2

open OMA.S_mo_153852 Set

theorem closedTests_core : ClosedTests := by
  classical
  intro A B hA hB hab
  choose d hd hle hs using fun n : ℕ => bounded_layer_radius hA hB hab ((n:ℝ)+1)
  let a (c : ColorCode) : Set ℂ := {w | ∃ j : ℕ, liveDisk A d (keyEquiv j) ∧ diskColor (keyEquiv j) = c ∧ ‖w - diskCenter d (keyEquiv j)‖ ≤ 2*d (keyEquiv j).1}
  refine ⟨Finset.univ.image a,{B},?_,?_,?_⟩
  · intro w hw
    obtain ⟨k,hk,hwk⟩ := live_cover hd hw
    refine mem_iUnion₂.mpr ⟨a (diskColor k),Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,?_⟩
    exact ⟨keyEquiv.symm k,by simpa using hk,by simp,by simpa using hwk⟩
  · simp
  · intro s h t ht
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp h
    obtain rfl := Finset.mem_singleton.mp ht
    have hm : IsMeromorphicSphere (indexedCut (colorDen A d c)) := by
      apply natCut_meromorphic (colorDen_analytic A d c)
      intro z
      obtain ⟨ε,hε,Hε⟩ := local_margin (A := A) hd hle z
      have E : ∃ j : ℕ, ∀ i, i ≠ j → liveDisk A d (keyEquiv i) → diskColor (keyEquiv i) = c → 9*d (keyEquiv i).1 ≤ ‖z-diskCenter d (keyEquiv i)‖ := by
        by_cases h : ∃ j : ℕ, liveDisk A d (keyEquiv j) ∧ diskColor (keyEquiv j) = c ∧ ‖z-diskCenter d (keyEquiv j)‖ < 9*d (keyEquiv j).1
        · obtain ⟨j,hj,hc,hz⟩ := h
          refine ⟨j,fun i hi hl hlc => ?_⟩
          have gap := live_gap hd hle hj hl (hc.trans hlc.symm) (keyEquiv.injective.ne hi.symm)
          have T := dist_triangle (diskCenter d (keyEquiv j)) z (diskCenter d (keyEquiv i))
          rw [dist_comm (diskCenter d (keyEquiv j)) z] at T
          simp only [dist_eq_norm] at T
          linarith
        · exact ⟨0,fun i _ hl hc => le_of_not_gt (fun hz => h ⟨i,hl,hc,hz⟩)⟩
      obtain ⟨j,hj⟩ := E
      refine ⟨j,Metric.ball z ε,Metric.isOpen_ball,Metric.mem_ball_self hε,?_⟩
      intro i hi w hw
      apply colorDen_outer hd
      intro hl hc
      exact Hε w hw (keyEquiv i) hl (hj i hi hl hc)
    refine ⟨_,sphere_analytic_cont hm,hm,cut_images_disjoint ?_ ?_⟩
    · rintro w ⟨j,hj,hc,hw⟩
      exact color_inside_value hd hle hj hc hw
    · intro w hw
      exact color_outside_value hd hs c hw

theorem OMA.solution : type_of% @OMA.S_mo_153852.main := by
  exact main_of_core_bridge closedTests_core
