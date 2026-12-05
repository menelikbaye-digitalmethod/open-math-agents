import OMAStatements.S_arxiv_2201_04372
import Mathlib

open MvPolynomial Filter Set Topology OMA.S_arxiv_2201_04372

namespace QuotientsOfForms

variable {p : ℕ} [hp : Fact p.Prime] {m d : ℕ} {F : MvPolynomial (Fin m) ℤ}

lemma eval_scale (hF : F.IsHomogeneous d) (a : ℤ) (x : Fin m → ℤ) :
    eval (fun i => a*x i) F = a^d * eval x F := by
  classical
  simp only [eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hh := hF (Finsupp.mem_support_iff.mp ht)
  rw [Finsupp.weight_apply] at hh
  simp only [Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at hh
  have ht' : ∑ i, t i = d := by
    rw [← hh]
    exact (Finset.sum_subset (Finset.subset_univ _) (by
      intro i _ hi
      exact Finsupp.notMem_support_iff.mp hi)).symm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ht']
  ring

lemma scale_rat (hF : F.IsHomogeneous d) {r : ℚ_[p]} (hr : r ∈ ratios p F)
    (q : ℚ) (hq : q ≠ 0) : r*(q:ℚ_[p])^d ∈ ratios p F := by
  obtain ⟨x,y,hx,hy,rfl⟩ := hr
  refine ⟨fun i => q.num*x i, fun i => (q.den:ℤ)*y i, ?_, ?_, ?_⟩
  all_goals rw [eval_scale hF]
  · exact mul_ne_zero (pow_ne_zero _ (Rat.num_ne_zero.mpr hq)) hx
  · exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q.den_nz)) hy
  · rw [eval_scale hF]
    push_cast
    rw [Rat.cast_def q, div_pow]
    ring

noncomputable def near (p : ℕ) [Fact p.Prime] (e : ℝ) (c : ℚ) : Set ℚ_[p] :=
  {z | ‖z - (c:ℚ_[p])‖ < e*‖(c:ℚ_[p])‖}

lemma near_open (e : ℝ) (c : ℚ) : IsOpen (near p e c) :=
  isOpen_lt (by fun_prop) continuous_const

lemma power_precision (hd : 0 < d) : ∃ k : ℕ, ∀ t : ℚ_[p], ‖t-1‖ < (p:ℝ)^(-(k:ℤ)) →
    ∃ u : ℚ_[p], u ≠ 0 ∧ u^d = t := by
  have hm := (hasStrictDerivAt_pow d (1:ℚ_[p])).map_nhds_eq (by simp [Nat.ne_of_gt hd])
  have h := Filter.image_mem_map (m := fun u : ℚ_[p] => u^d)
    (show {u : ℚ_[p] | u ≠ 0} ∈ 𝓝 1 from isOpen_ne.mem_nhds one_ne_zero)
  rw [hm,one_pow] at h
  obtain ⟨e, he, hh⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one he (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt : (1:ℝ) < p))
  refine ⟨k,fun t ht => hh ?_⟩
  simpa [Metric.mem_ball,dist_eq_norm,inv_pow] using ht.trans (by simpa using hk)

lemma scale_annulus (hd : 0 < d) {y : ℚ_[p]} (hy : y ≠ 0) :
    ∃ z w : ℚ_[p], (p:ℝ)^(-(d:ℤ)) ≤ ‖z‖ ∧ ‖z‖ ≤ 1 ∧ w ≠ 0 ∧ y = z*w^d := by
  let v := y.valuation
  let w : ℚ_[p] := (p:ℚ_[p])^(v/(d:ℤ))
  have hp0 : (p:ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hw : w ≠ 0 := zpow_ne_zero _ hp0
  have hn : ‖y/w^d‖ = (p:ℝ)^(-(v % (d:ℤ))) := by
    rw [norm_div, norm_pow, Padic.norm_eq_zpow_neg_valuation hy]
    simp only [w, norm_zpow, Padic.norm_p, inv_zpow, ← zpow_neg, ← zpow_natCast,
      ← zpow_mul, ← zpow_sub₀ (by exact_mod_cast hp.out.ne_zero : (p:ℝ) ≠ 0)]
    congr 1
    dsimp [v]
    have := Int.emod_add_mul_ediv y.valuation (d:ℤ)
    linarith
  refine ⟨y/w^d,w,?_,?_,hw,by field_simp⟩
  · rw [hn]
    apply zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_le)
    have := Int.emod_lt_of_pos v (by exact_mod_cast hd : (0:ℤ) < d)
    omega
  · rw [hn]
    apply zpow_le_one_of_nonpos₀ (by exact_mod_cast hp.out.one_le)
    exact neg_nonpos.mpr (Int.emod_nonneg _ (by exact_mod_cast hd.ne'))


lemma finite_cover (hd : 0 < d) {e : ℝ} (he : 0 < e) :
    ∃ S : Finset ℚ, 0 ∉ S ∧ ∀ y : ℚ_[p], y ≠ 0 →
      ∃ c ∈ S, ∃ z ∈ near p e c, ∃ w : ℚ_[p], w ≠ 0 ∧ y = z*w^d := by
  classical
  let L := (p:ℝ)^(-(d:ℤ))
  let A := Metric.closedBall (0:ℚ_[p]) 1 ∩ {z | L ≤ ‖z‖}
  have hcomp : IsCompact A := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hcov : A ⊆ ⋃ c : ℚ, near p e c := by
    intro z hz
    have hz0 : z ≠ 0 := by
      have hl : 0 < L := by dsimp [L]; exact zpow_pos (by exact_mod_cast hp.out.pos) _
      have := hz.2
      intro h; simp [h] at this; linarith
    let U := {v : ℚ_[p] | ‖z-v‖ < e*‖v‖}
    have ho : IsOpen U := isOpen_lt (by fun_prop) (by fun_prop)
    have hzU : z ∈ U := by simpa [U] using mul_pos he (norm_pos_iff.mpr hz0)
    obtain ⟨q,hq⟩ := (Padic.denseRange_ratCast p).exists_mem_open ho ⟨z,hzU⟩
    exact Set.mem_iUnion.mpr ⟨q,hq⟩
  obtain ⟨S,hS⟩ := hcomp.elim_finite_subcover _ (near_open e) hcov
  refine ⟨S.erase 0, Finset.notMem_erase _ _, ?_⟩
  intro y hy
  obtain ⟨z,w,hlo,hhi,hw,hyz⟩ := scale_annulus hd hy
  have hz : z ∈ A := ⟨by simpa [Metric.mem_closedBall,dist_eq_norm] using hhi,hlo⟩
  obtain ⟨c,hc,hcz⟩ := Set.mem_iUnion₂.mp (hS hz)
  have hc0 : c ≠ 0 := by rintro rfl; exact (not_lt_of_ge (norm_nonneg z)) (by simpa [near] using hcz)
  exact ⟨c,Finset.mem_erase.mpr ⟨hc0,hc⟩,z,hcz,w,hw,hyz⟩

lemma power_orbit_closure (hF : F.IsHomogeneous d) {r : ℚ_[p]} (hr : r ∈ ratios p F)
    (a : ℚ_[p]) : r*a^d ∈ closure (ratios p F) := by
  have hmap : Set.MapsTo (fun t : ℚ_[p] => r*t^d)
      (Set.range ((↑) : ℚ → ℚ_[p]) ∩ {0}ᶜ) (ratios p F) := by
    rintro _ ⟨⟨q,rfl⟩,hq⟩
    exact scale_rat hF hr q (by rintro rfl; simp at hq)
  have hden := (Padic.denseRange_ratCast p).inter_of_isOpen_right
    (dense_compl_singleton (0:ℚ_[p])) isOpen_compl_singleton
  exact hmap.closure (by fun_prop) (hden a)

lemma factor_near {c : ℚ} (hc : c ≠ 0) {k : ℕ}
    (hk : ∀ t : ℚ_[p], ‖t-1‖ < (p:ℝ)^(-(k:ℤ)) → ∃ u : ℚ_[p], u ≠ 0 ∧ u^d = t)
    {s : ℚ_[p]} (hs : s ∈ near p ((p:ℝ)^(-(k:ℤ))) c) :
    ∃ u : ℚ_[p], u ≠ 0 ∧ s = (c:ℚ_[p])*u^d := by
  have hc' : (c:ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr hc
  obtain ⟨u,hu,ht⟩ := hk (s/c) (by
    rw [div_sub_one hc',norm_div]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hc')).mpr hs)
  exact ⟨u,hu,by rw [ht]; field_simp⟩

lemma ball_test {a b : ℤ} (hb : b ≠ 0) (c : ℚ) (e : ℝ) :
    (a:ℚ_[p]) / (b:ℚ_[p]) ∈ near p e c ↔
      ‖(a:ℚ_[p])-(c:ℚ_[p])*(b:ℚ_[p])‖ < e*‖(c:ℚ_[p])*(b:ℚ_[p])‖ := by
  change ‖(a:ℚ_[p])/(b:ℚ_[p]) - (c:ℚ_[p])‖ < _ ↔ _
  have h : (b:ℚ_[p]) ≠ 0 := by exact_mod_cast hb
  rw [div_sub' h,norm_div,div_lt_iff₀ (norm_pos_iff.mpr h),norm_mul,mul_assoc,mul_comm (b:ℚ_[p]) (c:ℚ_[p])]

end QuotientsOfForms

open QuotientsOfForms

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_04372.main := by
  intro p hp d hd
  obtain ⟨k,hk⟩ := power_precision (p := p) hd
  let e := (p:ℝ)^(-(k:ℤ))
  have he : 0 < e := by dsimp [e]; exact zpow_pos (by exact_mod_cast hp.out.pos) _
  obtain ⟨S,hS0,hcover⟩ := finite_cover (p := p) hd he
  refine ⟨S,k,hS0,?_⟩
  intro m F hF
  constructor
  · intro h c hc
    have hcn : c ≠ 0 := fun h => hS0 (h ▸ hc)
    have hcnear : (c:ℚ_[p]) ∈ near p e c := by
      simpa [near] using mul_pos he (norm_pos_iff.mpr (Rat.cast_ne_zero.mpr hcn : (c:ℚ_[p]) ≠ 0))
    obtain ⟨r,⟨x,y,hx,hy,rfl⟩,hr⟩ := h.exists_mem_open (near_open e c) ⟨_,hcnear⟩
    exact ⟨x,y,hx,hy,(ball_test hy c e).mp hr⟩
  · intro h
    apply Dense.of_closure
    apply (dense_compl_singleton (0:ℚ_[p])).mono
    intro y hy
    obtain ⟨c,hc,z,hz,w,hw,hyz⟩ := hcover y hy
    have hc0 : c ≠ 0 := fun hc' => hS0 (hc' ▸ hc)
    obtain ⟨x,v,hx,hv,ht⟩ := h c hc
    let r := (eval x F : ℚ_[p])/(eval v F : ℚ_[p])
    have hr : r ∈ ratios p F := ⟨x,v,hx,hv,rfl⟩
    obtain ⟨b,hb,hrb⟩ := factor_near hc0 hk ((ball_test hv c e).mpr ht)
    obtain ⟨a,ha,hza⟩ := factor_near hc0 hk hz
    have hid : y = r*(a*w/b)^d := by
      change r = _ at hrb
      rw [hyz,hza,hrb,div_pow,mul_pow]
      field_simp
    rw [hid]
    exact power_orbit_closure hF hr _
