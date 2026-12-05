import OMAStatements.S_mo_409010
import Mathlib

namespace OMA.P_mo_409010

open scoped Pointwise
open Set

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [Module ℂ X] [ContinuousSMul ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
  [LocallyConvexSpace ℝ X]

private theorem norm_bound_of_real_bound {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [Module ℂ E] {S : Set E} (hS : Balanced ℂ S) {l : E →L[ℂ] ℂ} {r : ℝ}
    (hr : 0 < r) (hl : ∀ z ∈ S, (l z).re < r) :
    ∀ z ∈ S, ‖l z‖ < r := by
  intro z hz
  by_cases h0 : l z = 0
  · simpa [h0] using hr
  let a : ℂ := star (l z) / (‖l z‖ : ℂ)
  have hn : ‖l z‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have ha : ‖a‖ = 1 := by
    simp [a, hn]
  have ham : a * l z = (‖l z‖ : ℂ) := by
    have hn' : (‖l z‖ : ℂ) ≠ 0 := by exact_mod_cast hn
    change star (l z) / (‖l z‖ : ℂ) * l z = _
    rw [div_mul_eq_mul_div, ← starRingEnd_apply, Complex.conj_mul', pow_two, mul_div_cancel_right₀ _ hn']
  have hh := hl (a • z) (hS.smul_mem ha.le hz)
  rw [map_smul, smul_eq_mul, ham, Complex.ofReal_re] at hh
  exact hh

private theorem approximation (T B : Set X) (hTc : IsCompact T) (hTv : Convex ℝ T)
    (hTb : Balanced ℂ T) (hBc : IsClosed B) (hBv : Convex ℝ B)
    (hBb : Balanced ℂ B) (hBa : Absorbent ℂ B)
    (f : X →ₗ[ℂ] ℂ) (hfT : ContinuousOn f T) (hfB : ∀ x ∈ B, ‖f x‖ ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : X →L[ℂ] ℂ, (∀ x ∈ B, ‖g x‖ ≤ 1) ∧
      ∃ r : ℝ, r < ε ∧ ∀ x ∈ T, ‖f x - g x‖ ≤ r := by
  by_cases hT : T = ∅
  · exact ⟨0, by simp, 0, hε, by simp [hT]⟩
  have hT0 : 0 ∈ T := hTb.zero_mem (Set.nonempty_iff_ne_empty.mpr hT)
  have hB0 : 0 ∈ B := hBa.zero_mem
  obtain ⟨M, hM⟩ := hTc.exists_bound_of_continuousOn hfT
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 hT0)

  -- Shrink the original functional slightly to obtain a strict bound on the barrel.
  let δ : ℝ := min (1 / 2) (ε / (4 * (M + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ₁ : δ ≤ 1 / 2 := min_le_left _ _
  have hδM : δ * M ≤ ε / 4 := by
    have h := (le_div_iff₀ (show 0 < 4 * (M + 1) by positivity)).mp
      (show δ ≤ ε / (4 * (M + 1)) from min_le_right _ _)
    nlinarith only [h, hδ]
  let c : ℂ := ((1 - δ : ℝ) : ℂ)
  let f' : X →ₗ[ℂ] ℂ := c • f
  have hc : ‖c‖ = 1 - δ := by
    change ‖((1 - δ : ℝ) : ℂ)‖ = 1 - δ
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hδ₁])]
  have hf'B (b : X) (hb : b ∈ B) : ‖f' b‖ < 1 := by
    change ‖c * f b‖ < 1
    rw [norm_mul, hc]
    calc
      _ ≤ (1 - δ) * 1 := mul_le_mul_of_nonneg_left (hfB b hb) (by linarith only [hδ₁])
      _ < 1 := by linarith only [hδ]
  have hf'err (t : X) (ht : t ∈ T) : ‖f t - f' t‖ ≤ ε / 4 := by
    have heq : f t - f' t = (δ : ℂ) * f t := by
      change f t - c * f t = _
      push_cast [c]
      ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    exact (mul_le_mul_of_nonneg_left (hM t ht) hδ.le).trans hδM

  -- Separate the sum of the horizontal barrel and the scaled compact graph from (0, 1).
  let k : ℂ := ((4 / ε : ℝ) : ℂ)
  let graph : X →ₗ[ℂ] X × ℂ := k • (LinearMap.id.prod f')
  have graph_apply (x : X) : graph x = k • (x, f' x) := rfl
  let R : Set (X × ℂ) := B ×ˢ {(0 : ℂ)}
  let G : Set (X × ℂ) := graph '' T
  let K : Set (X × ℂ) := R + G
  have hRc : IsClosed R := hBc.prod isClosed_singleton
  have hRv : Convex ℝ R := hBv.prod (convex_singleton _)
  have hRb : Balanced ℂ R := by
    apply balanced_iff_smul_mem.mpr
    intro a ha z hz
    have hz0 : z.2 = 0 := hz.2
    refine ⟨hBb.smul_mem ha hz.1, ?_⟩
    change a • z.2 ∈ {(0 : ℂ)}
    simp [hz0]
  have hGc : IsCompact G := by
    apply hTc.image_of_continuousOn
    change ContinuousOn (fun x : X => k • (x, c * f x)) T
    have hscaled : ContinuousOn (fun x => c * f x) T :=
      (continuousOn_const : ContinuousOn (fun _ : X => c) T).mul hfT
    have hpair : ContinuousOn (fun x => (x, c * f x)) T := continuousOn_id.prodMk hscaled
    exact (continuousOn_const : ContinuousOn (fun _ : X => k) T).smul hpair
  have hGv : Convex ℝ G := hTv.linear_image (graph.restrictScalars ℝ)
  have hGb : Balanced ℂ G := by
    apply balanced_iff_smul_mem.mpr
    rintro a ha _ ⟨x, hx, rfl⟩
    exact ⟨a • x, hTb.smul_mem ha hx, graph.map_smul a x⟩
  have hKc : IsClosed K := hRc.add_right_of_isCompact hGc
  have hKv : Convex ℝ K := hRv.add hGv
  have hKb : Balanced ℂ K := hRb.add hGb
  have hR0 : 0 ∈ R := ⟨hB0, rfl⟩
  have hG0 : 0 ∈ G := ⟨0, hT0, map_zero graph⟩
  have hK0 : 0 ∈ K := by
    simpa using Set.add_mem_add hR0 hG0
  let p : X × ℂ := (0, 1)
  have hp : p ∉ K := by
    rintro ⟨z, hz, _, ⟨x, _, rfl⟩, heq⟩
    change z + k • (x, f' x) = p at heq
    have hz0 : z.2 = 0 := hz.2
    have h₁ : z.1 + k • x = 0 := congrArg Prod.fst heq
    have h₂ : z.2 + k * f' x = 1 := congrArg Prod.snd heq
    have hfx : f' (k • x) = 1 := by
      rw [map_smul, smul_eq_mul]
      simpa [hz0] using h₂
    have hkx : k • x = -z.1 := by
      simpa [eq_neg_iff_add_eq_zero, add_comm] using h₁
    have hbad := hf'B (-z.1) (hBb.neg_mem_iff.mpr hz.1)
    rw [← hkx, hfx, norm_one] at hbad
    exact (lt_irrefl _ hbad)
  obtain ⟨l, r, hl, hlp⟩ :=
    RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hKv hKc hp
  have hr : 0 < r := by simpa using hl 0 hK0
  have hnorm := norm_bound_of_real_bound hKb hr hl
  have hlp' : r < ‖l p‖ := hlp.trans_le (Complex.re_le_norm _)
  have hnpos : 0 < ‖l p‖ := hr.trans hlp'
  have hlpos : l p ≠ 0 := norm_ne_zero_iff.mp hnpos.ne'

  -- Normalize the separating functional, then restrict its negative to the horizontal axis.
  let F : X × ℂ →L[ℂ] ℂ := (l p)⁻¹ • l
  have hFp : F p = 1 := by
    change (l p)⁻¹ * l p = 1
    exact inv_mul_cancel₀ hlpos
  have hF (z : X × ℂ) (hz : z ∈ K) : ‖F z‖ < 1 := by
    change ‖(l p)⁻¹ * l z‖ < 1
    rw [norm_mul, norm_inv, inv_mul_eq_div]
    exact (div_lt_one hnpos).mpr ((hnorm z hz).trans hlp')
  let g : X →L[ℂ] ℂ := -(F.comp (ContinuousLinearMap.inl ℂ X ℂ))
  have hg (x : X) : g x = -F (x, 0) := rfl
  refine ⟨g, ?_, ε / 2, by linarith only [hε], ?_⟩
  · intro b hb
    have hbR : (b, (0 : ℂ)) ∈ R := ⟨hb, rfl⟩
    have hbK : (b, (0 : ℂ)) ∈ K := by simpa using Set.add_mem_add hbR hG0
    rw [hg, norm_neg]
    exact (hF _ hbK).le
  · intro x hx
    have hxG : graph x ∈ G := ⟨x, hx, rfl⟩
    have hxK : graph x ∈ K := by simpa using Set.add_mem_add hR0 hxG
    have hsplit : F (x, f' x) = f' x - g x := by
      have heq : (x, f' x) = (x, (0 : ℂ)) + f' x • p := by ext <;> simp [p]
      rw [heq, map_add, map_smul, hFp, smul_eq_mul, mul_one, hg, sub_neg_eq_add, add_comm]
    have hk : ‖k‖ = 4 / ε := by
      change ‖((4 / ε : ℝ) : ℂ)‖ = 4 / ε
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hxerr := hF _ hxK
    rw [graph_apply, map_smul, smul_eq_mul, norm_mul, hk, hsplit] at hxerr
    have hxerr' : ‖f' x - g x‖ < ε / 4 := by
      calc
        _ = (ε / 4) * ((4 / ε) * ‖f' x - g x‖) := by
          field_simp
        _ < (ε / 4) * 1 := mul_lt_mul_of_pos_left hxerr (by positivity)
        _ = ε / 4 := mul_one _
    calc
      ‖f x - g x‖ = ‖(f x - f' x) + (f' x - g x)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖f x - f' x‖ + ‖f' x - g x‖ := norm_add_le _ _
      _ ≤ ε / 2 := by linarith only [hf'err x hx, hxerr']

end OMA.P_mo_409010

theorem OMA.solution : type_of% @OMA.S_mo_409010.main := by
  intro X _ _ _ _ _ _ T B f hTb hTv hTc hBc hBv hBb hBa hfT hfB ε hε
  obtain ⟨g, hg, r, hr, herr⟩ :=
    OMA.P_mo_409010.approximation T B hTc hTv hTb hBc hBv hBb hBa f hfT hfB ε hε
  exact ⟨g, hg, fun x hx => (herr x hx).trans_lt hr⟩
