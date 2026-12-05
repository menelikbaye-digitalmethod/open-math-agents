import OMAStatements.S_mo_295376
import Mathlib

namespace MoDis
open Complex Filter Topology

lemma taylor (x : ℝ) (hx : 1 ≤ x) (s : ℂ) (hs : -1 < s.re) :
    ‖((x:ℂ)+1)^(-s) - (x:ℂ)^(-s) + s*(x:ℂ)^(-s-1)‖ ≤ ‖s‖*‖s+1‖/x := by
  let S : Set ℂ := {w | 0 ≤ w.re ∧ w.re ≤ 1 ∧ w.im = 0}
  have hS : Convex ℝ S := by
    intro a ha b hb t u ht hu htu
    simp only [S, Set.mem_setOf_eq] at ha hb ⊢
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    refine ⟨by nlinarith, by nlinarith, by rw [ha.2.2, hb.2.2]; ring⟩
  have key : ∀ w ∈ S, (x:ℂ) + w = ((x + w.re : ℝ) : ℂ) := by
    intro w hw; apply Complex.ext <;> simp [hw.2.2]
  have pos : ∀ w ∈ S, 0 < x + w.re := fun w hw => by linarith [hw.1]
  have slit : ∀ w ∈ S, (x:ℂ) + w ∈ Complex.slitPlane := by
    intro w hw; rw [key w hw]; exact Complex.ofReal_mem_slitPlane.2 (pos w hw)
  have hnorm : ∀ w ∈ S, ‖((x:ℂ)+w)^(-s-1-1)‖ ≤ 1/x := by
    intro w hw
    rw [key w hw, Complex.norm_cpow_eq_rpow_re_of_pos (pos w hw)]
    have e : (-s-1-1).re ≤ -1 := by simp; linarith
    calc (x+w.re)^((-s-1-1).re) ≤ (x+w.re)^(-1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [hw.1]) e
      _ = 1/(x+w.re) := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 1/x := one_div_le_one_div_of_le (by linarith) (by linarith [hw.1])
  have h0 : (0:ℂ) ∈ S := by simp [S]
  have h1 : (1:ℂ) ∈ S := by simp [S]
  have d2 : ∀ w ∈ S, HasDerivWithinAt (fun w => -s * ((x:ℂ)+w)^(-s-1))
      (-s * ((-s-1) * ((x:ℂ)+w)^(-s-1-1) * 1)) S w := by
    intro w hw
    exact ((((hasDerivAt_id' w).const_add (x:ℂ)).cpow_const (slit w hw)).const_mul (-s)).hasDerivWithinAt
  have b2 : ∀ w ∈ S, ‖-s * ((-s-1) * ((x:ℂ)+w)^(-s-1-1) * 1)‖ ≤ ‖s‖*‖s+1‖/x := by
    intro w hw
    have e : ‖-s-1‖ = ‖s+1‖ := by rw [show -s-1 = -(s+1) by ring, norm_neg]
    rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_one, mul_one, e]
    have := hnorm w hw
    calc ‖s‖ * (‖s+1‖ * ‖((x:ℂ)+w)^(-s-1-1)‖) = ‖s‖*‖s+1‖ * ‖((x:ℂ)+w)^(-s-1-1)‖ := by ring
      _ ≤ ‖s‖*‖s+1‖ * (1/x) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = ‖s‖*‖s+1‖/x := by ring
  have step1 : ∀ w ∈ S, ‖-s * ((x:ℂ)+w)^(-s-1) - -s * ((x:ℂ)+0)^(-s-1)‖ ≤ (‖s‖*‖s+1‖/x) * ‖w - 0‖ :=
    fun w hw => hS.norm_image_sub_le_of_norm_hasDerivWithin_le d2 b2 h0 hw
  have d1 : ∀ w ∈ S, HasDerivWithinAt (fun w => ((x:ℂ)+w)^(-s) - w * (-s * ((x:ℂ)+0)^(-s-1)))
      ((-s) * ((x:ℂ)+w)^(-s-1) * 1 - 1 * (-s * ((x:ℂ)+0)^(-s-1))) S w := by
    intro w hw
    have := (((hasDerivAt_id' w).const_add (x:ℂ)).cpow_const (c := -s) (slit w hw)).sub
      ((hasDerivAt_id' w).mul_const (-s * ((x:ℂ)+0)^(-s-1)))
    exact this.hasDerivWithinAt
  have b1 : ∀ w ∈ S, ‖(-s) * ((x:ℂ)+w)^(-s-1) * 1 - 1 * (-s * ((x:ℂ)+0)^(-s-1))‖ ≤ ‖s‖*‖s+1‖/x := by
    intro w hw
    have hw1 : ‖w‖ ≤ 1 := by
      have : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [hw.2.2])
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hw.1, hw.2.1]
    have := step1 w hw
    rw [sub_zero] at this
    calc _ = ‖-s * ((x:ℂ)+w)^(-s-1) - -s * ((x:ℂ)+0)^(-s-1)‖ := by congr 1; ring
      _ ≤ (‖s‖*‖s+1‖/x) * ‖w‖ := this
      _ ≤ (‖s‖*‖s+1‖/x) * 1 := mul_le_mul_of_nonneg_left hw1 (by positivity)
      _ = _ := mul_one _
  have := hS.norm_image_sub_le_of_norm_hasDerivWithin_le d1 b1 h0 h1
  calc _ = ‖(((x:ℂ)+1)^(-s) - 1 * (-s * ((x:ℂ)+0)^(-s-1))) -
        (((x:ℂ)+0)^(-s) - 0 * (-s * ((x:ℂ)+0)^(-s-1)))‖ := by
        congr 1; simp only [add_zero]; ring
    _ ≤ (‖s‖*‖s+1‖/x) * ‖(1:ℂ) - 0‖ := this
    _ = _ := by simp


def xm (m : ℕ) : ℝ := ((m:ℝ)+1)^2

lemma one_le_xm (m : ℕ) : 1 ≤ xm m := by
  unfold xm; have : (1:ℝ) ≤ m+1 := by have := m.cast_nonneg (α := ℝ); linarith
  nlinarith

lemma xm_pos (m : ℕ) : 0 < xm m := by linarith [one_le_xm m]

noncomputable def gf (m : ℕ) (s : ℂ) : ℂ :=
  ((xm m:ℂ)+1)^(-s) - (xm m:ℂ)^(-s) + s*(xm m:ℂ)^(-s-1)

noncomputable def G (s : ℂ) : ℂ := ∑' m, gf m s

lemma summable_inv_xm : Summable (fun m:ℕ => 1/xm m) := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa [xm] using this

lemma gf_bound (m : ℕ) (s : ℂ) (hs : -1 < s.re) : ‖gf m s‖ ≤ ‖s‖*‖s+1‖ * (1/xm m) := by
  have := taylor (xm m) (one_le_xm m) s hs
  unfold gf; rw [mul_one_div]; exact this

lemma xm_cpow_bound (m : ℕ) (s : ℂ) (hs : 0 ≤ s.re) : ‖((xm m:ℝ):ℂ)^(-s-1)‖ ≤ 1/xm m := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (xm_pos m)]
  have e : (-s-1).re ≤ -1 := by simp; linarith
  calc (xm m)^((-s-1).re) ≤ (xm m)^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_xm m) e
    _ = 1/xm m := by rw [Real.rpow_neg_one, one_div]

def V : Set ℂ := {s | -1 < s.re ∧ ‖s‖ < 4}

lemma V_open : IsOpen V :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_norm continuous_const)

lemma G_diff : DifferentiableOn ℂ G V := by
  show DifferentiableOn ℂ (fun s => ∑' m, gf m s) V
  refine differentiableOn_tsum_of_summable_norm (u := fun m => 20 * (1/xm m))
    (summable_inv_xm.mul_left 20) ?_ V_open ?_
  · intro m s _
    apply DifferentiableAt.differentiableWithinAt
    have h1 : ((xm m:ℂ)+1) ≠ 0 := by
      have : ((xm m:ℂ)+1) = ((xm m + 1 : ℝ):ℂ) := by push_cast; rfl
      rw [this]; exact_mod_cast (by linarith [xm_pos m] : xm m + 1 ≠ 0)
    have h2 : (xm m:ℂ) ≠ 0 := by exact_mod_cast (xm_pos m).ne'
    unfold gf
    exact ((differentiableAt_id.neg.const_cpow (Or.inl h1)).sub
      (differentiableAt_id.neg.const_cpow (Or.inl h2))).add
      (differentiableAt_id.mul ((differentiableAt_id.neg.sub_const 1).const_cpow (Or.inl h2)))
  · intro m s hs
    calc ‖gf m s‖ ≤ ‖s‖*‖s+1‖*(1/xm m) := gf_bound m s hs.1
      _ ≤ 20 * (1/xm m) := by
        apply mul_le_mul_of_nonneg_right _ (by have := xm_pos m; positivity)
        have h1 : ‖s+1‖ ≤ ‖s‖ + 1 := by simpa using norm_add_le s 1
        have h2 := hs.2
        nlinarith [norm_nonneg s, norm_nonneg (s+1)]

open Classical in
noncomputable def δ : ℕ → Fin 1 → ℂ := fun n _ => if ∃ m : ℕ, n = (m+1)^2 then 1 else 0

lemma cpow_xm (m : ℕ) (s : ℂ) : ((xm m:ℝ):ℂ)^(-s-1) = 1/((m:ℂ)+1)^(2*s+2) := by
  have ha : (0:ℝ) < (m:ℝ)+1 := by positivity
  have hx := xm_pos m
  rw [show ((m:ℂ)+1) = (((m:ℝ)+1 : ℝ):ℂ) by push_cast; rfl,
    cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), cpow_def_of_ne_zero (by exact_mod_cast ha.ne'),
    ← ofReal_log hx.le, ← ofReal_log ha.le]
  unfold xm; rw [Real.log_pow, one_div, ← Complex.exp_neg]; congr 1; push_cast; ring

lemma Z_eq (s : ℂ) (hs : 1 < s.re) :
    OMA.S_mo_295376.Z 1 δ s = riemannZeta s + G s - s * riemannZeta (2*s+2) := by
  have hs' : -1 < s.re := by linarith
  let a : ℕ → ℂ := fun n => 1/((n:ℂ)+1)^s
  let c : ℕ → ℂ := fun n => 1/(((n:ℂ)+1) + δ (n+1) 0)^s - a n
  have hZ : OMA.S_mo_295376.Z 1 δ s = ∑' n, (a n + c n) := by
    unfold OMA.S_mo_295376.Z OMA.S_mo_295376.Pval
    congr 1; ext n; simp only [Fin.prod_univ_one, a, c, Nat.cast_add, Nat.cast_one]; ring
  have ha : Summable a := by
    have := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
    show Summable (fun n:ℕ => 1/((n:ℂ)+1)^s); simpa using this
  let g : ℕ → ℕ := fun m => m^2+2*m
  have hgm : StrictMono g := by intro x y hxy; show x^2+2*x < y^2+2*y; nlinarith
  have hg : Function.Injective g := hgm.injective
  have hsupp : ∀ n ∉ Set.range g, c n = 0 := by
    intro n hn
    have : ¬ ∃ m : ℕ, n + 1 = (m+1)^2 := by
      rintro ⟨m, hm⟩
      exact hn ⟨m, Nat.add_right_cancel (by rw [hm]; ring : m^2+2*m+1 = n+1)⟩
    show 1/(((n:ℂ)+1) + δ (n+1) 0)^s - 1/((n:ℂ)+1)^s = 0
    unfold δ; rw [if_neg this, add_zero, sub_self]
  have hcg : ∀ m, c (g m) = gf m s - s * ((xm m:ℝ):ℂ)^(-s-1) := by
    intro m
    have hδ : δ (g m + 1) 0 = 1 := by
      unfold δ; rw [if_pos ⟨m, by show m^2+2*m+1 = (m+1)^2; ring⟩]
    have e1 : ((g m : ℕ) : ℂ) + 1 = ((xm m:ℝ):ℂ) := by show ((m^2+2*m : ℕ):ℂ) + 1 = ((xm m:ℝ):ℂ); unfold xm; push_cast; ring
    show 1/(((g m:ℕ):ℂ)+1 + δ (g m+1) 0)^s - 1/(((g m:ℕ):ℂ)+1)^s = _
    rw [hδ, e1]
    unfold gf; simp only [Complex.cpow_neg]; ring
  have hcs : Summable c := by
    rw [← hg.summable_iff hsupp]
    have : (c ∘ g) = fun m => gf m s - s * ((xm m:ℝ):ℂ)^(-s-1) := funext hcg
    rw [this]
    refine Summable.sub ?_ ?_
    · exact Summable.of_norm_bounded (summable_inv_xm.mul_left (‖s‖*‖s+1‖)) (fun m => gf_bound m s hs')
    · apply Summable.mul_left
      exact Summable.of_norm_bounded summable_inv_xm (fun m => xm_cpow_bound m s (by linarith))
  have hsum2 : Summable (fun m => gf m s) :=
    Summable.of_norm_bounded (summable_inv_xm.mul_left (‖s‖*‖s+1‖)) (fun m => gf_bound m s hs')
  have hsum3 : Summable (fun m => s * ((xm m:ℝ):ℂ)^(-s-1)) := by
    apply Summable.mul_left
    exact Summable.of_norm_bounded summable_inv_xm (fun m => xm_cpow_bound m s (by linarith))
  have hz2 : riemannZeta (2*s+2) = ∑' m : ℕ, ((xm m:ℝ):ℂ)^(-s-1) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simp; linarith)]
    congr 1; ext m; rw [cpow_xm]
  have hsub : Function.support c ⊆ Set.range g := fun n hn => by
    by_contra h; exact hn (hsupp n h)
  calc OMA.S_mo_295376.Z 1 δ s = ∑' n, (a n + c n) := hZ
    _ = ∑' n, a n + ∑' n, c n := ha.tsum_add hcs
    _ = riemannZeta s + ∑' m, c (g m) := by
        rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, hg.tsum_eq hsub]
    _ = riemannZeta s + (G s - s * riemannZeta (2*s+2)) := by
        congr 1
        rw [show (fun m => c (g m)) = fun m => gf m s - s * ((xm m:ℝ):ℂ)^(-s-1) from funext hcg,
          hsum2.tsum_sub hsum3, tsum_mul_left, hz2]
        rfl
    _ = _ := by ring

noncomputable def pth (t : ℝ) : ℂ := -1/2 + t * I

end MoDis

open Complex Filter Topology MoDis in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295376.main) := by
  intro h
  have hcoef : ∀ n i, ((∏ j : Fin 1, (Polynomial.X + Polynomial.C (δ n j))).coeff i).im = 0 := by
    intro n i
    simp only [Fin.prod_univ_one, Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C, δ]
    split_ifs <;> try simp
  have hre : ∀ n j, -1 < (δ n j).re := by intro n j; unfold δ; split_ifs <;> norm_num
  have hM : ∀ n j, ‖δ n j‖ < 2 := by intro n j; unfold δ; split_ifs <;> norm_num
  obtain ⟨_, F, hF, hFZ⟩ := h 1 le_rfl δ hcoef hre ⟨2, by norm_num, hM⟩
  have hFZ' : ∀ s : ℂ, 1 < s.re → F s = riemannZeta s + G s - s * riemannZeta (2*s+2) := by
    intro s hs; rw [hFZ s (by simpa using hs), Z_eq s hs]
  let D : Set ℂ := {s | -1 < s.re ∧ s.re < 3 ∧ 0 < s.im ∧ s.im < 1}
  have hDopen : IsOpen D := (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_re continuous_const).inter
      ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))
  have hDconv : Convex ℝ D := by
    intro a ha b hb t u ht hu htu
    simp only [D, Set.mem_setOf_eq] at ha hb ⊢
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    rcases ht.eq_or_lt with h | h
    · have hu1 : u = 1 := by linarith
      subst h; subst hu1; simpa using hb
    · rcases hu.eq_or_lt with h' | h'
      · have ht1 : t = 1 := by linarith
        subst h'; subst ht1; simpa using ha
      · obtain ⟨a1, a2, a3, a4⟩ := ha
        obtain ⟨b1, b2, b3, b4⟩ := hb
        refine ⟨?_, ?_, ?_, ?_⟩
        · nlinarith [mul_lt_mul_of_pos_left a1 h, mul_lt_mul_of_pos_left b1 h']
        · nlinarith [mul_lt_mul_of_pos_left a2 h, mul_lt_mul_of_pos_left b2 h']
        · nlinarith [mul_lt_mul_of_pos_left a3 h, mul_lt_mul_of_pos_left b3 h']
        · nlinarith [mul_lt_mul_of_pos_left a4 h, mul_lt_mul_of_pos_left b4 h']
  have hDpole : D ⊆ (OMA.S_mo_295376.poleSet 1)ᶜ := by
    rintro s hs ⟨j, _, hj⟩
    have : s.im = 0 := by rw [hj]; simp
    linarith [hs.2.2.1]
  have hDV : D ⊆ V := by
    intro s hs; refine ⟨hs.1, ?_⟩
    have h0 : ‖s‖ ≤ |s.re| + |s.im| := by
      first
        | exact Complex.norm_le_abs_re_add_abs_im s
        | exact Complex.abs_le_abs_re_add_abs_im s
    have h1 : |s.re| < 3 := abs_lt.2 ⟨by linarith [hs.1], hs.2.1⟩
    have h2 : |s.im| < 1 := abs_lt.2 ⟨by linarith [hs.2.2.1], hs.2.2.2⟩
    linarith
  have hK : DifferentiableOn ℂ (fun s => F s - riemannZeta s - G s + s * riemannZeta (2*s+2)) D := by
    intro s hs
    have hs1 : s ≠ 1 := by
      intro h; have := hs.2.2.1; rw [h] at this; simp at this
    have hs2 : 2*s+2 ≠ 1 := by
      intro h
      have h3 : (2*s+2).im = 0 := by rw [h]; simp
      simp at h3; linarith [hs.2.2.1]
    apply DifferentiableAt.differentiableWithinAt
    have hFd : DifferentiableAt ℂ F s :=
      hF.differentiableAt (Filter.mem_of_superset (hDopen.mem_nhds hs) hDpole)
    have hGd : DifferentiableAt ℂ G s :=
      G_diff.differentiableAt (Filter.mem_of_superset (hDopen.mem_nhds hs) hDV)
    have hz2 : DifferentiableAt ℂ (fun s => riemannZeta (2*s+2)) s :=
      (differentiableAt_riemannZeta hs2).comp s (by fun_prop)
    exact ((hFd.sub (differentiableAt_riemannZeta hs1)).sub hGd).add (differentiableAt_id.mul hz2)
  have hz0 : (2 + I/2 : ℂ) ∈ D := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Complex.div_re, Complex.div_im] <;> norm_num
  have hev : (fun s => F s - riemannZeta s - G s + s * riemannZeta (2*s+2)) =ᶠ[𝓝 (2 + I/2)] 0 := by
    have : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 + I/2 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by simp [Complex.div_re] <;> norm_num)
    filter_upwards [this] with s hs
    rw [hFZ' s hs]; simp only [Pi.zero_apply]; ring
  have hK0 := (hK.analyticOnNhd hDopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hDconv.isPreconnected hz0 hev
  have hpD : ∀ᶠ t in 𝓝[>] (0:ℝ), pth t ∈ D := by
    have h1 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 := nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
    filter_upwards [h1, h2] with t ht1 ht2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [pth] <;> linarith
  have hpc : Tendsto pth (𝓝[>] (0:ℝ)) (𝓝 (-1/2 : ℂ)) := by
    have hc : Continuous pth := by unfold pth; fun_prop
    have h := hc.tendsto 0
    have e : pth 0 = -1/2 := by simp [pth]
    rw [e] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hq : Tendsto (fun t => 2 * pth t + 2) (𝓝[>] (0:ℝ)) (𝓝[≠] (1:ℂ)) := by
    apply tendsto_nhdsWithin_iff.2; constructor
    · have := (hpc.const_mul 2).add_const 2
      convert this using 2; norm_num
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      have := congrArg Complex.im h
      simp [pth] at this; linarith
  have hres := riemannZeta_residue_one.comp hq
  have em : (-1/2:ℂ) = ((-1/2:ℝ):ℂ) := by push_cast; ring
  have hpole_nhds : (OMA.S_mo_295376.poleSet 1)ᶜ ∈ 𝓝 (-1/2 : ℂ) := by
    have : Metric.ball (-1/2 : ℂ) (1/2) ⊆ (OMA.S_mo_295376.poleSet 1)ᶜ := by
      rintro s hs ⟨j, _, hj⟩
      rw [hj, Metric.mem_ball, dist_eq_norm] at hs
      have e : (j:ℂ)/((1:ℕ):ℂ) - (-1/2) = ((j + 1/2 : ℝ) : ℂ) := by push_cast; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hs
      have h1 : (j:ℝ) < 0 := by linarith [hs.2]
      have h2 : (-1:ℝ) < j := by linarith [hs.1]
      have h1' : j < 0 := by exact_mod_cast h1
      have h2' : -1 < j := by exact_mod_cast h2
      omega
    exact Filter.mem_of_superset (Metric.ball_mem_nhds _ (by norm_num)) this
  have hFc : ContinuousAt F (-1/2) := (hF.differentiableAt hpole_nhds).continuousAt
  have hGc : ContinuousAt G (-1/2) :=
    (G_diff.differentiableAt (V_open.mem_nhds ⟨by rw [em, ofReal_re]; norm_num,
      by rw [em, Complex.norm_real]; norm_num⟩)).continuousAt
  have hζc : ContinuousAt riemannZeta (-1/2) :=
    (differentiableAt_riemannZeta (by rw [em]; exact_mod_cast (by norm_num : (-1/2:ℝ) ≠ 1))).continuousAt
  have hR : Tendsto (fun s => (2*s+1) * (-(F s - riemannZeta s - G s)) / s) (𝓝 (-1/2)) (𝓝 0) := by
    have hc : ContinuousAt (fun s => (2*s+1) * (-(F s - riemannZeta s - G s)) / s) (-1/2) :=
      ContinuousAt.div ((by fun_prop : ContinuousAt (fun s:ℂ => 2*s+1) (-1/2)).mul
        ((hFc.sub hζc).sub hGc).neg) continuousAt_id (by norm_num)
    have := hc.tendsto
    have h0 : (2*(-1/2:ℂ)+1) * (-(F (-1/2) - riemannZeta (-1/2) - G (-1/2))) / (-1/2) = 0 := by norm_num
    rwa [h0] at this
  have hL := hR.comp hpc
  have heq : ((fun s => (2*s+1) * (-(F s - riemannZeta s - G s)) / s) ∘ pth) =ᶠ[𝓝[>] (0:ℝ)]
      ((fun s => (s-1) * riemannZeta s) ∘ fun t => 2 * pth t + 2) := by
    filter_upwards [hpD] with t ht
    have hk := hK0 ht
    simp only [Pi.zero_apply] at hk
    have hpne : pth t ≠ 0 := by
      intro h0; have := ht.2.2.1; rw [h0] at this; simp at this
    show (2 * pth t + 1) * -(F (pth t) - riemannZeta (pth t) - G (pth t)) / pth t =
      (2 * pth t + 2 - 1) * riemannZeta (2 * pth t + 2)
    rw [div_eq_iff hpne]
    linear_combination (-(2 * pth t + 1)) * hk
  exact one_ne_zero (tendsto_nhds_unique hres (hL.congr' heq))
