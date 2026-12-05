import OMAStatements.S_mo_430533
import Mathlib

namespace OMA.S_mo_430533

open scoped ENNReal Classical

private lemma memℓp_one_iff {G : Type*} (f : G → ℂ) :
    Memℓp f 1 ↔ Summable (fun g => ‖f g‖) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp

private lemma norm_lp_one {G : Type*} (x : lp (fun _ : G => ℂ) 1) :
    ‖x‖ = ∑' g : G, ‖x g‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp

private lemma memℓp_of_finset {G : Type*} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (S : Finset G) (f : G → ℂ) (hf : ∀ g ∉ S, f g = 0) : Memℓp f p := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)) hp_top
  rw [memℓp_gen_iff hp_pos]
  apply summable_of_ne_finset_zero (s := S)
  intro g hg
  rw [hf g hg, norm_zero, Real.zero_rpow hp_pos.ne']

private noncomputable def delta1 {G : Type*} (g : G) : lp (fun _ : G => ℂ) 1 :=
  ⟨fun h => if h = g then 1 else 0,
    memℓp_of_finset le_rfl ENNReal.one_ne_top {g} _ (fun h hh => by
      have hne : h ≠ g := by simpa using hh
      simp [hne])⟩

private lemma delta1_apply {G : Type*} (g h : G) :
    (delta1 g : lp (fun _ : G => ℂ) 1) h = if h = g then 1 else 0 := rfl

private lemma norm_delta1 {G : Type*} (g : G) : ‖delta1 g‖ = 1 := by
  rw [norm_lp_one]
  rw [tsum_eq_single g]
  · simp [delta1_apply]
  · intro h hh; simp [delta1_apply, hh]

private lemma conv_summable_of_lp1 {G : Type*} [Group G]
    (a b : lp (fun _ : G => ℂ) 1) (g : G) :
    Summable (fun h : G => a h * b (h⁻¹ * g)) := by
  apply Summable.of_norm
  have ha : Summable (fun h : G => ‖a h‖) := (memℓp_one_iff _).mp a.2
  have hb : Summable (fun h : G => ‖b h‖) := (memℓp_one_iff _).mp b.2
  have hbd : ∀ h : G, ‖b (h⁻¹ * g)‖ ≤ ‖b‖ := by
    intro h
    rw [norm_lp_one]
    exact hb.le_tsum (h⁻¹ * g) (fun _ _ => norm_nonneg _)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => ?_) (ha.mul_right ‖b‖)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hbd h) (norm_nonneg _)

private lemma conv_memℓp1_and_norm {G : Type*} [Group G]
    (a b : lp (fun _ : G => ℂ) 1) :
    Memℓp (conv (fun h => a h) (fun h => b h)) 1 ∧
      ∑' g : G, ‖conv (fun h => a h) (fun h => b h) g‖ ≤ ‖a‖ * ‖b‖ := by
  have ha : Summable (fun h : G => ‖a h‖) := (memℓp_one_iff _).mp a.2
  have hb : Summable (fun h : G => ‖b h‖) := (memℓp_one_iff _).mp b.2
  have h_enn : ∑' g : G, ∑' h : G, ‖a h‖ₑ * ‖b (h⁻¹ * g)‖ₑ =
      (∑' h : G, ‖a h‖ₑ) * (∑' g : G, ‖b g‖ₑ) := by
    rw [ENNReal.tsum_comm]
    have hinner : ∀ h : G, (∑' g : G, ‖a h‖ₑ * ‖b (h⁻¹ * g)‖ₑ) =
        ‖a h‖ₑ * (∑' g : G, ‖b g‖ₑ) := by
      intro h
      rw [ENNReal.tsum_mul_left]
      congr 1
      exact Equiv.tsum_eq (Equiv.mulLeft h⁻¹) (fun g => ‖b g‖ₑ)
    simp_rw [hinner, ENNReal.tsum_mul_right]
  have h_fin_a : (∑' h : G, ‖a h‖ₑ) = ENNReal.ofReal ‖a‖ := by
    calc (∑' h : G, ‖a h‖ₑ)
        = ∑' h : G, ENNReal.ofReal ‖a h‖ := by
            congr 1; funext h; exact (ofReal_norm_eq_enorm (a h)).symm
      _ = ENNReal.ofReal (∑' h : G, ‖a h‖) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) ha).symm
      _ = ENNReal.ofReal ‖a‖ := by rw [norm_lp_one]
  have h_fin_b : (∑' g : G, ‖b g‖ₑ) = ENNReal.ofReal ‖b‖ := by
    calc (∑' g : G, ‖b g‖ₑ)
        = ∑' g : G, ENNReal.ofReal ‖b g‖ := by
            congr 1; funext g; exact (ofReal_norm_eq_enorm (b g)).symm
      _ = ENNReal.ofReal (∑' g : G, ‖b g‖) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hb).symm
      _ = ENNReal.ofReal ‖b‖ := by rw [norm_lp_one]
  have h_le_enn : ∀ g : G, ‖conv (fun h => a h) (fun h => b h) g‖ₑ ≤
      ∑' h : G, ‖a h‖ₑ * ‖b (h⁻¹ * g)‖ₑ := by
    intro g
    have hs : Summable (fun h : G => ‖a h * b (h⁻¹ * g)‖) :=
      (conv_summable_of_lp1 a b g).norm
    have h1 : ‖conv (fun h => a h) (fun h => b h) g‖ ≤ ∑' h : G, ‖a h‖ * ‖b (h⁻¹ * g)‖ := by
      unfold conv
      calc ‖∑' h : G, a h * b (h⁻¹ * g)‖
          ≤ ∑' h : G, ‖a h * b (h⁻¹ * g)‖ := norm_tsum_le_tsum_norm hs
        _ = ∑' h : G, ‖a h‖ * ‖b (h⁻¹ * g)‖ := by simp_rw [norm_mul]
    rw [← ofReal_norm_eq_enorm]
    calc ENNReal.ofReal ‖conv (fun h => a h) (fun h => b h) g‖
        ≤ ENNReal.ofReal (∑' h : G, ‖a h‖ * ‖b (h⁻¹ * g)‖) := ENNReal.ofReal_le_ofReal h1
      _ = ∑' h : G, ENNReal.ofReal (‖a h‖ * ‖b (h⁻¹ * g)‖) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (by simpa [norm_mul] using hs)]
      _ = ∑' h : G, ‖a h‖ₑ * ‖b (h⁻¹ * g)‖ₑ := by
            congr 1; funext h
            rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm_eq_enorm, ofReal_norm_eq_enorm]
  have h_sum_enn : ∑' g : G, ‖conv (fun h => a h) (fun h => b h) g‖ₑ ≤
      ENNReal.ofReal (‖a‖ * ‖b‖) := by
    calc ∑' g : G, ‖conv (fun h => a h) (fun h => b h) g‖ₑ
        ≤ ∑' g : G, ∑' h : G, ‖a h‖ₑ * ‖b (h⁻¹ * g)‖ₑ := ENNReal.tsum_le_tsum h_le_enn
      _ = ENNReal.ofReal ‖a‖ * ENNReal.ofReal ‖b‖ := by rw [h_enn, h_fin_a, h_fin_b]
      _ = ENNReal.ofReal (‖a‖ * ‖b‖) := (ENNReal.ofReal_mul (norm_nonneg _)).symm
  have h_ne_top : ∑' g : G, ‖conv (fun h => a h) (fun h => b h) g‖ₑ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_sum_enn
  have hsumm : Summable (fun g : G => ‖conv (fun h => a h) (fun h => b h) g‖) := by
    have hnn : Summable (fun g : G => (‖conv (fun h => a h) (fun h => b h) g‖₊ : ℝ)) :=
      ENNReal.tsum_coe_ne_top_iff_summable_coe.mp (by simpa [enorm_eq_nnnorm] using h_ne_top)
    exact hnn
  refine ⟨(memℓp_one_iff _).mpr hsumm, ?_⟩
  have h_ofReal : ENNReal.ofReal (∑' g : G, ‖conv (fun h => a h) (fun h => b h) g‖) ≤
      ENNReal.ofReal (‖a‖ * ‖b‖) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsumm]
    simpa [ofReal_norm_eq_enorm] using h_sum_enn
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp h_ofReal

private noncomputable def convLp1 {G : Type*} [Group G]
    (a b : lp (fun _ : G => ℂ) 1) : lp (fun _ : G => ℂ) 1 :=
  ⟨conv (fun h => a h) (fun h => b h), (conv_memℓp1_and_norm a b).1⟩

private lemma convLp1_apply {G : Type*} [Group G]
    (a b : lp (fun _ : G => ℂ) 1) (g : G) :
    (convLp1 a b) g = conv (fun h => a h) (fun h => b h) g := rfl

private lemma norm_convLp1_le {G : Type*} [Group G] (a b : lp (fun _ : G => ℂ) 1) :
    ‖convLp1 a b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [norm_lp_one]
  exact (conv_memℓp1_and_norm a b).2

private lemma convLp1_add_right {G : Type*} [Group G] (a b c : lp (fun _ : G => ℂ) 1) :
    convLp1 a (b + c) = convLp1 a b + convLp1 a c := by
  ext g
  show conv (fun h => a h) (fun h => (b + c) h) g =
    conv (fun h => a h) (fun h => b h) g + conv (fun h => a h) (fun h => c h) g
  unfold conv
  have h1 : ∀ h : G, a h * (b + c) (h⁻¹ * g) = a h * b (h⁻¹ * g) + a h * c (h⁻¹ * g) := by
    intro h; simp [mul_add]
  simp_rw [h1]
  exact (conv_summable_of_lp1 a b g).tsum_add (conv_summable_of_lp1 a c g)

private lemma convLp1_smul_right {G : Type*} [Group G] (a b : lp (fun _ : G => ℂ) 1) (r : ℂ) :
    convLp1 a (r • b) = r • convLp1 a b := by
  ext g
  show conv (fun h => a h) (fun h => (r • b) h) g = r * conv (fun h => a h) (fun h => b h) g
  unfold conv
  have h1 : ∀ h : G, a h * (r • b) (h⁻¹ * g) = r * (a h * b (h⁻¹ * g)) := by
    intro h; simp [lp.coeFn_smul]; ring
  simp_rw [h1]
  exact tsum_mul_left

private lemma convLp1_sub_left {G : Type*} [Group G] (a b c : lp (fun _ : G => ℂ) 1) :
    convLp1 (a - b) c = convLp1 a c - convLp1 b c := by
  ext g
  show conv (fun h => (a - b) h) (fun h => c h) g =
    conv (fun h => a h) (fun h => c h) g - conv (fun h => b h) (fun h => c h) g
  unfold conv
  have h1 : ∀ h : G, (a - b) h * c (h⁻¹ * g) = a h * c (h⁻¹ * g) - b h * c (h⁻¹ * g) := by
    intro h; simp [sub_mul]
  simp_rw [h1]
  exact (conv_summable_of_lp1 a c g).tsum_sub (conv_summable_of_lp1 b c g)

private lemma convLp1_delta1_left {G : Type*} [Group G] (a : lp (fun _ : G => ℂ) 1) :
    convLp1 (delta1 1) a = a := by
  ext g
  show conv (fun h => delta1 1 h) (fun h => a h) g = a g
  unfold conv
  rw [tsum_eq_single (1 : G)]
  · simp [delta1_apply]
  · intro h hh; simp [delta1_apply, hh]

private lemma convLp1_delta1_right {G : Type*} [Group G] (a : lp (fun _ : G => ℂ) 1) :
    convLp1 a (delta1 1) = a := by
  ext g
  show conv (fun h => a h) (fun h => delta1 1 h) g = a g
  unfold conv
  rw [tsum_eq_single g]
  · simp [delta1_apply]
  · intro h hh
    have hne : h⁻¹ * g ≠ 1 := by
      intro heq
      apply hh
      calc h = h * 1 := (mul_one h).symm
        _ = h * (h⁻¹ * g) := by rw [heq]
        _ = g := by simp
    simp [delta1_apply, hne]

private lemma convLp1_delta1_delta1 {G : Type*} [Group G] (g₁ g₂ : G) :
    convLp1 (delta1 g₁) (delta1 g₂) = delta1 (g₁ * g₂) := by
  ext g
  show conv (fun h => delta1 g₁ h) (fun h => delta1 g₂ h) g = delta1 (g₁ * g₂) g
  unfold conv
  rw [tsum_eq_single g₁]
  · simp only [delta1_apply, ↓reduceIte, one_mul]
    by_cases h : g = g₁ * g₂
    · subst h; simp
    · have hne : g₁⁻¹ * g ≠ g₂ := fun heq => h (by rw [← heq]; simp)
      simp [h, hne]
  · intro h hh; simp [delta1_apply, hh]

private noncomputable def convCLM {G : Type*} [Group G] (a : lp (fun _ : G => ℂ) 1) :
    lp (fun _ : G => ℂ) 1 →L[ℂ] lp (fun _ : G => ℂ) 1 :=
  LinearMap.mkContinuous
    { toFun := convLp1 a
      map_add' := convLp1_add_right a
      map_smul' := fun r b => convLp1_smul_right a b r }
    ‖a‖ (fun b => norm_convLp1_le a b)

private noncomputable def powConv {G : Type*} [Group G] (a : lp (fun _ : G => ℂ) 1) :
    ℕ → lp (fun _ : G => ℂ) 1
  | 0 => delta1 1
  | n + 1 => convLp1 a (powConv a n)

private lemma norm_powConv_le {G : Type*} [Group G] (a : lp (fun _ : G => ℂ) 1) (n : ℕ) :
    ‖powConv a n‖ ≤ ‖a‖ ^ n := by
  induction n with
  | zero => simp [powConv, norm_delta1]
  | succ n ih =>
    calc ‖powConv a (n + 1)‖ = ‖convLp1 a (powConv a n)‖ := rfl
      _ ≤ ‖a‖ * ‖powConv a n‖ := norm_convLp1_le a _
      _ ≤ ‖a‖ * ‖a‖ ^ n := mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = ‖a‖ ^ (n + 1) := by rw [pow_succ']

private lemma char_convLp1 {G : Type*} [Group G]
    {ω : lp (fun _ : G => ℂ) 1 →ₗ[ℂ] ℂ} (hω : IsCharacter ω)
    (a b : lp (fun _ : G => ℂ) 1) : ω (convLp1 a b) = ω a * ω b :=
  hω.2 a b (convLp1 a b) (fun _ => rfl)

private lemma char_delta1_one {G : Type*} [Group G]
    {ω : lp (fun _ : G => ℂ) 1 →ₗ[ℂ] ℂ} (hω : IsCharacter ω) :
    ω (delta1 1) = 1 := by
  have hid : ω (delta1 1) = ω (delta1 1) * ω (delta1 1) := by
    have := char_convLp1 hω (delta1 1) (delta1 1)
    rwa [convLp1_delta1_left] at this
  have hne : ω (delta1 1) ≠ 0 := by
    intro h0
    apply hω.1
    ext a
    have ha : ω a = ω a * ω (delta1 1) := by
      have := char_convLp1 hω a (delta1 1)
      rwa [convLp1_delta1_right] at this
    rw [ha, h0, mul_zero]; rfl
  have hfac : ω (delta1 1) * (ω (delta1 1) - 1) = 0 := by linear_combination -hid
  have hsub := (mul_eq_zero.mp hfac).resolve_left hne
  exact sub_eq_zero.mp hsub

private lemma char_ne_one_of_norm_lt_one {G : Type*} [Group G]
    {ω : lp (fun _ : G => ℂ) 1 →ₗ[ℂ] ℂ} (hω : IsCharacter ω)
    {a : lp (fun _ : G => ℂ) 1} (ha : ‖a‖ < 1) : ω a ≠ 1 := by
  have hs : Summable (powConv a) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg a) ha)
      (norm_powConv_le a)
  let s : lp (fun _ : G => ℂ) 1 := ∑' n : ℕ, powConv a n
  have hshift : convLp1 a s = s - delta1 1 := by
    have h1 : convLp1 a s = (convCLM a) (∑' n, powConv a n) := rfl
    rw [h1, (convCLM a).map_tsum hs]
    have h2 : (fun n => (convCLM a) (powConv a n)) = fun n => powConv a (n + 1) := rfl
    rw [h2]
    have h3 : s = powConv a 0 + ∑' n, powConv a (n + 1) := hs.tsum_eq_zero_add
    rw [h3, powConv, add_sub_cancel_left]
  have hprod : convLp1 (delta1 1 - a) s = delta1 1 := by
    rw [convLp1_sub_left, convLp1_delta1_left, hshift]
    abel
  have hmul : ω (delta1 1) = ω (delta1 1 - a) * ω s := by
    have := char_convLp1 hω (delta1 1 - a) s
    rwa [hprod] at this
  rw [char_delta1_one hω, map_sub, char_delta1_one hω] at hmul
  intro h1
  rw [h1, sub_self, zero_mul] at hmul
  exact one_ne_zero hmul

private lemma char_norm_le {G : Type*} [Group G]
    {ω : lp (fun _ : G => ℂ) 1 →ₗ[ℂ] ℂ} (hω : IsCharacter ω)
    (a : lp (fun _ : G => ℂ) 1) : ‖ω a‖ ≤ ‖a‖ := by
  by_contra hlt
  push Not at hlt
  have hne : ω a ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hlt; linarith [norm_nonneg a]
  let b : lp (fun _ : G => ℂ) 1 := (ω a)⁻¹ • a
  have hb : ‖b‖ < 1 := by
    dsimp [b]
    rw [norm_smul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr hne), mul_one]
    exact hlt
  have h1 : ω b = 1 := by
    dsimp [b]
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hne]
  exact char_ne_one_of_norm_lt_one hω hb h1

private lemma char_delta1_mul {G : Type*} [Group G]
    {ω : lp (fun _ : G => ℂ) 1 →ₗ[ℂ] ℂ} (hω : IsCharacter ω) (g₁ g₂ : G) :
    ω (delta1 (g₁ * g₂)) = ω (delta1 g₁) * ω (delta1 g₂) := by
  have := char_convLp1 hω (delta1 g₁) (delta1 g₂)
  rwa [convLp1_delta1_delta1] at this

private lemma char_delta1_norm_eq_one {G : Type*} [Group G]
    {ω : lp (fun _ : G => ℂ) 1 →ₗ[ℂ] ℂ} (hω : IsCharacter ω) (g : G) :
    ‖ω (delta1 g)‖ = 1 := by
  have h1 : ‖ω (delta1 g)‖ ≤ 1 := by
    calc ‖ω (delta1 g)‖ ≤ ‖delta1 g‖ := char_norm_le hω _
      _ = 1 := norm_delta1 g
  have h2 : ‖ω (delta1 g⁻¹)‖ ≤ 1 := by
    calc ‖ω (delta1 g⁻¹)‖ ≤ ‖delta1 g⁻¹‖ := char_norm_le hω _
      _ = 1 := norm_delta1 g⁻¹
  have hmul : ω (delta1 g) * ω (delta1 g⁻¹) = 1 := by
    have := char_delta1_mul hω g g⁻¹
    rw [mul_inv_cancel, char_delta1_one hω] at this
    exact this.symm
  have hnorm_mul : ‖ω (delta1 g)‖ * ‖ω (delta1 g⁻¹)‖ = 1 := by
    rw [← norm_mul, hmul, norm_one]
  nlinarith [norm_nonneg (ω (delta1 g)), norm_nonneg (ω (delta1 g⁻¹))]

private lemma lp1_finset_sum_apply {G : Type*} {ι : Type*} (S : Finset ι)
    (f : ι → lp (fun _ : G => ℂ) 1) (g : G) :
    (∑ i ∈ S, f i) g = ∑ i ∈ S, f i g := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.sum_cons, lp.coeFn_add, Pi.add_apply, Finset.sum_cons, ih]

private lemma tsum_ite_finset {G : Type*} {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (S : Finset G) (f : G → E) :
    (∑' g : G, if g ∈ S then f g else 0) = ∑ g ∈ S, f g := by
  rw [tsum_eq_sum (s := S)]
  · exact Finset.sum_congr rfl fun g hg => if_pos hg
  · intro g hg; exact if_neg hg

private lemma char_approx_finset {G : Type*} [Group G]
    {ω : lp (fun _ : G => ℂ) 1 →ₗ[ℂ] ℂ} (hω : IsCharacter ω)
    (x : lp (fun _ : G => ℂ) 1) (S : Finset G) :
    ‖ω x - ∑ h ∈ S, x h * ω (delta1 h)‖ ≤ ‖x‖ - ∑ h ∈ S, ‖x h‖ := by
  let xS : lp (fun _ : G => ℂ) 1 := ∑ h ∈ S, x h • delta1 h
  have hxS_apply : ∀ g : G, xS g = if g ∈ S then x g else 0 := by
    intro g
    rw [lp1_finset_sum_apply]
    by_cases hg : g ∈ S
    · simp only [hg, ↓reduceIte]
      rw [Finset.sum_eq_single g]
      · simp [delta1_apply]
      · intro h _ hhg; simp [delta1_apply, Ne.symm hhg]
      · intro hng; exact absurd hg hng
    · simp only [hg, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro h hh
      have hne : g ≠ h := fun heq => hg (heq ▸ hh)
      simp [delta1_apply, hne]
  have hωxS : ω xS = ∑ h ∈ S, x h * ω (delta1 h) := by
    simp [xS, map_sum, map_smul, smul_eq_mul]
  have hnorm_diff : ‖x - xS‖ = ‖x‖ - ∑ h ∈ S, ‖x h‖ := by
    rw [norm_lp_one, norm_lp_one]
    have hsplit : (∑' g : G, ‖x g‖) = (∑ g ∈ S, ‖x g‖) + ∑' g : G, ‖(x - xS) g‖ := by
      have h_eq : ∀ g : G, ‖x g‖ = (if g ∈ S then ‖x g‖ else 0) + ‖(x - xS) g‖ := by
        intro g
        by_cases hg : g ∈ S
        · rw [if_pos hg, lp.coeFn_sub, Pi.sub_apply, hxS_apply g, if_pos hg, sub_self, norm_zero,
            add_zero]
        · rw [if_neg hg, lp.coeFn_sub, Pi.sub_apply, hxS_apply g, if_neg hg, sub_zero, zero_add]
      have hs1 : Summable (fun g : G => if g ∈ S then ‖x g‖ else 0) :=
        summable_of_ne_finset_zero (s := S) (fun g hg => by simp [hg])
      have hs2 : Summable (fun g : G => ‖(x - xS) g‖) := (memℓp_one_iff _).mp (x - xS).2
      calc ∑' g : G, ‖x g‖
          = ∑' g : G, ((if g ∈ S then ‖x g‖ else 0) + ‖(x - xS) g‖) := by
              congr 1; funext g; exact h_eq g
        _ = (∑' g : G, if g ∈ S then ‖x g‖ else 0) + ∑' g : G, ‖(x - xS) g‖ := hs1.tsum_add hs2
        _ = (∑ g ∈ S, ‖x g‖) + ∑' g : G, ‖(x - xS) g‖ := by rw [tsum_ite_finset]
    linarith
  calc ‖ω x - ∑ h ∈ S, x h * ω (delta1 h)‖
      = ‖ω (x - xS)‖ := by rw [map_sub, hωxS]
    _ ≤ ‖x - xS‖ := char_norm_le hω (x - xS)
    _ = ‖x‖ - ∑ h ∈ S, ‖x h‖ := hnorm_diff

private lemma exists_folner_box {G : Type*} [CommGroup G] (S : Finset G)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F1 F2 : Finset G), F1.Nonempty ∧ F1 ⊆ F2 ∧
      (∀ h ∈ S, ∀ g ∈ F1, h⁻¹ * g ∈ F2) ∧
      (F2.card : ℝ) ≤ (1 + δ) * (F1.card : ℝ) := by
  let box : ℕ → Finset G := fun N =>
    (Finset.univ : Finset (S → Fin (N + 1))).image fun m =>
      ∏ s ∈ S.attach, (s.1⁻¹) ^ (m s : ℕ)
  have hbox_ne : ∀ N, (box N).Nonempty := by
    intro N
    refine ⟨1, Finset.mem_image.mpr ⟨fun _ => 0, Finset.mem_univ _, ?_⟩⟩
    simp
  have hbox_card_le : ∀ N, (box N).card ≤ (N + 1) ^ S.card := by
    intro N
    calc (box N).card ≤ (Finset.univ : Finset (S → Fin (N + 1))).card := Finset.card_image_le
      _ = (N + 1) ^ S.card := by simp
  have hbox_mono : ∀ N, box N ⊆ box (N + 1) := by
    intro N g hg
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hg
    refine Finset.mem_image.mpr ⟨fun s => (m s).castSucc, Finset.mem_univ _, ?_⟩
    simp
  have hbox_shift : ∀ N, ∀ h ∈ S, ∀ g ∈ box N, h⁻¹ * g ∈ box (N + 1) := by
    intro N h hh g hg
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hg
    let hs : S := ⟨h, hh⟩
    let m' : S → Fin (N + 2) := fun s =>
      if s = hs then (m s).succ else (m s).castSucc
    refine Finset.mem_image.mpr ⟨m', Finset.mem_univ _, ?_⟩
    have hhs_mem : hs ∈ S.attach := Finset.mem_attach S hs
    rw [← Finset.mul_prod_erase S.attach _ hhs_mem, ← Finset.mul_prod_erase S.attach _ hhs_mem]
    have herase : ∏ x ∈ S.attach.erase hs, (x.1⁻¹) ^ (m' x : ℕ) =
        ∏ x ∈ S.attach.erase hs, (x.1⁻¹) ^ (m x : ℕ) := by
      apply Finset.prod_congr rfl
      intro x hx
      have hne : x ≠ hs := (Finset.mem_erase.mp hx).1
      simp [m', hne]
    rw [herase]
    simp only [m', ↓reduceIte, Fin.val_succ, pow_succ', hs]
    rw [mul_assoc]
  by_contra hno
  push Not at hno
  have hgrow : ∀ N : ℕ, (1 + δ) ^ N ≤ ((box N).card : ℝ) := by
    intro N
    induction N with
    | zero =>
      have hpos : 1 ≤ (box 0).card := Finset.Nonempty.card_pos (hbox_ne 0)
      have hpos' : (1 : ℝ) ≤ ((box 0).card : ℝ) := by exact_mod_cast hpos
      simpa using hpos'
    | succ N ih =>
      have hstep : (1 + δ) * ((box N).card : ℝ) < ((box (N + 1)).card : ℝ) :=
        hno (box N) (box (N + 1)) (hbox_ne N) (hbox_mono N) (hbox_shift N)
      rw [pow_succ']
      nlinarith
  have htend : Filter.Tendsto (fun N : ℕ => ((N + 1 : ℝ) ^ S.card) / (1 + δ) ^ N)
      Filter.atTop (nhds 0) := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt S.card (by linarith : (1 : ℝ) < 1 + δ)
    have h2 : Filter.Tendsto (fun N : ℕ => ((N + 1 : ℝ) ^ S.card) / (1 + δ) ^ (N + 1))
        Filter.atTop (nhds 0) := by
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        h1.comp (Filter.tendsto_add_atTop_nat 1)
    have h3 := h2.const_mul (1 + δ)
    simp only [mul_zero] at h3
    refine h3.congr (fun N => ?_)
    have hpos : (1 + δ) ≠ 0 := by linarith
    rw [pow_succ']
    field_simp
  have hev := (tendsto_order.mp htend).2 1 zero_lt_one
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hlt := hN N le_rfl
  have hpos : 0 < (1 + δ) ^ N := pow_pos (by linarith) N
  rw [div_lt_one hpos] at hlt
  have hle : ((box N).card : ℝ) ≤ (N + 1 : ℝ) ^ S.card := by
    exact_mod_cast hbox_card_le N
  linarith [hgrow N]

private lemma conv_memℓp_of_finset_right {G : Type*} [Group G] {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (x : lp (fun _ : G => ℂ) 1) (y : G → ℂ) (F : Finset G) (hy : ∀ g ∉ F, y g = 0) :
    Memℓp (conv (fun h => x h) y) p := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)) hp_top
  have hp_ge1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp_top hp1
    simpa using this
  have hx_memp : Memℓp (fun g => x g) p := by
    rw [memℓp_gen_iff hp_pos]
    have hx1 : Summable (fun g : G => ‖x g‖) := (memℓp_one_iff _).mp x.2
    by_cases hx0 : ‖x‖ = 0
    · have hzero : ∀ g : G, x g = 0 := by
        intro g
        have := norm_eq_zero.mp hx0
        simp [this]
      simp [hzero, Real.zero_rpow hp_pos.ne']
    · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
        (fun g => ?_) (hx1.mul_left (‖x‖ ^ (p.toReal - 1)))
      have hle : ‖x g‖ ≤ ‖x‖ := by
        rw [norm_lp_one]
        exact hx1.le_tsum g (fun _ _ => norm_nonneg _)
      have hratio : ‖x g‖ / ‖x‖ ≤ 1 := (div_le_one hxpos).mpr hle
      have hrpow : (‖x g‖ / ‖x‖) ^ p.toReal ≤ ‖x g‖ / ‖x‖ :=
        Real.rpow_le_self_of_le_one (div_nonneg (norm_nonneg _) hxpos.le) hratio hp_ge1
      rw [Real.div_rpow (norm_nonneg _) hxpos.le] at hrpow
      have hmul := (div_le_iff₀ (Real.rpow_pos_of_pos hxpos _)).mp hrpow
      calc ‖x g‖ ^ p.toReal ≤ ‖x g‖ / ‖x‖ * ‖x‖ ^ p.toReal := hmul
        _ = ‖x‖ ^ (p.toReal - 1) * ‖x g‖ := by
            rw [Real.rpow_sub hxpos, Real.rpow_one]; ring
  have hshift : ∀ k : G, Memℓp (fun g : G => y k * x (g * k⁻¹)) p := by
    intro k
    have htrans : Memℓp (fun g : G => x (g * k⁻¹)) p := by
      rw [memℓp_gen_iff hp_pos] at hx_memp ⊢
      exact (Equiv.mulRight k⁻¹).summable_iff.mpr hx_memp
    exact htrans.const_smul (y k)
  have hconv_eq : conv (fun h => x h) y = fun g => ∑ k ∈ F, y k * x (g * k⁻¹) := by
    funext g
    unfold conv
    have hbij : (∑' h : G, x h * y (h⁻¹ * g)) = ∑' k : G, x (g * k⁻¹) * y k := by
      let e : G ≃ G :=
        { toFun := fun k => g * k⁻¹
          invFun := fun h => h⁻¹ * g
          left_inv := fun k => by simp
          right_inv := fun h => by simp }
      rw [← Equiv.tsum_eq e]
      congr 1; funext k
      simp [e]
    rw [hbij, tsum_eq_sum (s := F)]
    · apply Finset.sum_congr rfl; intro k _; ring
    · intro k hk; rw [hy k hk, mul_zero]
  rw [hconv_eq]
  clear hconv_eq hy
  induction F using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact memℓp_of_finset hp1 hp_top ∅ (fun _ => 0) (fun _ _ => rfl)
  | cons a s has ih =>
    have h1 : (fun g => ∑ k ∈ Finset.cons a s has, y k * x (g * k⁻¹)) =
        (fun g => y a * x (g * a⁻¹)) + (fun g => ∑ k ∈ s, y k * x (g * k⁻¹)) := by
      funext g
      change (∑ k ∈ Finset.cons a s has, y k * x (g * k⁻¹)) =
        y a * x (g * a⁻¹) + ∑ k ∈ s, y k * x (g * k⁻¹)
      exact Finset.sum_cons has
    rw [h1]
    exact (hshift a).add ih

private theorem w_main :
    ∀ (G : Type*) [CommGroup G] (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ →
      ∀ (x : lp (fun _ : G => ℂ) 1) (ω : lp (fun _ : G => ℂ) 1 →ₗ[ℂ] ℂ), IsCharacter ω →
        ∀ C : ℝ, IsOpBound p x C → ‖ω x‖ ≤ C := by
  intro G _ p hp1 hp_top x ω hω C hC
  haveI : Fact (1 ≤ p) := ⟨hp1⟩
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)) hp_top
  have hp_ge1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp_top hp1
    simpa using this
  have hC_nonneg : 0 ≤ C := by
    let y0fun : G → ℂ := fun g => if g = 1 then 1 else 0
    let y0 : lp (fun _ : G => ℂ) p := ⟨y0fun,
      memℓp_of_finset hp1 hp_top {1} y0fun (fun g hg => by
        have hne : g ≠ 1 := by simpa using hg
        simp [y0fun, hne])⟩
    let z0 : lp (fun _ : G => ℂ) p := ⟨conv (fun h => x h) (fun h => y0 h),
      conv_memℓp_of_finset_right hp1 hp_top x (fun h => y0 h) {1} (fun g hg => by
        have hne : g ≠ 1 := by simpa using hg
        simp [y0, y0fun, hne])⟩
    have hbnd := hC y0 z0 (fun _ => rfl)
    have hy0_norm : ‖y0‖ = 1 := by
      rw [lp.norm_eq_tsum_rpow hp_pos, tsum_eq_single (1 : G)]
      · simp [y0, y0fun]
      · intro g hg; simp [y0, y0fun, hg, Real.zero_rpow hp_pos.ne']
    rw [hy0_norm, mul_one] at hbnd
    exact le_trans (norm_nonneg z0) hbnd
  apply le_of_forall_pos_le_add
  intro ε hε
  have hx_sum : Summable (fun g : G => ‖x g‖) := (memℓp_one_iff _).mp x.2
  have hS_ex : ∃ S : Finset G, ‖x‖ - ∑ h ∈ S, ‖x h‖ < ε / 4 := by
    have hlt : ‖x‖ - ε / 4 < ∑' h : G, ‖x h‖ := by rw [← norm_lp_one]; linarith
    have hev := (tendsto_order.mp hx_sum.hasSum).1 (‖x‖ - ε / 4) hlt
    obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp hev
    exact ⟨S, by linarith [hS S le_rfl]⟩
  obtain ⟨S, hS⟩ := hS_ex
  let δ : ℝ := ε / (2 * (C + 1))
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨F1, F2, hF1_ne, hF12, hshift, hcard_le⟩ := exists_folner_box S hδ
  let yfun : G → ℂ := fun g => if g ∈ F2 then (ω (delta1 g))⁻¹ else 0
  let y : lp (fun _ : G => ℂ) p :=
    ⟨yfun, memℓp_of_finset hp1 hp_top F2 yfun (fun g hg => by simp [yfun, hg])⟩
  let z : lp (fun _ : G => ℂ) p :=
    ⟨conv (fun h => x h) (fun h => y h),
      conv_memℓp_of_finset_right hp1 hp_top x (fun h => y h) F2
        (fun g hg => by simp [y, yfun, hg])⟩
  have hy_norm : ‖y‖ = (F2.card : ℝ) ^ (1 / p.toReal) := by
    rw [lp.norm_eq_tsum_rpow hp_pos]
    have hsum : ∑' g : G, ‖y g‖ ^ p.toReal = (F2.card : ℝ) := by
      rw [tsum_eq_sum (s := F2)]
      · have h1 : ∀ g ∈ F2, ‖y g‖ ^ p.toReal = 1 := by
          intro g hg
          have hnorm1 : ‖ω (delta1 g)‖ = 1 := char_delta1_norm_eq_one hω g
          simp [y, yfun, hg, hnorm1]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      · intro g hg; simp [y, yfun, hg, Real.zero_rpow hp_pos.ne']
    rw [hsum]
  have hz_pt : ∀ g ∈ F1, ‖ω x‖ - ε / 2 ≤ ‖z g‖ := by
    intro g hg
    have h_approx := char_approx_finset hω x S
    have hy_le : ∀ k : G, ‖y k‖ ≤ 1 := by
      intro k
      by_cases hk : k ∈ F2
      · simp [y, yfun, hk, char_delta1_norm_eq_one hω k]
      · simp [y, yfun, hk]
    have h_split : z g = (∑ h ∈ S, x h * y (h⁻¹ * g)) +
        ∑' h : G, if h ∈ S then 0 else x h * y (h⁻¹ * g) := by
      show conv (fun h => x h) (fun h => y h) g = _
      unfold conv
      have hdecomp : ∀ h : G, x h * y (h⁻¹ * g) =
          (if h ∈ S then x h * y (h⁻¹ * g) else 0) +
          (if h ∈ S then 0 else x h * y (h⁻¹ * g)) := by
        intro h
        by_cases hh : h ∈ S
        · rw [if_pos hh, if_pos hh, add_zero]
        · rw [if_neg hh, if_neg hh, zero_add]
      have hs1 : Summable (fun h : G => if h ∈ S then x h * y (h⁻¹ * g) else 0) :=
        summable_of_ne_finset_zero (s := S) (fun h hh => by simp [hh])
      have hs2 : Summable (fun h : G => if h ∈ S then 0 else x h * y (h⁻¹ * g)) := by
        apply Summable.of_norm
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => ?_) hx_sum
        split_ifs
        · simp [norm_nonneg]
        · rw [norm_mul]
          calc ‖x h‖ * ‖y (h⁻¹ * g)‖ ≤ ‖x h‖ * 1 :=
                mul_le_mul_of_nonneg_left (hy_le _) (norm_nonneg _)
            _ = ‖x h‖ := mul_one _
      calc ∑' h : G, x h * y (h⁻¹ * g)
          = ∑' h : G, ((if h ∈ S then x h * y (h⁻¹ * g) else 0) +
              (if h ∈ S then 0 else x h * y (h⁻¹ * g))) := by
              congr 1; funext h; exact hdecomp h
        _ = (∑' h : G, if h ∈ S then x h * y (h⁻¹ * g) else 0) +
              ∑' h : G, if h ∈ S then 0 else x h * y (h⁻¹ * g) := hs1.tsum_add hs2
        _ = (∑ h ∈ S, x h * y (h⁻¹ * g)) +
              ∑' h : G, if h ∈ S then 0 else x h * y (h⁻¹ * g) := by rw [tsum_ite_finset]
    have h_main : ∑ h ∈ S, x h * y (h⁻¹ * g) =
        (ω (delta1 g))⁻¹ * ∑ h ∈ S, x h * ω (delta1 h) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      have hmem : h⁻¹ * g ∈ F2 := hshift h hh g hg
      have hmul := char_delta1_mul hω h (h⁻¹ * g)
      have hne_g : ω (delta1 g) ≠ 0 := by
        intro h0; have := char_delta1_norm_eq_one hω g; rw [h0, norm_zero] at this; norm_num at this
      have hne_hg : ω (delta1 (h⁻¹ * g)) ≠ 0 := by
        intro h0; have := char_delta1_norm_eq_one hω (h⁻¹ * g)
        rw [h0, norm_zero] at this; norm_num at this
      have hinv : (ω (delta1 (h⁻¹ * g)))⁻¹ = (ω (delta1 g))⁻¹ * ω (delta1 h) := by
        have h1 : ω (delta1 g) = ω (delta1 h) * ω (delta1 (h⁻¹ * g)) := by
          simpa using hmul
        field_simp
        linear_combination h1
      simp [y, yfun, hmem, hinv]
      ring
    have h_tail : ‖∑' h : G, if h ∈ S then 0 else x h * y (h⁻¹ * g)‖ ≤ ‖x‖ - ∑ h ∈ S, ‖x h‖ := by
      have hs_tail : Summable (fun h : G => ‖if h ∈ S then (0 : ℂ) else x h * y (h⁻¹ * g)‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => ?_) hx_sum
        split_ifs
        · simp [norm_nonneg]
        · rw [norm_mul]
          calc ‖x h‖ * ‖y (h⁻¹ * g)‖ ≤ ‖x h‖ * 1 :=
                mul_le_mul_of_nonneg_left (hy_le _) (norm_nonneg _)
            _ = ‖x h‖ := mul_one _
      have hs_rhs : Summable (fun h : G => if h ∈ S then (0 : ℝ) else ‖x h‖) := by
        refine Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun h => ?_) hx_sum
        split_ifs <;> [exact norm_nonneg _; exact le_rfl]
      have h_rhs_eq : (∑' h : G, if h ∈ S then (0 : ℝ) else ‖x h‖) = ‖x‖ - ∑ h ∈ S, ‖x h‖ := by
        rw [norm_lp_one]
        have h1 : (∑' h : G, ‖x h‖) = (∑ h ∈ S, ‖x h‖) + ∑' h : G, if h ∈ S then (0 : ℝ) else ‖x h‖ := by
          have hd : ∀ h : G, ‖x h‖ = (if h ∈ S then ‖x h‖ else 0) + (if h ∈ S then 0 else ‖x h‖) := by
            intro h
            by_cases hh : h ∈ S
            · rw [if_pos hh, if_pos hh, add_zero]
            · rw [if_neg hh, if_neg hh, zero_add]
          have hsA : Summable (fun h : G => if h ∈ S then ‖x h‖ else 0) :=
            summable_of_ne_finset_zero (s := S) (fun h hh => by simp [hh])
          calc ∑' h : G, ‖x h‖
              = ∑' h : G, ((if h ∈ S then ‖x h‖ else 0) + (if h ∈ S then 0 else ‖x h‖)) := by
                  congr 1; funext h; exact hd h
            _ = (∑' h : G, if h ∈ S then ‖x h‖ else 0) + ∑' h : G, if h ∈ S then 0 else ‖x h‖ :=
                  hsA.tsum_add hs_rhs
            _ = (∑ h ∈ S, ‖x h‖) + ∑' h : G, if h ∈ S then 0 else ‖x h‖ := by rw [tsum_ite_finset]
        linarith
      rw [← h_rhs_eq]
      calc ‖∑' h : G, if h ∈ S then 0 else x h * y (h⁻¹ * g)‖
          ≤ ∑' h : G, ‖if h ∈ S then (0 : ℂ) else x h * y (h⁻¹ * g)‖ :=
            norm_tsum_le_tsum_norm hs_tail
        _ ≤ ∑' h : G, if h ∈ S then (0 : ℝ) else ‖x h‖ := by
            apply hs_tail.tsum_le_tsum _ hs_rhs
            intro h
            split_ifs
            · simp
            · rw [norm_mul]
              calc ‖x h‖ * ‖y (h⁻¹ * g)‖ ≤ ‖x h‖ * 1 :=
                    mul_le_mul_of_nonneg_left (hy_le _) (norm_nonneg _)
                _ = ‖x h‖ := mul_one _
    have hnorm_main : ‖∑ h ∈ S, x h * y (h⁻¹ * g)‖ = ‖∑ h ∈ S, x h * ω (delta1 h)‖ := by
      rw [h_main, norm_mul, norm_inv, char_delta1_norm_eq_one hω g, inv_one, one_mul]
    have htri1 : ‖ω x‖ - ‖∑ h ∈ S, x h * ω (delta1 h)‖ ≤ ‖ω x - ∑ h ∈ S, x h * ω (delta1 h)‖ :=
      norm_sub_norm_le _ _
    have htri2 : ‖∑ h ∈ S, x h * y (h⁻¹ * g)‖ -
        ‖∑' h : G, if h ∈ S then 0 else x h * y (h⁻¹ * g)‖ ≤ ‖z g‖ := by
      have := norm_sub_norm_le (∑ h ∈ S, x h * y (h⁻¹ * g))
        (-(∑' h : G, if h ∈ S then 0 else x h * y (h⁻¹ * g)))
      rw [sub_neg_eq_add, norm_neg, ← h_split] at this
      linarith
    linarith
  by_cases hlow : ‖ω x‖ - ε / 2 ≤ 0
  · linarith
  · push Not at hlow
    have hz_norm : (‖ω x‖ - ε / 2) * (F1.card : ℝ) ^ (1 / p.toReal) ≤ ‖z‖ := by
      rw [lp.norm_eq_tsum_rpow hp_pos]
      have hz_sum : Summable (fun g : G => ‖z g‖ ^ p.toReal) :=
        (memℓp_gen_iff hp_pos).mp z.2
      have h1 : (‖ω x‖ - ε / 2) ^ p.toReal * (F1.card : ℝ) ≤ ∑' g : G, ‖z g‖ ^ p.toReal := by
        calc (‖ω x‖ - ε / 2) ^ p.toReal * (F1.card : ℝ)
            = ∑ _ ∈ F1, (‖ω x‖ - ε / 2) ^ p.toReal := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ g ∈ F1, ‖z g‖ ^ p.toReal := by
                apply Finset.sum_le_sum
                intro g hg
                exact Real.rpow_le_rpow hlow.le (hz_pt g hg) hp_pos.le
          _ ≤ ∑' g : G, ‖z g‖ ^ p.toReal :=
                hz_sum.sum_le_tsum F1 (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 1 / p.toReal)
      rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
        ← Real.rpow_mul hlow.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h2
      exact h2
    have hop := hC y z (fun _ => rfl)
    rw [hy_norm] at hop
    have hF1_pos : (0 : ℝ) < F1.card := Nat.cast_pos.mpr hF1_ne.card_pos
    have hpow_le : (F2.card : ℝ) ^ (1 / p.toReal) ≤ (1 + δ) * (F1.card : ℝ) ^ (1 / p.toReal) := by
      have h1 : (F2.card : ℝ) ^ (1 / p.toReal) ≤ ((1 + δ) * (F1.card : ℝ)) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le (by positivity)
      rw [Real.mul_rpow (by linarith) hF1_pos.le] at h1
      have h2 : (1 + δ) ^ (1 / p.toReal) ≤ 1 + δ :=
        Real.rpow_le_self_of_one_le (by linarith) (div_le_one_of_le₀ hp_ge1 hp_pos.le)
      exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hF1_pos.le _))
    have hcomb : (‖ω x‖ - ε / 2) * (F1.card : ℝ) ^ (1 / p.toReal) ≤
        C * (1 + δ) * (F1.card : ℝ) ^ (1 / p.toReal) := by
      calc (‖ω x‖ - ε / 2) * (F1.card : ℝ) ^ (1 / p.toReal)
          ≤ ‖z‖ := hz_norm
        _ ≤ C * (F2.card : ℝ) ^ (1 / p.toReal) := hop
        _ ≤ C * ((1 + δ) * (F1.card : ℝ) ^ (1 / p.toReal)) :=
            mul_le_mul_of_nonneg_left hpow_le hC_nonneg
        _ = C * (1 + δ) * (F1.card : ℝ) ^ (1 / p.toReal) := by ring
    have hcancel : ‖ω x‖ - ε / 2 ≤ C * (1 + δ) :=
      le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos hF1_pos _)
    have hCδ : C * δ ≤ ε / 2 := by
      dsimp [δ]
      have hden : 0 < 2 * (C + 1) := by linarith
      rw [mul_div_assoc', div_le_iff₀ hden]
      nlinarith
    linarith

end OMA.S_mo_430533

theorem OMA.solution : type_of% @OMA.S_mo_430533.main := OMA.S_mo_430533.w_main
