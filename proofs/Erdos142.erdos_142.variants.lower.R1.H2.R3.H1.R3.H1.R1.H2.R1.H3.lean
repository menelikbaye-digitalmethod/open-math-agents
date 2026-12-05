import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R1_H2_R1
import Mathlib

namespace E142P52189H3
open Finset

variable {p : ℕ} [NeZero p]

lemma e_eq (a : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) =
      (ZMod.stdAddChar a : ℂ) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma stdAddChar_eq_exp (a : ZMod p) :
    (ZMod.stdAddChar a : ℂ) =
      Complex.exp ((((2 * Real.pi * ((a.val : ℕ) : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I) := by
  rw [← e_eq]
  congr 1
  push_cast
  ring

lemma sq_norm_eq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma re_stdAddChar (a : ZMod p) :
    (ZMod.stdAddChar a : ℂ).re = Real.cos (2 * Real.pi * ((a.val : ℕ) : ℝ) / (p : ℝ)) := by
  rw [stdAddChar_eq_exp, Complex.exp_ofReal_mul_I_re]

lemma re_stdAddChar_neg (a : ZMod p) :
    (ZMod.stdAddChar (-a) : ℂ).re = Real.cos (2 * Real.pi * ((a.val : ℕ) : ℝ) / (p : ℝ)) := by
  rw [AddChar.map_neg_eq_conj, Complex.conj_re, re_stdAddChar]

lemma stdAddChar_sub (u v : ZMod p) :
    (ZMod.stdAddChar (u - v) : ℂ) =
      Complex.exp ((((2 * Real.pi * (((u.val : ℕ) : ℝ) - ((v.val : ℕ) : ℝ)) / (p : ℝ)) : ℝ) : ℂ) *
        Complex.I) := by
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj,
    stdAddChar_eq_exp u, stdAddChar_eq_exp v, ← Complex.exp_conj]
  have hc : (starRingEnd ℂ)
      ((((2 * Real.pi * ((v.val : ℕ) : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I) =
      -((((2 * Real.pi * ((v.val : ℕ) : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [hc, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma parseval (u : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ t : ZMod p, (u t : ℂ) * ZMod.stdAddChar (t * ξ)‖ ^ 2 =
      (p : ℝ) * ∑ t : ZMod p, (u t) ^ 2 := by
  classical
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [sq_norm_eq]
  push_cast
  simp_rw [map_sum, map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj,
    Finset.sum_mul_sum]
  have key : ∀ x i j : ZMod p, (u i : ℂ) * ZMod.stdAddChar (i * x) *
      ((u j : ℂ) * ZMod.stdAddChar (-(j * x))) =
      (u i : ℂ) * (u j : ℂ) * ZMod.stdAddChar (x * (i - j)) := by
    intro x i j
    rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [key]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun i _ => (Finset.sum_comm)).trans ?_
  have h2 : ∀ i y : ZMod p, ∑ x : ZMod p, (u i : ℂ) * (u y : ℂ) * ZMod.stdAddChar (x * (i - y))
      = if i = y then (u i : ℂ) * (u y : ℂ) * p else 0 := by
    intro i y
    rw [← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
    by_cases h : i = y
    · simp [h]
    · simp [h, sub_eq_zero]
  simp_rw [h2, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

noncomputable def G (H : Finset (ZMod p)) (ξ : ZMod p) : ℂ :=
  ∑ y ∈ H, (ZMod.stdAddChar (y * ξ) : ℂ)

lemma G_eq_ind (H : Finset (ZMod p)) (ξ : ZMod p) :
    G H ξ = ∑ y : ZMod p, ((if y ∈ H then (1 : ℝ) else 0 : ℝ) : ℂ) * ZMod.stdAddChar (y * ξ) := by
  classical
  unfold G
  simp_rw [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

lemma sum_sq_G_erase_zero (H : Finset (ZMod p)) :
    ∑ ξ ∈ Finset.univ.erase 0, ‖G H ξ‖ ^ 2 = (p : ℝ) * (H.card : ℝ) - (H.card : ℝ) ^ 2 := by
  classical
  have hfull : ∑ ξ : ZMod p, ‖G H ξ‖ ^ 2 = (p : ℝ) * (H.card : ℝ) := by
    simp_rw [G_eq_ind]
    rw [parseval]
    have hsq : ∑ t : ZMod p, (if t ∈ H then (1 : ℝ) else 0) ^ 2 = (H.card : ℝ) := by
      have : ∀ t : ZMod p, (if t ∈ H then (1 : ℝ) else 0) ^ 2 = if t ∈ H then 1 else 0 := by
        intro t
        split_ifs <;> norm_num
      simp_rw [this]
      simp
    rw [hsq]
  have h0 : ‖G H 0‖ ^ 2 = (H.card : ℝ) ^ 2 := by
    have hg0 : G H 0 = (H.card : ℂ) := by simp [G]
    rw [hg0, Complex.norm_natCast]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
    (fun ξ => ‖G H ξ‖ ^ 2) (Finset.mem_univ 0)
  linarith

lemma fourier_rep4 (H : Finset (ZMod p)) (x : ZMod p) :
    (((p : ℝ) * ((((H ×ˢ H) ×ˢ (H ×ˢ H)).filter
      (fun q => q.1.1 + q.1.2 - q.2.1 - q.2.2 = x)).card : ℝ) : ℝ) : ℂ) =
      ∑ ξ : ZMod p, ((‖G H ξ‖ ^ 4 : ℝ) : ℂ) * ZMod.stdAddChar (-(x * ξ)) := by
  classical
  have hterm : ∀ ξ : ZMod p,
      ((‖G H ξ‖ ^ 4 : ℝ) : ℂ) * ZMod.stdAddChar (-(x * ξ)) =
        ∑ q ∈ (H ×ˢ H) ×ˢ (H ×ˢ H),
          (ZMod.stdAddChar (ξ * (q.1.1 + q.1.2 - q.2.1 - q.2.2 - x)) : ℂ) := by
    intro ξ
    have h4 : ((‖G H ξ‖ ^ 4 : ℝ) : ℂ) =
        (G H ξ * G H ξ) * ((starRingEnd ℂ) (G H ξ) * (starRingEnd ℂ) (G H ξ)) := by
      have h2 := sq_norm_eq (G H ξ)
      have hp4 : ((‖G H ξ‖ ^ 4 : ℝ) : ℂ) = ((‖G H ξ‖ ^ 2 : ℝ) : ℂ) * ((‖G H ξ‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hp4, h2]
      ring
    have hpos2 : G H ξ * G H ξ =
        ∑ ab ∈ H ×ˢ H, (ZMod.stdAddChar ((ab.1 + ab.2) * ξ) : ℂ) := by
      rw [G, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [← AddChar.map_add_eq_mul, add_mul]
    have hneg2 : (starRingEnd ℂ) (G H ξ) * (starRingEnd ℂ) (G H ξ) =
        ∑ cd ∈ H ×ˢ H, (ZMod.stdAddChar (-((cd.1 + cd.2) * ξ)) : ℂ) := by
      rw [G, map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun cd _ => ?_
      rw [← AddChar.map_neg_eq_conj, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [h4, hpos2, hneg2, Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have horth : ∀ q : (ZMod p × ZMod p) × (ZMod p × ZMod p),
      ∑ ξ : ZMod p, (ZMod.stdAddChar (ξ * (q.1.1 + q.1.2 - q.2.1 - q.2.2 - x)) : ℂ) =
        if q.1.1 + q.1.2 - q.2.1 - q.2.2 = x then (p : ℂ) else 0 := by
    intro q
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
    by_cases h : q.1.1 + q.1.2 - q.2.1 - q.2.2 = x
    · simp [h]
    · simp [h, sub_eq_zero]
  simp_rw [horth]
  rw [← Finset.sum_filter]
  simp [mul_comm]

end E142P52189H3

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R1_H2_R1.H3 := by
  classical
  intro p _ H hHne
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  have hHR : (0 : ℝ) < H.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hHne)
  let T : ℝ := (H.card : ℝ) ^ 3 / (p : ℝ)
  have hTpos : 0 < T := by positivity
  let Λ : Finset (ZMod p) :=
    (Finset.univ.erase 0).filter (fun ξ => T ≤ ‖E142P52189H3.G H ξ‖ ^ 2)
  refine ⟨Λ, ?_, ?_, ?_⟩
  · have hlow : (Λ.card : ℝ) * T ≤ ∑ ξ ∈ Λ, ‖E142P52189H3.G H ξ‖ ^ 2 := by
      calc (Λ.card : ℝ) * T
          = ∑ _ξ ∈ Λ, T := by simp
        _ ≤ ∑ ξ ∈ Λ, ‖E142P52189H3.G H ξ‖ ^ 2 :=
            Finset.sum_le_sum fun ξ hξ => (Finset.mem_filter.mp hξ).2
    have hup : ∑ ξ ∈ Λ, ‖E142P52189H3.G H ξ‖ ^ 2 ≤ (p : ℝ) * (H.card : ℝ) := by
      calc ∑ ξ ∈ Λ, ‖E142P52189H3.G H ξ‖ ^ 2
          ≤ ∑ ξ ∈ Finset.univ.erase 0, ‖E142P52189H3.G H ξ‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ = (p : ℝ) * (H.card : ℝ) - (H.card : ℝ) ^ 2 := E142P52189H3.sum_sq_G_erase_zero H
        _ ≤ (p : ℝ) * (H.card : ℝ) := by nlinarith
    have hmul : (Λ.card : ℝ) * T ≤ ((p : ℝ) ^ 2 / (H.card : ℝ) ^ 2) * T := by
      calc (Λ.card : ℝ) * T
          ≤ (p : ℝ) * (H.card : ℝ) := hlow.trans hup
        _ = ((p : ℝ) ^ 2 / (H.card : ℝ) ^ 2) * T := by
            dsimp [T]
            field_simp
    exact le_of_mul_le_mul_right hmul hTpos
  · intro x hcos
    let Q := ((H ×ˢ H) ×ˢ (H ×ˢ H)).filter (fun q => q.1.1 + q.1.2 - q.2.1 - q.2.2 = x)
    have hre : (p : ℝ) * (Q.card : ℝ) =
        ∑ ξ : ZMod p, ‖E142P52189H3.G H ξ‖ ^ 4 *
          Real.cos (2 * Real.pi * (((x * ξ).val : ℕ) : ℝ) / (p : ℝ)) := by
      have hc := congr_arg Complex.re (E142P52189H3.fourier_rep4 H x)
      rw [Complex.ofReal_re, Complex.re_sum] at hc
      simp_rw [Complex.re_ofReal_mul, E142P52189H3.re_stdAddChar_neg] at hc
      exact hc
    have h0_split := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
      (fun ξ => ‖E142P52189H3.G H ξ‖ ^ 4 *
        Real.cos (2 * Real.pi * (((x * ξ).val : ℕ) : ℝ) / (p : ℝ)))
      (Finset.mem_univ 0)
    have h0_val : ‖E142P52189H3.G H 0‖ ^ 4 *
        Real.cos (2 * Real.pi * (((x * 0).val : ℕ) : ℝ) / (p : ℝ)) = (H.card : ℝ) ^ 4 := by
      have hg0 : E142P52189H3.G H 0 = (H.card : ℂ) := by simp [E142P52189H3.G]
      rw [hg0, Complex.norm_natCast]
      simp
    have hΛ_split := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase (0 : ZMod p))
      (fun ξ => T ≤ ‖E142P52189H3.G H ξ‖ ^ 2)
      (fun ξ => ‖E142P52189H3.G H ξ‖ ^ 4 *
        Real.cos (2 * Real.pi * (((x * ξ).val : ℕ) : ℝ) / (p : ℝ)))
    have hΛ_nn : 0 ≤ ∑ ξ ∈ Λ, ‖E142P52189H3.G H ξ‖ ^ 4 *
        Real.cos (2 * Real.pi * (((x * ξ).val : ℕ) : ℝ) / (p : ℝ)) :=
      Finset.sum_nonneg fun ξ hξ => mul_nonneg (by positivity) (hcos ξ hξ)
    let Λc := (Finset.univ.erase (0 : ZMod p)).filter (fun ξ => ¬ T ≤ ‖E142P52189H3.G H ξ‖ ^ 2)
    have hΛc_low : -(∑ ξ ∈ Λc, ‖E142P52189H3.G H ξ‖ ^ 4) ≤
        ∑ ξ ∈ Λc, ‖E142P52189H3.G H ξ‖ ^ 4 *
          Real.cos (2 * Real.pi * (((x * ξ).val : ℕ) : ℝ) / (p : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun ξ _ => ?_
      have hc1 := Real.neg_one_le_cos (2 * Real.pi * (((x * ξ).val : ℕ) : ℝ) / (p : ℝ))
      have h4nn : 0 ≤ ‖E142P52189H3.G H ξ‖ ^ 4 := by positivity
      nlinarith
    have hΛc_pow4 : ∑ ξ ∈ Λc, ‖E142P52189H3.G H ξ‖ ^ 4 ≤
        (H.card : ℝ) ^ 4 - (H.card : ℝ) ^ 5 / (p : ℝ) := by
      calc ∑ ξ ∈ Λc, ‖E142P52189H3.G H ξ‖ ^ 4
          ≤ ∑ ξ ∈ Λc, T * ‖E142P52189H3.G H ξ‖ ^ 2 := by
            refine Finset.sum_le_sum fun ξ hξ => ?_
            have hlt := not_le.mp (Finset.mem_filter.mp hξ).2
            have hp4 : ‖E142P52189H3.G H ξ‖ ^ 4 = ‖E142P52189H3.G H ξ‖ ^ 2 * ‖E142P52189H3.G H ξ‖ ^ 2 := by ring
            rw [hp4]
            exact mul_le_mul_of_nonneg_right hlt.le (by positivity)
        _ ≤ ∑ ξ ∈ Finset.univ.erase 0, T * ‖E142P52189H3.G H ξ‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ = T * ∑ ξ ∈ Finset.univ.erase 0, ‖E142P52189H3.G H ξ‖ ^ 2 := by rw [← Finset.mul_sum]
        _ = T * ((p : ℝ) * (H.card : ℝ) - (H.card : ℝ) ^ 2) := by
            rw [E142P52189H3.sum_sq_G_erase_zero H]
        _ = (H.card : ℝ) ^ 4 - (H.card : ℝ) ^ 5 / (p : ℝ) := by
            dsimp [T]
            field_simp
    have hH5p_pos : 0 < (H.card : ℝ) ^ 5 / (p : ℝ) := by positivity
    have hpQ_pos : 0 < (p : ℝ) * (Q.card : ℝ) := by
      dsimp only [Λ, Λc] at hΛ_nn hΛc_low
      linarith
    have hQpos : 0 < Q.card := by
      by_contra h0
      have h0' : Q.card = 0 := by omega
      simp [h0'] at hpQ_pos
    obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, hq⟩ := Finset.card_pos.mp hQpos
    obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hab, hcd⟩ := Finset.mem_product.mp hmem
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hc, hd⟩ := Finset.mem_product.mp hcd
    exact ⟨a, ha, b, hb, c, hc, d, hd, heq⟩
  · let φ : ZMod p → (Λ → Fin 4) := fun x γ =>
      ⟨((x * γ.1).val * 4) / p, by
        rw [Nat.div_lt_iff_lt_mul hp_pos, Nat.mul_comm 4 p]
        exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) (by omega)⟩
    let B : Finset (Λ → Fin 4) := Finset.univ
    have hB_ne : B.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
    obtain ⟨b₀, _, hb₀_max⟩ :=
      Finset.exists_max_image B (fun b => ((Finset.univ : Finset (ZMod p)).filter (fun y => φ y = b)).card) hB_ne
    let F : Finset (ZMod p) := Finset.univ.filter (fun y => φ y = b₀)
    have hB_card : B.card = 4 ^ Λ.card := by
      simp [B]
    have hp_le : p ≤ 4 ^ Λ.card * F.card := by
      rw [← hB_card]
      calc p = (Finset.univ : Finset (ZMod p)).card := (ZMod.card p).symm
        _ = ∑ b ∈ B, ((Finset.univ : Finset (ZMod p)).filter (fun y => φ y = b)).card :=
            Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
        _ ≤ ∑ _b ∈ B, F.card := Finset.sum_le_sum fun b hb => hb₀_max b hb
        _ = B.card * F.card := by simp
    have hF_ne : F.Nonempty := by
      by_contra hF0
      rw [Finset.not_nonempty_iff_eq_empty.mp hF0] at hp_le
      simp at hp_le
      omega
    obtain ⟨y₀, hy₀⟩ := hF_ne
    have hy₀_φ : φ y₀ = b₀ := (Finset.mem_filter.mp hy₀).2
    let Bohr : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).filter
      (fun x => ∀ γ ∈ Λ, 0 ≤ Real.cos (2 * Real.pi * (((x * γ).val : ℕ) : ℝ) / (p : ℝ)))
    have hF_le_Bohr : F.card ≤ Bohr.card := by
      refine Finset.card_le_card_of_injOn (fun y => y - y₀) ?_ ?_
      · intro y hy
        have hy_φ : φ y = φ y₀ := (Finset.mem_filter.mp hy).2.trans hy₀_φ.symm
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun γ hγ => ?_⟩
        have hdiv_eq : ((y * γ).val * 4) / p = ((y₀ * γ).val * 4) / p := by
          have := congr_arg (fun g => (g ⟨γ, hγ⟩).val) hy_φ
          simpa [φ] using this
        let k := ((y * γ).val * 4) / p
        have hy_div : p * k + ((y * γ).val * 4) % p = (y * γ).val * 4 :=
          Nat.div_add_mod ((y * γ).val * 4) p
        have hy_mod : ((y * γ).val * 4) % p < p := Nat.mod_lt _ hp_pos
        have hy0_div : p * k + ((y₀ * γ).val * 4) % p = (y₀ * γ).val * 4 := by
          dsimp only [k]
          rw [hdiv_eq]
          exact Nat.div_add_mod ((y₀ * γ).val * 4) p
        have hy0_mod : ((y₀ * γ).val * 4) % p < p := Nat.mod_lt _ hp_pos
        have hpk1 : p * (k + 1) = p * k + p := by ring
        have hy1 : p * k ≤ (y * γ).val * 4 := Nat.le.intro hy_div
        have hy2 : (y * γ).val * 4 < p * (k + 1) := by linarith
        have hy01 : p * k ≤ (y₀ * γ).val * 4 := Nat.le.intro hy0_div
        have hy02 : (y₀ * γ).val * 4 < p * (k + 1) := by linarith
        have hy1R : (p : ℝ) * (k : ℝ) ≤ (((y * γ).val : ℕ) : ℝ) * 4 := by exact_mod_cast hy1
        have hy2R : (((y * γ).val : ℕ) : ℝ) * 4 < (p : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hy2
        have hy01R : (p : ℝ) * (k : ℝ) ≤ (((y₀ * γ).val : ℕ) : ℝ) * 4 := by exact_mod_cast hy01
        have hy02R : (((y₀ * γ).val : ℕ) : ℝ) * 4 < (p : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hy02
        let d := (((y * γ).val : ℕ) : ℝ) - (((y₀ * γ).val : ℕ) : ℝ)
        have hdiff_hi : d * 4 < (p : ℝ) := by dsimp [d]; linarith
        have hdiff_lo : -(p : ℝ) < d * 4 := by dsimp [d]; linarith
        rw [← E142P52189H3.re_stdAddChar, sub_mul, E142P52189H3.stdAddChar_sub,
          Complex.exp_ofReal_mul_I_re]
        apply Real.cos_nonneg_of_mem_Icc
        have hpi : 0 < Real.pi := Real.pi_pos
        have hden_pos : 0 < 2 * (p : ℝ) := by positivity
        let α := 2 * Real.pi * d / (p : ℝ)
        have hα_mul : α * (2 * (p : ℝ)) = Real.pi * (d * 4) := by
          dsimp [α]
          field_simp
          ring
        constructor
        · have hmul : -(Real.pi / 2) * (2 * (p : ℝ)) ≤ α * (2 * (p : ℝ)) := by
            rw [hα_mul]
            have h1 : Real.pi * (-(p : ℝ)) ≤ Real.pi * (d * 4) :=
              mul_le_mul_of_nonneg_left hdiff_lo.le hpi.le
            linarith
          exact le_of_mul_le_mul_right hmul hden_pos
        · have hmul : α * (2 * (p : ℝ)) ≤ (Real.pi / 2) * (2 * (p : ℝ)) := by
            rw [hα_mul]
            have h1 : Real.pi * (d * 4) ≤ Real.pi * (p : ℝ) :=
              mul_le_mul_of_nonneg_left hdiff_hi.le hpi.le
            linarith
          exact le_of_mul_le_mul_right hmul hden_pos
      · intro y₁ _ y₂ _ heq
        dsimp only at heq
        calc y₁ = (y₁ - y₀) + y₀ := (sub_add_cancel y₁ y₀).symm
          _ = (y₂ - y₀) + y₀ := by rw [heq]
          _ = y₂ := sub_add_cancel y₂ y₀
    have hp_leR : (p : ℝ) ≤ (4 : ℝ) ^ Λ.card * (F.card : ℝ) := by exact_mod_cast hp_le
    have hF_leR : (F.card : ℝ) ≤ (Bohr.card : ℝ) := by exact_mod_cast hF_le_Bohr
    dsimp only [Bohr] at hF_leR
    have hmul := mul_le_mul_of_nonneg_left hF_leR (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ Λ.card)
    rw [div_le_iff₀ (by positivity)]
    linarith
