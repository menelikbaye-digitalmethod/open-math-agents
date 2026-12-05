import OMAReductions.R_Erdos101_erdos_101_R9_H2_R3
import Mathlib

namespace OMA.P_Erdos101_erdos_101_R9_H2_R3_H1

open Finset
open scoped Classical

private lemma dot_expand (a b : Fin 3 → ℝ) :
    dotProduct a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [dotProduct, Fin.sum_univ_three]

private lemma exists_orth_basis (p : Fin 3 → ℝ) (hp : p ≠ 0) :
    ∃ u1 u2 : Fin 3 → ℝ,
      dotProduct u1 p = 0 ∧ dotProduct u2 p = 0 ∧ dotProduct u1 u2 = 0 ∧
      0 < dotProduct u1 u1 ∧ 0 < dotProduct u2 u2 ∧ 0 < dotProduct p p ∧
      ∀ v : Fin 3 → ℝ,
        v = (dotProduct u1 v / dotProduct u1 u1) • u1 +
            (dotProduct u2 v / dotProduct u2 u2) • u2 +
            (dotProduct p v / dotProduct p p) • p := by
  have hp_sq : 0 < dotProduct p p := by
    rw [dot_expand]
    by_contra hle
    push_neg at hle
    have h0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
    have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
    have h2 : p 2 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
    apply hp
    ext i
    fin_cases i <;> assumption
  have hdot_zero : ∀ u1 u2 : Fin 3 → ℝ,
      dotProduct u1 p = 0 → dotProduct u2 p = 0 → dotProduct u1 u2 = 0 →
      0 < dotProduct u1 u1 → 0 < dotProduct u2 u2 →
      (∀ r : Fin 3 → ℝ, dotProduct u1 r = 0 → dotProduct u2 r = 0 → dotProduct p r = 0 → r = 0) →
      ∀ v : Fin 3 → ℝ,
        v = (dotProduct u1 v / dotProduct u1 u1) • u1 +
            (dotProduct u2 v / dotProduct u2 u2) • u2 +
            (dotProduct p v / dotProduct p p) • p := by
    intro u1 u2 h1p h2p h12 h11 h22 hkill v
    let c1 := dotProduct u1 v / dotProduct u1 u1
    let c2 := dotProduct u2 v / dotProduct u2 u2
    let c3 := dotProduct p v / dotProduct p p
    let r := v - (c1 • u1 + c2 • u2 + c3 • p)
    have hr1 : dotProduct u1 r = 0 := by
      simp only [r, c1, c2, c3, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [h12, h1p]
      field_simp [h11.ne']
      ring
    have hr2 : dotProduct u2 r = 0 := by
      simp only [r, c1, c2, c3, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_comm u2 u1, h12, h2p]
      field_simp [h22.ne']
      ring
    have hr3 : dotProduct p r = 0 := by
      simp only [r, c1, c2, c3, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_comm p u1, h1p, dotProduct_comm p u2, h2p]
      field_simp [hp_sq.ne']
      ring
    have hr0 : r = 0 := hkill r hr1 hr2 hr3
    exact sub_eq_zero.mp hr0
  by_cases h01 : p 0 = 0 ∧ p 1 = 0
  · obtain ⟨hp0, hp1⟩ := h01
    have hp2 : p 2 ≠ 0 := by
      intro h2
      apply hp; ext i; fin_cases i <;> assumption
    let u1 : Fin 3 → ℝ := fun i => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0
    let u2 : Fin 3 → ℝ := fun i => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0
    have h1p : dotProduct u1 p = 0 := by rw [dot_expand]; dsimp [u1]; linarith
    have h2p : dotProduct u2 p = 0 := by rw [dot_expand]; dsimp [u2]; linarith
    have h12 : dotProduct u1 u2 = 0 := by rw [dot_expand]; dsimp [u1, u2]; ring
    have h11 : 0 < dotProduct u1 u1 := by rw [dot_expand]; dsimp [u1]; norm_num
    have h22 : 0 < dotProduct u2 u2 := by rw [dot_expand]; dsimp [u2]; norm_num
    refine ⟨u1, u2, h1p, h2p, h12, h11, h22, hp_sq, hdot_zero u1 u2 h1p h2p h12 h11 h22 ?_⟩
    intro r hr1 hr2 hr3
    rw [dot_expand] at hr1 hr2 hr3
    dsimp [u1, u2] at hr1 hr2
    have r0 : r 0 = 0 := by linarith
    have r1 : r 1 = 0 := by linarith
    have r2 : r 2 = 0 := by
      have : p 2 * r 2 = 0 := by rw [hp0, hp1] at hr3; linarith
      exact (mul_eq_zero.mp this).resolve_left hp2
    ext i; fin_cases i <;> assumption
  · have hs01 : 0 < p 0 * p 0 + p 1 * p 1 := by
      by_contra hle
      push_neg at hle
      apply h01
      exact ⟨by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)],
             by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]⟩
    let u1 : Fin 3 → ℝ := fun i => match i with
      | ⟨0, _⟩ => -(p 1) | ⟨1, _⟩ => p 0 | ⟨2, _⟩ => 0
    let u2 : Fin 3 → ℝ := fun i => match i with
      | ⟨0, _⟩ => -(p 0 * p 2) | ⟨1, _⟩ => -(p 1 * p 2) | ⟨2, _⟩ => p 0 * p 0 + p 1 * p 1
    have h1p : dotProduct u1 p = 0 := by rw [dot_expand]; dsimp [u1]; ring
    have h2p : dotProduct u2 p = 0 := by rw [dot_expand]; dsimp [u2]; ring
    have h12 : dotProduct u1 u2 = 0 := by rw [dot_expand]; dsimp [u1, u2]; ring
    have h11 : 0 < dotProduct u1 u1 := by rw [dot_expand]; dsimp [u1]; linarith
    have h22 : 0 < dotProduct u2 u2 := by
      rw [dot_expand]; dsimp [u2]
      have hfac : -(p 0 * p 2) * -(p 0 * p 2) + -(p 1 * p 2) * -(p 1 * p 2) +
          (p 0 * p 0 + p 1 * p 1) * (p 0 * p 0 + p 1 * p 1) =
          (p 0 * p 0 + p 1 * p 1) * (p 0 * p 0 + p 1 * p 1 + p 2 * p 2) := by ring
      rw [hfac]
      have hsum : 0 < p 0 * p 0 + p 1 * p 1 + p 2 * p 2 := by rw [dot_expand] at hp_sq; linarith
      exact mul_pos hs01 hsum
    refine ⟨u1, u2, h1p, h2p, h12, h11, h22, hp_sq, hdot_zero u1 u2 h1p h2p h12 h11 h22 ?_⟩
    intro r hr1 hr2 hr3
    rw [dot_expand] at hr1 hr2 hr3 hp_sq
    dsimp [u1, u2] at hr1 hr2
    have hpr2 : (p 0 * p 0 + p 1 * p 1 + p 2 * p 2) * r 2 = 0 := by
      linear_combination hr2 + p 2 * hr3
    have r2 : r 2 = 0 := (mul_eq_zero.mp hpr2).resolve_left (by linarith)
    have hr3' : p 0 * r 0 + p 1 * r 1 = 0 := by rw [r2] at hr3; linarith
    have hpr0 : (p 0 * p 0 + p 1 * p 1) * r 0 = 0 := by linear_combination p 0 * hr3' - p 1 * hr1
    have hpr1 : (p 0 * p 0 + p 1 * p 1) * r 1 = 0 := by linear_combination p 1 * hr3' + p 0 * hr1
    have r0 : r 0 = 0 := (mul_eq_zero.mp hpr0).resolve_left hs01.ne'
    have r1 : r 1 = 0 := (mul_eq_zero.mp hpr1).resolve_left hs01.ne'
    ext i; fin_cases i <;> assumption

theorem erdos_101_r9_h2_r3_h1 : OMA.R_Erdos101_erdos_101_R9_H2_R3.H1 := by
  intro V W p hp hzero hpoints hcap hfour hnormals
  obtain ⟨u1, u2, h1p, h2p, h12, h11, h22, hpp, hexpand⟩ := exists_orth_basis p (hzero p hp)
  have hbad_fin : ∀ F : Finset ℝ, ∃ t : ℝ, t ∉ F := fun F => by
    by_cases hne : F.Nonempty
    · refine ⟨F.max' hne + 1, fun hmem => ?_⟩
      have := Finset.le_max' F _ hmem
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, by simp [hne]⟩
  let F : Finset ℝ := (V.erase p).image (fun v => -(dotProduct u1 v) / (dotProduct u2 v))
  obtain ⟨t, htF⟩ := hbad_fin F
  let einf : Fin 3 → ℝ := u1 + t • u2
  have heinf_p : dotProduct einf p = 0 := by
    simp only [einf, add_dotProduct, smul_dotProduct, smul_eq_mul, h1p, h2p, mul_zero, add_zero]
  have heinf_ne : ∀ v ∈ V.erase p, dotProduct einf v ≠ 0 := by
    intro v hv h0
    have hvV : v ∈ V := Finset.mem_of_mem_erase hv
    have hvne : v ≠ p := (Finset.mem_erase.mp hv).1
    have hlin : dotProduct u1 v + t * dotProduct u2 v = 0 := by
      simpa [einf, add_dotProduct, smul_dotProduct, smul_eq_mul] using h0
    by_cases hu2 : dotProduct u2 v = 0
    · have hu1 : dotProduct u1 v = 0 := by rw [hu2] at hlin; linarith
      have hv_eq := hexpand v
      simp only [hu1, hu2, zero_div, zero_smul, zero_add] at hv_eq
      exact hpoints v hvV p hp hvne (dotProduct p v / dotProduct p p) hv_eq
    · apply htF
      refine Finset.mem_image.mpr ⟨v, hv, ?_⟩
      field_simp [hu2]
      linarith
  let φ : (Fin 3 → ℝ) → ℝ × ℝ :=
    fun v => (dotProduct u2 v / dotProduct einf v, dotProduct p v / dotProduct einf v)
  have hφ_inj : Set.InjOn φ ((V.erase p : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) := by
    intro v1 hv1 v2 hv2 hEq
    have hd1 : dotProduct einf v1 ≠ 0 := heinf_ne v1 hv1
    have hd2 : dotProduct einf v2 ≠ 0 := heinf_ne v2 hv2
    have h1 : dotProduct u2 v1 / dotProduct einf v1 = dotProduct u2 v2 / dotProduct einf v2 :=
      congr_arg Prod.fst hEq
    have h2 : dotProduct p v1 / dotProduct einf v1 = dotProduct p v2 / dotProduct einf v2 :=
      congr_arg Prod.snd hEq
    let lam := dotProduct einf v1 / dotProduct einf v2
    have hlam_e : dotProduct einf v1 = lam * dotProduct einf v2 := by
      dsimp [lam]; field_simp [hd2]
    have hlam_2 : dotProduct u2 v1 = lam * dotProduct u2 v2 := by
      dsimp [lam]; rw [div_eq_div_iff hd1 hd2] at h1; field_simp [hd2]; linarith
    have hlam_p : dotProduct p v1 = lam * dotProduct p v2 := by
      dsimp [lam]; rw [div_eq_div_iff hd1 hd2] at h2; field_simp [hd2]; linarith
    have hlam_1 : dotProduct u1 v1 = lam * dotProduct u1 v2 := by
      have ha : dotProduct einf v1 = dotProduct u1 v1 + t * dotProduct u2 v1 := by
        simp [einf, add_dotProduct, smul_dotProduct, smul_eq_mul]
      have hb : dotProduct einf v2 = dotProduct u1 v2 + t * dotProduct u2 v2 := by
        simp [einf, add_dotProduct, smul_dotProduct, smul_eq_mul]
      linear_combination -ha + hlam_e + lam * hb - t * hlam_2
    have hv1_eq : v1 = lam • v2 := by
      rw [hexpand v1, hexpand v2, hlam_1, hlam_2, hlam_p]
      simp only [mul_div_assoc, smul_add, smul_smul]
    by_contra hne
    exact hpoints v1 (Finset.mem_of_mem_erase hv1) v2 (Finset.mem_of_mem_erase hv2) hne lam hv1_eq
  let S : Finset (ℝ × ℝ) := (V.erase p).image φ
  have hf_exists : Nonempty (↥(V.erase p) ≃ ↥S) := by
    refine ⟨Equiv.ofBijective
      (fun v => ⟨φ v.val, Finset.mem_image_of_mem φ v.prop⟩) ⟨?_, ?_⟩⟩
    · intro a b hab
      exact Subtype.ext (hφ_inj a.prop b.prop (congr_arg Subtype.val hab))
    · intro q
      obtain ⟨v, hv, hqv⟩ := Finset.mem_image.mp q.prop
      exact ⟨⟨v, hv⟩, Subtype.ext hqv⟩
  let f : ↥(V.erase p) ≃ ↥S :=
    Equiv.ofBijective (fun v => ⟨φ v.val, Finset.mem_image_of_mem φ v.prop⟩)
      ⟨fun a b hab => Subtype.ext (hφ_inj a.prop b.prop (congr_arg Subtype.val hab)),
       fun q => by
         obtain ⟨v, hv, hqv⟩ := Finset.mem_image.mp q.prop
         exact ⟨⟨v, hv⟩, Subtype.ext hqv⟩⟩
  have hf_val : ∀ v : ↥(V.erase p), (f v).val = φ v.val := fun _ => rfl
  -- Helper: counting S.filter P equals counting (V.erase p).filter (P ∘ φ)
  have hS_filter_card : ∀ P : ℝ × ℝ → Prop,
      (S.filter P).card = ((V.erase p).filter (fun v => P (φ v))).card := by
    intro P
    have heq : S.filter P = ((V.erase p).filter (fun v => P (φ v))).image φ := by
      ext q
      simp only [S, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hP⟩
        exact ⟨v, ⟨hv, hP⟩, rfl⟩
      · rintro ⟨v, ⟨hv, hP⟩, rfl⟩
        exact ⟨⟨v, hv, rfl⟩, hP⟩
    rw [heq]
    exact Finset.card_image_of_injOn (hφ_inj.mono (by intro v hv; exact (Finset.mem_filter.mp hv).1))
  -- Vertical planes W_vert and columns C
  let W_vert := W.filter (fun w => dotProduct w p = 0)
  let W_nonvert := W.filter (fun w => dotProduct w p ≠ 0)
  let colMap : (Fin 3 → ℝ) → ℝ := fun w =>
    let α := dotProduct u1 w / dotProduct u1 u1;
    let β := dotProduct u2 w / dotProduct u2 u2 - t * α;
    (-α) / β
  have hW_vert_decomp : ∀ w ∈ W_vert,
      let α := dotProduct u1 w / dotProduct u1 u1
      let β := dotProduct u2 w / dotProduct u2 u2 - t * α
      β ≠ 0 ∧ w = β • (u2 - colMap w • einf) := by
    intro w hw
    have hwW : w ∈ W := (Finset.mem_filter.mp hw).1
    have hwp : dotProduct w p = 0 := (Finset.mem_filter.mp hw).2
    have hpw : dotProduct p w = 0 := by rw [dotProduct_comm]; exact hwp
    set α := dotProduct u1 w / dotProduct u1 u1
    set β := dotProduct u2 w / dotProduct u2 u2 - t * α
    have hw_eq : w = α • einf + β • u2 := by
      have hexp := hexpand w
      rw [hpw, zero_div, zero_smul, add_zero] at hexp
      calc w = α • u1 + (dotProduct u2 w / dotProduct u2 u2) • u2 := hexp
        _ = α • (u1 + t • u2) + (dotProduct u2 w / dotProduct u2 u2 - t * α) • u2 := by
            rw [smul_add, smul_smul, sub_smul, mul_comm t α]; abel
    have hβ : β ≠ 0 := by
      intro hβ0
      rw [hβ0, zero_smul, add_zero] at hw_eq
      have hα0 : α ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hw_eq
        exact (hfour w hwW).1 hw_eq
      have hfilt_sub : V.filter (fun v => dotProduct w v = 0) ⊆ {p} := by
        intro v hv
        rw [Finset.mem_singleton]
        by_contra hvp
        have hv_er : v ∈ V.erase p := Finset.mem_erase.mpr ⟨hvp, (Finset.mem_filter.mp hv).1⟩
        have hdot0 : dotProduct w v = 0 := (Finset.mem_filter.mp hv).2
        rw [hw_eq, smul_dotProduct, smul_eq_mul] at hdot0
        exact heinf_ne v hv_er ((mul_eq_zero.mp hdot0).resolve_left hα0)
      have hle1 : (V.filter (fun v => dotProduct w v = 0)).card ≤ 1 :=
        (Finset.card_le_card hfilt_sub).trans (by simp)
      have h4 := (hfour w hwW).2
      omega
    refine ⟨hβ, ?_⟩
    have hmul : β * (-α / β) = -α := by field_simp [hβ]
    change w = β • (u2 - (-α / β) • einf)
    rw [hw_eq, smul_sub, smul_smul, hmul, neg_smul, sub_neg_eq_add, add_comm]
  have hcol_inj : Set.InjOn colMap (W_vert : Set (Fin 3 → ℝ)) := by
    intro w1 hw1 w2 hw2 hEq
    obtain ⟨hβ1, h1⟩ := hW_vert_decomp w1 hw1
    obtain ⟨hβ2, h2⟩ := hW_vert_decomp w2 hw2
    set b1 := dotProduct u2 w1 / dotProduct u2 u2 - t * (dotProduct u1 w1 / dotProduct u1 u1)
    set b2 := dotProduct u2 w2 / dotProduct u2 u2 - t * (dotProduct u1 w2 / dotProduct u1 u1)
    rw [hEq] at h1
    have hw12 : w1 = (b1 / b2) • w2 := by
      calc w1 = b1 • (u2 - colMap w2 • einf) := h1
        _ = (b1 / b2) • (b2 • (u2 - colMap w2 • einf)) := by
            rw [smul_smul]; congr 1; field_simp [hβ2]
        _ = (b1 / b2) • w2 := by rw [← h2]
    by_contra hne
    exact hnormals w1 (Finset.mem_filter.mp hw1).1 w2 (Finset.mem_filter.mp hw2).1 hne _ hw12
  let C : Finset ℝ := W_vert.image colMap
  -- Non-vertical planes W_nonvert and lines L
  let lineMap : (Fin 3 → ℝ) → ℝ × ℝ := fun w =>
    let c1 := dotProduct u1 w / dotProduct u1 u1
    let c2 := dotProduct u2 w / dotProduct u2 u2
    let c3 := dotProduct p w / dotProduct p p
    (-(c2 - t * c1) / c3, -c1 / c3)
  have hW_nonvert_decomp : ∀ w ∈ W_nonvert,
      let c3 := dotProduct p w / dotProduct p p
      c3 ≠ 0 ∧ w = c3 • (p - (lineMap w).1 • u2 - (lineMap w).2 • einf) := by
    intro w hw
    have hwp : dotProduct w p ≠ 0 := (Finset.mem_filter.mp hw).2
    have hpw : dotProduct p w ≠ 0 := by rw [dotProduct_comm]; exact hwp
    set c1 := dotProduct u1 w / dotProduct u1 u1
    set c2 := dotProduct u2 w / dotProduct u2 u2
    set c3 := dotProduct p w / dotProduct p p
    have hc3 : c3 ≠ 0 := div_ne_zero hpw hpp.ne'
    refine ⟨hc3, ?_⟩
    have hexp := hexpand w
    have hm1 : c3 * (-(c2 - t * c1) / c3) = -(c2 - t * c1) := by field_simp [hc3]
    have hm2 : c3 * (-c1 / c3) = -c1 := by field_simp [hc3]
    change w = c3 • (p - (-(c2 - t * c1) / c3) • u2 - (-c1 / c3) • (u1 + t • u2))
    rw [smul_sub, smul_sub, smul_smul, smul_smul, hm1, hm2]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hi := congr_fun hexp i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    linarith
  have hline_inj : Set.InjOn lineMap (W_nonvert : Set (Fin 3 → ℝ)) := by
    intro w1 hw1 w2 hw2 hEq
    obtain ⟨hc1, h1⟩ := hW_nonvert_decomp w1 hw1
    obtain ⟨hc2, h2⟩ := hW_nonvert_decomp w2 hw2
    set d1 := dotProduct p w1 / dotProduct p p
    set d2 := dotProduct p w2 / dotProduct p p
    rw [hEq] at h1
    have hw12 : w1 = (d1 / d2) • w2 := by
      calc w1 = d1 • (p - (lineMap w2).1 • u2 - (lineMap w2).2 • einf) := h1
        _ = (d1 / d2) • (d2 • (p - (lineMap w2).1 • u2 - (lineMap w2).2 • einf)) := by
            rw [smul_smul]; congr 1; field_simp [hc2]
        _ = (d1 / d2) • w2 := by rw [← h2]
    by_contra hne
    exact hnormals w1 (Finset.mem_filter.mp hw1).1 w2 (Finset.mem_filter.mp hw2).1 hne _ hw12
  let L : Finset (ℝ × ℝ) := W_nonvert.image lineMap
  -- Now verify all 6 required properties
  refine ⟨S, L, C, f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. C.card = W_vert.card
    exact Finset.card_image_of_injOn hcol_inj
  · -- 2. Every column x has <= 3 points in S
    intro x
    rw [hS_filter_card]
    let wx := u2 - x • einf
    have hwx_ne : wx ≠ 0 := by
      intro h0
      have hdot : dotProduct u2 wx = 0 := by rw [h0, dotProduct_zero]
      have hdot' : dotProduct u2 wx = dotProduct u2 u2 - x * t * dotProduct u2 u2 := by
        simp only [wx, einf, dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul,
          dotProduct_comm u2 u1, h12, zero_add]; ring
      by_cases hx0 : x = 0
      · rw [hx0] at hdot'
        linarith
      · have hdot1 : dotProduct u1 wx = 0 := by rw [h0, dotProduct_zero]
        have hdot1' : dotProduct u1 wx = -x * dotProduct u1 u1 := by
          simp only [wx, einf, dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul,
            h12, mul_zero, add_zero]; ring
        have : x * dotProduct u1 u1 = 0 := by linarith
        exact (mul_eq_zero.mp this).elim hx0 h11.ne'
    have hwx_p : dotProduct wx p = 0 := by
      simp only [wx, sub_dotProduct, smul_dotProduct, smul_eq_mul, h2p, heinf_p, mul_zero, sub_zero]
    have hiff : ∀ v ∈ V.erase p, (φ v).1 = x ↔ dotProduct wx v = 0 := by
      intro v hv
      have hd : dotProduct einf v ≠ 0 := heinf_ne v hv
      dsimp only [φ, wx]
      rw [div_eq_iff hd, sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_eq_zero]
    have hfilt_eq : (V.erase p).filter (fun v => (φ v).1 = x) =
        (V.filter (fun v => dotProduct wx v = 0)).erase p := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hne, hvV⟩, hφx⟩
        exact ⟨hne, hvV, (hiff v (Finset.mem_erase.mpr ⟨hne, hvV⟩)).mp hφx⟩
      · rintro ⟨hne, hvV, hwxv⟩
        exact ⟨⟨hne, hvV⟩, (hiff v (Finset.mem_erase.mpr ⟨hne, hvV⟩)).mpr hwxv⟩
    rw [hfilt_eq]
    have hp_in : p ∈ V.filter (fun v => dotProduct wx v = 0) :=
      Finset.mem_filter.mpr ⟨hp, hwx_p⟩
    have her := Finset.card_erase_add_one hp_in
    have hle4 := hcap wx hwx_ne
    omega
  · -- 3. Every x ∈ C has exactly 3 points in S
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hβ, hw_eq⟩ := hW_vert_decomp w hw
    have hwW : w ∈ W := (Finset.mem_filter.mp hw).1
    have hwp : dotProduct w p = 0 := (Finset.mem_filter.mp hw).2
    rw [hS_filter_card]
    have hiff : ∀ v ∈ V.erase p, (φ v).1 = colMap w ↔ dotProduct w v = 0 := by
      intro v hv
      have hd : dotProduct einf v ≠ 0 := heinf_ne v hv
      conv_rhs => rw [hw_eq]
      rw [smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right hβ,
        sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_eq_zero]
      dsimp only [φ]
      rw [div_eq_iff hd]
    have hfilt_eq : (V.erase p).filter (fun v => (φ v).1 = colMap w) =
        (V.filter (fun v => dotProduct w v = 0)).erase p := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hne, hvV⟩, hφx⟩
        exact ⟨hne, hvV, (hiff v (Finset.mem_erase.mpr ⟨hne, hvV⟩)).mp hφx⟩
      · rintro ⟨hne, hvV, hwv⟩
        exact ⟨⟨hne, hvV⟩, (hiff v (Finset.mem_erase.mpr ⟨hne, hvV⟩)).mpr hwv⟩
    rw [hfilt_eq]
    have hp_in : p ∈ V.filter (fun v => dotProduct w v = 0) := Finset.mem_filter.mpr ⟨hp, hwp⟩
    have her := Finset.card_erase_add_one hp_in
    have h4 := (hfour w hwW).2
    omega
  · -- 4. Every non-vertical line y = m*x + b has <= 4 points in S
    intro m b
    rw [hS_filter_card]
    let wmb := p - m • u2 - b • einf
    have hwmb_p : dotProduct wmb p = dotProduct p p := by
      simp only [wmb, sub_dotProduct, smul_dotProduct, smul_eq_mul, h2p, heinf_p, mul_zero, sub_zero]
    have hwmb_ne : wmb ≠ 0 := by
      intro h0
      rw [h0, zero_dotProduct] at hwmb_p
      linarith
    have hiff : ∀ v ∈ V.erase p, (φ v).2 = m * (φ v).1 + b ↔ dotProduct wmb v = 0 := by
      intro v hv
      have hd : dotProduct einf v ≠ 0 := heinf_ne v hv
      dsimp only [φ, wmb]
      simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
      constructor
      · intro h
        have h' : dotProduct p v = m * dotProduct u2 v + b * dotProduct einf v := by
          have := congr_arg (· * dotProduct einf v) h
          field_simp [hd] at this ⊢
          linarith
        linarith
      · intro h
        field_simp [hd]
        linarith
    have hfilt_sub : (V.erase p).filter (fun v => (φ v).2 = m * (φ v).1 + b) ⊆
        V.filter (fun v => dotProduct wmb v = 0) := by
      intro v hv
      have hv_er := (Finset.mem_filter.mp hv).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hv_er, (hiff v hv_er).mp (Finset.mem_filter.mp hv).2⟩
    exact (Finset.card_le_card hfilt_sub).trans (hcap wmb hwmb_ne)
  · -- 5. Every l ∈ L has exactly 4 points in S
    intro l hl
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨hc3, hw_eq⟩ := hW_nonvert_decomp w hw
    have hwW : w ∈ W := (Finset.mem_filter.mp hw).1
    have hwp : dotProduct w p ≠ 0 := (Finset.mem_filter.mp hw).2
    rw [hS_filter_card]
    have hiff : ∀ v ∈ V.erase p,
        (φ v).2 = (lineMap w).1 * (φ v).1 + (lineMap w).2 ↔ dotProduct w v = 0 := by
      intro v hv
      have hd : dotProduct einf v ≠ 0 := heinf_ne v hv
      conv_rhs => rw [hw_eq]
      rw [smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right hc3]
      simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, φ]
      constructor
      · intro h
        have := congr_arg (· * dotProduct einf v) h
        field_simp [hd] at this ⊢
        linarith
      · intro h
        field_simp [hd]
        linarith
    have hfilt_eq : (V.erase p).filter (fun v => (φ v).2 = (lineMap w).1 * (φ v).1 + (lineMap w).2) =
        V.filter (fun v => dotProduct w v = 0) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hne, hvV⟩, hline⟩
        exact ⟨hvV, (hiff v (Finset.mem_erase.mpr ⟨hne, hvV⟩)).mp hline⟩
      · rintro ⟨hvV, hwv⟩
        have hne : v ≠ p := by rintro rfl; exact hwp hwv
        exact ⟨⟨hne, hvV⟩, (hiff v (Finset.mem_erase.mpr ⟨hne, hvV⟩)).mpr hwv⟩
    rw [hfilt_eq]
    exact (hfour w hwW).2
  · -- 6. Degree identity for each v ∈ V.erase p
    intro v
    rw [hf_val]
    have hd : dotProduct einf v.val ≠ 0 := heinf_ne v.val v.prop
    have hsplit : (W.filter (fun w => dotProduct w v.val = 0)).card =
        (W_nonvert.filter (fun w => dotProduct w v.val = 0)).card +
        (W_vert.filter (fun w => dotProduct w v.val = 0)).card := by
      have h := Finset.card_filter_add_card_filter_not
        (s := W.filter (fun w => dotProduct w v.val = 0)) (p := fun w => dotProduct w p ≠ 0)
      have h1 : (W.filter (fun w => dotProduct w v.val = 0)).filter (fun w => dotProduct w p ≠ 0) =
          W_nonvert.filter (fun w => dotProduct w v.val = 0) := by
        ext w; simp [W_nonvert, and_comm, and_left_comm]
      have h2 : (W.filter (fun w => dotProduct w v.val = 0)).filter (fun w => ¬ dotProduct w p ≠ 0) =
          W_vert.filter (fun w => dotProduct w v.val = 0) := by
        ext w; simp [W_vert, and_comm, and_left_comm]
      rw [h1, h2] at h
      exact h.symm
    rw [hsplit]
    have hnonvert_eq : (W_nonvert.filter (fun w => dotProduct w v.val = 0)).card =
        (L.filter (fun l => (φ v.val).2 = l.1 * (φ v.val).1 + l.2)).card := by
      have himg : L.filter (fun l => (φ v.val).2 = l.1 * (φ v.val).1 + l.2) =
          (W_nonvert.filter (fun w => dotProduct w v.val = 0)).image lineMap := by
        ext l
        simp only [L, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, hl⟩
          obtain ⟨hc3, hw_eq⟩ := hW_nonvert_decomp w hw
          refine ⟨w, ⟨hw, ?_⟩, rfl⟩
          rw [hw_eq, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right hc3]
          simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
          dsimp only [φ] at hl
          have := congr_arg (· * dotProduct einf v.val) hl
          field_simp [hd] at this ⊢
          linarith
        · rintro ⟨w, ⟨hw, hwv⟩, rfl⟩
          obtain ⟨hc3, hw_eq⟩ := hW_nonvert_decomp w hw
          refine ⟨⟨w, hw, rfl⟩, ?_⟩
          rw [hw_eq, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right hc3] at hwv
          simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul] at hwv
          dsimp only [φ]
          field_simp [hd]
          linarith
      rw [himg]
      exact (Finset.card_image_of_injOn
        (hline_inj.mono (by intro w hw; exact (Finset.mem_filter.mp hw).1))).symm
    have hvert_eq : (W_vert.filter (fun w => dotProduct w v.val = 0)).card =
        if (φ v.val).1 ∈ C then 1 else 0 := by
      have himg : C.filter (fun x => (φ v.val).1 = x) =
          (W_vert.filter (fun w => dotProduct w v.val = 0)).image colMap := by
        ext x
        simp only [C, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, hx⟩
          obtain ⟨hβ, hw_eq⟩ := hW_vert_decomp w hw
          refine ⟨w, ⟨hw, ?_⟩, rfl⟩
          rw [hw_eq, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right hβ,
            sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_eq_zero]
          dsimp only [φ] at hx
          exact (div_eq_iff hd).mp hx
        · rintro ⟨w, ⟨hw, hwv⟩, rfl⟩
          obtain ⟨hβ, hw_eq⟩ := hW_vert_decomp w hw
          refine ⟨⟨w, hw, rfl⟩, ?_⟩
          rw [hw_eq, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right hβ,
            sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_eq_zero] at hwv
          dsimp only [φ]
          exact (div_eq_iff hd).mpr hwv
      have hcard_img : (W_vert.filter (fun w => dotProduct w v.val = 0)).card =
          (C.filter (fun x => (φ v.val).1 = x)).card := by
        rw [himg]
        exact (Finset.card_image_of_injOn
          (hcol_inj.mono (by intro w hw; exact (Finset.mem_filter.mp hw).1))).symm
      rw [hcard_img]
      split_ifs with hmem
      · have hsing : C.filter (fun x => (φ v.val).1 = x) = {(φ v.val).1} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ hmem, h.symm⟩⟩
        rw [hsing, Finset.card_singleton]
      · have hemp : C.filter (fun x => (φ v.val).1 = x) = ∅ := by
          ext x
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          rintro hx hEq
          exact hmem (hEq ▸ hx)
        rw [hemp, Finset.card_empty]
    rw [hnonvert_eq, hvert_eq]

end OMA.P_Erdos101_erdos_101_R9_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R3.H1 :=
  OMA.P_Erdos101_erdos_101_R9_H2_R3_H1.erdos_101_r9_h2_r3_h1
