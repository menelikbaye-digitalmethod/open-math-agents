import OMAStatements.S_arxiv_2511_09012

open Asymptotics Filter OMA.S_arxiv_2511_09012
open scoped InnerProductSpace Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_09012.main := by
  refine ⟨fun d m e hm hdecr hrec => ?_, fun d θ r s hθ w hw => ?_, fun θ m x hθ hm hc hx => ?_⟩
  · have hm1 : 1 - m ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hm).2.ne'
    let w := (1 - m)⁻¹
    have hw : 1 - w + w * m = 0 := by dsimp [w]; field_simp [hm1]; ring
    have hbl (x y z : EuclideanSpace ℝ (Fin d)) :
        blend w x y z = (2 * w * (1 - w) + w ^ 2 * m) • (y - m • x) + w ^ 2 • (z - m • y) := by
      have hz : (1 - w) ^ 2 + (2 * w * (1 - w) + w ^ 2 * m) * m = 0 := by
        linear_combination (1 - w + w * m) * hw
      unfold blend
      calc _ = (2 * w * (1 - w) + w ^ 2 * m) • (y - m • x) + w ^ 2 • (z - m • y) +
          ((1 - w) ^ 2 + (2 * w * (1 - w) + w ^ 2 * m) * m) • x := by module
        _ = _ := by rw [hz, zero_smul, add_zero]
    have hrec' : (fun n : ℕ => e (n + 2) - m • e (n + 1)) =o[atTop] e :=
      (hrec.comp_tendsto (tendsto_add_atTop_nat 1)).trans_isBigO
        (IsBigO.of_bound' (hdecr.mono fun _ h => h.le))
    refine ⟨fun a b => ⟨fun ⟨hq, hd⟩ => ?_, by
        rintro ⟨rfl, rfl⟩; constructor <;> field_simp [hm1] <;> ring⟩,
      ((hrec.const_smul_left (2 * w * (1 - w) + w ^ 2 * m)).add
        (hrec'.const_smul_left (w ^ 2))).congr_left
        fun n => (hbl (e n) (e (n + 1)) (e (n + 2))).symm,
      fun hex n => by
        change blend w (e n) (e (n + 1)) (e (n + 2)) = 0
        rw [hbl, sub_eq_zero.mpr (hex n), sub_eq_zero.mpr (hex (n + 1)),
          smul_zero, smul_zero, add_zero]⟩
    have hb : b = 1 / (1 - m) ^ 2 := (eq_div_iff (pow_ne_zero 2 hm1)).mpr (by nlinarith)
    exact ⟨by rw [show a = -2 * b * m by linarith, hb]; ring, hb⟩
  · let A := ‖r - s‖ ^ 2 + θ ^ 2
    have hA : 0 < A := by positivity
    let v := fittedWeight θ r s
    have hv : v * A = ⟪r - s, r⟫_ℝ + θ ^ 2 := div_mul_cancel₀ _ hA.ne'
    have hex (t : ℝ) : fitLoss θ r s t = A * t ^ 2 - 2 * (v * A) * t + ‖r‖ ^ 2 + θ ^ 2 := by
      rw [hv]; unfold fitLoss
      rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      dsimp [A]; ring
    have : 0 < A * (w - v) ^ 2 := mul_pos hA (sq_pos_of_ne_zero (sub_ne_zero.mpr hw))
    linarith [hex w, hex v, show A * w ^ 2 - 2 * (v * A) * w - (A * v ^ 2 - 2 * (v * A) * v) =
      A * (w - v) ^ 2 by ring]
  · dsimp only
    let r := m * x - x
    let w := fittedWeight θ r (m * r)
    let A := (1 - m) ^ 4 * x ^ 2 + θ ^ 2
    have hA : 0 < A := by positivity
    have hgap : 1 - (1 - m) * w = m * θ ^ 2 / A := by
      have hw : w = ((1 - m) ^ 3 * x ^ 2 + θ ^ 2) / A := by
        unfold w fittedWeight
        rw [Real.inner_apply, Real.norm_eq_abs, sq_abs]; dsimp [r, A]; congr 1 <;> ring
      rw [hw]; field_simp [hA.ne']; dsimp [A]; ring
    have hg0 : 1 - (1 - m) * w ≠ 0 := hgap ▸ div_ne_zero (mul_ne_zero hm (pow_ne_zero 2 hθ.ne')) hA.ne'
    have hbl : (1 - w) ^ 2 * x + 2 * w * (1 - w) * (m * x) + w ^ 2 * (m ^ 2 * x) =
        (1 - (1 - m) * w) ^ 2 * x := by ring
    refine ⟨fun h => hg0 ?_, hbl.trans (by rw [hgap]), hbl ▸ mul_ne_zero (pow_ne_zero 2 hg0) hx⟩
    change w = (1 - m)⁻¹ at h
    rw [h, mul_inv_cancel₀ (sub_ne_zero.mpr (abs_lt.mp hc).2.ne'), sub_self]
