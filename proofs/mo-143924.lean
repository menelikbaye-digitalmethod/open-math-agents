import OMAStatements.S_mo_143924
import Mathlib

namespace OMA.S_mo_143924

lemma coordinates (D : (ℝ × ℝ) →L[ℝ] ℝ) (h : ℝ × ℝ) :
    D h = h.1 * D (1, 0) + h.2 * D (0, 1) := by
  have he : h = h.1 • (1, 0) + h.2 • (0, 1) := by
    ext <;> simp
  calc
    D h = D (h.1 • (1, 0) + h.2 • (0, 1)) := congrArg D he
    _ = _ := by rw [map_add, map_smul, map_smul]; rfl

lemma hyper_equiv (u v : (ℝ × ℝ) → ℝ)
    (Du Dv : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ) (p : ℝ × ℝ) :
    PDE u v Du Dv p ↔ HyperbolicODE u v Du Dv p := by
  constructor
  · rintro ⟨hx, hv, hc, hd⟩ h
    apply Prod.ext
    · simp only [hmul, coordinates (Du p) h]
      rw [hx, hd, hv]
      ring
    · simp only [hmul, coordinates (Dv p) h]
      rw [← hc, hx, hv]
      ring
  · intro H
    have hx := congrArg Prod.fst (H (1, 0))
    have hv := congrArg Prod.snd (H (1, 0))
    have hy := congrArg Prod.fst (H (0, 1))
    have hw := congrArg Prod.snd (H (0, 1))
    simp [hmul] at hx hv hy hw
    unfold PDE
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

lemma dec_equiv (u v : (ℝ × ℝ) → ℝ)
    (Du Dv : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ) (p : ℝ × ℝ)
    (hu : HasFDerivAt u (Du p) p) (hv : HasFDerivAt v (Dv p) p) :
    PDE u v Du Dv p ↔ Decoupled u v Du Dv p := by
  unfold PDE Decoupled
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
  constructor
  · rintro ⟨hx, hvx, hc, hd⟩
    refine ⟨hu.add hv, hu.sub hv, ?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨_, _, hax, hay, hbx, hby⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

end OMA.S_mo_143924

theorem OMA.solution : type_of% @OMA.S_mo_143924.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro z w
    apply Prod.ext <;> simp only [OMA.S_mo_143924.diagonal, OMA.S_mo_143924.hmul] <;> ring
  · intro z
    apply Prod.ext <;> simp only [OMA.S_mo_143924.diagonal, OMA.S_mo_143924.undiagonal] <;> ring
  · intro z
    apply Prod.ext <;> simp only [OMA.S_mo_143924.diagonal, OMA.S_mo_143924.undiagonal] <;> ring
  · intro U hU u v Du Dv hu hv
    constructor
    · constructor
      · intro H p hp
        exact (OMA.S_mo_143924.hyper_equiv u v Du Dv p).mp (H p hp)
      · intro H p hp
        exact (OMA.S_mo_143924.hyper_equiv u v Du Dv p).mpr (H p hp)
    · constructor
      · intro H p hp
        exact (OMA.S_mo_143924.dec_equiv u v Du Dv p (hu p hp) (hv p hp)).mp (H p hp)
      · intro H p hp
        exact (OMA.S_mo_143924.dec_equiv u v Du Dv p (hu p hp) (hv p hp)).mpr (H p hp)
