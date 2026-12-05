import OMAStatements.S_mo_342905

open OMA.S_mo_342905

section

variable {V E L : Type*} (layer : V → L) (src dst : E → V)

private theorem gauge_mul (g h : L → Circle) (z : Config V E) :
    layerAction layer src dst (g * h) z = layerAction layer src dst g (layerAction layer src dst h z) := by
  apply Prod.ext
  · funext v
    simp [layerAction, mul_assoc]
  · funext e
    simp only [layerAction, Pi.mul_apply, mul_inv_rev]
    ac_rfl

private theorem gauge_one (z : Config V E) : layerAction layer src dst 1 z = z := by
  simp [layerAction]

private noncomputable def gaugePerm (g : L → Circle) : Equiv.Perm (Config V E) where
  toFun := layerAction layer src dst g
  invFun := layerAction layer src dst g⁻¹
  left_inv z := by rw [← gauge_mul, inv_mul_cancel, gauge_one]
  right_inv z := by rw [← gauge_mul, mul_inv_cancel, gauge_one]

private theorem gauge_cov (g : L → Circle) (z : Config V E) (e : E) :
    covDiff src dst (layerAction layer src dst g z) e =
      (g (layer (src e)) : ℂ) * covDiff src dst z e := by
  have hh : (((g (layer (dst e)))⁻¹ : Circle) : ℂ) * (g (layer (dst e)) : ℂ) = 1 := by
    rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  simp only [covDiff, layerAction, Circle.coe_mul, mul_sub]
  rw [show (g (layer (src e)) : ℂ) * (z.2 e : ℂ) *
      (((g (layer (dst e)))⁻¹ : Circle) : ℂ) * ((g (layer (dst e)) : ℂ) * z.1 (dst e)) =
      (g (layer (src e)) : ℂ) * ((z.2 e : ℂ) *
        ((((g (layer (dst e)))⁻¹ : Circle) : ℂ) * (g (layer (dst e)) : ℂ)) * z.1 (dst e)) by ring,
    hh, mul_one]

end

private theorem dot_add_left {d : ℕ} (a b x : Fin d → ℝ) :
    dot (a+b) x = dot a x + dot b x := by
  simp [dot, add_mul, Finset.sum_add_distrib]

private theorem dot_add_right {d : ℕ} (b x a : Fin d → ℝ) :
    dot b (x+a) = dot b x + dot b a := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem OMA.solution : type_of% @OMA.S_mo_342905.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V E L layer src dst
    let U : (L → Circle) →* Equiv.Perm (Config V E) :=
      { toFun := gaugePerm layer src dst
        map_one' := Equiv.ext (gauge_one layer src dst)
        map_mul' := fun g h => Equiv.ext (gauge_mul layer src dst g h) }
    exact ⟨U, fun _ _ => rfl, gauge_cov layer src dst⟩
  · intro L A
    classical
    let M : (L → Circle) →* (L → Circle) :=
      { toFun := fun g l => if l ∈ A then g l else 1
        map_one' := by funext l; by_cases h : l ∈ A <;> simp [h]
        map_mul' := by
          intro g h
          funext l
          by_cases hl : l ∈ A <;> simp [hl] }
    exact ⟨M, fun g l hl => if_pos hl, fun g l hl => if_neg hl⟩
  · intro L f
    let h : Multiplicative ℝ →* (L → Circle) :=
      { toFun := fun α => phase f α.toAdd
        map_one' := by funext l; simp [phase]
        map_mul' := by
          intro α β
          funext l
          change Circle.exp ((α.toAdd + β.toAdd) * f l) =
            Circle.exp (α.toAdd * f l) * Circle.exp (β.toAdd * f l)
          rw [add_mul, Circle.exp_add] }
    refine ⟨⟨h, fun _ => rfl⟩, ?_⟩
    constructor
    · intro hp l
      have hh := congrFun (hp 0) l
      simp only [phase, zero_add, zero_mul, Circle.exp_zero] at hh
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp hh
      have hπ : 0 < 2 * Real.pi := by positivity
      exact ⟨n, mul_left_cancel₀ hπ.ne' (hn.trans (mul_comm _ _))⟩
    · intro hper α
      funext l
      obtain ⟨n, hn⟩ := hper l
      simp only [phase, add_mul, Circle.exp_add, hn, Circle.exp_two_pi_mul_int, mul_one]
  · intro d a b a' b' c c' θ
    refine ⟨?_, ?_, ?_⟩
    · funext x
      simp only [affineShift, dot_add_left, dot_add_right, add_assoc]
      ring
    · funext x
      have he : x + (-a) + a = x := by abel
      have hleft : dot (-b) x = -dot b x := by simp [dot, neg_mul, Finset.sum_neg_distrib]
      have hright : dot b (-a) = -dot b a := by simp [dot, mul_neg, Finset.sum_neg_distrib]
      simp only [affineShift, he, dot_add_right, hleft, hright]
      ring
    · intro x
      simp only [affineShift, add_zero, Circle.exp_add]
      ac_rfl
