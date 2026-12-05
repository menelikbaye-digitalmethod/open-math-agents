import Mathlib

/-!
# Reduced group C*-algebra norm of a u + b v + 1 in Z/2 * Z/2

Source: https://mathoverflow.net/questions/423166

Consider the free product `Z/2 * Z/2 = <u, v | u^2 = 1 = v^2>` and its reduced group
C*-algebra inside `B(l^2(Z/2 * Z/2))`. For any complex numbers `a, b`, this formalizes
the exact closed-form operator norm `||a u + b v + 1||`.
-/

namespace OMA.S_mo_423166

noncomputable section

/-- The free product `Z/2 * Z/2`. -/
abbrev Γ : Type :=
  Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))

/-- First generator `u` of `Z/2 * Z/2`. -/
def u : Γ := Monoid.Coprod.inl (Multiplicative.ofAdd 1)

/-- Second generator `v` of `Z/2 * Z/2`. -/
def v : Γ := Monoid.Coprod.inr (Multiplicative.ofAdd 1)

/-- Left regular representation of `Γ` on `l^2(Γ)`. -/
def leftReg (g : Γ) : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2 :=
  let toFun : lp (fun _ : Γ => ℂ) 2 → lp (fun _ : Γ => ℂ) 2 := fun f =>
    ⟨fun x => f (g⁻¹ * x), by
      change Memℓp (fun x => f (g⁻¹ * x)) 2
      rw [memℓp_gen_iff (by norm_num)]
      exact (Equiv.mulLeft g⁻¹).summable_iff.mpr
        ((memℓp_gen_iff (by norm_num)).mp (lp.memℓp f))⟩
  LinearMap.mkContinuous
    { toFun := toFun
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun f => by
      rw [one_mul]
      have hsq : ∀ h : lp (fun _ : Γ => ℂ) 2,
          ‖h‖ ^ (2 : ℝ) = ∑' x : Γ, ‖h x‖ ^ (2 : ℝ) :=
        fun h => lp.norm_rpow_eq_tsum (by norm_num) h
      have h1 : ‖toFun f‖ ^ (2 : ℝ) = ‖f‖ ^ (2 : ℝ) := by
        rw [hsq (toFun f), hsq f]
        exact (Equiv.mulLeft g⁻¹).tsum_eq (fun x => ‖f x‖ ^ (2 : ℝ))
      have h2 : ‖toFun f‖ ^ (2 : ℕ) ≤ ‖f‖ ^ (2 : ℕ) := by
        simpa only [Real.rpow_two] using h1.le
      exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) h2)

/-- Exact closed-form operator norm `||a u + b v + 1||` in `C*_r(Z/2 * Z/2)`. -/
def normFormula (a b : ℂ) : ℝ :=
  let x₁ := a.re
  let y₁ := a.im
  let x₂ := b.re
  let y₂ := b.im
  let p₀ := 1 + ‖a‖ ^ 2 + ‖b‖ ^ 2
  let p₁ := 2 * (x₁ * x₂ + y₁ * y₂)
  let Δ := x₂ * y₁ - x₁ * y₂
  let A := 4 * Δ ^ 2
  let B := 8 * x₁ * x₂
  let C := 4 * (x₁ ^ 2 + x₂ ^ 2 + Δ ^ 2)
  let ep := max (max ‖1 + a + b‖ ‖1 - a - b‖) (max ‖1 + a - b‖ ‖1 - a + b‖)
  let t_star := B / (2 * A) + p₁ * Real.sqrt (B ^ 2 + 4 * A * C) / (4 * A * ‖a * b‖)
  let val2 :=
    if 0 < A ∧ -1 ≤ t_star ∧ t_star ≤ 1 then
      max (ep ^ 2) (p₀ + p₁ * B / (2 * A) + (‖a * b‖ / A) * Real.sqrt (B ^ 2 + 4 * A * C))
    else
      ep ^ 2
  Real.sqrt val2

/-- Exact operator norm of `a * lambda(u) + b * lambda(v) + 1` on `l^2(Z/2 * Z/2)`. -/
theorem main :
    ∀ a b : ℂ, ‖a • leftReg u + b • leftReg v + 1‖ = normFormula a b := by
  sorry

end

end OMA.S_mo_423166
