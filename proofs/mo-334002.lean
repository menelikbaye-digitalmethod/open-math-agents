import OMAStatements.S_mo_334002

namespace Mo334002Aux

open DihedralGroup

def f : DihedralGroup 5 → DihedralGroup 5
  | r i => r (3 * i)
  | sr i => sr (3 * i)

def g : DihedralGroup 5 → DihedralGroup 5
  | r i => r (2 * i)
  | sr i => sr (2 * i)

lemma f_mul : ∀ x y : DihedralGroup 5, f (x * y) = f x * f y := by decide
lemma gf : ∀ x : DihedralGroup 5, g (f x) = x := by decide
lemma fg : ∀ x : DihedralGroup 5, f (g x) = x := by decide

def φ : DihedralGroup 5 ≃* DihedralGroup 5 :=
  { toFun := f, invFun := g, left_inv := gf, right_inv := fg, map_mul' := f_mul }

lemma verbal : ∀ t : DihedralGroup 5, f t = 1 * (t * sr 0) * (t⁻¹ * sr 0) * (t * 1) := by decide

lemma not_ip : ∀ (h : DihedralGroup 5) (k : Fin 10), ∃ t : DihedralGroup 5,
    f t ≠ h * t ^ (k : ℕ) * h⁻¹ := by decide

end Mo334002Aux

open DihedralGroup Mo334002Aux in
theorem OMA.solution : type_of% @OMA.S_mo_334002.main := by
  intro H
  obtain ⟨h, k, hk⟩ := H (DihedralGroup 5) φ
    ⟨3, ![1, sr 0, sr 0, 1], ![1, -1, 1], by decide, by
      intro t
      simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil]
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      have e1 : (![1, -1, 1] : Fin 3 → ℤ) 0 = 1 := rfl
      have e2 : (![1, -1, 1] : Fin 3 → ℤ) 1 = -1 := rfl
      have e3 : (![1, -1, 1] : Fin 3 → ℤ) 2 = 1 := rfl
      simp only [e1, e2, e3, zpow_one, zpow_neg]
      rw [show (φ t) = f t from rfl, verbal t]
      simp [Matrix.cons_val, mul_assoc]⟩
  have hexp : ∀ t : DihedralGroup 5, t ^ (10 : ℤ) = 1 := by decide
  obtain ⟨t, ht⟩ := not_ip h ⟨(k % 10).toNat, by omega⟩
  apply ht
  have := hk t
  rw [zpow_eq_zpow_emod k (hexp t)] at this
  rw [show f t = φ t from rfl, this]
  congr 2
  rw [← zpow_natCast]
  congr 1
  simp only [Fin.val_mk]
  omega

