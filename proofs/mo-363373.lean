import OMAStatements.S_mo_363373
import Mathlib

namespace OMA.W278

theorem dvd_mul_entries (N Q : Matrix (Fin 3) (Fin 3) ℤ) (a b : ℤ)
    (hN : ∀ i j, a ∣ N i j) (hQ : ∀ i j, b ∣ Q i j) : ∀ i j, a * b ∣ (N * Q) i j := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun l _ => mul_dvd_mul (hN i l) (hQ l j)

theorem dvd_mul_right_entries (N C : Matrix (Fin 3) (Fin 3) ℤ) (a : ℤ)
    (hN : ∀ i j, a ∣ N i j) : ∀ i j, a ∣ (N * C) i j := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_right (hN i l) _

theorem descent (N : Matrix (Fin 3) (Fin 3) ℤ) (h5 : (1 + N) ^ 5 = 1)
    (h2 : ∀ i j, (2 : ℤ) ∣ N i j) : N = 0 := by
  set C : Matrix (Fin 3) (Fin 3) ℤ := 10 + 10 * N + 5 * N ^ 2 + N ^ 3 with hC
  have key : (5 : ℤ) • N = -(N * (N * C)) := by
    have e : (1 + N) ^ 5 - 1 = (5 : ℤ) • N + N * (N * C) := by
      rw [hC]; noncomm_ring
    rw [h5, sub_self] at e
    rw [eq_neg_iff_add_eq_zero]
    exact e.symm
  have cop : IsCoprime (2 : ℤ) 5 := ⟨-2, 1, by norm_num⟩
  have step : ∀ k : ℕ, ∀ i j, (2 : ℤ) ^ (k + 1) ∣ N i j := by
    intro k
    induction k with
    | zero => simpa using h2
    | succ k ih =>
      intro i j
      have hNC := dvd_mul_right_entries N C _ ih
      have hNN := dvd_mul_entries N (N * C) _ _ ih hNC
      have h5e : ((5 : ℤ) • N) i j = -((N * (N * C)) i j) := by rw [key]; rfl
      have hd : (2 : ℤ) ^ (k + 1) * 2 ^ (k + 1) ∣ N i j * 5 := by
        have : ((5 : ℤ) • N) i j = 5 * N i j := by
          rw [Matrix.smul_apply, smul_eq_mul]
        rw [mul_comm (N i j), ← this, h5e, dvd_neg]
        exact hNN i j
      have hd' := (IsCoprime.pow_left (m := 2 * (k + 1)) cop).dvd_of_dvd_mul_right
        (by rw [pow_mul', sq] at *; simpa [pow_mul, ← mul_pow] using hd)
      exact (pow_dvd_pow 2 (by omega)).trans hd'
  ext i j
  have := step (N i j).natAbs i j
  simp only [Matrix.zero_apply]
  by_contra hne
  have hlt : (N i j).natAbs < (2 ^ ((N i j).natAbs + 1) : ℤ).natAbs := by
    have e : ((2 : ℤ) ^ ((N i j).natAbs + 1)).natAbs = 2 ^ ((N i j).natAbs + 1) := by
      rw [Int.natAbs_pow]; rfl
    rw [e]
    have := Nat.lt_two_pow_self (n := (N i j).natAbs + 1)
    omega
  exact hne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this hlt)

end OMA.W278

theorem OMA.solution : type_of% @OMA.S_mo_363373.main := by
  rintro ⟨f, hf⟩
  let g : alternatingGroup (Fin 5) := ⟨finRotate 5, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  have g5 : g ^ 5 = 1 := by decide
  have g1 : g ≠ 1 := by decide
  have A5 : f g ^ 5 = 1 := by rw [← map_pow, g5, map_one]
  set h := Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 2)) (f g) with hh
  have h5 : h ^ 5 = 1 := by rw [hh, ← map_pow, A5, map_one]
  have hcard : Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) = 168 := by
    rw [Matrix.card_GL_field]
    simp [Fin.prod_univ_succ, ZMod.card]
  have ho1 : orderOf h ∣ 5 := orderOf_dvd_of_pow_eq_one h5
  have ho2 : orderOf h ∣ 168 := hcard ▸ orderOf_dvd_natCard h
  have h1 : h = 1 := by
    have := Nat.dvd_gcd ho1 ho2
    norm_num at this
    exact this
  set M : Matrix (Fin 3) (Fin 3) ℤ := ((f g : Matrix.GeneralLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) with hM
  have M5 : M ^ 5 = 1 := by
    rw [hM, ← Units.val_pow_eq_pow_val, A5, Units.val_one]
  have hN : M - 1 = 0 := by
    apply OMA.W278.descent
    · rw [add_sub_cancel, M5]
    · intro i j
      have e := congrArg (fun u : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) => (u : Matrix (Fin 3) (Fin 3) (ZMod 2)) i j) h1
      simp only [hh, Matrix.GeneralLinearGroup.map_apply, Units.val_one] at e
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      rw [Matrix.sub_apply]
      push_cast
      rw [hM]
      simp only [Int.coe_castRingHom] at e
      rw [e]
      rw [Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
  have : f g = f 1 := by
    rw [map_one]
    ext i j
    have := congrFun (congrFun (sub_eq_zero.mp hN) i) j
    rw [hM] at this
    simpa using this
  exact g1 (hf this)
