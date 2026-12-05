import OMAStatements.S_mo_510652
import Mathlib

open Complex

namespace OMA.P510652

theorem pair_dvd (x y m : ℕ) (hx : 0 < x) (hxy : x < y) (hy : y ≤ m) : x * y ∣ m.factorial := by
  have h1 : x ∣ (y - 1).factorial := Nat.dvd_factorial hx (by omega)
  have h2 : y * (y - 1).factorial = y.factorial := Nat.mul_factorial_pred (by omega)
  have h3 : x * y ∣ y.factorial := by
    rw [← h2, mul_comm x y]
    exact Nat.mul_dvd_mul_left y h1
  exact h3.trans (Nat.factorial_dvd_factorial hy)

theorem comp_dvd (k : ℕ) (hk : 5 ≤ k) (hp : ¬ k.Prime) : k ∣ (k - 1).factorial := by
  obtain ⟨a, hak, ha2, hak'⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
  obtain ⟨b, rfl⟩ := hak
  have hb : 2 ≤ b := by
    by_contra h
    interval_cases b <;> omega
  rcases lt_trichotomy a b with h | h | h
  · have : 2 * b ≤ a * b := Nat.mul_le_mul_right b ha2
    exact pair_dvd a b _ (by omega) h (by omega)
  · subst h
    have ha3 : 3 ≤ a := by nlinarith
    have h1 : 2 * a + 1 ≤ a * a := by nlinarith
    have h2 := pair_dvd a (2 * a) (a * a - 1) (by omega) (by omega) (by omega)
    exact (Nat.mul_dvd_mul_left a (dvd_mul_left a 2)).trans h2
  · have : 2 * a ≤ a * b := by nlinarith
    have h2 := pair_dvd b a (a * b - 1) (by omega) h (by omega)
    rw [mul_comm b a] at h2
    exact h2

theorem T_prime (k : ℕ) (hk : 5 ≤ k) (hp : k.Prime) :
    (exp (2 * Real.pi * I * ((k - 1).factorial : ℂ) / k) - 1) /
      (exp (-2 * Real.pi * I / k) - 1) = 1 := by
  have := Fact.mk hp
  have hw : (((k - 1).factorial + 1 : ℕ) : ZMod k) = 0 := by
    push_cast
    rw [ZMod.wilsons_lemma]
    ring
  rw [ZMod.natCast_eq_zero_iff] at hw
  obtain ⟨m, hm⟩ := hw
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hf : ((k - 1).factorial : ℂ) = (k : ℂ) * m - 1 := by
    have := congrArg (Nat.cast : ℕ → ℂ) hm
    push_cast at this
    linear_combination this
  have harg : 2 * (Real.pi : ℂ) * I * ((k - 1).factorial : ℂ) / k =
      (m : ℂ) * (2 * Real.pi * I) + (-2 * Real.pi * I / k) := by
    rw [hf]
    field_simp
    ring
  have hne : exp (-2 * Real.pi * I / k) ≠ 1 := by
    intro h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨j, hj⟩ := h
    rw [div_eq_iff hk0] at hj
    have h2 : ((j : ℂ) * k + 1) * (2 * Real.pi * I) = 0 := by
      linear_combination (-1 : ℂ) * hj
    rcases mul_eq_zero.mp h2 with h3 | h3
    · have h4 : (j * (k : ℤ) + 1 : ℤ) = 0 := by exact_mod_cast h3
      have h5 : (k : ℤ) ∣ 1 := ⟨-j, by linarith⟩
      have h6 := Int.eq_one_of_dvd_one (by positivity) h5
      omega
    · exact Complex.two_pi_I_ne_zero h3
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
  exact div_self (sub_ne_zero.mpr hne)

theorem T_comp (k : ℕ) (hk : 5 ≤ k) (hp : ¬ k.Prime) :
    (exp (2 * Real.pi * I * ((k - 1).factorial : ℂ) / k) - 1) /
      (exp (-2 * Real.pi * I / k) - 1) = 0 := by
  obtain ⟨m, hm⟩ := comp_dvd k hk hp
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have harg : 2 * (Real.pi : ℂ) * I * ((k - 1).factorial : ℂ) / k = (m : ℂ) * (2 * Real.pi * I) := by
    rw [hm, div_eq_iff hk0]
    push_cast
    ring
  rw [harg, Complex.exp_nat_mul_two_pi_mul_I, sub_self, zero_div]

end OMA.P510652

open OMA.P510652 in
theorem OMA.solution : type_of% @OMA.S_mo_510652.main := by
  have key : ∀ n, 5 ≤ n → (Nat.primeCounting n : ℂ) = 2 + ∑ k ∈ Finset.Icc 5 n,
      (exp (2 * Real.pi * I * ((k - 1).factorial : ℂ) / k) - 1) /
        (exp (-2 * Real.pi * I / k) - 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [Finset.Icc_self, Finset.sum_singleton, T_prime 5 le_rfl (by norm_num),
        show Nat.primeCounting 5 = 3 by decide]
      norm_num
    | succ n hn ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ← add_assoc, ← ih]
      have hc : Nat.primeCounting (n + 1) = Nat.primeCounting n + if (n + 1).Prime then 1 else 0 := by
        simp only [Nat.primeCounting, Nat.primeCounting']
        rw [Nat.count_succ]
      by_cases hp : (n + 1).Prime
      · rw [T_prime _ (by omega) hp, hc, if_pos hp]
        push_cast
        ring
      · rw [T_comp _ (by omega) hp, hc, if_neg hp]
        push_cast
        ring
  intro n hn
  exact key n (by omega)
