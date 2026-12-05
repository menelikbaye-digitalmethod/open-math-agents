import OMAStatements.S_mse_2270159
import Mathlib

open Finset ArithmeticFunction
open OMA.S_mse_2270159

private theorem remainder_step (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (if k ∣ n then (k : ℤ) else ((n % k : ℕ) : ℤ)) =
      1 + (((n-1) % k : ℕ) : ℤ) := by
  by_cases hk1 : k = 1
  · subst k
    simp
  have h1 : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
  have hn' : n - 1 + 1 = n := by omega
  have hmod : n % k = ((n-1) % k + 1) % k := by
    conv_lhs => rw [← hn']
    rw [Nat.add_mod, h1]
  have hr : (n-1) % k < k := Nat.mod_lt _ (by omega)
  have hkpos : 0 < k := by omega
  have hs : ((n-1) % k + 1) ≤ k := by omega
  have ha : n % k = if (n-1) % k + 1 = k then 0 else (n-1) % k + 1 := by
    rw [hmod]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  by_cases hd : k ∣ n
  · have hz := Nat.mod_eq_zero_of_dvd hd
    simp only [hd, if_true]
    rw [ha] at hz
    split_ifs at hz <;> omega
  · have hz : n % k ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hd
    simp only [hd, if_false]
    rw [ha] at hz ⊢
    split_ifs at hz ⊢ <;> omega

private theorem remainder_sum (n : ℕ) (hn : 1 ≤ n) (f : ℕ → ℤ) :
    (∑ d ∈ n.divisors, f d * d) +
      (∑ k ∈ (Icc 1 n).filter (fun k => ¬ k ∣ n), f k * ((n % k : ℕ) : ℤ)) =
    (∑ k ∈ Icc 1 n, f k) +
      (∑ k ∈ Icc 1 n, f k * (((n-1) % k : ℕ) : ℤ)) := by
  classical
  have hdiv : (Icc 1 n).filter (fun k => k ∣ n) = n.divisors := by
    ext k
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, _⟩, hd⟩
      exact ⟨hd, by omega⟩
    · rintro ⟨hd, hn0⟩
      have hk : 0 < k := Nat.pos_of_dvd_of_pos hd (by omega)
      have hkn := Nat.le_of_dvd (by omega) hd
      exact ⟨⟨hk,hkn⟩,hd⟩
  rw [← hdiv, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  have hkpos := (mem_Icc.mp hk).1
  have h := remainder_step n k hn hkpos
  by_cases hd : k ∣ n <;> simp only [hd, not_true_eq_false, not_false_eq_true, if_true, if_false] at h ⊢ <;> rw [h] <;> ring

private noncomputable def idZ : ArithmeticFunction ℤ := ArithmeticFunction.id
private noncomputable def weightedMu : ArithmeticFunction ℤ := moebius.pmul idZ

private theorem phi_mul_zeta : phiZ * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) = idZ := by
  ext n
  rw [coe_mul_zeta_apply]
  change (∑ d ∈ n.divisors, (Nat.totient d : ℤ)) = (n : ℤ)
  exact_mod_cast Nat.sum_totient n

private theorem id_mul_weighted : idZ * weightedMu = 1 := by
  have hh : idZ * weightedMu = idZ.pmul ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) * moebius) := by
    ext n
    rw [ArithmeticFunction.mul_apply, pmul_apply, coe_zeta_mul_apply]
    simp only [weightedMu, pmul_apply, idZ, natCoe_apply, id_apply]
    rw [Finset.mul_sum]
    rw [← Nat.sum_divisorsAntidiagonal' (fun a b => (n : ℤ) * moebius b)]
    apply sum_congr rfl
    rintro ⟨a,b⟩ hab
    have h := (Nat.mem_divisorsAntidiagonal.mp hab).1
    push_cast
    rw [← h]
    push_cast
    ring
  rw [hh, coe_zeta_mul_moebius]
  ext n
  simp only [pmul_apply, one_apply]
  split_ifs with hn <;> simp_all [idZ]

private theorem inverse_formula (g : ArithmeticFunction ℤ) (hg : phiZ * g = 1) :
    g = (ArithmeticFunction.zeta : ArithmeticFunction ℤ) * weightedMu := by
  calc
    g = g * 1 := by simp
    _ = g * (idZ * weightedMu) := by rw [id_mul_weighted]
    _ = g * ((phiZ * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) * weightedMu) := by rw [phi_mul_zeta]
    _ = (phiZ * g) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) * weightedMu) := by ring
    _ = _ := by rw [hg, one_mul]

theorem OMA.solution : type_of% @OMA.S_mse_2270159.main := by
  intro g hg n hn
  constructor
  · have hgval : g n = ∑ d ∈ n.divisors, moebius d * (d : ℤ) := by
      rw [inverse_formula g hg, coe_zeta_mul_apply]
      simp [weightedMu, pmul_apply, idZ]
    rw [hgval]
    exact remainder_sum n hn moebius
  · have ha : a061020 n = ∑ d ∈ n.divisors, liouville d * (d : ℤ) := by
      unfold a061020
      apply sum_congr rfl
      intro d hd
      rw [liouville_apply ((Nat.pos_of_mem_divisors hd).ne')]
    rw [ha]
    exact remainder_sum n hn liouville