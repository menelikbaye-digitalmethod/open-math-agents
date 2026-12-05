import FormalConjectures.ErdosProblems.«367»

open Erdos367 Asymptotics Filter

namespace OMA.PellDoubling

def pell : ℕ → ℕ × ℕ
  | 0 => (3, 2)
  | t + 1 => ((pell t).1 ^ 2 + 2 * (pell t).2 ^ 2, 2 * (pell t).1 * (pell t).2)

lemma pell_spec (t : ℕ) :
    (pell t).1 ^ 2 = 2 * (pell t).2 ^ 2 + 1 ∧
    2 ^ (t + 1) ∣ (pell t).2 ∧ t + 3 ≤ (pell t).1 ∧ 1 ≤ (pell t).2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    set u := (pell t).1
    set v := (pell t).2
    obtain ⟨he, hd, hu, hv⟩ := ih
    obtain ⟨d, hdiv⟩ := hd
    refine ⟨?_, ⟨u * d, ?_⟩, ?_, ?_⟩
    · change (u ^ 2 + 2 * v ^ 2) ^ 2 = 2 * (2 * u * v) ^ 2 + 1
      zify at he ⊢
      linear_combination ((u : ℤ) ^ 2 - 2 * (v : ℤ) ^ 2 + 1) * he
    · change 2 * u * v = 2 ^ (t + 1 + 1) * (u * d)
      rw [hdiv, pow_succ]
      ring
    · change t + 1 + 3 ≤ u ^ 2 + 2 * v ^ 2
      have hle := Nat.mul_le_mul_left u (show 1 ≤ u by omega)
      nlinarith
    · change 1 ≤ 2 * u * v
      exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))

lemma square_le_full {d n : ℕ} (hn : n ≠ 0) (hd : d ^ 2 ∣ n) : d ^ 2 ≤ B 2 n := by
  have hd0 : d ^ 2 ≠ 0 := fun h => hn (zero_dvd_iff.mp (h ▸ hd))
  have hle := (Nat.factorization_le_iff_dvd hd0 hn).mpr hd
  have hpos : 0 < B 2 n := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using
      (Finset.mem_filter.mp hp).1)).pos _
  apply Nat.le_of_dvd hpos
  rw [← Nat.prod_factorization_pow_eq_self hd0, Finsupp.prod, B]
  refine (Finset.prod_dvd_prod_of_dvd _ _ fun p _ => Nat.pow_dvd_pow _ (hle p)).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_)
  have hpn := hle p
  have hpd := Finsupp.mem_support_iff.mp hp
  rw [Nat.factorization_pow] at hpn hpd
  simp only [Finsupp.smul_apply, smul_eq_mul] at hpn hpd
  exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by omega), by omega⟩

end OMA.PellDoubling

-- Pell doubling increases the even coordinate's valuation at two at each step.
-- Shifting back to the negative Pell equation produces three consecutive terms
-- with large square divisors.
open OMA.PellDoubling in
theorem OMA.solution : type_of% @Erdos367.erdos_367.parts.ii := by
  intro h
  obtain ⟨C, hc⟩ := isBigO_iff.mp (h 3 (by decide))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  let t := ⌈2 * max C 0⌉₊ + N + 2
  let u := (pell (2 * t)).1
  let v := (pell (2 * t)).2
  obtain ⟨he, hd, hu, hv⟩ : u ^ 2 = 2 * v ^ 2 + 1 ∧ 2 ^ (2 * t + 1) ∣ v ∧
      2 * t + 3 ≤ u ∧ 1 ≤ v := pell_spec _
  let x := u + 2 * v
  let y := u + v
  let n := x ^ 2 - 1
  have hx : N + 2 ≤ x := by dsimp [x, t] at *; omega
  have hxy : x ^ 2 + 1 = 2 * y ^ 2 := by dsimp [x, y]; nlinarith
  have hxx : x ≤ x ^ 2 := by nlinarith
  have hn : n + 1 = x ^ 2 := by omega
  have hform : n = 2 * v * (3 * v + 2 * u) := by dsimp [x] at hn; nlinarith
  have hdiv : (2 ^ t) ^ 2 ∣ n := by
    rw [hform, ← pow_mul, Nat.mul_comm t 2]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      ((pow_dvd_pow 2 (Nat.le_succ _)).trans hd) 2) _
  have h0 := square_le_full (show n ≠ 0 by omega) hdiv
  have h1 := square_le_full (d := x) (show n + 1 ≠ 0 by omega) (by rw [hn])
  have h2 := square_le_full (show n + 2 ≠ 0 by omega)
    (show y ^ 2 ∣ n + 2 from ⟨2, by nlinarith⟩)
  have hprod : (2 ^ t) ^ 2 * n ^ 2 ≤ 2 * ∏ m ∈ Finset.Ico n (n + 3), B 2 m := by
    rw [show Finset.Ico n (n + 3) = {n, n + 1, n + 2} by ext; simp; omega]
    rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton]
    have hsq : n ^ 2 ≤ x ^ 2 * (2 * y ^ 2) := by
      rw [sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hp := Nat.mul_le_mul h0 (Nat.mul_le_mul h1 h2)
    nlinarith [Nat.mul_le_mul_left ((2 ^ t) ^ 2) hsq]
  have hprodR : (((2 : ℕ) ^ t) ^ 2 : ℕ) * (n : ℝ) ^ 2 ≤
      2 * ((∏ m ∈ Finset.Ico n (n + 3), B 2 m : ℕ) : ℝ) := by exact_mod_cast hprod
  have hbound := hN n (by omega)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _)] at hbound
  have hC : 2 * C < ((2 ^ t : ℕ) : ℝ) := by
    have ht : 2 * C < (t : ℝ) := by
      dsimp [t]
      push_cast
      linarith [Nat.le_ceil (2 * max C 0), le_max_left C 0]
    exact ht.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := t)))
  have hpow : ((2 ^ t : ℕ) : ℝ) ≤ (((2 ^ t : ℕ) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast (show (2 : ℕ) ^ t ≤ (2 ^ t) ^ 2 by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ (by positivity))
  have hpn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlt := mul_lt_mul_of_pos_right (hC.trans_le hpow) (sq_pos_of_pos hpn)
  linarith only [hlt, hprodR, hbound]
