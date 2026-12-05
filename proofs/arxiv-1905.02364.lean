import OMAStatements.S_arxiv_1905_02364
import Mathlib

-- Theorem 2.1 of arXiv:1905.02364 (Kitaoka). With q_j = floor(10^j a / b), each block of l digits
-- equals q_(m+l) - 10^l q_m, so b * block_i + s_(i+1) = 10^l s_i. Summing and s_n = s_0 give
-- b T = (10^l - 1) S; dividing by L and coprimality of (10^l - 1)/L and B finish.

namespace OMA.Proof_arxiv_1905_02364

open Finset

theorem digit_step (a b j : ℕ) :
    10 ^ (j + 1) * a / b = 10 * (10 ^ j * a / b) + 10 ^ (j + 1) * a / b % 10 := by
  have h : 10 ^ (j + 1) * a / b / 10 = 10 ^ j * a / b := by
    rw [Nat.div_div_eq_div_mul, show 10 ^ (j + 1) * a = (10 ^ j * a) * 10 by ring,
      Nat.mul_comm b 10, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by norm_num)]
  have := Nat.div_add_mod (10 ^ (j + 1) * a / b) 10
  rw [h] at this
  omega

theorem block (a b m : ℕ) : ∀ l : ℕ, 10 ^ (m + l) * a / b =
    10 ^ l * (10 ^ m * a / b) +
      ∑ t ∈ range l, (10 ^ (m + t + 1) * a / b % 10) * 10 ^ (l - 1 - t) := by
  intro l
  induction l with
  | zero => simp
  | succ l ih =>
    rw [show m + (l + 1) = (m + l) + 1 by ring, digit_step, ih, Finset.sum_range_succ]
    have hs : ∑ t ∈ range l, (10 ^ (m + t + 1) * a / b % 10) * 10 ^ (l + 1 - 1 - t) =
        10 * ∑ t ∈ range l, (10 ^ (m + t + 1) * a / b % 10) * 10 ^ (l - 1 - t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_range.mp ht
      rw [show l + 1 - 1 - t = (l - 1 - t) + 1 by omega, pow_succ]; ring
    rw [hs, show l + 1 - 1 - l = 0 by omega, pow_zero, mul_one, pow_succ]
    ring

end OMA.Proof_arxiv_1905_02364

open Finset OMA.Proof_arxiv_1905_02364 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_02364.main := by
  intro a b l n L B ha hab _hcop hl hn hord hL hb
  set s : ℕ → ℕ := fun i => 10 ^ (l * i) * a % b with hs
  set S := ∑ i ∈ range n, s i with hS
  set T := ∑ i ∈ Finset.range n, ∑ t ∈ Finset.range l,
        (10 ^ (l * i + t + 1) * a / b % 10) * 10 ^ (l - 1 - t) with hT
  have hb0 : 0 < b := by omega
  -- periodicity
  have hper : s n = s 0 := by
    have h1 : (10 : ZMod b) ^ (l * n) = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
    have h2 : 10 ^ (l * n) % b = 1 % b := by
      have : ((10 ^ (l * n) : ℕ) : ZMod b) = ((1 : ℕ) : ZMod b) := by push_cast; exact h1
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp this
    simp only [hs, mul_zero, pow_zero, one_mul]
    rw [Nat.mul_mod, h2, ← Nat.mul_mod, one_mul]
  -- block identity
  have hblk : ∀ i, b * (∑ t ∈ range l, (10 ^ (l * i + t + 1) * a / b % 10) * 10 ^ (l - 1 - t))
      + s (i + 1) = 10 ^ l * s i := by
    intro i
    have h1 := block a b (l * i) l
    have h2 := Nat.div_add_mod (10 ^ (l * i) * a) b
    have h3 := Nat.div_add_mod (10 ^ (l * i + l) * a) b
    have h4 : 10 ^ (l * i + l) * a = 10 ^ l * (10 ^ (l * i) * a) := by ring
    simp only [hs]
    rw [show l * (i + 1) = l * i + l by ring]
    set X := ∑ t ∈ range l, (10 ^ (l * i + t + 1) * a / b % 10) * 10 ^ (l - 1 - t)
    set q := 10 ^ (l * i) * a / b
    set r := 10 ^ (l * i) * a % b
    set Q := 10 ^ (l * i + l) * a / b
    set R := 10 ^ (l * i + l) * a % b
    rw [h1] at h3
    have : b * (10 ^ l * q + X) + R = 10 ^ l * (b * q + r) := by rw [h3, h2, h4]
    nlinarith [this]
  have hsum : b * T + S = 10 ^ l * S := by
    have h := Finset.sum_congr rfl (fun i (_ : i ∈ range n) => hblk i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
    have hshift : ∑ i ∈ range n, s (i + 1) = S := by
      have e1 := Finset.sum_range_succ' s n
      have e2 := Finset.sum_range_succ s n
      rw [hS]; omega
    rw [hshift] at h
    exact h
  -- divide out L
  have hL0 : 0 < L := by rw [hL]; exact Nat.gcd_pos_of_pos_right _ hb0
  have hU : 10 ^ l - 1 = ((10 ^ l - 1) / L) * L := by
    rw [Nat.div_mul_cancel]; rw [hL]; exact Nat.gcd_dvd_left _ _
  have hpow : 1 ≤ 10 ^ l := Nat.one_le_pow _ _ (by norm_num)
  have hkey : B * T = ((10 ^ l - 1) / L) * S := by
    have h1 : b * T = (10 ^ l - 1) * S := by
      have : (10 ^ l - 1) * S + S = 10 ^ l * S := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpow]
      omega
    rw [hb, hU] at h1
    have : (B * T) * L = ((10 ^ l - 1) / L * S) * L := by
      rw [show B * T * L = B * L * T by ring, h1]; ring
    exact Nat.eq_of_mul_eq_mul_right hL0 this
  have hBeq : B = b / L := by rw [hb, Nat.mul_div_cancel _ hL0]
  have hcop : Nat.Coprime ((10 ^ l - 1) / L) B := by
    rw [hBeq, hL]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hb0)
  have hdvd : B ∣ S := by
    have : B ∣ ((10 ^ l - 1) / L) * S := ⟨T, hkey.symm⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_left hcop.symm this)
  have hB0 : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · rw [h, zero_mul] at hb; omega
    · exact h
  refine ⟨hdvd, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hdvd
    rw [hk, Nat.mul_div_cancel_left _ hB0]
    rw [hk] at hkey
    have : B * T = B * (k * ((10 ^ l - 1) / L)) := by rw [hkey]; ring
    exact Nat.eq_of_mul_eq_mul_left hB0 this
  · intro ha1 hn2
    subst ha1; subst hn2
    have hS2 : S = 1 + 10 ^ l % b := by
      rw [hS, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [hs, mul_zero, pow_zero, mul_one, mul_one]
      rw [Nat.mod_eq_of_lt hab]
    have hBS : B * (S / B) = S := Nat.mul_div_cancel' hdvd
    refine ⟨?_, ?_, ?_⟩
    · rw [hBS, hS2]
      have hLb : L ∣ b := by rw [hL]; exact Nat.gcd_dvd_right _ _
      have hL1 : L ∣ 10 ^ l - 1 := by rw [hL]; exact Nat.gcd_dvd_left _ _
      have e1 : 10 ^ l % b ≡ 10 ^ l [MOD L] := (Nat.mod_modEq _ b).of_dvd hLb
      have e2 : 1 ≡ 10 ^ l [MOD L] := (Nat.modEq_iff_dvd' hpow).mpr hL1
      exact Nat.ModEq.add_left 1 (e1.trans e2.symm)
    · have hSpos : 0 < S := by rw [hS2]; omega
      exact Nat.div_pos (Nat.le_of_dvd hSpos hdvd) hB0
    · apply Nat.div_le_of_le_mul
      have : 10 ^ l % b < b := Nat.mod_lt _ hb0
      rw [hS2, ← hb]; omega
