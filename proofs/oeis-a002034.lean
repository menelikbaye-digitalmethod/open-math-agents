import OMAStatements.S_oeis_a002034

-- Mats Granvik, OEIS A002034; statement @Dugongue.
-- First Lean formalization @sntntHb (#17577), credited on the platform.
-- Real sine telescope instead of the primitive-root geometric sum of incumbent
-- 0e353c88b01b30453e8a941fd1cb547606e95c08. Final factorial threshold argument shared.
open Finset Real

private theorem filt (n t : ℕ) (hn : n ≠ 0) :
    (∑ k ∈ Icc 1 n, cos (-2 * π * k / n * t) / n) =
      if n ∣ t then (1:ℝ) else 0 := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  let θ : ℝ := (t:ℝ)/n*(2*π)
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel, ← sum_div]
  have e (i : ℕ) : cos (-2*π*((1+i:ℕ):ℝ)/n*t)=cos (θ*i+θ) := by
    rw [← cos_neg (θ*i+θ)]
    congr 1
    push_cast
    unfold θ
    ring
  simp_rw [e]
  by_cases h : n ∣ t
  · rw [if_pos h]
    obtain ⟨q,rfl⟩ := h
    have hθ : θ = (q:ℝ)*(2*π) := by simp [θ,hn']
    have hc (i : ℕ) : cos (θ*i+θ)=1 := by
      rw [hθ,show (q:ℝ)*(2*π)*i+(q:ℝ)*(2*π)=((q*(i+1):ℕ):ℝ)*(2*π) by push_cast; ring,cos_nat_mul_two_pi]
    simp [hc,hn']
  · rw [if_neg h]
    have hz (k : ℤ) : θ ≠ k*(2*π) := by
      intro he
      have hd : (t:ℝ)/n = k := mul_right_cancel₀ (by positivity : 2*π ≠ 0) he
      have ht : (t:ℤ) = (n:ℤ)*k := by
        exact_mod_cast (show (t:ℝ) = (n:ℝ)*k by rw [mul_comm]; exact (div_eq_iff hn').mp hd)
      exact h (Int.natCast_dvd_natCast.mp ⟨k,ht⟩)
    rw [Real.sum_cos n hz θ,show (n:ℝ)*θ/2=(t:ℝ)*π by unfold θ; field_simp, sin_nat_mul_pi]
    simp

open OMA.S_oeis_a002034 in
theorem OMA.solution : type_of% @OMA.S_oeis_a002034.main := by
  intro n hn
  let S : Set ℕ := {m | 0 < m ∧ n ∣ m.factorial}
  have hs : n ∈ S := ⟨by omega,Nat.dvd_factorial (by omega) le_rfl⟩
  have ha : a n ∈ S := Nat.sInf_mem ⟨n,hs⟩
  have hb : a n ≤ n := Nat.sInf_le hs
  have iff_a (m : ℕ) (hm : 0 < m) : n ∣ m.factorial ↔ a n ≤ m :=
    ⟨fun h=>Nat.sInf_le (show m∈S from ⟨hm,h⟩),fun h=>ha.2.trans (Nat.factorial_dvd_factorial h)⟩
  rw [sum_comm]
  have h : (∑ m ∈ Icc 1 n, ∑ k ∈ Icc 1 n, cos (-2*π*k/n*(m.factorial:ℝ))/n) =
      ∑ m ∈ Icc 1 n, if a n ≤ m then (1:ℝ) else 0 := by
    apply sum_congr rfl
    intro m hm
    rw [filt n m.factorial (by omega)]
    exact if_congr (iff_a m (mem_Icc.mp hm).1) rfl rfl
  rw [h,← sum_filter]
  have he : (Icc 1 n).filter (a n ≤ ·) = Icc (a n) n := by
    ext m
    have := ha.1
    simp only [mem_filter,mem_Icc]
    omega
  rw [he,sum_const,Nat.card_Icc,nsmul_eq_mul,Nat.cast_sub (by omega),Nat.cast_succ]
  ring
