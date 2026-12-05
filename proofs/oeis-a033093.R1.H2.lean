import OMAReductions.R_oeis_a033093_R1
import Mathlib

/-! OEIS A033093, weak conjecture of Franklin T. Adams-Watters (2005),
https://oeis.org/A033093/internal . The binary observation is his. For the
remaining Mersenne primes we use base 3 in two exponent classes, and the
explicit variable bases from expanding x³ or x⁹ about 1 in the other two.
This proves H2, not the separate divergence conjecture H1.
Credit: @AndrewG179 with OpenAI; reduction by @loopstudioapp.
-/


namespace A033093Adapters

def zeroCount (p : ℕ) : ℕ :=
  ∑ b ∈ Finset.Icc 2 (p + 1), ((Nat.digits b p).filter (· = 0)).length

lemma zero_digit_base_lower {p b : ℕ} (hb : 2 ≤ b) (hbp : b < p)
    (hz : 0 ∈ Nat.digits b p) : 2 ≤ zeroCount p := by
  have h1 : 1 ≤ ((Nat.digits b p).filter (· = 0)).length := by
    have hmem : 0 ∈ ((Nat.digits b p).filter (· = 0)) := List.mem_filter.mpr ⟨hz, rfl⟩
    cases hL : ((Nat.digits b p).filter (· = 0)) with
    | nil => simp [hL] at hmem
    | cons x xs => simp
  have h2 : 1 ≤ ((Nat.digits p p).filter (· = 0)).length := by
    rw [Nat.digits_def' (by omega) (by omega)]
    simp
  have hsub : ({b, p} : Finset ℕ) ⊆ Finset.Icc 2 (p + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp only [Finset.mem_Icc] <;> omega
  have hle := Finset.sum_le_sum_of_subset
    (f := fun q => ((Nat.digits q p).filter (· = 0)).length) hsub
  rw [Finset.sum_pair (by omega)] at hle
  unfold zeroCount
  omega

lemma zero_digit_remainder {p b Q r : ℕ} (hb : 2 ≤ b) (hQ : 0 < Q) (hr : r < b)
    (he : p = b^2 * Q + r) : 0 ∈ Nat.digits b p := by
  have hp : 0 < p := by rw [he]; positivity
  have hrem : p % b = r := by
    rw [he, Nat.add_mod, Nat.mul_mod, Nat.pow_two]
    simp [Nat.mod_eq_of_lt hr]
  have hdiv : p / b = b * Q := by
    rw [he, show b^2 * Q + r = r + b * (b * Q) by ring, Nat.add_mul_div_left _ _ (by omega : 0 < b), Nat.div_eq_of_lt hr, Nat.zero_add]
  rw [Nat.digits_def' (by omega) hp, hrem, hdiv]
  apply List.mem_cons_of_mem
  rw [Nat.digits_def' (by omega) (Nat.mul_pos (by omega : 0 < b) hQ)]
  simp

end A033093Adapters


namespace A033093Binary

theorem pow_of_binary_digits_no_zero (p : ℕ) (hz : 0 ∉ Nat.digits 2 p) :
    ∃ k : ℕ, p + 1 = 2 ^ k := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hp : p = 0
    · exact ⟨0, by simp [hp]⟩
    · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hp] at hz
      have hd : 0 ≠ p % 2 := fun he => hz (List.mem_cons.mpr (Or.inl he))
      have ht : 0 ∉ Nat.digits 2 (p / 2) := fun he => hz (List.mem_cons.mpr (Or.inr he))
      obtain ⟨k, hk⟩ := ih (p / 2) (by omega) ht
      exact ⟨k + 1, by rw [pow_succ, ← hk]; omega⟩

end A033093Binary


/-! Explicit variable bases for the two difficult exponent classes of A033093. -/
namespace A033093Construction

def HasGap (p : ℕ) : Prop := ∃ b Q r : ℕ, 2 ≤ b ∧ 0 < Q ∧ r < b ∧ p = b^2*Q+r

private theorem cubic_arg (m : ℕ) : ∃ t : ℕ, 2^(6*m+4) = 18*t+16 := by
  induction m with
  | zero => exact ⟨0, by decide⟩
  | succ m ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨64*t+56, ?_⟩
    rw [show 6*(m+1)+4 = (6*m+4)+6 by omega, pow_add, ht]
    ring

private theorem ninth_arg (m : ℕ) : ∃ t : ℕ, 2^(2*m+4) = 24*t+16 := by
  induction m with
  | zero => exact ⟨0, by decide⟩
  | succ m ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨4*t+2, ?_⟩
    rw [show 2*(m+1)+4 = (2*m+4)+2 by omega, pow_add, ht]
    ring

private theorem gap3 (m : ℕ) : HasGap (2^(18*m+11)-1) := by
  obtain ⟨t,ht⟩ := cubic_arg m
  have eq : 2^(18*m+11)*2 = (18*t+16)^3 := by
    rw [← pow_succ, ←ht, ←pow_mul, show (18*m+11)+1=(6*m+4)*3 by omega]
  refine ⟨54*t+45, t+1, 27*t+22, by omega, by omega, by omega, ?_⟩
  have h : (18*t+16)^3 = 2*((54*t+45)^2*(t+1)+(27*t+22)+1) := by ring
  omega

private def q9 (t : ℕ) := 4241942 + 43692013*t + 192923568*t^2 + 473383872*t^3 + 697116672*t^4 + 616108032*t^5 + 302579712*t^6 + 63700992*t^7 + 1

set_option maxHeartbeats 1000000 in
private theorem gap9 (m : ℕ) : HasGap (2^(18*m+17)-1) := by
  cases m with
  | zero => exact ⟨71,26,5,by norm_num,by norm_num,by norm_num,by norm_num⟩
  | succ m =>
    obtain ⟨t,ht⟩ := ninth_arg m
    have eq : 2^(18*(m+1)+17)*2 = (24*t+16)^9 := by
      rw [←pow_succ, ←ht, ←pow_mul, show 18*(m+1)+17+1=(2*m+4)*9 by omega]
    refine ⟨144*t+90,q9 t,108*t+67,by omega,Nat.succ_pos _,by omega,?_⟩
    have h : (24*t+16)^9 = 2*((144*t+90)^2*q9 t+(108*t+67)+1) := by unfold q9; ring
    omega

theorem gap (k : ℕ) (hk : k%18=11 ∨ k%18=17) : HasGap (2^k-1) := by
  rcases hk with h | h
  · have h' := gap3 (k/18)
    rwa [show 18*(k/18)+11=k by omega] at h'
  · have h' := gap9 (k/18)
    rwa [show 18*(k/18)+17=k by omega] at h'

end A033093Construction


namespace A033093Ternary

private theorem second {n : ℕ} (hn : n ≥ 9) (h : n % 9 = 1) : 0 ∈ Nat.digits 3 n := by
  rw [Nat.digits_def' (by decide : 1 < 3) (show 0 < n by omega)]
  apply List.mem_cons_of_mem
  rw [Nat.digits_def' (by decide : 1 < 3) (show 0 < n / 3 by omega)]
  exact List.mem_cons.mpr (.inl (by omega))

private theorem third {n : ℕ} (hn : n ≥ 27) (h : n % 27 = 4) : 0 ∈ Nat.digits 3 n := by
  rw [Nat.digits_def' (by decide : 1 < 3) (show 0 < n by omega)]
  apply List.mem_cons_of_mem
  rw [Nat.digits_def' (by decide : 1 < 3) (show 0 < n / 3 by omega)]
  apply List.mem_cons_of_mem
  rw [Nat.digits_def' (by decide : 1 < 3) (show 0 < n / 3 / 3 by omega)]
  exact List.mem_cons.mpr (.inl (by omega))

theorem zero_mem (k : ℕ) (hk : 3 < k) (h : k % 6 = 1 ∨ k % 18 = 5) :
    0 ∈ Nat.digits 3 (2^k-1) := by
  rcases h with h | h
  · have hpow : 2^4 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    apply second (by norm_num at hpow; omega)
    have he : k = 6*(k/6)+1 := by omega
    have hm := (show 2^6 ≡ 1 [MOD 9] by decide).pow (k/6)
    have hres : 2^k ≡ 2 [MOD 9] := by
      conv_lhs => rw [he, pow_add, pow_mul]
      simpa using hm.mul_right 2
    change 2^k % 9 = 2 % 9 at hres
    omega
  · have hpow : 2^5 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    apply third (by norm_num at hpow; omega)
    have he : k = 18*(k/18)+5 := by omega
    have hm := (show 2^18 ≡ 1 [MOD 27] by decide).pow (k/18)
    have hres : 2^k ≡ 32 [MOD 27] := by
      conv_lhs => rw [he, pow_add, pow_mul]
      exact (hm.mul_right (2^5)).trans (by norm_num [Nat.ModEq])
    change 2^k % 27 = 32 % 27 at hres
    omega

end A033093Ternary

theorem OMA.solution : OMA.R_oeis_a033093_R1.H2 := by
  intro p hp hp2 hp3 hp7 ha
  have h3 : 3 < p := by have := hp.two_le; omega
  have nozero (b : ℕ) (hb : 2 ≤ b) (hbp : b < p) : 0 ∉ Nat.digits b p := by
    intro h
    have h' : 2 ≤ OMA.S_oeis_a033093.a p := A033093Adapters.zero_digit_base_lower hb hbp h
    omega
  obtain ⟨k, hk⟩ := A033093Binary.pow_of_binary_digits_no_zero p (nozero 2 (by decide) (by omega))
  have hpval : p = 2^k-1 := by omega
  have hkl : 3 < k := by
    by_contra! h
    interval_cases k <;> norm_num at hk <;> omega
  have hkp : k.Prime := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k) (by omega) (hpval ▸ hp)).2
  have hkodd := hkp.eq_two_or_odd
  have hk3 : ¬3 ∣ k := by
    intro hd
    have := (Nat.dvd_prime hkp).mp hd
    omega
  have heven : k%18%2 = k%2 := Nat.mod_mod_of_dvd k (by decide)
  have hthree : k%18%3 = k%3 := Nat.mod_mod_of_dvd k (by decide)
  have hsix : k%18%6 = k%6 := Nat.mod_mod_of_dvd k (by decide)
  have cases18 : k%6=1 ∨ k%18=5 ∨ k%18=11 ∨ k%18=17 := by
    have bound : k%18<18 := Nat.mod_lt _ (by decide)
    interval_cases z : k%18 <;> omega
  rcases cases18 with h | h | h
  · exact nozero 3 (by decide) h3 (by rw [hpval]; exact A033093Ternary.zero_mem k hkl (Or.inl h))
  · exact nozero 3 (by decide) h3 (by rw [hpval]; exact A033093Ternary.zero_mem k hkl (Or.inr h))
  · obtain ⟨b,Q,r,hb,hQ,hr,he⟩ := A033093Construction.gap k h
    rw [←hpval] at he
    have hbp : b < p := by nlinarith [Nat.mul_le_mul_left (b^2) (show 1 ≤ Q by omega), Nat.mul_le_mul_left b hb]
    exact nozero b hb hbp (A033093Adapters.zero_digit_remainder hb hQ hr he)
