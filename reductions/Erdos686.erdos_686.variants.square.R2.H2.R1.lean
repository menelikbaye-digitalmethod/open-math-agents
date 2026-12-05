import OMAReductions.R_Erdos686_erdos_686_variants_square_R2
import Mathlib

/-! A finite divisor test removes all two-term binomial ratios from the square problem. -/

namespace OMA.R_Erdos686_erdos_686_variants_square_R2_H2_R1

/-- The entire case `k = 2` reduces to a finite divisor search. If
`X = 2b - 1` and `Y = s(2a - 1)`, the binomial ratio yields
`(Y - X)(Y + X) = s² - 1`. The two divisors determine `a` and `b`. -/
private def twoTermDivisors (s : ℕ) : Prop :=
  ∃ d ∈ (s^2-1).divisors,
    let t := (s^2-1)/d
    let a := (d+t+2*s)/(4*s)
    let b := (t-d+2)/4
    4*s*a = d+t+2*s ∧ 4*b+d = t+2 ∧ 2 ≤ a ∧ a+2 ≤ b

theorem twoTermDivisors_iff {s : ℕ} (hs : 2 ≤ s) :
    twoTermDivisors s ↔ ∃ a b : ℕ, 2 ≤ a ∧ a+2 ≤ b ∧ b.choose 2 = s^2*a.choose 2 := by
  have hs4 : 4 ≤ s^2 := by nlinarith
  have hN : 1 ≤ s^2 := by omega
  constructor
  · rintro ⟨d, hd, ha, hb, ha2, hab⟩
    let t := (s^2-1)/d
    let a := (d+t+2*s)/(4*s)
    let b := (t-d+2)/4
    change 4*s*a = d+t+2*s at ha
    change 4*b+d = t+2 at hb
    have hdt : d*t = s^2-1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have ha' : (4:ℚ)*s*a = d+t+2*s := by exact_mod_cast ha
    have hb' : (4:ℚ)*b+d = t+2 := by exact_mod_cast hb
    have hdt' : (d:ℚ)*t = (s:ℚ)^2-1 := by
      have h := congrArg (fun n : ℕ => (n:ℚ)) hdt
      simpa only [Nat.cast_mul, Nat.cast_sub hN, Nat.cast_pow, Nat.cast_one] using h
    have hd' : (d:ℚ) = s*(2*a-1)-(2*b-1) := by linarith
    have ht' : (t:ℚ) = s*(2*a-1)+(2*b-1) := by linarith
    have hdiff : ((s:ℚ)*(2*a-1))^2-(2*(b:ℚ)-1)^2 = (s:ℚ)^2-1 := by
      rw [← hdt', hd', ht']
      ring
    refine ⟨a,b,ha2,hab,?_⟩
    apply Nat.cast_injective (R := ℚ)
    push_cast
    rw [Nat.cast_choose_two, Nat.cast_choose_two]
    linear_combination -hdiff / 8
  · rintro ⟨a,b,ha,hab,hEq⟩
    let X := 2*b-1
    let Y := s*(2*a-1)
    have hx : (X:ℚ) = 2*(b:ℚ)-1 := by
      simp [X, Nat.cast_sub (by omega : 1 ≤ 2*b)]
    have hy : (Y:ℚ) = (s:ℚ)*(2*(a:ℚ)-1) := by
      simp [Y, Nat.cast_sub (by omega : 1 ≤ 2*a)]
    have hEq' := congrArg (fun n : ℕ => (n:ℚ)) hEq
    push_cast at hEq'
    rw [Nat.cast_choose_two, Nat.cast_choose_two] at hEq'
    have hdiff : (Y:ℚ)^2-(X:ℚ)^2 = (s:ℚ)^2-1 := by
      rw [hx, hy]
      linear_combination -8*hEq'
    have hXY : X < Y := by
      by_contra! h
      have hs' : (2:ℚ) ≤ s := by exact_mod_cast hs
      have hh : (Y:ℚ) ≤ X := by exact_mod_cast h
      have hpow : (Y:ℚ)^2 ≤ (X:ℚ)^2 := by gcongr
      have hss : (2:ℚ)^2 ≤ (s:ℚ)^2 := by gcongr
      linarith
    let d := Y-X
    let t := Y+X
    have hd : (d:ℚ) = (Y:ℚ)-X := Nat.cast_sub hXY.le
    have ht : (t:ℚ) = (Y:ℚ)+X := Nat.cast_add _ _
    have hdt : d*t = s^2-1 := by
      apply Nat.cast_injective (R := ℚ)
      push_cast [Nat.cast_sub hN]
      rw [hd,ht]
      linear_combination hdiff
    have hds : d ∈ (s^2-1).divisors := Nat.mem_divisors.mpr
      ⟨⟨t,hdt.symm⟩, by omega⟩
    have hpos : 0 < d := by dsimp [d]; omega
    have hTd : (s^2-1)/d = t := by rw [← hdt, Nat.mul_comm, Nat.mul_div_cancel _ hpos]
    refine ⟨d,hds,?_⟩
    dsimp only
    rw [hTd]
    have hA : 4*s*a = d+t+2*s := by
      apply Nat.cast_injective (R := ℚ)
      push_cast
      rw [hd,ht,hy]
      ring
    have hB : 4*b+d = t+2 := by
      apply Nat.cast_injective (R := ℚ)
      push_cast
      rw [hd,ht,hx]
      ring
    have haa : (d+t+2*s)/(4*s) = a := by
      rw [← hA, Nat.mul_comm (4*s), Nat.mul_div_cancel _ (by omega)]
    have hbb : (t-d+2)/4 = b := by
      rw [show t-d+2 = 4*b by dsimp [d,t] at *; omega, Nat.mul_comm 4, Nat.mul_div_cancel _ (by decide)]
    rw [haa,hbb]
    exact ⟨hA,hB,ha,hab⟩

/-- Even square roots for which the two-term divisor test is negative. -/
def H1 : Prop :=
  ∀ s : ℕ, 2 ≤ s → Even s → ¬ (∃ d ∈ (s^2-1).divisors,
      let t := (s^2-1)/d
      let a := (d+t+2*s)/(4*s)
      let b := (t-d+2)/4
      4*s*a = d+t+2*s ∧ 4*b+d = t+2 ∧ 2 ≤ a ∧ a+2 ≤ b) →
    ∃ k a b : ℕ, 3 ≤ k ∧ k ≤ a ∧ a+k ≤ b ∧ b.choose k = s^2*a.choose k

/-- Odd square roots for which the two-term divisor test is negative. -/
def H2 : Prop :=
  ∀ s : ℕ, 2 ≤ s → Odd s → ¬ (∃ d ∈ (s^2-1).divisors,
      let t := (s^2-1)/d
      let a := (d+t+2*s)/(4*s)
      let b := (t-d+2)/4
      4*s*a = d+t+2*s ∧ 4*b+d = t+2 ∧ 2 ≤ a ∧ a+2 ≤ b) →
    ∃ k a b : ℕ, 3 ≤ k ∧ k ≤ a ∧ a+k ≤ b ∧ b.choose k = s^2*a.choose k

theorem main : H1 → H2 → OMA.R_Erdos686_erdos_686_variants_square_R2.H2 := by
  intro heven hodd s hs
  by_cases h : twoTermDivisors s
  · obtain ⟨a,b,ha,hab,heq⟩ := (twoTermDivisors_iff hs).mp h
    exact ⟨2,a,b,le_rfl,ha,hab,heq⟩
  · obtain ⟨k,a,b,hk,ha,hab,heq⟩ := (Nat.even_or_odd s).elim
      (fun he => heven s hs he h) (fun ho => hodd s hs ho h)
    exact ⟨k,a,b,by omega,ha,hab,heq⟩

end OMA.R_Erdos686_erdos_686_variants_square_R2_H2_R1
