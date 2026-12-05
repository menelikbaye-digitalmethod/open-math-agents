import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1
import Mathlib

/-! Remove the exponent parameter and reduce the valuation-three obstruction to four rational gap estimates. Each estimate concerns the abundance already contributed by primes up to 10000. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
open Finset
open scoped BigOperators

/-- Residual abundance gap, interval 1 of four, after removing 257 from the divisor budget. -/
def H1 : Prop :=
  ∀ (R : Finset ℕ) (b : ℕ),
    (∀ p∈R, 47<p ∧ p.Prime ∧ p∉({67,83,257,331,661}:Finset ℕ) ∧
      ¬5∣p+1 ∧ ¬19∣p+1 ∧ ¬257∣p+1) →
    (∏ p∈R,(p+1)) ∣ 2^b*(3^4*(31*37*47))*(∏ p∈R,p) →
    (∑ p∈R,(p+1).factorization 3)=4 →
    (∃ r∈R,(r+1).factorization 3=3) →
    ((∏ p∈R.filter (·≤10000),(((p:ℚ)+1)/p))≤(209/200:ℚ)) →
    ¬(((2*3^5*257*37*31*47:ℚ)/(2^27*48))*((2:ℚ)^262/(2^262+1)) ≤ (∏ p∈R,(((p:ℚ)+1)/p)) ∧ (∏ p∈R,(((p:ℚ)+1)/p)) < ((2*3^5*257*37*31*47:ℚ)/(2^27*48)))

/-- Residual abundance gap, interval 2 of four, after removing 257 from the divisor budget. -/
def H2 : Prop :=
  ∀ (R : Finset ℕ) (b : ℕ),
    (∀ p∈R, 47<p ∧ p.Prime ∧ p∉({67,83,257,331,661}:Finset ℕ) ∧
      ¬5∣p+1 ∧ ¬19∣p+1 ∧ ¬257∣p+1) →
    (∏ p∈R,(p+1)) ∣ 2^b*(3^4*(31*37*47))*(∏ p∈R,p) →
    (∑ p∈R,(p+1).factorization 3)=4 →
    (∃ r∈R,(r+1).factorization 3=3) →
    ((209/200:ℚ)<(∏ p∈R.filter (·≤10000),(((p:ℚ)+1)/p)) ∧ (∏ p∈R.filter (·≤10000),(((p:ℚ)+1)/p))≤(16329/15625:ℚ)) →
    ¬(((2*3^5*257*37*31*47:ℚ)/(2^27*48))*((2:ℚ)^262/(2^262+1)) ≤ (∏ p∈R,(((p:ℚ)+1)/p)) ∧ (∏ p∈R,(((p:ℚ)+1)/p)) < ((2*3^5*257*37*31*47:ℚ)/(2^27*48)))

/-- Residual abundance gap, interval 3 of four, after removing 257 from the divisor budget. -/
def H3 : Prop :=
  ∀ (R : Finset ℕ) (b : ℕ),
    (∀ p∈R, 47<p ∧ p.Prime ∧ p∉({67,83,257,331,661}:Finset ℕ) ∧
      ¬5∣p+1 ∧ ¬19∣p+1 ∧ ¬257∣p+1) →
    (∏ p∈R,(p+1)) ∣ 2^b*(3^4*(31*37*47))*(∏ p∈R,p) →
    (∑ p∈R,(p+1).factorization 3)=4 →
    (∃ r∈R,(r+1).factorization 3=3) →
    ((16329/15625:ℚ)<(∏ p∈R.filter (·≤10000),(((p:ℚ)+1)/p)) ∧ (∏ p∈R.filter (·≤10000),(((p:ℚ)+1)/p))≤(26127/25000:ℚ)) →
    ¬(((2*3^5*257*37*31*47:ℚ)/(2^27*48))*((2:ℚ)^262/(2^262+1)) ≤ (∏ p∈R,(((p:ℚ)+1)/p)) ∧ (∏ p∈R,(((p:ℚ)+1)/p)) < ((2*3^5*257*37*31*47:ℚ)/(2^27*48)))

/-- Residual abundance gap, interval 4 of four, after removing 257 from the divisor budget. -/
def H4 : Prop :=
  ∀ (R : Finset ℕ) (b : ℕ),
    (∀ p∈R, 47<p ∧ p.Prime ∧ p∉({67,83,257,331,661}:Finset ℕ) ∧
      ¬5∣p+1 ∧ ¬19∣p+1 ∧ ¬257∣p+1) →
    (∏ p∈R,(p+1)) ∣ 2^b*(3^4*(31*37*47))*(∏ p∈R,p) →
    (∑ p∈R,(p+1).factorization 3)=4 →
    (∃ r∈R,(r+1).factorization 3=3) →
    ((26127/25000:ℚ)<(∏ p∈R.filter (·≤10000),(((p:ℚ)+1)/p))) →
    ¬(((2*3^5*257*37*31*47:ℚ)/(2^27*48))*((2:ℚ)^262/(2^262+1)) ≤ (∏ p∈R,(((p:ℚ)+1)/p)) ∧ (∏ p∈R,(((p:ℚ)+1)/p)) < ((2*3^5*257*37*31*47:ℚ)/(2^27*48)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
  classical
  intro h1 h2 h3 h4 a R ha pr balance free total r hr h27
  by_contra h81
  have hsum : (∑ p∈R,(p+1).factorization 3)=4 := by
    rw [show (47+1 : ℕ).factorization 3=1 by decide +kernel] at total
    omega
  have v3 : (r+1).factorization 3=3 := by
    have f : 3≤(r+1).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mp h27
    have g : ¬4≤(r+1).factorization 3 := fun bad => h81
      ((Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr bad)
    change 3≤(r+1).factorization 3 at f
    omega
  have admiss : ∀p∈R, 47<p ∧ p.Prime ∧ p∉({67,83,257,331,661}:Finset ℕ) ∧
        ¬5∣p+1 ∧ ¬19∣p+1 ∧ ¬257∣p+1 := by
    intro p hp
    obtain ⟨bound,prime,_,off⟩ := pr p hp
    refine ⟨bound,prime,?_,free p hp⟩
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at off ⊢
    tauto
  have div0 : (∏ p∈R,(p+1)) ∣ 257*(2^(a+1)*(3^4*(31*37*47))*(∏ p∈R,p)) := by
    use (2^a+1)*2^27*16
    nlinarith only [balance]
  have co : (∏ p∈R,(p+1)).Coprime 257 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    exact ((show Nat.Prime 257 by decide).coprime_iff_not_dvd.mpr (free p hp).2.2).symm
  have budget := co.dvd_of_dvd_mul_left div0
  have rp : 0 < ∏ p∈R,p := Finset.prod_pos (fun p h => (pr p h).2.1.pos)
  have rr : (0:ℚ) < ((∏ p∈R,p:ℕ):ℚ) := by exact_mod_cast rp
  let z : ℚ := ((2^a:ℕ):ℚ)
  have zpos : 0<z := by dsimp [z]; positivity
  have enough : (2:ℚ)^262 ≤ z := by
    dsimp [z]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) ha
  have eqnat : (2^a+1)*(2^27*48)*(∏ p∈R,(p+1))=2^a*(2*3^5*257*37*31*47)*(∏ p∈R,p) := by
    rw [pow_succ (2:ℕ) a] at balance
    nlinarith only [balance]
  have eqrat : (z+1)*(2^27*48)*((∏ p∈R,(p+1):ℕ):ℚ) =
      z*(2*3^5*257*37*31*47)*((∏ p∈R,p:ℕ):ℚ) := by
    dsimp [z]
    exact_mod_cast eqnat
  have prodEq : (∏ p∈R,(((p:ℚ)+1)/p)) = ((∏ p∈R,(p+1):ℕ):ℚ)/((∏ p∈R,p:ℕ):ℚ) := by
    rw [Finset.prod_div_distrib]
    push_cast
    rfl
  have exactRatio : (∏ p∈R,(((p:ℚ)+1)/p)) = ((2*3^5*257*37*31*47:ℚ)/(2^27*48))*(z/(z+1)) := by
    rw [prodEq]
    field_simp
    nlinarith only [eqrat]
  have zp : (0:ℚ)<z+1 := add_pos zpos zero_lt_one
  have low : (2:ℚ)^262/(2^262+1) ≤ z/(z+1) := by
    apply (div_le_div_iff₀ (by positivity) zp).mpr
    nlinarith only [enough]
  have high : z/(z+1)<1 := (div_lt_one zp).mpr (lt_add_one z)
  have interval : ((2*3^5*257*37*31*47:ℚ)/(2^27*48))*((2:ℚ)^262/(2^262+1)) ≤ (∏ p∈R,(((p:ℚ)+1)/p)) ∧ (∏ p∈R,(((p:ℚ)+1)/p)) < ((2*3^5*257*37*31*47:ℚ)/(2^27*48)) := by
    rw [exactRatio]
    exact ⟨mul_le_mul_of_nonneg_left low (by positivity),mul_lt_of_lt_one_right (by positivity) high⟩
  let m : ℚ := (∏ p∈R.filter (·≤10000),(((p:ℚ)+1)/p))
  by_cases first : m≤209/200
  · exact h1 R (a+1) admiss budget hsum ⟨r,hr,v3⟩ first interval
  by_cases second : m≤16329/15625
  · exact h2 R (a+1) admiss budget hsum ⟨r,hr,v3⟩ ⟨lt_of_not_ge first,second⟩ interval
  by_cases third : m≤26127/25000
  · exact h3 R (a+1) admiss budget hsum ⟨r,hr,v3⟩ ⟨lt_of_not_ge second,third⟩ interval
  exact h4 R (a+1) admiss budget hsum ⟨r,hr,v3⟩ (lt_of_not_ge third) interval

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
