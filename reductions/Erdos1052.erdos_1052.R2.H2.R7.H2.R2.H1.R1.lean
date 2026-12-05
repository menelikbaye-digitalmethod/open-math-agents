import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H1_R1

/-- Every divisor of the supported product is one modulo three. -/
def H1 : Prop :=
  ∀ (T : Finset ℕ) (k h n : ℕ),
    (∀ p ∈ T, Nat.Prime p ∧ p % 3 = 1) →
    n ∣ (19^k * 181^h) * ∏ p ∈ T, p → n % 3 = 1

/-- The balance equation restricted to the surviving base-sixteen sequence. -/
def H2 : Prop :=
  ∀ k h : ℕ, 2 ≤ k → 2 ≤ h → ∃ M : ℕ, ∀ m d : ℕ,
    d ∣ 19^k * 181^h → ∀ T : Finset ℕ,
    (∀ p ∈ T, Nat.Prime p ∧ p % 3 = 1 ∧ p ≠ 19 ∧ p ≠ 181) →
    (1 + 2 * 16^m * (16^m - 1)) * (∏ p ∈ T, ordCompl[2] (p+1)) =
      d * ∏ p ∈ T, p →
    (∏ p ∈ T, (1 + 1 / (p : ℚ))) ≤ 5/4 → m ≤ M

lemma residue {t : ℕ} (hm : (1 + 2 * 2^t * (2^t-1)) % 3 = 1)
    (hp : 5 ∣ 1 + 2 * 2^t * (2^t+1)) : t % 4 = 0 := by
  have e : t = 4 * (t/4) + t%4 := by omega
  have a : 0 < (2:ℕ)^t := by positivity
  have x : (2:ℕ)^t % 3 = 2^(t%4) % 3 := by
    conv_lhs => rw [e, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2^4)]
    norm_num
  have y : (2:ℕ)^t % 5 = 2^(t%4) % 5 := by
    conv_lhs => rw [e, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2^4)]
    norm_num
  have hp' := Nat.mod_eq_zero_of_dvd hp
  have z : 2^t-1+1 = (2:ℕ)^t := by omega
  have s := congrArg (fun n : ℕ => n%3) z
  rw [Nat.add_mod] at s
  rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod 2 (2^t)] at hm hp'
  rw [Nat.add_mod (2^t) 1] at hp' 
  have b : t%4 < 4 := Nat.mod_lt _ (by decide)
  have pred : (2^t-1) % 3 = ((2^t % 3) + 2) % 3 := by omega
  rw [pred, x] at hm
  rw [y] at hp'
  interval_cases r : t%4 <;> norm_num [r] at *

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2.H1 := by
  intro divisors bound k h hk hh
  obtain ⟨M, hb⟩ := bound k h hk hh
  refine ⟨4*M, ?_⟩
  intro t d hp hd T hg eqn gain
  change d ∣ 19^k * 181^h at hd
  change (1 + 2 * 2^t * (2^t-1)) * (∏ p ∈ T, ordCompl[2] (p+1)) =
    d * ∏ p ∈ T, p at eqn
  have dvd := dvd_mul_right (1 + 2 * 2^t * (2^t-1)) (∏ p ∈ T, ordCompl[2] (p+1))
  rw [eqn] at dvd
  have hm := divisors T k h _ (fun p h => ⟨(hg p h).1,(hg p h).2.1⟩)
    (dvd.trans (mul_dvd_mul hd (dvd_refl _)))
  have hr := residue hm hp
  have e : t = 4*(t/4) := by omega
  have ep : (2:ℕ)^t = 16^(t/4) := by
    conv_lhs => rw [e, pow_mul]
    rfl
  rw [ep] at eqn
  have := hb (t/4) d hd T hg eqn gain
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H1_R1
