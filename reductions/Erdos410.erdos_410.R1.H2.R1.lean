import OMAReductions.R_Erdos410_erdos_410_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Find

-- Reduction Erdos410.erdos_410.R1.H2.R1 of step Erdos410.erdos_410.R1.H2
-- Credit: @Alewawa

namespace OMA.R_Erdos410_erdos_410_R1_H2_R1

open ArithmeticFunction

/-- Arbitrarily late dyadic blocks attain an arbitrarily large exponential gain. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ B N : ℕ, ∃ a : ℕ, N ≤ a ∧
    B ^ a * (sigma 1)^[a] n ≤ (sigma 1)^[2 * a] n

/-- After a sufficiently late crossing of an exponential benchmark, if there
is another crossing, the next one occurs by index `2 * a + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ B : ℕ, ∃ K : ℕ, ∀ a : ℕ, K ≤ a →
    B ^ a ≤ (sigma 1)^[a] n →
    (∃ b : ℕ, a < b ∧ B ^ b ≤ (sigma 1)^[b] n) →
    ∃ b : ℕ, a < b ∧ b ≤ 2 * a + 1 ∧ B ^ b ≤ (sigma 1)^[b] n

private theorem le_sigma_one (m : ℕ) : m ≤ sigma 1 m := by
  by_cases hm : m = 0
  · subst m
    exact Nat.zero_le _
  · rw [sigma_one_apply]
    exact Finset.single_le_sum (fun d _ => Nat.zero_le d) (Nat.mem_divisors_self m hm)

theorem main : H1 → H2 → OMA.R_Erdos410_erdos_410_R1.H2 := by
  classical
  intro h1 h2 n hn M
  let x (a : ℕ) : ℕ := (sigma 1)^[a] n
  have hx : Monotone x := by
    apply monotone_nat_of_le_succ
    intro a
    simpa only [x, Function.iterate_succ_apply'] using le_sigma_one (x a)
  have hone : 1 ≤ x 0 := by
    change 1 ≤ n
    omega
  have hpos (a : ℕ) : 1 ≤ x a := hone.trans (hx (Nat.zero_le a))
  have hvisit (B N : ℕ) : ∃ a : ℕ, N ≤ a ∧ B ^ a ≤ x a := by
    obtain ⟨a, ha, hg⟩ := h1 n hn (B ^ 2) N
    refine ⟨2 * a, by omega, ?_⟩
    rw [pow_mul]
    calc
      (B ^ 2) ^ a = (B ^ 2) ^ a * 1 := (mul_one _).symm
      _ ≤ (B ^ 2) ^ a * x a := Nat.mul_le_mul_left _ (hpos a)
      _ ≤ x (2 * a) := hg
  let B := (M + 1) ^ 2
  obtain ⟨K, hK⟩ := h2 n hn B
  obtain ⟨a₀, ha₀K, ha₀⟩ := hvisit B K
  refine ⟨a₀, fun k hk => ?_⟩
  change M ^ k ≤ x k
  -- Take the last index at or before k that meets the benchmark.
  let meets (i : ℕ) : Prop := B ^ i ≤ x i
  let a := Nat.findGreatest meets k
  have ha : meets a := Nat.findGreatest_spec hk ha₀
  have ha₀a : a₀ ≤ a := Nat.le_findGreatest hk ha₀
  have hak : a ≤ k := Nat.findGreatest_le k
  obtain ⟨b, hb, hbg⟩ := hvisit B (k + 1)
  obtain ⟨j, haj, hjbound, hj⟩ := hK a (ha₀K.trans ha₀a) ha ⟨b, by omega, hbg⟩
  have hkj : k < j := by
    by_contra! hjk
    have hja : j ≤ a := Nat.le_findGreatest (P := meets) hjk hj
    omega
  calc
    M ^ k ≤ (M + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ M) _
    _ ≤ (M + 1) ^ (2 * a) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = B ^ a := pow_mul _ _ _
    _ ≤ x a := ha
    _ ≤ x k := hx hak

end OMA.R_Erdos410_erdos_410_R1_H2_R1
