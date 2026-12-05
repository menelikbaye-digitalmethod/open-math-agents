import OMAStatements.S_oeis_a115156

open OMA.S_oeis_a115156 ArithmeticFunction

private theorem mersenne_weight (n : ℕ) : s2 (2^n - 1) = n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 0 < (2 : ℕ)^n := by positivity
    have he : 2^(n+1)-1 = 2*(2^n-1)+1 := by rw [pow_succ]; omega
    unfold s2
    rw [he, Nat.digits_eq_cons_digits_div (by decide) (by omega),
      show (2*(2^n-1)+1)%2 = 1 by omega, show (2*(2^n-1)+1)/2 = 2^n-1 by omega]
    simpa [s2] using congrArg Nat.succ ih

private theorem weight_shift (m : ℕ) (hm : m ≠ 0) (k : ℕ) : s2 (m*2^k) = s2 m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    have hp : 0 < m*2^k := by positivity
    unfold s2 at ih ⊢
    rw [Nat.digits_eq_cons_digits_div (by decide) (by omega),
      show (m*2^k*2)%2 = 0 by omega, show (m*2^k*2)/2 = m*2^k by omega]
    simpa using ih

private theorem factor_bound (l : List ℕ) (hl : ∀ p ∈ l, 2 ≤ p) : 2^l.length ≤ l.prod := by
  induction l with
  | nil => decide
  | cons p l ih =>
    rw [List.length_cons, List.prod_cons, pow_succ, mul_comm (2 ^ l.length) 2]
    exact Nat.mul_le_mul (hl p (by simp)) (ih (fun q hq => hl q (by simp [hq])))

theorem OMA.solution : type_of% @OMA.S_oeis_a115156.main := by
  intro n hn
  let w := 2^n-1
  have hpow : 1 < (2:ℕ)^n := one_lt_pow₀ (by decide) (by omega)
  have hw : w ≠ 0 := by dsimp [w]; omega
  have hb : 2^cardFactors w ≤ w := by
    rw [cardFactors_apply]
    calc
      _ ≤ w.primeFactorsList.prod :=
        factor_bound _ (fun q hq => (Nat.prime_of_mem_primeFactorsList hq).two_le)
      _ = w := Nat.prod_primeFactorsList hw
  have hle : cardFactors w ≤ n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact hb.trans (Nat.sub_le _ _)
  let k := n - cardFactors w
  refine ⟨w * 2^k, ?_, ?_⟩
  · rw [weight_shift w hw, show w=2^n-1 from rfl, mersenne_weight]
  · have htwo : cardFactors 2 = 1 := by decide +kernel
    rw [cardFactors_mul hw (by positivity), cardFactors_pow, htwo, mul_one]
    dsimp [k]
    omega