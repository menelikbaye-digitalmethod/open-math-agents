import OMAReductions.R_oeis_a281196_R1

-- Step oeis-a281196.R1.H1: hypothesis H1 of reduction oeis-a281196.R1
-- Credit: @MatEE404
-- H1 := {m : ℕ | P m}.Finite

namespace OMA.A281196H1

/-- Euler's totient of the primorial 30030 = 2*3*5*7*11*13 is 5760. -/
lemma totient_30030 : Nat.totient 30030 = 5760 := by
  have e : (30030 : ℕ) = 2 * 3 * 5 * 7 * 11 * 13 := by norm_num
  rw [e, Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
    Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
    Nat.totient_mul (by norm_num), Nat.totient_prime (by norm_num),
    Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
    Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
    Nat.totient_prime (by norm_num)]

/-- The prime counting function below `k` is at most `k`. -/
lemma primeCounting'_le (k : ℕ) : Nat.primeCounting' k ≤ k := by
  unfold Nat.primeCounting'
  exact Nat.count_le _

/-- Every `m` with `pi(5m) = m + 5` is below one million. -/
lemma bound (m : ℕ) (h : Nat.primeCounting (5 * m) = m + 5) : m < 1000000 := by
  by_contra hm
  have hm' : 1000000 ≤ m := by omega
  have key := Nat.primeCounting'_add_le (a := 30030) (k := 30031) (by norm_num) (by norm_num)
    (5 * m + 1 - 30031)
  rw [totient_30030] at key
  have e1 : 30031 + (5 * m + 1 - 30031) = 5 * m + 1 := by omega
  rw [e1, ← Nat.primeCounting_eq_primeCounting'_succ, h] at key
  have h2 := primeCounting'_le 30031
  omega

end OMA.A281196H1

theorem OMA.solution : OMA.R_oeis_a281196_R1.H1 := by
  refine (Set.finite_Iio 1000000).subset ?_
  intro m hm
  exact OMA.A281196H1.bound m hm
