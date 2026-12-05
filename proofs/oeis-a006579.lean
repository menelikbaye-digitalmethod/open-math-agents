import OMAStatements.S_oeis_a006579

-- Varun Vejalla (2025) found this counterexample to Thomas Ordowski's conjecture.
-- The gcd sum over a full residue system is the convolution of totient and identity.

open Finset ArithmeticFunction OMA.S_oeis_a006579

namespace OMA.L0

def φ : ArithmeticFunction ℕ := ⟨Nat.totient, Nat.totient_zero⟩
def P : ArithmeticFunction ℕ := ArithmeticFunction.id * φ

lemma val (n : ℕ) : P n = ∑ d ∈ n.divisors, (n / d).totient * d := by
  rw [P, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d e => ArithmeticFunction.id d * φ e)]
  simp [φ, mul_comm]

lemma total (n : ℕ) (hn : 0 < n) : gcdSum n + n = P n := by
  trans (range n).sum n.gcd
  · rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hn, Nat.gcd_zero_right, gcdSum, add_comm]
  · rw [val]
    refine (sum_fiberwise_of_maps_to' (g := n.gcd) (t := n.divisors)
      (fun k _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n k, hn.ne'⟩) id).symm.trans ?_
    exact sum_congr rfl fun d hd => by
      rw [sum_const, nsmul_eq_mul, ← Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd)]
      rfl

lemma prime {p : ℕ} (hp : p.Prime) : P p = 2 * p - 1 := by
  rw [val, hp.divisors, sum_pair hp.ne_one.symm]
  simp [Nat.totient_prime hp, Nat.div_self hp.pos]
  omega

end OMA.L0

open OMA.L0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a006579.main) := by
  intro h
  let n := 23492890653051
  let ps : Finset ℕ := {3, 37, 43, 42307, 116341}
  have hp : ∀ p ∈ ps, Nat.Prime p := by norm_num [ps, forall_mem_insert]
  have hm : P.IsMultiplicative := isMultiplicative_id.mul ⟨by simp [φ], Nat.totient_mul⟩
  have hv : P n = 610815156979325 := by
    rw [show n = ∏ p ∈ ps, p by decide, hm.map_prod_of_prime _ hp]
    exact (prod_congr rfl fun p hp' => prime (hp p hp')).trans (by decide)
  apply h n (by decide) (by norm_num [n])
  rw [Nat.eq_sub_of_add_eq ((total n (by decide)).trans hv)]
  decide
