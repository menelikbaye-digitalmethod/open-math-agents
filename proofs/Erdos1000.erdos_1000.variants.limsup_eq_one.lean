import FormalConjectures.ErdosProblems.«1000»

/-!
If the limsup were not 1, some r < 1 would be an eventual upper bound of the ratios. By strong induction
on k, every prime dividing a term n k is then at most a fixed B: at the first term divisible by a larger
prime p, all numerators not divisible by p give new fractions, so the ratio is too close to 1. Hence
n k <= totient (n k) * B!, the ratios are bounded below by 1 / B!, and the liminf is
not 0. The limsup is handled directly as the least element of the set of eventual upper bounds.

Reused from the previous proof: the two main ideas (at the first denominator divisible by a prime p every
numerator not divisible by p is new, with the count of multiples of p by Nat.Ioc_filter_dvd_card_eq_div and
the divisibility argument via n k / gcd * gcd; and, a uniform bound on prime factors bounds the ratio below
through Nat.totient_mul_prod_primeFactors and the product of p - 1 being positive), the bound of the ratio
by 1 via card_filter_le, the coboundedness and liminf lower bound steps, the fact that the new term lies
beyond index K since p > n K, and the use of totient_le from the formal-conjectures file.
Changed: contradiction plus strong induction instead of Nat.find and an epsilon argument, factorial
instead of primorial, IsLeast.csInf_eq instead of two limsup inequalities, no helper lemmas.
-/

open Erdos1000 Filter Finset Nat

theorem OMA.solution : type_of% @Erdos1000.erdos_1000.variants.limsup_eq_one := by
  intro n a b h
  have P k : (0 : ℝ) < n k := cast_pos.2 (b.trans_le (a.monotone k.zero_le))
  have R k : (phiSeq n k / n k : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (mod_cast (card_filter_le ..).trans (by simp)) (P k).le
  refine IsLeast.csInf_eq ⟨.of_forall R, fun r s => ?_⟩
  by_contra! w
  obtain ⟨K, s⟩ := mem_atTop_sets.1 s
  obtain ⟨M, t⟩ := Archimedean.arch 1 (sub_pos.2 w)
  have C : (0 : ℝ) < (n K + M)! := by positivity
  have L k : ∀ p, p.Prime → p ∣ n k → p ≤ n K + M := by
    induction k using Nat.strongRec with | _ k i
    intro p q d
    by_contra! c
    have x := card_filter_add_card_filter_not (s := Ioc 0 (n k)) (p ∣ ·)
    have y : _ ≤ phiSeq n k := card_le_card (monotone_filter_right (Ioc 0 (n k)) fun m _ (r : ¬p ∣ m) j l e =>
      (q.dvd_mul.1 (by rwa [Nat.div_mul_cancel (m.gcd_dvd_right _)])).elim
        (fun f => c.not_ge (i j l p q (f.trans e))) fun f => r (f.trans (m.gcd_dvd_left (n k))))
    have z := (div_le_iff₀ (P k)).1 (s k (a.lt_iff_lt.1 (by
      linarith [le_of_dvd (by simpa using P k) d])).le)
    have v := Nat.div_mul_cancel d
    simp [Ioc_filter_dvd_card_eq_div] at x t
    rify at v x c y
    have u := mul_pos (P k) (sub_pos.2 w)
    nlinarith [mul_pos u (P K)]
  refine h.not_gt ((one_div_pos.2 C).trans_le (le_liminf_of_le
    (isCoboundedUnder_ge_of_le _ R) (.of_forall fun k => ?_)))
  rw [div_le_div_iff₀ C (P k), one_mul]
  exact_mod_cast (Nat.le_mul_of_pos_right _ (prod_pos (by simp +contextual [Prime.one_lt]))).trans
    ((n k).totient_mul_prod_primeFactors.ge.trans (Nat.mul_le_mul
      (erdos_1000.variants.totient_le n a b k) (le_of_dvd (by positivity)
      ((prod_primeFactors_dvd_iff (by positivity)).2 fun p h => by
        have := L k p
        simp_all [Prime.dvd_factorial, factorial_ne_zero]))))
