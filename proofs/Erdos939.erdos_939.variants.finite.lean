import FormalConjectures.ErdosProblems.«939»

/-!
Take `x = t ^ 6` with `120 ∣ t`. In `(x + 1) ^ 6 = (x - 1) ^ 6 + 12 * x ^ 5 + 40 * x ^ 3 + 12 * x`
all four summands and the sum are 6-full: a prime dividing `x ^ (k + 1) * a` with `a ∣ x` divides `t`.
The summands are strictly decreasing (with `x = u + 100` every coefficient in `u` is dominated), which gives
distinctness, and `x - 1` and `x` are coprime. Large `t` escapes every finite set of solutions.

Reused from the incumbent proof: the binomial construction at exponent six from the [Erdős Problem 939
discussion](https://www.erdosproblems.com/forum/thread/939) (found by GPT-5.5 Pro prompted by Liam Price) with sixth-power `x` and the constant 120,
the 6-fullness criterion for `a * b ^ 6`, coprimality from one pair of summands, and the comparison of summands
by size. New here: the specialisation `y = 1` (the incumbent has `y = 120 ^ 6`), one strictly antitone vector
in place of the separate distinctness facts, and a finite bound taken from the union of all solutions.
-/

lemma F {m b n : ℕ} (h : b ^ 6 ∣ m) (g : m ∣ (b ^ 6) ^ n) : Nat.Full 6 m := fun _ i =>
  have q := Nat.prime_of_mem_primeFactors i
  (pow_dvd_pow_of_dvd (q.dvd_of_dvd_pow (q.dvd_of_dvd_pow
    ((Nat.dvd_of_mem_primeFactors i).trans g))) 6).trans h

theorem OMA.solution : type_of% @Erdos939.erdos_939.variants.finite := fun H => by
  have ⟨T, r⟩ := (H 6 (by simp)).bddAbove
  have ⟨n, s⟩ := T.exists_nat_subset_range
  let t := 120 * (n + 1)
  have l : t ≤ t ^ 6 := Nat.le_self_pow (by simp) t
  have d : 120 ∣ t ^ 6 := dvd_pow ⟨_, rfl⟩ (by simp)
  have G k a (h : a ∣ t ^ 6) : Nat.Full 6 ((t ^ 6) ^ (k + 1) * a) :=
    F (dvd_mul_of_dvd_left (dvd_pow_self _ k.succ_ne_zero) a) (n := k + 2) (mul_dvd_mul_left _ h)
  have ⟨u, e⟩ := Nat.exists_eq_add_of_le' (show 100 ≤ t ^ 6 by omega)
  rw [e] at d l G
  have h : StrictAnti ![(u + 99) ^ 6, (u + 100) ^ 5 * 12, (u + 100) ^ 3 * 40, (u + 100) ^ 1 * 12] :=
    Fin.strictAnti_iff_succ_lt.2 fun i => by fin_cases i <;> simp <;> ring_nf <;> omega
  have := s (r (a := Finset.univ.map ⟨_, h.injective⟩) ⟨rfl, by
    exact Nat.Coprime.of_dvd_right ((Nat.gcd_dvd_left _ _).trans (mul_dvd_mul_left ((u + 100) ^ 5) (by omega : 12 ∣ _)))
      (.pow 6 6 (Nat.coprime_self_add_right.2 (Nat.coprime_one_right (u + 99)))), by
    convert F (b := u + 101) dvd_rfl (dvd_pow_self _ two_ne_zero)
    simp [Fin.sum_univ_four]; ring, fun _ i => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 i
    refine ⟨by fin_cases j <;> simp, ?_⟩
    fin_cases j
    exacts [F dvd_rfl (dvd_pow_self _ two_ne_zero), G 4 _ (by omega), G 2 _ (by omega), G 0 _ (by omega)]⟩
    (Finset.mem_map_of_mem _ (Finset.mem_univ 3)))
  simp at this
  omega
