import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R3_H2_R2

/-!
# Distinct primes of multiplicative order d modulo 2 divide the Mersenne number (`R4.H1.R1.H1.R3.H2.R2.H2`)

Every prime `p` with `orderOf (2 : ZMod p) = d` satisfies `(2 : ZMod p) ^ d = 1`, hence `p ∣ 2 ^ d - 1`.
Since distinct primes in `s` are pairwise coprime, induction over `s` gives `(∏ p ∈ s, p) ∣ 2 ^ d - 1`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R3_H2_R2.H2 := by
  intro d _ s hs
  have hdvd_single : ∀ p : ℕ, orderOf (2 : ZMod p) = d → p ∣ 2 ^ d - 1 := by
    intro p hp_ord
    have hpow : (2 : ZMod p) ^ d = 1 := hp_ord ▸ pow_orderOf_eq_one (2 : ZMod p)
    have hcast : ((2 ^ d - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (Nat.one_le_pow d 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, hpow, sub_self]
    exact (ZMod.natCast_eq_zero_iff (2 ^ d - 1) p).mp hcast
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp_not ih =>
    rw [Finset.prod_insert hp_not]
    have hp_prime : p.Prime := (hs p (Finset.mem_insert_self p s)).1
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_prime : q.Prime := (hs q (Finset.mem_insert_of_mem hq)).1
      exact (Nat.coprime_primes hp_prime hq_prime).mpr (fun h => hp_not (h ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd
      (hdvd_single p (hs p (Finset.mem_insert_self p s)).2)
      (ih fun q hq => hs q (Finset.mem_insert_of_mem hq))
