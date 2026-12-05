import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1
import Mathlib

open ArithmeticFunction

/-! `σ(p^e) ≡ 1 (mod p)` and `σ` is multiplicative, so `σ(n) ≡ σ(n / p^{v_p(n)}) (mod p)`. -/

theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1.H1 := by
  intro n p hh0 hh1 hh2 hp hpn hne h
  have hn0 : n ≠ 0 := by rintro rfl; simp at hh2
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  set m := n / p ^ n.factorization p with hm
  have hcop : Nat.Coprime (p ^ n.factorization p) m :=
    (Nat.coprime_ordCompl hp hn.ne').pow_left _
  have hsplit : p ^ n.factorization p * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  obtain ⟨X, hX0⟩ : ∃ X, sigma 1 (p ^ n.factorization p) = 1 + p * X := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
    refine ⟨∑ i ∈ Finset.range (n.factorization p), p ^ i, ?_⟩
    rw [Finset.mul_sum, pow_zero, add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hX : sigma 1 n = sigma 1 m + p * (X * sigma 1 m) := by
    rw [← hsplit, isMultiplicative_sigma.map_mul_of_coprime hcop, hX0]
    ring
  have hl : (1 + sigma 1 n) % p = 0 := by
    obtain ⟨c, hc⟩ := hpn
    rw [h, hc, show 2 * (p * c) = p * (2 * c) by ring, Nat.mul_mod_right]
  rw [hX, show 1 + (sigma 1 m + p * (X * sigma 1 m)) = sigma 1 m + 1 + p * (X * sigma 1 m) by ring,
    Nat.add_mul_mod_self_left] at hl
  exact hne hl
