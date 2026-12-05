import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R5_H4_R2_H2_R1
import Mathlib

/-!
The exponent congruence forces the prime divisor `9509784532697089` of `19^8192 + 1`
to divide `n`. Its congruence to `4` modulo `5` makes its unitary factor contribute a
second factor of `5`, contradicting the uniqueness of the repeated odd prime.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R5_H4_R2_H2_R1
  (ud_pow_add_one_dvd ledger5_kill)

-- adapted from `powMod` in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H1.lean
private def powMod (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, e =>
    let h := powMod b m k (e / 2)
    if e % 2 = 0 then (h * h) % m else (h * h * b) % m

-- adapted from `powMod_eq` in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H1.lean
private lemma powMod_eq (b m : ℕ) : ∀ k e, e < 2 ^ k → powMod b m k e = b ^ e % m
  | 0, e, he => by
    have : e = 0 := by omega
    subst this
    simp [powMod]
  | k + 1, e, he => by
    have hk : e / 2 < 2 ^ k := by omega
    rw [powMod, powMod_eq b m k (e / 2) hk]
    split_ifs with h
    · rw [← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = e by omega]
    · rw [Nat.mul_mod (b ^ (e / 2) % m * _) b, ← Nat.mul_mod (b ^ (e / 2)), ← Nat.mul_mod,
          ← pow_add, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]

-- adapted from `dvd_19_8192` in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H1.lean
private lemma divisor : 9509784532697089 ∣ 19 ^ 8192 + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, ← powMod_eq 19 9509784532697089 14 8192 (by decide)]
  decide +kernel

-- adapted from `zmod_pow_eq_one` in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H1.lean
-- adapted from `zmod_pow_ne_one` in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H1.lean
private lemma zmod_pow_eq_one_iff {q a e : ℕ} (hq : 1 < q) (he : e < 2 ^ 55) :
    (a : ZMod q) ^ e = 1 ↔ powMod a q 55 e = 1 := by
  have : NeZero q := ⟨by omega⟩
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff',
    ← powMod_eq a q 55 e he, Nat.mod_eq_of_lt hq]

-- adapted from `prime_q` in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H1.lean
private lemma prime_q : Nat.Prime 9509784532697089 := by
  refine lucas_primality 9509784532697089 (31 : ZMod 9509784532697089) ?_ (fun r hr hd => ?_)
  · exact (zmod_pow_eq_one_iff (a := 31) (by decide) (by decide)).mpr (by decide +kernel)
  · have hfac : 9509784532697089 - 1 = [2 ^ 14, 3 ^ 5, 191 ^ 1, 631 ^ 1, 19819 ^ 1].prod := by
      norm_num
    rw [hfac] at hd
    obtain ⟨x, hx, hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      rw [(Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)] <;>
      exact fun h =>
        (by decide +kernel : ¬ powMod 31 9509784532697089 55 _ = 1)
          ((zmod_pow_eq_one_iff (a := 31) (by decide) (by decide)).mp h)

-- adapted from `ud_pow_add_one_dvd` in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H3.R5.H4.R2.H2.R1.lean
-- adapted from `ledger5_kill` in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H3.R5.H4.R2.H2.R1.lean
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R5_H4_R2_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hS he _ _ ha _ _
  have h19sq : 19 ^ 2 ∣ n := ((hS 19).mpr rfl).2.2
  have h19 : 19 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, (dvd_pow_self 19 (by decide)).trans h19sq, hn.2.ne'⟩
  have hK : n.factorization 19 % (2 * 8192) = 8192 := he
  have hd := divisor.trans (ud_pow_add_one_dvd hn h19 hK)
  exact (ledger5_kill hn hS (by norm_num) ha prime_q hd (by norm_num) (by norm_num)).elim
