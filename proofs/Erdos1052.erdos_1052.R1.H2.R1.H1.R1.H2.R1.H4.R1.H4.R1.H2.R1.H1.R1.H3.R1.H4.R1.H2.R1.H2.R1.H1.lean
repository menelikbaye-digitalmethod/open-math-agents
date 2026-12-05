import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H1`

Divisibility `9509784532697089 ∣ 19 ^ 8192 + 1`, primality of `9509784532697089` via Lucas's
primality test (`9509784532697089 - 1 = 2^14 * 3^5 * 191 * 631 * 19819`), and `9509784532697089 % 5 = 4`
eliminate the `n.factorization 19 % 16384 = 8192` branch via `ud_pow_add_one_dvd` and `ledger5_kill`.
-/

private def sq13 (x m : ℕ) : ℕ → ℕ
  | 0 => x % m
  | k + 1 => (sq13 x m k * sq13 x m k) % m

private lemma sq13_eq (x m : ℕ) : ∀ k : ℕ, sq13 x m k = x ^ (2 ^ k) % m
  | 0 => by simp [sq13]
  | k + 1 => by
    rw [sq13, sq13_eq x m k, ← Nat.mul_mod, ← sq, ← pow_mul, ← pow_succ]

private lemma dvd_19_8192 : 9509784532697089 ∣ 19 ^ 8192 + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [show (8192 : ℕ) = 2 ^ 13 by decide, Nat.add_mod, ← sq13_eq]
  decide +kernel

private def powMod (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, e =>
    let h := powMod b m k (e / 2)
    if e % 2 = 0 then (h * h) % m else (h * h * b) % m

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

private lemma zmod_pow_eq_one {q a e : ℕ} (hq : 1 < q) (h : powMod a q 55 e = 1) (he : e < 2 ^ 55) :
    (a : ZMod q) ^ e = 1 := by
  have h1 : a ^ e % q = 1 % q := by
    rw [← powMod_eq a q 55 e he, h, Nat.mod_eq_of_lt hq]
  haveI : NeZero q := ⟨by omega⟩
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
  exact h1

private lemma zmod_pow_ne_one {q a e : ℕ} (hq : 1 < q) (h : powMod a q 55 e ≠ 1) (he : e < 2 ^ 55) :
    (a : ZMod q) ^ e ≠ 1 := by
  haveI : NeZero q := ⟨by omega⟩
  intro heq
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at heq
  rw [← powMod_eq a q 55 e he, Nat.mod_eq_of_lt hq] at heq
  exact h heq

private lemma prime_q : Nat.Prime 9509784532697089 := by
  refine lucas_primality 9509784532697089 (31 : ZMod 9509784532697089)
    (zmod_pow_eq_one (by decide) (by decide +kernel) (by decide)) (fun r hr hd => ?_)
  have e : 9509784532697089 - 1 = [2 ^ 14, 3 ^ 5, 191 ^ 1, 631 ^ 1, 19819 ^ 1].prod := by norm_num
  rw [e] at hd
  obtain ⟨x, hx, hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
  · rw [(Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)]
    exact zmod_pow_ne_one (by decide) (by decide +kernel) (by decide)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hS hc ha
  intros
  have hn0 : n ≠ 0 := hn.2.ne'
  have h19sq : 19 ^ 2 ∣ n := ((hS 19).mpr rfl).2.2
  have hzmem : 19 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, (dvd_pow_self 19 (by decide)).trans h19sq, hn0⟩
  have hK : n.factorization 19 % (2 * 8192) = 8192 := hc
  have hd := dvd_19_8192.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.ud_pow_add_one_dvd hn hzmem hK)
  exact False.elim (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.ledger5_kill hn hS (by norm_num) ha prime_q hd
    (by norm_num) (by norm_num))
