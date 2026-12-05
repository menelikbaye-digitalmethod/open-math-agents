import OMAReductions.R_oeis_a235383_R1
import Mathlib

/-!
H3 of oeis-a235383.R1 (Wall 1960): for a prime `p` other than 2 and 5, the Pisano period
divides `p - 1` or `2 (p + 1)`.

Method: with `Q = [[1,1],[1,0]]` over `ZMod p` and `S = 2 Q - 1`, `S ^ 2 = 5`, so
`S ^ p = ε S` with `ε = 5 ^ ((p - 1) / 2)`, and Frobenius gives `(2 Q) ^ p = 1 + ε S`.
Reading off entries of `Q ^ p` gives `F(p) = ε` and `2 F(p - 1) = 1 - ε`; Fermat gives
`ε = 1` or `ε = -1`. If `ε = 1` then `F(p - 1) = 0`, `F(p) = 1`; if `ε = -1` then
`F(p + 1) = 0`, `F(p + 2) = -1`, hence `F(2 p + 2) = 0` and `F(2 p + 3) = 1`.
The reduction's lemma `pisano_dvd_iff` turns these congruences into divisibility.
-/

open Matrix

namespace OMA.P_a235383_H3

/-- The Fibonacci matrix over `ZMod p`. -/
def Q (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 1; 1, 0]

lemma Q_pow (p n : ℕ) :
    Q p ^ (n + 1) = !![(Nat.fib (n + 2) : ZMod p), (Nat.fib (n + 1) : ZMod p);
      (Nat.fib (n + 1) : ZMod p), (Nat.fib n : ZMod p)] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two] <;> ring

lemma S_sq (p : ℕ) : ((2 : ZMod p) • Q p - 1) ^ 2 = (5 : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  rw [sq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring

lemma two_ne_zero' (p : ℕ) [hp : Fact p.Prime] (hodd : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  have := hp.out.two_le
  omega

/-- Key congruences: `F(p) = ε` and `2 F(p-1) = 1 - ε` with `ε = 5^((p-1)/2)`. -/
lemma key (p : ℕ) [hp : Fact p.Prime] (hodd : p ≠ 2) :
    (Nat.fib p : ZMod p) = 5 ^ (p / 2) ∧
    2 * (Nat.fib (p - 1) : ZMod p) = 1 - 5 ^ (p / 2) := by
  set S : Matrix (Fin 2) (Fin 2) (ZMod p) := (2 : ZMod p) • Q p - 1 with hS
  have hp2 : p = 2 * (p / 2) + 1 := by
    have := hp.out.eq_one_or_self_of_dvd 2
    rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
    · exfalso
      have h2 : 2 ∣ p := ⟨k, by omega⟩
      rcases this h2 with h | h <;> omega
    · omega
  have hSp : S ^ p = (5 : ZMod p) ^ (p / 2) • S := by
    rw [show S ^ p = S ^ (2 * (p / 2) + 1) from congrArg (fun k => S ^ k) hp2]
    rw [pow_succ, pow_mul, S_sq, smul_pow, one_pow]
    simp
  have hfrob : ((2 : ZMod p) • Q p) ^ p = 1 + S ^ p := by
    have h1 : (2 : ZMod p) • Q p = 1 + S := by rw [hS]; abel
    rw [h1]
    rw [add_pow_char_of_commute p (Commute.one_left S), one_pow]
  rw [hSp, smul_pow] at hfrob
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.out.two_le; omega⟩
  have hQ := Q_pow p n
  rw [show Q p ^ (n + 1) = Q p ^ p from congrArg (fun k => Q p ^ k) hn.symm] at hQ
  rw [hQ] at hfrob
  have e01 := congrFun (congrFun hfrob 0) 1
  have e11 := congrFun (congrFun hfrob 1) 1
  simp [hS, Q] at e01 e11
  have h2 := two_ne_zero' p hodd
  refine ⟨?_, ?_⟩
  · have hfp : Nat.fib p = Nat.fib (n + 1) := by rw [hn]
    have : (2 : ZMod p) * (Nat.fib p) = 2 * 5 ^ (p / 2) := by rw [hfp, e01]; ring
    exact mul_left_cancel₀ h2 this
  · rw [show p - 1 = n by omega]; linear_combination e11

end OMA.P_a235383_H3

open OMA.P_a235383_H3 in
theorem OMA.solution : OMA.R_oeis_a235383_R1.H3 := by
  intro p hp hp2 hp5
  have := Fact.mk hp
  obtain ⟨k1, k2⟩ := key p hp2
  have h2 := two_ne_zero' p hp2
  have h5 : (5 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 h')
  have hε : (5 : ZMod p) ^ (p / 2) * 5 ^ (p / 2) = 1 := by
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · exact absurd h hp2
      · exact h
    rw [← pow_add, show p / 2 + p / 2 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h5
  have hp1 : p - 1 + 1 = p := by have := hp.two_le; omega
  have hk : 1 ≤ p := hp.one_lt.le
  rcases mul_self_eq_one_iff.mp hε with he | he
  · left
    rw [OMA.R_oeis_a235383_R1.pisano_dvd_iff hk, hp1]
    rw [he] at k1 k2
    refine ⟨?_, ?_⟩
    · rw [← ZMod.natCast_eq_natCast_iff]
      have : (2 : ZMod p) * (Nat.fib (p - 1)) = 2 * 0 := by rw [k2]; ring
      simpa using mul_left_cancel₀ h2 this
    · rw [← ZMod.natCast_eq_natCast_iff]
      simpa using k1
  · right
    rw [OMA.R_oeis_a235383_R1.pisano_dvd_iff hk]
    rw [he] at k1 k2
    have f0 : (Nat.fib (p - 1) : ZMod p) = 1 := by
      have : (2 : ZMod p) * (Nat.fib (p - 1)) = 2 * 1 := by rw [k2]; ring
      exact mul_left_cancel₀ h2 this
    have f2 : (Nat.fib (p + 1) : ZMod p) = 0 := by
      have := Nat.fib_add_two (n := p - 1)
      rw [show p - 1 + 2 = p + 1 by omega, hp1] at this
      rw [this]; push_cast; rw [f0, k1]; ring
    have f3 : (Nat.fib (p + 2) : ZMod p) = -1 := by
      rw [Nat.fib_add_two]; push_cast; rw [f2, k1]; ring
    have a1 : Nat.fib (2 * (p + 1)) = Nat.fib (p + 1) * Nat.fib p + Nat.fib (p + 1 + 1) * Nat.fib (p + 1) := by
      rw [← Nat.fib_add]; congr 1; ring
    have a2 : Nat.fib (2 * (p + 1) + 1) = Nat.fib (p + 1) * Nat.fib (p + 1) + Nat.fib (p + 1 + 1) * Nat.fib (p + 1 + 1) := by
      rw [← Nat.fib_add]; congr 1; ring
    refine ⟨?_, ?_⟩
    · rw [← ZMod.natCast_eq_natCast_iff, a1]
      push_cast; rw [f2]; ring
    · rw [← ZMod.natCast_eq_natCast_iff, a2]
      push_cast; rw [f2, f3]; ring
