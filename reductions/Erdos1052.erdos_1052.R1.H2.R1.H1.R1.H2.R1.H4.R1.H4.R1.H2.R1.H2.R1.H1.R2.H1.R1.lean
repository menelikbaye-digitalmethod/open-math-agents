import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R2.H1.R1
-- Credit: @fullstackzach.
-- Builds on the frontier search of @aroth01 (closed-term formulation adapted from @cristian-frunze),
-- the Aurifeuillian and cyclotomic index sieve of @vidinsky, and the dyadic core-exponent
-- exclusion method of @stubbi and @Acelogic.

/-!
# Core-60 residual numerator bound: 13 of 16 repeated primes eliminated, leaving z in {23, 41, 53}

Reconstructing `P = insert 3 (insert 5 Q)` and `m = 2 * t` turns the core-60 residual equation
`V * (1 + z ^ e) * ∏ q ∈ Q, (q + 1) = 4 ^ (t - 1) * z ^ e * ∏ q ∈ Q, q` with `4 ^ t + 1 = 5 * V`
into the full unitary-perfect balance `(2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p`.
From this balance we prove unconditionally:
1. Every prime divisor `p ∣ t` satisfies `283 ≤ p` and `p % 8 ∈ {1, 3}` (hence `283 ≤ t` and `64 ≤ 2 * t`),
   via `odd_index_sieve` up to 127, Aurifeuillian factorization of `4 ^ p + 1` for `p ≡ 5, 7 (mod 8)`,
   and certified factor chains for the 13 primes in `(127, 281]` congruent to `1` or `3` mod `8`.
2. Exact frontier search over `P` completely refutes all 13 bases
   `z ∈ {37, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331}`, and forces the simple-prime cores
   into `Q` for the remaining three bases `z = 23` (`H1`), `z = 41` (`H2`), and `z = 53` (`H3`).
3. Because `5 + 1 = 6`, `5 ∣ 4 ^ t + 1`, and `13 + 1 = 14` (`13 ∈ Q` in all three cores) saturate the
   unique factors `3`, `5`, and `7`, every `q ∈ Q` satisfies `q % 3 = 1`, `q % 5 ≠ 4`, and
   `q ≠ 13 → q % 7 ≠ 6`; moreover `¬ 3 ∣ V`, `¬ 5 ∣ V`, `¬ 7 ∣ V`, and every prime `p ∣ V` lies in `Q`,
   satisfies `1133 ≤ p`, and divides no `q + 1` for `q ∈ Q`.
4. Dyadic root exclusions upgrade `32 ∣ e` to `2048 ∣ e` (`z = 23`), `65536 ∣ e` (`z = 41`),
   and `4096 ∣ e` (`z = 53`), forcing `4096 ∣ q - 1`, `131072 ∣ q - 1`, and `8192 ∣ q - 1`
   for every odd prime divisor `q` of `1 + z ^ e`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R2_H1_R1

/-- Residual dyadic numerator least-prime bound for z = 23 with forced core and 2048 | e. -/
def H1 : Prop := ∃ B : ℕ, ∀ t e V : ℕ, ∀ Q : Finset ℕ,
    283 ≤ t → Odd t → (∀ p : ℕ, p.Prime → p ∣ t → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) →
    0 < e → 2048 ∣ e → (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + 23 ^ e → 4096 ∣ q - 1) →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 23 ∧ q ∉ ({3, 5} : Finset ℕ)) →
    ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ) ⊆ Q →
    (∀ q ∈ Q, q % 3 = 1 ∧ q % 5 ≠ 4 ∧ (q ≠ 13 → q % 7 ≠ 6)) →
    4 ^ t + 1 = 5 * V → ¬ 23 ∣ V → ¬ 3 ∣ V → ¬ 5 ∣ V → ¬ 7 ∣ V →
    (∀ p : ℕ, p.Prime → p ∣ V → p ∈ Q ∧ 1133 ≤ p ∧ ∀ q ∈ Q, ¬ p ∣ q + 1) →
    V * (1 + 23 ^ e) * ∏ q ∈ Q, (q + 1) = 4 ^ (t - 1) * 23 ^ e * ∏ q ∈ Q, q →
    V.minFac ≤ B

/-- Residual dyadic numerator least-prime bound for z = 41 with forced core and 65536 | e. -/
def H2 : Prop := ∃ B : ℕ, ∀ t e V : ℕ, ∀ Q : Finset ℕ,
    283 ≤ t → Odd t → (∀ p : ℕ, p.Prime → p ∣ t → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) →
    0 < e → 65536 ∣ e → (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + 41 ^ e → 131072 ∣ q - 1) →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 41 ∧ q ∉ ({3, 5} : Finset ℕ)) →
    ({7, 13, 127, 163, 1303} : Finset ℕ) ⊆ Q →
    (∀ q ∈ Q, q % 3 = 1 ∧ q % 5 ≠ 4 ∧ (q ≠ 13 → q % 7 ≠ 6)) →
    4 ^ t + 1 = 5 * V → ¬ 41 ∣ V → ¬ 3 ∣ V → ¬ 5 ∣ V → ¬ 7 ∣ V →
    (∀ p : ℕ, p.Prime → p ∣ V → p ∈ Q ∧ 1133 ≤ p ∧ ∀ q ∈ Q, ¬ p ∣ q + 1) →
    V * (1 + 41 ^ e) * ∏ q ∈ Q, (q + 1) = 4 ^ (t - 1) * 41 ^ e * ∏ q ∈ Q, q →
    V.minFac ≤ B

/-- Residual dyadic numerator least-prime bound for z = 53 with forced core and 4096 | e. -/
def H3 : Prop := ∃ B : ℕ, ∀ t e V : ℕ, ∀ Q : Finset ℕ,
    283 ≤ t → Odd t → (∀ p : ℕ, p.Prime → p ∣ t → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) →
    0 < e → 4096 ∣ e → (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + 53 ^ e → 8192 ∣ q - 1) →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 53 ∧ q ∉ ({3, 5} : Finset ℕ)) →
    ({7, 13, 127, 211, 421} : Finset ℕ) ⊆ Q → (3301 ∈ Q ∨ 3391 ∈ Q) →
    (∀ q ∈ Q, q % 3 = 1 ∧ q % 5 ≠ 4 ∧ (q ≠ 13 → q % 7 ≠ 6)) →
    4 ^ t + 1 = 5 * V → ¬ 53 ∣ V → ¬ 3 ∣ V → ¬ 5 ∣ V → ¬ 7 ∣ V →
    (∀ p : ℕ, p.Prime → p ∣ V → p ∈ Q ∧ 1133 ≤ p ∧ ∀ q ∈ Q, ¬ p ∣ q + 1) →
    V * (1 + 53 ^ e) * ∏ q ∈ Q, (q + 1) = 4 ^ (t - 1) * 53 ^ e * ∏ q ∈ Q, q →
    V.minFac ≤ B

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B two_pow_of_no_odd_prime five_dvd_two_pow_add_one prime_dvd_prime_pow
  zleaf_form zleaf_bound exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1 (odd_half_divisor odd_index_sieve)

-- Section 1. Reconstructing the full unitary-perfect balance from the core-60 residual equation.

theorem reconstruct_balance {t z e V : ℕ} {Q : Finset ℕ}
    (ht : 1 < t) (ho : Odd t) (hz7 : 7 ≤ z)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ z ∧ q ∉ ({3, 5} : Finset ℕ))
    (hV : 4 ^ t + 1 = 5 * V)
    (hbal : V * (1 + z ^ e) * ∏ q ∈ Q, (q + 1) = 4 ^ (t - 1) * z ^ e * ∏ q ∈ Q, q) :
    (∀ p ∈ insert 3 (insert 5 Q), p.Prime ∧ p ≠ 2) ∧
    z ∉ insert 3 (insert 5 Q) ∧
    (∀ p ∈ insert 3 (insert 5 Q), p ≠ 3 → p ≠ 5 → p ∈ Q) ∧
    (2 * t) % 4 = 2 ∧
    (2 ^ (2 * t) + 1) * (1 + z ^ e) * ∏ p ∈ insert 3 (insert 5 Q), (p + 1) =
      2 ^ (2 * t + 1) * z ^ e * ∏ p ∈ insert 3 (insert 5 Q), p := by
  have h5not : 5 ∉ Q := fun h5 => (hQ 5 h5).2.2.2 (by simp)
  have h3not : 3 ∉ insert 5 Q := by
    intro h3
    rcases Finset.mem_insert.mp h3 with h35 | h3Q
    · omega
    · exact (hQ 3 h3Q).2.2.2 (by simp)
  have h2m : 2 ^ (2 * t) = 4 ^ t := by
    rw [pow_mul]
    norm_num
  have h2m1 : 2 ^ (2 * t + 1) = 8 * 4 ^ (t - 1) := by
    conv_lhs => rw [pow_succ, h2m, show t = (t - 1) + 1 by omega, pow_succ]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨by norm_num, by decide⟩
    · rcases Finset.mem_insert.mp hp with rfl | hp
      · exact ⟨by norm_num, by decide⟩
      · exact ⟨(hQ p hp).1, (hQ p hp).2.1⟩
  · intro hzP
    rcases Finset.mem_insert.mp hzP with rfl | hzP
    · omega
    · rcases Finset.mem_insert.mp hzP with rfl | hzP
      · omega
      · exact (hQ z hzP).2.2.1 rfl
  · intro p hp hp3 hp5
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact absurd rfl hp3
    · rcases Finset.mem_insert.mp hp with rfl | hp
      · exact absurd rfl hp5
      · exact hp
  · obtain ⟨k, rfl⟩ := ho
    omega
  · calc (2 ^ (2 * t) + 1) * (1 + z ^ e) * ∏ p ∈ insert 3 (insert 5 Q), (p + 1)
        = (5 * V) * (1 + z ^ e) * ((3 + 1) * ((5 + 1) * ∏ q ∈ Q, (q + 1))) := by
          rw [h2m, hV, Finset.prod_insert h3not, Finset.prod_insert h5not]
      _ = 120 * (V * (1 + z ^ e) * ∏ q ∈ Q, (q + 1)) := by ring
      _ = 120 * (4 ^ (t - 1) * z ^ e * ∏ q ∈ Q, q) := by rw [hbal]
      _ = (8 * 4 ^ (t - 1)) * z ^ e * (3 * (5 * ∏ q ∈ Q, q)) := by ring
      _ = 2 ^ (2 * t + 1) * z ^ e * ∏ p ∈ insert 3 (insert 5 Q), p := by
          rw [h2m1, Finset.prod_insert h3not, Finset.prod_insert h5not]

-- Section 2. Prime-index sieve on t and Aurifeuillian elimination.

theorem z_in_sixteen_aux :
    ∀ w : Fin 823, 61 ≤ w.val → w.val.Prime →
      w.val ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ) →
      w.val ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ) := by
  decide +kernel

theorem z_in_sixteen {z : ℕ} (hz : z.Prime)
    (hl : z ∈ ({23, 37, 41, 53} : Finset ℕ) ∨ (61 ≤ z ∧ z < 823 ∧
      z ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ))) :
    z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ) := by
  rcases hl with h | ⟨hlo, hhi, hnot⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
    omega
  · exact z_in_sixteen_aux ⟨z, hhi⟩ hlo hz hnot

theorem z_bounds {z : ℕ}
    (hz : z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ)) :
    7 ≤ z ∧ z ≤ 331 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  omega

theorem small_le127_primes :
    ∀ w : Fin 128, 7 < w.val → w.val.Prime →
      w.val ∈ ({9, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) := by
  decide +kernel

theorem small_mod13_primes :
    ∀ w : Fin 282, 127 < w.val → w.val.Prime → (w.val % 8 = 1 ∨ w.val % 8 = 3) →
      w.val ∈ ({131, 137, 139, 163, 179, 193, 211, 227, 233, 241, 251, 257, 281} : Finset ℕ) := by
  decide +kernel

theorem aurifeuillian_factor (k : ℕ) :
    (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) * (2 ^ (2 * k + 1) + 2 ^ (k + 1) + 1) = 4 ^ (2 * k + 1) + 1 := by
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) + 1 :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.le_succ _)
  zify [hle]
  have h4 : (4 : ℤ) ^ (2 * k + 1) = (2 ^ (2 * k + 1)) ^ 2 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
  have h2 : ((2 : ℤ) ^ (k + 1)) ^ 2 = 2 * (2 : ℤ) ^ (2 * k + 1) := by
    rw [← pow_mul, show (k + 1) * 2 = (2 * k + 1) + 1 by ring, pow_succ, mul_comm]
  rw [h4]
  linear_combination -h2

theorem pow_two_mod_three_four (m : ℕ) : 2 ^ (4 * m) % 3 = 1 := by
  have h : 2 ^ (4 * m) ≡ 1 [MOD 3] := by
    rw [pow_mul]
    simpa using (show 2 ^ 4 ≡ 1 [MOD 3] by decide).pow m
  exact h

theorem pow_two_mod_five_four (m : ℕ) : 2 ^ (4 * m) % 5 = 1 := by
  have h : 2 ^ (4 * m) ≡ 1 [MOD 5] := by
    rw [pow_mul]
    simpa using (show 2 ^ 4 ≡ 1 [MOD 5] by decide).pow m
  exact h

theorem aurifeuillian_five_mod_eight (m : ℕ) :
    ∃ F : ℕ, F ∣ 4 ^ (8 * m + 5) + 1 ∧ F % 3 = 2 ∧ ¬ 5 ∣ F := by
  let F := 2 ^ (8 * m + 5) + 2 ^ (4 * m + 3) + 1
  refine ⟨F, ?_, ?_, ?_⟩
  · have hf := aurifeuillian_factor (4 * m + 2)
    have heq1 : 2 * (4 * m + 2) + 1 = 8 * m + 5 := by omega
    have heq2 : (4 * m + 2) + 1 = 4 * m + 3 := by omega
    rw [heq1, heq2] at hf
    exact ⟨2 ^ (8 * m + 5) + 1 - 2 ^ (4 * m + 3), hf.symm.trans (mul_comm _ F)⟩
  · have h1 : 2 ^ (8 * m + 5) % 3 = 2 := by
      rw [show 8 * m + 5 = 4 * (2 * m) + 5 by ring, pow_add, Nat.mul_mod, pow_two_mod_three_four]
      decide
    have h2 : 2 ^ (4 * m + 3) % 3 = 2 := by
      rw [pow_add, Nat.mul_mod, pow_two_mod_three_four]
      decide
    dsimp [F]
    omega
  · have h1 : 2 ^ (8 * m + 5) % 5 = 2 := by
      rw [show 8 * m + 5 = 4 * (2 * m) + 5 by ring, pow_add, Nat.mul_mod, pow_two_mod_five_four]
      decide
    have h2 : 2 ^ (4 * m + 3) % 5 = 3 := by
      rw [pow_add, Nat.mul_mod, pow_two_mod_five_four]
      decide
    dsimp [F]
    omega

theorem aurifeuillian_seven_mod_eight (m : ℕ) :
    ∃ F : ℕ, F ∣ 4 ^ (8 * m + 7) + 1 ∧ F % 3 = 2 ∧ ¬ 5 ∣ F := by
  let F := 2 ^ (8 * m + 7) + 1 - 2 ^ (4 * m + 4)
  have hle : 2 ^ (4 * m + 4) ≤ 2 ^ (8 * m + 7) + 1 :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.le_succ _)
  have hadd : F + 2 ^ (4 * m + 4) = 2 ^ (8 * m + 7) + 1 := Nat.sub_add_cancel hle
  refine ⟨F, ?_, ?_, ?_⟩
  · have hf := aurifeuillian_factor (4 * m + 3)
    have heq1 : 2 * (4 * m + 3) + 1 = 8 * m + 7 := by omega
    have heq2 : (4 * m + 3) + 1 = 4 * m + 4 := by omega
    rw [heq1, heq2] at hf
    exact ⟨2 ^ (8 * m + 7) + 2 ^ (4 * m + 4) + 1, hf.symm⟩
  · have h1 : 2 ^ (8 * m + 7) % 3 = 2 := by
      rw [show 8 * m + 7 = 4 * (2 * m) + 7 by ring, pow_add, Nat.mul_mod, pow_two_mod_three_four]
      decide
    have h2 : 2 ^ (4 * m + 4) % 3 = 1 := by
      rw [show 4 * m + 4 = 4 * (m + 1) by ring]
      exact pow_two_mod_three_four (m + 1)
    omega
  · have h1 : 2 ^ (8 * m + 7) % 5 = 3 := by
      rw [show 8 * m + 7 = 4 * (2 * m) + 7 by ring, pow_add, Nat.mul_mod, pow_two_mod_five_four]
      decide
    have h2 : 2 ^ (4 * m + 4) % 5 = 1 := by
      rw [show 4 * m + 4 = 4 * (m + 1) by ring]
      exact pow_two_mod_five_four (m + 1)
    omega

theorem dvd_four_pow_add_one_ge {p q : ℕ} (hp : p.Prime) (hp127 : 127 < p)
    (hq : q.Prime) (hq5 : q ≠ 5) (hd : q ∣ 4 ^ p + 1) : 4 * p + 1 ≤ q := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h4 : 2 ∣ 4 ^ p := dvd_pow (by decide : 2 ∣ 4) (by omega)
    have := (Nat.dvd_add_right h4).mp hd
    omega
  let : Fact q.Prime := ⟨hq⟩
  have htwo0 : (2 : ZMod q) ≠ 0 := by
    change ((2 : ℕ) : ZMod q) ≠ 0
    intro h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp h))
  have hneg : (-1 : ZMod q) ≠ 1 := fun h => htwo0 (by linear_combination -h)
  have hpow2p : (2 : ZMod q) ^ (2 * p) = -1 := by
    have h0 : ((4 ^ p + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    rw [show (4 : ZMod q) = (2 : ZMod q) ^ 2 by norm_num, ← pow_mul] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hpow4p : (2 : ZMod q) ^ (4 * p) = 1 := by
    rw [show 4 * p = (2 * p) * 2 by ring, pow_mul, hpow2p]
    norm_num
  have ho4p : orderOf (2 : ZMod q) ∣ 4 * p := orderOf_dvd_of_pow_eq_one hpow4p
  have hnot2p : ¬ orderOf (2 : ZMod q) ∣ 2 * p := fun h =>
    hneg (hpow2p.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have hne4 : orderOf (2 : ZMod q) ≠ 4 := by
    intro h4
    have h16 : (2 : ZMod q) ^ 4 = 1 := h4 ▸ pow_orderOf_eq_one (2 : ZMod q)
    have hne1 : (2 : ZMod q) ^ 2 ≠ 1 := by
      intro h2
      have := orderOf_dvd_of_pow_eq_one h2
      rw [h4] at this
      omega
    have hsq : ((2 : ZMod q) ^ 2 - 1) * ((2 : ZMod q) ^ 2 + 1) = 0 := by
      linear_combination h16
    have h5z : ((5 : ℕ) : ZMod q) = 0 := by
      rcases mul_eq_zero.mp hsq with h | h
      · exact False.elim (hne1 (sub_eq_zero.mp h))
      · push_cast
        linear_combination h
    have hq5d : q ∣ 5 := (ZMod.natCast_eq_zero_iff 5 q).mp h5z
    exact hq5 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq5d)
  have hp_dvd : p ∣ orderOf (2 : ZMod q) := by
    by_contra hnp
    have hcop : Nat.Coprime (orderOf (2 : ZMod q)) p := (hp.coprime_iff_not_dvd.mpr hnp).symm
    have ho4 : orderOf (2 : ZMod q) ∣ 4 := hcop.dvd_of_dvd_mul_right ho4p
    have hpos : 0 < orderOf (2 : ZMod q) := Nat.pos_of_dvd_of_pos ho4 (by omega)
    have hle4 : orderOf (2 : ZMod q) ≤ 4 := Nat.le_of_dvd (by omega) ho4
    have hnot2 : ¬ orderOf (2 : ZMod q) ∣ 2 := fun h2 => hnot2p (dvd_mul_of_dvd_left h2 p)
    have hcases : orderOf (2 : ZMod q) = 1 ∨ orderOf (2 : ZMod q) = 2 ∨
        orderOf (2 : ZMod q) = 3 ∨ orderOf (2 : ZMod q) = 4 := by omega
    rcases hcases with h | h | h | h <;> rw [h] at ho4 hnot2 hne4
    · exact hnot2 (by decide)
    · exact hnot2 (by decide)
    · exact absurd ho4 (by decide)
    · exact hne4 rfl
  have h4_dvd : 4 ∣ orderOf (2 : ZMod q) := by
    obtain ⟨c, hc⟩ := ho4p
    have hc_odd : ¬ 2 ∣ c := by
      intro h2c
      obtain ⟨c', rfl⟩ := h2c
      apply hnot2p
      refine ⟨c', ?_⟩
      have hmul : 2 * (2 * p) = 2 * (orderOf (2 : ZMod q) * c') := by
        calc 2 * (2 * p) = 4 * p := by ring
          _ = orderOf (2 : ZMod q) * (2 * c') := hc
          _ = 2 * (orderOf (2 : ZMod q) * c') := by ring
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) hmul
    have hcop4c : Nat.Coprime 4 c := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hc_odd).pow_left 2
    exact hcop4c.dvd_of_dvd_mul_right (hc ▸ dvd_mul_right 4 p)
  have hcop4p : Nat.Coprime 4 p := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    have h2np : ¬ 2 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
      omega
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2np).pow_left 2
  have h4p_dvd : 4 * p ∣ orderOf (2 : ZMod q) := hcop4p.mul_dvd_of_dvd_of_dvd h4_dvd hp_dvd
  have hord_dvd : orderOf (2 : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one htwo0
  have hq3 := hq.two_le
  have hle := Nat.le_of_dvd (by omega : 0 < q - 1) (h4p_dvd.trans hord_dvd)
  omega

theorem no_prime_mod8_five_or_seven {p m e z : ℕ} {P : Finset ℕ}
    (hp : p.Prime) (hp127 : 127 < p) (hp8 : p % 8 = 5 ∨ p % 8 = 7)
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hz : z.Prime)
    (hz16 : z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ))
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ r ∈ P, (r + 1) = 2 ^ (m + 1) * z ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hpd : p ∣ m / 2) : False := by
  obtain ⟨hz7, hz331⟩ := z_bounds hz16
  obtain ⟨_, _, _, h3⟩ := setup5 hP hz hz7 E hm
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) :=
    fun c hc h => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  obtain ⟨_, hroot, _⟩ := facts hP hK E
  have hF : ∃ F : ℕ, F ∣ 4 ^ p + 1 ∧ F % 3 = 2 ∧ ¬ 5 ∣ F := by
    rcases hp8 with h5 | h7
    · have heq : p = 8 * (p / 8) + 5 := by omega
      rw [heq]
      exact aurifeuillian_five_mod_eight (p / 8)
    · have heq : p = 8 * (p / 8) + 7 := by omega
      rw [heq]
      exact aurifeuillian_seven_mod_eight (p / 8)
  obtain ⟨F, hFd, hF3, hF5⟩ := hF
  obtain ⟨q, hq, hqF, hq3⟩ := exists_prime_mod3 F hF3
  have hq5 : q ≠ 5 := fun h5 => hF5 (h5 ▸ hqF)
  have hq4p : q ∣ 4 ^ p + 1 := hqF.trans hFd
  have hqge : 4 * p + 1 ≤ q := dvd_four_pow_add_one_ge hp hp127 hq hq5 hq4p
  have hq2 : q ≠ 2 := by omega
  have hqz : q ∉ ({z} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  have hqP := hroot q hq hq2 hqz (hq4p.trans (odd_half_divisor hm hpd))
  have h3q : 3 ∣ q + 1 := by omega
  exact hq5 (h3 q hqP h3q)

theorem dvd_four_pow_add_one_of_zmod {p q : ℕ} (h : (4 : ZMod q) ^ p + 1 = 0) :
    q ∣ 4 ^ p + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem odd_index_sieve_ext {m e z : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hz : z.Prime)
    (hz16 : z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ))
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ r ∈ P, (r + 1) = 2 ^ (m + 1) * z ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2)
    {d : ℕ} (hd : d ∈ ({131, 137, 139, 163, 179, 193, 211, 227, 233, 241, 251, 257, 281} : Finset ℕ)) :
    ¬ d ∣ m / 2 := by
  intro hdm
  obtain ⟨hz7, hz331⟩ := z_bounds hz16
  obtain ⟨_, _, h5, h3⟩ := setup5 hP hz hz7 E hm
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) :=
    fun c hc h => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  obtain ⟨hnxt, hroot, _⟩ := facts hP hK E
  have hroot' (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (hne : q ≠ z) (h : q ∣ 4 ^ d + 1) : q ∈ P :=
    hroot q hq h2 (by simpa using hne) (h.trans (odd_half_divisor hm hdm))
  have hnxt' (q r : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (hne : q ≠ z) (h : q ∣ r + 1) (hmem : r ∈ P) : q ∈ P :=
    hnxt q hq h2 (by simpa using hne) r hmem h
  have hz241 : 241 ≠ z := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz16
    omega
  have hz11 : 11 ≠ z := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz16
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hq := hroot' 269665073 (by norm_num) (by decide) (by omega)
      (dvd_four_pow_add_one_of_zmod (by decide +kernel))
    have := h3 269665073 hq (by decide)
    omega
  · have hq1 := hroot' 189061 (by norm_num) (by decide) (by omega)
      (dvd_four_pow_add_one_of_zmod (by decide +kernel))
    have hq2 := hnxt' 94531 189061 (by norm_num) (by decide) (by omega) (by decide) hq1
    have hq3 := hnxt' 23633 94531 (by norm_num) (by decide) (by omega) (by decide) hq2
    have := h3 23633 hq3 (by decide)
    omega
  · have hq := hroot' 557 (by norm_num) (by decide) (by omega)
      (dvd_four_pow_add_one_of_zmod (by decide +kernel))
    have := h3 557 hq (by decide)
    omega
  · have hq := hroot' 653 (by norm_num) (by decide) (by omega)
      (dvd_four_pow_add_one_of_zmod (by decide +kernel))
    have := h3 653 hq (by decide)
    omega
  · have hq := hroot' 31815461 (by norm_num) (by decide) (by omega)
      (dvd_four_pow_add_one_of_zmod (by decide +kernel))
    have := h3 31815461 hq (by decide)
    omega
  · have hq := hroot' 773 (by norm_num) (by decide) (by omega)
      (dvd_four_pow_add_one_of_zmod (by decide +kernel))
    have := h3 773 hq (by decide)
    omega
  · have hq := hroot' 95110361 (by norm_num) (by decide) (by omega)
      (dvd_four_pow_add_one_of_zmod (by decide +kernel))
    have := h3 95110361 hq (by decide)
    omega
  · have hq := hroot' 5449 (by norm_num) (by decide) (by omega)
      (dvd_four_pow_add_one_of_zmod (by decide +kernel))
    exact h5 5449 hq (by decide)
  · have hq := hroot' 3108221 (by norm_num) (by decide) (by omega)
      (dvd_four_pow_add_one_of_zmod (by decide +kernel))
    have := h3 3108221 hq (by decide)
    omega
  · have hq1 := hroot' 2640397 (by norm_num) (by decide) (by omega)
      (dvd_four_pow_add_one_of_zmod (by decide +kernel))
    have hq2 := hnxt' 1320199 2640397 (by norm_num) (by decide) (by omega) (by decide) hq1
    exact h5 1320199 hq2 (by decide)
  · have hq := hroot' 5021 (by norm_num) (by decide) (by omega)
      (dvd_four_pow_add_one_of_zmod (by decide +kernel))
    have := h3 5021 hq (by decide)
    omega
  · have hq := hroot' 28564009 (by norm_num) (by decide) (by omega)
      (dvd_four_pow_add_one_of_zmod (by decide +kernel))
    exact h5 28564009 hq (by decide)
  · have hq1 := hroot' 3373 (by norm_num) (by decide) (by omega)
      (dvd_four_pow_add_one_of_zmod (by decide +kernel))
    have hq2 := hnxt' 241 3373 (by norm_num) (by decide) hz241 (by decide) hq1
    have hq3 := hnxt' 11 241 (by norm_num) (by decide) hz11 (by decide) hq2
    have := h3 11 hq3 (by decide)
    omega

theorem prime_dvd_t_props {t e z : ℕ} {P : Finset ℕ}
    (ho : Odd t) (ht3 : ¬ 3 ∣ t)
    (h20 : (2 * t) % 20 ≠ 10) (h28 : (2 * t) % 28 ≠ 14)
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hz : z.Prime)
    (hl : z ∈ ({23, 37, 41, 53} : Finset ℕ) ∨ (61 ≤ z ∧ z < 823 ∧
      z ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ)))
    (E : (2 ^ (2 * t) + 1) * (1 + z ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (2 * t + 1) * z ^ e * ∏ r ∈ P, r)
    (hm4 : (2 * t) % 4 = 2)
    {p : ℕ} (hp : p.Prime) (hpt : p ∣ t) :
    283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3) := by
  have hpm : p ∣ (2 * t) / 2 := by
    rwa [show (2 * t) / 2 = t by omega]
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨k, rfl⟩ := ho
    omega
  have hp3 : p ≠ 3 := by
    rintro rfl
    exact ht3 hpt
  have hp5 : p ≠ 5 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hpt
    have hok : Odd k := by
      rw [hk] at ho
      exact Nat.Odd.of_mul_right ho
    obtain ⟨j, rfl⟩ := hok
    omega
  have hp7 : p ≠ 7 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hpt
    have hok : Odd k := by
      rw [hk] at ho
      exact Nat.Odd.of_mul_right ho
    obtain ⟨j, rfl⟩ := hok
    omega
  have hpgt7 : 7 < p := by
    by_contra hle
    have hfin : ∀ w : Fin 8, w.val.Prime → w.val = 2 ∨ w.val = 3 ∨ w.val = 5 ∨ w.val = 7 := by decide
    rcases hfin ⟨p, by omega⟩ hp with h | h | h | h <;> dsimp only at h <;> omega
  have hp127 : 127 < p := by
    by_contra hle
    have hlt : p < 128 := by omega
    exact odd_index_sieve hP hz hl E hm4 (small_le127_primes ⟨p, hlt⟩ hpgt7 hp) hpm
  have hz16 := z_in_sixteen hz hl
  have hp8 : p % 8 = 1 ∨ p % 8 = 3 := by
    have hp_odd : p % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd hp with h2 | hodd
      · exact absurd h2 hp2
      · exact hodd
    rcases (show p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 by omega) with h8 | h8 | h8 | h8
    · exact Or.inl h8
    · exact Or.inr h8
    · exact False.elim (no_prime_mod8_five_or_seven hp hp127 (Or.inl h8) hP hz hz16 E hm4 hpm)
    · exact False.elim (no_prime_mod8_five_or_seven hp hp127 (Or.inr h8) hP hz hz16 E hm4 hpm)
  have hp281 : 281 < p := by
    by_contra hle
    have hlt : p < 282 := by omega
    exact odd_index_sieve_ext hP hz hz16 E hm4 (small_mod13_primes ⟨p, hlt⟩ hp127 hp hp8) hpm
  exact ⟨by omega, hp8⟩

theorem prime_dvd_V_ge {t p : ℕ} (ht : 1 < t)
    (htp : ∀ r : ℕ, r.Prime → r ∣ t → 283 ≤ r)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp5 : p ≠ 5)
    (hd : p ∣ 4 ^ t + 1) : 1133 ≤ p := by
  let : Fact p.Prime := ⟨hp⟩
  have htwo0 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hneg : (-1 : ZMod p) ≠ 1 := fun h => htwo0 (by linear_combination -h)
  have hpow2t : (2 : ZMod p) ^ (2 * t) = -1 := by
    have h0 : ((4 ^ t + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    rw [show (4 : ZMod p) = (2 : ZMod p) ^ 2 by norm_num, ← pow_mul] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hpow4t : (2 : ZMod p) ^ (4 * t) = 1 := by
    rw [show 4 * t = (2 * t) * 2 by ring, pow_mul, hpow2t]
    norm_num
  let d := orderOf (2 : ZMod p)
  have hd4t : d ∣ 4 * t := orderOf_dvd_of_pow_eq_one hpow4t
  have hnot2t : ¬ d ∣ 2 * t := fun h =>
    hneg (hpow2t.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have hnot4 : ¬ d ∣ 4 := by
    intro h4
    have h16 : (2 : ZMod p) ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp h4
    have h15 : ((15 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination h16
    have hd15 : p ∣ 15 := (ZMod.natCast_eq_zero_iff 15 p).mp h15
    have hle15 : p ≤ 15 := Nat.le_of_dvd (by norm_num) hd15
    have hfin16 : ∀ w : Fin 16, w.val ∣ 15 → w.val = 1 ∨ w.val = 3 ∨ w.val = 5 ∨ w.val = 15 := by decide
    have hp1 := hp.ne_one
    have hp15 : p ≠ 15 := by rintro rfl; norm_num at hp
    rcases hfin16 ⟨p, by omega⟩ hd15 with h | h | h | h <;> dsimp only at h <;> omega
  have h4d : 4 ∣ d := by
    obtain ⟨c, hc⟩ := hd4t
    have hc_odd : ¬ 2 ∣ c := by
      rintro ⟨c', rfl⟩
      apply hnot2t
      refine ⟨c', ?_⟩
      have hmul : 2 * (2 * t) = 2 * (d * c') := by
        calc 2 * (2 * t) = 4 * t := by ring
          _ = d * (2 * c') := hc
          _ = 2 * (d * c') := by ring
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) hmul
    have hcop4c : Nat.Coprime 4 c := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hc_odd).pow_left 2
    exact hcop4c.dvd_of_dvd_mul_right (hc ▸ dvd_mul_right 4 t)
  obtain ⟨k, hdk⟩ := h4d
  have hkt : k ∣ t := by
    rw [hdk] at hd4t
    exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 4) hd4t
  have hk0 : 0 < k := by
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd4t (by omega)
    omega
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact hnot4 (by rw [hdk])
  have hr_prime : k.minFac.Prime := Nat.minFac_prime hk1
  have hr_dvd : k.minFac ∣ k := Nat.minFac_dvd k
  have hr_ge : 283 ≤ k.minFac := htp k.minFac hr_prime (hr_dvd.trans hkt)
  have hk_ge : 283 ≤ k := hr_ge.trans (Nat.minFac_le hk0)
  have hd_dvd : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one htwo0
  have hp_two := hp.two_le
  have hd_le : d ≤ p - 1 := Nat.le_of_dvd (by omega) hd_dvd
  omega

-- Section 3. Closed-term frontier search over P.

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ (List.foldr (fun c₁ a₁ => a₁ ++ (a₁.map (fun d₁ => c₁ * d₁)).filter (fun d₁ => decide (d₁ ≤ N))) [1] l)
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    rw [List.foldr_cons, List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * b ^ (e₂ % 256) % v) f e) = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    show (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * b ^ (e₂ % 256) % v) f (e / 256)) ^ 256 * b ^ (e % 256) % v = b ^ e % v
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem not_comp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (List.any [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] (fun q₃ => p % q₃ == 0 && Nat.blt q₃ p) || (Nat.blt p (2 ^ 64) && ((@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 2 ^ (e₂ % 256) % p) 8 (p - 1)) != 1 % p || (Nat.blt 3 p && (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 3 ^ (e₂ % 256) % p) 8 (p - 1)) != 1 % p)))) = false := by
  have hfermat : ∀ b : ℕ, b.Prime → b ≠ p → b ^ (p - 1) % p = 1 % p := fun b hb hbp => by
    have hcop : Nat.Coprime b p := (Nat.coprime_primes hb hp).mpr hbp
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact h
  have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], 1 < q := by decide
  rw [Bool.or_eq_false_iff]
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]
    intro q hq hc
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    have hq1 : 1 < q := hsm q hq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.1) with h | h <;> omega
  · rw [Bool.and_eq_false_iff]
    by_cases hlt : p < 2 ^ 64
    · right
      have hfuel : p - 1 < 256 ^ 8 := by
        norm_num at hlt ⊢
        omega
      rw [Bool.or_eq_false_iff, powMod_eq p 8 2 (p - 1) hfuel, hfermat 2 Nat.prime_two (Ne.symm hp2)]
      refine ⟨bne_self_eq_false' .., ?_⟩
      rw [Bool.and_eq_false_iff]
      by_cases h3 : 3 < p
      · right
        rw [powMod_eq p 8 3 (p - 1) hfuel, hfermat 3 Nat.prime_three (by omega)]
        exact bne_self_eq_false' ..
      · left
        by_contra hb
        rw [Bool.not_eq_false, Nat.blt_eq] at hb
        exact h3 hb
    · left
      by_contra hb
      rw [Bool.not_eq_false, Nat.blt_eq] at hb
      exact hlt hb

theorem memB_iff (v : ℕ) (l : List ℕ) : (List.any l (fun x₁₂ => Nat.beq v x₁₂)) = true ↔ v ∈ l := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain rfl := Nat.eq_of_beq_eq_true h
    exact hx
  · intro h
    exact ⟨v, h, Nat.beq_refl v⟩

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : (v == 0 || (List.any [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] (fun q₃ => v % q₃ == 0 && Nat.blt q₃ v) || (Nat.blt v (2 ^ 64) && ((@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 2 ^ (e₂ % 256) % v) 8 (v - 1)) != 1 % v || (Nat.blt 3 v && (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 3 ^ (e₂ % 256) % v) 8 (v - 1)) != 1 % v)))) || (List.any X (fun x₁₂ => Nat.beq v x₁₂)) || (List.any (((y :: Y))) (fun x₁₂ => Nat.beq v x₁₂))) = false) :
    (v == 0 || (List.any [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] (fun q₃ => v % q₃ == 0 && Nat.blt q₃ v) || (Nat.blt v (2 ^ 64) && ((@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 2 ^ (e₂ % 256) % v) 8 (v - 1)) != 1 % v || (Nat.blt 3 v && (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 3 ^ (e₂ % 256) % v) 8 (v - 1)) != 1 % v)))) || (List.any X (fun x₁₂ => Nat.beq v x₁₂)) || (List.any Y (fun x₁₂ => Nat.beq v x₁₂))) = false ∧ v ≠ y := by
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem firstLive_some (X Y l : List ℕ) (y : ℕ) (r : List ℕ) (h : (Option.map (fun y₁₁ => (y₁₁, List.filter (fun u₁₁ => u₁₁ != y₁₁) l)) (List.min? (List.filter (fun v₁₁ => !(v₁₁ == 0 || (List.any [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] (fun q₃ => v₁₁ % q₃ == 0 && Nat.blt q₃ v₁₁) || (Nat.blt v₁₁ (2 ^ 64) && ((@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v₁₁) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 2 ^ (e₂ % 256) % v₁₁) 8 (v₁₁ - 1)) != 1 % v₁₁ || (Nat.blt 3 v₁₁ && (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v₁₁) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 3 ^ (e₂ % 256) % v₁₁) 8 (v₁₁ - 1)) != 1 % v₁₁)))) || (List.any X (fun x₁₂ => Nat.beq v₁₁ x₁₂)) || (List.any Y (fun x₁₂ => Nat.beq v₁₁ x₁₂)))) l))) = some (y, r)) :
    y ∈ l ∧ (y == 0 || (List.any [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] (fun q₃ => y % q₃ == 0 && Nat.blt q₃ y) || (Nat.blt y (2 ^ 64) && ((@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % y) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 2 ^ (e₂ % 256) % y) 8 (y - 1)) != 1 % y || (Nat.blt 3 y && (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % y) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 3 ^ (e₂ % 256) % y) 8 (y - 1)) != 1 % y)))) || (List.any X (fun x₁₂ => Nat.beq y x₁₂)) || (List.any Y (fun x₁₂ => Nat.beq y x₁₂))) = false ∧ (∀ v ∈ l, (v == 0 || (List.any [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] (fun q₃ => v % q₃ == 0 && Nat.blt q₃ v) || (Nat.blt v (2 ^ 64) && ((@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 2 ^ (e₂ % 256) % v) 8 (v - 1)) != 1 % v || (Nat.blt 3 v && (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 3 ^ (e₂ % 256) % v) 8 (v - 1)) != 1 % v)))) || (List.any X (fun x₁₂ => Nat.beq v x₁₂)) || (List.any Y (fun x₁₂ => Nat.beq v x₁₂))) = false → y ≤ v) ∧
      (∀ v ∈ l, (v == 0 || (List.any [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] (fun q₃ => v % q₃ == 0 && Nat.blt q₃ v) || (Nat.blt v (2 ^ 64) && ((@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 2 ^ (e₂ % 256) % v) 8 (v - 1)) != 1 % v || (Nat.blt 3 v && (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 3 ^ (e₂ % 256) % v) 8 (v - 1)) != 1 % v)))) || (List.any X (fun x₁₂ => Nat.beq v x₁₂)) || (List.any Y (fun x₁₂ => Nat.beq v x₁₂))) = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l := by
  rw [Option.map_eq_some_iff] at h
  obtain ⟨w, hw, hwe⟩ := h
  rw [Prod.mk.injEq] at hwe
  obtain ⟨rfl, rfl⟩ := hwe
  rw [List.min?_eq_some_iff] at hw
  obtain ⟨hwm, hwmin⟩ := hw
  rw [List.mem_filter, Bool.not_eq_true'] at hwm
  refine ⟨hwm.1, hwm.2, fun v hv hd => hwmin v (List.mem_filter.mpr ⟨hv, ?_⟩),
    fun v hv _ hvy => List.mem_filter.mpr ⟨hv, bne_iff_ne.mpr hvy⟩, fun v hv => (List.mem_filter.mp hv).1⟩
  rw [hd]
  rfl

theorem firstLive_none (X Y l : List ℕ) (h : (Option.map (fun y₁₁ => (y₁₁, List.filter (fun u₁₁ => u₁₁ != y₁₁) l)) (List.min? (List.filter (fun v₁₁ => !(v₁₁ == 0 || (List.any [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] (fun q₃ => v₁₁ % q₃ == 0 && Nat.blt q₃ v₁₁) || (Nat.blt v₁₁ (2 ^ 64) && ((@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v₁₁) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 2 ^ (e₂ % 256) % v₁₁) 8 (v₁₁ - 1)) != 1 % v₁₁ || (Nat.blt 3 v₁₁ && (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v₁₁) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 3 ^ (e₂ % 256) % v₁₁) 8 (v₁₁ - 1)) != 1 % v₁₁)))) || (List.any X (fun x₁₂ => Nat.beq v₁₁ x₁₂)) || (List.any Y (fun x₁₂ => Nat.beq v₁₁ x₁₂)))) l))) = none) : ∀ v ∈ l, (v == 0 || (List.any [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] (fun q₃ => v % q₃ == 0 && Nat.blt q₃ v) || (Nat.blt v (2 ^ 64) && ((@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 2 ^ (e₂ % 256) % v) 8 (v - 1)) != 1 % v || (Nat.blt 3 v && (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 3 ^ (e₂ % 256) % v) 8 (v - 1)) != 1 % v)))) || (List.any X (fun x₁₂ => Nat.beq v x₁₂)) || (List.any Y (fun x₁₂ => Nat.beq v x₁₂))) = true := by
  rw [Option.map_eq_none_iff, List.min?_eq_none_iff, List.filter_eq_nil_iff] at h
  intro v hv
  have h1 := h v hv
  cases hd : (v == 0 || (List.any [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] (fun q₃ => v % q₃ == 0 && Nat.blt q₃ v) || (Nat.blt v (2 ^ 64) && ((@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 2 ^ (e₂ % 256) % v) 8 (v - 1)) != 1 % v || (Nat.blt 3 v && (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 3 ^ (e₂ % 256) % v) 8 (v - 1)) != 1 % v)))) || (List.any X (fun x₁₂ => Nat.beq v x₁₂)) || (List.any Y (fun x₁₂ => Nat.beq v x₁₂)))
  · rw [hd] at h1
    exact absurd rfl h1
  · rfl

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h5 : c ≠ 5)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ (List.filter (fun c₄ => c₄ != 5 && List.all X (fun x₄ => (x₄ + 1) % c₄ != 0)) X) := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h5, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : (List.filter (fun c₄ => c₄ != 5 && List.all ((y :: X)) (fun x₄ => (x₄ + 1) % c₄ != 0)) ((y :: X))) = ((if y != 5 && List.all (y :: X) (fun x₅ => (x₅ + 1) % y != 0) then [y] else []) ++ List.filter (fun c₅ => (y + 1) % c₅ != 0) ((List.filter (fun c₄ => c₄ != 5 && List.all X (fun x₄ => (x₄ + 1) % c₄ != 0)) X))) := by
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 5 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 5 && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = ((List.map (fun x₆ => x₆ + 1) X).prod) :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 2. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

theorem cand_mem {z m K K' : ℕ} {P : Finset ℕ} (C : (Nat.Prime z ∧ 5 ≤ z ∧ (∀ p₁ ∈ P, Nat.Prime p₁ ∧ p₁ ≠ 2) ∧ ((2 ^ m + 1) * K' * ∏ p₁ ∈ P, (p₁ + 1) = 2 ^ (m + 1) * K * ∏ p₁ ∈ P, p₁) ∧ 0 < K ∧ K ≤ K' ∧ ((K' : ℚ) / K ≤ ((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) ∧ (∀ c₁ : ℕ, Nat.Prime c₁ → c₁ ≠ 2 → c₁ ≠ z → ∀ p₁ ∈ P, c₁ ∣ p₁ + 1 → c₁ ∈ P) ∧ (∀ c₁ : ℕ, Nat.Prime c₁ → c₁ ≠ 2 → c₁ ≠ z → ∀ p₁ ∈ P, ∀ p₂ ∈ P, c₁ ∣ p₁ + 1 → c₁ ∣ p₂ + 1 → p₁ = p₂) ∧ (∀ c₁ : ℕ, Nat.Prime c₁ → c₁ ≠ 2 → c₁ ≠ z → ∀ p₁ ∈ P, ¬ c₁ * c₁ ∣ p₁ + 1) ∧ (∀ p₁ ∈ P, ¬ 5 ∣ p₁ + 1) ∧ 64 ≤ m)) {X Y : List ℕ} {N : ℕ}
    (h : ((∀ x₀ ∈ X, x₀ ∈ P) ∧ List.Nodup X ∧ (∀ y₀ ∈ Y, y₀ ∉ P) ∧ ∀ p₀ ∈ P, p₀ < N → p₀ ∈ X)) {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) :
    p ∈ (List.filter (fun v₇ => Nat.blt (v₇ + 1) (2 * N)) (List.flatMap (fun j₇ => List.map (fun d₇ => 2 ^ (Nat.log2 (N / (z ^ j₇ * d₇)) + 1) * (z ^ j₇ * d₇) - 1) (List.foldr (fun c₁ a₁ => a₁ ++ (a₁.map (fun d₁ => c₁ * d₁)).filter (fun d₁ => decide (d₁ ≤ (N / z ^ j₇)))) [1] (((List.filter (fun c₄ => c₄ != 5 && List.all X (fun x₄ => (x₄ + 1) % c₄ != 0)) X))))) (List.filter (fun j₇ => Nat.ble (z ^ j₇) N) (List.range (Nat.log2 N + 2))))) ∧ (p == 0 || (List.any [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] (fun q₃ => p % q₃ == 0 && Nat.blt q₃ p) || (Nat.blt p (2 ^ 64) && ((@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 2 ^ (e₂ % 256) % p) 8 (p - 1)) != 1 % p || (Nat.blt 3 p && (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 3 ^ (e₂ % 256) % p) 8 (p - 1)) != 1 % p)))) || (List.any X (fun x₁₂ => Nat.beq p x₁₂)) || (List.any Y (fun x₁₂ => Nat.beq p x₁₂))) = false := by
  obtain ⟨C_hz, C_hz5, C_hP, C_E, C_hK0, C_hKK, C_hKq, C_s1, C_s3, C_s6, C_hc5, C_hm⟩ := id C
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C_hP p hp).1
  have hp2 := (C_hP p hp).2
  have hz1 : z ≠ 1 := by
    have := C_hz5
    omega
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 z hz1
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * z ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ z := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ (List.filter (fun c₄ => c₄ != 5 && List.all X (fun x₄ => (x₄ + 1) % c₄ != 0)) X) := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C_s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun e => C_hc5 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C_s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ ((List.filter (fun c₄ => c₄ != 5 && List.all X (fun x₄ => (x₄ + 1) % c₄ != 0)) X)).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C_s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < z ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (z ^ j * d) := by rw [hiu, hjd]
  have hwN : z ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (z ^ j * d) ≤ 2 ^ i * (z ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < z ^ j := Nat.pos_of_ne_zero (by
    intro h0
    rw [h0, zero_mul] at hw0
    exact absurd hw0 (lt_irrefl 0))
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [mul_zero] at hw0
    exact absurd hw0 (lt_irrefl 0))
  have hzjN : z ^ j ≤ N := (Nat.le_mul_of_pos_right _ hd0).trans hwN
  have hjlt : j < Nat.log2 N + 2 := by
    have h1 : 2 ^ j ≤ z ^ j := Nat.pow_le_pow_left (by have := C_hz5; omega) j
    have h2 : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    by_contra hge
    have h3 : 2 ^ (Nat.log2 N + 2) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    rw [pow_succ] at h3
    omega
  have hmem : d ∈ (List.foldr (fun c₁ a₁ => a₁ ++ (a₁.map (fun d₁ => c₁ * d₁)).filter (fun d₁ => decide (d₁ ≤ (N / z ^ j)))) [1] ((List.filter (fun c₄ => c₄ != 5 && List.all X (fun x₄ => (x₄ + 1) % c₄ != 0)) X))) := mem_subProdsLe _ _
    (fun c hc => (C_hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hv : 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjlt, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [Nat.ble_eq]
    exact hzjN
  · rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {z m K K' : ℕ} {P : Finset ℕ} (C : (Nat.Prime z ∧ 5 ≤ z ∧ (∀ p₁ ∈ P, Nat.Prime p₁ ∧ p₁ ≠ 2) ∧ ((2 ^ m + 1) * K' * ∏ p₁ ∈ P, (p₁ + 1) = 2 ^ (m + 1) * K * ∏ p₁ ∈ P, p₁) ∧ 0 < K ∧ K ≤ K' ∧ ((K' : ℚ) / K ≤ ((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) ∧ (∀ c₁ : ℕ, Nat.Prime c₁ → c₁ ≠ 2 → c₁ ≠ z → ∀ p₁ ∈ P, c₁ ∣ p₁ + 1 → c₁ ∈ P) ∧ (∀ c₁ : ℕ, Nat.Prime c₁ → c₁ ≠ 2 → c₁ ≠ z → ∀ p₁ ∈ P, ∀ p₂ ∈ P, c₁ ∣ p₁ + 1 → c₁ ∣ p₂ + 1 → p₁ = p₂) ∧ (∀ c₁ : ℕ, Nat.Prime c₁ → c₁ ≠ 2 → c₁ ≠ z → ∀ p₁ ∈ P, ¬ c₁ * c₁ ∣ p₁ + 1) ∧ (∀ p₁ ∈ P, ¬ 5 ∣ p₁ + 1) ∧ 64 ≤ m)) {X Y : List ℕ} {N N' : ℕ}
    (h : ((∀ x₀ ∈ X, x₀ ∈ P) ∧ List.Nodup X ∧ (∀ y₀ ∈ Y, y₀ ∉ P) ∧ ∀ p₀ ∈ P, p₀ < N → p₀ ∈ X)) (hN' : N' < 2 * N)
    (hchk : ∀ v ∈ (List.filter (fun v₇ => Nat.blt (v₇ + 1) (2 * N)) (List.flatMap (fun j₇ => List.map (fun d₇ => 2 ^ (Nat.log2 (N / (z ^ j₇ * d₇)) + 1) * (z ^ j₇ * d₇) - 1) (List.foldr (fun c₁ a₁ => a₁ ++ (a₁.map (fun d₁ => c₁ * d₁)).filter (fun d₁ => decide (d₁ ≤ (N / z ^ j₇)))) [1] (((List.filter (fun c₄ => c₄ != 5 && List.all X (fun x₄ => (x₄ + 1) % c₄ != 0)) X))))) (List.filter (fun j₇ => Nat.ble (z ^ j₇) N) (List.range (Nat.log2 N + 2))))), (v == 0 || (List.any [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] (fun q₃ => v % q₃ == 0 && Nat.blt q₃ v) || (Nat.blt v (2 ^ 64) && ((@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 2 ^ (e₂ % 256) % v) 8 (v - 1)) != 1 % v || (Nat.blt 3 v && (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 3 ^ (e₂ % 256) % v) 8 (v - 1)) != 1 % v)))) || (List.any X (fun x₁₂ => Nat.beq v x₁₂)) || (List.any Y (fun x₁₂ => Nat.beq v x₁₂))) = false → N' ≤ v) :
    ((∀ x₀ ∈ X, x₀ ∈ P) ∧ List.Nodup X ∧ (∀ y₀ ∈ Y, y₀ ∉ P) ∧ ∀ p₀ ∈ P, p₀ < N' → p₀ ∈ X) := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : ((∀ x₀ ∈ X, x₀ ∈ P) ∧ List.Nodup X ∧ (∀ y₀ ∈ Y, y₀ ∉ P) ∧ ∀ p₀ ∈ P, p₀ < N → p₀ ∈ X)) (hy : y ∈ P) (hyX : y ∉ X) :
    ((∀ x₀ ∈ ((y :: X)), x₀ ∈ P) ∧ List.Nodup ((y :: X)) ∧ (∀ y₀ ∈ Y, y₀ ∉ P) ∧ ∀ p₀ ∈ P, p₀ < N → p₀ ∈ ((y :: X))) := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : ((∀ x₀ ∈ X, x₀ ∈ P) ∧ List.Nodup X ∧ (∀ y₀ ∈ Y, y₀ ∉ P) ∧ ∀ p₀ ∈ P, p₀ < N → p₀ ∈ X)) (hy : y ∉ P) : ((∀ x₀ ∈ X, x₀ ∈ P) ∧ List.Nodup X ∧ (∀ y₀ ∈ ((y :: Y)), y₀ ∉ P) ∧ ∀ p₀ ∈ P, p₀ < N → p₀ ∈ X) := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. The two contradictions.

theorem up_kill {z m K K' : ℕ} {P : Finset ℕ} (C : (Nat.Prime z ∧ 5 ≤ z ∧ (∀ p₁ ∈ P, Nat.Prime p₁ ∧ p₁ ≠ 2) ∧ ((2 ^ m + 1) * K' * ∏ p₁ ∈ P, (p₁ + 1) = 2 ^ (m + 1) * K * ∏ p₁ ∈ P, p₁) ∧ 0 < K ∧ K ≤ K' ∧ ((K' : ℚ) / K ≤ ((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) ∧ (∀ c₁ : ℕ, Nat.Prime c₁ → c₁ ≠ 2 → c₁ ≠ z → ∀ p₁ ∈ P, c₁ ∣ p₁ + 1 → c₁ ∈ P) ∧ (∀ c₁ : ℕ, Nat.Prime c₁ → c₁ ≠ 2 → c₁ ≠ z → ∀ p₁ ∈ P, ∀ p₂ ∈ P, c₁ ∣ p₁ + 1 → c₁ ∣ p₂ + 1 → p₁ = p₂) ∧ (∀ c₁ : ℕ, Nat.Prime c₁ → c₁ ≠ 2 → c₁ ≠ z → ∀ p₁ ∈ P, ¬ c₁ * c₁ ∣ p₁ + 1) ∧ (∀ p₁ ∈ P, ¬ 5 ∣ p₁ + 1) ∧ 64 ≤ m)) {X Y : List ℕ} {N : ℕ}
    (h : ((∀ x₀ ∈ X, x₀ ∈ P) ∧ List.Nodup X ∧ (∀ y₀ ∈ Y, y₀ ∉ P) ∧ ∀ p₀ ∈ P, p₀ < N → p₀ ∈ X)) (hchk : (Nat.ble (2 * X.prod) (((List.map (fun x₆ => x₆ + 1) X).prod))) = true) : False := by
  obtain ⟨C_hz, C_hz5, C_hP, C_E, C_hK0, C_hKK, C_hKq, C_s1, C_s3, C_s6, C_hc5, C_hm⟩ := id C
  obtain ⟨hXP, hXn, -, -⟩ := h
  rw [Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < ((List.map (fun x₆ => x₆ + 1) X).prod) :=
    List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C_E
  rw [← h1, ← h2] at E
  have hK' : 0 < K' := lt_of_lt_of_le C_hK0 C_hKK
  have key : 2 ^ (m + 1) * K * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * ((List.map (fun x₆ => x₆ + 1) X).prod)) :=
    calc 2 ^ (m + 1) * K * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * (K * ((∏ p ∈ P \ X.toFinset, p) * (2 * X.prod))) := by ring
      _ ≤ 2 ^ m * (K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * ((List.map (fun x₆ => x₆ + 1) X).prod))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul C_hKK (Nat.mul_le_mul hQ hchk))
      _ < (2 ^ m + 1) * (K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * ((List.map (fun x₆ => x₆ + 1) X).prod))) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hK' (Nat.mul_pos hpos hSpos))
      _ = (2 ^ m + 1) * K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * ((List.map (fun x₆ => x₆ + 1) X).prod)) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {z m K K' : ℕ} {P : Finset ℕ} (C : (Nat.Prime z ∧ 5 ≤ z ∧ (∀ p₁ ∈ P, Nat.Prime p₁ ∧ p₁ ≠ 2) ∧ ((2 ^ m + 1) * K' * ∏ p₁ ∈ P, (p₁ + 1) = 2 ^ (m + 1) * K * ∏ p₁ ∈ P, p₁) ∧ 0 < K ∧ K ≤ K' ∧ ((K' : ℚ) / K ≤ ((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) ∧ (∀ c₁ : ℕ, Nat.Prime c₁ → c₁ ≠ 2 → c₁ ≠ z → ∀ p₁ ∈ P, c₁ ∣ p₁ + 1 → c₁ ∈ P) ∧ (∀ c₁ : ℕ, Nat.Prime c₁ → c₁ ≠ 2 → c₁ ≠ z → ∀ p₁ ∈ P, ∀ p₂ ∈ P, c₁ ∣ p₁ + 1 → c₁ ∣ p₂ + 1 → p₁ = p₂) ∧ (∀ c₁ : ℕ, Nat.Prime c₁ → c₁ ≠ 2 → c₁ ≠ z → ∀ p₁ ∈ P, ¬ c₁ * c₁ ∣ p₁ + 1) ∧ (∀ p₁ ∈ P, ¬ 5 ∣ p₁ + 1) ∧ 64 ≤ m)) :
    (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  obtain ⟨C_hz, C_hz5, C_hP, C_E, C_hK0, C_hKK, C_hKq, C_s1, C_s3, C_s6, C_hc5, C_hm⟩ := id C
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C_hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hKq : (0 : ℚ) < K := by exact_mod_cast C_hK0
  have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C_E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = ((((List.map (fun x₆ => x₆ + 1) X).prod) : ℕ) : ℚ) / (X.prod : ℚ)
  | [], _ => by simp
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

/-- The leaves `2 ^ k * z ^ j - 1` that are at least `N`: the fibers `j = i, ..., i + J - 1` one by one, the
others together. -/
theorem zfib {z N : ℕ} (hz : 4 ≤ z) (hN : 5 ≤ N) : ∀ (J i : ℕ) (L : Finset ℕ), 1 ≤ i →
    (∀ q ∈ L, ∃ k j, 1 ≤ k ∧ i ≤ j ∧ q + 1 = 2 ^ k * z ^ j) → (∀ q ∈ L, N ≤ q) →
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ J * ((z : ℚ) ^ (i + J) / ((z : ℚ) ^ (i + J) - 3))
  | 0, i, L, hi, hL, _ => by
    rw [pow_zero, one_mul, add_zero]
    exact zleaf_bound hz i hi L hL
  | J + 1, i, L, hi, hL, hLN => by
    classical
    have hN5 : (5 : ℚ) ≤ N := by exact_mod_cast hN
    have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := div_nonneg (by linarith) (by linarith)
    have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k, q + 1 = 2 ^ k * z ^ i)
      (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
    have h1 : ∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k * z ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
      refine tail_bound _ _ N rfl (by omega) (fun q hq => hLN q (Finset.mem_filter.mp hq).1)
        (fun q hq q' hq' hlt => ?_)
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hq).2
      obtain ⟨k', hk'⟩ := (Finset.mem_filter.mp hq').2
      have hzi : 0 < z ^ i := Nat.pos_of_ne_zero (by positivity)
      have hkk : k < k' := by
        by_contra hge
        have := Nat.mul_le_mul_right (z ^ i) (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
        omega
      have h3 : 2 ^ (k + 1) * z ^ i ≤ 2 ^ k' * z ^ i :=
        Nat.mul_le_mul_right (z ^ i) (Nat.pow_le_pow_right (by norm_num : 0 < 2) hkk)
      have e : 2 ^ (k + 1) * z ^ i = 2 * (2 ^ k * z ^ i) := by ring
      omega
    have h2 := zfib hz hN J (i + 1) (L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * z ^ i)) (by omega)
      (fun q hq => by
        obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
        obtain ⟨k, j, hk, hj, hkj⟩ := hL q hqL
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hlt
        have hji : j = i := by omega
        exact hne ⟨k, hji ▸ hkj⟩)
      (fun q hq => hLN q (Finset.mem_filter.mp hq).1)
    have h0 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * z ^ i),
        (((q : ℚ) + 1) / ((q : ℚ) - 1)) := Finset.prod_nonneg fun q hq => by
      have : (5 : ℚ) ≤ q := by exact_mod_cast hN.trans (hLN q (Finset.mem_filter.mp hq).1)
      exact div_nonneg (by linarith) (by linarith)
    rw [← hsplit]
    calc (∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k * z ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
          ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * z ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1))
        ≤ (((N : ℚ) + 1) / ((N : ℚ) - 3)) * ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ J *
            ((z : ℚ) ^ (i + 1 + J) / ((z : ℚ) ^ (i + 1 + J) - 3))) := mul_le_mul h1 h2 h0 hT0
      _ = (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) * ((z : ℚ) ^ (i + (J + 1)) / ((z : ℚ) ^ (i + (J + 1)) - 3)) := by
          rw [pow_succ, show i + 1 + J = i + (J + 1) by ring]
          ring

theorem final_ineq {z S Pi N E J : ℕ} (hz : 4 ≤ z) (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (E + (J + 1)) * z ^ (J + 1) <
      2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ E * (N - 3) ^ (J + 1) * (z ^ (J + 1) - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) * ((S : ℚ) / Pi) *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) * ((z : ℚ) ^ (J + 1) / ((z : ℚ) ^ (J + 1) - 3))) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have hz3 : 3 < z ^ (J + 1) := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) z)
  obtain ⟨w, hw⟩ : ∃ w, z ^ (J + 1) = w + 3 := ⟨z ^ (J + 1) - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  have ew : w + 3 - 3 = w := by omega
  rw [e1, e3, hw, ew] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hwq : (0 : ℚ) < w := by exact_mod_cast (by omega : 0 < w)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hzq : (0 : ℚ) < z := by exact_mod_cast (by omega : 0 < z)
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have hwz : ((z : ℚ)) ^ (J + 1) = w + 3 := by exact_mod_cast hw
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      (((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) ^ (J + 1) *
        ((z : ℚ) ^ (J + 1) / ((z : ℚ) ^ (J + 1) - 3))) =
      (((2 : ℚ) ^ 64 + 1) * ((z : ℚ) ^ 32 + 1) * S * ((k : ℚ) + 3 + 1) ^ (E + (J + 1)) * ((w : ℚ) + 3)) /
        (2 ^ 64 * (z : ℚ) ^ 32 * Pi * ((k : ℚ) + 2) ^ E * (k : ℚ) ^ (J + 1) * w) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    have e6 : (w : ℚ) + 3 - 3 = w := by ring
    rw [hwz, e4, e5, e6, div_pow, div_pow, pow_add]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {z m K K' : ℕ} {P : Finset ℕ} (C : (Nat.Prime z ∧ 5 ≤ z ∧ (∀ p₁ ∈ P, Nat.Prime p₁ ∧ p₁ ≠ 2) ∧ ((2 ^ m + 1) * K' * ∏ p₁ ∈ P, (p₁ + 1) = 2 ^ (m + 1) * K * ∏ p₁ ∈ P, p₁) ∧ 0 < K ∧ K ≤ K' ∧ ((K' : ℚ) / K ≤ ((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) ∧ (∀ c₁ : ℕ, Nat.Prime c₁ → c₁ ≠ 2 → c₁ ≠ z → ∀ p₁ ∈ P, c₁ ∣ p₁ + 1 → c₁ ∈ P) ∧ (∀ c₁ : ℕ, Nat.Prime c₁ → c₁ ≠ 2 → c₁ ≠ z → ∀ p₁ ∈ P, ∀ p₂ ∈ P, c₁ ∣ p₁ + 1 → c₁ ∣ p₂ + 1 → p₁ = p₂) ∧ (∀ c₁ : ℕ, Nat.Prime c₁ → c₁ ≠ 2 → c₁ ≠ z → ∀ p₁ ∈ P, ¬ c₁ * c₁ ∣ p₁ + 1) ∧ (∀ p₁ ∈ P, ¬ 5 ∣ p₁ + 1) ∧ 64 ≤ m)) {X Y : List ℕ} {N : ℕ}
    (h : ((∀ x₀ ∈ X, x₀ ∈ P) ∧ List.Nodup X ∧ (∀ y₀ ∈ Y, y₀ ∉ P) ∧ ∀ p₀ ∈ P, p₀ < N → p₀ ∈ X)) (hchk : (Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * (((List.map (fun x₆ => x₆ + 1) X).prod)) * (N + 1) ^ (List.length ((List.filter (fun c₄ => c₄ != 5 && List.all X (fun x₄ => (x₄ + 1) % c₄ != 0)) X)) + (((List.filter (fun j₁₀ => Nat.ble (z ^ (j₁₀ + 1)) N) (List.range (Nat.log2 N + 1))).length) + 1)) * z ^ (((List.filter (fun j₁₀ => Nat.ble (z ^ (j₁₀ + 1)) N) (List.range (Nat.log2 N + 1))).length) + 1)) (2 * 2 ^ 64 * z ^ 32 * X.prod * (N - 1) ^ List.length ((List.filter (fun c₄ => c₄ != 5 && List.all X (fun x₄ => (x₄ + 1) % c₄ != 0)) X)) * (N - 3) ^ (((List.filter (fun j₁₀ => Nat.ble (z ^ (j₁₀ + 1)) N) (List.range (Nat.log2 N + 1))).length) + 1) * (z ^ (((List.filter (fun j₁₀ => Nat.ble (z ^ (j₁₀ + 1)) N) (List.range (Nat.log2 N + 1))).length) + 1) - 3))) = true) : False := by
  obtain ⟨C_hz, C_hz5, C_hP, C_E, C_hK0, C_hKK, C_hKq, C_s1, C_s3, C_s6, C_hc5, C_hm⟩ := id C
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  generalize ((List.filter (fun j₁₀ => Nat.ble (z ^ (j₁₀ + 1)) N) (List.range (Nat.log2 N + 1))).length) = J at hnum
  have hz4 : 4 ≤ z := by
    have := C_hz5
    omega
  have hz2 : z ≠ 2 := by
    have := C_hz5
    omega
  classical
  obtain ⟨g, hg⟩ := exists_child ({z} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({z} : Finset ℕ) → c ≠ z := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ z ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C_s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C_hP p hp).1 (C_hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C_hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C_hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C_s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C_hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ (List.filter (fun c₄ => c₄ != 5 && List.all X (fun x₄ => (x₄ + 1) % c₄ != 0)) X) := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C_hc5 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C_s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C_hP q (hRP q hq)).1.pos
  have hN5q : (5 : ℚ) ≤ N := by exact_mod_cast hN5
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ ((List.filter (fun c₄ => c₄ != 5 && List.all X (fun x₄ => (x₄ + 1) % c₄ != 0)) X)).length := by
    refine (Finset.card_le_card_of_injOn g (t := ((List.filter (fun c₄ => c₄ != 5 && List.all X (fun x₄ => (x₄ + 1) % c₄ != 0)) X)).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C_s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  -- the leaves with z | q + 1, fiber by fiber
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => z ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ J * ((z : ℚ) ^ (1 + J) / ((z : ℚ) ^ (1 + J) - 3)) := by
    refine zfib hz4 hN5 J 1 _ le_rfl (fun q hq => ?_)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
    obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqR, hg1'⟩ := Finset.mem_filter.mp hq1
    have hqP := hRP q hqR
    refine zleaf_form C_hz hz2 (C_hP q hqP).1 (C_hP q hqP).2 ((hg q).2.1 (not_not.mp hg1')) ?_
    rintro ⟨k, hk⟩
    rw [hk] at hzq
    have := (Nat.prime_dvd_prime_iff_eq C_hz Nat.prime_two).mp (C_hz.dvd_of_dvd_pow hzq)
    exact hz2 this
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ z ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ z ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((List.filter (fun c₄ => c₄ != 5 && List.all X (fun x₄ => (x₄ + 1) % c₄ != 0)) X)).length := by
    refine le_trans ?_ (pow_le_pow_right₀ hBN1 hcardA)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => z ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hz3 : (3 : ℚ) < (z : ℚ) ^ (1 + J) := by
    have h1 : 3 < z ^ (1 + J) := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) z)
    exact_mod_cast h1
  have hZ0 : (0 : ℚ) ≤ (z : ℚ) ^ (1 + J) / ((z : ℚ) ^ (1 + J) - 3) :=
    div_nonneg (by linarith) (by linarith)
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((List.filter (fun c₄ => c₄ != 5 && List.all X (fun x₄ => (x₄ + 1) % c₄ != 0)) X)).length *
        ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) *
          ((z : ℚ) ^ (J + 1) / ((z : ℚ) ^ (J + 1) - 3))) := by
    rw [← hsplit1, ← hsplit2]
    have hBC : (∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => z ∣ q + 1),
          (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
        ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ z ∣ q + 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) *
          ((z : ℚ) ^ (J + 1) / ((z : ℚ) ^ (J + 1) - 3)) := by
      have h := mul_le_mul hprodB hprodC
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (mul_nonneg (pow_nonneg hT0 _) hZ0)
      refine le_trans h (le_of_eq ?_)
      rw [pow_succ, add_comm 1 J]
      ring
    exact mul_le_mul hprodA hBC
      (mul_nonneg
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (pow_nonneg hB0 _)
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C_hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hz4 hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C_hm)
  have hSq : (0 : ℚ) ≤ ((((List.map (fun x₆ => x₆ + 1) X).prod) : ℕ) : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hKq0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hzq : (0 : ℚ) < (z : ℚ) := by exact_mod_cast (by omega : 0 < z)
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
      (((((List.map (fun x₆ => x₆ + 1) X).prod) : ℕ) : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) * (((((List.map (fun x₆ => x₆ + 1) X).prod) : ℕ) : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((List.filter (fun c₄ => c₄ != 5 && List.all X (fun x₄ => (x₄ + 1) % c₄ != 0)) X)).length *
        ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) *
          ((z : ℚ) ^ (J + 1) / ((z : ℚ) ^ (J + 1) - 3))) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤
        (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) :=
      mul_le_mul (by linarith) C_hKq hKq0 (by positivity)
    have h2 : ((((List.map (fun x₆ => x₆ + 1) X).prod) : ℕ) : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        ((((List.map (fun x₆ => x₆ + 1) X).prod) : ℕ) : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((List.filter (fun c₄ => c₄ != 5 && List.all X (fun x₄ => (x₄ + 1) % c₄ != 0)) X)).length *
          ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) *
            ((z : ℚ) ^ (J + 1) / ((z : ℚ) ^ (J + 1) - 3)))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
        (((((List.map (fun x₆ => x₆ + 1) X).prod) : ℕ) : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) * (((((List.map (fun x₆ => x₆ + 1) X).prod) : ℕ) : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((List.filter (fun c₄ => c₄ != 5 && List.all X (fun x₄ => (x₄ + 1) % c₄ != 0)) X)).length *
            ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) *
              ((z : ℚ) ^ (J + 1) / ((z : ℚ) ^ (J + 1) - 3))))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  have hbal' : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
      (((((List.map (fun x₆ => x₆ + 1) X).prod) : ℕ) : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) = 2 := hbal
  linarith

-- Section 4. The search. A state whose list `X` of known simple primes contains one of the lists of `Rs` is a
-- hole: it is left to the hypotheses.

theorem sound {z m K K' : ℕ} {P : Finset ℕ} (C : (Nat.Prime z ∧ 5 ≤ z ∧ (∀ p₁ ∈ P, Nat.Prime p₁ ∧ p₁ ≠ 2) ∧ ((2 ^ m + 1) * K' * ∏ p₁ ∈ P, (p₁ + 1) = 2 ^ (m + 1) * K * ∏ p₁ ∈ P, p₁) ∧ 0 < K ∧ K ≤ K' ∧ ((K' : ℚ) / K ≤ ((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) ∧ (∀ c₁ : ℕ, Nat.Prime c₁ → c₁ ≠ 2 → c₁ ≠ z → ∀ p₁ ∈ P, c₁ ∣ p₁ + 1 → c₁ ∈ P) ∧ (∀ c₁ : ℕ, Nat.Prime c₁ → c₁ ≠ 2 → c₁ ≠ z → ∀ p₁ ∈ P, ∀ p₂ ∈ P, c₁ ∣ p₁ + 1 → c₁ ∣ p₂ + 1 → p₁ = p₂) ∧ (∀ c₁ : ℕ, Nat.Prime c₁ → c₁ ≠ 2 → c₁ ≠ z → ∀ p₁ ∈ P, ¬ c₁ * c₁ ∣ p₁ + 1) ∧ (∀ p₁ ∈ P, ¬ 5 ∣ p₁ + 1) ∧ 64 ≤ m)) (Rs : List (List ℕ))
    (hh : ∀ R ∈ Rs, (∀ r ∈ R, r ∈ P) → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = (List.filter (fun c₄ => c₄ != 5 && List.all X (fun x₄ => (x₄ + 1) % c₄ != 0)) X) → S = ((List.map (fun x₆ => x₆ + 1) X).prod) → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ (List.filter (fun v₇ => Nat.blt (v₇ + 1) (2 * N)) (List.flatMap (fun j₇ => List.map (fun d₇ => 2 ^ (Nat.log2 (N / (z ^ j₇ * d₇)) + 1) * (z ^ j₇ * d₇) - 1) (List.foldr (fun c₁ a₁ => a₁ ++ (a₁.map (fun d₁ => c₁ * d₁)).filter (fun d₁ => decide (d₁ ≤ (N / z ^ j₇)))) [1] (((List.filter (fun c₄ => c₄ != 5 && List.all X (fun x₄ => (x₄ + 1) % c₄ != 0)) X))))) (List.filter (fun j₇ => Nat.ble (z ^ j₇) N) (List.range (Nat.log2 N + 2))))), (v == 0 || (List.any [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] (fun q₃ => v % q₃ == 0 && Nat.blt q₃ v) || (Nat.blt v (2 ^ 64) && ((@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 2 ^ (e₂ % 256) % v) 8 (v - 1)) != 1 % v || (Nat.blt 3 v && (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 3 ^ (e₂ % 256) % v) 8 (v - 1)) != 1 % v)))) || (List.any X (fun x₁₂ => Nat.beq v x₁₂)) || (List.any Y (fun x₁₂ => Nat.beq v x₁₂))) = false → v ∈ l) →
      (∀ v ∈ l, v ∈ (List.filter (fun v₇ => Nat.blt (v₇ + 1) (2 * N)) (List.flatMap (fun j₇ => List.map (fun d₇ => 2 ^ (Nat.log2 (N / (z ^ j₇ * d₇)) + 1) * (z ^ j₇ * d₇) - 1) (List.foldr (fun c₁ a₁ => a₁ ++ (a₁.map (fun d₁ => c₁ * d₁)).filter (fun d₁ => decide (d₁ ≤ (N / z ^ j₇)))) [1] (((List.filter (fun c₄ => c₄ != 5 && List.all X (fun x₄ => (x₄ + 1) % c₄ != 0)) X))))) (List.filter (fun j₇ => Nat.ble (z ^ j₇) N) (List.range (Nat.log2 N + 2)))))) →
      (@Nat.rec (fun _ => List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool) (fun _ _ _ _ _ _ _ => false) (fun _ ih₁₆ X₁₆ Y₁₆ N₁₆ O₁₆ S₁₆ Pi₁₆ l₁₆ => ((Nat.ble (2 * Pi₁₆) S₁₆) || (Nat.ble 5 N₁₆ && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S₁₆ * (N₁₆ + 1) ^ (List.length O₁₆ + (((List.filter (fun j₁₀ => Nat.ble (z ^ (j₁₀ + 1)) N₁₆) (List.range (Nat.log2 N₁₆ + 1))).length) + 1)) * z ^ (((List.filter (fun j₁₀ => Nat.ble (z ^ (j₁₀ + 1)) N₁₆) (List.range (Nat.log2 N₁₆ + 1))).length) + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi₁₆ * (N₁₆ - 1) ^ List.length O₁₆ * (N₁₆ - 3) ^ (((List.filter (fun j₁₀ => Nat.ble (z ^ (j₁₀ + 1)) N₁₆) (List.range (Nat.log2 N₁₆ + 1))).length) + 1) * (z ^ (((List.filter (fun j₁₀ => Nat.ble (z ^ (j₁₀ + 1)) N₁₆) (List.range (Nat.log2 N₁₆ + 1))).length) + 1) - 3))) || (List.any Rs (fun R₁₄ => List.all R₁₄ (fun r₁₄ => (List.any X₁₆ (fun x₁₂ => Nat.beq r₁₄ x₁₂))))) || Option.elim (Option.map (fun y₁₁ => (y₁₁, List.filter (fun u₁₁ => u₁₁ != y₁₁) l₁₆)) (List.min? (List.filter (fun v₁₁ => !(v₁₁ == 0 || (List.any [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] (fun q₃ => v₁₁ % q₃ == 0 && Nat.blt q₃ v₁₁) || (Nat.blt v₁₁ (2 ^ 64) && ((@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v₁₁) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 2 ^ (e₂ % 256) % v₁₁) 8 (v₁₁ - 1)) != 1 % v₁₁ || (Nat.blt 3 v₁₁ && (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v₁₁) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 3 ^ (e₂ % 256) % v₁₁) 8 (v₁₁ - 1)) != 1 % v₁₁)))) || (List.any X₁₆ (fun x₁₂ => Nat.beq v₁₁ x₁₂)) || (List.any Y₁₆ (fun x₁₂ => Nat.beq v₁₁ x₁₂)))) l₁₆))) (ih₁₆ X₁₆ Y₁₆ (2 * N₁₆ - 1) O₁₆ S₁₆ Pi₁₆ (List.filter (fun v₇ => Nat.blt (v₇ + 1) (2 * (2 * N₁₆ - 1))) (List.flatMap (fun j₇ => List.map (fun d₇ => 2 ^ (Nat.log2 ((2 * N₁₆ - 1) / (z ^ j₇ * d₇)) + 1) * (z ^ j₇ * d₇) - 1) (List.foldr (fun c₁ a₁ => a₁ ++ (a₁.map (fun d₁ => c₁ * d₁)).filter (fun d₁ => decide (d₁ ≤ ((2 * N₁₆ - 1) / z ^ j₇)))) [1] O₁₆)) (List.filter (fun j₇ => Nat.ble (z ^ j₇) (2 * N₁₆ - 1)) (List.range (Nat.log2 (2 * N₁₆ - 1) + 2)))))) (fun yr₁₅ => ih₁₆ (yr₁₅.1 :: X₁₆) Y₁₆ yr₁₅.1 ((if yr₁₅.1 != 5 && List.all (yr₁₅.1 :: X₁₆) (fun x₅ => (x₅ + 1) % yr₁₅.1 != 0) then [yr₁₅.1] else []) ++ List.filter (fun c₅ => (yr₁₅.1 + 1) % c₅ != 0) O₁₆) ((yr₁₅.1 + 1) * S₁₆) (yr₁₅.1 * Pi₁₆) (List.filter (fun v₇ => Nat.blt (v₇ + 1) (2 * yr₁₅.1)) (List.flatMap (fun j₇ => List.map (fun d₇ => 2 ^ (Nat.log2 (yr₁₅.1 / (z ^ j₇ * d₇)) + 1) * (z ^ j₇ * d₇) - 1) (List.foldr (fun c₁ a₁ => a₁ ++ (a₁.map (fun d₁ => c₁ * d₁)).filter (fun d₁ => decide (d₁ ≤ (yr₁₅.1 / z ^ j₇)))) [1] ((((if yr₁₅.1 != 5 && List.all (yr₁₅.1 :: X₁₆) (fun x₅ => (x₅ + 1) % yr₁₅.1 != 0) then [yr₁₅.1] else []) ++ List.filter (fun c₅ => (yr₁₅.1 + 1) % c₅ != 0) O₁₆))))) (List.filter (fun j₇ => Nat.ble (z ^ j₇) yr₁₅.1) (List.range (Nat.log2 yr₁₅.1 + 2))))) && ih₁₆ X₁₆ (yr₁₅.1 :: Y₁₆) N₁₆ O₁₆ S₁₆ Pi₁₆ yr₁₅.2)))) f X Y N O S Pi l = true → ((∀ x₀ ∈ X, x₀ ∈ P) ∧ List.Nodup X ∧ (∀ y₀ ∈ Y, y₀ ∉ P) ∧ ∀ p₀ ∈ P, p₀ < N → p₀ ∈ X) → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => Bool.false_ne_true h
  | f + 1, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    change ((Nat.ble (2 * Pi) S) || (Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (List.length O + (((List.filter (fun j₁₀ => Nat.ble (z ^ (j₁₀ + 1)) N) (List.range (Nat.log2 N + 1))).length) + 1)) * z ^ (((List.filter (fun j₁₀ => Nat.ble (z ^ (j₁₀ + 1)) N) (List.range (Nat.log2 N + 1))).length) + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ List.length O * (N - 3) ^ (((List.filter (fun j₁₀ => Nat.ble (z ^ (j₁₀ + 1)) N) (List.range (Nat.log2 N + 1))).length) + 1) * (z ^ (((List.filter (fun j₁₀ => Nat.ble (z ^ (j₁₀ + 1)) N) (List.range (Nat.log2 N + 1))).length) + 1) - 3))) || (List.any Rs (fun R₁₄ => List.all R₁₄ (fun r₁₄ => (List.any X (fun x₁₂ => Nat.beq r₁₄ x₁₂))))) || Option.elim (Option.map (fun y₁₁ => (y₁₁, List.filter (fun u₁₁ => u₁₁ != y₁₁) l)) (List.min? (List.filter (fun v₁₁ => !(v₁₁ == 0 || (List.any [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] (fun q₃ => v₁₁ % q₃ == 0 && Nat.blt q₃ v₁₁) || (Nat.blt v₁₁ (2 ^ 64) && ((@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v₁₁) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 2 ^ (e₂ % 256) % v₁₁) 8 (v₁₁ - 1)) != 1 % v₁₁ || (Nat.blt 3 v₁₁ && (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v₁₁) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 3 ^ (e₂ % 256) % v₁₁) 8 (v₁₁ - 1)) != 1 % v₁₁)))) || (List.any X (fun x₁₂ => Nat.beq v₁₁ x₁₂)) || (List.any Y (fun x₁₂ => Nat.beq v₁₁ x₁₂)))) l))) ((((@Nat.rec (fun _ => List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool) (fun _ _ _ _ _ _ _ => false) (fun _ ih₁₆ X₁₆ Y₁₆ N₁₆ O₁₆ S₁₆ Pi₁₆ l₁₆ => ((Nat.ble (2 * Pi₁₆) S₁₆) || (Nat.ble 5 N₁₆ && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S₁₆ * (N₁₆ + 1) ^ (List.length O₁₆ + (((List.filter (fun j₁₀ => Nat.ble (z ^ (j₁₀ + 1)) N₁₆) (List.range (Nat.log2 N₁₆ + 1))).length) + 1)) * z ^ (((List.filter (fun j₁₀ => Nat.ble (z ^ (j₁₀ + 1)) N₁₆) (List.range (Nat.log2 N₁₆ + 1))).length) + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi₁₆ * (N₁₆ - 1) ^ List.length O₁₆ * (N₁₆ - 3) ^ (((List.filter (fun j₁₀ => Nat.ble (z ^ (j₁₀ + 1)) N₁₆) (List.range (Nat.log2 N₁₆ + 1))).length) + 1) * (z ^ (((List.filter (fun j₁₀ => Nat.ble (z ^ (j₁₀ + 1)) N₁₆) (List.range (Nat.log2 N₁₆ + 1))).length) + 1) - 3))) || (List.any Rs (fun R₁₄ => List.all R₁₄ (fun r₁₄ => (List.any X₁₆ (fun x₁₂ => Nat.beq r₁₄ x₁₂))))) || Option.elim (Option.map (fun y₁₁ => (y₁₁, List.filter (fun u₁₁ => u₁₁ != y₁₁) l₁₆)) (List.min? (List.filter (fun v₁₁ => !(v₁₁ == 0 || (List.any [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] (fun q₃ => v₁₁ % q₃ == 0 && Nat.blt q₃ v₁₁) || (Nat.blt v₁₁ (2 ^ 64) && ((@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v₁₁) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 2 ^ (e₂ % 256) % v₁₁) 8 (v₁₁ - 1)) != 1 % v₁₁ || (Nat.blt 3 v₁₁ && (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v₁₁) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 3 ^ (e₂ % 256) % v₁₁) 8 (v₁₁ - 1)) != 1 % v₁₁)))) || (List.any X₁₆ (fun x₁₂ => Nat.beq v₁₁ x₁₂)) || (List.any Y₁₆ (fun x₁₂ => Nat.beq v₁₁ x₁₂)))) l₁₆))) (ih₁₆ X₁₆ Y₁₆ (2 * N₁₆ - 1) O₁₆ S₁₆ Pi₁₆ (List.filter (fun v₇ => Nat.blt (v₇ + 1) (2 * (2 * N₁₆ - 1))) (List.flatMap (fun j₇ => List.map (fun d₇ => 2 ^ (Nat.log2 ((2 * N₁₆ - 1) / (z ^ j₇ * d₇)) + 1) * (z ^ j₇ * d₇) - 1) (List.foldr (fun c₁ a₁ => a₁ ++ (a₁.map (fun d₁ => c₁ * d₁)).filter (fun d₁ => decide (d₁ ≤ ((2 * N₁₆ - 1) / z ^ j₇)))) [1] O₁₆)) (List.filter (fun j₇ => Nat.ble (z ^ j₇) (2 * N₁₆ - 1)) (List.range (Nat.log2 (2 * N₁₆ - 1) + 2)))))) (fun yr₁₅ => ih₁₆ (yr₁₅.1 :: X₁₆) Y₁₆ yr₁₅.1 ((if yr₁₅.1 != 5 && List.all (yr₁₅.1 :: X₁₆) (fun x₅ => (x₅ + 1) % yr₁₅.1 != 0) then [yr₁₅.1] else []) ++ List.filter (fun c₅ => (yr₁₅.1 + 1) % c₅ != 0) O₁₆) ((yr₁₅.1 + 1) * S₁₆) (yr₁₅.1 * Pi₁₆) (List.filter (fun v₇ => Nat.blt (v₇ + 1) (2 * yr₁₅.1)) (List.flatMap (fun j₇ => List.map (fun d₇ => 2 ^ (Nat.log2 (yr₁₅.1 / (z ^ j₇ * d₇)) + 1) * (z ^ j₇ * d₇) - 1) (List.foldr (fun c₁ a₁ => a₁ ++ (a₁.map (fun d₁ => c₁ * d₁)).filter (fun d₁ => decide (d₁ ≤ (yr₁₅.1 / z ^ j₇)))) [1] ((((if yr₁₅.1 != 5 && List.all (yr₁₅.1 :: X₁₆) (fun x₅ => (x₅ + 1) % yr₁₅.1 != 0) then [yr₁₅.1] else []) ++ List.filter (fun c₅ => (yr₁₅.1 + 1) % c₅ != 0) O₁₆))))) (List.filter (fun j₇ => Nat.ble (z ^ j₇) yr₁₅.1) (List.range (Nat.log2 yr₁₅.1 + 2))))) && ih₁₆ X₁₆ (yr₁₅.1 :: Y₁₆) N₁₆ O₁₆ S₁₆ Pi₁₆ yr₁₅.2)))) f)) X Y (2 * N - 1) O S Pi (List.filter (fun v₇ => Nat.blt (v₇ + 1) (2 * (2 * N - 1))) (List.flatMap (fun j₇ => List.map (fun d₇ => 2 ^ (Nat.log2 ((2 * N - 1) / (z ^ j₇ * d₇)) + 1) * (z ^ j₇ * d₇) - 1) (List.foldr (fun c₁ a₁ => a₁ ++ (a₁.map (fun d₁ => c₁ * d₁)).filter (fun d₁ => decide (d₁ ≤ ((2 * N - 1) / z ^ j₇)))) [1] O)) (List.filter (fun j₇ => Nat.ble (z ^ j₇) (2 * N - 1)) (List.range (Nat.log2 (2 * N - 1) + 2)))))) (fun yr₁₅ => (((@Nat.rec (fun _ => List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool) (fun _ _ _ _ _ _ _ => false) (fun _ ih₁₆ X₁₆ Y₁₆ N₁₆ O₁₆ S₁₆ Pi₁₆ l₁₆ => ((Nat.ble (2 * Pi₁₆) S₁₆) || (Nat.ble 5 N₁₆ && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S₁₆ * (N₁₆ + 1) ^ (List.length O₁₆ + (((List.filter (fun j₁₀ => Nat.ble (z ^ (j₁₀ + 1)) N₁₆) (List.range (Nat.log2 N₁₆ + 1))).length) + 1)) * z ^ (((List.filter (fun j₁₀ => Nat.ble (z ^ (j₁₀ + 1)) N₁₆) (List.range (Nat.log2 N₁₆ + 1))).length) + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi₁₆ * (N₁₆ - 1) ^ List.length O₁₆ * (N₁₆ - 3) ^ (((List.filter (fun j₁₀ => Nat.ble (z ^ (j₁₀ + 1)) N₁₆) (List.range (Nat.log2 N₁₆ + 1))).length) + 1) * (z ^ (((List.filter (fun j₁₀ => Nat.ble (z ^ (j₁₀ + 1)) N₁₆) (List.range (Nat.log2 N₁₆ + 1))).length) + 1) - 3))) || (List.any Rs (fun R₁₄ => List.all R₁₄ (fun r₁₄ => (List.any X₁₆ (fun x₁₂ => Nat.beq r₁₄ x₁₂))))) || Option.elim (Option.map (fun y₁₁ => (y₁₁, List.filter (fun u₁₁ => u₁₁ != y₁₁) l₁₆)) (List.min? (List.filter (fun v₁₁ => !(v₁₁ == 0 || (List.any [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] (fun q₃ => v₁₁ % q₃ == 0 && Nat.blt q₃ v₁₁) || (Nat.blt v₁₁ (2 ^ 64) && ((@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v₁₁) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 2 ^ (e₂ % 256) % v₁₁) 8 (v₁₁ - 1)) != 1 % v₁₁ || (Nat.blt 3 v₁₁ && (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v₁₁) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 3 ^ (e₂ % 256) % v₁₁) 8 (v₁₁ - 1)) != 1 % v₁₁)))) || (List.any X₁₆ (fun x₁₂ => Nat.beq v₁₁ x₁₂)) || (List.any Y₁₆ (fun x₁₂ => Nat.beq v₁₁ x₁₂)))) l₁₆))) (ih₁₆ X₁₆ Y₁₆ (2 * N₁₆ - 1) O₁₆ S₁₆ Pi₁₆ (List.filter (fun v₇ => Nat.blt (v₇ + 1) (2 * (2 * N₁₆ - 1))) (List.flatMap (fun j₇ => List.map (fun d₇ => 2 ^ (Nat.log2 ((2 * N₁₆ - 1) / (z ^ j₇ * d₇)) + 1) * (z ^ j₇ * d₇) - 1) (List.foldr (fun c₁ a₁ => a₁ ++ (a₁.map (fun d₁ => c₁ * d₁)).filter (fun d₁ => decide (d₁ ≤ ((2 * N₁₆ - 1) / z ^ j₇)))) [1] O₁₆)) (List.filter (fun j₇ => Nat.ble (z ^ j₇) (2 * N₁₆ - 1)) (List.range (Nat.log2 (2 * N₁₆ - 1) + 2)))))) (fun yr₁₅ => ih₁₆ (yr₁₅.1 :: X₁₆) Y₁₆ yr₁₅.1 ((if yr₁₅.1 != 5 && List.all (yr₁₅.1 :: X₁₆) (fun x₅ => (x₅ + 1) % yr₁₅.1 != 0) then [yr₁₅.1] else []) ++ List.filter (fun c₅ => (yr₁₅.1 + 1) % c₅ != 0) O₁₆) ((yr₁₅.1 + 1) * S₁₆) (yr₁₅.1 * Pi₁₆) (List.filter (fun v₇ => Nat.blt (v₇ + 1) (2 * yr₁₅.1)) (List.flatMap (fun j₇ => List.map (fun d₇ => 2 ^ (Nat.log2 (yr₁₅.1 / (z ^ j₇ * d₇)) + 1) * (z ^ j₇ * d₇) - 1) (List.foldr (fun c₁ a₁ => a₁ ++ (a₁.map (fun d₁ => c₁ * d₁)).filter (fun d₁ => decide (d₁ ≤ (yr₁₅.1 / z ^ j₇)))) [1] ((((if yr₁₅.1 != 5 && List.all (yr₁₅.1 :: X₁₆) (fun x₅ => (x₅ + 1) % yr₁₅.1 != 0) then [yr₁₅.1] else []) ++ List.filter (fun c₅ => (yr₁₅.1 + 1) % c₅ != 0) O₁₆))))) (List.filter (fun j₇ => Nat.ble (z ^ j₇) yr₁₅.1) (List.range (Nat.log2 yr₁₅.1 + 2))))) && ih₁₆ X₁₆ (yr₁₅.1 :: Y₁₆) N₁₆ O₁₆ S₁₆ Pi₁₆ yr₁₅.2)))) f)) (yr₁₅.1 :: X) Y yr₁₅.1 ((if yr₁₅.1 != 5 && List.all (yr₁₅.1 :: X) (fun x₅ => (x₅ + 1) % yr₁₅.1 != 0) then [yr₁₅.1] else []) ++ List.filter (fun c₅ => (yr₁₅.1 + 1) % c₅ != 0) O) ((yr₁₅.1 + 1) * S) (yr₁₅.1 * Pi) (List.filter (fun v₇ => Nat.blt (v₇ + 1) (2 * yr₁₅.1)) (List.flatMap (fun j₇ => List.map (fun d₇ => 2 ^ (Nat.log2 (yr₁₅.1 / (z ^ j₇ * d₇)) + 1) * (z ^ j₇ * d₇) - 1) (List.foldr (fun c₁ a₁ => a₁ ++ (a₁.map (fun d₁ => c₁ * d₁)).filter (fun d₁ => decide (d₁ ≤ (yr₁₅.1 / z ^ j₇)))) [1] ((((if yr₁₅.1 != 5 && List.all (yr₁₅.1 :: X) (fun x₅ => (x₅ + 1) % yr₁₅.1 != 0) then [yr₁₅.1] else []) ++ List.filter (fun c₅ => (yr₁₅.1 + 1) % c₅ != 0) O))))) (List.filter (fun j₇ => Nat.ble (z ^ j₇) yr₁₅.1) (List.range (Nat.log2 yr₁₅.1 + 2))))) && (((@Nat.rec (fun _ => List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool) (fun _ _ _ _ _ _ _ => false) (fun _ ih₁₆ X₁₆ Y₁₆ N₁₆ O₁₆ S₁₆ Pi₁₆ l₁₆ => ((Nat.ble (2 * Pi₁₆) S₁₆) || (Nat.ble 5 N₁₆ && Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S₁₆ * (N₁₆ + 1) ^ (List.length O₁₆ + (((List.filter (fun j₁₀ => Nat.ble (z ^ (j₁₀ + 1)) N₁₆) (List.range (Nat.log2 N₁₆ + 1))).length) + 1)) * z ^ (((List.filter (fun j₁₀ => Nat.ble (z ^ (j₁₀ + 1)) N₁₆) (List.range (Nat.log2 N₁₆ + 1))).length) + 1)) (2 * 2 ^ 64 * z ^ 32 * Pi₁₆ * (N₁₆ - 1) ^ List.length O₁₆ * (N₁₆ - 3) ^ (((List.filter (fun j₁₀ => Nat.ble (z ^ (j₁₀ + 1)) N₁₆) (List.range (Nat.log2 N₁₆ + 1))).length) + 1) * (z ^ (((List.filter (fun j₁₀ => Nat.ble (z ^ (j₁₀ + 1)) N₁₆) (List.range (Nat.log2 N₁₆ + 1))).length) + 1) - 3))) || (List.any Rs (fun R₁₄ => List.all R₁₄ (fun r₁₄ => (List.any X₁₆ (fun x₁₂ => Nat.beq r₁₄ x₁₂))))) || Option.elim (Option.map (fun y₁₁ => (y₁₁, List.filter (fun u₁₁ => u₁₁ != y₁₁) l₁₆)) (List.min? (List.filter (fun v₁₁ => !(v₁₁ == 0 || (List.any [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] (fun q₃ => v₁₁ % q₃ == 0 && Nat.blt q₃ v₁₁) || (Nat.blt v₁₁ (2 ^ 64) && ((@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v₁₁) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 2 ^ (e₂ % 256) % v₁₁) 8 (v₁₁ - 1)) != 1 % v₁₁ || (Nat.blt 3 v₁₁ && (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v₁₁) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 3 ^ (e₂ % 256) % v₁₁) 8 (v₁₁ - 1)) != 1 % v₁₁)))) || (List.any X₁₆ (fun x₁₂ => Nat.beq v₁₁ x₁₂)) || (List.any Y₁₆ (fun x₁₂ => Nat.beq v₁₁ x₁₂)))) l₁₆))) (ih₁₆ X₁₆ Y₁₆ (2 * N₁₆ - 1) O₁₆ S₁₆ Pi₁₆ (List.filter (fun v₇ => Nat.blt (v₇ + 1) (2 * (2 * N₁₆ - 1))) (List.flatMap (fun j₇ => List.map (fun d₇ => 2 ^ (Nat.log2 ((2 * N₁₆ - 1) / (z ^ j₇ * d₇)) + 1) * (z ^ j₇ * d₇) - 1) (List.foldr (fun c₁ a₁ => a₁ ++ (a₁.map (fun d₁ => c₁ * d₁)).filter (fun d₁ => decide (d₁ ≤ ((2 * N₁₆ - 1) / z ^ j₇)))) [1] O₁₆)) (List.filter (fun j₇ => Nat.ble (z ^ j₇) (2 * N₁₆ - 1)) (List.range (Nat.log2 (2 * N₁₆ - 1) + 2)))))) (fun yr₁₅ => ih₁₆ (yr₁₅.1 :: X₁₆) Y₁₆ yr₁₅.1 ((if yr₁₅.1 != 5 && List.all (yr₁₅.1 :: X₁₆) (fun x₅ => (x₅ + 1) % yr₁₅.1 != 0) then [yr₁₅.1] else []) ++ List.filter (fun c₅ => (yr₁₅.1 + 1) % c₅ != 0) O₁₆) ((yr₁₅.1 + 1) * S₁₆) (yr₁₅.1 * Pi₁₆) (List.filter (fun v₇ => Nat.blt (v₇ + 1) (2 * yr₁₅.1)) (List.flatMap (fun j₇ => List.map (fun d₇ => 2 ^ (Nat.log2 (yr₁₅.1 / (z ^ j₇ * d₇)) + 1) * (z ^ j₇ * d₇) - 1) (List.foldr (fun c₁ a₁ => a₁ ++ (a₁.map (fun d₁ => c₁ * d₁)).filter (fun d₁ => decide (d₁ ≤ (yr₁₅.1 / z ^ j₇)))) [1] ((((if yr₁₅.1 != 5 && List.all (yr₁₅.1 :: X₁₆) (fun x₅ => (x₅ + 1) % yr₁₅.1 != 0) then [yr₁₅.1] else []) ++ List.filter (fun c₅ => (yr₁₅.1 + 1) % c₅ != 0) O₁₆))))) (List.filter (fun j₇ => Nat.ble (z ^ j₇) yr₁₅.1) (List.range (Nat.log2 yr₁₅.1 + 2))))) && ih₁₆ X₁₆ (yr₁₅.1 :: Y₁₆) N₁₆ O₁₆ S₁₆ Pi₁₆ yr₁₅.2)))) f)) X (yr₁₅.1 :: Y) N O S Pi yr₁₅.2)) = true at h
    subst hO hS hPi
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact up_kill C hs h
    · exact low_kill C hs h
    · rw [List.any_eq_true] at h
      obtain ⟨R, hR, hall⟩ := h
      rw [List.all_eq_true] at hall
      exact hh R hR fun r hr => hs.1 r ((memB_iff r X).mp (hall r hr))
    · generalize hfl : (Option.map (fun y₁₁ => (y₁₁, List.filter (fun u₁₁ => u₁₁ != y₁₁) l)) (List.min? (List.filter (fun v₁₁ => !(v₁₁ == 0 || (List.any [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] (fun q₃ => v₁₁ % q₃ == 0 && Nat.blt q₃ v₁₁) || (Nat.blt v₁₁ (2 ^ 64) && ((@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v₁₁) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 2 ^ (e₂ % 256) % v₁₁) 8 (v₁₁ - 1)) != 1 % v₁₁ || (Nat.blt 3 v₁₁ && (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v₁₁) (fun _ ih₂ e₂ => ih₂ (e₂ / 256) ^ 256 * 3 ^ (e₂ % 256) % v₁₁) 8 (v₁₁ - 1)) != 1 % v₁₁)))) || (List.any X (fun x₁₂ => Nat.beq v₁₁ x₁₂)) || (List.any Y (fun x₁₂ => Nat.beq v₁₁ x₁₂)))) l))) = o at h
      rcases o with _ | ⟨y, r⟩
      · rw [Option.elim_none] at h
        have hall := firstLive_none X Y l hfl
        refine sound C Rs hh f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun _ hv _ => hv)
          (fun _ hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
        rw [hall v (hI v hv hd)] at hd
        exact absurd hd (by simp)
      · rw [Option.elim_some] at h
        obtain ⟨hymem, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y l y r hfl
        have hylt : y + 1 < 2 * N := by
          have hyc := hII y hymem
          have := (List.mem_filter.mp hyc).2
          rwa [Nat.blt_eq] at this
        have hyd' := hyd
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hyd'
        have hyX : y ∉ X := fun hm => by
          rw [(memB_iff y X).mpr hm] at hyd'
          exact absurd hyd'.1.2 (by simp)
        rw [Bool.and_eq_true] at h
        have hs' : ((∀ x₀ ∈ X, x₀ ∈ P) ∧ List.Nodup X ∧ (∀ y₀ ∈ Y, y₀ ∉ P) ∧ ∀ p₀ ∈ P, p₀ < y → p₀ ∈ X) := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
        have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hyd'.1.1.1
        by_cases hy : y ∈ P
        · have hl : (List.filter (fun v₇ => Nat.blt (v₇ + 1) (2 * y)) (List.flatMap (fun j₇ => List.map (fun d₇ => 2 ^ (Nat.log2 (y / (z ^ j₇ * d₇)) + 1) * (z ^ j₇ * d₇) - 1) (List.foldr (fun c₁ a₁ => a₁ ++ (a₁.map (fun d₁ => c₁ * d₁)).filter (fun d₁ => decide (d₁ ≤ (y / z ^ j₇)))) [1] ((((if y != 5 && List.all (y :: X) (fun x₅ => (x₅ + 1) % y != 0) then [y] else []) ++ List.filter (fun c₅ => (y + 1) % c₅ != 0) ((List.filter (fun c₄ => c₄ != 5 && List.all X (fun x₄ => (x₄ + 1) % c₄ != 0)) X))))))) (List.filter (fun j₇ => Nat.ble (z ^ j₇) y) (List.range (Nat.log2 y + 2))))) = (List.filter (fun v₇ => Nat.blt (v₇ + 1) (2 * y)) (List.flatMap (fun j₇ => List.map (fun d₇ => 2 ^ (Nat.log2 (y / (z ^ j₇ * d₇)) + 1) * (z ^ j₇ * d₇) - 1) (List.foldr (fun c₁ a₁ => a₁ ++ (a₁.map (fun d₁ => c₁ * d₁)).filter (fun d₁ => decide (d₁ ≤ (y / z ^ j₇)))) [1] (((List.filter (fun c₄ => c₄ != 5 && List.all ((y :: X)) (fun x₄ => (x₄ + 1) % c₄ != 0)) ((y :: X))))))) (List.filter (fun j₇ => Nat.ble (z ^ j₇) y) (List.range (Nat.log2 y + 2))))) := by
            rw [opens_cons]
          exact sound C Rs hh f (y :: X) Y y _ _ _ _ (opens_cons y X).symm rfl rfl hy1
            (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1 (incl hs' hy hyX)
        · exact sound C Rs hh f X (y :: Y) N _ _ _ _ rfl rfl rfl hN1
            (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
            (fun v hv => hII v (hsub v hv)) h.2 (excl hs hy)


theorem setup_search {m z e : ℕ} {P : Finset ℕ}
    (hz : z.Prime) (hz7 : 7 ≤ z)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : z ∉ P)
    (he0 : 0 < e) (he32 : e % 32 = 0) (ha : m % 4 = 2) (hm : 64 ≤ m)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p) :
    (Nat.Prime z ∧ 5 ≤ z ∧ (∀ p₁ ∈ P, Nat.Prime p₁ ∧ p₁ ≠ 2) ∧ ((2 ^ m + 1) * (1 + z ^ e) * ∏ p₁ ∈ P, (p₁ + 1) = 2 ^ (m + 1) * z ^ e * ∏ p₁ ∈ P, p₁) ∧ 0 < z ^ e ∧ z ^ e ≤ 1 + z ^ e ∧ (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) ≤ ((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) ∧ (∀ c₁ : ℕ, Nat.Prime c₁ → c₁ ≠ 2 → c₁ ≠ z → ∀ p₁ ∈ P, c₁ ∣ p₁ + 1 → c₁ ∈ P) ∧ (∀ c₁ : ℕ, Nat.Prime c₁ → c₁ ≠ 2 → c₁ ≠ z → ∀ p₁ ∈ P, ∀ p₂ ∈ P, c₁ ∣ p₁ + 1 → c₁ ∣ p₂ + 1 → p₁ = p₂) ∧ (∀ c₁ : ℕ, Nat.Prime c₁ → c₁ ≠ 2 → c₁ ≠ z → ∀ p₁ ∈ P, ¬ c₁ * c₁ ∣ p₁ + 1) ∧ (∀ p₁ ∈ P, ¬ 5 ∣ p₁ + 1) ∧ 64 ≤ m) ∧
      ((∀ x₀ ∈ ([3, 5]), x₀ ∈ P) ∧ List.Nodup ([3, 5]) ∧ (∀ y₀ ∈ ([z]), y₀ ∉ P) ∧ ∀ p₀ ∈ P, p₀ < 3 → p₀ ∈ ([3, 5])) := by
  have he_ge : 32 ≤ e := by omega
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (e := e) hz) E
  have h5m : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one ha
  have h5P := S2 5 (by norm_num) (by norm_num) (hnz (by omega)) h5m
  have h3P := S1 3 (by norm_num) (by norm_num) (hnz (by omega)) 5 h5P (by norm_num)
  have hzq : (7 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz7
  have hpow : (z : ℚ) ^ 32 ≤ (z : ℚ) ^ e := pow_le_pow_right₀ (by linarith) he_ge
  have hp32 : (0 : ℚ) < (z : ℚ) ^ 32 := by positivity
  have hpe : (0 : ℚ) < (z : ℚ) ^ e := by positivity
  refine ⟨⟨hz, by omega, hP, E, Nat.pos_of_ne_zero (by positivity), Nat.le_add_left _ _, ?_,
      fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hnz hcz) p hp hd,
      fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hnz hcz) p hp p' hp' hd hd',
      fun c hc hc2 hcz p hp => S6 c hc hc2 (hnz hcz) p hp,
      S4 5 (by norm_num) (by norm_num) (hnz (by omega)) h5m, hm⟩,
    ⟨fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp3 => ?_⟩⟩
  · push_cast
    rw [div_le_div_iff₀ hpe hp32]
    nlinarith [hpow]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  · rw [List.mem_singleton.mp hy]
    exact hzP
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

set_option maxHeartbeats 0 in
private theorem search_z23 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 23 ∉ P)
    (he0 : 0 < e) (he32 : e % 32 = 0) (ha : m % 4 = 2) (hm : 64 ≤ m)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p) :
    ∀ c ∈ ([7, 13, 103, 367, 733, 823, 4231, 8191, 8461] : List ℕ), c ∈ P := by
  obtain ⟨C, hSt⟩ := setup_search (by norm_num) (by decide) hP hzP he0 he32 ha hm E
  by_contra hnot
  refine sound C [[7, 13, 103, 367, 733, 823, 4231, 8191, 8461]] (fun R hR hRP => ?_) 100000
    [3, 5] [23] 3 _ _ _ _ rfl rfl rfl (by norm_num) (fun _ hv _ => hv) (fun _ hv => hv) (by decide +kernel) hSt
  rw [List.mem_singleton.mp hR] at hRP
  exact hnot hRP

set_option maxHeartbeats 0 in
private theorem search_z41 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (he0 : 0 < e) (he32 : e % 32 = 0) (ha : m % 4 = 2) (hm : 64 ≤ m)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p) :
    ∀ c ∈ ([7, 13, 127, 163, 1303] : List ℕ), c ∈ P := by
  obtain ⟨C, hSt⟩ := setup_search (by norm_num) (by decide) hP hzP he0 he32 ha hm E
  by_contra hnot
  refine sound C [[7, 13, 127, 163, 1303]] (fun R hR hRP => ?_) 100000
    [3, 5] [41] 3 _ _ _ _ rfl rfl rfl (by norm_num) (fun _ hv _ => hv) (fun _ hv => hv) (by decide +kernel) hSt
  rw [List.mem_singleton.mp hR] at hRP
  exact hnot hRP

set_option maxHeartbeats 0 in
private theorem search_z53 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (he0 : 0 < e) (he32 : e % 32 = 0) (ha : m % 4 = 2) (hm : 64 ≤ m)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p) :
    (∀ c ∈ ([7, 13, 127, 211, 421] : List ℕ), c ∈ P) ∧ (3301 ∈ P ∨ 3391 ∈ P) := by
  obtain ⟨C, hSt⟩ := setup_search (by norm_num) (by decide) hP hzP he0 he32 ha hm E
  by_contra hnot
  refine sound C [[7, 13, 127, 211, 421, 3391], [7, 13, 127, 211, 421, 3301]] (fun R hR hRP => ?_) 100000
    [3, 5] [53] 3 _ _ _ _ rfl rfl rfl (by norm_num) (fun _ hv _ => hv) (fun _ hv => hv) (by decide +kernel) hSt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl
  · exact hnot ⟨fun c hc => hRP c (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; tauto),
      Or.inr (hRP 3391 (by simp))⟩
  · exact hnot ⟨fun c hc => hRP c (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; tauto),
      Or.inl (hRP 3301 (by simp))⟩

set_option maxHeartbeats 0 in
private theorem search_z37 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 37 ∉ P)
    (he0 : 0 < e) (he32 : e % 32 = 0) (ha : m % 4 = 2) (hm : 64 ≤ m)
    (E : (2 ^ m + 1) * (1 + 37 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 37 ^ e * ∏ p ∈ P, p) : False := by
  obtain ⟨C, hSt⟩ := setup_search (by norm_num) (by decide) hP hzP he0 he32 ha hm E
  exact sound C [] (fun _ hR _ => absurd hR List.not_mem_nil) 100000
    [3, 5] [37] 3 _ _ _ _ rfl rfl rfl (by norm_num) (fun _ hv _ => hv) (fun _ hv => hv) (by decide +kernel) hSt

set_option maxHeartbeats 0 in
private theorem search_z61 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 61 ∉ P)
    (he0 : 0 < e) (he32 : e % 32 = 0) (ha : m % 4 = 2) (hm : 64 ≤ m)
    (E : (2 ^ m + 1) * (1 + 61 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 61 ^ e * ∏ p ∈ P, p) : False := by
  obtain ⟨C, hSt⟩ := setup_search (by norm_num) (by decide) hP hzP he0 he32 ha hm E
  exact sound C [] (fun _ hR _ => absurd hR List.not_mem_nil) 100000
    [3, 5] [61] 3 _ _ _ _ rfl rfl rfl (by norm_num) (fun _ hv _ => hv) (fun _ hv => hv) (by decide +kernel) hSt

set_option maxHeartbeats 0 in
private theorem search_z71 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 71 ∉ P)
    (he0 : 0 < e) (he32 : e % 32 = 0) (ha : m % 4 = 2) (hm : 64 ≤ m)
    (E : (2 ^ m + 1) * (1 + 71 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 71 ^ e * ∏ p ∈ P, p) : False := by
  obtain ⟨C, hSt⟩ := setup_search (by norm_num) (by decide) hP hzP he0 he32 ha hm E
  exact sound C [] (fun _ hR _ => absurd hR List.not_mem_nil) 100000
    [3, 5] [71] 3 _ _ _ _ rfl rfl rfl (by norm_num) (fun _ hv _ => hv) (fun _ hv => hv) (by decide +kernel) hSt

set_option maxHeartbeats 0 in
private theorem search_z79 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 79 ∉ P)
    (he0 : 0 < e) (he32 : e % 32 = 0) (ha : m % 4 = 2) (hm : 64 ≤ m)
    (E : (2 ^ m + 1) * (1 + 79 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 79 ^ e * ∏ p ∈ P, p) : False := by
  obtain ⟨C, hSt⟩ := setup_search (by norm_num) (by decide) hP hzP he0 he32 ha hm E
  exact sound C [] (fun _ hR _ => absurd hR List.not_mem_nil) 100000
    [3, 5] [79] 3 _ _ _ _ rfl rfl rfl (by norm_num) (fun _ hv _ => hv) (fun _ hv => hv) (by decide +kernel) hSt

set_option maxHeartbeats 0 in
private theorem search_z83 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 83 ∉ P)
    (he0 : 0 < e) (he32 : e % 32 = 0) (ha : m % 4 = 2) (hm : 64 ≤ m)
    (E : (2 ^ m + 1) * (1 + 83 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 83 ^ e * ∏ p ∈ P, p) : False := by
  obtain ⟨C, hSt⟩ := setup_search (by norm_num) (by decide) hP hzP he0 he32 ha hm E
  exact sound C [] (fun _ hR _ => absurd hR List.not_mem_nil) 100000
    [3, 5] [83] 3 _ _ _ _ rfl rfl rfl (by norm_num) (fun _ hv _ => hv) (fun _ hv => hv) (by decide +kernel) hSt

set_option maxHeartbeats 0 in
private theorem search_z97 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 97 ∉ P)
    (he0 : 0 < e) (he32 : e % 32 = 0) (ha : m % 4 = 2) (hm : 64 ≤ m)
    (E : (2 ^ m + 1) * (1 + 97 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 97 ^ e * ∏ p ∈ P, p) : False := by
  obtain ⟨C, hSt⟩ := setup_search (by norm_num) (by decide) hP hzP he0 he32 ha hm E
  exact sound C [] (fun _ hR _ => absurd hR List.not_mem_nil) 100000
    [3, 5] [97] 3 _ _ _ _ rfl rfl rfl (by norm_num) (fun _ hv _ => hv) (fun _ hv => hv) (by decide +kernel) hSt

set_option maxHeartbeats 0 in
private theorem search_z137 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 137 ∉ P)
    (he0 : 0 < e) (he32 : e % 32 = 0) (ha : m % 4 = 2) (hm : 64 ≤ m)
    (E : (2 ^ m + 1) * (1 + 137 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 137 ^ e * ∏ p ∈ P, p) : False := by
  obtain ⟨C, hSt⟩ := setup_search (by norm_num) (by decide) hP hzP he0 he32 ha hm E
  exact sound C [] (fun _ hR _ => absurd hR List.not_mem_nil) 100000
    [3, 5] [137] 3 _ _ _ _ rfl rfl rfl (by norm_num) (fun _ hv _ => hv) (fun _ hv => hv) (by decide +kernel) hSt

set_option maxHeartbeats 0 in
private theorem search_z139 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 139 ∉ P)
    (he0 : 0 < e) (he32 : e % 32 = 0) (ha : m % 4 = 2) (hm : 64 ≤ m)
    (E : (2 ^ m + 1) * (1 + 139 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 139 ^ e * ∏ p ∈ P, p) : False := by
  obtain ⟨C, hSt⟩ := setup_search (by norm_num) (by decide) hP hzP he0 he32 ha hm E
  exact sound C [] (fun _ hR _ => absurd hR List.not_mem_nil) 100000
    [3, 5] [139] 3 _ _ _ _ rfl rfl rfl (by norm_num) (fun _ hv _ => hv) (fun _ hv => hv) (by decide +kernel) hSt

set_option maxHeartbeats 0 in
private theorem search_z157 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 157 ∉ P)
    (he0 : 0 < e) (he32 : e % 32 = 0) (ha : m % 4 = 2) (hm : 64 ≤ m)
    (E : (2 ^ m + 1) * (1 + 157 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 157 ^ e * ∏ p ∈ P, p) : False := by
  obtain ⟨C, hSt⟩ := setup_search (by norm_num) (by decide) hP hzP he0 he32 ha hm E
  exact sound C [] (fun _ hR _ => absurd hR List.not_mem_nil) 100000
    [3, 5] [157] 3 _ _ _ _ rfl rfl rfl (by norm_num) (fun _ hv _ => hv) (fun _ hv => hv) (by decide +kernel) hSt

set_option maxHeartbeats 0 in
private theorem search_z173 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 173 ∉ P)
    (he0 : 0 < e) (he32 : e % 32 = 0) (ha : m % 4 = 2) (hm : 64 ≤ m)
    (E : (2 ^ m + 1) * (1 + 173 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 173 ^ e * ∏ p ∈ P, p) : False := by
  obtain ⟨C, hSt⟩ := setup_search (by norm_num) (by decide) hP hzP he0 he32 ha hm E
  exact sound C [] (fun _ hR _ => absurd hR List.not_mem_nil) 100000
    [3, 5] [173] 3 _ _ _ _ rfl rfl rfl (by norm_num) (fun _ hv _ => hv) (fun _ hv => hv) (by decide +kernel) hSt

set_option maxHeartbeats 0 in
private theorem search_z199 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 199 ∉ P)
    (he0 : 0 < e) (he32 : e % 32 = 0) (ha : m % 4 = 2) (hm : 64 ≤ m)
    (E : (2 ^ m + 1) * (1 + 199 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 199 ^ e * ∏ p ∈ P, p) : False := by
  obtain ⟨C, hSt⟩ := setup_search (by norm_num) (by decide) hP hzP he0 he32 ha hm E
  exact sound C [] (fun _ hR _ => absurd hR List.not_mem_nil) 100000
    [3, 5] [199] 3 _ _ _ _ rfl rfl rfl (by norm_num) (fun _ hv _ => hv) (fun _ hv => hv) (by decide +kernel) hSt

set_option maxHeartbeats 0 in
private theorem search_z229 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 229 ∉ P)
    (he0 : 0 < e) (he32 : e % 32 = 0) (ha : m % 4 = 2) (hm : 64 ≤ m)
    (E : (2 ^ m + 1) * (1 + 229 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 229 ^ e * ∏ p ∈ P, p) : False := by
  obtain ⟨C, hSt⟩ := setup_search (by norm_num) (by decide) hP hzP he0 he32 ha hm E
  exact sound C [] (fun _ hR _ => absurd hR List.not_mem_nil) 100000
    [3, 5] [229] 3 _ _ _ _ rfl rfl rfl (by norm_num) (fun _ hv _ => hv) (fun _ hv => hv) (by decide +kernel) hSt

set_option maxHeartbeats 0 in
private theorem search_z331 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 331 ∉ P)
    (he0 : 0 < e) (he32 : e % 32 = 0) (ha : m % 4 = 2) (hm : 64 ≤ m)
    (E : (2 ^ m + 1) * (1 + 331 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 331 ^ e * ∏ p ∈ P, p) : False := by
  obtain ⟨C, hSt⟩ := setup_search (by norm_num) (by decide) hP hzP he0 he32 ha hm E
  exact sound C [] (fun _ hR _ => absurd hR List.not_mem_nil) 100000
    [3, 5] [331] 3 _ _ _ _ rfl rfl rfl (by norm_num) (fun _ hv _ => hv) (fun _ hv => hv) (by decide +kernel) hSt

theorem search_sixteen {m z e : ℕ} {P : Finset ℕ}
    (_hz : z.Prime)
    (hz16 : z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ))
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : z ∉ P)
    (he0 : 0 < e) (he32 : e % 32 = 0) (ha : m % 4 = 2) (hm : 64 ≤ m)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p) :
    (z = 23 ∧ ∀ c ∈ ([7, 13, 103, 367, 733, 823, 4231, 8191, 8461] : List ℕ), c ∈ P) ∨
    (z = 41 ∧ ∀ c ∈ ([7, 13, 127, 163, 1303] : List ℕ), c ∈ P) ∨
    (z = 53 ∧ (∀ c ∈ ([7, 13, 127, 211, 421] : List ℕ), c ∈ P) ∧ (3301 ∈ P ∨ 3391 ∈ P)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz16
  rcases hz16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨rfl, search_z23 hP hzP he0 he32 ha hm E⟩
  · exact False.elim (search_z37 hP hzP he0 he32 ha hm E)
  · exact Or.inr (Or.inl ⟨rfl, search_z41 hP hzP he0 he32 ha hm E⟩)
  · exact Or.inr (Or.inr ⟨rfl, search_z53 hP hzP he0 he32 ha hm E⟩)
  · exact False.elim (search_z61 hP hzP he0 he32 ha hm E)
  · exact False.elim (search_z71 hP hzP he0 he32 ha hm E)
  · exact False.elim (search_z79 hP hzP he0 he32 ha hm E)
  · exact False.elim (search_z83 hP hzP he0 he32 ha hm E)
  · exact False.elim (search_z97 hP hzP he0 he32 ha hm E)
  · exact False.elim (search_z137 hP hzP he0 he32 ha hm E)
  · exact False.elim (search_z139 hP hzP he0 he32 ha hm E)
  · exact False.elim (search_z157 hP hzP he0 he32 ha hm E)
  · exact False.elim (search_z173 hP hzP he0 he32 ha hm E)
  · exact False.elim (search_z199 hP hzP he0 he32 ha hm E)
  · exact False.elim (search_z229 hP hzP he0 he32 ha hm E)
  · exact False.elim (search_z331 hP hzP he0 he32 ha hm E)

-- Section 4. Dyadic core-exponent upgrades and prime-donor congruences for z in {23, 41, 53}.

theorem donor_congruence {z e q k : ℕ} (he : 2 ^ k ∣ e) (hq : q.Prime) (odd : q ≠ 2)
    (div : q ∣ 1 + z ^ e) : 2 ^ (k + 1) ∣ q - 1 := by
  obtain ⟨j, rfl⟩ := he
  let : Fact q.Prime := ⟨hq⟩
  let x : ZMod q := (z : ZMod q) ^ j
  have hz := (ZMod.natCast_eq_zero_iff (1 + z ^ (2 ^ k * j)) q).mpr div
  push_cast at hz
  rw [mul_comm (2 ^ k) j, pow_mul] at hz
  have neg : x ^ (2 ^ k) = -1 := by
    change ((z : ZMod q) ^ j) ^ (2 ^ k) = -1
    linear_combination hz
  have nontriv : (-1 : ZMod q) ≠ 1 := by
    intro eq
    have zero : (2 : ZMod q) = 0 := by linear_combination -eq
    have hd2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast zero)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd2
    have := hq.two_le
    omega
  have nz : x ≠ 0 := by
    intro zero
    rw [zero, zero_pow (by positivity)] at neg
    exact one_ne_zero (neg_eq_zero.mp neg.symm)
  have top : x ^ (2 ^ (k + 1)) = 1 := by
    rw [pow_succ 2 k, pow_mul, neg]
    ring
  have ord := orderOf_eq_prime_pow (neg ▸ nontriv) top
  exact ord ▸ ZMod.orderOf_dvd_card_sub_one nz

set_option maxHeartbeats 4000000 in
theorem forced_dyadic {m z e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : m % 4 = 2) (he : 32 ∣ e)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p) :
    (z = 23 → 2048 ∣ e) ∧ (z = 41 → 65536 ∣ e) ∧ (z = 53 → 4096 ∣ e) := by
  let squareMod (b q k : ℕ) : ℕ := Nat.rec (b % q) (fun _ r => r ^ 2 % q) k
  have square_zero (b q : ℕ) : squareMod b q 0 = b % q := rfl
  have square_step (b q k : ℕ) : squareMod b q (k + 1) = (squareMod b q k) ^ 2 % q := rfl
  let closes (b p : ℕ) (l : List ℕ) : Bool :=
    (List.rec (motive := fun _ => ℕ → Bool)
      (fun u => decide (5 ∣ u + 1 ∨ (u ≠ 5 ∧ 3 ∣ u + 1)))
      (fun r _ next u => decide (r.Prime ∧ r ≠ 2 ∧ r ≠ b ∧ r ∣ u + 1) && next r) l) p
  have close_nil (b p : ℕ) : closes b p [] = decide (5 ∣ p + 1 ∨ (p ≠ 5 ∧ 3 ∣ p + 1)) := rfl
  have close_cons (b p r : ℕ) (l : List ℕ) : closes b p (r :: l) =
      (decide (r.Prime ∧ r ≠ 2 ∧ r ≠ b ∧ r ∣ p + 1) && closes b r l) := rfl
  let modPower (q f a ex : ℕ) : ℕ :=
    (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % q)
      (fun _ next x t => ((if t % 2 = 1 then x else 1) * next (x ^ 2 % q) (t / 2)) % q) f) a ex
  have power_zero (q a ex : ℕ) : modPower q 0 a ex = 1 % q := rfl
  have power_step (q f a ex : ℕ) : modPower q (f + 1) a ex =
      ((if ex % 2 = 1 then a else 1) * modPower q f (a ^ 2 % q) (ex / 2)) % q := rfl
  have squareMod_correct (b q k : ℕ) : squareMod b q k = b ^ (2 ^ k) % q := by
    induction k with
    | zero => simp [square_zero]
    | succ k ih => rw [square_step, ih, pow_succ 2 k, pow_mul, ← Nat.pow_mod]
  have signature_dvd {b q k : ℕ} (hq : 1 < q) (sig : squareMod b q k + 1 = q) :
      q ∣ b ^ (2 ^ k) + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, ← squareMod_correct, Nat.mod_eq_of_lt hq, sig, Nat.mod_self]
  have closes_sound {b : ℕ}
      (five : ∀ p ∈ P, ¬ 5 ∣ p + 1) (three : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
      (step : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ b → ∀ p ∈ P, r ∣ p + 1 → r ∈ P)
      (chain : List ℕ) {p : ℕ} (hp : p ∈ P) (hit : closes b p chain = true) : False := by
    induction chain generalizing p with
    | nil =>
      simp only [close_nil, decide_eq_true_eq] at hit
      rcases hit with h | ⟨ne, h⟩
      · exact five p hp h
      · exact ne (three p hp h)
    | cons r tail ih =>
      simp only [close_cons, Bool.and_eq_true, decide_eq_true_eq] at hit
      obtain ⟨⟨prime, ne2, neb, hd⟩, rest⟩ := hit
      exact ih (step r prime ne2 neb p hp hd) rest
  have exclude_of_prime {q k : ℕ} (hz : z.Prime) (hz7 : 7 ≤ z)
      (hq : 2 < q) (qz : q ≠ z) (qp : q.Prime) (sig : squareMod z q k + 1 = q)
      (chain : List ℕ) (hit : closes z q chain = true) :
      e % 2 ^ (k + 1) ≠ 2 ^ k := by
    intro cls
    have split : e = 2 ^ k * (2 * (e / 2 ^ (k + 1)) + 1) := by
      calc e = e % 2 ^ (k + 1) + 2 ^ (k + 1) * (e / 2 ^ (k + 1)) := (Nat.mod_add_div ..).symm
        _ = _ := by rw [cls, pow_succ]; ring
    have lift : z ^ (2 ^ k) + 1 ∣ 1 + z ^ e := by
      conv_rhs => rw [split, pow_mul, add_comm]
      simpa using (show Odd (2 * (e / 2 ^ (k + 1)) + 1) from ⟨_, rfl⟩).nat_add_dvd_pow_add_pow (z ^ (2 ^ k)) 1
    obtain ⟨S1, _, _, _, _, _, S7, _⟩ := facts hP (prime_dvd_prime_pow hz) E
    obtain ⟨_, _, five, three⟩ := setup5 hP hz hz7 E hm
    have off {r : ℕ} (hne : r ≠ z) : r ∉ ({z} : Finset ℕ) := by simpa using hne
    have mem := S7 q qp (by omega) (off qz) ((signature_dvd (by omega) sig).trans lift)
    exact closes_sound five three (fun r hr hn hne => S1 r hr hn (off hne)) chain mem hit
  have exclude_composite {k f : ℕ} (hz : z.Prime) (hz7 : 7 ≤ z)
      (hf : 1 < f) (odd : Odd f) (rem : f % 3 = 2) (fz : f % z ≠ 0) (f5 : f % 5 ≠ 0)
      (sig : squareMod z f k + 1 = f) : e % 2 ^ (k + 1) ≠ 2 ^ k := by
    obtain ⟨p, prime, dvd, res⟩ := exists_prime_mod3 f rem
    have p2 : p ≠ 2 := by
      rintro rfl
      have := Nat.odd_iff.mp odd
      omega
    have large : 2 < p := by
      have := prime.two_le
      omega
    have p5 : p ≠ 5 := by
      rintro rfl
      exact f5 (Nat.mod_eq_zero_of_dvd dvd)
    have pz : p ≠ z := by
      rintro rfl
      exact fz (Nat.mod_eq_zero_of_dvd dvd)
    have dh := dvd.trans (signature_dvd hf sig)
    have modp : (z ^ (2 ^ k) + 1) % p = 0 := Nat.mod_eq_zero_of_dvd dh
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p)] at modp
    have bound := Nat.mod_lt (z ^ (2 ^ k)) (by omega : 0 < p)
    have pos := Nat.le_of_dvd (by omega : 0 < z ^ (2 ^ k) % p + 1) (Nat.dvd_of_mod_eq_zero modp)
    have psig : squareMod z p k + 1 = p := by
      rw [squareMod_correct]
      omega
    apply exclude_of_prime hz hz7 large pz prime psig []
    simp only [close_nil, decide_eq_true_eq]
    exact Or.inr ⟨p5, by omega⟩
  have prime_in_factor_list {p : ℕ} (hp : p.Prime) (fs : List ℕ)
      (pr : ∀ r ∈ fs, Nat.Prime r) (dvd : p ∣ fs.prod) : p ∈ fs := by
    induction fs with
    | nil => simp [hp.not_dvd_one] at dvd
    | cons x xs ih =>
      rw [List.prod_cons] at dvd
      rcases hp.dvd_mul.mp dvd with h | h
      · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (pr x (by simp))).mp h))
      · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => pr r (by simp [hr])) h))
  have modPower_correct (q : ℕ) : ∀ f a ex : ℕ, ex < 2 ^ f → modPower q f a ex = a ^ ex % q := by
    intro f
    induction f with
    | zero =>
      intro a ex he'
      have : ex = 0 := by simpa using he'
      subst ex
      simp [power_zero]
    | succ f ih =>
      intro a ex he'
      rw [pow_succ] at he'
      rw [power_step, ih _ _ (by omega), ← Nat.pow_mod, Nat.mul_mod_mod, ← pow_mul]
      split_ifs with h
      · rw [← pow_succ' a, show 2 * (ex / 2) + 1 = ex by omega]
      · rw [one_mul, show 2 * (ex / 2) = ex by omega]
  have lucas_check {p a f : ℕ} (hp : 1 < p) (fuel : p < 2 ^ f)
      (fs : List ℕ) (pr : ∀ r ∈ fs, Nat.Prime r) (prod : fs.prod = p - 1)
      (one : modPower p f a (p - 1) = 1)
      (proper : ∀ r ∈ fs, modPower p f a ((p - 1) / r) ≠ 1) : p.Prime := by
    let : NeZero p := ⟨by omega⟩
    let : Fact (1 < p) := ⟨hp⟩
    apply lucas_primality p (a : ZMod p)
    · apply ZMod.val_injective
      rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one, ← modPower_correct p f a (p - 1) (by omega)]
      exact one
    · intro r hr hd eq
      have mem := prime_in_factor_list hr fs pr (prod ▸ hd)
      have v := congrArg ZMod.val eq
      rw [← Nat.cast_pow, ZMod.val_natCast, ← modPower_correct p f a _ (by
        have := Nat.div_le_self (p - 1) r; omega)] at v
      exact proper r mem (by simpa [ZMod.val_one, Nat.mod_eq_of_lt hp] using v)
  have lift_power {k : ℕ} (div : 2 ^ k ∣ e) (exc : e % 2 ^ (k + 1) ≠ 2 ^ k) : 2 ^ (k + 1) ∣ e := by
    obtain ⟨u, rfl⟩ := div
    rw [pow_succ] at exc ⊢
    rw [Nat.mul_mod_mul_left] at exc
    have even : 2 ∣ u := by
      by_contra bad
      have rem : u % 2 = 1 := by omega
      simp [rem] at exc
    exact Nat.mul_dvd_mul_left _ even
  have prime_2 : Nat.Prime 2 := by norm_num
  have prime_3 : Nat.Prime 3 := by norm_num
  have prime_5 : Nat.Prime 5 := by norm_num
  have prime_7 : Nat.Prime 7 := by norm_num
  have prime_11 : Nat.Prime 11 := by norm_num
  have prime_23 : Nat.Prime 23 := by norm_num
  have prime_31 : Nat.Prime 31 := by norm_num
  have prime_37 : Nat.Prime 37 := by norm_num
  have prime_41 : Nat.Prime 41 := by norm_num
  have prime_43 : Nat.Prime 43 := by norm_num
  have prime_53 : Nat.Prime 53 := by norm_num
  have prime_137 : Nat.Prime 137 := by norm_num
  have prime_181 : Nat.Prime 181 := by norm_num
  have prime_307 : Nat.Prime 307 := by norm_num
  have prime_647 : Nat.Prime 647 := by norm_num
  have prime_1229 : Nat.Prime 1229 := by norm_num
  have prime_1451 : Nat.Prime 1451 := by norm_num
  have prime_1619 : Nat.Prime 1619 := by norm_num
  have prime_2383 : Nat.Prime 2383 := by norm_num
  have prime_4013 : Nat.Prime 4013 := by norm_num
  have prime_12289 : Nat.Prime 12289 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have prime_36871 : Nat.Prime 36871 := by
      apply lucas_check (p := 36871) (a := 15) (f := 16) (by decide) (by decide) [2, 3, 5, 1229]
      · simp [prime_2, prime_3, prime_5, prime_1229]
      · decide
      · dsimp only [modPower]; decide +kernel
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> dsimp only [modPower] <;> decide +kernel
    have prime_811163 : Nat.Prime 811163 := by
      apply lucas_check (p := 811163) (a := 2) (f := 20) (by decide) (by decide) [2, 11, 36871]
      · simp [prime_2, prime_11, prime_36871]
      · decide
      · dsimp only [modPower]; decide +kernel
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> dsimp only [modPower] <;> decide +kernel
    have prime_2710207 : Nat.Prime 2710207 := by
      apply lucas_check (p := 2710207) (a := 3) (f := 22) (by decide) (by decide) [2, 3, 3, 3, 31, 1619]
      · simp [prime_2, prime_3, prime_31, prime_1619]
      · decide
      · dsimp only [modPower]; decide +kernel
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [modPower] <;> decide +kernel
    have prime_16261243 : Nat.Prime 16261243 := by
      apply lucas_check (p := 16261243) (a := 2) (f := 24) (by decide) (by decide) [2, 3, 2710207]
      · simp [prime_2, prime_3, prime_2710207]
      · decide
      · dsimp only [modPower]; decide +kernel
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> dsimp only [modPower] <;> decide +kernel
    have prime_1260241990896941895937 : Nat.Prime 1260241990896941895937 := by
      apply lucas_check (p := 1260241990896941895937) (a := 5) (f := 71) (by decide) (by decide)
        [2, 2, 2, 2, 2, 2, 2, 2, 3, 31, 4013, 811163, 16261243]
      · simp [prime_2, prime_3, prime_31, prime_4013, prime_811163, prime_16261243]
      · decide
      · dsimp only [modPower]; decide +kernel
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp only [modPower] <;> decide +kernel
    have d5 : 2 ^ 5 ∣ e := he
    have d6 := lift_power d5 (exclude_composite (f := 257) prime_23 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel))
    have d7 := lift_power d6 (exclude_of_prime (q := 1260241990896941895937) prime_23 (by decide)
      (by decide) (by decide) prime_1260241990896941895937 (by dsimp only [squareMod]; decide +kernel)
      [307, 11] (by simp [close_nil, close_cons, prime_307, prime_11]))
    have d8 := lift_power d7 (exclude_composite (f := 179130288069377) prime_23 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel))
    have d9 := lift_power d8 (exclude_composite (f := 60982384663752733499877167536356353) prime_23 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel))
    have d10 := lift_power d9 (exclude_composite (f := 19927944770561) prime_23 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel))
    exact lift_power d10 (exclude_composite (f := 333174736076801) prime_23 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel))
  · rintro rfl
    have prime_218416129 : Nat.Prime 218416129 := by
      apply lucas_check (p := 218416129) (a := 19) (f := 28) (by decide) (by decide)
        [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 7, 1451]
      · simp [prime_2, prime_3, prime_7, prime_1451]
      · decide
      · dsimp only [modPower]; decide +kernel
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp only [modPower] <;> decide +kernel
    have prime_3391489 : Nat.Prime 3391489 := by
      apply lucas_check (p := 3391489) (a := 7) (f := 22) (by decide) (by decide)
        [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 23]
      · simp [prime_2, prime_3, prime_23]
      · decide
      · dsimp only [modPower]; decide +kernel
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp only [modPower] <;> decide +kernel
    have d5 : 2 ^ 5 ∣ e := he
    have d6 := lift_power d5 (exclude_composite (f := 31468795771145892353) prime_41 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel))
    have d7 := lift_power d6 (exclude_composite (f := 93040814849) prime_41 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel))
    have d8 := lift_power d7 (exclude_composite (f := 257) prime_41 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel))
    have d9 := lift_power d8 (exclude_composite (f := 59393) prime_41 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel))
    have d10 := lift_power d9 (exclude_of_prime (q := 218416129) prime_41 (by decide)
      (by decide) (by decide) prime_218416129 (by dsimp only [squareMod]; decide +kernel)
      [] (by dsimp only [closes]; decide))
    have d11 := lift_power d10 (exclude_composite (f := 133121) prime_41 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel))
    have d12 := lift_power d11 (exclude_of_prime (q := 12289) prime_41 (by decide)
      (by decide) (by decide) prime_12289 (by dsimp only [squareMod]; decide +kernel)
      [] (by dsimp only [closes]; decide))
    have d13 := lift_power d12 (exclude_of_prime (q := 3391489) prime_41 (by decide)
      (by decide) (by decide) prime_3391489 (by dsimp only [squareMod]; decide +kernel)
      [] (by dsimp only [closes]; decide))
    have d14 := lift_power d13 (exclude_composite (f := 30668259329) prime_41 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel))
    have d15 := lift_power d14 (exclude_composite (f := 110135738369) prime_41 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel))
    exact lift_power d15 (exclude_composite (f := 65537) prime_41 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel))
  · rintro rfl
    have prime_652943 : Nat.Prime 652943 := by
      apply lucas_check (p := 652943) (a := 5) (f := 20) (by decide) (by decide) [2, 137, 2383]
      · simp [prime_2, prime_137, prime_2383]
      · decide
      · dsimp only [modPower]; decide +kernel
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> dsimp only [modPower] <;> decide +kernel
    have prime_8745518543 : Nat.Prime 8745518543 := by
      apply lucas_check (p := 8745518543) (a := 5) (f := 34) (by decide) (by decide) [2, 37, 181, 652943]
      · simp [prime_2, prime_37, prime_181, prime_652943]
      · decide
      · dsimp only [modPower]; decide +kernel
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> dsimp only [modPower] <;> decide +kernel
    have prime_268662329640961 : Nat.Prime 268662329640961 := by
      apply lucas_check (p := 268662329640961) (a := 23) (f := 48) (by decide) (by decide)
        [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 8745518543]
      · simp [prime_2, prime_3, prime_5, prime_8745518543]
      · decide
      · dsimp only [modPower]; decide +kernel
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp only [modPower] <;> decide +kernel
    have prime_194101 : Nat.Prime 194101 := by
      apply lucas_check (p := 194101) (a := 2) (f := 18) (by decide) (by decide) [2, 2, 3, 5, 5, 647]
      · simp [prime_2, prime_3, prime_5, prime_647]
      · decide
      · dsimp only [modPower]; decide +kernel
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [modPower] <;> decide +kernel
    have d5 : 2 ^ 5 ∣ e := he
    have d6 := lift_power d5 (exclude_composite (f := 3283525959862263846587393) prime_53 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel))
    have d7 := lift_power d6 (exclude_composite (f := 10775964591637121) prime_53 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel))
    have d8 := lift_power d7 (exclude_composite (f := 257) prime_53 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel))
    have d9 := lift_power d8 (exclude_composite (f := 36353) prime_53 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel))
    have d10 := lift_power d9 (exclude_composite (f := 25601) prime_53 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel))
    have d11 := lift_power d10 (exclude_of_prime (q := 268662329640961) prime_53 (by decide)
      (by decide) (by decide) prime_268662329640961 (by dsimp only [squareMod]; decide +kernel)
      [194101, 43, 11] (by simp [close_nil, close_cons, prime_194101, prime_43, prime_11]))
    exact lift_power d11 (exclude_composite (f := 25995071489) prime_53 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel))

-- Section 5. Saturation consequences for Q and V, and main reduction theorem.

theorem saturation_props {t z e V : ℕ} {Q : Finset ℕ}
    (ht : 1 < t)
    (htp : ∀ r : ℕ, r.Prime → r ∣ t → 283 ≤ r)
    (hz : z.Prime) (hz23 : 23 ≤ z)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ z ∧ q ∉ ({3, 5} : Finset ℕ))
    (h13Q : 13 ∈ Q)
    (hV : 4 ^ t + 1 = 5 * V) (hzV : ¬ z ∣ V)
    (hP : ∀ p ∈ insert 3 (insert 5 Q), p.Prime ∧ p ≠ 2)
    (hm4 : (2 * t) % 4 = 2)
    (E : (2 ^ (2 * t) + 1) * (1 + z ^ e) * ∏ p ∈ insert 3 (insert 5 Q), (p + 1) =
      2 ^ (2 * t + 1) * z ^ e * ∏ p ∈ insert 3 (insert 5 Q), p) :
    (∀ q ∈ Q, q % 3 = 1 ∧ q % 5 ≠ 4 ∧ (q ≠ 13 → q % 7 ≠ 6)) ∧
    ¬ 3 ∣ V ∧ ¬ 5 ∣ V ∧ ¬ 7 ∣ V ∧
    (∀ p : ℕ, p.Prime → p ∣ V → p ∈ Q ∧ 1133 ≤ p ∧ ∀ q ∈ Q, ¬ p ∣ q + 1) := by
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨_, S2, S3, S4, S5, _, _, _⟩ := facts hP (prime_dvd_prime_pow (e := e) hz) E
  obtain ⟨_, _, hno5, honly3⟩ := setup5 hP hz (by omega) E hm4
  have hsubQ : ∀ q ∈ Q, q ∈ insert 3 (insert 5 Q) := fun q hq =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq)
  have h13P : 13 ∈ insert 3 (insert 5 Q) := hsubQ 13 h13Q
  have h2m_eq : 2 ^ (2 * t) + 1 = 5 * V := by
    rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
    exact hV
  have hn3V : ¬ 3 ∣ V := by
    rintro ⟨k, rfl⟩
    have hmod : (4 ^ t + 1) % 3 = 2 := by
      rw [Nat.add_mod, Nat.pow_mod]
      norm_num
    omega
  have hn5V : ¬ 5 ∣ V := by
    rintro ⟨k, rfl⟩
    have hsq : 5 * 5 ∣ 2 ^ (2 * t) + 1 := ⟨k, by rw [h2m_eq]; ring⟩
    exact S5 5 (by norm_num) (by decide) (hnz (by omega)) hsq
  have hn7V : ¬ 7 ∣ V := by
    intro h7V
    have h7m : 7 ∣ 2 ^ (2 * t) + 1 := h2m_eq ▸ dvd_mul_of_dvd_right h7V 5
    exact S4 7 (by norm_num) (by decide) (hnz (by omega)) h7m 13 h13P (by decide)
  refine ⟨?_, hn3V, hn5V, hn7V, ?_⟩
  · intro q hq
    obtain ⟨hqp, _, _, hq35⟩ := hQ q hq
    have hq3 : q ≠ 3 := fun h => hq35 (by simp [h])
    have hq5 : q ≠ 5 := fun h => hq35 (by simp [h])
    have hqP := hsubQ q hq
    refine ⟨?_, ?_, ?_⟩
    · have h0 : q % 3 ≠ 0 := by
        intro h0
        exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      have h2 : q % 3 ≠ 2 := by
        intro h2
        exact hq5 (honly3 q hqP ⟨(q + 1) / 3, by omega⟩)
      omega
    · intro h4
      exact hno5 q hqP ⟨(q + 1) / 5, by omega⟩
    · intro hne13 h6
      exact hne13 (S3 7 (by norm_num) (by decide) (hnz (by omega)) q hqP 13 h13P
        ⟨(q + 1) / 7, by omega⟩ (by decide))
  · intro p hp hpV
    have hp2 : p ≠ 2 := by
      rintro rfl
      have hmod : (4 ^ t + 1) % 2 = 1 := by
        rw [show t = (t - 1) + 1 by omega, pow_succ]
        omega
      obtain ⟨k, rfl⟩ := hpV
      omega
    have hp3 : p ≠ 3 := fun h => hn3V (h ▸ hpV)
    have hp5 : p ≠ 5 := fun h => hn5V (h ▸ hpV)
    have hpz : p ≠ z := fun h => hzV (h ▸ hpV)
    have hpm : p ∣ 2 ^ (2 * t) + 1 := h2m_eq ▸ dvd_mul_of_dvd_right hpV 5
    have hpP : p ∈ insert 3 (insert 5 Q) := S2 p hp hp2 (hnz hpz) hpm
    have hpQ : p ∈ Q := by
      rcases Finset.mem_insert.mp hpP with rfl | hpP
      · exact absurd rfl hp3
      · rcases Finset.mem_insert.mp hpP with rfl | hpQ
        · exact absurd rfl hp5
        · exact hpQ
    have hge : 1133 ≤ p := prime_dvd_V_ge ht htp hp hp2 hp3 hp5 (hV ▸ dvd_mul_of_dvd_right hpV 5)
    exact ⟨hpQ, hge, fun q hq => S4 p hp hp2 (hnz hpz) hpm q (hsubQ q hq)⟩

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R2.H1 := by
  rintro ⟨B1, hB1⟩ ⟨B2, hB2⟩ ⟨B3, hB3⟩
  refine ⟨max B1 (max B2 B3), ?_⟩
  intro t z e V Q ht ho ht3 hz hl he0 he32 h20 h28 hQ hV hzV hbal
  have hz16 := z_in_sixteen hz hl
  obtain ⟨hz7, -⟩ := z_bounds hz16
  obtain ⟨hP, hzP, hQP, hm4, E⟩ := reconstruct_balance ht ho hz7 hQ hV hbal
  have ht_primes : ∀ p : ℕ, p.Prime → p ∣ t → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3) :=
    fun p hp hpt => prime_dvd_t_props ho ht3 h20 h28 hP hz hl E hm4 hp hpt
  have ht283 : 283 ≤ t := by
    have hmf := ht_primes t.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd t)
    exact hmf.1.trans (Nat.minFac_le (by omega))
  have hm64 : 64 ≤ 2 * t := by omega
  have hdy := forced_dyadic hP hm4 (Nat.dvd_of_mod_eq_zero he32) E
  have hcores := search_sixteen hz hz16 hP hzP he0 he32 hm4 hm64 E
  rcases hcores with ⟨rfl, hc23⟩ | ⟨rfl, hc41⟩ | ⟨rfl, hc53, hor53⟩
  · have hsub : ({7, 13, 103, 367, 733, 823, 4231, 8191, 8461} : Finset ℕ) ⊆ Q := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hQP _ (hc23 _ (by simp)) (by decide) (by decide)
    have h13Q : 13 ∈ Q := hsub (by simp)
    obtain ⟨hqmod, hn3V, hn5V, hn7V, hVp⟩ :=
      saturation_props ht (fun r hr hrd => (ht_primes r hr hrd).1) hz (by decide)
        hQ h13Q hV hzV hP hm4 E
    have he2048 : 2048 ∣ e := hdy.1 rfl
    have hcong : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + 23 ^ e → 4096 ∣ q - 1 :=
      fun q hq hq2 hqd => donor_congruence (k := 11) he2048 hq hq2 hqd
    exact (hB1 t e V Q ht283 ho ht_primes he0 he2048 hcong hQ hsub hqmod hV hzV
      hn3V hn5V hn7V hVp hbal).trans (le_max_left B1 _)
  · have hsub : ({7, 13, 127, 163, 1303} : Finset ℕ) ⊆ Q := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;>
        exact hQP _ (hc41 _ (by simp)) (by decide) (by decide)
    have h13Q : 13 ∈ Q := hsub (by simp)
    obtain ⟨hqmod, hn3V, hn5V, hn7V, hVp⟩ :=
      saturation_props ht (fun r hr hrd => (ht_primes r hr hrd).1) hz (by decide)
        hQ h13Q hV hzV hP hm4 E
    have he65536 : 65536 ∣ e := hdy.2.1 rfl
    have hcong : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + 41 ^ e → 131072 ∣ q - 1 :=
      fun q hq hq2 hqd => donor_congruence (k := 16) he65536 hq hq2 hqd
    exact (hB2 t e V Q ht283 ho ht_primes he0 he65536 hcong hQ hsub hqmod hV hzV
      hn3V hn5V hn7V hVp hbal).trans ((le_max_left B2 B3).trans (le_max_right B1 _))
  · have hsub : ({7, 13, 127, 211, 421} : Finset ℕ) ⊆ Q := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;>
        exact hQP _ (hc53 _ (by simp)) (by decide) (by decide)
    have horQ : 3301 ∈ Q ∨ 3391 ∈ Q := by
      rcases hor53 with h3301 | h3391
      · exact Or.inl (hQP 3301 h3301 (by decide) (by decide))
      · exact Or.inr (hQP 3391 h3391 (by decide) (by decide))
    have h13Q : 13 ∈ Q := hsub (by simp)
    obtain ⟨hqmod, hn3V, hn5V, hn7V, hVp⟩ :=
      saturation_props ht (fun r hr hrd => (ht_primes r hr hrd).1) hz (by decide)
        hQ h13Q hV hzV hP hm4 E
    have he4096 : 4096 ∣ e := hdy.2.2 rfl
    have hcong : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + 53 ^ e → 8192 ∣ q - 1 :=
      fun q hq hq2 hqd => donor_congruence (k := 12) he4096 hq hq2 hqd
    exact (hB3 t e V Q ht283 ho ht_primes he0 he4096 hcong hQ hsub horQ hqmod hV hzV
      hn3V hn5V hn7V hVp hbal).trans ((le_max_right B2 B3).trans (le_max_right B1 _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R2_H1_R1
