import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R3.H3.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R3.H3
--
-- Substantive reduction of the e = 19 (unique repeated odd prime 3) leaf using ternary pool
-- allocation across ALL three 2-adic regimes of a = padicValNat 2 n:
--   1. From the closed 10-prime forced block F = {5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917},
--      the residual odd simple primes P = S \ F satisfy
--        (2^a + 1) * 2^23 * prod (p + 1) = 2^(a + 1) * 3^14 * prod p,
--      with 17 in P (forcing ternary cost >= 2 in its pool, and weight <= 9034497/8388608
--      outside 17) and a >= 22.
--   2. The excluded residues {2, 8, 16, 32, 64} force v2(a) in {0, 2} or v2(a) >= 7.
--   3. Odd a (v2(a) = 0): {5, 7, 9} excluded => 5, 7, 9 do not divide a. After dividing by 3
--      (budget 13) or 9 (budget 12 if 3 | a), every factor (2^p + 1)/3 or (2^(2p) - 2^p + 1)/3
--      has ternary cost >= 6, and any over-dyadic cyclotomic factor Phi(2^p; q, k) has cost >= 2.
--      Thus a = 3*m with composite m, and any odd a with 3 not dividing a that is neither p^k
--      nor p*q, gives cost >= 6 + 6 + 2 = 14 > 13, contradiction.
--   4. a = 4*m with m odd (v2(a) = 2): {12, 20, 28} excluded => all prime factors of m are >= 11.
--      Since 17 = 2^4 + 1 | 2^(4m) + 1, stripping 17 leaves budget 12 and weight <= 9034497/8388608.
--      Any m not of the form p^k or p*q splits (2^(4m)+1)/17 = V * W * T with V ~ (17/16)*2^dV
--      (cost >= 2), W > 2^dW (cost >= 7), T ~ (256/289)*2^dT (cost >= 5), total >= 14 > 12.
--   5. a = 2^t * m with t >= 7 and m odd: any m not of the form 1, p^k, or p*q splits
--      2^a + 1 = U * V * W * T with U, V, W over-dyadic. At least two of {U, V, W} miss 17
--      (cost >= 7 each) while the pool containing 17 has cost >= 2, total >= 16 > 14.
--
-- Allocation and cyclotomic splitting build on the methods of R3.H2.R1 and R3.H2.R1.H3.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3_H3_R2

open Finset

-- H1: odd 2-adic valuation a, restricted to p^k (p >= 11), 3*p (p >= 11), or p*q (p, q >= 11 distinct).
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    (∀ d ∈ ({2, 5, 6, 7, 8, 9, 15, 16, 17, 21, 10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n) →
    (47 ∣ n ∨ 53 ∣ n ∨ 71 ∣ n) →
    Odd (padicValNat 2 n) →
    ((∃ p k : ℕ, p.Prime ∧ 11 ≤ p ∧ 1 ≤ k ∧ padicValNat 2 n = p ^ k) ∨
     (∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ padicValNat 2 n = 3 * p) ∨
     (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 11 ≤ p ∧ 11 ≤ q ∧ p ≠ q ∧ padicValNat 2 n = p * q)) →
    padicValNat 2 n ≤ A

-- H2: 2-adic valuation a = 4*m with m odd, restricted to p^k or p*q with prime factors >= 11.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    (∀ d ∈ ({2, 5, 6, 7, 8, 9, 15, 16, 17, 21, 10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n) →
    (47 ∣ n ∨ 53 ∣ n ∨ 71 ∣ n) →
    (∃ m : ℕ, Odd m ∧ padicValNat 2 n = 4 * m ∧
      ((∃ p k : ℕ, p.Prime ∧ 11 ≤ p ∧ 1 ≤ k ∧ m = p ^ k) ∨
       (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 11 ≤ p ∧ 11 ≤ q ∧ p ≠ q ∧ m = p * q))) →
    padicValNat 2 n ≤ A

-- H3: 2-adic valuation a = 2^t * m with t >= 7 and odd m in {1, p^k, p*q}.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    (∀ d ∈ ({2, 5, 6, 7, 8, 9, 15, 16, 17, 21, 10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n) →
    (47 ∣ n ∨ 53 ∣ n ∨ 71 ∣ n) →
    (∃ t m : ℕ, 7 ≤ t ∧ Odd m ∧ padicValNat 2 n = 2 ^ t * m ∧
      (m = 1 ∨ (∃ p k : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ k ∧ m = p ^ k) ∨
       (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ m = p * q))) →
    padicValNat 2 n ≤ A

-- Section 1. Pool allocation and weight helpers.

section

private lemma allocate_powers {U V b e : ℕ} (E : U * V = 2 ^ b * 3 ^ e) :
    ∃ i j i' j' : ℕ, U = 2 ^ i * 3 ^ j ∧ V = 2 ^ i' * 3 ^ j' ∧ i + i' = b ∧ j + j' = e := by
  have divides : U ∣ 2 ^ b * 3 ^ e := E ▸ dvd_mul_right U V
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul divides
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hv
  have ib : i + (b - i) = b := by omega
  have je : j + (e - j) = e := by omega
  refine ⟨i, j, b - i, e - j, rfl, ?_, ib, je⟩
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ i * 3 ^ j)
  calc (2 ^ i * 3 ^ j) * V = 2 ^ b * 3 ^ e := E
    _ = (2 ^ i * 3 ^ j) * (2 ^ (b - i) * 3 ^ (e - j)) := by
      conv_lhs => rw [← ib, ← je, pow_add, pow_add]
      ring

private lemma allocation {P : Finset ℕ} {U V b e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : U * V * (∏ p ∈ P, (p + 1)) = 2 ^ b * 3 ^ e * (∏ p ∈ P, p)) :
    ∃ X ⊆ P, ∃ i j i' j' : ℕ,
      U * (∏ p ∈ X, (p + 1)) = 2 ^ i * 3 ^ j * (∏ p ∈ X, p) ∧
      V * (∏ p ∈ P \ X, (p + 1)) = 2 ^ i' * 3 ^ j' * (∏ p ∈ P \ X, p) ∧
      i + i' = b ∧ j + j' = e := by
  induction P using Finset.induction_on_max generalizing U V with
  | empty =>
    obtain ⟨i, j, i', j', hU, hV, hb, he⟩ := allocate_powers (by simpa using E)
    exact ⟨∅, by simp, i, j, i', j', by simpa using hU, by simpa using hV, hb, he⟩
  | insert p S hlt ih =>
    have hps : p ∉ S := fun h => (lt_irrefl p) (hlt p h)
    have hp := (hP p (Finset.mem_insert_self ..)).1
    have po := Nat.odd_iff.mp (hp.odd_of_ne_two (hP p (Finset.mem_insert_self ..)).2.1)
    have hs : ∀ t ∈ S, t.Prime ∧ t ≠ 2 ∧ t ≠ 3 := fun t ht => hP t (Finset.mem_insert_of_mem ht)
    simp only [Finset.prod_insert hps] at E
    have rest : ¬ p ∣ ∏ t ∈ S, (t + 1) := by
      intro hd
      obtain ⟨t, ht, htd⟩ := hp.prime.exists_mem_finset_dvd hd
      have htlt := hlt t ht
      have to_ := Nat.odd_iff.mp ((hs t ht).1.odd_of_ne_two (hs t ht).2.1)
      have tle := Nat.le_of_dvd (Nat.succ_pos t) htd
      omega
    have not_next : ¬ p ∣ p + 1 :=
      fun H => hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp H))
    have hd : p ∣ U * V * ((p + 1) * ∏ t ∈ S, (t + 1)) := by
      rw [E]; exact (dvd_mul_right p _).mul_left _
    have left_or_right := hp.dvd_mul.mp ((hp.dvd_mul.mp hd).resolve_right
      (fun H => (hp.dvd_mul.mp H).elim not_next rest))
    have reduce {A B : ℕ}
        (H : (p * A) * B * ((p + 1) * ∏ t ∈ S, (t + 1)) = 2 ^ b * 3 ^ e * (p * ∏ t ∈ S, t)) :
        (A * (p + 1)) * B * (∏ t ∈ S, (t + 1)) = 2 ^ b * 3 ^ e * (∏ t ∈ S, t) := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      simpa only [mul_assoc, mul_comm, mul_left_comm] using H
    rcases left_or_right with ⟨u, rfl⟩ | ⟨v, rfl⟩
    · obtain ⟨X, hX, i, j, i', j', hU, hV, hb, he⟩ := ih hs (reduce E)
      have hpx : p ∉ X := fun H => hps (hX H)
      have comp : insert p S \ insert p X = S \ X := by
        ext t; simp only [Finset.mem_sdiff, Finset.mem_insert]
        by_cases eq : t = p
        · subst t; simp [hps]
        · simp [eq]
      refine ⟨insert p X, Finset.insert_subset_insert p hX, i, j, i', j', ?_, ?_, hb, he⟩
      · simp only [Finset.prod_insert hpx]
        simpa only [mul_assoc, mul_comm, mul_left_comm] using congrArg (p * ·) hU
      · simpa only [comp] using hV
    · have swapped : (p * v) * U * ((p + 1) * ∏ t ∈ S, (t + 1)) =
          2 ^ b * 3 ^ e * (p * ∏ t ∈ S, t) := by
        simpa only [mul_assoc, mul_comm, mul_left_comm] using E
      have back : U * (v * (p + 1)) * (∏ t ∈ S, (t + 1)) = 2 ^ b * 3 ^ e * (∏ t ∈ S, t) := by
        simpa only [mul_assoc, mul_comm, mul_left_comm] using reduce swapped
      obtain ⟨X, hX, i, j, i', j', hU, hV, hb, he⟩ := ih hs back
      have hpx : p ∉ X := fun H => hps (hX H)
      have hpc : p ∉ S \ X := fun H => hps (Finset.mem_sdiff.mp H).1
      refine ⟨X, hX.trans (Finset.subset_insert _ _), i, j, i', j', hU, ?_, hb, he⟩
      rw [Finset.insert_sdiff_of_notMem _ hpx]
      simp only [Finset.prod_insert hpc]
      simpa only [mul_assoc, mul_comm, mul_left_comm] using congrArg (p * ·) hV

private theorem weight_one_le {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) :
    1 ≤ ∏ p ∈ P, ((p : ℚ) + 1) / p := by
  apply Finset.one_le_prod
  intro p hp
  apply (le_div_iff₀ (by exact_mod_cast (pr p hp).pos)).2
  linarith

private theorem weight_le_of_subset {P Q : Finset ℕ} (sub : P ⊆ Q)
    (pr : ∀ p ∈ Q, p.Prime) :
    (∏ p ∈ P, ((p : ℚ) + 1) / p) ≤ ∏ p ∈ Q, ((p : ℚ) + 1) / p := by
  have sd := weight_one_le (P := Q \ P) (fun p hp => pr p (Finset.sdiff_subset hp))
  have hp := weight_one_le (P := P) (fun p hp => pr p (sub hp))
  have split : (∏ p ∈ Q, ((p : ℚ) + 1) / p) =
      (∏ p ∈ Q \ P, ((p : ℚ) + 1) / p) * (∏ p ∈ P, ((p : ℚ) + 1) / p) :=
    (Finset.prod_sdiff sub).symm
  rw [split]
  nlinarith

private theorem weight_of_balance {P : Finset ℕ} {D h c : ℕ}
    (pr : ∀ p ∈ P, p.Prime) (dpos : 0 < D)
    (bal : D * (∏ p ∈ P, (p + 1)) = 2 ^ h * 3 ^ c * (∏ p ∈ P, p)) :
    (∏ p ∈ P, ((p : ℚ) + 1) / p) = ((2 ^ h * 3 ^ c : ℕ) : ℚ) / D := by
  have pp : 0 < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (pr p hp).pos
  have bp : (D : ℚ) * (∏ p ∈ P, ((p : ℚ) + 1)) =
      ((2 ^ h * 3 ^ c : ℕ) : ℚ) * (∏ p ∈ P, (p : ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using
      congrArg (fun x : ℕ => (x : ℚ)) bal
  rw [Finset.prod_div_distrib, div_eq_div_iff (ne_of_gt pp) (by exact_mod_cast dpos.ne')]
  linarith

private theorem cost_ge_two_of_mem_17 {Q : Finset ℕ} {D h c : ℕ}
    (pr : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) (h17 : 17 ∈ Q)
    (bal : D * (∏ p ∈ Q, (p + 1)) = 2 ^ h * 3 ^ c * (∏ p ∈ Q, p)) : 2 ≤ c := by
  have h18 : 18 ∣ ∏ p ∈ Q, (p + 1) := Finset.dvd_prod_of_mem (fun p => p + 1) h17
  have h9 : 3 ^ 2 ∣ 3 ^ c * (2 ^ h * ∏ p ∈ Q, p) := by
    have h9' : 3 ^ 2 ∣ D * ∏ p ∈ Q, (p + 1) :=
      ((by norm_num : 3 ^ 2 ∣ 18).trans h18).mul_left D
    rw [bal] at h9'
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h9'
  have hcop : Nat.Coprime (3 ^ 2) (2 ^ h * ∏ p ∈ Q, p) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · exact ((Nat.coprime_primes Nat.prime_three Nat.prime_two).mpr (by decide)).pow 2 h
    · refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
      exact ((Nat.coprime_primes Nat.prime_three (pr p hp).1).mpr
        (Ne.symm (pr p hp).2.2)).pow_left 2
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 3)).mp (hcop.dvd_of_dvd_mul_right h9)

private theorem weight_le_no17 {P Q : Finset ℕ} (sub : Q ⊆ P)
    (pr : ∀ p ∈ P, p.Prime) (h17P : 17 ∈ P) (h17nQ : 17 ∉ Q)
    (hP : (∏ p ∈ P, ((p : ℚ) + 1) / p) ≤ 4782969 / 4194304) :
    (∏ p ∈ Q, ((p : ℚ) + 1) / p) ≤ 9034497 / 8388608 := by
  have hsub : Q ⊆ P.erase 17 := fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => h17nQ (h ▸ hx), sub hx⟩
  have hle := weight_le_of_subset hsub (fun p hp => pr p (Finset.mem_of_mem_erase hp))
  have hm := Finset.mul_prod_erase P (fun p => ((p : ℚ) + 1) / p) h17P
  have h17eq : (((17 : ℕ) : ℚ) + 1) / ((17 : ℕ) : ℚ) = 18 / 17 := by norm_num
  rw [h17eq] at hm
  linarith

-- Section 2. Unified pool-cost reduction and finite ternary checks.

private theorem pool_to_ineq {Q : Finset ℕ} {D h c d an ad Bn Bd tlo thi td : ℕ}
    (pr : ∀ p ∈ Q, p.Prime)
    (bal : D * (∏ p ∈ Q, (p + 1)) = 2 ^ h * 3 ^ c * (∏ p ∈ Q, p))
    (upper : (∏ p ∈ Q, ((p : ℚ) + 1) / p) ≤ (Bn : ℚ) / Bd)
    (hBd : 0 < Bd) (htlo : 0 < tlo) (han : 0 < an)
    (loD : tlo * an * 2 ^ d ≤ td * ad * D)
    (hiD : td * ad * D ≤ thi * an * 2 ^ d)
    (hhd : thi * an * Bn < td * ad * Bd * 2) :
    ∃ k : ℕ, h + k = d ∧
      tlo * an * 2 ^ k ≤ td * ad * 3 ^ c ∧
      td * ad * Bd * 3 ^ c ≤ thi * an * Bn * 2 ^ k ∧
      D ≤ 2 ^ h * 3 ^ c := by
  have dpos : 0 < D := by
    have hpos : 0 < tlo * an * 2 ^ d := Nat.mul_pos (Nat.mul_pos htlo han) (by positivity)
    by_contra h0
    have hD0 : D = 0 := by omega
    rw [hD0, mul_zero] at loD
    omega
  have lower := weight_one_le pr
  rw [weight_of_balance pr dpos bal] at lower upper
  have lowBound : D ≤ 2 ^ h * 3 ^ c := by
    have hh := (le_div_iff₀ (by exact_mod_cast dpos : (0 : ℚ) < D)).mp lower
    exact_mod_cast (show (D : ℚ) ≤ ((2 ^ h * 3 ^ c : ℕ) : ℚ) by simpa using hh)
  have hiBound : Bd * (2 ^ h * 3 ^ c) ≤ Bn * D := by
    have hD_pos : (0 : ℚ) < D := by exact_mod_cast dpos
    have hBd_pos : (0 : ℚ) < Bd := by exact_mod_cast hBd
    have hh := (div_le_div_iff₀ hD_pos hBd_pos).mp upper
    exact_mod_cast (show (Bd : ℚ) * ((2 ^ h * 3 ^ c : ℕ) : ℚ) ≤ (Bn : ℚ) * D by linarith)
  have lo : tlo * an * 2 ^ d ≤ td * ad * (2 ^ h * 3 ^ c) :=
    loD.trans (Nat.mul_le_mul_left (td * ad) lowBound)
  have hi : td * ad * Bd * (2 ^ h * 3 ^ c) ≤ thi * an * Bn * 2 ^ d := by
    have h1 := Nat.mul_le_mul_left (td * ad) hiBound
    have h2 := Nat.mul_le_mul_right Bn hiD
    calc td * ad * Bd * (2 ^ h * 3 ^ c)
        = td * ad * (Bd * (2 ^ h * 3 ^ c)) := by ring
      _ ≤ td * ad * (Bn * D) := h1
      _ = td * ad * D * Bn := by ring
      _ ≤ thi * an * 2 ^ d * Bn := h2
      _ = thi * an * Bn * 2 ^ d := by ring
  have hle : h ≤ d := by
    by_contra hgt
    have up : 2 ^ (d + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at up
    have pos3 : 1 ≤ 3 ^ c := Nat.one_le_pow _ _ (by decide)
    have big : 2 ^ d * 2 ≤ 2 ^ h * 3 ^ c :=
      up.trans (Nat.le_mul_of_pos_right (2 ^ h) (by omega))
    have contrap : (td * ad * Bd * 2) * 2 ^ d ≤ (thi * an * Bn) * 2 ^ d := by
      have m := (Nat.mul_le_mul_left (td * ad * Bd) big).trans hi
      simpa only [mul_assoc, mul_comm, mul_left_comm] using m
    have bad := Nat.le_of_mul_le_mul_right contrap (by positivity)
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  have lo' : tlo * an * 2 ^ k ≤ td * ad * 3 ^ c := by
    rw [hk, pow_add] at lo
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ h) _ (by positivity)
    simpa only [mul_assoc, mul_comm, mul_left_comm] using lo
  have hi' : td * ad * Bd * 3 ^ c ≤ thi * an * Bn * 2 ^ k := by
    rw [hk, pow_add] at hi
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ h) _ (by positivity)
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hi
  exact ⟨k, hk.symm, lo', hi', lowBound⟩

private theorem checked_no17_one : ∀ c : Fin 15, ∀ k : Fin 23,
    31 * 2 ^ (k : ℕ) ≤ 32 * 3 ^ (c : ℕ) →
    32 * 8388608 * 3 ^ (c : ℕ) ≤ 33 * 9034497 * 2 ^ (k : ℕ) →
    ((c : ℕ) = 0 ∧ (k : ℕ) = 0) ∨ 7 ≤ (c : ℕ) := by
  decide +kernel

private theorem checked_all_third : ∀ c : Fin 14, ∀ k : Fin 23,
    31 * 2 ^ (k : ℕ) ≤ 96 * 3 ^ (c : ℕ) →
    96 * 4194304 * 3 ^ (c : ℕ) ≤ 33 * 4782969 * 2 ^ (k : ℕ) →
    (c : ℕ) = 1 ∨ 6 ≤ (c : ℕ) := by
  decide +kernel

private theorem checked_no17_third : ∀ c : Fin 14, ∀ k : Fin 23,
    31 * 2 ^ (k : ℕ) ≤ 96 * 3 ^ (c : ℕ) →
    96 * 8388608 * 3 ^ (c : ℕ) ≤ 33 * 9034497 * 2 ^ (k : ℕ) →
    6 ≤ (c : ℕ) := by
  decide +kernel

private theorem checked_no17_17_16 : ∀ c : Fin 13, ∀ k : Fin 19,
    99 * 17 * 2 ^ (k : ℕ) ≤ 100 * 16 * 3 ^ (c : ℕ) →
    100 * 16 * 8388608 * 3 ^ (c : ℕ) ≤ 101 * 17 * 9034497 * 2 ^ (k : ℕ) →
    2 ≤ (c : ℕ) := by
  decide +kernel

private theorem checked_no17_256_289 : ∀ c : Fin 13, ∀ k : Fin 20,
    97 * 256 * 2 ^ (k : ℕ) ≤ 100 * 289 * 3 ^ (c : ℕ) →
    100 * 289 * 8388608 * 3 ^ (c : ℕ) ≤ 103 * 256 * 9034497 * 2 ^ (k : ℕ) →
    5 ≤ (c : ℕ) := by
  decide +kernel

private theorem pool_cost_no17_one {Q : Finset ℕ} {D h c d : ℕ}
    (pr : ∀ p ∈ Q, p.Prime)
    (bal : D * (∏ p ∈ Q, (p + 1)) = 2 ^ h * 3 ^ c * (∏ p ∈ Q, p))
    (hc : c ≤ 14) (upper : (∏ p ∈ Q, ((p : ℚ) + 1) / p) ≤ 9034497 / 8388608)
    (loD : 31 * 2 ^ d ≤ 32 * D) (hiD : 32 * D ≤ 33 * 2 ^ d) (overD : 2 ^ d < D) : 7 ≤ c := by
  obtain ⟨k, hk, lo', hi', lowBound⟩ := pool_to_ineq (an := 1) (ad := 1)
    (Bn := 9034497) (Bd := 8388608) (tlo := 31) (thi := 33) (td := 32)
    pr bal (by simpa using upper) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using loD) (by simpa using hiD) (by norm_num)
  have lo1 : 31 * 2 ^ k ≤ 32 * 3 ^ c := by simpa using lo'
  have hi1 : 32 * 8388608 * 3 ^ c ≤ 33 * 9034497 * 2 ^ k := by simpa using hi'
  have klt : k < 23 := by
    by_contra! hge
    have kp := Nat.pow_le_pow_right (by decide : 0 < 2) hge
    have cp := Nat.pow_le_pow_right (by decide : 0 < 3) hc
    have fail := ((Nat.mul_le_mul_left 31 kp).trans lo1).trans (Nat.mul_le_mul_left 32 cp)
    norm_num at fail
  rcases checked_no17_one ⟨c, by omega⟩ ⟨k, klt⟩ lo1 hi1 with ⟨hc0, hk0⟩ | h7
  · simp only at hc0 hk0
    have hhd : h = d := by omega
    rw [hc0, pow_zero, mul_one, hhd] at lowBound
    omega
  · exact h7

private theorem pool_cost_third {P Q : Finset ℕ} {D h c d : ℕ}
    (sub : Q ⊆ P) (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) (h17P : 17 ∈ P)
    (bal : D * (∏ p ∈ Q, (p + 1)) = 2 ^ h * 3 ^ c * (∏ p ∈ Q, p))
    (hc : c ≤ 13) (hP : (∏ p ∈ P, ((p : ℚ) + 1) / p) ≤ 4782969 / 4194304)
    (loD : 31 * 2 ^ d ≤ 96 * D) (hiD : 96 * D ≤ 33 * 2 ^ d) : 6 ≤ c := by
  by_cases h17Q : 17 ∈ Q
  · have hc2 : 2 ≤ c := cost_ge_two_of_mem_17 (fun p hp => pr p (sub hp)) h17Q bal
    have upper := (weight_le_of_subset sub (fun p hp => (pr p hp).1)).trans hP
    obtain ⟨k, _, lo', hi', _⟩ := pool_to_ineq (an := 1) (ad := 3)
      (Bn := 4782969) (Bd := 4194304) (tlo := 31) (thi := 33) (td := 32)
      (fun p hp => (pr p (sub hp)).1) bal (by simpa using upper)
      (by norm_num) (by norm_num) (by norm_num)
      (by simpa using loD) (by simpa using hiD) (by norm_num)
    have lo1 : 31 * 2 ^ k ≤ 96 * 3 ^ c := by simpa using lo'
    have hi1 : 96 * 4194304 * 3 ^ c ≤ 33 * 4782969 * 2 ^ k := by simpa using hi'
    have klt : k < 23 := by
      by_contra! hge
      have kp := Nat.pow_le_pow_right (by decide : 0 < 2) hge
      have cp := Nat.pow_le_pow_right (by decide : 0 < 3) hc
      have fail := ((Nat.mul_le_mul_left 31 kp).trans lo1).trans (Nat.mul_le_mul_left 96 cp)
      norm_num at fail
    have hres := checked_all_third ⟨c, by omega⟩ ⟨k, klt⟩ lo1 hi1
    simp only at hres
    omega
  · have upper := weight_le_no17 sub (fun p hp => (pr p hp).1) h17P h17Q hP
    obtain ⟨k, _, lo', hi', _⟩ := pool_to_ineq (an := 1) (ad := 3)
      (Bn := 9034497) (Bd := 8388608) (tlo := 31) (thi := 33) (td := 32)
      (fun p hp => (pr p (sub hp)).1) bal (by simpa using upper)
      (by norm_num) (by norm_num) (by norm_num)
      (by simpa using loD) (by simpa using hiD) (by norm_num)
    have lo1 : 31 * 2 ^ k ≤ 96 * 3 ^ c := by simpa using lo'
    have hi1 : 96 * 8388608 * 3 ^ c ≤ 33 * 9034497 * 2 ^ k := by simpa using hi'
    have klt : k < 23 := by
      by_contra! hge
      have kp := Nat.pow_le_pow_right (by decide : 0 < 2) hge
      have cp := Nat.pow_le_pow_right (by decide : 0 < 3) hc
      have fail := ((Nat.mul_le_mul_left 31 kp).trans lo1).trans (Nat.mul_le_mul_left 96 cp)
      norm_num at fail
    exact checked_no17_third ⟨c, by omega⟩ ⟨k, klt⟩ lo1 hi1

private theorem pool_cost_17_16 {Q : Finset ℕ} {D h c d : ℕ}
    (pr : ∀ p ∈ Q, p.Prime)
    (bal : D * (∏ p ∈ Q, (p + 1)) = 2 ^ h * 3 ^ c * (∏ p ∈ Q, p))
    (hc : c ≤ 12) (upper : (∏ p ∈ Q, ((p : ℚ) + 1) / p) ≤ 9034497 / 8388608)
    (loD : 99 * 17 * 2 ^ d ≤ 100 * 16 * D) (hiD : 100 * 16 * D ≤ 101 * 17 * 2 ^ d) : 2 ≤ c := by
  obtain ⟨k, _, lo', hi', _⟩ := pool_to_ineq (an := 17) (ad := 16)
    (Bn := 9034497) (Bd := 8388608) (tlo := 99) (thi := 101) (td := 100)
    pr bal (by simpa using upper) (by norm_num) (by norm_num) (by norm_num)
    loD hiD (by norm_num)
  have klt : k < 19 := by
    by_contra! hge
    have kp := Nat.pow_le_pow_right (by decide : 0 < 2) hge
    have cp := Nat.pow_le_pow_right (by decide : 0 < 3) hc
    have fail := ((Nat.mul_le_mul_left (99 * 17) kp).trans lo').trans (Nat.mul_le_mul_left (100 * 16) cp)
    norm_num at fail
  exact checked_no17_17_16 ⟨c, by omega⟩ ⟨k, klt⟩ lo' hi'

private theorem pool_cost_256_289 {Q : Finset ℕ} {D h c d : ℕ}
    (pr : ∀ p ∈ Q, p.Prime)
    (bal : D * (∏ p ∈ Q, (p + 1)) = 2 ^ h * 3 ^ c * (∏ p ∈ Q, p))
    (hc : c ≤ 12) (upper : (∏ p ∈ Q, ((p : ℚ) + 1) / p) ≤ 9034497 / 8388608)
    (loD : 97 * 256 * 2 ^ d ≤ 100 * 289 * D) (hiD : 100 * 289 * D ≤ 103 * 256 * 2 ^ d) : 5 ≤ c := by
  obtain ⟨k, _, lo', hi', _⟩ := pool_to_ineq (an := 256) (ad := 289)
    (Bn := 9034497) (Bd := 8388608) (tlo := 97) (thi := 103) (td := 100)
    pr bal (by simpa using upper) (by norm_num) (by norm_num) (by norm_num)
    loD hiD (by norm_num)
  have klt : k < 20 := by
    by_contra! hge
    have kp := Nat.pow_le_pow_right (by decide : 0 < 2) hge
    have cp := Nat.pow_le_pow_right (by decide : 0 < 3) hc
    have fail := ((Nat.mul_le_mul_left (97 * 256) kp).trans lo').trans (Nat.mul_le_mul_left (100 * 289) cp)
    norm_num at fail
  exact checked_no17_256_289 ⟨c, by omega⟩ ⟨k, klt⟩ lo' hi'

-- Section 3. The three pool obstructions for e = 19.

private theorem four_pool_obstruction_19 {P : Finset ℕ} {U V W T b dU dV dW : ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) (h17P : 17 ∈ P)
    (bal : U * (V * (W * T)) * (∏ p ∈ P, (p + 1)) = 2 ^ b * 3 ^ 14 * (∏ p ∈ P, p))
    (upper : (∏ p ∈ P, ((p : ℚ) + 1) / p) ≤ 4782969 / 4194304)
    (loU : 31 * 2 ^ dU ≤ 32 * U) (hiU : 32 * U ≤ 33 * 2 ^ dU) (overU : 2 ^ dU < U)
    (loV : 31 * 2 ^ dV ≤ 32 * V) (hiV : 32 * V ≤ 33 * 2 ^ dV) (overV : 2 ^ dV < V)
    (loW : 31 * 2 ^ dW ≤ 32 * W) (hiW : 32 * W ≤ 33 * 2 ^ dW) (overW : 2 ^ dW < W) : False := by
  obtain ⟨X, hX, i, j, i', j', bx, restB, _, s1⟩ := allocation pr bal
  let remB := P \ X
  have subB : remB ⊆ P := Finset.sdiff_subset
  obtain ⟨Y, hY, k, l, k', l', by', restC, _, s2⟩ :=
    allocation (P := remB) (fun p hp => pr p (subB hp)) restB
  let remC := remB \ Y
  have subC : remC ⊆ P := Finset.sdiff_subset.trans subB
  obtain ⟨Z, hZ, m, n, m', n', bz, bt, _, s3⟩ :=
    allocation (P := remC) (fun p hp => pr p (subC hp)) restC
  have subY : Y ⊆ P := hY.trans subB
  have subZ : Z ⊆ P := hZ.trans subC
  have subT : remC \ Z ⊆ P := Finset.sdiff_subset.trans subC
  have ge7_U : 17 ∉ X → 7 ≤ j := fun h =>
    pool_cost_no17_one (fun p hp => (pr p (hX hp)).1) bx (by omega)
      (weight_le_no17 hX (fun p hp => (pr p hp).1) h17P h upper) loU hiU overU
  have ge7_V : 17 ∉ Y → 7 ≤ l := fun h =>
    pool_cost_no17_one (fun p hp => (pr p (subY hp)).1) by' (by omega)
      (weight_le_no17 subY (fun p hp => (pr p hp).1) h17P h upper) loV hiV overV
  have ge7_W : 17 ∉ Z → 7 ≤ n := fun h =>
    pool_cost_no17_one (fun p hp => (pr p (subZ hp)).1) bz (by omega)
      (weight_le_no17 subZ (fun p hp => (pr p hp).1) h17P h upper) loW hiW overW
  by_cases h17X : 17 ∈ X
  · have cU := cost_ge_two_of_mem_17 (fun p hp => pr p (hX hp)) h17X bx
    have nY : 17 ∉ Y := fun h => (Finset.mem_sdiff.mp (hY h)).2 h17X
    have nZ : 17 ∉ Z := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hZ h)).1).2 h17X
    have cV := ge7_V nY; have cW := ge7_W nZ; omega
  · have h17B : 17 ∈ remB := Finset.mem_sdiff.mpr ⟨h17P, h17X⟩
    by_cases h17Y : 17 ∈ Y
    · have cV := cost_ge_two_of_mem_17 (fun p hp => pr p (subY hp)) h17Y by'
      have nZ : 17 ∉ Z := fun h => (Finset.mem_sdiff.mp (hZ h)).2 h17Y
      have cU := ge7_U h17X; have cW := ge7_W nZ; omega
    · have h17C : 17 ∈ remC := Finset.mem_sdiff.mpr ⟨h17B, h17Y⟩
      by_cases h17Z : 17 ∈ Z
      · have cW := cost_ge_two_of_mem_17 (fun p hp => pr p (subZ hp)) h17Z bz
        have cU := ge7_U h17X; have cV := ge7_V h17Y; omega
      · have h17T : 17 ∈ remC \ Z := Finset.mem_sdiff.mpr ⟨h17C, h17Z⟩
        have cT := cost_ge_two_of_mem_17 (fun p hp => pr p (subT hp)) h17T bt
        have cU := ge7_U h17X; have cV := ge7_V h17Y; omega

private theorem odd_three_pool_obstruction_19 {P : Finset ℕ} {U V W T b e dU dV dW : ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) (h17P : 17 ∈ P) (he : e ≤ 13)
    (bal : U * (V * (W * T)) * (∏ p ∈ P, (p + 1)) = 2 ^ b * 3 ^ e * (∏ p ∈ P, p))
    (upper : (∏ p ∈ P, ((p : ℚ) + 1) / p) ≤ 4782969 / 4194304)
    (loU : 31 * 2 ^ dU ≤ 96 * U) (hiU : 96 * U ≤ 33 * 2 ^ dU)
    (loV : 31 * 2 ^ dV ≤ 96 * V) (hiV : 96 * V ≤ 33 * 2 ^ dV)
    (loW : 31 * 2 ^ dW ≤ 32 * W) (hiW : 32 * W ≤ 33 * 2 ^ dW) (overW : 2 ^ dW < W) : False := by
  obtain ⟨X, hX, i, j, i', j', bx, restB, _, s1⟩ := allocation pr bal
  let remB := P \ X
  have subB : remB ⊆ P := Finset.sdiff_subset
  obtain ⟨Y, hY, k, l, k', l', by', restC, _, s2⟩ :=
    allocation (P := remB) (fun p hp => pr p (subB hp)) restB
  let remC := remB \ Y
  have subC : remC ⊆ P := Finset.sdiff_subset.trans subB
  obtain ⟨Z, hZ, m, n, m', n', bz, _, _, s3⟩ :=
    allocation (P := remC) (fun p hp => pr p (subC hp)) restC
  have subY : Y ⊆ P := hY.trans subB
  have subZ : Z ⊆ P := hZ.trans subC
  have cU : 6 ≤ j := pool_cost_third hX pr h17P bx (by omega) upper loU hiU
  have cV : 6 ≤ l := pool_cost_third subY pr h17P by' (by omega) upper loV hiV
  have cW : 2 ≤ n := by
    by_cases h17Z : 17 ∈ Z
    · exact cost_ge_two_of_mem_17 (fun p hp => pr p (subZ hp)) h17Z bz
    · have h7 := pool_cost_no17_one (fun p hp => (pr p (subZ hp)).1) bz (by omega)
        (weight_le_no17 subZ (fun p hp => (pr p hp).1) h17P h17Z upper) loW hiW overW
      omega
  omega

private theorem four_m_obstruction_19 {P : Finset ℕ} {V W T b dV dW dT : ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (bal : V * (W * T) * (∏ p ∈ P, (p + 1)) = 2 ^ b * 3 ^ 12 * (∏ p ∈ P, p))
    (upper : (∏ p ∈ P, ((p : ℚ) + 1) / p) ≤ 9034497 / 8388608)
    (loV : 99 * 17 * 2 ^ dV ≤ 100 * 16 * V) (hiV : 100 * 16 * V ≤ 101 * 17 * 2 ^ dV)
    (loW : 31 * 2 ^ dW ≤ 32 * W) (hiW : 32 * W ≤ 33 * 2 ^ dW) (overW : 2 ^ dW < W)
    (loT : 97 * 256 * 2 ^ dT ≤ 100 * 289 * T) (hiT : 100 * 289 * T ≤ 103 * 256 * 2 ^ dT) : False := by
  obtain ⟨X, hX, i, j, i', j', bx, restB, _, s1⟩ := allocation pr bal
  let remB := P \ X
  have subB : remB ⊆ P := Finset.sdiff_subset
  obtain ⟨Y, hY, k, l, k', l', by', bt, _, s2⟩ :=
    allocation (P := remB) (fun p hp => pr p (subB hp)) restB
  have subY : Y ⊆ P := hY.trans subB
  have subT : remB \ Y ⊆ P := Finset.sdiff_subset.trans subB
  have cV : 2 ≤ j := pool_cost_17_16 (fun p hp => (pr p (hX hp)).1) bx (by omega)
    ((weight_le_of_subset hX (fun p hp => (pr p hp).1)).trans upper) loV hiV
  have cW : 7 ≤ l := pool_cost_no17_one (fun p hp => (pr p (subY hp)).1) by' (by omega)
    ((weight_le_of_subset subY (fun p hp => (pr p hp).1)).trans upper) loW hiW overW
  have cT : 5 ≤ l' := pool_cost_256_289 (fun p hp => (pr p (subT hp)).1) bt (by omega)
    ((weight_le_of_subset subT (fun p hp => (pr p hp).1)).trans upper) loT hiT
  omega

-- Section 4. Cyclotomic factorizations for all three regimes.

private theorem gcd_dvd_succ {y a b : ℕ} (hy : Even y) (hy1 : 1 ≤ y) (ha : Odd a)
    (hab : Nat.Coprime a b) : Nat.gcd (y ^ a + 1) (y ^ b + 1) ∣ y + 1 := by
  have g1 : Nat.gcd (y ^ a + 1) (y ^ b + 1) ∣ y ^ a + 1 := Nat.gcd_dvd_left _ _
  have g2 : Nat.gcd (y ^ a + 1) (y ^ b + 1) ∣ y ^ b + 1 := Nat.gcd_dvd_right _ _
  have sq : ∀ c : ℕ, y ^ (2 * c) - 1 = (y ^ c + 1) * (y ^ c - 1) := by
    intro c
    have h1 : 1 ≤ y ^ c := Nat.one_le_pow _ _ hy1
    have h2 : 1 ≤ y ^ (2 * c) := Nat.one_le_pow _ _ hy1
    zify [h1, h2]; ring
  have d3 : Nat.gcd (y ^ a + 1) (y ^ b + 1) ∣ Nat.gcd (y ^ (2 * a) - 1) (y ^ (2 * b) - 1) :=
    Nat.dvd_gcd (by rw [sq]; exact g1.mul_right _) (by rw [sq]; exact g2.mul_right _)
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_mul_left, hab, mul_one,
    show y ^ 2 - 1 = (y + 1) * (y - 1) by
      have h2 : 1 ≤ y ^ 2 := Nat.one_le_pow _ _ hy1
      zify [hy1, h2]; ring] at d3
  have oddA : Odd (y ^ a + 1) :=
    (hy.pow_of_ne_zero (by rintro rfl; exact (Nat.not_odd_zero ha))).add_one
  have cop : Nat.Coprime (Nat.gcd (y ^ a + 1) (y ^ b + 1)) (y - 1) := by
    set g := Nat.gcd (y ^ a + 1) (y ^ b + 1)
    set e := Nat.gcd g (y - 1)
    have e1 : e ∣ y ^ a + 1 := (Nat.gcd_dvd_left g (y - 1)).trans g1
    have e2 : e ∣ y ^ a - 1 :=
      (Nat.gcd_dvd_right g (y - 1)).trans (by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow y 1 a)
    have e3 : e ∣ 2 := by
      have h1 : 1 ≤ y ^ a := Nat.one_le_pow _ _ hy1
      have := Nat.dvd_sub e1 e2
      rwa [show y ^ a + 1 - (y ^ a - 1) = 2 by omega] at this
    have eodd : Odd e := oddA.of_dvd_nat e1
    rcases (Nat.dvd_prime Nat.prime_two).mp e3 with h | h
    · exact h
    · rw [h] at eodd; exact absurd eodd (by decide)
  exact cop.dvd_of_dvd_mul_right d3

private theorem phi_dvd {y a b : ℕ} (hy : Even y) (hy1 : 1 ≤ y) (ha : Odd a) (hb : Odd b)
    (hab : Nat.Coprime a b) : (y ^ a + 1) * (y ^ b + 1) ∣ (y ^ (a * b) + 1) * (y + 1) := by
  have da : y ^ a + 1 ∣ y ^ (a * b) + 1 := by
    have := hb.nat_add_dvd_pow_add_pow (y ^ a) 1
    rwa [one_pow, ← pow_mul] at this
  have db : y ^ b + 1 ∣ y ^ (a * b) + 1 := by
    have := ha.nat_add_dvd_pow_add_pow (y ^ b) 1
    rwa [one_pow, ← pow_mul, mul_comm b a] at this
  have hl : Nat.lcm (y ^ a + 1) (y ^ b + 1) ∣ y ^ (a * b) + 1 := Nat.lcm_dvd da db
  have hg := gcd_dvd_succ hy hy1 ha hab
  rw [← Nat.gcd_mul_lcm (y ^ a + 1) (y ^ b + 1), mul_comm (y ^ (a * b) + 1)]
  exact mul_dvd_mul hg hl

private theorem phi_bounds {y a b F : ℕ} (hy : 256 ≤ y) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (h : F * ((y ^ a + 1) * (y ^ b + 1)) = (y ^ (a * b) + 1) * (y + 1)) :
    y ^ ((a - 1) * (b - 1)) < F ∧ 100 * F ≤ 101 * y ^ ((a - 1) * (b - 1)) := by
  obtain ⟨D, hD⟩ : ∃ D, D = (a - 1) * (b - 1) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = a * b := ⟨_, rfl⟩
  rw [← hD]; rw [← hP] at h
  have e1 : D + a + b = P + 1 := by
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [hD, hP]; simp only [Nat.add_sub_cancel]; ring
  have P9 : 9 ≤ P := by rw [hP]; nlinarith
  obtain ⟨c, hc⟩ : ∃ c, P = c + 2 := ⟨P - 2, by omega⟩
  have y1 : 1 ≤ y := by omega
  have Z1 : 1 ≤ y ^ c := Nat.one_le_pow _ _ y1
  have l1 : y ^ (D + a) ≤ y ^ c := Nat.pow_le_pow_right y1 (by omega)
  have l2 : y ^ (D + b) ≤ y ^ c := Nat.pow_le_pow_right y1 (by omega)
  have l3 : y ^ D ≤ y ^ c := Nat.pow_le_pow_right y1 (by omega)
  have yP : y ^ P = y * y * y ^ c := by rw [hc]; ring
  have key : y ^ D * ((y ^ a + 1) * (y ^ b + 1)) = y ^ P * y + y ^ (D + a) + y ^ (D + b) + y ^ D := by
    have : y ^ P * y = y ^ (D + a + b) := by rw [e1]; ring
    rw [this]; ring
  have Q0 : 0 < (y ^ a + 1) * (y ^ b + 1) := by positivity
  constructor
  · by_contra hle; push_neg at hle
    have m1 := Nat.mul_le_mul_right ((y ^ a + 1) * (y ^ b + 1)) hle
    rw [h, key] at m1
    have m2 : (y ^ P + 1) * (y + 1) = y ^ P * y + y ^ P + y + 1 := by ring
    rw [m2] at m1
    have m3 : 4 * y ^ c ≤ y * y * y ^ c := Nat.mul_le_mul_right _ (by nlinarith)
    omega
  · apply Nat.le_of_mul_le_mul_right _ Q0
    have m1 : 100 * F * ((y ^ a + 1) * (y ^ b + 1)) = 100 * (y ^ P * y + y ^ P + y + 1) := by
      rw [mul_assoc, h]; ring
    have m2 : 101 * y ^ D * ((y ^ a + 1) * (y ^ b + 1)) =
        101 * (y ^ P * y + y ^ (D + a) + y ^ (D + b) + y ^ D) := by
      rw [mul_assoc, key]
    rw [m1, m2]
    have m3 : y * y ≤ y ^ P := by rw [yP]; nlinarith
    have m4 : 100 * y + 100 ≤ y * y := by nlinarith
    have m5 : 256 * y ^ P ≤ y ^ P * y := by nlinarith
    omega

private theorem three_primes {m : ℕ} (hm : Odd m)
    (hnot : ¬ (m = 1 ∨ (∃ p k : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ k ∧ m = p ^ k) ∨
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ m = p * q))) :
    ∃ p q k : ℕ, p.Prime ∧ q.Prime ∧ k.Prime ∧ p ≠ q ∧ k ≠ q ∧ p * q * k ∣ m := by
  have m0 : m ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hm
  have m1 : m ≠ 1 := fun h => hnot (Or.inl h)
  obtain ⟨p, pp, pd⟩ := Nat.exists_prime_and_dvd m1
  have po : Odd p := hm.of_dvd_nat pd
  obtain ⟨q, qp, qd, qne⟩ : ∃ q, q.Prime ∧ q ∣ m ∧ q ≠ p := by
    by_contra hq; push_neg at hq
    have hpow := Nat.eq_prime_pow_of_unique_prime_dvd m0 (fun hd hdm => hq _ hd hdm)
    have hlen : 1 ≤ m.primeFactorsList.length := by
      by_contra h0
      have hz : m.primeFactorsList.length = 0 := by omega
      rw [hz, pow_zero] at hpow; exact m1 hpow
    exact hnot (Or.inr (Or.inl ⟨p, m.primeFactorsList.length, pp, po, hlen, hpow⟩))
  have qo : Odd q := hm.of_dvd_nat qd
  have pqd : p * q ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    ((Nat.coprime_primes pp qp).mpr (Ne.symm qne)) pd qd
  obtain ⟨j, hj⟩ := pqd
  have j1 : j ≠ 1 := by
    rintro rfl
    exact hnot (Or.inr (Or.inr ⟨p, q, pp, qp, po, qo, Ne.symm qne, by simpa using hj⟩))
  obtain ⟨k, kp, kd⟩ := Nat.exists_prime_and_dvd j1
  by_cases hkq : k = q
  · subst hkq
    refine ⟨k, p, k, kp, pp, kp, qne, qne, ?_⟩
    rw [hj, show k * p * k = p * k * k by ring]
    exact Nat.mul_dvd_mul_left _ kd
  · refine ⟨p, q, k, pp, qp, kp, Ne.symm qne, hkq, ?_⟩
    rw [hj]
    exact Nat.mul_dvd_mul_left _ kd

private theorem expo_le {p q k : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : 1 ≤ k) :
    1 + (p - 1) * (q - 1) + p * ((q - 1) * (k - 1)) ≤ p * q * k := by
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = b + 1 := ⟨q - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  nlinarith [Nat.zero_le (a * c), Nat.zero_le (a * b * c), Nat.zero_le (b * c), Nat.zero_le (a * b)]

private theorem near_of {F X : ℕ} (h1 : X < F) (h2 : 100 * F ≤ 101 * X) :
    31 * X ≤ 32 * F ∧ 32 * F ≤ 33 * X := by
  omega

private theorem factor_even_large {s m : ℕ} (hs : 8 ≤ s) (hm : Odd m)
    (hshape : ¬ (m = 1 ∨ (∃ p k : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ k ∧ m = p ^ k) ∨
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ m = p * q))) :
    ∃ U V W T dU dV dW : ℕ, U * (V * (W * T)) = 2 ^ (s * m) + 1 ∧
      31 * 2 ^ dU ≤ 32 * U ∧ 32 * U ≤ 33 * 2 ^ dU ∧ 2 ^ dU < U ∧
      31 * 2 ^ dV ≤ 32 * V ∧ 32 * V ≤ 33 * 2 ^ dV ∧ 2 ^ dV < V ∧
      31 * 2 ^ dW ≤ 32 * W ∧ 32 * W ≤ 33 * 2 ^ dW ∧ 2 ^ dW < W := by
  obtain ⟨p, q, k, pp, qp, kp, hpq, hkq, hdvd⟩ := three_primes hm hshape
  have pd : p ∣ m := (Dvd.intro (q * k) (by ring)).trans hdvd
  have qd : q ∣ m := (Dvd.intro (p * k) (by ring)).trans hdvd
  have kd : k ∣ m := (Dvd.intro (p * q) (by ring)).trans hdvd
  have po : Odd p := hm.of_dvd_nat pd
  have qo : Odd q := hm.of_dvd_nat qd
  have ko : Odd k := hm.of_dvd_nat kd
  have p3 : 3 ≤ p := by have := pp.two_le; rcases po with ⟨t, ht⟩; omega
  have q3 : 3 ≤ q := by have := qp.two_le; rcases qo with ⟨t, ht⟩; omega
  have k3 : 3 ≤ k := by have := kp.two_le; rcases ko with ⟨t, ht⟩; omega
  obtain ⟨x, hx⟩ : ∃ x, x = 2 ^ s := ⟨_, rfl⟩
  have x256 : 256 ≤ x := by
    rw [hx]; exact le_trans (by norm_num : 256 = 2 ^ 8).le (Nat.pow_le_pow_right (by norm_num) hs)
  have x1 : 1 ≤ x := by omega
  have xe : Even x := by rw [hx]; exact (Nat.even_pow' (by omega)).mpr even_two
  obtain ⟨V, hV⟩ := phi_dvd xe x1 po qo ((Nat.coprime_primes pp qp).mpr hpq)
  have hVb := phi_bounds (F := V) x256 p3 q3 (by rw [hV]; ring)
  have ye : Even (x ^ p) := xe.pow_of_ne_zero (by omega)
  have y1 : 1 ≤ x ^ p := Nat.one_le_pow _ _ x1
  have y256 : 256 ≤ x ^ p := le_trans x256 (Nat.le_self_pow (by omega) x)
  obtain ⟨W, hW⟩ := phi_dvd ye y1 qo ko ((Nat.coprime_primes qp kp).mpr (Ne.symm hkq))
  have hWb := phi_bounds (F := W) y256 q3 k3 (by rw [hW]; ring)
  have hW' : (x ^ (p * q * k) + 1) * (x ^ p + 1) = (x ^ (p * q) + 1) * (x ^ (p * k) + 1) * W := by
    simpa only [← pow_mul, mul_assoc] using hW
  obtain ⟨c1, hc1⟩ : x + 1 ∣ x ^ q + 1 := by
    simpa only [one_pow] using qo.nat_add_dvd_pow_add_pow x 1
  obtain ⟨c2, hc2⟩ : x + 1 ∣ x ^ (p * k) + 1 := by
    simpa only [one_pow] using (po.mul ko).nat_add_dvd_pow_add_pow x 1
  obtain ⟨j, hj⟩ := hdvd
  have jo : Odd j := hm.of_dvd_nat (Dvd.intro_left _ hj.symm)
  obtain ⟨c3, hc3⟩ : x ^ (p * q * k) + 1 ∣ x ^ m + 1 := by
    have := jo.nat_add_dvd_pow_add_pow (x ^ (p * q * k)) 1
    rwa [one_pow, ← pow_mul, ← hj] at this
  have core : (x + 1) * V * W * c1 * c2 = x ^ (p * q * k) + 1 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < (x + 1) ^ 2 * (x ^ p + 1) * (x ^ (p * q) + 1) by positivity)
    calc (x + 1) * V * W * c1 * c2 * ((x + 1) ^ 2 * (x ^ p + 1) * (x ^ (p * q) + 1))
        = ((x ^ p + 1) * ((x + 1) * c1) * V) * ((x ^ (p * q) + 1) * ((x + 1) * c2) * W) * (x + 1) := by ring
      _ = ((x ^ p + 1) * (x ^ q + 1) * V) * ((x ^ (p * q) + 1) * (x ^ (p * k) + 1) * W) * (x + 1) := by rw [← hc1, ← hc2]
      _ = ((x ^ (p * q) + 1) * (x + 1)) * ((x ^ (p * q * k) + 1) * (x ^ p + 1)) * (x + 1) := by rw [← hV, ← hW']
      _ = (x ^ (p * q * k) + 1) * ((x + 1) ^ 2 * (x ^ p + 1) * (x ^ (p * q) + 1)) := by ring
  have hU := near_of (show x < x + 1 by omega) (show 100 * (x + 1) ≤ 101 * x by omega)
  have hVn := near_of hVb.1 hVb.2
  have hWn := near_of hWb.1 hWb.2
  refine ⟨x + 1, V, W, c1 * c2 * c3, s, s * ((p - 1) * (q - 1)), s * p * ((q - 1) * (k - 1)), ?_, ?_⟩
  · rw [pow_mul, ← hx, hc3, ← core]; ring
  · have hVpow : 2 ^ (s * ((p - 1) * (q - 1))) = x ^ ((p - 1) * (q - 1)) := by rw [pow_mul, ← hx]
    have hWpow : 2 ^ (s * p * ((q - 1) * (k - 1))) = (x ^ p) ^ ((q - 1) * (k - 1)) := by
      rw [hx, ← pow_mul, ← pow_mul]; congr 1; ring
    rw [← hx, hVpow, hWpow]
    exact ⟨hU.1, hU.2, by omega, hVn.1, hVn.2, hVb.1, hWn.1, hWn.2, hWb.1⟩

private theorem factor_odd_no3 {a : ℕ} (ha : Odd a)
    (hmin : ∀ p, p.Prime → p ∣ a → 11 ≤ p)
    (hshape : ¬ (a = 1 ∨ (∃ p k : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ k ∧ a = p ^ k) ∨
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ a = p * q))) :
    ∃ U V W T dU dV dW : ℕ, 3 * (U * (V * (W * T))) = 2 ^ a + 1 ∧
      31 * 2 ^ dU ≤ 96 * U ∧ 96 * U ≤ 33 * 2 ^ dU ∧
      31 * 2 ^ dV ≤ 96 * V ∧ 96 * V ≤ 33 * 2 ^ dV ∧
      31 * 2 ^ dW ≤ 32 * W ∧ 32 * W ≤ 33 * 2 ^ dW ∧ 2 ^ dW < W := by
  obtain ⟨p, q, k, pp, qp, kp, hpq, hkq, hdvd⟩ := three_primes ha hshape
  have pd : p ∣ a := (Dvd.intro (q * k) (by ring)).trans hdvd
  have qd : q ∣ a := (Dvd.intro (p * k) (by ring)).trans hdvd
  have kd : k ∣ a := (Dvd.intro (p * q) (by ring)).trans hdvd
  have po : Odd p := ha.of_dvd_nat pd
  have qo : Odd q := ha.of_dvd_nat qd
  have ko : Odd k := ha.of_dvd_nat kd
  have hp11 : 11 ≤ p := hmin p pp pd
  have hq11 : 11 ≤ q := hmin q qp qd
  have hk11 : 11 ≤ k := hmin k kp kd
  obtain ⟨U, hU⟩ : 3 ∣ 2 ^ p + 1 := by
    simpa only [one_pow] using po.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨V, hV⟩ : 3 ∣ 2 ^ q + 1 := by
    simpa only [one_pow] using qo.nat_add_dvd_pow_add_pow 2 1
  have h2p : 2048 ≤ 2 ^ p := le_trans (by norm_num : 2048 = 2 ^ 11).le (Nat.pow_le_pow_right (by norm_num) hp11)
  have h2q : 2048 ≤ 2 ^ q := le_trans (by norm_num : 2048 = 2 ^ 11).le (Nat.pow_le_pow_right (by norm_num) hq11)
  have ye : Even (2 ^ p) := (Nat.even_pow' (by omega)).mpr even_two
  have y1 : 1 ≤ 2 ^ p := by omega
  obtain ⟨W, hW⟩ := phi_dvd ye y1 qo ko ((Nat.coprime_primes qp kp).mpr (Ne.symm hkq))
  have hWb := phi_bounds (y := 2 ^ p) (a := q) (b := k) (F := W) (by omega) (by omega) (by omega) (by rw [hW]; ring)
  have hW' : (2 ^ (p * q * k) + 1) * (2 ^ p + 1) = (2 ^ (p * q) + 1) * (2 ^ (p * k) + 1) * W := by
    simpa only [← pow_mul, mul_assoc] using hW
  obtain ⟨c1, hc1⟩ := phi_dvd (y := 2) even_two (by omega) po qo ((Nat.coprime_primes pp qp).mpr hpq)
  obtain ⟨c2, hc2⟩ : 2 ^ p + 1 ∣ 2 ^ (p * k) + 1 := by
    have := ko.nat_add_dvd_pow_add_pow (2 ^ p) 1
    rwa [one_pow, ← pow_mul] at this
  obtain ⟨j, hj⟩ := hdvd
  have jo : Odd j := ha.of_dvd_nat (Dvd.intro_left _ hj.symm)
  obtain ⟨c3, hc3⟩ : 2 ^ (p * q * k) + 1 ∣ 2 ^ a + 1 := by
    have := jo.nat_add_dvd_pow_add_pow (2 ^ (p * q * k)) 1
    rwa [one_pow, ← pow_mul, ← hj] at this
  have core : 3 * (U * V * W * c1 * c2) = 2 ^ (p * q * k) + 1 := by
    apply Nat.eq_of_mul_eq_mul_right
      (show 0 < 3 * ((2 ^ p + 1) ^ 2 * (2 ^ q + 1) * (2 ^ (p * q) + 1) * (2 ^ (p * k) + 1)) by positivity)
    calc 3 * (U * V * W * c1 * c2) *
            (3 * ((2 ^ p + 1) ^ 2 * (2 ^ q + 1) * (2 ^ (p * q) + 1) * (2 ^ (p * k) + 1)))
        = (3 * U) * (3 * V) * ((2 ^ (p * q) + 1) * (2 ^ (p * k) + 1) * W) *
            ((2 ^ p + 1) * (2 ^ q + 1) * c1) * ((2 ^ p + 1) * c2) := by ring
      _ = (2 ^ p + 1) * (2 ^ q + 1) * ((2 ^ (p * q * k) + 1) * (2 ^ p + 1)) *
            ((2 ^ (p * q) + 1) * (2 + 1)) * (2 ^ (p * k) + 1) := by
          rw [← hU, ← hV, ← hW', ← hc1, ← hc2]
      _ = (2 ^ (p * q * k) + 1) *
            (3 * ((2 ^ p + 1) ^ 2 * (2 ^ q + 1) * (2 ^ (p * q) + 1) * (2 ^ (p * k) + 1))) := by ring
  have hWn := near_of hWb.1 hWb.2
  refine ⟨U, V, W, c1 * c2 * c3, p, q, p * ((q - 1) * (k - 1)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc 3 * (U * (V * (W * (c1 * c2 * c3))))
        = 3 * (U * V * W * c1 * c2) * c3 := by ring
      _ = (2 ^ (p * q * k) + 1) * c3 := by rw [core]
      _ = 2 ^ a + 1 := hc3.symm
  · omega
  · omega
  · omega
  · omega
  · rw [pow_mul]; exact hWn.1
  · rw [pow_mul]; exact hWn.2
  · rw [pow_mul]; exact hWb.1

private theorem factor_odd_mul3 {p k : ℕ} (hp : Odd p) (hp11 : 11 ≤ p)
    (hk : Odd k) (hk11 : 11 ≤ k) (hk3 : ¬ 3 ∣ k) :
    ∃ U V W T dU dV dW : ℕ, 9 * (U * (V * (W * T))) = 2 ^ (3 * (p * k)) + 1 ∧
      31 * 2 ^ dU ≤ 96 * U ∧ 96 * U ≤ 33 * 2 ^ dU ∧
      31 * 2 ^ dV ≤ 96 * V ∧ 96 * V ≤ 33 * 2 ^ dV ∧
      31 * 2 ^ dW ≤ 32 * W ∧ 32 * W ≤ 33 * 2 ^ dW ∧ 2 ^ dW < W := by
  obtain ⟨U, hU⟩ : 3 ∣ 2 ^ p + 1 := by
    simpa only [one_pow] using hp.nat_add_dvd_pow_add_pow 2 1
  have h2p : 2048 ≤ 2 ^ p := le_trans (by norm_num : 2048 = 2 ^ 11).le (Nat.pow_le_pow_right (by norm_num) hp11)
  have h22p : 2 ^ p ≤ 2 ^ (2 * p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3V : 3 ∣ 2 ^ (2 * p) - 2 ^ p + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ 3).mp
    have hsub : ((2 ^ (2 * p) - 2 ^ p + 1 : ℕ) : ZMod 3) =
        ((2 : ZMod 3) ^ (2 * p) - (2 : ZMod 3) ^ p + 1) := by
      rw [Nat.cast_add, Nat.cast_sub h22p]; push_cast; rfl
    rw [hsub]
    obtain ⟨r, rfl⟩ := hp
    have h2sq : (2 : ZMod 3) ^ 2 = 1 := by decide
    have h2r : (2 : ZMod 3) ^ (2 * r + 1) = 2 := by
      rw [pow_add, pow_mul, h2sq, one_pow, one_mul, pow_one]
    have h4r : (2 : ZMod 3) ^ (2 * (2 * r + 1)) = 1 := by
      rw [pow_mul, h2sq, one_pow]
    rw [h4r, h2r]; decide
  obtain ⟨V, hV⟩ := h3V
  have hUV : 9 * U * V = 2 ^ (3 * p) + 1 := by
    have hfac : (2 ^ p + 1) * (2 ^ (2 * p) - 2 ^ p + 1) = 2 ^ (3 * p) + 1 := by
      zify [h22p]
      have e2 : ((2 : ℤ) ^ (2 * p)) = ((2 : ℤ) ^ p) ^ 2 := by rw [← pow_mul, mul_comm]
      have e3 : ((2 : ℤ) ^ (3 * p)) = ((2 : ℤ) ^ p) ^ 3 := by rw [← pow_mul, mul_comm]
      rw [e2, e3]; ring
    calc 9 * U * V = (3 * U) * (3 * V) := by ring
      _ = (2 ^ p + 1) * (2 ^ (2 * p) - 2 ^ p + 1) := by rw [← hU, ← hV]
      _ = 2 ^ (3 * p) + 1 := hfac
  have ye : Even (2 ^ p) := (Nat.even_pow' (by omega)).mpr even_two
  have hcop : Nat.Coprime 3 k := Nat.prime_three.coprime_iff_not_dvd.mpr hk3
  obtain ⟨W, hW⟩ := phi_dvd ye (by omega) (by decide : Odd 3) hk hcop
  have hWb := phi_bounds (y := 2 ^ p) (a := 3) (b := k) (F := W) (by omega) (by omega) (by omega) (by rw [hW]; ring)
  have hW' : (2 ^ (3 * (p * k)) + 1) * (2 ^ p + 1) = (2 ^ (3 * p) + 1) * (2 ^ (p * k) + 1) * W := by
    have e1 : (2 ^ p) ^ (3 * k) = 2 ^ (3 * (p * k)) := by rw [← pow_mul]; congr 1; ring
    have e2 : (2 ^ p) ^ 3 = 2 ^ (3 * p) := by rw [← pow_mul]; congr 1; ring
    have e3 : (2 ^ p) ^ k = 2 ^ (p * k) := by rw [← pow_mul]
    rw [e1, e2, e3] at hW; exact hW
  obtain ⟨T, hT⟩ : 2 ^ p + 1 ∣ 2 ^ (p * k) + 1 := by
    have := hk.nat_add_dvd_pow_add_pow (2 ^ p) 1
    rwa [one_pow, ← pow_mul] at this
  have hprod : 9 * (U * (V * (W * T))) = 2 ^ (3 * (p * k)) + 1 := by
    apply Nat.eq_of_mul_eq_mul_right
      (show 0 < (2 ^ (3 * p) + 1) * (2 ^ (p * k) + 1) * (2 ^ p + 1) by positivity)
    calc 9 * (U * (V * (W * T))) * ((2 ^ (3 * p) + 1) * (2 ^ (p * k) + 1) * (2 ^ p + 1))
        = (9 * U * V) * ((2 ^ (3 * p) + 1) * (2 ^ (p * k) + 1) * W) * ((2 ^ p + 1) * T) := by ring
      _ = (2 ^ (3 * p) + 1) * ((2 ^ (3 * (p * k)) + 1) * (2 ^ p + 1)) * (2 ^ (p * k) + 1) := by
          rw [hUV, ← hW', ← hT]
      _ = (2 ^ (3 * (p * k)) + 1) * ((2 ^ (3 * p) + 1) * (2 ^ (p * k) + 1) * (2 ^ p + 1)) := by ring
  have h2sq : 2 ^ (2 * p) = 2 ^ p * 2 ^ p := by rw [two_mul, pow_add]
  have h32p : 32 * 2 ^ p ≤ 2 ^ (2 * p) := by rw [h2sq]; nlinarith
  have hWn := near_of hWb.1 hWb.2
  refine ⟨U, V, W, T, p, 2 * p, p * ((3 - 1) * (k - 1)), hprod, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · rw [pow_mul]; exact hWn.1
  · rw [pow_mul]; exact hWn.2
  · rw [pow_mul]; exact hWb.1

set_option maxHeartbeats 800000 in
private theorem factor_four_m {m : ℕ} (hm : Odd m)
    (hmin : ∀ p, p.Prime → p ∣ m → 11 ≤ p)
    (hshape : ¬ (m = 1 ∨ (∃ p k : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ k ∧ m = p ^ k) ∨
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ m = p * q))) :
    ∃ V W T dV dW dT : ℕ, 17 * (V * (W * T)) = 2 ^ (4 * m) + 1 ∧
      99 * 17 * 2 ^ dV ≤ 100 * 16 * V ∧ 100 * 16 * V ≤ 101 * 17 * 2 ^ dV ∧
      31 * 2 ^ dW ≤ 32 * W ∧ 32 * W ≤ 33 * 2 ^ dW ∧ 2 ^ dW < W ∧
      97 * 256 * 2 ^ dT ≤ 100 * 289 * T ∧ 100 * 289 * T ≤ 103 * 256 * 2 ^ dT := by
  obtain ⟨p, q, k, pp, qp, kp, hpq, hkq, hdvd⟩ := three_primes hm hshape
  have m0 : 0 < m := hm.pos
  have mle : p * q * k ≤ m := Nat.le_of_dvd m0 hdvd
  have pd : p ∣ m := (Dvd.intro (q * k) (by ring)).trans hdvd
  have qd : q ∣ m := (Dvd.intro (p * k) (by ring)).trans hdvd
  have kd : k ∣ m := (Dvd.intro (p * q) (by ring)).trans hdvd
  have po : Odd p := hm.of_dvd_nat pd
  have qo : Odd q := hm.of_dvd_nat qd
  have ko : Odd k := hm.of_dvd_nat kd
  have hp11 : 11 ≤ p := hmin p pp pd
  have hq11 : 11 ≤ q := hmin q qp qd
  have hk11 : 11 ≤ k := hmin k kp kd
  have xe : Even (16 : ℕ) := by decide
  obtain ⟨V, hV⟩ := phi_dvd xe (by omega) po qo ((Nat.coprime_primes pp qp).mpr hpq)
  have ye : Even (16 ^ p) := xe.pow_of_ne_zero (by omega)
  have y256 : 256 ≤ 16 ^ p := le_trans (by norm_num : 256 = 16 ^ 2).le (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨W, hW⟩ := phi_dvd ye (by omega) qo ko ((Nat.coprime_primes qp kp).mpr (Ne.symm hkq))
  have hWb := phi_bounds (y := 16 ^ p) (a := q) (b := k) (F := W) y256 (by omega) (by omega) (by rw [hW]; ring)
  have hW' : (16 ^ (p * q * k) + 1) * (16 ^ p + 1) = (16 ^ (p * q) + 1) * (16 ^ (p * k) + 1) * W := by
    simpa only [← pow_mul, mul_assoc] using hW
  obtain ⟨c1, hc1⟩ : 17 ∣ 16 ^ q + 1 := by
    simpa only [one_pow] using qo.nat_add_dvd_pow_add_pow 16 1
  obtain ⟨c2, hc2⟩ : 17 ∣ 16 ^ (p * k) + 1 := by
    simpa only [one_pow] using (po.mul ko).nat_add_dvd_pow_add_pow 16 1
  obtain ⟨j, hj⟩ := hdvd
  have jo : Odd j := hm.of_dvd_nat (Dvd.intro_left _ hj.symm)
  obtain ⟨c3, hc3⟩ : 16 ^ (p * q * k) + 1 ∣ 16 ^ m + 1 := by
    have := jo.nat_add_dvd_pow_add_pow (16 ^ (p * q * k)) 1
    rwa [one_pow, ← pow_mul, ← hj] at this
  have core : 17 * V * W * c1 * c2 = 16 ^ (p * q * k) + 1 := by
    apply Nat.eq_of_mul_eq_mul_right
      (show 0 < 17 ^ 2 * (16 ^ p + 1) * (16 ^ (p * q) + 1) by positivity)
    calc 17 * V * W * c1 * c2 * (17 ^ 2 * (16 ^ p + 1) * (16 ^ (p * q) + 1))
        = ((16 ^ p + 1) * (17 * c1) * V) * ((16 ^ (p * q) + 1) * (17 * c2) * W) * 17 := by ring
      _ = ((16 ^ p + 1) * (16 ^ q + 1) * V) * ((16 ^ (p * q) + 1) * (16 ^ (p * k) + 1) * W) * 17 := by
          rw [← hc1, ← hc2]
      _ = ((16 ^ (p * q) + 1) * 17) * ((16 ^ (p * q * k) + 1) * (16 ^ p + 1)) * 17 := by
          rw [← hV, ← hW']
      _ = (16 ^ (p * q * k) + 1) * (17 ^ 2 * (16 ^ p + 1) * (16 ^ (p * q) + 1)) := by ring
  have h16m : 16 ^ m = 2 ^ (4 * m) := by rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
  have hprod : 17 * (V * (W * (c1 * c2 * c3))) = 2 ^ (4 * m) + 1 := by
    rw [← h16m, hc3, ← core]; ring
  set D1 := (p - 1) * (q - 1)
  set D2 := (q - 1) * (k - 1)
  set dV := 4 * D1
  set dW := 4 * p * D2
  have edV : 2 ^ dV = 16 ^ D1 := by rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
  have edW : 2 ^ dW = (16 ^ p) ^ D2 := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_mul]; congr 1; ring
  -- Bounds on V: 99 * 17 * 2^dV <= 100 * 16 * V and 16 * V <= 17 * 2^dV
  have hD1_eq : D1 + p + q = p * q + 1 := by
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    dsimp only [D1]; simp only [Nat.add_sub_cancel]; ring
  have hpowV : 2 ^ dV * 16 ^ (p + q) = 16 * 16 ^ (p * q) := by
    rw [edV, ← pow_add, show D1 + (p + q) = p * q + 1 by omega, pow_succ']
  have h16p : 256 ≤ 16 ^ p := y256
  have h16q : 256 ≤ 16 ^ q := le_trans (by norm_num : 256 = 16 ^ 2).le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hsm : 100 * (16 ^ p + 16 ^ q + 1) ≤ 16 ^ (p + q) := by
    rw [pow_add]; nlinarith
  have hV_lo : 99 * 17 * 2 ^ dV ≤ 100 * 16 * V := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 100 * ((16 ^ p + 1) * (16 ^ q + 1)) by positivity)
    have hL : 99 * 17 * 2 ^ dV * (100 * ((16 ^ p + 1) * (16 ^ q + 1))) ≤
        9999 * 17 * (2 ^ dV * 16 ^ (p + q)) := by
      have h1 : 100 * ((16 ^ p + 1) * (16 ^ q + 1)) ≤ 101 * 16 ^ (p + q) := by
        have e : (16 ^ p + 1) * (16 ^ q + 1) = 16 ^ (p + q) + (16 ^ p + 16 ^ q + 1) := by
          rw [pow_add]; ring
        rw [e]; omega
      calc 99 * 17 * 2 ^ dV * (100 * ((16 ^ p + 1) * (16 ^ q + 1)))
          ≤ 99 * 17 * 2 ^ dV * (101 * 16 ^ (p + q)) := Nat.mul_le_mul_left _ h1
        _ = 9999 * 17 * (2 ^ dV * 16 ^ (p + q)) := by ring
    have hR : 100 * 16 * V * (100 * ((16 ^ p + 1) * (16 ^ q + 1))) =
        10000 * 17 * (16 * 16 ^ (p * q) + 16) := by
      calc 100 * 16 * V * (100 * ((16 ^ p + 1) * (16 ^ q + 1)))
          = 10000 * 16 * ((16 ^ p + 1) * (16 ^ q + 1) * V) := by ring
        _ = 10000 * 16 * ((16 ^ (p * q) + 1) * 17) := by rw [← hV]
        _ = 10000 * 17 * (16 * 16 ^ (p * q) + 16) := by ring
    rw [hR]; rw [hpowV] at hL
    exact hL.trans (by omega)
  have hV_hi_strict : 16 * V ≤ 17 * 2 ^ dV := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (16 ^ p + 1) * (16 ^ q + 1) by positivity)
    have hL : 16 * V * ((16 ^ p + 1) * (16 ^ q + 1)) = 17 * (2 ^ dV * 16 ^ (p + q)) + 272 := by
      rw [hpowV]
      calc 16 * V * ((16 ^ p + 1) * (16 ^ q + 1))
          = 16 * ((16 ^ p + 1) * (16 ^ q + 1) * V) := by ring
        _ = 16 * ((16 ^ (p * q) + 1) * 17) := by rw [← hV]
        _ = 17 * (16 * 16 ^ (p * q)) + 272 := by ring
    have hR : 17 * 2 ^ dV * ((16 ^ p + 1) * (16 ^ q + 1)) =
        17 * (2 ^ dV * 16 ^ (p + q)) + 17 * 2 ^ dV * (16 ^ p + 16 ^ q + 1) := by
      rw [pow_add]; ring
    have h2dV : 1 ≤ 2 ^ dV := Nat.one_le_two_pow
    have hbig : 272 ≤ 17 * 2 ^ dV * (16 ^ p + 16 ^ q + 1) := by nlinarith
    rw [hL, hR]; linarith
  -- Bounds on W
  have hW_lo : 2 ^ dW < W := by rw [edW]; exact hWb.1
  have hW_hi : 100 * W ≤ 101 * 2 ^ dW := by rw [edW]; exact hWb.2
  have hWn := near_of hW_lo hW_hi
  -- Bounds on T = c1 * c2 * c3
  set E := dV + dW
  have hsum : E + 4 ≤ 4 * m := by
    have h1 := expo_le (p := p) (q := q) (k := k) (by omega) (by omega) (by omega)
    have hE : E + 4 = 4 * (1 + D1 + p * D2) := by dsimp only [E, dV, dW]; ring
    rw [hE]
    calc 4 * (1 + D1 + p * D2) ≤ 4 * (p * q * k) := Nat.mul_le_mul_left 4 h1
      _ ≤ 4 * m := Nat.mul_le_mul_left 4 mle
  set dT := 4 * m - (E + 4)
  have h4m : 4 * m = E + dT + 4 := by omega
  have h2m : 2 ^ (4 * m) = 16 * 2 ^ E * 2 ^ dT := by
    rw [h4m, pow_add, pow_add, show (2 : ℕ) ^ 4 = 16 by rfl]; ring
  have hVW_hi : 100 * 16 * (17 * V * W) ≤ 101 * 289 * 2 ^ E := by
    rw [show E = dV + dW from rfl, pow_add]
    have hmul := Nat.mul_le_mul hV_hi_strict hW_hi
    calc 100 * 16 * (17 * V * W) = 17 * (16 * V * (100 * W)) := by ring
      _ ≤ 17 * (17 * 2 ^ dV * (101 * 2 ^ dW)) := Nat.mul_le_mul_left 17 hmul
      _ = 101 * 289 * (2 ^ dV * 2 ^ dW) := by ring
  have hVW_lo : 99 * 289 * 2 ^ E ≤ 100 * 16 * (17 * V * W) := by
    rw [show E = dV + dW from rfl, pow_add]
    have hmul := Nat.mul_le_mul hV_lo hW_lo.le
    calc 99 * 289 * (2 ^ dV * 2 ^ dW) = 17 * (99 * 17 * 2 ^ dV * 2 ^ dW) := by ring
      _ ≤ 17 * (100 * 16 * V * W) := Nat.mul_le_mul_left 17 hmul
      _ = 100 * 16 * (17 * V * W) := by ring
  have hVW_pos : 0 < 100 * 16 * (17 * V * W) :=
    lt_of_lt_of_le (show 0 < 99 * 289 * 2 ^ E by positivity) hVW_lo
  set T := c1 * c2 * c3
  have hVWT : 17 * V * W * T = 16 * 2 ^ E * 2 ^ dT + 1 := by
    rw [← h2m, ← hprod]; ring
  have hT_lo : 97 * 256 * 2 ^ dT ≤ 100 * 289 * T := by
    apply Nat.le_of_mul_le_mul_left _ hVW_pos
    have h1 : 100 * 16 * (17 * V * W) * (97 * 256 * 2 ^ dT) ≤
        9797 * 289 * 256 * (2 ^ E * 2 ^ dT) := by
      calc 100 * 16 * (17 * V * W) * (97 * 256 * 2 ^ dT)
          ≤ 101 * 289 * 2 ^ E * (97 * 256 * 2 ^ dT) := Nat.mul_le_mul_right _ hVW_hi
        _ = 9797 * 289 * 256 * (2 ^ E * 2 ^ dT) := by ring
    have h2 : 100 * 16 * (17 * V * W) * (100 * 289 * T) =
        10000 * 289 * 256 * (2 ^ E * 2 ^ dT) + 160000 * 289 := by
      calc 100 * 16 * (17 * V * W) * (100 * 289 * T)
          = 10000 * 16 * 289 * (17 * V * W * T) := by ring
        _ = 10000 * 16 * 289 * (16 * 2 ^ E * 2 ^ dT + 1) := by rw [hVWT]
        _ = 10000 * 289 * 256 * (2 ^ E * 2 ^ dT) + 160000 * 289 := by ring
    rw [h2]
    exact h1.trans ((Nat.mul_le_mul_right (2 ^ E * 2 ^ dT) (by norm_num : 9797 * 289 * 256 ≤ 10000 * 289 * 256)).trans (Nat.le_add_right _ _))
  have hT_hi : 100 * 289 * T ≤ 103 * 256 * 2 ^ dT := by
    apply Nat.le_of_mul_le_mul_left _ hVW_pos
    have h1 : 100 * 16 * (17 * V * W) * (100 * 289 * T) =
        10000 * 289 * 256 * (2 ^ E * 2 ^ dT) + 160000 * 289 := by
      calc 100 * 16 * (17 * V * W) * (100 * 289 * T)
          = 10000 * 16 * 289 * (17 * V * W * T) := by ring
        _ = 10000 * 16 * 289 * (16 * 2 ^ E * 2 ^ dT + 1) := by rw [hVWT]
        _ = 10000 * 289 * 256 * (2 ^ E * 2 ^ dT) + 160000 * 289 := by ring
    have h2 : 10197 * 289 * 256 * (2 ^ E * 2 ^ dT) ≤
        100 * 16 * (17 * V * W) * (103 * 256 * 2 ^ dT) := by
      calc 10197 * 289 * 256 * (2 ^ E * 2 ^ dT)
          = 99 * 289 * 2 ^ E * (103 * 256 * 2 ^ dT) := by ring
        _ ≤ 100 * 16 * (17 * V * W) * (103 * 256 * 2 ^ dT) := Nat.mul_le_mul_right _ hVW_lo
    have hEdT : 16 ≤ 2 ^ E * 2 ^ dT := by
      rw [← pow_add]
      have hge4 : 4 ≤ E + dT := by
        have hm11 : 11 ≤ m := le_trans hp11 (Nat.le_of_dvd m0 pd)
        generalize E + dT = s at h4m ⊢
        omega
      exact le_trans (by norm_num : 16 = 2 ^ 4).le (Nat.pow_le_pow_right (by norm_num) hge4)
    rw [h1]
    have hstep : 10000 * 289 * 256 * (2 ^ E * 2 ^ dT) + 160000 * 289 ≤
        10197 * 289 * 256 * (2 ^ E * 2 ^ dT) := by
      have h3 : 160000 * 289 ≤ 197 * 289 * 256 * (2 ^ E * 2 ^ dT) :=
        (by norm_num : 160000 * 289 ≤ 197 * 289 * 256 * 16).trans (Nat.mul_le_mul_left _ hEdT)
      calc 10000 * 289 * 256 * (2 ^ E * 2 ^ dT) + 160000 * 289
          ≤ 10000 * 289 * 256 * (2 ^ E * 2 ^ dT) + 197 * 289 * 256 * (2 ^ E * 2 ^ dT) :=
            Nat.add_le_add_left h3 _
        _ = 10197 * 289 * 256 * (2 ^ E * 2 ^ dT) := by ring
    exact hstep.trans h2
  refine ⟨V, W, T, dV, dW, dT, hprod, hV_lo, ?_, hWn.1, hWn.2, hW_lo, hT_lo, hT_hi⟩
  calc 100 * 16 * V = 100 * (16 * V) := by ring
    _ ≤ 100 * (17 * 2 ^ dV) := Nat.mul_le_mul_left 100 hV_hi_strict
    _ = 100 * 17 * 2 ^ dV := by ring
    _ ≤ 101 * 17 * 2 ^ dV := Nat.mul_le_mul_right _ (by norm_num)

-- Section 5. Saturated e = 19 balance, 2-adic splitting, and main theorem.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3 (setup3 strip_subset3)

private theorem saturated_19 {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (nineteen : n.factorization 3 = 19)
    (forced : ∀ p ∈ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) ∧ 17 ∈ P ∧
      (2 ^ padicValNat 2 n + 1) * 2 ^ 23 * (∏ p ∈ P, (p + 1)) =
        2 ^ (padicValNat 2 n + 1) * 3 ^ 14 * (∏ p ∈ P, p) := by
  let Q := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  let F : Finset ℕ := {5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917}
  obtain ⟨hQ, h3, eq⟩ := setup3 perfect unique
  change (∀ p ∈ Q, p.Prime ∧ p ≠ 2) at hQ
  change 3 ∉ Q at h3
  change (2 ^ padicValNat 2 n + 1) * (1 + 3 ^ n.factorization 3) * (∏ p ∈ Q, (p + 1)) =
    2 ^ (padicValNat 2 n + 1) * 3 ^ n.factorization 3 * (∏ p ∈ Q, p) at eq
  have primes : ∀ p ∈ F, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p hp
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have sub : F ⊆ Q := by
    intro p hp
    obtain ⟨pr, no2, no3⟩ := primes p hp
    have hd : p ∣ n := forced p (by
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨no2, Nat.mem_primeFactors.mpr ⟨pr, hd, perfect.2.ne'⟩⟩,
       by simpa using no3⟩
  have h17Q : 17 ∈ Q := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_primeFactors.mpr
      ⟨by norm_num, forced 17 (by decide), perfect.2.ne'⟩⟩, by decide⟩
  have h17P : 17 ∈ Q \ F := Finset.mem_sdiff.mpr ⟨h17Q, by decide⟩
  rw [nineteen] at eq
  have stripped := strip_subset3 sub eq
  have plusOne : (∏ p ∈ F, (p + 1)) = 92672459919914434560 := by decide +kernel
  have prodF : (∏ p ∈ F, p) = 52839458385951682445 := by decide +kernel
  rw [plusOne, prodF] at stripped
  refine ⟨Q \ F, fun p hp => ⟨(hQ p (Finset.sdiff_subset hp)).1,
    (hQ p (Finset.sdiff_subset hp)).2, fun e => h3 (e ▸ Finset.sdiff_subset hp)⟩, h17P, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 12839988387786258834135)
  calc 12839988387786258834135 * ((2 ^ padicValNat 2 n + 1) * 2 ^ 23 * (∏ p ∈ Q \ F, (p + 1)))
      = (2 ^ padicValNat 2 n + 1) * ((1 + 3 ^ 19) * 92672459919914434560) * (∏ p ∈ Q \ F, (p + 1)) := by ring
    _ = 2 ^ (padicValNat 2 n + 1) * (3 ^ 19 * 52839458385951682445) * (∏ p ∈ Q \ F, p) := stripped
    _ = 12839988387786258834135 * (2 ^ (padicValNat 2 n + 1) * 3 ^ 14 * (∏ p ∈ Q \ F, p)) := by ring

private theorem saturated_19_weight {a : ℕ} {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime)
    (bal : (2 ^ a + 1) * 2 ^ 23 * (∏ p ∈ P, (p + 1)) = 2 ^ (a + 1) * 3 ^ 14 * (∏ p ∈ P, p)) :
    (∏ p ∈ P, ((p : ℚ) + 1) / p) ≤ 4782969 / 4194304 := by
  rw [weight_of_balance pr (by positivity) bal]
  push_cast
  apply (div_le_iff₀ (by positivity)).2
  norm_num [pow_succ]
  linarith

private theorem mod_two_mul_of_odd_mul {a d u : ℕ} (hu : Odd u) (heq : a = d * u) :
    a % (2 * d) = d := by
  rcases hu with ⟨k, rfl⟩
  have h1 : d * (2 * k + 1) = (2 * d) * k + d := by ring
  rw [heq, h1, Nat.mul_add_mod]
  by_cases hd : d = 0
  · subst hd; simp
  · exact Nat.mod_eq_of_lt (by omega)

set_option maxRecDepth 4000 in
private lemma excl_mem {x : ℕ}
    (hx : x ∈ ({2, 5, 7, 8, 9, 12, 16, 20, 28, 32, 64} : Finset ℕ)) :
    x ∈ ({2, 5, 6, 7, 8, 9, 15, 16, 17, 21, 10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ) := by
  fin_cases hx <;> decide

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3.H3 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max 21 (max A1 (max A2 A3)), fun n hn hs he hD hF hor => ?_⟩
  by_cases ha21 : padicValNat 2 n ≤ 21
  · exact ha21.trans (le_max_left _ _)
  have ha22 : 22 ≤ padicValNat 2 n := by omega
  obtain ⟨P, pr, h17P, bal⟩ := saturated_19 hn hs he hF
  set a := padicValNat 2 n with ha_def
  have hW : (∏ p ∈ P, ((p : ℚ) + 1) / p) ≤ 4782969 / 4194304 :=
    saturated_19_weight (fun p hp => (pr p hp).1) bal
  have ha0 : a ≠ 0 := by omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set t := padicValNat 2 a
  set m := a / 2 ^ t
  have h2t_dvd : 2 ^ t ∣ a := pow_padicValNat_dvd
  have ha_eq : a = 2 ^ t * m := (Nat.mul_div_cancel' h2t_dvd).symm
  have hm_odd : Odd m := by
    have hnd : ¬ 2 ∣ m := by
      intro ⟨k, hk⟩
      have hsucc : 2 ^ (t + 1) ∣ a := ⟨k, by rw [pow_succ, ha_eq, hk]; ring⟩
      have := (padicValNat_dvd_iff_le ha0).mp hsucc
      omega
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ho
    · exact absurd ⟨k, by omega⟩ hnd
    · exact ho
  have hnot_t : ∀ r ∈ ({1, 3, 4, 5, 6} : Finset ℕ), t ≠ r := by
    intro r hr htr
    have h2r : 2 ^ r ∈ ({2, 5, 7, 8, 9, 12, 16, 20, 28, 32, 64} : Finset ℕ) := by
      fin_cases hr <;> decide
    have hd_mem := excl_mem h2r
    rw [← htr] at hd_mem
    exact hD (2 ^ t) hd_mem (mod_two_mul_of_odd_mul hm_odd ha_eq)
  have ht_cases : t = 0 ∨ t = 2 ∨ 7 ≤ t := by
    by_contra h
    push_neg at h
    obtain ⟨h0, h2, h7⟩ := h
    have ht1 : t = 1 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
    rcases ht1 with ht | ht | ht | ht | ht <;>
      exact hnot_t _ (by decide) ht
  rcases ht_cases with ht0 | ht2 | ht7
  · -- Case 1: t = 0 (a is odd).
    have ha_odd : Odd a := by rw [ha_eq, ht0, pow_zero, one_mul]; exact hm_odd
    have hnot_odd_dvd : ∀ d ∈ ({5, 7, 9} : Finset ℕ), ¬ d ∣ a := by
      intro d hd ⟨u, hu⟩
      have huo : Odd u := ha_odd.of_dvd_nat ⟨d, by rw [hu, mul_comm]⟩
      have hd_sub : d ∈ ({2, 5, 7, 8, 9, 12, 16, 20, 28, 32, 64} : Finset ℕ) := by
        fin_cases hd <;> decide
      exact hD d (excl_mem hd_sub) (mod_two_mul_of_odd_mul huo hu)
    have h5nd : ¬ 5 ∣ a := hnot_odd_dvd 5 (by decide)
    have h7nd : ¬ 7 ∣ a := hnot_odd_dvd 7 (by decide)
    have h9nd : ¬ 9 ∣ a := hnot_odd_dvd 9 (by decide)
    have hprime_ge11 : ∀ p, p.Prime → p ≠ 3 → p ∣ a → 11 ≤ p := by
      intro p hp hp3 hpa
      have hpo : Odd p := ha_odd.of_dvd_nat hpa
      by_contra hlt
      have h2 := hp.two_le
      interval_cases p
      · exact absurd hpo (by decide)
      · exact hp3 rfl
      · norm_num at hp
      · exact h5nd hpa
      · norm_num at hp
      · exact h7nd hpa
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
    by_cases h3a : 3 ∣ a
    · obtain ⟨u, hu⟩ := h3a
      have huo : Odd u := ha_odd.of_dvd_nat ⟨3, by rw [hu, mul_comm]⟩
      have hu3 : ¬ 3 ∣ u := fun ⟨v, hv⟩ => h9nd ⟨v, by rw [hu, hv]; ring⟩
      have hu8 : 8 ≤ u := by omega
      obtain ⟨p, pp, pd⟩ := Nat.exists_prime_and_dvd (by omega : u ≠ 1)
      have hp3 : p ≠ 3 := fun h => hu3 (h ▸ pd)
      have hp11 : 11 ≤ p := hprime_ge11 p pp hp3 (pd.trans ⟨3, by rw [hu, mul_comm]⟩)
      obtain ⟨k, hk⟩ := pd
      by_cases hk1 : k = 1
      · subst hk1
        have h1 := hA1 n hn hs he hD hF hor ha_odd (Or.inr (Or.inl ⟨p, pp, hp11, by omega⟩))
        exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
      · have hko : Odd k := huo.of_dvd_nat ⟨p, by rw [hk, mul_comm]⟩
        have hk3 : ¬ 3 ∣ k := fun h => hu3 (h.trans ⟨p, by rw [hk, mul_comm]⟩)
        obtain ⟨q, qp, qd⟩ := Nat.exists_prime_and_dvd hk1
        have hq3 : q ≠ 3 := fun h => hk3 (h ▸ qd)
        have hq11 : 11 ≤ q := hprime_ge11 q qp hq3
          (qd.trans (⟨p, by rw [hk, mul_comm]⟩ : k ∣ u) |>.trans ⟨3, by rw [hu, mul_comm]⟩)
        have hk11 : 11 ≤ k := le_trans hq11 (Nat.le_of_dvd hko.pos qd)
        have hpo : Odd p := huo.of_dvd_nat ⟨k, hk⟩
        obtain ⟨U, V, W, T, dU, dV, dW, hfac, loU, hiU, loV, hiV, loW, hiW, overW⟩ :=
          factor_odd_mul3 hpo hp11 hko hk11 hk3
        have ha_eq3 : a = 3 * (p * k) := by rw [hu, hk]
        rw [ha_eq3] at bal
        have bal' : U * (V * (W * (2 ^ 23 * T))) * (∏ p ∈ P, (p + 1)) =
            2 ^ (3 * (p * k) + 1) * 3 ^ 12 * (∏ p ∈ P, p) := by
          apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 9)
          calc 9 * (U * (V * (W * (2 ^ 23 * T))) * (∏ p ∈ P, (p + 1)))
              = (9 * (U * (V * (W * T)))) * 2 ^ 23 * (∏ p ∈ P, (p + 1)) := by ring
            _ = (2 ^ (3 * (p * k)) + 1) * 2 ^ 23 * (∏ p ∈ P, (p + 1)) := by rw [hfac]
            _ = 2 ^ (3 * (p * k) + 1) * 3 ^ 14 * (∏ p ∈ P, p) := bal
            _ = 9 * (2 ^ (3 * (p * k) + 1) * 3 ^ 12 * (∏ p ∈ P, p)) := by ring
        exact (odd_three_pool_obstruction_19 pr h17P (by norm_num) bal' hW
          loU hiU loV hiV loW hiW overW).elim
    · have hmin : ∀ p, p.Prime → p ∣ a → 11 ≤ p :=
        fun p hp hpa => hprime_ge11 p hp (fun h => h3a (h ▸ hpa)) hpa
      by_cases hsh : a = 1 ∨ (∃ p k : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ k ∧ a = p ^ k) ∨
          (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ a = p * q)
      · rcases hsh with h1 | ⟨p, k, pp, _, hk1, heq⟩ | ⟨p, q, pp, qp, _, _, hpq, heq⟩
        · omega
        · have hp11 : 11 ≤ p := hmin p pp (by rw [heq]; exact dvd_pow_self p (by omega))
          have h1 := hA1 n hn hs he hD hF hor ha_odd (Or.inl ⟨p, k, pp, hp11, hk1, heq⟩)
          exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
        · have hp11 : 11 ≤ p := hmin p pp ⟨q, heq⟩
          have hq11 : 11 ≤ q := hmin q qp ⟨p, by rw [heq, mul_comm]⟩
          have h1 := hA1 n hn hs he hD hF hor ha_odd (Or.inr (Or.inr ⟨p, q, pp, qp, hp11, hq11, hpq, heq⟩))
          exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
      · obtain ⟨U, V, W, T, dU, dV, dW, hfac, loU, hiU, loV, hiV, loW, hiW, overW⟩ :=
          factor_odd_no3 ha_odd hmin hsh
        have bal' : U * (V * (W * (2 ^ 23 * T))) * (∏ p ∈ P, (p + 1)) =
            2 ^ (a + 1) * 3 ^ 13 * (∏ p ∈ P, p) := by
          apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3)
          calc 3 * (U * (V * (W * (2 ^ 23 * T))) * (∏ p ∈ P, (p + 1)))
              = (3 * (U * (V * (W * T)))) * 2 ^ 23 * (∏ p ∈ P, (p + 1)) := by ring
            _ = (2 ^ a + 1) * 2 ^ 23 * (∏ p ∈ P, (p + 1)) := by rw [hfac]
            _ = 2 ^ (a + 1) * 3 ^ 14 * (∏ p ∈ P, p) := bal
            _ = 3 * (2 ^ (a + 1) * 3 ^ 13 * (∏ p ∈ P, p)) := by ring
        exact (odd_three_pool_obstruction_19 pr h17P (by norm_num) bal' hW
          loU hiU loV hiV loW hiW overW).elim
  · -- Case 2: t = 2 (a = 4 * m with m odd).
    have ha4 : a = 4 * m := by rw [ha_eq, ht2]; norm_num
    have hnot_m_dvd : ∀ p ∈ ({3, 5, 7} : Finset ℕ), ¬ p ∣ m := by
      intro p hp ⟨u, hu⟩
      have huo : Odd u := hm_odd.of_dvd_nat ⟨p, by rw [hu, mul_comm]⟩
      have h4p_sub : 4 * p ∈ ({2, 5, 7, 8, 9, 12, 16, 20, 28, 32, 64} : Finset ℕ) := by
        fin_cases hp <;> decide
      exact hD (4 * p) (excl_mem h4p_sub) (mod_two_mul_of_odd_mul huo (by rw [ha4, hu]; ring))
    have hmin : ∀ p, p.Prime → p ∣ m → 11 ≤ p := by
      intro p hp hpm
      have hpo : Odd p := hm_odd.of_dvd_nat hpm
      by_contra hlt
      have h2 := hp.two_le
      interval_cases p
      · exact absurd hpo (by decide)
      · exact hnot_m_dvd 3 (by decide) hpm
      · norm_num at hp
      · exact hnot_m_dvd 5 (by decide) hpm
      · norm_num at hp
      · exact hnot_m_dvd 7 (by decide) hpm
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
    by_cases hsh : m = 1 ∨ (∃ p k : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ k ∧ m = p ^ k) ∨
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ m = p * q)
    · rcases hsh with h1 | ⟨p, k, pp, _, hk1, heq⟩ | ⟨p, q, pp, qp, _, _, hpq, heq⟩
      · omega
      · have hp11 : 11 ≤ p := hmin p pp (by rw [heq]; exact dvd_pow_self p (by omega))
        have h2 := hA2 n hn hs he hD hF hor ⟨m, hm_odd, ha4, Or.inl ⟨p, k, pp, hp11, hk1, heq⟩⟩
        exact h2.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      · have hp11 : 11 ≤ p := hmin p pp ⟨q, heq⟩
        have hq11 : 11 ≤ q := hmin q qp ⟨p, by rw [heq, mul_comm]⟩
        have h2 := hA2 n hn hs he hD hF hor ⟨m, hm_odd, ha4, Or.inr ⟨p, q, pp, qp, hp11, hq11, hpq, heq⟩⟩
        exact h2.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    · obtain ⟨V, W, T, dV, dW, dT, hfac, loV, hiV, loW, hiW, overW, loT, hiT⟩ :=
        factor_four_m hm_odd hmin hsh
      rw [ha4] at bal
      set P' := P.erase 17
      have hW' : (∏ p ∈ P', ((p : ℚ) + 1) / p) ≤ 9034497 / 8388608 :=
        weight_le_no17 (Finset.erase_subset 17 P) (fun p hp => (pr p hp).1) h17P (Finset.notMem_erase 17 P) hW
      have bal' : V * (W * (2 ^ 24 * T)) * (∏ p ∈ P', (p + 1)) =
          2 ^ (4 * m + 1) * 3 ^ 12 * (∏ p ∈ P', p) := by
        rw [← Finset.mul_prod_erase P (fun p => p + 1) h17P,
            ← Finset.mul_prod_erase P (fun p => p) h17P] at bal
        apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 17 * 9)
        calc 17 * 9 * (V * (W * (2 ^ 24 * T)) * (∏ p ∈ P', (p + 1)))
            = (17 * (V * (W * T))) * 2 ^ 23 * ((17 + 1) * (∏ p ∈ P', (p + 1))) := by ring
          _ = (2 ^ (4 * m) + 1) * 2 ^ 23 * ((17 + 1) * (∏ p ∈ P', (p + 1))) := by rw [hfac]
          _ = 2 ^ (4 * m + 1) * 3 ^ 14 * (17 * (∏ p ∈ P', p)) := bal
          _ = 17 * 9 * (2 ^ (4 * m + 1) * 3 ^ 12 * (∏ p ∈ P', p)) := by ring
      have scaleLo : 97 * 256 * 2 ^ (dT + 24) ≤ 100 * 289 * (2 ^ 24 * T) := by
        calc 97 * 256 * 2 ^ (dT + 24) = 2 ^ 24 * (97 * 256 * 2 ^ dT) := by rw [pow_add]; ring
          _ ≤ 2 ^ 24 * (100 * 289 * T) := Nat.mul_le_mul_left (2 ^ 24) loT
          _ = 100 * 289 * (2 ^ 24 * T) := by ring
      have scaleHi : 100 * 289 * (2 ^ 24 * T) ≤ 103 * 256 * 2 ^ (dT + 24) := by
        calc 100 * 289 * (2 ^ 24 * T) = 2 ^ 24 * (100 * 289 * T) := by ring
          _ ≤ 2 ^ 24 * (103 * 256 * 2 ^ dT) := Nat.mul_le_mul_left (2 ^ 24) hiT
          _ = 103 * 256 * 2 ^ (dT + 24) := by rw [pow_add]; ring
      exact (four_m_obstruction_19 (fun p hp => pr p (Finset.mem_of_mem_erase hp)) bal' hW'
        loV hiV loW hiW overW scaleLo scaleHi).elim
  · -- Case 3: t >= 7 (s = 2^t >= 128).
    by_cases hsh : m = 1 ∨ (∃ p k : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ k ∧ m = p ^ k) ∨
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ m = p * q)
    · have h3 := hA3 n hn hs he hD hF hor ⟨t, m, ht7, hm_odd, ha_eq, hsh⟩
      exact h3.trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    · have hs8 : 8 ≤ 2 ^ t := le_trans (by norm_num : 8 = 2 ^ 3).le (Nat.pow_le_pow_right (by norm_num) (by omega))
      obtain ⟨U, V, W, T, dU, dV, dW, hfac, loU, hiU, overU, loV, hiV, overV, loW, hiW, overW⟩ :=
        factor_even_large hs8 hm_odd hsh
      rw [ha_eq] at bal
      have bal' : U * (V * (W * (2 ^ 23 * T))) * (∏ p ∈ P, (p + 1)) =
          2 ^ (2 ^ t * m + 1) * 3 ^ 14 * (∏ p ∈ P, p) := by
        rw [← hfac] at bal
        simpa only [mul_assoc, mul_left_comm, mul_comm] using bal
      exact (four_pool_obstruction_19 pr h17P bal' hW
        loU hiU overU loV hiV overV loW hiW overW).elim

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3_H3_R2
