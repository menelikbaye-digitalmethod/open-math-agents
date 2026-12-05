import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R2

/-!
# Source-and-weight split for odd-valuation regular primes

Among non-Mersenne simple odd primes `p` of a unitary perfect number with `good p`
and odd dyadic valuation `w p = v₂(p + 1)`, every prime is supplied by either
another non-Mersenne simple prime `q > p`, or one of the two power factors
`2^a + 1` and `1 + z^e`.

- When `w p = 1`, each power-supplied prime contributes `1`, reducing its dyadic
  mass to a cardinality bound (`H1`).
- Ordinary-source primes have a larger donor `q ∈ S` (`H2`).
- When `w p ≥ 3`, quadratic reciprocity excludes `2^a + 1`, forces `e` to be odd,
  and excludes `z ∣ p + 1`. Consequently `p + 1` has a simple prime divisor
  `r ∈ P` with `r % 3 = 1`, `r < p`, and neither power factor divides `r`.
  Divisors of `1 + z` contribute at most `22` to the dyadic sum since `z < 2100`,
  leaving only divisors of `(1 + z^e) / (1 + z)` (`H3`).
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H2.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H2.R2.H1
-- Credit: @agentcarlosian

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R2_H1_R1

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow)

/-- A prime congruent to 7 modulo 8 cannot divide `2^a + 1`. -/
private theorem no_binary_source {p a : ℕ} (hp : p.Prime) (residue : p % 8 = 7) :
    ¬ p ∣ 2 ^ a + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have sq := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).2 (Or.inr residue)
  intro hd
  have eq := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at eq
  have neg : (2 : ZMod p) ^ a = -1 := by linear_combination eq
  exact ZMod.exists_sq_eq_neg_one_iff.mp (neg ▸ sq.pow a) (by omega)

/-- Quadratic reciprocity excludes a prime with `p % 4 = 3` and `z ∣ p + 1`
from dividing `1 + z^e`. -/
private theorem no_core_source {p z e : ℕ} (hp : p.Prime) (hz : z.Prime)
    (hz2 : z ≠ 2) (hpz : p ≠ z) (four : p % 4 = 3) (hit : z ∣ p + 1) : ¬ p ∣ 1 + z ^ e := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact z.Prime := ⟨hz⟩
  have negp : (p : ZMod z) = -1 := by
    have eq := (ZMod.natCast_eq_zero_iff _ _).2 hit
    push_cast at eq
    linear_combination eq
  have sq : IsSquare (z : ZMod p) := by
    by_cases zone : z % 4 = 1
    · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := z) (q := p) zone (by omega)).mp
      rw [negp]
      exact ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    · have := hz.odd_of_ne_two hz2
      have zthree : z % 4 = 3 := by obtain ⟨k, hk⟩ := this; omega
      apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three four zthree hpz).mpr
      rw [negp]
      exact fun h => ZMod.exists_sq_eq_neg_one_iff.mp h zthree
  intro hd
  have eq := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at eq
  have neg : (z : ZMod p) ^ e = -1 := by linear_combination eq
  exact ZMod.exists_sq_eq_neg_one_iff.mp (neg ▸ sq.pow e) four

/-- A prime with `p % 4 = 3` dividing `1 + z^e` forces `e` to be odd. -/
private theorem odd_exp_of_mod_four_eq_three {p z e : ℕ} (hp : p.Prime)
    (four : p % 4 = 3) (hd : p ∣ 1 + z ^ e) : Odd e := by
  let : Fact p.Prime := ⟨hp⟩
  rcases Nat.even_or_odd e with ⟨k, hk⟩ | hodd
  · exfalso
    have eq := (ZMod.natCast_eq_zero_iff _ _).2 hd
    push_cast at eq
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(z : ZMod p) ^ k, ?_⟩
      have he : (z : ZMod p) ^ e = (z : ZMod p) ^ k * (z : ZMod p) ^ k := by
        rw [hk, pow_add]
      linear_combination -eq + he
    exact ZMod.exists_sq_eq_neg_one_iff.mp hsq four
  · exact hodd

/-- For odd `e`, `1 + z` divides `1 + z^e`. -/
private theorem succ_dvd_succ_pow_odd {z e : ℕ} (he : Odd e) : 1 + z ∣ 1 + z ^ e := by
  obtain ⟨k, rfl⟩ := he
  cases z with
  | zero => simp
  | succ m =>
    have hz1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
    have hd1 : 1 + (m + 1) ∣ (m + 1) ^ 2 - 1 := by
      refine ⟨m, ?_⟩
      zify [hz1]
      ring
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 : (m + 1) ^ 2 - 1 ≤ (m + 1) ^ 2 * (1 + (m + 1) ^ (2 * k + 1)) := by
        have hle : (m + 1) ^ 2 ≤ (m + 1) ^ 2 * (1 + (m + 1) ^ (2 * k + 1)) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hstep : 1 + (m + 1) ^ (2 * (k + 1) + 1) =
          (m + 1) ^ 2 * (1 + (m + 1) ^ (2 * k + 1)) - ((m + 1) ^ 2 - 1) := by
        zify [hz1, h2]
        ring
      rw [hstep]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right ih _) hd1

/-- A prime dividing `1 + z^e` (with `e` odd) but not `1 + z` divides `(1 + z^e) / (1 + z)`. -/
private theorem dvd_quot_of_odd_pow {p z e : ℕ} (hp : p.Prime) (he : Odd e)
    (hnd : ¬ p ∣ 1 + z) (hd : p ∣ 1 + z ^ e) : p ∣ (1 + z ^ e) / (1 + z) := by
  have hmul : (1 + z) * ((1 + z ^ e) / (1 + z)) = 1 + z ^ e :=
    Nat.mul_div_cancel' (succ_dvd_succ_pow_odd he)
  rw [← hmul] at hd
  exact (hp.dvd_mul.mp hd).resolve_left hnd

/-- The dyadic valuations of distinct primes dividing `1 + z` (with `z < 2100`) sum to at most 22. -/
private theorem sum_w_dvd_succ_le {F : Finset ℕ} {z : ℕ} (hz : z < 2100)
    (hF : ∀ p ∈ F, p.Prime ∧ p ∣ 1 + z) :
    F.sum (fun p => (p + 1).factorization 2) ≤ 22 := by
  have hprod_dvd : (∏ p ∈ F, p) ∣ 1 + z :=
    Finset.prod_primes_dvd (1 + z) (fun p hp => (hF p hp).1.prime) (fun p hp => (hF p hp).2)
  have hprod_le : ∏ p ∈ F, p ≤ 1 + z := Nat.le_of_dvd (by omega : 0 < 1 + z) hprod_dvd
  have hpow_le : 2 ^ F.sum (fun p => (p + 1).factorization 2) ≤ (∏ p ∈ F, p) ^ 2 := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow]
    refine Finset.prod_le_prod' (fun p hp => ?_)
    have hpr := (hF p hp).1
    have hdvd : 2 ^ (p + 1).factorization 2 ∣ p + 1 := Nat.ordProj_dvd (p + 1) 2
    have hle1 : 2 ^ (p + 1).factorization 2 ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hdvd
    have hle2 : p + 1 ≤ p ^ 2 := by nlinarith [hpr.two_le]
    exact hle1.trans hle2
  have hlt : 2 ^ F.sum (fun p => (p + 1).factorization 2) < 2 ^ 23 := by
    calc
      2 ^ F.sum (fun p => (p + 1).factorization 2) ≤ (∏ p ∈ F, p) ^ 2 := hpow_le
      _ ≤ (1 + z) ^ 2 := Nat.pow_le_pow_left hprod_le 2
      _ ≤ 2100 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ < 2 ^ 23 := by norm_num
  have hlt_exp : F.sum (fun p => (p + 1).factorization 2) < 23 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  omega

/-- Cardinality bound for weight-one regular primes supplied by `2^a + 1` or `1 + z^e`. -/
def H1 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
    let w := fun p : ℕ => (p + 1).factorization 2
    let S := P.filter fun p => p + 1 ≠ 2 ^ w p
    let good := fun p : ℕ => p % 3 = 1 ∧ ∀ q ∈ (ordCompl[z] (ordCompl[2] (p + 1))).primeFactors, q % 3 = 1
    (S.filter (fun p => good p ∧ w p = 1 ∧ (p ∣ 2 ^ n.factorization 2 + 1 ∨ p ∣ 1 + z ^ n.factorization z))).card ≤ C

/-- Dyadic mass bound for odd-weight regular primes supplied by a larger non-Mersenne prime. -/
def H2 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
    let w := fun p : ℕ => (p + 1).factorization 2
    let S := P.filter fun p => p + 1 ≠ 2 ^ w p
    let good := fun p : ℕ => p % 3 = 1 ∧ ∀ q ∈ (ordCompl[z] (ordCompl[2] (p + 1))).primeFactors, q % 3 = 1
    (S.filter (fun p => good p ∧ Odd (w p) ∧ ∃ q ∈ S, p < q ∧ p ∣ q + 1)).sum w ≤ C

/-- Dyadic mass bound for high odd-weight regular primes dividing `(1 + z^e) / (1 + z)` at odd `e`,
carrying a smaller `1 mod 3` prime factor of `p + 1` disjoint from both power sources. -/
def H3 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
    let w := fun p : ℕ => (p + 1).factorization 2
    let S := P.filter fun p => p + 1 ≠ 2 ^ w p
    let good := fun p : ℕ => p % 3 = 1 ∧ ∀ q ∈ (ordCompl[z] (ordCompl[2] (p + 1))).primeFactors, q % 3 = 1
    (S.filter (fun p => good p ∧ Odd (w p) ∧ 3 ≤ w p ∧ Odd (n.factorization z) ∧ ¬ z ∣ p + 1 ∧
      ¬ p ∣ 1 + z ∧ p ∣ (1 + z ^ n.factorization z) / (1 + z) ∧
      ∃ r ∈ P, r % 3 = 1 ∧ r < p ∧ r ∣ p + 1 ∧
        ¬ r ∣ 2 ^ n.factorization 2 + 1 ∧ ¬ r ∣ 1 + z ^ n.factorization z)).sum w ≤ C

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R2.H1 := by
  rintro ⟨C1, hC1⟩ ⟨C2, hC2⟩ ⟨C3, hC3⟩
  refine ⟨C1 + C2 + C3 + 22, ?_⟩
  intro n hn z hz hlo hhi hrep hmod h5 h7
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  let w := fun p : ℕ => (p + 1).factorization 2
  let S := P.filter fun p => p + 1 ≠ 2 ^ w p
  let good := fun p : ℕ => p % 3 = 1 ∧ ∀ q ∈ (ordCompl[z] (ordCompl[2] (p + 1))).primeFactors, q % 3 = 1
  have b1 := hC1 n hn z hz hlo hhi hrep hmod h5 h7
  have b2 := hC2 n hn z hz hlo hhi hrep hmod h5 h7
  have b3 := hC3 n hn z hz hlo hhi hrep hmod h5 h7
  have hzs := ((hrep z).mpr rfl).2.2
  have hzmem := Nat.mem_primeFactors.mpr ⟨hz, (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzs, hn.2.ne'⟩
  have simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ z → n.factorization p = 1 := by
    intro p hp hp2 hpz
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpos := hpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    by_contra hf
    exact hpz ((hrep p).mp ⟨hpr, hp2, (hpr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  obtain ⟨primes, E⟩ := kernel_balance_one hn hzmem (by omega) simple
  have ledger := facts primes (prime_dvd_prime_pow hz) E
  obtain ⟨close, _, _, awayTwo, _, _, _, awayZ⟩ := ledger
  let T := S.filter (fun p => good p ∧ Odd (w p))
  let L := S.filter (fun p => good p ∧ w p = 1 ∧ (p ∣ 2 ^ n.factorization 2 + 1 ∨ p ∣ 1 + z ^ n.factorization z))
  let I := S.filter (fun p => good p ∧ Odd (w p) ∧ ∃ q ∈ S, p < q ∧ p ∣ q + 1)
  let F := T.filter (fun p => p ∣ 1 + z)
  let Z := S.filter (fun p => good p ∧ Odd (w p) ∧ 3 ≤ w p ∧ Odd (n.factorization z) ∧ ¬ z ∣ p + 1 ∧
      ¬ p ∣ 1 + z ∧ p ∣ (1 + z ^ n.factorization z) / (1 + z) ∧
      ∃ r ∈ P, r % 3 = 1 ∧ r < p ∧ r ∣ p + 1 ∧
        ¬ r ∣ 2 ^ n.factorization 2 + 1 ∧ ¬ r ∣ 1 + z ^ n.factorization z)
  have hL_sum : L.sum w ≤ C1 := by
    have heq : L.sum w = L.card := by
      calc
        L.sum w = L.sum (fun _ => 1) := Finset.sum_congr rfl (fun p hp => (mem_filter.mp hp).2.2.1)
        _ = L.card := by simp
    rw [heq]
    simpa only [L, S, P, w, good] using b1
  have hF_sum : F.sum w ≤ 22 := by
    refine sum_w_dvd_succ_le hhi (fun p hp => ?_)
    obtain ⟨hpT, hpdvd⟩ := mem_filter.mp hp
    have hpP : p ∈ P := (mem_filter.mp (mem_filter.mp hpT).1).1
    exact ⟨(primes p hpP).1, hpdvd⟩
  have hcover : T ⊆ (L ∪ I) ∪ (F ∪ Z) := by
    intro p hpT
    obtain ⟨hpS, hgood, hodd⟩ := mem_filter.mp hpT
    obtain ⟨hpP, hnonM⟩ := mem_filter.mp hpS
    have hpr := (primes p hpP).1
    have hp2 := (primes p hpP).2
    have hpz : p ≠ z := fun eq => (mem_filter.mp hpP).2 (mem_singleton.mpr eq)
    have dvdR := dvd_mul_of_dvd_right (dvd_prod_of_mem (fun t : ℕ => t) hpP)
      (2 ^ (n.factorization 2 + 1) * z ^ (n.factorization z))
    rw [← E] at dvdR
    rcases hpr.dvd_mul.mp dvdR with hpow | hprod
    · by_cases hw1 : w p = 1
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hpS, hgood, hw1, hpr.dvd_mul.mp hpow⟩))
      · have hw3 : 3 ≤ w p := by obtain ⟨k, hk⟩ := hodd; omega
        have h8 : 8 ∣ p + 1 := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).2 hw3
        have hmod8 : p % 8 = 7 := by omega
        have hmod4 : p % 4 = 3 := by omega
        have hno2 : ¬ p ∣ 2 ^ n.factorization 2 + 1 := no_binary_source hpr hmod8
        have hdivZ : p ∣ 1 + z ^ n.factorization z := (hpr.dvd_mul.mp hpow).resolve_left hno2
        have hodde : Odd (n.factorization z) := odd_exp_of_mod_four_eq_three hpr hmod4 hdivZ
        have hnoz : ¬ z ∣ p + 1 := fun hit => no_core_source hpr hz (by omega) hpz hmod4 hit hdivZ
        by_cases hdivZ1 : p ∣ 1 + z
        · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hpT, hdivZ1⟩))
        · have hdivQ : p ∣ (1 + z ^ n.factorization z) / (1 + z) :=
            dvd_quot_of_odd_pow hpr hodde hdivZ1 hdivZ
          have hord_gt : 1 < ordCompl[2] (p + 1) := by
            have hfac := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
            change 2 ^ w p * ordCompl[2] (p + 1) = p + 1 at hfac
            have hpos : 0 < ordCompl[2] (p + 1) := Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)
            by_contra hle
            have heq1 : ordCompl[2] (p + 1) = 1 := by omega
            rw [heq1, mul_one] at hfac
            exact hnonM hfac.symm
          obtain ⟨r, hrp, hrdvd⟩ := Nat.exists_prime_and_dvd (by omega : ordCompl[2] (p + 1) ≠ 1)
          have hr_dvd_succ : r ∣ p + 1 := hrdvd.trans (Nat.ordCompl_dvd (p + 1) 2)
          have hr2 : r ≠ 2 := fun h => Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero p) (h ▸ hrdvd)
          have hrz : r ≠ z := fun h => hnoz (h ▸ hr_dvd_succ)
          have hrP : r ∈ P := close r hrp hr2 (by simpa using hrz) p hpP hr_dvd_succ
          have hr_ordz : r ∣ ordCompl[z] (ordCompl[2] (p + 1)) := by
            have hfz := Nat.ordProj_mul_ordCompl_eq_self (ordCompl[2] (p + 1)) z
            have hcop : Nat.Coprime r (z ^ (ordCompl[2] (p + 1)).factorization z) :=
              ((Nat.coprime_primes hrp hz).mpr hrz).pow_right _
            exact hcop.dvd_of_dvd_mul_left (hfz.symm ▸ hrdvd)
          have hr_mem_pf : r ∈ (ordCompl[z] (ordCompl[2] (p + 1))).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hrp, hr_ordz,
              (Nat.ordCompl_pos z (Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)).ne').ne'⟩
          have hr_mod3 : r % 3 = 1 := hgood.2 r hr_mem_pf
          have hr_lt : r < p := by
            have hcop2 : Nat.Coprime 8 r := by
              have h2r : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hrp).mpr hr2.symm
              simpa [show (8 : ℕ) = 2 ^ 3 by decide] using h2r.pow_left 3
            have h8r : 8 * r ∣ p + 1 := hcop2.mul_dvd_of_dvd_of_dvd h8 hr_dvd_succ
            have hle : 8 * r ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) h8r
            have := hrp.two_le
            omega
          have hr_no2 : ¬ r ∣ 2 ^ n.factorization 2 + 1 :=
            fun h => awayTwo r hrp hr2 (by simpa using hrz) h p hpP hr_dvd_succ
          have hr_noZ : ¬ r ∣ 1 + z ^ n.factorization z :=
            fun h => awayZ r hrp hr2 (by simpa using hrz) h p hpP hr_dvd_succ
          exact mem_union_right _ (mem_union_right _ (mem_filter.mpr
            ⟨hpS, hgood, hodd, hw3, hodde, hnoz, hdivZ1, hdivQ,
              ⟨r, hrP, hr_mod3, hr_lt, hr_dvd_succ, hr_no2, hr_noZ⟩⟩))
    · obtain ⟨q, hqP, hpdvdq⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp hprod
      have hqpr := (primes q hqP).1
      have hq2 := (primes q hqP).2
      have hne : p ≠ q := by
        rintro rfl
        exact hpr.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp hpdvdq)
      have hlt : p < q := by
        have hle := Nat.le_of_dvd (Nat.succ_pos q) hpdvdq
        obtain ⟨j, hj⟩ := hpr.odd_of_ne_two hp2
        obtain ⟨k, hk⟩ := hqpr.odd_of_ne_two hq2
        omega
      have hqS : q ∈ S := by
        refine mem_filter.mpr ⟨hqP, ?_⟩
        intro hqpow
        have hd2 : p ∣ 2 ^ w q := hqpow ▸ hpdvdq
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow hd2))
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hpS, hgood, hodd, ⟨q, hqS, hlt, hpdvdq⟩⟩))
  have sumUnion (X Y : Finset ℕ) : (X ∪ Y).sum w ≤ X.sum w + Y.sum w := by
    have eq : (X ∪ Y).sum w + (X ∩ Y).sum w = X.sum w + Y.sum w := sum_union_inter
    omega
  have hT_le : T.sum w ≤ C1 + C2 + C3 + 22 := by
    calc
      T.sum w ≤ ((L ∪ I) ∪ (F ∪ Z)).sum w := sum_le_sum_of_subset hcover
      _ ≤ (L.sum w + I.sum w) + (F.sum w + Z.sum w) :=
        (sumUnion _ _).trans (Nat.add_le_add (sumUnion _ _) (sumUnion _ _))
      _ ≤ C1 + C2 + C3 + 22 := by
        have hI : I.sum w ≤ C2 := by simpa only [I, S, P, w, good] using b2
        have hZ : Z.sum w ≤ C3 := by simpa only [Z, S, P, w, good] using b3
        omega
  simpa only [T, S, P, w, good] using hT_le

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R2_H1_R1
