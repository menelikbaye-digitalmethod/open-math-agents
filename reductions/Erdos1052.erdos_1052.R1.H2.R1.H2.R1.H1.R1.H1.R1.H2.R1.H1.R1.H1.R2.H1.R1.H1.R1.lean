import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1
import Mathlib

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.R1.H1.R1

Splits step H1 of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.R1
(the simple 126943 branch with simple-prime exclusion gap q < 148213) by whether the Mersenne
prime 524287 is a simple prime factor of n:
1. H1: self-contained kernel-band tightening lemma boosting the lower bound on
   prod (1 + 5 / z) from 1000001 / 1000000 to 120001 / 120000 when 524287 is simple and to
   45001 / 45000 when 524287 is not simple.
2. H2: simple 524287 branch (524287 | n and not 524287^2 | n) with kernel band
   120001 / 120000 < prod (1 + 5 / z) <= 5001 / 5000 and boosted simple-prime gap q < 206625.
3. H3: non-simple 524287 branch (not 524287 | n or 524287^2 | n) with tightened kernel band
   45001 / 45000 < prod (1 + 5 / z) <= 5001 / 5000.

Unconditionally proved in main:
- Lucas primality certificate for 524287.
- When 524287 is simple, inserting 524287 into {3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381,
  126943} raises the abundancy exclusion cutoff for any additional simple prime q from 148213
  to 206625.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

private theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

theorem prime_524287 : Nat.Prime 524287 := by
  refine lucas_primality 524287 (3 : ZMod 524287) ?_ (fun q hq hd => ?_)
  · rw [show 524287 - 1 = 524286 from by norm_num]
    reduce_mod_char
  · have e : 524287 - 1 = [2 ^ 1, 3 ^ 3, 7 ^ 1, 19 ^ 1, 73 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (524287 - 1) / 2 = 262143 from by norm_num]
      have h2 : (3 : ZMod 524287) ^ 262143 = ((524286 : ℕ) : ZMod 524287) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (524287 - 1) / 3 = 174762 from by norm_num]
      have h2 : (3 : ZMod 524287) ^ 174762 = ((69492 : ℕ) : ZMod 524287) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (524287 - 1) / 7 = 74898 from by norm_num]
      have h2 : (3 : ZMod 524287) ^ 74898 = ((255704 : ℕ) : ZMod 524287) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (524287 - 1) / 19 = 27594 from by norm_num]
      have h2 : (3 : ZMod 524287) ^ 27594 = ((256 : ℕ) : ZMod 524287) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (524287 - 1) / 73 = 7182 from by norm_num]
      have h2 : (3 : ZMod 524287) ^ 7182 = ((117005 : ℕ) : ZMod 524287) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prod_B2_succ :
    ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 126943, 524287} : Finset ℕ), (p + 1) =
      593121170043954719212618949591040 := by
  repeat rw [Finset.prod_insert (by norm_num)]
  rw [Finset.prod_singleton]
  norm_num

theorem prod_B2_self :
    ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 126943, 524287} : Finset ℕ), p =
      296562020286796895168658625813665 := by
  repeat rw [Finset.prod_insert (by norm_num)]
  rw [Finset.prod_singleton]
  norm_num

theorem abund_contradict_206625 {q : ℕ} (hq : q < 206625)
    (h : (q + 1) * 593121170043954719212618949591040 <
      2 * (q * 296562020286796895168658625813665)) :
    False := by
  omega

theorem simple_gap_206625 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n) (h3967 : 3967 ∣ n)
    (h64 : 64 ≤ padicValNat 2 n) (hge : ∀ z ∈ S, 25000 ≤ z)
    (h8191 : 8191 ∣ n) (h16381 : 16381 ∣ n) (h126 : 126943 ∣ n) (hn126sq : ¬ 126943 ^ 2 ∣ n)
    (h524 : 524287 ∣ n) (hn524sq : ¬ 524287 ^ 2 ∣ n) :
    ∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 206625 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨
        q = 3967 ∨ q = 8191 ∨ q = 16381 ∨ q = 126943 ∨ q = 524287 := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h64)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  obtain ⟨K, K', P, hP, hK, hKK1, _, E, hmem⟩ := setup7 hn hS h2
  have hmem_simp : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n → ¬ p ^ 2 ∣ n → p ∈ P :=
    fun p hp hp2 hpn hpsq =>
      (hmem p).mpr ⟨hp, hp2, hpn, fun hpS => hpsq ((hS p).mp hpS).2.2⟩
  have hmem_lt : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n → p < 25000 → p ∈ P :=
    fun p hp hp2 hpn hlt =>
      (hmem p).mpr ⟨hp, hp2, hpn, fun hpS => absurd (hge p hpS) (not_le.mpr hlt)⟩
  have m3 : 3 ∈ P := hmem_lt 3 (by norm_num) (by norm_num) h3 (by norm_num)
  have m5 : 5 ∈ P := hmem_lt 5 (by norm_num) (by norm_num) h5 (by norm_num)
  have m7 : 7 ∈ P := hmem_lt 7 (by norm_num) (by norm_num) h7 (by norm_num)
  have m19 : 19 ∈ P := hmem_lt 19 (by norm_num) (by norm_num) h19 (by norm_num)
  have m31 : 31 ∈ P := hmem_lt 31 (by norm_num) (by norm_num) h31 (by norm_num)
  have m223 : 223 ∈ P := hmem_lt 223 (by norm_num) (by norm_num) h223 (by norm_num)
  have m607 : 607 ∈ P := hmem_lt 607 (by norm_num) (by norm_num) h607 (by norm_num)
  have m3967 : 3967 ∈ P := hmem_lt 3967 (by norm_num) (by norm_num) h3967 (by norm_num)
  have m8191 : 8191 ∈ P := hmem_lt 8191 (by norm_num) (by norm_num) h8191 (by norm_num)
  have m16381 : 16381 ∈ P := hmem_lt 16381 (by norm_num) (by norm_num) h16381 (by norm_num)
  have m126 : 126943 ∈ P := hmem_simp 126943 (by norm_num) (by norm_num) h126 hn126sq
  have m524 : 524287 ∈ P := hmem_simp 524287 prime_524287 (by norm_num) h524 hn524sq
  intro q hqp hqn hqsq hqlt
  by_cases hq2 : q = 2; · exact Or.inl hq2
  by_cases hq3 : q = 3; · exact Or.inr (Or.inl hq3)
  by_cases hq5 : q = 5; · exact Or.inr (Or.inr (Or.inl hq5))
  by_cases hq7 : q = 7; · exact Or.inr (Or.inr (Or.inr (Or.inl hq7)))
  by_cases hq19 : q = 19; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq19))))
  by_cases hq31 : q = 31; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq31)))))
  by_cases hq223 : q = 223; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq223))))))
  by_cases hq607 : q = 607
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq607)))))))
  by_cases hq3967 : q = 3967
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq3967))))))))
  by_cases hq8191 : q = 8191
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl hq8191)))))))))
  by_cases hq16381 : q = 16381
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl hq16381))))))))))
  by_cases hq126 : q = 126943
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl hq126)))))))))))
  by_cases hq524 : q = 524287
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr hq524)))))))))))
  exfalso
  have mq : q ∈ P := hmem_simp q hqp hq2 hqn hqsq
  let B : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 126943, 524287}
  have hqB : q ∉ B := by
    simp only [B, Finset.mem_insert, Finset.mem_singleton]
    intro hx
    rcases hx with h | h | h | h | h | h | h | h | h | h | h | h
    · exact hq3 h
    · exact hq5 h
    · exact hq7 h
    · exact hq19 h
    · exact hq31 h
    · exact hq223 h
    · exact hq607 h
    · exact hq3967 h
    · exact hq8191 h
    · exact hq16381 h
    · exact hq126 h
    · exact hq524 h
  have hsub : insert q B ⊆ P := by
    intro x hx
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mq
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact m223
    · exact m607
    · exact m3967
    · exact m8191
    · exact m16381
    · exact m126
    · exact m524
  have hab := S_abund hP (K_pos hNS hK) hKK1 E hsub
  rw [Finset.prod_insert hqB, Finset.prod_insert hqB] at hab
  dsimp only [B] at hab
  rw [prod_B2_succ, prod_B2_self] at hab
  exact abund_contradict_206625 hqlt hab

/-- Kernel-band tightening for the simple 126943 branch depending on whether 524287 is simple. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    64 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n → 126943 ∣ n → ¬ 126943 ^ 2 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 148213 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381 ∨ q = 126943) →
    (524287 ∣ n ∧ ¬ 524287 ^ 2 ∣ n → 120001 / 120000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) ∧
    ((¬ 524287 ∣ n ∨ 524287 ^ 2 ∣ n) → 45001 / 45000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))

/-- Simple 524287 branch with tightened kernel band > 120001 / 120000 and simple gap q < 206625. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    120001 / 120000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n → 126943 ∣ n → ¬ 126943 ^ 2 ∣ n →
    524287 ∣ n → ¬ 524287 ^ 2 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 206625 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381 ∨ q = 126943 ∨ q = 524287) →
    padicValNat 2 n ≤ A

/-- Non-simple 524287 branch with tightened kernel band > 45001 / 45000. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    45001 / 45000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n → 126943 ∣ n → ¬ 126943 ^ 2 ∣ n →
    (¬ 524287 ∣ n ∨ 524287 ^ 2 ∣ n) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 148213 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381 ∨ q = 126943) →
    padicValNat 2 n ≤ A

theorem main :
    H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1.H1 := by
  intro h1 ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A2 A3, fun n h hnsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hN h16 hn64 h31 h223
      h607 h3967 h64 _hlow hup hge h8191 hn7933 h16381 hn19423 h126 _hgap1 hn126sq hgap2 => ?_⟩
  obtain ⟨hbSimple, hbNot⟩ := h1 n h S hS hadm1 hadm2 h3 h5 h7 h19 h31 h223 h607 h3967 h64
    hup hge h8191 h16381 hn19423 h126 hn126sq hgap2
  by_cases h524 : 524287 ∣ n ∧ ¬ 524287 ^ 2 ∣ n
  · have hlow2 := hbSimple h524
    have hgap3 := simple_gap_206625 h hS hadm1 h3 h5 h7 h19 h31 h223 h607 h3967 h64 hge
      h8191 h16381 h126 hn126sq h524.1 h524.2
    exact le_trans (hA2 n h hnsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hN h16 hn64 h31 h223 h607
      h3967 h64 hlow2 hup hge h8191 hn7933 h16381 hn19423 h126 hn126sq h524.1 h524.2 hgap3)
      (le_max_left A2 A3)
  · have hnot524 : ¬ 524287 ∣ n ∨ 524287 ^ 2 ∣ n := by
      by_cases hd : 524287 ∣ n
      · right
        by_contra hnsq524
        exact h524 ⟨hd, hnsq524⟩
      · exact Or.inl hd
    have hlow3 := hbNot hnot524
    exact le_trans (hA3 n h hnsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hN h16 hn64 h31 h223 h607
      h3967 h64 hlow3 hup hge h8191 hn7933 h16381 hn19423 h126 hn126sq hnot524 hgap2)
      (le_max_right A2 A3)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1
