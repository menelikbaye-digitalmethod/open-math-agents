import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R2.H2.R2.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R2.H2.R2.H3
-- Credit: @Nutcasey

/-!
For a repeated exponent with exact two-adic layers 64 or 128, a modular
divisor of the repeated component can start a short descent through
simple prime successors. The published balance lemmas exclude a second
source of 3 or 5 and a square of any simple prime. These certificates
leave three possible repeated bases in each of the two layers.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2_H2_R2_H3_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2 (z_bounds)

private theorem seed_divisor {q z k : ℕ} (h : (1 : ZMod q) + (z : ZMod q) ^ k = 0) :
    q ∣ 1 + z ^ k := by
  apply (ZMod.natCast_eq_zero_iff _ q).mp
  push_cast
  exact h

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private theorem repeated_layers {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ))
    (hUnique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z)
    (ha : padicValNat 2 n % 4 = 2) :
    (n.factorization z % 128 = 64 → z ∈ ({23, 37, 229} : Finset ℕ)) ∧
    (n.factorization z % 256 = 128 → z ∈ ({23, 61, 199} : Finset ℕ)) := by
  have hzPrime := ((hUnique z).mpr rfl).1
  have hz2 := ((hUnique z).mpr rfl).2.1
  obtain ⟨hzMin, _⟩ := z_bounds hz
  obtain ⟨hzn, simple⟩ := simple_of_unique_repeated hn.2.ne' hUnique
  obtain ⟨hsimple, balance⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hzPrime, hzn, hn.2.ne'⟩) hz2 simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  obtain ⟨_, _, noFive, uniqueThree⟩ := setup5 hsimple hzPrime hzMin balance ha
  obtain ⟨step, _, _, _, _, noSquare, kernel, _⟩ := facts hsimple (prime_dvd_prime_pow hzPrime) balance
  have root {q k : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z)
      (he : n.factorization z % (2 * k) = k) (hd : q ∣ 1 + z ^ k) : q ∈ P :=
    kernel q hq hq2 (by simpa using hqz) (hd.trans (one_add_pow_dvd_of_odd_mul he))
  have descend {q r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrz : r ≠ z)
      (hq : q ∈ P) (hd : r ∣ q + 1) : r ∈ P :=
    step r hr hr2 (by simpa using hrz) q hq hd
  have reject_three {q : ℕ} (hq : q ∈ P) (hq5 : q ≠ 5) (hd : 3 ∣ q + 1) : False :=
    hq5 (uniqueThree q hq hd)
  constructor
  · intro he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · exfalso
      have h120577 := root (q := 120577) (k := 64) (by norm_num) (by decide) (by decide) he
        (seed_divisor (by reduce_mod_char))
      have h60289 := descend (r := 60289) (by norm_num) (by decide) (by decide) h120577 (by decide)
      exact noFive 60289 h60289 (by decide)
    · exfalso
      have h72577 := root (q := 72577) (k := 64) (by norm_num) (by decide) (by decide) he
        (seed_divisor (by reduce_mod_char))
      have h11 := descend (r := 11) (by norm_num) (by decide) (by decide) h72577 (by decide)
      exact reject_three h11 (by decide) (by decide)
    · exfalso
      have h257 := root (q := 257) (k := 64) (by norm_num) (by decide) (by decide) he
        (seed_divisor (by reduce_mod_char))
      exact reject_three h257 (by decide) (by decide)
    · exfalso
      have h1153 := root (q := 1153) (k := 64) (by norm_num) (by decide) (by decide) he
        (seed_divisor (by reduce_mod_char))
      have h577 := descend (r := 577) (by norm_num) (by decide) (by decide) h1153 (by decide)
      exact noSquare 17 (by norm_num) (by decide) (by decide) 577 h577 (by decide)
    · exfalso
      have h257 := root (q := 257) (k := 64) (by norm_num) (by decide) (by decide) he
        (seed_divisor (by reduce_mod_char))
      exact reject_three h257 (by decide) (by decide)
    · exfalso
      have h4481 := root (q := 4481) (k := 64) (by norm_num) (by decide) (by decide) he
        (seed_divisor (by reduce_mod_char))
      exact reject_three h4481 (by decide) (by decide)
    · exfalso
      have h205441 := root (q := 205441) (k := 64) (by norm_num) (by decide) (by decide) he
        (seed_divisor (by reduce_mod_char))
      have h139 := descend (r := 139) (by norm_num) (by decide) (by decide) h205441 (by decide)
      exact noFive 139 h139 (by decide)
    · exfalso
      have h63361 := root (q := 63361) (k := 64) (by norm_num) (by decide) (by decide) he
        (seed_divisor (by reduce_mod_char))
      have h2437 := descend (r := 2437) (by norm_num) (by decide) (by decide) h63361 (by decide)
      have h23 := descend (r := 23) (by norm_num) (by decide) (by decide) h2437 (by decide)
      exact reject_three h23 (by decide) (by decide)
    · exfalso
      have h257 := root (q := 257) (k := 64) (by norm_num) (by decide) (by decide) he
        (seed_divisor (by reduce_mod_char))
      exact reject_three h257 (by decide) (by decide)
    · exfalso
      have h257 := root (q := 257) (k := 64) (by norm_num) (by decide) (by decide) he
        (seed_divisor (by reduce_mod_char))
      exact reject_three h257 (by decide) (by decide)
    · exfalso
      have h257 := root (q := 257) (k := 64) (by norm_num) (by decide) (by decide) he
        (seed_divisor (by reduce_mod_char))
      exact reject_three h257 (by decide) (by decide)
    · exfalso
      have h257 := root (q := 257) (k := 64) (by norm_num) (by decide) (by decide) he
        (seed_divisor (by reduce_mod_char))
      exact reject_three h257 (by decide) (by decide)
    · decide
    · exfalso
      have h641 := root (q := 641) (k := 64) (by norm_num) (by decide) (by decide) he
        (seed_divisor (by reduce_mod_char))
      exact reject_three h641 (by decide) (by decide)
  · intro he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · exfalso
      have h257 := root (q := 257) (k := 128) (by norm_num) (by decide) (by decide) he
        (seed_divisor (by reduce_mod_char))
      exact reject_three h257 (by decide) (by decide)
    · exfalso
      have h257 := root (q := 257) (k := 128) (by norm_num) (by decide) (by decide) he
        (seed_divisor (by reduce_mod_char))
      exact reject_three h257 (by decide) (by decide)
    · exfalso
      have h257 := root (q := 257) (k := 128) (by norm_num) (by decide) (by decide) he
        (seed_divisor (by reduce_mod_char))
      exact reject_three h257 (by decide) (by decide)
    · decide
    · exfalso
      have h257 := root (q := 257) (k := 128) (by norm_num) (by decide) (by decide) he
        (seed_divisor (by reduce_mod_char))
      exact reject_three h257 (by decide) (by decide)
    · exfalso
      have h769 := root (q := 769) (k := 128) (by norm_num) (by decide) (by decide) he
        (seed_divisor (by reduce_mod_char))
      exact noFive 769 h769 (by decide)
    · exfalso
      have h257 := root (q := 257) (k := 128) (by norm_num) (by decide) (by decide) he
        (seed_divisor (by reduce_mod_char))
      exact reject_three h257 (by decide) (by decide)
    · exfalso
      have h257 := root (q := 257) (k := 128) (by norm_num) (by decide) (by decide) he
        (seed_divisor (by reduce_mod_char))
      exact reject_three h257 (by decide) (by decide)
    · exfalso
      have h769 := root (q := 769) (k := 128) (by norm_num) (by decide) (by decide) he
        (seed_divisor (by reduce_mod_char))
      exact noFive 769 h769 (by decide)
    · exfalso
      have h769 := root (q := 769) (k := 128) (by norm_num) (by decide) (by decide) he
        (seed_divisor (by reduce_mod_char))
      exact noFive 769 h769 (by decide)
    · exfalso
      have h436993 := root (q := 436993) (k := 128) (by norm_num) (by decide) (by decide) he
        (seed_divisor (by reduce_mod_char))
      have h151 := descend (r := 151) (by norm_num) (by decide) (by decide) h436993 (by decide)
      have h19 := descend (r := 19) (by norm_num) (by decide) (by decide) h151 (by decide)
      exact noFive 19 h19 (by decide)
    · exfalso
      have h153089 := root (q := 153089) (k := 128) (by norm_num) (by decide) (by decide) he
        (seed_divisor (by reduce_mod_char))
      exact reject_three h153089 (by decide) (by decide)
    · decide
    · exfalso
      have h257 := root (q := 257) (k := 128) (by norm_num) (by decide) (by decide) he
        (seed_divisor (by reduce_mod_char))
      exact reject_three h257 (by decide) (by decide)
    · exfalso
      have h257 := root (q := 257) (k := 128) (by norm_num) (by decide) (by decide) he
        (seed_divisor (by reduce_mod_char))
      exact reject_three h257 (by decide) (by decide)

def H1 : Prop := ∀ p : ℕ, p.Prime → 127 < p → p % 8 = 3 →
  (∀ q : ℕ, q.Prime → 331 < q → q % 3 = 2 → ¬ q ∣ 4 ^ p + 1) →
  (∀ q : ℕ, q.Prime → 331 < q → q % 3 = 2 → ¬ q ∣ 4 ^ (p ^ 2) + 1) →
  (∀ q : ℕ, q.Prime → 331 < q → q % 3 = 2 → ¬ q ∣ 4 ^ (p ^ 3) + 1) →
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ),
    (∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    p ^ 3 ∣ padicValNat 2 n / 2 →
    n.factorization z % 128 = 64 → z ∈ ({23, 37, 229} : Finset ℕ) →
    padicValNat 2 n ≤ A

def H2 : Prop := ∀ p : ℕ, p.Prime → 127 < p → p % 8 = 3 →
  (∀ q : ℕ, q.Prime → 331 < q → q % 3 = 2 → ¬ q ∣ 4 ^ p + 1) →
  (∀ q : ℕ, q.Prime → 331 < q → q % 3 = 2 → ¬ q ∣ 4 ^ (p ^ 2) + 1) →
  (∀ q : ℕ, q.Prime → 331 < q → q % 3 = 2 → ¬ q ∣ 4 ^ (p ^ 3) + 1) →
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ),
    (∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    p ^ 3 ∣ padicValNat 2 n / 2 →
    n.factorization z % 256 = 128 → z ∈ ({23, 61, 199} : Finset ℕ) →
    padicValNat 2 n ≤ A

def H3 : Prop := ∀ p : ℕ, p.Prime → 127 < p → p % 8 = 3 →
  (∀ q : ℕ, q.Prime → 331 < q → q % 3 = 2 → ¬ q ∣ 4 ^ p + 1) →
  (∀ q : ℕ, q.Prime → 331 < q → q % 3 = 2 → ¬ q ∣ 4 ^ (p ^ 2) + 1) →
  (∀ q : ℕ, q.Prime → 331 < q → q % 3 = 2 → ¬ q ∣ 4 ^ (p ^ 3) + 1) →
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ),
    (∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    p ^ 3 ∣ padicValNat 2 n / 2 →
    n.factorization z % 128 ≠ 64 → n.factorization z % 256 ≠ 128 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2_H2_R2.H3 := by
  intro first second other p hp hlarge hres hseed1 hseed2 hseed3
  obtain ⟨A, hA⟩ := first p hp hlarge hres hseed1 hseed2 hseed3
  obtain ⟨B, hB⟩ := second p hp hlarge hres hseed1 hseed2 hseed3
  obtain ⟨C, hC⟩ := other p hp hlarge hres hseed1 hseed2 hseed3
  refine ⟨max A (max B C), ?_⟩
  intro n hn z hz hUnique he32 ha20 ha28 ha hp3
  obtain ⟨layer64, layer128⟩ := repeated_layers hn hz hUnique ha
  by_cases he64 : n.factorization z % 128 = 64
  · exact (hA n hn z hz hUnique he32 ha20 ha28 ha hp3 he64 (layer64 he64)).trans (le_max_left _ _)
  by_cases he128 : n.factorization z % 256 = 128
  · exact (hB n hn z hz hUnique he32 ha20 ha28 ha hp3 he128 (layer128 he128)).trans
      ((le_max_left B C).trans (le_max_right _ _))
  · exact (hC n hn z hz hUnique he32 ha20 ha28 ha hp3 he64 he128).trans
      ((le_max_right B C).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2_H2_R2_H3_R1
