import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1.H1.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1.H1.R2.H1
-- Credit: @ekv24

/-!
We rule out odd multiples of nine values of the exponent of 2. For instance,
241 divides 2^12 + 1 and 11^2 divides 241 + 1. In the class of 76, the root 1217
and the required prime 13 both supply 7. The other classes use either a
squared prime in 2^a + 1 or two suppliers for the same simple prime.

The residual hypotheses treat a/4 with a single prime divisor and a/4 with
at least two distinct prime divisors. This distinguishes a prime-power
cyclotomic chain from powers with incomparable divisor indices.

The balance equation, supplier lemmas, and odd-multiple divisibility come
from reduction R1.H2.R1.H1.R1.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R2_H1_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    let a := padicValNat 2 n
    a % 8 = 4 → 5 ∣ n → 7 ∣ n → 13 ∣ n → 12 ≤ a →
    (∀ d ∈ ({12, 68, 76, 244, 284, 332, 452, 628, 724} : Finset ℕ), a % (2 * d) ≠ d) →
    IsPrimePow (a / 4) → a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    let a := padicValNat 2 n
    a % 8 = 4 → 5 ∣ n → 7 ∣ n → 13 ∣ n → 12 ≤ a →
    (∀ d ∈ ({12, 68, 76, 244, 284, 332, 452, 628, 724} : Finset ℕ), a % (2 * d) ≠ d) →
    2 ≤ (a / 4).primeFactors.card → a ≤ A

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one one_add_pow_dvd_of_odd_mul)

private theorem root_dvd {p d a : ℕ} (h : a % (2 * d) = d)
    (hp : p ∣ 2 ^ d + 1) : p ∣ 2 ^ a + 1 := by
  have hpow : 1 + 2 ^ d ∣ 1 + 2 ^ a := one_add_pow_dvd_of_odd_mul h
  exact hp.trans (by simpa [Nat.add_comm] using hpow)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
theorem exclusions {n : ℕ} (hperf : Erdos1052.IsUnitaryPerfect n)
    (honly : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hthree : n.factorization 3 = 7) (h13 : 13 ∣ n) :
    let a := padicValNat 2 n
    a % 24 ≠ 12 ∧ a % 136 ≠ 68 ∧ a % 152 ≠ 76 ∧
    a % 488 ≠ 244 ∧ a % 568 ≠ 284 ∧ a % 664 ≠ 332 ∧
    a % 904 ≠ 452 ∧ a % 1256 ≠ 628 ∧ a % 1448 ≠ 724 := by
  dsimp
  have hn : n ≠ 0 := hperf.2.ne'
  have hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have prime := Nat.prime_of_mem_primeFactors hp
    have hpos := prime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬ 2 ≤ n.factorization p := fun hle =>
      hp3 ((honly p).mp ⟨prime, hp2, (prime.pow_dvd_iff_le_factorization hn).mpr hle⟩)
    omega
  have hmem3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by rw [hthree]; decide), hn⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one hperf hmem3 (by decide) hsimple
  rw [hthree, Nat.factorization_def n Nat.prime_two] at balance
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  have h13P : 13 ∈ P := by
    simp [P, Nat.mem_primeFactors, hn, h13, show Nat.Prime 13 by norm_num]
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨next, root, unique, _, square_root, square_next, from_three, _⟩ :=
    facts hP hK balance
  have root_mem {q d : ℕ} (pr : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3)
      (h : padicValNat 2 n % (2 * d) = d) (div : q ∣ 2 ^ d + 1) : q ∈ P :=
    root q pr h2 (by simpa using h3) (root_dvd h div)
  have collides_with_13 {q : ℕ} (hq : q ∈ P) (hne : q ≠ 13) (hd : 7 ∣ q + 1) : False :=
    hne (unique 7 (by norm_num) (by decide) (by decide) q hq 13 h13P hd (by decide))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ha
    have h241 := root_mem (q := 241) (d := 12) (by norm_num) (by decide) (by decide) ha (by decide)
    exact square_next 11 (by norm_num) (by decide) (by decide) 241 h241 (by decide)
  · intro ha
    exact square_root 17 (by norm_num) (by decide) (by decide)
      (root_dvd (d := 68) ha (by decide))
  · intro ha
    have h1217 := root_mem (q := 1217) (d := 76) (by norm_num) (by decide) (by decide) ha (by decide)
    exact collides_with_13 h1217 (by decide) (by decide)
  · intro ha
    have h977 := root_mem (q := 977) (d := 244) (by norm_num) (by decide) (by decide) ha (by decide +kernel)
    have h163 := next 163 (by norm_num) (by decide) (by decide) 977 h977 (by decide)
    have h41 := next 41 (by norm_num) (by decide) (by decide) 163 h163 (by decide)
    exact collides_with_13 h41 (by decide) (by decide)
  · intro ha
    have h2273 := root_mem (q := 2273) (d := 284) (by norm_num) (by decide) (by decide) ha (by decide +kernel)
    have h379 := next 379 (by norm_num) (by decide) (by decide) 2273 h2273 (by decide)
    have h19 := next 19 (by norm_num) (by decide) (by decide) 379 h379 (by decide)
    exact (by decide : 19 ≠ 379)
      (unique 5 (by norm_num) (by decide) (by decide) 19 h19 379 h379 (by decide) (by decide))
  · intro ha
    have h11953 := root_mem (q := 11953) (d := 332) (by norm_num) (by decide) (by decide) ha (by decide +kernel)
    have h139 := next 139 (by norm_num) (by decide) (by decide) 11953 h11953 (by decide)
    exact collides_with_13 h139 (by decide) (by decide)
  · intro ha
    have h9041 := root_mem (q := 9041) (d := 452) (by norm_num) (by decide) (by decide) ha (by decide +kernel)
    have h547 := from_three 547 (by norm_num) (by decide) (by decide) (by decide)
    exact (by decide : 547 ≠ 9041)
      (unique 137 (by norm_num) (by decide) (by decide) 547 h547 9041 h9041 (by decide) (by decide))
  · intro ha
    have h7537 := root_mem (q := 7537) (d := 628) (by norm_num) (by decide) (by decide) ha (by decide +kernel)
    have h3769 := next 3769 (by norm_num) (by decide) (by decide) 7537 h7537 (by decide)
    have h29 := next 29 (by norm_num) (by decide) (by decide) 3769 h3769 (by decide)
    exact (by decide : 29 ≠ 3769)
      (unique 5 (by norm_num) (by decide) (by decide) 29 h29 3769 h3769 (by decide) (by decide))
  · intro ha
    have h2897 := root_mem (q := 2897) (d := 724) (by norm_num) (by decide) (by decide) ha (by decide +kernel)
    exact collides_with_13 h2897 (by decide) (by decide)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R2.H1 := by
  rintro ⟨A₁, boundPrimePow⟩ ⟨A₂, boundMultiple⟩
  refine ⟨max A₁ A₂, ?_⟩
  intro n hperfect honly hthree hmod h5 h7 h13 hlarge
  obtain ⟨d12, d68, d76, d244, d284, d332, d452, d628, d724⟩ :=
    exclusions hperfect honly hthree h13
  let a := padicValNat 2 n
  have excluded : ∀ d ∈ ({12, 68, 76, 244, 284, 332, 452, 628, 724} : Finset ℕ),
      a % (2 * d) ≠ d := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact d12 | exact d68 | exact d76 | exact d244 | exact d284
      | exact d332 | exact d452 | exact d628 | exact d724
  have hdiv : 1 < a / 4 := by
    dsimp [a]
    omega
  have hnonempty : (a / 4).primeFactors.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun h => by
      rcases Nat.primeFactors_eq_empty.mp h with hzero | hone <;> omega
  have hpos : 0 < ((a / 4).primeFactors).card := Finset.card_pos.mpr hnonempty
  by_cases hs : ((a / 4).primeFactors).card = 1
  · have hp : IsPrimePow (a / 4) := isPrimePow_iff_card_primeFactors_eq_one.mpr hs
    exact (boundPrimePow n hperfect honly hthree hmod h5 h7 h13 hlarge excluded hp).trans
      (le_max_left _ _)
  · have hm : 2 ≤ ((a / 4).primeFactors).card := by omega
    exact (boundMultiple n hperfect honly hthree hmod h5 h7 h13 hlarge excluded hm).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R2_H1_R1
