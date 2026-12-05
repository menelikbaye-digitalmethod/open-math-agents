import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @Nutcasey

/-!
Only the binary seed needs an unbounded prime divisor. A bounded set of
binary prime divisors bounds the exponent because the seed is squarefree.
The occupied supply of seven also excludes new residue classes of both
exponents. Split the large binary case by the exponent modulo eight.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)
open Erdos1052EvenSeedBounds

private theorem squarefree_binary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : Even (padicValNat 2 n)) :
    Squarefree (2 ^ padicValNat 2 n + 1) := by
  obtain ⟨P, hp, _, balance, _⟩ := Erdos1052OddThreeBudget.physical_three_model hn hUnique
  have hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 := fun q hq => ⟨(hp q hq).1, (hp q hq).2.1⟩
  obtain ⟨_, _, _, _, noSquare, _, _, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := n.factorization 3) Nat.prime_three) balance
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro q hq hsq
  by_cases h2 : q = 2
  · subst q
    by_cases h0 : padicValNat 2 n = 0
    · simp [h0] at hsq
    · have hd : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 h0
      have hd' : 2 ∣ 2 ^ padicValNat 2 n + 1 := (dvd_mul_right 2 2).trans hsq
      omega
  by_cases h3 : q = 3
  · subst q
    have hval := EvenThreeDonors.even_seed_three_zero ha
    have hlt := (Nat.prime_three.pow_dvd_iff_le_factorization
      (by positivity : 2 ^ padicValNat 2 n + 1 ≠ 0)).mp
      (show 3 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 by simpa only [pow_two] using hsq)
    omega
  exact noSquare q hq h2 (by simp [h3]) hsq

private theorem bounded_binary {a B L : ℕ} (hsf : Squarefree (2 ^ a + 1))
    (hceil : ∀ q ∈ (2 ^ a + 1).primeFactors, q ≤ B) (hB : B ≤ 2 ^ L) :
    a ≤ L * (B + 1) := by
  let S := (2 ^ a + 1).primeFactors
  have hsub : S ⊆ Finset.range (B + 1) :=
    fun q hq => Finset.mem_range.mpr (Nat.lt_succ_of_le (hceil q hq))
  have hcard : S.card ≤ B + 1 := by
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2 ^ a ≤ 2 ^ a + 1 := Nat.le_succ _
    _ = ∏ q ∈ S, q := (Nat.prod_primeFactors_of_squarefree hsf).symm
    _ ≤ ∏ _ ∈ S, (2 ^ L) := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun q hq => (hceil q hq).trans hB)
    _ = (2 ^ L) ^ S.card := Finset.prod_const _
    _ ≤ (2 ^ L) ^ (B + 1) := Nat.pow_le_pow_right (by positivity) hcard
    _ = 2 ^ (L * (B + 1)) := (pow_mul _ _ _).symm

private theorem occupied_seven {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 8 = 4) :
    ∀ q : ℕ, q.Prime → 3 < q → q ≠ 41 → 7 ∣ q + 1 →
      (¬ q ∣ 2 ^ padicValNat 2 n + 1) ∧ (¬ q ∣ 1 + 3 ^ n.factorization 3) := by
  obtain ⟨P, hp, _, balance, _⟩ := Erdos1052OddThreeBudget.physical_three_model hn hUnique
  have hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 := fun q hq => ⟨(hp q hq).1, (hp q hq).2.1⟩
  obtain ⟨_, binary, unique, _, _, _, repeated, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := n.factorization 3) Nat.prime_three) balance
  have h41 : 41 ∈ P := repeated 41 (by norm_num) (by decide) (by decide)
    ((by decide : 41 ∣ 1 + 3 ^ 4).trans (one_add_pow_dvd_of_odd_mul (z := 3) (e0 := 4) he))
  intro q hq hlo hne h7
  have hq2 : q ≠ 2 := by omega
  have hq3 : q ∉ ({3} : Finset ℕ) := by simp; omega
  have impossible (hmem : q ∈ P) : False :=
    hne (unique 7 (by norm_num) (by decide) (by decide) q hmem 41 h41 h7 (by decide))
  exact ⟨fun h => impossible (binary q hq hq2 hq3 h),
    fun h => impossible (repeated q hq hq2 hq3 h)⟩

private theorem modular_divisor {q b d : ℕ}
    (h : (1 : ZMod q) + (b : ZMod q) ^ d = 0) : q ∣ 1 + b ^ d := by
  apply (ZMod.natCast_eq_zero_iff _ q).mp
  push_cast
  exact h


set_option maxHeartbeats 1500000 in
private theorem residue_restrictions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 8 = 4) :
    (∀ d ∈ ({716, 724, 908, 1324, 1384} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) ∧
    (∀ d ∈ ({948, 1332, 1620, 1740, 1772, 1828, 1940} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) := by
  have guard := occupied_seven hn hUnique he
  constructor
  · intro d hd hexp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · have hseed : 94513 ∣ 1 + 2 ^ padicValNat 2 n :=
        (modular_divisor (q := 94513) (b := 2) (d := 716) (by reduce_mod_char)).trans
          (one_add_pow_dvd_of_odd_mul (e0 := 716) hexp)
      exact (guard 94513 (by norm_num) (by decide) (by decide) (by decide)).1
        (by simpa only [Nat.add_comm] using hseed)
    · have hseed : 2897 ∣ 1 + 2 ^ padicValNat 2 n :=
        (modular_divisor (q := 2897) (b := 2) (d := 724) (by reduce_mod_char)).trans
          (one_add_pow_dvd_of_odd_mul (e0 := 724) hexp)
      exact (guard 2897 (by norm_num) (by decide) (by decide) (by decide)).1
        (by simpa only [Nat.add_comm] using hseed)
    · have hseed : 83537 ∣ 1 + 2 ^ padicValNat 2 n :=
        (modular_divisor (q := 83537) (b := 2) (d := 908) (by reduce_mod_char)).trans
          (one_add_pow_dvd_of_odd_mul (e0 := 908) hexp)
      exact (guard 83537 (by norm_num) (by decide) (by decide) (by decide)).1
        (by simpa only [Nat.add_comm] using hseed)
    · have hseed : 15889 ∣ 1 + 2 ^ padicValNat 2 n :=
        (modular_divisor (q := 15889) (b := 2) (d := 1324) (by reduce_mod_char)).trans
          (one_add_pow_dvd_of_odd_mul (e0 := 1324) hexp)
      exact (guard 15889 (by norm_num) (by decide) (by decide) (by decide)).1
        (by simpa only [Nat.add_comm] using hseed)
    · have hseed : 166081 ∣ 1 + 2 ^ padicValNat 2 n :=
        (modular_divisor (q := 166081) (b := 2) (d := 1384) (by reduce_mod_char)).trans
          (one_add_pow_dvd_of_odd_mul (e0 := 1384) hexp)
      exact (guard 166081 (by norm_num) (by decide) (by decide) (by decide)).1
        (by simpa only [Nat.add_comm] using hseed)
  · intro d hd hexp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hseed : 3793 ∣ 1 + 3 ^ n.factorization 3 :=
        (modular_divisor (q := 3793) (b := 3) (d := 948) (by reduce_mod_char)).trans
          (one_add_pow_dvd_of_odd_mul (e0 := 948) hexp)
      exact (guard 3793 (by norm_num) (by decide) (by decide) (by decide)).2
        hseed
    · have hseed : 26641 ∣ 1 + 3 ^ n.factorization 3 :=
        (modular_divisor (q := 26641) (b := 3) (d := 1332) (by reduce_mod_char)).trans
          (one_add_pow_dvd_of_odd_mul (e0 := 1332) hexp)
      exact (guard 26641 (by norm_num) (by decide) (by decide) (by decide)).2
        hseed
    · have hseed : 6481 ∣ 1 + 3 ^ n.factorization 3 :=
        (modular_divisor (q := 6481) (b := 3) (d := 1620) (by reduce_mod_char)).trans
          (one_add_pow_dvd_of_odd_mul (e0 := 1620) hexp)
      exact (guard 6481 (by norm_num) (by decide) (by decide) (by decide)).2
        hseed
    · have hseed : 41761 ∣ 1 + 3 ^ n.factorization 3 :=
        (modular_divisor (q := 41761) (b := 3) (d := 1740) (by reduce_mod_char)).trans
          (one_add_pow_dvd_of_odd_mul (e0 := 1740) hexp)
      exact (guard 41761 (by norm_num) (by decide) (by decide) (by decide)).2
        hseed
    · have hseed : 46073 ∣ 1 + 3 ^ n.factorization 3 :=
        (modular_divisor (q := 46073) (b := 3) (d := 1772) (by reduce_mod_char)).trans
          (one_add_pow_dvd_of_odd_mul (e0 := 1772) hexp)
      exact (guard 46073 (by norm_num) (by decide) (by decide) (by decide)).2
        hseed
    · have hseed : 21937 ∣ 1 + 3 ^ n.factorization 3 :=
        (modular_divisor (q := 21937) (b := 3) (d := 1828) (by reduce_mod_char)).trans
          (one_add_pow_dvd_of_odd_mul (e0 := 1828) hexp)
      exact (guard 21937 (by norm_num) (by decide) (by decide) (by decide)).2
        hseed
    · have hseed : 50441 ∣ 1 + 3 ^ n.factorization 3 :=
        (modular_divisor (q := 50441) (b := 3) (d := 1940) (by reduce_mod_char)).trans
          (one_add_pow_dvd_of_odd_mul (e0 := 1940) hexp)
      exact (guard 50441 (by norm_num) (by decide) (by decide) (by decide)).2
        hseed

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n; let e := n.factorization 3; Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → 800 < e → e % 8 = 4 → a % 12 ≠ 6 → a % 32 ≠ 16 → a % 4096 ≠ 2048 → (∀ r : ℕ, r.Prime → r % 7 = 6 → (r % 8 = 3 ∨ r % 8 = 5) → a % (r - 1) ≠ (r - 1) / 2) → (∀ r : ℕ, r.Prime → r ≠ 41 → r % 7 = 6 → (r % 12 = 5 ∨ r % 12 = 7) → e % (r - 1) ≠ (r - 1) / 2) → (∀ d ∈ ({502,503,508,509,512,514,521,523,524,526,538,541,542,547,548,554,556,557,562,563,566,569,571,586,587,593,596,599,601,604,607,613,614,617,619,622,626,628,631,634,641,643,647,652,653,659,661,662,668,673,674,677,683,691,692,694,698,701,706,709,716,718,719,724,727,733,734,739,743,746,751,757,758,761,766,769,772,773,778,787,788,794,796,797} : Finset ℕ), e % (2 * d) ≠ d) → (∀ d ∈ ({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ), a % (2 * d) ≠ d) → (∀ d ∈ ({31,40,41,43,44,47,49,53,58,61,71,73,79,88,89,92,93,101,103,104,107,109,113,127,128,129,136,137,139,148,151,159,161,163,164,166,167,172,173,174,176,178,179,181,183,184,187,188,191,193,194,197,199,200} : Finset ℕ), a % (2 * d) ≠ d) → (∀ d ∈ ({15,17,19,202,206,214,218,226,227,232,233,236,239,244,248,253,254,263,268,274,278,283,284,296,298,299,316,326,331,332,337,344,367,373,382,386,394,397,412,419,421,436,446,454,458} : Finset ℕ), a % (2 * d) ≠ d) → a % 2 = 0 → Nat.Coprime a (2^a+1) → Nat.Coprime e ((3^e+1)/2) → 4∣a →
    a % 8 = 4 →
    (∀ d ∈ ({716, 724, 908, 1324, 1384} : Finset ℕ), a % (2 * d) ≠ d) →
    (∀ d ∈ ({948, 1332, 1620, 1740, 1772, 1828, 1940} : Finset ℕ), e % (2 * d) ≠ d) →
    (∃ q ∈ (2 ^ a + 1).primeFactors, 175000 < q ∧ q % 8 = 1) → a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n; let e := n.factorization 3; Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → 800 < e → e % 8 = 4 → a % 12 ≠ 6 → a % 32 ≠ 16 → a % 4096 ≠ 2048 → (∀ r : ℕ, r.Prime → r % 7 = 6 → (r % 8 = 3 ∨ r % 8 = 5) → a % (r - 1) ≠ (r - 1) / 2) → (∀ r : ℕ, r.Prime → r ≠ 41 → r % 7 = 6 → (r % 12 = 5 ∨ r % 12 = 7) → e % (r - 1) ≠ (r - 1) / 2) → (∀ d ∈ ({502,503,508,509,512,514,521,523,524,526,538,541,542,547,548,554,556,557,562,563,566,569,571,586,587,593,596,599,601,604,607,613,614,617,619,622,626,628,631,634,641,643,647,652,653,659,661,662,668,673,674,677,683,691,692,694,698,701,706,709,716,718,719,724,727,733,734,739,743,746,751,757,758,761,766,769,772,773,778,787,788,794,796,797} : Finset ℕ), e % (2 * d) ≠ d) → (∀ d ∈ ({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ), a % (2 * d) ≠ d) → (∀ d ∈ ({31,40,41,43,44,47,49,53,58,61,71,73,79,88,89,92,93,101,103,104,107,109,113,127,128,129,136,137,139,148,151,159,161,163,164,166,167,172,173,174,176,178,179,181,183,184,187,188,191,193,194,197,199,200} : Finset ℕ), a % (2 * d) ≠ d) → (∀ d ∈ ({15,17,19,202,206,214,218,226,227,232,233,236,239,244,248,253,254,263,268,274,278,283,284,296,298,299,316,326,331,332,337,344,367,373,382,386,394,397,412,419,421,436,446,454,458} : Finset ℕ), a % (2 * d) ≠ d) → a % 2 = 0 → Nat.Coprime a (2^a+1) → Nat.Coprime e ((3^e+1)/2) → 4∣a →
    8 ∣ a →
    (∀ d ∈ ({716, 724, 908, 1324, 1384} : Finset ℕ), a % (2 * d) ≠ d) →
    (∀ d ∈ ({948, 1332, 1620, 1740, 1772, 1828, 1940} : Finset ℕ), e % (2 * d) ≠ d) →
    (∃ q ∈ (2 ^ a + 1).primeFactors, 175000 < q ∧ q % 8 = 1) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max (18 * 175001) (max A B), ?_⟩
  intro n
  dsimp only
  intro hn hUnique he800 he ha12 ha32 ha4096 hb0 ht0 he0 ha0 ha1 ha2 hEven hcA hcE ha4 _hlarge
  have haEven : Even (padicValNat 2 n) := Nat.even_iff.mpr hEven
  by_cases hw : ∃ q ∈ (2 ^ padicValNat 2 n + 1).primeFactors, 175000 < q
  · obtain ⟨hbinary, hternary⟩ := residue_restrictions hn hUnique he
    obtain ⟨q, hq, hlarge⟩ := hw
    have hq8 : q % 8 = 1 := EvenThreeDonors.fourth_power_seed
      (Nat.prime_of_mem_primeFactors hq) (by omega) ha4 (Nat.dvd_of_mem_primeFactors hq)
    have hfrontier : ∃ q ∈ (2 ^ padicValNat 2 n + 1).primeFactors, 175000 < q ∧ q % 8 = 1 := ⟨q, hq, hlarge, hq8⟩
    by_cases hmod : padicValNat 2 n % 8 = 4
    · exact (hA n hn hUnique he800 he ha12 ha32 ha4096 hb0 ht0 he0 ha0 ha1 ha2 hEven hcA hcE ha4
        hmod hbinary hternary hfrontier).trans ((le_max_left A B).trans (le_max_right _ _))
    · have ha8 : 8 ∣ padicValNat 2 n := by omega
      exact (hB n hn hUnique he800 he ha12 ha32 ha4096 hb0 ht0 he0 ha0 ha1 ha2 hEven hcA hcE ha4
        ha8 hbinary hternary hfrontier).trans ((le_max_right A B).trans (le_max_right _ _))
  · have hceil : ∀ q ∈ (2 ^ padicValNat 2 n + 1).primeFactors, q ≤ 175000 :=
      fun q hq => le_of_not_gt (fun h => hw ⟨q, hq, h⟩)
    exact (bounded_binary (squarefree_binary hn hUnique haEven) hceil (by decide : 175000 ≤ 2 ^ 18)).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
