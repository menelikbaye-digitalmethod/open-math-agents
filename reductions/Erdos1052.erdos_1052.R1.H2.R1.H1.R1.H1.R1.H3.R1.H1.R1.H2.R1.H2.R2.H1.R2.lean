import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H1.R2

Credit: @cipherianable

Orthogonal residue-class counting and forced-source reduction (complementary to the odd-multiplier
sieve in R1):
In the `3^764` branch (`n.factorization 3 = 764`, `padicValNat 2 n = 2 * m` with `m` odd):
1. `1 + 2^2 = 5 ∣ 2^(2m) + 1` forces `5 ∈ P` as a seed prime, so no `p ∈ P` satisfies `5 ∣ p + 1`
   (`p % 5 ≠ 4`).
2. `1 + 3^4 = 82 = 2 * 41 ∣ 1 + 3^764` forces `41 ∈ P`, and `41 + 1 = 42 = 2 * 3 * 7` forces
   `7 ∈ P` with `41` as its unique source among simple primes (`p ≠ 41 → ¬ 7 ∣ p + 1`).
3. At most 764 simple primes in `P` satisfy `p % 3 = 2` (from `budget_kernel3`), and every
   `p ∈ P` with `p % 24 = 19` injectively maps to a `2 mod 3` prime dividing `(p + 1) / 4`.
   Thus every remaining simple odd prime lies in `1 mod 12` or `7 mod 24`, reducing the uniform
   exponent bound via Subbarao-Warren (`finite_card_primeFactors`) to bounding those two classes
   (`H1` and `H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow
  exists_prime_mod3 one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

private theorem forced_and_count_764 {P : Finset ℕ} {m : ℕ} (hm : Odd m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2 ^ (2 * m) + 1) * (1 + 3 ^ 764) * ∏ p ∈ P, (p + 1) =
      2 ^ (2 * m + 1) * 3 ^ 764 * ∏ p ∈ P, p) :
    5 ∈ P ∧ 41 ∈ P ∧ 7 ∈ P ∧
    (∀ p ∈ P, p % 5 ≠ 4) ∧
    (∀ p ∈ P, p ≠ 41 → ¬ 7 ∣ p + 1) ∧
    P.card ≤ (P.filter (fun p => p % 12 = 1)).card +
      (P.filter (fun p => p % 24 = 7)).card + 1528 := by
  classical
  obtain ⟨src, mem, unique, clash, _, _, core, _⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (by norm_num)) E
  have h2m_mod : (2 * m) % (2 * 2) = 2 := by
    obtain ⟨k, rfl⟩ := hm
    omega
  have h5seed : 5 ∣ 2 ^ (2 * m) + 1 := by
    simpa [add_comm] using (by decide : 5 ∣ 1 + 2 ^ 2).trans (one_add_pow_dvd_of_odd_mul h2m_mod)
  have h5P : 5 ∈ P := mem 5 (by norm_num) (by decide) (by decide) h5seed
  have h41core : 41 ∣ 1 + 3 ^ 764 :=
    (by decide : 41 ∣ 1 + 3 ^ 4).trans
      (one_add_pow_dvd_of_odd_mul (z := 3) (e0 := 4) (e := 764) (by decide))
  have h41P : 41 ∈ P := core 41 (by norm_num) (by decide) (by decide) h41core
  have h7P : 7 ∈ P := src 7 (by norm_num) (by decide) (by decide) 41 h41P (by decide)
  have hno5 : ∀ p ∈ P, p % 5 ≠ 4 := fun p hp hmod =>
    clash 5 (by norm_num) (by decide) (by decide) h5seed p hp (by omega)
  have hno7 : ∀ p ∈ P, p ≠ 41 → ¬ 7 ∣ p + 1 := fun p hp hne h7d =>
    hne (unique 7 (by norm_num) (by decide) (by decide) p hp 41 h41P h7d (by decide))
  let S := P.filter (fun p => p % 3 = 2)
  let T := P.filter (fun p => p % 24 = 19)
  have hS : S.card ≤ 764 := by
    by_contra! hlo
    apply budget_kernel3 hP h3 E (Finset.filter_subset _ _ : S ⊆ P)
    have hdiv : 3 ^ S.card ∣ ∏ p ∈ S, (p + 1) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega)
    exact ((pow_dvd_pow 3 (show 764 + 1 ≤ S.card by omega)).trans hdiv).trans (dvd_mul_left _ _)
  have hw : ∀ p ∈ T, ∃ q, q ∈ S ∧ q ∣ p + 1 := by
    intro p hp
    obtain ⟨hpP, hr⟩ := Finset.mem_filter.mp hp
    obtain ⟨q, hq, hd, hrq⟩ := exists_prime_mod3 ((p + 1) / 4) (by omega)
    have hodd : q ≠ 2 := by rintro rfl; omega
    have hn3 : q ∉ ({3} : Finset ℕ) := by simpa using (show q ≠ 3 by omega)
    have hd' : q ∣ p + 1 := hd.trans ⟨4, by omega⟩
    exact ⟨q, Finset.mem_filter.mpr ⟨src q hq hodd hn3 p hpP hd', hrq⟩, hd'⟩
  choose! f hf using hw
  have hT : T.card ≤ S.card := Finset.card_le_card_of_injOn f (fun p hp => (hf p hp).1) (by
    intro p hp r hr heq
    have hfP := Finset.mem_filter.mp (hf p hp).1
    obtain ⟨hq, hq2⟩ := hP _ hfP.1
    apply unique (f p) hq hq2 (by simp only [Finset.mem_singleton]; intro he; exact h3 (he ▸ hfP.1))
      p (Finset.mem_filter.mp hp).1 r (Finset.mem_filter.mp hr).1 (hf p hp).2
    rw [heq]
    exact (hf r hr).2)
  let A := P.filter (fun p => p % 12 = 1)
  let B := P.filter (fun p => p % 24 = 7)
  have hcover : P ⊆ (A ∪ B) ∪ (S ∪ T) := by
    intro p hp
    have hodd := (hP p hp).1.odd_of_ne_two (hP p hp).2
    have hnd : ¬ 3 ∣ p := fun hd =>
      h3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hd) ▸ hp)
    have hmod := Nat.odd_iff.mp hodd
    simp only [Finset.mem_union, A, B, S, T, Finset.mem_filter, hp, true_and]
    omega
  have hc := Finset.card_le_card hcover
  have hu := Finset.card_union_le (A ∪ B) (S ∪ T)
  have hv := Finset.card_union_le A B
  have hw' := Finset.card_union_le S T
  exact ⟨h5P, h41P, h7P, hno5, hno7, by change P.card ≤ A.card + B.card + 1528; omega⟩

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ m : ℕ, Odd m → padicValNat 2 n = 2 * m →
    (m.primeFactorsList.filter (fun p => p % 8 == 5 || p % 8 == 7)).length ≤ 381 →
    5 ∣ n → 41 ∣ n → 7 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p % 5 ≠ 4) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 41 → ¬ 7 ∣ p + 1) →
    (n.primeFactors.filter (fun p => p % 12 = 1)).card ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ m : ℕ, Odd m → padicValNat 2 n = 2 * m →
    (m.primeFactorsList.filter (fun p => p % 8 == 5 || p % 8 == 7)).length ≤ 381 →
    5 ∣ n → 41 ∣ n → 7 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p % 5 ≠ 4) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 41 → ¬ 7 ∣ p + 1) →
    (n.primeFactors.filter (fun p => p % 24 = 7)).card ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  let K := A1 + A2 + 1530
  have fin := (Set.finite_Iic K).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨B, hB⟩ := (fin.image (padicValNat 2)).bddAbove
  refine ⟨B, ?_⟩
  intro n hn hS he hsieve m hm h2m hfilt
  have hn0 : n ≠ 0 := hn.2.ne'
  have h3d : 3 ∣ n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hS 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3d, hn0⟩
  have hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp h2 h3
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpos := hp'.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hlt2 : ¬ 2 ≤ n.factorization p := fun hge =>
      h3 ((hS p).mp ⟨hp', h2, (hp'.pow_dvd_iff_le_factorization hn0).mpr hge⟩)
    omega
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3pf (by decide) hsimple
  rw [he, Nat.factorization_def n Nat.prime_two, h2m] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have h3P : 3 ∉ P := by simp [P]
  obtain ⟨h5P, h41P, h7P, hno5, hno7, hPcard⟩ := forced_and_count_764 hm hP h3P E
  have dvd_of_P {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have mem_P {p : ℕ} (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (h3 : p ≠ 3) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, hp⟩, by simp [h3]⟩
  have h1 := hA1 n hn hS he hsieve m hm h2m hfilt (dvd_of_P h5P) (dvd_of_P h41P) (dvd_of_P h7P)
    (fun p hp h2 h3 => hno5 p (mem_P hp h2 h3))
    (fun p hp h2 h3 h41 => hno7 p (mem_P hp h2 h3) h41)
  have h2 := hA2 n hn hS he hsieve m hm h2m hfilt (dvd_of_P h5P) (dvd_of_P h41P) (dvd_of_P h7P)
    (fun p hp h2 h3 => hno5 p (mem_P hp h2 h3))
    (fun p hp h2 h3 h41 => hno7 p (mem_P hp h2 h3) h41)
  have hPsub : P ⊆ n.primeFactors := fun p hp =>
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
  have hsub1 : (P.filter (fun p => p % 12 = 1)).card ≤
      (n.primeFactors.filter (fun p => p % 12 = 1)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hPsub)
  have hsub2 : (P.filter (fun p => p % 24 = 7)).card ≤
      (n.primeFactors.filter (fun p => p % 24 = 7)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hPsub)
  have hncover : n.primeFactors ⊆ insert 2 (insert 3 P) := by
    intro p hp
    by_cases hp2 : p = 2
    · simp [hp2]
    · by_cases hp3 : p = 3
      · simp [hp3]
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_P hp hp2 hp3))
  have hncard : n.primeFactors.card ≤ K := by
    have hle1 := Finset.card_le_card hncover
    have hle2 := Finset.card_insert_le 2 (insert 3 P)
    have hle3 := Finset.card_insert_le 3 P
    change P.card ≤ (P.filter (fun p => p % 12 = 1)).card +
      (P.filter (fun p => p % 24 = 7)).card + 1528 at hPcard
    dsimp [K]
    omega
  exact hB ⟨n, Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr hncard) ⟨hn, rfl⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H1_R2
