import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2_H2_R1

/-!
The factor 46633 of the 354689 component forces a repeated odd prime congruent
to one modulo three. When both 46633 and 3331 have odd exponent, their
contributions at 7 add, as do the contributions of 3331 and the binary
component at 17.

The proof uses @adammcarter's unitary product identity (#619) and @CataP97's
binary valuation at 17 (#40529). The two edges to 7 also occur in
@adammcarter's `kill3_e641` for the single repeated prime 3 (#8843).
Here @npnelson's parent reduction (#57126) supplies the exponent class at
354689. Lifting the exponent at its cofactor gives the bounds below.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2_H2_R1_H1_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open Erdos1052SeedAmplification (seed17_valuation)

/-- Valuations of any selection of components fit within the exponent in n. -/
private theorem component_budget {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (large : 2 < p) {T : Finset ℕ} (sub : T ⊆ n.primeFactors) :
    ∑ r ∈ T, padicValNat p (1 + r ^ n.factorization r) ≤ n.factorization p := by
  calc
    _ ≤ ∑ r ∈ n.primeFactors, padicValNat p (1 + r ^ n.factorization r) :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; exact Nat.zero_le _)
    _ = (∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r)).factorization p := by
      rw [Nat.factorization_prod_apply (fun _ _ => by positivity)]
      simp only [Nat.factorization_def _ hp]
    _ = n.factorization p := by
      rw [prod_eq_two_mul hn, Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) large), zero_add]

private theorem single_budget {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (large : 2 < p) (hr : r ∈ n.primeFactors) :
    padicValNat p (1 + r ^ n.factorization r) ≤ n.factorization p := by
  simpa using component_budget hn hp large (T := {r}) (by simpa using hr)

private theorem pair_budget {n p r s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (large : 2 < p) (hr : r ∈ n.primeFactors)
    (hs : s ∈ n.primeFactors) (ne : r ≠ s) :
    padicValNat p (1 + r ^ n.factorization r) + padicValNat p (1 + s ^ n.factorization s)
      ≤ n.factorization p := by
  have sub : ({r, s} : Finset ℕ) ⊆ n.primeFactors := by
    intro z hz
    rcases mem_insert.mp hz with h | h
    · exact h ▸ hr
    · exact (mem_singleton.mp h) ▸ hs
  simpa [ne] using component_budget hn hp large sub

private theorem odd_valuation {p b e : ℕ} (hp : p.Prime) (po : Odd p)
    (div : p ∣ b + 1) (nd : ¬ p ∣ b) (odd : Odd e) :
    padicValNat p (1 + b ^ e) = padicValNat p (b + 1) + padicValNat p e := by
  let : Fact p.Prime := ⟨hp⟩
  simpa only [one_pow, Nat.add_comm 1 (b ^ e)] using
    padicValNat.pow_add_pow (p := p) (x := b) (y := 1) po div nd odd

theorem cofactor_valuation {e : ℕ} (he : e % 8 = 4) :
    padicValNat 46633 (1 + 354689 ^ e) = 1 + padicValNat 46633 e := by
  let : Fact (Nat.Prime 46633) := ⟨by norm_num⟩
  obtain ⟨k, hk⟩ : ∃ k, e = 4 * k := ⟨e / 4, by omega⟩
  have odd : Odd k := Nat.odd_iff.mpr (by omega)
  have v := odd_valuation (p := 46633) (b := 354689 ^ 4) Fact.out
    (by decide) (by decide) (by decide) odd
  rw [hk, pow_mul, padicValNat.mul (by decide) odd.pos.ne',
    padicValNat.eq_zero_of_not_dvd (by decide : ¬46633 ∣ 4), zero_add]
  simpa only [show padicValNat 46633 (354689 ^ 4 + 1) = 1 by decide +kernel] using v

private theorem mem_factors {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (pos : 0 < n.factorization p) : p ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_iff_one_le_factorization hn.2.ne').mpr pos, hn.2.ne'⟩

/-- The three cases give a repeated prime at 46633, 3331, or 7 respectively. -/
theorem cofactor_cases {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (binary : padicValNat 2 n % 8 = 4) (core : n.factorization 354689 % 8 = 4) :
    (46633 ^ 2 ∣ n ∧ Even (n.factorization 46633) ∧
      1 + padicValNat 46633 (n.factorization 354689) ≤ n.factorization 46633) ∨
    (3331 ^ 2 ∣ n ∧ Odd (n.factorization 46633) ∧ Even (n.factorization 3331) ∧
      1 + padicValNat 3331 (n.factorization 46633) ≤ n.factorization 3331 ∧
      1 + padicValNat 7 (n.factorization 46633) ≤ n.factorization 7) ∨
    (7 ^ 3 ∣ n ∧ Odd (n.factorization 46633) ∧ Odd (n.factorization 3331) ∧
      3 + padicValNat 7 (n.factorization 46633) + padicValNat 7 (n.factorization 3331)
        ≤ n.factorization 7 ∧
      2 + padicValNat 17 (padicValNat 2 n) + padicValNat 17 (n.factorization 3331)
        ≤ n.factorization 17) := by
  have core_mem := mem_factors hn (p := 354689) (by norm_num) (by omega)
  have at46633 := single_budget hn (p := 46633) (by norm_num) (by decide) core_mem
  rw [cofactor_valuation core] at at46633
  by_cases even46633 : Even (n.factorization 46633)
  · left
    have h := Nat.even_iff.mp even46633
    exact ⟨(Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 46633) hn.2.ne').mpr
      (by omega), even46633, at46633⟩
  right
  have odd46633 := Nat.not_even_iff_odd.mp even46633
  have mem46633 := mem_factors hn (p := 46633) (by norm_num) (by omega)
  have v7_from46633 := odd_valuation (p := 7) (b := 46633) (by decide) (by decide) (by decide) (by decide) odd46633
  have v3331_from46633 := odd_valuation (p := 3331) (b := 46633) (by norm_num) (by decide) (by decide) (by decide) odd46633
  rw [show padicValNat 7 (46633 + 1) = 1 by decide +kernel] at v7_from46633
  rw [show padicValNat 3331 (46633 + 1) = 1 by decide +kernel] at v3331_from46633
  have at3331 := single_budget hn (p := 3331) (by norm_num) (by decide) mem46633
  rw [v3331_from46633] at at3331
  by_cases even3331 : Even (n.factorization 3331)
  · left
    have h := Nat.even_iff.mp even3331
    have seven := single_budget hn (p := 7) (by decide) (by decide) mem46633
    rw [v7_from46633] at seven
    exact ⟨(Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 3331) hn.2.ne').mpr
      (by omega), odd46633, even3331, at3331, seven⟩
  right
  have odd3331 := Nat.not_even_iff_odd.mp even3331
  have mem3331 := mem_factors hn (p := 3331) (by norm_num) (by omega)
  have v7_from3331 := odd_valuation (p := 7) (b := 3331) (by decide) (by decide) (by decide) (by decide) odd3331
  have v17_from3331 := odd_valuation (p := 17) (b := 3331) (by decide) (by decide) (by decide) (by decide) odd3331
  rw [show padicValNat 7 (3331 + 1) = 2 by decide +kernel] at v7_from3331
  rw [show padicValNat 17 (3331 + 1) = 1 by decide +kernel] at v17_from3331
  have seven := pair_budget hn (p := 7) (by decide) (by decide) mem46633 mem3331 (by decide)
  rw [v7_from46633, v7_from3331] at seven
  have two_mem : 2 ∈ n.primeFactors := mem_factors hn Nat.prime_two (by
    rw [Nat.factorization_def _ Nat.prime_two]
    omega)
  have seventeen := pair_budget hn (p := 17) (by decide) (by decide) two_mem mem3331 (by decide)
  rw [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1 (2 ^ _),
    seed17_valuation binary, v17_from3331] at seventeen
  exact ⟨(Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 7) hn.2.ne').mpr
    (by omega), odd46633, odd3331, by omega, by omega⟩

/-- A repeated prime from this three-element set lies outside the primes that
are two modulo three in the parent reduction. -/
theorem repeated_cofactor {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (binary : padicValNat 2 n % 8 = 4) (core : n.factorization 354689 % 8 = 4) :
    46633 ∈ S ∨ 3331 ∈ S ∨ 7 ∈ S := by
  rcases cofactor_cases hn binary core with h | h | h
  · exact Or.inl ((hS _).mpr ⟨by norm_num, by decide, h.1⟩)
  · exact Or.inr (Or.inl ((hS _).mpr ⟨by norm_num, by decide, h.1⟩))
  · exact Or.inr (Or.inr ((hS _).mpr ⟨by decide, by decide, (by decide : 7^2 ∣ 7^3).trans h.1⟩))

theorem repeated_support_bound {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (binary : padicValNat 2 n % 8 = 4) (core : n.factorization 354689 % 8 = 4)
    (h17 : 17 ∈ S) (hc : 354689 ^ 2 ∣ n) (h113 : 113 ∈ S) (hP : 1501720415371049 ∈ S)
    (count : padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card) :
    max 5 (padicValNat 17 (padicValNat 2 n) + 2) ≤ S.card := by
  have h354689 : 354689 ∈ S := (hS _).mpr ⟨by norm_num, by decide, hc⟩
  let T := S.filter (fun q => q % 3 = 2)
  let K : Finset ℕ := {17, 113, 354689, 1501720415371049}
  have incl : K ⊆ T := by
    intro q h
    simp only [K, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals exact mem_filter.mpr ⟨by assumption, by decide⟩
  have four : 4 ≤ T.card := (show K.card = 4 by decide) ▸ card_le_card incl
  obtain ⟨r, hr, res⟩ : ∃ r ∈ S, r % 3 = 1 := by
    rcases repeated_cofactor hn hS binary core with h | h | h
    · exact ⟨46633, h, by decide⟩
    · exact ⟨3331, h, by decide⟩
    · exact ⟨7, h, by decide⟩
  have newPrime : r ∉ T := by simp [T, res]
  have larger := card_le_card (insert_subset hr (filter_subset (fun q => q % 3 = 2) S))
  change (insert r T).card ≤ S.card at larger
  rw [card_insert_of_notMem newPrime] at larger
  change _ ≤ T.card at count
  omega

/-- Both the square and the valuation at 46633 are forced when its exponent is even. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    n.factorization 354689 % 8 = 4 → 113 ∈ S →
    1501720415371049 ∈ S →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 354689 ∧
      ((r ≠ 113 ∧ 113 ∣ 1 + r ^ n.factorization r) ∨
       (r ≠ 1501720415371049 ∧ 1501720415371049 ∣ 1 + r ^ n.factorization r))) →
    max 5 (padicValNat 17 (padicValNat 2 n) + 2) ≤ S.card →
    (46633 ^ 2 ∣ n ∧ Even (n.factorization 46633) ∧
      1 + padicValNat 46633 (n.factorization 354689) ≤ n.factorization 46633) →
    padicValNat 2 n ≤ A

/-- An odd exponent at 46633 and an even one at 3331 force a square at 3331. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    n.factorization 354689 % 8 = 4 → 113 ∈ S →
    1501720415371049 ∈ S →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 354689 ∧
      ((r ≠ 113 ∧ 113 ∣ 1 + r ^ n.factorization r) ∨
       (r ≠ 1501720415371049 ∧ 1501720415371049 ∣ 1 + r ^ n.factorization r))) →
    max 5 (padicValNat 17 (padicValNat 2 n) + 2) ≤ S.card →
    (3331 ^ 2 ∣ n ∧ Odd (n.factorization 46633) ∧ Even (n.factorization 3331) ∧
      1 + padicValNat 3331 (n.factorization 46633) ≤ n.factorization 3331 ∧
      1 + padicValNat 7 (n.factorization 46633) ≤ n.factorization 7) →
    padicValNat 2 n ≤ A

/-- Two odd exponents give simultaneous valuation bounds at 7 and 17. -/
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    n.factorization 354689 % 8 = 4 → 113 ∈ S →
    1501720415371049 ∈ S →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 354689 ∧
      ((r ≠ 113 ∧ 113 ∣ 1 + r ^ n.factorization r) ∨
       (r ≠ 1501720415371049 ∧ 1501720415371049 ∣ 1 + r ^ n.factorization r))) →
    max 5 (padicValNat 17 (padicValNat 2 n) + 2) ≤ S.card →
    (7 ^ 3 ∣ n ∧ Odd (n.factorization 46633) ∧ Odd (n.factorization 3331) ∧
      3 + padicValNat 7 (n.factorization 46633) + padicValNat 7 (n.factorization 3331)
        ≤ n.factorization 7 ∧
      2 + padicValNat 17 (padicValNat 2 n) + padicValNat 17 (n.factorization 3331)
        ≤ n.factorization 17) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2_H2_R1.H1 := by
  rintro ⟨A, bA⟩ ⟨B, bB⟩ ⟨C, bC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn S hS hc hfail h3 heven hmin simple parity seed cardpar sources binary h17
    d17 sq count stage core h113 hP supplier
  have size := repeated_support_bound hn hS binary core h17 sq h113 hP count
  rcases cofactor_cases hn binary core with h | h | h
  · exact (bA n hn S hS hc hfail h3 heven hmin simple parity seed cardpar sources binary h17
      d17 sq count stage core h113 hP supplier size h).trans (le_max_left _ _)
  · exact (bB n hn S hS hc hfail h3 heven hmin simple parity seed cardpar sources binary h17
      d17 sq count stage core h113 hP supplier size h).trans ((le_max_left B C).trans (le_max_right _ _))
  · exact (bC n hn S hS hc hfail h3 heven hmin simple parity seed cardpar sources binary h17
      d17 sq count stage core h113 hP supplier size h).trans ((le_max_right B C).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2_H2_R1_H1_R2


