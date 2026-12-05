import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R2_H3_R1
import Mathlib.NumberTheory.Multiplicity

/-!
# Separating repeated primes by their actual contribution at three

Credit: @leonli7cb-netizen. The underlying LTE valuation identity also occurs in
@bennybuoy's `Erdos1052.erdos_1052.R4.H1.R3.H2.R1`; the unitary product identity
is already in the imported reduction tree. Here these give a weighted count and
a single-contributor description at valuation one.

Write A for the primes congruent to 2 modulo 3 with odd exponent in n, and S
for the repeated odd primes. When 3 divides n but 9 does not, A is a singleton
with neither extra charge, so at most one member of S requires accounting beyond
S minus A. When 9 divides n, separate S minus A from the contributors whose
exponent is at least three. A residue of 8 modulo 9 and an exponent divisible
by 3 each consume an extra unit; they can be charged to the same prime.
The three resulting uniform bounds are hypotheses, not claims proved here.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R2_H3_R1_H2_R1

private theorem contributor_iff (p e : ℕ) : 3 ∣ 1 + p ^ e ↔ p % 3 = 2 ∧ Odd e := by
  constructor
  · intro hd
    have hr : p ^ e % 3 = 2 := by omega
    constructor
    · by_contra hne
      have hres : p % 3 = 0 ∨ p % 3 = 1 := by omega
      rw [Nat.pow_mod] at hr
      rcases hres with h | h
      · cases e <;> simp [h] at hr
      · simp [h] at hr
    · by_contra hnot
      obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp hnot
      rw [hj, pow_add, Nat.mul_mod] at hr
      have hres : p ^ j % 3 = 0 ∨ p ^ j % 3 = 1 ∨ p ^ j % 3 = 2 := by omega
      rcases hres with h | h | h <;> simp [h] at hr
  · rintro ⟨hp, ⟨j, rfl⟩⟩
    have hsq : (p ^ 2) % 3 = 1 := by rw [Nat.pow_mod, hp]
    have hpow : p ^ (2 * j + 1) % 3 = 2 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod (p ^ 2), hsq, hp]; simp
    omega

private theorem component (p e : ℕ) : padicValNat 3 (1 + p ^ e) =
    if p % 3 = 2 ∧ Odd e then padicValNat 3 (p + 1) + padicValNat 3 e else 0 := by
  split_ifs with h
  · obtain ⟨hp, he⟩ := h
    simpa [add_comm] using (padicValNat.pow_add_pow (p := 3) (x := p) (y := 1)
      (by decide) (by omega) (by omega) he)
  · exact padicValNat.eq_zero_of_not_dvd (fun hd => h ((contributor_iff p e).mp hd))

private theorem budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    padicValNat 3 n = ∑ p ∈ n.primeFactors with p % 3 = 2 ∧ Odd (n.factorization p),
      (padicValNat 3 (p + 1) + padicValNat 3 (n.factorization p)) := by
  have h := congrArg (fun m : ℕ => m.factorization 3)
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn)
  have hpos : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := by intros; positivity
  simp only [Nat.factorization_prod_apply hpos, Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne',
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add] at h
  rw [← Nat.factorization_def n Nat.prime_three, ← h, Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ => (Nat.factorization_def _ Nat.prime_three).trans
    (component p (n.factorization p))

theorem charged_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let A := n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
    A.card + (A.filter (fun p => p % 9 = 8)).card +
      (A.filter (fun p => 3 ∣ n.factorization p)).card ≤ padicValNat 3 n := by
  intro A
  rw [budget hn]
  change _ ≤ ∑ p ∈ A, (padicValNat 3 (p + 1) + padicValNat 3 (n.factorization p))
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hr, ho⟩ := (Finset.mem_filter.mp hp).2
  have h1 : 1 ≤ padicValNat 3 (p + 1) := (padicValNat_dvd_iff_le (by omega)).mp
    (by simpa using (by omega : 3 ∣ p + 1))
  have h2 (h : p % 9 = 8) : 2 ≤ padicValNat 3 (p + 1) :=
    (padicValNat_dvd_iff_le (by omega)).mp (by change 9 ∣ p + 1; omega)
  have he (h : 3 ∣ n.factorization p) : 1 ≤ padicValNat 3 (n.factorization p) :=
    (padicValNat_dvd_iff_le ho.pos.ne').mp (by simpa using h)
  split_ifs <;> omega

theorem valuation_one_class {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hv : padicValNat 3 n = 1) :
    let A := n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
    ∃ p, A = {p} ∧ p % 9 ≠ 8 ∧ ¬ 3 ∣ n.factorization p := by
  intro A
  have b := budget hn
  change padicValNat 3 n = ∑ p ∈ A, _ at b
  have c := charged_bound hn
  change A.card + (A.filter _).card + (A.filter _).card ≤ padicValNat 3 n at c
  have hne : A.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at b
    omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (show A.card = 1 by have := hne.card_pos; omega)
  refine ⟨p, hp, ?_, ?_⟩
  · intro h
    have hm : p ∈ A.filter (fun q => q % 9 = 8) := by simp [hp, h]
    have := Finset.card_pos.mpr ⟨p, hm⟩
    have := hne.card_pos
    omega
  · intro h
    have hm : p ∈ A.filter (fun q => 3 ∣ n.factorization q) := by simp [hp, h]
    have := Finset.card_pos.mpr ⟨p, hm⟩
    have := hne.card_pos
    omega

/-- With a single contributor, bound only the repeated odd primes other than that contributor. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ∣ n → ¬ 9 ∣ n →
    let A := n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
    (∃ p, A = {p} ∧ p % 9 ≠ 8 ∧ ¬ 3 ∣ n.factorization p) → (S \ A).card ≤ B

/-- When nine divides n, bound repeated odd primes not contributing to the three-adic sum. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    9 ∣ n →
    let A := n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
    A.card + (A.filter (fun p => p % 9 = 8)).card +
      (A.filter (fun p => 3 ∣ n.factorization p)).card ≤ padicValNat 3 n → (S \ A).card ≤ B

/-- In the same high-valuation regime only contributors of odd exponent at least three
can still be repeated odd primes. Count them directly from the factorization. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    9 ∣ n →
    let A := n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
    A.card + (A.filter (fun p => p % 9 = 8)).card +
      (A.filter (fun p => 3 ∣ n.factorization p)).card ≤ padicValNat 3 n →
    (A.filter (fun p => p ≠ 2 ∧ 3 ≤ n.factorization p)).card ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R2_H3_R1.H2 := by
  rintro ⟨B₁, h₁⟩ ⟨B₂, h₂⟩ ⟨B₃, h₃⟩ _ _
  refine ⟨max (B₁ + 1) (B₂ + B₃), ?_⟩
  intro n hn hns S hS hbad hd3 _
  let A := n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
  have hpart := Finset.card_sdiff_add_card_inter S A
  by_cases hd9 : 9 ∣ n
  · have hb := charged_bound hn
    have hout := h₂ n hn hns S hS hbad hd9 hb
    have hreps := h₃ n hn hns S hS hbad hd9 hb
    have sub : S ∩ A ⊆ A.filter (fun p => p ≠ 2 ∧ 3 ≤ n.factorization p) := by
      intro p hp
      obtain ⟨hs, ha⟩ := Finset.mem_inter.mp hp
      obtain ⟨hpp, hne, hpow⟩ := (hS p).mp hs
      have hge := (hpp.pow_dvd_iff_le_factorization hn.2.ne').mp hpow
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp ha).2.2
      exact Finset.mem_filter.mpr ⟨ha, hne, by omega⟩
    exact hpart ▸ (Nat.add_le_add hout ((Finset.card_le_card sub).trans hreps)).trans (le_max_right _ _)
  · have hlo : 1 ≤ padicValNat 3 n := (padicValNat_dvd_iff_le hn.2.ne').mp (by simpa using hd3)
    have hhi : ¬ 2 ≤ padicValNat 3 n := fun h => hd9 ((padicValNat_dvd_iff_le hn.2.ne').mpr h)
    obtain ⟨p, hAp, hp9, he3⟩ := valuation_one_class hn (by omega)
    have hsing : A = {p} := hAp
    have hout := h₁ n hn hns S hS hbad hd3 hd9 ⟨p, hAp, hp9, he3⟩
    have hinter : (S ∩ A).card ≤ 1 := calc
      _ ≤ A.card := Finset.card_le_card Finset.inter_subset_right
      _ = 1 := by rw [hsing]; simp
    exact hpart ▸ (Nat.add_le_add hout hinter).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R2_H3_R1_H2_R1
