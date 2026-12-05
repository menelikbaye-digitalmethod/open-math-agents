import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1

/-! A simple prime contributing to the repeated Fermat divisor lies below an
ascending chain of simple prime factors. Its terminal prime is supplied either
by the Fermat seed or by a repeated component. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H1.R2.H3.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H1.R2.H3.R1.H3
-- Credit: @proxical

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R1

open scoped BigOperators
open LTS1052S4E (source_budget power_two_exponent)

private lemma twice_le_of_odd_dvd_even {q m : ℕ} (hq : Odd q) (hm : Even m)
    (hmpos : 0 < m) (hd : q ∣ m) : 2 * q ≤ m := by
  obtain ⟨k, rfl⟩ := hd
  have he := (Nat.even_mul.mp hm).resolve_left (Nat.not_even_iff_odd.mpr hq)
  obtain ⟨l, hl⟩ := he
  have hk : k ≠ 0 := by
    intro hk
    simp [hk] at hmpos
  simpa only [Nat.mul_comm 2 q] using Nat.mul_le_mul_left q (show 2 ≤ k by omega)

private lemma terminal_simple_source {n p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hp : p ∈ n.primeFactors.erase 2) (hp1 : n.factorization p = 1) (hp3 : 3 < p) :
    let P := n.primeFactors.erase 2
    let F := 2 ^ padicValNat 2 n + 1
    let E := fun u v : ℕ => v ∈ P ∧ n.factorization v = 1 ∧ u ∣ v + 1 ∧ 2 * u ≤ v + 1
    ∃ q ∈ P, p ≤ q ∧ n.factorization q = 1 ∧ Relation.ReflTransGen E p q ∧
      (F.factorization q = 1 ∨
        (¬ q ∣ F ∧ ∃ r ∈ S, (1 + r ^ n.factorization r).factorization q = 1 ∧
          2 * q ≤ 1 + r ^ n.factorization r)) := by
  classical
  intro P F E
  let reachable := P.filter fun q => p ≤ q ∧ n.factorization q = 1 ∧ Relation.ReflTransGen E p q
  have hne : reachable.Nonempty :=
    ⟨p, Finset.mem_filter.mpr ⟨hp, le_rfl, hp1, Relation.ReflTransGen.refl⟩⟩
  let q := reachable.max' hne
  have hq : q ∈ reachable := Finset.max'_mem _ _
  obtain ⟨hqP, hpq, hq1, hpath⟩ := Finset.mem_filter.mp hq
  refine ⟨q, hqP, hpq, hq1, hpath, ?_⟩
  have hqprime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hqP)
  have hqodd := hqprime.odd_of_ne_two (by omega)
  have hbudget := source_budget hn h2 hqprime (by omega)
  change n.factorization q = F.factorization q +
    ∑ r ∈ P, (1 + r ^ n.factorization r).factorization q at hbudget
  let val := fun r : ℕ => (1 + r ^ n.factorization r).factorization q
  by_cases hseed : q ∣ F
  · left
    have hpos := hqprime.factorization_pos_of_dvd (show F ≠ 0 by dsimp [F]; positivity) hseed
    omega
  · right
    refine ⟨hseed, ?_⟩
    have hzero : F.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hseed
    have hsum : ∑ r ∈ P, val r = 1 := by
      rw [hq1, hzero, zero_add] at hbudget
      exact hbudget.symm
    have hone : ∃ r ∈ P, val r ≠ 0 := by
      by_contra! hall
      rw [Finset.sum_eq_zero hall] at hsum
      omega
    obtain ⟨r, hr, hnonzero⟩ := hone
    have hle : val r ≤ ∑ s ∈ P, val s :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr
    have hval : val r = 1 := by omega
    have hdiv : q ∣ 1 + r ^ n.factorization r := by
      by_contra hnd
      exact hnonzero (Nat.factorization_eq_zero_of_not_dvd hnd)
    have hrf : r ∈ n.primeFactors := Finset.mem_of_mem_erase hr
    have hrp := Nat.prime_of_mem_primeFactors hrf
    have hr2 : r ≠ 2 := (Finset.mem_erase.mp hr).1
    have hrodd := hrp.odd_of_ne_two hr2
    have hrEven : Even (1 + r ^ n.factorization r) := by
      simpa only [Nat.add_comm] using (show Odd (r ^ n.factorization r) from hrodd.pow).add_one
    have hsize := twice_le_of_odd_dvd_even hqodd hrEven (by positivity) hdiv
    by_cases hr1 : n.factorization r = 1
    · rw [hr1, pow_one, Nat.add_comm] at hsize hdiv
      have hgreater : q < r := by omega
      have hrpath : Relation.ReflTransGen E p r := hpath.tail ⟨hr, hr1, hdiv, hsize⟩
      have hrreach : r ∈ reachable := Finset.mem_filter.mpr ⟨hr, by omega, hr1, hrpath⟩
      exact (not_lt_of_ge (Finset.le_max' reachable r hrreach) hgreater).elim
    · have hn0 : n ≠ 0 := hn.2.ne'
      have hexp := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hrf)
      have hrsq := (hrp.pow_dvd_iff_le_factorization hn0).mpr (show 2 ≤ n.factorization r by omega)
      exact ⟨r, (hS r).mpr ⟨hrp, hr2, hrsq⟩, hval, hsize⟩

private lemma fermat_source_congruence {a q : ℕ} (ha : 64 ≤ a) (ha2 : ordCompl[2] a = 1)
    (hq : q.Prime) (hd : q ∣ 2 ^ a + 1) : 4 * a ∣ q - 1 := by
  let k := a.factorization 2
  have he : a = 2 ^ k := power_two_exponent ha2
  have hk : 1 < k := by
    by_contra! hsmall
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hsmall
    rw [← he] at hle
    omega
  have hf : q ∣ Nat.fermatNumber k := by
    simpa only [Nat.fermatNumber, ← he] using hd
  obtain ⟨u, hu⟩ := Nat.fermat_primeFactors_one_lt k q hk hq hf
  refine ⟨u, ?_⟩
  rw [hu, Nat.add_sub_cancel, pow_add, ← he]
  ring

/-- The ascending simple-prime chain ends at a Fermat divisor. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    let a := padicValNat 2 n
    let P := n.primeFactors.erase 2
    let F := 2 ^ a + 1
    let E := fun u v : ℕ => v ∈ P ∧ n.factorization v = 1 ∧ u ∣ v + 1 ∧ 2 * u ≤ v + 1
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 →
    4 ≤ a → 4 ∣ a → ordCompl[2] a = 1 → n.factorization 3 = 1 →
    a + 1 = ∑ p ∈ P, (1 + p ^ n.factorization p).factorization 2 →
    64 ≤ a →
    (∀ z ∈ S, 6299 + 2101 * S.card ≤ 4 * z ∧ 2100 ≤ z) →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ F ∧
      2 * a ∣ z - 1 ∧ Even (n.factorization z) ∧
      (1 + z ^ n.factorization z).factorization 2 = 1 ∧ 2 * a + 1 ≤ z ∧
      n.factorization z = F.factorization z + ∑ p ∈ P, (1 + p ^ n.factorization p).factorization z ∧
      F.factorization z = 1 ∧
      ∃ p ∈ P, p ∉ S ∧ n.factorization p = 1 ∧ z ∣ p + 1 ∧ 4 * z - 1 ≤ p ∧
      ∃ q ∈ P, p ≤ q ∧ n.factorization q = 1 ∧ Relation.ReflTransGen E p q ∧
        F.factorization q = 1 ∧ 4 * a ∣ q - 1) → a ≤ A

/-- The ascending simple-prime chain ends at a factor of a repeated component plus one. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    let a := padicValNat 2 n
    let P := n.primeFactors.erase 2
    let F := 2 ^ a + 1
    let E := fun u v : ℕ => v ∈ P ∧ n.factorization v = 1 ∧ u ∣ v + 1 ∧ 2 * u ≤ v + 1
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 →
    4 ≤ a → 4 ∣ a → ordCompl[2] a = 1 → n.factorization 3 = 1 →
    a + 1 = ∑ p ∈ P, (1 + p ^ n.factorization p).factorization 2 →
    64 ≤ a →
    (∀ z ∈ S, 6299 + 2101 * S.card ≤ 4 * z ∧ 2100 ≤ z) →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ F ∧
      2 * a ∣ z - 1 ∧ Even (n.factorization z) ∧
      (1 + z ^ n.factorization z).factorization 2 = 1 ∧ 2 * a + 1 ≤ z ∧
      n.factorization z = F.factorization z + ∑ p ∈ P, (1 + p ^ n.factorization p).factorization z ∧
      F.factorization z = 1 ∧
      ∃ p ∈ P, p ∉ S ∧ n.factorization p = 1 ∧ z ∣ p + 1 ∧ 4 * z - 1 ≤ p ∧
      ∃ q ∈ P, p ≤ q ∧ n.factorization q = 1 ∧ Relation.ReflTransGen E p q ∧
        ¬ q ∣ F ∧ ∃ r ∈ S, (1 + r ^ n.factorization r).factorization q = 1 ∧
          2 * q ≤ 1 + r ^ n.factorization r) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1.H3 := by
  classical
  rintro ⟨A₁, fromFermat⟩ ⟨A₂, fromRepeated⟩
  refine ⟨max A₁ A₂, fun n hn hnsq S hS hmin hprod ha4 h4a hord h3 hsum ha hfloor hz => ?_⟩
  obtain ⟨z, hzS, hzp, hz137, hz24, hzd, hzord, hzeven, hzv2, hzlower, hzbudget, hzseed,
    p, hp, hpS, hp1, hpd, hplower⟩ := hz
  have htwo : 2 ∣ n := by
    have hfac : 1 ≤ n.factorization 2 := by
      rw [Nat.factorization_def n Nat.prime_two]
      omega
    simpa only [pow_one] using (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mpr hfac
  obtain ⟨q, hq, hpq, hq1, hpath, hsource⟩ :=
    terminal_simple_source hn htwo hS hp hp1 (by omega)
  rcases hsource with hseed | hr
  · have hqd : q ∣ 2 ^ padicValNat 2 n + 1 := by
      by_contra hd
      have hz0 := Nat.factorization_eq_zero_of_not_dvd hd
      omega
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
    have hcong := fermat_source_congruence ha hord hqp hqd
    exact (fromFermat n hn hnsq S hS hmin hprod ha4 h4a hord h3 hsum ha hfloor
      ⟨z, hzS, hzp, hz137, hz24, hzd, hzord, hzeven, hzv2, hzlower, hzbudget, hzseed,
        p, hp, hpS, hp1, hpd, hplower, q, hq, hpq, hq1, hpath, hseed, hcong⟩).trans
      (le_max_left _ _)
  · exact (fromRepeated n hn hnsq S hS hmin hprod ha4 h4a hord h3 hsum ha hfloor
      ⟨z, hzS, hzp, hz137, hz24, hzd, hzord, hzeven, hzv2, hzlower, hzbudget, hzseed,
        p, hp, hpS, hp1, hpd, hplower, q, hq, hpq, hq1, hpath, hr⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R1
