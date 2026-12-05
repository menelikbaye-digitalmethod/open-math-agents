import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2

-- Reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R4 of step Erdos1052.erdos_1052.R2.H1.R2.H1
-- Credit: @survexman

/-!
# Supplier trichotomy for the largest repeated odd prime

Write `2 * n = ∏ (1 + r ^ v_r(n))` for a unitary perfect `n`. Every odd prime `q` of `n`
divides the shift `1 + r ^ v_r(n)` of some other component `r` (a supplier of `q`). The radical
of the repeated odd primes is bounded as soon as the largest repeated odd prime `q` is, and
`q` falls in one of three cases, according to its suppliers:
- `H1`: the two-component supplies `q`, that is `q ∣ 1 + 2 ^ v_2(n)`;
- `H2`: a strictly smaller repeated odd prime `t` supplies `q`;
- `H3`: every supplier of `q` is a simple odd prime `s` (then `q ∣ 1 + s`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4

/-- Bound the largest repeated odd prime when the two-component supplies it. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), t ≤ q) →
      q ∣ 1 + 2 ^ n.factorization 2 → q ≤ A

/-- Bound the largest repeated odd prime when a smaller repeated odd prime supplies it. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), t ≤ q) →
      ∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        t < q → q ∣ 1 + t ^ n.factorization t → q ≤ B

/-- Bound the largest repeated odd prime when all of its suppliers are simple odd primes. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), t ≤ q) →
      (∀ r ∈ n.primeFactors, q ∣ 1 + r ^ n.factorization r →
        r ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) →
      (∃ s ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), q ∣ 1 + s) →
      q ≤ C

open OMA.R_Erdos1052_erdos_1052_R2 in
/-- Every odd prime of a unitary perfect number divides the shift of another component. -/
theorem supply {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors) :
    ∃ r ∈ n.primeFactors, r ≠ p ∧ p ∣ 1 + r ^ n.factorization r := by
  obtain ⟨hpos, heq⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at heq
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hd : p ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [heq]; exact (Nat.dvd_of_mem_primeFactors hp).mul_left 2
  obtain ⟨r, hr, hrp⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hd
  refine ⟨r, hr, ?_, hrp⟩
  rintro rfl
  have h0 : n.factorization r ≠ 0 := (hpp.factorization_pos_of_dvd hpos.ne'
    (Nat.dvd_of_mem_primeFactors hp)).ne'
  have : r ∣ 1 := (Nat.dvd_add_left (dvd_pow_self r h0)).mp hrp
  exact hpp.one_lt.ne' (Nat.dvd_one.mp this)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨(A + B + C) ^ (A + B + C), fun n hn hcard => ?_⟩
  have hmax : ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), t ≤ q) →
      q ≤ A + B + C := by
    intro q hq hqmax
    by_cases hall : ∀ r ∈ n.primeFactors, q ∣ 1 + r ^ n.factorization r →
        r ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    · obtain ⟨r, hr, -, hd⟩ := supply hn (Finset.mem_filter.mp hq).1
      have hrS := hall r hr hd
      have hd' : q ∣ 1 + r := by
        have h := hd
        rw [(Finset.mem_filter.mp hrS).2.2, pow_one] at h
        exact h
      have := hC n hn hcard q hq hqmax hall ⟨r, hrS, hd'⟩
      omega
    · push_neg at hall
      obtain ⟨r, hr, hd, hrS⟩ := hall
      by_cases hr2 : r = 2
      · subst hr2
        have := hA n hn hcard q hq hqmax hd
        omega
      · have hrR : r ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) :=
          Finset.mem_filter.mpr ⟨hr, hr2, fun h1 => hrS (Finset.mem_filter.mpr ⟨hr, hr2, h1⟩)⟩
        have hne : r ≠ q := by
          rintro rfl
          have hrp := Nat.prime_of_mem_primeFactors hr
          have h0 : n.factorization r ≠ 0 := (hrp.factorization_pos_of_dvd hn.2.ne'
            (Nat.dvd_of_mem_primeFactors hr)).ne'
          have : r ∣ 1 := (Nat.dvd_add_left (dvd_pow_self r h0)).mp hd
          exact hrp.one_lt.ne' (Nat.dvd_one.mp this)
        have := hB n hn hcard q hq hqmax r hrR (lt_of_le_of_ne (hqmax r hrR) hne) hd
        omega
  have hle : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p ≤ A + B + C := by
    intro p hp
    exact (Finset.le_max' _ p hp).trans
      (hmax _ (Finset.max'_mem _ ⟨p, hp⟩) (fun t ht => Finset.le_max' _ t ht))
  have hpos : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), 1 ≤ p :=
    fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le
  have hsub : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) ⊆
      Finset.Icc 1 (A + B + C) :=
    fun p hp => Finset.mem_Icc.mpr ⟨hpos p hp, hle p hp⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  by_cases h0 : A + B + C = 0
  · have hempty : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have h1 := hpos p hp
      have h2 := hle p hp
      omega
    rw [hempty, Finset.prod_empty, h0]
    simp
  · exact (Finset.prod_le_pow_card _ _ _ hle).trans
      (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h0) hc)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4
