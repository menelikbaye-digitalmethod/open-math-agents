import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1

/-! The leaf bound is uniform in the seed prime p in a finite arithmetic range. Partition
that range at 36655, the cutoff that appears when 7927 does not divide to first power, and
partition by the residue of p modulo three, which governs whether the companion divisor is
2p-1 or 4p-1. The uniform bound is the maximum of finitely many per-class bounds. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1

private def seedPrimes : Finset ℕ :=
  (Finset.Icc 3151 201259).filter (fun p : ℕ ↦ p.Prime ∧ p ≠ 137089)

private def Tlow : Finset ℕ := seedPrimes.filter (fun p ↦ p ≤ 36655)

private def Thigh : Finset ℕ := seedPrimes.filter (fun p ↦ 36656 ≤ p)

/-- Shared leaf-shape: bound on v2(n) in the repeated-odd support case with at least four
repeated odd primes. -/
private def leafShape (P : Finset ℕ) : Prop :=
  ∀ p ∈ P,
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097 →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - N.card)) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    padicValNat 2 n % 128 = 64 →
    ((padicValNat 2 n).Coprime 39 ∧ ¬ 713 ∣ padicValNat 2 n) →
    4 ≤ S.card → S.card ≤ 18 →
    (¬ (7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n) → S.card ≤ 8 ∧ p ≤ 36655) → p ∈ S → (∀ z ∈ S, z ≠ 137089 → p ≤ z) →
    (67280421310721 ^ 8 ∣ n ∧ 8 ∣ n.factorization 67280421310721) →
    (274177 ^ 8 ∣ n ∧ 8 ∣ n.factorization 274177) →
    padicValNat 2 n ≤ A

def H1 : Prop := leafShape Tlow

def H2 : Prop := leafShape Thigh

/-- When Q, 274177, and p all lie in the repeated-odd support, the Q-layer of v2(n)/64 has
valuation at most fifteen. This is the Fin 15 schedule in the sibling fermat reduction. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
  (∀ z ∈ S, 128 ≤ z) → padicValNat 2 n % 128 = 64 → 3 ∣ n → 4 ≤ S.card → S.card ≤ 18 →
  ∀ p : ℕ, p ∈ (Finset.Icc 3151 201259).filter (fun p : ℕ ↦ p.Prime ∧ p ≠ 137089) →
    p ∈ S → 274177 ∈ S → 67280421310721 ∈ S →
    padicValNat 67280421310721 (padicValNat 2 n / 64) ≤ 15

private lemma mem_seed {p : ℕ} (h : p ∈ seedPrimes) :
    p ∈ (Finset.Icc 3151 201259).filter (fun p : ℕ ↦ p.Prime ∧ p ≠ 137089) := h

private lemma union_low_high (p : ℕ) (hp : p ∈ seedPrimes) :
    p ∈ Tlow ∨ p ∈ Thigh := by
  have ⟨lo, hi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
  by_cases h : p ≤ 36655
  · exact Or.inl (Finset.mem_filter.mpr ⟨hp, h⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨hp, by omega⟩)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  classical
  intro hLow hHigh _
  let T := seedPrimes
  have choose (p : ↥T) : ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097 →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - N.card)) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
      padicValNat 2 n % 128 = 64 →
      ((padicValNat 2 n).Coprime 39 ∧ ¬ 713 ∣ padicValNat 2 n) →
      4 ≤ S.card → S.card ≤ 18 →
      (¬ (7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n) → S.card ≤ 8 ∧ p.1 ≤ 36655) → p.1 ∈ S →
      (∀ z ∈ S, z ≠ 137089 → p.1 ≤ z) →
      (67280421310721 ^ 8 ∣ n ∧ 8 ∣ n.factorization 67280421310721) →
      (274177 ^ 8 ∣ n ∧ 8 ∣ n.factorization 274177) →
      padicValNat 2 n ≤ A := by
    rcases union_low_high p.1 p.2 with hlow | hhigh
    · obtain ⟨A,hA⟩ := hLow p.1 hlow
      exact ⟨A,hA⟩
    · obtain ⟨A,hA⟩ := hHigh p.1 hhigh
      exact ⟨A,hA⟩
  choose B HB using fun p : ↥T => choose p
  intro p hp
  refine ⟨B ⟨p, hp⟩, ?_⟩
  exact HB ⟨p, hp⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1