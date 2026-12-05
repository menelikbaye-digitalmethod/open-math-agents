import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H2.R2.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H2.R2.H2.R1.H1
-- Credit: @John-A-McMahon

/-!
The parent prime r (with p dividing 1 + r) lies in S, so r divides the right side of the
unitary balance exactly once, hence r divides the seed 2^a + 1, the core sum sigma, or
some shifted factor 1 + s with s in S. This splits the target into three cases.
The sigma case is elementary: r is at most sigma, which is below 2c, so p is bounded by c.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2 (u_eq_seed_mul_sigma)

-- Case 1: the parent prime r divides the seed 2^a + 1.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → ¬ 3 ∣ c →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    σ < 2 * c → ¬ 3 ∣ σ →
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → a % 2 = 0 → 4 ≤ S.card → 3 ∈ S → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * ∏ q ∈ S, q →
      ∀ p ∈ S, 3 ≤ (1 + p).factorization 2 → p % 24 = 23 →
        ¬ p ∣ 2 ^ a + 1 → ¬ p ∣ σ →
        (1 + p).factorization 3 = 1 →
        (∀ q ∈ S, q ≠ p → q ≠ 3 → q % 3 = 1) →
        ∀ r ∈ S, p ∣ 1 + r → 4 * p - 1 ≤ r →
        r ∣ 2 ^ a + 1 →
        (1 + p).factorization 2 ≤ V

-- Case 2: the parent prime r divides a further shifted factor 1 + s, s in S, s at least 2r - 1.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → ¬ 3 ∣ c →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    σ < 2 * c → ¬ 3 ∣ σ →
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → a % 2 = 0 → 4 ≤ S.card → 3 ∈ S → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * ∏ q ∈ S, q →
      ∀ p ∈ S, 3 ≤ (1 + p).factorization 2 → p % 24 = 23 →
        ¬ p ∣ 2 ^ a + 1 → ¬ p ∣ σ →
        (1 + p).factorization 3 = 1 →
        (∀ q ∈ S, q ≠ p → q ≠ 3 → q % 3 = 1) →
        ∀ r ∈ S, p ∣ 1 + r → 4 * p - 1 ≤ r →
        (∃ s ∈ S, r ∣ 1 + s ∧ 2 * r - 1 ≤ s) →
        (1 + p).factorization 2 ≤ V

-- Case 3: the parent prime r divides the core sum sigma (elementary, bounded by c).
def H3 : Prop :=
  ∀ c : ℕ, Odd c →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    σ < 2 * c →
    ∃ V : ℕ, ∀ p r : ℕ, 4 * p - 1 ≤ r → r ∣ σ →
        (1 + p).factorization 2 ≤ V

lemma sharpen_child {S : Finset ℕ} {r : ℕ} (hr : 3 ≤ r) (hrp : r.Prime)
    (hprime : ∀ q ∈ S, q.Prime) (hS3 : ∀ q ∈ S, 3 ≤ q)
    (h : ∃ s ∈ S, r ∣ 1 + s) :
    ∃ s ∈ S, r ∣ 1 + s ∧ 2 * r - 1 ≤ s := by
  obtain ⟨s, hs, hrd⟩ := h
  have hs3 := hS3 s hs
  have hsodd := (hprime s hs).odd_of_ne_two (by omega)
  have hrodd := hrp.odd_of_ne_two (by omega)
  have htwo : 2 ∣ 1 + s := by obtain ⟨k, hk⟩ := hsodd; exact ⟨k + 1, by omega⟩
  have hcop : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    obtain ⟨k, hk⟩ := hrodd; omega)
  obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd htwo hrd
  have hk1 : k ≠ 0 := by rintro rfl; simp at hk
  have hle := Nat.mul_le_mul_left (2 * r) (show 1 ≤ k by omega)
  refine ⟨s, hs, hrd, ?_⟩
  rw [← hk] at hle
  omega

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1.H1 := by
  intro h1 h2 h3 c hc hpow hcard hc3 σ hσlt hσ3
  obtain ⟨V1, hV1⟩ := h1 c hc hpow hcard hc3 hσlt hσ3
  obtain ⟨V2, hV2⟩ := h2 c hc hpow hcard hc3 hσlt hσ3
  obtain ⟨V3, hV3⟩ := h3 c hc hσlt
  refine ⟨max V1 (max V2 V3), ?_⟩
  intro a S b u ha hae hS h3S hsub hprime hbal p hp hv2 hp24 hnseed hnσ hv3 hmod hpar
  obtain ⟨r, hr, hpr, hrle⟩ := hpar
  have hrp := (hprime r hr).1
  have hu : u = (2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
    u_eq_seed_mul_sigma hc (by omega)
  have hrdvd : r ∣ u * ∏ q ∈ S, (1 + q) := by
    rw [hbal]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hr) _
  rw [hu] at hrdvd
  rcases (Nat.Prime.dvd_mul hrp).mp hrdvd with hseed | hprod
  · rcases (Nat.Prime.dvd_mul hrp).mp hseed with hs | hs
    · exact le_trans (hV1 a S ha hae hS h3S hsub hprime hbal p hp hv2 hp24 hnseed hnσ hv3
        hmod r hr hpr hrle hs) (le_max_left _ _)
    · exact le_trans (hV3 p r hrle hs) (le_trans (le_max_right _ _) (le_max_right _ _))
  · have hex : ∃ s ∈ S, r ∣ 1 + s := (Prime.dvd_finset_prod_iff hrp.prime _).mp hprod
    have hS3 : ∀ q ∈ S, 3 ≤ q := fun q hq => (Finset.mem_Icc.mp (hsub hq)).1
    have hp3 := hS3 p hp
    have hsharp := sharpen_child (by omega) hrp (fun q hq => (hprime q hq).1) hS3 hex
    exact le_trans (hV2 a S ha hae hS h3S hsub hprime hbal p hp hv2 hp24 hnseed hnσ hv3
        hmod r hr hpr hrle hsharp) (le_trans (le_max_left _ _) (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1_H1_R1
