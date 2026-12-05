import OMAReductions.R_oeis_a137996_R1_H1_R1

-- Reduction oeis-a137996.R1.H1.R1.H2.R1 of step oeis-a137996.R1.H1.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a137996_R1_H1_R1_H2_R1

private def triangular (k : ℕ) : ℕ := k * (k + 1) / 2

private def indexLimit (n : ℕ) : ℕ := ((8 * n + 1).sqrt - 1) / 2

private def residual (n k : ℕ) : ℕ := n - triangular k

private def fourthRoot (n : ℕ) : ℕ := n.sqrt.sqrt

private def cubeRoot (n : ℕ) : ℕ := Nat.nthRoot 3 n

/-- Search the initial indices and the indices leaving a small residual. -/
private def edgeHit (n : ℕ) : Prop :=
  ∃ k ≤ indexLimit n, triangular k ≤ n ∧
    (k ≤ max 128 (2 * cubeRoot n) ∨ residual n k ≤ (cubeRoot n + 1) ^ 2) ∧
    (residual n k = 0 ∨ (residual n k).Prime)

private def survivors (n bound : ℕ) : Finset ℕ :=
  (Finset.range (indexLimit n + 1)).filter fun k =>
    2 ≤ residual n k ∧ bound < (residual n k).minFac

private def compositeSurvivors (n : ℕ) : Finset ℕ :=
  (survivors n (cubeRoot n)).filter fun k =>
    (residual n k).minFac ≤ (residual n k).sqrt

/-- Increasing the sieve cutoff from the fourth root to the cube root
retains more than half of the candidates when the edge search fails. -/
def H1 : Prop :=
  ∀ n : ℕ, 8000 < n → Even n → ¬ edgeHit n →
    (survivors n (fourthRoot n)).card < 2 * (survivors n (cubeRoot n)).card

/-- Composite survivors account for at most half of the candidates
from the fourth-root sieve when the edge search fails. -/
def H2 : Prop :=
  ∀ n : ℕ, 8000 < n → Even n → ¬ edgeHit n →
    2 * (compositeSurvivors n).card ≤ (survivors n (fourthRoot n)).card

theorem main : H1 → H2 → OMA.R_oeis_a137996_R1_H1_R1.H2 := by
  intro h1 h2 n hn he
  classical
  by_cases hedge : edgeHit n
  · obtain ⟨k, _, hk, _, hres⟩ := hedge
    exact ⟨residual n k, k, hres, by
      change n - triangular k + triangular k = n
      exact Nat.sub_add_cancel hk⟩
  · have hlarge := h1 n hn he hedge
    have hsmall := h2 n hn he hedge
    have hcard : (compositeSurvivors n).card < (survivors n (cubeRoot n)).card := by
      omega
    obtain ⟨k, hk, hkc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hr : 2 ≤ residual n k := (Finset.mem_filter.mp hk).2.1
    have hp : (residual n k).Prime := by
      by_contra hnp
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < residual n k) hnp
      exact hkc (Finset.mem_filter.mpr ⟨hk, Nat.le_sqrt'.mpr hsq⟩)
    have htri : triangular k ≤ n := by
      unfold residual at hr
      omega
    exact ⟨residual n k, k, Or.inr hp, by
      change n - triangular k + triangular k = n
      exact Nat.sub_add_cancel htri⟩

end OMA.R_oeis_a137996_R1_H1_R1_H2_R1
