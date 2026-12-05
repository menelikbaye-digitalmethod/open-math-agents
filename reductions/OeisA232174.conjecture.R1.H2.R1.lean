import OMAReductions.R_OeisA232174_conjecture_R1

/-!
Zhi-Wei Sun's simultaneous prime problem, above the finite range split
at 6000 (upstream PR 59997). Sieve the quadratic value Q up to n while
requiring a prime linear value. Since Q < n³, each composite survivor
has exactly two prime factors with multiplicity. The second estimate
limits the concentration of these semiprimes among the survivors.
-/

namespace OMA.R_OeisA232174_conjecture_R1_H2_R1

/-- Occupancy of the sifted set, without requiring a prime quadratic value. -/
def H1 : Prop :=
  ∀ n : ℕ, 6000 < n →
    ((Finset.Ico 1 n).filter fun y =>
      (n - y + n * y).Prime ∧ n < ((n - y)^2 + n * y^2).minFac).Nonempty

/-- A uniform bound strictly below one for the fraction of composite survivors.
The inequality allows both counts to be zero. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 6000 < n →
    let candidates := (Finset.Ico 1 n).filter fun y =>
      (n - y + n * y).Prime ∧ n < ((n - y)^2 + n * y^2).minFac
    let bad := candidates.filter fun y => ¬ ((n - y)^2 + n * y^2).Prime
    (C + 1) * bad.card ≤ C * candidates.card

theorem main : H1 → H2 → OMA.R_OeisA232174_conjecture_R1.H2 := by
  intro occupancy density n hn
  obtain ⟨C, hC⟩ := density
  let candidates := (Finset.Ico 1 n).filter fun y =>
      (n - y + n * y).Prime ∧ n < ((n - y)^2 + n * y^2).minFac
  have pos : 0 < candidates.card := Finset.card_pos.mpr (occupancy n hn)
  by_contra none
  have allBad : (candidates.filter fun y => ¬ ((n - y)^2 + n * y^2).Prime) = candidates := by
    apply Finset.filter_true_of_mem
    intro y hy prime
    obtain ⟨inRange, linear, _⟩ := Finset.mem_filter.mp (show y ∈ ((Finset.Ico 1 n).filter fun y =>
      (n - y + n * y).Prime ∧ n < ((n - y)^2 + n * y^2).minFac) from hy)
    obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp inRange
    exact none ⟨n - y, y, by omega, lo, by omega, linear, prime⟩
  have bound : (C + 1) * (candidates.filter fun y => ¬ ((n - y)^2 + n * y^2).Prime).card
      ≤ C * candidates.card := hC n hn
  rw [allBad, Nat.add_mul, Nat.one_mul] at bound
  omega

end OMA.R_OeisA232174_conjecture_R1_H2_R1
