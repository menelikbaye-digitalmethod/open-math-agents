import OMAReductions.R_OeisA34693_exists_k_R1
import Mathlib

-- Reduction OeisA34693.exists_k.R1.H2.R2 of step OeisA34693.exists_k.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA34693_exists_k_R1_H2_R2

/-- For odd moduli, search only the even multipliers. -/
def H1 : Prop :=
  ∀ m : ℕ, 2000 < m → m % 2 = 1 →
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime

/-- The moduli divisible by four. -/
def H2 : Prop :=
  ∀ m : ℕ, 500 < m →
    ∃ k < 4 * m, (4 * m * k + 1).Prime

private def primeByTrialDivision (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (p.sqrt - 1)).all (fun d => decide (p % (d + 2) ≠ 0))

private theorem prime_of_trialDivision (p : ℕ) (hp : primeByTrialDivision p = true) :
    p.Prime := by
  obtain ⟨hTwo, hAll⟩ := Bool.and_eq_true_iff.mp hp
  refine Nat.prime_def_le_sqrt.mpr ⟨of_decide_eq_true hTwo, ?_⟩
  intro d hd hds hDvd
  have hmem : d - 2 ∈ List.range (p.sqrt - 1) := List.mem_range.mpr (by omega)
  have h := of_decide_eq_true (List.all_eq_true.mp hAll (d - 2) hmem)
  exact h (by simpa only [Nat.sub_add_cancel hd] using Nat.mod_eq_zero_of_dvd hDvd)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem small_even_witness (i : Fin 500) :
    ∃ j : Fin 22, ((4 * i.val + 2002) * (j.val + 1) + 1).Prime := by
  have h :
      (List.range 500).all (fun m =>
        (List.range 22).any (fun j =>
          primeByTrialDivision ((4 * m + 2002) * (j + 1) + 1))) = true := by
    decide +kernel
  have hi := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  obtain ⟨j, hj, hp⟩ := List.any_eq_true.mp hi
  exact ⟨⟨j, List.mem_range.mp hj⟩, prime_of_trialDivision _ hp⟩

theorem main : H1 → H2 → OMA.R_OeisA34693_exists_k_R1.H2 := by
  intro hOdd hFour n hn
  by_cases hnOdd : n % 2 = 1
  · obtain ⟨j, hj, hp⟩ := hOdd n hn hnOdd
    have hProduct : n * (2 * j) = 2 * n * j := by ac_rfl
    exact ⟨2 * j, hj, by simpa only [hProduct] using hp⟩
  by_cases hnFour : 4 ∣ n
  · obtain ⟨m, rfl⟩ := hnFour
    exact hFour m (by omega)
  have hnModFour : n % 4 = 2 := by
    have hnNonzero : n % 4 ≠ 0 := fun h => hnFour (Nat.dvd_of_mod_eq_zero h)
    omega
  by_cases hnSmall : n ≤ 4000
  · let i : Fin 500 := ⟨(n - 2002) / 4, by omega⟩
    have hi : 4 * i.val + 2002 = n := by
      dsimp [i]
      omega
    obtain ⟨j, hp⟩ := small_even_witness i
    exact ⟨j.val + 1, by have := j.isLt; omega, by simpa only [hi] using hp⟩
  · have hnDouble : 2 * (n / 2) = n := by omega
    have hmOdd : n / 2 % 2 = 1 := by omega
    obtain ⟨j, hj, hp⟩ := hOdd (n / 2) (by omega) hmOdd
    exact ⟨j, by omega, by simpa only [hnDouble] using hp⟩

end OMA.R_OeisA34693_exists_k_R1_H2_R2
