import OMAReductions.R_oeis_a282058_R1

-- Reduction oeis-a282058.R1.H1.R1 of step oeis-a282058.R1.H1
-- Credit: @Alewawa

namespace OMA.R_oeis_a282058_R1_H1_R1

open OMA.S_oeis_a282058

/-- The case where `8 * n + 1` is coprime to 3. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → n % 3 ≠ 1 → ¬ IsTri n → n ∉ known → IsTriPlusTwoOddSq n

/-- The case where the 3-adic valuation of `8 * n + 1` is 1, 2 or 3. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → n % 3 = 1 → n % 81 ≠ 10 →
    ¬ IsTri n → n ∉ known → IsTriPlusTwoOddSq n

private theorem triangular_lift (k : ℕ) :
    (9 * k + 4) * (9 * k + 4 + 1) / 2 = 81 * (k * (k + 1) / 2) + 10 := by
  have heven : 2 ∣ k * (k + 1) := by
    rcases Nat.mod_two_eq_zero_or_one k with he | ho
    · exact dvd_mul_of_dvd_left (by omega) _
    · exact dvd_mul_of_dvd_right (by omega) _
  obtain ⟨a, ha⟩ := heven
  have hpoly : (9 * k + 4) * (9 * k + 4 + 1) = 81 * (k * (k + 1)) + 20 := by
    ring
  omega

private theorem representation_lift {r : ℕ} (hr : IsTriPlusTwoOddSq r) :
    IsTriPlusTwoOddSq (81 * r + 10) := by
  rcases hr with ⟨k, i, j, rfl⟩
  refine ⟨9 * k + 4, 9 * i + 4, 9 * j + 4, ?_⟩
  rw [triangular_lift]
  ring

private theorem known_lift (r : ℕ) (hr : r ∈ known) (ho : Odd r) :
    IsTriPlusTwoOddSq (81 * r + 10) := by
  obtain ⟨a, ha⟩ := ho
  simp only [known, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (exfalso; omega)
  · exact ⟨5, 5, 10, by decide⟩
  · exact ⟨1, 1, 13, by decide⟩
  · exact ⟨2, 16, 24, by decide⟩
  · exact ⟨29, 19, 29, by decide⟩
  · exact ⟨25, 22, 28, by decide⟩
  · exact ⟨21, 25, 32, by decide⟩
  · exact ⟨41, 37, 39, by decide⟩
  · exact ⟨37, 37, 40, by decide⟩
  · exact ⟨17, 37, 44, by decide⟩
  · exact ⟨38, 52, 65, by decide⟩
  · exact ⟨62, 64, 72, by decide⟩
  · exact ⟨18, 70, 72, by decide⟩
  · exact ⟨61, 88, 103, by decide⟩
  · exact ⟨70, 97, 103, by decide⟩

theorem main : H1 → H2 → OMA.R_oeis_a282058_R1.H1 := by
  intro h1 h2
  change ∀ n : ℕ, 0 < n → Odd n → ¬ IsTri n → ¬ IsTriPlusTwoOddSq n → n ∈ known
  suffices represent : ∀ n : ℕ, Odd n → ¬ IsTri n → n ∉ known → IsTriPlusTwoOddSq n by
    intro n _ ho ht hs
    by_contra hk
    exact hs (represent n ho ht hk)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ho ht hk
    by_cases h81 : n % 81 = 10
    · let r := n / 81
      have heq : n = 81 * r + 10 := by
        dsimp [r]
        omega
      have hr_lt : r < n := by omega
      have hr_odd : Odd r := by
        obtain ⟨a, ha⟩ := ho
        exact ⟨r / 2, by omega⟩
      have hr_tri : ¬ IsTri r := by
        rintro ⟨k, hk⟩
        apply ht
        exact ⟨9 * k + 4, by rw [heq, triangular_lift, ← hk]⟩
      rw [heq]
      by_cases hr_known : r ∈ known
      · exact known_lift r hr_known hr_odd
      · exact representation_lift (ih r hr_lt hr_odd hr_tri hr_known)
    · by_cases h3 : n % 3 = 1
      · exact h2 n ho h3 h81 ht hk
      · exact h1 n ho h3 ht hk

end OMA.R_oeis_a282058_R1_H1_R1
