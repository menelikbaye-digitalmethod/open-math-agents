import OMAReductions.R_OeisA223086_conjecture_R1

/-! Reduce collisions at late indices to return periods of the orbit of 64.
Desk note #59936 by @kyka776 records the inverse and the collision/return equivalence. -/

namespace OMA.R_OeisA223086_conjecture_R1_H2_R1

open OeisA223086

private theorem step_injective : Function.Injective step := by
  let previous (n : ℕ) : ℕ :=
    if n % 3 = 0 then 2 * (n / 3)
    else if n % 3 = 1 then 4 * (n / 3) + 1
    else 4 * (n / 3) + 3
  have hleft : Function.LeftInverse previous step := by
    intro n
    unfold previous step
    split <;> (repeat' split) <;> omega
  exact hleft.injective

private theorem equal_iterates_of_le {i j : ℕ} (hle : i ≤ j)
    (h : (step^[i]) 64 = (step^[j]) 64)
    (havoid : ∀ k : ℕ, 0 < k → k ≤ j - i → (step^[k]) 64 ≠ 64) :
    i = j := by
  by_contra hne
  have e : i + (j - i) = j := by omega
  have he : (step^[i]) 64 = (step^[i]) ((step^[j-i]) 64) := by
    rw [← Function.iterate_add_apply, e]
    exact h
  have hr := (step_injective.iterate i) he
  exact havoid (j-i) (by omega) le_rfl hr.symm

/-- Exclude candidate periods from 1 through 1048576 by a finite trajectory check. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 1048576 → (step^[k]) 64 ≠ 64

/-- Exclude every candidate period beyond the verified prefix. -/
def H2 : Prop :=
  ∀ k : ℕ, 1048576 < k → (step^[k]) 64 ≠ 64

theorem main : H1 → H2 → OMA.R_OeisA223086_conjecture_R1.H2 := by
  intro h1 h2 i j hi hj _ hij
  have havoid : ∀ k : ℕ, 0 < k → (step^[k]) 64 ≠ 64 := by
    intro k hk
    rcases le_or_gt k 1048576 with h | h
    · exact h1 k hk h
    · exact h2 k h
  change (step^[i-1]) 64 = (step^[j-1]) 64 at hij
  rcases le_total i j with hle | hle
  · have e := equal_iterates_of_le (by omega) hij (fun k hk _ => havoid k hk)
    omega
  · have e := equal_iterates_of_le (by omega) hij.symm (fun k hk _ => havoid k hk)
    omega

end OMA.R_OeisA223086_conjecture_R1_H2_R1
