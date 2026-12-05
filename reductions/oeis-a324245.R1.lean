import OMAStatements.S_oeis_a324245

-- Credit: @flcl42
-- The odd-coordinate map is the Vaillant–Delarue map of OEIS A324036.
-- Transfer its first descents to A324245, after removing the residue
-- classes whose first four iterates already guarantee a strict descent.

namespace OMA.R_oeis_a324245_R1

open OMA.S_oeis_a324245

/-- The change of coordinates intertwines every iterate of the two maps. -/
def H1 : Prop :=
  let s := fun m : ℕ => if m % 4 = 3 then (3*m+1)/2
    else if m % 8 = 1 then (3*m+1)/4 else (m-1)/4
  ∀ n k : ℕ, s^[k] (2*n+1) = 2*a^[k] n+1

/-- Positive inputs outside twelve residue classes descend within four steps. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
    n % 64 ∉ ([13, 15, 19, 23, 31, 35, 45, 47, 51, 55, 61, 63] : List ℕ) →
    ∃ j : ℕ, j ≤ 4 ∧ a^[j] n < n

/-- First descent in the odd coordinates for the remaining residue classes. -/
def H3 : Prop :=
  let s := fun m : ℕ => if m % 4 = 3 then (3*m+1)/2
    else if m % 8 = 1 then (3*m+1)/4 else (m-1)/4
  ∀ n : ℕ, n % 64 ∈ ([13, 15, 19, 23, 31, 35, 45, 47, 51, 55, 61, 63] : List ℕ) →
    ∃ j : ℕ, s^[j] (2*n+1) < 2*n+1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a324245.main := by
  intro ht he hr n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · exact ⟨0, by simpa using hz⟩
    have hd : ∃ j : ℕ, a^[j] n < n := by
      by_cases hmem : n % 64 ∈ ([13, 15, 19, 23, 31, 35, 45, 47, 51, 55, 61, 63] : List ℕ)
      · obtain ⟨j, hj⟩ := hr n hmem
        rw [ht n j] at hj
        exact ⟨j, by omega⟩
      · obtain ⟨j, _, hj⟩ := he n (by omega) hmem
        exact ⟨j, hj⟩
    obtain ⟨j, hj⟩ := hd
    obtain ⟨k, hk⟩ := ih _ hj
    exact ⟨k+j, by rwa [Function.iterate_add_apply]⟩

end OMA.R_oeis_a324245_R1
