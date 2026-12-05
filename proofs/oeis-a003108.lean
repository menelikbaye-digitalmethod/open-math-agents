import OMAStatements.S_oeis_a003108
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic

/-! The proposed inverse is the product of the geometric series in X and X⁸.
Its coefficient at degree 27 is four, but the cube partitions include 27 as a fifth option. -/

namespace OMAA003108Helpers
open OMA.S_oeis_a003108

def q1 : Nat.Partition 27 := ⟨{27}, by decide, by decide⟩
def q2 : Nat.Partition 27 := ⟨Multiset.replicate 27 1, by decide, by decide⟩
def q3 : Nat.Partition 27 := ⟨Multiset.replicate 19 1 + {8}, by decide, by decide⟩
def q4 : Nat.Partition 27 :=
  ⟨Multiset.replicate 11 1 + Multiset.replicate 2 8, by decide, by decide⟩
def q5 : Nat.Partition 27 :=
  ⟨Multiset.replicate 3 1 + Multiset.replicate 3 8, by decide, by decide⟩

theorem hcube (x : ℕ) (hx : x = 1 ∨ x = 8 ∨ x = 27) : ∃ k : ℕ, 1 ≤ k ∧ x = k ^ 3 := by
  rcases hx with rfl | rfl | rfl
  · exact ⟨1, le_rfl, rfl⟩
  · exact ⟨2, by norm_num, rfl⟩
  · exact ⟨3, by norm_num, rfl⟩

theorem lower : 5 ≤ a003108 27 := by
  classical
  have hS : ({q1, q2, q3, q4, q5} : Finset (Nat.Partition 27)).card = 5 := by decide
  rw [← hS]
  unfold a003108
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  intro x hx
  apply hcube
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    simp [q1, q2, q3, q4, q5] at hx <;> omega

end OMAA003108Helpers

open OMAA003108Helpers OMA.S_oeis_a003108 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a003108.main) := by
  intro h
  let F : PowerSeries ℤ := mk 1
  let G : PowerSeries ℤ := mk fun n => if n % 8 = 0 then 1 else 0
  let P : PowerSeries ℤ := (1 - X) * (1 - X ^ 8)
  have inv8 : (1 - X ^ 8) * G = 1 := by
    ext n
    rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul']
    simp only [G, coeff_mk, coeff_one]
    split_ifs <;> omega
  have inv : P * (F * G) = 1 := by
    calc
      _ = (F * (1 - X)) * ((1 - X ^ 8) * G) := by dsimp [P]; ring
      _ = 1 := by rw [mk_one_mul_one_sub_eq_one ℤ, inv8, one_mul]
  have hA : P * mk (fun n => (a003108 n : ℤ)) = 1 := by
    rw [show P = 1 - X - X ^ 8 + X ^ 9 by dsimp [P]; ring]
    exact h
  have eq := congrArg ((F * G) * ·) hA
  rw [← mul_assoc, mul_comm (F * G) P, inv, one_mul, mul_one] at eq
  have c27 : coeff 27 (F * G) = 4 := by
    rw [coeff_mul]
    simp only [F, G, coeff_mk, Pi.one_apply, one_mul]
    decide +kernel
  have conflict := congrArg (coeff 27) eq
  rw [coeff_mk, c27] at conflict
  have := lower
  omega
