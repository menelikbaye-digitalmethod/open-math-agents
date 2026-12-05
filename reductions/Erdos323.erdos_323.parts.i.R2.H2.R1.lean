import OMAReductions.R_Erdos323_erdos_323_parts_i_R2
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! # Sums of powers counted with a bound on their multiplicity

The first hypothesis is an explicit finite estimate for two squares. For
higher powers the second counts only represented values whose number of
ordered representations is itself bounded by a small power of the cutoff. -/
-- Credit: @Aranduil

namespace OMA.R_Erdos323_erdos_323_parts_i_R2_H2_R1

open Finset

private lemma one_count (x : ℕ) : Erdos323.f 1 1 x = x+1 := by
  have he : {n : ℕ | n ≤ x ∧ ∃ v : Fin 1 → ℕ, n = ∑ i, v i ^ 1} = ↑(range (x+1)) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨And.left, fun hn => ⟨hn, fun _ => n, by simp⟩⟩
  rw [Erdos323.f, he, Set.ncard_coe_finset, Finset.card_range]

/-- An elementary divisor estimate gives an explicit constant at every cutoff. -/
def H1 : Prop :=
  ∀ j : ℕ, 0 < j → ∀ x : ℕ, 1 ≤ x →
    x^j ≤ (4 * j^(2^j))^j * Erdos323.f 2 2 x ^ j * x

/-- There are enough represented values even after deleting all sums with
more than a constant times the j-th root of x ordered representations. -/
def H2 : Prop :=
  ∀ k ≥ 3, ∀ j : ℕ, 0 < j → ∃ C N : ℕ, ∀ x ≥ N,
    let B := Nat.nthRoot k x + 1
    let reps := fun n : ℕ => (univ.filter (fun v : Fin k → Fin B =>
      ∑ i, (v i : ℕ)^k = n)).card
    let L := (range (x+1)).filter (fun n => 0 < reps n ∧ reps n ^ j ≤ C^j * x)
    x^j ≤ C^j * L.card^j * x

theorem main : H1 → H2 → OMA.R_Erdos323_erdos_323_parts_i_R2.H2 := by
  intro sqcount thincount k hk j hj
  by_cases hk1 : k = 1
  · subst k
    refine ⟨1,1,fun x hx => ?_⟩
    rw [one_count, one_pow, one_mul]
    exact (Nat.pow_le_pow_left (Nat.le_succ x) j).trans (Nat.le_mul_of_pos_right _ hx)
  by_cases hk2 : k = 2
  · subst k
    exact ⟨_,1,sqcount j hj⟩
  obtain ⟨C,N,h⟩ := thincount k (by omega) j hj
  refine ⟨C,N,fun x hx => ?_⟩
  let B := Nat.nthRoot k x + 1
  let reps := fun n : ℕ => (univ.filter (fun v : Fin k → Fin B => ∑ i, (v i : ℕ)^k = n)).card
  let L := (range (x+1)).filter (fun n => 0 < reps n ∧ reps n^j ≤ C^j*x)
  have hc : L.card ≤ Erdos323.f k k x := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard
    · intro n hn
      obtain ⟨hn,hm,_⟩ := Finset.mem_filter.mp (show n ∈ L from hn)
      obtain ⟨v,hv⟩ := Finset.card_pos.mp hm
      exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hn), fun i => (v i : ℕ),
        (Finset.mem_filter.mp hv).2.symm⟩
    · exact (Set.finite_le_nat x).subset (fun _ hn => hn.1)
  exact (h x hx).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc j)))

end OMA.R_Erdos323_erdos_323_parts_i_R2_H2_R1