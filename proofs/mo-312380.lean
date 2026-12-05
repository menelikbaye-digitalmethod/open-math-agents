import OMAStatements.S_mo_312380
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.Linarith

-- Problem: Fisher-type bound for set systems with pairwise intersections ≤ 1 (MathOverflow 312380)
-- Upstream: formal-conjectures statements/mo-312380.lean (declaration OMA.S_mo_312380.main)
-- Credit: @yhay81
-- The 2-subsets of different members are disjoint families of 2-subsets of Fin n, so
-- n * C(k,2) ≤ C(n,2). The Fano plane is checked by decide.

namespace OMA.P312380

theorem two_choose (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

theorem bound (n k : ℕ) (S : Finset (Finset (Fin n))) (hn : 0 < n) (hS : S.card = n)
    (hk : ∀ A ∈ S, A.card = k) (h1 : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1) :
    k * (k - 1) ≤ n - 1 := by
  classical
  have hdisj : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.powersetCard 2) := by
    intro A hA B hB hAB
    rw [Function.onFun, Finset.disjoint_left]
    intro T hTA hTB
    rw [Finset.mem_powersetCard] at hTA hTB
    have hsub : T ⊆ A ∩ B := Finset.subset_inter hTA.1 hTB.1
    have := Finset.card_le_card hsub
    have := h1 A hA B hB hAB
    omega
  have hcard : (S.biUnion (fun A => A.powersetCard 2)).card = n * k.choose 2 := by
    rw [Finset.card_biUnion hdisj]
    rw [Finset.sum_congr rfl (fun A hA => by rw [Finset.card_powersetCard, hk A hA])]
    rw [Finset.sum_const, hS]
    simp
  have hsub : S.biUnion (fun A => A.powersetCard 2) ⊆ (Finset.univ : Finset (Fin n)).powersetCard 2 :=
    Finset.biUnion_subset.2 (fun A _ => Finset.powersetCard_mono (Finset.subset_univ A))
  have hle := Finset.card_le_card hsub
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hle
  have h2 : n * (k * (k - 1)) ≤ n * (n - 1) := by
    rw [← two_choose, ← two_choose]
    nlinarith
  exact Nat.le_of_mul_le_mul_left h2 hn

end OMA.P312380

open OMA.P312380 in
theorem OMA.solution : type_of% @OMA.S_mo_312380.main := by
  refine ⟨bound, ?_⟩
  refine ⟨{{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}},
    by decide, by decide, by decide⟩
