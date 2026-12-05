import OMAStatements.S_mo_443229
import Mathlib
open OMA.S_mo_443229 Set
open scoped Topology
private lemma atZero {P : ℕ → Prop} (hp : P 0) : value P = 1 := by
  classical
  have he : ∃ n, P n := ⟨0, hp⟩
  simp only [value, dif_pos he, (Nat.find_eq_zero he).mpr hp, pow_zero]
theorem OMA.solution : type_of% @OMA.S_mo_443229.main := by
  classical
  constructor
  · intro A
    refine ⟨fun n x y => n = 0 ∧ x ∈ A ∧ y.val = 0, ?_, ?_⟩
    · intro n x z h
      have hh := (h ⟨1, by constructor <;> norm_num⟩).2.2
      norm_num at hh
    · intro x
      by_cases hx : x ∈ A
      · rw [if_pos hx]; exact atZero ⟨rfl, hx, rfl⟩
      · simp [g, value, hx]
  · intro p hp
    rw [upperSemicontinuous_iff_isClosed_preimage]
    intro a
    by_cases ha : a ≤ 0
    · have hnon : ∀ z, 0 ≤ modified p z := by
        intro z
        unfold modified value
        split <;> positivity
      convert isClosed_univ (X := I × I) using 1
      ext z
      simp [ha.trans (hnon z)]
    · have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : (1/2 : ℝ) < 1)
      obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds (lt_of_not_ge ha)))
      let S : Set I := {x | a ≤ value (fun n => ∀ y, p n x y)}
      have hfin : S.Finite := by
        apply Set.Finite.subset (s := ⋃ n ∈ Finset.range N, {x : I | ∀ y, p n x y})
        · apply (Finset.finite_toSet _).biUnion
          intro n hn
          exact Set.Subsingleton.finite (fun x hx z hz => hp n x z hx hz)
        · intro x hx
          change a ≤ value _ at hx
          unfold value at hx
          split at hx
          next h =>
            exact mem_iUnion.mpr ⟨Nat.find h, mem_iUnion.mpr ⟨Finset.mem_range.mpr (by by_contra! hh; exact (not_lt_of_ge hx) (hN _ hh)), Nat.find_spec h⟩⟩
          next => exact (ha hx).elim
      exact hfin.isClosed.preimage continuous_fst
