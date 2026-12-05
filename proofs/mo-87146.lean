import OMAStatements.S_mo_87146
import Mathlib

namespace OMA.P_mo_87146

open OMA.S_mo_87146

private theorem submodules_supremumFounded (R : Type*) [Ring R] [IsArtinianRing R]
    (M : Type*) [AddCommGroup M] [Module R M] :
    SupremumFounded (Submodule R M) := by
  intro X Y hXY
  obtain ⟨m, hmY, hmX⟩ := SetLike.not_le_iff_exists.mp (not_le_of_gt hXY)
  let C := Submodule.span R ({m} : Set M)
  have hCY : C ≤ Y := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmY)
  have hCX : ¬ C ≤ X := fun h => hmX (h (Submodule.subset_span (Set.mem_singleton m)))
  let : IsArtinian R C := isArtinian_span_of_finite R (Set.finite_singleton m)
  let e := Submodule.MapSubtype.orderIso C
  let candidates : Set (Submodule R C) := {T | ¬ (e T).val ≤ X}
  have hnonempty : candidates.Nonempty := by
    refine ⟨e.symm ⟨C, le_rfl⟩, ?_⟩
    simpa [candidates] using hCX
  obtain ⟨S, hS, hminimal⟩ := IsArtinian.set_has_minimal candidates hnonempty
  refine ⟨(e S).val, minimal_iff_forall_lt.mpr ⟨⟨(e S).property.trans hCY, hS⟩, ?_⟩⟩
  intro T hTS hT
  let T' : {T : Submodule R M // T ≤ C} := ⟨T, hTS.le.trans (e S).property⟩
  have hmem : e.symm T' ∈ candidates := by
    simpa [candidates, T'] using hT.2
  have hlt : e.symm T' < S := by
    simpa using e.symm.strictMono (show T' < e S from hTS)
  exact hminimal _ hmem hlt

private theorem infinite_singleton_span (R : Type*) [Ring R] [Infinite R] :
    ∃ m : ℕ →₀ R, Infinite (Submodule.span R ({m} : Set (ℕ →₀ R))) := by
  let m : ℕ →₀ R := Finsupp.single 0 1
  refine ⟨m, ?_⟩
  let embed (r : R) : Submodule.span R ({m} : Set (ℕ →₀ R)) :=
    ⟨r • m, Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton m))⟩
  refine Infinite.of_injective embed ?_
  intro a b h
  simpa [embed, m] using congrArg
    (fun f : Submodule.span R ({m} : Set (ℕ →₀ R)) => (f.val : ℕ →₀ R) 0) h

private theorem bot_not_dually_compact (R : Type*) [Ring R] [Nontrivial R] :
    ¬ IsCompactElement (OrderDual.toDual (⊥ : Submodule R (ℕ →₀ R))) := by
  intro hcompact
  let tail (n : ℕ) := Finsupp.supported R R (Set.Ici n)
  let dualTail (n : ℕ) : (Submodule R (ℕ →₀ R))ᵒᵈ := OrderDual.toDual (tail n)
  have hdirected : Directed (· ≤ ·) dualTail := by
    intro i j
    refine ⟨max i j, ?_, ?_⟩
    · exact Finsupp.supported_mono (Set.Ici_subset_Ici.mpr (le_max_left i j))
    · exact Finsupp.supported_mono (Set.Ici_subset_Ici.mpr (le_max_right i j))
  have hempty : (⋂ n : ℕ, Set.Ici n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact Nat.not_succ_le_self i (Set.mem_iInter.mp hi (i + 1))
  have hinf : (⨅ n, tail n) = ⊥ := by
    change (⨅ n : ℕ, Finsupp.supported R R (Set.Ici n)) = ⊥
    rw [← Finsupp.supported_iInter, hempty, Finsupp.supported_empty]
  have hsup : OrderDual.toDual (⊥ : Submodule R (ℕ →₀ R)) ≤ sSup (Set.range dualTail) := by
    change (⨅ n, tail n) ≤ ⊥
    rw [hinf]
  obtain ⟨_, ⟨n, rfl⟩, hle⟩ :=
    (CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le _ _).mp hcompact
      (Set.range dualTail) (Set.range_nonempty _) (directedOn_range.mpr hdirected) hsup
  have hle' : tail n ≤ ⊥ := hle
  have hsingle : Finsupp.single n (1 : R) ∈ tail n :=
    Finsupp.single_mem_supported R 1 (Set.mem_Ici.mpr le_rfl)
  have hzero : (Finsupp.single n (1 : R) : ℕ →₀ R) = 0 := (Submodule.mem_bot R).mp (hle' hsingle)
  exact (one_ne_zero : (1 : R) ≠ 0)
    (by simpa using congrArg (fun f : ℕ →₀ R => f n) hzero)

end OMA.P_mo_87146

theorem OMA.solution : type_of% @OMA.S_mo_87146.main := by
  intro R _ _ _
  exact ⟨OMA.P_mo_87146.submodules_supremumFounded R (ℕ →₀ R),
    OMA.P_mo_87146.infinite_singleton_span R, ⊥,
    OMA.P_mo_87146.bot_not_dually_compact R⟩
