import OMAStatements.S_oeis_a060164

open Function

theorem OMA.solution : type_of% @OMA.S_oeis_a060164.main := by
  classical
  intro X f h₁ h₃
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hT : (ptsOfPeriod f 3).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hP : (ptsOfPeriod f 3 \ fixedPoints f).Finite := hT.sdiff
  let S := hP.toFinset
  have memS {x : X} : x ∈ S ↔ minimalPeriod f x = 3 :=
    hP.mem_toFinset.trans minimalPeriod_eq_prime_iff.symm
  have period {x : X} (hx : x ∈ S) : x ∈ periodicPts f :=
    minimalPeriod_pos_iff_mem_periodicPts.mp (by rw [memS.mp hx]; decide)
  have hfix : fixedPoints f ⊆ ptsOfPeriod f 3 := fun _ hx => IsFixedPt.isPeriodicPt hx 3
  have hS : S.card = 60 := by
    rw [← Set.ncard_eq_toFinset_card _ hP, Set.ncard_sdiff' hfix hT, h₁, h₃]
  -- The fiber over an orbit is the finite set of entries in that cycle.
  have fibers (x : X) (hx : x ∈ S) : (S.filter (fun y => periodicOrbit f y = periodicOrbit f x)).card = 3 := by
    have h := period hx
    have e : S.filter (fun y => periodicOrbit f y = periodicOrbit f x) = (periodicOrbit f x).toFinset := by
      ext y
      have hm : y ∈ (periodicOrbit f x).toFinset ↔ y ∈ periodicOrbit f x := by
        rw [periodicOrbit_def]; simp
      rw [Finset.mem_filter, hm]
      constructor
      · rintro ⟨hy, e⟩
        rw [← e]
        exact self_mem_periodicOrbit (period hy)
      · intro hy
        obtain ⟨j, rfl⟩ := (mem_periodicOrbit_iff h).mp hy
        exact ⟨memS.mpr (by rw [minimalPeriod_apply_iterate h j, memS.mp hx]),
          periodicOrbit_apply_iterate_eq h j⟩
    rw [e, periodicOrbit_def, Cycle.coe_toFinset, List.toFinset_card_of_nodup, List.length_map, List.length_range]
    · exact memS.mp hx
    · simpa only [← Cycle.nodup_coe_iff, ← periodicOrbit_def] using nodup_periodicOrbit (f := f) (x := x)
  have hsum := Finset.card_eq_sum_card_image (periodicOrbit f) S
  rw [Finset.sum_const_nat (m := 3) (fun c hc => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact fibers x hx), hS] at hsum
  rw [show {x | minimalPeriod f x = 3} = (S : Set X) from Set.ext (fun _ => memS.symm),
    ← Finset.coe_image, Set.ncard_coe_finset]
  omega
