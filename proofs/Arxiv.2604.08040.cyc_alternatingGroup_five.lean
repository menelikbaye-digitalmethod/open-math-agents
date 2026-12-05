import FormalConjectures.Arxiv.«2604.08040».Conjecture5_5

/-! Count cyclic subgroups of A₅ via their underlying sets: the kernel counts the 32 distinct sets
of powers of elements (exponents below each element's order, read off its cycle type). The
original finite certificate (cyclic subgroups as sets of powers) is credited to @ldy985. -/

open Finset

abbrev OMA.A := alternatingGroup (Fin 5)

theorem OMA.solution : type_of% @Arxiv.«2604.08040».cyc_alternatingGroup_five := by
  have h : #(univ.image fun g : A => (range g.1.cycleType.lcm).image (g ^ ·)) = 32 := by
    decide +kernel
  simp [Equiv.Perm.lcm_cycleType, image_range_orderOf] at h
  change Set.ncard {H : Subgroup A | _} = _
  rw [← Set.ncard_image_of_injective _ SetLike.coe_injective, ← h, ← Set.ncard_coe_finset,
    ← Set.ncard_image_of_injective _ coe_injective]
  exact congrArg _ (Set.ext fun _ => by simp [Subgroup.isCyclic_iff_exists_zpowers_eq_top])
