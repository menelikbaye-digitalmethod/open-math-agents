import OMAStatements.S_mo_501402
import Mathlib
open AlgebraicGeometry Set Polynomial Topology
private theorem jump {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f g : C(X,Y)) (h : ∀ x, g x ⤳ f x) : f.Homotopic g := by
  classical
  refine ⟨{ toFun := fun p => if p.1 = 0 then f p.2 else g p.2
            continuous_toFun := ?_
            map_zero_left := by simp
            map_one_left := by simp }⟩
  rw [continuous_def]
  intro U hU
  have eqn : (fun p : unitInterval × X => if p.1 = 0 then f p.2 else g p.2) ⁻¹' U =
      Prod.snd ⁻¹' (f ⁻¹' U) ∪ (Prod.fst ⁻¹' ({0}ᶜ : Set unitInterval) ∩ Prod.snd ⁻¹' (g ⁻¹' U)) := by
    ext p
    by_cases hp : p.1 = 0
    · simp [hp]
    · simp only [mem_preimage, hp, if_false, mem_union, mem_inter_iff, mem_compl_iff, mem_singleton_iff, not_false_eq_true, true_and]
      exact ⟨Or.inr, fun q => q.elim (fun hf => (h _).mem_open hU hf) id⟩
  rw [eqn]
  exact ((hU.preimage f.continuous).preimage continuous_snd).union (((isClosed_singleton.isOpen_compl).preimage continuous_fst).inter ((hU.preimage g.continuous).preimage continuous_snd))
theorem OMA.solution : type_of% @OMA.S_mo_501402.main := by
  constructor
  · intro X _
    apply (contractible_iff_id_nullhomotopic X).2
    exact ⟨genericPoint X, jump _ _ (genericPoint_specializes (α := X))⟩
  · intro R _
    let f : C(PrimeSpectrum (Polynomial R), PrimeSpectrum R) := ⟨PrimeSpectrum.comap C, PrimeSpectrum.continuous_comap _⟩
    let g : PrimeSpectrum R → PrimeSpectrum (Polynomial R) := fun p => ⟨p.asIdeal.map C, inferInstance⟩
    have hg : Continuous g := by
      apply PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr
      rintro _ ⟨s, rfl⟩
      change IsOpen {p : PrimeSpectrum R | s ∉ p.asIdeal.map C}
      have hh : {p : PrimeSpectrum R | s ∉ p.asIdeal.map C} = ⋃ n : ℕ, (PrimeSpectrum.basicOpen (s.coeff n) : Set _) := by
        ext p
        simp [Ideal.mem_map_C_iff]
      rw [hh]
      exact isOpen_iUnion fun n => (PrimeSpectrum.basicOpen _).isOpen
    let G : C(PrimeSpectrum R, PrimeSpectrum (Polynomial R)) := ⟨g,hg⟩
    refine ⟨{ toFun := f
              invFun := G
              left_inv := ?_
              right_inv := ?_ }, fun _ => rfl⟩
    · apply ContinuousMap.Homotopic.symm
      apply jump
      intro p
      apply (PrimeSpectrum.le_iff_specializes _ _).mp
      exact Ideal.map_comap_le
    · have eqn : f.comp G = ContinuousMap.id _ := by
        ext p a
        change C a ∈ p.asIdeal.map C ↔ a ∈ p.asIdeal
        rw [Ideal.mem_map_C_iff]
        constructor
        · intro h
          simpa using h 0
        · intro h n
          cases n <;> simp [h]
      rw [eqn]
