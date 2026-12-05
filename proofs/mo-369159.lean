import OMAStatements.S_mo_369159

open Set

theorem OMA.solution : type_of% @OMA.S_mo_369159.main := by
  classical
  let X := ℕ → Bool
  letI : TopologicalSpace X := ⊥
  letI : DiscreteTopology X := ⟨rfl⟩
  refine ⟨X, inferInstance, inferInstance, ?_, ?_⟩
  · intro hs
    letI : SigmaCompactSpace X := hs
    letI : Countable X := countable_of_Lindelof_of_discrete
    obtain ⟨f, hf⟩ := exists_surjective_nat X
    obtain ⟨k, hk⟩ := hf (fun n => !(f n n))
    have h := congrFun hk k
    cases he : f k k <;> simp [he] at h
  · intro p hp
    let ev (n : ℕ) (x : X) : Bool := x n
    have hc (n : ℕ) : Continuous (ev n) := continuous_of_discreteTopology
    let g (n : ℕ) := stoneCechExtend (hc n)
    let b : X := fun n => g n p
    let U (n : ℕ) : Set (StoneCech X) := g n ⁻¹' {b n}
    have ho (n : ℕ) : IsOpen (U n) :=
      (isOpen_discrete _).preimage (continuous_stoneCechExtend (hc n))
    let S := range (stoneCechUnit : X → StoneCech X) ∪ {p}
    have he : (Subtype.val ⁻¹' {p} : Set S) =
        Subtype.val ⁻¹' ((⋂ n, U n) ∩ {stoneCechUnit b}ᶜ) := by
      ext y
      change y.val = p ↔ y.val ∈ (⋂ n, U n) ∧ y.val ≠ stoneCechUnit b
      constructor
      · intro hy
        exact ⟨mem_iInter.mpr (fun n => show g n y.val = g n p from congrArg (g n) hy),
          fun h => hp ⟨b,h.symm.trans hy⟩⟩
      · rintro ⟨hy, hne⟩
        rcases y.property with ⟨x, hx⟩ | hyp
        · have hxb : x = b := by
            funext n
            have h := mem_iInter.mp hy n
            rw [← hx] at h
            change stoneCechExtend (hc n) (stoneCechUnit x) = b n at h
            simpa only [stoneCechExtend_stoneCechUnit, ev] using h
          exact (hne (hx.symm.trans (congrArg stoneCechUnit hxb))).elim
        · exact hyp
    rw [he]
    exact IsGδ.preimage continuous_subtype_val
      ((IsGδ.iInter_of_isOpen ho).inter isOpen_compl_singleton.isGδ)
