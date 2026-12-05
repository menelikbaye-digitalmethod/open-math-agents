import OMAStatements.S_mo_165534

open OMA.S_mo_165534

theorem OMA.solution : type_of% @OMA.S_mo_165534.main := by
  classical
  intro n N S _ B hB
  let G := grid B (S : Set (Point n))
  have hG : G.Finite := by
    let M (x : Point n) := fun i => dotProduct (B i) x
    have hcart : {y : Fin n → ℝ | ∀ i, y i ∈ projection (B i) S}.Finite :=
      Set.Finite.pi' (fun i => S.finite_toSet.image (dotProduct (B i)))
    exact hcart.preimage hB.injOn
  have inside {x : Point n} (hx : x ∈ S) : x ∈ G := fun i => ⟨x, hx, rfl⟩
  constructor
  · letI : Finite G := hG.to_subtype
    let Pair := {p : G × G // p.1 ≠ p.2}
    let H (j : Pair) : Submodule ℝ (Point n) :=
      { carrier := {w | dotProduct w j.val.1.val = dotProduct w j.val.2.val}
        zero_mem' := by simp
        add_mem' := by intro a b ha hb; change dotProduct a _ = _ at ha; change dotProduct b _ = _ at hb; simp [add_dotProduct, ha, hb]
        smul_mem' := by intro c a ha; change dotProduct a _ = _ at ha; simp [smul_dotProduct, ha] }
    have proper (j : Pair) : H j ≠ ⊤ := by
      intro eq
      apply j.property
      apply Subtype.ext
      funext i
      have he : Pi.single i (1:ℝ) ∈ H j := eq ▸ Submodule.mem_top
      change dotProduct (Pi.single i (1:ℝ)) _ = _ at he
      simpa [single_dotProduct] using he
    have hn : (⋃ j : Pair, (H j : Set (Point n))) ≠ Set.univ := by
      intro h
      obtain ⟨j, hj⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ h
      exact proper j hj
    have hout : ∃ w, w ∉ ⋃ j : Pair, (H j : Set (Point n)) := by
      by_contra! hall
      exact hn (Set.eq_univ_of_forall hall)
    obtain ⟨w, hw⟩ := hout
    refine ⟨w, ?_⟩
    intro x hx y hy he
    by_contra hne
    let j : Pair := ⟨(⟨x,hx⟩,⟨y,hy⟩), fun e => hne (congrArg Subtype.val e)⟩
    exact hw (Set.mem_iUnion.mpr ⟨j, he⟩)
  · intro V hVB hw
    obtain ⟨w, hwV, hinj⟩ := hw
    ext x
    constructor
    · intro hx
      have hxG : x ∈ G := fun i => hx (B i) (hVB ⟨i,rfl⟩)
      obtain ⟨y, hy, he⟩ := hx w hwV
      exact hinj (inside hy) hxG he ▸ hy
    · intro hx v _
      exact ⟨x,hx,rfl⟩
