import OMAReductions.R_TuzaConjecture_tuza_conjecture_R2

/-!
When all triangles form a packing, selecting one edge from each triangle gives
a cover with at most as many edges as there are triangles. The entire triangle
set is an admissible packing, proving the stronger bound τ(G) ≤ ν(G).
The definitions are those of FormalConjectures/Wikipedia/TuzaConjecture.lean.
-/

open TuzaConjecture

theorem OMA.solution : OMA.R_TuzaConjecture_tuza_conjecture_R2.H1 := by
  intro V _ G hpacking
  classical
  let T : Set (Finset V) := {t | G.IsNClique 3 t}
  have hchoose : ∀ t : T, ∃ e : Sym2 V,
      e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ t.1 := by
    intro t
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
      (show 1 < t.1.card by rw [t.2.card_eq]; decide)
    refine ⟨s(a, b), t.2.isClique ha hb hab, ?_⟩
    intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact ha
    · exact hb
  let edge : T → Sym2 V := fun t => Classical.choose (hchoose t)
  have hedge (t : T) : edge t ∈ G.edgeSet ∧ ∀ x ∈ edge t, x ∈ t.1 :=
    Classical.choose_spec (hchoose t)
  let C : Set (Sym2 V) := Set.range edge
  have hcover : IsTriangleCover G C := by
    constructor
    · rintro e ⟨t, rfl⟩
      exact (hedge t).1
    · intro t ht
      exact ⟨edge ⟨t, ht⟩, ⟨⟨t, ht⟩, rfl⟩, (hedge ⟨t, ht⟩).2⟩
  have hcard : C.ncard ≤ T.ncard := by
    calc
      C.ncard = (edge '' (Set.univ : Set T)).ncard := by rw [Set.image_univ]
      _ ≤ (Set.univ : Set T).ncard := Set.ncard_image_le
      _ = T.ncard := by rw [Set.ncard_univ, Nat.card_coe_set_eq]
  have hcover_le : triangleCoverNumber G ≤ C.ncard :=
    Nat.sInf_le ⟨C, hcover, rfl⟩
  have hbdd : BddAbove {n : ℕ | ∃ U : Set (Finset V),
      IsTrianglePacking G U ∧ U.ncard = n} := by
    refine ⟨Nat.card (Finset V), ?_⟩
    rintro n ⟨U, _, rfl⟩
    exact Set.ncard_le_card U
  have hpacking_le : T.ncard ≤ trianglePackingNumber G :=
    le_csSup hbdd ⟨T, hpacking, rfl⟩
  omega
