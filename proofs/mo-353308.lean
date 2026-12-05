import OMAStatements.S_mo_353308

open OMA.S_mo_353308

private def relabel {n D : ℕ} (p : Equiv.Perm (Fin n)) (G : Graphs n D) : Graphs n D := by
  classical
  let e := SimpleGraph.Iso.comap p.symm G.val
  exact ⟨G.val.comap p.symm, e.connected_iff.mpr G.property.1, e.maxDegree_eq.trans G.property.2⟩

private instance act {n D : ℕ} : MulAction (Equiv.Perm (Fin n)) (Graphs n D) where
  smul := relabel
  one_smul G := by apply Subtype.ext; rfl
  mul_smul p q G := by apply Subtype.ext; rfl

private theorem orbits (n D : ℕ) :
    MulAction.orbitRel (Equiv.Perm (Fin n)) (Graphs n D) = isoRel n D := by
  ext G H
  change (∃ p : Equiv.Perm (Fin n), p • H = G) ↔ Nonempty (G.val ≃g H.val)
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨SimpleGraph.Iso.comap p.symm H.val⟩
  · rintro ⟨e⟩
    refine ⟨e.toEquiv.symm, Subtype.ext ?_⟩
    ext u v
    exact e.map_rel_iff

private theorem count {n D : ℕ} (p : Equiv.Perm (Fin n)) :
    Nat.card (MulAction.fixedBy (Graphs n D) p) = fixedCount D p := by
  classical
  let T := Finset.univ.filter fun G : SimpleGraph (Fin n) =>
    eligible D G ∧ ∀ u v, G.Adj u v ↔ G.Adj (p u) (p v)
  have iffFixed (G : Graphs n D) : p • G = G ↔ ∀ u v, G.val.Adj u v ↔ G.val.Adj (p u) (p v) := by
    constructor
    · intro h u v
      have e := congrArg (fun H : Graphs n D => H.val.Adj (p u) (p v)) h
      change (G.val.Adj (p.symm (p u)) (p.symm (p v))) = _ at e
      simpa using Iff.of_eq e
    · intro h
      apply Subtype.ext
      ext u v
      change G.val.Adj (p.symm u) (p.symm v) ↔ G.val.Adj u v
      simpa using h (p.symm u) (p.symm v)
  let e : MulAction.fixedBy (Graphs n D) p ≃ ↥T := {
    toFun := fun ⟨G,h⟩ => ⟨G.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,G.property,(iffFixed G).mp h⟩⟩
    invFun := fun ⟨G,h⟩ => ⟨⟨G,(Finset.mem_filter.mp h).2.1⟩,(iffFixed _).mpr (Finset.mem_filter.mp h).2.2⟩
    left_inv := by intro x; rfl
    right_inv := by intro x; rfl }
  exact (Nat.card_congr e).trans (by change Nat.card ↥T = T.card; rw [Nat.card_eq_fintype_card, Fintype.card_coe])

theorem OMA.solution : type_of% @OMA.S_mo_353308.main := by
  classical
  intro n D
  letI := Fintype.ofFinite (Graphs n D)
  letI := Fintype.ofFinite (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Graphs n D))
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm (Fin n)) (Graphs n D)
  simp_rw [← Nat.card_eq_fintype_card, count] at h
  change (∑ p : Equiv.Perm (Fin n), fixedCount D p) =
    Nat.card (Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (Graphs n D))) *
    Nat.card (Equiv.Perm (Fin n)) at h
  have hg : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [orbits, hg] at h
  rw [h, Nat.mul_div_cancel _ (Nat.factorial_pos _)]
