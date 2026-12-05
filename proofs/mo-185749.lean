import OMAStatements.S_mo_185749

namespace OMA.S_mo_185749

open Finset
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

private theorem le_signature (d : E → Finset V) (p : Finset E × Finset E) (s : Finset V) :
    p ≤ signature d s ↔ p.1.biUnion d ⊆ s ∧ s ⊆ (p.2.biUnion d)ᶜ := by
  rw [Finset.subset_compl_comm]
  simp [signature, Prod.le_def, Finset.subset_iff]
  grind

private theorem interval_count (lo hi : Finset V) (a : ℕ) :
    ((univ.powersetCard a).filter (fun S : Finset V ↦ lo ⊆ S ∧ S ⊆ hi)).card =
    (if lo ⊆ hi ∧ lo.card ≤ a then (hi.card - lo.card).choose (a - lo.card) else 0) := by
  calc _ = ((hi.powersetCard a).filter (lo ⊆ ·)).card := by
          congr 1; ext; simp [and_comm, and_left_comm]
       _ = _ := by
        split_ifs with h
        · exact card_filter_powersetCard_subset lo hi a h.1 h.2
        · simpa [filter_eq_empty_iff, mem_powersetCard] using
            fun S (ha : S ⊆ hi ∧ S.card = a) (hl : lo ⊆ S) ↦
              h ⟨hl.trans ha.1, ha.2 ▸ card_le_card hl⟩

end OMA.S_mo_185749

open Finset OMA.S_mo_185749 in
theorem OMA.solution : type_of% @OMA.S_mo_185749.main := by
  classical
  intro n k a b
  let d := ends n k
  let sets := (univ : Finset (Vertex n)).powersetCard a
  let t := univ.filter (qualifies (E := ↥(edges n k)) b)
  let f := fun p ↦ ((sets.filter fun s ↦ signature d s = p).card : ℤ)
  have fibers (u : Finset _) :
      ∑ p ∈ u, f p = ((sets.filter fun s ↦ signature d s ∈ u).card : ℤ) := by
    dsimp only [f]
    exact_mod_cast sum_card_fiberwise_eq_card_filter sets u (signature d)
  have h (p) : (completions d a p : ℤ) = ∑ q ∈ Ici p, f q := by
    rw [fibers]
    simp only [mem_Ici, le_signature, sets]
    exact_mod_cast (interval_count _ _ _).symm
  calc _ = ∑ p ∈ t, f p := by simpa [t, sets, d] using (fibers t).symm
       _ = _ := sum_congr rfl fun p _ ↦ IncidenceAlgebra.moebius_inversion_top _ _ h p
