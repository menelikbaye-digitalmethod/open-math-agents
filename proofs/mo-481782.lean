import OMAStatements.S_mo_481782

open OMA.S_mo_481782

namespace MO481782Proof

private lemma compl_le_compl_iff {L : Type*} [OrthocomplementedLattice L] {a b : L} :
    bᶜ ≤ aᶜ ↔ a ≤ b := by
  constructor
  · intro h
    rw [← OrthocomplementedLattice.compl_compl a, ← OrthocomplementedLattice.compl_compl b]
    exact OrthocomplementedLattice.compl_antitone h
  · exact OrthocomplementedLattice.compl_antitone

private lemma compl_sup_eq {L : Type*} [OrthocomplementedLattice L] (a b : L) :
    (a ⊔ b)ᶜ = aᶜ ⊓ bᶜ := by
  apply le_antisymm
  · exact le_inf
      (OrthocomplementedLattice.compl_antitone le_sup_left)
      (OrthocomplementedLattice.compl_antitone le_sup_right)
  · rw [← compl_le_compl_iff, OrthocomplementedLattice.compl_compl]
    exact sup_le
      (compl_le_compl_iff.mp (by rw [OrthocomplementedLattice.compl_compl]; exact inf_le_left))
      (compl_le_compl_iff.mp (by rw [OrthocomplementedLattice.compl_compl]; exact inf_le_right))

end MO481782Proof

open MO481782Proof in
theorem OMA.solution : type_of% @OMA.S_mo_481782.main := by
  intro L _
  constructor
  · intro hOM p q hC
    unfold Commutes at hC ⊢
    have hq : q = (p ⊓ q) ⊔ (q ⊓ (p ⊓ q)ᶜ) := hOM (p ⊓ q) q inf_le_right
    have hp_c : pᶜ = (p ⊓ q)ᶜ ⊓ (p ⊓ qᶜ)ᶜ := by
      have := congrArg Compl.compl hC
      rwa [compl_sup_eq] at this
    have hq_le : q ≤ (p ⊓ qᶜ)ᶜ := by
      rw [← compl_le_compl_iff, OrthocomplementedLattice.compl_compl]
      exact inf_le_right
    have h_eq : q ⊓ pᶜ = q ⊓ (p ⊓ q)ᶜ := by
      calc
        q ⊓ pᶜ = q ⊓ ((p ⊓ q)ᶜ ⊓ (p ⊓ qᶜ)ᶜ) := by rw [hp_c]
        _ = (q ⊓ (p ⊓ qᶜ)ᶜ) ⊓ (p ⊓ q)ᶜ := by rw [inf_comm (p ⊓ q)ᶜ, ← inf_assoc]
        _ = q ⊓ (p ⊓ q)ᶜ := by rw [inf_eq_left.mpr hq_le]
    calc
      q = (p ⊓ q) ⊔ (q ⊓ (p ⊓ q)ᶜ) := hq
      _ = (q ⊓ p) ⊔ (q ⊓ pᶜ) := by rw [← h_eq, inf_comm p q]
  · intro hSym p q hpq
    have hC : Commutes p q := by
      unfold Commutes
      have h1 : p ⊓ q = p := inf_eq_left.mpr hpq
      have h2 : p ⊓ qᶜ = ⊥ := by
        rw [← le_bot_iff]
        calc
          p ⊓ qᶜ ≤ q ⊓ qᶜ := inf_le_inf_right qᶜ hpq
          _ = ⊥ := OrthocomplementedLattice.inf_compl_eq_bot q
      rw [h1, h2, sup_bot_eq]
    have hC' : Commutes q p := hSym p q hC
    unfold Commutes at hC'
    rwa [inf_eq_right.mpr hpq] at hC'
