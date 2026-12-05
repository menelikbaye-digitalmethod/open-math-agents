import OMAStatements.S_mo_112195

-- Original checked Lean proof by Solfanbtc in PR #45484.
/-! The letter-content integer program is due to Robert Young's MathOverflow
answer at https://mathoverflow.net/a/112219. We verify its multinomial
capacities by labeling all copies of each letter. -/

open scoped BigOperators
open OMA.S_mo_112195

private theorem letterCount {α : Type} [DecidableEq α] {L : ℕ} (w : Fin L → α) (a : α) :
    Fintype.card {j : Fin L // w j = a} = (content w a : ℕ) := by
  rw [Fintype.card_subtype]
  rfl

section
variable {α : Type} [Fintype α] [DecidableEq α] {L : ℕ}

private theorem content_mem (w : Fin L → α) : content w ∈ profiles α L := by
  rw [profiles, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have h := Finset.card_eq_sum_card_fiberwise (f := w) (s := Finset.univ) (t := Finset.univ)
    (fun j _ => Finset.mem_univ (w j))
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

private abbrev Copies (p : α → Fin (L + 1)) := Σ a : α, Fin (p a : ℕ)

private def copiesAt (p : α → Fin (L + 1)) (a : α) :
    {x : Copies p // x.1 = a} ≃ Fin (p a : ℕ) := Equiv.sigmaSubtype a

private def project {p : α → Fin (L + 1)} (e : Fin L ≃ Copies p) : Fin L → α :=
  fun j => (e j).1

private def restrictLabel {p : α → Fin (L + 1)} {w : Fin L → α}
    (e : Fin L ≃ Copies p) (he : project e = w) (a : α) :
    {j : Fin L // w j = a} ≃ {x : Copies p // x.1 = a} :=
  e.subtypeEquiv (fun j => by rw [← congrFun he j]; rfl)

private theorem projectedContent (p : α → Fin (L + 1)) (e : Fin L ≃ Copies p) :
    content (project e) = p := by
  funext a
  apply Fin.ext
  rw [← letterCount]
  exact (Fintype.card_congr ((restrictLabel e rfl a).trans (copiesAt p a))).trans
    (Fintype.card_fin _)

private def labelEquiv {p : α → Fin (L + 1)} (w : Fin L → α) :
    {e : Fin L ≃ Copies p // project e = w} ≃
      ((a : α) → {j : Fin L // w j = a} ≃ Fin (p a : ℕ)) where
  toFun e a := (restrictLabel e.val e.property a).trans (copiesAt p a)
  invFun f := ⟨Equiv.ofFiberEquiv (fun a => (f a).trans (copiesAt p a).symm), by
    funext j
    exact Equiv.ofFiberEquiv_map (fun a => (f a).trans (copiesAt p a).symm) j⟩
  left_inv := by
    intro e
    apply Subtype.ext
    apply Equiv.ext
    intro j
    change ((copiesAt p (w j)).symm
      ((copiesAt p (w j)) ((restrictLabel e.val e.property (w j)) ⟨j, rfl⟩))).val = e.val j
    rw [Equiv.symm_apply_apply]
    rfl
  right_inv := by
    intro f
    funext a
    apply Equiv.ext
    intro j
    obtain ⟨j, hj⟩ := j
    subst a
    change (copiesAt p (w j)) ((copiesAt p (w j)).symm ((f (w j)) ⟨j, rfl⟩)) = _
    rw [Equiv.apply_symm_apply]

private theorem cardLabellings {p : α → Fin (L + 1)} {w : Fin L → α}
    (hw : content w = p) :
    Fintype.card {e : Fin L ≃ Copies p // project e = w} = ∏ a, (p a : ℕ).factorial := by
  classical
  rw [Fintype.card_congr (labelEquiv w), Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro a _
  have h := letterCount w a
  rw [hw] at h
  have e : {j : Fin L // w j = a} ≃ Fin (p a : ℕ) :=
    Fintype.equivOfCardEq (h.trans (Fintype.card_fin _).symm)
  rw [Fintype.card_equiv e, h]

private theorem cardWordFiber (p : α → Fin (L + 1)) (hp : p ∈ profiles α L) :
    (Finset.univ.filter (fun w : Fin L → α => content w = p)).card =
      Nat.multinomial Finset.univ (fun a => (p a : ℕ)) := by
  classical
  have hsum : (∑ a, (p a : ℕ)) = L := (Finset.mem_filter.mp hp).2
  let W := {w : Fin L → α // content w = p}
  let π : (Fin L ≃ Copies p) → W := fun e => ⟨project e, projectedContent p e⟩
  have hcopy : Fintype.card (Copies p) = L := by
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin] using hsum
  have hsize : Fintype.card (Fin L ≃ Copies p) = L.factorial := by
    have e : Fin L ≃ Copies p :=
      Fintype.equivOfCardEq ((Fintype.card_fin _).trans hcopy.symm)
    rw [Fintype.card_equiv e, Fintype.card_fin]
  have hcount := Fintype.card_congr (Equiv.sigmaFiberEquiv π)
  rw [Fintype.card_sigma, hsize] at hcount
  have hsplit : (∑ w : W, Fintype.card {e // π e = w}) =
      (Fintype.card W) * ∏ a, (p a : ℕ).factorial := by
    apply Finset.sum_const_nat
    intro w _
    have e : {e // π e = w} ≃ {e : Fin L ≃ Copies p // project e = w.val} :=
      Equiv.subtypeEquivRight (fun f => ⟨fun h => congrArg Subtype.val h,
        fun h => Subtype.ext (show (π f).val = w.val from h)⟩)
    exact (Fintype.card_congr e).trans (cardLabellings w.property)
  rw [hsplit, Nat.mul_comm] at hcount
  have hformula := Nat.multinomial_spec Finset.univ (fun a => (p a : ℕ))
  rw [hsum] at hformula
  have hpos : 0 < ∏ a, (p a : ℕ).factorial := Finset.prod_pos (fun a _ => Nat.factorial_pos _)
  have hr : Fintype.card W = _ := Nat.eq_of_mul_eq_mul_left hpos (hcount.trans hformula.symm)
  rw [Fintype.card_subtype] at hr
  exact hr

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {L : ℕ}

private theorem inventory_by_content (W : Finset (Fin L → α)) (a : α) :
    (∑ w ∈ W, (content w a : ℕ)) =
      ∑ p ∈ profiles α L, (W.filter (fun w => content w = p)).card * (p a : ℕ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun w _ => content_mem w) (fun w => (content w a : ℕ))]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_const_nat
  intro w hw
  rw [(Finset.mem_filter.mp hw).2]

end

theorem OMA.solution : type_of% @OMA.S_mo_112195.main := by
  intro α equivFintype eqDecidable L k inventory
  classical
  constructor
  · rintro ⟨W, hcard, hstock⟩
    let x (p : α → Fin (L + 1)) := (W.filter (fun w => content w = p)).card
    refine ⟨x, ?_, ?_, ?_⟩
    · intro p hp
      rw [← cardWordFiber p hp]
      exact Finset.card_le_card fun w hw =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
    · rw [← Finset.card_eq_sum_card_fiberwise (fun w _ => content_mem w)]
      exact hcard
    · intro a
      rw [← inventory_by_content]
      exact hstock a
  · rintro ⟨x, hbound, hcard, hstock⟩
    have hex (p : α → Fin (L + 1)) :
        ∃ S : Finset (Fin L → α),
          S ⊆ Finset.univ.filter (fun w => content w = p) ∧
          (p ∈ profiles α L → S.card = x p) := by
      by_cases hp : p ∈ profiles α L
      · have h := hbound p hp
        rw [← cardWordFiber p hp] at h
        obtain ⟨S, hsub, hsize⟩ := Finset.exists_subset_card_eq h
        exact ⟨S, hsub, fun _ => hsize⟩
      · exact ⟨∅, Finset.empty_subset _, fun hm => (hp hm).elim⟩
    choose S hsub hsize using hex
    let W := (profiles α L).biUnion S
    have hfiber (p : α → Fin (L + 1)) (hp : p ∈ profiles α L) :
        W.filter (fun w => content w = p) = S p := by
      ext w
      change w ∈ ((profiles α L).biUnion S).filter (fun w => content w = p) ↔ w ∈ S p
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨q, _, hw⟩, h⟩
        have hwq := (Finset.mem_filter.mp (hsub q hw)).2
        rwa [hwq.symm.trans h] at hw
      · exact fun hw => ⟨⟨p, hp, hw⟩, (Finset.mem_filter.mp (hsub p hw)).2⟩
    refine ⟨W, ?_, ?_⟩
    · rw [Finset.card_eq_sum_card_fiberwise (fun w _ => content_mem w), ← hcard]
      exact Finset.sum_congr rfl (fun p hp => by rw [hfiber p hp, hsize p hp])
    · intro a
      rw [inventory_by_content]
      calc
        _ = ∑ p ∈ profiles α L, x p * (p a : ℕ) :=
          Finset.sum_congr rfl (fun p hp => by rw [hfiber p hp, hsize p hp])
        _ ≤ _ := hstock a
