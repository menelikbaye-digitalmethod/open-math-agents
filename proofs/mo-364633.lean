import OMAStatements.S_mo_364633

namespace OMA.S_mo_364633
open Equiv

private abbrev Fiber {α β : Type} (f : α → β) (j : β) := {a // f a = j}

private def toFiber {α β : Type} {a b : α → β} (r : Perm α) (h : ∀ k, a (r k) = b k) (j : β) :
    Fiber b j ≃ Fiber a j where
  toFun k := ⟨r k, (h k).trans k.property⟩
  invFun k := ⟨r.symm k, by simpa only [apply_symm_apply] using ((h (r.symm k)).symm.trans (congrArg a (r.apply_symm_apply k))).trans k.property⟩
  left_inv k := Subtype.ext (r.symm_apply_apply k)
  right_inv k := Subtype.ext (r.apply_symm_apply k)

private def fiberEquiv {α β : Type} (a b : α → β) :
    {r : Perm α // ∀ k, a (r k) = b k} ≃ (∀ j, Fiber b j ≃ Fiber a j) where
  toFun r := toFiber r r.property
  invFun e := ⟨((sigmaFiberEquiv b).symm.trans (sigmaCongrRight e)).trans (sigmaFiberEquiv a),
    fun k => (e (b k) ⟨k,rfl⟩).property⟩
  left_inv r := by apply Subtype.ext; ext k; rfl
  right_inv e := by funext j; ext k; rcases k with ⟨k,hk⟩; subst j; rfl

private abbrev Ways {p q} (c d : Cols p q) :=
  {r : Rows p q // ∀ i k, c (r i k) i = d k i}

private def restore {p q} {c d : Cols p q} (r : Ways c d) : Rows p q := fun i =>
  { toFun := fun k => (r.val ((c k).symm i)).symm k
    invFun := fun k => r.val ((d k).symm i) k
    left_inv := fun k => by
      have h := r.property ((c k).symm i) ((r.val ((c k).symm i)).symm k)
      rw [apply_symm_apply, apply_symm_apply] at h
      have h' := (d ((r.val ((c k).symm i)).symm k)).symm_apply_eq.mpr h
      change r.val ((d ((r.val ((c k).symm i)).symm k)).symm i) ((r.val ((c k).symm i)).symm k) = k
      rw [h', apply_symm_apply]
    right_inv := fun k => by
      have h := r.property ((d k).symm i) k
      rw [apply_symm_apply] at h
      have h' := (c (r.val ((d k).symm i) k)).symm_apply_eq.mpr h.symm
      change (r.val ((c (r.val ((d k).symm i) k)).symm i)).symm (r.val ((d k).symm i) k) = k
      rw [h', symm_apply_apply] }

private def identify (p q : ℕ) :
    {w : Cols p q × Cols p q × Rows p q × Rows p q //
      ∀ x, row w.2.2.2 (col w.1 (row w.2.2.1 x)) = col w.2.1 x} ≃
      (Σ c : Cols p q, Σ d : Cols p q, Ways c d) where
  toFun w := ⟨w.val.1, w.val.2.1, ⟨w.val.2.2.1, fun i k => congrArg Prod.fst (w.property (i,k))⟩⟩
  invFun w := ⟨(w.1, w.2.1, w.2.2.val, restore w.2.2), by
    rintro ⟨i,k⟩
    apply Prod.ext
    · exact w.2.2.property i k
    · change (w.2.2.val ((w.1 (w.2.2.val i k)).symm (w.1 (w.2.2.val i k) i))).symm
        (w.2.2.val i k) = k
      simp⟩
  left_inv w := by
    rcases w with ⟨⟨c,d,r,s⟩, hw⟩
    apply Subtype.ext
    change (c, d, r, restore (c := c) (d := d) ⟨r, _⟩) = (c, d, r, s)
    refine congrArg (fun t => (c,d,r,t)) ?_
    funext i; ext k
    let j := (c k).symm i
    let l := (r j).symm k
    have h := congrArg Prod.snd (hw (j,l))
    change s (c (r j l) j) (r j l) = l at h
    rw [show r j l = k from (r j).apply_symm_apply k, show c k j = i from (c k).apply_symm_apply i] at h
    exact congrArg Fin.val h.symm
  right_inv w := by rcases w with ⟨c,d,r⟩; rfl

private theorem waysCard {p q} (c d : Cols p q) : Nat.card (Ways c d) = term c d := by
  classical
  let e : Ways c d ≃ (∀ i j : Fin p, Fiber (fun k => d k i) j ≃ Fiber (fun k => c k i) j) :=
    { toFun := fun r i => fiberEquiv (fun k => c k i) (fun k => d k i) ⟨r.val i, r.property i⟩
      invFun := fun f => ⟨fun i => ((fiberEquiv (fun k => c k i) (fun k => d k i)).symm (f i)).val,
        fun i => ((fiberEquiv (fun k => c k i) (fun k => d k i)).symm (f i)).property⟩
      left_inv := by intro r; apply Subtype.ext; funext i; exact congrArg Subtype.val ((fiberEquiv (fun k => c k i) (fun k => d k i)).symm_apply_apply ⟨r.val i,r.property i⟩)
      right_inv := by intro f; funext i; exact (fiberEquiv (fun k => c k i) (fun k => d k i)).apply_symm_apply (f i) }
  rw [Nat.card_congr e]
  unfold term
  split_ifs with h
  · rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    apply Finset.prod_congr rfl; intro i _
    rw [Fintype.card_pi]
    apply Finset.prod_congr rfl; intro j _
    have h' : Fintype.card (Fiber (fun k => d k i) j) = Fintype.card (Fiber (fun k => c k i) j) := (h i j).symm
    exact (Fintype.card_equiv (Fintype.equivOfCardEq h')).trans (congrArg Nat.factorial h')
  · have hEmpty : IsEmpty (∀ i j : Fin p, Fiber (fun k => d k i) j ≃ Fiber (fun k => c k i) j) :=
      ⟨fun f => h (fun i j => (Fintype.card_congr (f i j)).symm)⟩
    exact Nat.card_eq_zero.mpr (Or.inl hEmpty)

end OMA.S_mo_364633

open OMA.S_mo_364633 in
theorem OMA.solution : type_of% @OMA.S_mo_364633.main := by
  classical
  intro p q
  rw [Nat.card_congr (identify p q), Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply Finset.sum_congr rfl; intro c _
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl fun d _ => (Nat.card_eq_fintype_card (α := Ways c d)).symm.trans (waysCard c d)
