import OMAStatements.S_mo_401951
open OMA.S_mo_401951

private theorem liftUnique : UniqueLift := by
    classical
    intro n k w block h
    let f (b : Fin k) : Fiber w b ≃o Fiber block b :=
      (Fintype.orderIsoFinOfCardEq (Fiber w b) rfl).symm.trans
        (Fintype.orderIsoFinOfCardEq (Fiber block b) (h b).symm)
    let p : Equiv.Perm (Fin n) :=
      (Equiv.sigmaFiberEquiv w).symm.trans
        ((Equiv.sigmaCongrRight (fun b => (f b).toEquiv)).trans (Equiv.sigmaFiberEquiv block))
    have eval (b : Fin k) (x : Fiber w b) : p x.val = (f b x).val := by
      change ((f (w x.val)) ⟨x.val,rfl⟩).val = (f b x).val
      rcases x with ⟨a,ha⟩
      subst b
      rfl
    refine ⟨p, ⟨?_, fun b => ⟨f b, eval b⟩⟩, ?_⟩
    · intro i
      exact (f (w i) ⟨i,rfl⟩).property
    · intro q hq
      apply Equiv.ext
      intro i
      obtain ⟨o,ho⟩ := hq.2 (w i)
      have hu : o = f (w i) := Subsingleton.elim _ _
      rw [hu] at ho
      exact (ho ⟨i,rfl⟩).trans (eval (w i) ⟨i,rfl⟩).symm
private theorem bijection : TableauBijection := by
  classical
  intro n k block R C hB hR hC
  let src := {p : Equiv.Perm (Fin n) // standard R C p ∧ IsLift (block ∘ p) block p}
  let dst := {w : Fin n → Fin k // contentOK w block ∧ semi R C w}
  have H (p : Equiv.Perm (Fin n)) (hm : IsLift (block ∘ p) block p)
      {i j : Fin n} (hij : i < j) (hb : block (p i) = block (p j)) : p i < p j := by
    obtain ⟨o,ho⟩ := hm.2 (block (p j))
    let a : Fiber (block ∘ p) (block (p j)) := ⟨i,hb⟩
    let b : Fiber (block ∘ p) (block (p j)) := ⟨j,rfl⟩
    calc
      p i = (o a).val := ho a
      _ < (o b).val := o.strictMono (show a < b from hij)
      _ = p j := (ho b).symm
  have hs (p : Equiv.Perm (Fin n)) (hm : IsLift (block ∘ p) block p) :
      standard R C p ↔ semi R C (block ∘ p) := by
    constructor
    · intro hp
      refine ⟨fun i j hr => hB (hp i j (Or.inl hr)).le, ?_⟩
      intro i j hc
      have hh := hp i j (Or.inr hc)
      refine lt_of_le_of_ne (hB hh.le) ?_
      intro he
      exact (lt_asymm hh (H p hm (hC i j hc) he.symm))
    · intro hw i j h
      rcases h with hr | hc
      · rcases (hw.1 i j hr).lt_or_eq with hh | hh
        · exact lt_of_not_ge (fun h => (not_lt_of_ge (hB h)) hh)
        · exact H p hm (hR i j hr) hh
      · exact lt_of_not_ge (fun h => (not_lt_of_ge (hB h)) (hw.2 i j hc))
  have hcard (p : Equiv.Perm (Fin n)) : contentOK (block ∘ p) block := by
    intro b
    exact Fintype.card_congr (p.subtypeEquiv (fun _ => Iff.rfl))
  let forward (p : src) : dst := ⟨block ∘ p.val, hcard p.val, (hs p.val p.property.2).mp p.property.1⟩
  have bi : Function.Bijective forward := by
    constructor
    · intro a b hab
      apply Subtype.ext
      have hw : block ∘ a.val = block ∘ b.val := congrArg Subtype.val hab
      exact (liftUnique _ block (hcard b.val)).unique (hw ▸ a.property.2) b.property.2
    · intro w
      obtain ⟨p,hp,_⟩ := liftUnique w.val block w.property.1
      have he : block ∘ p = w.val := funext hp.1
      have hm : IsLift (block ∘ p) block p := he ▸ hp
      have hw : semi R C (block ∘ p) := he ▸ w.property.2
      exact ⟨⟨p,(hs p hm).mpr hw,hm⟩, Subtype.ext he⟩
  exact ⟨Equiv.ofBijective forward bi, fun _ => rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_401951.main :=
  ⟨liftUnique, bijection, by decide +kernel⟩
