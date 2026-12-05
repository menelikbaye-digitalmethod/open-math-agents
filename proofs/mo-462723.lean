import OMAStatements.S_mo_462723

open OMA.S_mo_462723
namespace OMA.Mo462723

private theorem pairOfNotRigid {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    (hab : a ≠ b) (h : ∀ x y, G.Adj ((Equiv.swap a b) x) ((Equiv.swap a b) y) ↔ G.Adj x y) :
    ¬ Rigid G := by
  intro hr
  let e : G ≃g G := ⟨Equiv.swap a b, h _ _⟩
  have he := hr e a
  change Equiv.swap a b a = a at he
  rw [Equiv.swap_apply_left] at he
  exact hab he.symm

private theorem clusterNotRigid {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} (hG : Cluster G) :
    ¬ Rigid G := by
  classical
  by_cases hEdge : ∃ a b, G.Adj a b
  · obtain ⟨a,b,hab⟩ := hEdge
    let R : Fin n → Fin n → Prop := fun x y => x = y ∨ G.Adj x y
    have hrtr : ∀ {x y z}, R x y → R y z → R x z := fun {x y z} => hG x y z
    have hrs : ∀ {x y}, R x y → R y x := fun h => h.elim (fun e => .inl e.symm) (fun e => .inr e.symm)
    have hswap : ∀ x, R (Equiv.swap a b x) x := by
      intro x
      by_cases ha : x = a
      · subst x
        rw [Equiv.swap_apply_left]
        exact .inr hab.symm
      by_cases hb : x = b
      · subst x
        rw [Equiv.swap_apply_right]
        exact .inr hab
      rw [Equiv.swap_apply_of_ne_of_ne ha hb]
      exact .inl rfl
    apply pairOfNotRigid hab.ne
    intro x y
    have hR : R (Equiv.swap a b x) (Equiv.swap a b y) ↔ R x y :=
      ⟨fun h => hrtr (hrs (hswap x)) (hrtr h (hswap y)),
       fun h => hrtr (hswap x) (hrtr h (hrs (hswap y)))⟩
    constructor
    · intro he
      exact (hR.mp (.inr he)).resolve_left (fun hxy => he.ne (congrArg (Equiv.swap a b) hxy))
    · intro he
      exact (hR.mpr (.inr he)).resolve_left (fun hxy => he.ne ((Equiv.swap a b).injective hxy))
  · let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have hab : a ≠ b := by intro e; have h := congrArg Fin.val e; simp [a, b] at h
    apply pairOfNotRigid hab
    intro x y
    exact ⟨fun h => (hEdge ⟨_,_,h⟩).elim, fun h => (hEdge ⟨_,_,h⟩).elim⟩

private def label {k : ℕ} (σ : Equiv.Perm (Fin k)) (v : Fin (k + k)) : Fin k :=
  Sum.elim id σ (finSumFinEquiv.symm v)

private def pairing {k : ℕ} (σ : Equiv.Perm (Fin k)) : SimpleGraph (Fin (k + k)) where
  Adj x y := x ≠ y ∧ label σ x = label σ y
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem pairingCluster {k : ℕ} (σ : Equiv.Perm (Fin k)) : Cluster (pairing σ) := by
  intro x y z hxy hyz
  by_cases hxz : x = z
  · exact .inl hxz
  · have ha : label σ x = label σ y := hxy.elim (congrArg (label σ)) (fun h => h.2)
    have hb : label σ y = label σ z := hyz.elim (congrArg (label σ)) (fun h => h.2)
    exact .inr ⟨hxz, ha.trans hb⟩

private theorem pairingInjective (k : ℕ) :
    Function.Injective (pairing (k := k)) := by
  intro σ τ h
  apply Equiv.ext
  intro j
  let e : Fin k ⊕ Fin k ≃ Fin (k + k) := finSumFinEquiv
  let x := e (Sum.inl (σ j))
  let y := e (Sum.inr j)
  have hxy : x ≠ y := by intro h; exact Sum.inl_ne_inr (e.injective h)
  have hl (θ : Equiv.Perm (Fin k)) : label θ x = σ j := by simp [label, x, e]
  have hr (θ : Equiv.Perm (Fin k)) : label θ y = θ j := by
    change Sum.elim id θ (e.symm (e (Sum.inr j))) = θ j
    rw [e.symm_apply_apply]
    rfl
  have hσ : (pairing σ).Adj x y := ⟨hxy, (hl σ).trans (hr σ).symm⟩
  have hτ : (pairing τ).Adj x y := h ▸ hσ
  exact (hl τ).symm.trans (hτ.2.trans (hr τ))

private theorem clusterRich (k : ℕ) : k.factorial ≤ classCount (k + k) := by
  classical
  have hsub : Set.range (pairing (k := k)) ⊆
      {G : SimpleGraph (Fin (k + k)) | Cluster G} := by
    rintro _ ⟨σ,rfl⟩
    exact pairingCluster σ
  have h := Set.ncard_le_ncard hsub
  rw [Set.ncard_range_of_injective (pairingInjective k), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin] at h
  exact h

end OMA.Mo462723

open OMA.Mo462723 in
theorem OMA.solution : type_of% @OMA.S_mo_462723.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact ⟨⊥, by intro x y z hxy hyz; exact .inl ((hxy.resolve_right id).trans (hyz.resolve_right id))⟩
  · have heq : rigidShare =ᶠ[Filter.atTop] fun _ => 0 := by
      filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
      have hempty : {G : SimpleGraph (Fin n) | Cluster G ∧ Rigid G} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro G h
        exact clusterNotRigid hn h.1 h.2
      simp [rigidShare, hempty]
    exact tendsto_const_nhds.congr' heq.symm
  · exact clusterRich
