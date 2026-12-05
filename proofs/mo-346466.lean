import OMAStatements.S_mo_346466

open OMA.S_mo_346466

namespace OMA.GraphCutProof

variable {n m : ℕ}

private theorem strongCut (a b h : Fin m → Fin n) (F : Finset (Fin m))
    (hh : ∀ e, Endpoint a b e (h e)) :
    Strong a b h F ↔ ∀ s, Side s →
      internalCount a b F s < (F.filter fun e => h e ∈ s).card := by
  classical
  let arc := fun u v => ∃ e ∈ F, Endpoint a b e u ∧ u ≠ h e ∧ h e = v
  have cut (s : Finset (Fin n)) :
      (∃ u ∉ s, ∃ v ∈ s, arc u v) ↔
        internalCount a b F s < (F.filter fun e => h e ∈ s).card := by
    let A := F.filter fun e => a e ∈ s ∧ b e ∈ s
    let B := F.filter fun e => h e ∈ s
    have sub : A ⊆ B := by
      intro e he
      simp only [A, Finset.mem_filter] at he
      rcases hh e with H | H <;> simp [B, he.1, H, he.2]
    change _ ↔ A.card < B.card
    constructor
    · rintro ⟨u, hu, v, hv, e, he, hau, _, hev⟩
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sub, ?_⟩
      intro eq
      have eb : e ∈ B := Finset.mem_filter.mpr ⟨he, hev ▸ hv⟩
      have ea : e ∈ A := eq.symm ▸ eb
      obtain ⟨_, ha, hb⟩ := Finset.mem_filter.mp ea
      rcases hau with h' | h' <;> subst u <;> contradiction
    · intro lt
      have ns : ¬ B ⊆ A := fun hs => (Nat.not_lt_of_ge (Finset.card_le_card hs)) lt
      obtain ⟨e, eb, ea⟩ := Finset.not_subset.mp ns
      obtain ⟨ef, eh⟩ := Finset.mem_filter.mp eb
      have en : ¬ (a e ∈ s ∧ b e ∈ s) := fun p => ea (Finset.mem_filter.mpr ⟨ef,p⟩)
      by_cases ha : a e ∈ s
      · have hb : b e ∉ s := fun hb => en ⟨ha,hb⟩
        exact ⟨b e, hb, h e, eh, e, ef, Or.inr rfl, fun heq => hb (heq ▸ eh), rfl⟩
      · exact ⟨a e, ha, h e, eh, e, ef, Or.inl rfl, fun heq => ha (heq ▸ eh), rfl⟩
  constructor
  · intro H s side
    apply (cut s).mp
    by_contra! nope
    obtain ⟨v, hv⟩ := side.1
    obtain ⟨u, hu⟩ := side.2
    have closed : ∀ z, Relation.ReflTransGen arc u z → z ∉ s := by
      intro z path
      induction path with
      | refl => exact hu
      | tail p step ih => exact fun hz => nope _ ih _ hz step
    exact closed v (H u v) hv
  · intro H x y
    change Relation.ReflTransGen arc x y
    by_contra hy
    let s := Finset.univ.filter fun v => ¬ Relation.ReflTransGen arc x v
    have mem (v) : v ∈ s ↔ ¬ Relation.ReflTransGen arc x v := by simp [s]
    have side : Side s := ⟨⟨y, (mem y).mpr hy⟩, x, fun hx => (mem x).mp hx .refl⟩
    obtain ⟨u, hu, v, hv, step⟩ := (cut s).mpr (H s side)
    have reach : Relation.ReflTransGen arc x u := by
      by_contra hn
      exact hu ((mem u).mpr hn)
    exact (mem v).mp hv (reach.tail step)

private theorem headCount (d : Fin n → ℕ) (q : Fin m ≃ Slot d) (s : Finset (Fin n)) :
    (Finset.univ.filter fun e => (q e).1 ∈ s).card = capacity d s := by
  classical
  unfold capacity
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (q.subtypeEquivOfSubtype (p := fun z => z.1 ∈ s))

private theorem erasedCount (h : Fin m → Fin n) (e : Fin m) (s : Finset (Fin n)) :
    ((Finset.univ.erase e).filter fun i => h i ∈ s).card =
      (Finset.univ.filter fun i => h i ∈ s).card - (if h e ∈ s then 1 else 0) := by
  classical
  rw [Finset.filter_erase]
  by_cases hs : h e ∈ s
  · rw [Finset.card_erase_of_mem (by simp [hs])]
    simp [hs]
  · simp [Finset.erase_eq_of_notMem (by simpa using hs : e ∉ Finset.univ.filter fun i => h i ∈ s), hs]

private theorem slotCut (a b : Fin m → Fin n) (d : Fin n → ℕ) (q : Fin m ≃ Slot d)
    (hh : ∀ e, Endpoint a b e (q e).1) :
    (Strong a b (fun e => (q e).1) Finset.univ ∧
      ∀ e, ¬ Strong a b (fun i => (q i).1) (Finset.univ.erase e)) ↔
    (∀ s, Side s → internalCount a b Finset.univ s < capacity d s) ∧
      ∀ e, Allowed a b d e (q e).1 := by
  classical
  simp only [strongCut a b _ _ hh, erasedCount, headCount]
  constructor
  · rintro ⟨hs, he⟩
    refine ⟨hs, fun e => ⟨hh e, ?_⟩⟩
    specialize he e
    push_neg at he
    exact he
  · rintro ⟨hs, he⟩
    refine ⟨hs, fun e all => ?_⟩
    obtain ⟨s, hside, hle⟩ := (he e).2
    exact (Nat.not_lt_of_ge hle) (all s hside)

private theorem hallIff (a b : Fin m → Fin n) (d : Fin n → ℕ) :
    (∀ I : Finset (Fin m), I.card ≤ (availableSlots a b d I).card) ↔
      ∃ f : Fin m → Slot d, Function.Injective f ∧ ∀ e, Allowed a b d e (f e).1 := by
  classical
  let r : Fin m → Slot d → Prop := fun e z => Allowed a b d e z.1
  have T := Fintype.all_card_le_filter_rel_iff_exists_injective r
  constructor
  · intro h
    apply T.mp
    intro I
    refine le_trans (h I) (le_of_eq (congrArg Finset.card ?_))
    ext z
    simp [availableSlots, r]
  · intro h I
    refine le_trans (T.mpr h I) (le_of_eq (congrArg Finset.card ?_))
    ext z
    simp [availableSlots, r]

end OMA.GraphCutProof

theorem OMA.solution : type_of% @OMA.S_mo_346466.main := by
  classical
  intro n m a b _ _
  constructor
  · rintro ⟨h, hh, hc, hm⟩
    let d (v : Fin n) := Fintype.card {i // h i = v}
    let q : Fin m ≃ Slot d := (Equiv.sigmaFiberEquiv h).symm.trans
      (Equiv.sigmaCongrRight fun v => Fintype.equivFin {i // h i = v})
    have proj (i) : (q i).1 = h i := rfl
    have ends (i) : Endpoint a b i (q i).1 := hh i
    obtain ⟨strict, legal⟩ := (OMA.GraphCutProof.slotCut a b d q ends).mp ⟨hc, hm⟩
    refine ⟨d, by simpa using Fintype.card_congr q.symm, strict, ?_⟩
    exact (OMA.GraphCutProof.hallIff a b d).mpr ⟨q, q.injective, legal⟩
  · rintro ⟨d, total, strict, hall⟩
    obtain ⟨f, inj, legal⟩ := (OMA.GraphCutProof.hallIff a b d).mp hall
    let q := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj, by simpa using total.symm⟩)
    have ends (i) : Endpoint a b i (q i).1 := (legal i).1
    exact ⟨fun i => (q i).1, ends,
      (OMA.GraphCutProof.slotCut a b d q ends).mpr ⟨strict, legal⟩⟩
