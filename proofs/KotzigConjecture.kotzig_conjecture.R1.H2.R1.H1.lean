import OMAReductions.R_KotzigConjecture_kotzig_conjecture_R1_H2_R1

-- Step KotzigConjecture.kotzig_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction KotzigConjecture.kotzig_conjecture.R1.H2.R1
-- Credit: @dogaozden

open SimpleGraph

theorem OMA.KotzigStar.modcase (x y m : ℕ) (hx : x < m) (hy : y < m) :
    ((x + y) % m = x + y ∧ x + y < m) ∨ ((x + y) % m = x + y - m ∧ m ≤ x + y) := by
  by_cases h : x + y < m
  · left; exact ⟨Nat.mod_eq_of_lt h, h⟩
  · right
    push_neg at h
    refine ⟨?_, h⟩
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]

theorem OMA.KotzigStar.hub {V : Type} (T : SimpleGraph V) (hT : T.IsTree) (c : V)
    (hc : ∀ v, v ≠ c → T.Adj c v) (u v : V) (h : T.Adj u v) : u = c ∨ v = c := by
  by_contra hne
  push_neg at hne
  obtain ⟨hu, hv⟩ := hne
  have huv : u ≠ v := T.ne_of_adj h
  let p : T.Path u v := Path.singleton h
  let q : T.Path u v := ⟨Walk.cons (hc u hu).symm (Walk.cons (hc v hv) Walk.nil), by
    simp [Walk.cons_isPath_iff, hu, huv, hv.symm, Ne.symm hu, hv]⟩
  have := congrArg (fun r : T.Path u v => r.1.length) (hT.IsAcyclic.path_unique p q)
  simp [p, q] at this

theorem OMA.solution : OMA.R_KotzigConjecture_kotzig_conjecture_R1_H2_R1.H1 := by
  intro V _ T hT _ hstar n hn
  classical
  obtain ⟨c, hc⟩ := hstar
  haveI : Fintype V := Fintype.ofFinite V
  have hcardV : n + 1 = Fintype.card V := by
    have h1 := hT.card_edgeFinset
    have h2 : T.edgeSet.ncard = T.edgeFinset.card := by
      rw [Set.ncard_eq_toFinset_card']; rfl
    omega
  have hcard : Fintype.card {v // v ≠ c} = n := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  let e : {v // v ≠ c} ≃ Fin n := Fintype.equivFinOfCardEq hcard
  set m := 2 * n + 1 with hm
  let g : V → ℕ := fun v => if h : v = c then 0 else (e ⟨v, h⟩).val + 1
  have hgc : g c = 0 := by simp [g]
  have hgv : ∀ v, v ≠ c → 1 ≤ g v ∧ g v ≤ n := by
    intro v hv
    simp only [g, dif_neg hv]
    have := (e ⟨v, hv⟩).isLt
    omega
  have hgle : ∀ v, g v ≤ n := by
    intro v
    by_cases hv : v = c
    · subst hv; omega
    · exact (hgv v hv).2
  have hginj : Function.Injective g := by
    intro a b hab
    by_cases ha : a = c <;> by_cases hb : b = c
    · rw [ha, hb]
    · have := (hgv b hb).1; rw [ha, hgc] at hab; omega
    · have := (hgv a ha).1; rw [hb, hgc] at hab; omega
    · simp only [g, dif_neg ha, dif_neg hb] at hab
      have : e ⟨a, ha⟩ = e ⟨b, hb⟩ := Fin.ext (by omega)
      have := congrArg Subtype.val (e.injective this)
      simpa using this
  -- the leaf with label `ℓ`
  have hleaf : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ n → ∃ w, w ≠ c ∧ g w = ℓ := by
    intro ℓ h1 h2
    let k : Fin n := ⟨ℓ - 1, by omega⟩
    refine ⟨(e.symm k).1, (e.symm k).2, ?_⟩
    simp only [g, dif_neg (e.symm k).2]
    have : e ⟨(e.symm k).1, (e.symm k).2⟩ = k := by simp
    rw [this]
    simp [k]
    omega
  let f0 : V ↪ Fin m := ⟨fun v => ⟨g v, by have := hgle v; omega⟩, by
    intro a b hab
    exact hginj (by simpa using congrArg Fin.val hab)⟩
  let f : Fin m → (V ↪ Fin m) := fun i => ⟨fun v => f0 v + i, by
    intro a b hab
    exact f0.injective (add_right_cancel hab)⟩
  have hfval : ∀ i v, (f i v).val = (g v + i.val) % m := by
    intro i v
    show (f0 v + i).val = _
    rw [Fin.val_add]
    rfl
  have hedgeg : ∀ u v, T.Adj u v →
      (g u = 0 ∧ 1 ≤ g v ∧ g v ≤ n) ∨ (g v = 0 ∧ 1 ≤ g u ∧ g u ≤ n) := by
    intro u v huv
    have nuv : u ≠ v := T.ne_of_adj huv
    rcases OMA.KotzigStar.hub T hT c hc u v huv with hu | hv
    · left
      have hv : v ≠ c := fun h => nuv (hu.trans h.symm)
      rw [hu]; exact ⟨hgc, hgv v hv⟩
    · right
      have hu : u ≠ c := fun h => nuv (h.trans hv.symm)
      rw [hv]; exact ⟨hgc, hgv u hu⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i v
    show f0 v + i = (f0 v + 0) + i
    simp
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hx hx'
    induction x using Sym2.ind with
    | h a b =>
    rw [mem_edgeSet, map_adj] at hx hx'
    obtain ⟨u, v, huv, rfl, rfl⟩ := hx
    obtain ⟨u', v', huv', e1, e2⟩ := hx'
    have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have e1' := congrArg Fin.val e1
    have e2' := congrArg Fin.val e2
    rw [hfval, hfval] at e1' e2'
    have hi := i.isLt
    have hj := j.isLt
    have k1 := OMA.KotzigStar.modcase (g u) i.val m (by have := hgle u; omega) hi
    have k2 := OMA.KotzigStar.modcase (g v) i.val m (by have := hgle v; omega) hi
    have k3 := OMA.KotzigStar.modcase (g u') j.val m (by have := hgle u'; omega) hj
    have k4 := OMA.KotzigStar.modcase (g v') j.val m (by have := hgle v'; omega) hj
    rcases hedgeg u v huv with h1 | h1 <;> rcases hedgeg u' v' huv' with h2 | h2 <;> omega
  · ext a b
    simp only [iSup_adj, top_adj]
    constructor
    · rintro ⟨i, hi⟩
      exact (T.map (f i)).ne_of_adj hi
    · intro hab
      have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have ha := a.isLt
      have hb := b.isLt
      obtain ⟨d, hd1, hd2, hd⟩ : ∃ d, 1 ≤ d ∧ d ≤ 2 * n ∧ (d + a.val) % m = b.val := by
        rcases Nat.lt_or_gt_of_ne hab' with h | h
        · refine ⟨b.val - a.val, by omega, by omega, ?_⟩
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        · refine ⟨b.val + m - a.val, by omega, by omega, ?_⟩
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      by_cases hdn : d ≤ n
      · obtain ⟨w, hw, hgw⟩ := hleaf d hd1 hdn
        refine ⟨a, ?_⟩
        rw [map_adj]
        refine ⟨c, w, hc w hw, ?_, ?_⟩
        · apply Fin.ext; rw [hfval, hgc, zero_add, Nat.mod_eq_of_lt ha]
        · apply Fin.ext; rw [hfval, hgw, hd]
      · obtain ⟨w, hw, hgw⟩ := hleaf (m - d) (by omega) (by omega)
        refine ⟨b, ?_⟩
        rw [map_adj]
        refine ⟨w, c, (hc w hw).symm, ?_, ?_⟩
        · apply Fin.ext; rw [hfval, hgw]
          have k1 := OMA.KotzigStar.modcase d a.val m (by omega) ha
          have k2 := OMA.KotzigStar.modcase (m - d) b.val m (by omega) hb
          omega
        · apply Fin.ext; rw [hfval, hgc, zero_add, Nat.mod_eq_of_lt hb]
