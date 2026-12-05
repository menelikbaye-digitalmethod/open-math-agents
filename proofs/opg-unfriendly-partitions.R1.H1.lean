import OMAReductions.R_opg_unfriendly_partitions_R1

-- Credit: @Oceanswave
/-! Direct proof of `opg-unfriendly-partitions.R1.H1`: for a graph with finitely many edges,
a 2-colouring on the finite set `S` of incident vertices minimizing the number of monochromatic
edges extends to an unfriendly partition of `V`. -/

open scoped Classical in
theorem OMA.solution : OMA.R_opg_unfriendly_partitions_R1.H1 := by
  intro V _ _ G hfin
  let E : Finset (Sym2 V) := hfin.toFinset
  let S : Finset V := E.biUnion Sym2.toFinset
  have hmemS : ∀ {u v : V}, G.Adj u v → u ∈ S ∧ v ∈ S := fun {u v} huv => by
    have he : s(u, v) ∈ E := hfin.mem_toFinset.mpr (G.mem_edgeSet.mpr huv)
    exact ⟨Finset.mem_biUnion.mpr ⟨s(u, v), he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v)⟩,
      Finset.mem_biUnion.mpr ⟨s(u, v), he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v)⟩⟩
  let ext (f : S → Bool) : V → Bool := fun v => if hv : v ∈ S then f ⟨v, hv⟩ else false
  let isMono (c : V → Bool) : Sym2 V → Prop :=
    Sym2.lift ⟨fun u v => c u = c v, fun _ _ => propext eq_comm⟩
  obtain ⟨f₀, _, hf₀⟩ := Finset.exists_min_image (Finset.univ : Finset (S → Bool))
    (fun f => (E.filter (isMono (ext f))).card) ⟨fun _ => false, Finset.mem_univ _⟩
  have hbool : ∀ a b : Bool, (a = !b) ↔ a ≠ b := by decide
  refine ⟨ext f₀, fun v => ?_⟩
  by_cases hv : v ∈ S
  · let f₁ : S → Bool := fun x => if x = ⟨v, hv⟩ then !(f₀ x) else f₀ x
    have hmin : (E.filter (isMono (ext f₀))).card ≤ (E.filter (isMono (ext f₁))).card := hf₀ f₁ (Finset.mem_univ f₁)
    have hf₁v : ext f₁ v = !(ext f₀ v) := by
      dsimp only [ext, f₁]
      rw [dif_pos hv, dif_pos hv, if_pos rfl]
    have hf₁ne : ∀ w : V, w ≠ v → ext f₁ w = ext f₀ w := fun w hw => by
      dsimp only [ext, f₁]
      by_cases hwS : w ∈ S
      · rw [dif_pos hwS, dif_pos hwS, if_neg (fun h => hw (congrArg Subtype.val h))]
      · rw [dif_neg hwS, dif_neg hwS]
    have hinjPair : Function.Injective (fun w : V => s(v, w)) := fun _ _ h =>
      (Sym2.eq_iff.mp h).elim And.right (fun ⟨h1, h2⟩ => h2.trans h1)
    have hsdiff : ∀ (c₁ c₂ : V → Bool), c₂ v = !(c₁ v) → (∀ w, w ≠ v → c₂ w = c₁ w) →
        E.filter (isMono c₁) \ E.filter (isMono c₂) =
          (S.filter (fun w => G.Adj v w ∧ c₁ w = c₁ v)).image (fun w => s(v, w)) := by
      intro c₁ c₂ hcv hcne; ext e; constructor
      · induction e using Sym2.ind with
        | _ a b =>
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_image, isMono, Sym2.lift_mk]
          rintro ⟨⟨heE, h0⟩, h1⟩
          have hab : G.Adj a b := G.mem_edgeSet.mp (hfin.mem_toFinset.mp heE)
          by_cases ha : a = v
          · subst ha; exact ⟨b, ⟨(hmemS hab).2, hab, h0.symm⟩, rfl⟩
          · by_cases hb : b = v
            · subst hb; exact ⟨a, ⟨(hmemS hab).1, hab.symm, h0⟩, Sym2.eq_swap⟩
            · exact (h1 ⟨heE, by rw [hcne a ha, hcne b hb]; exact h0⟩).elim
      · intro h; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
        rcases Finset.mem_filter.mp hw with ⟨_, hvw, hcw⟩
        simp only [Finset.mem_sdiff, Finset.mem_filter, isMono, Sym2.lift_mk]
        refine ⟨⟨hfin.mem_toFinset.mpr (G.mem_edgeSet.mpr hvw), hcw.symm⟩, fun h1 => ?_⟩
        have h' : c₂ v = c₂ w := h1.2
        rw [hcv, hcne w (G.ne_of_adj hvw).symm, hcw] at h'
        exact (hbool (c₁ v) (c₁ v)).mp h'.symm rfl
    have hs01 := hsdiff (ext f₀) (ext f₁) hf₁v hf₁ne
    have hs10 : E.filter (isMono (ext f₁)) \ E.filter (isMono (ext f₀)) =
        (S.filter (fun w => G.Adj v w ∧ ext f₀ w ≠ ext f₀ v)).image (fun w => s(v, w)) := by
      rw [hsdiff (ext f₁) (ext f₀) (by rw [hf₁v, Bool.not_not]) (fun w hw => (hf₁ne w hw).symm)]
      congr 1; refine Finset.filter_congr fun w _ => and_congr_right fun hvw => ?_
      rw [hf₁ne w (G.ne_of_adj hvw).symm, hf₁v]; exact hbool (ext f₀ w) (ext f₀ v)
    have hcard : (S.filter (fun w => G.Adj v w ∧ ext f₀ w = ext f₀ v)).card ≤
        (S.filter (fun w => G.Adj v w ∧ ext f₀ w ≠ ext f₀ v)).card := by
      have h1 := Finset.card_sdiff_add_card_inter (E.filter (isMono (ext f₀))) (E.filter (isMono (ext f₁)))
      have h2 := Finset.card_sdiff_add_card_inter (E.filter (isMono (ext f₁))) (E.filter (isMono (ext f₀)))
      rw [hs01, Finset.card_image_of_injective _ hinjPair] at h1
      rw [hs10, Finset.card_image_of_injective _ hinjPair, Finset.inter_comm] at h2; omega
    have hmk : ∀ Q : V → Prop,
        Cardinal.mk {w : V // G.Adj v w ∧ Q w} = (S.filter (fun w => G.Adj v w ∧ Q w)).card := by
      intro Q; rw [← Cardinal.mk_coe_finset]
      exact Cardinal.mk_congr ⟨fun ⟨w, hw⟩ => ⟨w, Finset.mem_filter.mpr ⟨(hmemS hw.1).2, hw⟩⟩,
        fun ⟨w, hw⟩ => ⟨w, (Finset.mem_filter.mp hw).2⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    rw [hmk, hmk]; exact Nat.cast_le.mpr (by convert hcard)
  · rw [Cardinal.mk_eq_zero_iff.mpr ⟨fun ⟨_, h⟩ => hv (hmemS h.1).1⟩]; exact zero_le
