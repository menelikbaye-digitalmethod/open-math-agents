import OMAStatements.S_mo_137652

open OMA.S_mo_137652

private def me (d : ℕ) : SimpleGraph (Fin (d + 1) ⊕ Fin (d + 1)) where
  Adj
    | .inl i, .inr j | .inr j, .inl i => i ≠ 0 ∨ j ≠ 0
    | _, _ => False
  symm := ⟨by rintro (_ | _) (_ | _) h <;> exact h⟩
  loopless := ⟨by rintro (_ | _) h <;> exact h⟩

private lemma wp {d : ℕ} {u v : Fin (d + 1) ⊕ Fin (d + 1)} (p : (me d).Walk u v) :
    p.length % 2 = 0 ↔ u.isLeft = v.isLeft := by
  induction p with
  | nil => simp
  | @cons u v w e q ih =>
    change (q.length + 1) % 2 = 0 ↔ u.isLeft = w.isLeft
    rcases u with _ | _ <;> rcases v with _ | _ <;> rcases w with _ | _ <;>
      simp_all [me] <;> omega

private lemma sharp (c : ℝ) (fam : (V : Type) → SimpleGraph V → Prop)
    (hf : ∀ d, fam _ (me d)) : ForcesCommonNeighbors c fam ↔ c ≤ 2 := by
  refine ⟨fun hF => ?_, fun hc V _ G δ _ hD hO u v _ _ => ?_⟩
  · by_contra! hc
    obtain ⟨d, hd⟩ := exists_nat_gt (2 / (c - 2))
    have hdeg : DegreeAtLeast (me d) d := by
      rintro (x | x)
      · simpa using Nat.card_le_card_of_injective (f := fun i : Fin d =>
          (⟨.inr i.succ, Or.inr (Fin.succ_ne_zero _)⟩ : {w // (me d).Adj (.inl x) w}))
          fun _ _ h => Fin.succ_inj.mp (Sum.inr.inj (congrArg Subtype.val h))
      · simpa using Nat.card_le_card_of_injective (f := fun i : Fin d =>
          (⟨.inl i.succ, Or.inl (Fin.succ_ne_zero _)⟩ : {w // (me d).Adj (.inr x) w}))
          fun _ _ h => Fin.succ_inj.mp (Sum.inl.inj (congrArg Subtype.val h))
    have hO : (Fintype.card (Fin (d + 1) ⊕ Fin (d + 1)) : ℝ) < c * d := by
      simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      nlinarith [(div_lt_iff₀ (sub_pos.mpr hc)).mp hd]
    obtain ⟨w, h1, h2⟩ := hF _ (me d) d (hf d) hdeg hO (.inl 0) (.inr 0) (by simp) (by simp [me])
    cases w <;> simp [me] at h1 h2
  · classical
    by_contra hNo
    let A := Finset.univ.filter (G.Adj u)
    let B := Finset.univ.filter (G.Adj v)
    have hA : δ ≤ A.card := by simpa [A, Nat.card_eq_fintype_card, Fintype.card_subtype] using hD u
    have hB : δ ≤ B.card := by simpa [B, Nat.card_eq_fintype_card, Fintype.card_subtype] using hD v
    have hU := Finset.card_le_card (Finset.subset_univ (A ∪ B))
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun w ha hb =>
      hNo ⟨w, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩), Finset.card_univ] at hU
    have hN : (δ : ℝ) + δ ≤ Fintype.card V := by exact_mod_cast (Nat.add_le_add hA hB).trans hU
    nlinarith [show (0 : ℝ) ≤ δ by positivity]

theorem OMA.solution : type_of% @OMA.S_mo_137652.main := fun c =>
  ⟨sharp c _ fun _ => trivial,
   sharp c _ fun _ _ p _ hp => by have := (wp p).mpr rfl; omega,
   sharp c _ fun _ _ p _ hp => by have := (wp p).mpr rfl; omega⟩
