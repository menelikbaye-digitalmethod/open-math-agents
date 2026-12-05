import OMAStatements.S_mo_83940

open Filter OMA.S_mo_83940

namespace OMA.Mo83940

/-- An arc of the Paley tournament on seven vertices. -/
private def arc (u v : Fin 7) : Prop :=
  let d := (v.val + 7 - u.val) % 7
  d = 1 ∨ d = 2 ∨ d = 4

private instance (u v : Fin 7) : Decidable (arc u v) :=
  inferInstanceAs (Decidable (_ = 1 ∨ _ = 2 ∨ _ = 4))

private theorem arc_asymm : ∀ u v, arc u v → ¬ arc v u := by decide

private theorem common_outNeighbor : ∀ u v, ∃ w, arc u w ∧ arc v w := by decide

-- Each diagonal block has a tournament vertex, a pattern, and a pivot bit.
private abbrev Core := Fin 7 × Bool × Bool

private abbrev HostIndex (n : ℕ) := Core × Fin n

private theorem core_ne {u v : Core} (h : arc u.1 v.1) : u ≠ v := by
  rintro rfl
  exact arc_asymm u.1 u.1 h h

private def blockHost {n : ℕ} (p : Bool → BinaryMatrix n n)
    (pivot : Bool × Bool → Fin n × Fin n) (a b : HostIndex n) : Bool :=
  if a.1 = b.1 then p a.1.2.1 a.2 b.2
  else if arc a.1.1 b.1.1 then p b.1.2.1 (pivot b.1.2).1 b.2
  else p a.1.2.1 a.2 (pivot a.1.2).2

private theorem blockHost_row {n : ℕ} (p : Bool → BinaryMatrix n n)
    (pivot : Bool × Bool → Fin n × Fin n) {u w : Core} (i j : Fin n)
    (h : arc u.1 w.1) :
    blockHost p pivot (u, i) (w, j) = p w.2.1 (pivot w.2).1 j := by
  simp [blockHost, core_ne h, h]

private theorem blockHost_col {n : ℕ} (p : Bool → BinaryMatrix n n)
    (pivot : Bool × Bool → Fin n × Fin n) {v w : Core} (i j : Fin n)
    (h : arc v.1 w.1) :
    blockHost p pivot (w, i) (v, j) = p w.2.1 i (pivot w.2).2 := by
  simp [blockHost, (core_ne h).symm, arc_asymm _ _ h]

private def replaceIndex {n : ℕ} {u w : Core} (hne : u ≠ w)
    (pivot target : Fin n) : Fin n ↪ HostIndex n where
  toFun i := if i = pivot then (u, target) else (w, i)
  inj' := by
    intro i j hij
    by_cases hi : i = pivot <;> by_cases hj : j = pivot <;>
      simp_all [Prod.mk.injEq, Ne.symm hne]

private theorem replaceIndex_apply {n : ℕ} {u w : Core} (hne : u ≠ w)
    (pivot target i : Fin n) :
    replaceIndex hne pivot target i = if i = pivot then (u, target) else (w, i) :=
  rfl

/-- Outgoing arcs let an external row or column act as the corresponding pivot
of a diagonal block. Choose the pivot bit to agree with the intersection. -/
private theorem blockHost_covers {n : ℕ} (p : Bool → BinaryMatrix n n)
    (pivot : Bool × Bool → Fin n × Fin n)
    (hpivot : ∀ k b, p k (pivot (k, b)).1 (pivot (k, b)).2 = b)
    (k : Bool) (a b : HostIndex n) :
    ∃ (rows cols : Fin n ↪ HostIndex n), a ∈ Set.range rows ∧ b ∈ Set.range cols ∧
      ∀ i j, blockHost p pivot (rows i) (cols j) = p k i j := by
  rcases a with ⟨u, a⟩
  rcases b with ⟨v, b⟩
  obtain ⟨t, hut, hvt⟩ := common_outNeighbor u.1 v.1
  let w : Core := (t, k, blockHost p pivot (u, a) (v, b))
  have huw : arc u.1 w.1 := hut
  have hvw : arc v.1 w.1 := hvt
  let i₀ := (pivot w.2).1
  let j₀ := (pivot w.2).2
  refine ⟨replaceIndex (core_ne huw) i₀ a, replaceIndex (core_ne hvw) j₀ b,
    ⟨i₀, by simp [replaceIndex_apply]⟩, ⟨j₀, by simp [replaceIndex_apply]⟩, ?_⟩
  intro i j
  by_cases hi : i = i₀ <;> by_cases hj : j = j₀
  · simp only [replaceIndex_apply, hi, hj]
    exact (hpivot k w.2.2).symm
  · simp only [replaceIndex_apply, hi, if_neg hj]
    exact blockHost_row p pivot a j huw
  · simp only [replaceIndex_apply, hj, if_neg hi]
    exact blockHost_col p pivot i b hvw
  · simp only [replaceIndex_apply, if_neg hi, if_neg hj]
    exact if_pos rfl

private theorem smallHostPairs_of_both_bits {n : ℕ} (hn : 0 < n)
    (q : BinaryMatrix n n × BinaryMatrix n n)
    (h₁ : ∀ b, ∃ i j, q.1 i j = b) (h₂ : ∀ b, ∃ i j, q.2 i j = b) :
    q ∈ smallHostPairs n (784 * n ^ 2) := by
  let p : Bool → BinaryMatrix n n := fun k => if k then q.2 else q.1
  have h : ∀ k b, ∃ i j, p k i j = b := by
    intro k b
    cases k
    · exact h₁ b
    · exact h₂ b
  choose row col hp using h
  let pivot : Bool × Bool → Fin n × Fin n := fun kb => (row kb.1 kb.2, col kb.1 kb.2)
  let e : HostIndex n ≃ Fin (28 * n) :=
    Fintype.equivFinOfCardEq (by simp [Core, HostIndex, Fintype.card_prod])
  let host : BinaryMatrix (28 * n) (28 * n) :=
    fun a b => blockHost p pivot (e.symm a) (e.symm b)
  have covers (k : Bool) : Covers (p k) host := by
    intro a b
    obtain ⟨rows, cols, ⟨i, hi⟩, ⟨j, hj⟩, hentries⟩ :=
      blockHost_covers p pivot hp k (e.symm a) (e.symm b)
    refine ⟨rows.trans e.toEmbedding, cols.trans e.toEmbedding,
      ⟨i, by simpa using congrArg e hi⟩, ⟨j, by simpa using congrArg e hj⟩, ?_⟩
    intro i j
    simpa [host] using hentries i j
  have hdim : 0 < 28 * n := Nat.mul_pos (by decide) hn
  refine ⟨28 * n, 28 * n, host, Nat.mul_pos hdim hdim, ?_, covers false, covers true⟩
  exact le_of_eq (by ring)

private abbrev PatternPair (n : ℕ) := BinaryMatrix n n × BinaryMatrix n n

private def matrixCount (n : ℕ) : ℕ := Fintype.card (BinaryMatrix n n)

private def goodPairs (n : ℕ) : Set (PatternPair n) := smallHostPairs n (784 * n ^ 2)

private theorem constant_of_missing_bit {n : ℕ} (p : BinaryMatrix n n)
    (h : ¬ ∀ b, ∃ i j, p i j = b) : ∃ b : Bool, p = fun _ _ => b := by
  simp only [not_forall, not_exists] at h
  obtain ⟨b, hb⟩ := h
  refine ⟨!b, ?_⟩
  funext i j
  specialize hb i j
  cases b <;> cases hentry : p i j <;> simp_all

private theorem ncard_range_le {α β : Type*} [Fintype α] (f : α → β) :
    (Set.range f).ncard ≤ Fintype.card α := by
  rw [← Set.image_univ]
  simpa only [Set.ncard_univ, Nat.card_eq_fintype_card] using
    (Set.ncard_image_le (f := f) (s := Set.univ))

/-- The exceptions have a constant matrix in at least one component. -/
private theorem badPairs_bound {n : ℕ} (hn : 0 < n) :
    (goodPairs n)ᶜ.ncard ≤ 4 * matrixCount n := by
  let left : Bool × BinaryMatrix n n → PatternPair n := fun x => (fun _ _ => x.1, x.2)
  let right : Bool × BinaryMatrix n n → PatternPair n := fun x => (x.2, fun _ _ => x.1)
  have hsub : (goodPairs n)ᶜ ⊆ Set.range left ∪ Set.range right := by
    intro q hq
    by_cases h₁ : ∀ b, ∃ i j, q.1 i j = b
    · by_cases h₂ : ∀ b, ∃ i j, q.2 i j = b
      · exact (hq (smallHostPairs_of_both_bits hn q h₁ h₂)).elim
      · obtain ⟨b, hb⟩ := constant_of_missing_bit q.2 h₂
        exact Or.inr ⟨(b, q.1), Prod.ext rfl hb.symm⟩
    · obtain ⟨b, hb⟩ := constant_of_missing_bit q.1 h₁
      exact Or.inl ⟨(b, q.2), Prod.ext hb.symm rfl⟩
  calc
    _ ≤ (Set.range left ∪ Set.range right).ncard := Set.ncard_le_ncard hsub
    _ ≤ (Set.range left).ncard + (Set.range right).ncard := Set.ncard_union_le _ _
    _ ≤ 2 * matrixCount n + 2 * matrixCount n := by
      simpa only [Fintype.card_prod, Fintype.card_bool, matrixCount] using
        add_le_add (ncard_range_le left) (ncard_range_le right)
    _ = 4 * matrixCount n := by omega

private theorem le_matrixCount (n : ℕ) : n ≤ matrixCount n := by
  let marker : Fin n → BinaryMatrix n n := fun i j _ => decide (i = j)
  have hinj : Function.Injective marker := by
    intro i j h
    have hval : marker j i i = marker i i i := congrFun (congrFun h.symm i) i
    simpa [marker, eq_comm] using hval
  simpa [matrixCount] using Fintype.card_le_of_injective marker hinj

private theorem goodPairs_tendsto :
    Tendsto (fun n : ℕ => ((goodPairs n).ncard : ℝ) / Fintype.card (PatternPair n))
      atTop (nhds 1) := by
  have hcount : Tendsto (fun n => (matrixCount n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by exact_mod_cast le_matrixCount n)
      tendsto_natCast_atTop_atTop
  have hlower : Tendsto (fun n => 1 - 4 / (matrixCount n : ℝ)) atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop hcount).const_sub 1
  refine hlower.squeeze' tendsto_const_nhds ?_ (Eventually.of_forall ?_)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have htotal : (Fintype.card (PatternPair n) : ℝ) =
        (matrixCount n : ℝ) * (matrixCount n : ℝ) := by
      simp [Fintype.card_prod, matrixCount]
    have hsplit : ((goodPairs n).ncard : ℝ) + ((goodPairs n)ᶜ.ncard : ℝ) =
        Fintype.card (PatternPair n) := by
      exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using
        Set.ncard_add_ncard_compl (goodPairs n) :
        (goodPairs n).ncard + (goodPairs n)ᶜ.ncard = Fintype.card (PatternPair n))
    have hbad : ((goodPairs n)ᶜ.ncard : ℝ) ≤ 4 * (matrixCount n : ℝ) := by
      exact_mod_cast badPairs_bound hn
    have hm : (0 : ℝ) < matrixCount n := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (BinaryMatrix n n))
    rw [htotal] at hsplit ⊢
    rw [le_div_iff₀ (mul_pos hm hm)]
    calc
      _ = (matrixCount n : ℝ) * (matrixCount n : ℝ) - 4 * (matrixCount n : ℝ) := by
        field_simp [ne_of_gt hm]
      _ ≤ _ := by linarith
  · intro n
    have hpos : (0 : ℝ) < Fintype.card (PatternPair n) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [div_le_one hpos]
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using
      Set.ncard_le_card (goodPairs n) :
      (goodPairs n).ncard ≤ Fintype.card (PatternPair n))

end OMA.Mo83940

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83940.main) := by
  intro h
  have heq : (0 : ℝ) = 1 := tendsto_nhds_unique (h 784) OMA.Mo83940.goodPairs_tendsto
  norm_num at heq
