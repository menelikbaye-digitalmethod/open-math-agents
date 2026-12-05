import OMAStatements.S_arxiv_2608_06044

open SimpleGraph OMA.S_arxiv_2608_06044

private theorem optimal {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    ∃ f : V → ℕ, valid G k f ∧ minimumWeight G k = ∑ v, f v := by
  classical
  let weights : Set ℕ := {n | ∃ f : V → ℕ, valid G k f ∧ n = ∑ v, f v}
  change sInf weights ∈ weights
  apply Nat.sInf_mem
  refine ⟨∑ _ : V, k, fun _ => k, ⟨fun _ => le_rfl, ?_⟩, rfl⟩
  intro v h
  simp [h]

private theorem minimum_le {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    {f : V → ℕ} (hf : valid G k f) : minimumWeight G k ≤ ∑ v, f v :=
  Nat.sInf_le ⟨f, hf, rfl⟩

private theorem valid_sum {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) (f : V ⊕ W → ℕ) :
    valid (G ⊕g H) k f ↔ valid G k (f ∘ Sum.inl) ∧ valid H k (f ∘ Sum.inr) := by
  classical
  unfold valid
  constructor
  · intro h
    refine ⟨⟨fun v => h.1 _, ?_⟩, ⟨fun w => h.1 _, ?_⟩⟩
    · intro v hv
      simpa [Fintype.sum_sum_type] using h.2 (Sum.inl v) hv
    · intro w hw
      simpa [Fintype.sum_sum_type] using h.2 (Sum.inr w) hw
  · rintro ⟨hG, hH⟩
    refine ⟨?_, ?_⟩
    · rintro (v | w)
      · exact hG.1 v
      · exact hH.1 w
    · rintro (v | w) h
      · simpa [Fintype.sum_sum_type] using hG.2 v h
      · simpa [Fintype.sum_sum_type] using hH.2 w h

private theorem minimum_sum {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    minimumWeight (G ⊕g H) k = minimumWeight G k + minimumWeight H k := by
  classical
  obtain ⟨f, hf, hfw⟩ := optimal G k
  obtain ⟨g, hg, hgw⟩ := optimal H k
  obtain ⟨p, hp, hpw⟩ := optimal (G ⊕g H) k
  apply le_antisymm
  · have h := minimum_le (G ⊕g H) k ((valid_sum G H k (Sum.elim f g)).2 ⟨hf, hg⟩)
    simpa [Fintype.sum_sum_type, hfw, hgw] using h
  · obtain ⟨hleft, hright⟩ := (valid_sum G H k p).1 hp
    rw [hpw, Fintype.sum_sum_type]
    exact Nat.add_le_add (minimum_le G k hleft) (minimum_le H k hright)

private theorem roman_le {V : Type} [Fintype V] (G : SimpleGraph V) :
    minimumWeight G 2 ≤ 2 * minimumWeight G 1 := by
  classical
  obtain ⟨f, hf, hw⟩ := optimal G 1
  have hdouble : valid G 2 (fun v => 2 * f v) := by
    unfold valid at hf ⊢
    refine ⟨fun v => by have h := hf.1 v; change 2 * f v ≤ 2; omega, ?_⟩
    intro v hv
    change 2 * f v = 0 at hv
    have hv' : f v = 0 := by omega
    have h := Nat.mul_le_mul_left 2 (hf.2 v hv')
    rw [Finset.mul_sum] at h
    simpa only [Nat.mul_one, mul_ite, Nat.mul_zero] using h
  rw [hw, Finset.mul_sum]
  exact minimum_le G 2 hdouble

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_06044.main := by
  intro V W _ _ G H
  simp only [Roman, minimum_sum]
  have hG := roman_le G
  have hH := roman_le H
  omega
