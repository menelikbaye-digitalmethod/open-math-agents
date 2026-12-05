import OMAStatements.S_opg_outward_reloid_of_composition_vs_composition_of_outward_reloids

open Filter Set OMA.S_opg_outward_reloid_of_composition_vs_composition_of_outward_reloids in
theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_outward_reloid_of_composition_vs_composition_of_outward_reloids.main) := by
  intro h
  let f (X : Set ℕ) (Y : Set Unit) := X.Infinite ∧ () ∈ Y
  let g (Y : Set Unit) (Z : Set ℕ) := () ∈ Y ∧ Z.Infinite
  have hf : IsFuncoid f := ⟨fun _ => by simp [f], fun _ => by simp [f],
    fun _ _ _ => by simp [f, infinite_union, or_and_right], fun _ _ _ => by simp [f, and_or_left]⟩
  have hg : IsFuncoid g := ⟨fun _ => by simp [g], fun _ => by simp [g],
    fun _ _ _ => by simp [g, or_and_right], fun _ _ _ => by simp [g, infinite_union, and_or_left]⟩
  have h5 : map (fun n : ℕ => (n, ())) cofinite ≤ rldOut f := le_generate_iff.2 fun K a =>
    by_contra fun b => let ⟨⟨_, ()⟩, c, d⟩ := a _ univ ⟨b, trivial⟩; c.1 d
  have h6 : map (fun n : ℕ => ((), n)) cofinite ≤ rldOut g := le_generate_iff.2 fun K a =>
    by_contra fun b => let ⟨⟨(), _⟩, c, d⟩ := a univ _ ⟨trivial, b⟩; c.2 d
  have h9 : {p : ℕ × ℕ | p.1 ≠ p.2} ∈ rldOut (fcdComp g f) := mem_generate_of_mem fun X Z a => by
    have ⟨x, hx⟩ := ((a ∅).resolve_right (by simp [g])).1.nonempty
    have ⟨z, hz, e⟩ := (((a univ).resolve_left (by simp [f])).2.sdiff (finite_singleton x)).nonempty
    exact ⟨(x, z), ⟨hx, hz⟩, Ne.symm e⟩
  have h7 : (cofinite : Filter ℕ) ×ˢ cofinite ≤ rldComp (rldOut g) (rldOut f) :=
    le_generate_iff.2 fun _ ⟨_, a, _, b, e⟩ =>
      e ▸ mem_of_superset (prod_mem_prod (h5 a) (h6 b)) fun _ ⟨p, q⟩ => ⟨(), p, q⟩
  have ⟨X, hX, Z, hZ, s⟩ := mem_prod_iff.1 (h7 (h ℕ Unit ℕ f g hf hg h9))
  have ⟨n, hn⟩ := Filter.nonempty_of_mem (inter_mem hX hZ)
  exact @s (n, n) ⟨hn.1, hn.2⟩ rfl
