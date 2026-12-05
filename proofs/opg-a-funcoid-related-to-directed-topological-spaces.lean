import OMAStatements.S_opg_a_funcoid_related_to_directed_topological_spaces

open Set Filter OMA.S_opg_a_funcoid_related_to_directed_topological_spaces in
theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_a_funcoid_related_to_directed_topological_spaces.main) := by
  intro H
  let p (n : ℕ) : EReal := (2 * n + 1 : ℕ)
  let q (n : ℕ) : EReal := (2 * n : ℕ)
  let F (U V : Set EReal) := ∃ᶠ n in atTop, p n ∈ U ∧ p n ∈ closure V
  let Y := ⋃ n, Ioo (q n) (p n)
  let S : Set (Set EReal) := range fun n => {p n}
  have hF : IsFuncoid F := ⟨fun _ => by simp [F], fun _ => by simp [F],
    fun _ _ _ => by simp [F, or_and_right, frequently_or_distrib],
    fun _ _ _ => by simp [F, closure_union, and_or_left, frequently_or_distrib]⟩
  have ⟨_, ⟨n, rfl⟩, h, hh, ht, ho, r⟩ := (H.2 S Y).1 ⟨F, hF,
    fun _ _ a => let ⟨n, b⟩ := a.exists; ⟨p n, b⟩,
    fun _ _ a => by
      have ⟨n, b⟩ := a.exists
      have ⟨m, hm, _, c⟩ := frequently_atTop.1 a (n + 1)
      have ⟨y, hy, v⟩ := mem_closure_iff.1 c (Ioi (p n)) isOpen_Ioi (show p n < p m from Nat.cast_lt.2 (by omega))
      exact ⟨p n, b.1, y, v, hy.le⟩,
    Frequently.of_forall fun n => ⟨mem_sUnion.2 ⟨{p n}, ⟨n, rfl⟩, rfl⟩, by
      have e : q n < p n := Nat.cast_lt.2 (by omega)
      exact closure_mono (subset_iUnion _ n) (by rw [closure_Ioo e.ne]; exact ⟨e.le, le_rfl⟩)⟩⟩
  rw [show Y = Y ∩ Iio (p n) ∪ Y ∩ Ici (p n) by rw [← inter_union_distrib_left, Iio_union_Ici, inter_univ]] at r
  rcases (hh.2.2.2 _ _ _).1 r with a | a
  · have ⟨_, rfl, _, ⟨_, b⟩, c⟩ := ho _ _ a; exact c.not_gt b
  · have ⟨_, rfl, c⟩ := ht _ _ a
    have ⟨y, hy, hyY, hyn⟩ := mem_closure_iff.1 c (Iio (q (n + 1))) isOpen_Iio (show p n < q (n + 1) from Nat.cast_lt.2 (by omega))
    have ⟨k, a, b⟩ := mem_iUnion.1 hyY
    rcases le_or_gt k n with h | h
    · exact hyn.not_gt (b.trans_le (Nat.cast_le.2 (by omega)))
    · exact hy.not_ge ((Nat.cast_le.2 (by omega) : q (n + 1) ≤ q k).trans a.le)
