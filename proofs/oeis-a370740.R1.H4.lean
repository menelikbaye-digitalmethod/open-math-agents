import OMAReductions.R_oeis_a370740_R1

/-!
Powers of one prime have the same effect on the radical in the next-term rule.
A later positive term is absent from every earlier prefix. When the earlier
power was chosen, the later power was therefore also available.
-/

open OMA.S_oeis_a370740

private theorem length_terms (n : ℕ) : (terms n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private theorem value_at (n : ℕ) : a (n + 1) = (terms n).getD n 0 := by
  unfold a
  rw [Nat.add_sub_cancel, terms, List.getD_append]
  rw [length_terms]
  omega

private theorem value_next (n : ℕ) : a (n + 2) = next (terms n) := by
  rw [value_at (n+1), terms, List.getD_append_right, length_terms, Nat.sub_self]
  · rfl
  · rw [length_terms]

private theorem prefix_terms {i j : ℕ} (hij : i ≤ j) : terms i <+: terms j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    rw [terms]
    exact ih.trans (List.prefix_append _ _)

private theorem powers_same_rad {p e f v : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hf : 1 ≤ f) :
    rad (p^e * v) = rad (p^f * v) := by
  by_cases hv : v = 0
  · simp [hv]
  unfold rad
  simp only [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hv,
    Nat.primeFactors_pow p (by omega : e ≠ 0), Nat.primeFactors_pow p (by omega : f ≠ 0)]

theorem OMA.solution : OMA.R_oeis_a370740_R1.H4 := by
  intro p hp i j e f hi hij he hf hpi hpj
  have hpe : 0 < p^e := pow_pos hp.pos _
  have hpf : 0 < p^f := pow_pos hp.pos _
  have hi2 : 2 ≤ i := by
    by_contra! hh
    have hie : i = 1 := by omega
    subst i
    have h1 : a 1 = 1 := rfl
    have : 1 < p^e := one_lt_pow₀ hp.one_lt (by omega)
    omega
  obtain ⟨u, rfl⟩ : ∃ u, i = u+2 := ⟨i-2, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, j = v+2 := ⟨j-2, by omega⟩
  rw [value_next] at hpi hpj
  have after (n : ℕ) (hn : 0 < next (terms n)) :
      next (terms n) ∉ terms n ∧
      rad (next (terms n) * (terms n).getLastD 1) =
        sInf {q : ℕ | IsPrimorial q ∧ q ∉ terms n} := by
    unfold next at hn ⊢
    exact (Nat.sInf_mem (Nat.nonempty_of_pos_sInf hn)).2
  obtain ⟨_, hir⟩ := after u (by rwa [hpi])
  obtain ⟨hjn, _⟩ := after v (by rwa [hpj])
  have hjun : p^f ∉ terms u := by
    intro hm
    apply hjn
    rw [hpj]
    exact (prefix_terms (by omega : u ≤ v)).subset hm
  have hle : next (terms u) ≤ p^f := by
    apply Nat.sInf_le
    refine ⟨hpf, hjun, ?_⟩
    rwa [← powers_same_rad hp he hf, ← hpi]
  rw [value_next u, value_next v, hpj]
  apply lt_of_le_of_ne hle
  intro heq
  have hm : next (terms u) ∈ terms (u + 1) := by simp [terms]
  have hm := (prefix_terms (by omega : u + 1 ≤ v)).subset hm
  exact hjn (by simpa only [heq, ← hpj] using hm)
