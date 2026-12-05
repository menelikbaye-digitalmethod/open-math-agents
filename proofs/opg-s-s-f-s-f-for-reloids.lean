import OMAStatements.S_opg_s_s_f_s_f_for_reloids

/-! Counterexample on ℕ: edges `j → j+1` always, and `p+1 → 0` for all large `p`. Every set `{a ≠ c+1}` lies in each power, but two closures compose `p+1 → 0 → p`. -/

open Filter OMA.S_opg_s_s_f_s_f_for_reloids

def f : Filter (ℕ × ℕ) := 𝓟 {e | e.2 = e.1 + 1} ⊔ map (fun p => (p + 1, 0)) atTop

theorem dm (N : ℕ) : ∀ n, {e : ℕ × ℕ | e.1 ≤ e.2 ∧ e.2 ≤ e.1 + n ∨ N < e.1 ∧ e.2 < n} ∈ rldPow f n
  | 0 => fun e (h : e.1 = e.2) => by grind
  | n + 1 => mem_of_superset (mem_generate_of_mem ⟨_, dm N n, {e | e.2 = e.1 + 1 ∨ N + n < e.1 ∧ e.2 = 0}, ⟨fun _ => Or.inl, eventually_atTop.2 ⟨N + n, fun p hp => Or.inr ⟨by grind, rfl⟩⟩⟩, rfl⟩) fun ⟨a, c⟩ ⟨b, h, h'⟩ => by simp at *; omega

theorem lq {A} {g : Filter (A × A)} : g ≤ rldPow g 1 :=
  le_generate_iff.2 fun _ ⟨_, hF, _, hG, e⟩ => e ▸ mem_of_superset hG fun e he => ⟨e.1, hF rfl, he⟩

theorem rp : ∀ n, pure (0, n) ≤ rldPow f n
  | 0 => fun _ h => h rfl
  | n + 1 => le_generate_iff.2 fun _ ⟨_, hF, _, hG, e⟩ => e ▸ ⟨n, rp n hF, hG.1 rfl⟩

theorem bc : map (fun p => (p + 1, p)) atTop ≤ rldPow (S f) 2 :=
  le_generate_iff.2 fun _ ⟨_, hF, _, hG, e⟩ => e ▸ Eventually.mono (f := atTop) (lq (mem_iSup.1 (lq hF) 1)).2 fun p hp => ⟨0, hp, rp p (mem_iSup.1 hG p)⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_s_s_f_s_f_for_reloids.main) := fun c => by
  have h : {e : ℕ × ℕ | e.1 ≠ e.2 + 1} ∈ S f := mem_iSup.2 fun n => mem_of_superset (dm n n) fun e h => by grind
  rw [← c] at h
  simpa using bc (mem_iSup.1 h 2)
