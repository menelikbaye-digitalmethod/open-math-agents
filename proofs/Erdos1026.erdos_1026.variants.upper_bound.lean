import FormalConjectures.ErdosProblems.«1026»

/-! Upper bound for Erdős Problem 1026 via Cambie's block construction. -/

theorem OMA.solution : type_of% @Erdos1026.erdos_1026.variants.upper_bound := by
  intro c hc
  by_contra! h1
  let ε := (c - 1) / 2
  have hε : 0 < ε := half_pos (sub_pos.2 h1)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hc ε hε)
  let k := N + 1
  let M : ℝ := (k * k + 1) / ε
  let x (i : Fin (k * k)) : ℝ := M + (i.1 / k * k + (k - i.1 % k) : ℕ)
  have hcmp {i j : Fin (k * k)} (hij : i < j) :
      (i.divNat < j.divNat ∧ x i < x j) ∨ (i.modNat < j.modNat ∧ x j < x i) := by
    rcases (Nat.div_le_div_right (c := k) hij.le).lt_or_eq with h | h
    · exact .inl ⟨h, by
        dsimp [x]; gcongr 1; norm_cast
        have : i.1 / k * k + k ≤ j.1 / k * k := by nlinarith
        have : j.1 % k < k := j.modNat.2; omega⟩
    · have hm : i.1 % k < j.1 % k := by
        have := h ▸ Nat.div_add_mod i.1 k; have := Nat.div_add_mod j.1 k; omega
      exact .inr ⟨hm, by dsimp [x]; rw [h]; gcongr; norm_cast; exact i.modNat.2⟩
  obtain ⟨_, ⟨I, hI, rfl⟩, hS⟩ := hN (k * k) (by dsimp [k]; nlinarith) x
    (fun i j h => by
      by_contra! e
      rcases e.lt_or_gt with o | o <;> rcases hcmp o with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith)
    fun i => by positivity
  have ⟨f, hf⟩ : ∃ f : I → Fin k, StrictMono f := hI.elim
    (fun g => ⟨(·.1.divNat), fun a b o => (hcmp o).elim (·.1) fun h => absurd (g a.2 b.2 o.le) h.2.not_ge⟩)
    (fun g => ⟨(·.1.modNat), fun a b o => (hcmp o).elim (fun h => absurd (g a.2 b.2 o.le) h.2.not_ge) (·.1)⟩)
  have : I.card ≤ k := by simpa using Fintype.card_le_of_injective f hf.injective
  have hk : (0 : ℝ) < k := by positivity
  rw [Nat.cast_mul, Real.sqrt_mul_self hk.le, show c - ε = 1 + ε by ring] at hS
  have := calc k * (M + k * k) + k
    _ = (1 + ε) / k * ((k : ℝ) * k * M) := by dsimp [M]; field_simp; ring
    _ ≤ (1 + ε) / k * ∑ i, x i := by
          gcongr; simpa using Finset.card_nsmul_le_sum .univ x M fun i _ => by simp [x]; positivity
    _ ≤ ∑ i ∈ I, x i := hS
    _ ≤ k * (M + k * k) := (I.sum_le_card_nsmul x (M + k * k) fun i _ => by
          dsimp [x]; gcongr; norm_cast
          nlinarith [Nat.div_lt_of_lt_mul i.2, Nat.sub_le k (i.1 % k)]).trans
          (by rw [nsmul_eq_mul]; gcongr)
  linarith
