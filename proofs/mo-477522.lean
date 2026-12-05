import OMAStatements.S_mo_477522

open OMA.S_mo_477522 Polynomial
open scoped BigOperators Polynomial

namespace OMA.X_mo_477522

def HasInterval (p : ℝ[X]) : Prop :=
  ∃ l u : ℕ, l ≤ u ∧ ∀ k : ℕ, 0 ≤ p.coeff k ∧ (0 < p.coeff k ↔ l ≤ k ∧ k ≤ u)

lemma extend_interval (p : ℝ[X]) (hp : HasInterval p) (a : ℝ) (ha : 0 ≤ a) :
    HasInterval (p * (X + C a)) := by
  obtain ⟨l, u, hlu, hp⟩ := hp
  by_cases he : a = 0
  · subst a
    simp only [map_zero, add_zero]
    refine ⟨l + 1, u + 1, by omega, ?_⟩
    intro k
    cases k with
    | zero => simp
    | succ k =>
      rw [coeff_mul_X]
      refine ⟨(hp k).1, (hp k).2.trans ?_⟩
      omega
  · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm he)
    refine ⟨l, u + 1, by omega, ?_⟩
    intro k
    rw [mul_add, coeff_add, coeff_mul_C]
    cases k with
    | zero =>
      rw [coeff_mul_X_zero, zero_add, mul_pos_iff_of_pos_right ha', (hp 0).2]
      exact ⟨mul_nonneg (hp 0).1 ha, by omega⟩
    | succ k =>
      rw [coeff_mul_X]
      have h₁ := (hp k).1
      have h₂ := mul_nonneg (hp (k + 1)).1 ha
      refine ⟨add_nonneg h₁ h₂, ?_⟩
      have hord : 0 < p.coeff k + p.coeff (k + 1) * a ↔
          0 < p.coeff k ∨ 0 < p.coeff (k + 1) * a := by
        constructor
        · contrapose!
          rintro ⟨h, h'⟩
          linarith
        · rintro (h | h) <;> linarith
      rw [hord, mul_pos_iff_of_pos_right ha', (hp k).2, (hp (k + 1)).2]
      omega

lemma prod_interval (m : Multiset ℝ) (hm : ∀ a ∈ m, a ≤ 0) :
    HasInterval (m.map (fun a => X - C a)).prod := by
  induction m using Multiset.induction_on with
  | empty =>
    refine ⟨0, 0, le_rfl, ?_⟩
    intro k
    cases k <;> simp [coeff_one]
  | cons a m ih =>
    have ha : a ≤ 0 := hm a (Multiset.mem_cons_self _ _)
    have hh : HasInterval (m.map (fun a => X - C a)).prod :=
      ih (fun r hr => hm r (Multiset.mem_cons_of_mem hr))
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, sub_eq_add_neg, ← map_neg]
    exact extend_interval _ hh (-a) (neg_nonneg.mpr ha)

lemma coeff_chosen (a : ℕ → ℝ) (s : Finset ℕ) (k : ℕ) :
    (chosen a s).coeff k = if k ∈ s then a k else 0 := by
  simp [chosen, finsetSum_coeff]

lemma selected_interval (a : ℕ → ℝ) (s : Finset ℕ) (ha : ∀ k ∈ s, 0 < a k)
    (hs : s.Nonempty) (hsp : (chosen a s).Splits) :
    ∃ l u : ℕ, l ≤ u ∧ s = Finset.Icc l u := by
  let p := chosen a s
  have hc (k : ℕ) : 0 ≤ p.coeff k := by
    change 0 ≤ (chosen a s).coeff k
    rw [coeff_chosen]
    split
    · exact (ha _ (by assumption)).le
    · exact le_rfl
  have hp : p ≠ 0 := by
    obtain ⟨k, hk⟩ := hs
    have h : 0 < p.coeff k := by simpa [p, coeff_chosen, hk] using ha k hk
    intro he
    simp [he] at h
  have hr (r : ℝ) (hm : r ∈ p.roots) : r ≤ 0 := by
    by_contra! hr
    have he : p.eval r = 0 := (mem_roots hp).mp hm
    have hh : 0 < p.eval r := by
      rw [eval_eq_sum_range]
      refine Finset.sum_pos' (fun k _ => mul_nonneg (hc k) (pow_nonneg hr.le _)) ?_
      refine ⟨p.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
      have hne : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hp
      exact mul_pos (lt_of_le_of_ne (hc _) (Ne.symm hne)) (pow_pos hr _)
    exact hh.ne' he
  have hl : 0 < p.leadingCoeff := by
    exact lt_of_le_of_ne (hc p.natDegree) (Ne.symm (leadingCoeff_ne_zero.mpr hp))
  have hps : p.Splits := hsp
  obtain ⟨l, u, hlu, hi⟩ := prod_interval p.roots hr
  refine ⟨l, u, hlu, ?_⟩
  ext k
  have he : (0 < p.coeff k) ↔ l ≤ k ∧ k ≤ u := by
    conv_lhs => rw [hps.eq_prod_roots, coeff_C_mul, mul_pos_iff_of_pos_left hl]
    exact (hi k).2
  have hk : k ∈ s ↔ 0 < p.coeff k := by
    change k ∈ s ↔ 0 < (chosen a s).coeff k
    rw [coeff_chosen]
    by_cases h : k ∈ s
    · simp [h, ha k h]
    · simp [h]
  exact hk.trans (he.trans Finset.mem_Icc.symm)

end OMA.X_mo_477522

open OMA.X_mo_477522

theorem OMA.solution : type_of% @OMA.S_mo_477522.main := by
  classical
  intro n a ha _
  symm
  refine Finset.card_bij (fun ij _ => Finset.Icc ij.1 ij.2) ?_ ?_ ?_
  · intro ij h
    simp only [intervals, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    simp only [options, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun k hk => Finset.mem_range.mpr ((Finset.mem_Icc.mp hk).2.trans_lt h.1.2),
      ⟨ij.1, Finset.mem_Icc.mpr ⟨le_rfl, h.2.1⟩⟩, h.2.2⟩
  · intro ij h kl h' he
    simp only [intervals, Finset.mem_filter] at h h'
    have h₁ := Finset.mem_Icc.mp (he ▸ (Finset.mem_Icc.mpr ⟨le_rfl, h.2.1⟩ :
      ij.1 ∈ Finset.Icc ij.1 ij.2))
    have h₂ := Finset.mem_Icc.mp (he ▸ (Finset.mem_Icc.mpr ⟨h.2.1, le_rfl⟩ :
      ij.2 ∈ Finset.Icc ij.1 ij.2))
    have h₃ := Finset.mem_Icc.mp (he.symm ▸ (Finset.mem_Icc.mpr ⟨le_rfl, h'.2.1⟩ :
      kl.1 ∈ Finset.Icc kl.1 kl.2))
    have h₄ := Finset.mem_Icc.mp (he.symm ▸ (Finset.mem_Icc.mpr ⟨h'.2.1, le_rfl⟩ :
      kl.2 ∈ Finset.Icc kl.1 kl.2))
    exact Prod.ext (le_antisymm h₃.1 h₁.1) (le_antisymm h₂.2 h₄.2)
  · intro s hs
    simp only [options, Finset.mem_filter, Finset.mem_powerset] at hs
    obtain ⟨l, u, hlu, he⟩ := selected_interval a s
      (fun k hk => ha k (by have := Finset.mem_range.mp (hs.1 hk); omega)) hs.2.1 hs.2.2
    have hl := hs.1 (he ▸ (Finset.mem_Icc.mpr ⟨le_rfl, hlu⟩ : l ∈ Finset.Icc l u))
    have hu := hs.1 (he ▸ (Finset.mem_Icc.mpr ⟨hlu, le_rfl⟩ : u ∈ Finset.Icc l u))
    refine ⟨(l, u), ?_, he.symm⟩
    simp only [intervals, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hl, hu⟩, hlu, he ▸ hs.2.2⟩
