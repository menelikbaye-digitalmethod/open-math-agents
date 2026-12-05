import OMAStatements.S_mo_270352
import Mathlib

open Polynomial

noncomputable def OMA.vd (a b p : ℝ × ℝ) : ℝ :=
  |p.2 - a.2 - (b.2 - a.2) / (b.1 - a.1) * (p.1 - a.1)|

theorem OMA.sg_core (S : Finset (ℝ × ℝ))
    (hx : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q)
    (H : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ c ∈ S, c ≠ a ∧ c ≠ b ∧
        c.2 - a.2 = (b.2 - a.2) / (b.1 - a.1) * (c.1 - a.1)) :
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ p ∈ S, OMA.vd a b p = 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨a0, ha0, b0, hb0, hab0, p0, hp0, hv0⟩ := hcon
  obtain ⟨Tr, hTr⟩ : ∃ Tr : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      Tr = (S ×ˢ S ×ˢ S).filter
        (fun t => t.1 ≠ t.2.1 ∧ OMA.vd t.1 t.2.1 t.2.2 ≠ 0) := ⟨_, rfl⟩
  have hne : Tr.Nonempty := ⟨(a0, b0, p0), by
    rw [hTr, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
    exact ⟨⟨ha0, hb0, hp0⟩, hab0, hv0⟩⟩
  obtain ⟨⟨a, b, p⟩, hmem, hmin⟩ :=
    Tr.exists_min_image (fun t => OMA.vd t.1 t.2.1 t.2.2) hne
  rw [hTr, Finset.mem_filter, Finset.mem_product, Finset.mem_product] at hmem
  obtain ⟨⟨ha, hb, hp⟩, hab, hv⟩ := hmem
  change a ≠ b at hab
  change OMA.vd a b p ≠ 0 at hv
  obtain ⟨c, hc, hca, hcb, hcl⟩ := H a ha b hb hab
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (b.2 - a.2) / (b.1 - a.1) := ⟨_, rfl⟩
  have hab1 : b.1 - a.1 ≠ 0 := fun h => hab (hx a ha b hb (by linarith))
  have hvab : OMA.vd a b p = |p.2 - a.2 - m * (p.1 - a.1)| := by
    unfold OMA.vd; rw [hm]
  have hpl : p.2 - a.2 - m * (p.1 - a.1) ≠ 0 := by
    intro h; apply hv; rw [hvab, h, abs_zero]
  have hal : a.2 - a.2 = m * (a.1 - a.1) := by ring
  have hbl : b.2 - a.2 = m * (b.1 - a.1) := by
    rw [hm, div_mul_cancel₀ _ hab1]
  have hcl' : c.2 - a.2 = m * (c.1 - a.1) := by rw [hm]; exact hcl
  have hvpos : 0 < OMA.vd a b p := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hv)
  have key : ∀ u ∈ S, ∀ w ∈ S, u.2 - a.2 = m * (u.1 - a.1) → w.2 - a.2 = m * (w.1 - a.1) →
      0 < (u.1 - p.1) / (w.1 - p.1) → (u.1 - p.1) / (w.1 - p.1) < 1 → False := by
    intro u hu w hw hul hwl ht0 ht1
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (u.1 - p.1) / (w.1 - p.1) := ⟨_, rfl⟩
    rw [← ht] at ht0 ht1
    have hwp : w.1 - p.1 ≠ 0 := by
      intro h; rw [ht, h, div_zero] at ht0; exact lt_irrefl _ ht0
    have hpw : p ≠ w := by
      intro h; apply hwp; rw [h]; ring
    have hu1 : u.1 - p.1 = t * (w.1 - p.1) := by rw [ht, div_mul_cancel₀ _ hwp]
    have hexpr : u.2 - p.2 - (w.2 - p.2) / (w.1 - p.1) * (u.1 - p.1)
        = (t - 1) * (p.2 - a.2 - m * (p.1 - a.1)) := by
      rw [div_mul_eq_mul_div, mul_div_assoc, ← ht]
      linear_combination hul - t * hwl + m * hu1
    have heq : OMA.vd p w u = (1 - t) * OMA.vd a b p := by
      rw [hvab]
      unfold OMA.vd
      rw [hexpr, abs_mul, abs_of_neg (by linarith : t - 1 < 0)]
      ring
    have hlt : OMA.vd p w u < OMA.vd a b p := by
      rw [heq]; nlinarith [mul_pos ht0 hvpos]
    have hpos : OMA.vd p w u ≠ 0 := by
      rw [heq]; exact ne_of_gt (mul_pos (by linarith) hvpos)
    have hmemT : (p, w, u) ∈ Tr := by
      rw [hTr, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
      exact ⟨⟨hp, hw, hu⟩, hpw, hpos⟩
    have hle := hmin _ hmemT
    change OMA.vd a b p ≤ OMA.vd p w u at hle
    linarith
  have pair : ∀ u ∈ S, ∀ w ∈ S, u.2 - a.2 = m * (u.1 - a.1) → w.2 - a.2 = m * (w.1 - a.1) →
      0 < (u.1 - p.1) * (w.1 - p.1) → u.1 ≠ w.1 → False := by
    intro u hu w hw hul hwl hpos hne
    have hx0 : u.1 - p.1 ≠ 0 := by
      intro h; rw [h, zero_mul] at hpos; exact lt_irrefl _ hpos
    have hy0 : w.1 - p.1 ≠ 0 := by
      intro h; rw [h, mul_zero] at hpos; exact lt_irrefl _ hpos
    have hq : 0 < (u.1 - p.1) / (w.1 - p.1) := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_pos h1 h2
      · exact div_pos_of_neg_of_neg h1 h2
    have hq' : 0 < (w.1 - p.1) / (u.1 - p.1) := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_pos h2 h1
      · exact div_pos_of_neg_of_neg h2 h1
    rcases lt_or_ge ((u.1 - p.1) / (w.1 - p.1)) 1 with h | h
    · exact key u hu w hw hul hwl hq h
    · have hne1 : (u.1 - p.1) / (w.1 - p.1) ≠ 1 := by
        intro h1; rw [div_eq_one_iff_eq hy0] at h1; apply hne; linarith
      have h2 : 1 < (u.1 - p.1) / (w.1 - p.1) := lt_of_le_of_ne h (Ne.symm hne1)
      have h3 : (w.1 - p.1) / (u.1 - p.1) < 1 := by
        rw [← inv_div]; exact inv_lt_one_of_one_lt₀ h2
      exact key w hw u hu hwl hul hq' h3
  have hpx : ∀ u ∈ S, u.2 - a.2 = m * (u.1 - a.1) → u.1 - p.1 ≠ 0 := by
    intro u hu hul h
    have hpu : p = u := hx p hp u hu (by linarith)
    rw [hpu] at hpl; exact hpl (by linarith)
  have hA := hpx a ha hal
  have hB := hpx b hb hbl
  have hC := hpx c hc hcl'
  have hab2 : a.1 ≠ b.1 := fun h => hab (hx a ha b hb h)
  have hac2 : a.1 ≠ c.1 := fun h => hca (hx a ha c hc h).symm
  have hbc2 : b.1 ≠ c.1 := fun h => hcb (hx b hb c hc h).symm
  by_cases h1 : 0 < (a.1 - p.1) * (b.1 - p.1)
  · exact pair a ha b hb hal hbl h1 hab2
  by_cases h2 : 0 < (a.1 - p.1) * (c.1 - p.1)
  · exact pair a ha c hc hal hcl' h2 hac2
  by_cases h3 : 0 < (b.1 - p.1) * (c.1 - p.1)
  · exact pair b hb c hc hbl hcl' h3 hbc2
  push_neg at h1 h2 h3
  have h1' : (a.1 - p.1) * (b.1 - p.1) < 0 := lt_of_le_of_ne h1 (mul_ne_zero hA hB)
  have h2' : (a.1 - p.1) * (c.1 - p.1) < 0 := lt_of_le_of_ne h2 (mul_ne_zero hA hC)
  have h3' : (b.1 - p.1) * (c.1 - p.1) < 0 := lt_of_le_of_ne h3 (mul_ne_zero hB hC)
  have h4 := mul_pos_of_neg_of_neg h1' h2'
  have h5 := mul_neg_of_pos_of_neg h4 h3'
  have e : (a.1 - p.1) * (b.1 - p.1) * ((a.1 - p.1) * (c.1 - p.1)) * ((b.1 - p.1) * (c.1 - p.1))
      = ((a.1 - p.1) * (b.1 - p.1) * (c.1 - p.1)) ^ 2 := by ring
  rw [e] at h5
  exact absurd h5 (not_lt.mpr (sq_nonneg _))

theorem OMA.base (S : Finset (ℝ × ℝ))
    (hcard : 0 + 2 ≤ S.card)
    (hx : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q)
    (H : ∀ T : Finset (ℝ × ℝ), T ⊆ S → T.card = 0 + 1 + 1 →
      ∀ P : Polynomial ℝ, P.natDegree ≤ 0 + 1 → (∀ p ∈ T, P.eval p.1 = p.2) →
        ∃ q ∈ S, q ∉ T ∧ P.eval q.1 = q.2) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 0 + 1 ∧ ∀ p ∈ S, P.eval p.1 = p.2 := by
  have hSG : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ c ∈ S, c ≠ a ∧ c ≠ b ∧
      c.2 - a.2 = (b.2 - a.2) / (b.1 - a.1) * (c.1 - a.1) := by
    intro a' ha' b' hb' hab'
    have hab1' : b'.1 - a'.1 ≠ 0 := fun h => hab' (hx a' ha' b' hb' (by linarith))
    obtain ⟨m', hm'⟩ : ∃ m' : ℝ, m' = (b'.2 - a'.2) / (b'.1 - a'.1) := ⟨_, rfl⟩
    have hmb : m' * (b'.1 - a'.1) = b'.2 - a'.2 := by rw [hm', div_mul_cancel₀ _ hab1']
    obtain ⟨q, hq, hqT, hqP⟩ := H {a', b'} (by
          intro z hz
          rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with h | h <;> rw [h] <;> assumption)
        (by rw [Finset.card_pair hab'])
        (C m' * X + C (a'.2 - m' * a'.1)) natDegree_linear_le (by
          intro z hz
          rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with h | h <;> rw [h]
          · simp only [eval_add, eval_mul, eval_C, eval_X]; ring
          · simp only [eval_add, eval_mul, eval_C, eval_X]; linear_combination hmb)
    refine ⟨q, hq, ?_, ?_, ?_⟩
    · intro h; apply hqT; rw [h]; simp
    · intro h; apply hqT; rw [h]; simp
    · simp only [eval_add, eval_mul, eval_C, eval_X] at hqP
      rw [← hm']; linear_combination -hqP
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hab1 : b.1 - a.1 ≠ 0 := fun h => hab (hx a ha b hb (by linarith))
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (b.2 - a.2) / (b.1 - a.1) := ⟨_, rfl⟩
  refine ⟨C m * X + C (a.2 - m * a.1), natDegree_linear_le, ?_⟩
  intro p hp
  have core := OMA.sg_core S hx hSG a ha b hb hab p hp
  unfold OMA.vd at core
  rw [abs_eq_zero, ← hm] at core
  simp only [eval_add, eval_mul, eval_C, eval_X]
  linear_combination -core

theorem OMA.gen : ∀ d : ℕ, ∀ S : Finset (ℝ × ℝ), d + 2 ≤ S.card →
    (∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q) →
    (∀ T : Finset (ℝ × ℝ), T ⊆ S → T.card = d + 1 + 1 →
      ∀ P : Polynomial ℝ, P.natDegree ≤ d + 1 → (∀ p ∈ T, P.eval p.1 = p.2) →
        ∃ q ∈ S, q ∉ T ∧ P.eval q.1 = q.2) →
    ∃ P : Polynomial ℝ, P.natDegree ≤ d + 1 ∧ ∀ p ∈ S, P.eval p.1 = p.2 := by
  intro d
  induction d with
  | zero =>
    intro S hcard hx H
    exact OMA.base S hcard hx H
  | succ d ih =>
    intro S hcard hx H
    have hSne : S.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨v, hv⟩ := hSne
    obtain ⟨f, hf⟩ : ∃ f : ℝ × ℝ → ℝ × ℝ, f = fun p => (p.1, (p.2 - v.2) / (p.1 - v.1)) :=
      ⟨_, rfl⟩
    have hf1 : ∀ p, (f p).1 = p.1 := fun p => by rw [hf]
    have hf2 : ∀ p, (f p).2 = (p.2 - v.2) / (p.1 - v.1) := fun p => by rw [hf]
    have hfinj : Set.InjOn f (S.erase v : Set (ℝ × ℝ)) := by
      intro p hp q hq hpq
      have h1 : p.1 = q.1 := by rw [← hf1 p, ← hf1 q, hpq]
      exact hx p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq) h1
    obtain ⟨S', hS'⟩ : ∃ S' : Finset (ℝ × ℝ), S' = (S.erase v).image f := ⟨_, rfl⟩
    have hS'card : S'.card = S.card - 1 := by
      rw [hS', Finset.card_image_of_injOn hfinj, Finset.card_erase_of_mem hv]
    have hxv : ∀ p ∈ S.erase v, p.1 - v.1 ≠ 0 := by
      intro p hp h
      have := hx p (Finset.mem_of_mem_erase hp) v hv (by linarith)
      exact (Finset.ne_of_mem_erase hp) this
    have hx' : ∀ p ∈ S', ∀ q ∈ S', p.1 = q.1 → p = q := by
      intro p hp q hq hpq
      rw [hS', Finset.mem_image] at hp hq
      obtain ⟨p0, hp0, rfl⟩ := hp
      obtain ⟨q0, hq0, rfl⟩ := hq
      rw [hf1, hf1] at hpq
      rw [hx p0 (Finset.mem_of_mem_erase hp0) q0 (Finset.mem_of_mem_erase hq0) hpq]
    have hext : ∀ Q : Polynomial ℝ, ∀ p ∈ S.erase v, Q.eval p.1 = (p.2 - v.2) / (p.1 - v.1) →
        (C v.2 + (X - C v.1) * Q).eval p.1 = p.2 := by
      intro Q p hp hQp
      simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X]
      rw [hQp, mul_div_assoc', mul_div_cancel_left₀ _ (hxv p hp)]
      ring
    have hextv : ∀ Q : Polynomial ℝ, (C v.2 + (X - C v.1) * Q).eval v.1 = v.2 := by
      intro Q
      simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X]
      ring
    have hdeg : ∀ Q : Polynomial ℝ, Q.natDegree ≤ d + 1 →
        (C v.2 + (X - C v.1) * Q).natDegree ≤ d + 1 + 1 := by
      intro Q hQ
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [natDegree_C]; omega
      · refine natDegree_mul_le.trans ?_
        rw [natDegree_X_sub_C]; omega
    have H' : ∀ T : Finset (ℝ × ℝ), T ⊆ S' → T.card = d + 1 + 1 →
        ∀ P : Polynomial ℝ, P.natDegree ≤ d + 1 → (∀ p ∈ T, P.eval p.1 = p.2) →
          ∃ q ∈ S', q ∉ T ∧ P.eval q.1 = q.2 := by
      intro T' hT' hT'card Q hQdeg hQT
      obtain ⟨T0, hT0⟩ : ∃ T0 : Finset (ℝ × ℝ), T0 = (S.erase v).filter (fun p => f p ∈ T') :=
        ⟨_, rfl⟩
      have hT0img : T0.image f = T' := by
        ext z; constructor
        · intro hz; rw [Finset.mem_image] at hz
          obtain ⟨y, hy, rfl⟩ := hz
          rw [hT0, Finset.mem_filter] at hy; exact hy.2
        · intro hz
          have hz' := hT' hz
          rw [hS', Finset.mem_image] at hz'
          obtain ⟨y, hy, rfl⟩ := hz'
          rw [Finset.mem_image]
          exact ⟨y, by rw [hT0, Finset.mem_filter]; exact ⟨hy, hz⟩, rfl⟩
      have hT0sub : T0 ⊆ S.erase v := by rw [hT0]; exact Finset.filter_subset _ _
      have hT0card : T0.card = d + 1 + 1 := by
        rw [← hT'card, ← hT0img, Finset.card_image_of_injOn
          (hfinj.mono (Finset.coe_subset.mpr hT0sub))]
      have hvT0 : v ∉ T0 := fun h => by
        have := hT0sub h; simp at this
      obtain ⟨q, hq, hqT, hqP⟩ := H (insert v T0)
        (Finset.insert_subset hv (hT0sub.trans (Finset.erase_subset _ _)))
        (by rw [Finset.card_insert_of_notMem hvT0, hT0card])
        (C v.2 + (X - C v.1) * Q) (hdeg Q hQdeg) (by
          intro z hz
          rw [Finset.mem_insert] at hz
          rcases hz with h | h
          · rw [h]; exact hextv Q
          · have hzS := hT0sub h
            apply hext Q z hzS
            have hfz : f z ∈ T' := by rw [hT0, Finset.mem_filter] at h; exact h.2
            have := hQT (f z) hfz
            rw [hf1, hf2] at this; exact this)
      have hqv : q ≠ v := fun h => hqT (by rw [h]; exact Finset.mem_insert_self _ _)
      have hqE : q ∈ S.erase v := Finset.mem_erase.mpr ⟨hqv, hq⟩
      refine ⟨f q, ?_, ?_, ?_⟩
      · rw [hS']; exact Finset.mem_image_of_mem f hqE
      · intro hfq
        apply hqT
        apply Finset.mem_insert_of_mem
        rw [hT0, Finset.mem_filter]; exact ⟨hqE, hfq⟩
      · rw [hf1, hf2]
        simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X] at hqP
        rw [eq_div_iff (hxv q hqE)]
        linear_combination hqP
    obtain ⟨Q, hQdeg, hQS⟩ := ih S' (by rw [hS'card]; omega) hx' H'
    refine ⟨C v.2 + (X - C v.1) * Q, hdeg Q hQdeg, ?_⟩
    intro p hp
    by_cases hpv : p = v
    · rw [hpv]; exact hextv Q
    · have hpE : p ∈ S.erase v := Finset.mem_erase.mpr ⟨hpv, hp⟩
      have := hQS (f p) (by rw [hS']; exact Finset.mem_image_of_mem f hpE)
      rw [hf1, hf2] at this
      exact hext Q p hpE this

theorem OMA.solution : type_of% @OMA.S_mo_270352.main := by
  intro d hd S hcard hx H
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  exact OMA.gen e S (by omega) hx H
