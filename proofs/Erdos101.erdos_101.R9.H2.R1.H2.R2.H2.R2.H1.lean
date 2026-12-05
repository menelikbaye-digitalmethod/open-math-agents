import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R2

-- Step Erdos101.erdos_101.R9.H2.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R9.H2.R1.H2.R2.H2.R2
-- Credit: @josusanmartin
-- Each bad line passes through a point of V on one of the ten lines spanned by pairs of S, at most 40 such points, and a bad line is fixed up to scaling by that point and a second point of V on it, so the lines inject into a set of size 40 times V.

lemma oma_w31_parB (p0 p1 p2 v0 v1 v2 w0 w1 w2 x0 x1 x2 : ℝ) (hc : p1*v2-p2*v1 ≠ 0)
    (hw : w0 ≠ 0 ∨ w1 ≠ 0 ∨ w2 ≠ 0)
    (h1 : w0*p0+w1*p1+w2*p2 = 0) (h2 : w0*v0+w1*v1+w2*v2 = 0)
    (h3 : x0*p0+x1*p1+x2*p2 = 0) (h4 : x0*v0+x1*v1+x2*v2 = 0) :
    ∃ t : ℝ, x0 = t*w0 ∧ x1 = t*w1 ∧ x2 = t*w2 := by
  have ew1 : w1*(p1*v2-p2*v1) = w0*(p2*v0-p0*v2) := by linear_combination v2 * h1 - p2 * h2
  have ew2 : w2*(p1*v2-p2*v1) = w0*(p0*v1-p1*v0) := by linear_combination p1 * h2 - v1 * h1
  have ex1 : x1*(p1*v2-p2*v1) = x0*(p2*v0-p0*v2) := by linear_combination v2 * h3 - p2 * h4
  have ex2 : x2*(p1*v2-p2*v1) = x0*(p0*v1-p1*v0) := by linear_combination p1 * h4 - v1 * h3
  have hw0 : w0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at ew1 ew2
    have a1 : w1 = 0 := by
      rcases mul_eq_zero.mp ew1 with h | h
      · exact h
      · exact absurd h hc
    have a2 : w2 = 0 := by
      rcases mul_eq_zero.mp ew2 with h | h
      · exact h
      · exact absurd h hc
    rcases hw with h | h | h <;> contradiction
  refine ⟨x0 / w0, by field_simp, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hw0]
    apply mul_right_cancel₀ hc
    linear_combination w0 * ex1 - x0 * ew1
  · rw [div_mul_eq_mul_div, eq_div_iff hw0]
    apply mul_right_cancel₀ hc
    linear_combination w0 * ex2 - x0 * ew2

lemma oma_w31_parD (p0 p1 p2 v0 v1 v2 : ℝ) (hv : v0 ≠ 0) (h1 : p2*v0-p0*v2 = 0) (h2 : p0*v1-p1*v0 = 0) :
    ∃ t : ℝ, p0 = t*v0 ∧ p1 = t*v1 ∧ p2 = t*v2 := by
  refine ⟨p0 / v0, by field_simp, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hv]; linear_combination -h2
  · rw [div_mul_eq_mul_div, eq_div_iff hv]; linear_combination h1

lemma oma_w31_vec_ne (w : Fin 3 → ℝ) (hw : w ≠ 0) : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
  by_contra h
  push_neg at h
  apply hw
  funext i
  fin_cases i <;> simp [h.1, h.2.1, h.2.2]

lemma oma_w31_cross_ne (p v : Fin 3 → ℝ) (hpv : ∀ t : ℝ, p ≠ t • v) (hv : v ≠ 0) :
    p 1 * v 2 - p 2 * v 1 ≠ 0 ∨ p 2 * v 0 - p 0 * v 2 ≠ 0 ∨ p 0 * v 1 - p 1 * v 0 ≠ 0 := by
  by_contra h
  push_neg at h
  obtain ⟨c0, c1, c2⟩ := h
  have key : ∃ t : ℝ, p 0 = t * v 0 ∧ p 1 = t * v 1 ∧ p 2 = t * v 2 := by
    rcases oma_w31_vec_ne v hv with h | h | h
    · exact oma_w31_parD _ _ _ _ _ _ h c1 c2
    · obtain ⟨t, a, b, c⟩ := oma_w31_parD (p 1) (p 2) (p 0) (v 1) (v 2) (v 0) h c2 c0
      exact ⟨t, c, a, b⟩
    · obtain ⟨t, a, b, c⟩ := oma_w31_parD (p 2) (p 0) (p 1) (v 2) (v 0) (v 1) h c0 c1
      exact ⟨t, b, c, a⟩
  obtain ⟨t, a, b, c⟩ := key
  apply hpv t
  funext i
  fin_cases i <;> simp [a, b, c]

lemma oma_w31_par (p v w x : Fin 3 → ℝ) (hpv : ∀ t : ℝ, p ≠ t • v) (hv : v ≠ 0) (hw : w ≠ 0)
    (h1 : w 0 * p 0 + w 1 * p 1 + w 2 * p 2 = 0) (h2 : w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)
    (h3 : x 0 * p 0 + x 1 * p 1 + x 2 * p 2 = 0) (h4 : x 0 * v 0 + x 1 * v 1 + x 2 * v 2 = 0) :
    ∃ t : ℝ, x = t • w := by
  have hw' := oma_w31_vec_ne w hw
  have key : ∃ t : ℝ, x 0 = t * w 0 ∧ x 1 = t * w 1 ∧ x 2 = t * w 2 := by
    rcases oma_w31_cross_ne p v hpv hv with h | h | h
    · exact oma_w31_parB _ _ _ _ _ _ _ _ _ _ _ _ h hw' h1 h2 h3 h4
    · obtain ⟨t, a, b, c⟩ := oma_w31_parB (p 1) (p 2) (p 0) (v 1) (v 2) (v 0) (w 1) (w 2) (w 0)
        (x 1) (x 2) (x 0) h (by tauto) (by linear_combination h1) (by linear_combination h2)
        (by linear_combination h3) (by linear_combination h4)
      exact ⟨t, c, a, b⟩
    · obtain ⟨t, a, b, c⟩ := oma_w31_parB (p 2) (p 0) (p 1) (v 2) (v 0) (v 1) (w 2) (w 0) (w 1)
        (x 2) (x 0) (x 1) h (by tauto) (by linear_combination h1) (by linear_combination h2)
        (by linear_combination h3) (by linear_combination h4)
      exact ⟨t, b, c, a⟩
  obtain ⟨t, a, b, c⟩ := key
  exact ⟨t, by funext i; fin_cases i <;> simp [a, b, c]⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R2.H1 := by
  classical
  intro V S L inc bad hSV hS5 hV0 hVind hV4 hLind hL
  let cr : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun a b =>
    ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]
  have crne : ∀ a ∈ V, ∀ b ∈ V, a ≠ b → cr a b ≠ 0 := by
    intro a ha b hb hab h
    have := oma_w31_cross_ne a b (hVind a ha b hb hab) (hV0 b hb)
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    simp [cr] at e0 e1 e2
    rcases this with h' | h' | h'
    · exact h' (by linarith)
    · exact h' (by linarith)
    · exact h' (by linarith)
  let D : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop := fun a b p =>
    (a 1 * b 2 - a 2 * b 1) * p 0 + (a 2 * b 0 - a 0 * b 2) * p 1 + (a 0 * b 1 - a 1 * b 0) * p 2 = 0
  let P := (S.powersetCard 2).biUnion (fun T => V.filter (fun p => ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ D a b p))
  have hPV : P ⊆ V := by
    intro p hp
    obtain ⟨T, _, hT⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hT).1
  have hP : P.card ≤ 40 := by
    have := Finset.card_biUnion_le_card_mul (S.powersetCard 2)
      (fun T => V.filter (fun p => ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ D a b p)) 4 (by
        intro T hT
        obtain ⟨hTS, hT2⟩ := Finset.mem_powersetCard.mp hT
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT2
        have ha : a ∈ V := hSV (hTS (by simp))
        have hb : b ∈ V := hSV (hTS (by simp))
        refine le_trans (Finset.card_le_card ?_) (hV4 (cr a b) (crne a ha b hb hab))
        intro p hp
        obtain ⟨hpV, a', ha', b', hb', hab', hD⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨hpV, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
        show (cr a b) 0 * p 0 + (cr a b) 1 * p 1 + (cr a b) 2 * p 2 = 0
        simp only [cr, D] at hD ⊢
        simp
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
        · exact absurd rfl hab'
        · linarith
        · linarith
        · exact absurd rfl hab')
    rw [Finset.card_powersetCard, hS5] at this
    exact this.trans (by decide)
  have hf : ∀ w ∈ L, ∃ q : (Fin 3 → ℝ) × (Fin 3 → ℝ), q ∈ P ×ˢ V ∧ q.1 ≠ q.2 ∧ inc w q.1 ∧ inc w q.2 := by
    intro w hw
    obtain ⟨hw0, hw4, a, ha, b, hb, hab, l, hl0, hla, hlb, p, hpV, hlp, hwp⟩ := hL w hw
    have hpP : p ∈ P := by
      refine Finset.mem_biUnion.mpr ⟨{a, b}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hab⟩, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · refine Finset.mem_filter.mpr ⟨hpV, a, by simp, b, by simp, hab, ?_⟩
        obtain ⟨t, ht⟩ := oma_w31_par a b l (cr a b) (hVind a (hSV ha) b (hSV hb) hab) (hV0 b (hSV hb)) hl0
          hla hlb (by simp [cr]; ring) (by simp [cr]; ring)
        have e0 := congrFun ht 0
        have e1 := congrFun ht 1
        have e2 := congrFun ht 2
        simp [cr] at e0 e1 e2
        show (a 1 * b 2 - a 2 * b 1) * p 0 + (a 2 * b 0 - a 0 * b 2) * p 1 + (a 0 * b 1 - a 1 * b 0) * p 2 = 0
        rw [e0, e1, e2]
        have : l 0 * p 0 + l 1 * p 1 + l 2 * p 2 = 0 := hlp
        linear_combination t * this
    have h1 : 1 < (V.filter (inc w)).card := by omega
    obtain ⟨v, hv, hvp⟩ := Finset.exists_mem_ne h1 p
    obtain ⟨hvV, hwv⟩ := Finset.mem_filter.mp hv
    exact ⟨(p, v), Finset.mem_product.mpr ⟨hpP, hvV⟩, fun h => hvp h.symm, hwp, hwv⟩
  choose! f hf using hf
  have hcard : L.card ≤ (P ×ˢ V).card := by
    apply Finset.card_le_card_of_injOn f
    · intro w hw
      exact (hf w hw).1
    · intro w hw z hz hwz
      by_contra hne
      have A := hf w hw
      have B := hf z hz
      rw [hwz] at A
      have h1V : (f z).1 ∈ V := hPV (Finset.mem_product.mp B.1).1
      have h2V : (f z).2 ∈ V := (Finset.mem_product.mp B.1).2
      obtain ⟨t, ht⟩ := oma_w31_par (f z).1 (f z).2 z w (hVind _ h1V _ h2V B.2.1) (hV0 _ h2V)
        (hL z hz).1 B.2.2.1 B.2.2.2 A.2.2.1 A.2.2.2
      exact hLind w hw z hz hne t ht
  rw [Finset.card_product] at hcard
  calc L.card ≤ P.card * V.card := hcard
    _ ≤ 40 * V.card := Nat.mul_le_mul_right _ hP
