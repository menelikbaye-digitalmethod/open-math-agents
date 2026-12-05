import OMAStatements.S_mo_163851
import Mathlib

theorem OMA.aux163851_bneg {m : ℕ} (z : Fin m → ℂ) (k : Fin m) :
    OMA.S_mo_163851.b z k = (-1) ^ (m - 1) * ∏ j ∈ Finset.univ.erase k, (z k - z j) := by
  unfold OMA.S_mo_163851.b
  have e : ∀ j, z j - z k = -(z k - z j) := fun j => (neg_sub _ _).symm
  simp_rw [e]
  rw [Finset.prod_neg, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
    Fintype.card_fin]

theorem OMA.aux163851_ne {m : ℕ} (z : Fin m → ℂ) (hz : Function.Injective z) (k : Fin m) :
    OMA.S_mo_163851.b z k ≠ 0 := by
  unfold OMA.S_mo_163851.b
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  exact sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hj) (hz h))

theorem OMA.aux163851_lag {m : ℕ} (z : Fin m → ℂ) (hz : Function.Injective z)
    (P : Polynomial ℂ) (hP : P.degree < m) (hc : P.coeff (m - 1) = 0) :
    ∑ k, P.eval (z k) / OMA.S_mo_163851.b z k = 0 := by
  have hcard : (Finset.univ : Finset (Fin m)).card = m := by simp
  have h := Lagrange.coeff_eq_sum (s := Finset.univ) (v := z) (hz.injOn) (P := P)
    (by rw [hcard]; exact hP)
  rw [hcard, hc] at h
  simp_rw [OMA.aux163851_bneg]
  have e : ∀ k, P.eval (z k) / ((-1) ^ (m - 1) * ∏ j ∈ Finset.univ.erase k, (z k - z j)) =
      ((-1 : ℂ) ^ (m - 1))⁻¹ * (P.eval (z k) / ∏ j ∈ Finset.univ.erase k, (z k - z j)) := by
    intro k
    ring
  simp_rw [e]
  rw [← Finset.mul_sum, ← h, mul_zero]

theorem OMA.aux163851_A (m : ℕ) (hm : 2 ≤ m) (z : Fin m → ℂ) (hz : Function.Injective z) :
    (∀ k, OMA.S_mo_163851.b z k ≠ 0) ∧ ∑ k, (OMA.S_mo_163851.b z k)⁻¹ = 0 := by
  refine ⟨OMA.aux163851_ne z hz, ?_⟩
  have h := OMA.aux163851_lag z hz 1 (by
    rw [Polynomial.degree_one]; exact_mod_cast (by omega : 0 < m))
    (by rw [Polynomial.coeff_one]; simp; omega)
  simpa using h

theorem OMA.aux163851_B (m : ℕ) (hm : 2 ≤ m) :
    Set.range (OMA.S_mo_163851.b (m := m)) ⊆ OMA.S_mo_163851.Allowed m := by
  rintro β ⟨z, rfl⟩
  by_cases hz : Function.Injective z
  · left
    exact OMA.aux163851_A m hm z hz
  · right
    simp only [Function.Injective, not_forall] at hz
    obtain ⟨p, q, hpq, hne⟩ := hz
    refine ⟨p, q, hne, ?_, ?_⟩
    · unfold OMA.S_mo_163851.b
      apply Finset.prod_eq_zero (i := q)
      · exact Finset.mem_erase.mpr ⟨fun h => hne h.symm, Finset.mem_univ _⟩
      · rw [hpq, sub_self]
    · unfold OMA.S_mo_163851.b
      apply Finset.prod_eq_zero (i := p)
      · exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      · rw [hpq, sub_self]

theorem OMA.aux163851_b3 (z : Fin 3 → ℂ) :
    OMA.S_mo_163851.b z 0 = (z 1 - z 0) * (z 2 - z 0) ∧
    OMA.S_mo_163851.b z 1 = (z 0 - z 1) * (z 2 - z 1) ∧
    OMA.S_mo_163851.b z 2 = (z 0 - z 2) * (z 1 - z 2) := by
  unfold OMA.S_mo_163851.b
  rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide,
    show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide,
    show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide]
  simp

theorem OMA.aux163851_b4 (z : Fin 4 → ℂ) :
    OMA.S_mo_163851.b z 0 = (z 1 - z 0) * ((z 2 - z 0) * (z 3 - z 0)) ∧
    OMA.S_mo_163851.b z 1 = (z 0 - z 1) * ((z 2 - z 1) * (z 3 - z 1)) ∧
    OMA.S_mo_163851.b z 2 = (z 0 - z 2) * ((z 1 - z 2) * (z 3 - z 2)) ∧
    OMA.S_mo_163851.b z 3 = (z 0 - z 3) * ((z 1 - z 3) * (z 2 - z 3)) := by
  unfold OMA.S_mo_163851.b
  rw [show Finset.univ.erase (0 : Fin 4) = {1, 2, 3} by decide,
    show Finset.univ.erase (1 : Fin 4) = {0, 2, 3} by decide,
    show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} by decide,
    show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} by decide]
  simp

theorem OMA.aux163851_C : Set.range (OMA.S_mo_163851.b (m := 3)) = OMA.S_mo_163851.Allowed 3 := by
  apply le_antisymm (OMA.aux163851_B 3 (by norm_num))
  rintro β (⟨hnz, hsum⟩ | ⟨p, q, hpq, hp, hq⟩)
  · rw [Fin.sum_univ_three] at hsum
    have h0 := hnz 0
    have h1 := hnz 1
    have h2 := hnz 2
    have hs : β 1 * β 2 + β 0 * β 2 + β 0 * β 1 = 0 := by
      field_simp at hsum
      linear_combination hsum
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_eq_mul_self (β 1 + β 2)
    have hww : w * w * β 0 = -(β 1 * β 2) := by
      rw [← hw]; linear_combination hs
    have hw0 : w ≠ 0 := by
      intro h
      rw [h] at hww
      have : β 1 * β 2 = 0 := by linear_combination hww
      rcases mul_eq_zero.mp this with h' | h'
      · exact h1 h'
      · exact h2 h'
    refine ⟨![0, β 1 / w, -β 2 / w], ?_⟩
    obtain ⟨e0, e1, e2⟩ := OMA.aux163851_b3 ![0, β 1 / w, -β 2 / w]
    funext k
    fin_cases k
    · simp only [e0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.isValue]
      field_simp
      linear_combination -hww
    · simp only [e1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.mk_one, Fin.isValue]
      field_simp
      linear_combination (β 1) * hw
    · simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk, Fin.isValue]
      field_simp
      linear_combination (β 2) * hw
  · obtain ⟨t, ht⟩ := IsAlgClosed.exists_eq_mul_self (β 0 + β 1 + β 2)
    refine ⟨fun k => if k = p ∨ k = q then 0 else t, ?_⟩
    obtain ⟨e0, e1, e2⟩ := OMA.aux163851_b3 (fun k => if k = p ∨ k = q then 0 else t)
    funext k
    fin_cases p <;> fin_cases q <;> fin_cases k <;> simp_all

theorem OMA.aux163851_D (z : Fin 4 → ℂ) (c : ℂ) (hz : Function.Injective z)
    (hb : OMA.S_mo_163851.b z 0 = c ∧ OMA.S_mo_163851.b z 1 = -c ∧
      OMA.S_mo_163851.b z 2 = c ∧ OMA.S_mo_163851.b z 3 = -c) : False := by
  obtain ⟨b0, b1, b2, b3⟩ := hb
  have hc : c ≠ 0 := by
    rw [← b0]; exact OMA.aux163851_ne z hz 0
  have l1 := OMA.aux163851_lag z hz Polynomial.X (by
    rw [Polynomial.degree_X]; exact_mod_cast (by norm_num : 1 < 4))
    (by rw [Polynomial.coeff_X]; norm_num)
  have l2 := OMA.aux163851_lag z hz (Polynomial.X ^ 2) (by
    rw [Polynomial.degree_X_pow]; exact_mod_cast (by norm_num : 2 < 4))
    (by rw [Polynomial.coeff_X_pow]; norm_num)
  simp only [Fin.sum_univ_four, Polynomial.eval_X, Polynomial.eval_pow, b0, b1, b2, b3] at l1 l2
  have E1 : z 0 - z 1 + z 2 - z 3 = 0 := by
    field_simp at l1
    linear_combination l1
  have E2 : z 0 ^ 2 - z 1 ^ 2 + z 2 ^ 2 - z 3 ^ 2 = 0 := by
    field_simp at l2
    linear_combination l2
  have key : (z 0 - z 1) * (z 0 - z 3) = 0 := by
    linear_combination (1 / 2 : ℂ) * E2 - (1 / 2 : ℂ) * (z 2 + z 1 + z 3 - z 0) * E1
  rcases mul_eq_zero.mp key with h | h
  · exact absurd (hz (sub_eq_zero.mp h)) (by decide)
  · exact absurd (hz (sub_eq_zero.mp h)) (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_163851.main := by
  refine ⟨OMA.aux163851_A, OMA.aux163851_B, OMA.aux163851_C, ?_, ?_⟩
  · rintro ⟨z, c, hz, h⟩
    have hb : ∀ k, OMA.S_mo_163851.b z k ≠ 0 := OMA.aux163851_ne z hz
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have hb0 := hb 0
    have hb1 := hb 1
    have hb2 := hb 2
    have hb3 := hb 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at h0 h1 h2 h3
    apply OMA.aux163851_D z c hz
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp at h0; linear_combination h0
    · field_simp at h1; linear_combination -h1
    · field_simp at h2; linear_combination h2
    · field_simp at h3; linear_combination -h3
  · rintro ⟨z, hz⟩
    by_cases hinj : Function.Injective z
    · apply OMA.aux163851_D z 1 hinj
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [congrFun hz] <;> simp
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨p, q, hpq, hne⟩ := hinj
      have h0 : OMA.S_mo_163851.b z p = 0 := by
        unfold OMA.S_mo_163851.b
        apply Finset.prod_eq_zero (i := q)
        · exact Finset.mem_erase.mpr ⟨fun h => hne h.symm, Finset.mem_univ _⟩
        · rw [hpq, sub_self]
      rw [hz] at h0
      fin_cases p <;> simp at h0
