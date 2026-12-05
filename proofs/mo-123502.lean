import OMAStatements.S_mo_123502
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_123502.main := by
  intro k B hB a d hd h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.not_lt_zero _ (h 0 le_rfl 0)
  have hB2 : 2 ≤ B := by omega
  have hBpos : 0 < B := by omega
  have hex : ∃ j, ¬ B ^ (j + 1) ∣ d := by
    refine ⟨d, fun hdv => ?_⟩
    have h1 := Nat.le_of_dvd hd hdv
    have h2 : d < B ^ d := Nat.lt_pow_self (by omega)
    have h3 : B ^ d ≤ B ^ (d + 1) := Nat.pow_le_pow_right hBpos (by omega)
    omega
  set j := Nat.find hex with hjdef
  have hj : ¬ B ^ (j + 1) ∣ d := Nat.find_spec hex
  have hdiv : B ^ j ∣ d := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0, pow_zero]; exact one_dvd d
    · have hm : j - 1 < j := by omega
      have := Nat.find_min hex hm
      rw [not_not, show j - 1 + 1 = j by omega] at this
      exact this
  obtain ⟨D, hD⟩ := hdiv
  have hBj : 0 < B ^ j := Nat.pow_pos hBpos
  set A := a / B ^ j
  set c := D % B with hcdef
  have hc0 : c ≠ 0 := by
    intro h0
    apply hj
    obtain ⟨E, hE⟩ := Nat.dvd_of_mod_eq_zero h0
    exact ⟨E, by rw [hD, hE, pow_succ]; ring⟩
  have hcB : c < B := Nat.mod_lt _ hBpos
  let x : ℕ → ℕ := fun i => (A + i * D) % B
  have hx : ∀ i ≤ k, x i < k := by
    intro i hi
    have := h i hi j
    have e : a + i * d = a + B ^ j * (i * D) := by rw [hD]; ring
    rw [e, Nat.add_mul_div_left _ _ hBj] at this
    exact this
  have hstep : ∀ i, x (i + 1) = (x i + c) % B := by
    intro i
    show (A + (i + 1) * D) % B = ((A + i * D) % B + D % B) % B
    rw [← Nat.add_mod, add_mul, one_mul, add_assoc]
  rcases lt_or_ge c k with hck | hck
  · have claim : ∀ i ≤ k, x i = x 0 + i * c := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have hxi := hx i (by omega)
        rw [hstep, Nat.mod_eq_of_lt (by omega), ih (by omega)]
        ring
    have h1 := claim k le_rfl
    have h2 := hx k le_rfl
    have h3 : k ≤ k * c := Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hc0)
    omega
  · have claim : ∀ i ≤ k, x i + i ≤ x 0 := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have hxi := hx i (by omega)
        have hxi1 := hx (i + 1) hi
        have ih' := ih (by omega)
        rw [hstep] at hxi1 ⊢
        rcases lt_or_ge (x i + c) B with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at hxi1
          omega
        · have e : (x i + c) % B = x i + c - B := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
          rw [e]
          omega
    have h1 := claim k le_rfl
    have h2 := hx 0 (by omega)
    omega
