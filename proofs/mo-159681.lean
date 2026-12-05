import OMAStatements.S_mo_159681
import Mathlib

namespace P159681

open OMA.S_mo_159681 MvPolynomial

/-- The form `y^3 z + x^4` with `z = X 0`, `y = X 1`, `x = X 2`. -/
noncomputable def F : MvPolynomial (Fin 3) ℤ := X 1 ^ 3 * X 0 + X 2 ^ 4

lemma relprime : IsRelPrime ((X 0 : MvPolynomial (Fin 2) ℤ) ^ 3) (X 1 ^ 4) := by
  intro r h1 h2
  rw [X_pow_eq_monomial, dvd_monomial_one_iff_exists] at h1 h2
  obtain ⟨m, u, hm, hu, rfl⟩ := h1
  obtain ⟨m', u', hm', hu', e⟩ := h2
  have hu0 : u ≠ 0 := hu.ne_zero
  have hmm : m' = m := by
    by_contra hne
    have := congrArg (coeff m) e
    rw [coeff_monomial, coeff_monomial, if_pos rfl, if_neg hne] at this
    exact hu0 this
  subst hmm
  have hz : m' = 0 := by
    ext j
    fin_cases j
    · have := hm' 0
      simpa using this
    · have := hm 1
      simpa using this
  subst hz
  exact hu.map (C : ℤ →+* MvPolynomial (Fin 2) ℤ)

lemma irr : Irreducible F := by
  have key : finSuccEquiv ℤ 2 F =
      Polynomial.C ((X 0 : MvPolynomial (Fin 2) ℤ) ^ 3) * Polynomial.X
        + Polynomial.C ((X 1 : MvPolynomial (Fin 2) ℤ) ^ 4) := by
    have h1 : (X 1 : MvPolynomial (Fin 3) ℤ) = X (Fin.succ 0) := rfl
    have h2 : (X 2 : MvPolynomial (Fin 3) ℤ) = X (Fin.succ 1) := rfl
    rw [F, h1, h2]
    simp only [map_add, map_mul, map_pow, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
  have hirr : Irreducible (finSuccEquiv ℤ 2 F) := by
    rw [key]
    apply Polynomial.irreducible_C_mul_X_add_C
    · exact pow_ne_zero _ (X_ne_zero _)
    · exact relprime
  exact (MulEquiv.irreducible_iff (finSuccEquiv ℤ 2).toMulEquiv).mp hirr

lemma hom : F.IsHomogeneous 4 := by
  have h1 : (X 1 ^ 3 * X 0 : MvPolynomial (Fin 3) ℤ).IsHomogeneous (1 * 3 + 1) :=
    ((isHomogeneous_X ℤ 1).pow 3).mul (isHomogeneous_X ℤ 0)
  have h2 : (X 2 ^ 4 : MvPolynomial (Fin 3) ℤ).IsHomogeneous (1 * 4) :=
    (isHomogeneous_X ℤ 2).pow 4
  exact h1.add h2

lemma count (p : ℕ) (hp : 0 < p) : p ^ 7 ≤ rho F (p ^ 3) := by
  have hlt : ∀ b : Fin (p ^ 2), p * b.val < p ^ 3 := by
    intro b
    have := b.isLt
    calc p * b.val < p * p ^ 2 := Nat.mul_lt_mul_of_pos_left this hp
      _ = p ^ 3 := by ring
  let g : Fin (p ^ 3) × Fin (p ^ 2) × Fin (p ^ 2) →
      {v : Fin 3 → Fin (p ^ 3) //
        ((p ^ 3 : ℕ) : ℤ) ∣ MvPolynomial.eval (fun i => ((v i).val : ℤ)) F} :=
    fun t => ⟨![t.1, ⟨p * t.2.1.val, hlt _⟩, ⟨p * t.2.2.val, hlt _⟩], by
      refine ⟨(t.2.1.val : ℤ) ^ 3 * t.1.val + p * (t.2.2.val : ℤ) ^ 4, ?_⟩
      simp [F]
      ring⟩
  have hg : Function.Injective g := by
    rintro ⟨z, b, a⟩ ⟨z', b', a'⟩ h
    have h' := congrArg Subtype.val h
    have e0 := congrFun h' 0
    have e1 := congrArg Fin.val (congrFun h' 1)
    have e2 := congrArg Fin.val (congrFun h' 2)
    simp [g] at e0 e1 e2
    have e1' : b = b' := by
      rcases e1 with h | h
      · exact Fin.ext h
      · omega
    have e2' : a = a' := by
      rcases e2 with h | h
      · exact Fin.ext h
      · omega
    rw [e0, e1', e2']
  have := Nat.card_le_card_of_injective g hg
  rw [Nat.card_prod, Nat.card_prod] at this
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  unfold rho
  calc p ^ 7 = p ^ 3 * (p ^ 2 * p ^ 2) := by ring
    _ ≤ _ := by simpa using this

end P159681

theorem OMA.solution : type_of% @OMA.S_mo_159681.main := by
  intro H
  obtain ⟨C, hC, h⟩ := H P159681.F 4 P159681.irr P159681.hom (by norm_num)
  obtain ⟨p, hpC, hp⟩ := Nat.exists_infinite_primes (⌈C⌉₊ + 1)
  have h1 := h p 3 hp le_rfl
  have h2 : ((p ^ 7 : ℕ) : ℝ) ≤ (OMA.S_mo_159681.rho P159681.F (p ^ 3) : ℝ) := by
    exact_mod_cast P159681.count p hp.pos
  have hpC' : C < p := by
    have : (⌈C⌉₊ : ℝ) + 1 ≤ p := by exact_mod_cast hpC
    have := Nat.le_ceil C
    linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h3 : (p : ℝ) ^ 7 ≤ C * (p : ℝ) ^ 6 := by
    have : (p : ℝ) ^ 7 = ((p ^ 7 : ℕ) : ℝ) := by push_cast; ring
    rw [this]
    refine h2.trans ?_
    simpa using h1
  have h4 : (p : ℝ) ^ 7 = p * (p : ℝ) ^ 6 := by ring
  rw [h4] at h3
  have := le_of_mul_le_mul_right h3 (by positivity)
  linarith
