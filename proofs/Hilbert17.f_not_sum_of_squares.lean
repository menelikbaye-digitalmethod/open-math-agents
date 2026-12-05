import FormalConjectures.HilbertProblems.«17»

/-! The Motzkin polynomial is not a sum of squares of real polynomials, via supporting hyperplanes of its Newton polygon. -/

open MvPolynomial

theorem OMA.solution : type_of% @Hilbert17.f_not_sum_of_squares := by
  classical
  rintro ⟨n, -, S, hS⟩
  let e (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b
  have he (a b : ℕ) : e a b 0 = a ∧ e a b 1 = b := by simp [e]
  have ext2 {x y : Fin 2 →₀ ℕ} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
    ext i; fin_cases i <;> assumption
  have hf (x : Fin 2 →₀ ℕ) : coeff x Hilbert17.f =
      (if x = e 4 2 then (1 : ℝ) else 0) + (if x = e 2 4 then 1 else 0) -
      (if x = e 2 2 then 3 else 0) + (if x = 0 then 1 else 0) := by
    have pm (a b : ℕ) : (X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) ℝ) = monomial (e a b) 1 := by
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
    rw [Hilbert17.f, mul_assoc, pm, pm, pm, show (3 : MvPolynomial (Fin 2) ℝ) = C 3 from rfl,
      C_mul_monomial, mul_one]
    simp [coeff_monomial, coeff_one, eq_comm]
  have sqc (μ : Fin 2 →₀ ℕ)
      (h : ∀ i, ∀ β ∈ (S i).support, ∀ γ ∈ (S i).support, β + γ = μ + μ → β = μ) :
      coeff (μ + μ) Hilbert17.f = ∑ i, coeff μ (S i) ^ 2 := by
    rw [hS, coeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq, coeff_mul, sq]
    refine Finset.sum_eq_single (μ, μ) (fun ⟨β, γ⟩ hbg hne => ?_) fun h => absurd (by simp) h
    have hbg' := Finset.HasAntidiagonal.mem_antidiagonal.1 hbg
    by_contra hp
    obtain rfl := h i β (mem_support_iff.2 fun h => hp (by simp [h]))
      γ (mem_support_iff.2 fun h => hp (by simp [h])) hbg'
    exact hne (Prod.ext rfl (add_left_cancel hbg'))
  have top (p q : ℤ) (hq : q ≠ 0) (i : Fin n) (β : Fin 2 →₀ ℕ) (hβ : β ∈ (S i).support) :
      p * β 0 + q * β 1 ≤ max (max (2 * p + q) (p + 2 * q)) 0 := by
    let U := Finset.univ.biUnion fun j => (S j).support
    obtain ⟨μ, hμ, hmax⟩ := Finset.exists_max_image U (fun x => toLex (p * x 0 + q * x 1, x 0))
      ⟨β, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hβ⟩⟩
    have hm (j : Fin n) (x : Fin 2 →₀ ℕ) (hx : x ∈ (S j).support) :
        p * x 0 + q * x 1 ≤ p * μ 0 + q * μ 1 ∧ (p * x 0 + q * x 1 = p * μ 0 + q * μ 1 → x 0 ≤ μ 0) := by
      have := hmax x (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hx⟩)
      simp only [Prod.Lex.le_iff, ofLex_toLex] at this; omega
    have hpos : 0 < coeff (μ + μ) Hilbert17.f := by
      rw [sqc μ fun j x hx y hy hxy => ?_]
      · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hμ
        exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨k, Finset.mem_univ _, sq_pos_of_ne_zero (mem_support_iff.1 hk)⟩
      · have e0 : (x 0 : ℤ) + y 0 = μ 0 + μ 0 := by exact_mod_cast congrArg (· 0) hxy
        have e1 : (x 1 : ℤ) + y 1 = μ 1 + μ 1 := by exact_mod_cast congrArg (· 1) hxy
        have hsum : (p * x 0 + q * x 1) + (p * y 0 + q * y 1) = (p * μ 0 + q * μ 1) + (p * μ 0 + q * μ 1) := by
          linear_combination p * e0 + q * e1
        have hx' := hm j x hx; have hy' := hm j y hy
        have hxe : p * x 0 + q * x 1 = p * μ 0 + q * μ 1 := by linarith
        have hye : p * y 0 + q * y 1 = p * μ 0 + q * μ 1 := by linarith
        have hx0 : x 0 = μ 0 := by have := hx'.2 hxe; have := hy'.2 hye; omega
        exact ext2 hx0 (by exact_mod_cast mul_left_cancel₀ hq (show q * (x 1 : ℤ) = q * (μ 1 : ℤ) by rw [hx0] at hxe; linarith))
    rw [hf] at hpos
    have hc : (μ 0 = 2 ∧ μ 1 = 1) ∨ (μ 0 = 1 ∧ μ 1 = 2) ∨ (μ 0 = 0 ∧ μ 1 = 0) := by
      by_contra hne
      have n1 : μ + μ ≠ e 4 2 := fun h => hne (.inl ⟨by have := congrArg (· 0) h; simp [e] at this; omega,
        by have := congrArg (· 1) h; simp [e] at this; omega⟩)
      have n2 : μ + μ ≠ e 2 4 := fun h => hne (.inr (.inl ⟨by have := congrArg (· 0) h; simp [e] at this; omega,
        by have := congrArg (· 1) h; simp [e] at this; omega⟩))
      have n3 : μ + μ ≠ 0 := fun h => hne (.inr (.inr ⟨by have := congrArg (· 0) h; simp at this; omega,
        by have := congrArg (· 1) h; simp at this; omega⟩))
      rw [if_neg n1, if_neg n2, if_neg n3] at hpos; split_ifs at hpos <;> linarith
    have := (hm i β hβ).1
    rcases hc with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1] at this ⊢ <;> omega
  have hc := sqc (e 1 1) fun i β hβ γ hγ h => by
    have := top 1 1 (by norm_num) i β hβ; have := top 1 (-2) (by norm_num) i β hβ
    have := top (-2) 1 (by norm_num) i β hβ; have := top 1 1 (by norm_num) i γ hγ
    have := top 1 (-2) (by norm_num) i γ hγ; have := top (-2) 1 (by norm_num) i γ hγ
    have e0 := congrArg (· 0) h; have e1 := congrArg (· 1) h
    simp only [Finsupp.add_apply, he] at e0 e1
    exact ext2 (by rw [(he 1 1).1]; omega) (by rw [(he 1 1).2]; omega)
  rw [hf] at hc
  have h1 : e 1 1 + e 1 1 = e 2 2 := ext2 (by simp [e]) (by simp [e])
  have h2 : e 1 1 + e 1 1 ≠ e 4 2 := fun h => by have := congrArg (· 0) h; simp [e] at this
  have h3 : e 1 1 + e 1 1 ≠ e 2 4 := fun h => by have := congrArg (· 1) h; simp [e] at this
  have h4 : e 1 1 + e 1 1 ≠ 0 := fun h => by have := congrArg (· 0) h; simp [e] at this
  rw [if_neg h2, if_neg h3, if_pos h1, if_neg h4] at hc
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (coeff (e 1 1) (S i))]
