import OMAStatements.S_arxiv_2007_02732
import Mathlib

-- Lemma 3.1 and Example 3.7 of arXiv:2007.02732. The substitution Y -> -Y swaps the two terms
-- of E, so E is odd in Y; in characteristic zero its even coefficients vanish, and the odd ones
-- assemble into h. The constant coefficient of h is the coefficient of Y in E, computed as the
-- Y-derivative at Y = 0.

namespace OMA.Proof_arxiv_2007_02732

open Polynomial OMA.S_arxiv_2007_02732

/-- The substitution Y -> -Y as a 𝕜-algebra map. -/
noncomputable def neg {𝕜 : Type*} [Field 𝕜] :
    Polynomial (Polynomial 𝕜) →ₐ[𝕜] Polynomial (Polynomial 𝕜) :=
  (Polynomial.aeval (C (-1) * X : Polynomial (Polynomial 𝕜))).restrictScalars 𝕜

theorem neg_shift {𝕜 : Type*} [Field 𝕜] (c : 𝕜) (f : Polynomial 𝕜) :
    neg (shift c f) = shift (-c) f := by
  unfold shift
  have hx : neg (C X + C (C c) * X : Polynomial (Polynomial 𝕜)) = C X + C (C (-c)) * X := by
    simp [neg]
    ring
  rw [← hx, Polynomial.aeval_algHom_apply]

theorem neg_coeff {𝕜 : Type*} [Field 𝕜] (p : Polynomial (Polynomial 𝕜)) (j : ℕ) :
    (neg p).coeff j = p.coeff j * (-1) ^ j := by
  have : neg p = p.comp (C (-1) * X) := by
    simp [neg, Polynomial.aeval_def, Polynomial.comp, Polynomial.algebraMap_eq]
  rw [this, Polynomial.comp_C_mul_X_coeff]

theorem neg_E {𝕜 : Type*} [Field 𝕜] (f g : Polynomial 𝕜) (m n : ℤ) :
    neg (E f g m n) = - E f g m n := by
  unfold E
  simp only [map_sub, map_mul, neg_shift, neg_neg]
  ring

theorem odd_form {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (p : Polynomial (Polynomial 𝕜))
    (hp : neg p = -p) : p = X * expand (Polynomial 𝕜) 2 (contract 2 (divX p)) := by
  ext1 j
  have hj := congrArg (fun q => q.coeff j) hp
  simp only [neg_coeff, coeff_neg] at hj
  rcases j with _ | j
  · simp only [pow_zero, mul_one] at hj
    have h2 : (2 : Polynomial 𝕜) * p.coeff 0 = 0 := by linear_combination hj
    simpa using h2
  · rw [coeff_X_mul, coeff_expand (by norm_num)]
    split_ifs with hd
    · obtain ⟨t, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left _ (by norm_num), coeff_contract (by norm_num), coeff_divX,
        mul_comm t 2]
    · have hodd : Even (j + 1) := by
        rcases Nat.even_or_odd j with he | ho
        · exact absurd he.two_dvd hd
        · exact ho.add_one
      rw [hodd.neg_one_pow, mul_one] at hj
      have h2 : (2 : Polynomial 𝕜) * p.coeff (j + 1) = 0 := by linear_combination hj
      simpa using h2

theorem solution_aux (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    (∀ (f g : Polynomial 𝕜) (m n : ℤ), ∃ h : Polynomial (Polynomial 𝕜),
      E f g m n = X * expand (Polynomial 𝕜) 2 h) ∧
    (∀ (r s : ℕ) (m n : ℤ) (h : Polynomial (Polynomial 𝕜)),
      E (X ^ r : Polynomial 𝕜) (X ^ s) m n = X * expand (Polynomial 𝕜) 2 h →
      h.coeff 0 = C ((r : 𝕜) * n - s * m) * X ^ (r + s - 1)) := by
  refine ⟨fun f g m n => ⟨_, odd_form _ (neg_E f g m n)⟩, ?_⟩
  intro r s m n h hE
  have h1 : h.coeff 0 = (E (X ^ r : Polynomial 𝕜) (X ^ s) m n).coeff 1 := by
    rw [hE, coeff_X_mul, coeff_expand (by norm_num)]; simp
  have h2 : ∀ q : Polynomial (Polynomial 𝕜), q.coeff 1 = (derivative q).eval 0 := by
    intro q
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]; simp
  rw [h1, h2]
  unfold E shift
  have key : ∀ (t : ℕ) (a : Polynomial 𝕜), (t : Polynomial 𝕜) * a * X ^ (t - 1) * X =
      (t : Polynomial 𝕜) * a * X ^ t := by
    intro t a
    rcases t with _ | t
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]; ring
  have hu : 2 * C ((m : 𝕜) / 2) = (m : Polynomial 𝕜) := by
    rw [← Polynomial.C_ofNat, ← C_mul, mul_div_cancel₀ _ two_ne_zero]; simp
  have hv : 2 * C ((n : 𝕜) / 2) = (n : Polynomial 𝕜) := by
    rw [← Polynomial.C_ofNat, ← C_mul, mul_div_cancel₀ _ two_ne_zero]; simp
  rcases r with _ | r <;> rcases s with _ | s
  · simp
  · simp [derivative_pow, pow_succ]
    simp only [key]
    linear_combination (-((s : Polynomial 𝕜) + 1) * X ^ s) * hu
  · simp [derivative_pow, pow_succ]
    simp only [key]
    linear_combination (((r : Polynomial 𝕜) + 1) * X ^ r) * hv
  · simp [derivative_pow, pow_succ]
    simp only [key]
    linear_combination (((r : Polynomial 𝕜) + 1) * X ^ (r + 1 + s)) * hv -
      (((s : Polynomial 𝕜) + 1) * X ^ (r + 1 + s)) * hu

end OMA.Proof_arxiv_2007_02732

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_02732.main :=
  fun 𝕜 _ _ => OMA.Proof_arxiv_2007_02732.solution_aux 𝕜
