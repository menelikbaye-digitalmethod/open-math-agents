import OMAStatements.S_mo_82448
import Mathlib

open OMA.S_mo_82448 MvPolynomial

/-! Proof: the equation is a direct computation. The map is not injective: `φ(-s, -t) = φ(s, t)`.
For `h ≠ 0`, the polynomial `s · t · h(s, t) · h(-s, -t)` is nonzero, so it is nonzero at some point
of `ℂ²`; a left inverse `g` would then give `(s, t) = (-s, -t)` with `s ≠ 0`. -/

private theorem phi_neg (s t : ℂ) : φ (-s) (-t) = φ s t := by
  simp only [φ, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

private theorem eval_neg (h : MvPolynomial (Fin 2) ℂ) (x : Fin 2 → ℂ) :
    eval x (bind₁ (fun i => -X i) h) = eval (fun i => -x i) h := by
  induction h using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, bind₁_X_right, eval_X, map_neg]

theorem OMA.solution : type_of% @OMA.S_mo_82448.main := by
  refine ⟨fun s t hs ht => ?_, fun h hh => ?_⟩
  · simp only [f, φ]
    field_simp
    ring
  · rintro ⟨g, hg⟩
    set h' := bind₁ (fun i : Fin 2 => -X i) h
    have hh' : h' ≠ 0 := by
      intro h0
      apply hh
      apply MvPolynomial.funext
      intro x
      have := congrArg (eval (fun i => -x i)) h0
      rw [eval_neg] at this
      simpa using this
    have hP : (X 0 * X 1 * h * h' : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) hh) hh'
    obtain ⟨x, hx⟩ : ∃ x : Fin 2 → ℂ, eval x (X 0 * X 1 * h * h') ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hP (MvPolynomial.funext fun x => by simpa using hc x)
    simp only [map_mul, eval_X] at hx
    have h1 : x 0 ≠ 0 := fun e => hx (by rw [e]; ring)
    have h2 : x 1 ≠ 0 := fun e => hx (by rw [e]; ring)
    have h3 : eval x h ≠ 0 := fun e => hx (by rw [e]; ring)
    have h4 : eval x h' ≠ 0 := fun e => hx (by rw [e]; ring)
    rw [eval_neg] at h4
    have e1 : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
    have e2 : ![-x 0, -x 1] = fun i => -x i := by ext i; fin_cases i <;> rfl
    have g1 := hg (x 0) (x 1) h1 h2 (by rw [e1]; exact h3)
    have g2 := hg (-x 0) (-x 1) (neg_ne_zero.2 h1) (neg_ne_zero.2 h2) (by rw [e2]; exact h4)
    rw [phi_neg, g1] at g2
    have := congrArg Prod.fst g2
    simp only at this
    exact h1 (by linear_combination this / 2)
