import OMAStatements.S_mo_339122
import Mathlib

open OMA.S_mo_339122 Polynomial
noncomputable section
private def idx (x : W) : ℕ := if x = 1 then 0 else if x = t then 1 else if x = t*s then 2 else 3
private def rr (x y : W) : Q :=
  if idx x = idx y then 1 else
  if (idx x = 0 ∧ idx y = 1) ∨ (idx x = 1 ∧ idx y = 2) then X-1 else
  if idx x = 0 ∧ idx y = 2 then 1-X else 0
private def pp (x y : W) : Q :=
  if idx x = idx y ∨ (idx x = 0 ∧ idx y = 1) ∨ (idx x = 1 ∧ idx y = 2) then 1 else 0

private theorem casesW : ∀ x : W, x = 1 ∨ x = s ∨ x = t ∨ x = s*t ∨ x = t*s ∨ x = s*t*s := by decide

private theorem casesM (x : W) (h : minRep x) : x = 1 ∨ x = t ∨ x = t*s := by
  rcases casesW x with rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | exact absurd h (by decide)

private theorem univW : (Finset.univ : Finset W) = {1,s,t,s*t,t*s,s*t*s} := by decide

private theorem kl : IsKL rr pp := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hx hy h
    rcases casesM x hx with rfl | rfl | rfl <;>
      rcases casesM y hy with rfl | rfl | rfl <;> first | exact absurd h (by decide) | simp (disch := decide) [rr, pp, if_pos, if_neg]
  · intro x hx
    rcases casesM x hx with rfl | rfl | rfl <;> simp [rr, pp]
  · intro x y i hx hy h hne hd
    rcases casesM x hx with rfl | rfl | rfl <;>
      rcases casesM y hy with rfl | rfl | rfl <;> cases i <;> first | exact absurd h (by decide) | exact absurd hne (by decide) | exact absurd hd (by decide) | simp (disch := decide) [rr, if_pos, if_neg] <;> ring
  · intro x y hx hy h hne
    rcases casesM x hx with rfl | rfl | rfl <;>
      rcases casesM y hy with rfl | rfl | rfl <;> try exact absurd h (by decide)
    all_goals try exact absurd hne (by decide)
    all_goals
      constructor
      · intro k hk
        have hk' : k ≠ 0 := by intro e; subst k; exact absurd hk (by decide)
        simp (disch := decide) [pp, if_pos, if_neg, Polynomial.coeff_one, hk']
      · simp (disch := decide) [univW, rr, pp, len, if_pos, if_neg, Finset.sum_insert, Finset.sum_range_succ, Polynomial.coeff_one, Polynomial.monomial_one_right_eq_X_pow] <;> ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339122.main) := by
  intro h
  have hh := h rr pp kl 1 t (t*s) (by decide) (by decide) (by decide) (by decide) (by decide) 0
  simp (disch := decide) [pp, if_pos, if_neg] at hh
