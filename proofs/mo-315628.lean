import OMAStatements.S_mo_315628
import Mathlib

-- Problem: mo-315628, are exchangeable Bernoulli variables with at most m < n successes
-- always pairwise negatively correlated?
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- No. For n = 3 and m = 2 put mass 1/2 on (0,0,0) and mass 1/6 on each of the three vectors
-- with exactly two successes. Then E[X_i X_j] = 1/6 while E[X_i] E[X_j] = 1/9.

open OMA.S_mo_315628 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315628.main) := by
  intro h
  have sumCons {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
      ∑ x, F x = ∑ b : Bool, ∑ x : Fin n → Bool, F (Fin.cons b x) := by
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) F,
      Fintype.sum_prod_type]
    rfl
  have third (a b c : Bool) (x : Fin 0 → Bool) :
      Fin.cons (α := fun _ : Fin 3 => Bool) a (Fin.cons b (Fin.cons c x)) 2 = c := rfl
  have hperm (x : Fin 3 → Bool) (σ : Equiv.Perm (Fin 3)) :
      successes (x ∘ σ) = successes x :=
    Equiv.sum_comp σ (fun i => if x i then 1 else 0)
  let w : (Fin 3 → Bool) → ℝ := fun x =>
    if successes x = 0 then 1 / 2 else if successes x = 2 then 1 / 6 else 0
  have hnonneg : ∀ x, 0 ≤ w x := by
    intro x
    simp only [w]
    split_ifs <;> norm_num
  have htotal : ∑ x, w x = 1 := by
    simp only [sumCons, Fintype.sum_bool, Fintype.sum_unique, w, successes, Fin.sum_univ_succ]
    norm_num [Fin.default_eq_zero, third]
  have hsymm : ∀ (x : Fin 3 → Bool) (σ : Equiv.Perm (Fin 3)), w (x ∘ σ) = w x := by
    intro x σ
    simp only [w, hperm]
  have hsupp : ∀ x, 0 < w x → successes x ≤ 2 := by
    intro x hx
    by_contra hcon
    have h1 : successes x ≠ 0 := by omega
    have h2 : successes x ≠ 2 := by omega
    simp [w, h1, h2] at hx
  have hmain := h 3 2 (by norm_num) w hnonneg htotal hsymm hsupp 0 1 (by decide)
  simp only [meanProduct, meanBit, sumCons, Fintype.sum_bool, Fintype.sum_unique,
    w, successes, Fin.sum_univ_succ] at hmain
  norm_num [Fin.default_eq_zero, third] at hmain
