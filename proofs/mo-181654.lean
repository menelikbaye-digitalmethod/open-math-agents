import OMAStatements.S_mo_181654
import Mathlib
open OMA.S_mo_181654
private def tailE {k n : ℕ} (g : Fin (k+1) ↪ Fin n) : Fin k ↪ Fin n := ⟨fun i => g i.succ, fun _ _ h => Fin.succ_injective _ (g.injective h)⟩
private def splitE (k n : ℕ) : (Fin (k+1) ↪ Fin n) ≃ Σ f : Fin k ↪ Fin n, {i // i ∉ Set.range f} where
  toFun g := ⟨tailE g, g 0, by rintro ⟨j,h⟩; exact Fin.succ_ne_zero j (g.injective h)⟩
  invFun p := ⟨Fin.cons p.2.val p.1, by
    intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact False.elim (p.2.property ⟨_, h.symm⟩)
    · exact False.elim (p.2.property ⟨_, h⟩)
    · exact congrArg Fin.succ (p.1.injective h)⟩
  left_inv g := by ext i; cases i using Fin.cases <;> rfl
  right_inv p := by rcases p with ⟨f,i⟩; rfl
private lemma calcMom {A : Type*} [CommRing A] {n : ℕ} (x : Fin n → A) (k : ℕ) (a : Fin k → ℕ) : compute (fun d => ∑ i, x i ^ d) k a = ∑ f : Fin k ↪ Fin n, ∏ j, x (f j) ^ a j := by
  classical
  induction k with
  | zero => simp [compute]
  | succ k ih =>
    rw [compute, ih]
    simp only [ih, pow_add, Finset.prod_mul_distrib, pow_ite, pow_zero, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_mul, Finset.sum_comm]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    let F (p : Σ f : Fin k ↪ Fin n, {i // i ∉ Set.range f}) := x p.2.val ^ a 0 * ∏ j, x (p.1 j) ^ a j.succ
    have H : (∑ g : Fin (k+1) ↪ Fin n, ∏ j, x (g j) ^ a j) = ∑ p, F p := by
      rw [← (splitE k n).sum_comp F]; apply Finset.sum_congr rfl; intro g _; rw [Fin.prod_univ_succ]; rfl
    rw [H, Fintype.sum_sigma]; apply Finset.sum_congr rfl; intro f _
    let e := (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl {i // i ∉ Set.range f})).trans (Equiv.sumCompl (fun i => i ∈ Set.range f))
    rw [← e.sum_comp (fun i => x i ^ a 0 * ∏ j, x (f j) ^ a j.succ), Fintype.sum_sum_type]
    change (∑ i, x (f i) ^ a 0 * _) + (∑ i : {i // i ∉ Set.range f}, x i ^ a 0 * _) - _ = _
    simp [F, mul_comm, add_sub_cancel_left]
theorem OMA.solution : type_of% @OMA.S_mo_181654.main := by
  classical
  intro A _ _ n x
  have cancel (k : ℕ) : (k.factorial : A) * algebraMap ℚ A (1 / k.factorial) = 1 := by
    rw [← map_natCast (algebraMap ℚ A), ← map_mul]; simp [Nat.factorial_ne_zero]
  simp only [ch, ← mul_assoc, cancel, one_mul, calcMom, pow_one]
  have h (f : Fin n ↪ Fin n) : ∏ i, x (f i) = ∏ i, x i := (Equiv.ofBijective f ⟨f.injective, Finite.surjective_of_injective f.injective⟩).prod_comp x
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_self]
  rw [← mul_assoc, mul_comm _ (n.factorial : A), cancel, one_mul]
