import OMAStatements.S_mo_413703
import Mathlib

namespace OMA.B413703

open OMA.S_mo_413703

theorem prod_succ {M : Type} [CommMonoid M] {m : ℕ} (f : (Fin (m + 1) → Bool) → M) :
    ∏ κ, f κ = ∏ κ : Fin m → Bool, (f (Fin.cons true κ) * f (Fin.cons false κ)) := by
  rw [← (Fin.consEquiv (fun _ => Bool)).prod_comp, Fintype.prod_prod_type, Fintype.prod_bool,
    ← Finset.prod_mul_distrib]
  rfl

def pw {m : ℕ} (x : Fin m → ℝ) (k : ℕ) : ℝ := ∑ i, x i ^ k

theorem pw_perm {m : ℕ} (x : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (k : ℕ) :
    pw (x ∘ σ) k = pw x k :=
  Equiv.sum_comp σ (fun i => x i ^ k)

theorem pw_neg {m : ℕ} (x : Fin m → ℝ) (i : Fin m) (k : ℕ) (hk : Even k) :
    pw (Function.update x i (-x i)) k = pw x k := by
  unfold pw
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · subst h
    simp [hk.neg_pow]
  · simp [h]

theorem Q3 (x : Fin 3 → ℝ) : Q x = 2 * pw x 4 - pw x 2 ^ 2 := by
  have hx : x = ![x 0, x 1, x 2] := by
    ext i
    fin_cases i <;> rfl
  rw [hx]
  simp [Q, pw, prod_succ, Fin.sum_univ_succ]
  ring

theorem c2 (a b c : Bool) (f : Fin 0 → Bool) :
    (Fin.cons a (Fin.cons b (Fin.cons c f)) : Fin 3 → Bool) 2 = c := rfl

theorem c1 (a b c : Bool) (f : Fin 0 → Bool) :
    (Fin.cons a (Fin.cons b (Fin.cons c f)) : Fin 3 → Bool) 1 = b := rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem Q4 (x : Fin 4 → ℝ) :
    Q x = (-5 / 3) * pw x 2 ^ 4 + 12 * pw x 2 ^ 2 * pw x 4 - (64 / 3) * pw x 2 * pw x 6 -
      4 * pw x 4 ^ 2 + 16 * pw x 8 := by
  have hx : x = ![x 0, x 1, x 2, x 3] := by
    ext i
    fin_cases i <;> rfl
  rw [hx]
  simp [Q, pw, prod_succ, Fin.sum_univ_succ, c1, c2]
  ring

end OMA.B413703

open OMA.S_mo_413703 OMA.B413703 in
theorem OMA.solution : type_of% @OMA.S_mo_413703.main := by
  refine ⟨fun x => ⟨fun σ => ?_, fun i => ?_⟩, fun x => ⟨fun σ => ?_, fun i => ?_⟩⟩
  · rw [Q3, Q3, pw_perm, pw_perm]
  · rw [Q3, Q3, pw_neg _ _ _ (by decide), pw_neg _ _ _ (by decide)]
  · rw [Q4, Q4, pw_perm, pw_perm, pw_perm, pw_perm]
  · rw [Q4, Q4, pw_neg _ _ _ (by decide), pw_neg _ _ _ (by decide), pw_neg _ _ _ (by decide),
      pw_neg _ _ _ (by decide)]
