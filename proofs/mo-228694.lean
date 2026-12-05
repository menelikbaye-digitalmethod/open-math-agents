import OMAStatements.S_mo_228694
import Mathlib

namespace OMA.P228694

def R (n : ℕ) (M : Fin n → Fin n → Bool) (i : Fin n) : ℤ :=
  ∑ k : Fin n, if M i k then (1 : ℤ) else 0

def C (n : ℕ) (M : Fin n → Fin n → Bool) (j : Fin n) : ℤ :=
  ∑ k : Fin n, if M k j then (1 : ℤ) else 0

def F (n : ℕ) (M : Fin n → Fin n → Bool) : ℤ :=
  ∏ i : Fin n, ∏ j : Fin n, (R n M i - C n M j)

theorem key (n : ℕ) (hn : Odd n) (M : Fin n → Fin n → Bool) :
    F n (fun i j => M j i) = -F n M := by
  have hR : R n (fun i j => M j i) = C n M := rfl
  have hC : C n (fun i j => M j i) = R n M := rfl
  unfold F
  rw [hR, hC]
  have h1 : ∀ i j : Fin n, C n M i - R n M j = -(R n M j - C n M i) := fun _ _ => by ring
  simp_rw [h1, Finset.prod_neg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [Finset.prod_comm (f := fun i j => R n M j - C n M i), ← pow_mul,
    Odd.neg_one_pow (hn.mul hn)]
  ring

end OMA.P228694

open OMA.P228694 in
theorem OMA.solution : type_of% @OMA.S_mo_228694.main := by
  intro n hn
  show ∑ M : Fin n → Fin n → Bool, F n M = 0
  have h := Fintype.sum_equiv (Equiv.piComm fun (_ : Fin n) (_ : Fin n) => Bool)
    (fun M => F n (fun i j => M j i)) (fun M => F n M) (fun _ => rfl)
  have h2 : ∑ M : Fin n → Fin n → Bool, F n (fun i j => M j i) =
      -∑ M : Fin n → Fin n → Bool, F n M := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun M _ => key n hn M)
  linarith
