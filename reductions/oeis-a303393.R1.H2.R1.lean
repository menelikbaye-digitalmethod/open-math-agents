import OMAReductions.R_oeis_a303393_R1
import Mathlib

/-! A sum of two triangular numbers has odd norm 4m+1. Scaling this norm
by five lifts a representation of n to one of 5n+1, so only the other
residue classes need an arithmetic covering argument. -/

-- Reduction oeis-a303393.R1.H2.R1 of step oeis-a303393.R1.H2
-- Credit: @William7743

namespace OMA.R_oeis_a303393_R1_H2_R1

open OMA.S_oeis_a303393

/-- Invert the odd sum-of-two-squares representation to triangular indices. -/
def H1 : Prop := ∀ m : ℕ, (∃ u v : ℕ, 4*m+1 = u^2+v^2) →
  ∃ x y : ℕ, m = x*(x+1)/2 + y*(y+1)/2

/-- On the classes left after removing factors of five, find a pair of powers
whose residual norm passes the sum-of-two-squares factorization criterion. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → ¬ 5 ∣ 4*n+1 →
  ∃ i j m : ℕ, n = 5^i+5^j+m ∧
    ∀ q ∈ (4*m+1).primeFactors, q%4 = 3 → Even (padicValNat q (4*m+1))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
lemma small_norm (n : ℕ) (h : n ≤ 300) (h' : 1 < n) :
    ∃ i j m : ℕ, n = 5^i+5^j+m ∧ ∃ u v : ℕ, 4*m+1 = u^2+v^2 := by
  have cert : ∀ t : Fin 301, 1 < t.val → ∃ i j : Fin 4,
      5^i.val+5^j.val ≤ t.val ∧
      (∃ u : Fin 35, let z := 4*(t.val-(5^i.val+5^j.val))+1
                    z = u.val^2 + (z-u.val^2).sqrt^2) := by decide +kernel
  obtain ⟨i,j,hij,u,huv⟩ := cert ⟨n, by omega⟩ h'
  exact ⟨i.val,j.val,n-(5^i.val+5^j.val),by dsimp at hij; omega,u.val,_,huv⟩

lemma norm_cover (h : H2) (n : ℕ) (hn : 1 < n) :
    ∃ i j m : ℕ, n = 5^i+5^j+m ∧ ∃ u v : ℕ, 4*m+1 = u^2+v^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 300
    · exact small_norm n hsmall hn
    by_cases hfive : 5 ∣ 4*n+1
    · have hnform : n = 5*(n/5)+1 := by omega
      obtain ⟨i,j,m,hm,u,v,huv⟩ := ih (n/5) (by omega) (by omega)
      obtain ⟨a,b,hab⟩ := Nat.sq_add_sq_mul (by decide : 5 = 1^2+2^2) huv
      refine ⟨i+1,j+1,5*m+1,?_,a,b,?_⟩
      · rw [pow_succ,pow_succ]
        omega
      · nlinarith
    · obtain ⟨i,j,m,hm,hp⟩ := h n (by omega) hfive
      exact ⟨i,j,m,hm,Nat.eq_sq_add_sq_iff.mpr hp⟩

theorem main : H1 → H2 → OMA.R_oeis_a303393_R1.H2 := by
  intro htri hcover n _ hn
  obtain ⟨i,j,m,hm,hs⟩ := norm_cover hcover n hn
  obtain ⟨x,y,hxy⟩ := htri m hs
  exact ⟨x*(x+1)/2+5^i, y*(y+1)/2+5^j, ⟨x,i,rfl⟩, ⟨y,j,rfl⟩, by omega⟩

end OMA.R_oeis_a303393_R1_H2_R1