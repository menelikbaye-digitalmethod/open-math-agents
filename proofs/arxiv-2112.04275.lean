import OMAStatements.S_arxiv_2112_04275
import Mathlib

-- Corollary 4.2 and the constant of Theorem 4.1 of arXiv:2112.04275. In y the planar density has
-- antiderivative y / (N + x y); in x the marginal has antiderivative
-- log (N + (a + 1) x) - log (N + a x). The logarithms combine by a polynomial identity.

namespace OMA.Proof_arxiv_2112_04275

open OMA.S_arxiv_2112_04275

theorem inner (N a : ℕ) (hN : 0 < N) (x : ℝ) (hx : 0 ≤ x) :
    ∫ y in (a : ℝ)..(a : ℝ) + 1, planarDensity N x y = marginal N a x := by
  have hN1 : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hpos : ∀ y ∈ Set.uIcc (a : ℝ) ((a : ℝ) + 1), 0 < (N : ℝ) + x * y := by
    intro y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    have : 0 ≤ x * y := mul_nonneg hx (by linarith [hy.1])
    linarith
  have hderiv : ∀ y ∈ Set.uIcc (a : ℝ) ((a : ℝ) + 1),
      HasDerivAt (fun y : ℝ => y / ((N : ℝ) + x * y)) (planarDensity N x y) y := by
    intro y hy
    have h := hpos y hy
    have h1 : HasDerivAt (fun y : ℝ => (N : ℝ) + x * y) x y := by
      simpa using ((hasDerivAt_id y).const_mul x).const_add (N : ℝ)
    have h2 : HasDerivAt (fun y : ℝ => y / ((N : ℝ) + x * y))
        ((1 * ((N : ℝ) + x * y) - y * x) / ((N : ℝ) + x * y) ^ 2) y :=
      (hasDerivAt_id y).div h1 h.ne'
    refine h2.congr_deriv ?_
    unfold planarDensity
    ring
  have hcont : ContinuousOn (fun y : ℝ => planarDensity N x y)
      (Set.uIcc (a : ℝ) ((a : ℝ) + 1)) := by
    unfold planarDensity
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro y hy
    exact pow_ne_zero 2 (hpos y hy).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  unfold marginal
  ring_nf

theorem outer (N a b : ℕ) (hN : 0 < N) :
    ∫ x in (a : ℝ)..(a : ℝ) + 1, marginal N b x = logConst N a b := by
  have hN1 : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hpos : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ Set.uIcc (a : ℝ) ((a : ℝ) + 1), 0 < (N : ℝ) + c * x := by
    intro c hc x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have : 0 ≤ c * x := mul_nonneg hc (by linarith [hx.1])
    linarith
  have hderiv : ∀ x ∈ Set.uIcc (a : ℝ) ((a : ℝ) + 1),
      HasDerivAt (fun x : ℝ => Real.log ((N : ℝ) + ((b : ℝ) + 1) * x)
        - Real.log ((N : ℝ) + (b : ℝ) * x)) (marginal N b x) x := by
    intro x hx
    have h1 : ∀ c : ℝ, HasDerivAt (fun x : ℝ => (N : ℝ) + c * x) c x := by
      intro c
      simpa using ((hasDerivAt_id x).const_mul c).const_add (N : ℝ)
    have p1 := hpos ((b : ℝ) + 1) (by linarith) x hx
    have p2 := hpos (b : ℝ) hb x hx
    exact ((h1 ((b : ℝ) + 1)).log p1.ne').sub ((h1 (b : ℝ)).log p2.ne')
  have hcont : ContinuousOn (fun x : ℝ => marginal N b x)
      (Set.uIcc (a : ℝ) ((a : ℝ) + 1)) := by
    unfold marginal
    apply ContinuousOn.sub
    · apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro x hx
      exact (hpos ((b : ℝ) + 1) (by linarith) x hx).ne'
    · apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro x hx
      exact (hpos (b : ℝ) hb x hx).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  unfold logConst
  have q1 : (0 : ℝ) < (N : ℝ) + ((b : ℝ) + 1) * ((a : ℝ) + 1) := by positivity
  have q2 : (0 : ℝ) < (N : ℝ) + (b : ℝ) * ((a : ℝ) + 1) := by positivity
  have q3 : (0 : ℝ) < (N : ℝ) + ((b : ℝ) + 1) * (a : ℝ) := by positivity
  have q4 : (0 : ℝ) < (N : ℝ) + (b : ℝ) * (a : ℝ) := by positivity
  have q5 : (0 : ℝ) < (N : ℝ) + (a : ℝ) * ((b : ℝ) + 1) := by positivity
  have key : 1 + (N : ℝ) /
      (((N : ℝ) + (a : ℝ) * ((b : ℝ) + 1)) * ((N : ℝ) + (b : ℝ) * ((a : ℝ) + 1)))
      = (((N : ℝ) + ((b : ℝ) + 1) * ((a : ℝ) + 1)) * ((N : ℝ) + (b : ℝ) * (a : ℝ)))
        / (((N : ℝ) + ((b : ℝ) + 1) * (a : ℝ)) * ((N : ℝ) + (b : ℝ) * ((a : ℝ) + 1))) := by
    field_simp
    ring
  rw [key, Real.log_div (mul_pos q1 q4).ne' (mul_pos q3 q2).ne', Real.log_mul q1.ne' q4.ne',
    Real.log_mul q3.ne' q2.ne']
  ring

theorem double (N a b : ℕ) (hN : 0 < N) :
    (∫ x in (a : ℝ)..(a : ℝ) + 1, ∫ y in (b : ℝ)..(b : ℝ) + 1, planarDensity N x y)
      = logConst N a b := by
  rw [← outer N a b hN]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by linarith)] at hx
  exact inner N b hN x (le_trans (Nat.cast_nonneg a) hx.1)

theorem logConst_symm (N a b : ℕ) : logConst N b a = logConst N a b := by
  unfold logConst
  rw [mul_comm]

end OMA.Proof_arxiv_2112_04275

open OMA.S_arxiv_2112_04275 OMA.Proof_arxiv_2112_04275 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_04275.main := by
  intro a₁ a₂ N hN
  refine ⟨fun x hx => inner N a₂ hN x hx, double N a₁ a₂ hN, ?_, ?_⟩
  · rw [double N a₁ a₂ hN, double N a₂ a₁ hN, logConst_symm]
    ring
  · rw [outer N a₁ a₂ hN, outer N a₂ a₁ hN, logConst_symm]
    ring
