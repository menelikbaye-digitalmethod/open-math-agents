import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! The last line of the classical route to the large-modulus quadratic inverse theorem (Green and Tao, An inverse
theorem for the Gowers U^3(G) norm), separated from the symmetry and integration argument.
H1 is the cross-U^2 inverse step: if F correlates with the shifts of a second bounded function G along a dense set
of shifts, then F correlates with a character (Cauchy-Schwarz and the U^2 inverse theorem).
H2 is the remaining argument: given the Bogolyubov-Ruzsa lemma, local Bohr frequencies of the derivatives
f x * star (f (x+h)) give a localised bracket-quadratic phase Psi, a bounded G and a dense set T of shifts such that
f * star Psi correlates with every shift of G along T. main absorbs the character into the linear coefficient of Psi. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical

def H1 : Prop :=
 ∀ (n : ℕ+) (y : ℝ) (F G : ZMod n → ℂ) (S : Finset (ZMod n)), (∀ x, ‖F x‖ ≤ 1) → (∀ x, ‖G x‖ ≤ 1) →
 exp (-y)*n ≤ #S → (∀ h ∈ S, exp (-y) ≤ ‖𝔼 x, F x*star (G (x+h))‖) →
 ∃ θ : ℝ, exp (-(3*y)) ≤ ‖𝔼 x : ZMod n, F x*Complex.exp ((2*π*θ*x.val : ℝ)*Complex.I)‖

def H2 : Prop :=
 (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ+) (A : Finset (ZMod n)) (p : ℝ), 0 ≤ p → exp (-p)*n ≤ #A →
 ∃ (Γ : Finset (ZMod n)) (ρ : ℝ), let B (σ : ℝ) := Finset.univ.filter (fun x : ZMod n => ∀ r ∈ Γ, ‖1-AddChar.zmodAddEquiv r x‖ ≤ σ)
 let d : ℝ := 2*max (#Γ:ℝ) 1
 0 < ρ ∧ ρ ≤ 1 ∧ (#Γ:ℝ) ≤ 1+C*(p+1)^4 ∧ exp (-(C*(p+1))) ≤ ρ ∧ exp (-(C*(p+1)^5))*n ≤ #(B ρ) ∧ B ρ ⊆ (A+A)-(A+A) ∧
 ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1/(100*d) → (1-100*d*κ)*#(B ρ) ≤ #(B ((1-κ)*ρ)) ∧ (#(B ((1+κ)*ρ)):ℝ) ≤ (1+100*d*κ)*#(B ρ)) →
 ∃ K : ℕ, 2 ≤ K ∧ ∀ (n : ℕ+) (y : ℝ) (f : ZMod n → ℂ) (S : Finset (ZMod n)) (r : ℕ) (t c b : Fin r → ℝ) (a : ℝ) (u : ZMod n),
 2 ≤ y → exp ((y+K)^K) ≤ (n:ℝ) → (∀ x, ‖f x‖ ≤ 1) → exp (-y)*n ≤ #S → (r:ℝ) ≤ y →
 (∀ i, t i ∈ Ico 0 1 ∧ (∃ z : ℤ, (n:ℝ)*t i=z) ∧ |c i| ≤ exp y) →
 (∀ h ∈ S, let l i := (AddCircle.equivIco 1 (-(1/2)) ((((h.val:ℝ)-u.val)*t i-c i : ℝ) : UnitAddCircle)).val
 (∀ i, |l i| ≤ 1/16) ∧ exp (-y) ≤ ‖𝔼 x, f x*star (f (x+h))*star (AddCircle.toCircle
 ((x.val*(a+∑ i, l i*b i) : ℝ) : UnitAddCircle) : ℂ)‖) →
 ∃ (m : ℕ) (τ γ μ ν : Fin m → ℝ) (κ : Fin m → Fin m → ℝ) (α β : ℝ) (G : ZMod n → ℂ) (T : Finset (ZMod n)), (m:ℝ) ≤ (y+K)^K ∧
 (∀ x, ‖G x‖ ≤ 1) ∧ exp (-(y+K)^K)*n ≤ #T ∧ ∀ h ∈ T, exp (-(y+K)^K) ≤ ‖𝔼 x : ZMod n, f x*star ((((∏ i, max 0 (1-8*|τ i*x.val-γ i-round (τ i*x.val-γ i)|) : ℝ) : ℂ)*Complex.exp ((2*π*(α*x.val^2+β*x.val+∑ i, (μ i*x.val+ν i)*round (τ i*x.val-γ i)+∑ i, ∑ j, κ i j*round (τ i*x.val-γ i)*round (τ j*x.val-γ j)) : ℝ)*Complex.I)))*star (G (x+h))‖

theorem psi_norm_le (t r : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(t : ℂ)*Complex.exp ((r : ℝ)*Complex.I)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0]
  exact ht1

theorem psi_shift (z : ℂ) (t r s : ℝ) :
    z*star ((t : ℂ)*Complex.exp ((r : ℝ)*Complex.I))*Complex.exp ((s : ℝ)*Complex.I)
      = z*star ((t : ℂ)*Complex.exp (((r-s : ℝ) : ℂ)*Complex.I)) := by
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
  rw [mul_assoc, mul_assoc, ← Complex.exp_add]
  congr 3
  push_cast
  ring

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro fin rest bog
  obtain ⟨K, hK, hr⟩ := rest bog
  refine ⟨K+1, by omega, ?_⟩
  intro n y f S r t c b a u hy hn hf hS hry htc hcorr
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hB : (4 : ℝ) ≤ y+K := by linarith
  have hY0 : (0 : ℝ) ≤ (y+K)^K := by positivity
  have hle : (y+K)*(y+K)^K ≤ (y+(K+1 : ℕ))^(K+1) := by
    rw [← pow_succ']
    exact pow_le_pow_left₀ (by linarith) (by push_cast; linarith) _
  have h3 : 3*(y+K)^K ≤ (y+(K+1 : ℕ))^(K+1) := by nlinarith
  have h1 : (y+K)^K ≤ (y+(K+1 : ℕ))^(K+1) := by nlinarith
  obtain ⟨m, τ, γ, μ, ν, κ, α, β, G, T, hm, hG, hT, hc⟩ :=
    hr n y f S r t c b a u hy (le_trans (exp_le_exp.mpr h1) hn) hf hS hry htc hcorr
  have hF : ∀ x : ZMod n, ‖f x*star ((((∏ i, max 0 (1-8*|τ i*x.val-γ i-round (τ i*x.val-γ i)|) : ℝ) : ℂ)*Complex.exp ((2*π*(α*x.val^2+β*x.val+∑ i, (μ i*x.val+ν i)*round (τ i*x.val-γ i)+∑ i, ∑ j, κ i j*round (τ i*x.val-γ i)*round (τ j*x.val-γ j)) : ℝ)*Complex.I)))‖ ≤ 1 := by
    intro x
    rw [norm_mul, norm_star]
    refine mul_le_one₀ (hf x) (norm_nonneg _) (psi_norm_le _ _ ?_ ?_)
    · exact Finset.prod_nonneg fun i _ => le_max_left _ _
    · refine Finset.prod_le_one (fun i _ => le_max_left _ _) fun i _ => max_le zero_le_one ?_
      linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (abs_nonneg (τ i*x.val-γ i-round (τ i*x.val-γ i)))]
  obtain ⟨θ, hθ⟩ := fin n ((y+K)^K) _ G T hF hG hT hc
  refine ⟨m, τ, γ, μ, ν, κ, α, β-θ, le_trans hm h1, ?_⟩
  refine le_trans (exp_le_exp.mpr (by linarith)) (le_trans hθ (le_of_eq ?_))
  congr 1
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [psi_shift]
  congr 5
  push_cast
  ring
end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
