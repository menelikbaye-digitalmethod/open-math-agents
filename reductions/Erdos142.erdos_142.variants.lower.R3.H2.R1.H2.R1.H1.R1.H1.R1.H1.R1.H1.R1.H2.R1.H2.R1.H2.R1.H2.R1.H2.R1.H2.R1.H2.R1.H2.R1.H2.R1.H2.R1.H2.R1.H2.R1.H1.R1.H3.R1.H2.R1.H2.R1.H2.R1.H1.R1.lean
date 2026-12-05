import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! The analytic step of the classical route to the large-modulus quadratic inverse theorem (Green and Tao, An inverse
theorem for the Gowers U^3(G) norm), split at the one published theorem it needs with polynomial rank loss.
H1 is the Bogolyubov-Ruzsa lemma with quasi-polynomial bounds in a cyclic group (Sanders, On the Bogolyubov-Ruzsa
lemma, via Croot-Sisask almost periodicity and Chang's spectral lemma): a set A of density exp(-p) in ZMod n has
2A-2A containing a Bohr set of rank at most 1 + C (p+1)^4 and radius at least exp(-C (p+1)), which is moreover large
and regular. In openai/math (Apache-2.0), revision 3344da59991e, this is exists_quartic_bogolyubov_with_volume in
lean/OAI/Combinatorics/Progressions/Estimates/LocalizedSiftingAlmostPeriods.lean. H2 is the remaining argument:
given that lemma, local Bohr frequencies of the derivatives f x * star (f (x+h)) give a correlation of f with a
localised bracket-quadratic phase (symmetry of the frequency map on the Bohr set found inside 2D-2D, then integration). -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical

def H1 : Prop :=
 ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ+) (A : Finset (ZMod n)) (p : ℝ), 0 ≤ p → exp (-p)*n ≤ #A →
 ∃ (Γ : Finset (ZMod n)) (ρ : ℝ), let B (σ : ℝ) := Finset.univ.filter (fun x : ZMod n => ∀ r ∈ Γ, ‖1-AddChar.zmodAddEquiv r x‖ ≤ σ)
 let d : ℝ := 2*max (#Γ:ℝ) 1
 0 < ρ ∧ ρ ≤ 1 ∧ (#Γ:ℝ) ≤ 1+C*(p+1)^4 ∧ exp (-(C*(p+1))) ≤ ρ ∧ exp (-(C*(p+1)^5))*n ≤ #(B ρ) ∧ B ρ ⊆ (A+A)-(A+A) ∧
 ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1/(100*d) → (1-100*d*κ)*#(B ρ) ≤ #(B ((1-κ)*ρ)) ∧ (#(B ((1+κ)*ρ)):ℝ) ≤ (1+100*d*κ)*#(B ρ)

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
 ∃ (m : ℕ) (τ γ μ ν : Fin m → ℝ) (κ : Fin m → Fin m → ℝ) (α β : ℝ), (m:ℝ) ≤ (y+K)^K ∧
 exp (-(y+K)^K) ≤ ‖𝔼 x : ZMod n, f x*star (((∏ i, max 0 (1-8*|τ i*x.val-γ i-round (τ i*x.val-γ i)|) : ℝ) : ℂ)*Complex.exp ((2*π*(α*x.val^2+β*x.val+∑ i, (μ i*x.val+ν i)*round (τ i*x.val-γ i)+∑ i, ∑ j, κ i j*round (τ i*x.val-γ i)*round (τ j*x.val-γ j)) : ℝ)*Complex.I))‖

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro bog rest
  exact rest bog
end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
