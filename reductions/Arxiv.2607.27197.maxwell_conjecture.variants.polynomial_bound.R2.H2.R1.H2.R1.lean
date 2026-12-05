import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1

/-!
A maximum integral sample of a fixed sign pattern attains a least
conditioning threshold. If that threshold fits the polynomial cap, use
the maximum itself. This leaves a transfer only for maxima with least
threshold strictly above the cap.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1
open Arxiv.«2607.27197»

private lemma raise_margin {n L M : ℕ} (hLM : L ≤ M)
    (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3))
    (T : Finset (EuclideanSpace ℝ (Fin 3)))
    (h : ∀ x ∈ T, ∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin n),
      (∑ i, |q i| / dist x (a i)^2) * ‖v‖ ≤ (2 : ℝ)^L * dist x (a j) *
        ‖fderiv ℝ (fun y => ∑ i, q i • ((‖y - a i‖^3)⁻¹ • (y - a i))) x v‖) :
    ∀ x ∈ T, ∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin n),
      (∑ i, |q i| / ‖x - a i‖^2) * ‖v‖ ≤ (2 : ℝ)^M * ‖x - a j‖ *
        ‖fderiv ℝ (fun y => ∑ i, (q i / ‖y - a i‖^3) • (y - a i)) x v‖ := by
  intro x hx v j
  simpa only [dist_eq_norm, smul_smul, div_eq_mul_inv] using
    (h x hx v j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) hLM)
        dist_nonneg) (norm_nonneg _))

/-- Integral maxima attain a least threshold and dominate the real sample. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    let E := EuclideanSpace ℝ (Fin 3)
    let W := (Fin n → ℝ) × (Fin n → E) × Finset E
    let valid (w : W) := Function.Injective w.2.1 ∧ (∀ j, w.1 j ≠ 0) ∧
      ∀ x ∈ w.2.2, x ∈ nondegenerateEquilibria w.1 w.2.1
    let integral (w : W) := ∃ (p : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ),
      w.1 = (fun j => (p j : ℝ)) ∧ w.2.1 = (fun j => WithLp.toLp 2 (fun k => (b j k : ℝ)))
    let sign (w : W) := fun j => decide (0 < w.1 j)
    let maximum (σ : Fin n → Bool) (w : W) := valid w ∧ integral w ∧ sign w = σ ∧
      ∀ z : W, valid z → integral z → sign z = σ → z.2.2.card ≤ w.2.2.card
    let good (L : ℕ) (w : W) := ∀ x ∈ w.2.2, ∀ (v : E) (j : Fin n),
      (∑ i, |w.1 i| / dist x (w.2.1 i)^2) * ‖v‖ ≤
        (2 : ℝ)^L * dist x (w.2.1 j) *
          ‖fderiv ℝ (fun y => ∑ i, w.1 i • ((‖y - w.2.1 i‖^3)⁻¹ • (y - w.2.1 i))) x v‖
    let thresholds (σ : Fin n → Bool) : Set ℕ := {L | ∃ z : W, maximum σ z ∧ good L z}
    ∀ w : W, valid w → ∃ (L : ℕ) (z : W),
      IsLeast (thresholds (sign w)) L ∧ maximum (sign w) z ∧ good L z ∧ w.2.2.card ≤ z.2.2.card

/-- Transfer is only needed in the regime above the polynomial cap. -/
def H2 : Prop :=
  ∃ B d : ℕ, ∀ n : ℕ, 0 < n →
    let E := EuclideanSpace ℝ (Fin 3)
    let W := (Fin n → ℝ) × (Fin n → E) × Finset E
    let valid (w : W) := Function.Injective w.2.1 ∧ (∀ j, w.1 j ≠ 0) ∧
      ∀ x ∈ w.2.2, x ∈ nondegenerateEquilibria w.1 w.2.1
    let integral (w : W) := ∃ (p : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ),
      w.1 = (fun j => (p j : ℝ)) ∧ w.2.1 = (fun j => WithLp.toLp 2 (fun k => (b j k : ℝ)))
    let sign (w : W) := fun j => decide (0 < w.1 j)
    let maximum (σ : Fin n → Bool) (w : W) := valid w ∧ integral w ∧ sign w = σ ∧
      ∀ z : W, valid z → integral z → sign z = σ → z.2.2.card ≤ w.2.2.card
    let good (L : ℕ) (w : W) := ∀ x ∈ w.2.2, ∀ (v : E) (j : Fin n),
      (∑ i, |w.1 i| / dist x (w.2.1 i)^2) * ‖v‖ ≤
        (2 : ℝ)^L * dist x (w.2.1 j) *
          ‖fderiv ℝ (fun y => ∑ i, w.1 i • ((‖y - w.2.1 i‖^3)⁻¹ • (y - w.2.1 i))) x v‖
    let thresholds (σ : Fin n → Bool) : Set ℕ := {L | ∃ z : W, maximum σ z ∧ good L z}
    ∀ (σ : Fin n → Bool) (L : ℕ) (w : W),
      IsLeast (thresholds σ) L → maximum σ w → good L w → B*n^d < L →
      ∃ z : W, Function.Injective z.2.1 ∧ (∀ j, z.1 j ≠ 0) ∧
        (∀ x ∈ z.2.2, x ∈ equilibria z.1 z.2.1) ∧
        good (B*n^d) z ∧ w.2.2.card ≤ (B*n^d)*z.2.2.card

theorem main : H1 → H2 → OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1.H2 := by
  rintro h1 ⟨B, d, h2⟩
  refine ⟨B + 1, d, ?_⟩
  intro n hn p b hb hp hm _hspan k hk
  obtain ⟨s, hsubset, hcard⟩ := Set.exists_subset_encard_eq hk
  let hfin := Set.finite_of_encard_eq_coe hcard
  have hw : ∀ x ∈ hfin.toFinset, x ∈ nondegenerateEquilibria p b := by
    intro x hx
    have he := hsubset (hfin.mem_toFinset.mp hx)
    exact ⟨he, hm x he⟩
  have hsize : hfin.toFinset.card = k := by
    exact_mod_cast hfin.encard_eq_coe_toFinset_card.symm.trans hcard
  obtain ⟨L, z, hleast, hz, hgood, hdom⟩ := h1 n hn (p,b,hfin.toFinset) ⟨hb,hp,hw⟩
  have hkz : k ≤ z.2.2.card := hsize ▸ hdom
  have hcap : B * n ^ d ≤ (B + 1) * n ^ d :=
    Nat.mul_le_mul_right _ (Nat.le_succ B)
  have hpos : 0 < (B + 1) * n ^ d := Nat.mul_pos (Nat.succ_pos _) (pow_pos hn _)
  by_cases hsmall : L ≤ B * n ^ d
  · refine ⟨z.1, z.2.1, z.2.2, hz.1.1, hz.1.2.1, fun x hx => (hz.1.2.2 x hx).1,
      raise_margin (hsmall.trans hcap) _ _ _ hgood, ?_⟩
    exact hkz.trans (Nat.le_mul_of_pos_left _ hpos)
  · obtain ⟨v, hva, hvq, hvT, hvgood, hvsize⟩ :=
      h2 n hn (fun j => decide (0 < p j)) L z hleast hz hgood (lt_of_not_ge hsmall)
    exact ⟨v.1, v.2.1, v.2.2, hva, hvq, hvT, raise_margin hcap _ _ _ hvgood,
      hkz.trans (hvsize.trans (Nat.mul_le_mul_right _ hcap))⟩

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1
