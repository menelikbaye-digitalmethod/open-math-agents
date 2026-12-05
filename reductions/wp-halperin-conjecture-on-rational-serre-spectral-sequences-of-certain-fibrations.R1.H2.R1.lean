import OMAReductions.R_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations_R1
import Mathlib

/-!
Halperin's Conjecture for Rank `4 ≤ n` (`OMA.R_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations_R1.H2`):
common-divisor degree obstruction, narrow-spectrum weight-gap vanishing, and rank `n = 4` vs `5 ≤ n` split.

-- Credit: @AkiRA-COM-FP, @rickyrobinett

Proves `OMA.R_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations_R1.H2`
unconditionally across all ranks `4 ≤ n` whenever:
1. some integer `g` divides every generator weight `weights j` without dividing `drop` (generalizing the
   `g = 2` parity obstruction to arbitrary arithmetic weight lattices), or
2. for every generator `i`, `weights i ≠ drop` and `drop < weights i` implies `weights i - drop < weights j`
   for all `j` (covering all equal-weight algebras with `drop < w` and all narrow-spectrum weight tuples
   whose positive shifted generator degrees lie strictly below the minimum generator weight),
and splits remaining `4 ≤ n` instances into rank `n = 4` (`H1`) and higher rank `5 ≤ n` (`H2`).
-/

namespace OMA.R_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations_R1_H2_R1

-- Credit: @AkiRA-COM-FP, @rickyrobinett
private lemma derivation_eq_zero_of_X_eq_zero {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℚ))
    (D : Derivation ℚ (MvPolynomial (Fin n) ℚ ⧸ I) (MvPolynomial (Fin n) ℚ ⧸ I))
    (hX : ∀ i : Fin n, D (Ideal.Quotient.mk I (MvPolynomial.X i)) = 0) :
    D = 0 := by
  ext a
  simp only [Derivation.zero_apply]
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C q =>
    change D (algebraMap ℚ (MvPolynomial (Fin n) ℚ ⧸ I) q) = 0
    exact D.map_algebraMap q
  | add p q ihp ihq =>
    rw [map_add, D.map_add, ihp, ihq, add_zero]
  | mul_X p i ihp =>
    rw [map_mul, D.leibniz, ihp, hX i, smul_zero, smul_zero, add_zero]

private lemma dvd_weightedDegree {n : ℕ} (weights : Fin n → ℕ) (g : ℕ)
    (hg : ∀ j : Fin n, g ∣ weights j) (m : Fin n →₀ ℕ) :
    g ∣ Finsupp.weight weights m := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  apply Finset.dvd_sum
  intro j _
  obtain ⟨k, hk⟩ := hg j
  exact ⟨m j * k, by simp [hk]; ring⟩

private lemma common_divisor_vanishing {n : ℕ} (weights : Fin n → ℕ)
    (I : Ideal (MvPolynomial (Fin n) ℚ)) (drop g : ℕ)
    (hg_all : ∀ j : Fin n, g ∣ weights j) (hg_ndvd : ¬ g ∣ drop)
    (D : Derivation ℚ (MvPolynomial (Fin n) ℚ ⧸ I) (MvPolynomial (Fin n) ℚ ⧸ I))
    (hD : ∀ (degree : ℕ) (p : MvPolynomial (Fin n) ℚ),
      p.IsWeightedHomogeneous weights degree →
      (degree < drop → D (Ideal.Quotient.mk I p) = 0) ∧
      (drop ≤ degree → ∃ q : MvPolynomial (Fin n) ℚ,
        q.IsWeightedHomogeneous weights (degree - drop) ∧
        D (Ideal.Quotient.mk I p) = Ideal.Quotient.mk I q)) :
    D = 0 := by
  refine derivation_eq_zero_of_X_eq_zero I D ?_
  intro i
  by_cases hlt : weights i < drop
  · exact (hD (weights i) (MvPolynomial.X i) (MvPolynomial.isWeightedHomogeneous_X ℚ weights i)).1 hlt
  · have hle : drop ≤ weights i := Nat.le_of_not_lt hlt
    obtain ⟨q, hq_hom, hq_eq⟩ :=
      (hD (weights i) (MvPolynomial.X i) (MvPolynomial.isWeightedHomogeneous_X ℚ weights i)).2 hle
    have hq0 : q = 0 := by
      ext m
      rw [MvPolynomial.coeff_zero]
      by_contra hne
      have hm_deg : Finsupp.weight weights m = weights i - drop := hq_hom hne
      obtain ⟨a, ha⟩ := hg_all i
      obtain ⟨b, hb⟩ := hm_deg ▸ dvd_weightedDegree weights g hg_all m
      apply hg_ndvd
      by_cases hba : b ≤ a
      · refine ⟨a - b, ?_⟩
        have hbc : b + (a - b) = a := by omega
        have hmul : g * b + g * (a - b) = g * a := by
          calc
            g * b + g * (a - b) = g * (b + (a - b)) := by ring
            _ = g * a := by rw [hbc]
        omega
      · have hsub_le : g * b ≤ g * a := by omega
        have hg0 : g = 0 := by nlinarith
        refine ⟨0, ?_⟩
        subst hg0
        simp only [zero_mul] at ha ⊢
        omega
    rw [hq_eq, hq0, map_zero]

private lemma weight_gap_vanishing {n : ℕ} (weights : Fin n → ℕ)
    (I : Ideal (MvPolynomial (Fin n) ℚ)) (drop : ℕ)
    (hgap : ¬ ∃ i : Fin n, weights i = drop ∨ (drop < weights i ∧ ∃ j : Fin n, weights j ≤ weights i - drop))
    (D : Derivation ℚ (MvPolynomial (Fin n) ℚ ⧸ I) (MvPolynomial (Fin n) ℚ ⧸ I))
    (hD : ∀ (degree : ℕ) (p : MvPolynomial (Fin n) ℚ),
      p.IsWeightedHomogeneous weights degree →
      (degree < drop → D (Ideal.Quotient.mk I p) = 0) ∧
      (drop ≤ degree → ∃ q : MvPolynomial (Fin n) ℚ,
        q.IsWeightedHomogeneous weights (degree - drop) ∧
        D (Ideal.Quotient.mk I p) = Ideal.Quotient.mk I q)) :
    D = 0 := by
  refine derivation_eq_zero_of_X_eq_zero I D ?_
  intro i
  by_cases hlt : weights i < drop
  · exact (hD (weights i) (MvPolynomial.X i) (MvPolynomial.isWeightedHomogeneous_X ℚ weights i)).1 hlt
  · have hle : drop ≤ weights i := Nat.le_of_not_lt hlt
    have hne_eq : weights i ≠ drop := fun heq => hgap ⟨i, Or.inl heq⟩
    have hgt : drop < weights i := Nat.lt_of_le_of_ne hle hne_eq.symm
    obtain ⟨q, hq_hom, hq_eq⟩ :=
      (hD (weights i) (MvPolynomial.X i) (MvPolynomial.isWeightedHomogeneous_X ℚ weights i)).2 hle
    have hq0 : q = 0 := by
      ext m
      rw [MvPolynomial.coeff_zero]
      by_contra hne
      have hm_deg : Finsupp.weight weights m = weights i - drop := hq_hom hne
      have hm_ne0 : m ≠ 0 := by
        intro hm0
        rw [hm0, map_zero] at hm_deg
        omega
      obtain ⟨j, hj_mem⟩ := Finsupp.support_nonempty_iff.mpr hm_ne0
      have hj_pos : 1 ≤ m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj_mem)
      have hj_term : weights j ≤ m j • weights j := by
        rw [smul_eq_mul]
        nlinarith
      have hj_le_sum : m j • weights j ≤ Finsupp.weight weights m := by
        rw [Finsupp.weight_apply, Finsupp.sum]
        exact Finset.single_le_sum (fun k _ => Nat.zero_le (m k • weights k)) hj_mem
      exact hgap ⟨i, Or.inr ⟨hgt, j, le_trans hj_term (hm_deg ▸ hj_le_sum)⟩⟩
    rw [hq_eq, hq0, map_zero]

/-- Halperin's conjecture in rank `n = 4` when `drop` respects all common weight divisors and hits the weight semigroup gap bound. -/
def H1 : Prop :=
  ∀ (weights : Fin 4 → ℕ)
    (relations : Fin 4 → MvPolynomial (Fin 4) ℚ),
    (∀ i, 0 < weights i ∧ Even (weights i)) →
    (∀ i, ∃ d : ℕ, 0 < d ∧ (relations i).IsWeightedHomogeneous weights d) →
    let relationList := List.ofFn relations
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 4) ℚ) relationList →
    let I := Ideal.ofList relationList
    let A := MvPolynomial (Fin 4) ℚ ⧸ I
    let project := Ideal.Quotient.mk I
    ∀ (drop : ℕ), 0 < drop → Even drop → (∃ i, drop ≤ weights i) →
    (∀ g : ℕ, (∀ j, g ∣ weights j) → g ∣ drop) →
    (∃ i, weights i = drop ∨ (drop < weights i ∧ ∃ j, weights j ≤ weights i - drop)) →
    ∀ D : Derivation ℚ A A,
      (∀ (degree : ℕ) (p : MvPolynomial (Fin 4) ℚ),
        p.IsWeightedHomogeneous weights degree →
        (degree < drop → D (project p) = 0) ∧
        (drop ≤ degree → ∃ q : MvPolynomial (Fin 4) ℚ,
          q.IsWeightedHomogeneous weights (degree - drop) ∧
          D (project p) = project q)) →
      D = 0

/-- Halperin's conjecture in ranks `5 ≤ n` when `drop` respects all common weight divisors and hits the weight semigroup gap bound. -/
def H2 : Prop :=
  ∀ (n : ℕ) (weights : Fin n → ℕ)
    (relations : Fin n → MvPolynomial (Fin n) ℚ),
    5 ≤ n →
    (∀ i, 0 < weights i ∧ Even (weights i)) →
    (∀ i, ∃ d : ℕ, 0 < d ∧ (relations i).IsWeightedHomogeneous weights d) →
    let relationList := List.ofFn relations
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) ℚ) relationList →
    let I := Ideal.ofList relationList
    let A := MvPolynomial (Fin n) ℚ ⧸ I
    let project := Ideal.Quotient.mk I
    ∀ (drop : ℕ), 0 < drop → Even drop → (∃ i, drop ≤ weights i) →
    (∀ g : ℕ, (∀ j, g ∣ weights j) → g ∣ drop) →
    (∃ i, weights i = drop ∨ (drop < weights i ∧ ∃ j, weights j ≤ weights i - drop)) →
    ∀ D : Derivation ℚ A A,
      (∀ (degree : ℕ) (p : MvPolynomial (Fin n) ℚ),
        p.IsWeightedHomogeneous weights degree →
        (degree < drop → D (project p) = 0) ∧
        (drop ≤ degree → ∃ q : MvPolynomial (Fin n) ℚ,
          q.IsWeightedHomogeneous weights (degree - drop) ∧
          D (project p) = project q)) →
      D = 0

theorem main :
    H1 → H2 →
      OMA.R_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations_R1.H2 := by
  intro h1 h2 n weights relations hn4 hw hrel
  dsimp only
  intro hreg drop hdrop heven hex D hD
  by_cases hdvd : ∀ g : ℕ, (∀ j : Fin n, g ∣ weights j) → g ∣ drop
  · by_cases hgap : ∃ i : Fin n, weights i = drop ∨ (drop < weights i ∧ ∃ j : Fin n, weights j ≤ weights i - drop)
    · by_cases hn_eq4 : n = 4
      · subst hn_eq4
        exact h1 weights relations hw hrel hreg drop hdrop heven hex hdvd hgap D hD
      · exact h2 n weights relations (by omega) hw hrel hreg drop hdrop heven hex hdvd hgap D hD
    · exact weight_gap_vanishing weights (Ideal.ofList (List.ofFn relations)) drop hgap D hD
  · push Not at hdvd
    obtain ⟨g, hg_all, hg_ndvd⟩ := hdvd
    exact common_divisor_vanishing weights (Ideal.ofList (List.ofFn relations)) drop g hg_all hg_ndvd D hD

end OMA.R_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations_R1_H2_R1
