import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H2_R2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.UniqueFactorization

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R4.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H1.R4.H2.R2
-- Credit: @remik354

namespace OMA.Proof_Erdos101_R1_H1_R1_H1_R4_H2_R2_H1

open EuclideanGeometry MvPolynomial Finset
open scoped Classical BigOperators Matrix

private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private lemma vertical_card_le_four {S : Finset ℝ²}
    (hnc : NonCollinearFor 5 (S : Set ℝ²)) (c : ℝ) :
    (S.filter (fun p => p 0 = c)).card ≤ 4 := by
  by_contra hgt
  have h5 : 5 ≤ (S.filter (fun p => p 0 = c)).card := by omega
  obtain ⟨U, hUsub, hUcard⟩ := exists_subset_card_eq h5
  have hUS : (U : Set ℝ²) ⊆ (S : Set ℝ²) := fun p hp => (mem_filter.mp (hUsub hp)).1
  have hcol : Collinear ℝ (U : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨WithLp.toLp 2 ![c, 0], WithLp.toLp 2 ![0, 1], fun p hp => ?_⟩
    have hp0 : p 0 = c := (mem_filter.mp (hUsub hp)).2
    refine ⟨p 1, ?_⟩
    ext i
    fin_cases i
    · simp [hp0]
    · simp
  exact hnc (U : Set ℝ²) hUS U.finite_toSet (by rw [Set.ncard_coe_finset, hUcard]) hcol

private lemma deg_eq_add (s : Fin 2 →₀ ℕ) : s.sum (fun _ e => e) = s 0 + s 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private lemma totalDegree_mul_eq {f g : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).totalDegree = f.totalDegree + g.totalDegree := by
  apply le_antisymm (MvPolynomial.totalDegree_mul f g)
  have hfne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  have hgne : g.support.Nonempty := MvPolynomial.support_nonempty.mpr hg
  let key : (Fin 2 →₀ ℕ) → ℕ × ℕ := fun s => (s 0 + s 1, s 0)
  have hmax : ∀ {A : Finset (Fin 2 →₀ ℕ)}, A.Nonempty →
      ∃ m ∈ A, ∀ s ∈ A, s 0 + s 1 ≤ m 0 + m 1 ∧ (s 0 + s 1 = m 0 + m 1 → s 0 ≤ m 0) := by
    intro A hA
    obtain ⟨m, hmA, hm⟩ := A.exists_max_image (fun s => (s 0 + s 1) * (A.sup (fun t => t 0) + 1) + s 0) hA
    refine ⟨m, hmA, fun s hs => ?_⟩
    have hle := hm s hs
    have hs0 : s 0 ≤ A.sup (fun t => t 0) := Finset.le_sup (f := fun t => t 0) hs
    have hm0 : m 0 ≤ A.sup (fun t => t 0) := Finset.le_sup (f := fun t => t 0) hmA
    set M := A.sup (fun t => t 0) + 1
    constructor
    · by_contra hgt
      have h1 : (m 0 + m 1 + 1) * M ≤ (s 0 + s 1) * M := Nat.mul_le_mul_right M (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    · intro heq
      rw [heq] at hle
      omega
  obtain ⟨mf, hmf, hmf_max⟩ := hmax hfne
  obtain ⟨mg, hmg, hmg_max⟩ := hmax hgne
  have hmf_deg : mf 0 + mf 1 = f.totalDegree := by
    apply le_antisymm
    · rw [← deg_eq_add]
      exact MvPolynomial.le_totalDegree hmf
    · rw [MvPolynomial.totalDegree]
      apply Finset.sup_le
      intro s hs
      rw [deg_eq_add]
      exact (hmf_max s hs).1
  have hmg_deg : mg 0 + mg 1 = g.totalDegree := by
    apply le_antisymm
    · rw [← deg_eq_add]
      exact MvPolynomial.le_totalDegree hmg
    · rw [MvPolynomial.totalDegree]
      apply Finset.sup_le
      intro s hs
      rw [deg_eq_add]
      exact (hmg_max s hs).1
  have hcoeff : MvPolynomial.coeff (mf + mg) (f * g) =
      MvPolynomial.coeff mf f * MvPolynomial.coeff mg g := by
    rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (mf, mg)]
    · intro x hx hne
      by_cases hx1 : x.1 ∈ f.support
      · by_cases hx2 : x.2 ∈ g.support
        · exfalso
          have hsum : x.1 + x.2 = mf + mg := by simpa using hx
          have h0 : x.1 0 + x.2 0 = mf 0 + mg 0 := by
            have := congrArg (fun u : Fin 2 →₀ ℕ => u 0) hsum
            simpa using this
          have h1 : x.1 1 + x.2 1 = mf 1 + mg 1 := by
            have := congrArg (fun u : Fin 2 →₀ ℕ => u 1) hsum
            simpa using this
          have hf1 := (hmf_max x.1 hx1).1
          have hg1 := (hmg_max x.2 hx2).1
          have hfeq : x.1 0 + x.1 1 = mf 0 + mf 1 := by omega
          have hgeq : x.2 0 + x.2 1 = mg 0 + mg 1 := by omega
          have hf2 := (hmf_max x.1 hx1).2 hfeq
          have hg2 := (hmg_max x.2 hx2).2 hgeq
          have hx10 : x.1 0 = mf 0 := by omega
          have hx11 : x.1 1 = mf 1 := by omega
          have hx20 : x.2 0 = mg 0 := by omega
          have hx21 : x.2 1 = mg 1 := by omega
          apply hne
          apply Prod.ext <;> (ext i; fin_cases i <;> assumption)
        · rw [MvPolynomial.notMem_support_iff.mp hx2, mul_zero]
      · rw [MvPolynomial.notMem_support_iff.mp hx1, zero_mul]
    · intro hnot
      exact False.elim (hnot (by simp))
  have hmem : mf + mg ∈ (f * g).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hmf) (MvPolynomial.mem_support_iff.mp hmg)
  have hle := MvPolynomial.le_totalDegree hmem
  rw [deg_eq_add] at hle
  simp only [Finsupp.coe_add, Pi.add_apply] at hle
  omega

private lemma isUnit_iff_deg_zero {f : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0) :
    IsUnit f ↔ f.totalDegree = 0 := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    have hv : v ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at huv
      exact one_ne_zero huv.symm
    have hdeg := totalDegree_mul_eq hf hv
    rw [huv, MvPolynomial.totalDegree_one] at hdeg
    omega
  · intro h0
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0]
    have hc : MvPolynomial.coeff 0 f ≠ 0 := by
      intro hz
      apply hf
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0, hz, map_zero]
    exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C

private lemma factor_into_irreducibles :
    ∀ n : ℕ, ∀ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 → G.totalDegree ≤ n →
      ∃ L : List (MvPolynomial (Fin 2) ℝ), L.length ≤ G.totalDegree ∧
        (∀ D ∈ L, Irreducible D ∧ D ∣ G ∧ 1 ≤ D.totalDegree ∧ D.totalDegree ≤ G.totalDegree) ∧
        (∀ q : Fin 2 → ℝ, eval q G = 0 → ∃ D ∈ L, eval q D = 0) := by
  intro n
  induction n with
  | zero =>
    intro G hG hdeg
    have h0 : G.totalDegree = 0 := by omega
    refine ⟨[], by simp, by simp, fun q hq => ?_⟩
    exfalso
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0, MvPolynomial.eval_C] at hq
    apply hG
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0, hq, map_zero]
  | succ n ih =>
    intro G hG hdeg
    by_cases h0 : G.totalDegree = 0
    · exact ih G hG (by omega)
    by_cases hirr : Irreducible G
    · exact ⟨[G], by simp; omega, by simp [hirr]; omega, fun q hq => ⟨G, by simp, hq⟩⟩
    · have hnu : ¬ IsUnit G := by rw [isUnit_iff_deg_zero hG]; exact h0
      have hred : ∃ A B : MvPolynomial (Fin 2) ℝ, G = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
        by_contra hno
        apply hirr
        refine ⟨hnu, fun A B hAB => ?_⟩
        by_contra hboth
        push Not at hboth
        exact hno ⟨A, B, hAB, hboth.1, hboth.2⟩
      obtain ⟨A, B, rfl, hA_nu, hB_nu⟩ := hred
      have hA : A ≠ 0 := left_ne_zero_of_mul hG
      have hB : B ≠ 0 := right_ne_zero_of_mul hG
      have hA_pos : 1 ≤ A.totalDegree := by
        have := (isUnit_iff_deg_zero hA).not.mp hA_nu
        omega
      have hB_pos : 1 ≤ B.totalDegree := by
        have := (isUnit_iff_deg_zero hB).not.mp hB_nu
        omega
      have hmul_deg := totalDegree_mul_eq hA hB
      obtain ⟨LA, hLA_len, hLA_prop, hLA_eval⟩ := ih A hA (by omega)
      obtain ⟨LB, hLB_len, hLB_prop, hLB_eval⟩ := ih B hB (by omega)
      refine ⟨LA ++ LB, ?_, ?_, ?_⟩
      · rw [List.length_append, hmul_deg]
        omega
      · intro D hD
        rcases List.mem_append.mp hD with hDA | hDB
        · obtain ⟨hi, hd, h1, h2⟩ := hLA_prop D hDA
          exact ⟨hi, dvd_mul_of_dvd_left hd B, h1, by omega⟩
        · obtain ⟨hi, hd, h1, h2⟩ := hLB_prop D hDB
          exact ⟨hi, dvd_mul_of_dvd_right hd A, h1, by omega⟩
      · intro q hq
        rw [map_mul, mul_eq_zero] at hq
        rcases hq with hqA | hqB
        · obtain ⟨D, hD, hqD⟩ := hLA_eval q hqA
          exact ⟨D, List.mem_append_left LB hD, hqD⟩
        · obtain ⟨D, hD, hqD⟩ := hLB_eval q hqB
          exact ⟨D, List.mem_append_right LA hD, hqD⟩

private lemma linear_zeros_le_four {S : Finset ℝ²} (hnc : NonCollinearFor 5 (S : Set ℝ²))
    {D : MvPolynomial (Fin 2) ℝ} (hD : D ≠ 0) (hdeg : D.totalDegree = 1) :
    (S.filter (fun p => eval (fun i => p i) D = 0)).card ≤ 4 := by
  let a := MvPolynomial.coeff (Finsupp.single 0 1) D
  let b := MvPolynomial.coeff (Finsupp.single 1 1) D
  let c := MvPolynomial.coeff 0 D
  have heval : ∀ p : ℝ², eval (fun i => p i) D = a * p 0 + b * p 1 + c := by
    intro p
    rw [MvPolynomial.eval_eq']
    let T : Finset (Fin 2 →₀ ℕ) := {0, Finsupp.single 0 1, Finsupp.single 1 1}
    have hsub : D.support ⊆ T := by
      intro s hs
      have hle : s 0 + s 1 ≤ 1 := by
        rw [← deg_eq_add]
        exact (MvPolynomial.le_totalDegree hs).trans (le_of_eq hdeg)
      have hcases : s = 0 ∨ s = Finsupp.single 0 1 ∨ s = Finsupp.single 1 1 := by
        have h01 : (s 0 = 0 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 0) ∨ (s 0 = 0 ∧ s 1 = 1) := by omega
        rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
        · left; ext i; fin_cases i <;> simp [h0, h1]
        · right; left; ext i; fin_cases i <;> simp [h0, h1]
        · right; right; ext i; fin_cases i <;> simp [h0, h1]
      simp only [T, mem_insert, mem_singleton]
      exact hcases
    rw [Finset.sum_subset hsub (fun s _ hs => by rw [MvPolynomial.notMem_support_iff.mp hs, zero_mul])]
    have h01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro h; have := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h; simp at this
    have h02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
      intro h; have := congrArg (fun u : Fin 2 →₀ ℕ => u 1) h; simp at this
    have h12 : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single 1 1 := by
      intro h; have := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h; simp at this
    simp only [T, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02, h12,
      or_self, not_false_eq_true, Finset.sum_singleton]
    simp only [Fin.prod_univ_two, Finsupp.coe_zero, Pi.zero_apply, pow_zero, mul_one,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), pow_one, one_mul]
    dsimp [a, b, c]
    ring
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    have hle0 : D.totalDegree ≤ 0 := by
      rw [MvPolynomial.totalDegree]
      apply Finset.sup_le
      intro s hs
      rw [deg_eq_add]
      have hle : s 0 + s 1 ≤ 1 := by
        rw [← deg_eq_add]
        exact (MvPolynomial.le_totalDegree hs).trans (le_of_eq hdeg)
      by_contra hpos
      have hcases : (s 0 = 1 ∧ s 1 = 0) ∨ (s 0 = 0 ∧ s 1 = 1) := by omega
      rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have hs_eq : s = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [h0, h1]
        rw [hs_eq] at hs
        exact MvPolynomial.mem_support_iff.mp hs h.1
      · have hs_eq : s = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [h0, h1]
        rw [hs_eq] at hs
        exact MvPolynomial.mem_support_iff.mp hs h.2
    omega
  by_contra hgt
  have h5 : 5 ≤ (S.filter (fun p => eval (fun i => p i) D = 0)).card := by omega
  obtain ⟨U, hUsub, hUcard⟩ := exists_subset_card_eq h5
  have hUne : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨p0, hp0⟩ := hUne
  have hp0_eq : a * p0 0 + b * p0 1 + c = 0 := by
    rw [← heval p0]
    exact (mem_filter.mp (hUsub hp0)).2
  have hcol : Collinear ℝ (U : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p0, WithLp.toLp 2 ![-b, a], fun p hp => ?_⟩
    have hp_eq : a * p 0 + b * p 1 + c = 0 := by
      rw [← heval p]
      exact (mem_filter.mp (hUsub hp)).2
    rcases hab with ha | hb
    · refine ⟨(p 1 - p0 1) / a, ?_⟩
      ext i
      fin_cases i
      · simp
        apply mul_left_cancel₀ ha
        field_simp
        linarith
      · simp
        field_simp
        ring
    · refine ⟨-(p 0 - p0 0) / b, ?_⟩
      ext i
      fin_cases i
      · simp
        field_simp
        ring
      · simp
        apply mul_left_cancel₀ hb
        field_simp
        linarith
  have hUS : (U : Set ℝ²) ⊆ (S : Set ℝ²) := fun p hp => (mem_filter.mp (hUsub hp)).1
  exact hnc (U : Set ℝ²) hUS U.finite_toSet (by rw [Set.ncard_coe_finset, hUcard]) hcol

-- Isomorphism MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] Polynomial (Polynomial ℝ)
private noncomputable def toPoly : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial (Polynomial ℝ) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]

private noncomputable def ofPoly : Polynomial (Polynomial ℝ) →+* MvPolynomial (Fin 2) ℝ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private lemma toPoly_X0 : toPoly (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  simp [toPoly]

private lemma toPoly_X1 : toPoly (MvPolynomial.X 1) = Polynomial.X := by
  simp [toPoly]

private lemma ofPoly_toPoly (f : MvPolynomial (Fin 2) ℝ) : ofPoly (toPoly f) = f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [toPoly, ofPoly]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    fin_cases i
    · simp [toPoly_X0, ofPoly]
    · simp [toPoly_X1, ofPoly]

private lemma toPoly_ofPoly_C (a : Polynomial ℝ) : toPoly (ofPoly (Polynomial.C a)) = Polynomial.C a := by
  induction a using Polynomial.induction_on with
  | C r => simp [toPoly, ofPoly]
  | add u v hu hv =>
    rw [Polynomial.C_add, map_add, map_add, hu, hv]
  | monomial n r _ =>
    rw [Polynomial.C_mul, Polynomial.C_pow, map_mul, map_mul, map_pow, map_pow]
    simp [toPoly, ofPoly]

private lemma toPoly_ofPoly (P : Polynomial (Polynomial ℝ)) : toPoly (ofPoly P) = P := by
  induction P using Polynomial.induction_on with
  | C a => exact toPoly_ofPoly_C a
  | add u v hu hv =>
    rw [map_add, map_add, hu, hv]
  | monomial n a _ =>
    rw [map_mul, map_mul, map_pow, map_pow, toPoly_ofPoly_C]
    simp [toPoly, ofPoly]

private lemma toPoly_eval (f : MvPolynomial (Fin 2) ℝ) (q : ℝ²) :
    ((toPoly f).map (Polynomial.evalRingHom (q 0))).eval (q 1) = eval (fun i => q i) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [toPoly]
  | add p r hp hr =>
    rw [map_add, Polynomial.map_add, Polynomial.eval_add, map_add, hp, hr]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, hp]
    fin_cases i <;> simp [toPoly_X0, toPoly_X1]

private lemma toPoly_pderiv1 (f : MvPolynomial (Fin 2) ℝ) :
    toPoly (pderiv 1 f) = (toPoly f).derivative := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [toPoly]
  | add p r hp hr =>
    rw [map_add, map_add, map_add, Polynomial.derivative_add, hp, hr]
  | mul_X p i hp =>
    fin_cases i
    · simp [Derivation.leibniz, map_add, map_mul, toPoly_X0, pderiv_X, hp, mul_comm]
    · simp [Derivation.leibniz, map_add, map_mul, toPoly_X1, pderiv_X, hp, mul_comm, add_comm]

private lemma toPoly_eq_sum (f : MvPolynomial (Fin 2) ℝ) :
    toPoly f = ∑ s ∈ f.support,
      Polynomial.C (Polynomial.C (MvPolynomial.coeff s f) * Polynomial.X ^ (s 0)) *
        Polynomial.X ^ (s 1) := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [MvPolynomial.monomial_eq, map_mul]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp only [map_mul, map_pow, toPoly_X0, toPoly_X1, Polynomial.C_mul, Polynomial.C_pow]
  have hC : toPoly (MvPolynomial.C (MvPolynomial.coeff s f)) =
      Polynomial.C (Polynomial.C (MvPolynomial.coeff s f)) := by
    simp [toPoly]
  rw [hC]
  ring

private lemma toPoly_natDegree_le (f : MvPolynomial (Fin 2) ℝ) :
    (toPoly f).natDegree ≤ f.totalDegree := by
  rw [toPoly_eq_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  apply Finset.sup_le
  intro s hs
  dsimp only [Function.comp_apply]
  have h1 : (Polynomial.C (Polynomial.C (MvPolynomial.coeff s f) * Polynomial.X ^ (s 0)) *
      Polynomial.X ^ (s 1)).natDegree ≤ s 1 := by
    calc _ ≤ (Polynomial.C (Polynomial.C (MvPolynomial.coeff s f) * Polynomial.X ^ (s 0))).natDegree +
            (Polynomial.X ^ (s 1) : Polynomial (Polynomial ℝ)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + s 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
      _ = s 1 := zero_add _
  have h2 : s 0 + s 1 ≤ f.totalDegree := by
    rw [← deg_eq_add]
    exact MvPolynomial.le_totalDegree hs
  omega

private lemma toPoly_coeff_natDegree_le (f : MvPolynomial (Fin 2) ℝ) (j : ℕ) :
    ((toPoly f).coeff j).natDegree ≤ f.totalDegree := by
  rw [toPoly_eq_sum, Polynomial.finsetSum_coeff]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  apply Finset.sup_le
  intro s hs
  dsimp only [Function.comp_apply]
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs
  · have h1 : (Polynomial.C (MvPolynomial.coeff s f) * Polynomial.X ^ (s 0)).natDegree ≤ s 0 := by
      calc _ ≤ (Polynomial.C (MvPolynomial.coeff s f)).natDegree +
              (Polynomial.X ^ (s 0) : Polynomial ℝ).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + s 0 := by simp
        _ = s 0 := zero_add _
    have h2 : s 0 + s 1 ≤ f.totalDegree := by
      rw [← deg_eq_add]
      exact MvPolynomial.le_totalDegree hs
    omega
  · simp

private lemma matrix_det_natDegree_le {n d : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial ℝ))
    (hM : ∀ i j, (M i j).natDegree ≤ d) : M.det.natDegree ≤ n * d := by
  rw [Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  apply Finset.sup_le
  intro σ _
  have hsmul : (Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i).natDegree ≤
      (∏ i : Fin n, M (σ i) i).natDegree := by
    rw [Units.smul_def, zsmul_eq_mul]
    calc _ ≤ (((Equiv.Perm.sign σ : ℤ) : Polynomial ℝ)).natDegree +
            (∏ i : Fin n, M (σ i) i).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + _ := by
          have : (((Equiv.Perm.sign σ : ℤ) : Polynomial ℝ)).natDegree = 0 := by
            rw [← Polynomial.C_eq_intCast, Polynomial.natDegree_C]
          rw [this]
      _ = _ := zero_add _
  refine hsmul.trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ i : Fin n, (M (σ i) i).natDegree
      ≤ ∑ _i : Fin n, d := sum_le_sum (fun i _ => hM (σ i) i)
    _ = n * d := by simp

private lemma poly_eval_shift_sum {P : Polynomial ℝ} {N r : ℕ} (hdeg : P.natDegree + r < N) (y : ℝ) :
    (∑ j : Fin N, (if r ≤ j.1 then P.coeff (j.1 - r) else 0) * y ^ j.1) = y ^ r * P.eval y := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (if r ≤ j then P.coeff (j - r) else 0) * y ^ j)]
  rw [Polynomial.eval_eq_sum_range' (n := P.natDegree + 1) (Nat.lt_succ_self _), Finset.mul_sum]
  have h1 : (∑ j ∈ range N, (if r ≤ j then P.coeff (j - r) else 0) * y ^ j) =
      ∑ j ∈ Ico r (r + (P.natDegree + 1)), P.coeff (j - r) * y ^ j := by
    rw [← Finset.sum_subset (show Ico r (r + (P.natDegree + 1)) ⊆ range N by
        intro j hj; rw [mem_Ico] at hj; rw [mem_range]; omega)]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [if_pos (mem_Ico.mp hj).1]
    · intro j hj hnot
      rw [mem_range] at hj
      rw [mem_Ico] at hnot
      by_cases hr : r ≤ j
      · have hgt : P.natDegree < j - r := by omega
        rw [if_pos hr, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
      · rw [if_neg hr, zero_mul]
  rw [h1, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro t _
  rw [pow_add]
  ring

private lemma mul_coeff_eq_sum {K : Type*} [CommRing K] {k : ℕ}
    (u : Fin k → K) (P : Polynomial K) (col : ℕ) :
    ((∑ i : Fin k, Polynomial.C (u i) * Polynomial.X ^ i.1) * P).coeff col =
      ∑ i : Fin k, u i * (if i.1 ≤ col then P.coeff (col - i.1) else 0) := by
  rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']

private lemma sum_C_mul_X_pow_coeff {K : Type*} [CommRing K] {k : ℕ}
    (u : Fin k → K) (j : ℕ) :
    (∑ i : Fin k, Polynomial.C (u i) * Polynomial.X ^ i.1).coeff j =
      if h : j < k then u ⟨j, h⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]
  by_cases h : j < k
  · rw [dif_pos h, Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro i _ hne
      have hne' : i.1 ≠ j := fun heq => hne (Fin.ext heq)
      simp [hne'.symm]
    · intro hnot
      exact False.elim (hnot (mem_univ _))
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro i _
    have hne : j ≠ i.1 := by omega
    simp [hne]

private lemma sum_C_mul_X_pow_natDegree_lt {K : Type*} [CommRing K] {k : ℕ}
    (u : Fin k → K) (hk : 0 < k) :
    (∑ i : Fin k, Polynomial.C (u i) * Polynomial.X ^ i.1).natDegree < k := by
  have hle : (∑ i : Fin k, Polynomial.C (u i) * Polynomial.X ^ i.1).natDegree ≤ k - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [sum_C_mul_X_pow_coeff, dif_neg (by omega)]
  omega

private noncomputable def sylvesterMatrix {m k : ℕ} (f g : Polynomial (Polynomial ℝ)) :
    Matrix (Fin (k + m)) (Fin (k + m)) (Polynomial ℝ) := fun row col =>
  if row.1 < k then
    if row.1 ≤ col.1 then f.coeff (col.1 - row.1) else 0
  else
    if row.1 - k ≤ col.1 then g.coeff (col.1 - (row.1 - k)) else 0

private lemma sylvesterMatrix_det_ne_zero {m k : ℕ} {f g : Polynomial (Polynomial ℝ)}
    (hf_irr : Irreducible f) (hf_deg : f.natDegree = m) (hm_pos : 1 ≤ m)
    (hg_ne : g ≠ 0) (hg_deg : g.natDegree = k) (hkm : k < m) :
    (sylvesterMatrix (m := m) (k := k) f g).det ≠ 0 := by
  intro hr0
  set M := sylvesterMatrix (m := m) (k := k) f g
  let ι : Polynomial ℝ →+* FractionRing (Polynomial ℝ) :=
    algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))
  have hι_inj : Function.Injective ι :=
    IsFractionRing.injective (Polynomial ℝ) (FractionRing (Polynomial ℝ))
  set MK : Matrix (Fin (k + m)) (Fin (k + m)) (FractionRing (Polynomial ℝ)) := ι.mapMatrix M
  have hMK_det : MKᵀ.det = 0 := by
    rw [Matrix.det_transpose]
    change (ι.mapMatrix M).det = 0
    rw [← RingHom.map_det ι M, hr0, map_zero]
  obtain ⟨w, hw_ne, hw_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMK_det
  have hfrac : ∀ a : Fin (k + m), ∃ num den : Polynomial ℝ, den ≠ 0 ∧ ι den * w a = ι num := by
    intro a
    obtain ⟨⟨num, den⟩, hEq⟩ :=
      IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial ℝ)) (w a)
    have hden : (den : Polynomial ℝ) ≠ 0 := nonZeroDivisors.ne_zero den.2
    refine ⟨num, den, hden, ?_⟩
    rw [← hEq]
    exact IsLocalization.mk'_spec' (FractionRing (Polynomial ℝ)) num den
  let num : Fin (k + m) → Polynomial ℝ := fun a => Classical.choose (hfrac a)
  let den : Fin (k + m) → Polynomial ℝ := fun a => Classical.choose (Classical.choose_spec (hfrac a))
  have hnd : ∀ a, den a ≠ 0 ∧ ι (den a) * w a = ι (num a) := fun a =>
    Classical.choose_spec (Classical.choose_spec (hfrac a))
  let c : Polynomial ℝ := ∏ a : Fin (k + m), den a
  have hc_ne : c ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun a _ => (hnd a).1)
  let w0 : Fin (k + m) → Polynomial ℝ := fun a =>
    num a * ∏ b ∈ univ.erase a, den b
  have hw0_eq : ∀ a : Fin (k + m), ι (w0 a) = ι c * w a := by
    intro a
    have hprod : c = den a * ∏ b ∈ univ.erase a, den b :=
      (Finset.mul_prod_erase univ den (mem_univ a)).symm
    calc ι (w0 a)
        = ι (num a) * ι (∏ b ∈ univ.erase a, den b) := map_mul ι _ _
      _ = (ι (den a) * w a) * ι (∏ b ∈ univ.erase a, den b) := by rw [(hnd a).2]
      _ = (ι (den a) * ι (∏ b ∈ univ.erase a, den b)) * w a := by ring
      _ = ι (den a * ∏ b ∈ univ.erase a, den b) * w a := by rw [map_mul]
      _ = ι c * w a := by rw [← hprod]
  have hw0_ne : ∃ a : Fin (k + m), w0 a ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hw_ne
    ext a
    have h1 := hw0_eq a
    rw [hno a, map_zero] at h1
    have hιc : ι c ≠ 0 := fun h0 => hc_ne (hι_inj (h0.trans (map_zero ι).symm))
    exact (mul_eq_zero.mp h1.symm).resolve_left hιc
  let u0 : Fin k → Polynomial ℝ := fun i => w0 ⟨i.1, by omega⟩
  let v0 : Fin m → Polynomial ℝ := fun i => w0 ⟨k + i.1, by omega⟩
  let U0 : Polynomial (Polynomial ℝ) := ∑ i : Fin k, Polynomial.C (u0 i) * Polynomial.X ^ i.1
  let V0 : Polynomial (Polynomial ℝ) := ∑ i : Fin m, Polynomial.C (v0 i) * Polynomial.X ^ i.1
  have hUV_coeff : ∀ col : ℕ, (U0 * f + V0 * g).coeff col = 0 := by
    intro col
    by_cases hcol : col < k + m
    · apply hι_inj
      rw [map_zero]
      have hrow_zero : ∑ row : Fin (k + m), ι (w0 row) * MK row ⟨col, hcol⟩ = 0 := by
        have h1 := congrFun hw_mul ⟨col, hcol⟩
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at h1
        calc ∑ row : Fin (k + m), ι (w0 row) * MK row ⟨col, hcol⟩
            = ∑ row : Fin (k + m), (ι c * w row) * MK row ⟨col, hcol⟩ := by
                apply sum_congr rfl; intro row _; rw [hw0_eq row]
          _ = ι c * ∑ row : Fin (k + m), MK row ⟨col, hcol⟩ * w row := by
                rw [Finset.mul_sum]; apply sum_congr rfl; intro row _; ring
          _ = 0 := by rw [h1, mul_zero]
      have hsplit : (∑ row : Fin (k + m), w0 row * M row ⟨col, hcol⟩) =
          (U0 * f + V0 * g).coeff col := by
        rw [Polynomial.coeff_add, mul_coeff_eq_sum u0 f col, mul_coeff_eq_sum v0 g col]
        rw [Fin.sum_univ_add]
        congr 1
        · apply sum_congr rfl
          intro i _
          change w0 ⟨i.1, _⟩ * sylvesterMatrix f g ⟨i.1, _⟩ ⟨col, hcol⟩ = _
          simp only [sylvesterMatrix, if_pos i.isLt, u0]
        · apply sum_congr rfl
          intro i _
          change w0 ⟨k + i.1, _⟩ * sylvesterMatrix f g ⟨k + i.1, _⟩ ⟨col, hcol⟩ = _
          simp only [sylvesterMatrix, if_neg (show ¬ k + i.1 < k by omega), Nat.add_sub_cancel_left, v0]
      rw [← hsplit, map_sum]
      simpa [MK, RingHom.mapMatrix_apply, Matrix.map_apply, map_mul] using hrow_zero
    · rw [Polynomial.coeff_add]
      have hU0 : (U0 * f).coeff col = 0 := by
        by_cases hk0 : k = 0
        · have : U0 = 0 := by
            dsimp [U0]
            exact Finset.sum_eq_zero (fun i _ => False.elim (by have := i.isLt; omega))
          rw [this, zero_mul, Polynomial.coeff_zero]
        · apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have hU0_lt : U0.natDegree < k := sum_C_mul_X_pow_natDegree_lt u0 (by omega)
          calc (U0 * f).natDegree
              ≤ U0.natDegree + f.natDegree := Polynomial.natDegree_mul_le
            _ < k + m := by omega
            _ ≤ col := by omega
      have hV0 : (V0 * g).coeff col = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have hV0_lt : V0.natDegree < m := sum_C_mul_X_pow_natDegree_lt v0 (by omega)
        calc (V0 * g).natDegree
            ≤ V0.natDegree + g.natDegree := Polynomial.natDegree_mul_le
          _ < m + k := by omega
          _ ≤ col := by omega
      rw [hU0, hV0, add_zero]
  have hUV_eq : U0 * f + V0 * g = 0 := Polynomial.ext hUV_coeff
  have hV0_ne : V0 ≠ 0 := by
    intro hV0
    rw [hV0, zero_mul, add_zero] at hUV_eq
    have hU0 : U0 = 0 := (mul_eq_zero.mp hUV_eq).resolve_right hf_irr.ne_zero
    obtain ⟨a, ha⟩ := hw0_ne
    by_cases hak : a.1 < k
    · have hca := congrArg (fun P => Polynomial.coeff P a.1) hU0
      rw [sum_C_mul_X_pow_coeff, dif_pos hak, Polynomial.coeff_zero] at hca
      exact ha hca
    · have hca := congrArg (fun P => Polynomial.coeff P (a.1 - k)) hV0
      rw [sum_C_mul_X_pow_coeff, dif_pos (show a.1 - k < m by omega), Polynomial.coeff_zero] at hca
      have ha_eq : (⟨k + (a.1 - k), by omega⟩ : Fin (k + m)) = a := by
        apply Fin.ext
        dsimp only
        omega
      dsimp [v0] at hca
      rw [ha_eq] at hca
      exact ha hca
  have hV0_deg : V0.natDegree < m := sum_C_mul_X_pow_natDegree_lt v0 (by omega : 0 < m)
  have hf_prime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf_irr
  have hdvd : f ∣ V0 * g := ⟨-U0, by linear_combination hUV_eq⟩
  rcases hf_prime.dvd_or_dvd hdvd with hfV | hfg
  · have hle := Polynomial.natDegree_le_of_dvd hfV hV0_ne
    omega
  · have hle := Polynomial.natDegree_le_of_dvd hfg hg_ne
    omega

private lemma sylvesterMatrix_det_vanish {m k : ℕ} {f g : Polynomial (Polynomial ℝ)}
    (hf_deg : f.natDegree = m) (hm_pos : 1 ≤ m) (hg_deg : g.natDegree = k)
    (x y : ℝ)
    (hfz : (f.map (Polynomial.evalRingHom x)).eval y = 0)
    (hgz : (g.map (Polynomial.evalRingHom x)).eval y = 0) :
    (sylvesterMatrix (m := m) (k := k) f g).det.eval x = 0 := by
  let ev := Polynomial.evalRingHom x
  set M := sylvesterMatrix (m := m) (k := k) f g
  let Mx : Matrix (Fin (k + m)) (Fin (k + m)) ℝ := ev.mapMatrix M
  let v : Fin (k + m) → ℝ := fun j => y ^ j.1
  have hkm_pos : 0 < k + m := by omega
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 := congrFun h0 ⟨0, hkm_pos⟩
    simp [v] at h1
  have hMx_v : Mx.mulVec v = 0 := by
    ext row
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    by_cases hrow : row.1 < k
    · have heq : (∑ j : Fin (k + m), Mx row j * v j) =
          ∑ j : Fin (k + m), (if row.1 ≤ j.1 then (f.map ev).coeff (j.1 - row.1) else 0) * y ^ j.1 := by
        apply sum_congr rfl
        intro j _
        change ev (sylvesterMatrix f g row j) * y ^ j.1 = _
        simp only [sylvesterMatrix, if_pos hrow]
        split_ifs
        · rw [Polynomial.coeff_map]
        · simp
      rw [heq]
      have hdeg_map : (f.map ev).natDegree + row.1 < k + m := by
        have : (f.map ev).natDegree ≤ f.natDegree := Polynomial.natDegree_map_le
        omega
      rw [poly_eval_shift_sum hdeg_map y, hfz, mul_zero]
    · have heq : (∑ j : Fin (k + m), Mx row j * v j) =
          ∑ j : Fin (k + m), (if row.1 - k ≤ j.1 then (g.map ev).coeff (j.1 - (row.1 - k)) else 0) * y ^ j.1 := by
        apply sum_congr rfl
        intro j _
        change ev (sylvesterMatrix f g row j) * y ^ j.1 = _
        simp only [sylvesterMatrix, if_neg hrow]
        split_ifs
        · rw [Polynomial.coeff_map]
        · simp
      rw [heq]
      have hdeg_map : (g.map ev).natDegree + (row.1 - k) < k + m := by
        have : (g.map ev).natDegree ≤ g.natDegree := Polynomial.natDegree_map_le
        omega
      rw [poly_eval_shift_sum hdeg_map y, hgz, mul_zero]
  have hdet0 : Mx.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hMx_v⟩
  change ev M.det = 0
  rw [RingHom.map_det]
  exact hdet0

private lemma singular_points_le {S : Finset ℝ²} (hnc : NonCollinearFor 5 (S : Set ℝ²))
    {D : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hIrr : Irreducible D) (hlo : 2 ≤ D.totalDegree) (hhi : D.totalDegree ≤ d) :
    (S.filter (fun q => eval (fun i => q i) D = 0 ∧
      eval (fun i => q i) (pderiv 1 D) = 0)).card ≤ 8 * d ^ 2 := by
  let f : Polynomial (Polynomial ℝ) := toPoly D
  let g : Polynomial (Polynomial ℝ) := f.derivative
  have hf_irr : Irreducible f := by
    refine ⟨fun hu => hIrr.1 ?_, fun a b hab => ?_⟩
    · have := hu.map ofPoly
      rwa [ofPoly_toPoly] at this
    · have hDab : D = ofPoly a * ofPoly b := by
        rw [← ofPoly_toPoly D]
        change ofPoly f = ofPoly a * ofPoly b
        rw [hab, map_mul]
      rcases hIrr.2 hDab with ha | hb
      · left; have := ha.map toPoly; rwa [toPoly_ofPoly] at this
      · right; have := hb.map toPoly; rwa [toPoly_ofPoly] at this
  have hf_ne : f ≠ 0 := hf_irr.ne_zero
  have hf_deg_le : f.natDegree ≤ d := (toPoly_natDegree_le D).trans hhi
  by_cases hm0 : f.natDegree = 0
  · -- Case 1: D depends only on X 0; an irreducible polynomial in X 0 of degree >= 2 has no real roots.
    have hempty : S.filter (fun q => eval (fun i => q i) D = 0 ∧
        eval (fun i => q i) (pderiv 1 D) = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q _ hq
      have hf_eq : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hm0
      have hroot : (f.coeff 0).eval (q 0) = 0 := by
        have he := toPoly_eval D q
        rw [hq.1] at he
        change ((f.map (Polynomial.evalRingHom (q 0))).eval (q 1)) = 0 at he
        rw [hf_eq, Polynomial.map_C, Polynomial.eval_C] at he
        simpa using he
      have hdvdP : (Polynomial.X - Polynomial.C (q 0)) ∣ f.coeff 0 :=
        Polynomial.dvd_iff_isRoot.mpr hroot
      have hdvd_f : Polynomial.C (Polynomial.X - Polynomial.C (q 0)) ∣ f := by
        rw [hf_eq]
        exact map_dvd Polynomial.C hdvdP
      have hlin_to : toPoly (MvPolynomial.X 0 - MvPolynomial.C (q 0)) =
          Polynomial.C (Polynomial.X - Polynomial.C (q 0)) := by
        rw [map_sub, toPoly_X0]
        simp [toPoly]
      have hdvdD : (MvPolynomial.X 0 - MvPolynomial.C (q 0)) ∣ D := by
        have h1 := map_dvd ofPoly hdvd_f
        rw [← hlin_to, ofPoly_toPoly, ofPoly_toPoly] at h1
        exact h1
      have hlin_deg : (MvPolynomial.X 0 - MvPolynomial.C (q 0) : MvPolynomial (Fin 2) ℝ).totalDegree = 1 := by
        apply le_antisymm
        · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
          · simp [MvPolynomial.totalDegree_X]
          · simp
        · have hmem : Finsupp.single (0 : Fin 2) 1 ∈
              (MvPolynomial.X 0 - MvPolynomial.C (q 0) : MvPolynomial (Fin 2) ℝ).support := by
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
              MvPolynomial.coeff_C]
            have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
              intro h; have := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h; simp at this
            simp [hne]
          have hle := MvPolynomial.le_totalDegree hmem
          rw [deg_eq_add] at hle
          simp at hle
          exact hle
      have hlin_ne : (MvPolynomial.X 0 - MvPolynomial.C (q 0) : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
        intro h0; rw [h0, MvPolynomial.totalDegree_zero] at hlin_deg; omega
      obtain ⟨u, hu⟩ := hdvdD
      have hu_ne : u ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hu; exact hIrr.ne_zero hu
      rcases hIrr.isUnit_or_isUnit hu with h1 | h2
      · rw [isUnit_iff_deg_zero hlin_ne] at h1
        omega
      · rw [isUnit_iff_deg_zero hu_ne] at h2
        have hmul := totalDegree_mul_eq hlin_ne hu_ne
        rw [← hu, hlin_deg, h2] at hmul
        omega
    rw [hempty, card_empty]
    exact Nat.zero_le _
  · -- Case 2: m = f.natDegree >= 1. Use the Sylvester matrix of f and g = f.derivative.
    set m : ℕ := f.natDegree
    have hm_pos : 1 ≤ m := by omega
    have hg_ne : g ≠ 0 := by
      intro h0
      have := (Polynomial.derivative_eq_zero (p := f)).mp h0
      omega
    have hkm : g.natDegree < m := Polynomial.natDegree_derivative_lt hm0
    set k : ℕ := g.natDegree
    set r : Polynomial ℝ := (sylvesterMatrix (m := m) (k := k) f g).det
    have hM_deg : ∀ row col, (sylvesterMatrix (m := m) (k := k) f g row col).natDegree ≤ d := by
      intro row col
      dsimp [sylvesterMatrix]
      split_ifs
      · exact (toPoly_coeff_natDegree_le D _).trans hhi
      · simp
      · have hcoeff : g.coeff (col.1 - (row.1 - k)) =
            f.coeff (col.1 - (row.1 - k) + 1) * (((col.1 - (row.1 - k) : ℕ) : Polynomial ℝ) + 1) :=
          Polynomial.coeff_derivative f _
        rw [hcoeff]
        refine (Polynomial.natDegree_mul_le).trans ?_
        have hnat0 : (((col.1 - (row.1 - k) : ℕ) : Polynomial ℝ) + 1).natDegree = 0 := by
          rw [← Nat.cast_succ, ← Polynomial.C_eq_natCast, Polynomial.natDegree_C]
        rw [hnat0, add_zero]
        exact (toPoly_coeff_natDegree_le D _).trans hhi
      · simp
    have hr_deg : r.natDegree ≤ 2 * d ^ 2 := by
      have h1 := matrix_det_natDegree_le (sylvesterMatrix (m := m) (k := k) f g) hM_deg
      have hkm_le : k + m ≤ 2 * d := by omega
      calc r.natDegree
          ≤ (k + m) * d := h1
        _ ≤ (2 * d) * d := Nat.mul_le_mul_right d hkm_le
        _ = 2 * d ^ 2 := by ring
    have hr_ne : r ≠ 0 :=
      sylvesterMatrix_det_ne_zero hf_irr rfl hm_pos hg_ne rfl hkm
    have hr_vanish : ∀ q : ℝ², eval (fun i => q i) D = 0 →
        eval (fun i => q i) (pderiv 1 D) = 0 → r.eval (q 0) = 0 := by
      intro q hqD hqDp
      have hfz : (f.map (Polynomial.evalRingHom (q 0))).eval (q 1) = 0 := by
        have := toPoly_eval D q
        rw [hqD] at this
        exact this
      have hgz : (g.map (Polynomial.evalRingHom (q 0))).eval (q 1) = 0 := by
        have := toPoly_eval (pderiv 1 D) q
        rw [hqDp, toPoly_pderiv1] at this
        exact this
      exact sylvesterMatrix_det_vanish rfl hm_pos rfl (q 0) (q 1) hfz hgz
    let rootsX : Finset ℝ := r.roots.toFinset
    have hroots_card : rootsX.card ≤ 2 * d ^ 2 := by
      calc rootsX.card
          ≤ r.roots.card := Multiset.toFinset_card_le _
        _ ≤ r.natDegree := Polynomial.card_roots' r
        _ ≤ 2 * d ^ 2 := hr_deg
    have hsub : S.filter (fun q => eval (fun i => q i) D = 0 ∧
        eval (fun i => q i) (pderiv 1 D) = 0) ⊆
        rootsX.biUnion (fun x => S.filter (fun q => q 0 = x)) := by
      intro q hq
      obtain ⟨hqS, hqD, hqDp⟩ := mem_filter.mp hq
      refine mem_biUnion.mpr ⟨q 0, ?_, mem_filter.mpr ⟨hqS, rfl⟩⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hr_ne, Polynomial.IsRoot]
      exact hr_vanish q hqD hqDp
    calc (S.filter (fun q => eval (fun i => q i) D = 0 ∧
          eval (fun i => q i) (pderiv 1 D) = 0)).card
        ≤ (rootsX.biUnion (fun x => S.filter (fun q => q 0 = x))).card := card_le_card hsub
      _ ≤ ∑ x ∈ rootsX, (S.filter (fun q => q 0 = x)).card := card_biUnion_le
      _ ≤ ∑ _x ∈ rootsX, 4 := sum_le_sum (fun x _ => vertical_card_le_four hnc x)
      _ = rootsX.card * 4 := by simp
      _ ≤ (2 * d ^ 2) * 4 := Nat.mul_le_mul_right 4 hroots_card
      _ = 8 * d ^ 2 := by ring

theorem solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H2_R2.H1 := by
  intro d δ hδ
  let d' : ℕ := max d 1
  have hd'_pos : 0 < d' := by omega
  let η : ℝ := δ / (2 * (d' : ℝ))
  have hη : 0 < η := by positivity
  let Cbad : ℕ := 4 * d + 8 * d ^ 3
  let N : ℕ := max 1 (Nat.ceil ((2 * (Cbad : ℝ)) / δ) + 1)
  refine ⟨η, hη, N, ?_⟩
  intro S hSN hnc G hG hGd A hA hrich
  have hSpos : 0 < S.card := by omega
  have hSreal : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  obtain ⟨L, hL_len, hL_prop, hL_eval⟩ := factor_into_irreducibles d G hG hGd
  let Llin := L.filter (fun D => D.totalDegree = 1)
  let Lnonlin := L.filter (fun D => 2 ≤ D.totalDegree)
  -- Collect all bad points: zeros of linear factors + singular points of nonlinear factors.
  let BadPts : Finset ℝ² :=
    L.toFinset.biUnion (fun D =>
      if D.totalDegree = 1 then S.filter (fun q => eval (fun i => q i) D = 0)
      else S.filter (fun q => eval (fun i => q i) D = 0 ∧ eval (fun i => q i) (pderiv 1 D) = 0))
  have hBadPts_card : BadPts.card ≤ Cbad := by
    calc BadPts.card
        ≤ ∑ D ∈ L.toFinset,
            (if D.totalDegree = 1 then S.filter (fun q => eval (fun i => q i) D = 0)
            else S.filter (fun q => eval (fun i => q i) D = 0 ∧ eval (fun i => q i) (pderiv 1 D) = 0)).card :=
          card_biUnion_le
      _ ≤ ∑ _D ∈ L.toFinset, (4 + 8 * d ^ 2) := by
          apply sum_le_sum
          intro D hD
          have hDm := List.mem_toFinset.mp hD
          obtain ⟨hIrr, _, h1, h2⟩ := hL_prop D hDm
          split_ifs with hdeg1
          · exact (linear_zeros_le_four hnc hIrr.ne_zero hdeg1).trans (by omega)
          · have h2le : 2 ≤ D.totalDegree := by omega
            exact (singular_points_le hnc hIrr h2le (h2.trans hGd)).trans (by omega)
      _ = L.toFinset.card * (4 + 8 * d ^ 2) := by simp
      _ ≤ d * (4 + 8 * d ^ 2) := by
          apply Nat.mul_le_mul_right
          calc L.toFinset.card
              ≤ L.length := List.toFinset_card_le L
            _ ≤ G.totalDegree := hL_len
            _ ≤ d := hGd
      _ = Cbad := by dsimp [Cbad]; ring
  -- Every line hitting BadPts lies in the pencil cover of size <= BadPts.card * S.card.
  let Abad : Finset (AffineSubspace ℝ ℝ²) :=
    BadPts.biUnion (fun q => S.image (fun p => line[ℝ, q, p]))
  have hAbad_card : Abad.card ≤ Cbad * S.card := by
    calc Abad.card
        ≤ ∑ q ∈ BadPts, (S.image (fun p => line[ℝ, q, p])).card := card_biUnion_le
      _ ≤ ∑ _q ∈ BadPts, S.card := sum_le_sum (fun _ _ => card_image_le)
      _ = BadPts.card * S.card := by simp
      _ ≤ Cbad * S.card := Nat.mul_le_mul_right _ hBadPts_card
  let Agood := A \ Abad
  have hAgood_real : (δ / 2) * (S.card : ℝ) ^ 2 ≤ (Agood.card : ℝ) := by
    have hsplit : A.card ≤ Agood.card + Abad.card := card_le_card_sdiff_add_card
    have hsplit_r : (A.card : ℝ) ≤ (Agood.card : ℝ) + (Abad.card : ℝ) := by exact_mod_cast hsplit
    have hAbad_r : (Abad.card : ℝ) ≤ (Cbad : ℝ) * (S.card : ℝ) := by exact_mod_cast hAbad_card
    have hN_le : (2 * (Cbad : ℝ)) / δ ≤ (S.card : ℝ) := by
      have h1 : (Nat.ceil ((2 * (Cbad : ℝ)) / δ) : ℝ) ≤ (S.card : ℝ) := by
        have : Nat.ceil ((2 * (Cbad : ℝ)) / δ) ≤ S.card := by omega
        exact_mod_cast this
      exact (Nat.le_ceil _).trans h1
    have hCbad_le : (Cbad : ℝ) ≤ (δ / 2) * (S.card : ℝ) := by
      have := (div_le_iff₀ hδ).mp hN_le
      linarith
    have hmul : (Cbad : ℝ) * (S.card : ℝ) ≤ (δ / 2) * (S.card : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hCbad_le hSreal.le
      linarith
    linarith
  -- Every line in Agood hits a regular point of some nonlinear irreducible factor D ∈ Lnonlin.
  let B_of : MvPolynomial (Fin 2) ℝ → Finset (AffineSubspace ℝ ℝ²) := fun D =>
    A.filter (fun L => ∃ q ∈ S, q ∈ L ∧ eval (fun i => q i) D = 0 ∧
      eval (fun i => q i) (pderiv 1 D) ≠ 0)
  have hcover : Agood ⊆ Lnonlin.toFinset.biUnion B_of := by
    intro line hline
    obtain ⟨hAline, hnotBad⟩ := mem_sdiff.mp hline
    obtain ⟨hL4, q, hqS, hqL, hqG⟩ := hrich line hAline
    obtain ⟨D, hDL, hqD⟩ := hL_eval (fun i => q i) hqG
    obtain ⟨hIrr, _, hD1, _⟩ := hL_prop D hDL
    have hq_not_bad : q ∉ BadPts := by
      intro hqBad
      apply hnotBad
      have h4 : 1 < (S.filter (fun p => p ∈ line)).card := by
        rw [four_points hL4]; omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h4
      obtain ⟨p, hp, hqp⟩ : ∃ p ∈ S.filter (fun p => p ∈ line), p ≠ q :=
        if hxq : x = q then ⟨y, hy, hxq ▸ hxy.symm⟩ else ⟨x, hx, hxq⟩
      refine mem_biUnion.mpr ⟨q, hqBad, mem_image.mpr ⟨p, (mem_filter.mp hp).1, ?_⟩⟩
      exact line_through hL4 hqL (mem_filter.mp hp).2 hqp.symm
    have hD_ne1 : D.totalDegree ≠ 1 := by
      intro hdeg1
      apply hq_not_bad
      refine mem_biUnion.mpr ⟨D, List.mem_toFinset.mpr hDL, ?_⟩
      rw [if_pos hdeg1]
      exact mem_filter.mpr ⟨hqS, hqD⟩
    have hD_ge2 : 2 ≤ D.totalDegree := by omega
    have hqDp : eval (fun i => q i) (pderiv 1 D) ≠ 0 := by
      intro h0
      apply hq_not_bad
      refine mem_biUnion.mpr ⟨D, List.mem_toFinset.mpr hDL, ?_⟩
      rw [if_neg hD_ne1]
      exact mem_filter.mpr ⟨hqS, hqD, h0⟩
    refine mem_biUnion.mpr ⟨D, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hDL, decide_eq_true hD_ge2⟩), ?_⟩
    exact mem_filter.mpr ⟨hAline, q, hqS, hqL, hqD, hqDp⟩
  have hsum : (Agood.card : ℝ) ≤ ∑ D ∈ Lnonlin.toFinset, ((B_of D).card : ℝ) := by
    have hnat : Agood.card ≤ ∑ D ∈ Lnonlin.toFinset, (B_of D).card :=
      (card_le_card hcover).trans card_biUnion_le
    exact_mod_cast hnat
  have hLnonlin_card : Lnonlin.toFinset.card ≤ d' := by
    calc Lnonlin.toFinset.card
        ≤ Lnonlin.length := List.toFinset_card_le _
      _ ≤ L.length := List.length_filter_le _ _
      _ ≤ G.totalDegree := hL_len
      _ ≤ d := hGd
      _ ≤ d' := le_max_left _ _
  have hexD : ∃ D ∈ Lnonlin.toFinset, η * (S.card : ℝ) ^ 2 ≤ ((B_of D).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hAgood_pos : (0 : ℝ) < (Agood.card : ℝ) := lt_of_lt_of_le (by positivity) hAgood_real
    have hne : Lnonlin.toFinset.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hsum
      linarith
    have hlt : (∑ D ∈ Lnonlin.toFinset, ((B_of D).card : ℝ)) <
        ∑ _D ∈ Lnonlin.toFinset, η * (S.card : ℝ) ^ 2 :=
      sum_lt_sum_of_nonempty hne hno
    simp only [sum_const, nsmul_eq_mul] at hlt
    have hcard_r : (Lnonlin.toFinset.card : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hLnonlin_card
    have hd'_r : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'_pos
    have hprod : (Lnonlin.toFinset.card : ℝ) * (η * (S.card : ℝ) ^ 2) ≤ (δ / 2) * (S.card : ℝ) ^ 2 := by
      calc (Lnonlin.toFinset.card : ℝ) * (η * (S.card : ℝ) ^ 2)
          ≤ (d' : ℝ) * (η * (S.card : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hcard_r (by positivity)
        _ = (δ / 2) * (S.card : ℝ) ^ 2 := by dsimp [η]; field_simp
    linarith
  obtain ⟨D, hDmem, hDB⟩ := hexD
  have hDflt := List.mem_filter.mp (List.mem_toFinset.mp hDmem)
  obtain ⟨hIrr, hDdvd, _, hDle⟩ := hL_prop D hDflt.1
  have hD2 : 2 ≤ D.totalDegree := of_decide_eq_true hDflt.2
  exact ⟨D, hIrr, hDdvd, hD2, hDle.trans hGd, B_of D, filter_subset _ _, hDB,
    fun L hL => (mem_filter.mp hL).2⟩

end OMA.Proof_Erdos101_R1_H1_R1_H1_R4_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H2_R2.H1 :=
  OMA.Proof_Erdos101_R1_H1_R1_H1_R4_H2_R2_H1.solution

