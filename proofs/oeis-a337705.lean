import OMAStatements.S_oeis_a337705
import Mathlib

namespace OMA.A337705Disproof

open OMA.S_oeis_a337705
open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

-- =====================================================================
-- Part 1: General algebraic bounds for PSL(2, ZMod p)
-- =====================================================================

section GeneralPrime

variable (p : ℕ) [hp : Fact p.Prime]

private abbrev SL2 : Type := Matrix.SpecialLinearGroup (Fin 2) (ZMod p)
private abbrev PSL2 : Type := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)

private lemma two_ne_zero_of_odd (hp2 : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
  omega

private lemma neg_one_ne_one_of_odd (hp2 : 2 < p) : (-1 : ZMod p) ≠ 1 := by
  intro h
  apply two_ne_zero_of_odd p hp2
  linear_combination -h

private lemma sl2_det_eq (A : SL2 p) : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
  have h := A.2
  rw [Matrix.det_fin_two] at h
  exact h

private def mkSL2 (a b c d : ZMod p) (h : a * d - b * c = 1) : SL2 p :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two]; exact h⟩

private lemma center_SL2_iff (hp2 : 2 < p) (A : SL2 p) :
    A ∈ Subgroup.center (SL2 p) ↔ A = 1 ∨ A = -1 := by
  constructor
  · intro hA
    rw [Subgroup.mem_center_iff] at hA
    let E12 : SL2 p := mkSL2 p 1 1 0 1 (by ring)
    let E21 : SL2 p := mkSL2 p 1 0 1 1 (by ring)
    have h12 := congr_arg (fun X : SL2 p => X.1) (hA E12)
    have h21 := congr_arg (fun X : SL2 p => X.1) (hA E21)
    have c1 : A.1 1 0 = 0 := by
      have := congr_fun (congr_fun h12 0) 0
      change (E12.1 * A.1) 0 0 = (A.1 * E12.1) 0 0 at this
      simp [E12, mkSL2, Matrix.mul_apply, Fin.sum_univ_two] at this
      exact this
    have c2 : A.1 0 0 = A.1 1 1 := by
      have := congr_fun (congr_fun h12 0) 1
      change (E12.1 * A.1) 0 1 = (A.1 * E12.1) 0 1 at this
      simp [E12, mkSL2, Matrix.mul_apply, Fin.sum_univ_two] at this
      linear_combination -this
    have c3 : A.1 0 1 = 0 := by
      have := congr_fun (congr_fun h21 0) 0
      change (E21.1 * A.1) 0 0 = (A.1 * E21.1) 0 0 at this
      simp [E21, mkSL2, Matrix.mul_apply, Fin.sum_univ_two] at this
      exact this
    have hdet := sl2_det_eq p A
    rw [c1, c3, ← c2] at hdet
    have hsq : A.1 0 0 * A.1 0 0 = 1 := by linear_combination hdet
    have hfac : (A.1 0 0 - 1) * (A.1 0 0 + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h0 | h0
    · left
      have h0' : A.1 0 0 = 1 := by linear_combination h0
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h0', ← c2, c1, c3]
    · right
      have h0' : A.1 0 0 = -1 := by linear_combination h0
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h0', ← c2, c1, c3]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · rw [Subgroup.mem_center_iff]
      intro B
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma card_center_SL2 (hp2 : 2 < p) :
    Nat.card (Subgroup.center (SL2 p)) = 2 := by
  classical
  rw [Nat.card_eq_fintype_card]
  have hset : (Finset.univ : Finset (Subgroup.center (SL2 p))).map
      ⟨Subtype.val, Subtype.val_injective⟩ = {1, (-1 : SL2 p)} := by
    ext A
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact (center_SL2_iff p hp2 x).mp hx
    · intro h
      exact ⟨⟨A, (center_SL2_iff p hp2 A).mpr h⟩, rfl⟩
  have hne : (1 : SL2 p) ≠ (-1 : SL2 p) := by
    intro h
    have := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0
    simp at this
    exact neg_one_ne_one_of_odd p hp2 this.symm
  have hcard : (Finset.univ : Finset (Subgroup.center (SL2 p))).card =
      ({1, (-1 : SL2 p)} : Finset (SL2 p)).card := by
    rw [← hset, Finset.card_map]
  rw [Finset.card_univ] at hcard
  rw [hcard, Finset.card_pair hne]

private lemma card_SL2 : Nat.card (SL2 p) = p * (p - 1) * (p + 1) := by
  classical
  rw [Nat.card_eq_fintype_card]
  let s1 : Finset (SL2 p) := Finset.univ.filter (fun A : SL2 p => A.1 0 0 ≠ 0)
  let s2 : Finset (SL2 p) := Finset.univ.filter (fun A : SL2 p => A.1 0 0 = 0)
  have hunion : s1 ∪ s2 = Finset.univ := by
    ext A; simp [s1, s2, em']
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro A h1 h2
    simp only [s1, s2, Finset.mem_filter] at h1 h2
    exact h1.2 h2.2
  have hcard_split : Fintype.card (SL2 p) = s1.card + s2.card := by
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj]
  have hcard_nz : Fintype.card {a : ZMod p // a ≠ 0} = p - 1 := by
    have := Fintype.card_subtype_compl (fun a : ZMod p => a = 0)
    rw [ZMod.card, Fintype.card_subtype_eq] at this
    exact this
  have hs1 : s1.card = (p - 1) * p * p := by
    let f : {a : ZMod p // a ≠ 0} × ZMod p × ZMod p → SL2 p :=
      fun ⟨⟨a, ha⟩, b, c⟩ => mkSL2 p a b c ((1 + b * c) * a⁻¹) (by
        have : a * ((1 + b * c) * a⁻¹) = 1 + b * c := by
          rw [mul_comm (1 + b * c), ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
        rw [this]; ring)
    have hf_inj : Function.Injective f := by
      rintro ⟨⟨a1, ha1⟩, b1, c1⟩ ⟨⟨a2, ha2⟩, b2, c2⟩ h
      have hm := congr_arg Subtype.val h
      have h00 : a1 = a2 := by simpa [f, mkSL2] using congr_fun (congr_fun hm 0) 0
      have h01 : b1 = b2 := by simpa [f, mkSL2] using congr_fun (congr_fun hm 0) 1
      have h10 : c1 = c2 := by simpa [f, mkSL2] using congr_fun (congr_fun hm 1) 0
      subst h00; subst h01; subst h10; rfl
    have hf_img : Finset.univ.image f = s1 := by
      ext A
      simp only [Finset.mem_image, Finset.mem_univ, true_and, s1, Finset.mem_filter]
      constructor
      · rintro ⟨⟨⟨a, ha⟩, b, c⟩, rfl⟩
        simpa [f, mkSL2] using ha
      · intro ha
        refine ⟨⟨⟨A.1 0 0, ha⟩, A.1 0 1, A.1 1 0⟩, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [f, mkSL2]
        have hdet := sl2_det_eq p A
        have hd : A.1 0 0 * A.1 1 1 = 1 + A.1 0 1 * A.1 1 0 := by linear_combination hdet
        rw [← hd, mul_comm (A.1 0 0), mul_assoc, mul_inv_cancel₀ ha, mul_one]
    rw [← hf_img, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_prod, hcard_nz, ZMod.card]
    ring
  have hs2 : s2.card = (p - 1) * p := by
    let f : {b : ZMod p // b ≠ 0} × ZMod p → SL2 p :=
      fun ⟨⟨b, hb⟩, d⟩ => mkSL2 p 0 b (-b⁻¹) d (by simp [mul_inv_cancel₀ hb])
    have hf_inj : Function.Injective f := by
      rintro ⟨⟨b1, hb1⟩, d1⟩ ⟨⟨b2, hb2⟩, d2⟩ h
      have hm := congr_arg Subtype.val h
      have h01 : b1 = b2 := by simpa [f, mkSL2] using congr_fun (congr_fun hm 0) 1
      have h11 : d1 = d2 := by simpa [f, mkSL2] using congr_fun (congr_fun hm 1) 1
      subst h01; subst h11; rfl
    have hf_img : Finset.univ.image f = s2 := by
      ext A
      simp only [Finset.mem_image, Finset.mem_univ, true_and, s2, Finset.mem_filter]
      constructor
      · rintro ⟨⟨⟨b, hb⟩, d⟩, rfl⟩
        simp [f, mkSL2]
      · intro ha0
        have hdet := sl2_det_eq p A
        rw [ha0, zero_mul, zero_sub] at hdet
        have hbc : A.1 0 1 * A.1 1 0 = -1 := by linear_combination -hdet
        have hb : A.1 0 1 ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hbc; exact neg_ne_zero.mpr one_ne_zero hbc.symm
        refine ⟨⟨⟨A.1 0 1, hb⟩, A.1 1 1⟩, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [f, mkSL2, ha0]
        have : A.1 0 1 * (- (A.1 0 1)⁻¹) = A.1 0 1 * A.1 1 0 := by
          rw [mul_neg, mul_inv_cancel₀ hb, hbc]
        exact mul_left_cancel₀ hb this
    rw [← hf_img, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
      hcard_nz, ZMod.card]
  rw [hcard_split, hs1, hs2]
  ring

private lemma card_PSL2 (hp2 : 2 < p) :
    2 * Nat.card (PSL2 p) = p * (p - 1) * (p + 1) := by
  have h1 := Subgroup.card_mul_index (Subgroup.center (SL2 p))
  rw [Subgroup.index_eq_card, card_center_SL2 p hp2, card_SL2 p] at h1
  exact h1

private lemma simple_PSL2 (hp4 : 4 ≤ p) : IsSimpleGroup (PSL2 p) := by
  apply Matrix.ProjectiveSpecialLinearGroup.rank_two_simple
  rw [Nat.card_zmod]
  exact hp4

private lemma noncomm_PSL2 (hp2 : 2 < p) : ∃ a b : PSL2 p, a * b ≠ b * a := by
  let E12 : SL2 p := mkSL2 p 1 1 0 1 (by ring)
  let E21 : SL2 p := mkSL2 p 1 0 1 1 (by ring)
  refine ⟨QuotientGroup.mk E12, QuotientGroup.mk E21, ?_⟩
  intro h
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq] at h
  rcases (center_SL2_iff p hp2 _).mp h with h1 | h1
  · have h2 : E21 * E12 = E12 * E21 := by
      calc E21 * E12 = (E12 * E21) * ((E12 * E21)⁻¹ * (E21 * E12)) := by group
        _ = E12 * E21 := by rw [h1, mul_one]
    have h00 := congr_fun (congr_fun (congr_arg Subtype.val h2) 0) 0
    change (E21.1 * E12.1) 0 0 = (E12.1 * E21.1) 0 0 at h00
    simp [E12, E21, mkSL2, Matrix.mul_apply, Fin.sum_univ_two] at h00
  · have h2 : E21 * E12 = -(E12 * E21) := by
      have h3 : (E12 * E21) * ((E12 * E21)⁻¹ * (E21 * E12)) = (E12 * E21) * (-1) :=
        congr_arg (fun X => (E12 * E21) * X) h1
      simpa [mul_assoc] using h3
    have h01 := congr_fun (congr_fun (congr_arg Subtype.val h2) 0) 1
    change (E21.1 * E12.1) 0 1 = -(E12.1 * E21.1) 0 1 at h01
    simp [E12, E21, mkSL2, Matrix.mul_apply, Fin.sum_univ_two] at h01
    exact neg_one_ne_one_of_odd p hp2 h01.symm

private def diagSL (u : (ZMod p)ˣ) : SL2 p :=
  mkSL2 p (u : ZMod p) 0 0 (u⁻¹ : (ZMod p)ˣ).val
    (by simp only [mul_zero, zero_mul, sub_zero, Units.mul_inv])

private lemma diagSL_apply_00 (u : (ZMod p)ˣ) : (diagSL p u).1 0 0 = u.val := rfl
private lemma diagSL_apply_01 (u : (ZMod p)ˣ) : (diagSL p u).1 0 1 = 0 := rfl
private lemma diagSL_apply_10 (u : (ZMod p)ˣ) : (diagSL p u).1 1 0 = 0 := rfl
private lemma diagSL_apply_11 (u : (ZMod p)ˣ) : (diagSL p u).1 1 1 = (u⁻¹ : (ZMod p)ˣ).val := rfl

private def diagSLHom : (ZMod p)ˣ →* SL2 p where
  toFun := diagSL p
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact diagSL_apply_00 p 1
    · exact diagSL_apply_01 p 1
    · exact diagSL_apply_10 p 1
    · change ((1 : (ZMod p)ˣ)⁻¹ : (ZMod p)ˣ).val = (1 : ZMod p); simp
  map_mul' u v := by
    ext i j
    fin_cases i <;> fin_cases j
    · change (diagSL p (u * v)).1 0 0 = ((diagSL p u).1 * (diagSL p v).1) 0 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, diagSL_apply_00, diagSL_apply_01,
        diagSL_apply_10, mul_zero, add_zero]; rfl
    · change (diagSL p (u * v)).1 0 1 = ((diagSL p u).1 * (diagSL p v).1) 0 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, diagSL_apply_00, diagSL_apply_01,
        diagSL_apply_11, mul_zero, zero_mul, add_zero]
    · change (diagSL p (u * v)).1 1 0 = ((diagSL p u).1 * (diagSL p v).1) 1 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, diagSL_apply_00, diagSL_apply_10,
        diagSL_apply_11, mul_zero, zero_mul, add_zero]
    · change (diagSL p (u * v)).1 1 1 = ((diagSL p u).1 * (diagSL p v).1) 1 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, diagSL_apply_01, diagSL_apply_10,
        diagSL_apply_11, mul_zero, zero_add]
      rw [mul_inv, Units.val_mul, mul_comm]

private def diagPSL : (ZMod p)ˣ →* PSL2 p :=
  (QuotientGroup.mk' (Subgroup.center (SL2 p))).comp (diagSLHom p)

private lemma diagPSL_eq_one_iff (hp2 : 2 < p) (u : (ZMod p)ˣ) :
    diagPSL p u = 1 ↔ u = 1 ∨ u = -1 := by
  change QuotientGroup.mk (diagSL p u) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff, center_SL2_iff p hp2]
  constructor
  · rintro (h | h)
    · left; apply Units.ext
      have h0 := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0
      exact (diagSL_apply_00 p u).symm.trans h0
    · right; apply Units.ext
      have h0 := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0
      exact (diagSL_apply_00 p u).symm.trans h0
  · rintro (rfl | rfl)
    · left; ext i j
      fin_cases i <;> fin_cases j
      · exact diagSL_apply_00 p 1
      · exact diagSL_apply_01 p 1
      · exact diagSL_apply_10 p 1
      · change ((1 : (ZMod p)ˣ)⁻¹ : (ZMod p)ˣ).val = (1 : ZMod p); simp
    · right; ext i j
      fin_cases i <;> fin_cases j
      · exact diagSL_apply_00 p (-1)
      · change (0 : ZMod p) = -0; simp
      · change (0 : ZMod p) = -0; simp
      · change (((-1 : (ZMod p)ˣ)⁻¹ : (ZMod p)ˣ).val) = -(1 : ZMod p); simp

private lemma diagPSL_eq_one_iff_sq (hp2 : 2 < p) (u : (ZMod p)ˣ) :
    diagPSL p u = 1 ↔ u ^ 2 = 1 := by
  rw [diagPSL_eq_one_iff p hp2]
  constructor
  · rintro (rfl | rfl) <;> simp
  · intro h
    have hval : (u : ZMod p) * (u : ZMod p) = 1 := by
      have := congr_arg Units.val h
      simpa [sq] using this
    have hfac : ((u : ZMod p) - 1) * ((u : ZMod p) + 1) = 0 := by linear_combination hval
    rcases mul_eq_zero.mp hfac with h1 | h1
    · left; apply Units.ext; change (u : ZMod p) = 1; linear_combination h1
    · right; apply Units.ext; change (u : ZMod p) = -1; linear_combination h1

private def trSq (hp2 : 2 < p) (x : PSL2 p) : ZMod p :=
  Quotient.liftOn' x (fun A : SL2 p => (A.1 0 0 + A.1 1 1) ^ 2) (by
    intro A B h
    rw [QuotientGroup.leftRel_apply] at h
    rcases (center_SL2_iff p hp2 _).mp h with h1 | h1
    · have hAB : B = A := by
        calc B = A * (A⁻¹ * B) := by group
          _ = A := by rw [h1, mul_one]
      rw [hAB]
    · have hAB : B = -A := by
        have h3 : A * (A⁻¹ * B) = A * (-1) := congr_arg (fun X => A * X) h1
        simpa [mul_assoc] using h3
      rw [hAB]
      have h00 : (-A).1 0 0 = -(A.1 0 0) := rfl
      have h11 : (-A).1 1 1 = -(A.1 1 1) := rfl
      rw [h00, h11]; ring)

private lemma trSq_conj (hp2 : 2 < p) (g x : PSL2 p) :
    trSq p hp2 (g * x * g⁻¹) = trSq p hp2 x := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective x
  change ((A * B * A⁻¹).1 0 0 + (A * B * A⁻¹).1 1 1) ^ 2 = (B.1 0 0 + B.1 1 1) ^ 2
  have htr : Matrix.trace (A * B * A⁻¹).1 = Matrix.trace B.1 := by
    have : (A * B * A⁻¹).1 = A.1 * B.1 * A⁻¹.1 := rfl
    rw [this, Matrix.trace_mul_cycle]
    have hAA : A⁻¹.1 * A.1 = 1 := by
      have : (A⁻¹ * A).1 = (1 : SL2 p).1 := by simp
      exact this
    rw [hAA, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at htr
  rw [htr]

private lemma trSq_diagPSL (hp2 : 2 < p) (u : (ZMod p)ˣ) :
    trSq p hp2 (diagPSL p u) = (u.val + (u⁻¹ : (ZMod p)ˣ).val) ^ 2 := rfl

private lemma card_range_diagPSL (hp2 : 2 < p) :
    2 * Nat.card (diagPSL p).range = p - 1 := by
  classical
  have hker : Nat.card (diagPSL p).ker = 2 := by
    rw [Nat.card_eq_fintype_card]
    have hset : (Finset.univ : Finset (diagPSL p).ker).map
        ⟨Subtype.val, Subtype.val_injective⟩ = {1, (-1 : (ZMod p)ˣ)} := by
      ext u
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨v, hv⟩, rfl⟩
        exact (diagPSL_eq_one_iff p hp2 v).mp hv
      · intro h
        exact ⟨⟨u, (diagPSL_eq_one_iff p hp2 u).mpr h⟩, rfl⟩
    have hne : (1 : (ZMod p)ˣ) ≠ (-1 : (ZMod p)ˣ) := by
      intro h
      exact neg_one_ne_one_of_odd p hp2 (congr_arg Units.val h).symm
    have hcard : (Finset.univ : Finset (diagPSL p).ker).card =
        ({1, (-1 : (ZMod p)ˣ)} : Finset (ZMod p)ˣ).card := by
      rw [← hset, Finset.card_map]
    rw [Finset.card_univ] at hcard
    rw [hcard, Finset.card_pair hne]
  have h1 := Subgroup.card_mul_index (diagPSL p).ker
  have hqu : Nat.card ((ZMod p)ˣ ⧸ (diagPSL p).ker) = Nat.card (diagPSL p).range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange (diagPSL p)).toEquiv
  have hu : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  rw [Subgroup.index_eq_card, hqu, hker, hu] at h1
  exact h1

private lemma conj_eq_diagPSL_iff (hp2 : 2 < p) (u : (ZMod p)ˣ)
    (hu2 : (u : ZMod p) ^ 2 ≠ 1) (hu2_neg : (u : ZMod p) ^ 2 ≠ -1) (g : PSL2 p) :
    g * diagPSL p u * g⁻¹ = diagPSL p u ↔ g ∈ (diagPSL p).range := by
  constructor
  · intro hconj
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
    have hcomm : (A * diagSL p u * A⁻¹)⁻¹ * diagSL p u ∈ Subgroup.center (SL2 p) := by
      have hq : QuotientGroup.mk (A * diagSL p u * A⁻¹) = QuotientGroup.mk (diagSL p u) := hconj
      exact QuotientGroup.eq.mp hq
    rcases (center_SL2_iff p hp2 _).mp hcomm with h1 | h1
    · have hEq : diagSL p u * A = A * diagSL p u := by
        have h2 : (A * diagSL p u * A⁻¹) * ((A * diagSL p u * A⁻¹)⁻¹ * diagSL p u) =
            (A * diagSL p u * A⁻¹) * 1 := congr_arg (fun X => (A * diagSL p u * A⁻¹) * X) h1
        have h3 : diagSL p u = A * diagSL p u * A⁻¹ := by simpa [mul_assoc] using h2
        calc diagSL p u * A = (A * diagSL p u * A⁻¹) * A := by rw [← h3]
          _ = A * diagSL p u := by group
      have hm := congr_arg Subtype.val hEq
      have h01 : (u : ZMod p) * A.1 0 1 = A.1 0 1 * (u⁻¹ : (ZMod p)ˣ).val := by
        have := congr_fun (congr_fun hm 0) 1
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          diagSL_apply_00, diagSL_apply_01, diagSL_apply_10, diagSL_apply_11,
          mul_zero, zero_mul, add_zero, zero_add] at this
        exact this
      have h10 : (u⁻¹ : (ZMod p)ˣ).val * A.1 1 0 = A.1 1 0 * (u : ZMod p) := by
        have := congr_fun (congr_fun hm 1) 0
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          diagSL_apply_00, diagSL_apply_01, diagSL_apply_10, diagSL_apply_11,
          mul_zero, zero_mul, add_zero, zero_add] at this
        exact this
      have hdiff : (u : ZMod p) - (u⁻¹ : (ZMod p)ˣ).val ≠ 0 := by
        intro h0
        have : (u : ZMod p) * ((u : ZMod p) - (u⁻¹ : (ZMod p)ˣ).val) = 0 := by rw [h0, mul_zero]
        rw [mul_sub, Units.mul_inv] at this
        exact hu2 (by linear_combination this)
      have hb0 : A.1 0 1 = 0 := by
        have : ((u : ZMod p) - (u⁻¹ : (ZMod p)ˣ).val) * A.1 0 1 = 0 := by linear_combination h01
        exact (mul_eq_zero.mp this).resolve_left hdiff
      have hc0 : A.1 1 0 = 0 := by
        have : ((u : ZMod p) - (u⁻¹ : (ZMod p)ˣ).val) * A.1 1 0 = 0 := by linear_combination -h10
        exact (mul_eq_zero.mp this).resolve_left hdiff
      have hdet := sl2_det_eq p A
      rw [hb0, hc0, mul_zero, sub_zero] at hdet
      let v : (ZMod p)ˣ := Units.mkOfMulEqOne (A.1 0 0) (A.1 1 1) hdet
      refine ⟨v, ?_⟩
      change QuotientGroup.mk (diagSL p v) = QuotientGroup.mk A
      congr 1
      ext i j
      fin_cases i <;> fin_cases j
      · exact diagSL_apply_00 p v
      · change (diagSL p v).1 0 1 = A.1 0 1; rw [diagSL_apply_01, hb0]
      · change (diagSL p v).1 1 0 = A.1 1 0; rw [diagSL_apply_10, hc0]
      · change (diagSL p v).1 1 1 = A.1 1 1; rw [diagSL_apply_11]
        have hv : v.val * (v⁻¹ : (ZMod p)ˣ).val = 1 := Units.mul_inv v
        have hv0 : v.val ≠ 0 := Units.ne_zero v
        exact mul_left_cancel₀ hv0 (hv.trans hdet.symm)
    · exfalso
      have hEq : diagSL p u * A = -(A * diagSL p u) := by
        have h2 : (A * diagSL p u * A⁻¹) * ((A * diagSL p u * A⁻¹)⁻¹ * diagSL p u) =
            (A * diagSL p u * A⁻¹) * (-1) := congr_arg (fun X => (A * diagSL p u * A⁻¹) * X) h1
        have h3 : diagSL p u = -(A * diagSL p u * A⁻¹) := by simpa [mul_assoc] using h2
        calc diagSL p u * A = (-(A * diagSL p u * A⁻¹)) * A := by rw [← h3]
          _ = -((A * diagSL p u * A⁻¹) * A) := by rw [neg_mul]
          _ = -(A * diagSL p u) := by congr 1; group
      have hm := congr_arg Subtype.val hEq
      have h00 : (u : ZMod p) * A.1 0 0 = -(A.1 0 0 * (u : ZMod p)) := by
        have := congr_fun (congr_fun hm 0) 0
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
          Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two,
          diagSL_apply_00, diagSL_apply_01, diagSL_apply_10, diagSL_apply_11,
          mul_zero, zero_mul, add_zero, zero_add] at this
        exact this
      have h01 : (u : ZMod p) * A.1 0 1 = -(A.1 0 1 * (u⁻¹ : (ZMod p)ˣ).val) := by
        have := congr_fun (congr_fun hm 0) 1
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
          Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two,
          diagSL_apply_00, diagSL_apply_01, diagSL_apply_10, diagSL_apply_11,
          mul_zero, zero_mul, add_zero, zero_add] at this
        exact this
      have ha0 : A.1 0 0 = 0 := by
        have : (2 : ZMod p) * (u : ZMod p) * A.1 0 0 = 0 := by linear_combination h00
        have h2u : (2 : ZMod p) * (u : ZMod p) ≠ 0 :=
          mul_ne_zero (two_ne_zero_of_odd p hp2) (Units.ne_zero u)
        exact (mul_eq_zero.mp this).resolve_left h2u
      have hsum : (u : ZMod p) + (u⁻¹ : (ZMod p)ˣ).val ≠ 0 := by
        intro h0
        have : (u : ZMod p) * ((u : ZMod p) + (u⁻¹ : (ZMod p)ˣ).val) = 0 := by rw [h0, mul_zero]
        rw [mul_add, Units.mul_inv] at this
        exact hu2_neg (by linear_combination this)
      have hb0 : A.1 0 1 = 0 := by
        have : ((u : ZMod p) + (u⁻¹ : (ZMod p)ˣ).val) * A.1 0 1 = 0 := by linear_combination h01
        exact (mul_eq_zero.mp this).resolve_left hsum
      have hdet := sl2_det_eq p A
      rw [ha0, hb0, zero_mul, zero_mul, sub_zero] at hdet
      exact zero_ne_one hdet
  · rintro ⟨v, rfl⟩
    rw [← map_mul, ← map_inv, ← map_mul, mul_comm v u, mul_assoc, mul_inv_cancel, mul_one]

private noncomputable def conjClass (x : PSL2 p) : Finset (PSL2 p) :=
  letI := Classical.decEq (PSL2 p)
  letI : Fintype (PSL2 p) := Fintype.ofFinite (PSL2 p)
  Finset.univ.image (fun g : PSL2 p => g * x * g⁻¹)

private lemma orderOf_diagPSL_pow (hp2 : 2 < p) (q : ℕ) (hq : 0 < q) (g : (ZMod p)ˣ)
    (hg : orderOf g = 2 * q) (k : ℕ) (hk : Nat.Coprime k q) :
    orderOf (diagPSL p (g ^ k)) = q := by
  rw [orderOf_eq_iff hq]
  constructor
  · rw [← map_pow, diagPSL_eq_one_iff_sq p hp2, ← pow_mul, ← pow_mul]
    have hmul : k * (q * 2) = 2 * q * k := by ring
    rw [hmul, pow_mul, ← hg, pow_orderOf_eq_one, one_pow]
  · intro m hm hpos h1
    rw [← map_pow, diagPSL_eq_one_iff_sq p hp2, ← pow_mul, ← pow_mul] at h1
    have hdvd : orderOf g ∣ k * (m * 2) := orderOf_dvd_of_pow_eq_one h1
    rw [hg] at hdvd
    have hmul : k * (m * 2) = 2 * (k * m) := by ring
    rw [hmul] at hdvd
    have hqd : q ∣ k * m := (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp hdvd
    have hm_dvd : q ∣ m := hk.symm.dvd_of_dvd_mul_left hqd
    exact Nat.not_le_of_gt hm (Nat.le_of_dvd hpos hm_dvd)

private lemma card_conjClass_diag (hp2 : 2 < p) (q : ℕ) (hpq : p - 1 = 2 * q)
    (hq1 : 2 < q) (hq_odd : ¬ q ∣ 2) (g : (ZMod p)ˣ) (hg : orderOf g = 2 * q)
    (k : ℕ) (hk : Nat.Coprime k q) :
    (conjClass p (diagPSL p (g ^ k))).card = p * (p + 1) := by
  classical
  let _instF : Fintype (PSL2 p) := Fintype.ofFinite (PSL2 p)
  let u : (ZMod p)ˣ := g ^ k
  have hu2 : (u : ZMod p) ^ 2 ≠ 1 := by
    intro h
    have hu_sq : u ^ 2 = 1 := Units.ext (by simpa [sq] using h)
    have h1 : diagPSL p u = 1 := (diagPSL_eq_one_iff_sq p hp2 u).mpr hu_sq
    have hord := orderOf_diagPSL_pow p hp2 q (by omega) g hg k hk
    rw [show g ^ k = u from rfl, h1, orderOf_one] at hord
    omega
  have hu2_neg : (u : ZMod p) ^ 2 ≠ -1 := by
    intro h
    have hu4_val : (u : ZMod p) ^ 4 = 1 := by
      calc (u : ZMod p) ^ 4 = ((u : ZMod p) ^ 2) ^ 2 := by ring
        _ = (-1 : ZMod p) ^ 2 := by rw [h]
        _ = 1 := by ring
    have hu4 : u ^ 4 = 1 := Units.ext (by simpa using hu4_val)
    have hdvd : orderOf g ∣ k * 4 := by
      apply orderOf_dvd_of_pow_eq_one
      simpa [u, ← pow_mul] using hu4
    rw [hg] at hdvd
    have hqd : q ∣ k * 2 := by
      have : 2 * q ∣ 2 * (k * 2) := by simpa [mul_comm, mul_left_comm, mul_assoc] using hdvd
      exact (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp this
    exact hq_odd (hk.symm.dvd_of_dvd_mul_left hqd)
  let x : PSL2 p := diagPSL p u
  let f : PSL2 p → PSL2 p := fun a => a * x * a⁻¹
  have hrg : Fintype.card (diagPSL p).range = q := by
    have h := card_range_diagPSL p hp2
    rw [Nat.card_eq_fintype_card, hpq] at h
    omega
  have hfib : ∀ y ∈ conjClass p x, (Finset.univ.filter (fun a => f a = y)).card = q := by
    intro y hy
    simp only [conjClass, Finset.mem_image, Finset.mem_univ, true_and] at hy
    obtain ⟨g0, rfl⟩ := hy
    have hfilt : Finset.univ.filter (fun a : PSL2 p => f a = f g0) =
        Finset.univ.image (fun h : (diagPSL p).range => g0 * h.1) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hfg
        change a * x * a⁻¹ = g0 * x * g0⁻¹ at hfg
        have h1 : (g0⁻¹ * a) * x * (g0⁻¹ * a)⁻¹ = x := by
          have : g0⁻¹ * (a * x * a⁻¹) * g0 = g0⁻¹ * (g0 * x * g0⁻¹) * g0 := by rw [hfg]
          simpa [mul_assoc] using this
        have hmem := (conj_eq_diagPSL_iff p hp2 u hu2 hu2_neg (g0⁻¹ * a)).mp h1
        exact ⟨⟨g0⁻¹ * a, hmem⟩, by group⟩
      · rintro ⟨⟨h, hh⟩, rfl⟩
        have h1 := (conj_eq_diagPSL_iff p hp2 u hu2 hu2_neg h).mpr hh
        change g0 * h * x * (g0 * h)⁻¹ = g0 * x * g0⁻¹
        calc g0 * h * x * (g0 * h)⁻¹ = g0 * (h * x * h⁻¹) * g0⁻¹ := by group
          _ = g0 * x * g0⁻¹ := by rw [h1]
    rw [hfilt, Finset.card_image_of_injective]
    · rw [Finset.card_univ]; exact hrg
    · intro a b hab; exact Subtype.ext (mul_left_cancel hab)
  have hsum : Fintype.card (PSL2 p) = (conjClass p x).card * q := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := conjClass p x)
      (fun a _ => by
        simp only [conjClass, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨a, rfl⟩)]
    rw [Finset.sum_const_nat hfib]
  have hcard : 2 * Fintype.card (PSL2 p) = p * (2 * q) * (p + 1) := by
    rw [← Nat.card_eq_fintype_card, ← hpq]
    exact card_PSL2 p hp2
  have hcard' : Fintype.card (PSL2 p) = p * (p + 1) * q := by
    have : 2 * Fintype.card (PSL2 p) = 2 * (p * (p + 1) * q) := by
      rw [hcard]; ring
    omega
  rw [hcard'] at hsum
  exact (Nat.mul_right_cancel (by omega : 0 < q) hsum).symm

private lemma trSq_disjoint (hp2 : 2 < p) (q : ℕ) (g : (ZMod p)ˣ) (hg : orderOf g = 2 * q)
    {k j : ℕ} (hk1 : 1 ≤ k) (hj1 : 1 ≤ j) (hk2 : k ≤ q / 2) (hj2 : j ≤ q / 2) (hne : k ≠ j) :
    trSq p hp2 (diagPSL p (g ^ k)) ≠ trSq p hp2 (diagPSL p (g ^ j)) := by
  intro heq
  rw [trSq_diagPSL, trSq_diagPSL] at heq
  set a : ZMod p := (g ^ k : (ZMod p)ˣ).val
  set a' : ZMod p := ((g ^ k)⁻¹ : (ZMod p)ˣ).val
  set b : ZMod p := (g ^ j : (ZMod p)ˣ).val
  set b' : ZMod p := ((g ^ j)⁻¹ : (ZMod p)ˣ).val
  have haa : a * a' = 1 := Units.mul_inv (g ^ k)
  have hbb : b * b' = 1 := Units.mul_inv (g ^ j)
  have hfac : ((a + a') - (b + b')) * ((a + a') + (b + b')) = 0 := by linear_combination heq
  have hcase : a = b ∨ a = b' ∨ a = -b ∨ a = -b' := by
    rcases mul_eq_zero.mp hfac with h1 | h1
    · have h2 : (a - b) * (a - b') = 0 := by
        calc (a - b) * (a - b') = a * (a - b - b') + b * b' := by ring
          _ = a * (a - b - b') + a * a' := by rw [hbb, haa]
          _ = a * ((a + a') - (b + b')) := by ring
          _ = 0 := by rw [h1, mul_zero]
      rcases mul_eq_zero.mp h2 with h | h
      · left; linear_combination h
      · right; left; linear_combination h
    · have h2 : (a + b) * (a + b') = 0 := by
        calc (a + b) * (a + b') = a * (a + b + b') + b * b' := by ring
          _ = a * (a + b + b') + a * a' := by rw [hbb, haa]
          _ = a * ((a + a') + (b + b')) := by ring
          _ = 0 := by rw [h1, mul_zero]
      rcases mul_eq_zero.mp h2 with h | h
      · right; right; left; linear_combination h
      · right; right; right; linear_combination h
  have hsq_eq : g ^ (2 * k) = g ^ (2 * j) ∨ g ^ (2 * (k + j)) = 1 := by
    rcases hcase with h | h | h | h
    · left; apply Units.ext
      have hsq : a * a = b * b := by rw [h]
      have ha2 : (g ^ (2 * k) : (ZMod p)ˣ).val = a * a := by
        simp [a, two_mul, pow_add]
      have hb2 : (g ^ (2 * j) : (ZMod p)ˣ).val = b * b := by
        simp [b, two_mul, pow_add]
      rw [ha2, hb2, hsq]
    · right; apply Units.ext
      have hmul : a * b = 1 := by rw [h, mul_comm, hbb]
      have hab2 : (g ^ (2 * (k + j)) : (ZMod p)ˣ).val = (a * b) * (a * b) := by
        simp only [a, b, two_mul, pow_add, Units.val_mul]
      rw [hab2, hmul, one_mul]; rfl
    · left; apply Units.ext
      have hsq : a * a = b * b := by rw [h]; ring
      have ha2 : (g ^ (2 * k) : (ZMod p)ˣ).val = a * a := by
        simp [a, two_mul, pow_add]
      have hb2 : (g ^ (2 * j) : (ZMod p)ˣ).val = b * b := by
        simp [b, two_mul, pow_add]
      rw [ha2, hb2, hsq]
    · right; apply Units.ext
      have hmul : a * b = -1 := by rw [h]; linear_combination -hbb
      have hab2 : (g ^ (2 * (k + j)) : (ZMod p)ˣ).val = (a * b) * (a * b) := by
        simp only [a, b, two_mul, pow_add, Units.val_mul]
      rw [hab2, hmul]; simp
  rcases hsq_eq with h | h
  · rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hdiff : g ^ (2 * (j - k)) = 1 := by
        have : g ^ (2 * k) * g ^ (2 * (j - k)) = g ^ (2 * k) * 1 := by
          rw [← pow_add, mul_one, show 2 * k + 2 * (j - k) = 2 * j by omega, h]
        exact mul_left_cancel this
      have hdvd : orderOf g ∣ 2 * (j - k) := orderOf_dvd_of_pow_eq_one hdiff
      rw [hg] at hdvd
      have hq : q ∣ j - k := (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp hdvd
      have hle := Nat.le_of_dvd (by omega) hq
      omega
    · have hdiff : g ^ (2 * (k - j)) = 1 := by
        have : g ^ (2 * j) * g ^ (2 * (k - j)) = g ^ (2 * j) * 1 := by
          rw [← pow_add, mul_one, show 2 * j + 2 * (k - j) = 2 * k by omega, ← h]
        exact mul_left_cancel this
      have hdvd : orderOf g ∣ 2 * (k - j) := orderOf_dvd_of_pow_eq_one hdiff
      rw [hg] at hdvd
      have hq : q ∣ k - j := (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp hdvd
      have hle := Nat.le_of_dvd (by omega) hq
      omega
  · have hdvd : orderOf g ∣ 2 * (k + j) := orderOf_dvd_of_pow_eq_one h
    rw [hg] at hdvd
    have hq : q ∣ k + j := (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp hdvd
    have hle := Nat.le_of_dvd (by omega) hq
    omega

private lemma psi_PSL2_ge (hp2 : 2 < p) (q : ℕ) (hpq : p - 1 = 2 * q)
    (hq1 : 2 < q) (hq_odd : ¬ q ∣ 2) (g : (ZMod p)ˣ) (hg : orderOf g = 2 * q) :
    letI : Fintype (PSL2 p) := Fintype.ofFinite (PSL2 p)
    ((Finset.Icc 1 (q / 2)).filter (fun k => Nat.Coprime k q)).card * (p * (p + 1)) * q ≤
      psi (PSL2 p) := by
  classical
  let _instF : Fintype (PSL2 p) := Fintype.ofFinite (PSL2 p)
  let K : Finset ℕ := (Finset.Icc 1 (q / 2)).filter (fun k => Nat.Coprime k q)
  let U : Finset (PSL2 p) := K.biUnion (fun k => conjClass p (diagPSL p (g ^ k)))
  have hdisj : Set.PairwiseDisjoint (K : Set ℕ) (fun k => conjClass p (diagPSL p (g ^ k))) := by
    intro k hk j hj hne
    rw [Finset.mem_coe] at hk hj
    simp only [K, Finset.mem_filter, Finset.mem_Icc] at hk hj
    rw [Function.onFun, Finset.disjoint_left]
    intro y hyk hyj
    simp only [conjClass, Finset.mem_image, Finset.mem_univ, true_and] at hyk hyj
    obtain ⟨g1, rfl⟩ := hyk
    obtain ⟨g2, hg2⟩ := hyj
    have ht1 := trSq_conj p hp2 g1 (diagPSL p (g ^ k))
    have ht2 := trSq_conj p hp2 g2 (diagPSL p (g ^ j))
    rw [← hg2] at ht1
    exact trSq_disjoint p hp2 q g hg hk.1.1 hj.1.1 hk.1.2 hj.1.2 hne (ht1.symm.trans ht2)
  have hcardU : U.card = K.card * (p * (p + 1)) := by
    rw [Finset.card_biUnion hdisj]
    have hsum : ∑ k ∈ K, (conjClass p (diagPSL p (g ^ k))).card = ∑ _k ∈ K, (p * (p + 1)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [K, Finset.mem_filter] at hk
      exact card_conjClass_diag p hp2 q hpq hq1 hq_odd g hg k hk.2
    rw [hsum, Finset.sum_const, smul_eq_mul]
  have hordU : ∀ y ∈ U, orderOf y = q := by
    intro y hy
    simp only [U, Finset.mem_biUnion, K, Finset.mem_filter, conjClass, Finset.mem_image,
      Finset.mem_univ, true_and] at hy
    obtain ⟨k, ⟨_, hkc⟩, a, rfl⟩ := hy
    have hconj : orderOf ((MulAut.conj a).toMonoidHom (diagPSL p (g ^ k))) =
        orderOf (diagPSL p (g ^ k)) :=
      orderOf_injective (MulAut.conj a).toMonoidHom (MulAut.conj a).injective (diagPSL p (g ^ k))
    change orderOf ((MulAut.conj a).toMonoidHom (diagPSL p (g ^ k))) = q
    rw [hconj, orderOf_diagPSL_pow p hp2 q (by omega) g hg k hkc]
  have hle : ∑ y ∈ U, orderOf y ≤ psi (PSL2 p) := by
    unfold psi
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  rw [Finset.sum_const_nat hordU, hcardU] at hle
  exact hle

-- =====================================================================
-- Part 2: General solvable affine group Aff p H and product GSol
-- =====================================================================

private structure Aff (H : Subgroup (ZMod p)ˣ) : Type where
  a : ZMod p
  h : H

private noncomputable instance instFintypeAff (H : Subgroup (ZMod p)ˣ) : Fintype (Aff p H) := by
  classical
  exact Fintype.ofEquiv (ZMod p × H)
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => (x.a, x.h)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

private lemma card_Aff (H : Subgroup (ZMod p)ˣ) :
    Fintype.card (Aff p H) = p * Nat.card H := by
  classical
  have e : Aff p H ≃ ZMod p × H :=
    { toFun := fun x => (x.a, x.h)
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, ZMod.card, Nat.card_eq_fintype_card]

private instance instGroupAff (H : Subgroup (ZMod p)ˣ) : Group (Aff p H) where
  mul x y := ⟨x.a + (x.h.1 : ZMod p) * y.a, x.h * y.h⟩
  one := ⟨0, 1⟩
  inv x := ⟨-((x.h⁻¹.1 : ZMod p) * x.a), x.h⁻¹⟩
  mul_assoc x y z := by
    cases x with | mk ax hx =>
    cases y with | mk ay hy =>
    cases z with | mk az hz =>
    change Aff.mk (ax + (hx.1 : ZMod p) * ay + ((hx * hy).1 : ZMod p) * az) ((hx * hy) * hz) =
      Aff.mk (ax + (hx.1 : ZMod p) * (ay + (hy.1 : ZMod p) * az)) (hx * (hy * hz))
    congr 1
    · change ax + (hx.1 : ZMod p) * ay + (hx.1 : ZMod p) * (hy.1 : ZMod p) * az =
        ax + (hx.1 : ZMod p) * (ay + (hy.1 : ZMod p) * az)
      ring
    · exact mul_assoc hx hy hz
  one_mul x := by
    cases x with | mk ax hx =>
    change Aff.mk (0 + ((1 : H).1 : ZMod p) * ax) (1 * hx) = Aff.mk ax hx
    congr 1
    · change 0 + (1 : ZMod p) * ax = ax; ring
    · exact one_mul hx
  mul_one x := by
    cases x with | mk ax hx =>
    change Aff.mk (ax + (hx.1 : ZMod p) * 0) (hx * 1) = Aff.mk ax hx
    congr 1
    · ring
    · exact mul_one hx
  inv_mul_cancel x := by
    cases x with | mk ax hx =>
    change Aff.mk (-((hx⁻¹.1 : ZMod p) * ax) + (hx⁻¹.1 : ZMod p) * ax) (hx⁻¹ * hx) = Aff.mk 0 1
    congr 1
    · ring
    · exact inv_mul_cancel hx

private def affSnd (H : Subgroup (ZMod p)ˣ) : Aff p H →* H where
  toFun := Aff.h
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma isSolvable_Aff (H : Subgroup (ZMod p)ˣ) : Group.IsSolvable (Aff p H) := by
  have hcomm : ∀ x y : (affSnd p H).ker, x * y = y * x := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    apply Subtype.ext
    have hx1 : x.h = 1 := hx
    have hy1 : y.h = 1 := hy
    cases x with | mk ax gx =>
    cases y with | mk ay gy =>
    simp only at hx1 hy1
    subst hx1; subst hy1
    change Aff.mk (ax + ((1 : H).1 : ZMod p) * ay) (1 * 1) =
      Aff.mk (ay + ((1 : H).1 : ZMod p) * ax) (1 * 1)
    congr 1
    change ax + (1 : ZMod p) * ay = ay + (1 : ZMod p) * ax
    ring
  haveI : Group.IsSolvable (affSnd p H).ker := Group.isSolvable_of_comm hcomm
  exact Group.isSolvable_of_ker_le_range (affSnd p H).ker.subtype (affSnd p H) (by simp)

private lemma aff_pow (H : Subgroup (ZMod p)ˣ) (x : Aff p H) (n : ℕ) :
    x ^ n = ⟨(∑ i ∈ Finset.range n, (x.h.1 : ZMod p) ^ i) * x.a, x.h ^ n⟩ := by
  induction n with
  | zero =>
    change (1 : Aff p H) = Aff.mk ((∑ i ∈ Finset.range 0, (x.h.1 : ZMod p) ^ i) * x.a) (x.h ^ 0)
    simp only [Finset.range_zero, Finset.sum_empty, zero_mul, pow_zero]
    rfl
  | succ n ih =>
    rw [pow_succ', ih]
    change Aff.mk (x.a + (x.h.1 : ZMod p) *
        ((∑ i ∈ Finset.range n, (x.h.1 : ZMod p) ^ i) * x.a)) (x.h * x.h ^ n) =
      Aff.mk ((∑ i ∈ Finset.range (n + 1), (x.h.1 : ZMod p) ^ i) * x.a) (x.h ^ (n + 1))
    congr 1
    · rw [Finset.sum_range_succ', pow_zero, add_mul, one_mul, add_comm]
      congr 1
      rw [← mul_assoc, Finset.mul_sum]
      refine congr_arg (· * x.a) (Finset.sum_congr rfl fun i _ => ?_)
      rw [pow_succ']
    · rw [pow_succ']

private lemma aff_pow_p_of_h_eq_one (H : Subgroup (ZMod p)ˣ) (x : Aff p H) (hx : x.h = 1) :
    x ^ p = 1 := by
  rw [aff_pow, hx]
  have h1 : ((1 : H).1 : ZMod p) = 1 := rfl
  have hsum : (∑ i ∈ Finset.range p, ((1 : H).1 : ZMod p) ^ i) = 0 := by
    simp only [h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      CharP.cast_eq_zero]
  change Aff.mk ((∑ i ∈ Finset.range p, ((1 : H).1 : ZMod p) ^ i) * x.a) ((1 : H) ^ p) = Aff.mk 0 1
  rw [hsum, zero_mul, one_pow]

private lemma aff_pow_m_of_h_ne_one (H : Subgroup (ZMod p)ˣ) (m : ℕ) (hm : Nat.card H = m)
    (x : Aff p H) (hx : x.h ≠ 1) : x ^ m = 1 := by
  classical
  have hpowH : x.h ^ m = 1 := by
    rw [← hm, Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  rw [aff_pow, hpowH]
  have hu : (x.h.1 : ZMod p) ^ m = 1 := by
    have := congr_arg (fun y : H => (y.1 : ZMod p)) hpowH
    simpa using this
  have hne : (x.h.1 : ZMod p) - 1 ≠ 0 := by
    intro h0
    apply hx
    apply Subtype.ext
    apply Units.ext
    change (x.h.1 : ZMod p) = 1
    linear_combination h0
  have hgeom : ((x.h.1 : ZMod p) - 1) * ∑ i ∈ Finset.range m, (x.h.1 : ZMod p) ^ i = 0 := by
    rw [mul_comm, geom_sum_mul, hu, sub_self]
  have hsum : ∑ i ∈ Finset.range m, (x.h.1 : ZMod p) ^ i = 0 :=
    (mul_eq_zero.mp hgeom).resolve_left hne
  change Aff.mk ((∑ i ∈ Finset.range m, (x.h.1 : ZMod p) ^ i) * x.a) 1 = Aff.mk 0 1
  rw [hsum, zero_mul]

private abbrev AbRest (A B : ℕ) : Type :=
  Multiplicative (Fin A → ZMod 2) × Multiplicative (Fin B → ZMod 3)

private lemma abRest_pow_six (A B : ℕ) (y : AbRest A B) : y ^ 6 = 1 := by
  rcases y with ⟨y2, y3⟩
  apply Prod.ext
  · change Multiplicative.ofAdd ((6 : ℕ) • Multiplicative.toAdd y2) = Multiplicative.ofAdd 0
    congr 1; ext i
    change (6 : ℕ) • Multiplicative.toAdd y2 i = 0
    rw [nsmul_eq_mul, show ((6 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
  · change Multiplicative.ofAdd ((6 : ℕ) • Multiplicative.toAdd y3) = Multiplicative.ofAdd 0
    congr 1; ext i
    change (6 : ℕ) • Multiplicative.toAdd y3 i = 0
    rw [nsmul_eq_mul, show ((6 : ℕ) : ZMod 3) = 0 by decide, zero_mul]

private lemma card_AbRest (A B : ℕ) : Fintype.card (AbRest A B) = 2 ^ A * 3 ^ B := by
  simp [AbRest, Fintype.card_prod, Fintype.card_pi, ZMod.card]

private lemma psi_GSol_le (H : Subgroup (ZMod p)ˣ) (m A B : ℕ) (hm : Nat.card H = m) (hm1 : 1 ≤ m) :
    psi (Aff p H × AbRest A B) ≤
      2 ^ A * 3 ^ B * (p * (6 * p) + p * (m - 1) * (6 * m)) := by
  classical
  have hp_pos : 0 < p := hp.out.pos
  have hord_eq : ∀ (x : Aff p H) (y : AbRest A B), x.h = 1 → orderOf (x, y) ≤ 6 * p := by
    intro x y hx
    apply orderOf_le_of_pow_eq_one (by omega)
    rw [Prod.pow_def, mul_comm 6 p, pow_mul, aff_pow_p_of_h_eq_one p H x hx, one_pow,
      mul_comm p 6, pow_mul, abRest_pow_six A B y, one_pow]
    rfl
  have hord_ne : ∀ (x : Aff p H) (y : AbRest A B), x.h ≠ 1 → orderOf (x, y) ≤ 6 * m := by
    intro x y hx
    apply orderOf_le_of_pow_eq_one (by omega)
    rw [Prod.pow_def, mul_comm 6 m, pow_mul, aff_pow_m_of_h_ne_one p H m hm x hx, one_pow,
      mul_comm m 6, pow_mul, abRest_pow_six A B y, one_pow]
    rfl
  unfold psi
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x : Aff p H,
      ∑ y : AbRest A B, orderOf (x, y) ≤
        if x.h = 1 then Fintype.card (AbRest A B) * (6 * p)
        else Fintype.card (AbRest A B) * (6 * m) := by
    intro x
    split_ifs with hx
    · calc ∑ y : AbRest A B, orderOf (x, y) ≤ ∑ _y : AbRest A B, (6 * p) :=
            Finset.sum_le_sum fun y _ => hord_eq x y hx
        _ = Fintype.card (AbRest A B) * (6 * p) := by simp
    · calc ∑ y : AbRest A B, orderOf (x, y) ≤ ∑ _y : AbRest A B, (6 * m) :=
            Finset.sum_le_sum fun y _ => hord_ne x y hx
        _ = Fintype.card (AbRest A B) * (6 * m) := by simp
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hinner x
  let s1 : Finset (Aff p H) := Finset.univ.filter (fun x : Aff p H => x.h = 1)
  let s2 : Finset (Aff p H) := Finset.univ.filter (fun x : Aff p H => x.h ≠ 1)
  have hunion : s1 ∪ s2 = Finset.univ := by ext x; simp [s1, s2, em]
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [s1, s2, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
  have hs1 : s1.card = p := by
    have himg : (Finset.univ : Finset (ZMod p)).image (fun a => Aff.mk (H := H) a 1) = s1 := by
      ext ⟨a, h⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and, s1, Finset.mem_filter]
      constructor
      · rintro ⟨a', h'⟩; cases h'; rfl
      · intro hh; exact ⟨a, by subst hh; rfl⟩
    rw [← himg, Finset.card_image_of_injective]
    · simp [ZMod.card]
    · intro a b hab; cases hab; rfl
  have hs2 : s2.card = p * (m - 1) := by
    have htot : s1.card + s2.card = Fintype.card (Aff p H) := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    rw [hs1, card_Aff p H, hm] at htot
    have hpm : p + p * (m - 1) = p * m := by
      calc p + p * (m - 1) = p * 1 + p * (m - 1) := by ring
        _ = p * (1 + (m - 1)) := by rw [← mul_add]
        _ = p * m := by rw [Nat.add_sub_cancel' hm1]
    omega
  have hrhs : (∑ x : Aff p H, if x.h = 1 then Fintype.card (AbRest A B) * (6 * p)
        else Fintype.card (AbRest A B) * (6 * m)) =
      s1.card * (Fintype.card (AbRest A B) * (6 * p)) +
      s2.card * (Fintype.card (AbRest A B) * (6 * m)) := by
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    · rw [Finset.sum_congr rfl fun x hx => if_pos (Finset.mem_filter.mp hx).2,
        Finset.sum_const, smul_eq_mul]
    · rw [Finset.sum_congr rfl fun x hx => if_neg (Finset.mem_filter.mp hx).2,
        Finset.sum_const, smul_eq_mul]
  rw [hrhs, hs1, hs2, card_AbRest A B] at hsum
  calc ∑ x : Aff p H, ∑ y : AbRest A B, orderOf (x, y)
      ≤ p * (2 ^ A * 3 ^ B * (6 * p)) + p * (m - 1) * (2 ^ A * 3 ^ B * (6 * m)) := hsum
    _ = 2 ^ A * 3 ^ B * (p * (6 * p) + p * (m - 1) * (6 * m)) := by ring

end GeneralPrime

-- =====================================================================
-- Part 3: Concrete instantiation at p = 524287 = 2^19 - 1
-- =====================================================================

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModAux fuel b (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * b) % m

private lemma powModAux_cast (fuel b e m : ℕ) (h : e < 2 ^ fuel) :
    ((powModAux fuel b e m : ℕ) : ZMod m) = (b : ZMod m) ^ e := by
  induction fuel generalizing e with
  | zero =>
    have he : e = 0 := by simp at h; omega
    subst he
    simp [powModAux, ZMod.natCast_mod]
  | succ fuel ih =>
    unfold powModAux
    split_ifs with he hpar
    · subst he; simp [ZMod.natCast_mod]
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at h; omega
      have hih := ih (e / 2) hlt
      rw [ZMod.natCast_mod]
      push_cast
      rw [hih, ← pow_add, ← two_mul, show 2 * (e / 2) = e by omega]
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at h; omega
      have hih := ih (e / 2) hlt
      rw [ZMod.natCast_mod]
      push_cast
      rw [ZMod.natCast_mod]
      push_cast
      rw [hih, ← pow_add, ← two_mul, ← pow_succ, show 2 * (e / 2) + 1 = e by omega]

private lemma prime_dvd_524286 {r : ℕ} (hr : r.Prime) (hd : r ∣ 524286) :
    r = 2 ∨ r = 3 ∨ r = 7 ∨ r = 19 ∨ r = 73 := by
  have hf : (524286 : ℕ) = 2 * 3 ^ 3 * 7 * 19 * 73 := by norm_num
  rw [hf] at hd
  rcases hr.dvd_mul.mp hd with hd | h73
  · rcases hr.dvd_mul.mp hd with hd | h19
    · rcases hr.dvd_mul.mp hd with hd | h7
      · rcases hr.dvd_mul.mp hd with h2 | h3
        · left; exact (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h2
        · right; left
          exact (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow h3)
      · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h7
    · right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h19
  · right; right; right; right; exact (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h73

private lemma three_pow_524286 : ((3 : ℕ) : ZMod 524287) ^ 524286 = 1 := by
  rw [← powModAux_cast 20 3 524286 524287 (by norm_num)]
  have hv : powModAux 20 3 524286 524287 = 1 := by decide
  rw [hv]; rfl

private lemma three_pow_div_prime_ne_one (r : ℕ) (hr : r.Prime) (hd : r ∣ 524286) :
    ((3 : ℕ) : ZMod 524287) ^ (524286 / r) ≠ 1 := by
  rcases prime_dvd_524286 hr hd with rfl | rfl | rfl | rfl | rfl
  · rw [← powModAux_cast 20 3 (524286 / 2) 524287 (by norm_num)]
    have hv : powModAux 20 3 (524286 / 2) 524287 = 524286 := by decide
    rw [hv]; decide
  · rw [← powModAux_cast 20 3 (524286 / 3) 524287 (by norm_num)]
    have hv : powModAux 20 3 (524286 / 3) 524287 = 69492 := by decide
    rw [hv]; decide
  · rw [← powModAux_cast 20 3 (524286 / 7) 524287 (by norm_num)]
    have hv : powModAux 20 3 (524286 / 7) 524287 = 255704 := by decide
    rw [hv]; decide
  · rw [← powModAux_cast 20 3 (524286 / 19) 524287 (by norm_num)]
    have hv : powModAux 20 3 (524286 / 19) 524287 = 256 := by decide
    rw [hv]; decide
  · rw [← powModAux_cast 20 3 (524286 / 73) 524287 (by norm_num)]
    have hv : powModAux 20 3 (524286 / 73) 524287 = 117005 := by decide
    rw [hv]; decide

private lemma prime_524287 : Nat.Prime 524287 :=
  lucas_primality 524287 ((3 : ℕ) : ZMod 524287) three_pow_524286 three_pow_div_prime_ne_one

private lemma totient_262143 : Nat.totient 262143 = 139968 := by
  have hQ : (262143 : ℕ) = 3 ^ 3 * (7 * (19 * 73)) := by norm_num
  rw [hQ, Nat.totient_mul (by decide), Nat.totient_mul (by decide), Nat.totient_mul (by decide),
    Nat.totient_prime_pow (by decide : Nat.Prime 3) (by decide : 0 < 3),
    Nat.totient_prime (by decide : Nat.Prime 7),
    Nat.totient_prime (by decide : Nat.Prime 19),
    Nat.totient_prime (by decide : Nat.Prime 73)]
  norm_num

private lemma card_half_coprime_262143 :
    ((Finset.Icc 1 (262143 / 2)).filter (fun k => Nat.Coprime k 262143)).card = 69984 := by
  let S1 := (Finset.Icc 1 (262143 / 2)).filter (fun k => Nat.Coprime k 262143)
  let S2 := (Finset.Icc (262143 / 2 + 1) (262143 - 1)).filter (fun k => Nat.Coprime k 262143)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega
  have hunion : S1 ∪ S2 = (Finset.range 262143).filter (fun k => Nat.Coprime k 262143) := by
    ext k
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro (⟨⟨_, _⟩, hc⟩ | ⟨⟨_, _⟩, hc⟩) <;> exact ⟨by omega, hc⟩
    · rintro ⟨hlt, hc⟩
      have hk0 : k ≠ 0 := by
        rintro rfl; rw [Nat.coprime_zero_left] at hc; exact (by decide : 262143 ≠ 1) hc
      by_cases h : k ≤ 262143 / 2
      · left; exact ⟨⟨by omega, h⟩, hc⟩
      · right; exact ⟨⟨by omega, by omega⟩, hc⟩
  have hcard_eq : S2.card = S1.card := by
    have himg : S1.image (fun k => 262143 - k) = S2 := by
      ext m
      simp only [Finset.mem_image, S1, S2, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨k, ⟨⟨hk1, hk2⟩, hkc⟩, rfl⟩
        exact ⟨⟨by omega, by omega⟩, (Nat.coprime_self_sub_left (by omega)).mpr hkc⟩
      · rintro ⟨⟨hm1, hm2⟩, hmc⟩
        exact ⟨262143 - m, ⟨⟨by omega, by omega⟩,
          (Nat.coprime_self_sub_left (by omega)).mpr hmc⟩, by omega⟩
    rw [← himg, Finset.card_image_of_injOn]
    intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    simp only [S1, Finset.mem_filter, Finset.mem_Icc] at ha hb
    dsimp only at hab
    omega
  have htot : (S1 ∪ S2).card = Nat.totient 262143 := by
    rw [hunion, Nat.totient_eq_card_coprime]
    apply congr_arg Finset.card
    ext k
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => Nat.coprime_comm
  rw [Finset.card_union_of_disjoint hdisj, hcard_eq, totient_262143] at htot
  change S1.card = 69984
  omega

private lemma three_ne_zero_524287 : ((3 : ℕ) : ZMod 524287) ≠ 0 := by decide

theorem result : ¬ (type_of% @OMA.S_oeis_a337705.main) := by
  intro hmain
  have : Fact (Nat.Prime 524287) := ⟨prime_524287⟩
  let g : (ZMod 524287)ˣ := Units.mk0 ((3 : ℕ) : ZMod 524287) three_ne_zero_524287
  have hg : orderOf g = 2 * 262143 := by
    have h1 : orderOf g = orderOf ((3 : ℕ) : ZMod 524287) :=
      (orderOf_injective (Units.coeHom (ZMod 524287)) Units.val_injective g).symm
    have h2 : orderOf ((3 : ℕ) : ZMod 524287) = 524286 :=
      orderOf_eq_of_pow_and_pow_div_prime (by decide) three_pow_524286 three_pow_div_prime_ne_one
    rw [h1, h2]
  let H : Subgroup (ZMod 524287)ˣ := Subgroup.zpowers (g ^ 54)
  have hH : Nat.card H = 9709 := by
    rw [Nat.card_zpowers, orderOf_pow, hg]
    norm_num
  let _instFin : Fintype (PSL2 524287) := Fintype.ofFinite (PSL2 524287)
  have hS_card : Fintype.card (PSL2 524287) = 524287 * 262143 * 524288 := by
    have h := card_PSL2 524287 (by decide)
    rw [Nat.card_eq_fintype_card] at h
    omega
  have hG_card : Fintype.card (Aff 524287 H × AbRest 19 3) = 524287 * 262143 * 524288 := by
    rw [Fintype.card_prod, card_Aff 524287 H, card_AbRest 19 3, hH]
    norm_num
  have : Group.IsSolvable (Aff 524287 H) := isSolvable_Aff 524287 H
  have hsolv : Group.IsSolvable (Aff 524287 H × AbRest 19 3) := inferInstance
  have hlt := hmain (PSL2 524287) (Aff 524287 H × AbRest 19 3)
    (simple_PSL2 524287 (by decide)) (noncomm_PSL2 524287 (by decide)) hsolv
    (hS_card.trans hG_card.symm)
  have hge := psi_PSL2_ge 524287 (by decide) 262143 (by decide) (by decide) (by decide) g hg
  rw [card_half_coprime_262143] at hge
  have hle := psi_GSol_le 524287 H 9709 19 3 hH (by decide)
  have hge' : 5042849805603881091072 ≤ psi (PSL2 524287) := by
    have hnum : 69984 * (524287 * (524287 + 1)) * 262143 = 5042849805603881091072 := by norm_num
    rw [← hnum]; exact hge
  have hle' : psi (Aff 524287 H × AbRest 19 3) ≤ 4220533292327211368448 := by
    have hnum : 2 ^ 19 * 3 ^ 3 * (524287 * (6 * 524287) + 524287 * (9709 - 1) * (6 * 9709)) =
        4220533292327211368448 := by norm_num
    rw [← hnum]; exact hle
  omega

end OMA.A337705Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a337705.main) :=
  OMA.A337705Disproof.result
