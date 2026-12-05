import OMAStatements.S_mo_351392
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace OMA.S_mo_351392

open ValuativeRel
open Matrix (det trace)

variable {F : Type*} [Field F] [ValuativeRel F]

private abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

private noncomputable abbrev inclusion : (Integers F) →+* F := (Integers F).toSubring.subtype

private noncomputable abbrev liftGL :
    Matrix.GeneralLinearGroup (Fin 2) (Integers F) →*
      Matrix.GeneralLinearGroup (Fin 2) F :=
  Matrix.GeneralLinearGroup.map inclusion

private theorem val_scale (γ : (ValueGroupWithZero F)ˣ) :
    valuation F (scale γ) = (γ : ValueGroupWithZero F) :=
  Classical.choose_spec (valuation_surjective (γ : ValueGroupWithZero F))

private theorem scale_ne_zero (γ : (ValueGroupWithZero F)ˣ) : scale γ ≠ 0 := by
  intro h
  exact γ.ne_zero (by simpa only [h, map_zero] using (val_scale γ).symm)

private theorem val_int (x : Integers F) : valuation F (x : F) ≤ 1 := x.property

private theorem val_div_le {x : F} (γ : (ValueGroupWithZero F)ˣ)
    (hx : valuation F x ≤ (γ : ValueGroupWithZero F)) : valuation F (x / scale γ) ≤ 1 := by
  rw [map_div₀, val_scale, div_le_iff₀ (pos_iff_ne_zero.mpr γ.ne_zero), one_mul]
  exact hx

private theorem val_div_eq {x : F} (γ : (ValueGroupWithZero F)ˣ)
    (hx : valuation F x = (γ : ValueGroupWithZero F)) : valuation F (x / scale γ) = 1 := by
  rw [map_div₀, val_scale, hx, div_self γ.ne_zero]

private theorem coset_eq {x y : F} :
    (QuotientAddGroup.mk x : ScalarCoset F) = QuotientAddGroup.mk y ↔
      valuation F (y - x) ≤ 1 := by
  rw [QuotientAddGroup.eq]
  change valuation F (-x + y) ≤ 1 ↔ _
  rw [sub_eq_neg_add]

omit [ValuativeRel F] in
private theorem shift_intertwines {A B P : Mat F} (h : A * P = P * B) (a : F) :
    (A - a • 1) * P = P * (B - a • 1) := by
  rw [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, h]

omit [ValuativeRel F] in
private theorem unshift_intertwines {A B P : Mat F} (h : A * P = P * B)
    (a b : F) : (b • (a • 1 + A)) * P = P * (b • (a • 1 + B)) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.smul_mul,
    Matrix.mul_smul, one_mul, mul_one, h]

private theorem inv_mul_lift (P : Matrix.GeneralLinearGroup (Fin 2) (Integers F)) :
    (liftGL P⁻¹).val * (liftGL P).val = 1 := by
  change (liftGL P⁻¹ * liftGL P).val = (1 : Matrix.GeneralLinearGroup (Fin 2) F).val
  rw [← map_mul, inv_mul_cancel, map_one]

private theorem mul_inv_lift (P : Matrix.GeneralLinearGroup (Fin 2) (Integers F)) :
    (liftGL P).val * (liftGL P⁻¹).val = 1 := by
  change (liftGL P * liftGL P⁻¹).val = (1 : Matrix.GeneralLinearGroup (Fin 2) F).val
  rw [← map_mul, mul_inv_cancel, map_one]

private theorem conjugate_symm {A B : Mat F} (h : IntegralConjugate A B) :
    IntegralConjugate B A := by
  obtain ⟨P, h⟩ := h
  change A * (liftGL P).val = (liftGL P).val * B at h
  refine ⟨P⁻¹, ?_⟩
  change B * (liftGL P⁻¹).val = (liftGL P⁻¹).val * A
  calc
    B * (liftGL P⁻¹).val =
        (liftGL P⁻¹).val * (((liftGL P).val * B) * (liftGL P⁻¹).val) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, inv_mul_lift, one_mul]
    _ = (liftGL P⁻¹).val * A := by
      rw [← h, Matrix.mul_assoc A, mul_inv_lift, mul_one]

private theorem conjugate_trans {A B C : Mat F} (hAB : IntegralConjugate A B)
    (hBC : IntegralConjugate B C) : IntegralConjugate A C := by
  obtain ⟨P, hP⟩ := hAB
  obtain ⟨Q, hQ⟩ := hBC
  change A * (liftGL P).val = (liftGL P).val * B at hP
  change B * (liftGL Q).val = (liftGL Q).val * C at hQ
  refine ⟨P * Q, ?_⟩
  change A * (liftGL (P * Q)).val = (liftGL (P * Q)).val * C
  rw [map_mul, Matrix.GeneralLinearGroup.coe_mul, ← Matrix.mul_assoc, hP, Matrix.mul_assoc,
    hQ, ← Matrix.mul_assoc]

private theorem intertwine_invariants {A B : Mat F}
    (P : Matrix.GeneralLinearGroup (Fin 2) (Integers F))
    (h : A * (liftGL P).val = (liftGL P).val * B) : trace A = trace B ∧ det A = det B := by
  have hsim : (liftGL P⁻¹).val * A * (liftGL P).val = B := by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, inv_mul_lift, one_mul]
  constructor
  · rw [← hsim, Matrix.trace_mul_comm, ← Matrix.mul_assoc, mul_inv_lift, one_mul]
  · have hd := congrArg det h
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm (det (liftGL P).val) (det B)] at hd
    exact mul_right_cancel₀ (Matrix.GeneralLinearGroup.det_ne_zero (liftGL P)) hd

private def Bounded (A : Mat F) (δ : ValueGroupWithZero F) : Prop :=
  ∀ i j, valuation F (A i j) ≤ δ

private theorem bounded_mul {A B : Mat F} {δ ε : ValueGroupWithZero F}
    (hA : Bounded A δ) (hB : Bounded B ε) : Bounded (A * B) (δ * ε) := by
  intro i j
  rw [Matrix.mul_apply]
  refine (valuation F).map_sum_le fun k _ => ?_
  rw [map_mul]
  exact mul_le_mul' (hA i k) (hB k j)

private def Close (A : Mat F) (a : F) (δ : ValueGroupWithZero F) : Prop :=
  Bounded (A - a • 1) δ

private theorem close_conj {A B : Mat F} (h : IntegralConjugate A B)
    {a : F} {δ : ValueGroupWithZero F} (hA : Close A a δ) : Close B a δ := by
  obtain ⟨P, hP⟩ := h
  change A * (liftGL P).val = (liftGL P).val * B at hP
  have hBound (Q : Matrix.GeneralLinearGroup (Fin 2) (Integers F)) :
      Bounded (liftGL Q).val 1 := fun i j => val_int (Q.val i j)
  have heq : (liftGL P⁻¹).val * ((A - a • 1) * (liftGL P).val) = B - a • 1 := by
    rw [shift_intertwines hP, ← Matrix.mul_assoc, inv_mul_lift, one_mul]
  unfold Close
  rw [← heq]
  simpa only [mul_one, one_mul] using bounded_mul (hBound P⁻¹) (bounded_mul hA (hBound P))

private def cyclicBasis {R : Type*} [CommRing R] (N : Mat R) (x y : R) : Mat R :=
  !![x, N 0 0 * x + N 0 1 * y; y, N 1 0 * x + N 1 1 * y]

private theorem cyclicBasis_spec {R : Type*} [CommRing R] (N : Mat R) (x y : R) :
    N * cyclicBasis N x y = cyclicBasis N x y * companion (trace N) (det N) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cyclicBasis, companion, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
      Matrix.det_fin_two] <;> ring

private theorem exists_cyclicBasis (N : Mat (Integers F))
    (h : valuation F (N 1 0 : F) = 1 ∨ valuation F (N 0 1 : F) = 1 ∨
      valuation F ((N 1 1 : F) - N 0 0) = 1) :
    ∃ x y : Integers F, IsUnit (det (cyclicBasis N x y)) := by
  have unit_iff (z : Integers F) : IsUnit z ↔ valuation F (z : F) = 1 :=
    (Valuation.valuationSubring.integers (valuation F)).isUnit_iff_valuation_eq_one
  by_cases h10 : valuation F (N 1 0 : F) = 1
  · refine ⟨1, 0, (unit_iff _).2 ?_⟩
    simpa [cyclicBasis, Matrix.det_fin_two] using h10
  by_cases h01 : valuation F (N 0 1 : F) = 1
  · refine ⟨0, 1, (unit_iff _).2 ?_⟩
    simpa [cyclicBasis, Matrix.det_fin_two] using h01
  have hd : valuation F ((N 1 1 : F) - N 0 0) = 1 := h.resolve_left h10 |>.resolve_left h01
  have hs : valuation F ((N 1 0 : F) - N 0 1) < 1 := by
    exact ((valuation F).map_sub _ _).trans_lt (max_lt (lt_of_le_of_ne (val_int _) h10)
      (lt_of_le_of_ne (val_int _) h01))
  refine ⟨1, 1, (unit_iff _).2 ?_⟩
  have heq : (N 1 0 : F) + N 1 1 - (N 0 0 + N 0 1) =
      ((N 1 1 : F) - N 0 0) + ((N 1 0 : F) - N 0 1) := by ring
  simpa [cyclicBasis, Matrix.det_fin_two, heq] using
    (((valuation F).map_add_eq_of_lt_left (hd ▸ hs)).trans hd)

private theorem exists_representative (A : Mat F) :
    ∃ B : Mat F, IsRepresentative B ∧ IntegralConjugate A B := by
  let g := max (valuation F (A 1 0))
    (max (valuation F (A 0 1)) (valuation F (A 1 1 - A 0 0)))
  have h10 : valuation F (A 1 0) ≤ g := le_max_left _ _
  have h01 : valuation F (A 0 1) ≤ g := (le_max_left _ _).trans (le_max_right _ _)
  have hd : valuation F (A 1 1 - A 0 0) ≤ g := (le_max_right _ _).trans (le_max_right _ _)
  by_cases hg : g = 0
  · have z10 : A 1 0 = 0 := (valuation F).zero_iff.mp (le_zero_iff.mp (hg ▸ h10))
    have z01 : A 0 1 = 0 := (valuation F).zero_iff.mp (le_zero_iff.mp (hg ▸ h01))
    have zd : A 1 1 = A 0 0 :=
      sub_eq_zero.mp ((valuation F).zero_iff.mp (le_zero_iff.mp (hg ▸ hd)))
    have hA : A = A 0 0 • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, smul_eq_mul, z01, z10, zd]
    refine ⟨A, Or.inl ⟨_, hA⟩, 1, ?_⟩
    change A * (liftGL 1).val = (liftGL 1).val * A
    simp
  let γ := Units.mk0 g hg
  let b : F := scale γ
  let q : ScalarCoset F := QuotientAddGroup.mk (A 0 0 / b)
  let X : Mat F := b⁻¹ • A - q.out • 1
  have shift : valuation F (A 0 0 / b - q.out) ≤ 1 :=
    coset_eq.mp (QuotientAddGroup.out_eq' q)
  have hdiag : valuation F ((A 1 1 - A 0 0) / b) ≤ 1 := val_div_le γ hd
  have hdiag_eq : A 1 1 / b - q.out =
      (A 1 1 - A 0 0) / b + (A 0 0 / b - q.out) := by rw [sub_div]; ring
  have entry (i j : Fin 2) : X i j = A i j / b - (q.out • (1 : Mat F)) i j := by
    simp only [X, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have x00 : X 0 0 = A 0 0 / b - q.out := by simp [entry, Matrix.smul_apply, smul_eq_mul]
  have x10 : X 1 0 = A 1 0 / b := by simp [entry, Matrix.smul_apply, smul_eq_mul]
  have x01 : X 0 1 = A 0 1 / b := by simp [entry, Matrix.smul_apply, smul_eq_mul]
  have x11 : X 1 1 = A 1 1 / b - q.out := by simp [entry, Matrix.smul_apply, smul_eq_mul]
  have xdiff : X 1 1 - X 0 0 = (A 1 1 - A 0 0) / b := by
    rw [x00, x11, hdiag_eq]
    ring
  have hX : Bounded X 1 := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact x00 ▸ shift
    · exact x01 ▸ val_div_le γ h01
    · exact x10 ▸ val_div_le γ h10
    · change valuation F (X 1 1) ≤ 1
      rw [x11, hdiag_eq]
      exact ((valuation F).map_add _ _).trans (max_le hdiag shift)
  let N : Mat (Integers F) := fun i j => ⟨X i j, hX i j⟩
  have hgCases : valuation F (A 1 0) = g ∨ valuation F (A 0 1) = g ∨
      valuation F (A 1 1 - A 0 0) = g := by
    change _ = max _ (max _ _) ∨ _ = max _ (max _ _) ∨ _ = max _ (max _ _)
    rcases le_total (valuation F (A 1 0))
      (max (valuation F (A 0 1)) (valuation F (A 1 1 - A 0 0))) with h | h
    · rw [max_eq_right h]
      rcases le_total (valuation F (A 0 1)) (valuation F (A 1 1 - A 0 0)) with h' | h'
      · exact Or.inr (Or.inr (max_eq_right h').symm)
      · exact Or.inr (Or.inl (max_eq_left h').symm)
    · exact Or.inl (max_eq_left h).symm
  have hunit : valuation F (N 1 0 : F) = 1 ∨ valuation F (N 0 1 : F) = 1 ∨
      valuation F ((N 1 1 : F) - N 0 0) = 1 := by
    change valuation F (X 1 0) = 1 ∨ valuation F (X 0 1) = 1 ∨
      valuation F (X 1 1 - X 0 0) = 1
    rw [x10, x01, xdiff]
    rcases hgCases with h | h | h
    · exact Or.inl (val_div_eq γ h)
    · exact Or.inr (Or.inl (val_div_eq γ h))
    · exact Or.inr (Or.inr (val_div_eq γ h))
  obtain ⟨x, y, hdet⟩ := exists_cyclicBasis N hunit
  let P := Matrix.GeneralLinearGroup.mk'' (cyclicBasis N x y) hdet
  refine ⟨normalForm γ q (trace N) (det N), Or.inr ⟨γ, q, _, _, rfl⟩, P, ?_⟩
  have map_companion :
      (companion (trace N) (det N)).map inclusion =
        companion (↑(trace N) : F) (↑(det N) : F) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [companion, Matrix.map_apply] <;> rfl
  have hP := congrArg (RingHom.mapMatrix inclusion) (cyclicBasis_spec N x y)
  rw [map_mul, map_mul] at hP
  change X * (liftGL P).val =
    (liftGL P).val * (companion (trace N) (det N)).map inclusion at hP
  rw [map_companion] at hP
  have hA : b • (q.out • 1 + X) = A := by
    have hcancel : q.out • (1 : Mat F) + X = b⁻¹ • A := by
      dsimp only [X]
      abel
    rw [hcancel, smul_smul, mul_inv_cancel₀ (scale_ne_zero γ), one_smul]
  change A * (liftGL P).val = (liftGL P).val * normalForm γ q (trace N) (det N)
  simpa only [hA, normalForm] using unshift_intertwines hP q.out b

private theorem close_normalForm (γ : (ValueGroupWithZero F)ˣ) (q : ScalarCoset F)
    (t d : Integers F) (a : F) (δ : ValueGroupWithZero F) :
    Close (normalForm γ q t d) a δ ↔
      (γ : ValueGroupWithZero F) ≤ δ ∧ valuation F (scale γ * q.out - a) ≤ δ := by
  constructor
  · intro h
    constructor
    · simpa [normalForm, companion, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, val_scale] using h 1 0
    · simpa [normalForm, companion, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul] using h 0 0
  · rintro ⟨hγ, ha⟩
    have hb (x : Integers F) : valuation F (scale γ * (x : F)) ≤ δ := by
      rw [map_mul, val_scale]
      exact (mul_le_mul' (le_refl (γ : ValueGroupWithZero F)) (val_int x)).trans
        (by simpa using hγ)
    have hlast : scale γ * (q.out + (t : F)) - a =
        (scale γ * q.out - a) + scale γ * t := by ring
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [normalForm, companion, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul] using ha
    · simpa [normalForm, companion, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, mul_neg] using hb d
    · simpa [normalForm, companion, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, val_scale] using hγ
    · have hval : valuation F (scale γ * (q.out + (t : F)) - a) ≤ δ := by
        rw [hlast]
        exact ((valuation F).map_add _ _).trans (max_le ha (hb t))
      simpa [normalForm, companion, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, mul_add] using hval

private theorem scalar_conjugate {B : Mat F} (a : F)
    (h : IntegralConjugate (a • 1) B) : B = a • 1 := by
  obtain ⟨P, h⟩ := h
  change (a • 1) * (liftGL P).val = (liftGL P).val * B at h
  have hp : (liftGL P).val * (a • 1) = (liftGL P).val * B := by
    simpa only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one] using h
  have eq := congrArg (fun M : Mat F => (liftGL P⁻¹).val * M) hp
  simpa only [← Matrix.mul_assoc, inv_mul_lift, one_mul] using eq.symm

private theorem eq_of_normalForms
    {γ γ' : (ValueGroupWithZero F)ˣ} {q q' : ScalarCoset F}
    {t d t' d' : Integers F}
    (h : IntegralConjugate (normalForm γ q t d) (normalForm γ' q' t' d')) :
    normalForm γ q t d = normalForm γ' q' t' d' := by
  have self_close (g : (ValueGroupWithZero F)ˣ) (r : ScalarCoset F) (x y : Integers F) :
      Close (normalForm g r x y) (scale g * r.out) g :=
    (close_normalForm g r x y _ _).2 ⟨le_rfl, by simp⟩
  have hle := (close_normalForm γ' q' t' d' _ _).1
    (close_conj h (self_close γ q t d))
  have hge := (close_normalForm γ q t d _ _).1
    (close_conj (conjugate_symm h) (self_close γ' q' t' d'))
  have hγ : γ' = γ := Units.ext (le_antisymm hle.1 hge.1)
  subst γ'
  have hx : valuation F (scale γ * q'.out - scale γ * q.out) ≤ γ := hle.2
  have hqval : valuation F (q'.out - q.out) ≤ 1 := by
    have hh := val_div_le γ hx
    rwa [← mul_sub, mul_div_cancel_left₀ _ (scale_ne_zero γ)] at hh
  have hq := coset_eq.mpr hqval
  rw [QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at hq
  subst q'
  obtain ⟨P, hp⟩ := h
  change normalForm γ q t d * (liftGL P).val = (liftGL P).val * normalForm γ q t' d' at hp
  simp only [normalForm, Matrix.smul_mul, Matrix.mul_smul] at hp
  have hp' := congrArg (fun M : Mat F => (scale γ)⁻¹ • M) hp
  simp only [inv_smul_smul₀ (scale_ne_zero γ), add_mul, mul_add, Matrix.smul_mul,
    Matrix.mul_smul, one_mul, mul_one] at hp'
  have heq : companion (t : F) (d : F) * (liftGL P).val =
      (liftGL P).val * companion (t' : F) (d' : F) := add_left_cancel hp'
  obtain ⟨ht, hd⟩ := intertwine_invariants P heq
  have ht' : t = t' := Subtype.ext (by simpa [companion, Matrix.trace_fin_two] using ht)
  have hd' : d = d' := Subtype.ext (by simpa [companion, Matrix.det_fin_two] using hd)
  rw [ht', hd']

private theorem representatives_unique {B C : Mat F}
    (hB : IsRepresentative B) (hC : IsRepresentative C) (h : IntegralConjugate B C) :
    B = C := by
  rcases hB with ⟨a, rfl⟩ | ⟨γ, q, t, d, rfl⟩
  · exact (scalar_conjugate a h).symm
  rcases hC with ⟨a, rfl⟩ | ⟨γ', q', t', d', rfl⟩
  · exact scalar_conjugate a (conjugate_symm h)
  · exact eq_of_normalForms h

end OMA.S_mo_351392

theorem OMA.solution : type_of% @OMA.S_mo_351392.main := by
  intro F _ _ _ _ A hA
  obtain ⟨B, hrep, hconj⟩ := OMA.S_mo_351392.exists_representative A
  have hB : B.det ≠ 0 := by
    obtain ⟨P, hP⟩ := hconj
    rw [← (OMA.S_mo_351392.intertwine_invariants P hP).2]
    exact hA
  refine ⟨B, ⟨hB, hrep, hconj⟩, ?_⟩
  rintro C ⟨_, hrepC, hconjC⟩
  exact OMA.S_mo_351392.representatives_unique hrepC hrep
    (OMA.S_mo_351392.conjugate_trans (OMA.S_mo_351392.conjugate_symm hconjC) hconj)
