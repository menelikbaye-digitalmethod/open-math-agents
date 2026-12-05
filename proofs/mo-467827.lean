import OMAStatements.S_mo_467827
import Mathlib

open MvPolynomial OMA.S_mo_467827

private lemma partial_iterate_zero {p : ℕ} (hp : p.Prime)
    (f : MvPolynomial Bool (ZMod p)) : (pderiv false)^[p] f = 0 := by
  have formula (k : ℕ) (m : Bool →₀ ℕ) :
      coeff m ((pderiv false)^[k] f) =
        coeff (m + Finsupp.single false k) f * ((m false + k).descFactorial k : ZMod p) := by
    induction k generalizing m with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', coeff_pderiv, ih]
      have h : m + Finsupp.single false 1 + Finsupp.single false k =
          m + Finsupp.single false (k + 1) := by
        rw [add_assoc, ← Finsupp.single_add, add_comm 1 k]
      rw [h]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same]
      have hsum : m false + 1 + k = m false + (k + 1) := by omega
      rw [hsum, Nat.descFactorial_succ]
      have hsub : m false + (k + 1) - k = m false + 1 := by omega
      rw [hsub, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
  ext m
  rw [formula, coeff_zero, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  obtain ⟨k, hk⟩ := hp.dvd_factorial.mpr le_rfl
  have hz : (p.factorial : ZMod p) = 0 := by
    rw [hk, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  simp [hz]

private lemma triangular_closed {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    pClosed p (fun b : Bool => if b then X false else 1) := by
  let : Fact p.Prime := ⟨hp⟩
  let R := ZMod p
  let P := MvPolynomial Bool R
  let D : Derivation R P P := mkDerivation R (fun b : Bool => if b then X false else 1)
  let a : R := (2 : R)⁻¹
  have h2 : (2 : R) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    simp [ZMod.val_ofNat, Nat.mod_eq_of_lt hp2] at hval
  have ha : a * 2 = 1 := inv_mul_cancel₀ h2
  let T : P →ₐ[R] P := aeval (fun b : Bool => if b then X true + C a * X false ^ 2 else X false)
  let S : P →ₐ[R] P := aeval (fun b : Bool => if b then X true - C a * X false ^ 2 else X false)
  have hTX (b : Bool) : T (X b) =
      if b then X true + C a * X false ^ 2 else X false := MvPolynomial.aeval_X _ _
  have hSX (b : Bool) : S (X b) =
      if b then X true - C a * X false ^ 2 else X false := MvPolynomial.aeval_X _ _
  have hSC (r : R) : S (C r) = C r := MvPolynomial.aeval_C _ _
  have hTC (r : R) : T (C r) = C r := MvPolynomial.aeval_C _ _
  have hDX (b : Bool) : D (X b) = if b then X false else 1 := mkDerivation_X _ _ _
  have hT : Function.Injective T := by
    have hST : S.comp T = AlgHom.id R P := by
      apply MvPolynomial.algHom_ext
      intro b
      change S (T (X b)) = X b
      cases b <;> simp [hTX, hSX, hSC]
    have hleft : Function.LeftInverse S T := by
      intro f
      exact congrArg (fun A : P →ₐ[R] P => A f) hST
    exact hleft.injective
  have haC : (C a : P) * 2 = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using congrArg (C (σ := Bool)) ha
  have hgen (b : Bool) : T (D (X b)) = pderiv false (T (X b)) := by
    cases b
    · simp [hDX, hTX]
    · simp [hDX, hTX, pderiv_X_of_ne (by decide : true ≠ false), ← mul_assoc, haC]
  have hcomm (f : P) : T (D f) = pderiv false (T f) := by
    induction f using MvPolynomial.induction_on with
    | C r => rw [MvPolynomial.derivation_C, map_zero, hTC, MvPolynomial.pderiv_C]
    | add f g hf hg => simp [hf, hg]
    | mul_X f b hf =>
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hgen, hf]
  have hit (k : ℕ) (f : P) : T (D^[k] f) = (pderiv false)^[k] (T f) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply', hcomm, ih]
  intro f
  apply hT
  change T (D^[p] f) = T 0
  rw [hit, partial_iterate_zero hp, map_zero]

theorem OMA.solution : type_of% @OMA.S_mo_467827.main := by
  let V : Bool → MvPolynomial Bool ℤ := fun b => if b then X false else 1
  refine ⟨Bool, inferInstance, V, 2, ?_, ?_⟩
  · intro p hp hp2
    let : Fact p.Prime := ⟨hp⟩
    have hred : reduce p V = fun b : Bool => if b then X false else 1 := by
      funext b
      cases b <;> simp [reduce, V]
    rw [hred]
    refine ⟨?_, triangular_closed hp hp2⟩
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have hval := congrArg ZMod.val h
      simp [ZMod.val_ofNat, Nat.mod_eq_of_lt hp2] at hval
    let a : ZMod p := (2 : ZMod p)⁻¹
    have ha : a * 2 = 1 := inv_mul_cancel₀ h2
    let u : Bool → Polynomial (ZMod p) :=
      fun b => if b then Polynomial.C a * Polynomial.X ^ 2 else Polynomial.X
    refine ⟨u, fun b => ?_⟩
    cases b <;> simp [u, ← two_mul, ← mul_assoc, ← map_mul, ha]
  · rintro ⟨u, hu⟩
    have h0 := congrArg (fun f : Polynomial ℤ => f.coeff 0) (hu false).2
    have h1 := congrArg (fun f : Polynomial ℤ => f.coeff 1) (hu true).2
    simp [V, Polynomial.coeff_derivative] at h0 h1
    omega
