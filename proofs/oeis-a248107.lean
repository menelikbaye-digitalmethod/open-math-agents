import OMAStatements.S_oeis_a248107

-- Problem: OEIS A248107 = A352561 (isomorphism classes of affine Mendelsohn triple systems
-- and finite modules over Z[X]/(X^2 - X + 1)).
-- Upstream: statements/oeis-a248107.lean (declaration OMA.S_oeis_a248107.main)
-- Credit: @bdolan02 (Antigravity / Gemini)
-- Proof by constructing an explicit isomorphism-preserving bijection between AffineMTS n
-- and EisensteinModule n via the universal property of Z[X]/(X^2 - X + 1).

namespace OMA.P_oeis_a248107

open OMA.S_oeis_a248107 Polynomial

private noncomputable abbrev poly : ℤ[X] := X ^ 2 - X + 1

private noncomputable def ω : Eisenstein := AdjoinRoot.root poly

private lemma ω_sq : ω ^ 2 - ω + 1 = 0 := by
  have h := AdjoinRoot.eval₂_root poly
  simpa [poly, ω, eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one] using h

private lemma ω_mul_one_sub : ω * (1 - ω) = 1 := by
  linear_combination -ω_sq

private lemma one_sub_mul_ω : (1 - ω) * ω = 1 := by
  linear_combination -ω_sq

/-- Dedicated wrapper structure so `AffineMTS.add/zero/neg` has its own `AddCommGroup`
instance with zero typeclass overlap with `Fin n`. -/
private structure Carrier {n : ℕ} (A : AffineMTS n) where
  val : Fin n

private instance {n : ℕ} {A : AffineMTS n} : Add (Carrier A) := ⟨fun x y => ⟨A.add x.val y.val⟩⟩
private instance {n : ℕ} {A : AffineMTS n} : Zero (Carrier A) := ⟨⟨A.zero⟩⟩
private instance {n : ℕ} {A : AffineMTS n} : Neg (Carrier A) := ⟨fun x => ⟨A.neg x.val⟩⟩

private instance {n : ℕ} {A : AffineMTS n} : AddCommGroup (Carrier A) where
  add_assoc x y z := congrArg Carrier.mk (A.add_assoc x.val y.val z.val)
  add_comm x y := congrArg Carrier.mk (A.add_comm x.val y.val)
  add_zero x := congrArg Carrier.mk (A.add_zero x.val)
  zero_add x := congrArg Carrier.mk (by change A.add A.zero x.val = x.val; rw [A.add_comm, A.add_zero])
  neg_add_cancel x := congrArg Carrier.mk (by change A.add (A.neg x.val) x.val = A.zero; rw [A.add_comm, A.add_neg])
  nsmul := nsmulRec
  zsmul := zsmulRec

private lemma add_cancel_left_mts {n : ℕ} (A : AffineMTS n) {x y z : Fin n}
    (h : A.add x y = A.add x z) : y = z := by
  have h1 : (⟨x⟩ : Carrier A) + ⟨y⟩ = ⟨x⟩ + ⟨z⟩ := congrArg Carrier.mk h
  exact congrArg Carrier.val (add_left_cancel h1)

private lemma add_cancel_left_mod {n : ℕ} (M : EisensteinModule n) {x y z : Fin n}
    (h : M.add x y = M.add x z) : y = z := by
  have h1 : M.add (M.neg x) (M.add x y) = M.add (M.neg x) (M.add x z) :=
    congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_comm (M.neg x) x, M.add_neg,
    M.add_comm M.zero y, M.add_comm M.zero z, M.add_zero, M.add_zero] at h1
  exact h1

private lemma mts_f_zero {n : ℕ} (A : AffineMTS n) : A.f A.zero = A.zero := by
  apply add_cancel_left_mts A (x := A.f A.zero)
  rw [← A.f_hom, A.add_zero, A.add_zero]

private lemma mts_f_neg {n : ℕ} (A : AffineMTS n) (x : Fin n) :
    A.f (A.neg x) = A.neg (A.f x) := by
  apply add_cancel_left_mts A (x := A.f x)
  rw [← A.f_hom, A.add_neg, A.add_neg, mts_f_zero]

private lemma mod_smul_zero {n : ℕ} (M : EisensteinModule n) (r : Eisenstein) :
    M.smul r M.zero = M.zero := by
  apply add_cancel_left_mod M (x := M.smul r M.zero)
  rw [← M.smul_add, M.add_zero, M.add_zero]

private lemma mod_smul_neg {n : ℕ} (M : EisensteinModule n) (r : Eisenstein) (x : Fin n) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply add_cancel_left_mod M (x := M.smul r x)
  rw [← M.smul_add, M.add_neg, M.add_neg, mod_smul_zero]

private lemma mod_neg_smul {n : ℕ} (M : EisensteinModule n) (r : Eisenstein) (x : Fin n) :
    M.smul (-r) x = M.neg (M.smul r x) := by
  apply add_cancel_left_mod M (x := M.smul r x)
  rw [← M.add_smul, add_neg_cancel, M.zero_smul, M.add_neg]

private def mtsEnd {n : ℕ} (A : AffineMTS n) : AddMonoid.End (Carrier A) where
  toFun x := ⟨A.f x.val⟩
  map_zero' := congrArg Carrier.mk (mts_f_zero A)
  map_add' x y := congrArg Carrier.mk (A.f_hom x.val y.val)

private noncomputable def liftEnd {n : ℕ} (A : AffineMTS n) :
    Eisenstein →+* AddMonoid.End (Carrier A) := by
  refine Ideal.Quotient.lift (Ideal.span {poly})
    (Polynomial.eval₂RingHom' (Int.castRingHom (AddMonoid.End (Carrier A))) (mtsEnd A)
      (fun a => Int.cast_commute a (mtsEnd A))) ?_
  intro g hg
  rcases Ideal.mem_span_singleton.mp hg with ⟨q, rfl⟩
  rw [map_mul]
  suffices h0 : Polynomial.eval₂RingHom' (Int.castRingHom (AddMonoid.End (Carrier A)))
      (mtsEnd A) (fun a => Int.cast_commute a (mtsEnd A)) poly = 0 by
    rw [h0, zero_mul]
  ext x
  have hval : (Polynomial.eval₂RingHom' (Int.castRingHom (AddMonoid.End (Carrier A)))
      (mtsEnd A) (fun a => Int.cast_commute a (mtsEnd A)) poly) x =
      mtsEnd A (mtsEnd A x) + (-mtsEnd A x) + x := by
    simp [poly, Polynomial.eval₂RingHom', eval₂_add, eval₂_X, eval₂_one, sq, sub_eq_add_neg]
    rfl
  rw [hval]
  have hcond : A.add (A.add (A.f (A.f x.val)) (A.f (A.neg x.val))) x.val = A.zero := A.f_cond x.val
  rw [mts_f_neg] at hcond
  exact congrArg Carrier.mk hcond

private lemma liftEnd_ω {n : ℕ} (A : AffineMTS n) : liftEnd A ω = mtsEnd A := by
  change Ideal.Quotient.lift (Ideal.span {poly}) _ _ (Ideal.Quotient.mk (Ideal.span {poly}) X) = _
  rw [Ideal.Quotient.lift_mk]
  simp [Polynomial.eval₂RingHom']

private noncomputable def toMod {n : ℕ} (A : AffineMTS n) : EisensteinModule n where
  add := A.add
  zero := A.zero
  neg := A.neg
  smul r x := ((liftEnd A r) ⟨x⟩).val
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  add_zero := A.add_zero
  add_neg := A.add_neg
  smul_add r x y := congrArg Carrier.val (map_add (liftEnd A r) ⟨x⟩ ⟨y⟩)
  add_smul r s x := by
    change ((liftEnd A (r + s)) ⟨x⟩).val = (((liftEnd A r) ⟨x⟩) + ((liftEnd A s) ⟨x⟩)).val
    rw [map_add]
    rfl
  mul_smul r s x := by
    change ((liftEnd A (r * s)) ⟨x⟩).val = ((liftEnd A r) ((liftEnd A s) ⟨x⟩)).val
    rw [map_mul]
    rfl
  one_smul x := by
    rw [map_one]
    rfl
  zero_smul x := by
    rw [map_zero]
    rfl

private noncomputable def toMTS {n : ℕ} (M : EisensteinModule n) : AffineMTS n where
  add := M.add
  zero := M.zero
  neg := M.neg
  add_assoc := M.add_assoc
  add_comm := M.add_comm
  add_zero := M.add_zero
  add_neg := M.add_neg
  f :=
    { toFun := fun x => M.smul ω x
      invFun := fun x => M.smul (1 - ω) x
      left_inv := fun x => by dsimp only; rw [← M.mul_smul, one_sub_mul_ω, M.one_smul]
      right_inv := fun x => by dsimp only; rw [← M.mul_smul, ω_mul_one_sub, M.one_smul] }
  f_hom x y := M.smul_add ω x y
  f_cond x := by
    change M.add (M.add (M.smul ω (M.smul ω x)) (M.smul ω (M.neg x))) x = M.zero
    have h1 : M.smul ω (M.smul ω x) = M.smul (ω ^ 2) x := by
      rw [sq, M.mul_smul]
    have h2 : M.smul ω (M.neg x) = M.smul (-ω) x := by
      rw [mod_smul_neg, mod_neg_smul]
    rw [h1, h2]
    have h3 : M.add (M.add (M.smul (ω ^ 2) x) (M.smul (-ω) x)) x =
        M.smul (ω ^ 2 - ω + 1) x := by
      rw [sub_eq_add_neg (ω ^ 2) ω, M.add_smul, M.add_smul, M.one_smul]
    rw [h3, ω_sq, M.zero_smul]

private lemma toMTS_toMod {n : ℕ} (A : AffineMTS n) : toMTS (toMod A) = A := by
  have hf : (toMTS (toMod A)).f = A.f := by
    apply Equiv.ext
    intro x
    change ((liftEnd A ω) ⟨x⟩).val = A.f x
    rw [liftEnd_ω]
    rfl
  cases A
  simp only [toMTS, toMod] at hf ⊢
  congr 1

private lemma intCast_smul_eq {n : ℕ} (M₁ M₂ : EisensteinModule n)
    (σ : Fin n → Fin n)
    (hadd : ∀ x y, σ (M₁.add x y) = M₂.add (σ x) (σ y))
    (hzero : σ M₁.zero = M₂.zero)
    (hneg : ∀ x, σ (M₁.neg x) = M₂.neg (σ x))
    (a : ℤ) (x : Fin n) :
    σ (M₁.smul (a : Eisenstein) x) = M₂.smul (a : Eisenstein) (σ x) := by
  induction a using Int.induction_on with
  | zero =>
    simp only [Int.cast_zero, M₁.zero_smul, M₂.zero_smul, hzero]
  | succ k ih =>
    push_cast at ih ⊢
    rw [M₁.add_smul, M₂.add_smul, M₁.one_smul, M₂.one_smul, hadd, ih]
  | pred k ih =>
    have hcast : (((-(k : ℤ) - 1 : ℤ) : Eisenstein)) =
        (((-(k : ℤ) : ℤ) : Eisenstein)) + (-1) := by
      push_cast; ring
    rw [hcast, M₁.add_smul, M₂.add_smul, hadd, ih,
      mod_neg_smul, mod_neg_smul, M₁.one_smul, M₂.one_smul, hneg]

private lemma smul_eq_of_eq_on_ω {n : ℕ} (M₁ M₂ : EisensteinModule n)
    (σ : Fin n → Fin n)
    (hadd : ∀ x y, σ (M₁.add x y) = M₂.add (σ x) (σ y))
    (hzero : σ M₁.zero = M₂.zero)
    (hneg : ∀ x, σ (M₁.neg x) = M₂.neg (σ x))
    (hω : ∀ x, σ (M₁.smul ω x) = M₂.smul ω (σ x))
    (r : Eisenstein) : ∀ x, σ (M₁.smul r x) = M₂.smul r (σ x) := by
  obtain ⟨p, hp⟩ : ∃ p : ℤ[X], AdjoinRoot.mk poly p = r := Ideal.Quotient.mk_surjective r
  rw [← hp]
  clear hp
  induction p using Polynomial.induction_on with
  | C a =>
    intro x
    have hC : AdjoinRoot.mk poly (C a) = (a : Eisenstein) := by
      rw [eq_intCast C a, map_intCast]
    rw [hC]
    exact intCast_smul_eq M₁ M₂ σ hadd hzero hneg a x
  | add p q ihp ihq =>
    intro x
    rw [map_add, M₁.add_smul, M₂.add_smul, hadd, ihp, ihq]
  | monomial k a ih =>
    intro x
    have hmon : AdjoinRoot.mk poly (C a * X ^ (k + 1)) =
        ω * AdjoinRoot.mk poly (C a * X ^ k) := by
      rw [pow_succ, ← mul_assoc, mul_comm (C a * X ^ k) X, map_mul]
      rfl
    rw [hmon, M₁.mul_smul, M₂.mul_smul, hω, ih]

private lemma toMod_toMTS {n : ℕ} (M : EisensteinModule n) : toMod (toMTS M) = M := by
  have hsmul : ∀ r x, (toMod (toMTS M)).smul r x = M.smul r x := by
    intro r x
    refine smul_eq_of_eq_on_ω (toMod (toMTS M)) M id
      (fun _ _ => rfl) rfl (fun _ => rfl) ?_ r x
    intro y
    change ((liftEnd (toMTS M) ω) ⟨y⟩).val = M.smul ω y
    rw [liftEnd_ω]
    rfl
  cases M
  simp only [toMod, toMTS] at hsmul ⊢
  congr 1
  funext r x
  exact hsmul r x

private lemma iso_iff {n : ℕ} (A B : AffineMTS n) :
    IsoMTS A B ↔ IsoMod (toMod A) (toMod B) := by
  constructor
  · rintro ⟨σ, hadd, hzero, hneg, hf⟩
    refine ⟨σ, hadd, hzero, ?_⟩
    intro r x
    refine smul_eq_of_eq_on_ω (toMod A) (toMod B) σ hadd hzero hneg ?_ r x
    intro y
    change σ (((liftEnd A ω) ⟨y⟩).val) = ((liftEnd B ω) ⟨σ y⟩).val
    rw [liftEnd_ω, liftEnd_ω]
    exact hf y
  · rintro ⟨σ, hadd, hzero, hsmul⟩
    change ∀ x y, σ (A.add x y) = B.add (σ x) (σ y) at hadd
    change σ A.zero = B.zero at hzero
    have hneg : ∀ x, σ (A.neg x) = B.neg (σ x) := by
      intro x
      apply add_cancel_left_mts B (x := σ x)
      rw [← hadd, A.add_neg, B.add_neg, hzero]
    refine ⟨σ, hadd, hzero, hneg, ?_⟩
    intro x
    have h := hsmul ω x
    change σ (((liftEnd A ω) ⟨x⟩).val) = ((liftEnd B ω) ⟨σ x⟩).val at h
    rwa [liftEnd_ω, liftEnd_ω] at h

private noncomputable def quotEquiv (n : ℕ) :
    Quot (fun A B : AffineMTS n => IsoMTS A B) ≃
      Quot (fun A B : EisensteinModule n => IsoMod A B) where
  toFun := Quot.lift (fun A => Quot.mk _ (toMod A)) fun A B h =>
    Quot.sound ((iso_iff A B).mp h)
  invFun := Quot.lift (fun M => Quot.mk _ (toMTS M)) fun M N h => by
    apply Quot.sound
    rw [iso_iff, toMod_toMTS, toMod_toMTS]
    exact h
  left_inv q := Quot.inductionOn q fun A => by
    change Quot.mk _ (toMTS (toMod A)) = Quot.mk _ A
    rw [toMTS_toMod]
  right_inv q := Quot.inductionOn q fun M => by
    change Quot.mk _ (toMod (toMTS M)) = Quot.mk _ M
    rw [toMod_toMTS]

end OMA.P_oeis_a248107

theorem OMA.solution : type_of% @OMA.S_oeis_a248107.main := by
  intro n _
  exact Nat.card_congr (OMA.P_oeis_a248107.quotEquiv n)
