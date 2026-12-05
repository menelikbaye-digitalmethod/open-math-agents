import OMAReductions.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1_H1_R1
import Mathlib

/-!
# Proof of `SymbolLengthMilnorKTheory.symbol_length_problem.variants.degree_two.R1.H2.R1.H1.R1.H1`

Proves the Kummer norm relation `{a, N(k)} = 0` in `MilnorK (MvRatFunc (Fin m) ℂ) p`
for every prime `p`, every unit `a`, and every element `k` of `F[θ]/(θ^p - a)` with
nonzero norm `N(k)`, using Milnor's degree-descent argument on `K_2^M(F(T))/p`
(Milnor 1970, *Algebraic K-theory and quadratic forms*, Section 2):

1. Concrete degree-2 Milnor K-group `K2 F p` modulo bilinearity, `p`-torsion, and
   Steinberg relations, with canonical homomorphism `toMilnorK : K2 F p →+ MilnorK F p`.
2. Specializations `spInf, spZero : K2 (RatFunc F) p →+ K2 F p` at `∞` and `0` via
   `leadingCoeff` and `trailingCoeff`, both left-inverses to `constMap`.
3. Tame symbols `tameSymbol P : K2 (RatFunc F) p →+ ModP (AdjoinRoot P) p` for monic
   irreducible `P ∈ F[X]`, constructed directly via `divByMonic` valuation/unit-part.
4. Milnor's degree-descent lemma: any `ξ ∈ K2 (RatFunc F) p` with trivial tame symbol
   at every monic irreducible `P` lies in the image of `constMap : K2 F p →+ K2 (RatFunc F) p`.
5. Kummer norm relation: if `a` is not a `p`-th power, `X^p - C a` is irreducible over
   `F = MvRatFunc (Fin m) ℂ` (since `ℂ` contains a primitive `p`-th root of unity).
   For `k ∉ F`, its minimal polynomial `P` has degree `p`, `AdjoinRoot P ≃ₐ[F] E`,
   `ξ = {P(T), a}` is everywhere unramified, hence constant, vanishes at `∞`, so `ξ = 0`;
   specializing at `0` gives `{P(0), a} = 0`, whence `{a, N(k)} = 0`.
-/

namespace OMA.P_MilnorK_Norm

open Polynomial

/- ### Section 1: Concrete Degree-2 Milnor K-group `K2 F p` -/

section K2Def

/-- Generators of the defining subgroup for `K_2^M(F) / p` inside `FreeAbelianGroup (Fˣ × Fˣ)`. -/
private inductive K2Gen (F : Type*) [Field F] (p : ℕ) : FreeAbelianGroup (Fˣ × Fˣ) → Prop
  | mul_left (a b c : Fˣ) :
      K2Gen F p (FreeAbelianGroup.of (a * b, c) - FreeAbelianGroup.of (a, c) - FreeAbelianGroup.of (b, c))
  | mul_right (a b c : Fˣ) :
      K2Gen F p (FreeAbelianGroup.of (a, b * c) - FreeAbelianGroup.of (a, b) - FreeAbelianGroup.of (a, c))
  | tors (a b : Fˣ) :
      K2Gen F p (p • FreeAbelianGroup.of (a, b))
  | steinberg (a b : Fˣ) (h : (a : F) + (b : F) = 1) :
      K2Gen F p (FreeAbelianGroup.of (a, b))

/-- The relation subgroup of `FreeAbelianGroup (Fˣ × Fˣ)` defining `K_2^M(F) / p`. -/
private def K2Rel (F : Type*) [Field F] (p : ℕ) : AddSubgroup (FreeAbelianGroup (Fˣ × Fˣ)) :=
  AddSubgroup.closure {x | K2Gen F p x}

/-- Concrete degree-2 Milnor K-group mod `p`. -/
private abbrev K2 (F : Type*) [Field F] (p : ℕ) : Type _ :=
  FreeAbelianGroup (Fˣ × Fˣ) ⧸ K2Rel F p

/-- The symbol `{a, b}` in `K2 F p`. -/
private def sym (F : Type*) [Field F] (p : ℕ) (a b : Fˣ) : K2 F p :=
  QuotientAddGroup.mk (FreeAbelianGroup.of (a, b))

variable {F : Type*} [Field F] {p : ℕ}

private lemma sym_mul_left (a b c : Fˣ) :
    sym F p (a * b) c = sym F p a c + sym F p b c := by
  have hmem : FreeAbelianGroup.of (a * b, c) - FreeAbelianGroup.of (a, c) - FreeAbelianGroup.of (b, c) ∈
      K2Rel F p := AddSubgroup.subset_closure (K2Gen.mul_left a b c)
  have h0 : (QuotientAddGroup.mk (s := K2Rel F p)
      (FreeAbelianGroup.of (a * b, c) - FreeAbelianGroup.of (a, c) - FreeAbelianGroup.of (b, c))) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hmem
  change sym F p (a * b) c - sym F p a c - sym F p b c = 0 at h0
  exact sub_eq_zero.mp (by rw [sub_add_eq_sub_sub]; exact h0)

private lemma sym_mul_right (a b c : Fˣ) :
    sym F p a (b * c) = sym F p a b + sym F p a c := by
  have hmem : FreeAbelianGroup.of (a, b * c) - FreeAbelianGroup.of (a, b) - FreeAbelianGroup.of (a, c) ∈
      K2Rel F p := AddSubgroup.subset_closure (K2Gen.mul_right a b c)
  have h0 : (QuotientAddGroup.mk (s := K2Rel F p)
      (FreeAbelianGroup.of (a, b * c) - FreeAbelianGroup.of (a, b) - FreeAbelianGroup.of (a, c))) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hmem
  change sym F p a (b * c) - sym F p a b - sym F p a c = 0 at h0
  exact sub_eq_zero.mp (by rw [sub_add_eq_sub_sub]; exact h0)

private lemma sym_nsmul_p (a b : Fˣ) : p • sym F p a b = 0 := by
  have hmem : p • FreeAbelianGroup.of (a, b) ∈ K2Rel F p :=
    AddSubgroup.subset_closure (K2Gen.tors a b)
  exact (QuotientAddGroup.eq_zero_iff _).mpr hmem

private lemma sym_steinberg (a b : Fˣ) (h : (a : F) + (b : F) = 1) :
    sym F p a b = 0 := by
  have hmem : FreeAbelianGroup.of (a, b) ∈ K2Rel F p :=
    AddSubgroup.subset_closure (K2Gen.steinberg a b h)
  exact (QuotientAddGroup.eq_zero_iff _).mpr hmem

private lemma sym_one_left (b : Fˣ) : sym F p 1 b = 0 := by
  have h := sym_mul_left (F := F) (p := p) 1 1 b
  rw [one_mul] at h
  exact left_eq_add.mp h

private lemma sym_one_right (a : Fˣ) : sym F p a 1 = 0 := by
  have h := sym_mul_right (F := F) (p := p) a 1 1
  rw [one_mul] at h
  exact left_eq_add.mp h

private lemma sym_inv_left (a b : Fˣ) : sym F p a⁻¹ b = -sym F p a b := by
  have h := sym_mul_left (F := F) (p := p) a a⁻¹ b
  rw [mul_inv_cancel, sym_one_left] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma sym_inv_right (a b : Fˣ) : sym F p a b⁻¹ = -sym F p a b := by
  have h := sym_mul_right (F := F) (p := p) a b b⁻¹
  rw [mul_inv_cancel, sym_one_right] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma sym_pow_right (a b : Fˣ) (n : ℕ) : sym F p a (b ^ n) = n • sym F p a b := by
  induction n with
  | zero => simp [sym_one_right]
  | succ n ih => rw [pow_succ, sym_mul_right, ih, succ_nsmul]

private lemma sym_pow_p_right (a b : Fˣ) : sym F p a (b ^ p) = 0 := by
  rw [sym_pow_right, sym_nsmul_p]

private lemma sym_neg_self (a : Fˣ) : sym F p a (-a) = 0 := by
  by_cases ha : a = 1
  · subst ha; exact sym_one_left (-1)
  have h1 : (1 : F) - a ≠ 0 := by
    intro h; apply ha; apply Units.ext; show (a : F) = 1; linear_combination -h
  have h2 : (1 : F) - (a⁻¹ : Fˣ) ≠ 0 := by
    intro h; apply ha; apply Units.ext; show (a : F) = 1
    have : ((a⁻¹ : Fˣ) : F) = 1 := by linear_combination -h
    simpa using congrArg (fun z : F ↦ z⁻¹) this
  set b := Units.mk0 _ h1
  set c := Units.mk0 _ h2
  have hb : sym F p a b = 0 := sym_steinberg a b (by simp [b])
  have hc : sym F p a⁻¹ c = 0 := sym_steinberg a⁻¹ c (by simp [c])
  have hc' : sym F p a c = 0 := by rw [sym_inv_left, neg_eq_zero] at hc; exact hc
  have hneg : -a = b * c⁻¹ := by
    ext
    simp only [Units.val_neg, Units.val_mul, b, c, Units.val_mk0, Units.val_inv_eq_inv_val]
    have ha0 : (a : F) ≠ 0 := a.ne_zero
    have ha1 : (a : F) - 1 ≠ 0 := by intro h; apply h1; linear_combination -h
    field_simp; ring
  rw [hneg, sym_mul_right, sym_inv_right, hb, hc', neg_zero, add_zero]

private lemma sym_anticomm (a b : Fˣ) : sym F p a b + sym F p b a = 0 := by
  have h := sym_neg_self (F := F) (p := p) (a * b)
  rw [sym_mul_left] at h
  have t1 : sym F p a (-(a * b)) = sym F p a b := by
    rw [show -(a * b) = (-a) * b by simp, sym_mul_right, sym_neg_self, zero_add]
  have t2 : sym F p b (-(a * b)) = sym F p b a := by
    rw [show -(a * b) = a * (-b) by simp, sym_mul_right, sym_neg_self, add_zero]
  rw [t1, t2] at h; exact h

private lemma sym_swap (a b : Fˣ) : sym F p a b = -sym F p b a :=
  eq_neg_of_add_eq_zero_left (sym_anticomm a b)

private lemma sym_neg_one_right (hneg : ∃ u : Fˣ, u ^ p = -1) (a : Fˣ) :
    sym F p a (-1) = 0 := by
  obtain ⟨u, hu⟩ := hneg
  rw [← hu, sym_pow_p_right]

private lemma sym_self (hneg : ∃ u : Fˣ, u ^ p = -1) (a : Fˣ) :
    sym F p a a = 0 := by
  have h := sym_neg_self (F := F) (p := p) a
  rw [show -a = (-1) * a by simp, sym_mul_right, sym_neg_one_right hneg, zero_add] at h
  exact h

private lemma sym_neg_right (hneg : ∃ u : Fˣ, u ^ p = -1) (a b : Fˣ) :
    sym F p a (-b) = sym F p a b := by
  rw [show -b = (-1) * b by simp, sym_mul_right, sym_neg_one_right hneg, zero_add]

/-- Universal property of `K2 F p`. -/
private noncomputable def K2.lift {A : Type*} [AddCommGroup A]
    (φ : Fˣ → Fˣ → A)
    (hmul_l : ∀ a b c : Fˣ, φ (a * b) c = φ a c + φ b c)
    (hmul_r : ∀ a b c : Fˣ, φ a (b * c) = φ a b + φ a c)
    (htors : ∀ a b : Fˣ, p • φ a b = 0)
    (hstein : ∀ a b : Fˣ, (a : F) + (b : F) = 1 → φ a b = 0) :
    K2 F p →+ A :=
  QuotientAddGroup.lift (K2Rel F p) (FreeAbelianGroup.lift fun ab => φ ab.1 ab.2) (by
    intro x hx
    refine AddSubgroup.closure_induction (p := fun y _ => FreeAbelianGroup.lift (fun ab => φ ab.1 ab.2) y = 0)
      ?_ ?_ ?_ ?_ hx
    · rintro y hy
      cases hy with
      | mul_left a b c => simp [hmul_l]
      | mul_right a b c => simp [hmul_r]
      | tors a b => rw [map_nsmul, FreeAbelianGroup.lift_apply_of, htors]
      | steinberg a b h => simp [hstein a b h]
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro x _ hx; simp [hx])

@[simp]
private lemma K2.lift_sym {A : Type*} [AddCommGroup A]
    (φ : Fˣ → Fˣ → A) (hmul_l hmul_r htors hstein) (a b : Fˣ) :
    K2.lift (F := F) (p := p) φ hmul_l hmul_r htors hstein (sym F p a b) = φ a b := by
  change FreeAbelianGroup.lift (fun ab => φ ab.1 ab.2) (FreeAbelianGroup.of (a, b)) = φ a b
  exact FreeAbelianGroup.lift_apply_of _ _

/-- Canonical homomorphism from `K2 F p` to `MilnorK F p`. -/
private noncomputable def toMilnorK (F : Type*) [Field F] (p : ℕ) : K2 F p →+ MilnorK F p :=
  K2.lift (fun a b => MilnorK.of p a * MilnorK.of p b)
    (fun a b c => by rw [MilnorK.of_mul, add_mul])
    (fun a b c => by rw [MilnorK.of_mul, mul_add])
    (fun a b => by rw [nsmul_eq_mul, MilnorK.natCast_eq_zero, zero_mul])
    (fun a b h => MilnorK.of_mul_of_eq_zero p a b h)

@[simp]
private lemma toMilnorK_sym (a b : Fˣ) :
    toMilnorK F p (sym F p a b) = MilnorK.of p a * MilnorK.of p b :=
  K2.lift_sym _ _ _ _ _ a b

/-- Functoriality of `K2 · p` along field homomorphisms. -/
private noncomputable def K2.map {L : Type*} [Field L] (ι : F →+* L) : K2 F p →+ K2 L p :=
  K2.lift (fun a b => sym L p (Units.map ι.toMonoidHom a) (Units.map ι.toMonoidHom b))
    (fun a b c => by simp [sym_mul_left])
    (fun a b c => by simp [sym_mul_right])
    (fun a b => sym_nsmul_p _ _)
    (fun a b h => sym_steinberg _ _ (by
      change ι (a : F) + ι (b : F) = 1
      rw [← map_add, h, map_one]))

@[simp]
private lemma K2.map_sym {L : Type*} [Field L] (ι : F →+* L) (a b : Fˣ) :
    K2.map (p := p) ι (sym F p a b) = sym L p (Units.map ι.toMonoidHom a) (Units.map ι.toMonoidHom b) :=
  K2.lift_sym _ _ _ _ _ a b

end K2Def

/- ### Section 2: Specializations `spInf` and `spZero` on `K2 (RatFunc F) p` -/

section Specializations

variable {F : Type*} [Field F] {p : ℕ}

private lemma num_den_mul (u v : (RatFunc F)ˣ) :
    (RatFunc.num (u * v).1) * (RatFunc.denom u.1 * RatFunc.denom v.1) =
        (RatFunc.num u.1 * RatFunc.num v.1) * RatFunc.denom (u * v).1 := by
  have h1 := RatFunc.num_div_denom (u * v).1
  have h2 := RatFunc.num_div_denom u.1
  have h3 := RatFunc.num_div_denom v.1
  have halg : (algebraMap F[X] (RatFunc F))
      ((RatFunc.num (u * v).1) * (RatFunc.denom u.1 * RatFunc.denom v.1)) =
      (algebraMap F[X] (RatFunc F))
      ((RatFunc.num u.1 * RatFunc.num v.1) * RatFunc.denom (u * v).1) := by
    simp only [map_mul]
    have hd_uv : (algebraMap F[X] (RatFunc F)) (RatFunc.denom (u * v).1) ≠ 0 :=
      (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
    have hd_u : (algebraMap F[X] (RatFunc F)) (RatFunc.denom u.1) ≠ 0 :=
      (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
    have hd_v : (algebraMap F[X] (RatFunc F)) (RatFunc.denom v.1) ≠ 0 :=
      (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
    have hEq : ((u * v : (RatFunc F)ˣ) : RatFunc F) = (u : RatFunc F) * (v : RatFunc F) := rfl
    rw [← h1, ← h2, ← h3] at hEq
    field_simp at hEq
    linear_combination hEq
  exact (IsFractionRing.injective F[X] (RatFunc F)) halg


private lemma sp_setup (u v : (RatFunc F)ˣ)
    (huv : (u : RatFunc F) + (v : RatFunc F) = 1) :
    ∃ f g : F[X], f ≠ 0 ∧ g ≠ 0 ∧ g - f ≠ 0 ∧
      (u : RatFunc F) = algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) g ∧
      (v : RatFunc F) = algebraMap F[X] (RatFunc F) (g - f) / algebraMap F[X] (RatFunc F) g ∧
      algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) g ≠ 0 ∧
      algebraMap F[X] (RatFunc F) (g - f) / algebraMap F[X] (RatFunc F) g ≠ 0 := by
  set f := RatFunc.num (u : RatFunc F)
  set g := RatFunc.denom (u : RatFunc F)
  have hf : f ≠ 0 := RatFunc.num_ne_zero u.ne_zero
  have hg : g ≠ 0 := RatFunc.denom_ne_zero (u : RatFunc F)
  have hu_eq : (u : RatFunc F) = algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) g :=
    (RatFunc.num_div_denom (u : RatFunc F)).symm
  have hv_eq : (v : RatFunc F) = algebraMap F[X] (RatFunc F) (g - f) / algebraMap F[X] (RatFunc F) g := by
    have hdg : algebraMap F[X] (RatFunc F) g ≠ 0 := RatFunc.algebraMap_ne_zero hg
    have hv1 : (v : RatFunc F) = 1 - (u : RatFunc F) := eq_sub_of_add_eq' huv
    rw [hv1, hu_eq, map_sub]; field_simp
  have hgf : g - f ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_div] at hv_eq; exact v.ne_zero hv_eq
  have hu_ne : algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) g ≠ 0 := hu_eq ▸ u.ne_zero
  have hv_ne : algebraMap F[X] (RatFunc F) (g - f) / algebraMap F[X] (RatFunc F) g ≠ 0 :=
    hv_eq ▸ v.ne_zero
  exact ⟨f, g, hf, hg, hgf, hu_eq, hv_eq, hu_ne, hv_ne⟩

private lemma num_mul_den {u : (RatFunc F)ˣ} {f g : F[X]} (hg : g ≠ 0)
    (h2 : (u : RatFunc F) = algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) g) :
    RatFunc.num u.1 * g = f * RatFunc.denom u.1 := by
  have h1 := RatFunc.num_div_denom u.1
  rw [← h1] at h2
  have hdg : algebraMap F[X] (RatFunc F) g ≠ 0 := RatFunc.algebraMap_ne_zero hg
  have hdu : algebraMap F[X] (RatFunc F) (RatFunc.denom u.1) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
  have halg : algebraMap F[X] (RatFunc F) (RatFunc.num u.1 * g) =
      algebraMap F[X] (RatFunc F) (f * RatFunc.denom u.1) := by
    simp only [map_mul]
    field_simp at h2
    linear_combination h2
  exact (IsFractionRing.injective F[X] (RatFunc F)) halg

/-- Leading-coefficient homomorphism `(RatFunc F)ˣ →* Fˣ` (angular component at `∞`). -/
private noncomputable def acInf : (RatFunc F)ˣ →* Fˣ where
  toFun u :=
    Units.mk0 (RatFunc.num u.1).leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero u.ne_zero)) *
    (Units.mk0 (RatFunc.denom u.1).leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.denom_ne_zero u.1)))⁻¹
  map_one' := by simp
  map_mul' u v := by
    have hmul := num_den_mul u v
    have hlc := congrArg Polynomial.leadingCoeff hmul
    simp only [Polynomial.leadingCoeff_mul, Units.val_mul] at hlc
    ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    have hdu : (RatFunc.denom (u : RatFunc F)).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.denom_ne_zero _)
    have hdv : (RatFunc.denom (v : RatFunc F)).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.denom_ne_zero _)
    have hduv : (RatFunc.denom ((u : RatFunc F) * (v : RatFunc F))).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.denom_ne_zero _)
    field_simp
    linear_combination hlc

private lemma acInf_div {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : ((algebraMap F[X] (RatFunc F) f) / (algebraMap F[X] (RatFunc F) g)) ≠ 0) :
    (acInf (Units.mk0 _ h) : F) = f.leadingCoeff / g.leadingCoeff := by
  set u := Units.mk0 _ h
  have hEq := num_mul_den (u := u) hg rfl
  have hlc := congrArg Polynomial.leadingCoeff hEq
  simp only [Polynomial.leadingCoeff_mul] at hlc
  simp only [acInf, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
  have hdu : (RatFunc.denom u.1).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.denom_ne_zero _)
  have hdg : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
  field_simp
  linear_combination hlc

private lemma acInf_C (a : Fˣ) : acInf (Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom a) = a := by
  ext
  have h1 : ((Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom a : (RatFunc F)ˣ) : RatFunc F) =
      algebraMap F[X] (RatFunc F) (Polynomial.C (a : F)) / algebraMap F[X] (RatFunc F) 1 := by
    simp [RatFunc.algebraMap_C]
  have hne : (algebraMap F[X] (RatFunc F) (Polynomial.C (a : F)) / algebraMap F[X] (RatFunc F) 1) ≠ 0 := by
    rw [← h1]; exact Units.ne_zero _
  have heq : Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom a = Units.mk0 _ hne := Units.ext h1
  rw [heq, acInf_div (Polynomial.C_ne_zero.mpr a.ne_zero) one_ne_zero hne]
  simp

/-- Specialization at `∞`: `K2 (RatFunc F) p →+ K2 F p`. -/
private noncomputable def spInf : K2 (RatFunc F) p →+ K2 F p :=
  K2.lift (fun u v => sym F p (acInf u) (acInf v))
    (fun u v w => by simp [sym_mul_left])
    (fun u v w => by simp [sym_mul_right])
    (fun u v => sym_nsmul_p _ _)
    (fun u v huv => by
      obtain ⟨f, g, hf, hg, hgf, hu_eq, hv_eq, hu_ne, hv_ne⟩ := sp_setup u v huv

      have hac_u : (acInf u : F) = f.leadingCoeff / g.leadingCoeff := by
        have : u = Units.mk0 _ hu_ne := Units.ext hu_eq
        rw [this]; exact acInf_div hf hg hu_ne
      have hac_v : (acInf v : F) = (g - f).leadingCoeff / g.leadingCoeff := by
        have : v = Units.mk0 _ hv_ne := Units.ext hv_eq
        rw [this]; exact acInf_div hgf hg hv_ne
      rcases lt_trichotomy f.natDegree g.natDegree with hlt | heq | hgt
      · have hlc : (g - f).leadingCoeff = g.leadingCoeff := by
          rw [sub_eq_add_neg, add_comm, Polynomial.leadingCoeff_add_of_degree_lt]
          rw [Polynomial.degree_neg]
          exact Polynomial.degree_lt_degree hlt
        have hv1 : acInf v = 1 := by
          ext; rw [hac_v, hlc, div_self (Polynomial.leadingCoeff_ne_zero.mpr hg)]; rfl
        rw [hv1, sym_one_right]
      · by_cases hlc_eq : f.leadingCoeff = g.leadingCoeff
        · have hu1 : acInf u = 1 := by
            ext; rw [hac_u, hlc_eq, div_self (Polynomial.leadingCoeff_ne_zero.mpr hg)]; rfl
          rw [hu1, sym_one_left]
        · have hlc : (g - f).leadingCoeff = g.leadingCoeff - f.leadingCoeff := by
            have hdeg : (g - f).natDegree = g.natDegree := by
              apply le_antisymm (Polynomial.natDegree_sub_le g f |>.trans (by omega))
              apply Polynomial.le_natDegree_of_ne_zero
              rw [Polynomial.coeff_sub, Polynomial.coeff_natDegree, ← heq, Polynomial.coeff_natDegree]
              exact sub_ne_zero.mpr (Ne.symm hlc_eq)
            rw [Polynomial.leadingCoeff, hdeg, Polynomial.coeff_sub, Polynomial.coeff_natDegree,
              ← heq, Polynomial.coeff_natDegree]
          apply sym_steinberg
          rw [hac_u, hac_v, hlc]
          have hdg : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
          field_simp; ring
      · have hlc : (g - f).leadingCoeff = -f.leadingCoeff := by
          rw [sub_eq_add_neg, Polynomial.leadingCoeff_add_of_degree_lt, Polynomial.leadingCoeff_neg]
          rw [Polynomial.degree_neg]
          exact Polynomial.degree_lt_degree hgt
        have hv_neg : acInf v = -acInf u := by
          ext; rw [hac_v, hlc, Units.val_neg, hac_u, neg_div]
        rw [hv_neg, sym_neg_self])

private lemma spInf_const (x : K2 F p) :
    spInf (K2.map (RatFunc.C : F →+* RatFunc F) x) = x := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    induction z using FreeAbelianGroup.induction_on with
    | zero => simp
    | of ab =>
      change spInf (K2.map RatFunc.C (sym F p ab.1 ab.2)) = sym F p ab.1 ab.2
      rw [K2.map_sym]
      change sym F p (acInf _) (acInf _) = sym F p ab.1 ab.2
      rw [acInf_C, acInf_C]
    | neg ab _ =>
      change spInf (K2.map RatFunc.C (-sym F p ab.1 ab.2)) = -sym F p ab.1 ab.2
      rw [map_neg, map_neg, K2.map_sym]
      change -sym F p (acInf _) (acInf _) = -sym F p ab.1 ab.2
      rw [acInf_C, acInf_C]
    | add z₁ z₂ ih₁ ih₂ =>
      rw [QuotientAddGroup.mk_add, map_add, map_add, ih₁, ih₂]

/-- Trailing-coefficient homomorphism `(RatFunc F)ˣ →* Fˣ` (angular component at `0`). -/
private noncomputable def acZero : (RatFunc F)ˣ →* Fˣ where
  toFun u :=
    Units.mk0 (RatFunc.num u.1).trailingCoeff (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr (RatFunc.num_ne_zero u.ne_zero)) *
    (Units.mk0 (RatFunc.denom u.1).trailingCoeff (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr (RatFunc.denom_ne_zero u.1)))⁻¹
  map_one' := by simp
  map_mul' u v := by
    have hmul := num_den_mul u v
    have htc := congrArg Polynomial.trailingCoeff hmul
    simp only [Polynomial.trailingCoeff_mul, Units.val_mul] at htc
    ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    have hdu : (RatFunc.denom (u : RatFunc F)).trailingCoeff ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr (RatFunc.denom_ne_zero _)
    have hdv : (RatFunc.denom (v : RatFunc F)).trailingCoeff ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr (RatFunc.denom_ne_zero _)
    have hduv : (RatFunc.denom ((u : RatFunc F) * (v : RatFunc F))).trailingCoeff ≠ 0 :=
      Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr (RatFunc.denom_ne_zero _)
    field_simp
    linear_combination htc

private lemma acZero_div {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : ((algebraMap F[X] (RatFunc F) f) / (algebraMap F[X] (RatFunc F) g)) ≠ 0) :
    (acZero (Units.mk0 _ h) : F) = f.trailingCoeff / g.trailingCoeff := by
  set u := Units.mk0 _ h
  have hEq := num_mul_den (u := u) hg rfl
  have htc := congrArg Polynomial.trailingCoeff hEq
  simp only [Polynomial.trailingCoeff_mul] at htc
  simp only [acZero, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
  have hdu : (RatFunc.denom u.1).trailingCoeff ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr (RatFunc.denom_ne_zero _)
  have hdg : g.trailingCoeff ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hg
  field_simp
  linear_combination htc

private lemma acZero_C (a : Fˣ) : acZero (Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom a) = a := by
  ext
  have h1 : ((Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom a : (RatFunc F)ˣ) : RatFunc F) =
      algebraMap F[X] (RatFunc F) (Polynomial.C (a : F)) / algebraMap F[X] (RatFunc F) 1 := by
    simp [RatFunc.algebraMap_C]
  have hne : (algebraMap F[X] (RatFunc F) (Polynomial.C (a : F)) / algebraMap F[X] (RatFunc F) 1) ≠ 0 := by
    rw [← h1]; exact Units.ne_zero _
  have heq : Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom a = Units.mk0 _ hne := Units.ext h1
  rw [heq, acZero_div (Polynomial.C_ne_zero.mpr a.ne_zero) one_ne_zero hne]
  simp [Polynomial.trailingCoeff, Polynomial.natTrailingDegree_C]

/-- Specialization at `0`: `K2 (RatFunc F) p →+ K2 F p`. -/
private noncomputable def spZero : K2 (RatFunc F) p →+ K2 F p :=
  K2.lift (fun u v => sym F p (acZero u) (acZero v))
    (fun u v w => by simp [sym_mul_left])
    (fun u v w => by simp [sym_mul_right])
    (fun u v => sym_nsmul_p _ _)
    (fun u v huv => by
      obtain ⟨f, g, hf, hg, hgf, hu_eq, hv_eq, hu_ne, hv_ne⟩ := sp_setup u v huv

      have hac_u : (acZero u : F) = f.trailingCoeff / g.trailingCoeff := by
        have : u = Units.mk0 _ hu_ne := Units.ext hu_eq
        rw [this]; exact acZero_div hf hg hu_ne
      have hac_v : (acZero v : F) = (g - f).trailingCoeff / g.trailingCoeff := by
        have : v = Units.mk0 _ hv_ne := Units.ext hv_eq
        rw [this]; exact acZero_div hgf hg hv_ne
      rcases lt_trichotomy f.natTrailingDegree g.natTrailingDegree with hlt | heq | hgt
      · have htd : (g - f).natTrailingDegree = f.natTrailingDegree := by
          apply le_antisymm
          · exact Polynomial.natTrailingDegree_le_of_ne_zero (by
              rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt, zero_sub, neg_ne_zero]
              exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hf)
          · exact Polynomial.le_natTrailingDegree hgf fun k hk => by
              rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hk.trans hlt),
                Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk, sub_self]
        have htc : (g - f).trailingCoeff = -f.trailingCoeff := by
          rw [Polynomial.trailingCoeff, htd, Polynomial.coeff_sub,
            Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt, zero_sub]; rfl
        have hv_neg : acZero v = -acZero u := by
          ext; rw [hac_v, htc, Units.val_neg, hac_u, neg_div]
        rw [hv_neg, sym_neg_self]
      · by_cases htc_eq : f.trailingCoeff = g.trailingCoeff
        · have hu1 : acZero u = 1 := by
            ext; rw [hac_u, htc_eq, div_self (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hg)]; rfl
          rw [hu1, sym_one_left]
        · have htd : (g - f).natTrailingDegree = g.natTrailingDegree := by
            apply le_antisymm
            · exact Polynomial.natTrailingDegree_le_of_ne_zero (by
                rw [Polynomial.coeff_sub]
                have hne : g.coeff g.natTrailingDegree ≠ f.coeff g.natTrailingDegree := by
                  intro h
                  apply htc_eq
                  rw [Polynomial.trailingCoeff, Polynomial.trailingCoeff, heq]
                  exact h.symm
                exact sub_ne_zero.mpr hne)
            · exact Polynomial.le_natTrailingDegree hgf fun k hk => by
                rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk,
                  Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (heq.symm ▸ hk), sub_self]
          have htc : (g - f).trailingCoeff = g.trailingCoeff - f.trailingCoeff := by
            rw [Polynomial.trailingCoeff, htd, Polynomial.coeff_sub]
            simp only [Polynomial.trailingCoeff, heq]
          apply sym_steinberg
          rw [hac_u, hac_v, htc]
          have hdg : g.trailingCoeff ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hg
          field_simp; ring
      · have htd : (g - f).natTrailingDegree = g.natTrailingDegree := by
          apply le_antisymm
          · exact Polynomial.natTrailingDegree_le_of_ne_zero (by
              rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hgt, sub_zero]
              exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hg)
          · exact Polynomial.le_natTrailingDegree hgf fun k hk => by
              rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk,
                Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hk.trans hgt), sub_self]
        have htc : (g - f).trailingCoeff = g.trailingCoeff := by
          rw [Polynomial.trailingCoeff, htd, Polynomial.coeff_sub,
            Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hgt, sub_zero]; rfl
        have hv1 : acZero v = 1 := by
          ext; rw [hac_v, htc, div_self (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hg)]; rfl
        rw [hv1, sym_one_right])

end Specializations

/- ### Section 3: Tame Symbols `tameSymbol P` on `K2 (RatFunc F) p` -/

section TameSymbol

variable {F : Type*} [Field F] {p : ℕ}

/-- Quotient `G / G^p` written additively as `Additive G ⧸ range (p • ·)`. -/
private def ModP (G : Type*) [CommGroup G] (p : ℕ) : Type _ :=
  Additive G ⧸ (nsmulAddMonoidHom p : Additive G →+ Additive G).range

private instance instAddCommGroupModP (G : Type*) [CommGroup G] (p : ℕ) :
    AddCommGroup (ModP G p) :=
  QuotientAddGroup.Quotient.addCommGroup _

private def mkModP {G : Type*} [CommGroup G] (p : ℕ) (u : G) : ModP G p :=
  QuotientAddGroup.mk (Additive.ofMul u)

private lemma mkModP_mul {G : Type*} [CommGroup G] (u v : G) :
    mkModP p (u * v) = mkModP p u + mkModP p v := rfl

private lemma mkModP_one {G : Type*} [CommGroup G] : mkModP (G := G) p 1 = 0 := rfl

private lemma mkModP_inv {G : Type*} [CommGroup G] (u : G) :
    mkModP p u⁻¹ = -mkModP p u := rfl

private lemma mkModP_nsmul_p {G : Type*} [CommGroup G] (u : G) :
    p • mkModP p u = 0 := by
  change QuotientAddGroup.mk (p • Additive.ofMul u) = (0 : Additive G ⧸ _)
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨Additive.ofMul u, rfl⟩

private lemma mkModP_pow_p {G : Type*} [CommGroup G] (u : G) :
    mkModP p (u ^ p) = 0 := by
  have : mkModP p (u ^ p) = p • mkModP p u := by
    change QuotientAddGroup.mk (Additive.ofMul (u ^ p)) =
      (QuotientAddGroup.mk (p • Additive.ofMul u) : Additive G ⧸ _)
    simp [ofMul_pow]
  rw [this, mkModP_nsmul_p]

private lemma mkModP_eq_zero_iff {G : Type*} [CommGroup G] (u : G) :
    mkModP p u = 0 ↔ ∃ w : G, w ^ p = u := by
  change (QuotientAddGroup.mk (Additive.ofMul u) : Additive G ⧸ _) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨Additive.toMul w, ?_⟩
    apply Additive.ofMul.injective
    simpa [ofMul_pow] using hw
  · rintro ⟨w, rfl⟩
    exact ⟨Additive.ofMul w, by simp [ofMul_pow]⟩

/-- Extract `(v, u)` with `f = P ^ v * u` and `¬ P ∣ u` by strong recursion on `f.natDegree`. -/
private noncomputable def polyValUnit (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) :
    ∀ (n : ℕ) (f : F[X]), f ≠ 0 → f.natDegree ≤ n → ℕ × F[X]
  | 0, f, _, _ => (0, f)
  | n + 1, f, hf, hdeg =>
    open scoped Classical in
    if hdvd : P ∣ f then
      have hPdeg : 1 ≤ P.natDegree := hPi.natDegree_pos
      have hq_eq : P * (f /ₘ P) = f := by
        have hr : f %ₘ P = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr hdvd
        have hdiv := Polynomial.modByMonic_add_div f P
        rw [hr, zero_add] at hdiv; exact hdiv
      have hq_ne : f /ₘ P ≠ 0 := fun h0 => hf (by rw [← hq_eq, h0, mul_zero])
      have hq_deg : (f /ₘ P).natDegree ≤ n := by
        have h1 : f.natDegree = P.natDegree + (f /ₘ P).natDegree := by
          conv_lhs => rw [← hq_eq]
          exact Polynomial.natDegree_mul hPi.ne_zero hq_ne
        omega
      let res := polyValUnit P hPm hPi n (f /ₘ P) hq_ne hq_deg
      (res.1 + 1, res.2)
    else
      (0, f)

private lemma polyValUnit_spec (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) :
    ∀ (n : ℕ) (f : F[X]) (hf : f ≠ 0) (hdeg : f.natDegree ≤ n),
      let r := polyValUnit P hPm hPi n f hf hdeg
      f = P ^ r.1 * r.2 ∧ ¬ P ∣ r.2 := by
  intro n
  induction n with
  | zero =>
    intro f hf hdeg
    simp only [polyValUnit]
    refine ⟨by simp, ?_⟩
    intro hdvd
    have hPdeg : 1 ≤ P.natDegree := hPi.natDegree_pos
    have := Polynomial.natDegree_le_of_dvd hdvd hf
    omega
  | succ n ih =>
    intro f hf hdeg
    unfold polyValUnit
    split_ifs with hdvd
    · have hq_eq : P * (f /ₘ P) = f := by
        have hr : f %ₘ P = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr hdvd
        have hdiv := Polynomial.modByMonic_add_div f P
        rw [hr, zero_add] at hdiv; exact hdiv
      have hq_ne : f /ₘ P ≠ 0 := fun h0 => hf (by rw [← hq_eq, h0, mul_zero])
      have hPdeg : 1 ≤ P.natDegree := hPi.natDegree_pos
      have hq_deg : (f /ₘ P).natDegree ≤ n := by
        have h1 : f.natDegree = P.natDegree + (f /ₘ P).natDegree := by
          conv_lhs => rw [← hq_eq]
          exact Polynomial.natDegree_mul hPi.ne_zero hq_ne
        omega
      have ⟨h1, h2⟩ := ih (f /ₘ P) hq_ne hq_deg
      refine ⟨?_, h2⟩
      rw [pow_succ', mul_assoc, ← h1, hq_eq]
    · exact ⟨by simp, hdvd⟩

private noncomputable def ordP (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (f : F[X]) (hf : f ≠ 0) : ℕ :=
  (polyValUnit P hPm hPi f.natDegree f hf le_rfl).1

private noncomputable def unitP (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (f : F[X]) (hf : f ≠ 0) : F[X] :=
  (polyValUnit P hPm hPi f.natDegree f hf le_rfl).2

private lemma eq_pow_ordP_mul_unitP (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (f : F[X]) (hf : f ≠ 0) :
    f = P ^ ordP P hPm hPi f hf * unitP P hPm hPi f hf :=
  (polyValUnit_spec P hPm hPi f.natDegree f hf le_rfl).1

private lemma not_dvd_unitP (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (f : F[X]) (hf : f ≠ 0) :
    ¬ P ∣ unitP P hPm hPi f hf :=
  (polyValUnit_spec P hPm hPi f.natDegree f hf le_rfl).2

private lemma ordP_unitP_unique (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    {f u : F[X]} (hf : f ≠ 0) {v : ℕ} (heq : f = P ^ v * u) (hndvd : ¬ P ∣ u) :
    v = ordP P hPm hPi f hf ∧ u = unitP P hPm hPi f hf := by
  have hspec := eq_pow_ordP_mul_unitP P hPm hPi f hf
  have hndvd' := not_dvd_unitP P hPm hPi f hf
  set v' := ordP P hPm hPi f hf
  set u' := unitP P hPm hPi f hf
  have hrel : P ^ v * u = P ^ v' * u' := heq.symm.trans hspec
  have hv : v = v' := by
    rcases lt_trichotomy v v' with hlt | heq_v | hgt
    · exfalso; apply hndvd
      have h1 : P ^ v * u = P ^ v * (P ^ (v' - v) * u') := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]; exact hrel
      have h2 : u = P ^ (v' - v) * u' := mul_left_cancel₀ (pow_ne_zero v hPi.ne_zero) h1
      rw [h2]
      exact dvd_mul_of_dvd_left (dvd_pow_self P (by omega)) u'
    · exact heq_v
    · exfalso; apply hndvd'
      have h1 : P ^ v' * (P ^ (v - v') * u) = P ^ v' * u' := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hgt.le]; exact hrel
      have h2 : u' = P ^ (v - v') * u := (mul_left_cancel₀ (pow_ne_zero v' hPi.ne_zero) h1).symm
      rw [h2]
      exact dvd_mul_of_dvd_left (dvd_pow_self P (by omega)) u
  subst hv
  exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero v' hPi.ne_zero) hrel⟩

private lemma ordP_mul (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    ordP P hPm hPi (f * g) (mul_ne_zero hf hg) = ordP P hPm hPi f hf + ordP P hPm hPi g hg := by
  have h1 := eq_pow_ordP_mul_unitP P hPm hPi f hf
  have h2 := eq_pow_ordP_mul_unitP P hPm hPi g hg
  have hmul : f * g = P ^ (ordP P hPm hPi f hf + ordP P hPm hPi g hg) *
      (unitP P hPm hPi f hf * unitP P hPm hPi g hg) := by
    rw [pow_add]; calc f * g = (P ^ ordP P hPm hPi f hf * unitP P hPm hPi f hf) *
          (P ^ ordP P hPm hPi g hg * unitP P hPm hPi g hg) := by rw [← h1, ← h2]
      _ = _ := by ring
  have hndvd : ¬ P ∣ (unitP P hPm hPi f hf * unitP P hPm hPi g hg) := fun h =>
    (hPi.prime.dvd_mul.mp h).elim (not_dvd_unitP P hPm hPi f hf) (not_dvd_unitP P hPm hPi g hg)
  exact (ordP_unitP_unique P hPm hPi (mul_ne_zero hf hg) hmul hndvd).1.symm

private lemma unitP_mul (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    unitP P hPm hPi (f * g) (mul_ne_zero hf hg) = unitP P hPm hPi f hf * unitP P hPm hPi g hg := by
  have h1 := eq_pow_ordP_mul_unitP P hPm hPi f hf
  have h2 := eq_pow_ordP_mul_unitP P hPm hPi g hg
  have hmul : f * g = P ^ (ordP P hPm hPi f hf + ordP P hPm hPi g hg) *
      (unitP P hPm hPi f hf * unitP P hPm hPi g hg) := by
    rw [pow_add]; calc f * g = (P ^ ordP P hPm hPi f hf * unitP P hPm hPi f hf) *
          (P ^ ordP P hPm hPi g hg * unitP P hPm hPi g hg) := by rw [← h1, ← h2]
      _ = _ := by ring
  have hndvd : ¬ P ∣ (unitP P hPm hPi f hf * unitP P hPm hPi g hg) := fun h =>
    (hPi.prime.dvd_mul.mp h).elim (not_dvd_unitP P hPm hPi f hf) (not_dvd_unitP P hPm hPi g hg)
  exact (ordP_unitP_unique P hPm hPi (mul_ne_zero hf hg) hmul hndvd).2.symm

/-- `P`-adic valuation `(RatFunc F)ˣ →* Multiplicative ℤ`, written as a function to `ℤ`. -/
private noncomputable def valP (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (u : (RatFunc F)ˣ) : ℤ :=
  (ordP P hPm hPi (RatFunc.num u.1) (RatFunc.num_ne_zero u.ne_zero) : ℤ) -
  (ordP P hPm hPi (RatFunc.denom u.1) (RatFunc.denom_ne_zero u.1) : ℤ)

private lemma valP_div (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : ((algebraMap F[X] (RatFunc F) f) / (algebraMap F[X] (RatFunc F) g)) ≠ 0) :
    valP P hPm hPi (Units.mk0 _ h) = (ordP P hPm hPi f hf : ℤ) - (ordP P hPm hPi g hg : ℤ) := by
  set u := Units.mk0 _ h
  have hEq := num_mul_den (u := u) hg rfl
  open scoped Classical in
  have hord := congrArg (fun q : F[X] =>
    if hq : q ≠ 0 then ordP P hPm hPi q hq else 0) hEq
  have hne1 : RatFunc.num u.1 * g ≠ 0 := mul_ne_zero (RatFunc.num_ne_zero u.ne_zero) hg
  have hne2 : f * RatFunc.denom u.1 ≠ 0 := mul_ne_zero hf (RatFunc.denom_ne_zero u.1)
  rw [dif_pos hne1, dif_pos hne2] at hord
  rw [ordP_mul P hPm hPi (RatFunc.num_ne_zero u.ne_zero) hg,
      ordP_mul P hPm hPi hf (RatFunc.denom_ne_zero u.1)] at hord
  unfold valP
  omega

private lemma valP_mul (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (u v : (RatFunc F)ˣ) :
    valP P hPm hPi (u * v) = valP P hPm hPi u + valP P hPm hPi v := by
  have hmul : ((u * v : (RatFunc F)ˣ) : RatFunc F) =
      algebraMap F[X] (RatFunc F) (RatFunc.num u.1 * RatFunc.num v.1) /
      algebraMap F[X] (RatFunc F) (RatFunc.denom u.1 * RatFunc.denom v.1) := by
    simp only [Units.val_mul, map_mul]
    conv_lhs => rw [← RatFunc.num_div_denom u.1, ← RatFunc.num_div_denom v.1, div_mul_div_comm]
  have hne : algebraMap F[X] (RatFunc F) (RatFunc.num u.1 * RatFunc.num v.1) /
      algebraMap F[X] (RatFunc F) (RatFunc.denom u.1 * RatFunc.denom v.1) ≠ 0 := hmul ▸ (u * v).ne_zero
  have heq : u * v = Units.mk0 _ hne := Units.ext hmul
  rw [heq, valP_div P hPm hPi (mul_ne_zero (RatFunc.num_ne_zero u.ne_zero) (RatFunc.num_ne_zero v.ne_zero))
      (mul_ne_zero (RatFunc.denom_ne_zero u.1) (RatFunc.denom_ne_zero v.1)) hne,
      ordP_mul P hPm hPi (RatFunc.num_ne_zero u.ne_zero) (RatFunc.num_ne_zero v.ne_zero),
      ordP_mul P hPm hPi (RatFunc.denom_ne_zero u.1) (RatFunc.denom_ne_zero v.1)]
  unfold valP; push_cast; ring

/-- Any polynomial not divisible by irreducible `P` maps to a unit in `AdjoinRoot P` (using only `CommRing`, avoiding the `Field` diamond). -/
private lemma isUnit_adjoinRoot_mk (P : F[X]) (hPi : Irreducible P) {u : F[X]} (hnd : ¬ P ∣ u) :
    IsUnit (AdjoinRoot.mk P u) := by
  have hcop : IsCoprime P u := (hPi.isCoprime_or_dvd u).resolve_right hnd
  obtain ⟨a, b, hab⟩ := hcop
  rw [isUnit_iff_exists_inv]
  refine ⟨AdjoinRoot.mk P b, ?_⟩
  have h := congrArg (AdjoinRoot.mk P) hab
  simp only [map_add, map_mul, map_one, AdjoinRoot.mk_self, mul_zero, zero_add] at h
  rw [mul_comm]; exact h

/-- Residue of the `P`-unit part in `(AdjoinRoot P)ˣ`. -/
private noncomputable def resP (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    (u : (RatFunc F)ˣ) : (AdjoinRoot P)ˣ :=
  (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi (RatFunc.num (u : RatFunc F)) (RatFunc.num_ne_zero u.ne_zero))).unit *
  ((isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi (RatFunc.denom (u : RatFunc F)) (RatFunc.denom_ne_zero (u : RatFunc F)))).unit)⁻¹

private lemma resP_div (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : ((algebraMap F[X] (RatFunc F) f) / (algebraMap F[X] (RatFunc F) g)) ≠ 0) :
    resP P hPm hPi (Units.mk0 _ h) =
      (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi f hf)).unit *
      ((isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi g hg)).unit)⁻¹ := by
  set u := Units.mk0 _ h
  have hEq : RatFunc.num (u : RatFunc F) * g = f * RatFunc.denom (u : RatFunc F) := by
    have h1 := RatFunc.num_div_denom (u : RatFunc F)
    have h2 : (u : RatFunc F) = algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) g := rfl
    rw [← h1] at h2
    have hdg : algebraMap F[X] (RatFunc F) g ≠ 0 := RatFunc.algebraMap_ne_zero hg
    have hdu : algebraMap F[X] (RatFunc F) (RatFunc.denom (u : RatFunc F)) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
    have halg : algebraMap F[X] (RatFunc F) (RatFunc.num (u : RatFunc F) * g) =
        algebraMap F[X] (RatFunc F) (f * RatFunc.denom (u : RatFunc F)) := by
      simp only [map_mul]; field_simp at h2; linear_combination h2
    exact (IsFractionRing.injective F[X] (RatFunc F)) halg
  open scoped Classical in
  have hunit := congrArg (fun q : F[X] =>
    if hq : q ≠ 0 then unitP P hPm hPi q hq else 0) hEq
  have hne1 : RatFunc.num (u : RatFunc F) * g ≠ 0 := mul_ne_zero (RatFunc.num_ne_zero u.ne_zero) hg
  have hne2 : f * RatFunc.denom (u : RatFunc F) ≠ 0 := mul_ne_zero hf (RatFunc.denom_ne_zero (u : RatFunc F))
  rw [dif_pos hne1, dif_pos hne2] at hunit
  rw [unitP_mul P hPm hPi (RatFunc.num_ne_zero u.ne_zero) hg,
      unitP_mul P hPm hPi hf (RatFunc.denom_ne_zero (u : RatFunc F))] at hunit
  have hmk := congrArg (AdjoinRoot.mk P) hunit
  simp only [map_mul] at hmk
  set un := (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi (RatFunc.num (u : RatFunc F)) (RatFunc.num_ne_zero u.ne_zero))).unit
  set ud := (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi (RatFunc.denom (u : RatFunc F)) (RatFunc.denom_ne_zero (u : RatFunc F)))).unit
  set uf := (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi f hf)).unit
  set ug := (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi g hg)).unit
  have heq_u : un * ug = uf * ud := by
    ext; simpa [un, ud, uf, ug] using hmk
  show un * ud⁻¹ = uf * ug⁻¹
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, mul_comm ug⁻¹ ud, ← mul_assoc, ← mul_inv_eq_iff_eq_mul,
    inv_inv, ← heq_u]

private lemma resP_mul (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    (u v : (RatFunc F)ˣ) :
    resP P hPm hPi (u * v) = resP P hPm hPi u * resP P hPm hPi v := by
  have hmul : ((u * v : (RatFunc F)ˣ) : RatFunc F) =
      algebraMap F[X] (RatFunc F) (RatFunc.num (u : RatFunc F) * RatFunc.num (v : RatFunc F)) /
      algebraMap F[X] (RatFunc F) (RatFunc.denom (u : RatFunc F) * RatFunc.denom (v : RatFunc F)) := by
    simp only [Units.val_mul, map_mul]
    conv_lhs => rw [← RatFunc.num_div_denom (u : RatFunc F), ← RatFunc.num_div_denom (v : RatFunc F), div_mul_div_comm]
  have hne : algebraMap F[X] (RatFunc F) (RatFunc.num (u : RatFunc F) * RatFunc.num (v : RatFunc F)) /
      algebraMap F[X] (RatFunc F) (RatFunc.denom (u : RatFunc F) * RatFunc.denom (v : RatFunc F)) ≠ 0 :=
    hmul ▸ (u * v).ne_zero
  have heq : u * v = Units.mk0 _ hne := Units.ext hmul
  rw [heq, resP_div P hPm hPi (mul_ne_zero (RatFunc.num_ne_zero u.ne_zero) (RatFunc.num_ne_zero v.ne_zero))
      (mul_ne_zero (RatFunc.denom_ne_zero (u : RatFunc F)) (RatFunc.denom_ne_zero (v : RatFunc F))) hne]
  have hnum : (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi _ (mul_ne_zero (RatFunc.num_ne_zero u.ne_zero) (RatFunc.num_ne_zero v.ne_zero)))).unit =
      (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi _ (RatFunc.num_ne_zero u.ne_zero))).unit *
      (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi _ (RatFunc.num_ne_zero v.ne_zero))).unit := by
    ext; simp only [Units.val_mul, IsUnit.unit_spec]; rw [unitP_mul, map_mul]
  have hden : (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi _ (mul_ne_zero (RatFunc.denom_ne_zero (u : RatFunc F)) (RatFunc.denom_ne_zero (v : RatFunc F))))).unit =
      (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi _ (RatFunc.denom_ne_zero (u : RatFunc F)))).unit *
      (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi _ (RatFunc.denom_ne_zero (v : RatFunc F)))).unit := by
    ext; simp only [Units.val_mul, IsUnit.unit_spec]; rw [unitP_mul, map_mul]
  rw [hnum, hden]; unfold resP; rw [mul_inv, mul_mul_mul_comm]

/-- The tame symbol `∂_P : K2 (RatFunc F) p →+ ModP (AdjoinRoot P)ˣ p` when `-1` is a `p`-th power in `F`. -/
private noncomputable def tameSymbol (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    (hneg : ∃ u : Fˣ, u ^ p = -1) :
    K2 (RatFunc F) p →+ ModP (AdjoinRoot P)ˣ p :=
  K2.lift (fun u v => valP P hPm hPi u • mkModP p (resP P hPm hPi v) -
                      valP P hPm hPi v • mkModP p (resP P hPm hPi u))
    (fun u v w => by
      rw [valP_mul, resP_mul, mkModP_mul, add_zsmul, zsmul_add]; abel)
    (fun u v w => by
      rw [valP_mul, resP_mul, mkModP_mul, add_zsmul, zsmul_add]; abel)
    (fun u v => by
      rw [nsmul_sub, ← natCast_zsmul, ← mul_zsmul, mul_comm (p : ℤ), mul_zsmul, natCast_zsmul,
          mkModP_nsmul_p, zsmul_zero, ← natCast_zsmul, ← mul_zsmul, mul_comm (p : ℤ), mul_zsmul,
          natCast_zsmul, mkModP_nsmul_p, zsmul_zero, sub_self])
    (fun u v huv => by
      obtain ⟨f, g, hf, hg, hgf, hu_eq, hv_eq, hu_ne, hv_ne⟩ := sp_setup u v huv

      have hu_mk : u = Units.mk0 _ hu_ne := Units.ext hu_eq
      have hv_mk : v = Units.mk0 _ hv_ne := Units.ext hv_eq
      set ef := ordP P hPm hPi f hf
      set eg := ordP P hPm hPi g hg
      set uf := unitP P hPm hPi f hf
      set ug := unitP P hPm hPi g hg
      have hfeq : f = P ^ ef * uf := eq_pow_ordP_mul_unitP P hPm hPi f hf
      have hgeq : g = P ^ eg * ug := eq_pow_ordP_mul_unitP P hPm hPi g hg
      have hnd_f : ¬ P ∣ uf := not_dvd_unitP P hPm hPi f hf
      have hnd_g : ¬ P ∣ ug := not_dvd_unitP P hPm hPi g hg
      have hvu : valP P hPm hPi u = (ef : ℤ) - (eg : ℤ) := by rw [hu_mk]; exact valP_div P hPm hPi hf hg hu_ne
      have hru : resP P hPm hPi u =
          (isUnit_adjoinRoot_mk P hPi hnd_f).unit * ((isUnit_adjoinRoot_mk P hPi hnd_g).unit)⁻¹ := by
        rw [hu_mk]; exact resP_div P hPm hPi hf hg hu_ne
      rcases lt_trichotomy ef eg with hlt | heq | hgt
      · -- `valP u < 0`: `ordP (g - f) = ef`, `resP v = -resP u`
        have hsub_eq : g - f = P ^ ef * (P ^ (eg - ef) * ug - uf) := by
          rw [mul_sub, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le, ← hgeq, ← hfeq]
        have hnd_sub : ¬ P ∣ (P ^ (eg - ef) * ug - uf) := by
          intro h
          have h1 : P ∣ P ^ (eg - ef) * ug := dvd_mul_of_dvd_left (dvd_pow_self P (by omega)) ug
          exact hnd_f (by simpa using dvd_sub h1 h)
        have ⟨hov, huv_p⟩ := ordP_unitP_unique P hPm hPi hgf hsub_eq hnd_sub
        have hvv : valP P hPm hPi v = (ef : ℤ) - (eg : ℤ) := by
          rw [hv_mk, valP_div P hPm hPi hgf hg hv_ne, ← hov]
        have hrv : resP P hPm hPi v = -resP P hPm hPi u := by
          rw [hv_mk, resP_div P hPm hPi hgf hg hv_ne, hru, ← neg_mul]
          congr 1
          ext
          simp only [IsUnit.unit_spec, Units.val_neg]
          rw [← huv_p, map_sub, map_mul, map_pow, AdjoinRoot.mk_self, zero_pow (by omega), zero_mul, zero_sub]
        have hneg_mod : mkModP p (-resP P hPm hPi u) = mkModP p (resP P hPm hPi u) := by
          obtain ⟨w, hw⟩ := hneg
          have hw' : (Units.map (AdjoinRoot.of P).toMonoidHom w) ^ p = (-1 : (AdjoinRoot P)ˣ) := by
            ext; change ((AdjoinRoot.of P) (w : F)) ^ p = -1
            rw [← map_pow]
            have : (w : F) ^ p = -1 := by simpa using congrArg Units.val hw
            rw [this, map_neg, map_one]
          rw [show -resP P hPm hPi u = (-1) * resP P hPm hPi u by simp, mkModP_mul, ← hw', mkModP_pow_p, zero_add]
        rw [hvu, hvv, hrv, hneg_mod, sub_self]
      · -- `valP u = 0`: either `valP v = 0`, or `resP u = 1`
        have hvu0 : valP P hPm hPi u = 0 := by rw [hvu, heq, sub_self]
        rw [hvu0, zero_zsmul, zero_sub]
        have hsub_eq : g - f = P ^ eg * (ug - uf) := by rw [mul_sub, ← hgeq, ← heq, ← hfeq]
        by_cases hdvd : P ∣ (ug - uf)
        · have hru1 : resP P hPm hPi u = 1 := by
            rw [hru, mul_inv_eq_one]
            ext
            simp only [IsUnit.unit_spec]
            have h0 : AdjoinRoot.mk P (ug - uf) = 0 := AdjoinRoot.mk_eq_zero.mpr hdvd
            rw [map_sub, sub_eq_zero] at h0
            exact h0.symm
          rw [hru1, mkModP_one, zsmul_zero, neg_zero]
        · have ⟨hov, _⟩ := ordP_unitP_unique P hPm hPi hgf hsub_eq hdvd
          have hvv0 : valP P hPm hPi v = 0 := by
            rw [hv_mk, valP_div P hPm hPi hgf hg hv_ne, ← hov, sub_self]
          rw [hvv0, zero_zsmul, neg_zero]
      · -- `valP u > 0`: `ordP (g - f) = eg`, `resP v = 1`
        have hsub_eq : g - f = P ^ eg * (ug - P ^ (ef - eg) * uf) := by
          rw [mul_sub, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hgt.le, ← hgeq, ← hfeq]
        have hnd_sub : ¬ P ∣ (ug - P ^ (ef - eg) * uf) := by
          intro h
          have h1 : P ∣ P ^ (ef - eg) * uf := dvd_mul_of_dvd_left (dvd_pow_self P (by omega)) uf
          exact hnd_g (by simpa using dvd_add h h1)
        have ⟨hov, huv_p⟩ := ordP_unitP_unique P hPm hPi hgf hsub_eq hnd_sub
        have hvv0 : valP P hPm hPi v = 0 := by
          rw [hv_mk, valP_div P hPm hPi hgf hg hv_ne, ← hov, sub_self]
        have hrv1 : resP P hPm hPi v = 1 := by
          rw [hv_mk, resP_div P hPm hPi hgf hg hv_ne, mul_inv_eq_one]
          ext
          simp only [IsUnit.unit_spec]
          rw [← huv_p, map_sub, map_mul, map_pow, AdjoinRoot.mk_self, zero_pow (by omega), zero_mul, sub_zero]
        rw [hvv0, hrv1, mkModP_one, zsmul_zero, zero_zsmul, sub_self])

end TameSymbol

/- ### Section 4: Milnor's Degree-Descent Lemma on `K2 (RatFunc F) p` -/

section DegreeDescent

variable {F : Type*} [Field F] {p : ℕ}

/-- Embed a nonzero polynomial `f : F[X]` as a unit of `RatFunc F`. -/
private noncomputable def polyUnit (f : F[X]) (hf : f ≠ 0) : (RatFunc F)ˣ :=
  Units.mk0 (algebraMap F[X] (RatFunc F) f) (RatFunc.algebraMap_ne_zero hf)

private lemma polyUnit_val (f : F[X]) (hf : f ≠ 0) :
    (polyUnit f hf : RatFunc F) = algebraMap F[X] (RatFunc F) f := rfl

private lemma polyUnit_mul {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    polyUnit (f * g) (mul_ne_zero hf hg) = polyUnit f hf * polyUnit g hg := by
  ext; simp [polyUnit, map_mul]

private lemma polyUnit_C (c : Fˣ) :
    polyUnit (Polynomial.C (c : F)) (Polynomial.C_ne_zero.mpr c.ne_zero) =
      Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom c := by
  ext; simp [polyUnit, RatFunc.algebraMap_C]

private lemma ordP_one (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) :
    ordP P hPm hPi 1 one_ne_zero = 0 := by
  have h := ordP_unitP_unique P hPm hPi (one_ne_zero (α := F[X])) (v := 0) (u := 1) (by simp)
    (fun hd => hPi.not_isUnit (isUnit_of_dvd_one hd))
  exact h.1.symm

private lemma unitP_one (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) :
    unitP P hPm hPi 1 one_ne_zero = 1 := by
  have h := ordP_unitP_unique P hPm hPi (one_ne_zero (α := F[X])) (v := 0) (u := 1) (by simp)
    (fun hd => hPi.not_isUnit (isUnit_of_dvd_one hd))
  exact h.2.symm

private lemma valP_polyUnit (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (f : F[X]) (hf : f ≠ 0) :
    valP P hPm hPi (polyUnit f hf) = (ordP P hPm hPi f hf : ℤ) := by
  have h1 : (polyUnit f hf : RatFunc F) =
      algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) 1 := by
    simp [polyUnit]
  have hne : algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) 1 ≠ 0 :=
    h1 ▸ (polyUnit f hf).ne_zero
  have heq : polyUnit f hf = Units.mk0 _ hne := Units.ext h1
  rw [heq, valP_div P hPm hPi hf one_ne_zero hne, ordP_one P hPm hPi, Nat.cast_zero, sub_zero]

private lemma resP_polyUnit (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (f : F[X]) (hf : f ≠ 0) :
    resP P hPm hPi (polyUnit f hf) =
      (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi f hf)).unit := by
  have h1 : (polyUnit f hf : RatFunc F) =
      algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) 1 := by
    simp [polyUnit]
  have hne : algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) 1 ≠ 0 :=
    h1 ▸ (polyUnit f hf).ne_zero
  have heq : polyUnit f hf = Units.mk0 _ hne := Units.ext h1
  rw [heq, resP_div P hPm hPi hf one_ne_zero hne]
  have h1u : (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi 1 one_ne_zero)).unit = 1 := by
    ext; simp [unitP_one]
  rw [h1u, inv_one, mul_one]

private lemma valP_polyUnit_self (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) :
    valP P hPm hPi (polyUnit P hPi.ne_zero) = 1 := by
  rw [valP_polyUnit]
  have h := ordP_unitP_unique P hPm hPi hPi.ne_zero (v := 1) (u := 1) (by simp)
    (fun hd => hPi.not_isUnit (isUnit_of_dvd_one hd))
  rw [← h.1]; rfl

private lemma valP_polyUnit_of_not_dvd (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    {f : F[X]} (hf : f ≠ 0) (hnd : ¬ P ∣ f) :
    valP P hPm hPi (polyUnit f hf) = 0 := by
  rw [valP_polyUnit]
  have h := ordP_unitP_unique P hPm hPi hf (v := 0) (u := f) (by simp) hnd
  rw [← h.1]; rfl

private lemma resP_polyUnit_of_not_dvd (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    {f : F[X]} (hf : f ≠ 0) (hnd : ¬ P ∣ f) :
    resP P hPm hPi (polyUnit f hf) = (isUnit_adjoinRoot_mk P hPi hnd).unit := by
  rw [resP_polyUnit]
  have h := ordP_unitP_unique P hPm hPi hf (v := 0) (u := f) (by simp) hnd
  ext; simp [← h.2]

private lemma valP_C (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (c : Fˣ) :
    valP P hPm hPi (Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom c) = 0 := by
  rw [← polyUnit_C]
  apply valP_polyUnit_of_not_dvd
  intro hd
  have h1 := Polynomial.natDegree_le_of_dvd hd (Polynomial.C_ne_zero.mpr c.ne_zero)
  have h2 := hPi.natDegree_pos
  simp at h1; omega

private lemma resP_C (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (c : Fˣ) :
    resP P hPm hPi (Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom c) =
      Units.map (AdjoinRoot.of P).toMonoidHom c := by
  rw [← polyUnit_C]
  have hnd : ¬ P ∣ Polynomial.C (c : F) := by
    intro hd
    have h1 := Polynomial.natDegree_le_of_dvd hd (Polynomial.C_ne_zero.mpr c.ne_zero)
    have h2 := hPi.natDegree_pos
    simp at h1; omega
  rw [resP_polyUnit_of_not_dvd P hPm hPi _ hnd]
  ext; simp only [IsUnit.unit_spec, Units.coe_map, MonoidHom.coe_coe]; rfl

private lemma tameSymbol_sym (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    (hneg : ∃ u : Fˣ, u ^ p = -1) (u v : (RatFunc F)ˣ) :
    tameSymbol (p := p) P hPm hPi hneg (sym (RatFunc F) p u v) =
      valP P hPm hPi u • mkModP p (resP P hPm hPi v) -
      valP P hPm hPi v • mkModP p (resP P hPm hPi u) :=
  K2.lift_sym _ _ _ _ _ u v

/-- Subgroup `U_le d` of `(RatFunc F)ˣ` generated by constants and monic irreducibles of degree `≤ d`. -/
private noncomputable def U_le (F : Type*) [Field F] (d : ℕ) : Subgroup (RatFunc F)ˣ :=
  Subgroup.closure
    ({ u | ∃ c : Fˣ, u = Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom c } ∪
     { u | ∃ (Q : F[X]) (_ : Q.Monic) (hQi : Irreducible Q), Q.natDegree ≤ d ∧ u = polyUnit Q hQi.ne_zero })

private lemma U_le_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : U_le F d₁ ≤ U_le F d₂ := by
  apply Subgroup.closure_mono
  rintro u (⟨c, rfl⟩ | ⟨Q, hQm, hQi, hQd, rfl⟩)
  · exact Or.inl ⟨c, rfl⟩
  · exact Or.inr ⟨Q, hQm, hQi, hQd.trans h, rfl⟩

private lemma C_mem_U_le (d : ℕ) (c : Fˣ) :
    Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom c ∈ U_le F d :=
  Subgroup.subset_closure (Or.inl ⟨c, rfl⟩)

private lemma polyUnit_mem_U_le_of_irred {d : ℕ} {Q : F[X]} (hQm : Q.Monic) (hQi : Irreducible Q)
    (hQd : Q.natDegree ≤ d) : polyUnit Q hQi.ne_zero ∈ U_le F d :=
  Subgroup.subset_closure (Or.inr ⟨Q, hQm, hQi, hQd, rfl⟩)

private lemma polyUnit_mem_U_le : ∀ (n : ℕ) (f : F[X]) (hf : f ≠ 0), f.natDegree ≤ n →
    polyUnit f hf ∈ U_le F n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f hf hdeg
    by_cases h0 : f.natDegree = 0
    · have hfc : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hc0 : f.coeff 0 ≠ 0 := fun h => hf (by rw [hfc, h, map_zero])
      have hpu : polyUnit f hf = Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom (Units.mk0 _ hc0) := by
        rw [← polyUnit_C]; ext; simp only [polyUnit, Units.val_mk0]; rw [← hfc]
      rw [hpu]; exact C_mem_U_le n _
    · set c := Units.mk0 f.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hf)
      set fm := Polynomial.C ((c⁻¹ : Fˣ) : F) * f
      have hfm_monic : fm.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        simp only [c, Units.val_inv_eq_inv_val, Units.val_mk0]
        exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf)
      have hfm_ne : fm ≠ 0 := hfm_monic.ne_zero
      have hfm_deg : fm.natDegree = f.natDegree := by
        rw [Polynomial.natDegree_C_mul (Units.ne_zero c⁻¹)]
      have hf_eq : f = Polynomial.C (c : F) * fm := by
        simp only [fm, ← mul_assoc, ← map_mul, c, Units.val_inv_eq_inv_val, Units.val_mk0]
        rw [mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf), map_one, one_mul]
      have hpu_eq : polyUnit f hf =
          Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom c * polyUnit fm hfm_ne := by
        rw [← polyUnit_C]; ext; simp [polyUnit, hf_eq, map_mul]
      rw [hpu_eq]
      apply Subgroup.mul_mem _ (C_mem_U_le n c)
      by_cases hirr : Irreducible fm
      · exact polyUnit_mem_U_le_of_irred hfm_monic hirr (hfm_deg ▸ hdeg)
      · have hnotu : ¬ IsUnit fm := fun hu => by
          have := Polynomial.natDegree_eq_zero_of_isUnit hu
          omega
        rw [irreducible_iff] at hirr
        push_neg at hirr
        obtain ⟨g, h, hgh, hng, hnh⟩ := hirr hnotu
        have hg_ne : g ≠ 0 := fun h0 => hfm_ne (by rw [hgh, h0, zero_mul])
        have hh_ne : h ≠ 0 := fun h0 => hfm_ne (by rw [hgh, h0, mul_zero])
        have hg_pos : 0 < g.natDegree := by
          by_contra hle; push_neg at hle
          have hgz : g.natDegree = 0 := Nat.eq_zero_of_le_zero hle
          have hgc : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hgz
          have hc : g.coeff 0 ≠ 0 := fun hc0 => hg_ne (by rw [hgc, hc0, map_zero])
          exact hng (hgc ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
        have hh_pos : 0 < h.natDegree := by
          by_contra hle; push_neg at hle
          have hhz : h.natDegree = 0 := Nat.eq_zero_of_le_zero hle
          have hhc : h = Polynomial.C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hhz
          have hc : h.coeff 0 ≠ 0 := fun hc0 => hh_ne (by rw [hhc, hc0, map_zero])
          exact hnh (hhc ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
        have hsum : fm.natDegree = g.natDegree + h.natDegree := by
          rw [hgh, Polynomial.natDegree_mul hg_ne hh_ne]
        have hfm_mul : polyUnit fm hfm_ne = polyUnit g hg_ne * polyUnit h hh_ne := by
          ext; simp [polyUnit, hgh, map_mul]
        rw [hfm_mul]
        exact Subgroup.mul_mem _
          (U_le_mono (by omega : g.natDegree ≤ n) (ih g.natDegree (by omega) g hg_ne le_rfl))
          (U_le_mono (by omega : h.natDegree ≤ n) (ih h.natDegree (by omega) h hh_ne le_rfl))

private lemma mem_U_le_exists (u : (RatFunc F)ˣ) : ∃ d, u ∈ U_le F d := by
  set f := RatFunc.num (u : RatFunc F)
  set g := RatFunc.denom (u : RatFunc F)
  have hf : f ≠ 0 := RatFunc.num_ne_zero u.ne_zero
  have hg : g ≠ 0 := RatFunc.denom_ne_zero (u : RatFunc F)
  refine ⟨max f.natDegree g.natDegree, ?_⟩
  have hu : u = polyUnit f hf * (polyUnit g hg)⁻¹ := by
    ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, polyUnit_val]
    rw [← div_eq_mul_inv]
    exact (RatFunc.num_div_denom (u : RatFunc F)).symm
  rw [hu]
  exact Subgroup.mul_mem _
    (U_le_mono (le_max_left _ _) (polyUnit_mem_U_le f.natDegree f hf le_rfl))
    (Subgroup.inv_mem _ (U_le_mono (le_max_right _ _) (polyUnit_mem_U_le g.natDegree g hg le_rfl)))

private lemma valP_eq_zero_of_mem_U_le {d : ℕ} {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (hd : d < P.natDegree) {u : (RatFunc F)ˣ} (hu : u ∈ U_le F d) :
    valP P hPm hPi u = 0 := by
  refine Subgroup.closure_induction (p := fun w _ => valP P hPm hPi w = 0) ?_ ?_ ?_ ?_ hu
  · rintro w (⟨c, rfl⟩ | ⟨Q, _, hQi, hQd, rfl⟩)
    · exact valP_C P hPm hPi c
    · apply valP_polyUnit_of_not_dvd
      intro hdvd
      have := Polynomial.natDegree_le_of_dvd hdvd hQi.ne_zero
      omega
  · have h1 : valP P hPm hPi (1 * 1) = valP P hPm hPi 1 + valP P hPm hPi 1 := valP_mul P hPm hPi 1 1
    rw [one_mul] at h1; omega
  · intro x y _ _ hx hy; rw [valP_mul, hx, hy, add_zero]
  · intro x _ hx
    have h1 : valP P hPm hPi (x * x⁻¹) = valP P hPm hPi x + valP P hPm hPi x⁻¹ := valP_mul P hPm hPi x x⁻¹
    have h0 : valP P hPm hPi 1 = 0 := by
      have h2 := valP_mul P hPm hPi 1 1; rw [one_mul] at h2; omega
    rw [mul_inv_cancel, h0, hx, zero_add] at h1; exact h1.symm

/-- Subgroup `G d` of `K2 (RatFunc F) p` generated by symbols `{u, v}` with `u, v ∈ U_le F d`. -/
private noncomputable def G (F : Type*) [Field F] (p d : ℕ) : AddSubgroup (K2 (RatFunc F) p) :=
  AddSubgroup.closure { x | ∃ u ∈ U_le F d, ∃ v ∈ U_le F d, x = sym (RatFunc F) p u v }

private lemma G_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : G F p d₁ ≤ G F p d₂ := by
  apply AddSubgroup.closure_mono
  rintro x ⟨u, hu, v, hv, rfl⟩
  exact ⟨u, U_le_mono h hu, v, U_le_mono h hv, rfl⟩

private lemma sym_mem_G {d : ℕ} {u v : (RatFunc F)ˣ} (hu : u ∈ U_le F d) (hv : v ∈ U_le F d) :
    sym (RatFunc F) p u v ∈ G F p d :=
  AddSubgroup.subset_closure ⟨u, hu, v, hv, rfl⟩

private lemma U_le_zero_le_range :
    U_le F 0 ≤ (Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom).range := by
  rw [U_le, Subgroup.closure_le]
  rintro u (⟨c, rfl⟩ | ⟨Q, _, hQi, hQd, rfl⟩)
  · exact ⟨c, rfl⟩
  · exfalso; have := hQi.natDegree_pos; omega

private lemma G_zero_le_range :
    G F p 0 ≤ (K2.map (p := p) (RatFunc.C : F →+* RatFunc F)).range := by
  rw [G, AddSubgroup.closure_le]
  rintro x ⟨u, hu, v, hv, rfl⟩
  obtain ⟨a, rfl⟩ := U_le_zero_le_range hu
  obtain ⟨b, rfl⟩ := U_le_zero_le_range hv
  exact ⟨sym F p a b, K2.map_sym _ a b⟩

private lemma mem_G_exists (x : K2 (RatFunc F) p) : ∃ d, x ∈ G F p d := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    induction z using FreeAbelianGroup.induction_on with
    | zero => exact ⟨0, AddSubgroup.zero_mem _⟩
    | of uv =>
      obtain ⟨d₁, h₁⟩ := mem_U_le_exists uv.1
      obtain ⟨d₂, h₂⟩ := mem_U_le_exists uv.2
      exact ⟨max d₁ d₂, sym_mem_G (U_le_mono (le_max_left _ _) h₁) (U_le_mono (le_max_right _ _) h₂)⟩
    | neg uv _ =>
      obtain ⟨d₁, h₁⟩ := mem_U_le_exists uv.1
      obtain ⟨d₂, h₂⟩ := mem_U_le_exists uv.2
      exact ⟨max d₁ d₂, AddSubgroup.neg_mem _ (sym_mem_G (U_le_mono (le_max_left _ _) h₁) (U_le_mono (le_max_right _ _) h₂))⟩
    | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨d₁, h₁⟩ := ih₁
      obtain ⟨d₂, h₂⟩ := ih₂
      exact ⟨max d₁ d₂, AddSubgroup.add_mem _ (G_mono (le_max_left _ _) h₁) (G_mono (le_max_right _ _) h₂)⟩

private lemma tameSymbol_eq_zero_of_mem_G {d : ℕ} {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (hneg : ∃ u : Fˣ, u ^ p = -1) (hd : d < P.natDegree) {x : K2 (RatFunc F) p} (hx : x ∈ G F p d) :
    tameSymbol (p := p) P hPm hPi hneg x = 0 := by
  refine AddSubgroup.closure_induction (p := fun y _ => tameSymbol (p := p) P hPm hPi hneg y = 0)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    rw [tameSymbol_sym, valP_eq_zero_of_mem_U_le hPm hPi hd hu,
      valP_eq_zero_of_mem_U_le hPm hPi hd hv, zero_zsmul, zero_zsmul, sub_self]
  · exact map_zero _
  · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
  · intro x _ hx; rw [map_neg, hx, neg_zero]

/-- Same-degree reduction: for distinct monic irreducibles `P, Q` of degree `d`,
    `{P, Q} = {P, Q - P} - {Q, Q - P}`. -/
private lemma sym_same_degree (hneg : ∃ u : Fˣ, u ^ p = -1)
    {P Q : F[X]} (hPm : P.Monic) (hPi : Irreducible P) (hQm : Q.Monic) (hQi : Irreducible Q)
    (hPQ : P ≠ Q) :
    sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit Q hQi.ne_zero) =
      sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit (Q - P) (sub_ne_zero.mpr hPQ.symm)) -
      sym (RatFunc F) p (polyUnit Q hQi.ne_zero) (polyUnit (Q - P) (sub_ne_zero.mpr hPQ.symm)) := by
  have hQP : Q - P ≠ 0 := sub_ne_zero.mpr hPQ.symm
  set u := polyUnit P hPi.ne_zero * (polyUnit Q hQi.ne_zero)⁻¹
  set v := polyUnit (Q - P) hQP * (polyUnit Q hQi.ne_zero)⁻¹
  have huv : (u : RatFunc F) + (v : RatFunc F) = 1 := by
    simp only [u, v, Units.val_mul, Units.val_inv_eq_inv_val, polyUnit_val]
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← add_div, ← map_add, add_sub_cancel]
    exact div_self (RatFunc.algebraMap_ne_zero hQi.ne_zero)
  have hst : sym (RatFunc F) p u v = 0 := sym_steinberg u v huv
  have hnegR : ∃ w : (RatFunc F)ˣ, w ^ p = -1 := by
    obtain ⟨w, hw⟩ := hneg
    refine ⟨Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom w, ?_⟩
    ext; change (RatFunc.C (w : F)) ^ p = -1
    rw [← map_pow]
    have : (w : F) ^ p = -1 := by simpa using congrArg Units.val hw
    rw [this, map_neg, map_one]
  simp only [u, v, sym_mul_left, sym_mul_right, sym_inv_left, sym_inv_right] at hst
  rw [sym_self hnegR (polyUnit Q hQi.ne_zero), neg_zero, add_zero] at hst
  have hdiff : sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit Q hQi.ne_zero) -
      (sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit (Q - P) hQP) -
        sym (RatFunc F) p (polyUnit Q hQi.ne_zero) (polyUnit (Q - P) hQP)) =
      -(sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit (Q - P) hQP) +
        -sym (RatFunc F) p (polyUnit Q hQi.ne_zero) (polyUnit (Q - P) hQP) +
        -sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit Q hQi.ne_zero)) := by abel
  exact eq_of_sub_eq_zero (by rw [hdiff, hst, neg_zero])

/-- Remainder multiplicativity modulo `G (d - 1)`. -/
private lemma sym_rem_mul (hneg : ∃ u : Fˣ, u ^ p = -1)
    {d : ℕ} {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P) (hPd : P.natDegree = d)
    {h₁ h₂ : F[X]} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (hd₁ : h₁.natDegree < d) (hd₂ : h₂.natDegree < d) :
    ∃ hh₃ : (h₁ * h₂) %ₘ P ≠ 0,
      sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit h₁ hh₁) +
      sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit h₂ hh₂) -
      sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit ((h₁ * h₂) %ₘ P) hh₃) ∈ G F p (d - 1) := by
  have hnd₁ : ¬ P ∣ h₁ := fun hd => by have := Polynomial.natDegree_le_of_dvd hd hh₁; omega
  have hnd₂ : ¬ P ∣ h₂ := fun hd => by have := Polynomial.natDegree_le_of_dvd hd hh₂; omega
  have hnd₁₂ : ¬ P ∣ (h₁ * h₂) := fun hd => (hPi.prime.dvd_mul.mp hd).elim hnd₁ hnd₂
  have hh₃ : (h₁ * h₂) %ₘ P ≠ 0 := fun h0 => hnd₁₂ ((Polynomial.modByMonic_eq_zero_iff_dvd hPm).mp h0)
  refine ⟨hh₃, ?_⟩
  set h₃ := (h₁ * h₂) %ₘ P
  set s := (h₁ * h₂) /ₘ P
  have hdiv : h₃ + P * s = h₁ * h₂ := Polynomial.modByMonic_add_div (h₁ * h₂) P
  by_cases hs : s = 0
  · have heq : h₁ * h₂ = h₃ := by rw [← hdiv, hs, mul_zero, add_zero]
    have hpu : polyUnit h₃ hh₃ = polyUnit h₁ hh₁ * polyUnit h₂ hh₂ := by
      rw [← polyUnit_mul hh₁ hh₂]; ext; simp [polyUnit, heq]
    rw [hpu, sym_mul_right, sub_self]
    exact AddSubgroup.zero_mem _
  · have hd₃ : h₃.natDegree < d := by
      have hlt := Polynomial.degree_modByMonic_lt (h₁ * h₂) hPm
      rw [Polynomial.degree_eq_natDegree hh₃, Polynomial.degree_eq_natDegree hPi.ne_zero] at hlt
      have hlt' : h₃.natDegree < P.natDegree := by exact_mod_cast hlt
      omega
    have hds : s.natDegree < d := by
      have hPs_eq : P * s = h₁ * h₂ - h₃ := eq_sub_of_add_eq' hdiv
      have hdeg1 : P.natDegree + s.natDegree = (h₁ * h₂ - h₃).natDegree := by
        rw [← hPs_eq, Polynomial.natDegree_mul hPi.ne_zero hs]
      have hdeg2 : (h₁ * h₂ - h₃).natDegree ≤ max (h₁ * h₂).natDegree h₃.natDegree :=
        Polynomial.natDegree_sub_le _ _
      have hdeg3 : (h₁ * h₂).natDegree = h₁.natDegree + h₂.natDegree := Polynomial.natDegree_mul hh₁ hh₂
      omega
    have hw_mem : polyUnit h₁ hh₁ * polyUnit h₂ hh₂ * (polyUnit h₃ hh₃)⁻¹ ∈ U_le F (d - 1) := by
      refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) (Subgroup.inv_mem _ ?_)
      · exact polyUnit_mem_U_le (d - 1) h₁ hh₁ (by omega)
      · exact polyUnit_mem_U_le (d - 1) h₂ hh₂ (by omega)
      · exact polyUnit_mem_U_le (d - 1) h₃ hh₃ (by omega)
    have hsh_mem : polyUnit s hs * (polyUnit h₃ hh₃)⁻¹ ∈ U_le F (d - 1) := by
      refine Subgroup.mul_mem _ ?_ (Subgroup.inv_mem _ ?_)
      · exact polyUnit_mem_U_le (d - 1) s hs (by omega)
      · exact polyUnit_mem_U_le (d - 1) h₃ hh₃ (by omega)
    set w := polyUnit h₁ hh₁ * polyUnit h₂ hh₂ * (polyUnit h₃ hh₃)⁻¹
    set t := -(polyUnit P hPi.ne_zero * (polyUnit s hs * (polyUnit h₃ hh₃)⁻¹))
    have hwt : (w : RatFunc F) + (t : RatFunc F) = 1 := by
      simp only [w, t, Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val, polyUnit_val]
      have h3ne : algebraMap F[X] (RatFunc F) h₃ ≠ 0 := RatFunc.algebraMap_ne_zero hh₃
      have hdiv' : algebraMap F[X] (RatFunc F) h₁ * algebraMap F[X] (RatFunc F) h₂ -
          algebraMap F[X] (RatFunc F) P * algebraMap F[X] (RatFunc F) s =
          algebraMap F[X] (RatFunc F) h₃ := by
        rw [← map_mul, ← map_mul, ← map_sub, ← hdiv, add_sub_cancel_right]
      field_simp
      linear_combination hdiv'
    have hst : sym (RatFunc F) p w t = 0 := sym_steinberg w t hwt
    have hnegR : ∃ u : (RatFunc F)ˣ, u ^ p = -1 := by
      obtain ⟨u, hu⟩ := hneg
      refine ⟨Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom u, ?_⟩
      ext; change (RatFunc.C (u : F)) ^ p = -1
      rw [← map_pow]
      have : (u : F) ^ p = -1 := by simpa using congrArg Units.val hu
      rw [this, map_neg, map_one]
    simp only [t] at hst
    rw [sym_neg_right hnegR, sym_mul_right] at hst
    have hswap : sym (RatFunc F) p (polyUnit P hPi.ne_zero) w =
        sym (RatFunc F) p w (polyUnit s hs * (polyUnit h₃ hh₃)⁻¹) := by
      rw [sym_swap (polyUnit P hPi.ne_zero) w]
      exact (eq_neg_of_add_eq_zero_right hst).symm
    have hgoal : sym (RatFunc F) p (polyUnit P hPi.ne_zero) w =
        sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit h₁ hh₁) +
        sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit h₂ hh₂) -
        sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit h₃ hh₃) := by
      simp only [w, sym_mul_right, sym_inv_right, sub_eq_add_neg]
    rw [← hgoal, hswap]
    exact sym_mem_G hw_mem hsh_mem

/-- Canonical representative of degree `< P.natDegree` for `u : (AdjoinRoot P)ˣ`. -/
private noncomputable def repP (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    (u : (AdjoinRoot P)ˣ) : F[X] :=
  (AdjoinRoot.mk_surjective (u : AdjoinRoot P)).choose %ₘ P

private lemma repP_mk (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (u : (AdjoinRoot P)ˣ) :
    AdjoinRoot.mk P (repP P hPm hPi u) = (u : AdjoinRoot P) := by
  set f := (AdjoinRoot.mk_surjective (u : AdjoinRoot P)).choose
  have hf : AdjoinRoot.mk P f = (u : AdjoinRoot P) := (AdjoinRoot.mk_surjective (u : AdjoinRoot P)).choose_spec
  have hdiv := Polynomial.modByMonic_add_div f P
  have hmk := congrArg (AdjoinRoot.mk P) hdiv
  simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at hmk
  exact hmk.trans hf

private lemma repP_ne_zero (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (u : (AdjoinRoot P)ˣ) :
    repP P hPm hPi u ≠ 0 := by
  intro h0
  have hmk := repP_mk P hPm hPi u
  rw [h0, map_zero] at hmk
  have h1 : (0 : AdjoinRoot P) = 1 := by
    have := congrArg (· * ((u⁻¹ : (AdjoinRoot P)ˣ) : AdjoinRoot P)) hmk
    simpa using this
  have hP1 : P ∣ (1 : F[X]) := (AdjoinRoot.mk_eq_zero).mp (by rw [map_one, ← h1])
  exact hPi.not_isUnit (isUnit_of_dvd_one hP1)

private lemma repP_natDegree_lt (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (u : (AdjoinRoot P)ˣ) :
    (repP P hPm hPi u).natDegree < P.natDegree := by
  have hlt := Polynomial.degree_modByMonic_lt ((AdjoinRoot.mk_surjective (u : AdjoinRoot P)).choose) hPm
  change (repP P hPm hPi u).degree < P.degree at hlt
  rw [Polynomial.degree_eq_natDegree (repP_ne_zero P hPm hPi u),
      Polynomial.degree_eq_natDegree hPi.ne_zero] at hlt
  exact_mod_cast hlt

private lemma repP_unique (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    {u : (AdjoinRoot P)ˣ} {h : F[X]} (hmk : AdjoinRoot.mk P h = (u : AdjoinRoot P))
    (hdeg : h.natDegree < P.natDegree) :
    h = repP P hPm hPi u := by
  have hdvd : P ∣ (h - repP P hPm hPi u) := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, hmk, repP_mk, sub_self]
  by_contra hne
  have hsub_ne : h - repP P hPm hPi u ≠ 0 := sub_ne_zero.mpr hne
  have hle := Polynomial.natDegree_le_of_dvd hdvd hsub_ne
  have hlt := lt_of_le_of_lt (Polynomial.natDegree_sub_le h (repP P hPm hPi u))
    (max_lt hdeg (repP_natDegree_lt P hPm hPi u))
  omega

/-- Homomorphism `liftP : ModP (AdjoinRoot P)ˣ p →+ K2 (RatFunc F) p ⧸ G F p (P.natDegree - 1)`. -/
private noncomputable def liftP (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    (hneg : ∃ u : Fˣ, u ^ p = -1) :
    ModP (AdjoinRoot P)ˣ p →+ K2 (RatFunc F) p ⧸ G F p (P.natDegree - 1) :=
  let φ : Additive (AdjoinRoot P)ˣ →+ K2 (RatFunc F) p ⧸ G F p (P.natDegree - 1) :=
    { toFun := fun u => QuotientAddGroup.mk
        (sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit (repP P hPm hPi (Additive.toMul u)) (repP_ne_zero P hPm hPi _)))
      map_zero' := by
        have hrep1 : repP P hPm hPi 1 = 1 :=
          (repP_unique P hPm hPi (by simp) (by simpa using hPi.natDegree_pos)).symm
        change QuotientAddGroup.mk (sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit (repP P hPm hPi 1) _)) = 0
        have hpu : polyUnit (repP P hPm hPi 1) (repP_ne_zero P hPm hPi 1) = 1 := by
          ext; simp [polyUnit, hrep1]
        rw [hpu, sym_one_right]; rfl
      map_add' := fun u v => by
        set u' := Additive.toMul u
        set v' := Additive.toMul v
        obtain ⟨hh₃, hmem⟩ := sym_rem_mul (p := p) hneg hPm hPi rfl
          (repP_ne_zero P hPm hPi u') (repP_ne_zero P hPm hPi v')
          (repP_natDegree_lt P hPm hPi u') (repP_natDegree_lt P hPm hPi v')
        have hrem_eq : (repP P hPm hPi u' * repP P hPm hPi v') %ₘ P = repP P hPm hPi (u' * v') := by
          apply repP_unique P hPm hPi
          · have hdiv := Polynomial.modByMonic_add_div (repP P hPm hPi u' * repP P hPm hPi v') P
            have hmk := congrArg (AdjoinRoot.mk P) hdiv
            simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero, repP_mk] at hmk
            exact hmk
          · have hlt := Polynomial.degree_modByMonic_lt (repP P hPm hPi u' * repP P hPm hPi v') hPm
            rw [Polynomial.degree_eq_natDegree hh₃, Polynomial.degree_eq_natDegree hPi.ne_zero] at hlt
            exact WithBot.coe_lt_coe.mp hlt
        have hpu_eq : polyUnit (repP P hPm hPi (u' * v')) (repP_ne_zero P hPm hPi (u' * v')) =
            polyUnit ((repP P hPm hPi u' * repP P hPm hPi v') %ₘ P) hh₃ := by
          ext; simp [polyUnit, hrem_eq]
        change QuotientAddGroup.mk (sym (RatFunc F) p (polyUnit P hPi.ne_zero)
            (polyUnit (repP P hPm hPi (u' * v')) _)) =
          QuotientAddGroup.mk (sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit (repP P hPm hPi u') _)) +
          QuotientAddGroup.mk (sym (RatFunc F) p (polyUnit P hPi.ne_zero) (polyUnit (repP P hPm hPi v') _))
        rw [hpu_eq, ← QuotientAddGroup.mk_add]
        symm
        exact QuotientAddGroup.eq.mpr (by rw [← sub_eq_neg_add]; exact (G F p (P.natDegree - 1)).neg_mem_iff.mp (by simpa using hmem)) }
  QuotientAddGroup.lift _ φ (by
    rintro x ⟨y, rfl⟩
    change φ (p • y) = 0
    rw [map_nsmul]
    change p • QuotientAddGroup.mk (sym (RatFunc F) p _ _) = 0
    rw [← QuotientAddGroup.mk_nsmul, sym_nsmul_p]; rfl)

private lemma liftP_mkModP (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    (hneg : ∃ u : Fˣ, u ^ p = -1) (u : (AdjoinRoot P)ˣ) :
    liftP (p := p) P hPm hPi hneg (mkModP p u) =
      QuotientAddGroup.mk (sym (RatFunc F) p (polyUnit P hPi.ne_zero)
        (polyUnit (repP P hPm hPi u) (repP_ne_zero P hPm hPi u))) := rfl

private lemma liftP_tame_of_mem_U_le {d : ℕ} {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (hneg : ∃ u : Fˣ, u ^ p = -1) (hPd : P.natDegree = d)
    {v : (RatFunc F)ˣ} (hv : v ∈ U_le F (d - 1)) :
    liftP (p := p) P hPm hPi hneg (mkModP p (resP P hPm hPi v)) =
      QuotientAddGroup.mk (sym (RatFunc F) p (polyUnit P hPi.ne_zero) v) := by
  refine Subgroup.closure_induction
    (p := fun w _ => liftP (p := p) P hPm hPi hneg (mkModP p (resP P hPm hPi w)) =
      QuotientAddGroup.mk (sym (RatFunc F) p (polyUnit P hPi.ne_zero) w))
    ?_ ?_ ?_ ?_ hv
  · rintro w (⟨c, rfl⟩ | ⟨Q, _, hQi, hQd, rfl⟩)
    · rw [liftP_mkModP]
      have hrep : Polynomial.C (c : F) = repP P hPm hPi (resP P hPm hPi (Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom c)) := by
        apply repP_unique P hPm hPi
        · rw [resP_C]; rfl
        · have := hPi.natDegree_pos; simp; omega
      have hpu : polyUnit (repP P hPm hPi (resP P hPm hPi (Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom c)))
          (repP_ne_zero P hPm hPi _) =
          Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom c := by
        ext; simp only [polyUnit_val, Units.coe_map]; rw [← hrep, RatFunc.algebraMap_C]; rfl
      rw [hpu]
    · rw [liftP_mkModP]
      have hnd : ¬ P ∣ Q := fun hd => by
        have := Polynomial.natDegree_le_of_dvd hd hQi.ne_zero
        have := hPi.natDegree_pos
        omega
      have hrep : Q = repP P hPm hPi (resP P hPm hPi (polyUnit Q hQi.ne_zero)) := by
        apply repP_unique P hPm hPi
        · rw [resP_polyUnit_of_not_dvd P hPm hPi hQi.ne_zero hnd]; rfl
        · have := hPi.natDegree_pos; omega
      have hpu : polyUnit (repP P hPm hPi (resP P hPm hPi (polyUnit Q hQi.ne_zero)))
          (repP_ne_zero P hPm hPi _) = polyUnit Q hQi.ne_zero := by
        ext; simp only [polyUnit_val]; rw [← hrep]
      rw [hpu]
  · have hres1 : resP P hPm hPi 1 = 1 := by
      have h := resP_mul P hPm hPi 1 1; rw [one_mul] at h; exact left_eq_mul.mp h
    rw [hres1, mkModP_one, map_zero, sym_one_right]; rfl
  · intro x y _ _ hx hy
    rw [resP_mul, mkModP_mul, map_add, hx, hy, ← QuotientAddGroup.mk_add, sym_mul_right]
  · intro x _ hx
    have hres_inv : resP P hPm hPi x⁻¹ = (resP P hPm hPi x)⁻¹ := by
      have h := resP_mul P hPm hPi x x⁻¹
      have h1 : resP P hPm hPi 1 = 1 := by
        have h' := resP_mul P hPm hPi 1 1; rw [one_mul] at h'; exact left_eq_mul.mp h'
      rw [mul_inv_cancel, h1] at h
      exact eq_inv_of_mul_eq_one_right h.symm
    rw [hres_inv, mkModP_inv, map_neg, hx, ← QuotientAddGroup.mk_neg, sym_inv_right]

/-- Non-dependent `AddMonoidHom` packaging `liftP P ∘ tameSymbol P` for degree-`d` monic irreducibles. -/
private noncomputable def liftPOpt (d : ℕ) (hneg : ∃ u : Fˣ, u ^ p = -1) (P : F[X]) :
    K2 (RatFunc F) p →+ K2 (RatFunc F) p ⧸ G F p (d - 1) :=
  open scoped Classical in
  if h : P.Monic ∧ Irreducible P ∧ P.natDegree = d then
    (QuotientAddGroup.lift (G F p (P.natDegree - 1)) (QuotientAddGroup.mk' (G F p (d - 1)))
      (fun _ hx => (QuotientAddGroup.eq_zero_iff _).mpr (h.2.2 ▸ hx))).comp
      ((liftP (p := p) P h.1 h.2.1 hneg).comp (tameSymbol (p := p) P h.1 h.2.1 hneg))
  else 0

private lemma liftPOpt_of_cond {d : ℕ} (hneg : ∃ u : Fˣ, u ^ p = -1) {P : F[X]}
    (hPm : P.Monic) (hPi : Irreducible P) (hPd : P.natDegree = d) (x : K2 (RatFunc F) p) :
    liftPOpt (p := p) d hneg P x =
      QuotientAddGroup.lift (G F p (P.natDegree - 1))
        (QuotientAddGroup.mk' (G F p (d - 1))) (fun _ hx => (QuotientAddGroup.eq_zero_iff _).mpr (hPd ▸ hx))
        (liftP (p := p) P hPm hPi hneg (tameSymbol (p := p) P hPm hPi hneg x)) := by
  unfold liftPOpt
  rw [dif_pos ⟨hPm, hPi, hPd⟩]
  rfl

private lemma liftPOpt_eq_zero_of_tame_zero {d : ℕ} (hneg : ∃ u : Fˣ, u ^ p = -1) (P : F[X])
    (x : K2 (RatFunc F) p)
    (ht : ∀ (hPm : P.Monic) (hPi : Irreducible P), P.natDegree = d → tameSymbol (p := p) P hPm hPi hneg x = 0) :
    liftPOpt (p := p) d hneg P x = 0 := by
  unfold liftPOpt
  split_ifs with h
  · simp [ht h.1 h.2.1 h.2.2]
  · rfl

private lemma degree_descent_step (hneg : ∃ u : Fˣ, u ^ p = -1) {d : ℕ} (hd : 0 < d)
    {x : K2 (RatFunc F) p} (hx : x ∈ G F p d)
    (ht : ∀ (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P), P.natDegree = d →
      tameSymbol (p := p) P hPm hPi hneg x = 0) :
    x ∈ G F p (d - 1) := by
  let H : AddSubgroup (K2 (RatFunc F) p) :=
    { carrier := { y | ∃ S : Finset F[X],
        (∀ R, R ∉ S → liftPOpt (p := p) d hneg R y = 0) ∧
        QuotientAddGroup.mk y = ∑ R ∈ S, liftPOpt (p := p) d hneg R y }
      zero_mem' := ⟨∅, fun _ _ => map_zero _, by simp⟩
      add_mem' := by
        rintro y₁ y₂ ⟨S₁, h₁_out, h₁_sum⟩ ⟨S₂, h₂_out, h₂_sum⟩
        open scoped Classical in
        refine ⟨S₁ ∪ S₂, ?_, ?_⟩
        · intro R hR
          rw [Finset.mem_union, not_or] at hR
          rw [map_add, h₁_out R hR.1, h₂_out R hR.2]
          exact add_zero (0 : K2 (RatFunc F) p ⧸ G F p (d - 1))
        · rw [QuotientAddGroup.mk_add, h₁_sum, h₂_sum]
          have s1 : ∑ R ∈ S₁, liftPOpt (p := p) d hneg R y₁ = ∑ R ∈ S₁ ∪ S₂, liftPOpt (p := p) d hneg R y₁ :=
            Finset.sum_subset Finset.subset_union_left fun R _ hR => h₁_out R hR
          have s2 : ∑ R ∈ S₂, liftPOpt (p := p) d hneg R y₂ = ∑ R ∈ S₁ ∪ S₂, liftPOpt (p := p) d hneg R y₂ :=
            Finset.sum_subset Finset.subset_union_right fun R _ hR => h₂_out R hR
          rw [s1, s2, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun R _ => (map_add _ _ _).symm
      neg_mem' := by
        rintro y ⟨S, h_out, h_sum⟩
        refine ⟨S, fun R hR => by rw [map_neg, h_out R hR, neg_zero], ?_⟩
        rw [QuotientAddGroup.mk_neg, h_sum]
        simp only [map_neg, Finset.sum_neg_distrib] }
  -- Helper: `sym (polyUnit P) v ∈ H` for monic irred `P` of degree `d` and `v ∈ U_le F (d - 1)`.
  have hPv : ∀ (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P), P.natDegree = d →
      ∀ v ∈ U_le F (d - 1), sym (RatFunc F) p (polyUnit P hPi.ne_zero) v ∈ H := by
    intro P hPm hPi hPd v hv
    refine ⟨{P}, ?_, ?_⟩
    · intro R hR
      apply liftPOpt_eq_zero_of_tame_zero
      intro hRm hRi hRd
      rw [tameSymbol_sym, valP_eq_zero_of_mem_U_le hRm hRi (by omega) hv, zero_zsmul, sub_zero]
      have hRP : R ≠ P := fun heq => hR (Finset.mem_singleton.mpr heq)
      have hnd : ¬ R ∣ P := fun hdvd => by
        obtain ⟨c, hc⟩ := hdvd
        exact hRP (Polynomial.eq_of_monic_of_associated hRm hPm
          ⟨(hPi.isUnit_or_isUnit hc |>.resolve_left hRi.not_isUnit).unit, hc.symm⟩)
      rw [valP_polyUnit_of_not_dvd R hRm hRi hPi.ne_zero hnd, zero_zsmul]
    · rw [Finset.sum_singleton, liftPOpt_of_cond hneg hPm hPi hPd]
      rw [tameSymbol_sym, valP_polyUnit_self, valP_eq_zero_of_mem_U_le hPm hPi (by omega) hv,
        one_zsmul, zero_zsmul, sub_zero, liftP_tame_of_mem_U_le hPm hPi hneg hPd hv]
      subst hPd; rfl
  -- Prove `G F p d ≤ H`.
  have hGH : G F p d ≤ H := by
    rw [G, AddSubgroup.closure_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    -- Induct on `u ∈ U_le F d`, then on `v ∈ U_le F d`.
    let Su : Subgroup (RatFunc F)ˣ :=
      { carrier := { u' | sym (RatFunc F) p u' v ∈ H }
        one_mem' := by change sym (RatFunc F) p 1 v ∈ H; rw [sym_one_left]; exact H.zero_mem
        mul_mem' := fun hx hy => by change sym (RatFunc F) p _ v ∈ H; rw [sym_mul_left]; exact H.add_mem hx hy
        inv_mem' := fun hx => by change sym (RatFunc F) p _ v ∈ H; rw [sym_inv_left]; exact H.neg_mem hx }
    suffices hSu : U_le F d ≤ Su from hSu hu
    rw [U_le, Subgroup.closure_le]
    rintro u' hu'
    -- Now induct on `v ∈ U_le F d`.
    let Sv : Subgroup (RatFunc F)ˣ :=
      { carrier := { v' | sym (RatFunc F) p u' v' ∈ H }
        one_mem' := by change sym (RatFunc F) p u' 1 ∈ H; rw [sym_one_right]; exact H.zero_mem
        mul_mem' := fun hx hy => by change sym (RatFunc F) p u' _ ∈ H; rw [sym_mul_right]; exact H.add_mem hx hy
        inv_mem' := fun hx => by change sym (RatFunc F) p u' _ ∈ H; rw [sym_inv_right]; exact H.neg_mem hx }
    suffices hSv : U_le F d ≤ Sv from hSv hv
    rw [U_le, Subgroup.closure_le]
    rintro v' hv'
    -- Helper: if `y ∈ G F p (d - 1)`, then `y ∈ H` with `S = ∅`.
    have hmem_prev : ∀ y ∈ G F p (d - 1), y ∈ H := fun y hy =>
      ⟨∅, fun R _ => liftPOpt_eq_zero_of_tame_zero hneg R y
          (fun hRm hRi hRd => tameSymbol_eq_zero_of_mem_G hRm hRi hneg (by omega) hy),
        by rw [Finset.sum_empty]; exact (QuotientAddGroup.eq_zero_iff y).mpr hy⟩
    rcases hu' with ⟨c₁, rfl⟩ | ⟨P, hPm, hPi, hPd, rfl⟩
    · -- `u' = C c₁ ∈ U_le (d - 1)`
      have hu_prev : Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom c₁ ∈ U_le F (d - 1) := C_mem_U_le _ _
      rcases hv' with ⟨c₂, rfl⟩ | ⟨Q, hQm, hQi, hQd, rfl⟩
      · exact hmem_prev _ (sym_mem_G hu_prev (C_mem_U_le _ _))
      · by_cases hQeq : Q.natDegree = d
        · change sym (RatFunc F) p _ _ ∈ H
          rw [sym_swap]
          exact H.neg_mem (hPv Q hQm hQi hQeq _ hu_prev)
        · exact hmem_prev _ (sym_mem_G hu_prev (polyUnit_mem_U_le_of_irred hQm hQi (by omega)))
    · -- `u' = polyUnit P`
      by_cases hPeq : P.natDegree = d
      · rcases hv' with ⟨c₂, rfl⟩ | ⟨Q, hQm, hQi, hQd, rfl⟩
        · exact hPv P hPm hPi hPeq _ (C_mem_U_le _ _)
        · by_cases hQeq : Q.natDegree = d
          · by_cases hPQ : P = Q
            · subst hPQ
              have hnegR : ∃ w : (RatFunc F)ˣ, w ^ p = -1 := by
                obtain ⟨w, hw⟩ := hneg
                refine ⟨Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom w, ?_⟩
                ext; change (RatFunc.C (w : F)) ^ p = -1
                rw [← map_pow]
                have : (w : F) ^ p = -1 := by simpa using congrArg Units.val hw
                rw [this, map_neg, map_one]
              change sym (RatFunc F) p _ _ ∈ H
              rw [sym_self hnegR]; exact H.zero_mem
            · change sym (RatFunc F) p _ _ ∈ H
              rw [sym_same_degree hneg hPm hPi hQm hQi hPQ]
              have hQP_ne : Q - P ≠ 0 := sub_ne_zero.mpr (Ne.symm hPQ)
              have hQP_deg : (Q - P).natDegree ≤ d - 1 := by
                have hle : (Q - P).natDegree ≤ d := by
                  have := Polynomial.natDegree_sub_le Q P; omega
                have hne_d : (Q - P).natDegree ≠ d := by
                  intro hdeg_d
                  have hlc : (Q - P).coeff d = 0 := by
                    rw [Polynomial.coeff_sub, ← hQeq, hQm.coeff_natDegree, hQeq, ← hPeq, hPm.coeff_natDegree, sub_self]
                  have hlc' : (Q - P).leadingCoeff = 0 := by
                    rw [Polynomial.leadingCoeff, hdeg_d]; exact hlc
                  exact Polynomial.leadingCoeff_ne_zero.mpr hQP_ne hlc'
                omega
              have hQP_mem : polyUnit (Q - P) hQP_ne ∈ U_le F (d - 1) :=
                polyUnit_mem_U_le (d - 1) (Q - P) hQP_ne hQP_deg
              exact H.sub_mem (hPv P hPm hPi hPeq _ hQP_mem) (hPv Q hQm hQi hQeq _ hQP_mem)
          · exact hPv P hPm hPi hPeq _ (polyUnit_mem_U_le_of_irred hQm hQi (by omega))
      · have hu_prev : polyUnit P hPi.ne_zero ∈ U_le F (d - 1) :=
          polyUnit_mem_U_le_of_irred hPm hPi (by omega)
        rcases hv' with ⟨c₂, rfl⟩ | ⟨Q, hQm, hQi, hQd, rfl⟩
        · exact hmem_prev _ (sym_mem_G hu_prev (C_mem_U_le _ _))
        · by_cases hQeq : Q.natDegree = d
          · change sym (RatFunc F) p _ _ ∈ H
            rw [sym_swap]
            exact H.neg_mem (hPv Q hQm hQi hQeq _ hu_prev)
          · exact hmem_prev _ (sym_mem_G hu_prev (polyUnit_mem_U_le_of_irred hQm hQi (by omega)))
  obtain ⟨S, _, hsum⟩ := hGH hx
  have hzero : QuotientAddGroup.mk (s := G F p (d - 1)) x = 0 := by
    rw [hsum]
    exact Finset.sum_eq_zero fun R _ => liftPOpt_eq_zero_of_tame_zero hneg R x (ht R)
  exact (QuotientAddGroup.eq_zero_iff x).mp hzero

/-- **Milnor's Degree-Descent Lemma:** an everywhere-unramified class in `K2 (RatFunc F) p`
    lies in the image of `K2.map RatFunc.C`. -/
private lemma degree_descent (hneg : ∃ u : Fˣ, u ^ p = -1) {x : K2 (RatFunc F) p}
    (ht : ∀ (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P),
      tameSymbol (p := p) P hPm hPi hneg x = 0) :
    x ∈ (K2.map (p := p) (RatFunc.C : F →+* RatFunc F)).range := by
  obtain ⟨d, hx⟩ := mem_G_exists x
  suffices h0 : ∀ n, x ∈ G F p n → x ∈ G F p 0 from G_zero_le_range (h0 d hx)
  intro n
  induction n with
  | zero => exact id
  | succ n ih =>
    intro hxn
    apply ih
    exact degree_descent_step hneg (Nat.succ_pos n) hxn (fun P hPm hPi _ => ht P hPm hPi)

end DegreeDescent

/- ### Section 5: Kummer Norm Relation and Main Theorem -/

section NormRelation

/-- Irreducibility of `X ^ p - C a` over a field `F` containing a primitive `p`-th root of unity
    when `p` is prime and `a` is not a `p`-th power. -/
private lemma irreducible_X_pow_sub_C {F : Type*} [Field F] {p : ℕ} (hp : p.Prime)
    {ζ : F} (hζp : ζ ^ p = 1) (hζ1 : ζ ≠ 1) {a : F} (ha0 : a ≠ 0)
    (hnot : ¬ ∃ b : F, b ^ p = a) :
    Irreducible (Polynomial.X ^ p - Polynomial.C a) := by
  set q : F[X] := Polynomial.X ^ p - Polynomial.C a
  have hqm : q.Monic := Polynomial.monic_X_pow_sub_C a hp.ne_zero
  have hqd : q.natDegree = p := Polynomial.natDegree_X_pow_sub_C
  rw [irreducible_iff]
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; have := hp.two_le; omega, ?_⟩
  intro g h hgh
  by_contra hneither
  push Not at hneither
  obtain ⟨hng, hnh⟩ := hneither
  have hg_ne : g ≠ 0 := fun h0 => hqm.ne_zero (by rw [hgh, h0, zero_mul])
  have hh_ne : h ≠ 0 := fun h0 => hqm.ne_zero (by rw [hgh, h0, mul_zero])
  have hg_pos : 0 < g.natDegree := by
    by_contra hle; push Not at hle
    have hgz : g.natDegree = 0 := Nat.eq_zero_of_le_zero hle
    have hgc : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hgz
    have hc : g.coeff 0 ≠ 0 := fun hc0 => hg_ne (by rw [hgc, hc0, map_zero])
    exact hng (hgc ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
  have hh_pos : 0 < h.natDegree := by
    by_contra hle; push Not at hle
    have hhz : h.natDegree = 0 := Nat.eq_zero_of_le_zero hle
    have hhc : h = Polynomial.C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hhz
    have hc : h.coeff 0 ≠ 0 := fun hc0 => hh_ne (by rw [hhc, hc0, map_zero])
    exact hnh (hhc ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
  have hsum : p = g.natDegree + h.natDegree := by
    rw [← hqd, hgh, Polynomial.natDegree_mul hg_ne hh_ne]
  have hgd_lt : g.natDegree < p := by omega
  -- Work in `K := AlgebraicClosure F`.
  let K := AlgebraicClosure F
  let ι : F →+* K := algebraMap F K
  have hι_inj : Function.Injective ι := ι.injective
  have hqK_deg : (q.map ι).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective hι_inj, Polynomial.degree_eq_natDegree hqm.ne_zero, hqd]
    exact_mod_cast hp.ne_zero
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (q.map ι) hqK_deg
  have hαp : α ^ p = ι a := by
    have : Polynomial.IsRoot (Polynomial.X ^ p - Polynomial.C (ι a)) α := by
      simpa [q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] using hα
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at this
    exact this
  have hα0 : α ≠ 0 := fun h0 => ha0 (hι_inj (by rw [← hαp, h0, zero_pow hp.ne_zero, map_zero]))
  have hζ_ne0 : ζ ≠ 0 := fun h0 => one_ne_zero (by rw [← hζp, h0, zero_pow hp.ne_zero])
  have hιζ0 : ι ζ ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr hζ_ne0
  have hιζp : (ι ζ) ^ p = 1 := by rw [← map_pow, hζp, map_one]
  -- Every `p`-th root of unity in `K` is a power of `ι ζ`.
  have hζ_inj : Function.Injective (fun i : Fin p => (ι ζ) ^ (i : ℕ)) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    have hlt : (i : ℕ) < (j : ℕ) ∨ (j : ℕ) < (i : ℕ) := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    have hpow_one : ∀ k : ℕ, 0 < k → k < p → (ι ζ) ^ k = 1 → False := by
      intro k hk0 hkp hk1
      have hcop : Nat.Coprime k p := ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hk0 hkp)).symm
      have hbez : (k : ℤ) * Nat.gcdA k p + (p : ℤ) * Nat.gcdB k p = 1 := by
        have := Nat.gcd_eq_gcd_ab k p
        rw [hcop.gcd_eq_one, Nat.cast_one] at this; linarith
      have h1 : (ι ζ) ^ (1 : ℤ) = 1 := by
        rw [← hbez, zpow_add₀ hιζ0, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
          hk1, hιζp, one_zpow, one_zpow, one_mul]
      rw [zpow_one] at h1
      exact hζ1 (hι_inj (by simpa using h1))
    rcases hlt with h1 | h2
    · apply hpow_one ((j : ℕ) - (i : ℕ)) (by omega) (by omega)
      have hmul : (ι ζ) ^ (i : ℕ) * (ι ζ) ^ ((j : ℕ) - (i : ℕ)) = (ι ζ) ^ (i : ℕ) * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' h1.le, mul_one, hij]
      exact mul_left_cancel₀ (pow_ne_zero _ hιζ0) hmul
    · apply hpow_one ((i : ℕ) - (j : ℕ)) (by omega) (by omega)
      have hmul : (ι ζ) ^ (j : ℕ) * (ι ζ) ^ ((i : ℕ) - (j : ℕ)) = (ι ζ) ^ (j : ℕ) * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' h2.le, mul_one, ← hij]
      exact mul_left_cancel₀ (pow_ne_zero _ hιζ0) hmul
  have hroot_form : ∀ r : K, r ^ p = ι a → ∃ k : ℕ, r = (ι ζ) ^ k * α := by
    intro r hrp
    open scoped Classical in
    set S : Finset K := Finset.univ.image (fun i : Fin p => (ι ζ) ^ (i : ℕ))
    have hScard : S.card = p := by
      rw [Finset.card_image_of_injective _ hζ_inj, Finset.card_fin]
    have hpoly_ne : (Polynomial.X ^ p - 1 : K[X]) ≠ 0 := (Polynomial.monic_X_pow_sub_C 1 hp.ne_zero).ne_zero
    have hsub : S.val ⊆ (Polynomial.X ^ p - 1 : K[X]).roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      obtain ⟨i, _, rfl⟩ := hx
      rw [Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, ← pow_mul, mul_comm, pow_mul, hιζp, one_pow, sub_self]
    have hcard_le : (Polynomial.X ^ p - 1 : K[X]).roots.card ≤ p := by
      have h1 := Polynomial.card_roots' (Polynomial.X ^ p - 1 : K[X])
      have h2 : (Polynomial.X ^ p - 1 : K[X]).natDegree = p := by
        rw [← map_one Polynomial.C, Polynomial.natDegree_X_pow_sub_C]
      omega
    have hroots_eq : (Polynomial.X ^ p - 1 : K[X]).roots = S.val := by
      have hnd : S.val.Nodup := S.nodup
      have hle_ms : S.val ≤ (Polynomial.X ^ p - 1 : K[X]).roots :=
        (Multiset.le_iff_subset hnd).mpr hsub
      exact (Multiset.eq_of_le_of_card_le hle_ms (by simpa [hScard] using hcard_le)).symm
    have hmem : r / α ∈ (Polynomial.X ^ p - 1 : K[X]).roots := by
      rw [Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, div_pow, hrp, hαp,
        div_self ((map_ne_zero_iff ι hι_inj).mpr ha0), sub_self]
    rw [hroots_eq, Finset.mem_val, Finset.mem_image] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    exact ⟨(i : ℕ), by rw [hi, div_mul_cancel₀ _ hα0]⟩
  -- Factor `g.map ι` over `K` using `IsAlgClosed.splits`.
  have hgsplits : (g.map ι).Splits := IsAlgClosed.splits (g.map ι)
  have hgK_ne : g.map ι ≠ 0 := Polynomial.map_ne_zero hg_ne
  have hg_prod : g.map ι = Polynomial.C (g.map ι).leadingCoeff *
      ((g.map ι).roots.map fun r => Polynomial.X - Polynomial.C r).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hgsplits.natDegree_eq_card_roots.symm).symm
  have hrcard : (g.map ι).roots.card = g.natDegree := by
    rw [hgsplits.natDegree_eq_card_roots.symm, Polynomial.natDegree_map_eq_of_injective hι_inj]
  have hroot_mem : ∀ r ∈ (g.map ι).roots, ∃ k : ℕ, r = (ι ζ) ^ k * α := by
    intro r hr
    have hgr : (g.map ι).IsRoot r := (Polynomial.mem_roots hgK_ne).mp hr
    have hqr : (q.map ι).IsRoot r := by
      rw [hgh, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul, hgr, zero_mul]
    have hrp : r ^ p = ι a := by
      have : Polynomial.IsRoot (Polynomial.X ^ p - Polynomial.C (ι a)) r := by
        simpa [q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] using hqr
      rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at this
      exact this
    exact hroot_form r hrp
  -- Evaluate `hg_prod` at `0`: `ι (g.coeff 0) = ι (g.leadingCoeff) * ∏ r ∈ roots, (-r)`.
  have hprod_form : ∃ s : ℕ, ((g.map ι).roots.map fun r => -r).prod =
      (-1 : K) ^ (g.map ι).roots.card * (ι ζ) ^ s * α ^ (g.map ι).roots.card := by
    suffices ∀ M : Multiset K, (∀ r ∈ M, ∃ k : ℕ, r = (ι ζ) ^ k * α) →
        ∃ s : ℕ, (M.map fun r => -r).prod = (-1 : K) ^ M.card * (ι ζ) ^ s * α ^ M.card from
      this (g.map ι).roots hroot_mem
    intro M
    induction M using Multiset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | cons r t ih =>
      intro hM
      obtain ⟨k, rfl⟩ := hM r (Multiset.mem_cons_self r t)
      obtain ⟨s, hs⟩ := ih (fun x hx => hM x (Multiset.mem_cons_of_mem hx))
      refine ⟨k + s, ?_⟩
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, hs, pow_succ, pow_add]
      ring
  obtain ⟨s, hs⟩ := hprod_form
  have heval0 := congrArg (Polynomial.eval 0) hg_prod
  simp only [Polynomial.eval_map, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
    Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, zero_sub] at heval0
  rw [hs, hrcard, Polynomial.leadingCoeff_map_of_injective hι_inj] at heval0
  have heval0_lhs : Polynomial.eval₂ ι 0 g = ι (g.coeff 0) := by
    rw [← Polynomial.eval_map]; simp [Polynomial.coeff_zero_eq_eval_zero]
  rw [heval0_lhs] at heval0
  -- Hence `α ^ g.natDegree ∈ range ι`.
  have hlc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  set c : F := g.coeff 0 * (g.leadingCoeff * (-1) ^ g.natDegree * ζ ^ s)⁻¹
  have hαd : α ^ g.natDegree = ι c := by
    have hden_ne : ι (g.leadingCoeff * (-1) ^ g.natDegree * ζ ^ s) ≠ 0 := by
      rw [map_ne_zero_iff ι hι_inj]
      exact mul_ne_zero (mul_ne_zero hlc_ne (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) (pow_ne_zero _ hζ_ne0)
    have heq' : ι (g.coeff 0) = ι (g.leadingCoeff * (-1) ^ g.natDegree * ζ ^ s) * α ^ g.natDegree := by
      rw [heval0]; simp only [map_mul, map_pow, map_neg, map_one]; ring
    show α ^ g.natDegree = ι (g.coeff 0 * (g.leadingCoeff * (-1) ^ g.natDegree * ζ ^ s)⁻¹)
    rw [map_mul, map_inv₀, heq', mul_comm (ι (g.leadingCoeff * (-1) ^ g.natDegree * ζ ^ s)) (α ^ g.natDegree),
      mul_assoc, mul_inv_cancel₀ hden_ne, mul_one]
  -- Bézout between `g.natDegree` and `p` shows `α ∈ range ι`.
  have hcop : Nat.Coprime g.natDegree p :=
    ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hg_pos hgd_lt)).symm
  have hbez : (g.natDegree : ℤ) * Nat.gcdA g.natDegree p + (p : ℤ) * Nat.gcdB g.natDegree p = 1 := by
    have := Nat.gcd_eq_gcd_ab g.natDegree p
    rw [hcop.gcd_eq_one, Nat.cast_one] at this; linarith
  set b : F := c ^ (Nat.gcdA g.natDegree p) * a ^ (Nat.gcdB g.natDegree p)
  have hα_eq : α = ι b := by
    have h1 : α = α ^ (1 : ℤ) := (zpow_one α).symm
    rw [h1, ← hbez, zpow_add₀ hα0, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, hαd, hαp]
    simp only [b, map_mul, map_zpow₀]
  exact hnot ⟨b, hι_inj (by rw [map_pow, ← hα_eq, hαp])⟩

/-- `-1` is a `p`-th power in `MvRatFunc (Fin m) ℂ` for every prime `p`. -/
private lemma neg_one_is_pow_p (m p : ℕ) (hp : p.Prime) :
    ∃ u : (MvRatFunc (Fin m) ℂ)ˣ, u ^ p = -1 := by
  by_cases hp2 : p = 2
  · subst hp2
    have hI : (algebraMap ℂ (MvRatFunc (Fin m) ℂ) Complex.I) ≠ 0 := by
      intro h0
      exact Complex.I_ne_zero ((algebraMap ℂ (MvRatFunc (Fin m) ℂ)).injective (by simpa using h0))
    refine ⟨Units.mk0 _ hI, ?_⟩
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_neg, Units.val_one]
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  · have hodd : Odd p := hp.odd_of_ne_two hp2
    refine ⟨-1, ?_⟩
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    exact hodd.neg_one_pow

/-- `MvRatFunc (Fin m) ℂ` contains a primitive `p`-th root of unity for every prime `p`. -/
private lemma exists_prim_root (m p : ℕ) (hp : p.Prime) :
    ∃ ζ : MvRatFunc (Fin m) ℂ, ζ ^ p = 1 ∧ ζ ≠ 1 := by
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hzp : z ^ p = 1 := by
    rw [← Complex.exp_nat_mul]
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have harg : (p : ℂ) * (2 * Real.pi * Complex.I / p) = 2 * Real.pi * Complex.I := by
      field_simp
    rw [harg, Complex.exp_two_pi_mul_I]
  have hz1 : z ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hn_eq : (n : ℂ) * (p : ℂ) = 1 := by
      have h2 : (2 * Real.pi * Complex.I / p) = n * (2 * Real.pi * Complex.I) := hn
      field_simp at h2
      linear_combination -h2
    have hn_int : n * (p : ℤ) = 1 := by exact_mod_cast hn_eq
    have hp_dvd : (p : ℤ) ∣ 1 := ⟨n, by linarith⟩
    have := Int.le_of_dvd one_pos hp_dvd
    have := hp.two_le
    omega
  refine ⟨algebraMap ℂ (MvRatFunc (Fin m) ℂ) z, ?_, ?_⟩
  · rw [← map_pow, hzp, map_one]
  · intro h1; exact hz1 ((algebraMap ℂ (MvRatFunc (Fin m) ℂ)).injective (by simpa using h1))

/-- The Kummer norm relation `{a, N(k)} = 0` over any field `F` containing `-1 = u^p`
    and a primitive `p`-th root of unity. -/
private theorem kummer_norm_relation_field {F : Type*} [Field F] {p : ℕ} (hp : p.Prime)
    (hneg : ∃ u : Fˣ, u ^ p = -1) (hroot : ∃ ζ : F, ζ ^ p = 1 ∧ ζ ≠ 1)
    (a : Fˣ) (k : AdjoinRoot (Polynomial.X ^ p - Polynomial.C (a : F)))
    (hk : Algebra.norm F k ≠ 0) :
    MilnorK.of p a * MilnorK.of p (Units.mk0 _ hk) = 0 := by
  by_cases ha_pow : ∃ b : Fˣ, b ^ p = a
  · obtain ⟨b, rfl⟩ := ha_pow
    rw [MilnorK.of_pow, nsmul_eq_mul, MilnorK.natCast_eq_zero, zero_mul, zero_mul]
  have ha_not : ¬ ∃ b : F, b ^ p = (a : F) := by
    rintro ⟨b, hb⟩
    have hb0 : b ≠ 0 := fun h0 => a.ne_zero (by rw [← hb, h0, zero_pow hp.ne_zero])
    exact ha_pow ⟨Units.mk0 b hb0, Units.ext (by simpa using hb)⟩
  obtain ⟨ζ, hζp, hζ1⟩ := hroot
  let q : F[X] := Polynomial.X ^ p - Polynomial.C (a : F)
  have hqi : Irreducible q := irreducible_X_pow_sub_C hp hζp hζ1 a.ne_zero ha_not
  haveI : Fact (Irreducible q) := ⟨hqi⟩
  let E := AdjoinRoot q
  have hfin_mod : Module.Finite F E := Module.Finite.of_basis (AdjoinRoot.powerBasis hqi.ne_zero).basis
  have hfinE : Module.finrank F E = p := by
    rw [(AdjoinRoot.powerBasis hqi.ne_zero).finrank, AdjoinRoot.powerBasis_dim, Polynomial.natDegree_X_pow_sub_C]
  -- Case A: `k ∈ range (algebraMap F E)`.
  by_cases hkF : ∃ c : F, algebraMap F E c = k
  · obtain ⟨c, hc⟩ := hkF
    have hc0 : c ≠ 0 := fun h0 => hk (by rw [← hc, h0, map_zero, Algebra.norm_zero])
    have hnorm : Algebra.norm F k = c ^ p := by
      rw [← hc, Algebra.norm_algebraMap, hfinE]
    have hu : Units.mk0 (Algebra.norm F k) hk = (Units.mk0 c hc0) ^ p := by
      ext; simpa using hnorm
    rw [hu, MilnorK.of_pow, nsmul_eq_mul, MilnorK.natCast_eq_zero, zero_mul, mul_zero]
  -- Case B: `k ∉ range (algebraMap F E)`.
  have hk_int : IsIntegral F k := Algebra.IsIntegral.isIntegral k
  set P : F[X] := minpoly F k
  have hPm : P.Monic := minpoly.monic hk_int
  have hPi : Irreducible P := minpoly.irreducible hk_int
  -- `P.natDegree = p` since `P.natDegree` divides `finrank F E = p` and `P.natDegree ≠ 1`.
  have hPdeg_gt1 : 1 < P.natDegree := by
    have hpos : 0 < P.natDegree := hPi.natDegree_pos
    by_contra hle; push Not at hle
    have hdeg1 : P.natDegree = 1 := by omega
    have hPeq : P = Polynomial.X + Polynomial.C (P.coeff 0) := by
      ext n
      rcases n with _ | _ | n
      · simp
      · rw [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, add_zero]
        change P.coeff 1 = 1
        rw [← hdeg1, hPm.coeff_natDegree]
      · rw [Polynomial.coeff_add, Polynomial.coeff_X_of_ne_one (by omega), Polynomial.coeff_C_succ,
          zero_add, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have haev := minpoly.aeval F k
    rw [show minpoly F k = P from rfl, hPeq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haev
    exact hkF ⟨-P.coeff 0, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left haev).symm⟩
  -- `AdjoinRoot P ≃ₐ[F] E` via `AdjoinRoot.liftAlgHom`.
  haveI : Fact (Irreducible P) := ⟨hPi⟩
  let φ : AdjoinRoot P →ₐ[F] E :=
    AdjoinRoot.liftAlgHom P (Algebra.ofId F E) k (by have h := minpoly.aeval F k; rwa [Polynomial.aeval_def] at h)
  have hφ_inj : Function.Injective φ := φ.toRingHom.injective
  have hfinAP : Module.finrank F (AdjoinRoot P) = P.natDegree := by
    rw [(AdjoinRoot.powerBasis hPi.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  haveI : FiniteDimensional F (AdjoinRoot P) := Module.Finite.of_basis (AdjoinRoot.powerBasis hPi.ne_zero).basis
  -- `P.natDegree ∣ p` because `φ` embeds `AdjoinRoot P` as a subfield of `E`.
  have hPdvd : P.natDegree ∣ p := by
    let K' : IntermediateField F E := φ.fieldRange
    have hdimK' : Module.finrank F K' = P.natDegree := by
      have e1 : AdjoinRoot P ≃ₐ[F] K' := AlgEquiv.ofInjectiveField φ
      rw [← e1.toLinearEquiv.finrank_eq, hfinAP]
    have hmul := Module.finrank_mul_finrank F K' E
    rw [hdimK', hfinE] at hmul
    exact ⟨Module.finrank K' E, hmul.symm⟩
  have hPdeg : P.natDegree = p := by
    rcases (Nat.dvd_prime hp).mp hPdvd with h1 | hp_eq
    · omega
    · exact hp_eq
  have hφ_bij : Function.Bijective φ := by
    have hlin : Function.Bijective φ.toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hfinAP, hfinE, hPdeg])).mp hφ_inj
        |> fun hsurj => ⟨hφ_inj, hsurj⟩
    exact hlin
  let e : AdjoinRoot P ≃ₐ[F] E := AlgEquiv.ofBijective φ hφ_bij
  -- Compute `Algebra.norm F k = (-1) ^ p * P.coeff 0` via `PowerBasis.norm_gen_eq_coeff_zero_minpoly`.
  have hnorm_eq : Algebra.norm F k = (-1) ^ p * P.coeff 0 := by
    let pb : PowerBasis F E := (AdjoinRoot.powerBasis hPi.ne_zero).map e
    have hgen : pb.gen = k := by
      change φ (AdjoinRoot.root P) = k
      simp [φ, AdjoinRoot.liftAlgHom]
    have hdim : pb.dim = p := by
      change P.natDegree = p; exact hPdeg
    have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
    rw [hgen, hdim] at h
    exact h
  -- Consider `ξ = {P(T), a} ∈ K2 (RatFunc F) p`.
  set aC : (RatFunc F)ˣ := Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom a
  set ξ : K2 (RatFunc F) p := sym (RatFunc F) p (polyUnit P hPi.ne_zero) aC
  have htame_all : ∀ (Q : F[X]) (hQm : Q.Monic) (hQi : Irreducible Q),
      tameSymbol (p := p) Q hQm hQi hneg ξ = 0 := by
    intro Q hQm hQi
    rw [tameSymbol_sym, valP_C Q hQm hQi a, zero_zsmul, sub_zero]
    by_cases hQP : Q = P
    · subst hQP
      rw [valP_polyUnit_self, one_zsmul, resP_C, mkModP_eq_zero_iff]
      set θ : E := AdjoinRoot.root q
      have hθp : θ ^ p = algebraMap F E (a : F) := by
        have h0 : Polynomial.aeval θ q = 0 := AdjoinRoot.aeval_eq q |>.trans (by simp)
        simp only [q, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at h0
        exact h0
      set w0 : AdjoinRoot P := e.symm θ
      have hw0p : w0 ^ p = AdjoinRoot.of P (a : F) := by
        apply e.injective
        rw [map_pow, AlgEquiv.apply_symm_apply, hθp]
        exact (e.commutes (a : F)).symm
      have hw0_unit : IsUnit w0 := by
        rw [isUnit_iff_exists_inv]
        refine ⟨w0 ^ (p - 1) * ((Units.map (AdjoinRoot.of P).toMonoidHom a)⁻¹ : (AdjoinRoot P)ˣ), ?_⟩
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.pos, hw0p]
        exact Units.mul_inv (Units.map (AdjoinRoot.of P).toMonoidHom a)
      refine ⟨hw0_unit.unit, ?_⟩
      ext
      simp only [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.coe_map]
      exact hw0p
    · have hnd : ¬ Q ∣ P := fun hd => by
        obtain ⟨c, hc⟩ := hd
        exact hQP (Polynomial.eq_of_monic_of_associated hQm hPm
          ⟨(hPi.isUnit_or_isUnit hc |>.resolve_left hQi.not_isUnit).unit, hc.symm⟩)
      rw [valP_polyUnit_of_not_dvd Q hQm hQi hPi.ne_zero hnd, zero_zsmul]
  -- By degree descent, `ξ = K2.map RatFunc.C η`.
  obtain ⟨η, hη⟩ := degree_descent hneg htame_all
  -- Apply `spInf`: `η = spInf ξ = {1, a} = 0`.
  have hη0 : η = 0 := by
    have h1 : spInf (p := p) (K2.map (p := p) (RatFunc.C : F →+* RatFunc F) η) = η := spInf_const η
    rw [hη] at h1
    rw [← h1]
    change spInf (p := p) (sym (RatFunc F) p (polyUnit P hPi.ne_zero) aC) = 0
    rw [spInf, K2.lift_sym]
    have hacP : acInf (polyUnit P hPi.ne_zero) = 1 := by
      have h1' : (polyUnit P hPi.ne_zero : RatFunc F) =
          algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) 1 := by simp [polyUnit, div_one]
      have hne : algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) 1 ≠ 0 :=
        h1' ▸ (polyUnit P hPi.ne_zero).ne_zero
      have heq : polyUnit P hPi.ne_zero = Units.mk0 _ hne := Units.ext h1'
      ext; rw [heq, acInf_div hPi.ne_zero one_ne_zero hne, hPm.leadingCoeff, Polynomial.leadingCoeff_one, div_one]; rfl
    rw [hacP, sym_one_left]
  have hξ0 : ξ = 0 := by rw [← hη, hη0, map_zero]
  -- Apply `spZero`: `{P.coeff 0, a} = 0`.
  have hP0_ne : P.coeff 0 ≠ 0 := fun h0 => hk (by rw [hnorm_eq, h0, mul_zero])
  have hsp0 : sym F p (Units.mk0 (P.coeff 0) hP0_ne) a = 0 := by
    have h0 := congrArg (spZero (F := F) (p := p)) hξ0
    rw [map_zero] at h0
    change sym F p (acZero (polyUnit P hPi.ne_zero)) (acZero aC) = 0 at h0
    have hacP : acZero (polyUnit P hPi.ne_zero) = Units.mk0 (P.coeff 0) hP0_ne := by
      have h1' : (polyUnit P hPi.ne_zero : RatFunc F) =
          algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) 1 := by simp [polyUnit, div_one]
      have hne : algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) 1 ≠ 0 :=
        h1' ▸ (polyUnit P hPi.ne_zero).ne_zero
      have heq : polyUnit P hPi.ne_zero = Units.mk0 _ hne := Units.ext h1'
      ext
      rw [heq, acZero_div hPi.ne_zero one_ne_zero hne, Polynomial.trailingCoeff,
        Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hP0_ne),
        Polynomial.trailingCoeff, Polynomial.natTrailingDegree_one, Polynomial.coeff_one_zero, div_one]
      rfl
    have hacA : acZero aC = a := acZero_C a
    rwa [hacP, hacA] at h0
  -- Deduce `sym F p a (Units.mk0 (Algebra.norm F k) hk) = 0` and apply `toMilnorK`.
  have hsym_norm : sym F p a (Units.mk0 (Algebra.norm F k) hk) = 0 := by
    have hu_eq : Units.mk0 (Algebra.norm F k) hk = (-1 : Fˣ) ^ p * Units.mk0 (P.coeff 0) hP0_ne := by
      ext; simpa using hnorm_eq
    rw [hu_eq, sym_mul_right, sym_pow_p_right, zero_add, sym_swap, hsp0, neg_zero]
  have hfin := congrArg (toMilnorK F p) hsym_norm
  simpa using hfin

/-- The Kummer norm relation `{a, N(k)} = 0` in `MilnorK (MvRatFunc (Fin m) ℂ) p`. -/
private theorem kummer_norm_relation (m p : ℕ) (hp : p.Prime)
    (a : (MvRatFunc (Fin m) ℂ)ˣ)
    (k : AdjoinRoot (Polynomial.X ^ p - Polynomial.C (a : MvRatFunc (Fin m) ℂ)))
    (hk : Algebra.norm (MvRatFunc (Fin m) ℂ) k ≠ 0) :
    MilnorK.of p a * MilnorK.of p (Units.mk0 _ hk) = 0 :=
  kummer_norm_relation_field hp (neg_one_is_pow_p m p hp) (exists_prim_root m p hp) a k hk

end NormRelation

end OMA.P_MilnorK_Norm

theorem OMA.solution :
    OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1_H1_R1.H1 :=
  fun m p hp a k hk => OMA.P_MilnorK_Norm.kummer_norm_relation m p hp a k hk
