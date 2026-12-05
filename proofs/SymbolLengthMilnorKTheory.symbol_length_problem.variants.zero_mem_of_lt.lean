import FormalConjectures.Other.SymbolLengthMilnorKTheory
import Mathlib

/-!
We prove vanishing for every characteristic-zero field of finite transcendence degree
over an algebraically closed field. Write a symbol as a shorter symbol times a last slot a.
If a is transcendental, adjoining an algebraic closure of k(a) lowers the transcendence
degree by one. The shorter symbol then vanishes, already after adjoining finitely many
elements algebraic over k(a). Tsen's theorem realizes a as a field norm in this finite
extension, and the Milnor transfer projection formula kills the original product.

The two constructions below adapt the repository proofs of the Kummer norm relation
(zero_mem_of_lt.R1.H1.R1.H2) and of Tsen-Lang (zero_mem_of_lt.R1.H1.R1.H1).
The induction uses only their general transfer and homogeneous form arguments.
-/

namespace OMA.NormRel

open MilnorK

section Basic

variable {E : Type*} [Field E] (p : ℕ)

/-- `mul_neg` for `MilnorK` (the generic lemma does not rewrite there). -/
theorem mul_neg' (x y : MilnorK E p) : x * -y = -(x * y) := mul_neg x y

theorem neg_mul' (x y : MilnorK E p) : -x * y = -(x * y) := neg_mul x y

theorem nsmul_p (x : MilnorK E p) : p • x = 0 := by
  rw [nsmul_eq_mul, natCast_eq_zero, zero_mul]

theorem of_add_of_inv (a : Eˣ) : of p a + of p a⁻¹ = 0 := by
  rw [← of_mul, mul_inv_cancel, of_one]

theorem mul_of_inv (x : MilnorK E p) (a : Eˣ) : x * of p a + x * of p a⁻¹ = 0 := by
  rw [← mul_add, of_add_of_inv, mul_zero]

theorem of_inv_mul (x : MilnorK E p) (a : Eˣ) : of p a * x + of p a⁻¹ * x = 0 := by
  rw [← add_mul, of_add_of_inv, zero_mul]

theorem eq_zero_of_add_eq_zero_left' {x y : MilnorK E p} (h1 : x + y = 0) (h2 : x = 0) :
    y = 0 := by
  rw [h2, zero_add] at h1; exact h1

/-- `{x, -x} = 0`. -/
theorem of_mul_of_neg_self (a : Eˣ) : of p a * of p (-a) = 0 := by
  by_cases ha : a = 1
  · simp [ha]
  have h1 : (1 : E) - a ≠ 0 := by
    intro h; apply ha; apply Units.ext; show (a : E) = 1; linear_combination -h
  have h2 : (1 : E) - (a⁻¹ : Eˣ) ≠ 0 := by
    intro h; apply ha; apply Units.ext; show (a : E) = 1
    have : ((a⁻¹ : Eˣ) : E) = 1 := by linear_combination -h
    simpa using congrArg (fun z : E ↦ z⁻¹) this
  set b := Units.mk0 _ h1
  set c := Units.mk0 _ h2
  have hb : of p a * of p b = 0 := of_mul_of_eq_zero p a b (by simp [b])
  have hc : of p a⁻¹ * of p c = 0 := of_mul_of_eq_zero p a⁻¹ c (by simp [c])
  have hc' : of p a * of p c = 0 := by
    have := of_inv_mul p (of p c) a
    rw [hc, add_zero] at this; exact this
  have hc'' : of p a * of p c⁻¹ = 0 :=
    eq_zero_of_add_eq_zero_left' p (mul_of_inv p (of p a) c) hc'
  have hneg : -a = b * c⁻¹ := by
    have ha0 : (a : E) ≠ 0 := a.ne_zero
    ext
    simp only [Units.val_neg, Units.val_mul, b, c, Units.val_mk0, Units.val_inv_eq_inv_val]
    field_simp
    have : (a : E) - 1 ≠ 0 := by intro h; apply h1; linear_combination -h
    field_simp
    ring
  rw [hneg, of_mul, mul_add, hb, hc'', add_zero]

/-- Anticommutativity in degree one. -/
theorem of_anticomm (a b : Eˣ) : of p a * of p b + of p b * of p a = 0 := by
  have h := of_mul_of_neg_self p (a * b)
  rw [of_mul, add_mul] at h
  have e1 : -(a * b) = (-a) * b := by simp
  have e2 : -(a * b) = a * (-b) := by simp
  have t1 : of p a * of p (-(a * b)) = of p a * of p b := by
    rw [e1, of_mul, mul_add, of_mul_of_neg_self, zero_add]
  have t2 : of p b * of p (-(a * b)) = of p b * of p a := by
    rw [e2, of_mul, mul_add, of_mul_of_neg_self, add_zero]
  rw [t1, t2] at h; exact h

theorem of_comm (a b : Eˣ) : of p a * of p b = -(of p b * of p a) :=
  eq_neg_of_add_eq_zero_left (of_anticomm p a b)

theorem of_neg_eq (h1 : of p (-1 : Eˣ) = 0) (a : Eˣ) : of p (-a) = of p a := by
  rw [show -a = (-1) * a by simp, of_mul, h1, zero_add]

theorem of_mul_self (h1 : of p (-1 : Eˣ) = 0) (a : Eˣ) : of p a * of p a = 0 := by
  have := of_mul_of_neg_self p a
  rwa [of_neg_eq p h1] at this

/-- `of (-1) = 0` when `p` is odd, or `p = 2` and `-1` is a square. -/
theorem of_neg_one_eq_zero (h : Odd p ∨ (p = 2 ∧ ∃ i : E, i * i = -1)) :
    of p (-1 : Eˣ) = 0 := by
  have h2 : 2 • of p (-1 : Eˣ) = 0 := by
    rw [← of_pow]; simp
  rcases h with ⟨k, hk⟩ | ⟨rfl, i, hi⟩
  · have h3 : (2 * k + 1) • of p (-1 : Eˣ) = 0 := by rw [← hk]; exact nsmul_p p _
    rw [add_nsmul, Nat.mul_comm 2 k, mul_nsmul', h2, nsmul_zero, zero_add, one_nsmul] at h3
    exact h3
  · have hi0 : i ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hi
      exact one_ne_zero (neg_eq_zero.mp hi.symm)
    have : (-1 : Eˣ) = Units.mk0 i hi0 ^ 2 := by
      ext; simp [sq, hi]
    rw [this, of_pow, nsmul_p]

/-- Ring maps out of `MilnorK E p`. -/
noncomputable def liftK {R : Type*} [Ring R] (f : Additive Eˣ →+ R)
    (hst : ∀ a b : Eˣ, (a : E) + (b : E) = 1 → f (Additive.ofMul a) * f (Additive.ofMul b) = 0)
    (hℓ : (p : R) = 0) : MilnorK E p →+* R :=
  RingQuot.lift ⟨(TensorAlgebra.lift ℤ f.toIntLinearMap).toRingHom, by
    intro x y h
    cases h with
    | steinberg a b h => simpa using hst a b h
    | natCast => simpa using hℓ⟩

theorem liftK_of {R : Type*} [Ring R] (f : Additive Eˣ →+ R)
    (hst : ∀ a b : Eˣ, (a : E) + (b : E) = 1 → f (Additive.ofMul a) * f (Additive.ofMul b) = 0)
    (hℓ : (p : R) = 0) (a : Eˣ) : liftK p f hst hℓ (of p a) = f (Additive.ofMul a) := by
  simp [liftK, MilnorK.of, RingQuot.lift_mkRingHom_apply]

/-- Induction principle for `MilnorK`. -/
theorem induction {P : MilnorK E p → Prop} (x : MilnorK E p) (h_int : ∀ n : ℤ, P n)
    (h_of : ∀ a : Eˣ, P (of p a)) (h_add : ∀ x y, P x → P y → P (x + y))
    (h_mul : ∀ x y, P x → P y → P (x * y)) : P x := by
  obtain ⟨t, rfl⟩ := RingQuot.mkRingHom_surjective (Rel E p) x
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    have : RingQuot.mkRingHom (Rel E p) (algebraMap ℤ (TensorAlgebra ℤ (Additive Eˣ)) r) =
        (r : MilnorK E p) := by simp
    rw [this]; exact h_int r
  | ι a =>
    have : RingQuot.mkRingHom (Rel E p) (TensorAlgebra.ι ℤ a) = of p a.toMul := rfl
    rw [this]; exact h_of _
  | mul a b ha hb => rw [map_mul]; exact h_mul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact h_add _ _ ha hb

end Basic

section EndLemmas

variable {M : Type*} [AddCommGroup M]

theorem End_add_apply (f g : AddMonoid.End M) (m : M) : (f + g) m = f m + g m := rfl
theorem End_neg_apply (f : AddMonoid.End M) (m : M) : (-f) m = -(f m) := rfl
theorem End_sub_apply (f g : AddMonoid.End M) (m : M) : (f - g) m = f m - g m := rfl
theorem End_mul_apply (f g : AddMonoid.End M) (m : M) : (f * g) m = f (g m) := rfl
theorem End_one_apply (m : M) : (1 : AddMonoid.End M) m = m := rfl
theorem End_zero_apply (m : M) : (0 : AddMonoid.End M) m = 0 := rfl

end EndLemmas

/- The generic tame symbol -/

/-- A discrete valuation `v` with angular component `r` on `K`, with values in the residue
field `κ`, compatible with the Steinberg relation. -/
structure ValData (K κ : Type*) [Field K] [Field κ] where
  v : Kˣ → ℤ
  r : Kˣ → κˣ
  v_mul : ∀ f g, v (f * g) = v f + v g
  r_mul : ∀ f g, r (f * g) = r f * r g
  st : ∀ f g : Kˣ, (f : K) + g = 1 → (v f = 0 ∧ r f = 1) ∨ (v g = 0 ∧ r g = 1) ∨
    (v f = v g ∧ r g = -r f) ∨ (v f = 0 ∧ v g = 0 ∧ ((r f : κ) + r g = 1))

section Tame

variable {K κ : Type*} [Field K] [Field κ] (p : ℕ)

theorem ValData.v_one (D : ValData K κ) : D.v 1 = 0 := by
  have := D.v_mul 1 1; simp at this; linarith

theorem ValData.r_one (D : ValData K κ) : D.r 1 = 1 := by
  have := D.r_mul 1 1; simpa using this

/-- The action of a single class `{f}`: `(x, y) ↦ ({r f} x, v(f) x - {r f} y)`. -/
noncomputable def tameEnd (D : ValData K κ) (f : Kˣ) :
    AddMonoid.End (MilnorK κ p × MilnorK κ p) where
  toFun xy := (of p (D.r f) * xy.1, D.v f • xy.1 - of p (D.r f) * xy.2)
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, mul_add, smul_add, Prod.mk_add_mk]
    congr 1; abel

theorem tameEnd_apply (D : ValData K κ) (f : Kˣ) (xy : MilnorK κ p × MilnorK κ p) :
    tameEnd p D f xy = (of p (D.r f) * xy.1, D.v f • xy.1 - of p (D.r f) * xy.2) := rfl

noncomputable def tameGen (D : ValData K κ) :
    Additive Kˣ →+ AddMonoid.End (MilnorK κ p × MilnorK κ p) where
  toFun f := tameEnd p D f.toMul
  map_zero' := by
    ext xy <;> simp [tameEnd_apply, D.v_one, D.r_one]
  map_add' f g := by
    ext xy <;> simp only [tameEnd_apply, toMul_add, D.v_mul, D.r_mul, of_mul,
      End_add_apply, Prod.fst_add, Prod.snd_add, add_mul, add_smul]
    abel

theorem tame_st (hκ : of p (-1 : κˣ) = 0) (D : ValData K κ) (f g : Kˣ) (h : (f : K) + g = 1) :
    tameGen p D (Additive.ofMul f) * tameGen p D (Additive.ofMul g) = 0 := by
  have key1 : of p (D.r f) * of p (D.r g) = 0 := by
    rcases D.st f g h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, _, h3⟩
    · rw [h2, of_one, zero_mul]
    · rw [h2, of_one, mul_zero]
    · rw [h2]; exact of_mul_of_neg_self p _
    · exact of_mul_of_eq_zero p _ _ h3
  have key2 : D.v f • of p (D.r g) - D.v g • of p (D.r f) = 0 := by
    rcases D.st f g h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, _⟩
    · rw [h1, h2, of_one]; simp
    · rw [h1, h2, of_one]; simp
    · rw [h2, h1, of_neg_eq p hκ, sub_self]
    · rw [h1, h2]; simp
  ext xy
  · show of p (D.r f) * (of p (D.r g) * xy.1) = 0
    rw [← mul_assoc, key1, zero_mul]
  · show D.v f • (of p (D.r g) * xy.1) -
        of p (D.r f) * (D.v g • xy.1 - of p (D.r g) * xy.2) = 0
    have e : D.v f • (of p (D.r g) * xy.1) -
        of p (D.r f) * (D.v g • xy.1 - of p (D.r g) * xy.2) =
        (D.v f • of p (D.r g) - D.v g • of p (D.r f)) * xy.1 +
          (of p (D.r f) * of p (D.r g)) * xy.2 := by
      rw [mul_sub, sub_mul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← mul_assoc]
      abel
    rw [e, key1, key2, zero_mul, zero_mul, add_zero]

theorem tame_nat : ((p : AddMonoid.End (MilnorK κ p × MilnorK κ p))) = 0 := by
  ext xy <;> simp [AddMonoid.End.natCast_apply, nsmul_p]

/-- The tame symbol of a valuation datum, as a ring map into endomorphisms of `K(κ)²`. -/
noncomputable def tame (D : ValData K κ) (hκ : of p (-1 : κˣ) = 0) :
    MilnorK K p →+* AddMonoid.End (MilnorK κ p × MilnorK κ p) :=
  liftK (R := AddMonoid.End (MilnorK κ p × MilnorK κ p)) p (tameGen p D) (tame_st p hκ D)
    (tame_nat p)

variable {p}

theorem tame_of (D : ValData K κ) (hκ : of p (-1 : κˣ) = 0) (f : Kˣ)
    (xy : MilnorK κ p × MilnorK κ p) :
    tame p D hκ (of p f) xy = (of p (D.r f) * xy.1, D.v f • xy.1 - of p (D.r f) * xy.2) := by
  rw [tame, liftK_of]; rfl

/-- Right multiplication commutes with the tame action. -/
theorem tame_rmul (D : ValData K κ) (hκ : of p (-1 : κˣ) = 0) (z : MilnorK K p)
    (x y w : MilnorK κ p) :
    tame p D hκ z (x * w, y * w) =
      ((tame p D hκ z (x, y)).1 * w, (tame p D hκ z (x, y)).2 * w) := by
  induction z using induction (p := p) generalizing x y with
  | h_int n =>
    simp [map_intCast, AddMonoid.End.intCast_apply, mul_assoc]
  | h_of a =>
    simp only [tame_of]
    ext
    · simp [mul_assoc]
    · simp [sub_mul, smul_mul_assoc, mul_assoc]
  | h_add z1 z2 h1 h2 =>
    rw [map_add, End_add_apply, End_add_apply, h1 x y, h2 x y]
    simp [add_mul]
  | h_mul z1 z2 h1 h2 =>
    rw [map_mul, End_mul_apply, End_mul_apply, h2 x y, h1]

/-- The residue. -/
noncomputable def res (D : ValData K κ) (hκ : of p (-1 : κˣ) = 0) (z : MilnorK K p) :
    MilnorK κ p := (tame p D hκ z (1, 0)).2

/-- The specialization. -/
noncomputable def spec (D : ValData K κ) (hκ : of p (-1 : κˣ) = 0) (z : MilnorK K p) :
    MilnorK κ p := (tame p D hκ z (1, 0)).1

theorem tame_eq (D : ValData K κ) (hκ : of p (-1 : κˣ) = 0) (z : MilnorK K p) :
    tame p D hκ z (1, 0) = (spec D hκ z, res D hκ z) := rfl

theorem tame_x0 (D : ValData K κ) (hκ : of p (-1 : κˣ) = 0) (z : MilnorK K p)
    (x : MilnorK κ p) :
    tame p D hκ z (x, 0) = (spec D hκ z * x, res D hκ z * x) := by
  have := tame_rmul D hκ z 1 0 x
  rw [one_mul, zero_mul] at this
  rw [this]; rfl

theorem res_add (D : ValData K κ) (hκ : of p (-1 : κˣ) = 0) (z w : MilnorK K p) :
    res D hκ (z + w) = res D hκ z + res D hκ w := by
  simp only [res, map_add, End_add_apply, Prod.snd_add]

theorem spec_add (D : ValData K κ) (hκ : of p (-1 : κˣ) = 0) (z w : MilnorK K p) :
    spec D hκ (z + w) = spec D hκ z + spec D hκ w := by
  simp only [spec, map_add, End_add_apply, Prod.fst_add]

theorem res_neg (D : ValData K κ) (hκ : of p (-1 : κˣ) = 0) (z : MilnorK K p) :
    res D hκ (-z) = -res D hκ z := by
  simp only [res, map_neg, End_neg_apply, Prod.snd_neg]

theorem spec_neg (D : ValData K κ) (hκ : of p (-1 : κˣ) = 0) (z : MilnorK K p) :
    spec D hκ (-z) = -spec D hκ z := by
  simp only [spec, map_neg, End_neg_apply, Prod.fst_neg]

theorem tame_mul_apply (D : ValData K κ) (hκ : of p (-1 : κˣ) = 0) (z w : MilnorK K p)
    (xy : MilnorK κ p × MilnorK κ p) :
    tame p D hκ (z * w) xy = tame p D hκ z (tame p D hκ w xy) := by
  rw [map_mul]; rfl

theorem res_one (D : ValData K κ) (hκ : of p (-1 : κˣ) = 0) : res D hκ 1 = 0 := by
  simp [res]

theorem spec_one (D : ValData K κ) (hκ : of p (-1 : κˣ) = 0) : spec D hκ 1 = 1 := by
  simp [spec]

theorem res_intCast (D : ValData K κ) (hκ : of p (-1 : κˣ) = 0) (n : ℤ) :
    res D hκ (n : MilnorK K p) = 0 := by
  simp [res, map_intCast, AddMonoid.End.intCast_apply]

theorem spec_intCast (D : ValData K κ) (hκ : of p (-1 : κˣ) = 0) (n : ℤ) :
    spec D hκ (n : MilnorK K p) = n := by
  simp [spec, map_intCast, AddMonoid.End.intCast_apply]

theorem tame_of_mul (D : ValData K κ) (hκ : of p (-1 : κˣ) = 0) (f : Kˣ) (z : MilnorK K p) :
    tame p D hκ (of p f * z) (1, 0) = (of p (D.r f) * spec D hκ z,
      D.v f • spec D hκ z - of p (D.r f) * res D hκ z) := by
  rw [tame_mul_apply, tame_eq, tame_of]

theorem res_of_mul (D : ValData K κ) (hκ : of p (-1 : κˣ) = 0) (f : Kˣ) (z : MilnorK K p) :
    res D hκ (of p f * z) = D.v f • spec D hκ z - of p (D.r f) * res D hκ z :=
  congrArg Prod.snd (tame_of_mul D hκ f z)

theorem spec_of_mul (D : ValData K κ) (hκ : of p (-1 : κˣ) = 0) (f : Kˣ) (z : MilnorK K p) :
    spec D hκ (of p f * z) = of p (D.r f) * spec D hκ z :=
  congrArg Prod.fst (tame_of_mul D hκ f z)

theorem res_of (D : ValData K κ) (hκ : of p (-1 : κˣ) = 0) (f : Kˣ) :
    res D hκ (of p f) = D.v f • (1 : MilnorK κ p) := by
  have := res_of_mul D hκ f 1
  rw [mul_one, spec_one, res_one, mul_zero, sub_zero] at this
  exact this

theorem spec_of (D : ValData K κ) (hκ : of p (-1 : κˣ) = 0) (f : Kˣ) :
    spec D hκ (of p f) = of p (D.r f) := by
  have := spec_of_mul D hκ f 1
  rw [mul_one, spec_one, mul_one] at this
  exact this

theorem tame_mul_of_res_eq_zero (D : ValData K κ) (hκ : of p (-1 : κˣ) = 0)
    (z w : MilnorK K p) (hw : res D hκ w = 0) :
    tame p D hκ (z * w) (1, 0) = (spec D hκ z * spec D hκ w, res D hκ z * spec D hκ w) := by
  rw [tame_mul_apply, tame_eq D hκ w, hw, tame_x0]

theorem res_mul_of_res_eq_zero (D : ValData K κ) (hκ : of p (-1 : κˣ) = 0) (z w : MilnorK K p)
    (hw : res D hκ w = 0) : res D hκ (z * w) = res D hκ z * spec D hκ w :=
  congrArg Prod.snd (tame_mul_of_res_eq_zero D hκ z w hw)

theorem spec_mul_of_res_eq_zero (D : ValData K κ) (hκ : of p (-1 : κˣ) = 0) (z w : MilnorK K p)
    (hw : res D hκ w = 0) : spec D hκ (z * w) = spec D hκ z * spec D hκ w :=
  congrArg Prod.fst (tame_mul_of_res_eq_zero D hκ z w hw)

end Tame

end OMA.NormRel


/- Valuations on `RatFunc F` coming from polynomial data: the finite places and `∞`. -/

namespace OMA.NormRel

open MilnorK Polynomial

/-- Valuation data on polynomials, with an angular component in `κ`. -/
structure PolyVal (F κ : Type*) [Field F] [Field κ] [Algebra F κ] where
  vp : F[X] → ℤ
  rp : F[X] → κ
  rp_ne : ∀ P, P ≠ 0 → rp P ≠ 0
  vp_mul : ∀ P Q, P ≠ 0 → Q ≠ 0 → vp (P * Q) = vp P + vp Q
  rp_mul : ∀ P Q, P ≠ 0 → Q ≠ 0 → rp (P * Q) = rp P * rp Q
  vp_C : ∀ c : F, c ≠ 0 → vp (C c) = 0
  rp_C : ∀ c : F, c ≠ 0 → rp (C c) = algebraMap F κ c
  ultra_lt : ∀ A B, A ≠ 0 → B ≠ 0 → vp A < vp B →
    A + B ≠ 0 ∧ vp (A + B) = vp A ∧ rp (A + B) = rp A
  ultra_eq : ∀ A B, A ≠ 0 → B ≠ 0 → vp A = vp B → rp A + rp B ≠ 0 →
    A + B ≠ 0 ∧ vp (A + B) = vp A ∧ rp (A + B) = rp A + rp B

section PolyVal

variable {F : Type*} [Field F] {κ : Type*} [Field κ] [Algebra F κ] (V : PolyVal F κ)

theorem PolyVal.vp_one : V.vp 1 = 0 := by simpa using V.vp_C 1 one_ne_zero

theorem PolyVal.rp_one : V.rp 1 = 1 := by simpa using V.rp_C 1 one_ne_zero

theorem PolyVal.vp_neg (P : F[X]) (hP : P ≠ 0) : V.vp (-P) = V.vp P := by
  have := V.vp_mul (C (-1)) P (by simp) hP
  rw [V.vp_C _ (by simp)] at this; simpa using this

theorem PolyVal.rp_neg (P : F[X]) (hP : P ≠ 0) : V.rp (-P) = -V.rp P := by
  have := V.rp_mul (C (-1)) P (by simp) hP
  rw [V.rp_C _ (by simp)] at this; simpa using this

/-- The valuation of a nonzero rational function. -/
noncomputable def PolyVal.v (f : (RatFunc F)ˣ) : ℤ :=
  V.vp (f : RatFunc F).num - V.vp (f : RatFunc F).denom

/-- The angular component of a nonzero rational function. -/
noncomputable def PolyVal.r (f : (RatFunc F)ˣ) : κˣ :=
  Units.mk0 (V.rp (f : RatFunc F).num / V.rp (f : RatFunc F).denom)
    (div_ne_zero (V.rp_ne _ (RatFunc.num_ne_zero f.ne_zero)) (V.rp_ne _ (RatFunc.denom_ne_zero _)))

theorem PolyVal.rep (f : (RatFunc F)ˣ) (P Q : F[X]) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : (f : RatFunc F) = algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) Q) :
    V.v f = V.vp P - V.vp Q ∧ (V.r f : κ) = V.rp P / V.rp Q := by
  have hn : (f : RatFunc F).num ≠ 0 := RatFunc.num_ne_zero f.ne_zero
  have hd : (f : RatFunc F).denom ≠ 0 := RatFunc.denom_ne_zero _
  have hinj := RatFunc.algebraMap_injective F
  have hQ' : algebraMap F[X] (RatFunc F) Q ≠ 0 := (map_ne_zero_iff _ hinj).mpr hQ
  have hd' : algebraMap F[X] (RatFunc F) (f : RatFunc F).denom ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hd
  have key : (f : RatFunc F).num * Q = P * (f : RatFunc F).denom := by
    apply hinj
    have e := (RatFunc.num_div_denom (f : RatFunc F)).trans h
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hd' hQ').mp e
  have hv := congrArg V.vp key
  rw [V.vp_mul _ _ hn hQ, V.vp_mul _ _ hP hd] at hv
  have hr := congrArg V.rp key
  rw [V.rp_mul _ _ hn hQ, V.rp_mul _ _ hP hd] at hr
  refine ⟨by unfold PolyVal.v; omega, ?_⟩
  simp only [PolyVal.r, Units.val_mk0]
  exact (div_eq_div_iff (V.rp_ne _ hd) (V.rp_ne _ hQ)).mpr hr

theorem PolyVal.v_def (f : (RatFunc F)ˣ) :
    V.v f = V.vp (f : RatFunc F).num - V.vp (f : RatFunc F).denom := rfl

theorem PolyVal.r_def (f : (RatFunc F)ˣ) :
    (V.r f : κ) = V.rp (f : RatFunc F).num / V.rp (f : RatFunc F).denom := rfl

theorem num_div_denom' (f : RatFunc F) :
    f = algebraMap F[X] (RatFunc F) f.num / algebraMap F[X] (RatFunc F) f.denom :=
  (RatFunc.num_div_denom f).symm

theorem PolyVal.v_mul (f g : (RatFunc F)ˣ) : V.v (f * g) = V.v f + V.v g ∧
    V.r (f * g) = V.r f * V.r g := by
  have hfn : (f : RatFunc F).num ≠ 0 := RatFunc.num_ne_zero f.ne_zero
  have hgn : (g : RatFunc F).num ≠ 0 := RatFunc.num_ne_zero g.ne_zero
  have hfd : (f : RatFunc F).denom ≠ 0 := RatFunc.denom_ne_zero _
  have hgd : (g : RatFunc F).denom ≠ 0 := RatFunc.denom_ne_zero _
  have e : ((f * g : (RatFunc F)ˣ) : RatFunc F) =
      algebraMap F[X] (RatFunc F) ((f : RatFunc F).num * (g : RatFunc F).num) /
        algebraMap F[X] (RatFunc F) ((f : RatFunc F).denom * (g : RatFunc F).denom) := by
    rw [Units.val_mul, map_mul, map_mul, ← div_mul_div_comm, ← num_div_denom',
      ← num_div_denom']
  obtain ⟨h1, h2⟩ := V.rep (f * g) _ _ (mul_ne_zero hfn hgn) (mul_ne_zero hfd hgd) e
  refine ⟨?_, ?_⟩
  · rw [h1, V.vp_mul _ _ hfn hgn, V.vp_mul _ _ hfd hgd, V.v_def, V.v_def]; ring
  · ext
    rw [h2, V.rp_mul _ _ hfn hgn, V.rp_mul _ _ hfd hgd, Units.val_mul, V.r_def, V.r_def,
      div_mul_div_comm]

theorem PolyVal.st (f g : (RatFunc F)ˣ) (h : (f : RatFunc F) + g = 1) :
    (V.v f = 0 ∧ V.r f = 1) ∨ (V.v g = 0 ∧ V.r g = 1) ∨
    (V.v f = V.v g ∧ V.r g = -V.r f) ∨
    (V.v f = 0 ∧ V.v g = 0 ∧ ((V.r f : κ) + V.r g = 1)) := by
  set P := (f : RatFunc F).num
  set Q := (f : RatFunc F).denom
  have hP : P ≠ 0 := RatFunc.num_ne_zero f.ne_zero
  have hQ : Q ≠ 0 := RatFunc.denom_ne_zero _
  have hinj := RatFunc.algebraMap_injective F
  have hQ' : algebraMap F[X] (RatFunc F) Q ≠ 0 := (map_ne_zero_iff _ hinj).mpr hQ
  have hf : (f : RatFunc F) = algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) Q :=
    num_div_denom' _
  have hg : (g : RatFunc F) =
      algebraMap F[X] (RatFunc F) (Q - P) / algebraMap F[X] (RatFunc F) Q := by
    have : (g : RatFunc F) = 1 - f := by rw [← h]; ring
    rw [this, hf, map_sub]; field_simp
  have hQP : Q - P ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_div] at hg; exact g.ne_zero hg
  obtain ⟨hvf, hrf⟩ := V.rep f P Q hP hQ hf
  obtain ⟨hvg, hrg⟩ := V.rep g (Q - P) Q hQP hQ hg
  have hrQ := V.rp_ne Q hQ
  rcases lt_trichotomy (V.vp P) (V.vp Q) with hlt | heq | hgt
  · obtain ⟨_, h2, h3⟩ := V.ultra_lt (-P) Q (neg_ne_zero.mpr hP) hQ (by rwa [V.vp_neg P hP])
    rw [← sub_eq_neg_add] at h2 h3
    rw [V.vp_neg P hP] at h2
    rw [V.rp_neg P hP] at h3
    right; right; left
    refine ⟨by rw [hvf, hvg, h2], ?_⟩
    ext; rw [hrg, Units.val_neg, hrf, h3, neg_div]
  · by_cases hr : V.rp P = V.rp Q
    · left
      refine ⟨by rw [hvf, heq, sub_self], ?_⟩
      ext; rw [hrf, hr, div_self hrQ, Units.val_one]
    · have hne : V.rp Q + V.rp (-P) ≠ 0 := by
        rw [V.rp_neg P hP, ← sub_eq_add_neg]
        exact sub_ne_zero.mpr (Ne.symm hr)
      obtain ⟨_, h2, h3⟩ := V.ultra_eq Q (-P) hQ (neg_ne_zero.mpr hP)
        (by rw [V.vp_neg P hP, heq]) hne
      rw [← sub_eq_add_neg] at h2 h3
      rw [V.rp_neg P hP, ← sub_eq_add_neg] at h3
      right; right; right
      refine ⟨by rw [hvf, heq, sub_self], by rw [hvg, h2, sub_self], ?_⟩
      rw [hrf, hrg, h3]; field_simp; ring
  · obtain ⟨_, h2, h3⟩ := V.ultra_lt Q (-P) hQ (neg_ne_zero.mpr hP) (by rwa [V.vp_neg P hP])
    rw [← sub_eq_add_neg] at h2 h3
    right; left
    refine ⟨by rw [hvg, h2, sub_self], ?_⟩
    ext; rw [hrg, h3, div_self hrQ, Units.val_one]

/-- The valuation datum on `RatFunc F`. -/
noncomputable def PolyVal.toVal : ValData (RatFunc F) κ where
  v := V.v
  r := V.r
  v_mul f g := (V.v_mul f g).1
  r_mul f g := (V.v_mul f g).2
  st := V.st

/-- A nonzero polynomial as a unit of `RatFunc F`. -/
noncomputable def uP (P : F[X]) (hP : P ≠ 0) : (RatFunc F)ˣ :=
  Units.mk0 (algebraMap F[X] (RatFunc F) P)
    ((map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr hP)

theorem uP_val (P : F[X]) (hP : P ≠ 0) :
    ((uP P hP : (RatFunc F)ˣ) : RatFunc F) = algebraMap F[X] (RatFunc F) P := rfl

theorem PolyVal.toVal_uP (P : F[X]) (hP : P ≠ 0) :
    V.toVal.v (uP P hP) = V.vp P ∧ (V.toVal.r (uP P hP) : κ) = V.rp P := by
  obtain ⟨h1, h2⟩ := V.rep (uP P hP) P 1 hP one_ne_zero (by rw [uP_val, map_one, div_one])
  exact ⟨by rw [show V.toVal.v = V.v from rfl, h1, V.vp_one, sub_zero],
    by rw [show V.toVal.r = V.r from rfl, h2, V.rp_one, div_one]⟩

theorem uP_mul (P Q : F[X]) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    uP (P * Q) (mul_ne_zero hP hQ) = uP P hP * uP Q hQ := by
  ext; simp [uP_val]

theorem uP_congr {P Q : F[X]} (h : P = Q) (hP : P ≠ 0) (hQ : Q ≠ 0) : uP P hP = uP Q hQ := by
  subst h; rfl

end PolyVal

/- The finite places -/

section Finite

variable {F : Type*} [Field F]

theorem exists_decomp {π : F[X]} (hπ : Irreducible π) {P : F[X]} (hP : P ≠ 0) :
    ∃ n : ℕ, ∃ Q : F[X], P = π ^ n * Q ∧ ¬ π ∣ Q := by
  induction h : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ N ih =>
    by_cases hd : π ∣ P
    · obtain ⟨P1, rfl⟩ := hd
      have hP1 : P1 ≠ 0 := right_ne_zero_of_mul hP
      have hπ0 : π ≠ 0 := hπ.ne_zero
      have hπd : 0 < π.natDegree :=
        natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hπ)
      have hdeg : P1.natDegree < N := by
        rw [← h, natDegree_mul hπ0 hP1]; omega
      obtain ⟨n, Q, hQ, hn⟩ := ih _ hdeg hP1 rfl
      exact ⟨n + 1, Q, by rw [hQ, pow_succ]; ring, hn⟩
    · exact ⟨0, P, by simp, hd⟩

theorem decomp_unique {π : F[X]} (hπ : Irreducible π) {n m : ℕ} {Q Q' : F[X]}
    (h : π ^ n * Q = π ^ m * Q') (hQ : ¬ π ∣ Q) (hQ' : ¬ π ∣ Q') : n = m ∧ Q = Q' := by
  have hπ0 : π ≠ 0 := hπ.ne_zero
  rcases le_total n m with hnm | hnm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [pow_add, mul_assoc] at h
    have h2 := mul_left_cancel₀ (pow_ne_zero n hπ0) h
    rcases k with _ | k
    · simp at h2; exact ⟨by simp, h2⟩
    · exact absurd (h2 ▸ dvd_mul_of_dvd_left (dvd_pow_self π (Nat.succ_ne_zero k)) Q') hQ
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [pow_add, mul_assoc] at h
    have h2 := mul_left_cancel₀ (pow_ne_zero m hπ0) h
    rcases k with _ | k
    · simp at h2; exact ⟨by simp, h2⟩
    · exact absurd (h2 ▸ dvd_mul_of_dvd_left (dvd_pow_self π (Nat.succ_ne_zero k)) Q) hQ'

open Classical in
/-- The exponent of `π` in `P`. -/
noncomputable def dexp (π P : F[X]) : ℕ :=
  if h : Irreducible π ∧ P ≠ 0 then (exists_decomp h.1 h.2).choose else 0

open Classical in
/-- The cofactor of `π` in `P`. -/
noncomputable def dcof (π P : F[X]) : F[X] :=
  if h : Irreducible π ∧ P ≠ 0 then (exists_decomp h.1 h.2).choose_spec.choose else 0

theorem decomp_spec {π : F[X]} (hπ : Irreducible π) {P : F[X]} (hP : P ≠ 0) :
    P = π ^ dexp π P * dcof π P ∧ ¬ π ∣ dcof π P := by
  have h : Irreducible π ∧ P ≠ 0 := ⟨hπ, hP⟩
  simp only [dexp, dcof, dif_pos h]
  exact (exists_decomp h.1 h.2).choose_spec.choose_spec

theorem decomp_eq {π : F[X]} (hπ : Irreducible π) {P : F[X]} (n : ℕ) (Q : F[X])
    (h : P = π ^ n * Q) (hQ : ¬ π ∣ Q) : dexp π P = n ∧ dcof π P = Q := by
  have hP : P ≠ 0 := by
    rintro rfl
    rcases mul_eq_zero.mp h.symm with h1 | h1
    · exact hπ.ne_zero (pow_eq_zero_iff'.mp h1).1
    · exact hQ (h1 ▸ dvd_zero π)
  obtain ⟨h1, h2⟩ := decomp_spec hπ hP
  have := decomp_unique hπ (h1.symm.trans h) h2 hQ
  exact this

/-- The `π`-adic valuation datum on polynomials. -/
noncomputable def finVal (π : F[X]) [hπ : Fact (Irreducible π)] : PolyVal F (AdjoinRoot π) where
  vp P := dexp π P
  rp P := AdjoinRoot.mk π (dcof π P)
  rp_ne P hP := by
    rw [Ne, AdjoinRoot.mk_eq_zero]; exact (decomp_spec hπ.out hP).2
  vp_mul P Q hP hQ := by
    obtain ⟨h1, h2⟩ := decomp_spec hπ.out hP
    obtain ⟨h3, h4⟩ := decomp_spec hπ.out hQ
    have := decomp_eq hπ.out (P := P * Q) (dexp π P + dexp π Q) (dcof π P * dcof π Q)
      (by rw [pow_add]; nth_rewrite 1 [h1]; nth_rewrite 1 [h3]; ring)
      (fun hd => (hπ.out.prime.dvd_or_dvd hd).elim h2 h4)
    rw [this.1]; push_cast; ring
  rp_mul P Q hP hQ := by
    obtain ⟨h1, h2⟩ := decomp_spec hπ.out hP
    obtain ⟨h3, h4⟩ := decomp_spec hπ.out hQ
    have := decomp_eq hπ.out (P := P * Q) (dexp π P + dexp π Q) (dcof π P * dcof π Q)
      (by rw [pow_add]; nth_rewrite 1 [h1]; nth_rewrite 1 [h3]; ring)
      (fun hd => (hπ.out.prime.dvd_or_dvd hd).elim h2 h4)
    rw [this.2, map_mul]
  vp_C c hc := by
    have := decomp_eq hπ.out (P := C c) 0 (C c) (by simp)
      (fun hd => hπ.out.not_isUnit (isUnit_of_dvd_unit hd (isUnit_C.mpr (Ne.isUnit hc))))
    rw [this.1]; rfl
  rp_C c hc := by
    have := decomp_eq hπ.out (P := C c) 0 (C c) (by simp)
      (fun hd => hπ.out.not_isUnit (isUnit_of_dvd_unit hd (isUnit_C.mpr (Ne.isUnit hc))))
    rw [this.2, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  ultra_lt A B hA hB h := by
    obtain ⟨h1, h2⟩ := decomp_spec hπ.out hA
    obtain ⟨h3, h4⟩ := decomp_spec hπ.out hB
    have hlt : dexp π A < dexp π B := by exact_mod_cast h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    have hsum : A + B = π ^ dexp π A * (dcof π A + π ^ (k + 1) * dcof π B) := by
      nth_rewrite 1 [h1]; nth_rewrite 1 [h3]; rw [hk]; ring
    have hnd : ¬ π ∣ dcof π A + π ^ (k + 1) * dcof π B := by
      intro hd
      exact h2 ((dvd_add_left (dvd_mul_of_dvd_left (dvd_pow_self π (Nat.succ_ne_zero k)) _)).mp hd)
    have := decomp_eq hπ.out _ _ hsum hnd
    refine ⟨?_, by rw [this.1], ?_⟩
    · intro h0; rw [h0] at hsum
      rcases mul_eq_zero.mp hsum.symm with h5 | h5
      · exact hπ.out.ne_zero (pow_eq_zero_iff'.mp h5).1
      · exact hnd (h5 ▸ dvd_zero π)
    · show AdjoinRoot.mk π (dcof π (A + B)) = AdjoinRoot.mk π (dcof π A)
      rw [this.2, map_add, map_mul, map_pow, AdjoinRoot.mk_self, zero_pow (Nat.succ_ne_zero k),
        zero_mul, add_zero]
  ultra_eq A B hA hB h hne := by
    obtain ⟨h1, h2⟩ := decomp_spec hπ.out hA
    obtain ⟨h3, h4⟩ := decomp_spec hπ.out hB
    have heq : dexp π A = dexp π B := by exact_mod_cast h
    have hsum : A + B = π ^ dexp π A * (dcof π A + dcof π B) := by
      nth_rewrite 1 [h1]; nth_rewrite 1 [h3]; rw [heq]; ring
    have hnd : ¬ π ∣ dcof π A + dcof π B := by
      intro hd; apply hne
      show AdjoinRoot.mk π (dcof π A) + AdjoinRoot.mk π (dcof π B) = 0
      rw [← map_add, AdjoinRoot.mk_eq_zero]; exact hd
    have := decomp_eq hπ.out _ _ hsum hnd
    refine ⟨?_, by rw [this.1], ?_⟩
    · intro h0; rw [h0] at hsum
      rcases mul_eq_zero.mp hsum.symm with h5 | h5
      · exact hπ.out.ne_zero (pow_eq_zero_iff'.mp h5).1
      · exact hnd (h5 ▸ dvd_zero π)
    · show AdjoinRoot.mk π (dcof π (A + B)) =
        AdjoinRoot.mk π (dcof π A) + AdjoinRoot.mk π (dcof π B)
      rw [this.2, map_add]

theorem finVal_of_not_dvd (π : F[X]) [hπ : Fact (Irreducible π)] {P : F[X]} (hP : ¬ π ∣ P) :
    (finVal π).vp P = 0 ∧ (finVal π).rp P = AdjoinRoot.mk π P := by
  have := decomp_eq hπ.out (P := P) 0 P (by simp) hP
  exact ⟨by show (dexp π P : ℤ) = 0; rw [this.1]; rfl,
    by show AdjoinRoot.mk π (dcof π P) = _; rw [this.2]⟩

theorem finVal_self (π : F[X]) [hπ : Fact (Irreducible π)] :
    (finVal π).vp π = 1 ∧ (finVal π).rp π = 1 := by
  have := decomp_eq hπ.out (P := π) 1 1 (by simp)
    (fun hd => hπ.out.not_isUnit (isUnit_of_dvd_one hd))
  exact ⟨by show (dexp π π : ℤ) = 1; rw [this.1]; rfl,
    by show AdjoinRoot.mk π (dcof π π) = 1; rw [this.2, map_one]⟩

end Finite

/- The place at infinity -/

section Infinite

variable {F : Type*} [Field F]

/-- The valuation at `∞`: minus the degree, with the leading coefficient. -/
noncomputable def infVal : PolyVal F F where
  vp P := -(P.natDegree : ℤ)
  rp P := P.leadingCoeff
  rp_ne P hP := leadingCoeff_ne_zero.mpr hP
  vp_mul P Q hP hQ := by rw [natDegree_mul hP hQ]; push_cast; ring
  rp_mul P Q _ _ := leadingCoeff_mul P Q
  vp_C c _ := by simp
  rp_C c _ := by simp
  ultra_lt A B hA hB h := by
    have hlt : B.natDegree < A.natDegree := by omega
    have hdeg : B.degree < A.degree := degree_lt_degree hlt
    have h1 := natDegree_add_eq_left_of_natDegree_lt hlt
    refine ⟨?_, by rw [h1], leadingCoeff_add_of_degree_lt' hdeg⟩
    intro h0; rw [h0, natDegree_zero] at h1; omega
  ultra_eq A B hA hB h hne := by
    have hdeg : A.natDegree = B.natDegree := by omega
    have hdeg' : A.degree = B.degree := by
      rw [degree_eq_natDegree hA, degree_eq_natDegree hB, hdeg]
    have hsum := leadingCoeff_add_of_degree_eq hdeg' hne
    have hAB : A + B ≠ 0 := by
      intro h0; rw [h0, leadingCoeff_zero] at hsum; exact hne hsum.symm
    refine ⟨hAB, ?_, hsum⟩
    have h2 := degree_add_eq_of_leadingCoeff_add_ne_zero hne
    rw [hdeg', max_self] at h2
    have h3 : (A + B).natDegree = B.natDegree := natDegree_eq_of_degree_eq h2
    show -((A + B).natDegree : ℤ) = -(A.natDegree : ℤ)
    rw [h3, hdeg]

end Infinite

/- Primes and residue fields -/

/-- Monic irreducible polynomials. -/
abbrev Prim (F : Type*) [Field F] := {P : F[X] // P.Monic ∧ Irreducible P}

instance Prim.fact {F : Type*} [Field F] (π : Prim F) : Fact (Irreducible π.1) := ⟨π.2.2⟩

/-- The residue field of a prime. -/
abbrev Kap {F : Type*} [Field F] (π : Prim F) := AdjoinRoot π.1

section Places

variable {F : Type*} [Field F]

/-- The valuation datum of a finite place. -/
noncomputable def valF (π : Prim F) : ValData (RatFunc F) (Kap π) := (finVal π.1).toVal

/-- The valuation datum at `∞`. -/
noncomputable def valI : ValData (RatFunc F) F := (infVal (F := F)).toVal

theorem valF_uP (π : Prim F) (P : F[X]) (hP : P ≠ 0) :
    (valF π).v (uP P hP) = (finVal π.1).vp P ∧ ((valF π).r (uP P hP) : Kap π) =
      (finVal π.1).rp P :=
  (finVal π.1).toVal_uP P hP

theorem valI_uP (P : F[X]) (hP : P ≠ 0) :
    valI.v (uP P hP) = -(P.natDegree : ℤ) ∧ (valI.r (uP P hP) : F) = P.leadingCoeff :=
  (infVal (F := F)).toVal_uP P hP

theorem valF_uP_of_not_dvd (π : Prim F) {P : F[X]} (hP : P ≠ 0) (hd : ¬ π.1 ∣ P) :
    (valF π).v (uP P hP) = 0 ∧ ((valF π).r (uP P hP) : Kap π) = AdjoinRoot.mk π.1 P := by
  rw [(valF_uP π P hP).1, (valF_uP π P hP).2]
  exact finVal_of_not_dvd π.1 hd

theorem valF_uP_self (π : Prim F) :
    (valF π).v (uP π.1 π.2.2.ne_zero) = 1 ∧ (valF π).r (uP π.1 π.2.2.ne_zero) = 1 := by
  refine ⟨by rw [(valF_uP π _ _).1]; exact (finVal_self π.1).1, ?_⟩
  ext; rw [(valF_uP π _ _).2]; exact (finVal_self π.1).2

theorem finite_prim_dvd (P : F[X]) (hP : P ≠ 0) : {π : Prim F | π.1 ∣ P}.Finite := by
  classical
  refine Set.Finite.subset ((UniqueFactorizationMonoid.normalizedFactors P).toFinset.finite_toSet.preimage
    Subtype.val_injective.injOn) ?_
  intro π hπ
  simp only [Set.mem_ofPred_eq] at hπ
  simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
  obtain ⟨q, hq, hassoc⟩ :=
    UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hP π.2.2 hπ
  have hq0 : q ≠ 0 := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hq
  have hqm : q.Monic := by
    have := monic_normalize hq0
    rwa [UniqueFactorizationMonoid.normalize_normalized_factor q hq] at this
  rwa [eq_of_monic_of_associated π.2.1 hqm hassoc]

theorem valF_v_eq_zero (π : Prim F) (f : (RatFunc F)ˣ) (h1 : ¬ π.1 ∣ (f : RatFunc F).num)
    (h2 : ¬ π.1 ∣ (f : RatFunc F).denom) : (valF π).v f = 0 := by
  show (finVal π.1).vp _ - (finVal π.1).vp _ = 0
  rw [(finVal_of_not_dvd π.1 h1).1, (finVal_of_not_dvd π.1 h2).1, sub_self]

variable (p : ℕ)

/-- Only finitely many residues of a class are nonzero. -/
theorem res_finite (h1 : ∀ π : Prim F, of p (-1 : (Kap π)ˣ) = 0) (Y : MilnorK (RatFunc F) p) :
    ∃ s : Set (Prim F), s.Finite ∧ ∀ π ∉ s, res (valF π) (h1 π) Y = 0 := by
  induction Y using induction (p := p) with
  | h_int n => exact ⟨∅, Set.finite_empty, fun π _ => res_intCast _ _ n⟩
  | h_of f =>
    refine ⟨{π | π.1 ∣ (f : RatFunc F).num} ∪ {π | π.1 ∣ (f : RatFunc F).denom},
      (finite_prim_dvd _ (RatFunc.num_ne_zero f.ne_zero)).union
        (finite_prim_dvd _ (RatFunc.denom_ne_zero _)), fun π hπ => ?_⟩
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hπ
    rw [res_of, valF_v_eq_zero π f hπ.1 hπ.2, zero_smul]
  | h_add x y hx hy =>
    obtain ⟨s, hs, hs'⟩ := hx
    obtain ⟨t, ht, ht'⟩ := hy
    refine ⟨s ∪ t, hs.union ht, fun π hπ => ?_⟩
    simp only [Set.mem_union, not_or] at hπ
    rw [res_add, hs' π hπ.1, ht' π hπ.2, add_zero]
  | h_mul x y hx hy =>
    obtain ⟨s, hs, hs'⟩ := hx
    obtain ⟨t, ht, ht'⟩ := hy
    refine ⟨s ∪ t, hs.union ht, fun π hπ => ?_⟩
    simp only [Set.mem_union, not_or] at hπ
    rw [res_mul_of_res_eq_zero _ _ _ _ (ht' π hπ.2), hs' π hπ.1, zero_mul]

theorem res_hasFiniteSupport (h1 : ∀ π : Prim F, of p (-1 : (Kap π)ˣ) = 0)
    {M : Type*} [AddCommGroup M] (N : ∀ π : Prim F, MilnorK (Kap π) p →+ M)
    (Y : MilnorK (RatFunc F) p) :
    Function.HasFiniteSupport (fun π => N π (res (valF π) (h1 π) Y)) := by
  obtain ⟨s, hs, hs'⟩ := res_finite p h1 Y
  refine Set.Finite.subset hs ?_
  intro π hπ
  by_contra hn
  exact hπ (by simp [hs' π hn])

end Places

end OMA.NormRel


/- Milnor's degree filtration on `K_*(F(t))/p` and its generation lemma. -/

namespace OMA.NormRel

open MilnorK Polynomial

section Filt

variable {F : Type*} [Field F] (p : ℕ)

/-- Classes of nonzero polynomials of degree at most `d`. -/
noncomputable def gens (d : ℕ) : Set (MilnorK (RatFunc F) p) :=
  {x | ∃ (P : F[X]) (hP : P ≠ 0), P.natDegree ≤ d ∧ x = of p (uP P hP)}

/-- The subring generated by classes of polynomials of degree at most `d`. -/
noncomputable def S (d : ℕ) : Subring (MilnorK (RatFunc F) p) := Subring.closure (gens p d)

theorem of_mem_S {d : ℕ} (P : F[X]) (hP : P ≠ 0) (h : P.natDegree ≤ d) :
    of p (uP P hP) ∈ S p d :=
  Subring.subset_closure ⟨P, hP, h, rfl⟩

theorem S_mono {d e : ℕ} (h : d ≤ e) : S (F := F) p d ≤ S p e :=
  Subring.closure_mono (fun _ ⟨P, hP, hd, hx⟩ => ⟨P, hP, hd.trans h, hx⟩)

/-- Constants. -/
noncomputable def bK (b : Fˣ) : (RatFunc F)ˣ := uP (C (b : F)) (C_ne_zero.mpr b.ne_zero)

theorem bK_mem (d : ℕ) (b : Fˣ) : of p (bK b) ∈ S p d :=
  of_mem_S p _ _ (by simp)

/-- Classes of `S d` commute with a class of degree one, up to an element of `S d`. -/
theorem S_comm (d : ℕ) (c : (RatFunc F)ˣ) {z : MilnorK (RatFunc F) p} (hz : z ∈ S p d) :
    ∃ z' ∈ S p d, z * of p c = of p c * z' := by
  induction hz using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨P, hP, _, rfl⟩ := hx
    refine ⟨-of p (uP P hP), neg_mem (Subring.subset_closure ⟨P, hP, by assumption, rfl⟩), ?_⟩
    rw [of_comm, mul_neg']
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | one => exact ⟨1, one_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx', ex⟩ := hx
    obtain ⟨y', hy', ey⟩ := hy
    exact ⟨x' + y', add_mem hx' hy', by rw [add_mul, ex, ey, mul_add]⟩
  | neg x _ hx =>
    obtain ⟨x', hx', ex⟩ := hx
    exact ⟨-x', neg_mem hx', by rw [neg_mul', ex, mul_neg']⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x', hx', ex⟩ := hx
    obtain ⟨y', hy', ey⟩ := hy
    exact ⟨x' * y', mul_mem hx' hy', by rw [mul_assoc, ey, ← mul_assoc, ex, mul_assoc]⟩

theorem not_dvd_of_natDegree_lt (π : Prim F) {P : F[X]} (hP : P ≠ 0)
    (h : P.natDegree < π.1.natDegree) : ¬ π.1 ∣ P := by
  intro hd
  exact absurd (natDegree_le_of_dvd hd hP) (by omega)

/-- Classes in `S d` have no residue at primes of degree `> d`. -/
theorem res_S_eq_zero (h1 : ∀ π : Prim F, of p (-1 : (Kap π)ˣ) = 0) (d : ℕ) (π : Prim F)
    (hπ : d < π.1.natDegree) {z : MilnorK (RatFunc F) p} (hz : z ∈ S p d) :
    res (valF π) (h1 π) z = 0 := by
  induction hz using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨P, hP, hd, rfl⟩ := hx
    rw [res_of, (valF_uP_of_not_dvd π hP (not_dvd_of_natDegree_lt π hP (by omega))).1,
      zero_smul]
  | zero => simpa using res_intCast (valF π) (h1 π) 0
  | one => exact res_one _ _
  | add x y _ _ hx hy => rw [res_add, hx, hy, add_zero]
  | neg x _ hx => rw [res_neg, hx, neg_zero]
  | mul x y _ _ hx hy => rw [res_mul_of_res_eq_zero _ _ _ _ hy, hx, zero_mul]

/-- `{b}{a} = {b}{c} - {a}{c}` when `a + c = b`. -/
theorem key_rel {K : Type*} [Field K] (h1 : of p (-1 : Kˣ) = 0) (a b c : Kˣ)
    (h : (a : K) + c = b) : of p b * of p a = of p b * of p c - of p a * of p c := by
  have hst : of p (a * b⁻¹) * of p (c * b⁻¹) = 0 := by
    apply of_mul_of_eq_zero
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    rw [← add_mul, h, mul_inv_cancel₀ b.ne_zero]
  rw [of_mul, of_mul, of_inv, add_mul, mul_add, mul_add, neg_mul', mul_neg', neg_mul', mul_neg',
    neg_neg, of_mul_self p h1 b, add_zero] at hst
  rw [of_comm p b a]
  have : of p a * of p b = of p a * of p c - of p b * of p c := by
    rw [← sub_eq_zero, ← neg_eq_zero, ← hst]; abel
  rw [this]; abel

/-- The generators of the next filtration step modulo `S d`. -/
noncomputable def Tset (d : ℕ) : Set (MilnorK (RatFunc F) p) :=
  {x | ∃ π : Prim F, π.1.natDegree = d + 1 ∧ ∃ z ∈ S p d, x = of p (uP π.1 π.2.2.ne_zero) * z} ∪
    ((S (F := F) p d : Subring (MilnorK (RatFunc F) p)) : Set (MilnorK (RatFunc F) p))

/-- `S d` plus the span of `{π} S d` for primes `π` of degree `d + 1`. -/
noncomputable def T (d : ℕ) : AddSubgroup (MilnorK (RatFunc F) p) := AddSubgroup.closure (Tset p d)

theorem S_le_T (d : ℕ) {x : MilnorK (RatFunc F) p} (hx : x ∈ S p d) : x ∈ T p d :=
  AddSubgroup.subset_closure (Or.inr hx)

theorem piS_mem_T (d : ℕ) (π : Prim F) (hπ : π.1.natDegree = d + 1) {z : MilnorK (RatFunc F) p}
    (hz : z ∈ S p d) : of p (uP π.1 π.2.2.ne_zero) * z ∈ T p d :=
  AddSubgroup.subset_closure (Or.inl ⟨π, hπ, z, hz, rfl⟩)

/-- A polynomial of degree `≤ d + 1` is either a product of lower degree ones, or a constant
times a monic irreducible of degree `d + 1`. -/
theorem gen_cases (d : ℕ) (Q : F[X]) (hQ : Q ≠ 0) (hdeg : Q.natDegree ≤ d + 1) :
    of p (uP Q hQ) ∈ S p d ∨ ∃ (c : (RatFunc F)ˣ) (π : Prim F), of p c ∈ S p d ∧
      π.1.natDegree = d + 1 ∧ of p (uP Q hQ) = of p c + of p (uP π.1 π.2.2.ne_zero) := by
  by_cases hd : Q.natDegree ≤ d
  · exact Or.inl (of_mem_S p Q hQ hd)
  have hd' : Q.natDegree = d + 1 := by omega
  by_cases hirr : Irreducible Q
  · right
    have hlc : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ
    set π0 := Q * C Q.leadingCoeff⁻¹ with hπ0
    have hmon : π0.Monic := monic_mul_leadingCoeff_inv hQ
    have hirr' : Irreducible π0 :=
      (irreducible_mul_isUnit (isUnit_C.mpr (inv_ne_zero hlc).isUnit)).mpr hirr
    let π : Prim F := ⟨π0, hmon, hirr'⟩
    have hdegπ : π0.natDegree = d + 1 := by
      rw [hπ0, natDegree_mul_C (inv_ne_zero hlc), hd']
    have hQe : Q = C Q.leadingCoeff * π0 := by
      rw [hπ0, mul_comm Q, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc, C_1, one_mul]
    refine ⟨uP (C Q.leadingCoeff) (C_ne_zero.mpr hlc), π, of_mem_S p _ _ (by simp), hdegπ, ?_⟩
    rw [← of_mul, ← uP_mul]
    exact congrArg (of p) (uP_congr hQe _ _)
  · left
    have hnu : ¬ IsUnit Q := by
      intro hu
      have := natDegree_eq_zero_of_isUnit hu
      omega
    have : ∃ a b, Q = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
      by_contra hcon
      push Not at hcon
      exact hirr ⟨hnu, fun a b hab => by
        by_contra h'; push Not at h'; exact h'.2 (hcon a b hab h'.1)⟩
    obtain ⟨a, b, hab, ha, hb⟩ := this
    have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hQ)
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hQ)
    have hda : 0 < a.natDegree := by
      by_contra h0; push Not at h0
      exact ha (isUnit_iff_degree_eq_zero.mpr
        (by rw [degree_eq_natDegree ha0]; exact_mod_cast Nat.le_zero.mp h0))
    have hdb : 0 < b.natDegree := by
      by_contra h0; push Not at h0
      exact hb (isUnit_iff_degree_eq_zero.mpr
        (by rw [degree_eq_natDegree hb0]; exact_mod_cast Nat.le_zero.mp h0))
    have hsum : a.natDegree + b.natDegree = d + 1 := by
      rw [← hd', hab, natDegree_mul ha0 hb0]
    rw [show uP Q hQ = uP a ha0 * uP b hb0 from by rw [← uP_mul]; exact uP_congr hab _ _,
      of_mul]
    exact add_mem (of_mem_S p a ha0 (by omega)) (of_mem_S p b hb0 (by omega))

theorem sub_prim (d : ℕ) (π π' : Prim F) (hπ : π.1.natDegree = d + 1)
    (hπ' : π'.1.natDegree = d + 1) (hne : π' ≠ π) :
    π'.1 - π.1 ≠ 0 ∧ (π'.1 - π.1).natDegree ≤ d := by
  have h0 : π'.1 - π.1 ≠ 0 := by
    intro h; apply hne; exact Subtype.ext (sub_eq_zero.mp h)
  refine ⟨h0, ?_⟩
  have hπ'0 : π'.1 ≠ 0 := π'.2.2.ne_zero
  have hlt := degree_sub_lt_left (p := π'.1) (q := π.1)
    (by rw [degree_eq_natDegree hπ'0, degree_eq_natDegree π.2.2.ne_zero, hπ, hπ'])
    hπ'0 (by rw [π'.2.1.leadingCoeff, π.2.1.leadingCoeff])
  have := natDegree_lt_natDegree h0 hlt
  omega

theorem T_mul_gen (h1 : of p (-1 : (RatFunc F)ˣ) = 0) (d : ℕ) (Q : F[X]) (hQ : Q ≠ 0)
    (hdeg : Q.natDegree ≤ d + 1) {y : MilnorK (RatFunc F) p} (hy : y ∈ T p d) :
    of p (uP Q hQ) * y ∈ T p d := by
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    rcases hy with ⟨π, hπ, z, hz, rfl⟩ | hy
    · rcases gen_cases p d Q hQ hdeg with hS | ⟨c, π', hc, hπ', e⟩
      · rw [← mul_assoc, of_comm, neg_mul', mul_assoc]
        exact neg_mem (piS_mem_T p d π hπ (mul_mem hS hz))
      · rw [e, add_mul, ← mul_assoc, of_comm p c, neg_mul', mul_assoc]
        refine add_mem (neg_mem (piS_mem_T p d π hπ (mul_mem hc hz))) ?_
        by_cases hne : π' = π
        · subst hne
          rw [← mul_assoc, of_mul_self p h1, zero_mul]
          exact zero_mem _
        · obtain ⟨hr0, hrd⟩ := sub_prim d π π' hπ hπ' hne
          have kr := key_rel p h1 (uP π.1 π.2.2.ne_zero) (uP π'.1 π'.2.2.ne_zero)
            (uP (π'.1 - π.1) hr0) (by simp [uP_val])
          rw [← mul_assoc, kr, sub_mul, mul_assoc, mul_assoc]
          exact sub_mem (piS_mem_T p d π' hπ' (mul_mem (of_mem_S p _ _ hrd) hz))
            (piS_mem_T p d π hπ (mul_mem (of_mem_S p _ _ hrd) hz))
    · rcases gen_cases p d Q hQ hdeg with hS | ⟨c, π', hc, hπ', e⟩
      · exact S_le_T p d (mul_mem hS hy)
      · rw [e, add_mul]
        exact add_mem (S_le_T p d (mul_mem hc hy)) (piS_mem_T p d π' hπ' hy)
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | neg x _ hx => rw [mul_neg']; exact neg_mem hx

/-- Milnor's generation lemma: `S (d + 1) ⊆ S d + Σ {π} S d`. -/
theorem S_succ_le_T (h1 : of p (-1 : (RatFunc F)ˣ) = 0) (d : ℕ) {x : MilnorK (RatFunc F) p}
    (hx : x ∈ S p (d + 1)) : x ∈ T p d := by
  rw [S, Subring.mem_closure_iff] at hx
  refine (AddSubgroup.closure_le (T p d)).mpr ?_ hx
  intro y hy
  induction hy using Submonoid.closure_induction_left with
  | one => exact S_le_T p d (one_mem _)
  | mul_left x hx y _ hy =>
    obtain ⟨Q, hQ, hdeg, rfl⟩ := hx
    exact T_mul_gen p h1 d Q hQ hdeg hy

end Filt

end OMA.NormRel


/- The transfer for one prime, from a functional vanishing on the lower filtration step. -/

namespace OMA.NormRel

open MilnorK Polynomial

section Lift

variable {F : Type*} [Field F]

theorem prim_natDegree_pos (π : Prim F) : 0 < π.1.natDegree :=
  natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible π.2.2)

theorem prim_ne_one (π : Prim F) : π.1 ≠ 1 := fun h => π.2.2.not_isUnit (h ▸ isUnit_one)

/-- The canonical lift of a residue class: its representative of degree `< deg π`. -/
noncomputable def liftP (π : Prim F) (u : Kap π) : F[X] := AdjoinRoot.modByMonicHom π.2.1 u

theorem mk_liftP (π : Prim F) (u : Kap π) : AdjoinRoot.mk π.1 (liftP π u) = u :=
  AdjoinRoot.mk_leftInverse π.2.1 u

theorem liftP_add (π : Prim F) (u v : Kap π) : liftP π (u + v) = liftP π u + liftP π v :=
  map_add _ u v

theorem liftP_mk (π : Prim F) (P : F[X]) : liftP π (AdjoinRoot.mk π.1 P) = P %ₘ π.1 :=
  AdjoinRoot.modByMonicHom_mk π.2.1 P

theorem natDegree_liftP_lt (π : Prim F) (u : Kap π) :
    (liftP π u).natDegree < π.1.natDegree := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective u
  rw [liftP_mk]; exact natDegree_modByMonic_lt P π.2.1 (prim_ne_one π)

theorem liftP_eq (π : Prim F) {P : F[X]} (hP : P.natDegree < π.1.natDegree) :
    liftP π (AdjoinRoot.mk π.1 P) = P := by
  rw [liftP_mk, modByMonic_eq_self_iff π.2.1]
  exact degree_lt_degree hP

theorem liftP_one (π : Prim F) : liftP π 1 = 1 := by
  have := liftP_eq π (P := 1) (by rw [natDegree_one]; exact prim_natDegree_pos π)
  rwa [map_one] at this

theorem liftP_ne_zero (π : Prim F) (u : (Kap π)ˣ) : liftP π (u : Kap π) ≠ 0 := by
  intro h; apply u.ne_zero; rw [← mk_liftP π u, h, map_zero]

/-- The image of a constant in a residue field. -/
noncomputable def bbar (π : Prim F) (b : Fˣ) : (Kap π)ˣ :=
  Units.map (algebraMap F (Kap π)).toMonoidHom b

theorem bbar_val (π : Prim F) (b : Fˣ) :
    ((bbar π b : (Kap π)ˣ) : Kap π) = AdjoinRoot.mk π.1 (C (b : F)) := by
  simp [bbar, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]

theorem valF_bK (π : Prim F) (b : Fˣ) : (valF π).v (bK b) = 0 ∧ (valF π).r (bK b) = bbar π b := by
  have hd : ¬ π.1 ∣ C (b : F) := not_dvd_of_natDegree_lt π (C_ne_zero.mpr b.ne_zero)
    (by rw [natDegree_C]; exact prim_natDegree_pos π)
  obtain ⟨h1, h2⟩ := valF_uP_of_not_dvd π (C_ne_zero.mpr b.ne_zero) hd
  exact ⟨h1, Units.ext (by rw [bbar_val]; exact h2)⟩

theorem valI_bK (b : Fˣ) : (valI (F := F)).v (bK b) = 0 ∧ (valI (F := F)).r (bK b) = b := by
  obtain ⟨h1, h2⟩ := valI_uP (C (b : F)) (C_ne_zero.mpr b.ne_zero)
  exact ⟨by rw [show bK b = uP (C (b : F)) (C_ne_zero.mpr b.ne_zero) from rfl, h1]; simp,
    Units.ext (by rw [show bK b = uP (C (b : F)) (C_ne_zero.mpr b.ne_zero) from rfl, h2]; simp)⟩

end Lift

section TC

variable {F : Type*} [Field F] (p : ℕ)

/-- The class of the canonical lift of a unit of a residue field. -/
noncomputable def ell (π : Prim F) (u : (Kap π)ˣ) : MilnorK (RatFunc F) p :=
  of p (uP (liftP π u) (liftP_ne_zero π u))

theorem ell_mem (π : Prim F) (d : ℕ) (hπ : π.1.natDegree = d + 1) (u : (Kap π)ˣ) :
    ell p π u ∈ S p d :=
  of_mem_S p _ _ (by have := natDegree_liftP_lt π u; omega)

theorem ell_st (π : Prim F) (u v : (Kap π)ˣ) (h : (u : Kap π) + v = 1) :
    ell p π u * ell p π v = 0 := by
  apply of_mul_of_eq_zero
  have : liftP π u + liftP π v = 1 := by rw [← liftP_add, h, liftP_one]
  simp only [uP_val, ← map_add, this, map_one]

theorem ell_bbar (π : Prim F) (b : Fˣ) : ell p π (bbar π b) = of p (bK b) := by
  have : liftP π (bbar π b : Kap π) = C (b : F) := by
    rw [bbar_val, liftP_eq π (by rw [natDegree_C]; exact prim_natDegree_pos π)]
  exact congrArg (of p) (uP_congr this _ _)

theorem ell_mk (π : Prim F) (u : (Kap π)ˣ) {P : F[X]} (hP : P ≠ 0)
    (hd : P.natDegree < π.1.natDegree) (hu : (u : Kap π) = AdjoinRoot.mk π.1 P) :
    ell p π u = of p (uP P hP) := by
  have : liftP π (u : Kap π) = P := by rw [hu, liftP_eq π hd]
  exact congrArg (of p) (uP_congr this _ _)

/-- The defect of multiplicativity of lifts, polynomial form. -/
theorem defect_mem (π : Prim F) (d : ℕ) (hπ : π.1.natDegree = d + 1) (A B Cc s : F[X])
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hC0 : Cc ≠ 0) (hAd : A.natDegree ≤ d) (hBd : B.natDegree ≤ d)
    (hCd : Cc.natDegree ≤ d) (hsd : s.natDegree ≤ d) (hid : Cc + π.1 * s = A * B) :
    of p (uP π.1 π.2.2.ne_zero) * of p (uP A hA0 * uP B hB0 * (uP Cc hC0)⁻¹) ∈ S p d := by
  have hcS : of p (uP A hA0 * uP B hB0 * (uP Cc hC0)⁻¹) ∈ S p d := by
    rw [of_mul, of_mul, of_inv]
    exact add_mem (add_mem (of_mem_S p A hA0 hAd) (of_mem_S p B hB0 hBd))
      (neg_mem (of_mem_S p Cc hC0 hCd))
  by_cases hs0 : s = 0
  · rw [hs0, mul_zero, add_zero] at hid
    have hc1 : uP A hA0 * uP B hB0 * (uP Cc hC0)⁻¹ = 1 := by
      rw [← uP_mul, uP_congr hid.symm (mul_ne_zero hA0 hB0) hC0, mul_inv_cancel]
    rw [hc1, of_one, mul_zero]; exact zero_mem _
  have hπ0 : π.1 ≠ 0 := π.2.2.ne_zero
  have hst : of p (uP A hA0 * uP B hB0 * (uP Cc hC0)⁻¹)⁻¹ *
      of p (uP s hs0 * uP π.1 hπ0 * (uP A hA0 * uP B hB0)⁻¹) = 0 := by
    apply of_mul_of_eq_zero
    have hid' := congrArg (algebraMap F[X] (RatFunc F)) hid
    rw [map_add, map_mul, map_mul] at hid'
    simp only [mul_inv_rev, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val, uP_val]
    have ha : algebraMap F[X] (RatFunc F) A ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr hA0
    have hb : algebraMap F[X] (RatFunc F) B ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr hB0
    field_simp
    linear_combination hid'
  set c := uP A hA0 * uP B hB0 * (uP Cc hC0)⁻¹ with hc
  rw [of_mul, of_mul, mul_add, mul_add] at hst
  have hkey : of p c⁻¹ * of p (uP π.1 hπ0) =
      -(of p c⁻¹ * of p (uP s hs0) + of p c⁻¹ * of p (uP A hA0 * uP B hB0)⁻¹) := by
    rw [eq_neg_iff_add_eq_zero, ← hst]; abel
  have hcinv : of p c⁻¹ ∈ S p d := by rw [of_inv]; exact neg_mem hcS
  have hABinv : of p (uP A hA0 * uP B hB0)⁻¹ ∈ S p d := by
    rw [of_inv, of_mul]
    exact neg_mem (add_mem (of_mem_S p A hA0 hAd) (of_mem_S p B hB0 hBd))
  have e : of p (uP π.1 π.2.2.ne_zero) * of p c = of p c⁻¹ * of p (uP π.1 hπ0) := by
    rw [of_comm p (uP π.1 _) c, of_inv, neg_mul']
  rw [e, hkey]
  exact neg_mem (add_mem (mul_mem hcinv (of_mem_S p s hs0 hsd)) (mul_mem hcinv hABinv))

theorem liftP_mul (π : Prim F) (u v : Kap π) :
    liftP π (u * v) = (liftP π u * liftP π v) %ₘ π.1 := by
  rw [← liftP_mk, map_mul, mk_liftP, mk_liftP]

/-- The defect of multiplicativity of the lift is harmless. -/
theorem ell_mul (π : Prim F) (d : ℕ) (hπ : π.1.natDegree = d + 1) (u v : (Kap π)ˣ) :
    ∃ c : (RatFunc F)ˣ, of p c ∈ S p d ∧ of p (uP π.1 π.2.2.ne_zero) * of p c ∈ S p d ∧
      ell p π u + ell p π v = ell p π (u * v) + of p c := by
  have hAd : (liftP π (u : Kap π)).natDegree ≤ d := by
    have := natDegree_liftP_lt π (u : Kap π); omega
  have hBd : (liftP π (v : Kap π)).natDegree ≤ d := by
    have := natDegree_liftP_lt π (v : Kap π); omega
  have hCd : (liftP π ((u * v : (Kap π)ˣ) : Kap π)).natDegree ≤ d := by
    have := natDegree_liftP_lt π ((u * v : (Kap π)ˣ) : Kap π); omega
  have hid : liftP π ((u * v : (Kap π)ˣ) : Kap π) +
      π.1 * ((liftP π (u : Kap π) * liftP π (v : Kap π)) /ₘ π.1) =
      liftP π (u : Kap π) * liftP π (v : Kap π) := by
    rw [Units.val_mul, liftP_mul]; exact modByMonic_add_div _ _
  have hsd : ((liftP π (u : Kap π) * liftP π (v : Kap π)) /ₘ π.1).natDegree ≤ d := by
    rw [natDegree_divByMonic _ π.2.1, natDegree_mul (liftP_ne_zero π u) (liftP_ne_zero π v), hπ]
    omega
  refine ⟨uP _ (liftP_ne_zero π u) * uP _ (liftP_ne_zero π v) * (uP _ (liftP_ne_zero π (u * v)))⁻¹,
    ?_, defect_mem p π d hπ _ _ _ _ _ _ _ hAd hBd hCd hsd hid, ?_⟩
  · rw [of_mul, of_mul, of_inv]
    exact add_mem (add_mem (ell_mem p π d hπ u) (ell_mem p π d hπ v))
      (neg_mem (ell_mem p π d hπ (u * v)))
  · rw [of_mul, of_mul, of_inv]
    show ell p π u + ell p π v = ell p π (u * v) + (ell p π u + ell p π v + -ell p π (u * v))
    abel

end TC

end OMA.NormRel


/- The transfer for one prime (continued). -/

namespace OMA.NormRel

open MilnorK Polynomial

section TC

variable {F : Type*} [Field F] (p : ℕ)

variable (π : Prim F) (d : ℕ)

/-- Functionals on `S d` adapted to `π`. -/
noncomputable def Gsub : AddSubgroup (↥(S (F := F) p d) →+ MilnorK F p) where
  carrier := {φ | (∀ (c : (RatFunc F)ˣ) (hc : of p c ∈ S p d),
      of p (uP π.1 π.2.2.ne_zero) * of p c ∈ S p d → ∀ z : S p d, φ (z * ⟨of p c, hc⟩) = 0) ∧
      (∀ (b : Fˣ) (z : S p d), φ (⟨of p (bK b), bK_mem p d b⟩ * z) = of p b * φ z)}
  add_mem' := by
    rintro φ ψ ⟨hφ1, hφ2⟩ ⟨hψ1, hψ2⟩
    refine ⟨fun c hc hπc z => ?_, fun b z => ?_⟩
    · rw [AddMonoidHom.add_apply, hφ1 c hc hπc z, hψ1 c hc hπc z, add_zero]
    · rw [AddMonoidHom.add_apply, AddMonoidHom.add_apply, hφ2, hψ2, mul_add]
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun _ _ => by simp⟩
  neg_mem' := by
    rintro φ ⟨hφ1, hφ2⟩
    refine ⟨fun c hc hπc z => ?_, fun b z => ?_⟩
    · rw [AddMonoidHom.neg_apply, hφ1 c hc hπc z, neg_zero]
    · rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, hφ2, mul_neg']

variable {d}

/-- The action of a unit of `κ(π)` on adapted functionals: precompose with right
multiplication by the lift. -/
noncomputable def actG (hπ : π.1.natDegree = d + 1) (u : (Kap π)ˣ) :
    AddMonoid.End (Gsub p π d) where
  toFun φ := ⟨φ.1.comp (AddMonoidHom.mulRight ⟨ell p π u, ell_mem p π d hπ u⟩), by
    obtain ⟨h1, h2⟩ := φ.2
    refine ⟨fun c hc hπc z => ?_, fun b z => ?_⟩
    · show φ.1 (z * ⟨of p c, hc⟩ * ⟨ell p π u, ell_mem p π d hπ u⟩) = 0
      have e : z * ⟨of p c, hc⟩ * ⟨ell p π u, ell_mem p π d hπ u⟩ =
          -(z * ⟨ell p π u, ell_mem p π d hπ u⟩ * ⟨of p c, hc⟩) := by
        apply Subtype.ext
        show (z : MilnorK (RatFunc F) p) * of p c * ell p π u =
          -((z : MilnorK (RatFunc F) p) * ell p π u * of p c)
        rw [mul_assoc, mul_assoc, ell, of_comm p c, mul_neg']
      rw [e, map_neg, h1 c hc hπc, neg_zero]
    · show φ.1 (⟨of p (bK b), bK_mem p d b⟩ * z * ⟨ell p π u, ell_mem p π d hπ u⟩) =
        of p b * φ.1 (z * ⟨ell p π u, ell_mem p π d hπ u⟩)
      rw [mul_assoc, h2]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem actG_apply (hπ : π.1.natDegree = d + 1) (u : (Kap π)ˣ) (φ : Gsub p π d)
    (z : S p d) : (actG p π hπ u φ).1 z = φ.1 (z * ⟨ell p π u, ell_mem p π d hπ u⟩) := rfl

theorem actG_mul (hπ : π.1.natDegree = d + 1) (u v : (Kap π)ˣ) :
    actG p π hπ (u * v) = actG p π hπ u + actG p π hπ v := by
  obtain ⟨c, hc, hπc, e⟩ := ell_mul p π d hπ u v
  ext φ z
  show φ.1 (z * ⟨ell p π (u * v), _⟩) =
    φ.1 (z * ⟨ell p π u, _⟩) + φ.1 (z * ⟨ell p π v, _⟩)
  have e' : (⟨ell p π u, ell_mem p π d hπ u⟩ : S p d) + ⟨ell p π v, ell_mem p π d hπ v⟩ =
      ⟨ell p π (u * v), ell_mem p π d hπ (u * v)⟩ + ⟨of p c, hc⟩ := Subtype.ext e
  rw [← map_add, ← mul_add, e', mul_add, map_add, φ.2.1 c hc hπc z, add_zero]

/-- The generator map into endomorphisms of the adapted functionals. -/
noncomputable def genG (hπ : π.1.natDegree = d + 1) :
    Additive (Kap π)ˣ →+ AddMonoid.End (Gsub p π d) :=
  AddMonoidHom.mk' (fun f => actG p π hπ f.toMul) (fun _ _ => actG_mul p π hπ _ _)

theorem genG_st (hπ : π.1.natDegree = d + 1) (u v : (Kap π)ˣ) (h : (u : Kap π) + v = 1) :
    genG p π hπ (Additive.ofMul u) * genG p π hπ (Additive.ofMul v) = 0 := by
  ext φ z
  show φ.1 (z * ⟨ell p π u, _⟩ * ⟨ell p π v, _⟩) = 0
  have e : z * ⟨ell p π u, ell_mem p π d hπ u⟩ * ⟨ell p π v, ell_mem p π d hπ v⟩ = 0 := by
    apply Subtype.ext
    show (z : MilnorK (RatFunc F) p) * ell p π u * ell p π v = 0
    rw [mul_assoc, ell_st p π u v h, mul_zero]
  rw [e, map_zero]

theorem genG_nat : ((p : AddMonoid.End (Gsub p π d))) = 0 := by
  ext φ z
  show p • φ.1 z = 0
  exact nsmul_p p _

/-- The ring map `K_*(κ(π))/p → End(G)`. -/
noncomputable def HG (hπ : π.1.natDegree = d + 1) : MilnorK (Kap π) p →+* AddMonoid.End (Gsub p π d) :=
  liftK (R := AddMonoid.End (Gsub p π d)) p (genG p π hπ) (genG_st p π hπ) (genG_nat p π)

theorem HG_of (hπ : π.1.natDegree = d + 1) (u : (Kap π)ˣ) :
    HG p π hπ (of p u) = actG p π hπ u := by
  rw [HG, liftK_of]; rfl

theorem HG_add_apply (hπ : π.1.natDegree = d + 1) (x y : MilnorK (Kap π) p) (ψ : Gsub p π d)
    (w : S p d) : ((HG p π hπ (x + y)) ψ).1 w = ((HG p π hπ x) ψ).1 w + ((HG p π hπ y) ψ).1 w := by
  rw [map_add]; rfl

theorem HG_neg_apply (hπ : π.1.natDegree = d + 1) (x : MilnorK (Kap π) p) (ψ : Gsub p π d)
    (w : S p d) : ((HG p π hπ (-x)) ψ).1 w = -((HG p π hπ x) ψ).1 w := by
  rw [map_neg]; rfl

theorem HG_mul_apply (hπ : π.1.natDegree = d + 1) (x y : MilnorK (Kap π) p) (ψ : Gsub p π d)
    (w : S p d) : ((HG p π hπ (x * y)) ψ).1 w = ((HG p π hπ x) ((HG p π hπ y) ψ)).1 w := by
  rw [map_mul]; rfl

theorem HG_one_apply (hπ : π.1.natDegree = d + 1) (ψ : Gsub p π d) (w : S p d) :
    ((HG p π hπ 1) ψ).1 w = ψ.1 w := by
  rw [map_one]; rfl

theorem HG_zero_apply (hπ : π.1.natDegree = d + 1) (ψ : Gsub p π d) (w : S p d) :
    ((HG p π hπ 0) ψ).1 w = 0 := by
  rw [map_zero]; rfl

variable (Φ : MilnorK (RatFunc F) p →+ MilnorK F p) (hΦ0 : ∀ Y ∈ S p d, Φ Y = 0)
  (hΦb : ∀ (b : Fˣ) Y, Φ (of p (bK b) * Y) = -(of p b * Φ Y))

/-- The functional `z ↦ Φ({π} z)`. -/
noncomputable def phi0 : Gsub p π d :=
  ⟨Φ.comp ((AddMonoidHom.mulLeft (of p (uP π.1 π.2.2.ne_zero))).comp
      (S p d).subtype.toAddMonoidHom), by
    refine ⟨fun c hc hπc z => ?_, fun b z => ?_⟩
    · show Φ (of p (uP π.1 π.2.2.ne_zero) * ((z : MilnorK (RatFunc F) p) * of p c)) = 0
      obtain ⟨z', hz', e⟩ := S_comm p d c z.2
      rw [e, ← mul_assoc]
      exact hΦ0 _ (mul_mem hπc hz')
    · show Φ (of p (uP π.1 π.2.2.ne_zero) * (of p (bK b) * (z : MilnorK (RatFunc F) p))) =
        of p b * Φ (of p (uP π.1 π.2.2.ne_zero) * (z : MilnorK (RatFunc F) p))
      rw [← mul_assoc, of_comm p (uP π.1 _) (bK b), neg_mul', mul_assoc, map_neg, hΦb, neg_neg]⟩

theorem phi0_apply (z : S p d) : (phi0 p π Φ hΦ0 hΦb).1 z =
    Φ (of p (uP π.1 π.2.2.ne_zero) * (z : MilnorK (RatFunc F) p)) := rfl

/-- The transfer attached to `Φ`. -/
noncomputable def trOf (hπ : π.1.natDegree = d + 1) : MilnorK (Kap π) p →+ MilnorK F p :=
  AddMonoidHom.mk' (fun x => ((HG p π hπ x) (phi0 p π Φ hΦ0 hΦb)).1 1)
    (fun x y => by rw [map_add]; rfl)

theorem trOf_apply (hπ : π.1.natDegree = d + 1) (x : MilnorK (Kap π) p) :
    trOf p π Φ hΦ0 hΦb hπ x = ((HG p π hπ x) (phi0 p π Φ hΦ0 hΦb)).1 1 := rfl

theorem trOf_one (hπ : π.1.natDegree = d + 1) :
    trOf p π Φ hΦ0 hΦb hπ 1 = Φ (of p (uP π.1 π.2.2.ne_zero)) := by
  rw [trOf_apply, (HG p π hπ).map_one]
  show Φ (of p (uP π.1 π.2.2.ne_zero) * 1) = _
  rw [mul_one]

theorem trOf_of (hπ : π.1.natDegree = d + 1) (u : (Kap π)ˣ) :
    trOf p π Φ hΦ0 hΦb hπ (of p u) = Φ (of p (uP π.1 π.2.2.ne_zero) * ell p π u) := by
  rw [trOf_apply, HG_of, actG_apply, phi0_apply]
  congr 2
  show (1 : MilnorK (RatFunc F) p) * ell p π u = ell p π u
  rw [one_mul]

set_option maxHeartbeats 1000000 in
theorem trOf_bbar (hπ : π.1.natDegree = d + 1) (b : Fˣ) (x : MilnorK (Kap π) p) :
    trOf p π Φ hΦ0 hΦb hπ (of p (bbar π b) * x) = of p b * trOf p π Φ hΦ0 hΦb hπ x := by
  have e : (1 : S p d) * ⟨ell p π (bbar π b), ell_mem p π d hπ (bbar π b)⟩ =
      ⟨of p (bK b), bK_mem p d b⟩ * 1 := by
    apply Subtype.ext
    show (1 : MilnorK (RatFunc F) p) * ell p π (bbar π b) = of p (bK b) * 1
    rw [one_mul, mul_one, ell_bbar]
  rw [trOf_apply, trOf_apply, HG_mul_apply, HG_of, actG_apply, e]
  exact (HG p π hπ x (phi0 p π Φ hΦ0 hΦb)).2.2 b 1

variable (h1 : ∀ π : Prim F, of p (-1 : (Kap π)ˣ) = 0)

set_option maxHeartbeats 1000000 in
theorem HG_spec (hπ : π.1.natDegree = d + 1) {z : MilnorK (RatFunc F) p} (hz : z ∈ S p d)
    (ψ : Gsub p π d) (w : S p d) :
    ((HG p π hπ (spec (valF π) (h1 π) z)) ψ).1 w = ψ.1 (w * ⟨z, hz⟩) := by
  induction hz using Subring.closure_induction generalizing ψ w with
  | mem x hx =>
    obtain ⟨P, hP, hd, rfl⟩ := hx
    rw [spec_of, HG_of, actG_apply]
    have hnd : ¬ π.1 ∣ P := not_dvd_of_natDegree_lt π hP (by omega)
    have hr := (valF_uP_of_not_dvd π hP hnd).2
    have e : (⟨ell p π ((valF π).r (uP P hP)), ell_mem p π d hπ _⟩ : S p d) =
        ⟨of p (uP P hP), Subring.subset_closure ⟨P, hP, hd, rfl⟩⟩ :=
      Subtype.ext (ell_mk p π _ hP (by omega) hr)
    rw [e]
  | zero =>
    have : spec (valF π) (h1 π) (0 : MilnorK (RatFunc F) p) = 0 := by
      simpa using spec_intCast (valF π) (h1 π) 0
    rw [this, HG_zero_apply]
    have e : w * (⟨0, zero_mem _⟩ : S p d) = 0 := mul_zero w
    rw [e, map_zero]
  | one =>
    rw [spec_one, HG_one_apply]
    have e : w * (⟨1, one_mem _⟩ : S p d) = w := mul_one w
    rw [e]
  | add x y hx hy ihx ihy =>
    rw [spec_add, HG_add_apply, ihx, ihy, ← map_add]
    congr 1
    rw [← mul_add]
    rfl
  | neg x hx ihx =>
    rw [spec_neg, HG_neg_apply, ihx, ← map_neg]
    congr 1
    rw [← mul_neg]
    rfl
  | mul x y hx hy ihx ihy =>
    rw [spec_mul_of_res_eq_zero _ _ _ _ (res_S_eq_zero p h1 d π (by omega) hy), HG_mul_apply,
      ihx, ihy]
    congr 1
    rw [mul_assoc]
    rfl

theorem trOf_spec (hπ : π.1.natDegree = d + 1) {z : MilnorK (RatFunc F) p} (hz : z ∈ S p d) :
    trOf p π Φ hΦ0 hΦb hπ (spec (valF π) (h1 π) z) = Φ (of p (uP π.1 π.2.2.ne_zero) * z) := by
  rw [trOf_apply, HG_spec p π h1 hπ hz, phi0_apply]
  show Φ (of p (uP π.1 π.2.2.ne_zero) * (1 * z)) = _
  rw [one_mul]

end TC

end OMA.NormRel


/- The transfer family by induction on the degree, with Weil reciprocity, the projection
formula and compatibility with the norm in degree one. -/

namespace OMA.NormRel

open MilnorK Polynomial

section Induction

variable {F : Type*} [Field F] (p : ℕ) (h1 : ∀ π : Prim F, of p (-1 : (Kap π)ˣ) = 0)
  (hF : of p (-1 : Fˣ) = 0)

/-- Families of transfers. -/
abbrev Fam (F : Type*) [Field F] (p : ℕ) := ∀ π : Prim F, MilnorK (Kap π) p →+ MilnorK F p

/-- The residue at a finite prime. -/
noncomputable def resF (π : Prim F) (Y : MilnorK (RatFunc F) p) : MilnorK (Kap π) p :=
  res (valF π) (h1 π) Y

/-- The residue at `∞`. -/
noncomputable def resI (Y : MilnorK (RatFunc F) p) : MilnorK F p := res valI hF Y

/-- The norm on units. -/
noncomputable def normU (π : Prim F) (u : (Kap π)ˣ) : Fˣ :=
  Units.map (Algebra.norm F : Kap π →* F) u

/-- The Weil sum. -/
noncomputable def Psi (N : Fam F p) (Y : MilnorK (RatFunc F) p) : MilnorK F p :=
  resI p hF Y + ∑ᶠ π, N π (resF p h1 π Y)

def PropP (N : Fam F p) (d : ℕ) : Prop :=
  ∀ π : Prim F, π.1.natDegree ≤ d → ∀ (b : Fˣ) (x : MilnorK (Kap π) p),
    N π (of p (bbar π b) * x) = of p b * N π x

def PropC (N : Fam F p) (d : ℕ) : Prop :=
  ∀ π : Prim F, π.1.natDegree ≤ d → ∀ u : (Kap π)ˣ, N π (of p u) = of p (normU π u)

def PropW (N : Fam F p) (d : ℕ) : Prop := ∀ Y ∈ S p d, Psi p h1 hF N Y = 0

theorem prim_not_dvd (π π' : Prim F) (h : π' ≠ π) : ¬ π'.1 ∣ π.1 := by
  intro hd
  exact h (Subtype.ext (eq_of_monic_of_associated π'.2.1 π.2.1
    (π'.2.2.associated_of_dvd π.2.2 hd)))

theorem resF_add (π : Prim F) (Y Z : MilnorK (RatFunc F) p) :
    resF p h1 π (Y + Z) = resF p h1 π Y + resF p h1 π Z := res_add _ _ _ _

theorem resI_add (Y Z : MilnorK (RatFunc F) p) :
    resI p hF (Y + Z) = resI p hF Y + resI p hF Z := res_add _ _ _ _

theorem fin_supp (N : Fam F p) (Y : MilnorK (RatFunc F) p) :
    Function.HasFiniteSupport (fun π => N π (resF p h1 π Y)) :=
  res_hasFiniteSupport p h1 N Y

theorem fin_supp_of {f : Prim F → MilnorK F p} (N : Fam F p) (Y : MilnorK (RatFunc F) p)
    (h : ∀ π, N π (resF p h1 π Y) = 0 → f π = 0) : Function.HasFiniteSupport f := by
  refine Set.Finite.subset (fin_supp p h1 N Y) ?_
  intro π hπ hn
  exact hπ (h π hn)

theorem Psi_add (N : Fam F p) (Y Z : MilnorK (RatFunc F) p) :
    Psi p h1 hF N (Y + Z) = Psi p h1 hF N Y + Psi p h1 hF N Z := by
  simp only [Psi, resI_add, resF_add, map_add]
  rw [finsum_add_distrib (fin_supp p h1 N Y) (fin_supp p h1 N Z)]
  abel

theorem Psi_zero (N : Fam F p) : Psi p h1 hF N 0 = 0 := by
  have := Psi_add p h1 hF N 0 0
  rw [add_zero] at this
  have h2 : Psi p h1 hF N 0 + Psi p h1 hF N 0 - Psi p h1 hF N 0 = Psi p h1 hF N 0 := by abel
  rw [← this, sub_self] at h2
  exact h2.symm

theorem Psi_neg (N : Fam F p) (Y : MilnorK (RatFunc F) p) :
    Psi p h1 hF N (-Y) = -Psi p h1 hF N Y := by
  have := Psi_add p h1 hF N (-Y) Y
  rw [neg_add_cancel, Psi_zero] at this
  exact eq_neg_of_add_eq_zero_left this.symm

/-- Residues at `∞` of `S 0` vanish. -/
theorem resI_S0 {z : MilnorK (RatFunc F) p} (hz : z ∈ S p 0) : resI p hF z = 0 := by
  induction hz using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨P, hP, hd, rfl⟩ := hx
    simp only [resI]
    rw [res_of, (valI_uP P hP).1, Nat.le_zero.mp hd]; simp
  | zero => simpa [resI] using res_intCast (valI (F := F)) hF 0
  | one => exact res_one _ _
  | add x y _ _ hx hy => simp only [resI] at *; rw [res_add, hx, hy, add_zero]
  | neg x _ hx => simp only [resI] at *; rw [res_neg, hx, neg_zero]
  | mul x y _ _ hx hy => simp only [resI] at *; rw [res_mul_of_res_eq_zero _ _ _ _ hy, hx, zero_mul]

theorem base : ∃ N : Fam F p, PropP p N 0 ∧ PropC p N 0 ∧ PropW p h1 hF N 0 := by
  refine ⟨fun _ => 0, fun π hπ => absurd hπ (by have := prim_natDegree_pos π; omega),
    fun π hπ => absurd hπ (by have := prim_natDegree_pos π; omega), fun Y hY => ?_⟩
  simp only [Psi, AddMonoidHom.zero_apply, finsum_zero, add_zero]
  exact resI_S0 p hF hY

/- The step -/

variable (N : Fam F p) (d : ℕ)

/-- The lower part of the Weil sum. -/
noncomputable def fD (Y : MilnorK (RatFunc F) p) (π : Prim F) : MilnorK F p :=
  if π.1.natDegree ≤ d then N π (resF p h1 π Y) else 0

theorem fD_fin (Y : MilnorK (RatFunc F) p) : Function.HasFiniteSupport (fD p h1 N d Y) :=
  fin_supp_of p h1 N Y (fun π h => by simp only [fD]; split_ifs <;> simp [h])

theorem fD_add (Y Z : MilnorK (RatFunc F) p) (π : Prim F) :
    fD p h1 N d (Y + Z) π = fD p h1 N d Y π + fD p h1 N d Z π := by
  simp only [fD]; split_ifs <;> simp [resF_add, map_add]

/-- The functional defining the new transfers. -/
noncomputable def PhiD : MilnorK (RatFunc F) p →+ MilnorK F p :=
  AddMonoidHom.mk' (fun Y => -(resI p hF Y) - ∑ᶠ π, fD p h1 N d Y π) (by
    intro Y Z
    simp only [resI_add]
    rw [show (fun π => fD p h1 N d (Y + Z) π) = fun π => fD p h1 N d Y π + fD p h1 N d Z π from
      funext (fD_add p h1 N d Y Z), finsum_add_distrib (fD_fin p h1 N d Y) (fD_fin p h1 N d Z)]
    abel)

theorem PhiD_apply (Y : MilnorK (RatFunc F) p) :
    PhiD p h1 hF N d Y = -(resI p hF Y) - ∑ᶠ π, fD p h1 N d Y π := rfl

theorem PhiD_zero (hW : PropW p h1 hF N d) (Y : MilnorK (RatFunc F) p) (hY : Y ∈ S p d) :
    PhiD p h1 hF N d Y = 0 := by
  have hW' := hW Y hY
  simp only [Psi] at hW'
  have e : (fun π => fD p h1 N d Y π) = fun π => N π (resF p h1 π Y) := by
    funext π
    simp only [fD]
    split_ifs with h
    · rfl
    · rw [show resF p h1 π Y = 0 from res_S_eq_zero p h1 d π (by omega) hY, map_zero]
  rw [PhiD_apply, e, ← neg_add', hW', neg_zero]

theorem resI_bK (b : Fˣ) (Y : MilnorK (RatFunc F) p) :
    resI p hF (of p (bK b) * Y) = -(of p b * resI p hF Y) := by
  simp only [resI]
  rw [res_of_mul, (valI_bK b).1, (valI_bK b).2, zero_smul, zero_sub]

theorem resF_bK (π : Prim F) (b : Fˣ) (Y : MilnorK (RatFunc F) p) :
    resF p h1 π (of p (bK b) * Y) = -(of p (bbar π b) * resF p h1 π Y) := by
  simp only [resF]
  rw [res_of_mul, (valF_bK π b).1, (valF_bK π b).2, zero_smul, zero_sub]

theorem PhiD_b (hP : PropP p N d) (b : Fˣ) (Y : MilnorK (RatFunc F) p) :
    PhiD p h1 hF N d (of p (bK b) * Y) = -(of p b * PhiD p h1 hF N d Y) := by
  have e : (fun π => fD p h1 N d (of p (bK b) * Y) π) =
      fun π => (-(AddMonoidHom.mulLeft (of p b))) (fD p h1 N d Y π) := by
    funext π
    simp only [fD, AddMonoidHom.neg_apply, AddMonoidHom.coe_mulLeft]
    split_ifs with h
    · rw [resF_bK, map_neg, hP π h]
    · rw [mul_zero, neg_zero]
  rw [PhiD_apply, PhiD_apply, e, ← AddMonoidHom.map_finsum _ (fD_fin p h1 N d Y), resI_bK,
    AddMonoidHom.neg_apply, AddMonoidHom.coe_mulLeft, mul_sub, mul_neg']
  abel

end Induction

end OMA.NormRel


/- The induction step: transfers for the primes of degree `d + 1`. -/

namespace OMA.NormRel

open MilnorK Polynomial

section Step

variable {F : Type*} [Field F] (p : ℕ) (h1 : ∀ π : Prim F, of p (-1 : (Kap π)ˣ) = 0)
  (hF : of p (-1 : Fˣ) = 0) (N : Fam F p) (d : ℕ)
  (hP : PropP p N d) (hW : PropW p h1 hF N d)

/-- The new family: transfers from `PhiD` at the primes of degree `d + 1`. -/
noncomputable def Nnext : Fam F p := fun π =>
  if h : π.1.natDegree = d + 1 then
    trOf p π (PhiD p h1 hF N d) (PhiD_zero p h1 hF N d hW) (PhiD_b p h1 hF N d hP) h
  else N π

theorem Nnext_eq (π : Prim F) (h : π.1.natDegree = d + 1) :
    Nnext p h1 hF N d hP hW π =
      trOf p π (PhiD p h1 hF N d) (PhiD_zero p h1 hF N d hW) (PhiD_b p h1 hF N d hP) h := by
  rw [Nnext, dif_pos h]

theorem Nnext_ne (π : Prim F) (h : π.1.natDegree ≠ d + 1) : Nnext p h1 hF N d hP hW π = N π := by
  rw [Nnext, dif_neg h]

theorem step_P : PropP p (Nnext p h1 hF N d hP hW) (d + 1) := by
  intro π hπ b x
  by_cases h : π.1.natDegree = d + 1
  · rw [Nnext_eq p h1 hF N d hP hW π h]; exact trOf_bbar _ _ _ _ _ h b x
  · rw [Nnext_ne p h1 hF N d hP hW π h]; exact hP π (by omega) b x

theorem resF_pi_mul (π : Prim F) {z : MilnorK (RatFunc F) p} (_hz : res (valF π) (h1 π) z = 0) :
    resF p h1 π (of p (uP π.1 π.2.2.ne_zero) * z) = spec (valF π) (h1 π) z := by
  simp only [resF]
  rw [res_of_mul, (valF_uP_self π).1, (valF_uP_self π).2, of_one, zero_mul, sub_zero, one_smul]

theorem resF_other_mul (π π' : Prim F) (hne : π' ≠ π) {z : MilnorK (RatFunc F) p}
    (hz : res (valF π') (h1 π') z = 0) :
    resF p h1 π' (of p (uP π.1 π.2.2.ne_zero) * z) = 0 := by
  simp only [resF]
  rw [res_of_mul, (valF_uP_of_not_dvd π' π.2.2.ne_zero (prim_not_dvd π π' hne)).1, hz, zero_smul,
    mul_zero, sub_zero]

theorem step_W (hR : of p (-1 : (RatFunc F)ˣ) = 0) :
    PropW p h1 hF (Nnext p h1 hF N d hP hW) (d + 1) := by
  classical
  intro Y hY
  have hT := S_succ_le_T p hR d hY
  clear hY
  induction hT using AddSubgroup.closure_induction with
  | mem Y hY' =>
    rcases hY' with ⟨π, hπ, z, hz, rfl⟩ | hY'
    · have hzπ : res (valF π) (h1 π) z = 0 := res_S_eq_zero p h1 d π (by omega) hz
      have e : (fun π' => Nnext p h1 hF N d hP hW π'
          (resF p h1 π' (of p (uP π.1 π.2.2.ne_zero) * z))) =
          fun π' => fD p h1 N d (of p (uP π.1 π.2.2.ne_zero) * z) π' +
            (if π' = π then Nnext p h1 hF N d hP hW π
              (resF p h1 π (of p (uP π.1 π.2.2.ne_zero) * z)) else 0) := by
        funext π'
        by_cases e : π' = π
        · subst e
          rw [if_pos rfl]
          simp only [fD, if_neg (show ¬ π'.1.natDegree ≤ d by omega), zero_add]
        · rw [if_neg e]
          simp only [fD]
          by_cases hd : π'.1.natDegree ≤ d
          · rw [if_pos hd, add_zero, Nnext_ne p h1 hF N d hP hW π' (by omega)]
          · rw [if_neg hd, add_zero,
              resF_other_mul p h1 π π' e (res_S_eq_zero p h1 d π' (by omega) hz), map_zero]
      have hfin2 : Function.HasFiniteSupport (fun π' => if π' = π then
          Nnext p h1 hF N d hP hW π (resF p h1 π (of p (uP π.1 π.2.2.ne_zero) * z)) else 0) := by
        refine Set.Finite.subset (Set.finite_singleton π) ?_
        intro π' hπ'
        by_contra hn
        exact hπ' (if_neg hn)
      simp only [Psi]
      rw [e, finsum_add_distrib (fD_fin p h1 N d _) hfin2,
        finsum_eq_single _ π (fun π' h => if_neg h), if_pos rfl,
        Nnext_eq p h1 hF N d hP hW π hπ, resF_pi_mul p h1 π hzπ, trOf_spec _ _ _ _ _ h1 hπ hz,
        PhiD_apply]
      abel
    · simp only [Psi]
      have e : (fun π' => Nnext p h1 hF N d hP hW π' (resF p h1 π' Y)) =
          fun π' => N π' (resF p h1 π' Y) := by
        funext π'
        by_cases h : π'.1.natDegree = d + 1
        · rw [show resF p h1 π' Y = 0 from res_S_eq_zero p h1 d π' (by omega) hY', map_zero,
            map_zero]
        · rw [Nnext_ne p h1 hF N d hP hW π' h]
      rw [e]
      exact hW Y hY'
  | zero => exact Psi_zero p h1 hF _
  | add x y _ _ hx hy => rw [Psi_add, hx, hy, add_zero]
  | neg x _ hx => rw [Psi_neg, hx, neg_zero]

end Step

end OMA.NormRel


/- The induction step, compatibility with the norm in degree one. -/

namespace OMA.NormRel

open MilnorK Polynomial

section StepC

variable {F : Type*} [Field F] (p : ℕ) (h1 : ∀ π : Prim F, of p (-1 : (Kap π)ˣ) = 0)
  (hF : of p (-1 : Fˣ) = 0) (N : Fam F p) (d : ℕ)
  (hP : PropP p N d) (hW : PropW p h1 hF N d)

theorem finrank_kap (π : Prim F) : Module.finrank F (Kap π) = π.1.natDegree := by
  rw [(AdjoinRoot.powerBasis π.2.2.ne_zero).finrank, AdjoinRoot.powerBasis_dim]

theorem normU_val (π : Prim F) (u : (Kap π)ˣ) :
    ((normU π u : Fˣ) : F) = Algebra.norm F (u : Kap π) := rfl

theorem normU_mul (π : Prim F) (u v : (Kap π)ˣ) : normU π (u * v) = normU π u * normU π v :=
  map_mul _ u v

theorem norm_bbar (π : Prim F) (c : Fˣ) : normU π (bbar π c) = c ^ π.1.natDegree := by
  ext
  have := Module.Free.of_basis (AdjoinRoot.powerBasis π.2.2.ne_zero).basis
  rw [normU_val, Units.val_pow_eq_pow_val]
  show Algebra.norm F (algebraMap F (Kap π) (c : F)) = _
  rw [Algebra.norm_algebraMap, finrank_kap]

theorem of_eq_of_neg_pow (hF0 : of p (-1 : Fˣ) = 0) (x y : Fˣ) (k : ℕ)
    (h : (x : F) = (-1) ^ k * y) : of p x = of p y := by
  have : x = (-1) ^ k * y := by ext; simp [h]
  rw [this, of_mul, of_pow, hF0, nsmul_zero, zero_add]

theorem PhiD_pi (π : Prim F) (hπ : π.1.natDegree = d + 1) :
    PhiD p h1 hF N d (of p (uP π.1 π.2.2.ne_zero)) = ((d + 1 : ℕ) : ℤ) • (1 : MilnorK F p) := by
  have e : (fun π' => fD p h1 N d (of p (uP π.1 π.2.2.ne_zero)) π') = fun _ => 0 := by
    funext π'
    simp only [fD]
    split_ifs with h
    · have hne : π' ≠ π := fun e => by subst e; omega
      rw [resF, res_of, (valF_uP_of_not_dvd π' π.2.2.ne_zero (prim_not_dvd π π' hne)).1,
        zero_smul, map_zero]
    · rfl
  rw [PhiD_apply, e, finsum_zero, sub_zero, resI, res_of, (valI_uP _ _).1, hπ, neg_smul, neg_neg]

theorem C_const (π : Prim F) (hπ : π.1.natDegree = d + 1) (c : Fˣ) :
    Nnext p h1 hF N d hP hW π (of p (bbar π c)) = of p (normU π (bbar π c)) := by
  rw [Nnext_eq p h1 hF N d hP hW π hπ]
  have := trOf_bbar p π (PhiD p h1 hF N d) (PhiD_zero p h1 hF N d hW) (PhiD_b p h1 hF N d hP) hπ c 1
  rw [mul_one] at this
  rw [this, trOf_one, PhiD_pi p h1 hF N d π hπ, norm_bbar, hπ, of_pow, mul_smul_comm, mul_one,
    natCast_zsmul]

theorem valI_monic (P : F[X]) (hP : P.Monic) : (valI (F := F)).r (uP P hP.ne_zero) = 1 := by
  ext; rw [(valI_uP P hP.ne_zero).2, hP.leadingCoeff, Units.val_one]

theorem C_prime (hC : PropC p N d)
    (hswap : ∀ π π' : Prim F, Algebra.norm F (AdjoinRoot.mk π.1 π'.1) =
      (-1) ^ (π.1.natDegree * π'.1.natDegree) * Algebra.norm F (AdjoinRoot.mk π'.1 π.1))
    (π : Prim F) (hπ : π.1.natDegree = d + 1) (π' : Prim F) (hd' : π'.1.natDegree ≤ d)
    (hu : AdjoinRoot.mk π.1 π'.1 ≠ 0) :
    Nnext p h1 hF N d hP hW π (of p (Units.mk0 _ hu)) = of p (normU π (Units.mk0 _ hu)) := by
  classical
  have hne : π' ≠ π := fun e => by subst e; omega
  rw [Nnext_eq p h1 hF N d hP hW π hπ, trOf_of,
    ell_mk p π _ π'.2.2.ne_zero (by omega) rfl]
  set r := (valF π').r (uP π.1 π.2.2.ne_zero) with hr
  have hrv : (r : Kap π') = AdjoinRoot.mk π'.1 π.1 :=
    (valF_uP_of_not_dvd π' π.2.2.ne_zero (prim_not_dvd π π' hne)).2
  have hI : resI p hF (of p (uP π.1 π.2.2.ne_zero) * of p (uP π'.1 π'.2.2.ne_zero)) = 0 := by
    rw [resI, res_of_mul, spec_of, valI_monic π'.1 π'.2.1, valI_monic π.1 π.2.1, of_one, smul_zero,
      zero_mul, sub_zero]
  have hres : ∀ π'' : Prim F, π'' ≠ π → resF p h1 π''
      (of p (uP π.1 π.2.2.ne_zero) * of p (uP π'.1 π'.2.2.ne_zero)) =
      -(of p ((valF π'').r (uP π.1 π.2.2.ne_zero)) *
        ((valF π'').v (uP π'.1 π'.2.2.ne_zero) • (1 : MilnorK (Kap π'') p))) := by
    intro π'' h''
    rw [resF, res_of_mul, res_of,
      (valF_uP_of_not_dvd π'' π.2.2.ne_zero (prim_not_dvd π π'' h'')).1, zero_smul, zero_sub]
  have e : (fun π'' => fD p h1 N d
      (of p (uP π.1 π.2.2.ne_zero) * of p (uP π'.1 π'.2.2.ne_zero)) π'') =
      fun π'' => if π'' = π' then -of p (normU π' r) else 0 := by
    funext π''
    simp only [fD]
    by_cases h'' : π'' = π'
    · subst h''
      rw [if_pos hd', if_pos rfl, hres π'' hne, (valF_uP_self π'').1, one_smul, mul_one, map_neg,
        hC π'' hd']
    · rw [if_neg h'']
      split_ifs with hd''
      · have hne'' : π'' ≠ π := fun e => by subst e; omega
        rw [hres π'' hne'',
          (valF_uP_of_not_dvd π'' π'.2.2.ne_zero (prim_not_dvd π' π'' h'')).1, zero_smul,
          mul_zero, neg_zero, map_zero]
      · rfl
  rw [PhiD_apply, hI, e, finsum_eq_single _ π' (fun x hx => if_neg hx), if_pos rfl, neg_zero,
    zero_sub, neg_neg]
  symm
  apply of_eq_of_neg_pow p hF _ _ (π.1.natDegree * π'.1.natDegree)
  rw [normU_val, normU_val, hrv, Units.val_mk0]
  exact hswap π π'

end StepC

end OMA.NormRel


/- Swap lemma for norms of residues: `N_P(Q mod P) = (-1)^(deg P deg Q) N_Q(P mod Q)`. -/

namespace OMA.NormRel

open Polynomial

section Swap

variable {F : Type*} [Field F] [CharZero F]

theorem norm_mk_eq_prod_aroots (Ω : Type*) [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] (P Q : F[X]) [hP : Fact (Irreducible P)] (hm : P.Monic) :
    algebraMap F Ω (Algebra.norm F (AdjoinRoot.mk P Q)) =
      ((P.aroots Ω).map fun a ↦ aeval a Q).prod := by
  classical
  have hP0 : P ≠ 0 := hP.out.ne_zero
  let pb := AdjoinRoot.powerBasis hP0
  have : FiniteDimensional F (AdjoinRoot P) := pb.finite
  have : Algebra.IsSeparable F (AdjoinRoot P) := inferInstance
  rw [Algebra.norm_eq_prod_embeddings F Ω]
  have hmin : minpoly F pb.gen = P := by
    rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hP0, hm.leadingCoeff, inv_one, C_1,
      mul_one]
  have hsep : (P.aroots Ω).Nodup :=
    nodup_roots ((Irreducible.separable hP.out).map)
  have key : ∀ σ : AdjoinRoot P →ₐ[F] Ω,
      σ (AdjoinRoot.mk P Q) = aeval ((pb.liftEquiv' σ : Ω)) Q := by
    intro σ
    rw [PowerBasis.liftEquiv'_apply_coe, ← AdjoinRoot.aeval_eq, aeval_algHom_apply,
      AdjoinRoot.powerBasis_gen]
  rw [Fintype.prod_congr _ _ key]
  have hR : ((P.aroots Ω).map fun a ↦ aeval a Q).prod =
      ∏ y ∈ (P.aroots Ω).toFinset, aeval y Q := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hsep]
  rw [hR]
  refine Finset.prod_bij (fun σ _ ↦ (pb.liftEquiv' σ : Ω)) ?_ ?_ ?_ ?_
  · intro σ _
    have hmem : ∀ y : Ω, y ∈ (minpoly F pb.gen).aroots Ω →
        y ∈ P.aroots Ω := fun y hy ↦ by rwa [hmin] at hy
    exact Multiset.mem_toFinset.mpr (hmem _ (pb.liftEquiv' σ).2)
  · intro a _ b _ hab
    exact pb.liftEquiv'.injective (Subtype.ext hab)
  · intro y hy
    have hy' : y ∈ (minpoly F pb.gen).aroots Ω := by
      rw [hmin]; exact Multiset.mem_toFinset.mp hy
    exact ⟨pb.liftEquiv'.symm ⟨y, hy'⟩, Finset.mem_univ _, by simp⟩
  · intro σ _
    rfl

theorem prod_sub_swap {E : Type*} [CommRing E] (s t : Multiset E) :
    (s.map fun a ↦ (t.map fun b ↦ a - b).prod).prod =
      (-1) ^ (Multiset.card s * Multiset.card t) *
        (t.map fun b ↦ (s.map fun a ↦ b - a).prod).prod := by
  rw [Multiset.prod_map_prod_map s t]
  have h1 : ∀ b : E, (s.map fun a ↦ a - b).prod =
      (-1) ^ Multiset.card s * (s.map fun a ↦ b - a).prod := by
    intro b
    have : (fun a ↦ a - b) = fun a ↦ (-1) * (b - a) := by
      funext a; ring
    rw [this, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
  simp only [h1]
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, ← pow_mul]

theorem norm_swap (P Q : F[X]) [hP : Fact (Irreducible P)] [hQ : Fact (Irreducible Q)]
    (hPm : P.Monic) (hQm : Q.Monic) :
    Algebra.norm F (AdjoinRoot.mk P Q) =
      (-1) ^ (P.natDegree * Q.natDegree) * Algebra.norm F (AdjoinRoot.mk Q P) := by
  apply (algebraMap F (AlgebraicClosure F)).injective
  rw [map_mul, map_pow, map_neg, map_one, norm_mk_eq_prod_aroots (AlgebraicClosure F) P Q hPm,
    norm_mk_eq_prod_aroots (AlgebraicClosure F) Q P hQm]
  set E := AlgebraicClosure F
  have hsP : (P.map (algebraMap F E)).Splits := IsAlgClosed.splits _
  have hsQ : (Q.map (algebraMap F E)).Splits := IsAlgClosed.splits _
  have evQ : ∀ a : E, aeval a Q = ((Q.aroots E).map fun b ↦ a - b).prod := by
    intro a
    rw [aeval_def, ← eval_map, hsQ.eval_eq_prod_roots, leadingCoeff_map_of_injective
      (algebraMap F E).injective, hQm.leadingCoeff, map_one, one_mul]
  have evP : ∀ b : E, aeval b P = ((P.aroots E).map fun a ↦ b - a).prod := by
    intro b
    rw [aeval_def, ← eval_map, hsP.eval_eq_prod_roots, leadingCoeff_map_of_injective
      (algebraMap F E).injective, hPm.leadingCoeff, map_one, one_mul]
  have cP : Multiset.card (P.aroots E) = P.natDegree := by
    rw [← hsP.natDegree_eq_card_roots, natDegree_map]
  have cQ : Multiset.card (Q.aroots E) = Q.natDegree := by
    rw [← hsQ.natDegree_eq_card_roots, natDegree_map]
  simp only [evQ, evP]
  rw [prod_sub_swap, cP, cQ]

end Swap

end OMA.NormRel


/- Existence of transfers. -/

namespace OMA.NormRel

open MilnorK Polynomial

section Final

variable {F : Type*} [Field F] (p : ℕ)

/-- `T({u}) = {N u}` for the residue of `Q`. -/
def GoodQ (π : Prim F) (T : MilnorK (Kap π) p →+ MilnorK F p) (Q : F[X]) : Prop :=
  ∀ hQ : AdjoinRoot.mk π.1 Q ≠ 0, T (of p (Units.mk0 _ hQ)) = of p (normU π (Units.mk0 _ hQ))

theorem good_mul (π : Prim F) (T : MilnorK (Kap π) p →+ MilnorK F p) {A B : F[X]}
    (hA : GoodQ p π T A) (hB : GoodQ p π T B) : GoodQ p π T (A * B) := by
  intro hAB
  have hA0 : AdjoinRoot.mk π.1 A ≠ 0 := fun h => hAB (by rw [map_mul, h, zero_mul])
  have hB0 : AdjoinRoot.mk π.1 B ≠ 0 := fun h => hAB (by rw [map_mul, h, mul_zero])
  have e : Units.mk0 (AdjoinRoot.mk π.1 (A * B)) hAB =
      Units.mk0 (AdjoinRoot.mk π.1 A) hA0 * Units.mk0 (AdjoinRoot.mk π.1 B) hB0 := by
    ext; simp [map_mul]
  rw [e, of_mul, map_add, hA hA0, hB hB0, normU_mul, of_mul]

theorem good_C (π : Prim F) (T : MilnorK (Kap π) p →+ MilnorK F p)
    (hT : ∀ c : Fˣ, T (of p (bbar π c)) = of p (normU π (bbar π c))) (c : F) (hc : c ≠ 0) :
    GoodQ p π T (C c) := by
  intro hQ
  have e : Units.mk0 (AdjoinRoot.mk π.1 (C c)) hQ = bbar π (Units.mk0 c hc) := by
    ext; rw [bbar_val]; rfl
  rw [e, hT]

variable (h1 : ∀ π : Prim F, of p (-1 : (Kap π)ˣ) = 0) (hF : of p (-1 : Fˣ) = 0)

theorem step_C (N : Fam F p) (d : ℕ) (hP : PropP p N d) (hW : PropW p h1 hF N d)
    (hC : PropC p N d)
    (hswap : ∀ π π' : Prim F, Algebra.norm F (AdjoinRoot.mk π.1 π'.1) =
      (-1) ^ (π.1.natDegree * π'.1.natDegree) * Algebra.norm F (AdjoinRoot.mk π'.1 π.1)) :
    PropC p (Nnext p h1 hF N d hP hW) (d + 1) := by
  intro π hπ u
  by_cases h : π.1.natDegree = d + 1
  swap
  · rw [Nnext_ne p h1 hF N d hP hW π h]; exact hC π (by omega) u
  set T := Nnext p h1 hF N d hP hW π with hT
  have hconst : ∀ c : Fˣ, T (of p (bbar π c)) = of p (normU π (bbar π c)) :=
    C_const p h1 hF N d hP hW π h
  have good : ∀ Q : F[X], Q ≠ 0 → Q.natDegree ≤ d → GoodQ p π T Q := by
    intro Q
    refine UniqueFactorizationMonoid.induction_on_prime Q ?_ ?_ ?_
    · intro h0; exact absurd rfl h0
    · intro x hx _ _
      obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hx
      exact good_C p π T hconst r hr.ne_zero
    · intro a q ha hq ih hqa hdeg
      have hq0 : q ≠ 0 := hq.ne_zero
      have hdq : q.natDegree ≤ d := by
        rw [natDegree_mul hq0 ha] at hdeg; omega
      have hda : a.natDegree ≤ d := by
        rw [natDegree_mul hq0 ha] at hdeg; omega
      refine good_mul p π T ?_ (ih ha hda)
      -- `q` is a constant times a monic irreducible
      have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
      have hmon : (q * C q.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hq0
      have hirr : Irreducible (q * C q.leadingCoeff⁻¹) :=
        (irreducible_mul_isUnit (isUnit_C.mpr (inv_ne_zero hlc).isUnit)).mpr hq.irreducible
      let π' : Prim F := ⟨q * C q.leadingCoeff⁻¹, hmon, hirr⟩
      have hdπ' : π'.1.natDegree ≤ d := by
        show (q * C q.leadingCoeff⁻¹).natDegree ≤ d
        rw [natDegree_mul_C (inv_ne_zero hlc)]; exact hdq
      have hqe : q = C q.leadingCoeff * π'.1 := by
        show q = C q.leadingCoeff * (q * C q.leadingCoeff⁻¹)
        rw [mul_comm q, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc, C_1, one_mul]
      rw [hqe]
      refine good_mul p π T (good_C p π T hconst _ hlc) ?_
      intro hu
      exact C_prime p h1 hF N d hP hW hC hswap π h π' hdπ' hu
  have hu : AdjoinRoot.mk π.1 (liftP π (u : Kap π)) ≠ 0 := by rw [mk_liftP]; exact u.ne_zero
  have e : u = Units.mk0 _ hu := Units.ext (mk_liftP π (u : Kap π)).symm
  rw [e]
  exact good _ (liftP_ne_zero π u) (by have := natDegree_liftP_lt π (u : Kap π); omega) hu

theorem exists_transfer (hR : of p (-1 : (RatFunc F)ˣ) = 0)
    (hswap : ∀ π π' : Prim F, Algebra.norm F (AdjoinRoot.mk π.1 π'.1) =
      (-1) ^ (π.1.natDegree * π'.1.natDegree) * Algebra.norm F (AdjoinRoot.mk π'.1 π.1))
    (d : ℕ) : ∃ N : Fam F p, PropP p N d ∧ PropC p N d ∧ PropW p h1 hF N d := by
  induction d with
  | zero => exact base p h1 hF
  | succ d ih =>
    obtain ⟨N, hP, hC, hW⟩ := ih
    exact ⟨Nnext p h1 hF N d hP hW, step_P p h1 hF N d hP hW,
      step_C p h1 hF N d hP hW hC hswap, step_W p h1 hF N d hP hW hR⟩

theorem of_neg_one_of_alg (E : Type*) [Field E] [Algebra F E]
    (h : Odd p ∨ (p = 2 ∧ ∃ i : F, i * i = -1)) : of p (-1 : Eˣ) = 0 := by
  apply of_neg_one_eq_zero
  rcases h with h | ⟨h2, i, hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨h2, algebraMap F E i, by rw [← map_mul, hi, map_neg, map_one]⟩

end Final

end OMA.NormRel

namespace OMA.LangC1

namespace TsenLang

open MvPolynomial

variable {k : Type*} [Field k]

/-- Substitute `0` for the variables `X j` with `j < i`. -/
noncomputable def kill (N i : ℕ) : MvPolynomial (Fin N) k →ₐ[k] MvPolynomial (Fin N) k :=
  aeval fun j ↦ if (j : ℕ) < i then 0 else X j

theorem kill_succ_comp (N i : ℕ) :
    (kill (k := k) N (i + 1)).comp (kill N i) = kill N (i + 1) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [kill, AlgHom.comp_apply, aeval_X]
  split_ifs with h1 h2 <;> simp_all
  omega

theorem ker_kill_le (N i : ℕ) :
    RingHom.ker (kill (k := k) N i) ≤ RingHom.ker (kill (k := k) N (i + 1)) := by
  intro f hf
  rw [RingHom.mem_ker] at hf ⊢
  rw [← kill_succ_comp, AlgHom.comp_apply]
  erw [hf]
  simp

theorem height_ker_kill (N : ℕ) :
    ∀ i ≤ N, (i : ℕ∞) ≤ (RingHom.ker (kill (k := k) N i)).height := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have : (RingHom.ker (kill (k := k) N i)).IsPrime := RingHom.ker_isPrime _
    have : (RingHom.ker (kill (k := k) N (i + 1))).IsPrime := RingHom.ker_isPrime _
    have hlt : RingHom.ker (kill (k := k) N i) < RingHom.ker (kill (k := k) N (i + 1)) := by
      refine lt_of_le_of_ne (ker_kill_le N i) ?_
      intro h
      have hx : (X ⟨i, by omega⟩ : MvPolynomial (Fin N) k) ∈ RingHom.ker (kill (k := k) N (i + 1)) := by
        rw [RingHom.mem_ker]; simp [kill]
      rw [← h, RingHom.mem_ker] at hx
      simp [kill, X_ne_zero] at hx
    have := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    calc ((i + 1 : ℕ) : ℕ∞) = (i : ℕ∞) + 1 := by push_cast; rfl
      _ ≤ (RingHom.ker (kill (k := k) N i)).height + 1 := by gcongr
      _ ≤ _ := this

theorem mem_ker_kill_N {N : ℕ} (f : MvPolynomial (Fin N) k) :
    f ∈ RingHom.ker (kill (k := k) N N) ↔ constantCoeff f = 0 := by
  have : kill (k := k) N N = aeval 0 := by
    apply MvPolynomial.algHom_ext; intro j; simp [kill]
  rw [RingHom.mem_ker, this, aeval_zero]
  simp

/-- Over an algebraically closed field, finitely many polynomials without constant term, fewer
than the number of variables, have a common nonzero zero. -/
theorem exists_common_zero [IsAlgClosed k] {N : ℕ} (s : Finset (MvPolynomial (Fin N) k))
    (hs : s.card < N) (h0 : ∀ f ∈ s, constantCoeff f = 0) :
    ∃ v : Fin N → k, v ≠ 0 ∧ ∀ f ∈ s, eval v f = 0 := by
  by_contra hcon
  push Not at hcon
  set I : Ideal (MvPolynomial (Fin N) k) := Ideal.span (s : Set _)
  set M := RingHom.ker (kill (k := k) N N)
  have hM : M.IsPrime := RingHom.ker_isPrime _
  have hIM : I ≤ M := by
    rw [Ideal.span_le]
    intro f hf
    exact (mem_ker_kill_N f).mpr (h0 f hf)
  -- every common zero of `I` is `0`
  have hzero : ∀ v ∈ zeroLocus k I, v = 0 := by
    intro v hv
    by_contra hv0
    obtain ⟨f, hf, hfv⟩ := hcon v hv0
    apply hfv
    have := (mem_zeroLocus_iff.mp hv) f (Ideal.subset_span hf)
    simpa [aeval_eq_eval] using this
  have hMrad : M ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    intro f hf v hv
    rw [hzero v hv]
    have := (mem_ker_kill_N f).mp hf
    simpa [aeval_zero] using this
  have hmin : M ∈ I.minimalPrimes := by
    refine ⟨⟨hM, hIM⟩, fun q hq hqM ↦ ?_⟩
    exact hMrad.trans ((Ideal.IsPrime.radical_le_iff hq.1).mpr hq.2)
  have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have h2 := height_ker_kill (k := k) N N le_rfl
  have : ((N : ℕ) : ℕ∞) ≤ s.card := h2.trans h1
  exact absurd (by exact_mod_cast this) (not_le.mpr hs)

theorem exists_common_zero' [IsAlgClosed k] {σ : Type*} [Fintype σ]
    (s : Finset (MvPolynomial σ k)) (hs : s.card < Fintype.card σ)
    (h0 : ∀ f ∈ s, constantCoeff f = 0) :
    ∃ v : σ → k, v ≠ 0 ∧ ∀ f ∈ s, eval v f = 0 := by
  classical
  set e := Fintype.equivFin σ
  obtain ⟨w, hw0, hw⟩ := exists_common_zero (s.image (rename e))
    (lt_of_le_of_lt Finset.card_image_le (by simpa using hs)) (by
      intro f hf
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
      rw [constantCoeff_rename]; exact h0 g hg)
  refine ⟨w ∘ e, ?_, ?_⟩
  · intro h; apply hw0; funext j
    have := congrFun h (e.symm j); simpa using this
  · intro f hf
    have := hw (rename e f) (Finset.mem_image_of_mem _ hf)
    rwa [eval_rename] at this

/-- Exponent vector of the monomial `∏ x_i ^ e_i`. -/
noncomputable def expo {m : ℕ} (e : Fin m → ℕ) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm e

@[simp] lemma expo_apply {m : ℕ} (e : Fin m → ℕ) (i : Fin m) : expo e i = e i := by
  simp [expo]

lemma expo_injective {m : ℕ} : Function.Injective (expo (m := m)) := by
  intro e e' h; funext i; simpa using congrArg (fun f ↦ f i) h

lemma degreeOf_map_le'' {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) {m : ℕ}
    (n : Fin m) (p : MvPolynomial (Fin m) R) : degreeOf n (map f p) ≤ degreeOf n p := by
  rw [degreeOf_le_iff]
  intro d hd
  exact monomial_le_degreeOf n (support_map_subset f p hd)

/-- Lang's count over `C[x_1, ..., x_m]` for a form of degree `d` given by the coefficients
`p s` on the monomials `s ∈ T`, for a box of side `S`. -/
theorem lang_hom [IsAlgClosed k] {m N : ℕ} (d r S : ℕ) (hd : 0 < d) (hS : 0 < S)
    (T : Finset (Fin N →₀ ℕ)) (p : (Fin N →₀ ℕ) → MvPolynomial (Fin m) k)
    (hT : ∀ s ∈ T, ∑ i, s i = d) (hr : ∀ s ∈ T, ∀ n, degreeOf n (p s) ≤ r)
    (hcnt : (r + d * S) ^ m < N * S ^ m) :
    ∃ W : Fin N → MvPolynomial (Fin m) k, W ≠ 0 ∧ ∑ s ∈ T, p s * ∏ i, W i ^ s i = 0 := by
  classical
  set E := r + d * S with hE
  let U := Fin N × (Fin m → Fin S)
  let V : Fin N → MvPolynomial (Fin m) (MvPolynomial U k) := fun j ↦
    ∑ e : Fin m → Fin S, monomial (expo fun i ↦ (e i : ℕ)) (X (j, e))
  let Q : MvPolynomial (Fin m) (MvPolynomial U k) := ∑ s ∈ T, map C (p s) * ∏ i, V i ^ s i
  let eqs : Finset (MvPolynomial U k) :=
    (Finset.univ : Finset (Fin m → Fin E)).image fun e ↦ coeff (expo fun i ↦ (e i : ℕ)) Q
  have hV : ∀ j n, degreeOf n (V j) ≤ S - 1 := by
    intro j n
    rw [degreeOf_le_iff]
    intro c hc
    obtain ⟨e, -, he⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hc)
    have := support_monomial_subset he
    rw [Finset.mem_singleton] at this
    subst this
    have := (e n).isLt
    simp only [expo_apply]
    omega
  have hQ : ∀ n, degreeOf n Q ≤ r + d * (S - 1) := by
    intro n
    refine (degreeOf_sum_le n _ _).trans (Finset.sup_le fun s hs ↦ ?_)
    refine (degreeOf_mul_le n _ _).trans
      (add_le_add ((degreeOf_map_le'' C n _).trans (hr s hs n)) ?_)
    refine (degreeOf_prod_le n _ _).trans ?_
    calc ∑ i, degreeOf n (V i ^ s i) ≤ ∑ i, s i * (S - 1) :=
          Finset.sum_le_sum fun i _ ↦
            (degreeOf_pow_le n _ _).trans (Nat.mul_le_mul_left _ (hV i n))
      _ = d * (S - 1) := by rw [← Finset.sum_mul, hT s hs]
  have hcoeff : ∀ c : Fin m →₀ ℕ, (∃ n, E ≤ c n) → coeff c Q = 0 := by
    rintro c ⟨n, hn⟩
    by_contra hc
    have := (monomial_le_degreeOf n (mem_support_iff.mpr hc)).trans (hQ n)
    have h1 : d * (S - 1) = d * S - d := Nat.mul_sub_one d S
    have h2 : d ≤ d * S := Nat.le_mul_of_pos_right d hS
    omega
  have hmap0 : map (constantCoeff : MvPolynomial U k →+* k) Q = 0 := by
    have hV0 : ∀ j, map (constantCoeff : MvPolynomial U k →+* k) (V j) = 0 := by
      intro j
      simp [V, map_sum, map_monomial]
    simp only [Q, map_sum, map_mul, map_prod, map_pow, hV0]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs0 : s ≠ 0 := by
      rintro rfl
      have := hT 0 hs
      simp at this
      omega
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hs0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), mul_zero]
  have hcard : eqs.card < Fintype.card U := by
    refine lt_of_le_of_lt Finset.card_image_le ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ, U]
    simpa using hcnt
  have h0 : ∀ f ∈ eqs, constantCoeff f = 0 := by
    intro f hf
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hf
    rw [← coeff_map, hmap0, coeff_zero]
  obtain ⟨t, ht0, ht⟩ := exists_common_zero' (k := k) eqs hcard h0
  let W : Fin N → MvPolynomial (Fin m) k := fun j ↦ map (eval t) (V j)
  have hmapQ : map (eval t) Q = ∑ s ∈ T, p s * ∏ i, W i ^ s i := by
    have hc : (eval t).comp (C : k →+* MvPolynomial U k) = RingHom.id k := by
      ext; simp
    simp only [Q, W, map_sum, map_mul, map_prod, map_pow, map_map, hc, map_id]
  have hQ0 : map (eval t) Q = 0 := by
    ext c
    rw [coeff_map, coeff_zero]
    by_cases hc : ∀ n, c n < E
    · apply ht
      refine Finset.mem_image.mpr ⟨fun n ↦ ⟨c n, hc n⟩, Finset.mem_univ _, ?_⟩
      congr 1
      ext n
      simp
    · push Not at hc
      rw [hcoeff c hc, map_zero]
  refine ⟨W, ?_, hmapQ ▸ hQ0⟩
  obtain ⟨⟨j, e⟩, hu⟩ := Function.ne_iff.mp ht0
  intro hW
  apply hu
  have hWj : W j = 0 := congrFun hW j
  have key : coeff (expo fun i ↦ (e i : ℕ)) (W j) = t (j, e) := by
    simp only [W, V, map_sum, map_monomial, eval_X, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ hne
      rw [if_neg]
      intro h
      apply hne
      funext i
      have := congrArg (fun f ↦ f i) (expo_injective h)
      exact Fin.ext (by simpa using this)
    · simp
  rw [← key, hWj, coeff_zero]
  rfl

/-- A box side that makes Lang's count work when there are more than `d ^ m` variables. -/
theorem exists_side (m d r N : ℕ) (hN : d ^ m < N) :
    ∃ S, 0 < S ∧ (r + d * S) ^ m < N * S ^ m := by
  have hlim : Filter.Tendsto (fun S : ℕ ↦ ((r : ℝ) / S + d) ^ m) Filter.atTop
      (nhds ((0 + (d : ℝ)) ^ m)) :=
    ((tendsto_const_div_atTop_nhds_zero_nat (r : ℝ)).add_const (d : ℝ)).pow m
  have hlt : ((0 : ℝ) + d) ^ m < N := by
    rw [zero_add]; exact_mod_cast hN
  obtain ⟨S, hS1, hS⟩ :=
    ((Filter.eventually_ge_atTop 1).and (hlim.eventually (gt_mem_nhds hlt))).exists
  refine ⟨S, hS1, ?_⟩
  have hSpos : (0 : ℝ) < S := by exact_mod_cast hS1
  have h1 : ((r + d * S : ℕ) : ℝ) ^ m < N * (S : ℝ) ^ m := by
    have : ((r : ℝ) / S + d) ^ m * (S : ℝ) ^ m = ((r + d * S : ℕ) : ℝ) ^ m := by
      rw [← mul_pow]; congr 1; push_cast
      rw [add_mul, div_mul_cancel₀ _ hSpos.ne']
    rw [← this]
    exact mul_lt_mul_of_pos_right hS (pow_pos hSpos m)
  exact_mod_cast h1

/-- Tsen-Lang: `C(x_1, ..., x_m)` is `C_m`. -/
theorem tsen_lang [IsAlgClosed k] : ∀ m d N : ℕ, ∀ Φ : MvPolynomial (Fin N) (MvRatFunc (Fin m) k),
    0 < d → Φ.IsHomogeneous d → d ^ m < N →
    ∃ v : Fin N → MvRatFunc (Fin m) k, v ≠ 0 ∧ MvPolynomial.eval v Φ = 0 := by
  intro m d N Φ hd hΦ hN
  classical
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin m) k) (MvRatFunc (Fin m) k)) :=
    IsFractionRing.injective _ _
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (MvPolynomial (Fin m) k)) (Φ.support.image Φ.coeff)
  have hint : ∀ s : Fin N →₀ ℕ, ∃ q : MvPolynomial (Fin m) k,
      algebraMap _ (MvRatFunc (Fin m) k) q = (b : MvPolynomial (Fin m) k) • coeff s Φ := by
    intro s
    by_cases hs : s ∈ Φ.support
    · exact hb _ (Finset.mem_image_of_mem _ hs)
    · refine ⟨0, ?_⟩
      rw [notMem_support_iff.mp hs]
      simp
  choose p hp using hint
  set r := ∑ s ∈ Φ.support, ∑ n, degreeOf n (p s)
  have hr : ∀ s ∈ Φ.support, ∀ n, degreeOf n (p s) ≤ r := by
    intro s hs n
    exact (Finset.single_le_sum (f := fun n ↦ degreeOf n (p s)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ n)).trans (Finset.single_le_sum (f := fun s ↦ ∑ n, degreeOf n (p s))
        (fun _ _ ↦ Nat.zero_le _) hs)
  have hT : ∀ s ∈ Φ.support, ∑ i, s i = d := by
    intro s hs
    rw [hΦ.degree_eq_sum_deg_support hs]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    simpa using hi
  obtain ⟨S, hS, hcnt⟩ := exists_side m d r N hN
  obtain ⟨W, hW0, hW⟩ := lang_hom d r S hd hS Φ.support p hT hr hcnt
  have hb0 : algebraMap _ (MvRatFunc (Fin m) k) (b : MvPolynomial (Fin m) k) ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.coe_ne_zero b)
  refine ⟨fun j ↦ algebraMap _ (MvRatFunc (Fin m) k) (W j), ?_, ?_⟩
  · intro h
    apply hW0
    funext j
    have := congrFun h j
    simp only [Pi.zero_apply] at this ⊢
    exact (map_eq_zero_iff _ hinj).mp this
  · have := congrArg (algebraMap _ (MvRatFunc (Fin m) k)) hW
    simp only [map_sum, map_mul, map_prod, map_pow, map_zero, hp, Algebra.smul_def,
      mul_assoc, ← Finset.mul_sum] at this
    rw [eval_eq']
    exact (mul_eq_zero.mp this).resolve_left hb0

end TsenLang

open MvPolynomial

section Lang

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Apply an `F`-linear functional `E → F` to every coefficient of a polynomial over `E`. -/
noncomputable def cmap {σ : Type*} (ℓ : E →ₗ[F] F) (P : MvPolynomial σ E) : MvPolynomial σ F :=
  ∑ m ∈ P.support, monomial m (ℓ (coeff m P))

theorem coeff_cmap {σ : Type*} (ℓ : E →ₗ[F] F) (P : MvPolynomial σ E) (m : σ →₀ ℕ) :
    coeff m (cmap ℓ P) = ℓ (coeff m P) := by
  classical
  simp only [cmap, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

theorem cmap_isHomogeneous {σ : Type*} (ℓ : E →ₗ[F] F) {P : MvPolynomial σ E} {n : ℕ}
    (hP : P.IsHomogeneous n) : (cmap ℓ P).IsHomogeneous n := by
  intro m hm
  rw [coeff_cmap] at hm
  exact hP fun h ↦ hm (by rw [h, map_zero])

theorem eval_cmap {σ : Type*} (ℓ : E →ₗ[F] F) (P : MvPolynomial σ E) (x : σ → F) :
    eval x (cmap ℓ P) = ℓ (eval (fun i ↦ algebraMap F E (x i)) P) := by
  conv_rhs => rw [P.as_sum]
  simp only [cmap, map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h : (m.prod fun n e ↦ (algebraMap F E (x n)) ^ e) =
      algebraMap F E (m.prod fun n e ↦ x n ^ e) := by
    rw [map_finsuppProd]
    simp only [map_pow]
  rw [h, ← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The entry `(i, k)` of the matrix of left multiplication, as a linear functional. -/
noncomputable def entry (b : Module.Basis ι F E) (i k : ι) : E →ₗ[F] F :=
  b.coord i ∘ₗ LinearMap.mulRight F (b k)

theorem entry_apply (b : Module.Basis ι F E) (i k : ι) (e : E) :
    entry b i k e = Algebra.leftMulMatrix b e i k := by
  simp [entry, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply]

/-- `C_1` for `F`, transported to any finite type of variables. -/
theorem c1_fintype
    (hF : ∀ (n d : ℕ) (Ψ : MvPolynomial (Fin n) F), 0 < d → Ψ.IsHomogeneous d → d < n →
      ∃ x : Fin n → F, x ≠ 0 ∧ eval x Ψ = 0)
    {σ : Type*} [Fintype σ] (d : ℕ) (Ψ : MvPolynomial σ F) (hd : 0 < d)
    (hΨ : Ψ.IsHomogeneous d) (hn : d < Fintype.card σ) :
    ∃ x : σ → F, x ≠ 0 ∧ eval x Ψ = 0 := by
  set e := Fintype.equivFin σ
  obtain ⟨w, hw0, hw⟩ := hF _ d (rename e Ψ) hd hΨ.rename_isHomogeneous hn
  refine ⟨w ∘ e, ?_, ?_⟩
  · intro h; apply hw0; funext j
    have := congrFun h (e.symm j); simpa using this
  · rwa [eval_rename] at hw

/-- Lang: a finite extension (with a basis) of a `C_1` field is `C_1`. -/
theorem lang_step (b : Module.Basis ι F E)
    (hF : ∀ (n d : ℕ) (Ψ : MvPolynomial (Fin n) F), 0 < d → Ψ.IsHomogeneous d → d < n →
      ∃ x : Fin n → F, x ≠ 0 ∧ eval x Ψ = 0)
    (d N : ℕ) (Φ : MvPolynomial (Fin N) E) (hd : 0 < d) (hΦ : Φ.IsHomogeneous d) (hN : d < N) :
    ∃ v : Fin N → E, v ≠ 0 ∧ eval v Φ = 0 := by
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  have : Nonempty ι := b.index_nonempty
  let V : Fin N → MvPolynomial (ι × Fin N) E := fun j ↦ ∑ i, C (b i) * X (i, j)
  let Ψ : MvPolynomial (ι × Fin N) E := bind₁ V Φ
  have hV : ∀ j, (V j).IsHomogeneous 1 := by
    intro j
    apply IsHomogeneous.sum
    intro i _
    simpa using (isHomogeneous_C _ (b i)).mul (isHomogeneous_X E (i, j))
  have hΨ : Ψ.IsHomogeneous d := by
    have := hΦ.eval₂ (C : E →+* MvPolynomial (ι × Fin N) E) V (fun r ↦ isHomogeneous_C _ r) hV
    rw [one_mul] at this
    exact this
  let M : Matrix ι ι (MvPolynomial (ι × Fin N) F) := Matrix.of fun i k ↦ cmap (entry b i k) Ψ
  have hM : M.det.IsHomogeneous (Fintype.card ι * d) := by
    rw [Matrix.det_apply']
    apply IsHomogeneous.sum
    intro τ _
    have h0 : IsHomogeneous
        ((((Equiv.Perm.sign τ : ℤˣ) : ℤ) : MvPolynomial (ι × Fin N) F)) 0 := by
      rw [← map_intCast (C : F →+* MvPolynomial (ι × Fin N) F)]
      exact isHomogeneous_C _ _
    have h1 := IsHomogeneous.prod (s := Finset.univ)
      (φ := fun i : ι ↦ M (τ i) i) (n := fun _ ↦ d) (fun i _ ↦ cmap_isHomogeneous _ hΨ)
    simpa using h0.mul h1
  let v : (ι × Fin N → F) → Fin N → E := fun x j ↦ ∑ i, x (i, j) • b i
  have hev : ∀ x : ι × Fin N → F, eval x M.det = Algebra.norm F (eval (v x) Φ) := by
    intro x
    have hw : eval (fun u ↦ algebraMap F E (x u)) Ψ = eval (v x) Φ := by
      have h1 : eval (fun u ↦ algebraMap F E (x u)) Ψ =
          eval (fun j ↦ eval (fun u ↦ algebraMap F E (x u)) (V j)) Φ :=
        eval₂Hom_bind₁ (RingHom.id E) _ V Φ
      rw [h1]
      refine congrArg (fun g ↦ eval g Φ) (funext fun j ↦ ?_)
      simp only [V, v, map_sum, map_mul, eval_C, eval_X, Algebra.smul_def, mul_comm]
    rw [RingHom.map_det, Algebra.norm_eq_matrix_det b, ← hw]
    congr 1
    ext i k
    simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eval_cmap,
      entry_apply]
  obtain ⟨x, hx0, hx⟩ := c1_fintype hF (Fintype.card ι * d) M.det
    (Nat.mul_pos Fintype.card_pos hd) hM (by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_lt_mul_of_pos_left hN Fintype.card_pos)
  rw [hev, Algebra.norm_eq_zero_iff] at hx
  refine ⟨v x, ?_, hx⟩
  intro hv
  apply hx0
  funext ⟨i, j⟩
  have hli := Fintype.linearIndependent_iff.mp b.linearIndependent (fun i ↦ x (i, j))
    (congrFun hv j) i
  simpa using hli

end Lang


end OMA.LangC1

namespace OMA.Dimension
open MilnorK Polynomial
open scoped IntermediateField

variable {F : Type*} [Field F]

noncomputable def push {E : Type*} [Field E] (p : ℕ) (f : F →+* E) :
    MilnorK F p →+* MilnorK E p :=
  NormRel.liftK p ((ofHom p).comp (MonoidHom.toAdditive (Units.map f.toMonoidHom)))
    (fun a b h ↦ of_mul_of_eq_zero p _ _ (by simpa using congrArg f h)) (natCast_eq_zero p)

@[simp] theorem push_of {E : Type*} [Field E] (p : ℕ) (f : F →+* E) (a : Fˣ) :
    push p f (of p a) = of p (Units.map f.toMonoidHom a) := by
  exact NormRel.liftK_of ..

theorem push_comp {E L : Type*} [Field E] [Field L] (p : ℕ) (f : F →+* E) (g : E →+* L)
    (x : MilnorK F p) : push p g (push p f x) = push p (g.comp f) x := by
  induction x using NormRel.induction p with
  | h_int => simp
  | h_of => simp; rfl
  | h_add _ _ ha hb => simp [ha,hb]
  | h_mul _ _ ha hb => simp [ha,hb]

open NormRel

theorem projection [CharZero F] (p : ℕ) (hp : p.Prime) (hi : ∃ i : F, i * i = -1)
    (π : Prim F) (x : MilnorK F p) (u : (Kap π)ˣ)
    (hx : push p (algebraMap F (Kap π)) x = 0) : x * of p (normU π u) = 0 := by
  have hneg : Odd p ∨ (p = 2 ∧ ∃ i : F, i * i = -1) :=
    hp.eq_two_or_odd'.elim (fun h ↦ Or.inr ⟨h,hi⟩) Or.inl
  obtain ⟨N,hP,hC,-⟩ := exists_transfer p (fun ρ : Prim F ↦ of_neg_one_of_alg p (Kap ρ) hneg)
    (of_neg_one_of_alg p F hneg) (of_neg_one_of_alg p (RatFunc F) hneg)
    (fun ρ σ ↦ norm_swap ρ.1 σ.1 ρ.2.1 σ.2.1) π.1.natDegree
  have proj (w : MilnorK F p) : ∀ v : MilnorK (Kap π) p,
      N π ((push p (algebraMap F (Kap π)) w) * v) = w * N π v := by
    induction w using NormRel.induction p with
    | h_int z => intro v; simp only [map_intCast, ← zsmul_eq_mul, map_zsmul]
    | h_of b => intro v; rw [push_of]; exact hP π le_rfl b v
    | h_add a b ha hb => intro v; simp only [map_add, add_mul, ha, hb]
    | h_mul a b ha hb => intro v; simp only [map_mul, mul_assoc, ha, hb]
  have h := proj x (of p u)
  rwa [hx, zero_mul, map_zero, hC π le_rfl u, eq_comm] at h

end OMA.Dimension

namespace OMA.Dimension
open MvPolynomial

def COne (F : Type*) [Field F] : Prop :=
  ∀ (n d : ℕ) (P : MvPolynomial (Fin n) F), 0 < d → P.IsHomogeneous d → d < n →
    ∃ x : Fin n → F, x ≠ 0 ∧ eval x P = 0

theorem cOne_finite {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (hf : COne F) : COne E := fun n d P hd hP hdn ↦
  LangC1.lang_step (Module.finBasis F E) hf d n P hd hP hdn

theorem cOne_mv {k : Type*} [Field k] [IsAlgClosed k] : COne (MvRatFunc (Fin 1) k) :=
  fun n d P hd hP hdn ↦ LangC1.TsenLang.tsen_lang 1 d n P hd hP (by simpa using hdn)

theorem cOne_norm {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (hf : COne F) (a : Fˣ) : ∃ y : E, Algebra.norm F y = a := by
  classical
  let ι := Fin (Module.finrank F E)
  let b := Module.finBasis F E
  let M : Matrix ι ι (MvPolynomial (Option ι) F) := fun i j ↦
    ∑ l, C (Algebra.leftMulMatrix b (b l) i j) * X (some l)
  let d := Fintype.card ι
  let P := M.det - C (a : F) * X none ^ d
  have hm (i j : ι) : (M i j).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro l _
    simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X F (some l))
  have hM : M.det.IsHomogeneous d := by
    rw [Matrix.det_apply']
    apply IsHomogeneous.sum
    intro τ _
    have h0 : IsHomogeneous ((((Equiv.Perm.sign τ : ℤˣ) : ℤ) : MvPolynomial (Option ι) F)) 0 := by
      rw [← map_intCast (C : F →+* MvPolynomial (Option ι) F)]
      exact isHomogeneous_C _ _
    simpa [d] using h0.mul (IsHomogeneous.prod (s := Finset.univ)
      (φ := fun i : ι ↦ M (τ i) i) (n := fun _ ↦ 1) (fun i _ ↦ hm _ _))
  have hP : P.IsHomogeneous d := hM.sub (by
    simpa using (isHomogeneous_C (Option ι) (a : F)).mul ((isHomogeneous_X F (none : Option ι)).pow d))
  have hd : 0 < d := by simpa [d,ι] using Module.finrank_pos (R := F) (M := E)
  obtain ⟨v,hv,he⟩ := LangC1.c1_fintype hf d P hd hP (by simp [d])
  let y : E := ∑ i, v (some i) • b i
  have hev : eval v M.det = Algebra.norm F y := by
    rw [RingHom.map_det, Algebra.norm_eq_matrix_det b]
    congr 1
    ext i j
    change (eval v) (M i j) = Algebra.leftMulMatrix b y i j
    simp [M,y,Matrix.sum_apply,Matrix.smul_apply, mul_comm]
    rfl
  have eqn : Algebra.norm F y = (a : F) * v none ^ d := by
    simpa [P,hev,sub_eq_zero] using he
  have h0 : v none ≠ 0 := by
    intro hz
    have hy : y = 0 := by simpa [hz, zero_pow hd.ne'] using eqn
    apply hv
    funext t
    cases t with
    | none => exact hz
    | some i => exact Fintype.linearIndependent_iff.mp b.linearIndependent _ hy i
  refine ⟨algebraMap F E (v none)⁻¹ * y, ?_⟩
  rw [map_mul, Algebra.norm_algebraMap, eqn]
  have hdim : Module.finrank F E = d := by simp [d,ι]
  rw [hdim,inv_pow]
  field_simp

end OMA.Dimension

namespace OMA.Dimension
open MilnorK
open scoped IntermediateField
variable {F L : Type*} [Field F] [Field L] [Algebra F L] (p : ℕ)
variable {I : Type*} [SemilatticeSup I] [Nonempty I]
variable (S : I → IntermediateField F L) (hs : Monotone S)

noncomputable abbrev transK (i j : I) (h : i ≤ j) : MilnorK (S i) p →+* MilnorK (S j) p :=
  push p (IntermediateField.inclusion (hs h)).toRingHom

local instance : DirectedSystem (fun i ↦ MilnorK (S i) p) (fun _ _ h x ↦ transK p S hs _ _ h x) where
  map_self := by
    intro i x
    induction x using NormRel.induction p with
    | h_int => exact map_intCast _ _
    | h_of a => rw [transK,push_of]; rfl
    | h_add _ _ h k => rw [map_add,h,k]
    | h_mul _ _ h k => rw [map_mul,h,k]
  map_map := by
    intro k j i hij hjk x
    exact push_comp p _ _ x


private noncomputable def uk (u : Lˣ) (i : I) (h : (u : L) ∈ S i) : (S i)ˣ :=
  Units.mk0 ⟨u,h⟩ (fun e ↦ u.ne_zero (congrArg Subtype.val e))

private noncomputable def atStage (u : Lˣ) (i : I) (h : (u : L) ∈ S i) : (DirectLimit (fun i ↦ MilnorK (S i) p) (transK p S hs)) :=
  DirectLimit.Ring.of (fun i ↦ MilnorK (S i) p) (transK p S hs) i (of p (uk S u i h))

private theorem compatible (u : Lˣ) (i j : I) (h : (u : L) ∈ S i) (h' : (u : L) ∈ S j) :
    atStage p S hs u i h = atStage p S hs u j h' := by
  have lift {i j : I} (hij : i ≤ j) (hi : (u : L) ∈ S i) :
      atStage p S hs u j (hs hij hi) = atStage p S hs u i hi := by
    unfold atStage
    rw [← DirectLimit.Ring.of_f (f := transK p S hs) hij]
    congr 1
    rw [transK, push_of]
    rfl
  exact (lift (j := i ⊔ j) le_sup_left h).symm.trans (lift le_sup_right h')

include hs in
set_option maxHeartbeats 600000 in
theorem zero_at_stage (cover : ∀ a : L, ∃ i, a ∈ S i) (x : MilnorK F p)
    (hx : push p (algebraMap F L) x = 0) :
    ∃ i, push p (algebraMap F (S i)) x = 0 := by
  classical
  let g (u : Lˣ) := atStage p S hs u (cover u).choose (cover u).choose_spec
  have hg (u : Lˣ) (i : I) (hi : (u : L) ∈ S i) : g u = atStage p S hs u i hi :=
    compatible ..
  let gen : Additive Lˣ →+ (DirectLimit (fun i ↦ MilnorK (S i) p) (transK p S hs)) := AddMonoidHom.mk' (fun u ↦ g u.toMul) (by
    intro a b
    obtain ⟨i,hi⟩ := cover (a.toMul : L)
    obtain ⟨j,hj⟩ := cover (b.toMul : L)
    let z := i ⊔ j
    have ha := hs (show i ≤ z from le_sup_left) hi
    have hb := hs (show j ≤ z from le_sup_right) hj
    change g (a.toMul * b.toMul) = g a.toMul + g b.toMul
    rw [hg _ z ((S z).mul_mem ha hb),hg _ z ha,hg _ z hb]
    unfold atStage
    rw [← map_add, ← of_mul]
    congr 2
    exact Units.ext rfl)
  have gzero : (p : (DirectLimit (fun i ↦ MilnorK (S i) p) (transK p S hs))) = 0 := by
    let i := Classical.arbitrary I
    rw [← map_natCast (DirectLimit.Ring.of (fun i ↦ MilnorK (S i) p) (transK p S hs) i),natCast_eq_zero,map_zero]
  let φ := NormRel.liftK p gen (by
    intro a b hab
    obtain ⟨i,hi⟩ := cover (a : L)
    obtain ⟨j,hj⟩ := cover (b : L)
    let z := i ⊔ j
    have ha := hs (show i ≤ z from le_sup_left) hi
    have hb := hs (show j ≤ z from le_sup_right) hj
    change g a * g b = 0
    rw [hg _ z ha,hg _ z hb]
    unfold atStage
    rw [← map_mul, of_mul_of_eq_zero, map_zero]
    exact Subtype.ext hab) gzero
  let i := Classical.arbitrary I
  have cmp (w : MilnorK F p) : φ (push p (algebraMap F L) w) =
      DirectLimit.Ring.of (fun i ↦ MilnorK (S i) p) (transK p S hs) i (push p (algebraMap F (S i)) w) := by
    induction w using NormRel.induction p with
    | h_int => simp
    | h_add _ _ ha hb => simp only [map_add,ha,hb]
    | h_mul _ _ ha hb => simp only [map_mul,ha,hb]
    | h_of a =>
      rw [push_of,push_of,NormRel.liftK_of]
      change g (Units.map (algebraMap F L).toMonoidHom a) = _
      rw [hg (Units.map (algebraMap F L).toMonoidHom a) i ((S i).algebraMap_mem a)]
      unfold atStage
      congr 2
      exact Units.ext rfl
  have hz := (cmp x).symm
  rw [hx,map_zero] at hz
  obtain ⟨j,hij,hj⟩ := (DirectLimit.exists_eq_zero (G := fun t ↦ MilnorK (S t) p) (f := transK p S hs) ⟨i, push p (algebraMap F (S i)) x⟩).mp hz
  exact ⟨j,(push_comp p (algebraMap F (S i)) (IntermediateField.inclusion (hs hij)).toRingHom x).symm.trans hj⟩

end OMA.Dimension

namespace OMA.Dimension
open MilnorK Polynomial IntermediateField
open scoped IntermediateField
variable {F : Type*} [Field F] [CharZero F]

theorem norm_coeff_extension {M : Type*} [Field M] [CharZero M] [Algebra M F]
    (P Q : M[X]) (hm : P.Monic) [Fact (Irreducible P)]
    [Fact (Irreducible (P.map (algebraMap M F)))] :
    algebraMap M F (Algebra.norm M (AdjoinRoot.mk P Q)) =
      Algebra.norm F (AdjoinRoot.mk (P.map (algebraMap M F)) (Q.map (algebraMap M F))) := by
  let Ω := AlgebraicClosure F
  apply (algebraMap F Ω).injective
  rw [← IsScalarTower.algebraMap_apply, NormRel.norm_mk_eq_prod_aroots Ω P Q hm,
    NormRel.norm_mk_eq_prod_aroots Ω _ _ (hm.map _), aroots_map]
  simp only [aeval_map_algebraMap]

theorem curve_step {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K F]
    [Algebra F Ω] [Algebra K Ω] [IsScalarTower K F Ω] (hK : COne K)
    (b : Ω) (hb : IsIntegral K b) (a : Kˣ) (p : ℕ) (hp : p.Prime)
    (hi : ∃ i : F, i * i = -1) (x : MilnorK F p)
    (hx : push p (algebraMap F F⟮b⟯) x = 0) :
    x * of p (Units.map (algebraMap K F).toMonoidHom a) = 0 := by
  classical
  have hbF : IsIntegral F b := hb.tower_top
  let P := minpoly F b
  have hdiv : P ∣ (minpoly K b).map (algebraMap K F) :=
    minpoly.dvd F b (by simp)
  have hcoeff (n : ℕ) : IsIntegral K (P.coeff n) :=
    isIntegral_coeff_of_dvd _ _ (minpoly.monic hb) (minpoly.monic hbF) hdiv n
  let M := adjoin K (P.coeffs : Set F)
  haveI : FiniteDimensional K M := finiteDimensional_adjoin fun y hy ↦ by
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hy
    exact hcoeff n
  have hsmall : P ∈ lifts (algebraMap M F) := (lifts_iff_coeffs_subset_range _).mpr (by
    intro y hy; exact ⟨⟨y, subset_adjoin K _ hy⟩, rfl⟩)
  obtain ⟨q,hq⟩ := (mem_lifts _).mp hsmall
  have hm : q.Monic := monic_map_iff.mp (by rw [hq]; exact minpoly.monic hbF)
  have ir : Irreducible (q.map (algebraMap M F)) := by rw [hq]; exact minpoly.irreducible hbF
  letI : Fact (Irreducible q) := ⟨Monic.irreducible_of_irreducible_map (algebraMap M F) q hm ir⟩
  letI : FiniteDimensional M (AdjoinRoot q) := (AdjoinRoot.powerBasis hm.ne_zero).finite
  let aM := Units.map (algebraMap K M).toMonoidHom a
  obtain ⟨y,hy⟩ := cOne_norm (E := AdjoinRoot q) (cOne_finite hK) aM
  obtain ⟨r,rfl⟩ := AdjoinRoot.mk_surjective y
  letI : Fact (Irreducible (q.map (algebraMap M F))) := ⟨ir⟩
  have hbase := norm_coeff_extension (F := F) q r hm
  rw [hy] at hbase
  have hval := hbase.trans (congrArg (fun t : F[X] ↦ Algebra.norm F (AdjoinRoot.mk t (r.map (algebraMap M F)))) hq)
  let π : NormRel.Prim F := ⟨P,minpoly.monic hbF,minpoly.irreducible hbF⟩
  letI : Fact (Irreducible P) := ⟨minpoly.irreducible hbF⟩
  letI : FiniteDimensional F (AdjoinRoot P) := (AdjoinRoot.powerBasis (minpoly.ne_zero hbF)).finite
  let v := AdjoinRoot.mk P (r.map (algebraMap M F))
  have hv : v ≠ 0 := by
    intro hz
    apply (Units.map (algebraMap K F).toMonoidHom a).ne_zero
    change algebraMap M F (aM : M) = 0
    rw [hval]; change Algebra.norm F v = 0; simp [hz]
  have he : NormRel.normU π (Units.mk0 v hv) = Units.map (algebraMap K F).toMonoidHom a :=
    Units.ext hval.symm
  rw [← he]
  apply projection p hp hi π x (Units.mk0 v hv)
  let e := (adjoinRootEquivAdjoin F hbF).symm
  have eq : e.toRingHom.comp (algebraMap F F⟮b⟯) = algebraMap F (NormRel.Kap π) :=
    RingHom.ext e.commutes
  rw [← eq, ← push_comp, hx, map_zero]

end OMA.Dimension

namespace OMA.Dimension
open IntermediateField MilnorK
open scoped IntermediateField

theorem descend {K F Ω : Type*} [Field K] [CharZero K] [Field F] [CharZero F] [Field Ω]
    [Algebra K F] [Algebra F Ω] [Algebra K Ω] [IsScalarTower K F Ω]
    (hK : COne K) (T : Set Ω) (hT : ∀ t ∈ T, IsIntegral K t)
    (a : Kˣ) (p : ℕ) (hp : p.Prime) (hi : ∃ i : F, i * i = -1) (x : MilnorK F p)
    (hx : push p (algebraMap F (adjoin F T)) x = 0) :
    x * of p (Units.map (algebraMap K F).toMonoidHom a) = 0 := by
  classical
  let L := adjoin F T
  let U (i : Finset T) := adjoin F (Subtype.val '' (i : Set T))
  let S (i : Finset T) := (U i).comap L.val
  have mono : Monotone S := fun i j hij _ he ↦
    adjoin.mono F _ _ (Set.image_mono hij) he
  have cover (y : L) : ∃ i, y ∈ S i := by
    obtain ⟨v,hv,hy⟩ := exists_finset_of_mem_adjoin y.property
    let i := v.attach.image fun t ↦ (⟨t.1,hv t.2⟩ : T)
    refine ⟨i, adjoin.mono F _ _ ?_ hy⟩
    intro t ht
    exact ⟨⟨t,hv ht⟩,Finset.mem_image.mpr ⟨⟨t,ht⟩,Finset.mem_attach _ _,rfl⟩,rfl⟩
  obtain ⟨i,hx'⟩ := zero_at_stage p S mono cover x hx
  let v := i.image (Subtype.val : T → Ω)
  let B := adjoin K (v : Set Ω)
  haveI : FiniteDimensional K B := finiteDimensional_adjoin fun y hy ↦ by
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hy
    exact hT _ t.2
  obtain ⟨b,hb⟩ := Field.exists_primitive_element K B
  have hB : B = K⟮(b : Ω)⟯ := by
    have h := congrArg IntermediateField.lift hb
    simpa [lift_adjoin] using h.symm
  have hU : U i ≤ F⟮(b : Ω)⟯ := by
    calc U i = adjoin F (B : Set Ω) := by simp [U,B,v,Finset.coe_image]
         _ = F⟮(b : Ω)⟯ := (congrArg (fun B' : IntermediateField K Ω ↦ adjoin F (B' : Set Ω)) hB).trans (by simp)
         _ ≤ _ := le_rfl
  let f : S i →+* F⟮(b : Ω)⟯ := (IntermediateField.inclusion hU).toRingHom.comp
    ((L.val.toRingHom.comp (S i).val.toRingHom).codRestrict (U i).toSubring (fun y ↦ y.2))
  have ze : push p (algebraMap F F⟮(b : Ω)⟯) x = 0 := by
    have hf : f.comp (algebraMap F (S i)) = algebraMap F F⟮(b : Ω)⟯ := rfl
    rw [← hf, ← push_comp, hx', map_zero]
  exact curve_step hK _ (isIntegral_iff.mp (Algebra.IsIntegral.isIntegral b)) a p hp hi x ze
end OMA.Dimension

namespace OMA.Dimension
open MilnorK IntermediateField
open scoped IntermediateField
open MvPolynomial
theorem cOne_equiv {F L : Type*} [Field F] [Field L] (e : F ≃+* L) (hf : COne F) : COne L := by
  intro n d P hd hP hdn
  obtain ⟨x,hx,he⟩ := hf n d (MvPolynomial.map e.symm.toRingHom P) hd (hP.map _) hdn
  refine ⟨e ∘ x,fun h ↦ hx (funext fun i ↦ e.injective (by simpa using congrFun h i)),?_⟩
  have h := congrArg e he
  rw [← RingEquiv.coe_toRingHom, MvPolynomial.eval₂_comp, MvPolynomial.eval₂_map] at h
  simpa [RingHom.comp_id] using h

theorem mv_trdeg (k : Type) [Field k] (m : ℕ) : Algebra.trdeg k (MvRatFunc (Fin m) k) = m := by
  let R := MvPolynomial (Fin m) k
  let E := MvRatFunc (Fin m) k
  haveI : Algebra.IsAlgebraic R E := IsLocalization.isAlgebraic E (nonZeroDivisors R)
  have h := trdeg_add_eq k R (A := E)
  rw [trdeg_eq_zero (R := R) (A := E),add_zero] at h
  rw [← h]; simp [R,MvPolynomial.trdeg_of_isDomain]

theorem curve_field {k F : Type} [Field k] [Field F] [IsAlgClosed k] [Algebra k F] (a : F)
    (ha : Transcendental k a) : COne k⟮a⟯ ∧ Algebra.trdeg k k⟮a⟯ = 1 := by
  have hi : AlgebraicIndependent k (fun _ : Fin 1 ↦ a) := algebraicIndependent_unique_type_iff.mpr ha
  have hr : Set.range (fun _ : Fin 1 ↦ a) = {a} := Set.range_const
  let e := hi.aevalEquivField.trans (IntermediateField.equivOfEq (congrArg (adjoin k) hr))
  exact ⟨cOne_equiv e.toRingEquiv cOne_mv,e.trdeg_eq.symm.trans (mv_trdeg k 1)⟩

theorem constant_of {k E : Type} [Field k] [Field E] [Algebra k E] [IsAlgClosed k]
    (p : ℕ) (hp : p.Prime) (a : Eˣ) (ha : IsAlgebraic k (a : E)) : of p a = 0 := by
  have hmem := mem_algebraicClosure_iff.mpr ha
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k E), mem_bot] at hmem
  obtain ⟨c,hc⟩ := hmem
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq c hp.pos
  have he : (algebraMap k E z) ^ p = (a : E) := by rw [← map_pow,hz,hc]
  have hn : algebraMap k E z ≠ 0 := fun h ↦ a.ne_zero (by rw [← he,h,zero_pow hp.ne_zero])
  have hu : a = Units.mk0 _ hn ^ p := Units.ext he.symm
  rw [hu,of_pow,NormRel.nsmul_p]

end OMA.Dimension

namespace OMA.Dimension
open MilnorK IntermediateField
open scoped IntermediateField

theorem higher_symbol (p : ℕ) (hp : p.Prime) (n : ℕ) :
    ∀ (k F : Type) [Field k] [Field F] [CharZero k] [CharZero F] [IsAlgClosed k] [Algebra k F],
    ∀ (l : List Fˣ), l.length = n → Algebra.trdeg k F < n → (l.map (of p)).prod = 0 := by
  induction n with
  | zero => intro k F _ _ _ _ _ _ l hl h; simp at h
  | succ n ih =>
    intro k F _ _ _ _ _ _ l hl h
    classical
    rcases l.eq_nil_or_concat' with rfl | ⟨s,a,rfl⟩
    · simp at hl
    have hs : s.length = n := by simpa using hl
    simp only [List.map_append,List.map_cons,List.map_nil,List.prod_append,List.prod_cons,
      List.prod_nil,mul_one]
    by_cases ha : IsAlgebraic k (a : F)
    · rw [constant_of p hp a ha, mul_zero]
    let K := k⟮(a : F)⟯
    obtain ⟨hK,hr⟩ := curve_field (k := k) (a : F) ha
    let Ω := AlgebraicClosure F
    let A := algebraicClosure K Ω
    let L := adjoin F (A : Set Ω)
    let j : A →+* L := A.val.toRingHom.codRestrict L.toSubring (fun y ↦ subset_adjoin F _ y.2)
    letI : Algebra A L := j.toAlgebra
    haveI : IsScalarTower A L Ω := IsScalarTower.of_algebraMap_eq' rfl
    letI : IsAlgClosed A := IsAlgClosure.isAlgClosed K
    have ht : Algebra.trdeg A L ≤ Algebra.trdeg A Ω :=
      trdeg_le_of_injective (IsScalarTower.toAlgHom A L Ω) (RingHom.injective _)
    haveI : FaithfulSMul K A := (faithfulSMul_iff_algebraMap_injective K A).mpr (RingHom.injective _)
    haveI : IsScalarTower K A Ω := IsScalarTower.of_algebraMap_eq' rfl
    have h1 : Algebra.trdeg K Ω = Algebra.trdeg A Ω := by
      have hh := trdeg_add_eq K A (A := Ω)
      simpa only [trdeg_eq_zero (R := K) (A := A),zero_add] using hh.symm
    have h2 : Algebra.trdeg k Ω = Algebra.trdeg k F := by
      have hh := trdeg_add_eq k F (A := Ω)
      simpa only [trdeg_eq_zero (R := F) (A := Ω),add_zero] using hh.symm
    have h3 := trdeg_add_eq k K (A := Ω)
    change Algebra.trdeg k K = 1 at hr
    rw [hr, h1, h2] at h3
    have hdim : Algebra.trdeg A L < n := by
      apply lt_of_not_ge
      intro hbad
      have hh := add_le_add_left (hbad.trans ht) (1 : Cardinal)
      rw [add_comm (Algebra.trdeg A Ω) 1,h3] at hh
      exact h.not_ge (by simpa [Nat.cast_succ, add_comm] using hh)
    let aK : Kˣ := Units.mk0 (⟨a,mem_adjoin_simple_self k _⟩ : K)
      (fun e ↦ a.ne_zero (congrArg Subtype.val e))
    have hi : ∃ i : F, i * i = -1 := by
      obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (by decide : 0 < 2)
      exact ⟨algebraMap k F z,by simpa [← map_mul, ← sq] using congrArg (algebraMap k F) hz⟩
    have hz := ih A L (s.map (Units.map (algebraMap F L).toMonoidHom)) (by simpa using hs) hdim
    have hx : push p (algebraMap F L) (s.map (of p)).prod = 0 := by
      simpa only [map_list_prod,List.map_map,Function.comp_def,push_of] using hz
    have hh := descend (F := F) hK (A : Set Ω) (fun t ht ↦ mem_algebraicClosure_iff'.mp ht)
      aK p hp hi (s.map (of p)).prod hx
    have he : Units.map (algebraMap K F).toMonoidHom aK = a := Units.ext rfl
    rwa [he] at hh
end OMA.Dimension

theorem OMA.solution : type_of% @SymbolLengthMilnorKTheory.symbol_length_problem.variants.zero_mem_of_lt := by
  intro m n p hmn hp
  rw [MilnorK.zero_mem_symbolLengthBounds_iff, eq_bot_iff, MilnorK.grade, AddSubgroup.closure_le]
  rintro _ ⟨a,rfl⟩
  have h := OMA.Dimension.higher_symbol p hp n ℂ (MvRatFunc (Fin m) ℂ) (List.ofFn a)
    (by simp) (by rw [OMA.Dimension.mv_trdeg]; exact_mod_cast hmn)
  simpa [MilnorK.symbol,List.map_ofFn,Function.comp_def] using h
