import OMAStatements.S_mo_425925

/-!
# A Jacobi-sum proof of the cubic obstruction

Shatrov's discriminant reduction converts the equation into a norm identity
in the Eisenstein integers. The Jacobi sum supplies the special cubic-residue
criterion at 2, and prime-power descent then gives the contradiction.

Shatrov's proof: https://mathoverflow.net/a/463354
-/

namespace Proof_S_mo_425925

open QuadraticAlgebra
open scoped BigOperators

abbrev E (R : Type*) [CommRing R] := QuadraticAlgebra R (-1) (-1)

def changeRing {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    E R →+* E S where
  toFun z := ⟨f z.re, f z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

@[simp] lemma changeRing_re {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (z : E R) : (changeRing f z).re = f z.re := rfl

@[simp] lemma changeRing_im {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (z : E R) : (changeRing f z).im = f z.im := rfl

abbrev red (p : ℕ) : E ℤ →+* E (ZMod p) := changeRing (Int.castRingHom _)

lemma norm_formula {R : Type*} [CommRing R] (z : E R) :
    norm z = z.re ^ 2 - z.re * z.im + z.im ^ 2 := by
  rw [norm_def]
  ring

lemma norm_nonneg (z : E ℤ) : 0 ≤ norm z := by
  rw [norm_formula]
  nlinarith [sq_nonneg (z.re - z.im), sq_nonneg z.re, sq_nonneg z.im]

lemma norm_same (z : E ℤ) : (norm z).natAbs = norm z := by
  exact Int.natAbs_of_nonneg (norm_nonneg z)

lemma self_mul_star {R : Type*} [CommRing R] (z : E R) :
    z * star z = QuadraticAlgebra.C (norm z) :=
  (algebraMap_norm_eq_mul_star z).symm

lemma changeRing_star {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (z : E R) : changeRing f (star z) = star (changeRing f z) := by
  ext <;> simp

lemma omega_sq {R : Type*} [CommRing R] :
    (QuadraticAlgebra.omega : E R) ^ 2 = ⟨-1, -1⟩ := by
  rw [pow_two, omega_mul_omega_eq_mk]

lemma omega_cube {R : Type*} [CommRing R] :
    (QuadraticAlgebra.omega : E R) ^ 3 = 1 := by
  rw [pow_succ, omega_sq]
  ext <;> simp

lemma root3_prime {R : Type*} [CommMonoid R] {r : R} (hc : r ^ 3 = 1)
    (hne : r ≠ 1) : IsPrimitiveRoot r 3 := by
  have h := orderOf_dvd_of_pow_eq_one hc
  rcases (Nat.dvd_prime Nat.prime_three).mp h with h | h
  · exact (hne (orderOf_eq_one_iff.mp h)).elim
  · exact h ▸ IsPrimitiveRoot.orderOf r

lemma omega_primitive : IsPrimitiveRoot (QuadraticAlgebra.omega : E ℤ) 3 :=
  root3_prime omega_cube (by
    intro h
    have := congrArg QuadraticAlgebra.im h
    norm_num at this)

lemma cube_one_cases (z : E ℤ) (h : z ^ 3 = 1) :
    z = 1 ∨ z = QuadraticAlgebra.omega ∨ z = ⟨-1, -1⟩ := by
  let : Fact (∀ r : ℚ, r ^ 2 ≠ (-1 : ℚ) + (-1 : ℚ) * r) :=
    ⟨fun r hr => by nlinarith [sq_nonneg (r + 1 / 2)]⟩
  let f : E ℤ →+* E ℚ := changeRing (Int.castRingHom _)
  have hf : Function.Injective f := by
    intro x y hxy
    ext
    · have := congrArg QuadraticAlgebra.re hxy
      simp [f] at this
      exact this
    · have := congrArg QuadraticAlgebra.im hxy
      simp [f] at this
      exact this
  obtain ⟨i, hi, he⟩ := (omega_primitive.map_of_injective hf).eq_pow_of_pow_eq_one
    (show (f z) ^ 3 = 1 by rw [← map_pow, h, map_one])
  have hz := hf (by rw [map_pow, he] : f ((QuadraticAlgebra.omega : E ℤ) ^ i) = f z)
  interval_cases i
  · left
    simpa using hz.symm
  · right; left
    simpa using hz.symm
  · right; right
    simpa only [omega_sq] using hz.symm

def imModThree : E ℤ →+ ZMod 3 where
  toFun z := z.im
  map_zero' := by simp
  map_add' x y := by simp

def augModThree : E ℤ →+* ZMod 3 where
  toFun z := (z.re : ZMod 3) + z.im
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [re_mul, im_mul, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one]
    have hz : (3 : ZMod 3) = 0 := by decide
    linear_combination (- (y.im : ZMod 3) * x.im) * hz

lemma aug_cube_one (z : E ℤ) (h : z ^ 3 = 1) : augModThree z = 1 := by
  rcases cube_one_cases z h with h | h | h <;> subst z <;> decide

/-- On elements of augmentation one, the second coordinate adds modulo three. -/
lemma imModThree_mul {a b : E ℤ} (ha : augModThree a = 1) (hb : augModThree b = 1) :
    imModThree (a * b) = imModThree a + imModThree b := by
  change (a.re : ZMod 3) + a.im = 1 at ha
  change (b.re : ZMod 3) + b.im = 1 at hb
  change ((a * b).im : ZMod 3) = (a.im : ZMod 3) + b.im
  simp only [im_mul, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one]
  have hz : (3 : ZMod 3) = 0 := by decide
  linear_combination (b.im : ZMod 3) * ha + (a.im : ZMod 3) * hb -
    ((a.im : ZMod 3) * b.im) * hz

lemma imModThree_prod {ι : Type*} (s : Finset ι) (f : ι → E ℤ)
    (h : ∀ i ∈ s, augModThree (f i) = 1) :
    imModThree (∏ i ∈ s, f i) = ∑ i ∈ s, imModThree (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, augModThree (f i) = 1 := fun i hi => h _ (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, imModThree_mul (h _ (Finset.mem_insert_self _ _)),
      ih hs]
    rw [map_prod]
    exact Finset.prod_eq_one hs

/-- The Jacobi sum is scalar modulo three. The product of its nonzero terms is one. -/
lemma jacobi_primary {F : Type*} [Field F] [Fintype F] (χ : MulChar F (E ℤ))
    (hc : χ ^ 3 = 1) : imModThree (jacobiSum χ χ) = 0 := by
  classical
  let s : Finset F := Finset.univ.filter (fun x => x ≠ 0 ∧ x ≠ 1)
  have hs (x : F) : x ∈ s ↔ x ≠ 0 ∧ x ≠ 1 := by simp [s]
  have hprod : (∏ x ∈ s, x * (1 - x)) = 1 := by
    have hflip : (∏ x ∈ s, (1 - x)) = (∏ x ∈ s, x) := by
      apply Finset.prod_bij (fun x _ => 1 - x)
      · intro x hx
        rw [hs] at hx ⊢
        constructor <;> intro he
        · exact hx.2 (by linear_combination -he)
        · exact hx.1 (by linear_combination -he)
      · intro a _ b _ hab
        exact sub_right_injective hab
      · intro b hb
        refine ⟨1 - b, (hs _).2 ⟨?_, ?_⟩, by ring⟩
        · intro he
          exact ((hs _).1 hb).2 (by linear_combination -he)
        · intro he
          exact ((hs _).1 hb).1 (by linear_combination -he)
      · intros
        rfl
    rw [Finset.prod_mul_distrib, hflip, ← Finset.prod_mul_distrib]
    refine Finset.prod_involution (fun x _ => x⁻¹) ?_ ?_ ?_ ?_
    · intro x hx
      rw [← mul_mul_mul_comm, mul_inv_cancel₀ ((hs _).1 hx).1, one_mul]
    · intro x _ hx he
      apply hx
      have H := mul_inv_cancel₀ ((hs x).1 (by assumption)).1
      rwa [he] at H
    · intro x hx
      rw [hs] at hx ⊢
      simpa using hx
    · intros
      simp
  have hsum : jacobiSum χ χ = ∑ x ∈ s, χ (x * (1 - x)) := by
    unfold jacobiSum
    simp only [map_mul]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x _ hx
    change x ∉ s at hx
    simp only [hs, not_and_or, not_ne_iff] at hx
    rcases hx with rfl | rfl <;> simp [MulChar.map_zero]
  rw [hsum, map_sum, ← imModThree_prod]
  · rw [← map_prod, hprod, map_one]
    rfl
  · intro x hx
    apply aug_cube_one
    have hx' : x * (1 - x) ≠ 0 := mul_ne_zero ((hs _).1 hx).1
      (sub_ne_zero.mpr (Ne.symm ((hs _).1 hx).2))
    have H := congrArg (fun ψ : MulChar F (E ℤ) => ψ (x * (1 - x))) hc
    rw [χ.pow_apply' (by decide : (3 : ℕ) ≠ 0), MulChar.one_apply (isUnit_iff_ne_zero.mpr hx')] at H
    exact H

lemma char_cube {F : Type*} [Field F] (χ : MulChar F (E ℤ)) (hc : χ ^ 3 = 1)
    {x : F} (hx : x ≠ 0) : χ x ^ 3 = 1 := by
  rw [← χ.pow_apply' (by decide : (3 : ℕ) ≠ 0), hc, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]

/-- Pair each term at x with the term at 1 - x in characteristic two. -/
lemma jacobi_mod_two {F : Type*} [Field F] [Fintype F]
    (χ : MulChar F (E ℤ)) (hc : χ ^ 3 = 1)
    (hne : (2 : F) ≠ 0) (h2 : ∃ u : F, u ^ 3 = 2) :
    red 2 (jacobiSum χ χ) = 1 := by
  classical
  let a : F := (2 : F)⁻¹
  have ha : 1 - a = a := by
    have H : 2 * a = 1 := mul_inv_cancel₀ hne
    linear_combination -H
  let s : Finset F := Finset.univ.erase a
  let f (x : F) := red 2 (χ x * χ (1 - x))
  have hsum : (∑ x ∈ s, f x) = 0 := by
    refine Finset.sum_involution (fun x _ => 1 - x) ?_ ?_ ?_ ?_
    · intro x _
      have hxx : 1 - (1 - x) = x := by ring
      have htwo : (2 : E (ZMod 2)) = 0 := by
        ext <;> decide
      show f x + f (1 - x) = 0
      rw [show f (1 - x) = f x by simp [f, hxx, mul_comm], ← two_mul, htwo, zero_mul]
    · intro x hx _ hfix
      have H : (2 : F) * x = 1 := by linear_combination -hfix
      have hxa : x = a := by
        change x = (2 : F)⁻¹
        rw [← one_div, eq_div_iff hne]
        rwa [mul_comm]
      exact (Finset.ne_of_mem_erase hx) hxa
    · intro x hx
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_univ _⟩
      intro he
      exact Finset.ne_of_mem_erase hx (by linear_combination ha - he)
    · intros
      ring
  have hf : f a = 1 := by
    obtain ⟨u, hu⟩ := h2
    have hnu : u ≠ 0 := by
      intro hu0
      simp [hu0, hne.symm] at hu
    have hau : a = u⁻¹ ^ 3 := by rw [inv_pow, hu]
    dsimp only [f]
    rw [ha, hau, map_pow, char_cube χ hc (inv_ne_zero hnu), one_mul, map_one]
  have H := Finset.sum_erase_add Finset.univ f (Finset.mem_univ a)
  rw [hsum, hf, zero_add] at H
  rw [jacobiSum, map_sum]
  exact H.symm

lemma star_cube_one (z : E ℤ) (h : z ^ 3 = 1) : star z * z = 1 := by
  rcases cube_one_cases z h with h | h | h
  all_goals
    subst z
    ext <;> norm_num

lemma jacobi_norm {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) (E ℤ))
    (hc : χ ^ 3 = 1) (hn : χ ≠ 1) : norm (jacobiSum χ χ) = (p : ℤ) := by
  let : Fact (∀ r : ℚ, r ^ 2 ≠ (-1 : ℚ) + (-1 : ℚ) * r) :=
    ⟨fun r hr => by nlinarith [sq_nonneg (r + 1 / 2)]⟩
  let f : E ℤ →+* E ℚ := changeRing (Int.castRingHom _)
  have hf : Function.Injective f := by
    intro x y hxy
    ext
    · have := congrArg QuadraticAlgebra.re hxy
      simpa [f] using this
    · have := congrArg QuadraticAlgebra.im hxy
      simpa [f] using this
  have hs : star χ = χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    apply MulChar.ext
    intro u
    simp only [MulChar.mul_apply, MulChar.star_apply, MulChar.one_apply_coe]
    exact star_cube_one _ (char_cube χ hc (Units.ne_zero u))
  let ψ := χ.ringHomComp f
  have hp : ψ ≠ 1 := (MulChar.ringHomComp_ne_one_iff hf).mpr hn
  have hp3 : ψ ^ 3 = 1 := by
    apply MulChar.ext
    intro u
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, MulChar.ringHomComp_apply, ← map_pow,
      char_cube χ hc (Units.ne_zero u), map_one]
  have hp2 : ψ * ψ ≠ 1 := by
    intro h
    apply hp
    simpa [pow_succ, pow_two, h] using hp3
  have hchar : ringChar (E ℚ) ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact (Fact.out : p.Prime).ne_zero.symm
  have H := jacobiSum_mul_jacobiSum_inv hchar hp hp hp2
  have hstar : star (jacobiSum χ χ) = jacobiSum χ⁻¹ χ⁻¹ := by
    change (starRingEnd (E ℤ)) (jacobiSum χ χ) = _
    rw [← jacobiSum_ringHomComp χ χ (starRingEnd (E ℤ))]
    change jacobiSum (star χ) (star χ) = _
    rw [hs]
  have hJ : f (jacobiSum χ χ * star (jacobiSum χ χ)) = f (p : E ℤ) := by
    rw [hstar, map_mul, ← jacobiSum_ringHomComp χ χ f, ← jacobiSum_ringHomComp χ⁻¹ χ⁻¹ f,
      ← MulChar.ringHomComp_inv, map_natCast]
    simpa [ψ, ZMod.card] using H
  have hJ' := hf hJ
  rw [self_mul_star] at hJ'
  exact congrArg QuadraticAlgebra.re hJ'

/-- A split prime has a norm-p generator given by a cubic Jacobi sum. -/
lemma prime_generator {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (h3 : 3 ∣ p - 1) :
    ∃ j : E ℤ, norm j = p ∧ imModThree j = 0 ∧
      ((∃ u : ZMod p, u ^ 3 = 2) → red 2 j = 1) := by
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod p) (by simpa [ZMod.card] using h3)
    omega_primitive
  have hχ3 : χ ^ 3 = 1 := hχ ▸ pow_orderOf_eq_one χ
  have hn : χ ≠ 1 := by
    intro he
    rw [he, orderOf_one] at hχ
    omega
  refine ⟨jacobiSum χ χ, jacobi_norm χ hχ3 hn, jacobi_primary χ hχ3, ?_⟩
  apply jacobi_mod_two χ hχ3
  intro h
  have hp := (Fact.out : p.Prime).two_le
  have h' : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
  exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) h') hp)

def natNorm : E ℤ →* ℕ where
  toFun z := (norm z).natAbs
  map_one' := by simp
  map_mul' x y := by simp [Int.natAbs_mul]

@[simp] lemma coe_natNorm (z : E ℤ) : (natNorm z : ℤ) = norm z := norm_same z

lemma norm_red (p : ℕ) (z : E ℤ) :
    norm (red p z) = (natNorm z : ZMod p) := by
  rw [← Int.cast_natCast, coe_natNorm, norm_formula, norm_formula]
  simp

def evaluate {R : Type*} [CommRing R] (r : R) (hr : r ^ 2 + r + 1 = 0) : E ℤ →+* R where
  toFun z := (z.re : R) + z.im * r
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [re_mul, im_mul, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one]
    linear_combination -((x.im : R) * y.im) * hr

@[simp] lemma evaluate_apply {R : Type*} [CommRing R] (r : R) (hr : r ^ 2 + r + 1 = 0)
    (z : E ℤ) : evaluate r hr z = (z.re : R) + z.im * r := rfl

lemma conjugate_root {R : Type*} [CommRing R] {r : R} (hr : r ^ 2 + r + 1 = 0) :
    (-1 - r) ^ 2 + (-1 - r) + 1 = 0 := by
  linear_combination hr

lemma evaluate_star {R : Type*} [CommRing R] {r : R} (hr : r ^ 2 + r + 1 = 0)
    (z : E ℤ) : evaluate r hr (star z) = evaluate (-1 - r) (conjugate_root hr) z := by
  simp
  ring

lemma evaluate_mul_conj {R : Type*} [CommRing R] {r : R} (hr : r ^ 2 + r + 1 = 0)
    (z : E ℤ) :
    evaluate r hr z * evaluate (-1 - r) (conjugate_root hr) z = (natNorm z : R) := by
  rw [← evaluate_star hr z, ← map_mul, self_mul_star]
  change ((norm z : ℤ) : R) + ((0 : ℤ) : R) * r = _
  rw [Int.cast_zero, zero_mul, add_zero, ← coe_natNorm z, Int.cast_natCast]

lemma root_separated {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) {r : ZMod p}
    (hr : r ^ 2 + r + 1 = 0) : r ≠ -1 - r := by
  intro he
  have hthree : (3 : ZMod p) = 0 := by linear_combination 4 * hr - (2 * r + 1) * he
  have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp hthree
  exact hp3 ((Nat.dvd_prime Nat.prime_three).mp hd |>.resolve_left (Fact.out : p.Prime).ne_one)

lemma root_of_norm_zero {p : ℕ} [Fact p.Prime] {α : E ℤ}
    (hα : red p α ≠ 0) (hd : p ∣ natNorm α) :
    ∃ (r : ZMod p) (hr : r ^ 2 + r + 1 = 0), evaluate r hr α = 0 := by
  let a : ZMod p := α.re
  let b : ZMod p := α.im
  have hnorm : a ^ 2 - a * b + b ^ 2 = 0 := by
    simpa only [norm_formula, changeRing_re, changeRing_im, Int.coe_castRingHom, a, b] using
      (norm_red p α).trans ((ZMod.natCast_eq_zero_iff _ _).2 hd)
  have hb : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb] using hnorm
    apply hα
    exact QuadraticAlgebra.ext (by simpa using ha) (by simpa using hb)
  let r := -a / b
  have hr : r ^ 2 + r + 1 = 0 := by
    dsimp [r]
    field_simp [hb]
    linear_combination hnorm
  refine ⟨r, hr, ?_⟩
  change a + b * (-a / b) = 0
  field_simp [hb]
  ring

lemma eval_conjugate_ne_zero {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3)
    {r : ZMod p} (hr : r ^ 2 + r + 1 = 0) {α : E ℤ}
    (hα : red p α ≠ 0) (he : evaluate r hr α = 0) :
    evaluate (-1 - r) (conjugate_root hr) α ≠ 0 := by
  intro he'
  simp only [evaluate_apply] at he he'
  have hb : (α.im : ZMod p) * (r - (-1 - r)) = 0 := by linear_combination he - he'
  have hbi : (α.im : ZMod p) = 0 :=
    (mul_eq_zero.mp hb).resolve_right (sub_ne_zero.mpr (root_separated hp3 hr))
  have hre : (α.re : ZMod p) = 0 := by simpa [hbi] using he
  exact hα (QuadraticAlgebra.ext (by simpa using hre) (by simpa using hbi))

/-- Vanishing at one root implies divisibility by the corresponding generator. -/
lemma divides_of_evaluate {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3)
    {r : ZMod p} (hr : r ^ 2 + r + 1 = 0)
    {α β : E ℤ} (hβ : norm β = (p : ℤ))
    (ha : evaluate r hr α = 0) (hb : evaluate r hr β = 0) : ∃ γ : E ℤ, α = β * γ := by
  let u := α * star β
  have hu : evaluate r hr u = 0 := by
    change evaluate r hr (α * star β) = 0
    rw [map_mul, ha, zero_mul]
  have hu' : evaluate (-1 - r) (conjugate_root hr) u = 0 := by
    simp only [u, map_mul, evaluate_star, show -1 - (-1 - r) = r by ring, hb, mul_zero]
  have hred : red p u = 0 := by
    by_contra h
    exact eval_conjugate_ne_zero hp3 hr h hu hu'
  have hre : (u.re : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.re hred
  have him : (u.im : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.im hred
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u.re p).mp hre
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u.im p).mp him
  let γ : E ℤ := ⟨a, b⟩
  have hγ : QuadraticAlgebra.C (p : ℤ) * γ = u := by
    rw [C_mul_eq_smul]
    ext <;> simp [γ, ha, hb]
  have H : QuadraticAlgebra.C (p : ℤ) * α = QuadraticAlgebra.C (p : ℤ) * (β * γ) := by
    calc
      _ = (β * star β) * α := by rw [self_mul_star, hβ]
      _ = β * u := by dsimp [u]; ring
      _ = _ := by rw [← hγ]; ring
  rw [C_mul_eq_smul, C_mul_eq_smul] at H
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨γ, QuadraticAlgebra.ext ?_ ?_⟩
  · have h := congrArg QuadraticAlgebra.re H
    simp only [re_smul, smul_eq_mul] at h
    exact mul_left_cancel₀ hp h
  · have h := congrArg QuadraticAlgebra.im H
    simp only [im_smul, smul_eq_mul] at h
    exact mul_left_cancel₀ hp h

/-- Primitivity keeps the same root when extracting successive factors above p. -/
lemma extract_power {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) {r : ZMod p}
    (hr : r ^ 2 + r + 1 = 0) {β : E ℤ} (hβ : norm β = (p : ℤ))
    (hb : evaluate r hr β = 0) (k : ℕ) {α : E ℤ}
    (ha : evaluate (-1 - r) (conjugate_root hr) α ≠ 0) (hd : p ^ k ∣ natNorm α) :
    ∃ γ : E ℤ, α = β ^ k * γ := by
  induction k generalizing α with
  | zero => exact ⟨α, by simp⟩
  | succ k ih =>
    have hp : p ∣ natNorm α := dvd_trans (dvd_pow_self p (by omega)) hd
    have hm := evaluate_mul_conj hr α
    rw [(ZMod.natCast_eq_zero_iff _ _).2 hp] at hm
    have hzero := (mul_eq_zero.mp hm).resolve_right ha
    obtain ⟨δ, hδ⟩ := divides_of_evaluate hp3 hr hβ hzero hb
    have hδ' : evaluate (-1 - r) (conjugate_root hr) δ ≠ 0 := by
      intro h
      apply ha
      rw [hδ, map_mul, h, mul_zero]
    have hnb : natNorm β = p := by
      exact_mod_cast (coe_natNorm β).trans hβ
    have hd' : p ^ k ∣ natNorm δ := by
      rw [hδ, map_mul, hnb, pow_succ'] at hd
      exact Nat.dvd_of_mul_dvd_mul_left (Fact.out : p.Prime).pos hd
    obtain ⟨γ, hγ⟩ := ih hδ' hd'
    exact ⟨γ, by rw [hδ, hγ, pow_succ', mul_assoc]⟩

lemma primary_mul {a b : E ℤ} (ha : imModThree a = 0) (hb : imModThree b = 0) :
    imModThree (a * b) = 0 := by
  change (a.im : ZMod 3) = 0 at ha
  change (b.im : ZMod 3) = 0 at hb
  change ((a * b).im : ZMod 3) = 0
  simp [im_mul, ha, hb]

lemma primary_pow {a : E ℤ} (ha : imModThree a = 0) (k : ℕ) :
    imModThree (a ^ k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [pow_succ] using primary_mul ih ha

lemma primary_of_mul_left {a b : E ℤ} (ha : imModThree a = 0)
    (hab : imModThree (a * b) = 0) (h3 : ¬ 3 ∣ natNorm a) : imModThree b = 0 := by
  change (a.im : ZMod 3) = 0 at ha
  change ((a * b).im : ZMod 3) = 0 at hab
  change (b.im : ZMod 3) = 0
  have hnorm : norm (red 3 a) ≠ 0 := by
    rw [norm_red]
    exact fun h => h3 ((ZMod.natCast_eq_zero_iff _ _).1 h)
  have hra : (a.re : ZMod 3) ≠ 0 := by
    intro he
    apply hnorm
    simp [norm_formula, ha, he]
  simp [im_mul, ha] at hab
  exact hab.resolve_left hra

lemma primary_star {a : E ℤ} (ha : imModThree a = 0) : imModThree (star a) = 0 := by
  change (a.im : ZMod 3) = 0 at ha
  change ((star a).im : ZMod 3) = 0
  simp [ha]

lemma red_two_cube (a : E ℤ) (h : ¬ 2 ∣ natNorm a) : (red 2 a) ^ 3 = 1 := by
  have hn : red 2 a ≠ 0 := by
    intro he
    apply h
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [← norm_red, he, QuadraticAlgebra.norm_zero]
  have H (x y : ZMod 2) (hxy : (⟨x, y⟩ : E (ZMod 2)) ≠ 0) :
      (⟨x, y⟩ : E (ZMod 2)) ^ 3 = 1 := by
    fin_cases x <;> fin_cases y
    · exact (hxy rfl).elim
    all_goals ext <;> decide
  exact H _ _ hn

lemma unit_norm_mod_two {a : E ℤ} (hn : natNorm a = 1) (h3 : imModThree a = 0) :
    red 2 a = 1 := by
  have H : norm a = 1 := by rw [← coe_natNorm, hn, Nat.cast_one]
  rw [norm_formula] at H
  have hb : a.im = 0 := by
    change (a.im : ZMod 3) = 0 at h3
    obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a.im 3).1 h3
    change a.im = (3 : ℤ) * b at hb
    rw [hb] at H ⊢
    by_contra h
    have h₁ : 1 ≤ b ^ 2 := by
      rcases lt_or_gt_of_ne (show b ≠ 0 by omega) with hlt | hgt
      · have : b ≤ -1 := by omega
        nlinarith [mul_nonneg (show 0 ≤ -1 - b by omega) (show 0 ≤ -1 - b by omega)]
      · have : 1 ≤ b := by omega
        nlinarith [mul_nonneg (show 0 ≤ b - 1 by omega) (show 0 ≤ b - 1 by omega)]
    nlinarith only [H, h₁, sq_nonneg (2 * a.re - 3 * b)]
  have ha : a.re ^ 2 = 1 := by simpa [hb] using H
  rcases sq_eq_one_iff.mp ha with ha | ha <;> ext <;> simp [ha, hb]

def CubicPrimeCondition (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ (∃ u : ZMod p, u ^ 3 = 2) → 3 ∣ n.factorization p

/- Peel off entire prime powers, preserving scalar reduction modulo three. -/
set_option maxHeartbeats 1000000 in
lemma norm_criterion (a : E ℤ) (h2 : ¬ 2 ∣ natNorm a) (h3 : ¬ 3 ∣ natNorm a)
    (hp : imModThree a = 0)
    (hprimitive : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → red p a ≠ 0)
    (hval : CubicPrimeCondition (natNorm a)) : red 2 a = 1 := by
  classical
  generalize he : natNorm a = n at *
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    have hn : n ≠ 0 := by
      intro he
      exact h2 (he ▸ dvd_zero 2)
    by_cases h1 : n = 1
    · exact unit_norm_mod_two (he.trans h1) hp
    obtain ⟨p, hprime, hd⟩ := Nat.exists_prime_and_dvd h1
    let : Fact p.Prime := ⟨hprime⟩
    have hp2 : p ≠ 2 := fun h => h2 (h ▸ hd)
    have hp3 : p ≠ 3 := fun h => h3 (h ▸ hd)
    obtain ⟨r, hr, har⟩ := root_of_norm_zero (hprimitive p hprime hp2 hp3) (he ▸ hd)
    have has := eval_conjugate_ne_zero hp3 hr (hprimitive p hprime hp2 hp3) har
    have hrc : r ^ 3 = 1 := by linear_combination (r - 1) * hr
    have hr1 : r ≠ 1 := by
      intro h
      have hzero : (3 : ZMod p) = 0 := by rw [h] at hr; linear_combination hr
      exact hp3 ((Nat.dvd_prime Nat.prime_three).mp
        ((ZMod.natCast_eq_zero_iff _ _).1 hzero) |>.resolve_left hprime.ne_one)
    have h3p : 3 ∣ p - 1 := (root3_prime hrc hr1).dvd_of_pow_eq_one _
      (ZMod.pow_card_sub_one_eq_one (by intro h; simp [h] at hrc))
    obtain ⟨j, hj, hj3, hj2⟩ := prime_generator hp2 h3p
    have hprod := evaluate_mul_conj hr j
    have hjn : natNorm j = p := by exact_mod_cast (coe_natNorm j).trans hj
    rw [hjn, ZMod.natCast_self] at hprod
    obtain ⟨b, hb, hbr, hb3, hb2⟩ :
        ∃ b : E ℤ, norm b = (p : ℤ) ∧ evaluate r hr b = 0 ∧ imModThree b = 0 ∧
          ((∃ u : ZMod p, u ^ 3 = 2) → red 2 b = 1) := by
      rcases mul_eq_zero.mp hprod with hz | hz
      · exact ⟨j, hj, hz, hj3, hj2⟩
      · refine ⟨star j, by simpa using hj, by rw [evaluate_star hr]; exact hz,
          primary_star hj3, fun h => ?_⟩
        rw [changeRing_star, hj2 h, star_one]
    let k := n.factorization p
    have hk : 0 < k := hprime.factorization_pos_of_dvd hn hd
    have hkn : p ^ k ∣ n := (hprime.pow_dvd_iff_le_factorization hn).2 le_rfl
    obtain ⟨c, hac⟩ := extract_power hp3 hr hb hbr k has (he ▸ hkn)
    have hbn : natNorm b = p := by exact_mod_cast (coe_natNorm b).trans hb
    have hnc : n = p ^ k * natNorm c := by
      rw [← he, hac, map_mul, map_pow, hbn]
    have hdvd : natNorm c ∣ n := ⟨p ^ k, by rw [hnc, mul_comm]⟩
    have hc2 : ¬ 2 ∣ natNorm c := fun h => h2 (dvd_trans h hdvd)
    have hc3 : ¬ 3 ∣ natNorm c := fun h => h3 (dvd_trans h hdvd)
    have hc0 : natNorm c ≠ 0 := by
      intro h
      apply hc2
      rw [h]
      exact dvd_zero 2
    have hlt : natNorm c < n := by
      have hp' : 1 < p ^ k := one_lt_pow₀ hprime.one_lt hk.ne'
      rw [hnc]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hc0) hp'
    have hcprim : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → red q c ≠ 0 := by
      intro q hq hq2 hq3 hz
      apply hprimitive q hq hq2 hq3
      rw [hac, map_mul, hz, mul_zero]
    have hcpri : imModThree c = 0 := by
      apply primary_of_mul_left (primary_pow hb3 k) (hac ▸ hp)
      intro h
      apply h3
      rw [← he, hac, map_mul]
      exact dvd_mul_of_dvd_left h _
    have hcv : CubicPrimeCondition (natNorm c) := by
      intro q hq hqbad
      have H : n.factorization q = (p ^ k).factorization q + (natNorm c).factorization q := by
        conv_lhs => rw [hnc]
        rw [Nat.factorization_mul (pow_ne_zero _ hprime.ne_zero) hc0, Finsupp.add_apply]
      rw [hprime.factorization_pow, Finsupp.single_apply] at H
      by_cases hqp : p = q
      · subst q
        rw [if_pos (Eq.refl p)] at H
        have hz : (natNorm c).factorization p = 0 := by
          change k = k + (natNorm c).factorization p at H
          omega
        rw [hz]
        exact dvd_zero 3
      · simp [hqp] at H
        rw [← H]
        exact hval q hq hqbad
    have hc : red 2 c = 1 := by
      apply ih (natNorm c) hlt c <;> first | assumption | rfl
    have hbpow : (red 2 b) ^ k = 1 := by
      by_cases hg : ∃ u : ZMod p, u ^ 3 = 2
      · simp [hb2 hg]
      · obtain ⟨i, hi⟩ := hval p hprime hg
        have hbnot : ¬ 2 ∣ natNorm b := by
          rw [hbn]
          exact fun hd => hp2 (((Nat.dvd_prime hprime).mp hd).resolve_left (by decide)).symm
        change k = 3 * i at hi
        rw [hi, pow_mul, red_two_cube b hbnot, one_pow]
    rw [hac, map_mul, map_pow, hbpow, hc, one_mul]

lemma zero_of_non_cube {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hc : ¬ ∃ w : ZMod p, w ^ 3 = 2) {u v : ZMod p} (he : u ^ 3 = 4 * v ^ 3) :
    u = 0 ∧ v = 0 := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h)
      |>.resolve_left (Fact.out : p.Prime).ne_one)
  have hu : u = 0 := by
    by_contra hun
    apply hc
    refine ⟨2 * v / u, ?_⟩
    rw [div_pow, div_eq_iff (pow_ne_zero 3 hun)]
    linear_combination -2 * he
  refine ⟨hu, ?_⟩
  rw [hu, zero_pow (by decide : (3 : ℕ) ≠ 0), eq_comm, ← show (2 : ZMod p) ^ 2 = 4 by ring] at he
  exact (pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0)).mp
    ((mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 htwo))

/-- At a noncubic prime the two variables can be divided by p together. -/
lemma factorization_of_cubes {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hc : ¬ ∃ w : ZMod p, w ^ 3 = 2) {d : ℕ} (hd : ¬ p ∣ d)
    (n : ℕ) (u v : ℤ) (h : (d : ℤ) * (n : ℤ) = u ^ 3 - 4 * v ^ 3) :
    3 ∣ n.factorization p := by
  have hp := (Fact.out : p.Prime)
  induction n using Nat.strong_induction_on generalizing u v with
  | h n ih =>
    by_cases hzero : n = 0
    · simp [hzero]
    by_cases hpn : p ∣ n
    · have hmod := congrArg (fun a : ℤ => (a : ZMod p)) h
      have hn' : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpn
      push_cast at hmod
      rw [hn', mul_zero] at hmod
      have hmod' : (u : ZMod p) ^ 3 = 4 * (v : ZMod p) ^ 3 := by linear_combination -hmod
      obtain ⟨hu, hv⟩ := zero_of_non_cube hp2 hc hmod'
      obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).1 hu
      obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd v p).1 hv
      have hfac : (d : ℤ) * (n : ℤ) = (p : ℤ) ^ 3 * (a ^ 3 - 4 * b ^ 3) := by
        rw [h, ha, hb]
        ring
      have hp3 : p ^ 3 ∣ d * n := by
        exact_mod_cast (show (p : ℤ) ^ 3 ∣ (d : ℤ) * (n : ℤ) from ⟨_, hfac⟩)
      obtain ⟨m, hm⟩ := ((hp.coprime_iff_not_dvd.2 hd).pow_left 3).dvd_of_dvd_mul_left hp3
      have hm0 : m ≠ 0 := by
        intro he
        simp [he] at hm
        exact hzero hm
      have hmlt : m < n := by
        rw [hm]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) (one_lt_pow₀ hp.one_lt (by decide))
      have hm' : (d : ℤ) * (m : ℤ) = a ^ 3 - 4 * b ^ 3 := by
        apply mul_left_cancel₀ (pow_ne_zero 3 (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero))
        rw [hm] at hfac
        push_cast at hfac
        linear_combination hfac
      have H := ih m hmlt a b hm'
      rw [hm, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm0, Finsupp.add_apply,
        Nat.factorization_pow_self hp]
      exact Nat.dvd_add (dvd_refl _) H
    · rw [Nat.factorization_eq_zero_of_not_dvd hpn]
      exact dvd_zero 3

lemma cubic_prime_condition {d n : ℕ} (hd : d = 1 ∨ d = 4)
    (h2 : ¬ 2 ∣ n) {u v : ℤ} (h : (d : ℤ) * (n : ℤ) = u ^ 3 - 4 * v ^ 3) :
    CubicPrimeCondition n := by
  intro p hp hc
  by_cases hp2 : p = 2
  · subst p
    rw [Nat.factorization_eq_zero_of_not_dvd h2]
    exact dvd_zero 3
  · let : Fact p.Prime := ⟨hp⟩
    apply factorization_of_cubes hp2 hc _ n u v h
    intro hpd
    rcases hd with rfl | rfl
    · exact hp.not_dvd_one hpd
    · have H : p ∣ 2 * 2 := hpd
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp
        ((hp.dvd_mul.mp H).elim id id) |>.resolve_left hp.ne_one)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma mod_nine : ∀ x y z : ZMod 9,
    y * (x ^ 3 - y) = z ^ 3 + 3 → (x ^ 3 - 2 * y) ^ 3 ≠ 0 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma mod_eight : ∀ x y z : ZMod 8,
    y * (x ^ 3 - y) = z ^ 3 + 3 → (x ^ 3 - 2 * y) ^ 2 ≠ 4 := by decide

lemma sign_mod_three (t : ℤ) (ht : t % 3 ≠ 0) :
    ∃ s : ℤ, s % 3 = 2 ∧ (s = t ∨ s = -t) := by
  by_cases h : t % 3 = 2
  · exact ⟨t, h, Or.inl rfl⟩
  · exact ⟨-t, by omega, Or.inr rfl⟩

lemma even_real_contradiction (a : E ℤ) (heven : a.re = -4 ∨ a.re = -2)
    (h2 : ¬ 2 ∣ natNorm a) (h3 : ¬ 3 ∣ natNorm a) (hp : imModThree a = 0)
    {d : ℕ} (hd : d = 1 ∨ d = 4) {u v : ℤ}
    (h : (d : ℤ) * (natNorm a : ℤ) = u ^ 3 - 4 * v ^ 3) : False := by
  have hprim : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → red p a ≠ 0 := by
    intro p hprime hp2 _ hz
    have hh : (a.re : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.re hz
    have H : p ∣ a.re.natAbs := Int.natCast_dvd.mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh)
    have H2 : p ∣ 2 := by
      rcases heven with h4 | h2
      · rw [h4] at H
        have H4 : p ∣ 2 * 2 := H
        exact (hprime.dvd_mul.mp H4).elim id id
      · rwa [h2] at H
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp H2 |>.resolve_left hprime.ne_one)
  have hval := cubic_prime_condition hd h2 h
  have hzero : (a.re : ZMod 2) = 0 := by rcases heven with h | h <;> rw [h] <;> decide
  have hone : (a.re : ZMod 2) = 1 := by
    simpa using congrArg QuadraticAlgebra.re (norm_criterion a h2 h3 hp hprim hval)
  exact (by decide : (0 : ZMod 2) ≠ 1) (hzero.symm.trans hone)

lemma no_integer_solution (x y z : ℤ) : y * (x ^ 3 - y) ≠ z ^ 3 + 3 := by
  intro he
  set t : ℤ := x ^ 3 - 2 * y with ht
  have hdisc : (x ^ 2) ^ 3 - 4 * z ^ 3 = t ^ 2 + 12 := by
    rw [ht]
    linear_combination 4 * he
  have ht3 : t % 3 ≠ 0 := by
    intro h3
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h3
    have h9 := congrArg (fun a : ℤ => (a : ZMod 9)) he
    push_cast at h9
    have h9' := mod_nine (x : ZMod 9) (y : ZMod 9) (z : ZMod 9) h9
    apply h9'
    rw [← show (t : ZMod 9) = (x : ZMod 9) ^ 3 - 2 * y by rw [ht]; push_cast; rfl, hk]
    push_cast
    rw [mul_pow, show (3 : ZMod 9) ^ 3 = 0 by decide, zero_mul]
  have ht4 : t % 4 ≠ 2 := by
    intro h4
    have hk : t = 4 * (t / 4) + 2 := by omega
    have h8 := congrArg (fun a : ℤ => (a : ZMod 8)) he
    push_cast at h8
    apply mod_eight (x : ZMod 8) (y : ZMod 8) (z : ZMod 8) h8
    rw [← show (t : ZMod 8) = (x : ZMod 8) ^ 3 - 2 * y by rw [ht]; push_cast; rfl, hk]
    push_cast
    have h16 : (16 : ZMod 8) = 0 := by decide
    linear_combination ((t / 4 : ℤ) : ZMod 8) * (((t / 4 : ℤ) : ZMod 8) + 1) * h16
  by_cases heven : t % 2 = 0
  · have hdiv : 4 ∣ t := Int.dvd_of_emod_eq_zero (by omega)
    obtain ⟨r, hr⟩ := hdiv
    have hr3 : r % 3 ≠ 0 := by omega
    obtain ⟨s, hs, hs'⟩ := sign_mod_three r hr3
    have hsq : s ^ 2 = r ^ 2 := by rcases hs' with rfl | rfl <;> ring
    let a : E ℤ := ⟨-2, 2 * s - 1⟩
    have ha : (natNorm a : ℤ) = 4 * s ^ 2 + 3 := by
      rw [coe_natNorm, norm_formula]
      change (-2 : ℤ) ^ 2 - (-2) * (2 * s - 1) + (2 * s - 1) ^ 2 = _
      ring
    have heq : (4 : ℤ) * (natNorm a : ℤ) = (x ^ 2) ^ 3 - 4 * z ^ 3 := by
      rw [ha, hsq, hdisc, hr]
      ring
    apply even_real_contradiction a (Or.inr rfl) _ _ _ (Or.inr rfl) heq
    · rw [← Int.natCast_dvd_natCast, ha]
      exact fun h => by omega
    · rw [← Int.natCast_dvd_natCast, ha]
      intro h
      have hs' : (s : ZMod 3) = 2 := by
        calc
          (s : ZMod 3) = ((s % 3 : ℤ) : ZMod 3) := (ZMod.intCast_mod s 3).symm
          _ = 2 := by rw [hs]; rfl
      have H := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 h
      push_cast at H
      rw [hs'] at H
      exact (by decide : (4 : ZMod 3) * 2 ^ 2 + 3 ≠ 0) H
    · change (((2 * s - 1 : ℤ) : ZMod 3)) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      omega
  · obtain ⟨s, hs, hs'⟩ := sign_mod_three t ht3
    have hsq : s ^ 2 = t ^ 2 := by rcases hs' with rfl | rfl <;> ring
    have hsodd : s % 2 = 1 := by rcases hs' with rfl | rfl <;> omega
    let a : E ℤ := ⟨-4, s - 2⟩
    have ha : (natNorm a : ℤ) = s ^ 2 + 12 := by
      rw [coe_natNorm, norm_formula]
      change (-4 : ℤ) ^ 2 - (-4) * (s - 2) + (s - 2) ^ 2 = _
      ring
    have heq : (1 : ℤ) * (natNorm a : ℤ) = (x ^ 2) ^ 3 - 4 * z ^ 3 := by
      rw [one_mul, ha, hsq, hdisc]
    apply even_real_contradiction a (Or.inl rfl) _ _ _ (Or.inl rfl) heq
    · rw [← Int.natCast_dvd_natCast, ha]
      intro h
      have hs' : (s : ZMod 2) = 1 := by
        calc
          (s : ZMod 2) = ((s % 2 : ℤ) : ZMod 2) := (ZMod.intCast_mod s 2).symm
          _ = 1 := by rw [hsodd, Int.cast_one]
      have H := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 h
      push_cast at H
      rw [hs'] at H
      exact (by decide : (1 : ZMod 2) ^ 2 + 12 ≠ 0) H
    · rw [← Int.natCast_dvd_natCast, ha]
      intro h
      have hs' : (s : ZMod 3) = 2 := by
        calc
          (s : ZMod 3) = ((s % 3 : ℤ) : ZMod 3) := (ZMod.intCast_mod s 3).symm
          _ = 2 := by rw [hs]; rfl
      have H := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 h
      push_cast at H
      rw [hs'] at H
      exact (by decide : (2 : ZMod 3) ^ 2 + 12 ≠ 0) H
    · change (((s - 2 : ℤ) : ZMod 3)) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      omega

end Proof_S_mo_425925

theorem OMA.solution : type_of% @OMA.S_mo_425925.main := by
  exact Proof_S_mo_425925.no_integer_solution
