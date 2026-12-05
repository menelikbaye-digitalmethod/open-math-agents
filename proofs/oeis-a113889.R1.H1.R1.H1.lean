import OMAReductions.R_oeis_a113889_R1_H1_R1

import Mathlib

/-! Lean-checked prime witnesses for the 94 ordinary indices. -/

/-
Portions adapted from HexECPP and HexECPPTheory.
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0.
Authors of the original proofs: Kim Morrison and contributors.
-/

namespace Hex.ECPP

/-- The equation of the short Weierstrass curve. -/
def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n



/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]




open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)



/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  letI : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne



/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  letI : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)




end Hex.ECPP

open WeierstrassCurve
open Hex.ECPP (shortCurve)

namespace FastJacobian

noncomputable section

abbrev Raw (n : ℕ) := Fin 3 → ZMod n
abbrev Curve (n a b : ℕ) := (shortCurve n a b).toJacobian

def good {n : ℕ} (v : ZMod n) : Bool := v.val.gcd n == 1

def dx {n : ℕ} (P Q : Raw n) : ZMod n := P 0 * Q 2 ^ 2 - Q 0 * P 2 ^ 2
def dy {n : ℕ} (P Q : Raw n) : ZMod n := P 1 * Q 2 ^ 3 - Q 1 * P 2 ^ 3

def forceNat (n : ℕ) (next : ℕ → α) : α :=
  match n with
  | 0 => next 0
  | k+1 => next (k+1)

theorem forceNat_eq (n : ℕ) (next : ℕ → α) : forceNat n next = next n := by
  cases n <;> rfl

def freeze {n : ℕ} (P : Raw n) : Option (Option (Raw n)) :=
  forceNat (P 0).val fun x =>
    forceNat (P 1).val fun y =>
      forceNat (P 2).val fun z =>
        some (some ![(x : ZMod n), (y : ZMod n), (z : ZMod n)])

theorem freeze_eq {n : ℕ} [NeZero n] (P : Raw n) : freeze P = some (some P) := by
  simp only [freeze, forceNat_eq, ZMod.natCast_zmod_val, Option.some.injEq]
  funext i
  fin_cases i <;> rfl

def finish {n : ℕ} (P : Raw n) : Option (Option (Raw n)) :=
  if P 2 = 0 then some none
  else if good (P 2) then freeze P
  else none

def liftRaw {n : ℕ} (P : Raw n) : Fin 3 → ℤ := fun i => (P i).val

def reduceRaw (n : ℕ) (P : Fin 3 → ℤ) : Raw n := fun i => (P i : ZMod n)

theorem reduce_lift {n : ℕ} [NeZero n] (P : Raw n) : reduceRaw n (liftRaw P) = P := by
  funext i
  simp [reduceRaw, liftRaw]

def dblFormula {R : Type*} [CommRing R] (a : R) (P : Fin 3 → R) : Fin 3 → R :=
  let t := 2 * P 1
  let u := 3 * P 0 ^ 2 + a * P 2 ^ 4
  let x := u ^ 2 - 2 * P 0 * t ^ 2
  ![x, u * (P 0 * t ^ 2 - x) - P 1 * t ^ 3, P 2 * t]

def double (n a : ℕ) (P : Raw n) : Raw n := reduceRaw n (dblFormula (a : ℤ) (liftRaw P))

theorem double_eq (n a b : ℕ) [NeZero n] (P : Raw n) :
    double n a P = (Curve n a b).dblXYZ P := by
  have h : double n a P = dblFormula (a : ZMod n) (reduceRaw n (liftRaw P)) := by
    funext i
    fin_cases i <;> simp [double, dblFormula, reduceRaw, Int.cast_add, Int.cast_sub,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [h, reduce_lift]
  funext i
  fin_cases i <;> simp [dblFormula, Jacobian.dblXYZ, Jacobian.dblY, Jacobian.negDblY,
    Jacobian.dblX, Jacobian.dblZ, Jacobian.dblU_eq, Jacobian.negY, Jacobian.negY_eq,
    shortCurve] <;> ring

def integerCurve (a b : ℕ) : WeierstrassCurve.Jacobian ℤ :=
  (⟨0, 0, 0, (a : ℤ), (b : ℤ)⟩ : WeierstrassCurve ℤ).toJacobian

def other (n a b : ℕ) (P Q : Raw n) : Raw n :=
  reduceRaw n ((integerCurve a b).addXYZ (liftRaw P) (liftRaw Q))

theorem other_eq (n a b : ℕ) [NeZero n] (P Q : Raw n) :
    other n a b P Q = (Curve n a b).addXYZ P Q := by
  have hmap : (integerCurve a b).map (Int.castRingHom (ZMod n)) = Curve n a b := by
    change (⟨0, 0, 0, (a : ℤ), (b : ℤ)⟩ : WeierstrassCurve ℤ).map _ = shortCurve n a b
    simp [WeierstrassCurve.map, shortCurve]
  have h := Jacobian.map_addXYZ (W' := integerCurve a b) (Int.castRingHom (ZMod n)) (liftRaw P) (liftRaw Q)
  change ((integerCurve a b).map (Int.castRingHom (ZMod n))).addXYZ
    (reduceRaw n (liftRaw P)) (reduceRaw n (liftRaw Q)) = other n a b P Q at h
  rw [hmap, reduce_lift, reduce_lift] at h
  exact h.symm

def add (n a b : ℕ) (P Q : Option (Raw n)) : Option (Option (Raw n)) :=
  match P, Q with
  | none, Q => some Q
  | P, none => some P
  | some P, some Q =>
    if dx P Q = 0 ∧ dy P Q = 0 then finish (double n a P)
    else if good (dx P Q) || good (dy P Q) then finish (other n a b P Q)
    else none

def replay (n a b q : ℕ) (Q : Raw n) :
    ℕ → Option (Raw n) → Option (Option (Raw n))
  | 0, R => some R
  | k+1, R => do
    let D ← add n a b R R
    let S ← if q.testBit k then add n a b D (some Q) else some D
    replay n a b q Q k S

def reachesInfinity (n a b q x y : ℕ) : Bool :=
  match replay n a b q ![(x : ZMod n), (y : ZMod n), 1] (q.log2+1) none with
  | some none => true
  | _ => false

end

end FastJacobian

open WeierstrassCurve
open scoped WeierstrassCurve.Jacobian
open Hex.ECPP (shortCurve)

namespace FastJacobian

noncomputable section

def reduce {n p : ℕ} (h : p ∣ n) (P : Raw n) : Raw p :=
  ZMod.castHom h (ZMod p) ∘ P

theorem good_ne_zero {n p : ℕ} [NeZero n] [Fact p.Prime]
    (h : p ∣ n) (v : ZMod n) (hv : good v = true) : ZMod.castHom h (ZMod p) v ≠ 0 := by
  intro hz
  have hcast : ZMod.castHom h (ZMod p) v = (v.val : ZMod p) := by
    calc
      _ = (ZMod.castHom h (ZMod p)) (v.val : ZMod n) :=
        congrArg _ (ZMod.natCast_zmod_val v).symm
      _ = _ := map_natCast _ _
  rw [hcast, ZMod.natCast_eq_zero_iff] at hz
  have hd := Nat.dvd_gcd hz h
  simp only [good, beq_iff_eq] at hv
  rw [hv] at hd
  exact (Fact.out : p.Prime).not_dvd_one hd

theorem curve_map {n p : ℕ} (h : p ∣ n) (a b : ℕ) :
    (Curve n a b).map (ZMod.castHom h (ZMod p)) = Curve p a b := by
  change (shortCurve n a b).map (ZMod.castHom h (ZMod p)) = shortCurve p a b
  simp [shortCurve, WeierstrassCurve.map]

def Represents {n p : ℕ} [Fact p.Prime] (h : p ∣ n) (a b : ℕ)
    (P : Option (Raw n)) (V : (Curve p a b).toAffine.Point) : Prop :=
  match P with
  | none => V = 0
  | some P => reduce h P 2 ≠ 0 ∧ (Curve p a b).Nonsingular (reduce h P) ∧
      (Jacobian.Point.toAffine (Curve p a b) (reduce h P)) = V

theorem finish_rep {n p a b : ℕ} [NeZero n] [Fact p.Prime]
    (hp : p ∣ n) (P : Raw n) (hP : (Curve p a b).Nonsingular (reduce hp P))
    {R : Option (Raw n)} (h : finish P = some R) :
    Represents hp a b R ((Jacobian.Point.toAffine (Curve p a b) (reduce hp P))) := by
  unfold finish at h
  split at h
  · next hz =>
    cases h
    exact Jacobian.Point.toAffine_of_Z_eq_zero (by simp [reduce, hz])
  · split at h
    · next hgood =>
      rw [freeze_eq] at h
      cases h
      exact ⟨good_ne_zero hp _ hgood, hP, rfl⟩
    · contradiction

theorem add_rep {n p a b : ℕ} [NeZero n] [Fact p.Prime]
    (hp : p ∣ n) {P Q R : Option (Raw n)} {U V : (Curve p a b).toAffine.Point}
    (hP : Represents hp a b P U) (hQ : Represents hp a b Q V) (h : add n a b P Q = some R) :
    Represents hp a b R (U + V) := by
  classical
  cases P with
  | none =>
    change U = 0 at hP
    subst U
    simp [add] at h
    subst R
    simpa using hQ
  | some P =>
    cases Q with
    | none =>
      change V = 0 at hQ
      subst V
      simp [add] at h
      subst R
      simpa using hP
    | some Q =>
      obtain ⟨hPz, hPn, rfl⟩ := hP
      obtain ⟨hQz, hQn, rfl⟩ := hQ
      let W := Curve p a b
      have hx : ZMod.castHom hp (ZMod p) (dx P Q) =
          reduce hp P 0 * reduce hp Q 2 ^ 2 - reduce hp Q 0 * reduce hp P 2 ^ 2 := by
        simp only [dx, reduce, Function.comp_apply, map_sub, map_mul, map_pow]
      have hy : ZMod.castHom hp (ZMod p) (dy P Q) =
          reduce hp P 1 * reduce hp Q 2 ^ 3 - reduce hp Q 1 * reduce hp P 2 ^ 3 := by
        simp only [dy, reduce, Function.comp_apply, map_sub, map_mul, map_pow]
      have hadd := Jacobian.Point.toAffine_add hPn hQn
      have hnon := Jacobian.nonsingular_add hPn hQn
      simp only [add] at h
      split at h
      · next he =>
        rw [double_eq n a b] at h
        have hxx : reduce hp P 0 * reduce hp Q 2 ^ 2 =
            reduce hp Q 0 * reduce hp P 2 ^ 2 := by
          rw [← sub_eq_zero, ← hx, he.1, map_zero]
        have hyy : reduce hp P 1 * reduce hp Q 2 ^ 3 =
            reduce hp Q 1 * reduce hp P 2 ^ 3 := by
          rw [← sub_eq_zero, ← hy, he.2, map_zero]
        have heq := Jacobian.equiv_of_X_eq_of_Y_eq hPz hQz hxx hyy
        have hmap : (Curve p a b).add (reduce hp P) (reduce hp Q) =
            reduce hp ((Curve n a b).dblXYZ P) := by
          rw [Jacobian.add_of_equiv heq, ← curve_map hp a b]
          exact Jacobian.map_dblXYZ _ _
        rw [hmap] at hadd hnon
        rw [← hadd]
        exact finish_rep hp _ hnon h
      · split at h
        · next he =>
          rw [other_eq n a b] at h
          have hneq : ¬ reduce hp P ≈ reduce hp Q := by
            simp only [Bool.or_eq_true] at he
            rcases he with hxg | hyg
            · apply Jacobian.not_equiv_of_X_ne
              exact sub_ne_zero.mp (hx ▸ good_ne_zero hp _ hxg)
            · apply Jacobian.not_equiv_of_Y_ne
              exact sub_ne_zero.mp (hy ▸ good_ne_zero hp _ hyg)
          have hmap : (Curve p a b).add (reduce hp P) (reduce hp Q) =
              reduce hp ((Curve n a b).addXYZ P Q) := by
            rw [Jacobian.add_of_not_equiv hneq, ← curve_map hp a b]
            exact Jacobian.map_addXYZ _ _ _
          rw [hmap] at hadd hnon
          rw [← hadd]
          exact finish_rep hp _ hnon h
        · contradiction

private theorem fiber_card (p a b : ℕ) [Fact p.Prime] (x : ZMod p) :
    letI := Fintype.ofFinite {y : ZMod p // (shortCurve p a b).toAffine.Equation x y}
    Fintype.card {y : ZMod p // (shortCurve p a b).toAffine.Equation x y} ≤ 2 := by
  classical
  let S := {y : ZMod p // (shortCurve p a b).toAffine.Equation x y}
  by_cases h : Nonempty S
  · letI := h
    let z : S := Classical.choice h
    let f (y : S) : Bool := decide (y = z)
    have hf : Function.Injective f := by
      intro u v huv
      have hz (y : S) : y.val = z.val ∨ y.val = -z.val := by
        have he := y.property
        have hze := z.property
        rw [Affine.equation_iff] at he hze
        simp [shortCurve] at he hze
        have hsq : y.val ^ 2 = z.val ^ 2 := he.trans hze.symm
        have hprod : (y.val - z.val) * (y.val + z.val) = 0 := by
          linear_combination hsq
        rcases mul_eq_zero.mp hprod with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
      by_cases hu : u = z
      · have hv : v = z := by simpa [f, hu] using huv.symm
        exact hu.trans hv.symm
      · have hv : v ≠ z := by simpa [f, hu] using huv.symm
        apply Subtype.ext
        rcases hz u with e | e
        · exact (hu (Subtype.ext e)).elim
        · rcases hz v with d | d
          · exact (hv (Subtype.ext d)).elim
          · exact e.trans d.symm
    simpa using @Fintype.card_le_of_injective S Bool (Fintype.ofFinite S) _ f hf
  · letI : IsEmpty S := not_nonempty_iff.mp h
    simp [S, Fintype.card_of_isEmpty]

private theorem card_bound (p a b : ℕ) [Fact p.Prime]
    [(shortCurve p a b).toAffine.IsElliptic] [Fintype (shortCurve p a b).toAffine.Point] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let W := (shortCurve p a b).toAffine
  let S := Σ x : ZMod p, {y : ZMod p // W.Equation x y}
  let e : W.Point ≃ Option S := W.pointEquiv.trans
    (Equiv.optionCongr
      { toFun := fun xy => ⟨xy.val.1, xy.val.2, xy.property⟩
        invFun := fun xy => ⟨(xy.1, xy.2.val), xy.2.property⟩
        left_inv := by rintro ⟨⟨x,y⟩, h⟩; rfl
        right_inv := by rintro ⟨x,y,h⟩; rfl })
  letI (x : ZMod p) := Fintype.ofFinite {y : ZMod p // W.Equation x y}
  rw [Fintype.card_congr e, Fintype.card_option, Fintype.card_sigma]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => fiber_card p a b x)
  simpa [W, ZMod.card, mul_comm] using Nat.succ_le_succ hsum



theorem replay_rep {n p a b q : ℕ} [NeZero n] [Fact p.Prime]
    (hp : p ∣ n) (Q : Raw n) (V : (Curve p a b).toAffine.Point)
    (hQ : Represents hp a b (some Q) V) :
    ∀ (k : ℕ) {R S : Option (Raw n)} (U : (Curve p a b).toAffine.Point),
      Represents hp a b R U → replay n a b q Q k R = some S →
      Represents hp a b S ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, U, hR, h => by
      simp only [replay, Option.some.injEq] at h
      subst S
      simpa [Nat.mod_one] using hR
  | k+1, R, S, U, hR, h => by
      cases hD : add n a b R R with
      | none => simp [replay, hD] at h
      | some D =>
        have hDrep := add_rep hp hR hR hD
        cases hbit : q.testBit k with
        | false =>
          have hrec : replay n a b q Q k D = some S := by
            simpa [replay, hD, hbit] using h
          have hrecRep := replay_rep hp Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [Hex.ECPP.bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : add n a b D (some Q) with
          | none => simp [replay, hD, hbit, hT] at h
          | some T =>
            have hrec : replay n a b q Q k T = some S := by
              simpa [replay, hD, hbit, hT] using h
            have hTrep := add_rep hp hDrep hQ hT
            have hrecRep := replay_rep hp Q V hQ k ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [Hex.ECPP.bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

open Hex.ECPP (onCurve onCurve_reduced shortCurve_elliptic
  prime_divisor_gt_three prime_order_le_card)

def check (n a b x y d q : ℕ) : Bool :=
  3 < n && (n % 6 == 1 || n % 6 == 5) &&
  onCurve n a b x y &&
  ((4 * a * a * a + 27 * b * b) * d % n == 1) &&
  (4 * n < (q-1)^2) &&
  reachesInfinity n a b q x y

theorem checkPrime {n q a b x y d : ℕ} (hq : q.Prime)
    (h : check n a b x y d q = true) : n.Prime := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn3,hmod⟩,hcurve⟩,hdisc⟩,hsize⟩,hreplay⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hpPrime : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hp : p ∣ n := Nat.minFac_dvd n
  have hpSq : p * p ≤ n := by
    simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  letI : NeZero n := ⟨by omega⟩
  letI : Fact p.Prime := ⟨hpPrime⟩
  have hp3 : 3 < p := prime_divisor_gt_three hpPrime hp hmod
  letI : (shortCurve p a b).toAffine.IsElliptic := shortCurve_elliptic hpPrime hp3 hp hdisc
  let W := Curve p a b
  let Q : Raw n := ![(x : ZMod n), (y : ZMod n), 1]
  have hQeq : reduce hp Q = ![(x : ZMod p), (y : ZMod p), 1] := by
    funext i
    fin_cases i
    · exact map_natCast (ZMod.castHom hp (ZMod p)) x
    · exact map_natCast (ZMod.castHom hp (ZMod p)) y
    · exact map_one (ZMod.castHom hp (ZMod p))
  have hqn : W.Nonsingular (reduce hp Q) := by
    rw [hQeq, Jacobian.nonsingular_some]
    exact Affine.equation_iff_nonsingular.mp (onCurve_reduced hp hcurve)
  let V := Jacobian.Point.toAffine W (reduce hp Q)
  have hV0 : V ≠ 0 := by
    unfold V
    rw [hQeq]
    exact (Jacobian.Point.toAffine_some (hQeq ▸ hqn)).trans_ne
      (Affine.Point.some_ne_zero _)
  have hQrep : Represents hp a b (some Q) V := ⟨by simp [hQeq], hqn, rfl⟩
  have hEnd : replay n a b q Q (q.log2+1) none = some none := by
    unfold reachesInfinity at hreplay
    split at hreplay <;> simp_all [Q]
  have hkill := replay_rep hp Q V hQrep (q.log2+1) (U := 0) (by rfl) hEnd
  have hzero : q • V = 0 := by
    have hqmod := Nat.mod_eq_of_lt (Nat.lt_log2_self (n := q))
    simpa [Represents, hqmod] using hkill
  classical
  letI : Fintype (shortCurve p a b).toAffine.Point := Fintype.ofEquiv
    (Option {xy : ZMod p × ZMod p // (shortCurve p a b).toAffine.Nonsingular xy.1 xy.2})
    (shortCurve p a b).toAffine.nonsingularPointEquiv.symm
  have horder : q ≤ Fintype.card (shortCurve p a b).toAffine.Point :=
    prime_order_le_card hq hV0 hzero
  have guard := card_bound p a b
  have hsmall : q - 1 ≤ 2 * p := by omega
  have hsq := Nat.mul_self_le_mul_self hsmall
  rw [pow_two] at hsize
  nlinarith only [hsize, hsq, hpSq]

end
end FastJacobian

namespace FastJacobian

noncomputable section

def slice (n a b q low : ℕ) (Q : Raw n) :
    ℕ → Option (Raw n) → Option (Option (Raw n))
  | 0, R => some R
  | k + 1, R => do
    let D ← add n a b R R
    let S ← if q.testBit (low + k) then add n a b D (some Q) else some D
    slice n a b q low Q k S

theorem replay_slice (n a b q low : ℕ) (Q : Raw n) (len : ℕ) (R : Option (Raw n)) :
    replay n a b q Q (low + len) R =
      (slice n a b q low Q len R).bind (replay n a b q Q low) := by
  induction len generalizing R with
  | zero => simp [slice]
  | succ k ih =>
    rw [Nat.add_succ, replay, slice]
    cases hD : add n a b R R with
    | none => rfl
    | some D =>
      by_cases bit : q.testBit (low + k) = true
      · cases hS : add n a b D (some Q) with
        | none => simp [bit, hS]
        | some S => simpa [bit, hS] using ih S
      · simpa [bit] using ih D

def same {n : ℕ} (u v : Option (Raw n)) : Bool :=
  match u, v with
  | none, none => true
  | some P, some Q => (P 0 == Q 0) && (P 1 == Q 1) && (P 2 == Q 2)
  | _, _ => false

theorem same_sound {n : ℕ} {u v : Option (Raw n)} (h : same u v = true) : u = v := by
  cases u <;> cases v <;> simp [same] at h ⊢
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

def sliceCheck (n a b q low len : ℕ) (Q : Raw n) (u v : Option (Raw n)) : Bool :=
  match slice n a b q low Q len u with
  | some S => same S v
  | none => false

theorem slice_step {n a b q low len : ℕ} {Q : Raw n} {u v : Option (Raw n)}
    (h : sliceCheck n a b q low len Q u v = true) :
    replay n a b q Q (low + len) u = replay n a b q Q low v := by
  rw [replay_slice]
  unfold sliceCheck at h
  split at h
  · rename_i S hS
    rw [hS, same_sound h]
    rfl
  · contradiction

theorem checkedFromReplay (n a b x y d q : ℕ)
    (hr : replay n a b q ![(x : ZMod n), (y : ZMod n), 1] (q.log2 + 1) none = some none)
    (ha : (3 < n && (n % 6 == 1 || n % 6 == 5) && Hex.ECPP.onCurve n a b x y &&
      ((4 * a * a * a + 27 * b * b) * d % n == 1) && (4 * n < (q - 1)^2)) = true) :
    check n a b x y d q = true := by
  unfold check
  rw [Bool.and_eq_true]
  refine ⟨ha, ?_⟩
  unfold reachesInfinity
  rw [hr]

end

end FastJacobian

namespace OMA.A113889Witnesses

open OMA.S_oeis_a113889

-- The Lucas certificate checker is adapted from the accepted proof by @ehsanmok.
/-- Modular exponentiation by repeated squaring, with fuel; the fuel-free fallback is exact. -/
def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pmf f (a * a % m) (e / 2) m
    else a * pmf f (a * a % m) (e / 2) m % m

theorem pmf_eq (f a e m : ℕ) : pmf f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [pmf]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega

/-- The computable part of a Lucas (Pratt) certificate. -/
def chk (p a : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (L.map (fun qk => qk.1 ^ qk.2)).prod == p - 1 && pmf (p.log2 + 1) a (p - 1) p == 1 &&
    L.all (fun qk => pmf (p.log2 + 1) a ((p - 1) / qk.1) p != 1)

theorem pratt (p a : ℕ) (L : List (ℕ × ℕ)) (hc : chk p a L = true) (hp : 1 < p)
    (hL : ∀ qk ∈ L, qk.1.Prime) : p.Prime := by
  simp only [chk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    pmf_eq] at hc
  obtain ⟨⟨hprod, hpow⟩, hall⟩ := hc
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 := (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rw [h1] at h2
    exact h2

private theorem count_add_exact (start len prior new : ℕ)
    (hprior : Nat.count Nat.Prime start = prior)
    (hnew : Nat.count (fun i : ℕ => (start + i).Prime) len = new) :
    Nat.count Nat.Prime (start + len) = prior + new := by
  rw [Nat.count_add, hprior, hnew]

private theorem rank_0 : Nat.count Nat.Prime 0 = 0 := by simp

private theorem rank_2 : Nat.count Nat.Prime 2 = 0 :=
  count_add_exact 0 2 0 0 rank_0 (by decide +kernel)

private theorem rank_3 : Nat.count Nat.Prime 3 = 1 :=
  count_add_exact 2 1 0 1 rank_2 (by decide +kernel)

private theorem rank_5 : Nat.count Nat.Prime 5 = 2 :=
  count_add_exact 3 2 1 1 rank_3 (by decide +kernel)

private theorem rank_7 : Nat.count Nat.Prime 7 = 3 :=
  count_add_exact 5 2 2 1 rank_5 (by decide +kernel)

private theorem rank_11 : Nat.count Nat.Prime 11 = 4 :=
  count_add_exact 7 4 3 1 rank_7 (by decide +kernel)

private theorem rank_13 : Nat.count Nat.Prime 13 = 5 :=
  count_add_exact 11 2 4 1 rank_11 (by decide +kernel)

private theorem rank_17 : Nat.count Nat.Prime 17 = 6 :=
  count_add_exact 13 4 5 1 rank_13 (by decide +kernel)

private theorem rank_19 : Nat.count Nat.Prime 19 = 7 :=
  count_add_exact 17 2 6 1 rank_17 (by decide +kernel)

private theorem rank_23 : Nat.count Nat.Prime 23 = 8 :=
  count_add_exact 19 4 7 1 rank_19 (by decide +kernel)

private theorem rank_29 : Nat.count Nat.Prime 29 = 9 :=
  count_add_exact 23 6 8 1 rank_23 (by decide +kernel)

private theorem rank_31 : Nat.count Nat.Prime 31 = 10 :=
  count_add_exact 29 2 9 1 rank_29 (by decide +kernel)

private theorem rank_37 : Nat.count Nat.Prime 37 = 11 :=
  count_add_exact 31 6 10 1 rank_31 (by decide +kernel)

private theorem rank_41 : Nat.count Nat.Prime 41 = 12 :=
  count_add_exact 37 4 11 1 rank_37 (by decide +kernel)

private theorem rank_43 : Nat.count Nat.Prime 43 = 13 :=
  count_add_exact 41 2 12 1 rank_41 (by decide +kernel)

private theorem rank_47 : Nat.count Nat.Prime 47 = 14 :=
  count_add_exact 43 4 13 1 rank_43 (by decide +kernel)

private theorem rank_53 : Nat.count Nat.Prime 53 = 15 :=
  count_add_exact 47 6 14 1 rank_47 (by decide +kernel)

private theorem rank_59 : Nat.count Nat.Prime 59 = 16 :=
  count_add_exact 53 6 15 1 rank_53 (by decide +kernel)

private theorem rank_61 : Nat.count Nat.Prime 61 = 17 :=
  count_add_exact 59 2 16 1 rank_59 (by decide +kernel)

private theorem rank_67 : Nat.count Nat.Prime 67 = 18 :=
  count_add_exact 61 6 17 1 rank_61 (by decide +kernel)

private theorem rank_71 : Nat.count Nat.Prime 71 = 19 :=
  count_add_exact 67 4 18 1 rank_67 (by decide +kernel)

private theorem rank_73 : Nat.count Nat.Prime 73 = 20 :=
  count_add_exact 71 2 19 1 rank_71 (by decide +kernel)

private theorem rank_79 : Nat.count Nat.Prime 79 = 21 :=
  count_add_exact 73 6 20 1 rank_73 (by decide +kernel)

private theorem rank_83 : Nat.count Nat.Prime 83 = 22 :=
  count_add_exact 79 4 21 1 rank_79 (by decide +kernel)

private theorem rank_89 : Nat.count Nat.Prime 89 = 23 :=
  count_add_exact 83 6 22 1 rank_83 (by decide +kernel)

private theorem rank_97 : Nat.count Nat.Prime 97 = 24 :=
  count_add_exact 89 8 23 1 rank_89 (by decide +kernel)

private theorem rank_101 : Nat.count Nat.Prime 101 = 25 :=
  count_add_exact 97 4 24 1 rank_97 (by decide +kernel)

private theorem rank_103 : Nat.count Nat.Prime 103 = 26 :=
  count_add_exact 101 2 25 1 rank_101 (by decide +kernel)

private theorem rank_107 : Nat.count Nat.Prime 107 = 27 :=
  count_add_exact 103 4 26 1 rank_103 (by decide +kernel)

private theorem rank_109 : Nat.count Nat.Prime 109 = 28 :=
  count_add_exact 107 2 27 1 rank_107 (by decide +kernel)

private theorem rank_113 : Nat.count Nat.Prime 113 = 29 :=
  count_add_exact 109 4 28 1 rank_109 (by decide +kernel)

private theorem rank_127 : Nat.count Nat.Prime 127 = 30 :=
  count_add_exact 113 14 29 1 rank_113 (by decide +kernel)

private theorem rank_131 : Nat.count Nat.Prime 131 = 31 :=
  count_add_exact 127 4 30 1 rank_127 (by decide +kernel)

private theorem rank_137 : Nat.count Nat.Prime 137 = 32 :=
  count_add_exact 131 6 31 1 rank_131 (by decide +kernel)

private theorem rank_139 : Nat.count Nat.Prime 139 = 33 :=
  count_add_exact 137 2 32 1 rank_137 (by decide +kernel)

private theorem rank_149 : Nat.count Nat.Prime 149 = 34 :=
  count_add_exact 139 10 33 1 rank_139 (by decide +kernel)

private theorem rank_151 : Nat.count Nat.Prime 151 = 35 :=
  count_add_exact 149 2 34 1 rank_149 (by decide +kernel)

private theorem rank_157 : Nat.count Nat.Prime 157 = 36 :=
  count_add_exact 151 6 35 1 rank_151 (by decide +kernel)

private theorem rank_163 : Nat.count Nat.Prime 163 = 37 :=
  count_add_exact 157 6 36 1 rank_157 (by decide +kernel)

private theorem rank_167 : Nat.count Nat.Prime 167 = 38 :=
  count_add_exact 163 4 37 1 rank_163 (by decide +kernel)

private theorem rank_173 : Nat.count Nat.Prime 173 = 39 :=
  count_add_exact 167 6 38 1 rank_167 (by decide +kernel)

private theorem rank_179 : Nat.count Nat.Prime 179 = 40 :=
  count_add_exact 173 6 39 1 rank_173 (by decide +kernel)

private theorem rank_181 : Nat.count Nat.Prime 181 = 41 :=
  count_add_exact 179 2 40 1 rank_179 (by decide +kernel)

private theorem rank_191 : Nat.count Nat.Prime 191 = 42 :=
  count_add_exact 181 10 41 1 rank_181 (by decide +kernel)

private theorem rank_193 : Nat.count Nat.Prime 193 = 43 :=
  count_add_exact 191 2 42 1 rank_191 (by decide +kernel)

private theorem rank_197 : Nat.count Nat.Prime 197 = 44 :=
  count_add_exact 193 4 43 1 rank_193 (by decide +kernel)

private theorem rank_199 : Nat.count Nat.Prime 199 = 45 :=
  count_add_exact 197 2 44 1 rank_197 (by decide +kernel)

private theorem rank_211 : Nat.count Nat.Prime 211 = 46 :=
  count_add_exact 199 12 45 1 rank_199 (by decide +kernel)

private theorem rank_223 : Nat.count Nat.Prime 223 = 47 :=
  count_add_exact 211 12 46 1 rank_211 (by decide +kernel)

private theorem rank_227 : Nat.count Nat.Prime 227 = 48 :=
  count_add_exact 223 4 47 1 rank_223 (by decide +kernel)

private theorem rank_229 : Nat.count Nat.Prime 229 = 49 :=
  count_add_exact 227 2 48 1 rank_227 (by decide +kernel)

private theorem rank_233 : Nat.count Nat.Prime 233 = 50 :=
  count_add_exact 229 4 49 1 rank_229 (by decide +kernel)

private theorem rank_239 : Nat.count Nat.Prime 239 = 51 :=
  count_add_exact 233 6 50 1 rank_233 (by decide +kernel)

private theorem rank_241 : Nat.count Nat.Prime 241 = 52 :=
  count_add_exact 239 2 51 1 rank_239 (by decide +kernel)

private theorem rank_251 : Nat.count Nat.Prime 251 = 53 :=
  count_add_exact 241 10 52 1 rank_241 (by decide +kernel)

private theorem rank_257 : Nat.count Nat.Prime 257 = 54 :=
  count_add_exact 251 6 53 1 rank_251 (by decide +kernel)

private theorem rank_263 : Nat.count Nat.Prime 263 = 55 :=
  count_add_exact 257 6 54 1 rank_257 (by decide +kernel)

private theorem rank_269 : Nat.count Nat.Prime 269 = 56 :=
  count_add_exact 263 6 55 1 rank_263 (by decide +kernel)

private theorem rank_271 : Nat.count Nat.Prime 271 = 57 :=
  count_add_exact 269 2 56 1 rank_269 (by decide +kernel)

private theorem rank_277 : Nat.count Nat.Prime 277 = 58 :=
  count_add_exact 271 6 57 1 rank_271 (by decide +kernel)

private theorem rank_281 : Nat.count Nat.Prime 281 = 59 :=
  count_add_exact 277 4 58 1 rank_277 (by decide +kernel)

private theorem rank_283 : Nat.count Nat.Prime 283 = 60 :=
  count_add_exact 281 2 59 1 rank_281 (by decide +kernel)

private theorem rank_293 : Nat.count Nat.Prime 293 = 61 :=
  count_add_exact 283 10 60 1 rank_283 (by decide +kernel)

private theorem rank_307 : Nat.count Nat.Prime 307 = 62 :=
  count_add_exact 293 14 61 1 rank_293 (by decide +kernel)

private theorem rank_311 : Nat.count Nat.Prime 311 = 63 :=
  count_add_exact 307 4 62 1 rank_307 (by decide +kernel)

private theorem rank_313 : Nat.count Nat.Prime 313 = 64 :=
  count_add_exact 311 2 63 1 rank_311 (by decide +kernel)

private theorem rank_317 : Nat.count Nat.Prime 317 = 65 :=
  count_add_exact 313 4 64 1 rank_313 (by decide +kernel)

private theorem rank_331 : Nat.count Nat.Prime 331 = 66 :=
  count_add_exact 317 14 65 1 rank_317 (by decide +kernel)

private theorem rank_337 : Nat.count Nat.Prime 337 = 67 :=
  count_add_exact 331 6 66 1 rank_331 (by decide +kernel)

private theorem rank_347 : Nat.count Nat.Prime 347 = 68 :=
  count_add_exact 337 10 67 1 rank_337 (by decide +kernel)

private theorem rank_349 : Nat.count Nat.Prime 349 = 69 :=
  count_add_exact 347 2 68 1 rank_347 (by decide +kernel)

private theorem rank_353 : Nat.count Nat.Prime 353 = 70 :=
  count_add_exact 349 4 69 1 rank_349 (by decide +kernel)

private theorem rank_359 : Nat.count Nat.Prime 359 = 71 :=
  count_add_exact 353 6 70 1 rank_353 (by decide +kernel)

private theorem rank_367 : Nat.count Nat.Prime 367 = 72 :=
  count_add_exact 359 8 71 1 rank_359 (by decide +kernel)

private theorem rank_373 : Nat.count Nat.Prime 373 = 73 :=
  count_add_exact 367 6 72 1 rank_367 (by decide +kernel)

private theorem rank_379 : Nat.count Nat.Prime 379 = 74 :=
  count_add_exact 373 6 73 1 rank_373 (by decide +kernel)

private theorem rank_383 : Nat.count Nat.Prime 383 = 75 :=
  count_add_exact 379 4 74 1 rank_379 (by decide +kernel)

private theorem rank_389 : Nat.count Nat.Prime 389 = 76 :=
  count_add_exact 383 6 75 1 rank_383 (by decide +kernel)

private theorem rank_397 : Nat.count Nat.Prime 397 = 77 :=
  count_add_exact 389 8 76 1 rank_389 (by decide +kernel)

private theorem rank_401 : Nat.count Nat.Prime 401 = 78 :=
  count_add_exact 397 4 77 1 rank_397 (by decide +kernel)

private theorem rank_409 : Nat.count Nat.Prime 409 = 79 :=
  count_add_exact 401 8 78 1 rank_401 (by decide +kernel)

private theorem rank_419 : Nat.count Nat.Prime 419 = 80 :=
  count_add_exact 409 10 79 1 rank_409 (by decide +kernel)

private theorem rank_421 : Nat.count Nat.Prime 421 = 81 :=
  count_add_exact 419 2 80 1 rank_419 (by decide +kernel)

private theorem rank_431 : Nat.count Nat.Prime 431 = 82 :=
  count_add_exact 421 10 81 1 rank_421 (by decide +kernel)

private theorem rank_433 : Nat.count Nat.Prime 433 = 83 :=
  count_add_exact 431 2 82 1 rank_431 (by decide +kernel)

private theorem rank_439 : Nat.count Nat.Prime 439 = 84 :=
  count_add_exact 433 6 83 1 rank_433 (by decide +kernel)

private theorem rank_443 : Nat.count Nat.Prime 443 = 85 :=
  count_add_exact 439 4 84 1 rank_439 (by decide +kernel)

private theorem rank_449 : Nat.count Nat.Prime 449 = 86 :=
  count_add_exact 443 6 85 1 rank_443 (by decide +kernel)

private theorem rank_457 : Nat.count Nat.Prime 457 = 87 :=
  count_add_exact 449 8 86 1 rank_449 (by decide +kernel)

private theorem rank_461 : Nat.count Nat.Prime 461 = 88 :=
  count_add_exact 457 4 87 1 rank_457 (by decide +kernel)

private theorem rank_463 : Nat.count Nat.Prime 463 = 89 :=
  count_add_exact 461 2 88 1 rank_461 (by decide +kernel)

private theorem rank_467 : Nat.count Nat.Prime 467 = 90 :=
  count_add_exact 463 4 89 1 rank_463 (by decide +kernel)

private theorem rank_479 : Nat.count Nat.Prime 479 = 91 :=
  count_add_exact 467 12 90 1 rank_467 (by decide +kernel)

private theorem rank_487 : Nat.count Nat.Prime 487 = 92 :=
  count_add_exact 479 8 91 1 rank_479 (by decide +kernel)

private theorem rank_491 : Nat.count Nat.Prime 491 = 93 :=
  count_add_exact 487 4 92 1 rank_487 (by decide +kernel)

private theorem rank_499 : Nat.count Nat.Prime 499 = 94 :=
  count_add_exact 491 8 93 1 rank_491 (by decide +kernel)

private theorem rank_503 : Nat.count Nat.Prime 503 = 95 :=
  count_add_exact 499 4 94 1 rank_499 (by decide +kernel)

private theorem rank_509 : Nat.count Nat.Prime 509 = 96 :=
  count_add_exact 503 6 95 1 rank_503 (by decide +kernel)

private theorem rank_521 : Nat.count Nat.Prime 521 = 97 :=
  count_add_exact 509 12 96 1 rank_509 (by decide +kernel)

private theorem rank_523 : Nat.count Nat.Prime 523 = 98 :=
  count_add_exact 521 2 97 1 rank_521 (by decide +kernel)

private theorem rank_541 : Nat.count Nat.Prime 541 = 99 :=
  count_add_exact 523 18 98 1 rank_523 (by decide +kernel)

private theorem nth_prime_at {n p : ℕ}
    (hp : Nat.Prime p) (hc : Nat.count Nat.Prime p = n - 1) : prime n = p := by
  simpa only [prime, hc] using (Nat.nth_count (p := Nat.Prime) hp)

set_option maxRecDepth 10000 in
private theorem prime_77711 : Nat.Prime 77711 := by
  refine pratt 77711 14 [(2, 1), (5, 1), (19, 1), (409, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_77713 : Nat.Prime 77713 := by
  refine pratt 77713 7 [(2, 4), (3, 1), (1619, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_19936739 : Nat.Prime 19936739 := by
  refine pratt 19936739 2 [(2, 1), (19, 1), (73, 1), (7187, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_2791143461 : Nat.Prime 2791143461 := by
  refine pratt 2791143461 10 [(2, 2), (5, 1), (7, 1), (19936739, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_19936739

set_option maxRecDepth 10000 in
private theorem prime_33493721533 : Nat.Prime 33493721533 := by
  refine pratt 33493721533 5 [(2, 2), (3, 1), (2791143461, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_2791143461

set_option maxRecDepth 10000 in
private theorem prime_77731 : Nat.Prime 77731 := by
  refine pratt 77731 2 [(2, 1), (3, 1), (5, 1), (2591, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_777737 : Nat.Prime 777737 := by
  refine pratt 777737 3 [(2, 3), (67, 1), (1451, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_38873 : Nat.Prime 38873 := by
  refine pratt 38873 3 [(2, 3), (43, 1), (113, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_77747 : Nat.Prime 77747 := by
  refine pratt 77747 2 [(2, 1), (38873, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · norm_num
  · exact prime_38873

set_option maxRecDepth 10000 in
private theorem prime_58655941 : Nat.Prime 58655941 := by
  refine pratt 58655941 22 [(2, 2), (3, 1), (5, 1), (7, 2), (71, 1), (281, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_77777777767 : Nat.Prime 77777777767 := by
  refine pratt 77777777767 3 [(2, 1), (3, 1), (13, 1), (17, 1), (58655941, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_58655941

set_option maxRecDepth 10000 in
private theorem prime_7777777777771 : Nat.Prime 7777777777771 := by
  refine pratt 7777777777771 10 [(2, 1), (3, 1), (5, 1), (7, 2), (11, 1), (13, 1), (37, 1), (101, 1), (9901, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_505639 : Nat.Prime 505639 := by
  refine pratt 505639 6 [(2, 1), (3, 2), (7, 1), (4013, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_12135337 : Nat.Prime 12135337 := by
  refine pratt 12135337 5 [(2, 3), (3, 1), (505639, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_505639

set_option maxRecDepth 10000 in
private theorem prime_48541349 : Nat.Prime 48541349 := by
  refine pratt 48541349 2 [(2, 2), (12135337, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · norm_num
  · exact prime_12135337

set_option maxRecDepth 10000 in
private theorem prime_10873262177 : Nat.Prime 10873262177 := by
  refine pratt 10873262177 6 [(2, 5), (7, 1), (48541349, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_48541349

set_option maxRecDepth 10000 in
private theorem prime_652395730621 : Nat.Prime 652395730621 := by
  refine pratt 652395730621 6 [(2, 2), (3, 1), (5, 1), (10873262177, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_10873262177

set_option maxRecDepth 10000 in
private theorem prime_38891 : Nat.Prime 38891 := by
  refine pratt 38891 2 [(2, 1), (5, 1), (3889, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_77783 : Nat.Prime 77783 := by
  refine pratt 77783 5 [(2, 1), (38891, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · norm_num
  · exact prime_38891

set_option maxRecDepth 10000 in
private theorem prime_77101 : Nat.Prime 77101 := by
  refine pratt 77101 7 [(2, 2), (3, 1), (5, 2), (257, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_77777107 : Nat.Prime 77777107 := by
  refine pratt 77777107 5 [(2, 1), (3, 1), (11, 2), (149, 1), (719, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_66137 : Nat.Prime 66137 := by
  refine pratt 66137 3 [(2, 3), (7, 1), (1181, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_77777113 : Nat.Prime 77777113 := by
  refine pratt 77777113 10 [(2, 3), (3, 1), (7, 2), (66137, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_66137

set_option maxRecDepth 10000 in
private theorem prime_22349 : Nat.Prime 22349 := by
  refine pratt 22349 2 [(2, 2), (37, 1), (151, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_44699 : Nat.Prime 44699 := by
  refine pratt 44699 2 [(2, 1), (22349, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · norm_num
  · exact prime_22349

set_option maxRecDepth 10000 in
private theorem prime_89399 : Nat.Prime 89399 := by
  refine pratt 89399 7 [(2, 1), (44699, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · norm_num
  · exact prime_44699

set_option maxRecDepth 10000 in
private theorem prime_77777131 : Nat.Prime 77777131 := by
  refine pratt 77777131 15 [(2, 1), (3, 1), (5, 1), (29, 1), (89399, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_89399

set_option maxRecDepth 10000 in
private theorem prime_77137 : Nat.Prime 77137 := by
  refine pratt 77137 13 [(2, 4), (3, 1), (1607, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_20359 : Nat.Prime 20359 := by
  refine pratt 20359 11 [(2, 1), (3, 3), (13, 1), (29, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_7777139 : Nat.Prime 7777139 := by
  refine pratt 7777139 2 [(2, 1), (191, 1), (20359, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_20359

set_option maxRecDepth 10000 in
private theorem prime_27953 : Nat.Prime 27953 := by
  refine pratt 27953 3 [(2, 4), (1747, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_77777777777149 : Nat.Prime 77777777777149 := by
  refine pratt 77777777777149 2 [(2, 2), (3, 2), (47, 1), (179, 1), (9187, 1), (27953, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_27953

set_option maxRecDepth 10000 in
private theorem prime_94207 : Nat.Prime 94207 := by
  refine pratt 94207 6 [(2, 1), (3, 1), (7, 1), (2243, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_20640127 : Nat.Prime 20640127 := by
  refine pratt 20640127 3 [(2, 1), (3, 1), (13, 1), (71, 1), (3727, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_7777777777157 : Nat.Prime 7777777777157 := by
  refine pratt 7777777777157 2 [(2, 2), (94207, 1), (20640127, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · exact prime_94207
  · exact prime_20640127

set_option maxRecDepth 10000 in
private theorem prime_2965847 : Nat.Prime 2965847 := by
  refine pratt 2965847 5 [(2, 1), (13, 1), (37, 1), (3083, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_2504094634543839451 : Nat.Prime 2504094634543839451 := by
  refine pratt 2504094634543839451 2 [(2, 1), (3, 1), (5, 2), (821, 1), (1609, 1), (4261, 1), (2965847, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2965847

set_option maxRecDepth 10000 in
private theorem prime_77167 : Nat.Prime 77167 := by
  refine pratt 77167 21 [(2, 1), (3, 3), (1429, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_777173 : Nat.Prime 777173 := by
  refine pratt 777173 2 [(2, 2), (11, 1), (17, 1), (1039, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_4941421 : Nat.Prime 4941421 := by
  refine pratt 4941421 2 [(2, 2), (3, 1), (5, 1), (11, 1), (7487, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_78699809 : Nat.Prime 78699809 := by
  refine pratt 78699809 6 [(2, 5), (11, 1), (47, 1), (67, 1), (71, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_777777777777179 : Nat.Prime 777777777777179 := by
  refine pratt 777777777777179 2 [(2, 1), (4941421, 1), (78699809, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · exact prime_4941421
  · exact prime_78699809

set_option maxRecDepth 10000 in
private theorem prime_12953 : Nat.Prime 12953 := by
  refine pratt 12953 3 [(2, 3), (1619, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_777181 : Nat.Prime 777181 := by
  refine pratt 777181 2 [(2, 2), (3, 1), (5, 1), (12953, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_12953

set_option maxRecDepth 10000 in
private theorem prime_77191 : Nat.Prime 77191 := by
  refine pratt 77191 6 [(2, 1), (3, 1), (5, 1), (31, 1), (83, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_77777197 : Nat.Prime 77777197 := by
  refine pratt 77777197 6 [(2, 2), (3, 1), (7, 1), (43, 1), (61, 1), (353, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_129533 : Nat.Prime 129533 := by
  refine pratt 129533 2 [(2, 2), (13, 1), (47, 1), (53, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_777199 : Nat.Prime 777199 := by
  refine pratt 777199 6 [(2, 1), (3, 1), (129533, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_129533

set_option maxRecDepth 10000 in
private theorem prime_3888611 : Nat.Prime 3888611 := by
  refine pratt 3888611 2 [(2, 1), (5, 1), (11, 1), (23, 1), (29, 1), (53, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_7777223 : Nat.Prime 7777223 := by
  refine pratt 7777223 5 [(2, 1), (3888611, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · norm_num
  · exact prime_3888611

set_option maxRecDepth 10000 in
private theorem prime_7337521 : Nat.Prime 7337521 := by
  refine pratt 7337521 46 [(2, 4), (3, 3), (5, 1), (43, 1), (79, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_777777227 : Nat.Prime 777777227 := by
  refine pratt 777777227 2 [(2, 1), (53, 1), (7337521, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_7337521

set_option maxRecDepth 10000 in
private theorem prime_48611077 : Nat.Prime 48611077 := by
  refine pratt 48611077 2 [(2, 2), (3, 1), (29, 1), (41, 1), (3407, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_777777233 : Nat.Prime 777777233 := by
  refine pratt 777777233 3 [(2, 4), (48611077, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · norm_num
  · exact prime_48611077

set_option maxRecDepth 10000 in
private theorem prime_77239 : Nat.Prime 77239 := by
  refine pratt 77239 3 [(2, 1), (3, 2), (7, 1), (613, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_777241 : Nat.Prime 777241 := by
  refine pratt 777241 7 [(2, 3), (3, 2), (5, 1), (17, 1), (127, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_777251 : Nat.Prime 777251 := by
  refine pratt 777251 2 [(2, 1), (5, 3), (3109, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_42221 : Nat.Prime 42221 := by
  refine pratt 42221 2 [(2, 2), (5, 1), (2111, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_30298661 : Nat.Prime 30298661 := by
  refine pratt 30298661 2 [(2, 2), (5, 1), (7, 2), (43, 1), (719, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_97222222222157 : Nat.Prime 97222222222157 := by
  refine pratt 97222222222157 2 [(2, 2), (19, 1), (42221, 1), (30298661, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_42221
  · exact prime_30298661

set_option maxRecDepth 10000 in
private theorem prime_777777777777257 : Nat.Prime 777777777777257 := by
  refine pratt 777777777777257 3 [(2, 3), (97222222222157, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · norm_num
  · exact prime_97222222222157

set_option maxRecDepth 10000 in
private theorem prime_77263 : Nat.Prime 77263 := by
  refine pratt 77263 5 [(2, 1), (3, 1), (79, 1), (163, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_77269 : Nat.Prime 77269 := by
  refine pratt 77269 2 [(2, 2), (3, 1), (47, 1), (137, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_40933 : Nat.Prime 40933 := by
  refine pratt 40933 2 [(2, 2), (3, 3), (379, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_7777271 : Nat.Prime 7777271 := by
  refine pratt 7777271 13 [(2, 1), (5, 1), (19, 1), (40933, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_40933

set_option maxRecDepth 10000 in
private theorem prime_777277 : Nat.Prime 777277 := by
  refine pratt 777277 2 [(2, 2), (3, 4), (2399, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_777777281 : Nat.Prime 777777281 := by
  refine pratt 777777281 3 [(2, 7), (5, 1), (7, 1), (139, 1), (1249, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_13693 : Nat.Prime 13693 := by
  refine pratt 13693 6 [(2, 2), (3, 1), (7, 1), (163, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_54773 : Nat.Prime 54773 := by
  refine pratt 54773 2 [(2, 2), (13693, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · norm_num
  · exact prime_13693

set_option maxRecDepth 10000 in
private theorem prime_1095461 : Nat.Prime 1095461 := by
  refine pratt 1095461 2 [(2, 2), (5, 1), (54773, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_54773

set_option maxRecDepth 10000 in
private theorem prime_777777311 : Nat.Prime 777777311 := by
  refine pratt 777777311 11 [(2, 1), (5, 1), (71, 1), (1095461, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1095461

set_option maxRecDepth 10000 in
private theorem prime_777313 : Nat.Prime 777313 := by
  refine pratt 777313 5 [(2, 5), (3, 2), (2699, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_77317 : Nat.Prime 77317 := by
  refine pratt 77317 2 [(2, 2), (3, 1), (17, 1), (379, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_7777337 : Nat.Prime 7777337 := by
  refine pratt 7777337 3 [(2, 3), (7, 1), (29, 1), (4789, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_77347 : Nat.Prime 77347 := by
  refine pratt 77347 3 [(2, 1), (3, 2), (4297, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_97169 : Nat.Prime 97169 := by
  refine pratt 97169 3 [(2, 4), (6073, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_777353 : Nat.Prime 777353 := by
  refine pratt 777353 3 [(2, 3), (97169, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · norm_num
  · exact prime_97169

set_option maxRecDepth 10000 in
private theorem prime_12893 : Nat.Prime 12893 := by
  refine pratt 12893 3 [(2, 2), (11, 1), (293, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_77359 : Nat.Prime 77359 := by
  refine pratt 77359 3 [(2, 1), (3, 1), (12893, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_12893

set_option maxRecDepth 10000 in
private theorem prime_34057 : Nat.Prime 34057 := by
  refine pratt 34057 5 [(2, 3), (3, 2), (11, 1), (43, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_1021711 : Nat.Prime 1021711 := by
  refine pratt 1021711 3 [(2, 1), (3, 1), (5, 1), (34057, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_34057

set_option maxRecDepth 10000 in
private theorem prime_686589793 : Nat.Prime 686589793 := by
  refine pratt 686589793 10 [(2, 5), (3, 1), (7, 1), (1021711, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1021711

set_option maxRecDepth 10000 in
private theorem prime_40963460294283773 : Nat.Prime 40963460294283773 := by
  refine pratt 40963460294283773 2 [(2, 2), (7, 2), (19, 1), (37, 1), (433, 1), (686589793, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_686589793

set_option maxRecDepth 10000 in
private theorem prime_64781 : Nat.Prime 64781 := by
  refine pratt 64781 2 [(2, 2), (5, 1), (41, 1), (79, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_777373 : Nat.Prime 777373 := by
  refine pratt 777373 2 [(2, 2), (3, 1), (64781, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_64781

set_option maxRecDepth 10000 in
private theorem prime_11257 : Nat.Prime 11257 := by
  refine pratt 11257 10 [(2, 3), (3, 1), (7, 1), (67, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_8960573 : Nat.Prime 8960573 := by
  refine pratt 8960573 2 [(2, 2), (199, 1), (11257, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_11257

set_option maxRecDepth 10000 in
private theorem prime_555555527 : Nat.Prime 555555527 := by
  refine pratt 555555527 5 [(2, 1), (31, 1), (8960573, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_8960573

set_option maxRecDepth 10000 in
private theorem prime_7777777379 : Nat.Prime 7777777379 := by
  refine pratt 7777777379 6 [(2, 1), (7, 1), (555555527, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_555555527

set_option maxRecDepth 10000 in
private theorem prime_77383 : Nat.Prime 77383 := by
  refine pratt 77383 3 [(2, 1), (3, 3), (1433, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_777389 : Nat.Prime 777389 := by
  refine pratt 777389 2 [(2, 2), (109, 1), (1783, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_16069 : Nat.Prime 16069 := by
  refine pratt 16069 2 [(2, 2), (3, 1), (13, 1), (103, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_7777397 : Nat.Prime 7777397 := by
  refine pratt 7777397 2 [(2, 2), (11, 2), (16069, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_16069

set_option maxRecDepth 10000 in
private theorem prime_3888887 : Nat.Prime 3888887 := by
  refine pratt 3888887 10 [(2, 1), (17, 1), (23, 1), (4973, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_777777401 : Nat.Prime 777777401 := by
  refine pratt 777777401 3 [(2, 3), (5, 2), (3888887, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_3888887

set_option maxRecDepth 10000 in
private theorem prime_60761 : Nat.Prime 60761 := by
  refine pratt 60761 6 [(2, 3), (5, 1), (7, 2), (31, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_7777409 : Nat.Prime 7777409 := by
  refine pratt 7777409 3 [(2, 7), (60761, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · norm_num
  · exact prime_60761

set_option maxRecDepth 10000 in
private theorem prime_77419 : Nat.Prime 77419 := by
  refine pratt 77419 2 [(2, 1), (3, 2), (11, 1), (17, 1), (23, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_777421 : Nat.Prime 777421 := by
  refine pratt 777421 29 [(2, 2), (3, 2), (5, 1), (7, 1), (617, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_77431 : Nat.Prime 77431 := by
  refine pratt 77431 3 [(2, 1), (3, 1), (5, 1), (29, 1), (89, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_2436118637 : Nat.Prime 2436118637 := by
  refine pratt 2436118637 2 [(2, 2), (7, 1), (113, 1), (151, 1), (5099, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_311823185537 : Nat.Prime 311823185537 := by
  refine pratt 311823185537 3 [(2, 7), (2436118637, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · norm_num
  · exact prime_2436118637

set_option maxRecDepth 10000 in
private theorem prime_215157998020531 : Nat.Prime 215157998020531 := by
  refine pratt 215157998020531 2 [(2, 1), (3, 1), (5, 1), (23, 1), (311823185537, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_311823185537

set_option maxRecDepth 10000 in
private theorem prime_77777443 : Nat.Prime 77777443 := by
  refine pratt 77777443 5 [(2, 1), (3, 3), (349, 1), (4127, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_36319 : Nat.Prime 36319 := by
  refine pratt 36319 6 [(2, 1), (3, 1), (6053, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_1233393241 : Nat.Prime 1233393241 := by
  refine pratt 1233393241 7 [(2, 3), (3, 1), (5, 1), (283, 1), (36319, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_36319

set_option maxRecDepth 10000 in
private theorem prime_77777777777461 : Nat.Prime 77777777777461 := by
  refine pratt 77777777777461 2 [(2, 2), (3, 1), (5, 1), (1051, 1), (1233393241, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_1233393241

set_option maxRecDepth 10000 in
private theorem prime_777463 : Nat.Prime 777463 := by
  refine pratt 777463 6 [(2, 1), (3, 1), (7, 1), (107, 1), (173, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_12491 : Nat.Prime 12491 := by
  refine pratt 12491 2 [(2, 1), (5, 1), (1249, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_4496761 : Nat.Prime 4496761 := by
  refine pratt 4496761 7 [(2, 3), (3, 2), (5, 1), (12491, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_12491

set_option maxRecDepth 10000 in
private theorem prime_98928743 : Nat.Prime 98928743 := by
  refine pratt 98928743 5 [(2, 1), (11, 1), (4496761, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_4496761

set_option maxRecDepth 10000 in
private theorem prime_777777777467 : Nat.Prime 777777777467 := by
  refine pratt 777777777467 2 [(2, 1), (3931, 1), (98928743, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_98928743

set_option maxRecDepth 10000 in
private theorem prime_77479 : Nat.Prime 77479 := by
  refine pratt 77479 6 [(2, 1), (3, 1), (37, 1), (349, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_77491 : Nat.Prime 77491 := by
  refine pratt 77491 3 [(2, 1), (3, 3), (5, 1), (7, 1), (41, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_56393 : Nat.Prime 56393 := by
  refine pratt 56393 3 [(2, 3), (7, 1), (19, 1), (53, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_200227 : Nat.Prime 200227 := by
  refine pratt 200227 2 [(2, 1), (3, 1), (13, 1), (17, 1), (151, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_429687143 : Nat.Prime 429687143 := by
  refine pratt 429687143 5 [(2, 1), (29, 1), (37, 1), (200227, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_200227

set_option maxRecDepth 10000 in
private theorem prime_777777777777777503 : Nat.Prime 777777777777777503 := by
  refine pratt 777777777777777503 5 [(2, 1), (11, 1), (1459, 1), (56393, 1), (429687143, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_56393
  · exact prime_429687143

set_option maxRecDepth 10000 in
private theorem prime_77509 : Nat.Prime 77509 := by
  refine pratt 77509 2 [(2, 2), (3, 2), (2153, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 10000 in
private theorem prime_77521 : Nat.Prime 77521 := by
  refine pratt 77521 7 [(2, 4), (3, 1), (5, 1), (17, 1), (19, 1)] (by decide +kernel) (by decide) ?_
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

namespace OrdinaryCurve10_0
private def modulus : ℕ := 77777777777777777729
private def coeffA : ℕ := 77116868009030753882
private def coeffB : ℕ := 0
private def scalar : ℕ := 33493721533
private def baseX : ℕ := 8990558484103860926
private def baseY : ℕ := 30104079172586400046
private def discrInverse : ℕ := 60469741778356764371
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 35 none = some none
  calc
    _ = run 11 (state 63394452632794029498 10836353702415860791 19391447156403704967) :=
      FastJacobian.slice_step (low := 11) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 11) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime prime_33493721533 checked

end OrdinaryCurve10_0


namespace OrdinaryCurve22_7
private def modulus : ℕ := 6676905579616723405159
private def coeffA : ℕ := 0
private def coeffB : ℕ := 1
private def scalar : ℕ := 652395730621
private def baseX : ℕ := 4170046370374894637155
private def baseY : ℕ := 2679179441735477392753
private def discrInverse : ℕ := 4203977587166085106952
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 40 none = some none
  calc
    _ = run 16 (state 1853444746663722508870 2312211934794279818084 1715558546969242206062) :=
      FastJacobian.slice_step (low := 16) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 16) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime prime_652395730621 checked

end OrdinaryCurve22_7


namespace OrdinaryCurve22_6
private def modulus : ℕ := 3034592680244700732449865189425257
private def coeffA : ℕ := 0
private def coeffB : ℕ := 1175907732624670550738695528242751
private def scalar : ℕ := 6676905579616723405159
private def baseX : ℕ := 1206493973737268851298148749744634
private def baseY : ℕ := 946958089189238424979652892880082
private def discrInverse : ℕ := 1800418885484910428000445464806383
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 73 none = some none
  calc
    _ = run 49 (state 1931625609269086603660346254900278 1738117033065103777332608681675819 2583985976395908901293386084360503) :=
      FastJacobian.slice_step (low := 49) (len := 24) (by decide +kernel)
    _ = run 25 (state 2711638932692101693582579124646166 610142025012580273326788180536885 1207650320529646517196227193004900) :=
      FastJacobian.slice_step (low := 25) (len := 24) (by decide +kernel)
    _ = run 1 (state 1433862296305725312706126834148672 1969587776636262585979109956737407 2174414444817177962457441321952293) :=
      FastJacobian.slice_step (low := 1) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 1) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime OrdinaryCurve22_7.prime checked

end OrdinaryCurve22_6


namespace OrdinaryCurve22_5
private def modulus : ℕ := 21326590648577432035436137239719657267814473
private def coeffA : ℕ := 1905627195059744493463477887686573564556053
private def coeffB : ℕ := 18823120373433110981764158823425783073720071
private def scalar : ℕ := 3034592680244700732449865189425257
private def baseX : ℕ := 13425747781833932303988140751250010956442154
private def baseY : ℕ := 6991640318093602529184810881265458900252827
private def discrInverse : ℕ := 10554367974115243923877331141545835845012853
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 112 none = some none
  calc
    _ = run 88 (state 9871951285080016488513889964175958523173107 4883472467026149243511688046154259663187276 19370356376437589979384336224856915923646320) :=
      FastJacobian.slice_step (low := 88) (len := 24) (by decide +kernel)
    _ = run 64 (state 3777131616562593520674354221367975588763158 6511066543572161911057950775830524599569828 17751558957322348940306619414191378125455473) :=
      FastJacobian.slice_step (low := 64) (len := 24) (by decide +kernel)
    _ = run 40 (state 20725656947306779303703290809007739343753852 21136744677178440684401544718400130991951441 12430992796033978983429482225825483003760801) :=
      FastJacobian.slice_step (low := 40) (len := 24) (by decide +kernel)
    _ = run 16 (state 21027629862332632768964855947000786750356251 12784113552310077932338806812535636749326286 17354536554784183568321098655768935509851242) :=
      FastJacobian.slice_step (low := 16) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 16) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime OrdinaryCurve22_6.prime checked

end OrdinaryCurve22_5


namespace OrdinaryCurve22_4
private def modulus : ℕ := 10919214412071645202143295663010481397531767790337
private def coeffA : ℕ := 1
private def coeffB : ℕ := 0
private def scalar : ℕ := 21326590648577432035436137239719657267814473
private def baseX : ℕ := 5592340840808591216146283407498433855821056701397
private def baseY : ℕ := 4950482645387133265568026100587557079668302566667
private def discrInverse : ℕ := 8189410809053733901607471747257861048148825842753
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 144 none = some none
  calc
    _ = run 120 (state 2337177848473079656801948168888547074296346198040 4520972186665545138806894470042053433655775471712 6010027866930943718812510226799396105456065822143) :=
      FastJacobian.slice_step (low := 120) (len := 24) (by decide +kernel)
    _ = run 96 (state 1879272510890853087376171449070386204587432117528 5106990746332749864792378679935792295747565360887 4462708823608455210133792404414853012168959300469) :=
      FastJacobian.slice_step (low := 96) (len := 24) (by decide +kernel)
    _ = run 72 (state 7185432137467720615890769219746936634068031713720 5815403270342046601772864083426154164191093607291 866427203115240407464368328722772575518873472402) :=
      FastJacobian.slice_step (low := 72) (len := 24) (by decide +kernel)
    _ = run 48 (state 3659366121995998904064493778692212476535319304352 2264442381212034720543180862349767453997836860429 2747006887200265705919017890919778907801674758669) :=
      FastJacobian.slice_step (low := 48) (len := 24) (by decide +kernel)
    _ = run 24 (state 2023129871369118900549393189752390303319258405580 3738576354236217938495888716301772618002607206281 3017976171383463309687024712686666872582647887368) :=
      FastJacobian.slice_step (low := 24) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 24) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime OrdinaryCurve22_5.prime checked

end OrdinaryCurve22_4


namespace OrdinaryCurve22_3
private def modulus : ℕ := 9206906884828218088123992604810720968748809750568125461
private def coeffA : ℕ := 65001711982057095168000
private def coeffB : ℕ := 3044235909549167020076139281220165271495835088413877335
private def scalar : ℕ := 10919214412071645202143295663010481397531767790337
private def baseX : ℕ := 2024785693083873088338684735857690117955712249835384426
private def baseY : ℕ := 6464299309495243900283237329982310865044579740833010641
private def discrInverse : ℕ := 8018948468306732879513991702434417118325874185833049184
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 163 none = some none
  calc
    _ = run 139 (state 7533100086280089277705540859120735433426008899097854 1128864880900943276417042930540945793339733545170845585 2031320358131659473815498772836765065592088276221530085) :=
      FastJacobian.slice_step (low := 139) (len := 24) (by decide +kernel)
    _ = run 115 (state 6621634142365690873087589502992482885583343275712855475 8335269494925167303897275120290476009847164764712731519 8903426499237719775871070451387628210534497496132380123) :=
      FastJacobian.slice_step (low := 115) (len := 24) (by decide +kernel)
    _ = run 91 (state 3066558645165225653895225923912879774047669921248996791 5095616180367701220837548324395445455768147884293345495 2848125764758247223727365713219734913459973925347024153) :=
      FastJacobian.slice_step (low := 91) (len := 24) (by decide +kernel)
    _ = run 67 (state 4815317140022613320547261357973918338370274801717979263 1352060908328658936390222287249238508580797793751422297 7969790176165099535711168100006785181111517132977058853) :=
      FastJacobian.slice_step (low := 67) (len := 24) (by decide +kernel)
    _ = run 43 (state 537377497504238260667968551525949380235750440136622635 1709493857528335723712824529147044521832370441411928918 3637130816154231840883425012510019164419228828345844227) :=
      FastJacobian.slice_step (low := 43) (len := 24) (by decide +kernel)
    _ = run 19 (state 7774093804310227925895437606555903357308371387789378923 297374265215840840323354818377477684220710810444221710 6962146912628591763224756618109349561849181539781349078) :=
      FastJacobian.slice_step (low := 19) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 19) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime OrdinaryCurve22_4.prime checked

end OrdinaryCurve22_3


namespace OrdinaryCurve22_2
private def modulus : ℕ := 388328918588284582520893760086873082870208318077861721144113
private def coeffA : ℕ := 308628262718574777997254071191888526679934019210969740690074
private def coeffB : ℕ := 0
private def scalar : ℕ := 9206906884828218088123992604810720968748809750568125461
private def baseX : ℕ := 337248968851587784416678017447917513022613382876065414601783
private def baseY : ℕ := 63691318280623620399286032285407643762843615489561657612138
private def discrInverse : ℕ := 151340207216621006693718359287061719371295968402639081374267
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 183 none = some none
  calc
    _ = run 159 (state 380910464359436562895746669228945010675052160834837278871790 260626048908683992325426663350830101211034219446960957054325 252845797221393647650034599497173112379605310895643066428014) :=
      FastJacobian.slice_step (low := 159) (len := 24) (by decide +kernel)
    _ = run 135 (state 377714800016021369424971886575577937774987743960005068364587 333655348898694798994522718290528609567647502909678577598938 341169809519295820329243298399189759670726844375915065097088) :=
      FastJacobian.slice_step (low := 135) (len := 24) (by decide +kernel)
    _ = run 111 (state 276454669659531308842689889868936652906832045085360924364414 387785016892654525109597404987388509080059366339558816588783 128419350252316745686504916410005624903445628351448069304996) :=
      FastJacobian.slice_step (low := 111) (len := 24) (by decide +kernel)
    _ = run 87 (state 235579257920515216886019704381636254432140072966812507688023 235331994676083355106932862123742129070032999392022212190517 342553449731783353192241457458531423025372907121337306030508) :=
      FastJacobian.slice_step (low := 87) (len := 24) (by decide +kernel)
    _ = run 63 (state 54301461301874718842714611511501217830875527187228601133591 251586523238497895265246850145156564172046306131075858139144 124888095463108423991652645683105221283177279659815210633802) :=
      FastJacobian.slice_step (low := 63) (len := 24) (by decide +kernel)
    _ = run 39 (state 310540831492880799383080813700385558741336627710325877936617 90679600521247876351392419661052569052339615475051955434904 161842328372970350693846755579857104543061633168686334937722) :=
      FastJacobian.slice_step (low := 39) (len := 24) (by decide +kernel)
    _ = run 15 (state 255947306496436375974352123838242733690191269964899454611202 350483936292039240117718733977807728053337232701383302388190 288891779047642565020621440381603545858149803135325846284274) :=
      FastJacobian.slice_step (low := 15) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 15) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime OrdinaryCurve22_3.prime checked

end OrdinaryCurve22_2


namespace OrdinaryCurve22_1
private def modulus : ℕ := 373572419681929768385099797203542904980692577284419711071352689
private def coeffA : ℕ := 248371755408446138127616161244773864335284819389736765710113068
private def coeffB : ℕ := 0
private def scalar : ℕ := 388328918588284582520893760086873082870208318077861721144113
private def baseX : ℕ := 347128439952191494643386629722006687647429272769699833360539956
private def baseY : ℕ := 368315630392463481467628233342356382831536755316426582580741205
private def discrInverse : ℕ := 171733832648870805840459649546734348295144328462558970899088665
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 198 none = some none
  calc
    _ = run 174 (state 150464606276313598932646092008083333438911089928025921768276173 203829566241235811785478076803856005892684683537253699399437298 348420853608894547279594385427122399686181185979967851162135672) :=
      FastJacobian.slice_step (low := 174) (len := 24) (by decide +kernel)
    _ = run 150 (state 189507956904082582517668219036759154881901620131957126980013903 23193507350025867382729854346396112916085462908102105561369695 334131501554935315455439722047789482990514678246960393529240803) :=
      FastJacobian.slice_step (low := 150) (len := 24) (by decide +kernel)
    _ = run 126 (state 94514279727027458216125878500456891679313297320415408991107804 166311252539273238276885619828299139606544252833515341111098259 263420341686077126273200341749275659119534427012390700179431768) :=
      FastJacobian.slice_step (low := 126) (len := 24) (by decide +kernel)
    _ = run 102 (state 264448095970478639406133043720815439951615408489546711818814732 177797779716407775781369190927523951646366599431362001113082228 213549255710357136570836661354453874266144727308435171376232507) :=
      FastJacobian.slice_step (low := 102) (len := 24) (by decide +kernel)
    _ = run 78 (state 82665819976054233280761342098659861538166671048849877336344871 363255225894277971187099457453016366673437220428243225708561610 290312145744962318457692499578206732207264021725311093202038014) :=
      FastJacobian.slice_step (low := 78) (len := 24) (by decide +kernel)
    _ = run 54 (state 257409437651453618308332103695601190117121648435622575748179606 55941887722158209556527514485859462504284859473858534292782695 264267969166293841604782571809385140982060789598706785574053872) :=
      FastJacobian.slice_step (low := 54) (len := 24) (by decide +kernel)
    _ = run 30 (state 264137531789656511589906223714593738600491385257894809646098082 94772524394749425186178586400380395854576705618444507584799950 18564557131343299104148689800072278461973055193879898789419351) :=
      FastJacobian.slice_step (low := 30) (len := 24) (by decide +kernel)
    _ = run 6 (state 44106778166738378923724635947025313313786208232843413726929666 8536906636489133639309448746370787139337514673417213636408636 77802731594716694683597738590077075273109858588190270423316275) :=
      FastJacobian.slice_step (low := 6) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 6) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime OrdinaryCurve22_2.prime checked

end OrdinaryCurve22_1


namespace OrdinaryCurve22_0
private def modulus : ℕ := 777777777777777777777777777777777777777777777777777777777777777779
private def coeffA : ℕ := 777777777777777777777777777777777777777777777777777777777627249779
private def coeffB : ℕ := 629407744000
private def scalar : ℕ := 373572419681929768385099797203542904980692577284419711071352689
private def baseX : ℕ := 628211194436865367490974719673712178479210716414095271344147792034
private def baseY : ℕ := 410409097952904382539248802534536625126996736865322690340284541533
private def discrInverse : ℕ := 361531177881703982796977529951414370629620348778057843039340803476
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 208 none = some none
  calc
    _ = run 184 (state 194644250504493060262260278208743702575019342420705300712145962191 79110220542674708331059132715652300470086950824053787310908710732 194616564304527776284385263902355819978166141860906634182907144918) :=
      FastJacobian.slice_step (low := 184) (len := 24) (by decide +kernel)
    _ = run 160 (state 23209228547619823715443424922229124816052553974296535008470599893 258297220238023847330869940030686105479594156420239629051552064813 340429775465384981231743327868165871770372069225881214079989301619) :=
      FastJacobian.slice_step (low := 160) (len := 24) (by decide +kernel)
    _ = run 136 (state 510147981165417441216384042579741673679533473868693677693285029689 395169742116327082520732917399506281655161885629049791586306812183 139805489323256275900199384740287273242484623335285312876793033393) :=
      FastJacobian.slice_step (low := 136) (len := 24) (by decide +kernel)
    _ = run 112 (state 29202945933393215355849296337749662325468043701149734613281759122 395846973193527413207883481175546468380170907011331705316642901391 309914616154397101844220030836677436938818896900986218537309978503) :=
      FastJacobian.slice_step (low := 112) (len := 24) (by decide +kernel)
    _ = run 88 (state 275950308380664536628818314323451819223030171496769981433762193953 630141931606645735768256792528182534929245124773049821353375976051 641629856544765026201150107210940519316569382570608556338328167309) :=
      FastJacobian.slice_step (low := 88) (len := 24) (by decide +kernel)
    _ = run 64 (state 760026461652790048053773214795312092494466677519968066537352918916 330938651571069934228956839952612633866753372011590656529007399023 295906661516279176229254335410116712285706678834753346811887171255) :=
      FastJacobian.slice_step (low := 64) (len := 24) (by decide +kernel)
    _ = run 40 (state 559254598966258754618764956579581418699636744230673120826871111497 387467159742589259029006583048483781130968811764712103731399623174 362626924536017436395370811404999128537520121390130792676659114573) :=
      FastJacobian.slice_step (low := 40) (len := 24) (by decide +kernel)
    _ = run 16 (state 528650299892200267022139467972073133454224378986626001635624949403 242030987606652666164307370133853372960414857324461580676110082552 475706008997020361231841019963029884828613782406160580859787087505) :=
      FastJacobian.slice_step (low := 16) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 16) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime OrdinaryCurve22_1.prime checked

end OrdinaryCurve22_0


namespace OrdinaryCurve38_1
private def modulus : ℕ := 9503585874604256253144319387
private def coeffA : ℕ := 0
private def coeffB : ℕ := 181876221031561066958063709
private def scalar : ℕ := 2504094634543839451
private def baseX : ℕ := 978974536189522393871124676
private def baseY : ℕ := 3158825088529929763009375765
private def discrInverse : ℕ := 3787612135111658241330779074
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 62 none = some none
  calc
    _ = run 38 (state 4358209019079212547361473317 1132931897938292413835315167 6893466791672495042718868480) :=
      FastJacobian.slice_step (low := 38) (len := 24) (by decide +kernel)
    _ = run 14 (state 8527079977788096808061094240 2642164530639965895465574534 1282376469987105045804386703) :=
      FastJacobian.slice_step (low := 14) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 14) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime prime_2504094634543839451 checked

end OrdinaryCurve38_1


namespace OrdinaryCurve38_0
private def modulus : ℕ := 777777777777777777777777777777777777163
private def coeffA : ℕ := 0
private def coeffB : ℕ := 1
private def scalar : ℕ := 9503585874604256253144319387
private def baseX : ℕ := 523712250229297047173253618782709101561
private def baseY : ℕ := 219361459974135036558613867989219712853
private def discrInverse : ℕ := 230452674897119341563786008230452674715
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 93 none = some none
  calc
    _ = run 69 (state 519759061691010754478704033249729265924 751076533989025941577234705407303903337 36718594032362020101354588408878881528) :=
      FastJacobian.slice_step (low := 69) (len := 24) (by decide +kernel)
    _ = run 45 (state 66695009818857327504584589833248302138 620788833974339432750529970177400117519 397553299392463197685574222961928057352) :=
      FastJacobian.slice_step (low := 45) (len := 24) (by decide +kernel)
    _ = run 21 (state 265737289274320686392286346776177916344 307805639460655554165135118224015572311 637023766920952998846512056073064453037) :=
      FastJacobian.slice_step (low := 21) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 21) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime OrdinaryCurve38_1.prime checked

end OrdinaryCurve38_0


namespace OrdinaryCurve73_12
private def modulus : ℕ := 46773522516358097950486277
private def coeffA : ℕ := 46773522516358097950486276
private def coeffB : ℕ := 0
private def scalar : ℕ := 40963460294283773
private def baseX : ℕ := 38457173240192473136882314
private def baseY : ℕ := 24341015100235217613386608
private def discrInverse : ℕ := 11693380629089524487621569
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 56 none = some none
  calc
    _ = run 32 (state 34887242435475299956537288 46063849614782078808309362 43143952041131803620421446) :=
      FastJacobian.slice_step (low := 32) (len := 24) (by decide +kernel)
    _ = run 8 (state 13470306994969056156052026 1918404210868258964568496 34842743479198014028060392) :=
      FastJacobian.slice_step (low := 8) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 8) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime prime_40963460294283773 checked

end OrdinaryCurve73_12


namespace OrdinaryCurve73_11
private def modulus : ℕ := 506207095081062588410878525707119180124805871977
private def coeffA : ℕ := 241624830771725628457407506161678939903388437906
private def coeffB : ℕ := 0
private def scalar : ℕ := 46773522516358097950486277
private def baseX : ℕ := 20845129395227927649977064887711994368044518571
private def baseY : ℕ := 406187880755957914190354511237054147189839640647
private def discrInverse : ℕ := 313509755233462701319791139393979325038250045465
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 86 none = some none
  calc
    _ = run 62 (state 461295793041417600597911716355793824509701165232 213487647567890868956107600292588145802894004434 202509637410392674703928363414132559839530757038) :=
      FastJacobian.slice_step (low := 62) (len := 24) (by decide +kernel)
    _ = run 38 (state 318804712255930605478404507417451265575824379324 158235815828031415040593476689947889521756498142 350401272834143353654758083605141025485159861225) :=
      FastJacobian.slice_step (low := 38) (len := 24) (by decide +kernel)
    _ = run 14 (state 17507383754845830967522036152106572142461942350 16192069708164207800169836279664157061467827442 262197333777652255614482817018103960794786714645) :=
      FastJacobian.slice_step (low := 14) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 14) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime OrdinaryCurve73_12.prime checked

end OrdinaryCurve73_11


namespace OrdinaryCurve73_10
private def modulus : ℕ := 16245175709345094817451066352527145158824885455633922755601
private def coeffA : ℕ := 0
private def coeffB : ℕ := 9067594072052580102693861414268214540628658830861616962285
private def scalar : ℕ := 506207095081062588410878525707119180124805871977
private def baseX : ℕ := 12109860408286913473317084920459213216954985741969582902052
private def baseY : ℕ := 9037335216736904339313150047801850488133140983731176679233
private def discrInverse : ℕ := 10758004954785564270510133994563221865903391797822074314509
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 159 none = some none
  calc
    _ = run 135 (state 3134623326346613916670828925807816418560844016681518945278 3420141373423427166433425434550622650201282160621001778589 13171594241070691187283954829899884697167053901509465579824) :=
      FastJacobian.slice_step (low := 135) (len := 24) (by decide +kernel)
    _ = run 111 (state 3429596393377654266889889506710223214524116501140953976385 4015464860738093877375562129279888322029270995406941528471 7855174516608578991115737606545916855471967494807896141656) :=
      FastJacobian.slice_step (low := 111) (len := 24) (by decide +kernel)
    _ = run 87 (state 6196236118741800190649041848188761717860650639501122200617 3283707292562136858829948867599862727582924066732795539557 4023815911934475408296557369034411152768299536899786868277) :=
      FastJacobian.slice_step (low := 87) (len := 24) (by decide +kernel)
    _ = run 63 (state 10710869638320043558751102879582048976779166078760100293107 9084532099583118152066790979966622334362741266275949088859 933493229124535560980761013052409165575157150061179146526) :=
      FastJacobian.slice_step (low := 63) (len := 24) (by decide +kernel)
    _ = run 39 (state 14830483504962363876352410988711643297333999386060342093401 11264114185401354341319580458926318420421405404388961417064 15680816160262460740417572612254370691261376363190316603627) :=
      FastJacobian.slice_step (low := 39) (len := 24) (by decide +kernel)
    _ = run 15 (state 12837240565089212694779128439289747981695264709712188546199 11934538257070919691229801027008856454409560836875048336966 2666961232541441027186493868345084579392821306828253965398) :=
      FastJacobian.slice_step (low := 15) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 15) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime OrdinaryCurve73_11.prime checked

end OrdinaryCurve73_10


namespace OrdinaryCurve73_9
private def modulus : ℕ := 373546692202130509647414813856719500908312481591933812820500389713033
private def coeffA : ℕ := 359956871692978217506836445136350780616790876288990805249489146394003
private def coeffB : ℕ := 0
private def scalar : ℕ := 16245175709345094817451066352527145158824885455633922755601
private def baseX : ℕ := 229139840104175630515922051402815093681593239160811164573227697254521
private def baseY : ℕ := 327302410544067446390225923631513762935691960600915172670377100762418
private def discrInverse : ℕ := 190170801228353327858851999108451930527036642121702658303003005686274
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 194 none = some none
  calc
    _ = run 170 (state 126890880386033687117052764655283413530165733984336767237497715461100 273845022938875890655390093046505330990502822140136925250634304395857 88203100495719628326304994422071100180397352771507151064846231277454) :=
      FastJacobian.slice_step (low := 170) (len := 24) (by decide +kernel)
    _ = run 146 (state 327048854908577086936460210944341910544809101934881079233721912915506 347336929833939516350810844450019018169809071929745066120240478043566 64295043193467841529367563348220163419390540953284226413141214567115) :=
      FastJacobian.slice_step (low := 146) (len := 24) (by decide +kernel)
    _ = run 122 (state 54267853762187787902311281717393346044302696797671479895396625538576 9964890711206184248224256248707154069919296551237863889239126360081 135863527090711831226450760426893258937062461308700946911871385002750) :=
      FastJacobian.slice_step (low := 122) (len := 24) (by decide +kernel)
    _ = run 98 (state 272342894019457527380523656933208076191698873430181577532826763005092 30235234369513193974159363376430044998417890708229093200170570555407 302010448843697623973340275671975602781013365471035405735603229450308) :=
      FastJacobian.slice_step (low := 98) (len := 24) (by decide +kernel)
    _ = run 74 (state 187794623802222284234944587861058934081964280933114801637349334019340 358710947487309328873869915613635886404794258555738380120795561196104 226115375562639723057824255131407807425751437252424495912253652383002) :=
      FastJacobian.slice_step (low := 74) (len := 24) (by decide +kernel)
    _ = run 50 (state 313463115475467684934592641520873427140033676498561687965741220257735 261363901931486182865037665839633334609420349404975771853479525756598 51092377481644706871792432895842006421935124824510978571727889149251) :=
      FastJacobian.slice_step (low := 50) (len := 24) (by decide +kernel)
    _ = run 26 (state 249139926125677602638951693579844421882053243666658743202253825592224 36568824496130121158252044697809180986181416955915208954320650139143 207488135720733579381432771635352699802061700982668546183511775632759) :=
      FastJacobian.slice_step (low := 26) (len := 24) (by decide +kernel)
    _ = run 2 (state 29670190463445772717340536599052858090648112068503537406742700984411 176888586726551693323325203021400338906676965196684808227699885975825 178706559527242661135863028208564319414152108346637836060068272708422) :=
      FastJacobian.slice_step (low := 2) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 2) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime OrdinaryCurve73_10.prime checked

end OrdinaryCurve73_9


namespace OrdinaryCurve73_8
private def modulus : ℕ := 5698446973078966595090398613229276034502734684176037870803955778248487644771573
private def coeffA : ℕ := 4937271095242660869166127184016626535399155727458217744566689551920037603682383
private def coeffB : ℕ := 2348597035385151994541726458804373935214778165486415005432268043857755807474967
private def scalar : ℕ := 373546692202130509647414813856719500908312481591933812820500389713033
private def baseX : ℕ := 3935929920715609432827879151992010121870059102423201306878943323459950916413649
private def baseY : ℕ := 301119772174624854996587676962722691810474457832368658886984602599532301647581
private def discrInverse : ℕ := 817600478256795263842935249589870530649960907801133406045098296566878067557482
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 228 none = some none
  calc
    _ = run 204 (state 338355899016809472001147556523150303553738701079851101615306138125189913500921 4722103098270800296876371720521503857785825671497978972789750880890222250712973 5243199642223471846556544527516777147406128786314739527556075516032616837668039) :=
      FastJacobian.slice_step (low := 204) (len := 24) (by decide +kernel)
    _ = run 180 (state 365017124545049734393218812129144283678547180712243250507586952754747968918390 1915629313803032475485798111652524146086636595275733466315450671315473540797386 2686333080377120330795814475449583490233566324560687053524655172552760863151191) :=
      FastJacobian.slice_step (low := 180) (len := 24) (by decide +kernel)
    _ = run 156 (state 1811997218133465030416381390010524205969777115814278729806020825450519935825956 1904590066396232428032529386976922195015395583297761647773524155633489397304647 5585355084796429283834376499473171226886717588485931915496075328024576461222757) :=
      FastJacobian.slice_step (low := 156) (len := 24) (by decide +kernel)
    _ = run 132 (state 2375564511798546088764443683043437505128241383144582408497036319534987893259351 2628924389360482126068329561907440493414267125673941128149270462614996799801101 321448970615511023582852563965130663684427213920200396174702803108394094375636) :=
      FastJacobian.slice_step (low := 132) (len := 24) (by decide +kernel)
    _ = run 108 (state 2304433193622397757954697687179042621533643699373083092721896713998722786185800 2107812418849360925636802931860576348149920408447004817492060194624939987420860 1723076101564548712944298303632198509174398026581340126784649159009831659470428) :=
      FastJacobian.slice_step (low := 108) (len := 24) (by decide +kernel)
    _ = run 84 (state 5379144688216354142428417641187402813682423047052174609224595556381918762894088 3087374155686465893533078323585963139717350031285605055268766637029181410179572 1002616335724971119425183169595722632688246163953245437927246014062105459734149) :=
      FastJacobian.slice_step (low := 84) (len := 24) (by decide +kernel)
    _ = run 60 (state 4873001890339304820558910328645902287561826938981256035221317743992281612477748 1272731096943536641325253420032885310892557105217024508151979717881139766349536 5502038122969451293017647317477188781513610385474021911389340388504040270033602) :=
      FastJacobian.slice_step (low := 60) (len := 24) (by decide +kernel)
    _ = run 36 (state 849258697357317916782531570492866385156655434322155641417590215214658362511478 3830183162098169777684913099886384603453865976130369208278116056142455335332433 2441202739214677793550987547684499381785724495799506090862606259594285019519412) :=
      FastJacobian.slice_step (low := 36) (len := 24) (by decide +kernel)
    _ = run 12 (state 5411536864793371562132823739981001778190638065122734133144784919752163320620345 1902983532814054515224808942217432962641394332702693313062072826066411726966935 3039356154114824641381642954503149958530841586382499735488173126142306971338905) :=
      FastJacobian.slice_step (low := 12) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 12) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime OrdinaryCurve73_9.prime checked

end OrdinaryCurve73_8


namespace OrdinaryCurve73_7
private def modulus : ℕ := 120433138040453676948980023553061933608797891104813008599122759495653375674392892840987
private def coeffA : ℕ := 0
private def coeffB : ℕ := 25125656629300876986338325788328089033606506624599440015455928917909397871941571494305
private def scalar : ℕ := 5698446973078966595090398613229276034502734684176037870803955778248487644771573
private def baseX : ℕ := 101978185086029418068113420671001225526223503545689961185755490374882867220959080700694
private def baseY : ℕ := 33432338756455085865015129154034619337699103933530018648138573459109798754557835945217
private def discrInverse : ℕ := 72020855324241467672215942588006527972637306783402211468751293528002099172907084044192
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 262 none = some none
  calc
    _ = run 238 (state 35565670040253429413008446950174328113636533899416895767358044375409528203998472963724 40694178120028355286411957078079036231246501181457011285994353777864746476835459043171 84243308834867645766394362901466850914262832970298697279339791279817163666174633223316) :=
      FastJacobian.slice_step (low := 238) (len := 24) (by decide +kernel)
    _ = run 214 (state 88212012018646396438517253019317748455657228949384791421504215437877076483483934025808 112171994084923505079033505455863665186511531206750653242394468281572309989157418787325 114788977185119187801741872742323986015305978917687930246247726217229067343384373114272) :=
      FastJacobian.slice_step (low := 214) (len := 24) (by decide +kernel)
    _ = run 190 (state 70756940483716039248012912397717797193057284157070905859691881703755954274884356998803 67332128982658143709619475112588336685862030953168051380268832031449910878737003066263 26888916295198649275103497600611462252204445162616372871267484456363093604327062835280) :=
      FastJacobian.slice_step (low := 190) (len := 24) (by decide +kernel)
    _ = run 166 (state 9051760958751833430244564558069138779119136850006304787842628849243972148204824846917 23877006987384756625126799728671431350928892479028792010133288979875452338480771041176 91143898261223370045693385073957978925530375506749823188451916427085453591594081993321) :=
      FastJacobian.slice_step (low := 166) (len := 24) (by decide +kernel)
    _ = run 142 (state 57981675310551202472561942164915378202835138184315716863373555763602149162602185433454 15583951203273982036527717058327250007252297262997534082582204739862312660891470469148 117084639872551318759546378375268081154696840950062309456141486117356416988850946613044) :=
      FastJacobian.slice_step (low := 142) (len := 24) (by decide +kernel)
    _ = run 118 (state 84750434108153595526776958211299264315853214061916609775012452598898240588057004517627 38057145334109779560124493266724487263283715953380370215899733163189730774358475976229 70416613173395191419107810499818796205637216519068735740508582074082758987077632111693) :=
      FastJacobian.slice_step (low := 118) (len := 24) (by decide +kernel)
    _ = run 94 (state 97044841825499529310990452942988767357854136962602972886437067440984560284381137430572 7141547073953971431715254193771930284269578622601481396127096884010032847859011814089 118199862020625210080929910685860971837717925642699912629465643529890725314391751368683) :=
      FastJacobian.slice_step (low := 94) (len := 24) (by decide +kernel)
    _ = run 70 (state 98037946568588480834588579621507586235637673779679771303138300860074224332613003099878 100170794476147631515336921177902693485206787550149915795284364123263070343770643498216 45602250368510731866128062636622170029795637076087170107397879820532609061118156540700) :=
      FastJacobian.slice_step (low := 70) (len := 24) (by decide +kernel)
    _ = run 46 (state 25356347291754134250880195533591600488855553648994447841287241470873165427391587228117 80360739774278727277336231182232957480146347270957304756766238659762735410818537656282 63019195946634026662460621738650355239220175239881093223702737203712931534610010963542) :=
      FastJacobian.slice_step (low := 46) (len := 24) (by decide +kernel)
    _ = run 22 (state 100115040319664137323834304134201379935652098516919604873328454167062322327689520327747 34834076838510970471616182759617015004309110951729590306105954847640594515668487065264 7598592340451748702771970842856871798082220291445584335473846552284336384433031825648) :=
      FastJacobian.slice_step (low := 22) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 22) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime OrdinaryCurve73_8.prime checked

end OrdinaryCurve73_7


namespace OrdinaryCurve73_6
private def modulus : ℕ := 8762953286472249243823121271756394605916051367743764416161928281353387658194819338032854124245665299
private def coeffA : ℕ := 0
private def coeffB : ℕ := 4517171189212813019884345545978524404441385504427652372894546333295939783623372234283258109319193773
private def scalar : ℕ := 120433138040453676948980023553061933608797891104813008599122759495653375674392892840987
private def baseX : ℕ := 5366040017029226862438552814462481123149465521979519839048535849453481693662754374650181734729178072
private def baseY : ℕ := 5986201264900986856423864979321338091069523558516406895655246708432803985454105077898683467742323247
private def discrInverse : ℕ := 1654882818391170325848309261451001050132798408609632761692868703293846816029974815541657734907746616
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 286 none = some none
  calc
    _ = run 262 (state 7488026563763154619033310572859626456298520645227806967710086408060480309132559722433642409952972668 6678505981880524035255060973306545298533297508162863113879858982637938417796390857866980586546091209 2440688658485446266760077434976031292068644154382661450733019996476677144277260903169902220205401772) :=
      FastJacobian.slice_step (low := 262) (len := 24) (by decide +kernel)
    _ = run 238 (state 6929053574465723719276793273221297476601543353637651293871724014733420195706048283992387004265594896 6069465246443574434945210944449732639052087147028134517804310131598910368797490027676393522161193171 5506058840145838128967724891935198840525445687531803882889991840408805212128437733859712139799215343) :=
      FastJacobian.slice_step (low := 238) (len := 24) (by decide +kernel)
    _ = run 214 (state 5307444408146623390193703488564028602089841633767463278428877457327262086343043406634775293648174797 4759770114431431544833839003291332580143060935319129346241825647425959730177239821042243015476182255 6221517585156305009218019930495399629356272411900916780267387738318639389835763501668539770318095638) :=
      FastJacobian.slice_step (low := 214) (len := 24) (by decide +kernel)
    _ = run 190 (state 6684398116128098244083783911674135996301671278604555697589413174064706470069268901581596808186713789 8099447551521307200370775053172152204383036862224680122649832628201163447280020570774857933930916296 6385946327925577394235518862039174088294074264979310813574450338553954134507662223336770849273816206) :=
      FastJacobian.slice_step (low := 190) (len := 24) (by decide +kernel)
    _ = run 166 (state 5208901526515895905776640536947449317641788508466659917304652945109371466660658758872521099610317823 7492753397995846501540269328822047162116404802529673822770590647057569063514884529283998620044399644 5677973021476220016406223800235548196019382175839031530285560800572598734290123526141425385422694565) :=
      FastJacobian.slice_step (low := 166) (len := 24) (by decide +kernel)
    _ = run 142 (state 513278275826384705912263522396161115016601762640628740087855468026343224357598212036741694868683284 7097934827436237436296473777533475786070988016379930173118559525385308896153613295327152262825478 6097632313838047469344497363085437906680703367173135334250167127472034736470687153748783621195095012) :=
      FastJacobian.slice_step (low := 142) (len := 24) (by decide +kernel)
    _ = run 118 (state 4007641806786468300033541563951398840336007273743931325705478888254880632006467941011430137706530792 332595484808151557402787958776458726003732456560405902008769383067356690865872282666168713558374243 7243563585343070293303483907719687534363847836530816557580810652705593679321774086872478886018351095) :=
      FastJacobian.slice_step (low := 118) (len := 24) (by decide +kernel)
    _ = run 94 (state 8362071852933576189052559709307611614965331376548725354156389393474804821348056155109160691206202738 7653061147572685646033070930341645547224328045696715433960353666545659719381727686950766829567899039 985881679469303453779702523248578552581454009398984108033215804186166228395139385648211641413767990) :=
      FastJacobian.slice_step (low := 94) (len := 24) (by decide +kernel)
    _ = run 70 (state 2342557495996939092092373776875834209461776510773184481956159221256219396401666739727621539314047719 1710639214519783232849915812422262070223339361392222543194654891476452538348451274899801406069563353 3625943348599202000123003759762216453538660681786176635619524645411742023113422820943399097467517534) :=
      FastJacobian.slice_step (low := 70) (len := 24) (by decide +kernel)
    _ = run 46 (state 2679439089276067751575271420202413093281763966006112145320793791618708061246572381956208139753040993 5712153211805223533596912746593241027336437164684106977104705889654782417216216568260369908612001013 3160515411207108544635973574247432998368419579183102066889361192612071324517674482731405721728194254) :=
      FastJacobian.slice_step (low := 46) (len := 24) (by decide +kernel)
    _ = run 22 (state 4244329729780611556592253415749998223621632979509904068476099028428638737231892355530843951824988347 918383901424955633863691916246949387935326023576015770931179955505588573948804403256262145656747101 4712548105286943607673128931471453525389562608853391181924534290971077432347806954457840181699944474) :=
      FastJacobian.slice_step (low := 22) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 22) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime OrdinaryCurve73_7.prime checked

end OrdinaryCurve73_6


namespace OrdinaryCurve73_5
private def modulus : ℕ := 167582718650495294538873371201069290443538566356731776475450905410899035812086364040720429027039161528413
private def coeffA : ℕ := 51667875
private def coeffB : ℕ := 34602493454459769122819931391286851127095422439105654724042545498050289189036406519729113711711116509459
private def scalar : ℕ := 8762953286472249243823121271756394605916051367743764416161928281353387658194819338032854124245665299
private def baseX : ℕ := 75898487929159609827836353641017973210710385526479840143997571673149255770272643870645784453532894727098
private def baseY : ℕ := 76962309626955338990860460589109417752126036836020508856806603766015452969766111403327063651227268058033
private def discrInverse : ℕ := 114032088148294649373501403176265866994979659947534019274404458352129353912358536625941626592839965928546
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 333 none = some none
  calc
    _ = run 309 (state 71196210460923862652452176337925102339393750556731833221651629704249888022867376663788909958724971423123 36060167450498102941597323624316627093534350404809936454307090442316816253700012583331405403519344897859 38968570556199126319974784627651700004479606727884353375735385084477808845699287504971338770014508145767) :=
      FastJacobian.slice_step (low := 309) (len := 24) (by decide +kernel)
    _ = run 285 (state 109629820106868013161806417802461927866315268882525015272076721497755624030245879727225578388992835790051 25144102659707088619271677843414587516984459172012775162703366684317276552246476574067390225828036472831 95860180546811028775625040598406569339942756983621496000264750540961283061327997105469925486780957974538) :=
      FastJacobian.slice_step (low := 285) (len := 24) (by decide +kernel)
    _ = run 261 (state 27472990958594611271565979830187269305079377046807159846364844529838972696316683050295617461375842293164 43929321221886242318139255505832144880406428609947060029503238637698782583224139257164298653439998279321 60212889593578431681229266511092467204326051669160275956568093871057015002053161049090542626533320963383) :=
      FastJacobian.slice_step (low := 261) (len := 24) (by decide +kernel)
    _ = run 237 (state 66730064633533632546687217380703027493352762644397964064607666946356281099598706580541770525128674383861 30357724031602957691766367611827561434671807694397701722225287744109432434350173460945149619249218624215 140742660969983596776370110011479550411182036448947295007792479614457831908092948496309372784649743889891) :=
      FastJacobian.slice_step (low := 237) (len := 24) (by decide +kernel)
    _ = run 213 (state 66278929689622267075420929176013611370672259160524704834024418985499008521469432463241503472767261082459 64598588000999020237180207637650620287342672012790309058155878082342791023298731042896430189981518060228 39466050794496115935332335491070334700841704854617407814279895928769942450111511017719456902961975934120) :=
      FastJacobian.slice_step (low := 213) (len := 24) (by decide +kernel)
    _ = run 189 (state 19536087210662390190917447965014390829359869484893402657511432090780447306900994638187171507244392897252 131016291735690350652835375009259891874289039914935810124083905788144289255265000242253648245028919603200 77853978421193146566253187223315043156640928149153286591859451601775635257568519546284261398915454976611) :=
      FastJacobian.slice_step (low := 189) (len := 24) (by decide +kernel)
    _ = run 165 (state 29712961580648880880220113032369517152098308382435078483755997593832086546150846466375205185083637126350 91774944777849677385601194227344052325724759819956952206331664171619068499520792768384795146743093128850 164560118991345021988684486525044462379675992194080559773214253190885826703759391221389613390307920838601) :=
      FastJacobian.slice_step (low := 165) (len := 24) (by decide +kernel)
    _ = run 141 (state 159677586048618589345001339898927718401793170743678538912025490751539411766813997116259823337661796677172 28827615440273725052568176398539430412671428132727877784791429488669857491374558459673039202957591214201 127758011731268353927983770748103645421873630960790318239952461131918857106930424092940483443300053071325) :=
      FastJacobian.slice_step (low := 141) (len := 24) (by decide +kernel)
    _ = run 117 (state 116836451389770919965424534676881887230253117075012487545355228063132152433151808121648060781281360276505 20177646706433742781911370936867464637620249567386194003296272343428379493405108142249224969608269642934 140452500730237416760969937114861039345661446735167808776560424355274752199702851352206106089487637138474) :=
      FastJacobian.slice_step (low := 117) (len := 24) (by decide +kernel)
    _ = run 93 (state 71304720113696072686722567039283193112362543341277306071236923528088209677622367758568880700734238997860 43324737433950566228714522159690532606021988880341705805413803304135776369064853705341879952066102617265 131444929612215627235042540590910157782361912015465540713081973605705904557123229214349837814356980717862) :=
      FastJacobian.slice_step (low := 93) (len := 24) (by decide +kernel)
    _ = run 69 (state 134347795312008858738823543204016129268215195988734762494127492586930345070463419112741513112643741824345 66876026651676760396847922649049207364160225394790243647268270416817171883240192102866443761581260400794 129486109766085379428948915936962896795776435352316982610355344141586957044362116150596622512160861694424) :=
      FastJacobian.slice_step (low := 69) (len := 24) (by decide +kernel)
    _ = run 45 (state 36966963726238086171896601350567864717549119876499678698363232367486544318706061458022060369414012849986 78712714150329894949558386956095707996720953512772178769321628094869988027706829008805680931008774787010 95414991269139211486366122672128013387872384043198629599697021769285667340072837748511721461746192379617) :=
      FastJacobian.slice_step (low := 45) (len := 24) (by decide +kernel)
    _ = run 21 (state 111523367438242248369213822782259394220827764757384322357056556561690935511648095090889159791428786857480 30152237538604770696976475054732385293145561516184653571632642852879707836925663524438328578533098308548 110320935479310542250553914821632352053939812930494167736776174742687009306440253111245774794777158452722) :=
      FastJacobian.slice_step (low := 21) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 21) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime OrdinaryCurve73_6.prime checked

end OrdinaryCurve73_5


namespace OrdinaryCurve73_4
private def modulus : ℕ := 49918141602997953168560907830105813233130155417822304928768649672500283024485325839184934889227234188522912956210569
private def coeffA : ℕ := 644499699224535917479259681969010749633242074183400631184421214773353325868126584511085909234555044897472527792644
private def coeffB : ℕ := 0
private def scalar : ℕ := 167582718650495294538873371201069290443538566356731776475450905410899035812086364040720429027039161528413
private def baseX : ℕ := 23324517853862476089139791557275254436876711026626052359999990025904311360129295312361961009271776792193347465804
private def baseY : ℕ := 17663073130242216785704185111411738031843434142198677381612667274888469841305546260751504047327145755597580387324830
private def discrInverse : ℕ := 161124924806133979369814920492252687408310518545850157796105303693338331467031646127771477308638761224368131948161
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 347 none = some none
  calc
    _ = run 323 (state 27795752437229600090914201833395094038670089375279623481306912143659938849758786257509549609300100983471526024907970 1164647655207738646149157011573702298147296014537969708211710236721240730133655832528765935978042578550154852734003 29937872867136935675272339822695910011177646624669852845344703910440026158515796548102004020035469104857835256953626) :=
      FastJacobian.slice_step (low := 323) (len := 24) (by decide +kernel)
    _ = run 299 (state 23476001422772641913926633612165418760928110040567120989094624118125258790409933427931897478502221156907049136748477 47513590191376546421268609728606509002268064669356827682585858089040694409289924725180130231449299914698322788331524 19198217678111596113710559322385982829863358039271706773340503965956781389533130159009409124332278758279595031092244) :=
      FastJacobian.slice_step (low := 299) (len := 24) (by decide +kernel)
    _ = run 275 (state 10880189366400054859995267806850630936559517170020323448475270813156570295232286556668125421526292710591368130905865 47149551324115309313191206343055831967229558088015079968921638137677027655563434429264397473852610251817423312210234 6807746045219166015253063551212444967466459203197403903812778894371851412980237524806233614220671330149800016337507) :=
      FastJacobian.slice_step (low := 275) (len := 24) (by decide +kernel)
    _ = run 251 (state 9509511278401632875809048106046611716416063152585577673277237359894047316791066206512259349570085470130995871123783 19106042889889425521125118938778057795189130340257663378900824886625320288146868135549799411137591407283094894451054 13003568211721055625673129619893944504073433091574564195054871457684633151422184407590201765886217864595594174638988) :=
      FastJacobian.slice_step (low := 251) (len := 24) (by decide +kernel)
    _ = run 227 (state 31092116747361074168854793252006641090484950926354560505558357963241397338814848504987264085835751248196262974859294 11828521646051142181179087193852196006118695144686630717460958979797613183342604078523772217114693592353371934514305 3916411477533836973957343432106677605583750943225015947705739170732562084743511708888580100626489494217283536764467) :=
      FastJacobian.slice_step (low := 227) (len := 24) (by decide +kernel)
    _ = run 203 (state 4720736624438969733814342647470115729946542729470461747439451060262655787859669514058193841193588040093833975672057 43950896811338081891983933811207587163685997397256063150659369427102616679916406382171425781111797780474582926627107 35387412700405686849798728053897147024176233764749269122349930298717053852454802243296199860437996464840499983873824) :=
      FastJacobian.slice_step (low := 203) (len := 24) (by decide +kernel)
    _ = run 179 (state 39888284897240922334201136448458465772662892275904510166993905705967854141073762042812485496454905763889204079264336 13866365007150712223175409871013927975193043075868406256259439018216088546738951158188707664771647308538378482875431 38121795277947839424009024714191657639192275982725006665741295853772682358925109812445551078134668133336314633623149) :=
      FastJacobian.slice_step (low := 179) (len := 24) (by decide +kernel)
    _ = run 155 (state 28972075909248851333512058976546336521092142614274745198598382005749070024134933628260223905475657201241338443172456 48235299071331857330547022028770889033853644063286812725144312003569857539149071585510983907332369363120361237282025 22712999460272558808538995913144064621027797000749951930181103088312516357866025044923092865086870443489309249058468) :=
      FastJacobian.slice_step (low := 155) (len := 24) (by decide +kernel)
    _ = run 131 (state 12492162853744324744364135712659843816179445495651914905249304943078241155062866820393271149658309447770690635812693 8046147222166456534341423976351225668814826436275235119875344108429131704116031268748432931148088144409870273077091 20653317166216519056075692972382800871413521911834268235091520077009829405160675988634798175584624008118631425827218) :=
      FastJacobian.slice_step (low := 131) (len := 24) (by decide +kernel)
    _ = run 107 (state 24695034747516709311340143547360818547487200769575625234511821584359338791515657705992923478867817760534950854661439 14671216833910899340966798604352102016460220292273416037935864224648948413599098221009162007936294845005416258128250 31592714714745838455886901343791734645309435860358497913149901754050702189119926179834460469768093846280575594219947) :=
      FastJacobian.slice_step (low := 107) (len := 24) (by decide +kernel)
    _ = run 83 (state 4923493003373353510758899276861843263856846427355286719846347117010396760223416894182984309815589939311373106979414 35185006674159226776634471806846433058852959216839489546459657901107434583050248871676026643684765135104480053457891 10181694806921696931588062679473868172177845664225451420413551283235119532822862046636555110263950217642101866726869) :=
      FastJacobian.slice_step (low := 83) (len := 24) (by decide +kernel)
    _ = run 59 (state 25851057888586182360892555553086376095147493391992481037272700169475338307756849127926709705247063764707882765630471 23314071330529312430637452707237908297685687954437813534149481962486190020705885436786763422313702093274511375143121 14603198628881387063286461841611973829692290264052732806758637986707327652607205064936937943418195910278198088380545) :=
      FastJacobian.slice_step (low := 59) (len := 24) (by decide +kernel)
    _ = run 35 (state 29895182157513868568776914553870108857424895575484879960858974611769585140635978917928737937778979436055815499278240 39191122863864720451425361469641480835769452616354980336805665938668319738159581619092800478006846801837651667551532 49675917718897022525193819796960544096589039613618635494446136680370591312283668900426337075730827794709919691717227) :=
      FastJacobian.slice_step (low := 35) (len := 24) (by decide +kernel)
    _ = run 11 (state 12371437590610328154917290984354775913984157900202204198375684155124687203158090906280418324194788287057449384102903 34102406242732964819714384223214958265649768644368216392314475164746378247531623352764178205106949568698754427641358 21212400692789012766264788100086570997770652291770611139552122504879275556128270939445320791935226784960397564001721) :=
      FastJacobian.slice_step (low := 11) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 11) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime OrdinaryCurve73_5.prime checked

end OrdinaryCurve73_4


namespace OrdinaryCurve73_3
private def modulus : ℕ := 243600531022630011462577230210916368577675158438972848052390035808265726614363441898158874035502800182900391156675610609
private def coeffA : ℕ := 1
private def coeffB : ℕ := 0
private def scalar : ℕ := 49918141602997953168560907830105813233130155417822304928768649672500283024485325839184934889227234188522912956210569
private def baseX : ℕ := 108508164015393305253767773287655424191768862412328716297300894442855510846585202399370072023021181204529377608975221056
private def baseY : ℕ := 11248701919001708047535295937426914451952172124112758595355601788650905993343632507494177979385851165793936294787526648
private def discrInverse : ℕ := 182700398266972508596932922658187276433256368829229636039292526856199294960772581423619155526627100137175293367506707957
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 385 none = some none
  calc
    _ = run 361 (state 51959333971896922377586912720024843967447010233711174619281441374848728832592927002649498993446975975171023296773157577 147965692653223076678240233323015649873426597325155756473961099140019903885691679897255138043394353519025919020261275416 105707702869057311620351517683909897735652461007136234361820840853720694875658999575442873412463132101770999359785565488) :=
      FastJacobian.slice_step (low := 361) (len := 24) (by decide +kernel)
    _ = run 337 (state 150076776052426243997994433443850631939712702290694647121444993404850677157397676812496797665275218879686286887374067 159967880635836471614701958705907586476783318794808821388882511974507496419479329313058663647383179116049987460545704197 220573415006476253045043448362985937173628741351759036665337986826974332931679634847662619562529605525621291395177917592) :=
      FastJacobian.slice_step (low := 337) (len := 24) (by decide +kernel)
    _ = run 313 (state 204365745589711479923518204502206208241003185732325299669526866996293382063262001203722876095523744730890728040196905169 144536350666471542276767732435627587925371425769219454308878860530158441749232524521010331682548360992844496511071465803 115936628402888802582764733952378409194938577150647412860514054638426657917076002214354181599413044439651382879122970562) :=
      FastJacobian.slice_step (low := 313) (len := 24) (by decide +kernel)
    _ = run 289 (state 174192675282065192844148349520635003439575352006947595656944696233407940340458250850498103227805592684651418078914345526 153014175125769371786323918348192286736871159081443099840770219199150969940920874190159301811788039980043089561155063796 79997370212746698454326966990595811504475434859742593053611724687960726684440706897877405443075520548099194693626992457) :=
      FastJacobian.slice_step (low := 289) (len := 24) (by decide +kernel)
    _ = run 265 (state 112250122202473607876817127521851193198132709444341161613487344219794782304703898092450708930631831172618550640340174201 107612564364718553093774215087065188587824197651303010473163333668741141575618021565492946043934260698914373268087924829 141094824909392432838739400147635049760365401961633937697900485743462694074878199065861717091347416211522902220273133114) :=
      FastJacobian.slice_step (low := 265) (len := 24) (by decide +kernel)
    _ = run 241 (state 150992132510408297955862491874030693130458676459710789891660517157936552226925826613476942599334510800211792761417932631 237756493192508265087493782074836607734221346656613624481653847073345839392062645211300208214476254009214366978978093952 90797992542434851016753970329506005414112665343976937026397693332212440260337005417209222115971922260858657359831446096) :=
      FastJacobian.slice_step (low := 241) (len := 24) (by decide +kernel)
    _ = run 217 (state 161035029786939632071664250546789286390061558784494466584923607929669008500722877588360726208074310810694330999808559783 41883665400012816885171103830638282081834415704949556031795938975854249457521599353746879967786279803502676501540480198 135573662892966457207241566557362813365149669125267346467249118766395307884000471386784791697922042545574711761826537841) :=
      FastJacobian.slice_step (low := 217) (len := 24) (by decide +kernel)
    _ = run 193 (state 206470793546440333996275606952026266991033915922038237188096731608913290861426270918549145482506828070861916670043154606 44239178177384313116748400288889496591135515986362674419487961416254765725097784966908927621087732182857973640817536616 131300065385921677701456555445054111286212544763810555419249534041466412353607435008535908650497946263744899113331597417) :=
      FastJacobian.slice_step (low := 193) (len := 24) (by decide +kernel)
    _ = run 169 (state 102392886466235072927785053575864154908340609279607117249163786288373515066077204259595547875358905154623016542678940287 215458290842913722967425137208399905672331348018224530061237566502245494633146269810657596483120944133056892560474777704 157715740177921773634510429288360935535300804186520482659732746702253783529755647970233217728624700639068141699679584539) :=
      FastJacobian.slice_step (low := 169) (len := 24) (by decide +kernel)
    _ = run 145 (state 219836167367176876114262612631298754501385710742750113774070402367491080215705753514270414762793985344178170596231984396 140377110427609749136472782708556794209571197920657548496920722340847448832993721110745312396055216547155473518530612581 115297784976552209509401837505562950627212365706139492832125860765418389750016043784924552499538837814460161100745552528) :=
      FastJacobian.slice_step (low := 145) (len := 24) (by decide +kernel)
    _ = run 121 (state 176356812988817570852399427458354135623819678488297750957606451102110516755244799232529754561900953015465533484180648999 93250326733400228037120729885874632168215730165620901644399827450840596435748389839128870342361375598424756394765126584 68060090460761677607516934318141090916694986566849777857656756755428289784875913379988878595362262785680952725548018186) :=
      FastJacobian.slice_step (low := 121) (len := 24) (by decide +kernel)
    _ = run 97 (state 142742716159543417955923420899936269977007917614002998526114899701175657678693672821808692030409967196215078921522345346 145558549337827913883822597570354873387969980746024947409456870038402100219319585928664186198868446778643282937563954616 162659069912370585992473237944903459958239555400823821178767683357977050947393510738325179856134065504350916939150768842) :=
      FastJacobian.slice_step (low := 97) (len := 24) (by decide +kernel)
    _ = run 73 (state 52483473908953572416031685553873373274281224112315259847307048231455544262666273779605001556060942875389629179812874110 4798839107373624109022811772125627987060484621703267330320563567631266216748218483001985891742514826899681175786794585 149168509323028358740928743975154201202802839444578689640239340573120122396251166403665797955099131667696494037756292413) :=
      FastJacobian.slice_step (low := 73) (len := 24) (by decide +kernel)
    _ = run 49 (state 131794235730458249714027466658750575934205756115469655084209570351814644118841213133499086547577110987072130231465683023 69475472753304612668777567742726476885191962944331079309955140890303735796730495988050424317165476616851169807932165352 108726922157424611545518227682224027470446911761564662467377073606748153577625419078528539856877203311348981540950216167) :=
      FastJacobian.slice_step (low := 49) (len := 24) (by decide +kernel)
    _ = run 25 (state 233925306996438816071466231607566504996728336856784466548881354900712994314247416251648158215684298099751650386449072599 55935553597049218856955374970817817152685363483742688246868124426702933758501266269722309506135414528951485553746626947 78938892930530584710854662332635172129201491645890841165162052578855869697101162125789907472727630449041951852375772669) :=
      FastJacobian.slice_step (low := 25) (len := 24) (by decide +kernel)
    _ = run 1 (state 179033898354717048884341553758946029164668016270542078007218991049191239714317455439586377414943735394212859289062962017 45496490004005920507130408518562208955954462858500369419150951021393940323691822068493313229568600610241166423101182057 64340527455643116695384546526039002292290192873566376591694122194242532723893464067481006781049240937134642504150450288) :=
      FastJacobian.slice_step (low := 1) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 1) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime OrdinaryCurve73_4.prime checked

end OrdinaryCurve73_3


namespace OrdinaryCurve73_2
private def modulus : ℕ := 1179920026538666088156737576787992617797337775773022075368574182689812795342714327873233870683585361662595766885430277161099212055619
private def coeffA : ℕ := 0
private def coeffB : ℕ := 1
private def scalar : ℕ := 243600531022630011462577230210916368577675158438972848052390035808265726614363441898158874035502800182900391156675610609
private def baseX : ℕ := 1061469419426133345778711138938447588064930142411164287756729378714364454525782079619825813195817755151715402060398919823343499345299
private def baseY : ℕ := 506031982976097743460281020399862665950028375749648823335210393883524441821948383890187248680456018587106924705661436563153974007852
private def discrInverse : ℕ := 349605933789234396490885207937182997865877859488302837146244202278463050471915356406884109832173440492620967966053415455140507275739
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 397 none = some none
  calc
    _ = run 373 (state 476484715439017179877731476858449402867700737807527146775608107770164590149256760804785942009051462608714981293728673558786310443959 1032693337070179668444884525126715120964888532601353559617439710188694739396854850029635873018678231093772056111940989955419926336170 140146518662131705283690034343642661551353546339729082319663709886214064929979954372453924117527470361435717417246223369303690680083) :=
      FastJacobian.slice_step (low := 373) (len := 24) (by decide +kernel)
    _ = run 349 (state 21346092003634963897134436502276251868640446306157989230798409683510000693868952646840646301372921488034054139776019067625498022121 439151276464530164497541940789579338682762444088347714886351735131476633258500165846689690024085478574810054051198329160120421824004 775885570825524730017973300428801700058094902071490458319196512366642591871127670404159375192238275171485707264670061855946929902293) :=
      FastJacobian.slice_step (low := 349) (len := 24) (by decide +kernel)
    _ = run 325 (state 438514473537713331953241270777358945260117514828214175677863292791795636660325703669344590063990942002752959994992379572091512607282 862855752566748151357382702432712437789199712110495523153157259326633499214575891397408563988021595476303986239492310209904869803372 155879011347644481799029075470385636503948982954677429551950329401060454978270784097128395078183039470392029071734519101866150987495) :=
      FastJacobian.slice_step (low := 325) (len := 24) (by decide +kernel)
    _ = run 301 (state 526484934418330192167149094862258079739957387696868575620240727760174805273352980282044325776848485452724595614398619089966312393601 921293586445886356980182104423799611834266547993592728234673353536195173147023152527680140912553504471418090482549895851551969763425 149612830533355930980150985609046513206752759813582968342707930404222363386477780508245369453334867308464641444362723820851614521436) :=
      FastJacobian.slice_step (low := 301) (len := 24) (by decide +kernel)
    _ = run 277 (state 2567682521928494760523165351491958664913293784889170937671104286371483053432075917196964864142388916177244305786614726892218889759 991670892513651507523958936338382597990653971160761669168384292466390536807489343204899482595895016722971800307755864244604762216449 89043767062140432675910609033708430135799273645678559033556801168435225262544396950424018160396202976027480145425423595706556151238) :=
      FastJacobian.slice_step (low := 277) (len := 24) (by decide +kernel)
    _ = run 253 (state 1112572443611103174681902198724259516981198775387057070211979285384207413538545412450162352963989686871791658686917297047400925843832 552324454958732075285558601310148284722310496009734893877422923571459507632684931393683552206315300753448638494278432258125616509231 606681501821027464675718953259681132120615074497467303710680066334335619815321033397204568890751058990292789744301369669605311328513) :=
      FastJacobian.slice_step (low := 253) (len := 24) (by decide +kernel)
    _ = run 229 (state 792085891673503902454256514094658457669198945101138118320525848117476002767454775748363092666299791739720309300406171834569421520172 914664756273823435758635671659756197411636840050344843828103912213868067571866321337803415855288038867674056839584273173787604154090 573755059753204675198887464542370686012475697679310982630564713294968063700118920909591156089640255933687593649580351386433733852068) :=
      FastJacobian.slice_step (low := 229) (len := 24) (by decide +kernel)
    _ = run 205 (state 6380366512449570554710117244349403462511731315846886136460965308200778124176721410821194997709124276488155041949962677890291400899 1065819024296028952064142270873825013374479810175533386240786811934068961278824432294491518499853151162722311158679318584902108602684 162646361636708849015603684894502275305119039822610557441822123236207075841133500290168036699821144149536346805089132096780937038597) :=
      FastJacobian.slice_step (low := 205) (len := 24) (by decide +kernel)
    _ = run 181 (state 528185267947822120703370548985212502664556990028995198879453957410768048491554445402111306265544685964442076730012727896909035412805 128138406974531651569520332729406846763145869027684659856472679255802276461018013757146343249779535877895994101915969219084302513808 1029485318173089986753692545075568134603089692834351050364573243450551431112558878583567159638681737275246699908109418158036804686374) :=
      FastJacobian.slice_step (low := 181) (len := 24) (by decide +kernel)
    _ = run 157 (state 255711913407315372503835769331797636598381508459892487869339991265187342006593363067839969650469901271418484109723127673717588760009 144381563162165553949033340681600732952984782436223510354090398108033910053581530863976000681226378235609424622180665806184749333655 209258902841930511281532954582718980458771922637157198844757828239457111635266183008730774579866522010114486639035614322301032084846) :=
      FastJacobian.slice_step (low := 157) (len := 24) (by decide +kernel)
    _ = run 133 (state 89525082507374420154872294736297410118142399492204085789721234509306666017004127046297409761150632258677236152152747417863058221815 299435813327919830831028400400690696395053648267287842806272973120850526391967762500311373655897355277634701061094829175565645266566 988676742250763222059244634190632846976576772624618430834340530411806703432626026337826512826012400018383989655781325289770818711827) :=
      FastJacobian.slice_step (low := 133) (len := 24) (by decide +kernel)
    _ = run 109 (state 841858819562929688559554682342616217776136054282276172587115076722624307375131297364653178671098691982861991469045175995421116113565 22501909364784084548107243721613676794736947433239514715148266812919439199493931647154176763237797402265921077054399325173624652262 53359074543350579827619067840706181128844505561892857699794663129241042987371414867848794366969296499202635787482660423242250288080) :=
      FastJacobian.slice_step (low := 109) (len := 24) (by decide +kernel)
    _ = run 85 (state 923581414170072843713535579707765779255508719166606384598182016859058446328365517536553410101039473316292173384444962941368588074254 1036537521344952003442168626545727724687369738825933215050739280206578638696104597288824676574932982788149554345507077074241545467188 336741468335105796315538703218839790065960829958798896366172499450117842881427721882560651390565509938317531217336690936516061712894) :=
      FastJacobian.slice_step (low := 85) (len := 24) (by decide +kernel)
    _ = run 61 (state 57580736642809679879932884026313027555290875970253989082767499268770313965823534276451509089262272872859333583811888374251834334408 90256364276785861662191147966440399685846902081346704417336911443858210482038911856326520073121599835661389046575641045741880628492 806518162323841640307036429934475263059560727373131153501223389973025775044649103648711718015260756249952246858851850003153601950340) :=
      FastJacobian.slice_step (low := 61) (len := 24) (by decide +kernel)
    _ = run 37 (state 646393202262605760058907462681619085724318594786411165061218039376856732103059754364467067237236454547528498455925849245453393088230 1074947210025445480267039294492818320645546788872891972269573757035963982813765540946433676863099911210141814493124830430693066606450 133079309828635308429632664446040723248389843883421514813926016735677907783574706653210103997296670670685818431669225773600254836187) :=
      FastJacobian.slice_step (low := 37) (len := 24) (by decide +kernel)
    _ = run 13 (state 501244172689225740204865540364232733443295716229574369577387423933199927211976177914749778976119692056889132422011178562194508516449 765339576182150726009357853845605675384889694121775537313555872556117855222207204730581798738700701198736589279204724592133637450777 718774255392501089608039235445677706720088815046646638826528917220060737081281825042092901842257554831287030995471098941424136135478) :=
      FastJacobian.slice_step (low := 13) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 13) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime OrdinaryCurve73_3.prime checked

end OrdinaryCurve73_2


namespace OrdinaryCurve73_1
private def modulus : ℕ := 107368550217804773298975397263635805877661206208969875452481747346462973423136719887786494956392465026207820091847229019798545196315860207321
private def coeffA : ℕ := 107368550217804773298975397263635805877661206208969875452481747346462973423136719887786494956392465026207820091847229019796196918360300783321
private def coeffB : ℕ := 107368550217804773298975397263635805877661206208969875452481747346462973423136719887786494956392465026207820091845843946396469109810027759321
private def scalar : ℕ := 1179920026538666088156737576787992617797337775773022075368574182689812795342714327873233870683585361662595766885430277161099212055619
private def baseX : ℕ := 45420617311805684294610341399089303786048485924113691875555240169924732513224074082494389477913217352595089896335576555179006457480395162593
private def baseY : ℕ := 66702633571281536722965642946375417273827853623973843670468140687462227150174583077088012117234987979872622463370833427391771626399582954541
private def discrInverse : ℕ := 45865644433274982466992420279295896243779301774517088724254686952198877440524075606063886698882432871364531366101231199786637360384734178893
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 439 none = some none
  calc
    _ = run 415 (state 79179421893147178642647421230546452981881155559827476698606507426364049762419906987589468193364590340991948752300295871471596215043855386498 59206271114886727406423756563105681348137159403626947187747088538677141565061221419556141399461846993183074587612670574386341383224112047287 4900195268187706168117443309115173938536875640406973905187177091764044293791065844790252436889438066504058185668358873116384978607115747584) :=
      FastJacobian.slice_step (low := 415) (len := 24) (by decide +kernel)
    _ = run 391 (state 82041051572989252935837400674703674758657964268773259952797576244690697767061986752959586412633267386867916842913747377474822633734121793720 53559142955169926150952864411148108199661621600609140947542141875502877600811837815550242367707506393343022407613573199046296620105692835365 82228984002072457552992148768122216574575641080157277621657455649502498586022817924082803778455896925549355416584933740617375968551571120675) :=
      FastJacobian.slice_step (low := 391) (len := 24) (by decide +kernel)
    _ = run 367 (state 53500471858511866082056578563962955381755004523567346372051739862678946856082945733410531074394698575627925319705496157489159073962863627101 43021513307478824743615472680930388548559419773054879655334430461263578772541280380914889794495262007034367029061853299400514959800705883573 55704364915543119246722176712083438857586381211864300179716662079846511463871381850686447214441919421542417487730663822739962402094965362687) :=
      FastJacobian.slice_step (low := 367) (len := 24) (by decide +kernel)
    _ = run 343 (state 5348358922578396557238767141458122081322105651845627422359868382528313214026148008037486202691252715862729571673503159106119287687095648433 60550496064991273026892008750031263251544874131435757371342478587328631982288506207469007695335276910433405814949817144138853654705704438832 67938028056739078843321410126616985826264482743197576274874774798278807702784983706814850772765110115333580166870638973947705622135839274997) :=
      FastJacobian.slice_step (low := 343) (len := 24) (by decide +kernel)
    _ = run 319 (state 93477362551137681320829227220076168761800271549010144525833795477212942713357388920117461904143836269114644428623415612289288512019273758793 60665641122990409953261053937086497048583628168409441336650240904073874707578646991849209026474646222944373323818349868510363524089490288164 36336852356493344289936434193573132140730743447543856710371485135292652005598455319591541798519229149764929919654842086189316252439461661449) :=
      FastJacobian.slice_step (low := 319) (len := 24) (by decide +kernel)
    _ = run 295 (state 23221069396574281232719335124199924316770705845772126364028519220916138096193179204788143901437743011038884704211080177381905468871835814936 42381233465906091138664285103471046096952141666190365485099646200067242621886295684471306771426152016931545746395649758489571755907518693807 61064051145005171194736874270973525544587796108110631987576527952970483235552845897805670124587631119532457521689802782176055756999913878406) :=
      FastJacobian.slice_step (low := 295) (len := 24) (by decide +kernel)
    _ = run 271 (state 41021123324320306396742447544016184701193728749598538397110209781400011569119884094282574340879626041314093906754171374642630816696903101372 74924882999837084870821542626281369573310188146477036687845659445228566825782468427484627746888486567374508628566491232060045220919406370375 67123606035150533169060584288442799984209747569557720770211938314256899762563665408860661725134611034724451451001240150756147163475011049238) :=
      FastJacobian.slice_step (low := 271) (len := 24) (by decide +kernel)
    _ = run 247 (state 3133987800536340159550718177713483463808315070853478591581444075844423373628363990098971387402544976871760817229070716942700055538236920301 41005599866789110614157457034577190724246180761394120503304558717327736292006598840118600420428438759308119877851478198384219210956831660067 6452547262689584216868461135165792757125954434306000589266003161183365446901717712051991703157873498313937509709355972564369146453378811582) :=
      FastJacobian.slice_step (low := 247) (len := 24) (by decide +kernel)
    _ = run 223 (state 23279141308042158813674479785271159239428892745976543262995505643955652096659672651562363367823158590667128580321975123900750191925701125871 50151172089391968541179410693868294489369145967860898255831277751878926850648597546410207302274531173085124755207906659665385704226217380949 67819725474947055458696290283912355382053741062891390810821865876337881310811577727300811518168568407241392478822630449498142373318930856192) :=
      FastJacobian.slice_step (low := 223) (len := 24) (by decide +kernel)
    _ = run 199 (state 40993342776487954575747852385254806872268799956350842193166420315043878124043354928282163320157201758020181711257803779897649060659121716577 76643906445928803156202037988886043218089941341161921313467426081241872231298402097445176086212639042128839391724733292497199144875335433488 86177069415287837246711840067922005300750981495836499722647296151533005512227964405746409566699931987296884217833194034493707163570021689475) :=
      FastJacobian.slice_step (low := 199) (len := 24) (by decide +kernel)
    _ = run 175 (state 71602727981132903132585860519444205578521382334985280181831321960798092754516010036988545810471945396203506160740769196283138370601038828623 33762415397088858353672028269334285701841756595283219992938346556420915717503495405762367710168157065937862848746509645636232475722227153629 42989217742655677299751730299796151484035435058231056092365175238579366899251318246428571427990011100275484179050671158325420769207686151224) :=
      FastJacobian.slice_step (low := 175) (len := 24) (by decide +kernel)
    _ = run 151 (state 69842317088040742327947153134733440323230761066279273242738285654430802546136473638774644447035376285772637440433821255504291936704271803279 105484053534287536490689838435589572611999894231170876807778136223065133888355620238617070704666542124663641508997932514234056736021048585189 600060297803168791350733654102401723119662546166168637199313279296711185285634066003111270624730556987051149575799844272170759875180194404) :=
      FastJacobian.slice_step (low := 151) (len := 24) (by decide +kernel)
    _ = run 127 (state 63998498501685603132494150624978137298112090591064240476722737643266409484092099019650546318917541767762570273104996088408961658099974155666 15127849775198207221749900519757043559746835853647490712712591976103643988429775540632289136278143609783230627710005358249760722738919191864 92335427040699967053629546873915860911610520165981605470960512793877297094262609629692250181519559782033974142842264761785082132016457815544) :=
      FastJacobian.slice_step (low := 127) (len := 24) (by decide +kernel)
    _ = run 103 (state 71613823208764090464442438464918739934469810071651388080319708534927818763655627822075471006593532358138633035965441771099516380772382117777 21601056272800394414121482919933336133145615007313620187061544299586586923118566240102209197927356052722777686643406971672389434021036818349 4619889625402782213459731109719944814721683874567366834495945009935131024236247069799920536751757695430228323090583895164241542543136548238) :=
      FastJacobian.slice_step (low := 103) (len := 24) (by decide +kernel)
    _ = run 79 (state 4598233655919085644648339964470066132370262624421668443487688411132248402458881519318195704942201582822867702375771908916602750598449372986 88733845609584194294980490533481092726655249766543649693539534507636353702182311173824933624917866504890394882942604045471716755498100358609 61813720196152157999456275569946421395942207802826980624240587142499289749800044312489583613960567894394097475156511150330736497062538147884) :=
      FastJacobian.slice_step (low := 79) (len := 24) (by decide +kernel)
    _ = run 55 (state 1680753470793918488049314656516359615313775008716395783121447077699041018735199616126325776579851310267640127745621560611322543840061440545 17147354345369242616351878401949913736382995902551265048543374661340657687623037985803920750596462455461489813175768409672257500715358054347 15746806123603128848082160352776271475089642572358018737136260420936956445589567080936863757413260218152087319763148314312779918977440642977) :=
      FastJacobian.slice_step (low := 55) (len := 24) (by decide +kernel)
    _ = run 31 (state 101436005428071720870717284870075996346866822676762285401491341175877299234788181560650979633464409603600803597341028361687030714400524792014 86426448655956115717035706221147644105268525811538076433462545289492513360509556247467731802641087636546479217549784027271054201190147140168 79067000532438709613704252457551528115686224390332542125041653010821365960734573749688914280566239330668127240887783569182783582247564932821) :=
      FastJacobian.slice_step (low := 31) (len := 24) (by decide +kernel)
    _ = run 7 (state 90382610263938939163481192330046384304686186926543832744389921241297888117790802488917257684513676013262618964405783409899926345141494147731 84084514093081628277239414652188629342635171547897290116389752262581777495483957259503444566276581684955221581601776361883671092266087854708 2750719027896856359021348334015064449102904190129878469607953306059549869627552737812937814651971263755706642992279150279992184620792207098) :=
      FastJacobian.slice_step (low := 7) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 7) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime OrdinaryCurve73_2.prime checked

end OrdinaryCurve73_1


namespace OrdinaryCurve73_0
private def modulus : ℕ := 777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777367
private def coeffA : ℕ := 423757612165463980673692746237714760744340844199475564867089202986715566552846735859742967808993580577747414242148839757105293319337915197272304
private def coeffB : ℕ := 595119592595122349777495183560814910544317932046953436089062420413790869077957369417897982524775921573648185229780489592154244871860752717535995
private def scalar : ℕ := 107368550217804773298975397263635805877661206208969875452481747346462973423136719887786494956392465026207820091847229019798545196315860207321
private def baseX : ℕ := 221073747379163403460200319724905761258560760574966302144561119357228137597354432795345225240124496278226138494159809864542285398194415747923547
private def baseY : ℕ := 692444580708149135337932950506483599480202950529832733150237975707052715734132671983535245117341267303956676472921956501172866019137161336964343
private def discrInverse : ℕ := 601865814022469653917790841800684750066964858316576468424285259590453835871560212387789093481291594135946495096652642298673633427876915560764629
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 466 none = some none
  calc
    _ = run 442 (state 23845090158362601330689758537493014400623532456585136612418030237512851689484155094101538862159617859390424004317600765304825659553745651131106 184458150260145709915303064172420633869490541909265738571866957180803078219512137910125192242309905219783662718472699270753506763693742587665198 416388684999439050939761191758983225928272341837285865569145349952268540752292298176229871793879493604385738706061250178211979139322380151746035) :=
      FastJacobian.slice_step (low := 442) (len := 24) (by decide +kernel)
    _ = run 418 (state 22157536919712855958281497084594952656341674884423050093268209948643310301251809446410260176279178417015311047087040097469941731804580810145603 511098359828005982032984295481766775376897632076340537324954881549915546046181308496928272733453541759714062647208268846322299772114680698969751 81521925331360099067069034861348646088565444910206658746957983466770450758067080311286923591849491927752676431879529986171822387124599774977984) :=
      FastJacobian.slice_step (low := 418) (len := 24) (by decide +kernel)
    _ = run 394 (state 300288380358327262805315896403881651378178364954587795587788378805309096063209972901327127989013689648693686458043756556424272300201077428549270 476835849484195342851109918346347887236100011132839019524984756794718690614714431975235729190708306218179399003077541734951621413282750610753975 350120081555763128281852062505907673243241435352357108385161491611957208907733469294281751099448226215956586058109888191616559727212894472392774) :=
      FastJacobian.slice_step (low := 394) (len := 24) (by decide +kernel)
    _ = run 370 (state 715287854056538747845512332983687624197953510678917461724663086532368098955419106838564540950355755180903171440524615959035658463009203867253044 615133791714852978176858054024524454128804517643639163958437309604076510621416580181906380664617934278664787051082903359345399946193225557974531 32608329519397346685891538434482317868858794595169263028270189091230194674148683446820320613669602633387594550768757436588647057008316451597257) :=
      FastJacobian.slice_step (low := 370) (len := 24) (by decide +kernel)
    _ = run 346 (state 222863206784765567163283203390696525404695413227133968292431508683955767116480900509351860508106987844001843769412482827498232530502408446687175 655406557646540183349906351225672526033204783098078807645165986167145681407610319246751918421469775618615970247521573423854708586126144120872475 335122519430242899031626612866106813964161328334137495045329696964206046793288552833879910845567843107096956577309918815424444044343584729105207) :=
      FastJacobian.slice_step (low := 346) (len := 24) (by decide +kernel)
    _ = run 322 (state 337869022860656834800449903539040462999676658486260729340293317351710810063061851185613565486594883936829350384909981996640112715047031272795919 245692801512718451170835762608931888202430385407370484871052269743446524733703201053837621397165197255356956777346694301773470672609837460746969 177258524269046528449511083146167804094757945507023411081406524390861801062162300795264408617398325949070458098879034166004299499681017350910057) :=
      FastJacobian.slice_step (low := 322) (len := 24) (by decide +kernel)
    _ = run 298 (state 258044303655185540851545550412437718607731547062758658480280651868567493663048767178562635217796353765667774387296119022135588914003438789191607 560776459890543710585242016999314159989698347954782473974069615040300333227150021851588036115180276552313519343643638572533232226858376622069100 390064127421860301846543209712515848634278036834061646375773293925457838490922825151287677711316042071794832448783116937201168687159319223474916) :=
      FastJacobian.slice_step (low := 298) (len := 24) (by decide +kernel)
    _ = run 274 (state 543150606013698381536110794648711405459294198521585515064027616753506792231950299406113801217201796694606400432118877591238789577161907118900439 460403817964468941480668845163308526135800351423579287753124900853313567156439797800368097467352324324192625406590364539220296958461467227180211 265770156907796770356374044845050725307927567268182317189887913366995773451231809407994950616798052570831514345799612388834549507916115643509715) :=
      FastJacobian.slice_step (low := 274) (len := 24) (by decide +kernel)
    _ = run 250 (state 662479859208456108970325342887246789301970855906817121834431235633650598351172258877362400518023316324510378243883424209320200330674947529788142 594215454158896964308051203714023235878064916962320833714560316518933329477435425250576942454606726578208792672848151800695417377443945011660916 728286309460106064877734970819854216057611079799453583685140610054308319917440866734269233475219930181703731113696300090355971618404756485370061) :=
      FastJacobian.slice_step (low := 250) (len := 24) (by decide +kernel)
    _ = run 226 (state 43130587203747994764344886241235346759624665897983950503283491954732674639381034218970871057492107330576689539965053723788877765161876312516707 747937996135328284265479192979032054591009618423208543626660505969497597379132075826832295221138131213130916066380876214049755865921915999390593 612363564490451204752842428432833989602450246216844402945298884783240237114843540201096369807505100477137273058322963687448671616900213806226941) :=
      FastJacobian.slice_step (low := 226) (len := 24) (by decide +kernel)
    _ = run 202 (state 10627611272255685576860315985114530218187544378406876324800508995693390878832832837085986098290140702035116359491454945944231848633618812550645 497253852296086078091461025938365454001643481285182729628442693352641101467326381604141456482669035775030039377585245716090999006654617071613836 586820894771315514138194075969802383401206927960104130907234717742462480020872869507404758633461362033910987397570059705113444490184397962939591) :=
      FastJacobian.slice_step (low := 202) (len := 24) (by decide +kernel)
    _ = run 178 (state 538441572479647030623410198366423494804336811817245562848000082755979648528534626824769754512637876894163594471757896065314209518766556001907646 304295427504915270636002117103258987980097350097814154479903278089312848317552752257237152917918196796516459926861167083029965876102109821208209 7975894481648147045964376822635306882736575813825043536735432383376753157277974325089494623786355883345494582583594561805362223853447765979117) :=
      FastJacobian.slice_step (low := 178) (len := 24) (by decide +kernel)
    _ = run 154 (state 246681155476036429542644644680341305802685000986029708367762468365279421490937750597709975749643505312505856540551590219282578921066216039009264 307484300047588953248604330243554979669397415015240318962768639385029202359908589583204968087755395950125936873179728362141603336085053718788682 745874521939263509061047852622280601863850082601350823600187279191178442997159535293379833209598403150444258779142164168257606522484319218390391) :=
      FastJacobian.slice_step (low := 154) (len := 24) (by decide +kernel)
    _ = run 130 (state 217409546716132702419623078666764868663868041492925694592709025688035980938042082246329571440415171167140378983845111358001229481868937635711079 383701755841163775954651726022389180011327203148448650689155695320096129211484926009869691966450488891304426757433466936491937687904632305661947 725884497218034316219332355733170857304629094514334406777652589615015352090587177585597520953887150179137567527152364021230913552244496740111975) :=
      FastJacobian.slice_step (low := 130) (len := 24) (by decide +kernel)
    _ = run 106 (state 342946433983778059662787924067694754083814028764204245107434875842918068267940571102972497077343284461896644779128510070276125937932627475571043 727427237951534439894146693480379320334654840251191041106540784426935596747935449373223223989866576212407002888092323517419775688153843090959374 478446767624169453043532565156743179851618976294584342820812234925640775987404200163673967503246654763261011674311282714020789513965855422947965) :=
      FastJacobian.slice_step (low := 106) (len := 24) (by decide +kernel)
    _ = run 82 (state 602215665188917468747846753191394690458154664602412704345125203990241670754093521520824509748369277986374520737704343938360112989150792985061186 630143983655925036963315174377678985717088160439305715175743560348082795301111442536848597634536549824542037562029595590386790192104205481326912 403226633968805413516096055907872041549225167247605931477498284372751755367565618809183704334072645206005753535465005305577122040397340016217943) :=
      FastJacobian.slice_step (low := 82) (len := 24) (by decide +kernel)
    _ = run 58 (state 272980801739273936490299734014093170781023023522293005756206147538525873053979989487018613894842770264983554507647167887103027654813011183755911 635914770766071298870568661516703639715828412722945560391647065528275622167036133836305663692538861658673062903286189612687442042821215163078286 355143990188903316185968063809470377828226872215442777819697683939902368699022094210656715276489174550752353621906390378871560973483385887825483) :=
      FastJacobian.slice_step (low := 58) (len := 24) (by decide +kernel)
    _ = run 34 (state 382788327973040086560635959640493276957572222925664895118973287333991872619961902274998513317319825013987561117350543068160228426741566070870830 612785141858488716522288403013824618480040897848012315222585478647346535492320741939888050795159885801265959848178495858514619289057048913277850 314284972780527746051455437486780520931439145546594071736657428678256631201401104676342449888325671689810198236947171460769240581230964189957166) :=
      FastJacobian.slice_step (low := 34) (len := 24) (by decide +kernel)
    _ = run 10 (state 257665212908591726561938548183766895367114120057100882179194254967970396936173738548936637116620474753452142597952507368690013909144760519042333 501834450736939477793810795473395956442369785920027161334326097593016268362240567430425924008803279839684899842886485060318674591691167188025446 467390848614177681458848630198525700897483541588843196759387243419159375328289154608568784779578849659414624963575303446137635993051657747177010) :=
      FastJacobian.slice_step (low := 10) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 10) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime OrdinaryCurve73_1.prime checked

end OrdinaryCurve73_0


namespace OrdinaryCurve85_2
private def modulus : ℕ := 73529952426126343644990421
private def coeffA : ℕ := 0
private def coeffB : ℕ := 57598829785228395676229248
private def scalar : ℕ := 215157998020531
private def baseX : ℕ := 58207165054842164743101091
private def baseY : ℕ := 26766172256299423828886915
private def discrInverse : ℕ := 68009946467745649801979656
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 48 none = some none
  calc
    _ = run 24 (state 35405305976647099018097719 27283088997884660529260304 35052686000838864992521963) :=
      FastJacobian.slice_step (low := 24) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 24) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime prime_215157998020531 checked

end OrdinaryCurve85_2


namespace OrdinaryCurve85_1
private def modulus : ℕ := 661769571835086629451448783
private def coeffA : ℕ := 0
private def coeffB : ℕ := 301318532788973347528521446
private def scalar : ℕ := 73529952426126343644990421
private def baseX : ℕ := 4894936485254217546762723
private def baseY : ℕ := 279873347580699011306177370
private def discrInverse : ℕ := 472161033710547910290104195
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 86 none = some none
  calc
    _ = run 62 (state 232193284866675983217073262 480436767354906752406463850 229378671724458255338266040) :=
      FastJacobian.slice_step (low := 62) (len := 24) (by decide +kernel)
    _ = run 38 (state 286555961947526965375124846 348702026756185256336676982 199319057610845821022329683) :=
      FastJacobian.slice_step (low := 38) (len := 24) (by decide +kernel)
    _ = run 14 (state 313407619290007839173283533 105642843029371262823979340 341031527701649666567161848) :=
      FastJacobian.slice_step (low := 14) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 14) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime OrdinaryCurve85_2.prime checked

end OrdinaryCurve85_1


namespace OrdinaryCurve85_0
private def modulus : ℕ := 7777777777777777777777777777439
private def coeffA : ℕ := 7777777777777777775424917936927
private def coeffB : ℕ := 1390483697106419712
private def scalar : ℕ := 661769571835086629451448783
private def baseX : ℕ := 5249091836201799196317957523149
private def baseY : ℕ := 2929785336316927513199581285244
private def discrInverse : ℕ := 7147313456849983937531822674954
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 90 none = some none
  calc
    _ = run 66 (state 4875802234557179227088179219461 7316405129070978040262638040487 7775328955231707071999128854133) :=
      FastJacobian.slice_step (low := 66) (len := 24) (by decide +kernel)
    _ = run 42 (state 6669319163022778889486565317663 4541474092893918545539000866712 4015672283412141628902373579560) :=
      FastJacobian.slice_step (low := 42) (len := 24) (by decide +kernel)
    _ = run 18 (state 2967870959123184364468168666172 2545493337180463477651423869740 3051917916383504063092011159347) :=
      FastJacobian.slice_step (low := 18) (len := 24) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 18) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime OrdinaryCurve85_1.prime checked

end OrdinaryCurve85_0


set_option maxRecDepth 10000 in
private theorem witness_5 : HasPrime 5 := by
  refine ⟨3, by decide, ?_⟩
  rw [nth_prime_at (n := 5) (by decide +kernel : Nat.Prime 11) rank_11]
  have evaluated : prefixed 3 11 = 77711 := by decide +kernel
  rw [evaluated]
  exact prime_77711

set_option maxRecDepth 10000 in
private theorem witness_6 : HasPrime 6 := by
  refine ⟨3, by decide, ?_⟩
  rw [nth_prime_at (n := 6) (by decide +kernel : Nat.Prime 13) rank_13]
  have evaluated : prefixed 3 13 = 77713 := by decide +kernel
  rw [evaluated]
  exact prime_77713

set_option maxRecDepth 10000 in
private theorem witness_7 : HasPrime 7 := by
  refine ⟨2, by decide, ?_⟩
  rw [nth_prime_at (n := 7) (by decide +kernel : Nat.Prime 17) rank_17]
  have evaluated : prefixed 2 17 = 7717 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_8 : HasPrime 8 := by
  refine ⟨1, by decide, ?_⟩
  rw [nth_prime_at (n := 8) (by decide +kernel : Nat.Prime 19) rank_19]
  have evaluated : prefixed 1 19 = 719 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_9 : HasPrime 9 := by
  refine ⟨2, by decide, ?_⟩
  rw [nth_prime_at (n := 9) (by decide +kernel : Nat.Prime 23) rank_23]
  have evaluated : prefixed 2 23 = 7723 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_10 : HasPrime 10 := by
  refine ⟨18, by decide, ?_⟩
  rw [nth_prime_at (n := 10) (by decide +kernel : Nat.Prime 29) rank_29]
  have evaluated : prefixed 18 29 = 77777777777777777729 := by decide +kernel
  rw [evaluated]
  exact OrdinaryCurve10_0.prime

set_option maxRecDepth 10000 in
private theorem witness_11 : HasPrime 11 := by
  refine ⟨3, by decide, ?_⟩
  rw [nth_prime_at (n := 11) (by decide +kernel : Nat.Prime 31) rank_31]
  have evaluated : prefixed 3 31 = 77731 := by decide +kernel
  rw [evaluated]
  exact prime_77731

set_option maxRecDepth 10000 in
private theorem witness_12 : HasPrime 12 := by
  refine ⟨4, by decide, ?_⟩
  rw [nth_prime_at (n := 12) (by decide +kernel : Nat.Prime 37) rank_37]
  have evaluated : prefixed 4 37 = 777737 := by decide +kernel
  rw [evaluated]
  exact prime_777737

set_option maxRecDepth 10000 in
private theorem witness_13 : HasPrime 13 := by
  refine ⟨2, by decide, ?_⟩
  rw [nth_prime_at (n := 13) (by decide +kernel : Nat.Prime 41) rank_41]
  have evaluated : prefixed 2 41 = 7741 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_14 : HasPrime 14 := by
  refine ⟨1, by decide, ?_⟩
  rw [nth_prime_at (n := 14) (by decide +kernel : Nat.Prime 43) rank_43]
  have evaluated : prefixed 1 43 = 743 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_15 : HasPrime 15 := by
  refine ⟨3, by decide, ?_⟩
  rw [nth_prime_at (n := 15) (by decide +kernel : Nat.Prime 47) rank_47]
  have evaluated : prefixed 3 47 = 77747 := by decide +kernel
  rw [evaluated]
  exact prime_77747

set_option maxRecDepth 10000 in
private theorem witness_16 : HasPrime 16 := by
  refine ⟨2, by decide, ?_⟩
  rw [nth_prime_at (n := 16) (by decide +kernel : Nat.Prime 53) rank_53]
  have evaluated : prefixed 2 53 = 7753 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_17 : HasPrime 17 := by
  refine ⟨2, by decide, ?_⟩
  rw [nth_prime_at (n := 17) (by decide +kernel : Nat.Prime 59) rank_59]
  have evaluated : prefixed 2 59 = 7759 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_18 : HasPrime 18 := by
  refine ⟨1, by decide, ?_⟩
  rw [nth_prime_at (n := 18) (by decide +kernel : Nat.Prime 61) rank_61]
  have evaluated : prefixed 1 61 = 761 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_19 : HasPrime 19 := by
  refine ⟨9, by decide, ?_⟩
  rw [nth_prime_at (n := 19) (by decide +kernel : Nat.Prime 67) rank_67]
  have evaluated : prefixed 9 67 = 77777777767 := by decide +kernel
  rw [evaluated]
  exact prime_77777777767

set_option maxRecDepth 10000 in
private theorem witness_20 : HasPrime 20 := by
  refine ⟨11, by decide, ?_⟩
  rw [nth_prime_at (n := 20) (by decide +kernel : Nat.Prime 71) rank_71]
  have evaluated : prefixed 11 71 = 7777777777771 := by decide +kernel
  rw [evaluated]
  exact prime_7777777777771

set_option maxRecDepth 10000 in
private theorem witness_21 : HasPrime 21 := by
  refine ⟨1, by decide, ?_⟩
  rw [nth_prime_at (n := 21) (by decide +kernel : Nat.Prime 73) rank_73]
  have evaluated : prefixed 1 73 = 773 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_22 : HasPrime 22 := by
  refine ⟨64, by decide, ?_⟩
  rw [nth_prime_at (n := 22) (by decide +kernel : Nat.Prime 79) rank_79]
  have evaluated : prefixed 64 79 = 777777777777777777777777777777777777777777777777777777777777777779 := by decide +kernel
  rw [evaluated]
  exact OrdinaryCurve22_0.prime

set_option maxRecDepth 10000 in
private theorem witness_23 : HasPrime 23 := by
  refine ⟨3, by decide, ?_⟩
  rw [nth_prime_at (n := 23) (by decide +kernel : Nat.Prime 83) rank_83]
  have evaluated : prefixed 3 83 = 77783 := by decide +kernel
  rw [evaluated]
  exact prime_77783

set_option maxRecDepth 10000 in
private theorem witness_24 : HasPrime 24 := by
  refine ⟨2, by decide, ?_⟩
  rw [nth_prime_at (n := 24) (by decide +kernel : Nat.Prime 89) rank_89]
  have evaluated : prefixed 2 89 = 7789 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_25 : HasPrime 25 := by
  refine ⟨1, by decide, ?_⟩
  rw [nth_prime_at (n := 25) (by decide +kernel : Nat.Prime 97) rank_97]
  have evaluated : prefixed 1 97 = 797 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_26 : HasPrime 26 := by
  refine ⟨2, by decide, ?_⟩
  rw [nth_prime_at (n := 26) (by decide +kernel : Nat.Prime 101) rank_101]
  have evaluated : prefixed 2 101 = 77101 := by decide +kernel
  rw [evaluated]
  exact prime_77101

set_option maxRecDepth 10000 in
private theorem witness_27 : HasPrime 27 := by
  refine ⟨1, by decide, ?_⟩
  rw [nth_prime_at (n := 27) (by decide +kernel : Nat.Prime 103) rank_103]
  have evaluated : prefixed 1 103 = 7103 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_28 : HasPrime 28 := by
  refine ⟨5, by decide, ?_⟩
  rw [nth_prime_at (n := 28) (by decide +kernel : Nat.Prime 107) rank_107]
  have evaluated : prefixed 5 107 = 77777107 := by decide +kernel
  rw [evaluated]
  exact prime_77777107

set_option maxRecDepth 10000 in
private theorem witness_29 : HasPrime 29 := by
  refine ⟨1, by decide, ?_⟩
  rw [nth_prime_at (n := 29) (by decide +kernel : Nat.Prime 109) rank_109]
  have evaluated : prefixed 1 109 = 7109 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_30 : HasPrime 30 := by
  refine ⟨5, by decide, ?_⟩
  rw [nth_prime_at (n := 30) (by decide +kernel : Nat.Prime 113) rank_113]
  have evaluated : prefixed 5 113 = 77777113 := by decide +kernel
  rw [evaluated]
  exact prime_77777113

set_option maxRecDepth 10000 in
private theorem witness_31 : HasPrime 31 := by
  refine ⟨1, by decide, ?_⟩
  rw [nth_prime_at (n := 31) (by decide +kernel : Nat.Prime 127) rank_127]
  have evaluated : prefixed 1 127 = 7127 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_32 : HasPrime 32 := by
  refine ⟨5, by decide, ?_⟩
  rw [nth_prime_at (n := 32) (by decide +kernel : Nat.Prime 131) rank_131]
  have evaluated : prefixed 5 131 = 77777131 := by decide +kernel
  rw [evaluated]
  exact prime_77777131

set_option maxRecDepth 10000 in
private theorem witness_33 : HasPrime 33 := by
  refine ⟨2, by decide, ?_⟩
  rw [nth_prime_at (n := 33) (by decide +kernel : Nat.Prime 137) rank_137]
  have evaluated : prefixed 2 137 = 77137 := by decide +kernel
  rw [evaluated]
  exact prime_77137

set_option maxRecDepth 10000 in
private theorem witness_34 : HasPrime 34 := by
  refine ⟨4, by decide, ?_⟩
  rw [nth_prime_at (n := 34) (by decide +kernel : Nat.Prime 139) rank_139]
  have evaluated : prefixed 4 139 = 7777139 := by decide +kernel
  rw [evaluated]
  exact prime_7777139

set_option maxRecDepth 10000 in
private theorem witness_35 : HasPrime 35 := by
  refine ⟨11, by decide, ?_⟩
  rw [nth_prime_at (n := 35) (by decide +kernel : Nat.Prime 149) rank_149]
  have evaluated : prefixed 11 149 = 77777777777149 := by decide +kernel
  rw [evaluated]
  exact prime_77777777777149

set_option maxRecDepth 10000 in
private theorem witness_36 : HasPrime 36 := by
  refine ⟨1, by decide, ?_⟩
  rw [nth_prime_at (n := 36) (by decide +kernel : Nat.Prime 151) rank_151]
  have evaluated : prefixed 1 151 = 7151 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_37 : HasPrime 37 := by
  refine ⟨10, by decide, ?_⟩
  rw [nth_prime_at (n := 37) (by decide +kernel : Nat.Prime 157) rank_157]
  have evaluated : prefixed 10 157 = 7777777777157 := by decide +kernel
  rw [evaluated]
  exact prime_7777777777157

set_option maxRecDepth 10000 in
private theorem witness_38 : HasPrime 38 := by
  refine ⟨36, by decide, ?_⟩
  rw [nth_prime_at (n := 38) (by decide +kernel : Nat.Prime 163) rank_163]
  have evaluated : prefixed 36 163 = 777777777777777777777777777777777777163 := by decide +kernel
  rw [evaluated]
  exact OrdinaryCurve38_0.prime

set_option maxRecDepth 10000 in
private theorem witness_39 : HasPrime 39 := by
  refine ⟨2, by decide, ?_⟩
  rw [nth_prime_at (n := 39) (by decide +kernel : Nat.Prime 167) rank_167]
  have evaluated : prefixed 2 167 = 77167 := by decide +kernel
  rw [evaluated]
  exact prime_77167

set_option maxRecDepth 10000 in
private theorem witness_40 : HasPrime 40 := by
  refine ⟨3, by decide, ?_⟩
  rw [nth_prime_at (n := 40) (by decide +kernel : Nat.Prime 173) rank_173]
  have evaluated : prefixed 3 173 = 777173 := by decide +kernel
  rw [evaluated]
  exact prime_777173

set_option maxRecDepth 10000 in
private theorem witness_41 : HasPrime 41 := by
  refine ⟨12, by decide, ?_⟩
  rw [nth_prime_at (n := 41) (by decide +kernel : Nat.Prime 179) rank_179]
  have evaluated : prefixed 12 179 = 777777777777179 := by decide +kernel
  rw [evaluated]
  exact prime_777777777777179

set_option maxRecDepth 10000 in
private theorem witness_42 : HasPrime 42 := by
  refine ⟨3, by decide, ?_⟩
  rw [nth_prime_at (n := 42) (by decide +kernel : Nat.Prime 181) rank_181]
  have evaluated : prefixed 3 181 = 777181 := by decide +kernel
  rw [evaluated]
  exact prime_777181

set_option maxRecDepth 10000 in
private theorem witness_43 : HasPrime 43 := by
  refine ⟨2, by decide, ?_⟩
  rw [nth_prime_at (n := 43) (by decide +kernel : Nat.Prime 191) rank_191]
  have evaluated : prefixed 2 191 = 77191 := by decide +kernel
  rw [evaluated]
  exact prime_77191

set_option maxRecDepth 10000 in
private theorem witness_44 : HasPrime 44 := by
  refine ⟨1, by decide, ?_⟩
  rw [nth_prime_at (n := 44) (by decide +kernel : Nat.Prime 193) rank_193]
  have evaluated : prefixed 1 193 = 7193 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_45 : HasPrime 45 := by
  refine ⟨5, by decide, ?_⟩
  rw [nth_prime_at (n := 45) (by decide +kernel : Nat.Prime 197) rank_197]
  have evaluated : prefixed 5 197 = 77777197 := by decide +kernel
  rw [evaluated]
  exact prime_77777197

set_option maxRecDepth 10000 in
private theorem witness_46 : HasPrime 46 := by
  refine ⟨3, by decide, ?_⟩
  rw [nth_prime_at (n := 46) (by decide +kernel : Nat.Prime 199) rank_199]
  have evaluated : prefixed 3 199 = 777199 := by decide +kernel
  rw [evaluated]
  exact prime_777199

set_option maxRecDepth 10000 in
private theorem witness_47 : HasPrime 47 := by
  refine ⟨1, by decide, ?_⟩
  rw [nth_prime_at (n := 47) (by decide +kernel : Nat.Prime 211) rank_211]
  have evaluated : prefixed 1 211 = 7211 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_48 : HasPrime 48 := by
  refine ⟨4, by decide, ?_⟩
  rw [nth_prime_at (n := 48) (by decide +kernel : Nat.Prime 223) rank_223]
  have evaluated : prefixed 4 223 = 7777223 := by decide +kernel
  rw [evaluated]
  exact prime_7777223

set_option maxRecDepth 10000 in
private theorem witness_49 : HasPrime 49 := by
  refine ⟨6, by decide, ?_⟩
  rw [nth_prime_at (n := 49) (by decide +kernel : Nat.Prime 227) rank_227]
  have evaluated : prefixed 6 227 = 777777227 := by decide +kernel
  rw [evaluated]
  exact prime_777777227

set_option maxRecDepth 10000 in
private theorem witness_50 : HasPrime 50 := by
  refine ⟨1, by decide, ?_⟩
  rw [nth_prime_at (n := 50) (by decide +kernel : Nat.Prime 229) rank_229]
  have evaluated : prefixed 1 229 = 7229 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_51 : HasPrime 51 := by
  refine ⟨6, by decide, ?_⟩
  rw [nth_prime_at (n := 51) (by decide +kernel : Nat.Prime 233) rank_233]
  have evaluated : prefixed 6 233 = 777777233 := by decide +kernel
  rw [evaluated]
  exact prime_777777233

set_option maxRecDepth 10000 in
private theorem witness_52 : HasPrime 52 := by
  refine ⟨2, by decide, ?_⟩
  rw [nth_prime_at (n := 52) (by decide +kernel : Nat.Prime 239) rank_239]
  have evaluated : prefixed 2 239 = 77239 := by decide +kernel
  rw [evaluated]
  exact prime_77239

set_option maxRecDepth 10000 in
private theorem witness_53 : HasPrime 53 := by
  refine ⟨3, by decide, ?_⟩
  rw [nth_prime_at (n := 53) (by decide +kernel : Nat.Prime 241) rank_241]
  have evaluated : prefixed 3 241 = 777241 := by decide +kernel
  rw [evaluated]
  exact prime_777241

set_option maxRecDepth 10000 in
private theorem witness_54 : HasPrime 54 := by
  refine ⟨3, by decide, ?_⟩
  rw [nth_prime_at (n := 54) (by decide +kernel : Nat.Prime 251) rank_251]
  have evaluated : prefixed 3 251 = 777251 := by decide +kernel
  rw [evaluated]
  exact prime_777251

set_option maxRecDepth 10000 in
private theorem witness_55 : HasPrime 55 := by
  refine ⟨12, by decide, ?_⟩
  rw [nth_prime_at (n := 55) (by decide +kernel : Nat.Prime 257) rank_257]
  have evaluated : prefixed 12 257 = 777777777777257 := by decide +kernel
  rw [evaluated]
  exact prime_777777777777257

set_option maxRecDepth 10000 in
private theorem witness_56 : HasPrime 56 := by
  refine ⟨2, by decide, ?_⟩
  rw [nth_prime_at (n := 56) (by decide +kernel : Nat.Prime 263) rank_263]
  have evaluated : prefixed 2 263 = 77263 := by decide +kernel
  rw [evaluated]
  exact prime_77263

set_option maxRecDepth 10000 in
private theorem witness_57 : HasPrime 57 := by
  refine ⟨2, by decide, ?_⟩
  rw [nth_prime_at (n := 57) (by decide +kernel : Nat.Prime 269) rank_269]
  have evaluated : prefixed 2 269 = 77269 := by decide +kernel
  rw [evaluated]
  exact prime_77269

set_option maxRecDepth 10000 in
private theorem witness_58 : HasPrime 58 := by
  refine ⟨4, by decide, ?_⟩
  rw [nth_prime_at (n := 58) (by decide +kernel : Nat.Prime 271) rank_271]
  have evaluated : prefixed 4 271 = 7777271 := by decide +kernel
  rw [evaluated]
  exact prime_7777271

set_option maxRecDepth 10000 in
private theorem witness_59 : HasPrime 59 := by
  refine ⟨3, by decide, ?_⟩
  rw [nth_prime_at (n := 59) (by decide +kernel : Nat.Prime 277) rank_277]
  have evaluated : prefixed 3 277 = 777277 := by decide +kernel
  rw [evaluated]
  exact prime_777277

set_option maxRecDepth 10000 in
private theorem witness_60 : HasPrime 60 := by
  refine ⟨6, by decide, ?_⟩
  rw [nth_prime_at (n := 60) (by decide +kernel : Nat.Prime 281) rank_281]
  have evaluated : prefixed 6 281 = 777777281 := by decide +kernel
  rw [evaluated]
  exact prime_777777281

set_option maxRecDepth 10000 in
private theorem witness_61 : HasPrime 61 := by
  refine ⟨1, by decide, ?_⟩
  rw [nth_prime_at (n := 61) (by decide +kernel : Nat.Prime 283) rank_283]
  have evaluated : prefixed 1 283 = 7283 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_63 : HasPrime 63 := by
  refine ⟨1, by decide, ?_⟩
  rw [nth_prime_at (n := 63) (by decide +kernel : Nat.Prime 307) rank_307]
  have evaluated : prefixed 1 307 = 7307 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_64 : HasPrime 64 := by
  refine ⟨6, by decide, ?_⟩
  rw [nth_prime_at (n := 64) (by decide +kernel : Nat.Prime 311) rank_311]
  have evaluated : prefixed 6 311 = 777777311 := by decide +kernel
  rw [evaluated]
  exact prime_777777311

set_option maxRecDepth 10000 in
private theorem witness_65 : HasPrime 65 := by
  refine ⟨3, by decide, ?_⟩
  rw [nth_prime_at (n := 65) (by decide +kernel : Nat.Prime 313) rank_313]
  have evaluated : prefixed 3 313 = 777313 := by decide +kernel
  rw [evaluated]
  exact prime_777313

set_option maxRecDepth 10000 in
private theorem witness_66 : HasPrime 66 := by
  refine ⟨2, by decide, ?_⟩
  rw [nth_prime_at (n := 66) (by decide +kernel : Nat.Prime 317) rank_317]
  have evaluated : prefixed 2 317 = 77317 := by decide +kernel
  rw [evaluated]
  exact prime_77317

set_option maxRecDepth 10000 in
private theorem witness_67 : HasPrime 67 := by
  refine ⟨1, by decide, ?_⟩
  rw [nth_prime_at (n := 67) (by decide +kernel : Nat.Prime 331) rank_331]
  have evaluated : prefixed 1 331 = 7331 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_68 : HasPrime 68 := by
  refine ⟨4, by decide, ?_⟩
  rw [nth_prime_at (n := 68) (by decide +kernel : Nat.Prime 337) rank_337]
  have evaluated : prefixed 4 337 = 7777337 := by decide +kernel
  rw [evaluated]
  exact prime_7777337

set_option maxRecDepth 10000 in
private theorem witness_69 : HasPrime 69 := by
  refine ⟨2, by decide, ?_⟩
  rw [nth_prime_at (n := 69) (by decide +kernel : Nat.Prime 347) rank_347]
  have evaluated : prefixed 2 347 = 77347 := by decide +kernel
  rw [evaluated]
  exact prime_77347

set_option maxRecDepth 10000 in
private theorem witness_70 : HasPrime 70 := by
  refine ⟨1, by decide, ?_⟩
  rw [nth_prime_at (n := 70) (by decide +kernel : Nat.Prime 349) rank_349]
  have evaluated : prefixed 1 349 = 7349 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_71 : HasPrime 71 := by
  refine ⟨3, by decide, ?_⟩
  rw [nth_prime_at (n := 71) (by decide +kernel : Nat.Prime 353) rank_353]
  have evaluated : prefixed 3 353 = 777353 := by decide +kernel
  rw [evaluated]
  exact prime_777353

set_option maxRecDepth 10000 in
private theorem witness_72 : HasPrime 72 := by
  refine ⟨2, by decide, ?_⟩
  rw [nth_prime_at (n := 72) (by decide +kernel : Nat.Prime 359) rank_359]
  have evaluated : prefixed 2 359 = 77359 := by decide +kernel
  rw [evaluated]
  exact prime_77359

set_option maxRecDepth 10000 in
private theorem witness_73 : HasPrime 73 := by
  refine ⟨141, by decide, ?_⟩
  rw [nth_prime_at (n := 73) (by decide +kernel : Nat.Prime 367) rank_367]
  have evaluated : prefixed 141 367 = 777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777367 := by decide +kernel
  rw [evaluated]
  exact OrdinaryCurve73_0.prime

set_option maxRecDepth 10000 in
private theorem witness_74 : HasPrime 74 := by
  refine ⟨3, by decide, ?_⟩
  rw [nth_prime_at (n := 74) (by decide +kernel : Nat.Prime 373) rank_373]
  have evaluated : prefixed 3 373 = 777373 := by decide +kernel
  rw [evaluated]
  exact prime_777373

set_option maxRecDepth 10000 in
private theorem witness_75 : HasPrime 75 := by
  refine ⟨7, by decide, ?_⟩
  rw [nth_prime_at (n := 75) (by decide +kernel : Nat.Prime 379) rank_379]
  have evaluated : prefixed 7 379 = 7777777379 := by decide +kernel
  rw [evaluated]
  exact prime_7777777379

set_option maxRecDepth 10000 in
private theorem witness_76 : HasPrime 76 := by
  refine ⟨2, by decide, ?_⟩
  rw [nth_prime_at (n := 76) (by decide +kernel : Nat.Prime 383) rank_383]
  have evaluated : prefixed 2 383 = 77383 := by decide +kernel
  rw [evaluated]
  exact prime_77383

set_option maxRecDepth 10000 in
private theorem witness_77 : HasPrime 77 := by
  refine ⟨3, by decide, ?_⟩
  rw [nth_prime_at (n := 77) (by decide +kernel : Nat.Prime 389) rank_389]
  have evaluated : prefixed 3 389 = 777389 := by decide +kernel
  rw [evaluated]
  exact prime_777389

set_option maxRecDepth 10000 in
private theorem witness_78 : HasPrime 78 := by
  refine ⟨4, by decide, ?_⟩
  rw [nth_prime_at (n := 78) (by decide +kernel : Nat.Prime 397) rank_397]
  have evaluated : prefixed 4 397 = 7777397 := by decide +kernel
  rw [evaluated]
  exact prime_7777397

set_option maxRecDepth 10000 in
private theorem witness_79 : HasPrime 79 := by
  refine ⟨6, by decide, ?_⟩
  rw [nth_prime_at (n := 79) (by decide +kernel : Nat.Prime 401) rank_401]
  have evaluated : prefixed 6 401 = 777777401 := by decide +kernel
  rw [evaluated]
  exact prime_777777401

set_option maxRecDepth 10000 in
private theorem witness_80 : HasPrime 80 := by
  refine ⟨4, by decide, ?_⟩
  rw [nth_prime_at (n := 80) (by decide +kernel : Nat.Prime 409) rank_409]
  have evaluated : prefixed 4 409 = 7777409 := by decide +kernel
  rw [evaluated]
  exact prime_7777409

set_option maxRecDepth 10000 in
private theorem witness_81 : HasPrime 81 := by
  refine ⟨2, by decide, ?_⟩
  rw [nth_prime_at (n := 81) (by decide +kernel : Nat.Prime 419) rank_419]
  have evaluated : prefixed 2 419 = 77419 := by decide +kernel
  rw [evaluated]
  exact prime_77419

set_option maxRecDepth 10000 in
private theorem witness_82 : HasPrime 82 := by
  refine ⟨3, by decide, ?_⟩
  rw [nth_prime_at (n := 82) (by decide +kernel : Nat.Prime 421) rank_421]
  have evaluated : prefixed 3 421 = 777421 := by decide +kernel
  rw [evaluated]
  exact prime_777421

set_option maxRecDepth 10000 in
private theorem witness_83 : HasPrime 83 := by
  refine ⟨2, by decide, ?_⟩
  rw [nth_prime_at (n := 83) (by decide +kernel : Nat.Prime 431) rank_431]
  have evaluated : prefixed 2 431 = 77431 := by decide +kernel
  rw [evaluated]
  exact prime_77431

set_option maxRecDepth 10000 in
private theorem witness_84 : HasPrime 84 := by
  refine ⟨1, by decide, ?_⟩
  rw [nth_prime_at (n := 84) (by decide +kernel : Nat.Prime 433) rank_433]
  have evaluated : prefixed 1 433 = 7433 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_85 : HasPrime 85 := by
  refine ⟨28, by decide, ?_⟩
  rw [nth_prime_at (n := 85) (by decide +kernel : Nat.Prime 439) rank_439]
  have evaluated : prefixed 28 439 = 7777777777777777777777777777439 := by decide +kernel
  rw [evaluated]
  exact OrdinaryCurve85_0.prime

set_option maxRecDepth 10000 in
private theorem witness_86 : HasPrime 86 := by
  refine ⟨5, by decide, ?_⟩
  rw [nth_prime_at (n := 86) (by decide +kernel : Nat.Prime 443) rank_443]
  have evaluated : prefixed 5 443 = 77777443 := by decide +kernel
  rw [evaluated]
  exact prime_77777443

set_option maxRecDepth 10000 in
private theorem witness_88 : HasPrime 88 := by
  refine ⟨1, by decide, ?_⟩
  rw [nth_prime_at (n := 88) (by decide +kernel : Nat.Prime 457) rank_457]
  have evaluated : prefixed 1 457 = 7457 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_89 : HasPrime 89 := by
  refine ⟨11, by decide, ?_⟩
  rw [nth_prime_at (n := 89) (by decide +kernel : Nat.Prime 461) rank_461]
  have evaluated : prefixed 11 461 = 77777777777461 := by decide +kernel
  rw [evaluated]
  exact prime_77777777777461

set_option maxRecDepth 10000 in
private theorem witness_90 : HasPrime 90 := by
  refine ⟨3, by decide, ?_⟩
  rw [nth_prime_at (n := 90) (by decide +kernel : Nat.Prime 463) rank_463]
  have evaluated : prefixed 3 463 = 777463 := by decide +kernel
  rw [evaluated]
  exact prime_777463

set_option maxRecDepth 10000 in
private theorem witness_91 : HasPrime 91 := by
  refine ⟨9, by decide, ?_⟩
  rw [nth_prime_at (n := 91) (by decide +kernel : Nat.Prime 467) rank_467]
  have evaluated : prefixed 9 467 = 777777777467 := by decide +kernel
  rw [evaluated]
  exact prime_777777777467

set_option maxRecDepth 10000 in
private theorem witness_92 : HasPrime 92 := by
  refine ⟨2, by decide, ?_⟩
  rw [nth_prime_at (n := 92) (by decide +kernel : Nat.Prime 479) rank_479]
  have evaluated : prefixed 2 479 = 77479 := by decide +kernel
  rw [evaluated]
  exact prime_77479

set_option maxRecDepth 10000 in
private theorem witness_93 : HasPrime 93 := by
  refine ⟨1, by decide, ?_⟩
  rw [nth_prime_at (n := 93) (by decide +kernel : Nat.Prime 487) rank_487]
  have evaluated : prefixed 1 487 = 7487 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_94 : HasPrime 94 := by
  refine ⟨2, by decide, ?_⟩
  rw [nth_prime_at (n := 94) (by decide +kernel : Nat.Prime 491) rank_491]
  have evaluated : prefixed 2 491 = 77491 := by decide +kernel
  rw [evaluated]
  exact prime_77491

set_option maxRecDepth 10000 in
private theorem witness_95 : HasPrime 95 := by
  refine ⟨1, by decide, ?_⟩
  rw [nth_prime_at (n := 95) (by decide +kernel : Nat.Prime 499) rank_499]
  have evaluated : prefixed 1 499 = 7499 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_96 : HasPrime 96 := by
  refine ⟨15, by decide, ?_⟩
  rw [nth_prime_at (n := 96) (by decide +kernel : Nat.Prime 503) rank_503]
  have evaluated : prefixed 15 503 = 777777777777777503 := by decide +kernel
  rw [evaluated]
  exact prime_777777777777777503

set_option maxRecDepth 10000 in
private theorem witness_97 : HasPrime 97 := by
  refine ⟨2, by decide, ?_⟩
  rw [nth_prime_at (n := 97) (by decide +kernel : Nat.Prime 509) rank_509]
  have evaluated : prefixed 2 509 = 77509 := by decide +kernel
  rw [evaluated]
  exact prime_77509

set_option maxRecDepth 10000 in
private theorem witness_98 : HasPrime 98 := by
  refine ⟨2, by decide, ?_⟩
  rw [nth_prime_at (n := 98) (by decide +kernel : Nat.Prime 521) rank_521]
  have evaluated : prefixed 2 521 = 77521 := by decide +kernel
  rw [evaluated]
  exact prime_77521

set_option maxRecDepth 10000 in
private theorem witness_99 : HasPrime 99 := by
  refine ⟨1, by decide, ?_⟩
  rw [nth_prime_at (n := 99) (by decide +kernel : Nat.Prime 523) rank_523]
  have evaluated : prefixed 1 523 = 7523 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

set_option maxRecDepth 10000 in
private theorem witness_100 : HasPrime 100 := by
  refine ⟨1, by decide, ?_⟩
  rw [nth_prime_at (n := 100) (by decide +kernel : Nat.Prime 541) rank_541]
  have evaluated : prefixed 1 541 = 7541 := by decide +kernel
  rw [evaluated]
  exact (by norm_num)

end OMA.A113889Witnesses

open OMA.A113889Witnesses in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a113889_R1_H1_R1.H1 := by
  intro n hlo hhi h62 h87
  interval_cases n <;> try contradiction
  · exact witness_5
  · exact witness_6
  · exact witness_7
  · exact witness_8
  · exact witness_9
  · exact witness_10
  · exact witness_11
  · exact witness_12
  · exact witness_13
  · exact witness_14
  · exact witness_15
  · exact witness_16
  · exact witness_17
  · exact witness_18
  · exact witness_19
  · exact witness_20
  · exact witness_21
  · exact witness_22
  · exact witness_23
  · exact witness_24
  · exact witness_25
  · exact witness_26
  · exact witness_27
  · exact witness_28
  · exact witness_29
  · exact witness_30
  · exact witness_31
  · exact witness_32
  · exact witness_33
  · exact witness_34
  · exact witness_35
  · exact witness_36
  · exact witness_37
  · exact witness_38
  · exact witness_39
  · exact witness_40
  · exact witness_41
  · exact witness_42
  · exact witness_43
  · exact witness_44
  · exact witness_45
  · exact witness_46
  · exact witness_47
  · exact witness_48
  · exact witness_49
  · exact witness_50
  · exact witness_51
  · exact witness_52
  · exact witness_53
  · exact witness_54
  · exact witness_55
  · exact witness_56
  · exact witness_57
  · exact witness_58
  · exact witness_59
  · exact witness_60
  · exact witness_61
  · exact witness_63
  · exact witness_64
  · exact witness_65
  · exact witness_66
  · exact witness_67
  · exact witness_68
  · exact witness_69
  · exact witness_70
  · exact witness_71
  · exact witness_72
  · exact witness_73
  · exact witness_74
  · exact witness_75
  · exact witness_76
  · exact witness_77
  · exact witness_78
  · exact witness_79
  · exact witness_80
  · exact witness_81
  · exact witness_82
  · exact witness_83
  · exact witness_84
  · exact witness_85
  · exact witness_86
  · exact witness_88
  · exact witness_89
  · exact witness_90
  · exact witness_91
  · exact witness_92
  · exact witness_93
  · exact witness_94
  · exact witness_95
  · exact witness_96
  · exact witness_97
  · exact witness_98
  · exact witness_99
  · exact witness_100
