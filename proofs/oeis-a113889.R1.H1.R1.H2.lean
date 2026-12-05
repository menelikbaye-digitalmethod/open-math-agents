import OMAReductions.R_oeis_a113889_R1_H1_R1

import Mathlib

/-! A Lean-checked primality certificate for the 464-digit witness at index 87. -/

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

def bitExponent (e : ℕ) (bit : Bool) : ℕ :=
  if bit then e + e + 1 else e + e

def bitRemainder (a m r : ℕ) (bit : Bool) : ℕ :=
  if bit then ((r * r) % m * (a % m)) % m else (r * r) % m

private theorem checkedBit {a m e r : ℕ} (h : a ^ e % m = r) (bit : Bool) :
    a ^ bitExponent e bit % m = bitRemainder a m r bit := by
  have hdouble : a ^ (e + e) % m = (r * r) % m := by
    rw [pow_add, Nat.mul_mod (a ^ e) (a ^ e) m, h]
  cases bit
  · exact hdouble
  · change a ^ (e + e + 1) % m = ((r * r) % m * (a % m)) % m
    rw [pow_succ, Nat.mul_mod (a ^ (e + e)) a m, hdouble]

def chunkExponent (e : ℕ) (bits : List Bool) : ℕ :=
  bits.foldl bitExponent e

def chunkRemainder (a m r : ℕ) (bits : List Bool) : ℕ :=
  bits.foldl (bitRemainder a m) r

theorem checkedChunk {a m e r e' r' : ℕ} (bits : List Bool)
    (h : a ^ e % m = r) (he : chunkExponent e bits = e')
    (hr : chunkRemainder a m r bits = r') : a ^ e' % m = r' := by
  rw [← he, ← hr]
  clear he hr
  induction bits generalizing e r with
  | nil => exact h
  | cons bit rest ih =>
    exact ih (checkedBit h bit)

theorem remainderNotOne {a m e r : ℕ} (h : a ^ e % m = r) (hr : r ≠ 1) :
    a ^ e % m ≠ 1 := fun t => hr (h.symm.trans t)

def powerBits (e : ℕ) : List Bool :=
  (Nat.digits 2 e).reverse.map (fun bit => bit != 0)

theorem certifyPower (a e m r : ℕ)
    (he : chunkExponent 0 (powerBits e) = e)
    (hr : chunkRemainder a m (1 % m) (powerBits e) = r) : a ^ e % m = r :=
  checkedChunk (powerBits e) (by simp) he hr

theorem remainderAtExponent (a m e e' r : ℕ) (he : e = e')
    (h : a ^ e' % m = r) : a ^ e % m = r :=
  he.symm ▸ h

theorem remainderNotOneAtExponent (a m e e' r : ℕ) (he : e = e')
    (h : a ^ e' % m = r) (hr : r ≠ 1) : a ^ e % m ≠ 1 :=
  remainderNotOne (remainderAtExponent a m e e' r he h) hr

theorem primeFromResidues (p a : ℕ) (factors : List (ℕ × ℕ))
    (hprod : (factors.map (fun qk => qk.1 ^ qk.2)).prod = p - 1)
    (hpow : a ^ (p - 1) % p = 1)
    (hall : ∀ qk ∈ factors, a ^ ((p - 1) / qk.1) % p ≠ 1)
    (hp : 1 < p)
    (hL : ∀ qk ∈ factors, qk.1.Prime) : p.Prime := by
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

private theorem rank_12 : Nat.count Nat.Prime 12 = 5 :=
  count_add_exact 0 12 0 5 rank_0 (by decide +kernel)

private theorem rank_24 : Nat.count Nat.Prime 24 = 9 :=
  count_add_exact 12 12 5 4 rank_12 (by decide +kernel)

private theorem rank_36 : Nat.count Nat.Prime 36 = 11 :=
  count_add_exact 24 12 9 2 rank_24 (by decide +kernel)

private theorem rank_48 : Nat.count Nat.Prime 48 = 15 :=
  count_add_exact 36 12 11 4 rank_36 (by decide +kernel)

private theorem rank_60 : Nat.count Nat.Prime 60 = 17 :=
  count_add_exact 48 12 15 2 rank_48 (by decide +kernel)

private theorem rank_72 : Nat.count Nat.Prime 72 = 20 :=
  count_add_exact 60 12 17 3 rank_60 (by decide +kernel)

private theorem rank_84 : Nat.count Nat.Prime 84 = 23 :=
  count_add_exact 72 12 20 3 rank_72 (by decide +kernel)

private theorem rank_96 : Nat.count Nat.Prime 96 = 24 :=
  count_add_exact 84 12 23 1 rank_84 (by decide +kernel)

private theorem rank_108 : Nat.count Nat.Prime 108 = 28 :=
  count_add_exact 96 12 24 4 rank_96 (by decide +kernel)

private theorem rank_120 : Nat.count Nat.Prime 120 = 30 :=
  count_add_exact 108 12 28 2 rank_108 (by decide +kernel)

private theorem rank_132 : Nat.count Nat.Prime 132 = 32 :=
  count_add_exact 120 12 30 2 rank_120 (by decide +kernel)

private theorem rank_144 : Nat.count Nat.Prime 144 = 34 :=
  count_add_exact 132 12 32 2 rank_132 (by decide +kernel)

private theorem rank_156 : Nat.count Nat.Prime 156 = 36 :=
  count_add_exact 144 12 34 2 rank_144 (by decide +kernel)

private theorem rank_168 : Nat.count Nat.Prime 168 = 39 :=
  count_add_exact 156 12 36 3 rank_156 (by decide +kernel)

private theorem rank_180 : Nat.count Nat.Prime 180 = 41 :=
  count_add_exact 168 12 39 2 rank_168 (by decide +kernel)

private theorem rank_192 : Nat.count Nat.Prime 192 = 43 :=
  count_add_exact 180 12 41 2 rank_180 (by decide +kernel)

private theorem rank_204 : Nat.count Nat.Prime 204 = 46 :=
  count_add_exact 192 12 43 3 rank_192 (by decide +kernel)

private theorem rank_216 : Nat.count Nat.Prime 216 = 47 :=
  count_add_exact 204 12 46 1 rank_204 (by decide +kernel)

private theorem rank_228 : Nat.count Nat.Prime 228 = 49 :=
  count_add_exact 216 12 47 2 rank_216 (by decide +kernel)

private theorem rank_240 : Nat.count Nat.Prime 240 = 52 :=
  count_add_exact 228 12 49 3 rank_228 (by decide +kernel)

private theorem rank_252 : Nat.count Nat.Prime 252 = 54 :=
  count_add_exact 240 12 52 2 rank_240 (by decide +kernel)

private theorem rank_264 : Nat.count Nat.Prime 264 = 56 :=
  count_add_exact 252 12 54 2 rank_252 (by decide +kernel)

private theorem rank_276 : Nat.count Nat.Prime 276 = 58 :=
  count_add_exact 264 12 56 2 rank_264 (by decide +kernel)

private theorem rank_288 : Nat.count Nat.Prime 288 = 61 :=
  count_add_exact 276 12 58 3 rank_276 (by decide +kernel)

private theorem rank_300 : Nat.count Nat.Prime 300 = 62 :=
  count_add_exact 288 12 61 1 rank_288 (by decide +kernel)

private theorem rank_312 : Nat.count Nat.Prime 312 = 64 :=
  count_add_exact 300 12 62 2 rank_300 (by decide +kernel)

private theorem rank_324 : Nat.count Nat.Prime 324 = 66 :=
  count_add_exact 312 12 64 2 rank_312 (by decide +kernel)

private theorem rank_336 : Nat.count Nat.Prime 336 = 67 :=
  count_add_exact 324 12 66 1 rank_324 (by decide +kernel)

private theorem rank_348 : Nat.count Nat.Prime 348 = 69 :=
  count_add_exact 336 12 67 2 rank_336 (by decide +kernel)

private theorem rank_360 : Nat.count Nat.Prime 360 = 72 :=
  count_add_exact 348 12 69 3 rank_348 (by decide +kernel)

private theorem rank_372 : Nat.count Nat.Prime 372 = 73 :=
  count_add_exact 360 12 72 1 rank_360 (by decide +kernel)

private theorem rank_384 : Nat.count Nat.Prime 384 = 76 :=
  count_add_exact 372 12 73 3 rank_372 (by decide +kernel)

private theorem rank_396 : Nat.count Nat.Prime 396 = 77 :=
  count_add_exact 384 12 76 1 rank_384 (by decide +kernel)

private theorem rank_408 : Nat.count Nat.Prime 408 = 79 :=
  count_add_exact 396 12 77 2 rank_396 (by decide +kernel)

private theorem rank_420 : Nat.count Nat.Prime 420 = 81 :=
  count_add_exact 408 12 79 2 rank_408 (by decide +kernel)

private theorem rank_432 : Nat.count Nat.Prime 432 = 83 :=
  count_add_exact 420 12 81 2 rank_420 (by decide +kernel)

private theorem rank_444 : Nat.count Nat.Prime 444 = 86 :=
  count_add_exact 432 12 83 3 rank_432 (by decide +kernel)

private theorem rank_449 : Nat.count Nat.Prime 449 = 86 :=
  count_add_exact 444 5 86 0 rank_444 (by decide +kernel)

private theorem prime_3166549 : Nat.Prime 3166549 := by
  refine primeFromResidues 3166549 14 [(2, 2), (3, 1), (7, 1), (11, 1), (23, 1), (149, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 14 3166549 (3166549 - 1) 3166548 1 (by decide +kernel) (certifyPower 14 3166548 3166549 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 14 3166549 ((3166549 - 1) / ((2, 2) : ℕ × ℕ).1) 1583274 3166548 (by decide +kernel) (certifyPower 14 1583274 3166549 3166548 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 14 3166549 ((3166549 - 1) / ((3, 1) : ℕ × ℕ).1) 1055516 1423936 (by decide +kernel) (certifyPower 14 1055516 3166549 1423936 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 14 3166549 ((3166549 - 1) / ((7, 1) : ℕ × ℕ).1) 452364 102793 (by decide +kernel) (certifyPower 14 452364 3166549 102793 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 14 3166549 ((3166549 - 1) / ((11, 1) : ℕ × ℕ).1) 287868 805411 (by decide +kernel) (certifyPower 14 287868 3166549 805411 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 14 3166549 ((3166549 - 1) / ((23, 1) : ℕ × ℕ).1) 137676 2946601 (by decide +kernel) (certifyPower 14 137676 3166549 2946601 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 14 3166549 ((3166549 - 1) / ((149, 1) : ℕ × ℕ).1) 21252 2846116 (by decide +kernel) (certifyPower 14 21252 3166549 2846116 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num

private theorem prime_56997883 : Nat.Prime 56997883 := by
  refine primeFromResidues 56997883 2 [(2, 1), (3, 2), (3166549, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 56997883 (56997883 - 1) 56997882 1 (by decide +kernel) (certifyPower 2 56997882 56997883 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 56997883 ((56997883 - 1) / ((2, 1) : ℕ × ℕ).1) 28498941 56997882 (by decide +kernel) (certifyPower 2 28498941 56997883 56997882 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 56997883 ((56997883 - 1) / ((3, 2) : ℕ × ℕ).1) 18999294 10806566 (by decide +kernel) (certifyPower 2 18999294 56997883 10806566 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 56997883 ((56997883 - 1) / ((3166549, 1) : ℕ × ℕ).1) 18 262144 (by decide +kernel) (certifyPower 2 18 56997883 262144 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_3166549

private theorem prime_33058772141 : Nat.Prime 33058772141 := by
  refine primeFromResidues 33058772141 2 [(2, 2), (5, 1), (29, 1), (56997883, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 33058772141 (33058772141 - 1) 33058772140 1 (by decide +kernel) (certifyPower 2 33058772140 33058772141 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 33058772141 ((33058772141 - 1) / ((2, 2) : ℕ × ℕ).1) 16529386070 33058772140 (by decide +kernel) (certifyPower 2 16529386070 33058772141 33058772140 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 33058772141 ((33058772141 - 1) / ((5, 1) : ℕ × ℕ).1) 6611754428 14998700574 (by decide +kernel) (certifyPower 2 6611754428 33058772141 14998700574 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 33058772141 ((33058772141 - 1) / ((29, 1) : ℕ × ℕ).1) 1139957660 14305261899 (by decide +kernel) (certifyPower 2 1139957660 33058772141 14305261899 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 33058772141 ((33058772141 - 1) / ((56997883, 1) : ℕ × ℕ).1) 580 18577453176 (by decide +kernel) (certifyPower 2 580 33058772141 18577453176 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_56997883

private theorem prime_198352632847 : Nat.Prime 198352632847 := by
  refine primeFromResidues 198352632847 5 [(2, 1), (3, 1), (33058772141, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 198352632847 (198352632847 - 1) 198352632846 1 (by decide +kernel) (certifyPower 5 198352632846 198352632847 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 198352632847 ((198352632847 - 1) / ((2, 1) : ℕ × ℕ).1) 99176316423 198352632846 (by decide +kernel) (certifyPower 5 99176316423 198352632847 198352632846 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 198352632847 ((198352632847 - 1) / ((3, 1) : ℕ × ℕ).1) 66117544282 42919060380 (by decide +kernel) (certifyPower 5 66117544282 198352632847 42919060380 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 198352632847 ((198352632847 - 1) / ((33058772141, 1) : ℕ × ℕ).1) 6 15625 (by decide +kernel) (certifyPower 5 6 198352632847 15625 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_33058772141

private theorem prime_56728852994243 : Nat.Prime 56728852994243 := by
  refine primeFromResidues 56728852994243 2 [(2, 1), (11, 1), (13, 1), (198352632847, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 56728852994243 (56728852994243 - 1) 56728852994242 1 (by decide +kernel) (certifyPower 2 56728852994242 56728852994243 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 56728852994243 ((56728852994243 - 1) / ((2, 1) : ℕ × ℕ).1) 28364426497121 56728852994242 (by decide +kernel) (certifyPower 2 28364426497121 56728852994243 56728852994242 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 56728852994243 ((56728852994243 - 1) / ((11, 1) : ℕ × ℕ).1) 5157168454022 13714370836630 (by decide +kernel) (certifyPower 2 5157168454022 56728852994243 13714370836630 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 56728852994243 ((56728852994243 - 1) / ((13, 1) : ℕ × ℕ).1) 4363757922634 31853620513074 (by decide +kernel) (certifyPower 2 4363757922634 56728852994243 31853620513074 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 56728852994243 ((56728852994243 - 1) / ((198352632847, 1) : ℕ × ℕ).1) 286 16437141876066 (by decide +kernel) (certifyPower 2 286 56728852994243 16437141876066 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_198352632847

private theorem prime_272979240608297317 : Nat.Prime 272979240608297317 := by
  refine primeFromResidues 272979240608297317 5 [(2, 2), (3, 1), (401, 1), (56728852994243, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 272979240608297317 (272979240608297317 - 1) 272979240608297316 1 (by decide +kernel) (certifyPower 5 272979240608297316 272979240608297317 1 (by decide +kernel) (by decide +kernel))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 272979240608297317 ((272979240608297317 - 1) / ((2, 2) : ℕ × ℕ).1) 136489620304148658 272979240608297316 (by decide +kernel) (certifyPower 5 136489620304148658 272979240608297317 272979240608297316 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 272979240608297317 ((272979240608297317 - 1) / ((3, 1) : ℕ × ℕ).1) 90993080202765772 222813796410494419 (by decide +kernel) (certifyPower 5 90993080202765772 272979240608297317 222813796410494419 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 272979240608297317 ((272979240608297317 - 1) / ((401, 1) : ℕ × ℕ).1) 680746235930916 184835403305667452 (by decide +kernel) (certifyPower 5 680746235930916 272979240608297317 184835403305667452 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 272979240608297317 ((272979240608297317 - 1) / ((56728852994243, 1) : ℕ × ℕ).1) 4812 95472685348861092 (by decide +kernel) (certifyPower 5 4812 272979240608297317 95472685348861092 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_56728852994243
namespace Index87Curve66
private def modulus : ℕ := 29143849695468485100146457224023
private def coeffA : ℕ := 0
private def coeffB : ℕ := 15713564391477180729754628457951
private def scalar : ℕ := 272979240608297317
private def baseX : ℕ := 24029926962570947619603278808699
private def baseY : ℕ := 28954822052989007251615179968522
private def discrInverse : ℕ := 12881412471998910497603630646199
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 58 none = some none
  calc
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 58) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime prime_272979240608297317 checked

end Index87Curve66


namespace Index87Curve65
private def modulus : ℕ := 20506457817372794694866707855582296817
private def coeffA : ℕ := 0
private def coeffB : ℕ := 7180822274109837241965027618415529716
private def scalar : ℕ := 29143849695468485100146457224023
private def baseX : ℕ := 17082235552044109222547593260722577393
private def baseY : ℕ := 8132382129808490967619760950047658443
private def discrInverse : ℕ := 7970810182953616226930141301223300998
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 105 none = some none
  calc
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 105) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve66.prime checked

end Index87Curve65


namespace Index87Curve64
private def modulus : ℕ := 63023422271023009316328339116261152471010202961231
private def coeffA : ℕ := 0
private def coeffB : ℕ := 30651608735327274553695397412625648852620519938728
private def scalar : ℕ := 20506457817372794694866707855582296817
private def baseX : ℕ := 52059606293781666612996691423899428638720862802487
private def baseY : ℕ := 8450339330756963524718246300710502703494531268125
private def discrInverse : ℕ := 30793024291719359107309442219880651524692877719022
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 124 none = some none
  calc
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 124) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve65.prime checked

end Index87Curve64


namespace Index87Curve63
private def modulus : ℕ := 88134695789878166168065893550349973065278063803263652324973
private def coeffA : ℕ := 0
private def coeffB : ℕ := 78214760119119726718972007353505038529026646436851373114024
private def scalar : ℕ := 63023422271023009316328339116261152471010202961231
private def baseX : ℕ := 75224278428979179398918313303870021940449561058830663662246
private def baseY : ℕ := 34994530871070542079520351266089261019289549426135137484429
private def discrInverse : ℕ := 87855936457104193752337241370367250414141667247387671070567
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 166 none = some none
  calc
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 166) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve64.prime checked

end Index87Curve63


namespace Index87Curve62
private def modulus : ℕ := 482335841461877684998696705633289574765492346872394088515681958522761
private def coeffA : ℕ := 53723838294986914645625068131118399329961009907585784761760439497797
private def coeffB : ℕ := 0
private def scalar : ℕ := 88134695789878166168065893550349973065278063803263652324973
private def baseX : ℕ := 482172972078295662506784645752634270916575733020921112866198401368878
private def baseY : ℕ := 453917845156787411872468939189897917983371569239905663415346475810089
private def discrInverse : ℕ := 375182840670154992410428796257746780906609512631192012577201578766520
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 196 none = some none
  calc
    _ = run 4 (state 227789042677840349367672046559730582651986351442641839440625419496608 63479140099847656652650206586197767967777139278119678766339181481791 252323790545790327357884851560618239786691390985510572935164249586999) :=
      FastJacobian.slice_step (low := 4) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 4) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve63.prime checked

end Index87Curve62


namespace Index87Curve61
private def modulus : ℕ := 58236459690104138529957382318221192526673665363044916988646032500419759430721
private def coeffA : ℕ := 6035406120538485033898003347081242232722309610830491730102331212494894079227
private def coeffB : ℕ := 0
private def scalar : ℕ := 482335841461877684998696705633289574765492346872394088515681958522761
private def baseX : ℕ := 7016643942054723063591761332368187056577300066230170670318915636974500795391
private def baseY : ℕ := 12463425921214835044757582905308980617326444822992631187724335155644909192920
private def discrInverse : ℕ := 50273343841310309570756933996566294159885177183266808647973359825435209236384
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 229 none = some none
  calc
    _ = run 37 (state 24385440407724965140906945475094928095815403816443821236553383495843356489577 42153321079116080384784205403355745702344733070353993278316579718869863534260 23004977166553036110424870759719746510815558193153944738715203842854932865065) :=
      FastJacobian.slice_step (low := 37) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 37) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve62.prime checked

end Index87Curve61


namespace Index87Curve60
private def modulus : ℕ := 2768615941718308946388005346344266194165791521322483200048594793980949237847357032548781693
private def coeffA : ℕ := 2102876952572863911832870282937436994606365873002674750630014032635874952599650140530010586
private def coeffB : ℕ := 0
private def scalar : ℕ := 58236459690104138529957382318221192526673665363044916988646032500419759430721
private def baseX : ℕ := 1789739629845468279916262819807233982667349511688345310161340391720772895782399515566100641
private def baseY : ℕ := 181303984873257825719364097876289536536710495972501174104582284064612815781153575185315577
private def discrInverse : ℕ := 1910027209002370451152220243906492345734487228911910287681800905149443357073591051406893493
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 256 none = some none
  calc
    _ = run 64 (state 267555374513674941354846621291380879263396188508049881204567781956060420995229158675998609 1476983421444980382115839103703129050218269970393596869226541774954084364016954552034359932 2559839316066857854118201768902749427484733609224688152515538199075515208938234064114668581) :=
      FastJacobian.slice_step (low := 64) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 64) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve61.prime checked

end Index87Curve60


namespace Index87Curve59
private def modulus : ℕ := 33743891097662749438577009161243916374492667061653237541903307890567303210412882334827114042277
private def coeffA : ℕ := 33743891097662749438577009161243916374492667061653237541903307890567303210412882334827062374402
private def coeffB : ℕ := 33743891097662749438577009161243916374492667061653237541903307890567303210412882334651339931527
private def scalar : ℕ := 2768615941718308946388005346344266194165791521322483200048594793980949237847357032548781693
private def baseX : ℕ := 6452447400510468900882075294102595989864696334699024289316329588092217537088253978303509771026
private def baseY : ℕ := 3293520626185279110551329629175513049126387098677647745311712183006134024993718106082389327966
private def discrInverse : ℕ := 27873243181610772105512145895097822353019341578656403546125772784829346401345288701218923598611
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 301 none = some none
  calc
    _ = run 109 (state 32137924177952110318835778429880193302846218384959943423315439699211489472979664535012421748360 28984705187885505094547252876502974280799274669939876192118930646969886971743547922908338174191 30451782786156694816167200099854726286095742741025078206197253457921284669124530684214655819447) :=
      FastJacobian.slice_step (low := 109) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 109) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve60.prime checked

end Index87Curve59


namespace Index87Curve58
private def modulus : ℕ := 1077982345005934193564781134665098152499542741951515460585315087898668161945474300051620565039587341
private def coeffA : ℕ := 1040731256042455493960335098202854856572842844917918269606971579299749846104808651716007957733308024
private def coeffB : ℕ := 0
private def scalar : ℕ := 33743891097662749438577009161243916374492667061653237541903307890567303210412882334827114042277
private def baseX : ℕ := 887717428101624269607829891302786163437154598614408849661059987532665210063660989634955228314539093
private def baseY : ℕ := 995285288409206711797545056523367747651988149383875952712483542419843029292152767560770711697469499
private def discrInverse : ℕ := 260182814010613873490083774550713714143210711229479567401742894824937461526202162929001989433327006
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 315 none = some none
  calc
    _ = run 123 (state 828976196828806363790319532913942732382496020254909031054563977608382955976405784535219922988677827 620253439494054789222850782678516258823210966982804218355112259036357527011904829784195879189113868 393674595535609387214233405311106356682595707959106582496236176442040709119593592701434549203971071) :=
      FastJacobian.slice_step (low := 123) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 123) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve59.prime checked

end Index87Curve58


namespace Index87Curve57
private def modulus : ℕ := 284053737820788689675287652889926688674392010217934094586731708775411091869722653347680725726585605816427
private def coeffA : ℕ := 50515850365696510097256472673485653499369443699713702084524382913220738588940596657709767845707461829424
private def coeffB : ℕ := 231401441028829248514143045971637540752647950969632883648058795695945177106242172539962802854603009772403
private def scalar : ℕ := 1077982345005934193564781134665098152499542741951515460585315087898668161945474300051620565039587341
private def baseX : ℕ := 280802542917501982417472768017994587081556942226561345998473306762138697502831238604222464058648520109090
private def baseY : ℕ := 91436335024452547505259408282883911124430786879626013119336225552189179532623900249680779284523261342461
private def discrInverse : ℕ := 196099600025016189369691239197415130948612435088726081275132596922008987832347757650858687472350363580047
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 329 none = some none
  calc
    _ = run 137 (state 132596324011374295087232258157760418956281833633725923579415594511136871265927385955001305020959855765244 148419713517270159514593940094066419521767695313653347158643994222464602409384759684823366932177196621997 242670580472591473535188023683296800426676519169900524145842796773087187313076859056849150276820605889593) :=
      FastJacobian.slice_step (low := 137) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 137) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve58.prime checked

end Index87Curve57


namespace Index87Curve56
private def modulus : ℕ := 26895344111823556293214936126229818590446133095474871819173209751775582928116074718444518280337839079639891537
private def coeffA : ℕ := 0
private def coeffB : ℕ := 20643465537556000733062247609523309345518144827320498089599563075973332586941592940428783612471709097891178572
private def scalar : ℕ := 284053737820788689675287652889926688674392010217934094586731708775411091869722653347680725726585605816427
private def baseX : ℕ := 24988503024517507049907959047320313394336123539500306037234439800584891959714356045264029842404229563917870080
private def baseY : ℕ := 16090488600977755826926167721855820390123423405326858433070633912774468826171855495748462916973102756735045760
private def discrInverse : ℕ := 1831107160905386030360635500699500507913599959729026233660311890725853870353741205478882826442880022371857114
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
    _ = run 155 (state 7834909279091449830452165313084005652275394250990487638603899248234907786739936426685334397276062254128741016 17006367953283955156479546642340258346879675836357017961628522289466844536038599389062657137418160143024044910 15569753115500762888978822281499679278687283135460008164672936561380173502109001988741614933489380630053929643) :=
      FastJacobian.slice_step (low := 155) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 155) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve57.prime checked

end Index87Curve56


namespace Index87Curve55
private def modulus : ℕ := 110270910858476580802181238117542256220829145691446974458662990789660466570916911637257931725930005179119920325001
private def coeffA : ℕ := 20360225858969699046656735793344586018659710412635422858731256260295172088902124185184517356122121444202669099737
private def coeffB : ℕ := 58960270031941036016189152276385197409289316399289095685631518302664161702496844400976590347221650379259677268385
private def scalar : ℕ := 26895344111823556293214936126229818590446133095474871819173209751775582928116074718444518280337839079639891537
private def baseX : ℕ := 43227595265186819908633060275638243806873995176370614358358082876822887821916267073224573903257187794895643128340
private def baseY : ℕ := 92087263998393704174707119765059558040595118068152589517019167583913552965464660259540783594618173450454247268593
private def discrInverse : ℕ := 105320101138545286069390859909661037692739526928012335593814211396583479470041323964504535053106104563957771101781
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 364 none = some none
  calc
    _ = run 172 (state 33720333404201812879616859830612058316369605170844621469010378241405643967237176855467216013007476082300179261794 21864313287006431736848490193011582378146289169303743736762419814414036808091915570887823669416502480355345752787 36073892314955856813979003568923348055247048202487796758862835481295904317184339942356352264818846660686735261517) :=
      FastJacobian.slice_step (low := 172) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 172) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve56.prime checked

end Index87Curve55


namespace Index87Curve54
private def modulus : ℕ := 1543792752018672131230537333645591587091608039680257642422348451636365302396900751755455378009708663224237145984651
private def coeffA : ℕ := 783607264813289342370153413892894754470594930255975522612296553651328332499877903412774609374719368545202464548432
private def coeffB : ℕ := 608400305060647033595860058841016010807732471116648566782892636968630141196976597231751329251285945533110346966765
private def scalar : ℕ := 110270910858476580802181238117542256220829145691446974458662990789660466570916911637257931725930005179119920325001
private def baseX : ℕ := 507079238677772611119283614053679033281856799397104975977707406888600145783605906321429699218813425634918162037765
private def baseY : ℕ := 975246874588648428405546616423079610095179186333315312796529205976436644460726252873147578335179629377292025110478
private def discrInverse : ℕ := 1112334552356571665317662458208857524650000580843839744539751717941002470066574401872603274791507538880675722248327
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 376 none = some none
  calc
    _ = run 184 (state 20909416135127238975286173411014287776495147039859739229124666449478768685871874506669929059306098238592189133063 166245340433639928865155702661922209339404939344909955329447178440007125024428376800483765213397321583008549981777 1281274627527804077699372885773579822775366708321069801648725808650299183931222620632104609158262407545300899359558) :=
      FastJacobian.slice_step (low := 184) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 184) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve55.prime checked

end Index87Curve54


namespace Index87Curve53
private def modulus : ℕ := 518714364678273836093460544104918773262780301332566567853863550015038006141637187045025495006555906642758110609848341
private def coeffA : ℕ := 0
private def coeffB : ℕ := 1
private def scalar : ℕ := 1543792752018672131230537333645591587091608039680257642422348451636365302396900751755455378009708663224237145984651
private def baseX : ℕ := 425138683755549602822964735888995448780153739148537543147177222351569937071450385552156218377630183252387575201968256
private def baseY : ℕ := 150827141586949913613953716015863906156023930819053838961035184758372989877148018135365343446689027458189575521732183
private def discrInverse : ℕ := 499502721542041471793702746175106966845640290172101139414831566681147709617872846784098624821127910100433736142816921
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 380 none = some none
  calc
    _ = run 188 (state 60182825255785642752572246059346860467821677245774003047802862751229277230261825634559816741621631240981301122549129 352643103396803485773566586243557992363475642076345221617990849601347567825897540287512139630638645406552020570865031 369996672328410619784095932364609650521057045192273660628760646827118891769544557284400208351007297589209677021385952) :=
      FastJacobian.slice_step (low := 188) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 188) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve54.prime checked

end Index87Curve53


namespace Index87Curve52
private def modulus : ℕ := 23281975544219642859218883061605174219126631045010917831552803839457603766220815850381730796417250612997892022018069799769
private def coeffA : ℕ := 0
private def coeffB : ℕ := 14344964411900632328538275824786276961517107598691533660066452374849369656582879927308749182685009170574088218639704320833
private def scalar : ℕ := 518714364678273836093460544104918773262780301332566567853863550015038006141637187045025495006555906642758110609848341
private def baseX : ℕ := 4608816121985233254359818027864334660955138349498517602532842664787379412336740615581586237617544633243254087455183324462
private def baseY : ℕ := 20128610524525830136005729671504427048340059189347462234691406029756650628647206236009029602682130957802912950491045787768
private def discrInverse : ℕ := 8214427302902090073638467149697763850405999032669400094046042128883864615928042970479793916438119679265799345471253239345
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 388 none = some none
  calc
    _ = run 196 (state 16959362611395435634428811563195915032396984231307128511128145075650315451300526160322382737331898991806991918917074690172 2223111716204021941465199366830201521187878178046023089920796500830285086246454304305701207045160378252092243115484448691 4625580619558556328906939923840803319867127928591023286874018033216726215688412180686082687877809283492958304235373342421) :=
      FastJacobian.slice_step (low := 196) (len := 192) (by decide +kernel)
    _ = run 4 (state 20815007988169209545448206117248449669513196446813898132280470901289751009776455374166366930817523025868097826939750693285 11647443403981942441452527380642018027278866550107717849580851981025589983629449935706610934771785551847208080642909535176 16651665229568258312915780944814572248076383432360743369760260795549921111018780031369238043953426668945702766390823550693) :=
      FastJacobian.slice_step (low := 4) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 4) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve53.prime checked

end Index87Curve52


namespace Index87Curve51
private def modulus : ℕ := 1516215375341760021563770540503975365846402720175291012862044796078646030080348954044828904695240548809651314379594938404100139
private def coeffA : ℕ := 1516215375341760021563770540503975365846402720175291012862044796078646030080348954044828904695240548809651314379594935013005355
private def coeffB : ℕ := 1516215375341760021563770540503975365846402720175291012862044796078646030080348954044828904695240548809651314379516952266987563
private def scalar : ℕ := 23281975544219642859218883061605174219126631045010917831552803839457603766220815850381730796417250612997892022018069799769
private def baseX : ℕ := 730687242197065663135308073223047871801079229220913668543502010866198341090740047690459696851207485223075317332142100399226290
private def baseY : ℕ := 1215368169791380720119585544700288390502137225081145400912724389422401957518546469605765005766281551127077355398933133690887994
private def discrInverse : ℕ := 67444194924621609547099872839544238777221530264956548810573675651216804491505022558471710588943249249204074962922958993298949
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 404 none = some none
  calc
    _ = run 212 (state 567089025440089176906056964891676198350372096155010298209209078188637346886573946127118821756306684443604974984556435784633388 430919293314114957728576669972483362150248554199051851164748651943811958847104114631318409481533346356048904496855783129241863 38719419863565388587389856399313783548042761757361105877093250812916315710239358437884151963124131088120289356004489928007077) :=
      FastJacobian.slice_step (low := 212) (len := 192) (by decide +kernel)
    _ = run 20 (state 688008011109220910867429787901911531069824702047414543835231352075752374121117218966176239201982537034620035313815675730987720 7189882717130654213889403036973403794807610817031772304028717468865142045631525854865902263329217708313640758261879370381973 829673133156562082609542197972364407902563190816072351754976877737312170509819566780268844568477816771218605801825560271274586) :=
      FastJacobian.slice_step (low := 20) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 20) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve52.prime checked

end Index87Curve51


namespace Index87Curve50
private def modulus : ℕ := 744094518196662503999580576122328722901577190969492201595341916078489982213100520411397639367520771744739524264329728089746848547728927248539
private def coeffA : ℕ := 744094518196662503999580576122328722901577190969492201595341916078489982213100520411397639367520771744739524264329728089746848547728776720539
private def coeffB : ℕ := 744094518196662503999580576122328722901577190969492201595341916078489982213100520411397639367520771744739524264329728089746848547099519504539
private def scalar : ℕ := 1516215375341760021563770540503975365846402720175291012862044796078646030080348954044828904695240548809651314379594938404100139
private def baseX : ℕ := 693460671163272180343139783045847563819130910721936263682011586742094850602403502858441081156568402208658870488642625230348369185674581669776
private def baseY : ℕ := 730860919700719695142144802999244339131912709220016936864809409958224549336578777083508718761686684446718224410103197068692464071482223215842
private def discrInverse : ℕ := 601647451657746286850767606293055276810981971987166367743058734254445559413110009121274003431080669305494113620647828824458937056551369191031
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 420 none = some none
  calc
    _ = run 228 (state 403700680713806475871117505351561155397737329798135982926349154057633624231737411800853700937310122894214616329858444146432826454971937162144 280789261987592077422986530777254928714337666600466875253206413772923609403663267199360353916355468770542495905174988823171800228112830866519 638145157889806358470795421241717942426414049288092509589772485454633692433971456084202483990685474259131957212799717155572373445006753681065) :=
      FastJacobian.slice_step (low := 228) (len := 192) (by decide +kernel)
    _ = run 36 (state 665436153246023772585862743809164707658369341451055423934058256005528675499375011032593668083436497399899898654905925317182943747273284310802 270434249721718331626604215287183544210370577016639801885633724796740705522183438923725438402360691842300915238297822477889891830170018702388 517831679377313202816338280499636002347970103338757625964619884509242998051422752330420298949031223868756776843337744985389472321209332923192) :=
      FastJacobian.slice_step (low := 36) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 36) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve51.prime checked

end Index87Curve50


namespace Index87Curve49
private def modulus : ℕ := 278146703783970490878365649002397370640087586029283141868605354907604923524005587601279249588685029704680962465504785928473336221156121463154376567027
private def coeffA : ℕ := 278146703783970490878365649002397370640087586029283141868605354907604923524005587601279249588685029704680962465504785928473336221156121463154324899152
private def coeffB : ℕ := 175774110750
private def scalar : ℕ := 744094518196662503999580576122328722901577190969492201595341916078489982213100520411397639367520771744739524264329728089746848547728927248539
private def baseX : ℕ := 61475572032623053883533482977676546434004361298699604636050100044642351021837088084408939803960506295424758637232980550517522736320981809206266499720
private def baseY : ℕ := 27522870085130149283782496847191505387070336885613309295211676085246763251481005268139476024037016653846335406000896188124114322299733311471250082694
private def discrInverse : ℕ := 245404435389716382511092900072802869768807806797682547472817624439951778808375705357327632528622276076516501937072517600660032024977031528822064838569
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 468 none = some none
  calc
    _ = run 276 (state 269356026478621207576554236657929510715082153674108425193173370967614840892115362315305473383118368193983332148535664782715688430561460158067835686312 108331456844332282441239275735265242924492381314051370591727070524755284415965296429135358797402324637532319097867180815558174001629376548419933194405 152731098666392901228479855024205625290885491205141692424312652257527222344010256445143576670890693117838277718322931393513297771292299085524523163382) :=
      FastJacobian.slice_step (low := 276) (len := 192) (by decide +kernel)
    _ = run 84 (state 231129708720786718490216449024285125414419498918125570915294867014517613431533171718834331929382457262177805562595672179269732713121586514288122014661 51902406708789838409032442512475122566363050291167231383697602686266545656512319755600399481606170099321804394624733984173424855584527905260870513228 151668583007184769223912159589590381813408665559533543691442168175215944285157572799111235598366312989721221242459712552377987332691649437824366212739) :=
      FastJacobian.slice_step (low := 84) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 84) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve50.prime checked

end Index87Curve49


namespace Index87Curve48
private def modulus : ℕ := 4147445500122783989487310192274747193614345995282640928402774447027297014666534654133311975019615882749274975805027323598695734354876005187461835725214389
private def coeffA : ℕ := 0
private def coeffB : ℕ := 2088792536625964415747564933684194142766374638969712902274262337936125459429420158228088126435022696925814350509738754080024172791049877630599812417018813
private def scalar : ℕ := 278146703783970490878365649002397370640087586029283141868605354907604923524005587601279249588685029704680962465504785928473336221156121463154376567027
private def baseX : ℕ := 4116401944874151482708309901509939012500696090593965789848945210435618252278195788748952598001896018282040971703545741124919470124476459457385206037806461
private def baseY : ℕ := 344161870870127249906089619868935117073295909098731911235113468822211879691800667652507091985039537001822535767860439445139889067366238017607594848781852
private def discrInverse : ℕ := 3900232869269904175821554880122998851668338796730748937816343879001543625629680493529297199519480131867422150495409790086412263512678469972929546922076429
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 497 none = some none
  calc
    _ = run 305 (state 3604073098544818806951548237392149220637627807774511584730583659720222702941738620809600776516453584057401324573810142397580570689672547408182590441791283 3622144511613362499696023239440581135048691794210506085071037058844940973096335487837457147708944683211394084096472210829647021749103953753078592066719243 3866935167657886355128367379117619754249158427067648514688106941600846150279837280588238541914135997461765657917292390551299640409448491720667826421335355) :=
      FastJacobian.slice_step (low := 305) (len := 192) (by decide +kernel)
    _ = run 113 (state 2180484769871651690264980480613346582051823443197872703470325886913008209665838320145339936106218586164982202748947506912755103839841457805964908364251385 3741094875549333587105545004790484682227998304926363826518046937468331273503110694978538266975862679035348613887481991379476844697209086979157319991228909 450499838791877105414183136359943827043468279209016276304080039542175443337195907032276167610563755593544889503004428725971984572922615945974432982585317) :=
      FastJacobian.slice_step (low := 113) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 113) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve49.prime checked

end Index87Curve48


namespace Index87Curve47
private def modulus : ℕ := 21875153827591607945064205284207773806089310858446912268257884654618470500652701081235798326282971908511601709115237116741802054621325577137472966804943719613333
private def coeffA : ℕ := 51667875
private def coeffB : ℕ := 1480967246344824404827243036276349127388914943390435683813158669461281764121743952161034431606524777949603692302451133562054023181866470464822151587057571292442
private def scalar : ℕ := 4147445500122783989487310192274747193614345995282640928402774447027297014666534654133311975019615882749274975805027323598695734354876005187461835725214389
private def baseX : ℕ := 15635610317590457035724646704687271904906307462187863876271783785513044659366844844963165636635370744575673732532283488100488694233402624296967166837198726333673
private def baseY : ℕ := 10992692242306343977997840551566425360069371522751577612846530201052139003255959402884023844530400362595893212815069098765266731195148981576873290751877947797222
private def discrInverse : ℕ := 21162268135165694932725038658668026752433007177962500175976067758483603816151841241137772521219153131281671277416241759966028185646174992276722248822748051122750
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 511 none = some none
  calc
    _ = run 319 (state 13889338632763378457171738845697363708173011947353961162946171685061609041306373521392842905035994834273009069057988906039034663119123522497063638606857686084755 1560723942168142556023150595024065853763698193725324846955452778096172354274240332099941762954881530404680892942591769811569459794360887329205063651069805902272 19793854230137642727184627790354028701246565189048715752122109530773051572341597733470943218112046015629905660366557545434310220369414009265498896628527731911184) :=
      FastJacobian.slice_step (low := 319) (len := 192) (by decide +kernel)
    _ = run 127 (state 4581133388959068155718496288072949334166429219600128029157039896379038137867173407194109726969657013204356444232799553209440416100174241953003151430585436584871 11856880117724193481065864128771705827657761895245938068554671105322303543718114853522239021295801988274230668422190362516702983395181406231438717832176517853763 7184811797657204933236773018117634286819186794380377784271254803230731654943309094875548600291062403896647807767483895724587504892986217062591564401109980774605) :=
      FastJacobian.slice_step (low := 127) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 127) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve48.prime checked

end Index87Curve47


namespace Index87Curve46
private def modulus : ℕ := 9775073182739327498203904572900261515557388089174568898088558380336936370500957272893094173930757786198202422545252719198540745635663141243983593056548683298025385089591
private def coeffA : ℕ := 2784897685257901708169469579622485427009884431203860747802700624794205535710917649752295125934363992257253323227851030050308964423510688907121250839820161798011823940207
private def coeffB : ℕ := 504077149028855917030658705160078604808622310479076334310954383759293804627251204149654625275627545705165038021831667748461644114460757543995783090254431415192165070862
private def scalar : ℕ := 21875153827591607945064205284207773806089310858446912268257884654618470500652701081235798326282971908511601709115237116741802054621325577137472966804943719613333
private def baseX : ℕ := 5786920981285377014506076617885933752123610788995883942956316937227346861332045997864971820480770114615646829564308680288315472765448976101937627595257906124791553997609
private def baseY : ℕ := 7838948383898597520587680478674815387998703295133319650739757740108787425364123819302458846551637960338438087674903872902337705490041890056031169689099991596511948417830
private def discrInverse : ℕ := 1467701196604020814525293983289941251738467718459705836313406055435136237415381971497882724300763481939138653325568613180211500667876680070450686313795318140361539169931
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 533 none = some none
  calc
    _ = run 341 (state 8346126724012146724584171408434183753338622519522051413437908176091934242176321015333268803548808640291947488429281260945914000290054976463186271811019246916909898362195 9265670051080177641256671318008393395351132650571049811054023853300889093943388364544364373026644611291841199643972284532652018842958394054483960268714954971308448685070 478200243229641369902455262159089052463205322662685682295804116919499998682252015144487541359068978169366044988921024788345456892799077741675215639426905473077417486611) :=
      FastJacobian.slice_step (low := 341) (len := 192) (by decide +kernel)
    _ = run 149 (state 238879402933132641719751646185445128853176544051693213855942106019362198684401257485728254501283603198884118734587757608491846687075582245528503408604848220149575797585 3847098512125770927466380761440991187249351287625983548241859180384187531701237819065133963191788771014157004196320890602529169424758064103901990251583219964954444343330 7679751380442566387485689477750318048864958859993290577309044964210559857151932372985124213748471519574067871622603264137170222719660989044957194350230353210234524804757) :=
      FastJacobian.slice_step (low := 149) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 149) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve47.prime checked

end Index87Curve46


namespace Index87Curve45
private def modulus : ℕ := 19550146365478654996407809145800523031114776178349137796177116760673872741001914545778037397990176577100499274848641787620974899906739811050545622576144641040433233509131
private def coeffA : ℕ := 16466145012839920981836768957830022221700524596826220104851200830928948248491329893567745574296713438720892916491130967563989022578246425549742222149720968424909859752883
private def coeffB : ℕ := 6525306933606269316803717385329202933985504068029682629592624814041877610492028657933749891170069340814893564903277873217846985465126440066199004222496193903588672028805
private def scalar : ℕ := 9775073182739327498203904572900261515557388089174568898088558380336936370500957272893094173930757786198202422545252719198540745635663141243983593056548683298025385089591
private def baseX : ℕ := 12562545857288850572731650469626442704704643304002079999102995652237007137231173136411665167674322879961974333687885487733303207077731112405040815059477564664059935206625
private def baseY : ℕ := 12561690903975954825700153028723434924295304811307671222769207024230512969463113999668731863245835672222687370278956839156284259977271921432702397823621103645309234116680
private def discrInverse : ℕ := 8210143187987051844400957054550097672702738555045241070219062537359986120072783080961396469157764230828214782154120636956887705190397899880633560201549727548338980942654
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 562 none = some none
  calc
    _ = run 370 (state 4195021545006265070738513592856842261966894965575199321143440835696076362018888960343377144845069322148010972924751901793829606685735892253137584103519727985521431908310 2901895352398105553132213175614324472007692999733525504354329680726130597054400178971855843771258098094276278011103499523137990271442323854409305178834424358116091026654 11232881941862572787133427561177058664480817652562351966220870475166283152346261147953965421231737475683595256626453770610939079919878676156246681875031565419728755568302) :=
      FastJacobian.slice_step (low := 370) (len := 192) (by decide +kernel)
    _ = run 178 (state 534278966227500620849377409534765844549309797501737017531191458261534198376869821511941889316834064437873995645501105282607755194262183928226725923184010603051093560273 15233556185418594478695164730147750800990257726031556986630901262482555492426073944919621261526045348488429358736463107662252310301273219131005651454127307070622539805263 11262741239018572597681764929416198243969507630285179478845183517692745492108074743077425315702363389016830845373677377651204984418783922033795689263498493387885424859026) :=
      FastJacobian.slice_step (low := 178) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 178) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve46.prime checked

end Index87Curve45


namespace Index87Curve44
private def modulus : ℕ := 39100292730957309992815618291601046062229552356698275592354233521347745482003829091565412271723940902006975374376936851252614765954060015493055227394643700302611146560579
private def coeffA : ℕ := 39100292730957309992815618291601046062229552356698275592354233521347745482003829091565412271723940902006975374376936851252614765954060015493055227394643700302610996032579
private def coeffB : ℕ := 39100292730957309992815618291601046062229552356698275592354233521347745482003829091565412271723940902006975374376936851252614765954060015493055227394643700301981738816579
private def scalar : ℕ := 19550146365478654996407809145800523031114776178349137796177116760673872741001914545778037397990176577100499274848641787620974899906739811050545622576144641040433233509131
private def baseX : ℕ := 4941080404678591358155984510734583855856905141898324563161529767763982575834616625117483330860285031307848024125486581344485087380674210202980836384894780660929029492914
private def baseY : ℕ := 26741326647610285389105682026241312005452098683438503893556111496007277913948159826255789840900233756796580358014442982540254446724286081005323331562546211023680159269794
private def discrInverse : ℕ := 30621455622184123115220052230097438545648142617377520625003919105967229444849776232264824340529600323928240787002119650732560597107929263572121153219891772740591381535875
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 563 none = some none
  calc
    _ = run 371 (state 12995160194741844355274639099632631259869987934388028399766664048172574260965396261094787653436220526694606648711738444816169892244207636188769813359126460524423894723608 20159655105011088792132142746872267945799765727454040464485945212831945474918756169980943553181297454267963931872282120439247116140514236351018139168236553164092779393120 6578256838675447489816978337823962313351481170116715971931326742882493473543650116087433959528918578783042518198083448554771781378907136348031867439409726774880264157288) :=
      FastJacobian.slice_step (low := 371) (len := 192) (by decide +kernel)
    _ = run 179 (state 8871402473912296191946498159507299847277470872921558946013344904931775607855422890099595491514025489827753422111759538379513931222351769524832125454159672256424187021503 29483206947433110802119863395704158731875018430191975012564732126205555707905541915551366044348738755186115680948137877648248487271589980184065010661375670442054836003442 18550474676757953179723657520800800286807891602284607924927680589397451641425435799200423035659749339145792592730273441924827222793696660984663163243393122711007162549860) :=
      FastJacobian.slice_step (low := 179) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 179) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve45.prime checked

end Index87Curve44


namespace Index87Curve43
private def modulus : ℕ := 74633075240644524791462480560701541541423122660249459302976166861680306210393319486440137435890781979159647892864586073816305216480989636603829466770724254810807187769406526755184517
private def coeffA : ℕ := 0
private def coeffB : ℕ := 44031354616778216325336701710200039476591318574866127631342978606944068379581356078808715884657988796920366403922358651764262891056719730811641307922203548896514375827343008389430694
private def scalar : ℕ := 39100292730957309992815618291601046062229552356698275592354233521347745482003829091565412271723940902006975374376936851252614765954060015493055227394643700302611146560579
private def baseX : ℕ := 8730651496962285644950648620139918153753732726097706521429280276485134761137182243250449701193710816008103831699368634055612274780758881456076414093004869309487153810036306395236236
private def baseY : ℕ := 58703368476118285873451123675088016319272339603873480820028863589525176991550483476398727251022062183750555120027527438011306250101056444252570112081466688788567027830145492941062896
private def discrInverse : ℕ := 19349315803130061982971754219441140399628216985990600560030858075250449758250119866854850446342054587189538342594522315433856907976552868749140972866484066062061122755031321751344134
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 564 none = some none
  calc
    _ = run 372 (state 45541761998761367095309133348091165261059006449636532850718950262478953772459166663612476220304767467855466624168594470335705285318747425709231902314896013645131324090019509246168555 43827040487888132351784080543395843509202565427017320057383536307048441506638491792394049925058462766004884459499674406299849955663325247312653772770860414585172003650441347566433668 32605389411833250484804569350453067708673015545772281131642762613471202813141447904408260274935253923289723840820089808659198670323485443870380898625071647063311684646194660049946871) :=
      FastJacobian.slice_step (low := 372) (len := 192) (by decide +kernel)
    _ = run 180 (state 17848999767643908437499871195243641272786184114959457867585922645063752336183493168103846580229252863674158423346423801749923631199984600086345534228592860865840847073162824904809290 17728051616059743522822059583984186710697968804746442775664576369945065890934137361883857981791262008459118346463863568203711939708207153323232454488365297246167806290112487606067844 61001552527429825824719832613977408446727355951803715602528116269450082440850785920310199313422625251407295038216886966567362668805040611462609924451548035309765695174893033914363547) :=
      FastJacobian.slice_step (low := 180) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 180) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve44.prime checked

end Index87Curve43


namespace Index87Curve42
private def modulus : ℕ := 3024729273352841300748391412164112075590796315174590086631018090570179450094820452146445890005157508924856172133746770335811265643304528397990750169401234867838510883621657714099211944873
private def coeffA : ℕ := 1617205114271580549380549933881680404859234381382370079667464801314688538633542701848604542598547719201368002592417486590456835113885224184095513089694371152577957351600199901930044850353
private def coeffB : ℕ := 2157635583418258087700878150638269750505103378721872022678501007221782654782460793696000665776619067031456678204121911479944024784602860723091006698243032879238606571226613504289110614893
private def scalar : ℕ := 74633075240644524791462480560701541541423122660249459302976166861680306210393319486440137435890781979159647892864586073816305216480989636603829466770724254810807187769406526755184517
private def baseX : ℕ := 690008129017085037309174490873300976091360699773442623619188291655891829512622208072803007723523121311307099041265184158660601730510590536179511658812851812511410427843724773789897086138
private def baseY : ℕ := 2240513509542875813022517758813351165061741527589999156894757804531663169258009605691902642078201935653665328291313569386451443006946832306739513116120099340097394566018320446014344541553
private def discrInverse : ℕ := 838432358015573182536702865394353123172582828676065895416977248005946144438267832970684560871025734416842882177280797277843995545094160377185709812043944301643430541904289723212433883970
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 605 none = some none
  calc
    _ = run 413 (state 1052984883802227998287526756761584308687052667235330604136416113599984391774911689713331347210910460459348574899675969753583185452389272931226815226559942756196774011525472453381886313389 1233812851833202864672951507330382787980353009207165249532571525328464233038655985562249610824071128584707411702986156334643685431499928826314468367591962418706360946972783622222216798573 415565678360408838860461733757483355228999503001519369204578783301833389764228368245084841689911174096706826608745731502121129743124703185206902409159458353649504494892453889112228316907) :=
      FastJacobian.slice_step (low := 413) (len := 192) (by decide +kernel)
    _ = run 221 (state 788353763593368064150092959281152998519055677299759526563263881301168770287438767810139626073088830128413598308605488357856811319840156160542930214329697252849684746949976825095482593035 2525385989988235627830582185283733800182346752633455049104887605681099290033861775807110200812559445465166066819534886447214803816090924586754647682664320430532623119909842757255939045500 1677609074494363745649116620702735148286532989599939495838394354574704950461619886530282600215390615399315328329901653172302446723292550647986317892030337387030384569654105661987175236974) :=
      FastJacobian.slice_step (low := 221) (len := 192) (by decide +kernel)
    _ = run 29 (state 1217741876489564674800372790684113009612213516785064076340315766336184103134466910192808317606789978943148401084950877778293908684909260918931637118782577795142305902509516833785453193873 1174837474787677328831709648815501614313102244798373342701410401901929784831569655655611969060237870204532165272696774919749742328743638936174121261899693741125499827463846642715378683734 1686172809659812054454890247341124137494929999862361648208388758315894884130423671055034181062902188740024730113955528008103012951471181414821796736911611124941617525487939291616428052174) :=
      FastJacobian.slice_step (low := 29) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 29) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve43.prime checked

end Index87Curve42


namespace Index87Curve41
private def modulus : ℕ := 4810009182905342116006512978582911617742600842687458044283070636131235326565386137975938354771123383361795400858826034195864188131336307238727038370305216054865833412584426770018832940403792119
private def coeffA : ℕ := 3755700183302594829712553636387382796468578195186398192466451147187435221299065388346694767212929571988838920394779036256190582585072922144620130228747555585499828665959566075732805055113791616
private def coeffB : ℕ := 3957626540122673284957391330434704143754408492900484031273343673101559351635977718883588649265367034102488329012055416172048406877203556230728075299969736342649194102689926022343043355874827488
private def scalar : ℕ := 3024729273352841300748391412164112075590796315174590086631018090570179450094820452146445890005157508924856172133746770335811265643304528397990750169401234867838510883621657714099211944873
private def baseX : ℕ := 2553521044800965235979797440830341699536998425671403955781081709861232463899505952618446907170595164715810328027814648525648681764249975701777302769897111423264212296885812549355236451781509421
private def baseY : ℕ := 4454281569595431613891323465847429147266221336707663373413586326733268252966126381483385380932893475894613539466153858000577039198407696673838049069638661509609439410317665428307806836445651294
private def discrInverse : ℕ := 968548944569183365955086268108668377666803765869894865901770927146654941239198846201045220938933156195950614659316122401835127282162435405826871119488120992135500917942620362335579278465646015
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 620 none = some none
  calc
    _ = run 428 (state 2850553097016917436768740063024253252617409399836106283605842514796260044848115572438034872873846906724360384680786637595665430076673400313699837508555479258561315406356049945673041396351795630 4000750679017884940062015365246772241104536215068626081079666289710778118296234856769029701952748844863310698382635133698507760503042635067117053253752518511220576591466217687096235522285490776 2478595315298059032624726069467115327543605592164223692357011079490391771307261214319483381831017074076348735588787965788224610711462268663129641309396656974727375171697924354031396508690696902) :=
      FastJacobian.slice_step (low := 428) (len := 192) (by decide +kernel)
    _ = run 236 (state 954522367690050738400434731607689196627212985812202765987444523899588370745325838930824969725597553147588186845904380320326416828032548861149757580980482476286591182410115270496988199505199186 1011774253836468934382874436605010837079811319156599429593494482123941932361726644867500951025257208190059065470300523461665339792615592879803097619448837590771333559758961635023451721073043744 611825576528513365600760635843364326074261374076522557835993527237316842324860059898423419656391534233670624341721242404027316561568546893520854711571958868212285876824129484832736642793838226) :=
      FastJacobian.slice_step (low := 236) (len := 192) (by decide +kernel)
    _ = run 44 (state 2528288203639560288417718936816749521103525625356685436815167785305884343031072554579896486297195103909818865216784864861738661869547704373121419528118658449260857640006761579364045049458128490 2327981136900751819312400014121742536969230986051807620432170717878886032464575320416518647698537642779988553365337442661000044394695661366438311565232775253625824042358503979146505283866553998 3794233768593385508761082806553959254501508033720680274320216828822879986398632769517139466162121076145628692054424983181034011831287746825251808239470451285227590980615454952571970691135383973) :=
      FastJacobian.slice_step (low := 44) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 44) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve42.prime checked

end Index87Curve41


namespace Index87Curve40
private def modulus : ℕ := 3405486501496982218132611188836701425361761396622720295352414010380914611208293385686964355177955397016306353083774446929310249246407678490424376476722064959848046778886363943251730688782604586759
private def coeffA : ℕ := 2668830767948305763034909003984914132808433790278343961981944035801445691719539443068738520432448361215127155541851840182362278397749211090777758288308567538164984226034402769909947390872882918046
private def coeffB : ℕ := 1545454399476715250403459789434513298846838808684615185152862944335431542577081990702135957985321236094144000657067467620799763597666041109175962571017698268003688937103239393478964141468733565624
private def scalar : ℕ := 4810009182905342116006512978582911617742600842687458044283070636131235326565386137975938354771123383361795400858826034195864188131336307238727038370305216054865833412584426770018832940403792119
private def baseX : ℕ := 1294900796610608100870395415218893332594610232003952092875687122168669128070347138982366694272603798336304618739084071240851180671631291812566115285573814162372735580720212345692957315720918211568
private def baseY : ℕ := 1041262932402262912107573012683614544075583249858063382066247917230178332759609658018975666477777854994821444251020496888100272655386392898569494651657499013874570385990177407391792356730961945112
private def discrInverse : ℕ := 2710037794508202153453917204187588871839935992257461325661107250204404348521573821904506351780261046430746014511125091807027194224872935273453851859258586304067589855140832452587682476903029437636
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 641 none = some none
  calc
    _ = run 449 (state 3111767796600013954308953166204734756536409509444270758506788037482492884799138799851875887922222250380118025690967286304991973583705527642225230155825733661958823583217674142485226138452987713478 2909154371907338487996039401778450024379771564094511543973313921878855080561471299731688043275058997090660205109332577145994280761359731117817040435747231854344041801224424517017323057469044782041 1101584415883069783244416007050617111035006147160286790456525931613656340409571714699345410881247058656583264683459111635834493414107561562423563516025761773920494738910936038499636363860462457387) :=
      FastJacobian.slice_step (low := 449) (len := 192) (by decide +kernel)
    _ = run 257 (state 1104141224176599638484042342324555443930977908041910475694633774971945096912246438829504705734541867204475724249469142300915314059322420575716462148597249496782069263666915622967591693088381133150 3338411940570542329781049203282403751473857730573111408845591987195395808792611577419132044891668579336391851836343823284944698433599591391378346696597034140788157141858659320186759575807520346907 721234883771337477976585241616245431863088023050024429600698349049989470126809635680866919454587777599905881021470988638749298076691045797130826774430149617758055837485785035822637992960602325769) :=
      FastJacobian.slice_step (low := 257) (len := 192) (by decide +kernel)
    _ = run 65 (state 1644252251816405478740411445460394290164114263093593028004767676422940080873925901708249417564314017975435773688970771887266597195737157059914148467445166212133947943272054230963638170728037067878 3031945915771356749265533472415681234149935128719376644151628168449797233337665969143063351227352455466008831403817987940480426448595486052056827943458283686512992637809601281885068950174254047645 1969115481647280303577535048316031958910868712839901952326917231403800468969465868011843118699690175667827289408892468594588515911718369595228735283773461162941878665835069579599766140677023360428) :=
      FastJacobian.slice_step (low := 65) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 65) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve41.prime checked

end Index87Curve40


namespace Index87Curve39
private def modulus : ℕ := 30531409055574483002175168915337820654179895793064075004420423119694626237827773980009097064373879020540270906423429668394538902565026906315176231642548860059290777265240353785154877211980106529439238871
private def coeffA : ℕ := 0
private def coeffB : ℕ := 22103788111844951281096866652392836314215088101696142326398882656266847525941984242670842670054933556428359316393202965445271458788842734450417439966976374288720729857264472311916204164833289270653877889
private def scalar : ℕ := 3405486501496982218132611188836701425361761396622720295352414010380914611208293385686964355177955397016306353083774446929310249246407678490424376476722064959848046778886363943251730688782604586759
private def baseX : ℕ := 16507159003213920292424814111195524142031760788526935707605016535180855516411663471295703296686199160205377353371413495505307880894865303912504305837257633209598311517267191915868243768155299135386839281
private def baseY : ℕ := 16436231582681233305510095877085325688416040810213995221385588037658485530735000425215611473373246016510125907626484608271208110303954868822638360107967199086306666985429220169306182112360935806524505410
private def discrInverse : ℕ := 14433078539281569137350774428137768548099758092336293443444518414338945904426173217593464722494635913991633720948205922883807442852733781069155614524329948416500491573704354325211415184404484023591258606
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 650 none = some none
  calc
    _ = run 458 (state 10170199293180523918258008120845628955327156175600330945317402725367428657351001427363402871647143395361756318936193521331905059694612785242300879674394198928497637124159976143885203831129952296197132828 9843885378318464508622343989021255875120286224902187355983196672794922965183542693791114935407037204780357838308128563968149044057439166967938375726566380394297528841816152537646831851186115231605650711 2063101793996391512524509927932228890172989346309153793601213693814605989584716139333735383412477574698705609350885820335174481398753667908530601911980130854011562091581248519745970488796810215753339510) :=
      FastJacobian.slice_step (low := 458) (len := 192) (by decide +kernel)
    _ = run 266 (state 1301779135736046603388697953185737427291439813223304501404430214149602960673008907010492211132487912658642680728957331360751895815934515161748704805095504029737884072427969890412296234288016807069372416 24003299947546405865795987132059619409688263602098069819449683847764737719198091832578447586850914583225983238136254191437672267432301707806235135205839807094329873813675117089490921094505108171529104129 6141502565511021771909404205050758913617530515481476707545004598273102290575120449542724575035939957595423016078478439665234734218953502355217800894774916558065892648259870704754463245579066441682188720) :=
      FastJacobian.slice_step (low := 266) (len := 192) (by decide +kernel)
    _ = run 74 (state 7096492649661856111332617499457765900332063570282672646741550524239734695951073304139266826077027226500637619688669612164502862428870885616478814293097390323629000102683469198600383545096400575087566721 19482383693087134705598541892949165317874828728725950226235115326924517436364169851010724319394316617537364655796405204314810707470535356796382920416223920173694897200717244677174819267849687044653763428 8912129296073672055990906391990164585501605881321894947820062976177826470142614140610294286439017301136176106924314600028240271337233129552346925622310937061387967817226629934386634524306140209499390557) :=
      FastJacobian.slice_step (low := 74) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 74) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve40.prime checked

end Index87Curve39


namespace Index87Curve38
private def modulus : ℕ := 8509427245130370335502593626969646451205409301882676803734793766682691736436842869149401508242591253020548381096732772983421172147999895585482101798924904343066175294741018198984220158716942330496156498811161693
private def coeffA : ℕ := 8291825956119274857819819480078968529224838594538519611539749473219652458218639611388052590602691459078812589912676550300729480666211370992791108673306394354793593591526715930195199696048601375802563485313077896
private def coeffB : ℕ := 7741861014964233719196318892401285376417239385244285292153884286020695116052878776898557460360875424178346100668846323446303819414442138087528548690002908187790040709498594734325031759161099534935905526739433617
private def scalar : ℕ := 30531409055574483002175168915337820654179895793064075004420423119694626237827773980009097064373879020540270906423429668394538902565026906315176231642548860059290777265240353785154877211980106529439238871
private def baseX : ℕ := 2071712544586703761094208384403887606752109977869290409292002394324351766425159946292701241511462920994259554282404064006475339025884212821572759751579360632794967949251834248605228449273873566580209099043698303
private def baseY : ℕ := 8111552466545769665343447878605449925737854782437337089215735233242352890941333072935707634886314590310050634930558791143352626574901643132996843430965269887231474854894259391142697228179344048962363361229634748
private def discrInverse : ℕ := 986160937502396158331602782478575130827676363487881333686922560435300977554392525870869702769931036208612410949888945565819781439761954215734704521043937845418927484644217327134981739786128791044226458937861786
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 673 none = some none
  calc
    _ = run 481 (state 3249733190373500177861292787210378533073236144722832320914578423512087428765639866398579060054900857418922993885998291655816213408661670252207629525318082724016981219667297976505140556858859711008486875269624192 7048870999285591554803515099632172078091362433998183657023149439649832196425976388702442872407487933117379744139020691541596981523514167261603222150922608997462906240381744785467877250114030934893118366095523847 5615146280595128424345336960142613524058706559274351430826932871379906151456213427173389756505200000403660834854992832033971086322341651486992451578069978821764595529372759906324270468459222494711378137547037387) :=
      FastJacobian.slice_step (low := 481) (len := 192) (by decide +kernel)
    _ = run 289 (state 598132318652649261669320558893093184652787224871775570278260159670381595021691160553429081697301168319410282462010541374516768490290634812342399005591236846179939962364066356207208499119047754088181683823445143 1814160930850908619192590256047863315371029301092760321997920555514827734348521588826615910783224207298437760419331971070723165445437482878404675234014223412250807881386081375477601121363206169231988410342022113 6057943579112436463452875538840552826945956777189866973707084784571930353636236713230428414449041260479207662325621366040608120353928961846807019730945291679970695943974294051050244556452614428439300048149546449) :=
      FastJacobian.slice_step (low := 289) (len := 192) (by decide +kernel)
    _ = run 97 (state 6062126776560500704487432812453311037236964351247611481806795501966666460918149642844108172573895912597045415671235398997814575238663015422480769488133165134766569615188683988143557516719063912902846878293310500 8424900120019064048803394611166215131865028831772531087363666771704833924946356788092937163204880335644921932906740600286108281356726491730477261937010270342271487674419837629898482073166694934642620806657191963 4168462158143005413902247848735646940336728478686447473593333616302959227143905133753927467064712050680035195031352814715031456999419185466482078285674670166722724537371315860342964132721526526822474999687544298) :=
      FastJacobian.slice_step (low := 97) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 97) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve39.prime checked

end Index87Curve38


namespace Index87Curve37
private def modulus : ℕ := 4747971649494832375009526720268636925589909843886853708971923675782227264480950619207760619447190210533996224356041784394622510633293388133194668725159189265778201819791346531279398677804073379370518727959426132665257065209
private def coeffA : ℕ := 1446032683010242953896080618798635336333472133738641745269696928995868113220206238349115299410740423730366095521232137164501382293354896506527972071634048137248534846363153618901940435955340523024746573759614287030857305407
private def coeffB : ℕ := 0
private def scalar : ℕ := 8509427245130370335502593626969646451205409301882676803734793766682691736436842869149401508242591253020548381096732772983421172147999895585482101798924904343066175294741018198984220158716942330496156498811161693
private def baseX : ℕ := 4389042403955551793740341157396743633164252153591347022958211078547076054078676321401977685146743982342956259917214105246525950361139530440659379793225915974547606676474272547640774966004192605499929978137685000709220104211
private def baseY : ℕ := 1275220240301825450244387237984459960079044587279085704058715351008936510954890395724025609800332668206851211011237763611659964171596662433906974953133589297762771639459397020365978746838725187178010472670995165341721132832
private def discrInverse : ℕ := 1548501083126268832226401834766818065480845494406373863560405151194523844425289214389218979714482658566090579969318480389780973231662071159930660199198309350756684166538625037545334778439853475598816325429760104924028592654
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 701 none = some none
  calc
    _ = run 509 (state 2134997359767843463992372774978318524499192670896510598041814928039049613816195055341924420189310900587359077511844216997011184197435786243785595971453458350391715497488918292300445009947952572932380639484498907453705733629 4347720220582486725729286803144558087909251686516964824748801320409163225728701491278321195640951560047126942803159712090269551576988728634856862713523493889786506075659493684002203940106144252350156315854333558379412461535 574995063049727291209148505075316721046484733901565538429050469927740890146540401704160000521656303973932317453017510919547796756700683793792697241673400984962831401829608878412696684794122571690534828267830140019706872518) :=
      FastJacobian.slice_step (low := 509) (len := 192) (by decide +kernel)
    _ = run 317 (state 2781355966254140715601996632460422253920636722242017249156752987200761302447915242350479193866665138373453748236739678141255024819478925121736899386925505467234472771806198552719723460648333663919780106767794780950484681113 2255655444509602232847485924069538421016845387520826877865505885811806672470998779082142251913913856470849786023746715814270681051567850287666793095055975335687071283487362775827065506949949213753336759738453211493202339495 366559528148785935761839720484750410460145965704268961645755860233407884432732406102556282503622827481832231132490823711154226876465235433197054671888030833880934262554250919099785256828183877677948184959075025213602105161) :=
      FastJacobian.slice_step (low := 317) (len := 192) (by decide +kernel)
    _ = run 125 (state 4205340621315515525134106289228460769066562218678155461621456846760582502621246130086246148950617987883544210136246483578633324581329812230706456491760128512164910638219939077937580080485501775746032597340276300431897524155 1276866397998553188963624124977221695306840236686748068377972855217512663813962519263629880347943911358044650889864748446947889555297867507422779853150606117590397882942885217535487350201179720317116468605076463279356822349 4492511605301111075703131194291229570873608041657367475549438344914692857845448342439606203489450387159999807920438715319077519470303866119947318688689054839179809298638086160621117405123352729930418737718617390574677075232) :=
      FastJacobian.slice_step (low := 125) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 125) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve38.prime checked

end Index87Curve37


namespace Index87Curve36
private def modulus : ℕ := 12694499864161549486426971287127205951568123072485276382359545230381316005770254280155974919876130155818008617181572607008126912979093206795566881530155625264765559945175030717861222729267822129615230331871984389612637104224140539
private def coeffA : ℕ := 12694499864161549486426971287127205951568123072485276382359545230381316005770254280155974919876130155818008617181572607008126912979093206795566881530155625264765559945175030717861222729267822129615230331871919387900655047128972539
private def coeffB : ℕ := 6378745995050415640528904257536000
private def scalar : ℕ := 4747971649494832375009526720268636925589909843886853708971923675782227264480950619207760619447190210533996224356041784394622510633293388133194668725159189265778201819791346531279398677804073379370518727959426132665257065209
private def baseX : ℕ := 7253004154402840429546262687180224876789759812763908478071003187951813659522714980790570856332917651779526006106283481100180227950775016926037695923449298922301574010218938082829865060103900268553094721214831472311574948724084804
private def baseY : ℕ := 11464591008749840279215170082432113582569436190517782460049125820829599698698681806120474955448364397840251514005885736968395377688474291402266091668235271777273480282826231272527412173196105238498922002013184516943706778857328592
private def discrInverse : ℕ := 11794337418432207867716810479967033259177396878869764404022908435518558070083755585387557649820702976918211648218052598026300557345969566569962861998966600847385579186420818314303612685020527074568063976511741007613688111191285247
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 740 none = some none
  calc
    _ = run 548 (state 9542934727485708987544144046955439015373474772385166249626357264327124765175742561426816414871994328654634692087464111657920480434855858296130709727946608187284920798673026974110606299026116225904045788057950016833268404014843529 8595699134514161794398733382820671794458471862400807366700691343986009443171077570477982750285357330054774543191857994342159867544642533145121984416648897439837606648226910192533407824445232886526809344894610949438361009368507182 557742745806760832042934352220046848571884031455831052972997184854696501912082002482217710928755611636155362879808115307440564145946403257623153541610659536240225224344812565231098318866492430518018746924432472317262293102433408) :=
      FastJacobian.slice_step (low := 548) (len := 192) (by decide +kernel)
    _ = run 356 (state 8409058593816215925591262841849075151567813983281682381702443363801716661332803032404488982161918165189581945045648547265975159993690902271405911680628970854826818641085726820207072769068504166530584244624041076911814003462876184 8872018131269092433236314483534750628747701520897379149588343356786342823011033298345475080461504864437851955989438915680958225534040051202453465784964520141663396735479585531062798130717677697491971150394962252812130214371648691 11630510323288073713850009333066264664979682831103671609126184802310440133023537901162472374315936485444684308979165768061053523886518038116080828707096393113304499310712092281051342035498131740329816651094457447758098005316200260) :=
      FastJacobian.slice_step (low := 356) (len := 192) (by decide +kernel)
    _ = run 164 (state 7048613180723337976394646742167979668586293434944743110298921957310415696937292978139775477463198031310005204134711383720284532620891209117303767290564158589620454275432388000206591297436828814101053427333340998307072335356743949 12084212194566907647489970227376029707241095190426508905937534224511188269299813223133741830948743178814802078975517345200935940434242180244912428729119889906030978532233826658095152880458817090612677897000567376679298736935150823 3050707745178653434068881836494254813166500051290663121086145955555444526961380380839885749848498529757800471574758410399261215642263595836164706774202973128631163698977090716328579831400178319198041182766087041429884023329906356) :=
      FastJacobian.slice_step (low := 164) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 164) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve37.prime checked

end Index87Curve36


namespace Index87Curve35
private def modulus : ℕ := 53012231432738630655319032095043212053748481950698514172733460882072375640096581873931351265402719530696003985350246775874660131332128220870828526717941664904539747706294516224735368177669758705096721870376706535143807712888112803249
private def coeffA : ℕ := 40500037448448080799202444792146964115507650578353614600771846422979767093392998680878739470295274948510188576735048763730829081283789422292880316355329148273430302885186205985628508178218927664939066648345913756101595570820170214157
private def coeffB : ℕ := 52893210635661856452565509787974642321026740595651097646655691644868341414644130477265741785864354511733620103374322133453926890687960831023936383776347527185050526015534869808321270645263801603479307843247251010206053702879539395619
private def scalar : ℕ := 12694499864161549486426971287127205951568123072485276382359545230381316005770254280155974919876130155818008617181572607008126912979093206795566881530155625264765559945175030717861222729267822129615230331871984389612637104224140539
private def baseX : ℕ := 8222204130555913322489444374906722721303039811956748330103276497999673003769159040410318237406342086406681272507209756224605292550436047047762706255535242388026208340818616520778020461201124041845561138605642665289953097130967002962
private def baseY : ℕ := 6625068683969575629073370806330121982662569467885476368323749784553570195814934032694073828906471334314312027409528932242257215563712151200790714617591313753123886741874301784427912038239318915487908527569176381756553551109357462941
private def discrInverse : ℕ := 21394945049550413041457429768195742503057256566351007185015983777844079607495852645163653163814705343925947695666915619282542529219476153078060144698155632245733717366528292546486231766319923418638107382700489649145691289659582182175
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 762 none = some none
  calc
    _ = run 570 (state 2556668989929606782325842009592985591246431136298196546946699146926781515381687452133864600204248695236565599873620048102694154579838406457324980423052547315228434267265255222194903636117238144487379864784059360497877216747901250839 41904978642045229183121034650241210167302063918699053103139622605400749573067333520688189936535708418273315110674238924870396459911096095717627102038713567454673743598319899801712620014234493501468325147457361860528762636251353081272 14270550221147722929384493303920867174603417354383062407738030649511186960230186612302474365478109450201014465459210820842541128202632333328794706719621947051875237349046757203667316378638924256042014561441605852432378418269504610574) :=
      FastJacobian.slice_step (low := 570) (len := 192) (by decide +kernel)
    _ = run 378 (state 1596656527626107165088874525226254316071883309043972465884206652946906699850972577030574047138395683664054761800852802085132833558489081491141962763356812929978061848677433694311486015592509189721939180502791976376014220647226469596 4043726586526515836420325705035583833807185431047068209855622785106386531015563927083896118096171634058278471977407348043301638724538023139385638338716834017938468394367955920401315945261700930988966891152012565324628629509352817509 51049698073865335991331975147283884607120053306127737972558302541326979525514468626536615800180762589649540716170906092299586498060908429214198718024104053268757749978836375344222630555008672287752246435000956898525410295639977239542) :=
      FastJacobian.slice_step (low := 378) (len := 192) (by decide +kernel)
    _ = run 186 (state 31312941577386980267129133634205858314338186621663490053853785911385151687642492564186873217016655741761856269295268675012995358751945332123861975354315480003771391547026772252696477129656947300305892656448000222832789108059310954618 14365894526451158122501158861735956245127678149181594644692089525141068460615424463917496462922920398315813163426592350226727029649289060468602310910418809952278022616232521662325969808534640144919134945349944063931848236034619337438 34728705450257347444344581528680393187999877045349325884788752916832128905452648147211336247002488836611910677170808181721329857830677490881855576389838013814684169515974233564159292876734643151687797477856619894683750990346417157760) :=
      FastJacobian.slice_step (low := 186) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 186) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve36.prime checked

end Index87Curve35


namespace Index87Curve34
private def modulus : ℕ := 2491211213431087053793699019906858970091489937096648374311247709915750638587648285523118340404247155286731612724122095776323389656420800598774903385081847528468919618191247502620251199110297596856539362498700493092165295074623483168438034151
private def coeffA : ℕ := 1510310195491876693604123754955441313412949400223194938974727124042593900259377900506490696538667646290059087656129452073424076789267620889507825438002436594467277644902350663671779801833092819860549740505176245210922395182142340977156023740
private def coeffB : ℕ := 1445115536298107452608577875580071280914997997248629560145654283532143804116799560844569115020008271613051532169604684443586649337263112474177409734520550671911167577731265780157749027490474365788505721341726914714299184114224983046380156396
private def scalar : ℕ := 53012231432738630655319032095043212053748481950698514172733460882072375640096581873931351265402719530696003985350246775874660131332128220870828526717941664904539747706294516224735368177669758705096721870376706535143807712888112803249
private def baseX : ℕ := 1207019655586440071904335941259624629679240260114145586006979728901821869400585311398887233973607994994469155012315204774042098777701839924358903779639935421954649375117401421025481663891611433758896132060826365967505494184355554432208072247
private def baseY : ℕ := 249558962443419263966360679371360837020549347407680896656700540154221345830928260904004435651325970299456831402468332549585631309022942450376854900331564398072076196413853342649108775942598715368681611856368534555559948852347866601091189784
private def discrInverse : ℕ := 1125233907517885664238870600602756810009150053675434890389860937991370777622430091550735901703297676392631394179122815603404980546387610193532356218393146187537178862265826916773568965783695187989552267901916968182508598548352367380655989878
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 774 none = some none
  calc
    _ = run 582 (state 104921786120220358246830676399569966256586997908669598806592357165534449779601179773444881904335375500558107950304385822986014334950185919737626717142938069920160428660224511427702704045781794855870625090734131155488849502067553017022067938 1083454492374997600093214793448419695462085784568448885401467231347016296372244551967980533491587064809474932245396094662021344430920192802009001433072590665906546737254545091998881497231762323517212920890114568777956352546450448230366401299 1380748744693152034323022745353520022827744413843256929779649132492444814423084484850662791626811459970072237012791413805057088576042245693739068025171766309610330400704701390995895009146186159379640674428263826928014612265167468076281108243) :=
      FastJacobian.slice_step (low := 582) (len := 192) (by decide +kernel)
    _ = run 390 (state 1017004319084482804036171630021142224398086389711011742044960982381219606597041924424255950982559305824654904623481815908464883323208698106075482243536964537451861637900762107179798225457337218385390188659634417707008758092835122390897704239 416025577041536852143137385221566505892706256401962957174393447657658481986954962817915321090962993765190269097272557892674452756306144342607978407772041469917207101563395498504003212022317983507660035819250863021131720955991413606797303600 1106286469024940964442729130435626576231525416761625425628914544399255643205128024794486690483046885486341918977967942891000513243923937093498895902869204477236475187046229332050940423252558931603137782704635125072835518098608244733234571258) :=
      FastJacobian.slice_step (low := 390) (len := 192) (by decide +kernel)
    _ = run 198 (state 58309366657111822312379905658774923376984741435098257991623108844337004626151406456745501887977125986654643692577066120859640948228773461169644167430986032127175841226353575450469940868267196032273697275215000940839348398728368056277386458 1606249786573582525550994896380212533131346860284561799336261660066332982070483445480171037486698295136393953334424458654562976930617550213691108596657758236719985823816202858363627707089723565343741876040671443852635332053011917994273944449 2004010958991223574743749831795331821645395487974143179109136300512714482085833354840376642697067277764712891617222562684638767615920223130648481266137161597590701531340010350198783022767561607696683156130548772119582745288455615216915800938) :=
      FastJacobian.slice_step (low := 198) (len := 192) (by decide +kernel)
    _ = run 6 (state 1989115066617516345520611241378742278365738204423623548411485392620860236213540326073548158915349313110082091204762723550965218202772290517784603955885252330163027920715668981390228512189707828332216228060312483758449436740281092888568787289 2189933100890192673534987200006817747407002138965892354245445880745646128668630274995304971813694747747193448438872056826178401437431889931383056224883110525168796798147801187367671003769455427937148694161837848921753074595136184969802046512 1782495051524165141788601412562748187541498177088224558476998417365912747905175280133722490813106798125996832437088436614748296263405508637447334056074243749597732781545329578451616392765248212688454564576577636114216438779860660151706697800) :=
      FastJacobian.slice_step (low := 6) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 6) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve35.prime checked

end Index87Curve34


namespace Index87Curve33
private def modulus : ℕ := 9964844853724348215174796079627435880365959748386593497244990839663002554350593142092473361616988621146926450896488383110309672178546922926012723869161761646708104257495360324437514319019958556845632309475985456940093224446078311781284707087
private def coeffA : ℕ := 7971271384735970409822240351046551335472710671315497181409110015302965687532684418900328560087293840037834650996683159360751412925682737555568250059126111131973939258479178231181721200660165538419006940819284478180615831231981232966500999816
private def coeffB : ℕ := 7539235460312602158269259476806948950656314798030415868306397535823289035999983215719115911596628628993526606758263205802983559518472137876133082931924822474267364013887649292368333001725267795509010740423141909889637271522053185634408020396
private def scalar : ℕ := 2491211213431087053793699019906858970091489937096648374311247709915750638587648285523118340404247155286731612724122095776323389656420800598774903385081847528468919618191247502620251199110297596856539362498700493092165295074623483168438034151
private def baseX : ℕ := 146461315165121659918025889684344815842063963846238114188465101218696871437342992447273569922339632100655162734802451462887248066565506439188009133046431258264171362099428448302157525730511943009323472083739084518355037925234817327959971649
private def baseY : ℕ := 4963606549207418428795896740824583360597787990496681280023127596419957396919155629433516319451485669881149958776047314133998857649232255117747241205661031299434506860988879484231902823448553644325933594731980372620144726826055793995642858038
private def discrInverse : ℕ := 3224557191593724900410015393245570769276604372660107657515985454265101964140304215445428289823909812545460868915986798785216628896833452467332300885974737985407012551164923023073668468416635911155467323577802751758623778446480737603206622905
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 799 none = some none
  calc
    _ = run 607 (state 678414137435444777385460402608817723451955898752957360069682005488296209652071905829308750065223775195047996887403298944112692453930471398201129164202174564562359975839490346183654579366306636287499773831988891587961016878415418248407576810 163729516154223376245709689716421557879869501415503741269392013849985548529076712677328630409530137973333698562940473844769684142298879627793696353485815834453481788925156496222101957260726053485325501345039827544464656624402104050111497126 8291670260869569346450938326048798793878201802881003390542382972931635596324642672330453078181408929216224582839793711047908003341417309326008536104870546555848289739660030790665878827117679186897141430231425582398796071431830474203156913163) :=
      FastJacobian.slice_step (low := 607) (len := 192) (by decide +kernel)
    _ = run 415 (state 411629023562178713300370188650084826545916444403569419987885480144893238473156808621574937650324433905945315425948397013259725477268627893146229894012492527958576810997111280757204813085590648429276391976317927228994126496212731954990299343 4172651784913455892751883486608853653452212269569444321980157338792289489416062101856478999403321464602959455640024413422589201004447832707914470504104318824702429005468191794768877588697705265889296707218814489895352791263997551231582712869 5835253204980444299946763259628239532646950029470516658035615256448327127571485467621802275467330638363519411034616969628171077363603878958601844383894768798819920553692157818978893223451333931154523499280275496528466178993467705008780663002) :=
      FastJacobian.slice_step (low := 415) (len := 192) (by decide +kernel)
    _ = run 223 (state 3601648082408575828468602543730632527106482087765380701242136986732694073443050177900922370659934335823992310746647607161234623211362197925356715915681945702192703412373839615822825631282083250236377345571001292803540847100485222317098064219 5151826387955494295883296002862117132917941997565254704815848884351734967947631191574485304244270118448734923171297193291077275855904144377606274446618658125196582149792464984665599934573501512123186069237375105903611664399496824878742352966 5486488119078039759920634795139074760185834417926725455977526416169675952691524584391430414825632164434069743735845666855393236350566287676977039268909658648026757938038229090888706585545769007604925301202381634559289355619405265361932236471) :=
      FastJacobian.slice_step (low := 223) (len := 192) (by decide +kernel)
    _ = run 31 (state 899160100394591721616764258348948307772012653317695448197317356693155047469107938661076595770666830613737533317819417256144204493203009319580065335755072550751070872157196202095133514122893540100035129287133728599039387168899741996343494157 9585735570808986335898146653435209725332384695058797859970134289806261100935706923056769831455835341891015269373158462986987922519715712318329552887236962798029140355148969226476925929012803796407273148881562045614317758874185504990333147161 8529809581206956201086792182758571486756526480950798172586289070275994978695934844969451746396234412091269444906120220766667438856870616941445831215559781781452319967195490839333553676029188003690976097572491143834536985229027352909610831593) :=
      FastJacobian.slice_step (low := 31) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 31) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve34.prime checked

end Index87Curve33


namespace Index87Curve32
private def modulus : ℕ := 119346645372348481812582148735494433105061914105826581942415505572539416385039111467251828342808967102252752492841848115141169995479714937950973712151716564331088457717579425017446318960350541529904582643111283179117080423746271369344356061446021362897
private def coeffA : ℕ := 91197163686157222902267311922482666251581023525931904343781551258843092179238301038588214924310815601094824382195335456989082657402970240014219030486366196269743589451602903265232642540463525318178259650117611018903820563459884019037160313213798777272
private def coeffB : ℕ := 55116444601235125341362516305686573031125002115734374078908420322763231492286014913013806991417568060117321435819616819477178121442648070679396482154406713069929446281514011656433013618999127363429824748044125170029716918950518854038209696993841600616
private def scalar : ℕ := 9964844853724348215174796079627435880365959748386593497244990839663002554350593142092473361616988621146926450896488383110309672178546922926012723869161761646708104257495360324437514319019958556845632309475985456940093224446078311781284707087
private def baseX : ℕ := 24064548364041545564704790641881499745704144336542502576219687095951325929218040961221431194624612761416437410131505648544487401918753966475676868180643919948752415488061801131292033664037653398248767925803019108185805560174633033744974781094141888315
private def baseY : ℕ := 80002833583997659723482244511716835647772129887775058538733308251982380642565029078316631543511325056057742772556511969183426616697410654174572788356122528722235925743248619814826180504630966774233579995946302399456154637179193200427962605052567873834
private def discrInverse : ℕ := 30084182922434162761256080787617134814303484790711295440132739770676692172823262632279013909642126360744585917101549137209380116231150121881248115827877647328628816570092235987692572071077379442249543932477955188307998422395878656109336799759427589846
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 801 none = some none
  calc
    _ = run 609 (state 98063395668434138963813004843413968969117791994770354696276896787668160872583905313471765482152098982569015130046764547014597470541213358857860192653239157991662517814085255591788498934029483018436855036480226246237169242009075758854477948729755416549 1924629292253538182841592535697385921713709665764223041706805494678495215251932073988542050260739788445045328290752181566350575474134180115773455237349509858174915254820506589703624001245612863244196700834784771946066759876422745096046288628622873067 50502455975397845811208038967626115756204574180026238361356200242271096857800704554612406298707241066462384745472245045574706438218879720496724322024792589275332800217737471611061583124871741170680696455023820736142781836083360688487522026684904693884) :=
      FastJacobian.slice_step (low := 609) (len := 192) (by decide +kernel)
    _ = run 417 (state 91005043372644082348299939363086151089720548512473664634619201028815417753503722025236028030602627020850977914507730940591123844792827691033858213319554249148119355980996962110257421359582882953550178431848198447674262879901018826765305919576816394894 111093396135264404371079102126285456555900180265699940042356139636034696807101489952951299658886790248211588378004248031687784198858094527647017168083261901660549858309890203347344566224381270704206614320079851198271393773541628359418752866748289800075 18153642966384043985885189083160296752128408181806591474289458527151434394577447100320369517300570458162034742270467090900245221070629688381414771520481984636639636537326350482265247213534107707254446610929592785895258491795187517537936035252588623263) :=
      FastJacobian.slice_step (low := 417) (len := 192) (by decide +kernel)
    _ = run 225 (state 41010011439857070550029050373597694678221673826284390967886766948117239242080940070950906123724539127912170677503257091083894377082719164053738626880360274336310087270382759950805721205424786155623330832630530323416950178352464190942683380682234655206 57409727361825300049529509197361108983776931266774740617421827689287704937725398912494578501432613033466097907784841248531100199098176881051437039574373630655533815114050938457405862305571344061932496422525720272561547606078240079404249054076875206758 31710813335033275514628445168858625647186692503455357188017171945362194943641957535474286034624186142284716361607831513641003210566961138526619740914522256484822416729219952272229293981402120248663029030470439622099697903210609820679248964825300692490) :=
      FastJacobian.slice_step (low := 225) (len := 192) (by decide +kernel)
    _ = run 33 (state 107149830800389483883022273248664736237430645514651431548894956366560057720557843964981168287374620635014669864346027715226482614204663839495425890249808081463010328107495864504700766878891712636078864938140545453602187324568002966844822764034622537883 834457249357310781174788723225215818724036342144289063205791852140617481818541605933610515859908390739375576480633396998119419407518160528259435000350225388152833958610707577099502551488897961379398935186897287317807880358708965436019357878578231391 86302930355295796341977537842481435498408942090516388790376651291810527144402773323247901901304456535011012548635721248444479821220505918229888182206636221604966373225069174166539876691326026665933300032981352071798626649659610895717792846825690666854) :=
      FastJacobian.slice_step (low := 33) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 33) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve33.prime checked

end Index87Curve32


namespace Index87Curve31
private def modulus : ℕ := 17635511439506871476729351426811960978063198413161700394916345038209844168603395436589128636207509609406857785721933901711832078519401764432562091224677916774028488522747833902627385262090177219706292025573654181772137780732112819711562828376048876640226446857219
private def coeffA : ℕ := 0
private def coeffB : ℕ := 3011112456417799765638514517816594550451278649650855524621749049646277541937706436872699008182691295222824482943527588883948419444686328618201572148693893179086162353550834480714976781478106617621218046488342221176267176888075105638826090429056802615915119414801
private def scalar : ℕ := 119346645372348481812582148735494433105061914105826581942415505572539416385039111467251828342808967102252752492841848115141169995479714937950973712151716564331088457717579425017446318960350541529904582643111283179117080423746271369344356061446021362897
private def baseX : ℕ := 12275146724130508756103228417186434116538391909099194195758664520114225115291451752681786530786962041622824536150925250453311896692284304096185664674262034559702381407619604132242598411854998387703318316129141647529649143063514642415485237305792354669715032848067
private def baseY : ℕ := 17385244261596893982670708368995841645941431748962246224568948581716354120329882224232599538669668314549983456121055122457423168238510546546466405034127996467595113725903089373634429630896477241940953970112231582432240950705430324148412134646174639564014801259176
private def discrInverse : ℕ := 4100518150430145848780639545685540589459475393693214808259225938687456259619773147187037772522313053678291682041609197896264208540944463289564224690818589442350687346423780201188695003745818486646003270155901166851724375941501175087729250449611670917543326949411
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 835 none = some none
  calc
    _ = run 643 (state 11755483513720709962599169599804596140150124314934782945457325257988995101038495234498206467901594244832227916310449236872071125707594206987097399011134985695590498979672988418017358912725804163524130040731106393402442628025493576497401210325310748604362982364899 7805771820937791275035131130982944508358930248226597033628895641132723267765253150079403440865503578912227624308356452399074805986690316429691995083704178885931282059210910897326519934439243337701424791140638134260186021028622646937215325985728124222272414544938 9213231228609226399975829368856134631259713322079761334270573377660019212171657226961486537956615047704986285434360635605965416145678892315616348014177359364575473134783493288902959774690967821314727762379133527888354902706958411774707819367788960168253410651344) :=
      FastJacobian.slice_step (low := 643) (len := 192) (by decide +kernel)
    _ = run 451 (state 3542517581177461863019754734682183992602341199143020041899324914961797805001899053585191115419276220239555523833844836149655922466471428200492300536466212551418289609167057949711150857164030954081380449463888828008907710931270103768162485254822422680316429258953 413793770884160773114513747569388685103070469262323837095813497209424790928467336707198291360561940591697768443747031355790785350609768489449377410075584392245520727265262985711316697025146645649718717680988316495163753907311807285546125264131575663367865761937 3852381692047962700415241280259241068409490427215507618678082725736036795743114147231844930860286155788522446618259273979842590829031517706189543747987006342572281316041873207026756025955726221539593842882162288727693486846848983083527747166195332177283381351551) :=
      FastJacobian.slice_step (low := 451) (len := 192) (by decide +kernel)
    _ = run 259 (state 8783530988836703491663516165813790997539502207064880125503829991825598304704160341201603848438008981057315812518299848807791655398191112397899770301542242123368911778363078757212464279233452727041943756462361880411464468712989510255598517185392380555355594494395 12916898564188176009769554139626157498522793409260022131853764100905054774823588222590164594131605112934540677817714143868463131917710160504153130908147775372516686696701290858457416587173651724839193506426769377607691256689094138604921628916073793724684847299938 5733873604359108473233255948682171476451280315667382289123180567133773229674579714761540064477054741108810602803939453858542321469510350364183616454987608745186877157433917290327740297345871147743347608622673619994202575540728827752259911257933502217942804253644) :=
      FastJacobian.slice_step (low := 259) (len := 192) (by decide +kernel)
    _ = run 67 (state 3007134173080571149669549996601960812845958358607954471408705106286251543493338118091507233842159634613577419863224155314051441150923080666799612705222547770634193309393260362949693533919972768241728261147838172041983216692580078117477511708419973545454327117202 2820030920845455692803148827902422026411853736346565513611215371922205933431957734416139125498436615228336298506638694598522588477892071799802597209610195263028732547004477058594776504113148817891533643828719980403772436579514535300230869008984929755938472873130 1299366565710481069076415110012730475398516234848150323392097529710761739896856360982832423778789661475291475253751660905087929892536988036948879408621260479987258820485576422811135318064941254543138765251600878443407737775312282715761416559453461233387820909488) :=
      FastJacobian.slice_step (low := 67) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 67) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve32.prime checked

end Index87Curve31


namespace Index87Curve30
private def modulus : ℕ := 249629324127350363230871738015814869935450240735224468800810850373637440258424248546865935071740946750423757035702259511754452972204164495064480937092630589993333055289967614503418791753401564947540872477077807956226280292127176848193907809833525483762416099355431357583
private def coeffA : ℕ := 0
private def coeffB : ℕ := 1
private def scalar : ℕ := 17635511439506871476729351426811960978063198413161700394916345038209844168603395436589128636207509609406857785721933901711832078519401764432562091224677916774028488522747833902627385262090177219706292025573654181772137780732112819711562828376048876640226446857219
private def baseX : ℕ := 212792174530992149990148711204504897792146102856107135747724409096507935351788166407465722620443119524986119061207361624302230198076736405255501048678374790045107068135973029693243569213705853441580132980563587171022162087269993909105336991423077727591189369328005043751
private def baseY : ℕ := 31083606378759495144896783011707255358442940914840984670150526388305984312552572669055475653176529909254831438055118292204150676178422479810590869709778708927770370818514792597436672097462049112143949688903866853362579212020220136737428890206409795962022165433353465329
private def discrInverse : ℕ := 184910610464703972763608694826529533285518696840907013926526555832324029821054998923604396349437738333647227433853525564262557757188269996344059953401948585180246707622198232965495401298815974035215461094131709597204652068242353220884376155432241099083271184707726931543
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 872 none = some none
  calc
    _ = run 680 (state 189290791732030166193601819715818057261424950026576596343558090623935978608758192464231564755343862649177568371373912596379473990292972778098601728867565904695286733132398395627231174237066683810056255072088367018780185875374634285919753068019842241001622094074233421313 165410221700252739824042316035921454855613989233084595253960816169097347549812459955573663882879638955277676352731605425371787317856043969903636945963266924993455697345330777561101776862480383544645562938201222844486500348892904655164494490707065960265522001287151914123 41868769511549174113346099762460327851041925332207468599934839600978663849103378933902043985690742837902269038289091515010929004628506247239511412657423324966039435583342700416026729149346294590460865371662984026756134551539915176771365751611906410186169253006313636707) :=
      FastJacobian.slice_step (low := 680) (len := 192) (by decide +kernel)
    _ = run 488 (state 7529075586989510782313377944061644282240519613248356440552944776996470297814972257281150758426373346997228748581976180385783693473196584980213563094723471946457630837456841580976784702601270171325866044783171429746706756799129753094450933329030187032641130336104985395 23598807843146061844486385845310156464937400145068318865693256882673303775999250194776134208610079828435093093627940775818813167326821860453772308562604487583382673755269555191533366800235980677697705884240867420876976873264888698100168705506333408805634894554084021303 104464224937511726077274786624385082712142900124129343950326747451703547686476297334030759405936192873859185091521152549862094285640314240641866276409969339155259200140180022661926619698899912670313388690252714815161919985329119099758276959637166256269531093453662524960) :=
      FastJacobian.slice_step (low := 488) (len := 192) (by decide +kernel)
    _ = run 296 (state 166623137678406241470896873349270864734587855713457919071743583341525416126786243952237153500382720610437737246831552082868487040752812592908308584797565465011893901449546864177373273589935057601496562144973557950684063653181490323199120548294485201753387114419400852060 95095132321342128659133670735397242222208455147915309937565495785191555133177744440712229838775054502626177642673596763664984873538743308348399275881010753016414967926733875014402197211008374866779304986815217766596619694016634838408980424416668766777876067469234708353 245349600121668294622678129824867801004557618764713295462252738649308391792144267639802003546478206898729730231565184483959203088822631589465166370289200319446891815972964953078058269375064173808549324286700687253354460532609947707466438423703894372126412067386100880981) :=
      FastJacobian.slice_step (low := 296) (len := 192) (by decide +kernel)
    _ = run 104 (state 69455885226980059451553839895812099140174310685735524500312418513240040249687657435541690089932780428967716072138243895616636279522548718762657916634956343372427631274239147503449426281992388742655378563817434625359783599157544458619308905011647677764814343113430916177 229996648872391754729062032516711808542738062366868466662035235854960656859147462462221383569314675917918522210962008799599129631740779561785592179524839241367989820862690692941317450741633814819560207908935042514555146691598998909884688094351491440576857961648700139095 211434976211077286437928784900508283691087435215529984121891813861485480224848214722703733022295470497063258926424131470057409249050121120233986458355890402332691789986446757346528469929167359188398323722179194912083662080030554056023300411971982096581569908550723055143) :=
      FastJacobian.slice_step (low := 104) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 104) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve31.prime checked

end Index87Curve30


namespace Index87Curve29
private def modulus : ℕ := 50425123473724773372636091079194603726960948628515342697763791775474762932201698206466918884491671243585598921211856421374399500385241214408112858294035303127109795600055713459388713902863705512798738581976951798092408742212258081838160031906255981095931508510870708426551
private def coeffA : ℕ := 25196936755058554115412275201993185412594829221081880488852120562017266007048450835810076453441503518859151740361667610749946295109269931808655993986017995064083367818189463871950811924989205433793924394295278318662306284564297742259019926516257473188747768270767365295758
private def coeffB : ℕ := 34055099752345526638547060827372849169612159036164964229084254257969118159792110276073551170072513057405516760183715746985699702326235417758387424162512592698374189005921950836208508311864236140048474274479400063923744390554255646875643272525822680617181886063811189474909
private def scalar : ℕ := 249629324127350363230871738015814869935450240735224468800810850373637440258424248546865935071740946750423757035702259511754452972204164495064480937092630589993333055289967614503418791753401564947540872477077807956226280292127176848193907809833525483762416099355431357583
private def baseX : ℕ := 32907082375455515653956277833862822014423251753826600508409011208111687760858525908984137575095771413774846281673128065411366109660314619659401429274008912695895473743601583785045729510558733293620023887322002907279413229695622778969542194688626728922802876212964316753413
private def baseY : ℕ := 20207205252890793481835865191669026900722226028820237188155104702152383699836255143265803909639718523109960497346787137848576035846052388566900332064751517145935346629282160676255717228421941644690304761228987689003449171230426795036875070554072676203447712544237165302185
private def discrInverse : ℕ := 46217140136972751278019858849777984286455446627501484384537674680490424741607582530465347305835267129869280042149089383860252056651645310223191054437575512495603104276127658439712803956433186728801195679161270982520276691875426874650331981368614830454750719359268407844116
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 895 none = some none
  calc
    _ = run 703 (state 18273810902573301735845157290038478751941554930034674016150605599379920886306665757434052395550633391260648254178202993246018545405492226599450014461212068069172969916057623985021400881495346969584913228084872716544053529476629105634075285689373373273810034311657920545580 25882288121248201336621869140371692935012637888443198663533279519507708116715961553174499884036021700938197880204847744989379489520517063868793729231637901285241829985155159180364867863166712396158205589313676601800558884288770414691206934169830338646773330404760685564111 44886642369373878388310380024642305252518622000761760228313765666930631209876517747246192107969840066151219347605599539579514826861890026936845532343888405257000669773342991039821438188615596114698055940236708399246713363806880469633046328654865758145895759302240662425567) :=
      FastJacobian.slice_step (low := 703) (len := 192) (by decide +kernel)
    _ = run 511 (state 23673614526664864601636246914102339213014761714149813511468711234797950457392234537435633194475880844204671366869117870970940606936025032735427370141133639258072972024578801485216072830308598386731306975242670399891594967713494922773354808668013225020093485388240224877310 37342932200296841442482515423434255318187940364869848313292904612548141881990849782978773494644463197760813387714211747877064196218611499651910948868323761030570272063370836332351850477367167091657260525445768087815808021497398390637981555247360703313686152497796889159571 15534142279149329433459203932969983321090828141043458050600041325944549135522447490155833201183933799100110602508021997077705940592053146133801963650042242288861462012123648356820274662364104365879901414428627286914063605141246671804487114988691806800230333126385059421031) :=
      FastJacobian.slice_step (low := 511) (len := 192) (by decide +kernel)
    _ = run 319 (state 14260604606745504192255436713756215492098973693855907141442004254152723459683409087624914370889075780267223574212155299895217362397681996017770337467117153944228157840299859742217436110109968442091639810073648293696687023406840809552814426871187943519753397374850493984444 25271263519001767507721213885758265438261390495811415337158267476369406134925876395574937351819802112510446262935059030886488626674856760023024808726733800152061542276453620879956799973921465710145464225622528164631089255250995392953174710891230661320377991067660235793322 44679387571338722674158762705077661776862985877038863815905549185521269752518188907716376738101786419456995962941925542448952630374948304454508258280188051201428056927459586497638383865414878744909748797922854734800145011110379984376940962978683163502494845150689667356057) :=
      FastJacobian.slice_step (low := 319) (len := 192) (by decide +kernel)
    _ = run 127 (state 6459373673240826149345710939598430413547040501433240232036367564697619857054356145337320094426429424837722185098890070059417789329066332028780787511054670592767110259994336284774204942399488694167131042823272681307656424695221101352547064873283926983697564067889638556151 42490198218266172407565775237870294478761128872000986919885142280779725314391775399954778779308541869823783458691952422031811708370566064603569450477474527878556651226664070161819070842912366098774549161190367851347202020337280184269131340609489927941008083522727748458284 28867223243924908778849260009145839985430211645060219727106760375890904478897034658175529734488932591665157966405322231096686082420502514158489438944828217134228781634601667653757671031859951681998750095311031362464949329283766167863146502020540773081056575291353298594075) :=
      FastJacobian.slice_step (low := 127) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 127) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve30.prime checked

end Index87Curve29


namespace Index87Curve28
private def modulus : ℕ := 13461897551249561539597008425825983405285715285095555292181033102276462517111403168265680621788051898662755136081266407540196000970519772469331613532357222312063914870723276424036165178352344380295070745761907289701269466302338338097609237615974017766619114554582581009720833938785974517
private def coeffA : ℕ := 12618978167581515373865983625542699740189417884538771086118363753086477834503432753680729930124323700541062105340582949596102567993797752088403698193928246904630907673935749935709033603538471099175584654151337300212141073096371235615365283253172313257615785524522073654597465280717987788
private def coeffB : ℕ := 6584901046793095216373010863781890026768489624835909555295235042797332559480512720289438087461406477884634618050024736462119773555698756324789460029532946008876587391823441863838963392056649786470986068985295928462904795263887880513336476473498730791012850186678925715995623443522021125
private def scalar : ℕ := 50425123473724773372636091079194603726960948628515342697763791775474762932201698206466918884491671243585598921211856421374399500385241214408112858294035303127109795600055713459388713902863705512798738581976951798092408742212258081838160031906255981095931508510870708426551
private def baseX : ℕ := 12344252410299929517439905908983957770157251517342996775923182971328041603124412916006487744000019430186158528695479683461259582111641947707036627810905424115119587893974070925069480350063421793913938124449923574318734988107981720384854163371257767947478360445243271896636773654459023845
private def baseY : ℕ := 1674321995792901573205349860307560535730650927707501732833247570456400384600669152277162682161692607245662717246343607831584255550795963885066600638560896703727401445376210920620656499658945685147985605345538122431742045373736394456625302208662895899500718761187939655491071737595273720
private def discrInverse : ℕ := 7401475046878595365432121195814194504846389300874376940618961787941483538243997936631181588163627629971419579559964786236966886902817833437810800731971922678740692326106809731927842762340272645897876485129026181959915885608793399776481459855935479207088667754523571234502487050656268566
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 903 none = some none
  calc
    _ = run 711 (state 4967840329075019676403061585893162188714630729002097692847662262063511820264509127667805309777777165793532120687420284157267966085459196937101057579819479764645384662916928500931198400642856506338601995474743442574080745698539572271331114395354537499704321579984895876850857738650607869 4406158648452250094050088509814576233818719316203960965509519043786309925003318373378745430300610652414743880361039134440174287076882550053079019734499765736977537055720825731659730272467590328301807592496935147734396541680110393054569135837899835992187543602115141388432737014784654017 988236089223788303424348356717155574381246463445817376731239370996904787853832194971807540070386723338427693635290461834200197553884697538283688305900594648181697537067431658069374183779959213031331257581235648444169977745600147266349806276240941917752582583330634527332844736024423489) :=
      FastJacobian.slice_step (low := 711) (len := 192) (by decide +kernel)
    _ = run 519 (state 6208363988810238074560839225408770945797139130705664435322736165518082484807608704809958755000030326312284835806664443945663101819656982042648905731920129508605551553289931072148989386534616348379541394480740606250441067562465043243388436285045604559749548290207582126974449867057878408 9017151731043444427102948573910096444670419943469284706816604373044675407449387441554999148206083557417856724852067132932098175364266443479025798015968852497961072061139790377556593963220594072472277820298132901517609569574279701629221674031251532038675669487871015232834790446531406756 9414325959450804858192215891106596884240356214168496814665493596718754508583864090633969744295616407035673403656937837195863150068868213563172308173256313575189027790214327338734586620417669403818896454343872514162918431700978992102743279845715129604433235523561889338833445285169885539) :=
      FastJacobian.slice_step (low := 519) (len := 192) (by decide +kernel)
    _ = run 327 (state 2019660858851321220060135239730145029607861587816320590824449535710954133136458667687972765906693795198542148619203136794357648263599168223163441282680271940338690031020035934252547295182306732126151257190919554781719620050251909222333168915689393819495149522814083828658284043523668966 5818879737553603777957397903602919547916390159993075949670081811703547726085911294894292649565938883376340921138880822534523387394772071773114932332674194099941757069338823583419094401278764453044126307019024632363798897488882040317476711272335872802993927072690600568221249453210500253 2920858935645034494792428578554914147464087265602531553260136719537365253002371267176270214126919560406174851949566801155867851457904946221504354575539966530695232119304848917171233634989700699984407609268880544097338101998901419861273427326611624019466465125394738997072829565387635143) :=
      FastJacobian.slice_step (low := 327) (len := 192) (by decide +kernel)
    _ = run 135 (state 10946549198571163642746529904243929584183942998874015153021713377496399113732012325535882518479861688676496479414836560391863528674734455120013447331690344450196960792502778685527318594004403224772350462957727080380268418587998355761297708533358914485472392349177298374752425307753732558 4445823608269849315659729537608099075785707818732483326126452628137686621108011109292255984118008474993332943830245469438611034228520802826699745487169435857519766071784690238947673049727264231319063831746905562157575701236810056324878706693998275212632608244897003285010896676596584848 8431378456275919243246125292349482680156959259651661302741343502528742767300302006467989884971973079624469076379357949546953847764050477607043393425118855146237907320890467185939536270507171172086290368782647312880322644954534326354766261739323756199679168924056132699379349937351985448) :=
      FastJacobian.slice_step (low := 135) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 135) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve29.prime checked

end Index87Curve28


namespace Index87Curve27
private def modulus : ℕ := 215390360819992984633552134813215734484571444561528884674896529636423400273782450692250889948608830378604082177300262520643136015528316359509306560426862627166196534001290810055800204572801495370739142072599504258948611362179128472552070798497594525672658513545741588535575621251058017589
private def coeffA : ℕ := 194736711956561942437931381121736512702678207752245482797516891239365989057861249644450613242064707258737516968932824303376373560468342274613985794087679240654829413112272588416302324252575741785257703467381550671235039573738351262674843937589191748676298483156604336739679952927891606398
private def coeffB : ℕ := 119836980510647192397944805662305485030863480472981809582371915498673389352233133428280309147716112177118909030651463726791391661494067281063316844424456726255988521983548165717990347465150057841938343856745491492276239978322506931540090236368617626267582464092897485394807024805708152532
private def scalar : ℕ := 13461897551249561539597008425825983405285715285095555292181033102276462517111403168265680621788051898662755136081266407540196000970519772469331613532357222312063914870723276424036165178352344380295070745761907289701269466302338338097609237615974017766619114554582581009720833938785974517
private def baseX : ℕ := 104921475700911206248055245935766039354962459269392693307833601177802201222874720067067447056330869678649189417251558433569192111861867475066039691358197718382831482460162427152189804208180911833931731103964045671364538409268904335956771135677213423617588190818660214397531503650223540381
private def baseY : ℕ := 9312007101304433618569514077784277006778781282172567721112532204934753154104249182963605096629545821540901810726555926356307758689879429841941329891410452661488510155983866958161186965981266380060016537535566903317130207889981344437425450427967231906949159756473383461082159748436984040
private def discrInverse : ℕ := 117861591422356333609087845751299941841072738000977572553548419306433996531009719221818224626865800500551185278105446399325601380240667732698798732605808677961243544562190572967979603000764076817228062545025669110081220298472741558704516729755680865920225176158630808750623096870686407668
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 951 none = some none
  calc
    _ = run 759 (state 134966351060521552482685200731477824145768224220413730941918430834713243511092608465391204702278924907368877754765811617415564613731445506812941516761550546814514533564686592283228674822065876087381425511003518446626228102972661398524726848717555413313051233059204345091377586578222042849 167314591235755170260699523803904307003811610479576641491401983505878558442238442266378333715146929314292773650956347862648217207838166383163215133088984532060404991548202392304893176458045440916270238525415804484432295519966162114351041469750781919767338440005875872777524986586398540322 38687642725860289160534111127911199511703406129917924348194599689281130236850388794281767477899835471026288008288661326064213419490544220021037761164907363858591412043861061977739482554470827537998097906029682020493593269844006211038105750383993310633419061941673709452452389696271153466) :=
      FastJacobian.slice_step (low := 759) (len := 192) (by decide +kernel)
    _ = run 567 (state 117510801971082789109095532521045552255949742927841849408645161706178659926593379265623450603011079665269048430938626602673852997059651324488912415446760413992460766010620487249541879183924234829528172524305521165154834709951849776672381908674456409771867679602765087462046534030437317084 178000414536540578493811533580698627398802845417230780915703014033249936964603496990702576416234854971316683729016272477790045034112228048924296987925040173244725571682530407308521598563504928991248245121467920414509015748201501076610968977899772678897487007585689807401139917156170685399 115811763945826445258029466887973963315111581539647165019649138143736925616665077535270182389301707274511198990539852747693975003134055643333967758773139590544060068234131869535648077231157417994261406931847201857190585278162918962381489913656229764569635765539339259251662151721455284629) :=
      FastJacobian.slice_step (low := 567) (len := 192) (by decide +kernel)
    _ = run 375 (state 15680723912241240430962362595203511739061749089558370899722678659592943058970665245499490342526277380187050554246467900618031589403487789541422031544666560939012487357868515920388393044801854794405598316273407421725325032930091470826560635134786937005258502255665186795728375291748059846 153568196685359066547647175322254590197294709839911055607855045520374550608127663695193277685543494905205330288811710581716571111402319358643717688224760261715041099083129114725960533839787503964215485341845247585904329592123339190653620560700115352455938023536165677044344991547767821212 64600826718783436726350085024773379719435544375341177734557640900450342933740733871059487323289163332105889139360626242284633446256937762542887676379564575508157631776802516941431937179910031472390310557937579011305208807346267782479717020537058017678668002816450929942126613509408148729) :=
      FastJacobian.slice_step (low := 375) (len := 192) (by decide +kernel)
    _ = run 183 (state 210630799239804041347299969944932767150132634700959460905806752563017124243055543789734223418047159266129299874303659542805770711272668263780466913594604939013471142315785032144228306889121462042064840921943603525803186001298006561750844225944745826363689253984811272654735211421323592519 111985297107193172896672484454288631951355230575786339737966614602753981104321994161989208079417472735665146318426890609251418388699098050738753033101936434757168719597477183198186095432887762799601245843061087484380463183945020048652318708977213768553617783675477436335560915280185395292 121164993418955181181269527952173753578794517568449093724553444573350437963792021661131685179934762339676171574691839627190751710258049354664258483612518840376538278253494680968391287996005098883291638439559247557216283404321978711416250631117327395609738296987610261658146532328571017359) :=
      FastJacobian.slice_step (low := 183) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 183) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve28.prime checked

end Index87Curve27


namespace Index87Curve26
private def modulus : ℕ := 7463491392773576910537215023412738415624885125501537382869839648431707242886835698937185587609244581449010051525631396602805306074071690173356981656644596535411567101480700211304922624740856376000747304827731058593384378010158923335014528616053845033291504420422541004850394577869967211801671
private def coeffA : ℕ := 1698384930264388247772329115335511844347307693188326672061037111974336194050745780847188611060410337096618764009798966508758540917021474647648768636400890922320746292935189946292729371042726351621865872016438072592062674072926518041203461110183693113901245540338978426919704890629942259807652
private def coeffB : ℕ := 4467301412960304397475581563131389948986357279672354648944166383279864772121007012029686103491155899716229064743497560744558424565400668516337671794955875076684260746140522083027189565100398540746463242734093427494757620376465374647912307156478621733316852990570495266825627550115077896817623
private def scalar : ℕ := 215390360819992984633552134813215734484571444561528884674896529636423400273782450692250889948608830378604082177300262520643136015528316359509306560426862627166196534001290810055800204572801495370739142072599504258948611362179128472552070798497594525672658513545741588535575621251058017589
private def baseX : ℕ := 5894447047055373215669614358180239353068593325338884016080842042608051128329037621740240980670601530482869802820083658220566671816104153669368139133099288647099842408221493539707468213025078075721333169335125702724506269563679469873413817258109661021683637198145152172541855115519266558316785
private def baseY : ℕ := 5171405869562893289624582822970385809086674374534150687951819909994954430331815975212858979778850082403219850977151422481709565861306219904292172206470976683756802146633568065705400647730309643436958441426526008810555759739907921268704264405751794219521716629227593229960743266653434049443157
private def discrInverse : ℕ := 6599812925147353599998716705334966037186525677026298862447022584014388227010699332739885521438122445152845131740282178331682977928278436881361069263217071591644734652711179867857086471284748668671352353648545321731317493443060832759379563466798064197417089026441563832679557770591670124813881
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 955 none = some none
  calc
    _ = run 763 (state 2558498870613945474316751134784456253965262728191810482482749380686166268401550564319160549353469025098226467196552912211951379645968032779721835643614121287517505641612035802783828983411177364830832410324828442447476988719796604671209004408790197215857717938840363207563821660878742263243463 6318632326268347096045351377947070654098400370545240693693457710294087848688983494627313438504694807293024760446186865200945069909280972811559383115715889144200232129866026656480546333920359761775547573607258570804072784866073164323993041133830291052211349181771737363097980953293079820379519 706116498993430670270116821254974594234198090910489246555374273609218709010612568886548922151953815940960076221925324861762928476197874925796364788759555152054715610316099983688011109818777638005667749844714478121987190952344650120786909179361629830589092481883258776986257642534778211988761) :=
      FastJacobian.slice_step (low := 763) (len := 192) (by decide +kernel)
    _ = run 571 (state 777019931564093404724168398107702892773165372275277737130382976092176233188051943484106666182146155625765543568218185199743045423062079890897673649615765929926305660034425146755483457418141805106280871593969044114124131754892909041349874668832233134474618308710992084270062231607850673422198 3712868951441219852481064169830705343862889345106454936491058993518750000914687388032341570922721410493293507181375686001145992545982089799176176291331500488027859671222872338563559189648784172019700546711787037891872980139369286612807734769257978367596885354967446673751426946530814835622781 5292529209533339463045986322102804420557825094313561243919196002924525066523505329664950805168631414313520346109546641439467626855105880919583192107946516564742730781799749086837760579786742187986295447915229298251931559826633069515877978222949517200884417676192077236725081326043883590190108) :=
      FastJacobian.slice_step (low := 571) (len := 192) (by decide +kernel)
    _ = run 379 (state 4047711621743850820781675007228803907326497192500060903602646113939527892295531028660969362388156825837611637231487445058873910747927899283171820291962375591392471552142361997425653296692357520329442146684549853830991340344991923178331004183792389262369395779266664802402597181987456682967064 2614660867740830384893597721509604236684816331312233148344067354006923389183981799609177614743043835916608848013469001153264841207630386903263168711651375692671885055290994407383726240629876343928304680037138387878683795312150695237235618797321129106366387369492003402757875440864587687131442 5220540279486929420222717121314056899330779635072481453666483597810954030467936274766620208761066400552426192401713144092962877640006508927112324744335156018465039141963595135432724182815158719029858534821378601344634953665978109611606828265903725091627859866937159326220587247868405575295496) :=
      FastJacobian.slice_step (low := 379) (len := 192) (by decide +kernel)
    _ = run 187 (state 5871133429691837046399581600168175209640363024296032691764424734506683498574077272106956826310236205118592970606136724350757742132416771471539733426661215785180225179349770717820911417377303914866915733520213403528450983769602971786975879253883540503174213145105690233282950720406126729951990 6130121073813128061367510782185606146451248269521491347212768650991888848772887429170104577539143569517138001358616187783151708889490600582165012484436775712989713084757363402189229897683745472692760356508443243057491801066597852922368329891888706007553207112735756726778357083066484605997396 753620564196017698347024054548581039526460279556451290418441240784828992386765810174976637334351213508555833657317921320115380635287857624027968930409865868462331867628457047995350216511462737986581555958863018709083233444851656638893378034537326455578063290087789528299377458554254133700145) :=
      FastJacobian.slice_step (low := 187) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 187) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve27.prime checked

end Index87Curve26


namespace Index87Curve25
private def modulus : ℕ := 122214671556667321910046896008383591555857493930087674644493624243069206102271934570096413997101380021227539593732214119370936886962923926588720574644453605114837027225879177835750885224794675808116489960551451334004072331569559557191723209990153223937639432211312221929721641433164214102013254619
private def coeffA : ℕ := 34520278284054730010746679294473280315316611439241426835563734205505407776485104000746453522329907499336673545690445545687140493647228891692142449847979697291840804112664675070785535363228289577883279470084556767831577652387107301794495614209059546360444137116229013171319517242010816026188349087
private def coeffB : ℕ := 119969743083029936976528520211462779184008449776484346196948073030838596238753908641490003386202439616452685048298488996659068869332592985381568764372658985633127241890268417398218379889502837499533063914875849539254342406463786295700140775259330074369501816595575880632029498903909460566927632242
private def scalar : ℕ := 7463491392773576910537215023412738415624885125501537382869839648431707242886835698937185587609244581449010051525631396602805306074071690173356981656644596535411567101480700211304922624740856376000747304827731058593384378010158923335014528616053845033291504420422541004850394577869967211801671
private def baseX : ℕ := 26498381026889245597104282297316938099428621122642310330533571602175002502370750537047813478544449634763425543325237021136460039756224635211921102708466234965446883538847886108367826131963238479503299512887774468330280526325364226784309326808558435028452163940053700041251388057387054099015403290
private def baseY : ℕ := 112956320587183329604534702838365655738698857488972243956073867388340302269537603018031834899762341358887142443780270935586841714240567275168152393241415627965816722433877378559487659875254309539241256036012679864298211508003461294187465142787440015952895746591736743313600366389031741554849226528
private def discrInverse : ℕ := 82586138503455174363369759127581992872349610786128390494974648394940902656287495375282252550300829227863882784183695082794789026281256118934039028597030725977869828663196770970624997852649811279627600151256758788573409936815908737544584710802631274370456747518371166023492294518779263126011148503
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 970 none = some none
  calc
    _ = run 778 (state 115886434435293700144763956002433118139448030955786365082405214703835141515672460125939156488593452496047483341181967463060524803565051229406603732488282153968375308124661961953589487831559730894045663473066699194645862927557516036882673818334076075939963394596383384191038513812473766047477164014 100645303589798109198317963692552251438253230547648157478343176878974141357150948083029055806932573761890174359735631155158001470218174122252034751752095720572260221891230805763348052943439418397389164477004160612293667737828471678411215207971988175569440488331841685530845615522818967500085702033 101003944293123446431848107818879573117474827475746161996813896466007810397286591773190804770267535513383665952510125991157596243594025675244217201168934902837709935836597489003523579248843412625847955203729766048927488619264572150020045428822202410424431205274577015526990140372030324765831215499) :=
      FastJacobian.slice_step (low := 778) (len := 192) (by decide +kernel)
    _ = run 586 (state 97253601180284837200088905376100007168157659603026777362348028618243106760270843543712593664905456233392880300189618026614692050120201360491415379853298881253052216613745985132613201706078309149257932716737335439692810327372263648482266697756209983159800059241602025067168178118128713006889305830 83105420794775593312407381460901459858391233914444648922895936326771309027153806805190196614646357128844801519740299514919991382057114200079762392282147556013242765488362534985747339327818643290798512918375850473244322962774110772462913782719999516426313108322917658921401955032892454725793587284 103970737797288194114144400899113284582473960338017515162999475669992252549237256704517269239566896905433823404006943071764439734388085125760012963695183933486996959640002459460580130915862178357212735884904465429284600830327795986687323802412996394358784418392492619943951602658329220761442977580) :=
      FastJacobian.slice_step (low := 586) (len := 192) (by decide +kernel)
    _ = run 394 (state 45601860586652123840705445744682263569267406006472573977787237462170061414664533298481829559772548594550301846041391675343517740559637813060202126344126555651187498046108219631429973932489141589228605109732732507642872829702551563729546905808476964006676035254998867650455237115078318868860454302 87497626800822752149391666473254776637697727861088932357632813586966330321075826956472551677938609493547729481816390254122402462293981015478597681867724509163461087309380101001293103107057180088165122529684587648222624830520343662708957622505475443492246327593088687210356870960909840424941324125 43869576248581999418652038147874364409328194877635251403174770550477820966688439249987615808946013539267079711366560717677296198738961335135025621082553269922659660669798748261577050943293453922869144680554893550749797002571964747296614447780883063694669638332763285706432508709339982380082707610) :=
      FastJacobian.slice_step (low := 394) (len := 192) (by decide +kernel)
    _ = run 202 (state 8033993268412223915844942519882547082742953082676819328579086930935695542871788598462075646632006670007409012377494058133324779502445319702312374156774965241201429224990740067907832103834901079980202752201141024328007958744733883484444563908711864399590338566995618879002256558250450871843374393 39291126220315936676802308934479161957829987566758399758660193684420365270455019315827588113211004540277995627432429726010399958626700119642247822404159731776857312692632719328849833745047151967645594676327945850059319353357158616177368805573067638629462953040671217882227972281306585923795277800 28898277733161674752488212266207262954564524403547875210065183523234054405535415309085631926840833474931985910630298960082953284310241619420678766432607155157125514848389103238343676985362171148192629157467965243382479080783063884189689782584764509746779067185651454067757356105247866461218096485) :=
      FastJacobian.slice_step (low := 202) (len := 192) (by decide +kernel)
    _ = run 10 (state 20767439716979877252539163410867157003946186300268419765981257953274282318057949195796618864086282519135489922914499224691349775234111575656712841265203698300488253793867281361076117124915920215283263930555973583183694754195824529805491480416826894437731421595908687581717063820438486964709846573 10613287023475099852148185314083342369601524393826111209743869091620205463661764041041474647210719546089702081028475492901222130219646255651044161065131789448049308973322625751410605560119343496458849252919385192608762022434658644853323755687223113297878504161271466350445031310059511668816280731 44648397186229781367544858527489052804671180706776590950463952285537111502991527339376974057733224773182321988475995288238910234713977355658757720672274461315762998712065053165880510465715721931022490661790012402032728993478968139370603162575351857663916415293575491373850732507461505607602856904) :=
      FastJacobian.slice_step (low := 10) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 10) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve26.prime checked

end Index87Curve25


namespace Index87Curve24
private def modulus : ℕ := 9899388396090053074713798576679070916024457008337101646203983563688605694284026700177809533765211781719430707092309343669045887843996838053686366546395752543362006090104297216819571697943889419466639226503054208831086819060580816181699438526153612739505105828654085388733620062664577224312221986781
private def coeffA : ℕ := 9899388396090053074713798576679070916024457008337101646203983563688605694284026700177809533765211781719430707092309343669045887843996838053686366546395752543362006090104297216819571697943889419466639226503054208831086819060580816181699438526153612739505105828653878611054511734635877030293008674781
private def coeffB : ℕ := 9899388396090053074713798576679070916024457008337101646203983563688605694284026700177809533765211781719430707092309343669045887843996838053686366546395752543362006090104297216819571697943889419466639226503054208831086819060580816181699438526153576548253862519463751571870161968848799167842742562781
private def scalar : ℕ := 122214671556667321910046896008383591555857493930087674644493624243069206102271934570096413997101380021227539593732214119370936886962923926588720574644453605114837027225879177835750885224794675808116489960551451334004072331569559557191723209990153223937639432211312221929721641433164214102013254619
private def baseX : ℕ := 3758431086576447165538383017674436869193034149946726404163456368513474791407886762768215561068399886906177140232986228376965106695482633854800317435191379548576806474772334743577041562727110344937731147110955047088864545235013873125536142493191181369022582501544525225345010533919966243617451791540
private def baseY : ℕ := 8217812385183798328580870173289529114023505558364971907091637315919697189035244799952399853068409461799624007438571521933168162201288136945929102041947954077114707139544122729917417643714003811481099776782924197597881943210313174888149821384629030533063792233599386106584932480435215561700852667389
private def discrInverse : ℕ := 2496101086331141594263070425414641415906789797307558190708761021802693505734913063516298902085529012242610004689883823425155675459082114510381273858511745896381684689164931502227230087562415471381457735213465165518867949284244896845461140674461112134121286588040589280809663098670622592146507869646
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 984 none = some none
  calc
    _ = run 792 (state 9446483499300353047911019138966923882202097810532976706127550167293597367586731766074384689821019658091640327970921442894994679425806180226653553405473115748966049584493641396543761759966037708026245524703149829242835056346746114706396598986955947785823772888966989722261313435481716415862714497244 5460641751604401100877097538824915072626733627937743202550348418922094163879975391064282730088959535761871136829436126131065729116764139909927017555571214140277840662024676784861449451147374872131008124732539729856230840178239724687829291504015072841139020078258748707858587392886065590862041200610 2952953293709769792384053346791639307899313025112461144553094175459153551811374264702614874712031725985962033841009769517779266754234842370871372738416303509863661874577643004606302638410328265295239881920121612395524339716040304262758432348391234140322462344416485104504268927873657745280020022593) :=
      FastJacobian.slice_step (low := 792) (len := 192) (by decide +kernel)
    _ = run 600 (state 9889565369659787799598833123997433260456279842811386323561619271546317492860187378535084414748645392983573958333811497922522933085412302136027520418855192626618378503838267691555437411960721446841599734172523281588306405133407250329349477225583292177012414337016796063654353525120285250514864835174 7115255798842873662896110770083411810820360341440058886076444580712366141275483408643639889976007759067170463141941826000364265522173271034978974450421908843738538637551518564915702283499400721476930300324896508988910519434794571579180499044022862366557306323346500861268809330885542266995489915789 3111820675027286232402128262994385261700602020974659755758406334859470246434507474390762324529996783976123944345178545144580979347681490732786914961818935436267708498049213078729904552362382659975282411568984039331433959466311161296355424999966007491228582390486666414659356721888130001691894686101) :=
      FastJacobian.slice_step (low := 600) (len := 192) (by decide +kernel)
    _ = run 408 (state 8613339176875874683078422550649033116523165792880443464185742111434267942578653107537518546425671141592457556308935628502617609117061356082181448621955945843010635226320105144715400638981587263134934706957219397900444866515692301809279927384774879835948503750398482646600215426058772312974437773746 8337190739828159183731029375685289381569130316903563823819055074282900459821187074233658201605665212065849057599348953593817599219894779855590445517258098806599458430480826217236561128727457344805207006940476352770828655966109200169908134154493171908845475939050635449859418989429365921372610036014 8570706908333458876432353501771738185726778603312755591968724642492392189683959851076354934887855779615030897210395359237821684597121637831425399005849026695800651918273400973868506598256888991518644030928435498992256618659820411196374571040341899793387028264522909288129947835365361058399867152882) :=
      FastJacobian.slice_step (low := 408) (len := 192) (by decide +kernel)
    _ = run 216 (state 6676959860835188264693194165012384773714346181531559592441703938801590159561992624703929114091055282464128979810744424710314489746086404532005986550233414446381750109680434853541286708198330100036415069399328052411382944813573041762528633046344873145594951176069896463321450605936632082238763712907 9230936778345917961813229920776499133947522793851543839936704792429464626940834475024374456880889190556200860916828820267483527962894121198317449565559025776738861462527528518858073134708170270394296176618120780351602799993304531486522309409310048385512472993753403791210816686243268119797994234646 8352858840672551621043778663996185187380344374963205653204655873346267320086847608395125882959395902157543607353719080292924063157462073542829077739760930356987401344355321972213879023828458262684514022836890467314558277727495497235718542337808746672918493394064175127698754310140853846541233306659) :=
      FastJacobian.slice_step (low := 216) (len := 192) (by decide +kernel)
    _ = run 24 (state 2667195980831171734167154022008386299431236715248835056518590604212799951543550560899496670475036257573185781071479725196675787337798187852815307196875751471942391043213631281178061594438941864434148486048301454312395318340616512605715293250657010778793973776545057103774007838097124673657140691304 6609061668908394514011493242996274809648118388991881027166713358942867850283358973424256538493690658425382735523583354894074658776182460575776786907521823634465123457317642423748424101747463216379349675253937393247780878397927359014087109860525155517292409794226080581502575506984093952167442312339 3100448211063923566709967655758720064609232347133742562620497050273848158905264796321861879169619436716638417285899879390957398436769721264766423136339887173022958819428269113687080565486283969130261823625375327718492985090297459135115691632599364526280142626503596361001687061723023194428980111484) :=
      FastJacobian.slice_step (low := 24) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 24) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve25.prime checked

end Index87Curve24


namespace Index87Curve23
private def modulus : ℕ := 43170777423482501316385438758162901027520519888335716772419846938002079756910703374247219197511535380336478219817034801510900340776829386897575774935971016965444116533888064894793845395332906462321779090627925343194110790232156707137404955142230930976322154904353551142664980043210287421041690975563006051
private def coeffA : ℕ := 19389365016874217729498116125535932801712384560332153561917224434278505605053228395763873272997180789067633763086217229645219890568339333770311910295011395930564782430575860281534119589018870320026787710786137067670143830101513055259358113042593377235841582945117467674047848824619712975160291134725744599
private def coeffB : ℕ := 37226620365858215380561834366650087981080209115493395728509646118380183201778331472426598892249835535451036105944003081405963161349698672319567373538626206302909867811855599892091463661930497440813951787527274455083187325408981751727516427110583135036725713799665798267690210411722715961790697187302818380
private def scalar : ℕ := 9899388396090053074713798576679070916024457008337101646203983563688605694284026700177809533765211781719430707092309343669045887843996838053686366546395752543362006090104297216819571697943889419466639226503054208831086819060580816181699438526153612739505105828654085388733620062664577224312221986781
private def baseX : ℕ := 21678963719318818492741180164100297147153333057518996849757616999391734210372682405641661908165217617712484595183856119592426308238271226277411674558909827993070055643856532739023015788422860719422603735977968328958576743422987300153774632022724077078737880327582559321829493242745248650091646637399910343
private def baseY : ℕ := 36341515578739482541301651956417305338771668638216192283714674201337277070926142861600501483567486909107522800277023500882402509273051373978778726933925863919679182731708673463805398996941452207826087974572035476377940491839073888171472341390386421993346596111913235038390033899141945410792958706888487560
private def discrInverse : ℕ := 40075249327677433495304167648601150963376553099478243853068506497807020658819187087427994352203045495367956414241000550987242013987388427886277403576219699819670768772834435699682303952016176763709494096015814125258993341348551645917534381713446119780504179649430612998514686782559618677937654143791005757
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 990 none = some none
  calc
    _ = run 798 (state 9467452436008510699835965231824268830351989951706159474356963403970792794404571438456912239480424972334021360809978411478557564928773107525119799898967257826321350631277385140533355058613340389384182694134410320134425296367960470678346750782591789885022018296537254446950141205340824501616199670764550192 19699533947640553271093436648837370059070354150210822874578757415410597178648790548873762447710581441654339116239652034058871847431453265037856634672672738259509973334685379187150504443728138360972259214513331767020543676571278784084708430130888774941319210143967182293356891390926136383215474741795856831 3029413764539596326379291557840518995162967008742566521226798393707995353983034272078868541786394032159358010162252768359508334076707454679841445373549837553652027647288152432353841675108732324301503059037132675362336066231246151567537735173492147520501504086856318933849852567576563127659214816736720836) :=
      FastJacobian.slice_step (low := 798) (len := 192) (by decide +kernel)
    _ = run 606 (state 41354734150337459874184305894950324960487355750888015737624961055391710119125311357483888350773152078566794611898981474326318185377554692941961453533882744318449382501425065766801795742507327750534276077636510110140129315811053204473395245748789821443199275045109249171763868119273745494148674785322491505 42497690002649307030285067105362621311080558624356498636247362353907014896180809254470467743385598705330817821056317103210754879603326331369722719005426922669627743095920975393405887899235430760970822184820043832123969309814360238096187860963777988620284809943329216073032332677822501047957023154394738591 38195244904055758735163735752305397053198811964462809747869439031245444707904837813565347263912511412724964219879459926692340131845780593558738094389974139465076879736140359976998395683838396525976136514379702931930074336266908484627863516122117772938531521418951934002998812829218929423103166977995566022) :=
      FastJacobian.slice_step (low := 606) (len := 192) (by decide +kernel)
    _ = run 414 (state 17920453814696782760892220281200863986931180295618247843577175238408094659055477668179556521731683254552889423691574608283266442643861604214504739640739565733566149860848840552326470049916488600846353701050321404421614676302998372842524942189479811745162889218800816728378144765280167524526668443147368254 12604370532577526931245025882762210813399443277917388182942365218930200713054555120097454305107241052873885056056512426327328634785363337963895329566414790856054919212532323883883886632447485402293434250216897934777400178852392887764819060687187805317604623689108408304779062868758382818885481890292323641 32924295426141826441302146983720458449132315404642474857659334873406987354262449957753970196477294763557130362012322620237987827127318797935487018075891955438679594058901083868607368414149820258555829420190660709502602193845907057310112086948083273708408310971661736466701240378350521152648872113976018092) :=
      FastJacobian.slice_step (low := 414) (len := 192) (by decide +kernel)
    _ = run 222 (state 42571133142648618632608148890845961547606751088233580116985575383796197941038381559857486106265905466483452473706193646418977990197090031100367589052760296598526655623137618915034595056255043026082071132622257147827989065112252187781755996876578110451650305211369101285981291889606316705919290914792535220 17845977851902903736839745577770249224946024031566753798908372455782550592586997151879018141695693964500032819986504271953860347110972786220750403559137837625081223741036732012407592018875730578584115753493921430490989028246156994814888284496004714584292145808880323535306354693984021289851767524474877433 27523580284686249635271563648590777809336754697185475095015085558111098750822251391282629193994617031708143315112810036830046106818582195798399365384185595610181727050429525092184697382184919160998958820143291013612583487566151963134482739749123031517673575042117000000637814455729430272144406708688325796) :=
      FastJacobian.slice_step (low := 222) (len := 192) (by decide +kernel)
    _ = run 30 (state 1414441821778353179018739291269643414242896230696176951584433260420128473520025867658716229954180061712966378949381191727756551619409406458424193295700329605966132147604694889449102807810765345493718874240002958610778640243046799099919665065964359298406785010532765458690243461769669390191181683203269455 34543762133131464880430284549234764052881406244150305077029532358453151937991023271475862126017211276162735341799181281400345890412862034875262700214969954248588715689408388871710457995352306011774145178204464459199204793860591220569363106930806862326339971914716207442412109855683388721239086069638868246 10091776034145485228536229831541364120049862348008866039295477282686828404933084319265731880419460148842114160861667057283191551602249536167929767099452284324158502640426866695559317982487877617767673733615029958024208199053873343191507242283955617942116171269596677291359637288889061344284088525274581318) :=
      FastJacobian.slice_step (low := 30) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 30) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve24.prime checked

end Index87Curve23


namespace Index87Curve22
private def modulus : ℕ := 1077499433712699750355664165964987846745884655892971154922826959725593908652734245517836343950690411557818159888413371610910561605448884667576593766626900576355075790052214513619296851166897310217073616322997085710854000939326285493739298841209756487930632716664312780206792797076535317281210179727600562148979
private def coeffA : ℕ := 821248810277709291981064798010249816065074732838086423075248538385452074888763861324841272231315054147383926859479330269065625072323378621529373058676058686931606144535861163878449234202695786588136284522240396875054934438656824571632851147669592973841360006410807302837033807042046691588737974809861012915681
private def coeffB : ℕ := 504166258450174233806577992030010792782867796827314958888007523887326113351137724805122517441188988289874935484456979830696813131513743679075462277397116786789208815937795220468257499045280299558032381656871647044604734847500801695364577523302275061426630961855781860955452497942256530798576581889124658463835
private def scalar : ℕ := 43170777423482501316385438758162901027520519888335716772419846938002079756910703374247219197511535380336478219817034801510900340776829386897575774935971016965444116533888064894793845395332906462321779090627925343194110790232156707137404955142230930976322154904353551142664980043210287421041690975563006051
private def baseX : ℕ := 921897571272576537662530349316001933804367828752805690141820226736376517502919329244897555261868676433320130572935869476715852175559969489267399220181118497069595717348120167058929026613547047902614849276362576926862773201984492238247212420529060461421719124260891318910440941354627404171044353909806362104687
private def baseY : ℕ := 850202140858455985545095253414217037582555852648292239775675333343837340461768055121308112390189328892328656215392722244180722912162128313408377035013818820182796164454131142891381591120348044221045498274790390824334112499194760898629407748410192910570859875892659931648003482859910781405825553686295035501274
private def discrInverse : ℕ := 790836175911483020884038296449415973031712229275214445755871224125106182149488100765132546561639057566371435605825037073467844804286578514351724185404207880169232016401324804653635678861759394432125332521352537893916878952429419210348643156956524972415887437369675103301928270004603496684924173282062179512669
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 1012 none = some none
  calc
    _ = run 820 (state 167264658068237377073830483245596807454989475182205926168116753138300373428014294546672875017461969219573881849624417473166649021375584580422612369471338796237586642916850845866234105741238435972523307972717182928294699619226578830570270514820667024512129226735006837943653384636034156970639831010306236043981 438817000614416753392310036205569298261414623107275859776600597896189104644599763520353002892336214879645624566458493328392684524663181395089863424415663240550992726454408530688544433244219136762915718426604658363554804458942223466929952013172356015223022794335791312595711775284096338459263290498395694797644 391189872589625873404113978932981280638772228573441733795610839703006622450410492798887292087250529145623529937066258267357154856583414107833571580237357579976219915788958661496321388368714643281044092928396642674584074420951275285055879941005652921573759694276156920863713819119355427295311780996419834955523) :=
      FastJacobian.slice_step (low := 820) (len := 192) (by decide +kernel)
    _ = run 628 (state 68880867583732241201277176895595063245910878512459100259811413664720993562695677362997876445894212486552349950505498181624628626950366790344700855948479064364201176955977723988002912028237205144878087236281394367875570827950009352115995399520331607582334405334537976547580994114966278705412321723448344093402 692365603675231317889406339920588790072589054236107339806034298460440701166023990539834229621542578261349734551364001280881383060348148314106288671682964771368442015002424478827008601008464753807971672151008657447485989282858232309773127036952487134437461437987794992121558249245129855961792366648186103391291 367385791844420626144920141974738791607897841041342293643582436011927106760162690331736768622365558439629004974147063952167803271914955870675098906406980547326464861628332844424014671393995772880314687801982545206474587408828523464644737259840943962207472476711121894664399883264950711410294294620429356231743) :=
      FastJacobian.slice_step (low := 628) (len := 192) (by decide +kernel)
    _ = run 436 (state 646643284462261451868141637554615635044571477520122618686371955968070696036937947110579516313271238785806984311859716071818714170466190735823848580648530511697598468072089230820305135926119876481075472218382892448373036313000683714258432323528106850310178903496609414738151527498917611374552407621917694490837 307973274797870622397600815800324212118787497845143004750004458126228977310907000722653811937301917730673161737191481908344301187680080404969161575174686053768098735740139464395362673321202639539857480684298086581269873873498288390441881204027059669576678511534439493666240446940276059400291010725480895359078 933709046174180469777753508761239045975499462813141168502307129665658331419723518629937394219768339066876224932116840866320787824514629939704647711625344154611952652118033472741257712024837025950342853018626154068623612961181114428035398297839438242958114943018719551587147534485344235651719630607510624990713) :=
      FastJacobian.slice_step (low := 436) (len := 192) (by decide +kernel)
    _ = run 244 (state 806713468251991970610097575632517674392131195197210508545757088232364182020406854727612768691955735954028468233512856876871820686478817428542417644740548117509211382577206240763611954516433310456442992996138166722508528819130733745965965925744254225562957822278836884506756345959009786553412837948048800844817 673364263926627639037709622261553639738747970149516768207701204960989514947225852502606559766608200587477778533129957699785956991628832899345033882762518240306805078820542618824715730221964889115693453591955164720194016299769015940073441763501416843456811554102097743939216344869407196841856908236135830288122 712224325554738348005515102394420291006573924029251509879304340294904893870885702257929504572529802377101370175182775016412436889640269764981436972595725805794173965745379359263734524508805570088074277459663335119856562930414661033703748624391724519998794457067834087788742370814276524133004354072789155752970) :=
      FastJacobian.slice_step (low := 244) (len := 192) (by decide +kernel)
    _ = run 52 (state 49852645005300821069313568418535736108248939431721498178220731501388112491599118189333333000208321485983427592751269010721808653155566387144561561761393228474414267203806563830461358340029704580745161989814728918235760944746943443800276803526003693279450576736741595808311780321124953933458628261723050255642 665365461239427081068132703703197385961947806753331111496329857771704528703492030394820571739628302695580416415533354550203939902492756627287946631069679090901153116541160922096116074419819129020356122296947718962463074613073759891608238875941219259718911687804166319943017557075488669135193432656695642681132 928739949919872299758468900277598339674046049440709130582108646280588477549356326215445749811704173964621794975514421101715675719512490814770380053616362489527713666219528111945560643956761672731818532146116849372682601097731289362573778879883556819564882871035612246729983900672377447438932369400405297812873) :=
      FastJacobian.slice_step (low := 52) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 52) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve23.prime checked

end Index87Curve22


namespace Index87Curve21
private def modulus : ℕ := 179880987962299234423625642858692966099298222108740283516281501137469823892213413149484152768160109376696837066251393496840241886098453153059239293181994662891636717537681875006407930390319393091211846778950244246834156736834139711998651495207020232590018959635116545944329659698432467389929496274980032126558016271
private def coeffA : ℕ := 176444498240693893187655116437227111289360443157534914437412553185856567565946984651905872387420061475015899822651407635357205619128348113732304738227874484410015471016027214289696595428408940821980919995720950884988719658895374805703626166359132764342468650732985704911602667519818654274544118209591378353302168289
private def coeffB : ℕ := 21931096473488863009087781015314219673567532670883333749249948654765330681420258642406468730804593690567251193287349361284610793281635900681062094388470240197407348129834618552712804436582891500632790488983985472365293416643991773402239715942888109194174041877852482756168305397414733064379137209480664276193207429
private def scalar : ℕ := 1077499433712699750355664165964987846745884655892971154922826959725593908652734245517836343950690411557818159888413371610910561605448884667576593766626900576355075790052214513619296851166897310217073616322997085710854000939326285493739298841209756487930632716664312780206792797076535317281210179727600562148979
private def baseX : ℕ := 110192931251611872641317608118374114652508357159505412874180236553630434968274533251423073097016194647780826258745245926355989749032753726948431099839358185290979165050199994939224963999096930499268171203876855296997656867024866062568163692617601473184523523114056136604797716007236597907900637301773392571739889006
private def baseY : ℕ := 136864977493671283842192792792359710021591267540974849980861660312789105472913878696536640209429291910831746546909157317181782427546618596681241561406959337536235486188943173941815828636578312293559944332090645223377073880130304632055230826720875145189640691586899428807074305905867915216732005333234830672825003272
private def discrInverse : ℕ := 134310306699616509111641112207995822683429180824085008946075086504989584723038426829870568518404021139152513791983178101300504310030113598502291664682434212411557298429126661180535373743440072577005833193116767157266443005509576358945234409205288383499501651358568499239809379854498700470543983711960376981727437550
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 1027 none = some none
  calc
    _ = run 835 (state 83203530533835692232462501685728824717838505479915629896112290244089992339837652873948052384050843557301994020708651434083998760153517365359055512340645034900811726022372962181727630281920099485819724316793610864563589104198889831071449784383482344595768275250803254801280316770571240094705945482253456524152306121 102362013645110067647625205019059961181795289161154740846470678945975328196071601660809487194626890848396898856678466429078727337234163583197265114822327762642869956743914407201179890346251997805604515331247215418111146747677448286332247825932145199017839405482284380806116820107742825986647639408751290389615553632 79191055109333631973516242539360203175531560233465447663652974191607980779261507360094348044586035317010900443967032464106095433488764227644513004364221207801255139180747172070437770918706245320113315327522491857928978407953670949204606750973469823335526200663698057431557021843170554105586448765671524527289189702) :=
      FastJacobian.slice_step (low := 835) (len := 192) (by decide +kernel)
    _ = run 643 (state 46776250652342768738375584015405052774026794832587471475405835922820921131144932230011353702141065108683611400553742619530823450794710000879968066555240923058111401862790172491783335842368049233299442177994768846551084443494477261162366660722199514723780492732347502378290582817147363271200619505888615529499457540 900914743349473520080511725199515078233975110971892059544044164110472838067636513095968585181980719672705224711836668419179489877168146595530839714433974082055162013702207726301819475292485193899604435088120588435867863580702392824508296240488754316503733307163676020192027772842347476434181228808232503293021337 6836406866201643534553012920564304850659274094630613759086046363543515466658542749148295935098645175178189068857051745540137515131686269164693455016767919073523153411605069370532383642230082675026563439750016810399446857401084284619254580359920785876847177691603877774823496314985286791822209269356902245832854479) :=
      FastJacobian.slice_step (low := 643) (len := 192) (by decide +kernel)
    _ = run 451 (state 142060352441307250774771130315715628134454679479704197917169279620014568360305068319065847529843112848251166903964291950145336065593224212543340030118748035942756915979750468628074316284548878045215670136185647599738697564751136499932856514492209611331577848729179147349684955241243195465922231535135435356780205189 86293482924470169159411589277941867305287640102118244981154498780724072182372426325153629848934365025658314160069813344816175742272374212791675737843578424135448020873906694802243262852829416798089721029536829282185595578478600707257257688848649242522629333638705631470674085780272543221718508183096930725525234583 44439998939786438650250558155451158274264875268254570230075771511712047988539720857971601200125300971722041229293497405933688267091804622747308283227703823135045372126355332412034361248015390644350289331850230059138251342391437458718161460575105104339047758806124922503384049401175271185462820855500515380248473034) :=
      FastJacobian.slice_step (low := 451) (len := 192) (by decide +kernel)
    _ = run 259 (state 90741317225355911897810673165664160293363581747643093126056240983400591512456008571083688179127760795779207687987311543210307971262224147413890980795895177785673323097449694310067829297774376217068536056904022071959965791958546125528468702615479635258976830145755117679841368175841934505262561587455000811746581499 163948794248442092860840660426685574755426136754368696795012578683727144361658821163518915180528419034513145342607695057041442564236368082533414176615479383901397988852645291620487372633300444821035125624751104401290663312545795265183441559231072656804386958612231687587122549676153922057762471481210188241776442356 40635706223077135220857080145332874811295985941349940564575116160192521717470751015410871513881435444729394092828809854390018091046456423862308504277261014107052612639093233913472214942198425401694848623758114702216872745899487960121040813730919983021209390122003301460702929105389589267371700941296337958807128899) :=
      FastJacobian.slice_step (low := 259) (len := 192) (by decide +kernel)
    _ = run 67 (state 59746113786744161276128696168862697849564391421242082008728642680918790626493447068633381661779348291702772979334467805036530711916002751582760597747097425934390930409609864457514298701692154924404441273215215702376833121337270859970779989857527942694054543816576966476102657850350941808999326394213281395850408953 143166032298586631670226568858868623372508975872756180191462336192761640887334603612692977024015270555640266506017456855956874638116872376622063058651695997216361348639763013757323347749098386996809270609724708342216967162506140258795323098113753330232557023802246332651146886788953737991072722453318999926641527495 163280474739185111895781327636535595208221421541803021459097735223227347170664325682699846526963874472986824299473740509664724994451554862824955241327476545565100750597582941995927687946840529973360572139557928123841920336277660242479325788076387578894111277658294327993673522704027451662100734514636308329263049183) :=
      FastJacobian.slice_step (low := 67) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 67) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve22.prime checked

end Index87Curve21


namespace Index87Curve20
private def modulus : ℕ := 31603863516162024456649194017890629292389764807823774640038212775141695063542247363740338757380463438180122706898926267896756036298802571935817092037054133794438463395476289892263315133138140556305225109583189439529890053744899729555254670004279462585241972714108672099908549300780396983321884268706977169354650341773996047
private def coeffA : ℕ := 31603863516162024456649194017890629292389764807823774640038212775141695063542247363740338757380463438180122706898926267896756036298802571935817092037054133794438463395476289892263315133138140556305225109583189439529890053744899729555254670004279462585241972714108672099908549300780396983321884268706977169354650341722328172
private def coeffB : ℕ := 175774110750
private def scalar : ℕ := 179880987962299234423625642858692966099298222108740283516281501137469823892213413149484152768160109376696837066251393496840241886098453153059239293181994662891636717537681875006407930390319393091211846778950244246834156736834139711998651495207020232590018959635116545944329659698432467389929496274980032126558016271
private def baseX : ℕ := 7295405821748978247932959747433406296624817853670139192419328634454667947515647036962728391727123455465225585775160523342358218285170819307540973443395312734959910035809321086059362051496673119718347911738321506694263901041694309650299476869993659866662617469330966471053442049520093826760126472862477143966116784184614523
private def baseY : ℕ := 27799441361400395551330043335585939613923877217299765509003846365627033677702811184757266592645505217820740714029425717153075588064167530195371481933256173685678093480522871730470717919405951182176202491380250044293845443682675837801439498868940963577049413274311716322200593332659618181704535139592793521769230465438989942
private def discrInverse : ℕ := 30417406054047603654691003493805394609190126363425196570858998906456844447900720594030300420305313085495910053298226000205585079771710354013107548193760122146507095247561430674270707931652977181678525984124714966205354508215727063290811292907669759880628326202315097171233733000107274275626680526883749959615808496917161281
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 1044 none = some none
  calc
    _ = run 852 (state 19443862192655574313793715345072927437420742014209672355512354676647061557266624220873601765911188345538146354749878214360604867319003107536616643818905478454831517726442029773947470625291420632045743739362998812321529818850677705824930732804052920340552810353920434344716353637004515992873824235951295596297355495232970944 12523827189871482796142931979148346170641394013836876249055684016659626568288362039602099037489149851738926913894552118174505144809097219456283631287194218626639679513528248258537560074705649720636161113559133013360733973125071807769298896583887755223645442661399560024184441370444845769376217771150484505815625705147923536 11512000397871538782014159269982131065188582644256831739760697945911526318290955583573995485952646324790051515547517132254912975840870806825137768627195508099451200142374440281193505554372534129795657024873269743599828566708017176307663100044341093978830281068144380001000729072952817786046082596332398273032636140923920566) :=
      FastJacobian.slice_step (low := 852) (len := 192) (by decide +kernel)
    _ = run 660 (state 5371579426670793629113418330852791905918951963010187109420271728919241333794898687880414336769881079401340425738651219760424853127803173681106380729255372386189004803293298448064367486207723542635824347433364549674896343339913289003061815755225995571134066683663436261913107513215566081791688662009634149319633809026036950 24028605574561368658795775681906926924393374754466295349903839121923488014277216677941923752377749913521052358331778878364338568586253367138644457960207519265859289390268642097087267572584822838711385986487961363260358881478889850627013916063252276453996105307376145441736586074698240985235563750544196830895813143404651261 25006393609302679986774585074167148913628904403779015202459356871461042838943321434845365694161625654082942930982037413062008444544733845805515912496648591449295531480321065941028902676489415536701473680728608231502876636949410173413234319151417806218442836413150177588585564765932816016595965163789117680476184721969059153) :=
      FastJacobian.slice_step (low := 660) (len := 192) (by decide +kernel)
    _ = run 468 (state 17759837186370913085057474817844405747269953608563208910848489532449514167685582677746133146746354189332033781806104590273650297718283729006213060413802075124412750954099343377862218265288248112715545798210163831989476076300495617591307679178700558599139148426015410257356424470403842382213570445262831321582377730315998163 24470681498160397646446603145668668976043058157525710216943344893845291470228049712676591890052773376635194778253010407282661316256492986884785927318289762404769038505554812404077682403357378490113852187769271891922171428246158370037714037564903720463396504450232580880055229995647154136931548802536881308892115971329133905 7496780980347358802606220494714129709652760891997481531178692602761060318135026382433904588966052804891673907485264907792522346743476790950977902943514918503892262016297195034138033115305447150547820248604914068309005867010345945326104116124563148649694763475289186458125647768106067661109328662849840665812987825010940475) :=
      FastJacobian.slice_step (low := 468) (len := 192) (by decide +kernel)
    _ = run 276 (state 19715785327625340060974590647917889769556927449885084965024374270859779343912951251534493546803190666373953840782510229059738292787278089641657530246894144185542960236008382997496018102800620350877518469631206870350304745498614611561570288477093729477104049239638518260256219479249127162540030596287185260111267408610325704 18643760578276160872404951529960454964794182174293921053803963551060973447125077364723526456917205699388210380332887829259274749457458526185330288952315967654085190365754371247866003124011886504787945064045676146199497605316286898227809332357585411406158001176363639935748923985025495916836085549730403231267293765887779066 9868171299118083869620805047590342261090193630729952991879265914652364188175032283338235316047867888482134327670748008059292395652038548976336340278068464653601016862327518111609568930379920418270645731017758919128655299002391028230293954216096126167511175254157029052525478876294346742887975027641175750058850271501546339) :=
      FastJacobian.slice_step (low := 276) (len := 192) (by decide +kernel)
    _ = run 84 (state 7401491046627317710964140172187853895905991962366543964066196357053405348092401811992466417887165933322629670947156054928474642977657871589251214894990323493223597777639852458359867901462150962954408888974302826966840868792597740902429949679820661943737887681678022508946706321370104692530051964830216321006115620500772384 17599002694115862735791127952198157772167779984176742878295559677531553445609525113762460641112187248323934834038752389679803112155087324988654551995331339857287478995599207619219589436360369276988872176612120529021348207652982942781995597260712978515330216431363197915416145225112760209672864383462496553013331420440338408 1330136974878725035566891847208647385636663998304911805173561255437063269126080932866574204109630025557984723597146895450025696164762614086116820710956532287391153820842746838654784771922170665517248998019195253967118695576309701073183089775465766779809256926125321009567189967222500287917989832173513759782477554910291425) :=
      FastJacobian.slice_step (low := 84) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 84) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve21.prime checked

end Index87Curve20


namespace Index87Curve19
private def modulus : ℕ := 546062804807659212242691341354184661977938447105850763494352093932646157751325570990767064610617274729860152253483304074471522040319633211622656867100986514971938589472310878849660808475057324315780893342467768918471191462818882123651538303649180952143521932078278753833393646542096910516515046657690954235491430789323876036696269
private def coeffA : ℕ := 0
private def coeffB : ℕ := 1
private def scalar : ℕ := 31603863516162024456649194017890629292389764807823774640038212775141695063542247363740338757380463438180122706898926267896756036298802571935817092037054133794438463395476289892263315133138140556305225109583189439529890053744899729555254670004279462585241972714108672099908549300780396983321884268706977169354650341773996047
private def baseX : ℕ := 316235736996053458674591507072945866935186560373163572337087145399124676596626950124691039877059110330980058337800475050846607490860069704541216687416652586179468455457275005458231449092112393543515322307427948779700886093456860437683391300335462153170974522208930707791118713225112713611502099272534006611024000404296329930002677
private def baseY : ℕ := 198735674283886413365835380093279198192278069496989970992740721088319781016252368612704285797385186703349736500628340621691867160666722154747129747026281325170857739980271704597172886022374162595671034334489948676148918471551943923628443634584465726244898833910120653753055263357878419745217928103736206202872721398881290128904804
private def discrInverse : ℕ := 161796386609676803627464101141980640586055836179511337331659879683747009704096465478745796921664377697736341408439497503547117641576187618258564997659551559991685507991795815955455054362979947945416560990360820420287760433427816925526381719599757319153636128023193704839524043419880566078967421231908430884590053567207074381243339
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 1072 none = some none
  calc
    _ = run 880 (state 478903519428320602065472735576918688250093009612961570750967161149064140557057043789136812273001807002611082480257494757997003405403072401739499723736630306564824706316249104617298329815890118695602538786718370252789830056473101949773860892317599854262479921994357231681209702420326461929381566615073949206649622035763463225399543 471495294558127430586557825832390318111651609176040228576606494588341823556344572214952964302439858260746328036088260465994691216053447650707510143024818124355705674678392240906510512867854606707438783592899382816594607751174175802968639418546743974082387685102108288423508983509480463203652443469289232153512817250886783264601019 261206490113650601026822043735686281602367971526920982512536590295630726425428386858223440798608453434285449058199921208501706736218617774688198655008739724839066774860843441664408459754326732653436907279551155125923315241536283416384048269934084181817205905299860841637712787416813403817762705734091743688349928411974858527547209) :=
      FastJacobian.slice_step (low := 880) (len := 192) (by decide +kernel)
    _ = run 688 (state 253944920953117325644181419664022213529745319081595929662629211390128147923341534430984639910737549362600124536769586589764222477463247752790946689957178896448566364054059969377516362192976791429843407622819208508567429623055540008564244344348216699011486708997897772207271392332785552016547547984822612187143362373721860873737795 455184639961701300966597647429208894061268543660311607801255318871281887595138984683761775590674970015003871918196049079620560799509806578598074535358703409029893654015763223573905987805957161755235486138546132426116456408330877658535664297983404563520627545455725788782480112774004603831388838539242492798313768065364380051858826 275286043914837831528660010825725452535825618345668081464892237622881175634729931776119515592278245882294209392599692445028959621423371541500832084906794298124760914700531289945678390337463005641108785196646735995572645048767908499033740186736108696506458500305519051226626032033569249170718458513367247290064985323860866529601705) :=
      FastJacobian.slice_step (low := 688) (len := 192) (by decide +kernel)
    _ = run 496 (state 540608338673548972039945653260646425926788541768891965551400696139130354103432009187919046676019936627153044227057420384411306250690658191555851112833915722564931112998985651238978388244956107681496575656533224019272663682035473426617771384073800125140409751654024479440933278694714516015558298416469061000449754954480347968672482 279396669556680382603836492595259428211171163663840887120153014978048145408790933050789682780214658449108470067857743007830113726356979898010796141800086731587135977777906901547625869470986807537788188066424031701231650079310165322795317602658198439635982905024606341666583166506355499851327506443691205699097781509280660787509352 79628532455391263734021027427715689188013058712046211701093373850569545009285901535439280418141603287692724665115892440780350948838841415763629019851969302914584096217634539047724109876395307197445360003824102745974753782213577422593740774120722758509640622176097560848372252058761469592774686886076299271217106939480949343703912) :=
      FastJacobian.slice_step (low := 496) (len := 192) (by decide +kernel)
    _ = run 304 (state 467834460373285050113695009120052230023388524660853397140710008718042053355110574470528437928407916072510923165041725038054516380593394372507307181965516793188667689885784428817653092123826969460631983480213736570382190992439859563562420872546377541351977595210640153384434068899008695082178844577141748919399117231535668167527293 148865934859317403748625708457814794331090340003921040706429602161366530312331774531279051445745637173099288745064515083920376261473738484390847525844633590504938872160591568267837438929166800723056595569801436768169820661238807761749066174774409406776955802136296246793547221198267736152695697762779025120060742566806867810398554 439120442945838426022072632623135762010221361402333661042707307525475049184244212864042091481406999287031823209918556920204710356471574158896195889185683036581778230744554557061247471215544419186178214929066583797087079694867231501716186658299652648008750877853303228314830743030301518654603753807685894992015897606232361940129710) :=
      FastJacobian.slice_step (low := 304) (len := 192) (by decide +kernel)
    _ = run 112 (state 29091333275993969533241884101333706289982223874745358928784891143702847536507035892991119318171683431071345840672585719628037390695614650213284802812521715021469489813639285297244899945160029087787495976574517758757142619834378480117242505764401004130180446598693231287243823325583882179292852371040411780818841366689948354542053 422599047257822738482697830106852043777200688888670346320157626750313337532510712773492502174171391877490622688367601294934091869277625370916390951365302817551354231103809267119913762122258679972443202641304297240954008355119965702375914165723179003448310455895944866051196136855014748951611483828651980626623650891028505885834554 318635675832299694486376833548910192214131709589979175672488334797544892639060827046538125058238464302679347844806827542361636840908280173747895540024282817947173719240351936319709256697798097940863608307140483928977656602159000510311562600777106976916860838763288317700604924211616429343067742228323204050469866493344771944554139) :=
      FastJacobian.slice_step (low := 112) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 112) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve20.prime checked

end Index87Curve19


namespace Index87Curve18
private def modulus : ℕ := 12790429077009801728360559288539067337509252246560342433328209096184370953009298849316736954374488425997514346233339431336346460750406768715837491798106407140187717581079192489439016342232479794870572329296780904370907418143643083911146119906666950837343215730236258559693049119594505916893402217016501913212769513388560684388486613593
private def coeffA : ℕ := 5104475524953182747160247982427092932392650360997563952354136643896733260076300375811746341494970040643883904232847081560660438654210318654776537581801472233282091866387237475227462440593682024739461939364955278616182333658601278547768000535533100683094006835628791055117373910343537521843004430927004830633412532620318448955207307512
private def coeffB : ℕ := 12517005015349224006100602038697819241397626759186594863418759058218929485297452489454493008268434827103887412003521012897720785410734756573958676189916897461278709630458609709046511908599070999308270689161401884969235619364472699828674406663505026229923002659357687605142256593838554052560482018368510375010617308216559532272023807351
private def scalar : ℕ := 546062804807659212242691341354184661977938447105850763494352093932646157751325570990767064610617274729860152253483304074471522040319633211622656867100986514971938589472310878849660808475057324315780893342467768918471191462818882123651538303649180952143521932078278753833393646542096910516515046657690954235491430789323876036696269
private def baseX : ℕ := 9379407138273505353226580818828117657924828617973258283146259301722406084603411115303916368016890115849120863220432212067065895215266132562429338575292944556573264805780174364172099188583951001552682302266286508703401889238975143434613005579182569243407047131688960908344410308719873180783414269797496425689692772658635988046999166922
private def baseY : ℕ := 10018491134133766975953150927848230437007373403623256680824906359561096107051996415070985029563350765890654594535369867809014388954840975542723806147733331424367490203591946300554364510297069421657269137787141993387783324046527881690873294130935237290439621410344261686351203461634461333459853725417411944761024835633149505544895830247
private def discrInverse : ℕ := 5055555508413980989780609642824134298956602280656330452151654582674876687384650371483592180570056708431050835147898082611722597299558088168581181081318309290995567468650397021840408373789568575359368141167715862121876845113447848481604494097147054726826829236204976646635041684130933956109123342905264062838300710992202063281328072075
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 1096 none = some none
  calc
    _ = run 904 (state 2108026945097063284984674030186044155406460072408188983955757151640847917093468159191002425901504465551553801076725524806639611489753472774654940396176577423762557012291961044649792617820620139900062997702725041210745373215667378078456125052012379579018711120201055947646807395477882416712336436327729331927572396862207082126729540486 601805583355204482516441658230767199260899389179646330320406664958498821790625162200986479591342524156258577044628720323356083294335934165647838516439243883798981309470873160367499582152287933349731221772864215428923601072909411157447458490463041752181893071168406431295596297453867661105625180011368820199078190046788080264681592430 5980077077918074108609749773870718252756319136794396691662472154398853898925748912045920040189499450779606323435139604652318582518623036420229306787852580935922437537076442023762577834082672797369245018747145140970837283886938945498427216119328913285738848057147988155985243302536521113899910524692800972144323718961523062129948371201) :=
      FastJacobian.slice_step (low := 904) (len := 192) (by decide +kernel)
    _ = run 712 (state 10696291213350670620793111726772439838217215818772488336518655619311906030873030945766506749563343012030916014624853361167133208639332893652163877892336719131518631638912290347684475784849752578798029554706069225226622728268159414347341221643243271640525054706673274036417734302318772729416585342105024351469835667357188671053860552755 9273275438945407036501789479011144511278290257676590805877047822852531968460805524419863255920417334204166132489726435299116048589079148968815944136611144882759096473289088170811268582241545839597911175675425846786092572331651514229602165022004852594519684352514998442988058935728763213646359711171880885904385207137444921776108229994 4961827809973086904699161452214530935838388942111302131950503065676218033475962426397396404780018076170466845429295358443463613362844410300112232006330051414483335986687051584434540768723966161297724483289466726510273658671328587359087048501592712843600717296983862190695658066280729366666685118985141646929782044545063039614347075517) :=
      FastJacobian.slice_step (low := 712) (len := 192) (by decide +kernel)
    _ = run 520 (state 386636965397613399175853261662905851701960264150538561251350731073708838997902994717933956191033214136394656437417632639455061814762129197869129887423403112785415612520812589663772372041038268392501923286466376336661489591145503276657773863560400740675872478367177690777934606166312872549661557583778479764402121227692463587349138784 213260319026595288470723094816744191588284456538438566205194307305217268755207698968755727371227991834645429407127981581412424622852268699986672237681409636997103995911577866915915358304386127035783542384121771797963785061160204990948653238945795092298774059802461777340520739600174723001879539742658261351369179322838879344067928402 1651306558376955910313678572904994322680879499934488550082479255494789923647002695742114012684591574829189791241006792856532128383806771173933660073589746202622718696035745346439312584964283885287425654555176067981611268009107648104401027875010574755704332605262532543652734888013779780618257131043314652528774179909974775629782828008) :=
      FastJacobian.slice_step (low := 520) (len := 192) (by decide +kernel)
    _ = run 328 (state 2865260670416573707260646666975129707210313207201681629793706915747649822053716518380805121125997736347279901888928533563341298055568406668174639141764692531143031213094680160403796055467745674312948232538086110542353959989730261023777907047418579126380851328009647863398499639081664807598638991509535229683150426994970072720824438513 3358082164977949474468792167775050294045614733866899226065164601769615128842606504624572003749217943321053291293272675364703775981721710251756666983922985624336426490484627778083205529902831626004294681368869749395359722954714507343894725891450509266927089356142992810796453725205240740229795951212899768696107553532854781665748810925 8651879296050882967873734827679631941022525609953462143154810212771103077267424075258042307705359254632733016782794823991501722132201660170423140067877091925826545812851406127883696629941366001951403787030639670094480937893173522556166040631067629051992875173143288314801206979082360177093006767033331300766398746975828607720903699636) :=
      FastJacobian.slice_step (low := 328) (len := 192) (by decide +kernel)
    _ = run 136 (state 4851263215535626490336401820938221318119768277418532060998242190610841477283517762692696780909372889964306965910846956371250270179899960517609992636705707174561010259841964621051236389200606010441311586479244939600776461495764059278841874721738106402462824561924261614208838079839474480536810346182227242665042128759585326946370032468 10239364618825609104097379635495804395525986713261600257725018984267080229394489861529466486523934889812372956237939684717687673662150885953239982346598030663320190624251402565091272062718252541787958632432506658539843920433532626301542917772511542831117671196516675365252181769399403293121279117496695021661946081862209748232764984901 11792431565816834482263552509518650165226289726939275101938893693078494549875903461038132572262947268531078804018778151610469967113707680840920135433070263086631114755221047646611101043381008440774806638584412526655829405671242326194756034413977083977283457591060001947689000457265515116417954822647812865145483590107343505615988594211) :=
      FastJacobian.slice_step (low := 136) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 136) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve19.prime checked

end Index87Curve18


namespace Index87Curve17
private def modulus : ℕ := 2758366355633372114774781964327091331067252936126952785623162577125852480311285057675346186054399029471229206628954576045215406776202454225196217508994250413599335328097246059958407036956773601613388809846305737139499195720647863481133747313803792323378146129389132138108497864573534477378920437615157371263780006020901189822144345522953629970807
private def coeffA : ℕ := 2309242436989795055338357541488758159776135380627357659307427914205035841610189398212263774310705671021348813056951061839883920078086634284053071094770755502781332846729266239984973134682861633721656393336466263690996681211819578640720085203080037701452411651467605352947798368031600534379268713183642274404070043172576430497313888728313759549830
private def coeffB : ℕ := 300996296026083422378740143046074768479842296033016985183900070959563752653451524071466907266149362035770931017206662447430460943072928685902400164070430717209907228661533188309758559759461384971257545102590678732912522533741154726263788356341078667964971228726439594444107740601336847086462311665824736059797887338792343535108769430270240461366
private def scalar : ℕ := 12790429077009801728360559288539067337509252246560342433328209096184370953009298849316736954374488425997514346233339431336346460750406768715837491798106407140187717581079192489439016342232479794870572329296780904370907418143643083911146119906666950837343215730236258559693049119594505916893402217016501913212769513388560684388486613593
private def baseX : ℕ := 1416147850061897130088711306856063887723369960990518304082927873865231205526932100361164549390786720260920493384036213689939045621368524723061726446683019598441502634642886413887852064573386448737779629734452342000328146375597597821675346244362090456286514117433143854151374183834902108306359984390657130550791821850354594549433836031052710830240
private def baseY : ℕ := 1346950658462767193079980533103828044231350792235313854043506643318077259734555299487607676940342375702560126328611895179841914573726832621193467326014175661661314079211029970350948425713596759902461677041708036428006763815819002278355726202650821034956490212018141717494770459493247449881285637374886865351518826536796028645081142072537127848987
private def discrInverse : ℕ := 364645591298809681082938330095118004484393852280973085726533178709102821773124606279348072539472163749925840377287840976002144492233207260916700782938438487695175636342596220094301932262487479843927587470426022222410455496390178295041688722256023314564596462701388339073359431166798795430137900986251746138017647983936695981390055574455317308439
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 1110 none = some none
  calc
    _ = run 918 (state 185092311340584968355244782920122419632626965777760700280298194176460043236833380703653417923047231446789005222259478312884800165801570989778751768256840383251944473041329306498919832317511086347743667987782434917859068631146675647541880644484169082579272474004736640569051186910542667327714112305841031667000227389383986946249452926684558066672 500658795071283458614352122465565450435907360636811975544423757390016361721040521464197736161720579152966540092544830127949605474409100720828461885844296028545694823557422058204669593418542077726449686649940875777694114646070060244260709133373656724958271249333840588827396125745645326764128256603181867743612535944162584393721724898293997050902 2007839657153822428621262119924718682584370196876554525698109697109143543446959670629969782577216110227287100259983614515619059420394136964517205425203252799661006364126446144683493860306247123584701620321705057551998040175522201242683690586111107154285254154710128434420029247854282476482008665659082061949906636819441135682168820628087693943674) :=
      FastJacobian.slice_step (low := 918) (len := 192) (by decide +kernel)
    _ = run 726 (state 381077877128688473437022602468796539685721920408662773753390276563034653892123877476370082177592437659977390327802026599252492087198029370311269063364257241164691624442719647581055814237935738637756903396909099194643341136117038531603359949732867219717562578259593545053687510914287235976616653747519258597797323503926582217690216892313560840925 861242108494699344910766860078771010406755103562028562848243649520630691005570284257383713727240014319635401803765071910629917535664337104668555270387073109880617898116058855833121796460363107498937560960676194863720444581895481199611929776850883328462045124860270920790608589611225046984870941985072484416974406049449226214055400787344576975672 2490197905852621614425565055839925197679271410213139630081843193646584170624817931301629384759601554518672841144797656077018885164605535600156127042048656451651593857572337613304573293953129954019805507996131168884562657386583079229427041383671928136128616479642444700191595049331587646047583438549153105319416979811911305621219934370230140481877) :=
      FastJacobian.slice_step (low := 726) (len := 192) (by decide +kernel)
    _ = run 534 (state 890774744815670796087996426570736699736539256949226059599247668283061407371527912079601830301495062381608285881139006553634624713649814494508148898449916981439928379130570742684640567694740848224807615912798417767456065735080272839603782193952466332967098769797611937671992174532485933899857284674887203598239914367139621037428022231783467026112 629208673438507101962683326547062644860169149070216738640426500578563754912586269061487984813085472872183518814886743833018393361644522603161876722368078197982340966325325043013596175873072403790910784676137798280633347059174638796453860787232096420617319497599302346438656967628218872237553274476321840688095386293970330935916380813514833697832 2210985875409401284648218086884474987763171877490754160182024603671564893256840504728575300213246227412695779915220958191226204473912300608128119793123181263935891567862878497761427820222123269156440142320525136915546643479114007335489509951170945467268086739378476105490830947013556420840417096596859829589042979926194622179559515745630625954291) :=
      FastJacobian.slice_step (low := 534) (len := 192) (by decide +kernel)
    _ = run 342 (state 957878209972975039432072870895308444585092872325644457024016328929538609860242746398059209445210219192372289094679574582605722219060678900746706173363947187930519378749887424398016859807841878367816195244975679413136273380319787103121287601724633691958846805860483385432759616550272054290924513233685106055990706020010205495571964210939932765889 1518992358445063063552904061630738250299394802477575872058163001059305949919124801847878124566509436737554553799891707790209166408975701783444663388480548279886241197469154211986613274905196157800564188213725542697564737774493279929466816601308866731702158198633811367897780592277054205281667475411086017920597221532946365675254752853369348110819 1247684199763619497078158521671160851250783525973991166379055941540865305750825924921245069612901704750211295198446650976907080748578766436077419430071849988479197128737555812151107782907209535412136173463470052669612853563437784833220448813787314730983724182511324496262919048726660374151538759618510428077521600914327971084938230409903216221309) :=
      FastJacobian.slice_step (low := 342) (len := 192) (by decide +kernel)
    _ = run 150 (state 1594692670839760323961012235972091988068573356617852531476311742214577341108502183741943427115503061915798151634969759978010238402479847439410187736086159033362484628746055123290296547534453537401301794152974645108898094371724796552359686034852213035386779550205303944914670915817074359016956156945283081997640591378972263863525948151732472189196 791941739682572759459008890324721145974459474183339481983347192793639183326486311128673817719667421107021827843823729175238273868475422783680690241277543848670456758984275170918224818400974495543318546754601047129714986929592427749159859847939791896111536038351973862429198559328402348516350344157480635317455601509315263113672667248860789540249 2017968629141982863264907327755683985775975816489325836736402479540862110574572127819830146575754755155208595972148319413241172443829026521509709560745754767952009719034804656355572138009980933894250585922932555027587946363450631212238252232627652695963768342558315171173709308661908116849899954817691301574623009452939588589290782208610056646187) :=
      FastJacobian.slice_step (low := 150) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 150) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve18.prime checked

end Index87Curve17


namespace Index87Curve16
private def modulus : ℕ := 10978256719925486516221910596292358591277700676991230182488402709522235983851709860272012690303717321310050173945139778341316640738184124779467567742534481732369150615797117860043944328537723575175904258684480538475939928357314650342244769868734244798060600558909781470204432153543486576804975925887232270804134616106025340493263645531403154376003276263
private def coeffA : ℕ := 7911310759108450991317063913534426939293253203344515318359440280256819188583379086035624290454851033270886109012533830249550494661172840007068405987452340872490030258331908056930319606430337908966468471915982026766589801668129036876129206805806142402852478213194117150531057943184506838103447337674872820357348828387442105027671531215838995150287666006
private def coeffB : ℕ := 1955338163548462560848927864998766746961974612812953880595058769195671892124823956727216154215005195252314360981939595212657092668008276896153704517611702413251762807817849269309667960229012012937086936546749034907376143088101834428280712545641814145965371034685826440694610504511556429788297132799871506078755251655655355460803633212927399903339700226
private def scalar : ℕ := 2758366355633372114774781964327091331067252936126952785623162577125852480311285057675346186054399029471229206628954576045215406776202454225196217508994250413599335328097246059958407036956773601613388809846305737139499195720647863481133747313803792323378146129389132138108497864573534477378920437615157371263780006020901189822144345522953629970807
private def baseX : ℕ := 1473903821817303003247883170085863364790207168939734052653012439298775193255731814364458963597380184318612243174143247352693299305815530927848006939261987132901997351156674245486258058341342085435431804760290386479423764334228695624471958320155456292321694049300204998502897897071711352165186396693828438378231342814776846776447805186256401056488722775
private def baseY : ℕ := 10304265993306546868499848792606102593171442694856435486565045220717577694265806184669088316955760025611218189346571459597015772216433859013639435128278436013896610075484598423131212799332896350327734990951856976105485013480021859389323582712286545916475700250072672584639201314933769527016011250589395927993128276707932732386130350823910233336970726403
private def discrInverse : ℕ := 5190698195246915521478936503191703468014490087394426475352802397292796796200684433458757133986735556587640798508364057512646661834571033858442282760992823915544171503199875333294883401083245661829874205886146392729266573275189613881481220832421667479901489910673786606497826470569421901882942372174636532691002776773803372468238529507413827629510994549
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 1148 none = some none
  calc
    _ = run 956 (state 1487494664163072341505048755133203621533434971937450180671842567258917964117590249090932150349718742201451090052117535664671768611319164401927223928526299486104592120784320952415732708363089647957861172226951357612562610919697785079198211857038878338411261907829957208167150790155498438419047933391048641569417009710632037231245985740015671123304934654 9841844843809664979669284109507579213103683805520752577912613221001946664318123011137606216800172063302650023098381074772801002733754295610563400041657886991578248356439942257367090784945868184783658475090289287237046439132281377864187816349227625192612077271897033879698271064102771982046641111969430140281631596582143317599424096868137700443678719280 7869187596901723055524824669428959109865181124696874515537413657559959819553469342055198276804941786151126894361564391036573360498857142515481541611108981524512582222927570054987352636834722328806751822765385533551969459506897108250429016805607579638900992283367886587976308831417530341422536552578819181909966953031564419178290784392605541707680133323) :=
      FastJacobian.slice_step (low := 956) (len := 192) (by decide +kernel)
    _ = run 764 (state 25089893772967921559212264867362920118156734658184993113034445849761767588379886410807927840548538010679352480101625419038747588311595420913225236774659719968187111884629248643281127900296527905942952212861607918630276462371600789569719718538681487728832328267315432353519845255317072631790548485123124140621979420372188997443572976684067036669605072 6736140065718617985000266145631682438341071029019789980697082943337113609018069382094001369412444655026658727827154477656008078390848522190775897457431758375383966414318919029728666918654165302312003792473829869646009617837311756016279299511173776783652580992434322909796056914133846705606790325634775742186938982904228694892521194085970992073263715321 8913508061941150517226782972490119064465719314786999567928147490649466953313245392789061977508553627492565290038803098585244448943516240103852971164846296726998600059536784309324395662429600936013768672455200241812303718996705175122921758672749098133634174946715511695179738373127794918331789118769442414471081139944538181893531402166781736958231784615) :=
      FastJacobian.slice_step (low := 764) (len := 192) (by decide +kernel)
    _ = run 572 (state 643711180246323523539149637169932562627684631554299137253044654762760463710818882903417578732344268721906304546735031039097946485789521883110929926285078165761616391649264812320181788790070316051426649663651349705295312919059917530555720042868932866383734628065231509544314669256486905951093436361713200309163408681646766095450415112622224636323368978 6980787246995355344697821526208385616747646009806365469740883567387288326229758999599061361920908858884598273046639037549967785220337398984169852856675472888304324133740733495287541014173405772881213479360396497079177971684016830577648220993946336204197068149116936496863624480461341734218639556564614910465620655336860471880051376986339503441535840512 10853233338821741540582323702629628454135292584285334775542964362057642153653418846384929267942710802646000153776589684623415832190380770754104103407644314461227313636877395720965003674036768231367510886788368180081660880122498350080812496239029349424831067622392161863760708319377517163690953705095100288704697248224967492537612995059352760345419538873) :=
      FastJacobian.slice_step (low := 572) (len := 192) (by decide +kernel)
    _ = run 380 (state 4414859648372768883880999176150026162679923215920935474652969949350434297109389950674454733761734676667038281099083485319627293834679062163687807630555040320859474577221561031272974036866437844006617856285584292117432927541020575052139571854846870925018365860669375286022188453168826134371194005001584937381714265531107833659908773690514783671056468094 8713728430637737893353343834456153114081524330810304251628471105828788235564849141631741519230743663142300466928556547068519913564602630076377186736500080221227514225762351075475391638053139825452472214991036616280686411742243117458996959003948861226079062975806943455305688628307939613222015078845463870897929814380780353417056490078374501128835551525 1318395505347979753449033948299028958144232567825235240183081605582252540587638862832903852912483826340599664734725336775177530793627518971836732744400642558785451211480476878350591004393383428513545392077552400457882393566134050110811606975136829495463127545107527567420355306798506775570702717684462981207077675415189292650896904724209595875119674533) :=
      FastJacobian.slice_step (low := 380) (len := 192) (by decide +kernel)
    _ = run 188 (state 9366102345886368456141623830340581628640335661835587086608340720545659983068465192745070446539797686724838254079217473035376625772821993371214652625038324194470660757899191155677085148393729860342995069421928457063955468443731526054013190942197842370467028852148087419660109996551990663430820446160491290909546529375342985785399289629741451443331192463 4463442331773928059058408790122825895248741713089542726522961607588149295157653356281170255786206882195731276559684111079951517720975273204727809122154691521772486966198312571893814644232980207796600226946517289781059836485246232166692627577990943431282144940327388315679559468636863793260186634105622257989525441681705832689718779796135364656245804243 6171257349138613869828072746808659635565997784541608797714881008054021182902137707164135771789437586651780268082614051989466347570956854445630882433127242271799573144255783864541607595371634237030975994021638836766074081436546851894232400539410183840545913708885520409605720381352600848915058370789393919702799495344584035299545900078130105636162664605) :=
      FastJacobian.slice_step (low := 188) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 188) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve17.prime checked

end Index87Curve16


namespace Index87Curve15
private def modulus : ℕ := 7370857335265259544355993814012628448627033376702601004365874716137306990654363157043186761652579133611201894834578601282629426461367078658772873722969575065334796064116576552894992626430643024857953627888204121517153512809881688829478818464985393226413654749162271881250288778532817664488609686491512241200454697357928445818166159451404199928029920645300180238737
private def coeffA : ℕ := 3743564701258599856020937913126612766684077754261311720442432728771126025172462967162401583361424639110130830402142534678203272918081453572634250743977630934223966517270383618831910759023480670077048337893304798773399749668868779415337029582256091663840257866043578159368781569247860208598121359594675542920773737599947097611591986691180310250762129690656230485044
private def coeffB : ℕ := 2545610201148267126616922724091884029947377662903668901245887673546820982522127834576376590770938329697525840514596305219886449574453792906845427054077791793639001970634919708022011439476595680372950035002197855369109601956408173429720402438766491434492389184307259865990893928640404455735080271211566640526883768690733433479817845866250696418557988998529623344902
private def scalar : ℕ := 10978256719925486516221910596292358591277700676991230182488402709522235983851709860272012690303717321310050173945139778341316640738184124779467567742534481732369150615797117860043944328537723575175904258684480538475939928357314650342244769868734244798060600558909781470204432153543486576804975925887232270804134616106025340493263645531403154376003276263
private def baseX : ℕ := 4201378440177078816321435363765983669733251497730933201972695795174714921734070964823553948949114469760915638838687856029361709732690402269646917065181231353630002375399054882366977181158378754302558055464734462715836881117529340255286618451413852628746224886108743836861296501620618041999807664547996186746321343969185894318559942241390353561076691404799237934022
private def baseY : ℕ := 1901793852404479249966199992835579700406374251200953396708150220252563191647209236707282134263793008566856284255089297600651271983268994054351394087130703491015978418076098918185113135127924482547439457486397508961555924145286408370773702392906642579781228546917783075303624752774433859427438282244526122759762127275424268714871343751164838127991682492438709866349
private def discrInverse : ℕ := 6175528365162303230736932237397510067481691782215355175195735773704129935219762574052600036292105419173582079895012444622286695606373961432579398247311656394929220708216914661497196378928943902550523459526310783710719738746973931211310976800072706642031116154011358311693525606396189347000994927255818382866707285758955325456178471476795055625933712852403286207550
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 1170 none = some none
  calc
    _ = run 978 (state 4810221495486664906786883030025893328767666628634757211978575065034353382669471240496655733251330606386062599465038222678138593041008878810683872373714109067175279161208306764191044273733336380324435516320273074599826386461910915534325685785128500192144983934727101810432966100435799752846278225082957420274298361798648439336246674820282447456741274161475369026954 1684844747517283365762857115259537189342626414357848005286125200786757329898485239583154432460365640039191122754831207442057620272581714523120601377093823854804534327416383851345091251135173309875726868426971028320857704644210606154500730199086382066477352766734839252397042802293492181041497327575266104832848031961973557590184262613044753215302919162425419453392 4796976975780380471437940825638364021323969433713510107238181427526000565012474678554073068274913270782467386325884917549556900672494877146256569469150605255736703215317795187990463121874740749214082632891714644753614676445623757214698513845989372400977994479975583101582303265944456449807792912146960268598634483234061560330040839837186310588329382179079713383634) :=
      FastJacobian.slice_step (low := 978) (len := 192) (by decide +kernel)
    _ = run 786 (state 3775790208818418516452720640493528265071483455223170682657962856117551218448118525351745760572153805656299393434407814375625575474225447666721750791515156271593739389678151229444894309872116299468168507672682480126382005971647289349073724685510085670190661665106179229142863163250675685171155803875301165616717021897034132434344888433812538976530851552047479536713 4699756477956956884302286055972374328990159907896128799563649258997133503314366561573890193294128952061067313901837379938244459091457556229905176172873967509142229009145550684131557071479416354109167529568046517848998365122828230577396957465168609950251611295017734893054952470919835597383680124129461276836408694607023933726291552354366560265008857736854600283465 3688469764688828713298913359794667457645220479548304844308845405164153346034899591741238505828290690696922471438993874859454582426006307248665591885266033066832684855125453311414214712485996320094361404416587159301846115195565371000601524052930999888018583427790429021786071735789387748179404812610128994772446445622279300140958210434954687633791559205774643972358) :=
      FastJacobian.slice_step (low := 786) (len := 192) (by decide +kernel)
    _ = run 594 (state 4856553959314541016365558438796437368630042285449825842897857760269414342515567120083130176184324789632258822470986880213209404752331080955498919607061883118198503829521778771844278889473650193173346659126360132596732397670793172186531767525734047586960538075390069119217867476504215878893718879643225318565534151364928123304466006566361075421963763171037904568898 259326397612050167200960403496666525086523440948162964014466109098688779430769811300289002113744703034495772950984502958873816115780631182248803791187876282576473215767065678921368439475029996207628561346084117693114253567499188579597723603729928070637266031382814990498539999369515590113456856977477645167903641758946405887794608612306864705549005578203216889308 6620063331275638453577916810938164219652993391963631262919174783029754433433435319903845540226066064054688966139164145682853975843984293325749684135400562022699393511100944737807910820314136136939834298909228188251825395137595285603822253609568562849481907904434106328281750834474641601026275942141440526436347059457831950572251016127913487540666392604621582980334) :=
      FastJacobian.slice_step (low := 594) (len := 192) (by decide +kernel)
    _ = run 402 (state 1410113794500807384375004426620052884926445315610482564224981876928042555516887783392917819027822989253000323901651015319336349424517965192155020869767872244085641034295527303558469826667462834558337006556076895046796258467444431725921226585678827617778520015101070218945574108021780128039951362292278242562998613206472974991072058144439307497001252624213854628685 5705422480247223384871205862204335700057557905133465746136764961345444096319689392262419860382467196606396147971160451164413489413523407531650498296023962148938599571139660160695423640624917223401713870686398250280706351634910149693426802615287957159084190386958459873470781672400657349648072342150750802066619017150557326420647920289246625609504663222412122847239 5846103472213129297557895359690737799974706419449482977188617237535307773897760710416159619667292189875402890052997158005881285966888080223886207261670497769257151467711150093724158316508407722700965921246880826388094762237880692933548204710317978243459540111876531042546610752550238357867313588690740753419575331844589157936936627291468355770131861460518336192780) :=
      FastJacobian.slice_step (low := 402) (len := 192) (by decide +kernel)
    _ = run 210 (state 1263129754091860091615008958709023846897417848429591138871300635647491088614186371098166905747540016293887292368622742780885953474630589970913848065552038537067791729230989899715470555988635457432254143784448070177529424525254163339771780621264584277346675471020861737746064886628267159376570785114300123064363261161835249648287502163759334060033799572919111190537 879798981418832052594122081426804753479236464701520165682902018836055564819565044859436435773224472783174038943078701903487189903218485489986099625861961379148535258768964361674953674603489001298779391684607963855161309649850938628422330822873116762664733782609813087647766261955301960877091360158459652555859379968276746672014795581750335623910939198716448861563 820693193586597980521306759951085256576848714907064983276475466778417628848810790466859508832919114861695967498208787566568773382059598408259083942078550306974307441443726951291486689927986540465266999101723482391920678736034433233166668490532015081099259823838055684340839259892005701903603718120648551896040696961590860406579375648206182390747700497380826811037) :=
      FastJacobian.slice_step (low := 210) (len := 192) (by decide +kernel)
    _ = run 18 (state 215573438252274185330328026788528135185519215386892705460963129782514773688759258445329837325966208358966004827968043880856518639779845678088551332989576876899499566658882185176592135766689731942844176063014013264963307404950665193890540020856905503651679261996078915871748010270371073362544730533975046168795097320690217019556659091307373914644543237086505292118 3836002389410881354962312741320746276584800546798963330250965514413113946314351075575324492126996362952970874232814403244830026293823218922248942993531929360621601687187239095500014057268983644904242418708095163877835467226116341278570694146266249433017907225831271573280358165100938525585672575355144086365419882774401794893754880937195294555688963522319198209294 4490817112179201701053503790727577302420842484911824311760197936685062481006566753269414600415357653560990166266087687097956388861578459108207825689258320777359995806032301303655377839977829253922539939819257123315443482177219412610513449510727867860204341090872606362264382369071328254467079870295996946403215447128776294809464392576675233301686128356398528393487) :=
      FastJacobian.slice_step (low := 18) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 18) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve16.prime checked

end Index87Curve15


namespace Index87Curve14
private def modulus : ℕ := 29483429341061038177423975256050513794508133506810404017463498864549227962617452628172747046610316534444807579338314405130517705845468314635091494891878300261339184256466306211579970234257207179267726528853047451401549005513689972880211229911477524225524077883367779344588740957800045699018053174844745622397600246838749969051149825559487645400620020969028768118929
private def coeffA : ℕ := 21747072180670410321746545890947794510018718826588519686929830133825748127710504893554122515897887809145904082420636771546868205754758563336877090342893874582102392454670165320250674755459980844572101101047505519016550010385367735925900977739112068194275568812264310924920144722366071020950045528309076154384916376527039665791640155940611913324090010238626665806518
private def coeffB : ℕ := 24799744150546156836264005415547771904746292367211074760575404656565963675687860715452928043206541978684170614318515988559841238838459611567202346764996630208551376576448226087084772871173757329564515335417626548651184261581136069882389094270613978254462227267917140066803807829469010285181502770919675960850646320416241457217258122700952216671751893495518166179513
private def scalar : ℕ := 7370857335265259544355993814012628448627033376702601004365874716137306990654363157043186761652579133611201894834578601282629426461367078658772873722969575065334796064116576552894992626430643024857953627888204121517153512809881688829478818464985393226413654749162271881250288778532817664488609686491512241200454697357928445818166159451404199928029920645300180238737
private def baseX : ℕ := 15624973621312388435081431176746428577455396362854610738914699765364827594122164565000484186124297781679858635945168688982572733744594287026632174465950402533658045347525473306795071701745122169115202065000952136732646758423776390001897646921606132790626160169086140857300321553270868021996751853915277845242476739507489543325825960273816356456565387582931299986271
private def baseY : ℕ := 727655014920250894688000614583333605990110962034103560986355104922080454374138530139887252623597219654566699527061952865915918126888203857518953768975612330326592835914241393827046260253635603822500033623475822265478237408104943027405170059072402856860937994604210767814343120687601563642379971505122363568323510565415594788941782357283556784033642684092167385537
private def discrInverse : ℕ := 24800439437697000526093912197346152644784757364951319463876550987630600721629772475690519167280452794814542580736447678446150469991611071193946821408915658935130262978469728000912147832256113078769048287682155972367098492680841666044278758122382217824160822219489861874454099043567263335385398644523272011974013356343239855506504337365939519874664949901398546878107
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 1209 none = some none
  calc
    _ = run 1017 (state 26258106708837531637948145772658746800442193993261134611047178903720893996215235711923147785218416307242562719285579251195992113932216211200107755021330217935512355351032210267741765879852451474354362451642470794264239307007929754322028861454231492262313981672944078964819740277120491055119449573742381678456882389246716465233521026204170801663528300150710446659175 4188489821203206251239393006869040075715259132751564255511084837170046305595278840812431391332115676739313763856898344255471486993062593006952630029193830853332320149296553426228714352694443881529058228464762275477677113239878961983722069413454679814034158097011351004669118634468514562456750684515473130122596767517193609479727318852707419990805135325838025013841 26001589636803111083226999750612608071608117286330030862447470040622613819460447684444310470239107507846812906385680601458631688111688829907208738465260804939954606413705155020926047328460498398023122381161215925607855738911124909053225390271674993343414013872225784825564978168039362549032310957605692826701971626303943936821514965354089782898642742176745255206784) :=
      FastJacobian.slice_step (low := 1017) (len := 192) (by decide +kernel)
    _ = run 825 (state 19609381262056294013700022020904623109044194558747538167185634141875985801763258467578961691947757431311303367116489310912535660743232128602720520373634132082953232378413383040227759238181593378282683911093729590942735096306427153170098365904774701447997889034190074963252067402279735577216948114143599375406023271693862705242962443625293518023135191294466382603256 213673525944551962890787603606997316600595253302430043472558199789551824902131493214827110025411820678919221618434567073158629461186060896206061049855334402642355547043702909981219633300982993925138678249097610564031361628548261674745509159295237932581033537505973119833980750690497862171007606087632118007082737929260640775588804786962074988189230850241053655197 17926922969857194639342345134729909734086907323245733380654553229091475680847470432011554474970691784049512145947199335213292831275832825004621115908574684955573732960163954130971734840516505458985682511252688268402911809749760668170948275223461499543659222332196688359174507322863374208719285287464795687663804835880808657994434245625656957338476075346045966951894) :=
      FastJacobian.slice_step (low := 825) (len := 192) (by decide +kernel)
    _ = run 633 (state 15756686974432967610309802709896181172024555555676171381900875217804201335073253008160119158750265846693914777157691260229925960876295561509180602527200537654290873366885858680996399010719223833666644559945259348412093868058402316088431065092237650662835718120578650400536583140637796787340123903733395399897074752806687567126604839127538588045110627043802053103423 27355984215845142455592584769803415139528339412882382038360203231077095466061780325872575194409079736942325765156241977313218519632238410825867515514761373745273829005956800913151568326052919296018798512494440183169667387358965036171393218268206148954637761942607046085237547466817731972750458338595226140421311836915622662403469533526006205171228266290623230331933 410655687140771740409091963034884070699647876844184973778468704208398176878344505028228828353673150739177200125485579263090663977304805460419265129075426516156859763284874800904844328594400979597937749412881540094346401112045121171534665934785228920088920278154621504594241276998556746893536945968834116515483010536044569362006087338633172972522679056190124573935) :=
      FastJacobian.slice_step (low := 633) (len := 192) (by decide +kernel)
    _ = run 441 (state 9154214378336327693251064102478583548218570174362300301306639757631136911021596294868382887893351951737407989451614099456841291317192387888362345823359180694574666634421599633451640332718204772711723345937636625800822812032760756495587708479033121335395209751720817245053973056409591132041070936714618998689671992013164246624718273712212193287472414933676622870480 19487329488405688716848805064353543996943422921664800813323086600242613544615883822519194421713116587734651146498876435445716690728433522836222139428510553482764089228395887884961123519973402177578833009157359098796313474306578025814608207641661300457403191258879476262491929770611360809182501728569840149879555790077178727834459562258475750591271765312187045172285 26316832580613083252134077694467713214707163317302212752341085331521915508143192301742605521851945100809087376838438265499667432151514931529813985701276830104001042128109186520919607775350582296049983813317384953616394505099652231564807413645168346994266521765102817030239653780303567638396658141151372270183504411978951635842009889301843173887103578574685632044479) :=
      FastJacobian.slice_step (low := 441) (len := 192) (by decide +kernel)
    _ = run 249 (state 26757202788982499011507239074014654841361775980512611253214369415064276254791692719635623383757280898175479067245159227923547496008171597021097318551962279095640241573404011295663338377195085382386104549910042989400768804234216048065423914137125098348064790174720375343823827440251767645590334296690396980930291284563267592204334680084277632371775820591160500824933 16111092550043916969055187235352617097379327817132789648154251993035997634184112430791916128331104381701867288897579551820028178117964459049778531298119308655960392706879515650952897023062830048650007852060799702249027105673087990145697963622293198485595451644706950094616950240145989387964999934638863061976875925039863732831066058499668859088525237811643602953703 23647938561229250961879773690369116520180077436603064498743332705735360015256645224110704700860527112189416133471741070872791609039936152900412534269201977325708141945957354356354641232407214024438187631920890888726801506588408540197286023143403847075858776667648678262205406797580046816169877932386990597478305166898375063841247550215829475462806251963475614589083) :=
      FastJacobian.slice_step (low := 249) (len := 192) (by decide +kernel)
    _ = run 57 (state 1558346327649696834374081164763121200431962750554000376203011879548965249966871304547621414648432854173429288755654355394492715880737532584467491021263336117428183647717159912335614153750776746943276877144228618525466715618155415423040888733046647112967727664621893942816603724574143275721712637782916680738673829415610023861085258908813849192304788083247968777241 22086825479953535715154540555858486373459981104887042882070836094318833231257227224867120043435960342691052002555355190230798407369859407016880672707151249377738261962943295191777508295122698293860587422344819084823968236142837312458602987015980959024260308555949910658231734647726404741850145047746550527737116292128817339391982664527288169146905106583662341439819 21169010880461121539990668271164298908460406177370736436025243867357911119479070680235977965688428939562852605031881727626503618504180262549441309739601301763027712498408322099858528078066426774012638368989609276442612085568680333283057196772089806997243840663901855145488144705030117400949120838307726146745870727050232438113054699271881180867876664690092836764793) :=
      FastJacobian.slice_step (low := 57) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 57) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve15.prime checked

end Index87Curve14


namespace Index87Curve13
private def modulus : ℕ := 5766716779123507638502769264094578835588565591172291126019685037507148769424856570019417280409219336659289639537963088758891951974044022738697371569861322994029399368540432419543657529426372200191545763227670908908933505468861715421143912945732063152440692011203451638680759703136435399343929581170435796847320501057350513357326202505617938062337794907828285285563149477633
private def coeffA : ℕ := 2965750552978182489119013662942849342537793714382323365736032885374286530049186163461874399958676664916321199956902724853399831812947863973944108072200693721439544222220510405892895502298113252005599817667078112037093109766636509352445507466753476449476138792641599169916645352581403432231162550412373042357034906478871707526117539544177334846267163979501657640200138580756
private def coeffB : ℕ := 4009770370977494235328868316581720951416203591287104702717441594133790557071264390425258300599838209762014572215719808109705554245262645952424802018988943810384390152029111304706463140766888458941110473321915055426721298851847765357435829497093077560674503469588567813189179439289907874106903573491055230909357272729356021544649602386499169806128272544568396963431231916805
private def scalar : ℕ := 29483429341061038177423975256050513794508133506810404017463498864549227962617452628172747046610316534444807579338314405130517705845468314635091494891878300261339184256466306211579970234257207179267726528853047451401549005513689972880211229911477524225524077883367779344588740957800045699018053174844745622397600246838749969051149825559487645400620020969028768118929
private def baseX : ℕ := 2402970020129152866880344921790836227603149563280074690251126218848878721354843558645074224706120751556328120882575036822388136423925135888060205663724261901926068245141345561030503753588784752464449122212949370275794045322400853809305551392050871484408683160440438616177438998680608976369752042115856585729747144990878918838788036030916595760006948863561709589591688214015
private def baseY : ℕ := 1862807820499591047743959220481011441908892748635699527978416781195973073775211973825679179512203424492367478793573479681834996702704166445491111079834234602808937062940107992666932992298434420782635961841298082186154660577197456017229080193117041936438002041922503446402335006935118673158286759564407384567259083783124847055626236188684712870636489001447519241258276768033
private def discrInverse : ℕ := 5349974005734909542492098960506540752363439361907497660574825200221592528290696931641760920525172257728340829557297380948747817864660521821346804248009351574579111969456915567461978531521031111586142609260046969299563045882514017177023199138441874959410616599232467908268911004153276168054635945487380534501322149462212301515865370349123602136359623759098241698807519716706
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 1211 none = some none
  calc
    _ = run 1019 (state 3989948261667573491041479428601102172373569081272902399236282408114611703144294145378333855564434338816221427276216624454884816558254869485454592326461073908868432656913881406006326296786997484483526771043435303458993956744581488091040789532505507434049482940480126171317164591730817747119789808887782556418651013849685894277064990713892566082478748467973726572615335784630 3315385287630064136313804792217856808918985809561352152171096263056873909861827084568814137832918055679909076862447739472462802487969600618734552957123605537764095748264911054242811736297210481407414654747085807026207784263016452014764941084063411723469700590853492104711076293074028197436817831688557917566797689991597636632911923632789793773228681908491558158296444204669 3125605432806663768750900704737782649142685983195734805072722438189736051732817041755356088284271036632448455206508934098443977940500209054317826816581223131678667204911680931102929444690646453092876062798545265762946853168792239199870789113172509979521784768617133167706776956417906337688732941434701575119570237482315171367827906343133527756998234782399209420424067899153) :=
      FastJacobian.slice_step (low := 1019) (len := 192) (by decide +kernel)
    _ = run 827 (state 4185453619086259865863715546275933699182982128498828059974897565519414103731085447641919448744807926169451341569132168932736533712452248107363183863222033320488751976937840911917124106058654058958049590702479137461783891887145033763304311659705299091994210279569703521483765692983033748208394495557854444858070902003170817310536300892113576959134372529280097550742622493016 9648269253774294144565394245096332267653792713171113488329273203223041530580224406318014002808952358466179626478407212329564889269530474685627685955272407754415463202616921735911430789105593325185367483936824362475044362510704894143247664673450770945098405887070348203999845623551986777266771649078578804290909118274021968825930267286692846758034489507957209282260473941 4001245347040693046530546643282437500734672164674013539715021539943782078246753450603842831402469812712066876917093601579446347575003713299503764178990684451984663599159802683693010087565963808422230099621342976341459350044515808098110962247372713065509511261526113685984239978996714979165868813502777084807694978818887791526324998967708029621594474668489936592989156107489) :=
      FastJacobian.slice_step (low := 827) (len := 192) (by decide +kernel)
    _ = run 635 (state 4358797550375821832430912064622402374837967340043336275857882634874689171682257119189471762674092313045278384089775364800589476737145869448530526604922801123916856598008091481881090682235956120859444039331211151228322605817519269678799617469613857277643476496218137890570834070569240967889472851470526763504243963305422816006188701705779663264842977221102034834680298190886 534113668699067733056120032101722774889144111111324699319993459470164219810105245482572548247046452881553885860193034872942581344172678109772526126787979237107321055735247316829446138965840735480265721454736547626627288742408314651056791802814519464740693010337415850164353386187522466232174031938730895888647269831978081276537494158524390925432170575436123547635215447069 4333499658592899554558629431793242968426157018661246134418357406706477976150039943416620803620442548007741056490879973188406690252318901859837633767710592066768227351356895233023371887643508985838790149044772217404248503242388192973064718355710259293247414176927137519667499561968256816336174398955013410658999997532989829706381783703030987670242118025021463718991230158294) :=
      FastJacobian.slice_step (low := 635) (len := 192) (by decide +kernel)
    _ = run 443 (state 1269298189504117069706329343950196488189108851262299653959966466674871556253925514095874794581217543901138285473105065678200269388558174165291589923736864566086305247965024665915097149112162175555680630406675464894167730402173062237222495720304546296382361834191075656304952819222772002760438430984195668102030079352453097853209354558671983094799385706528858890125818965814 5220061110701996887801342290751337551313077405138964411955304202049459820799611107760055038376286620203279476723790666681970994128575094920541919261676712854072996586944648971399994695722979960142439113549381791322280276283464513468388016018662888974722132444033217713060224648361210492247072892747368649668378977149258078528779239515444609432366105255493846779395642388330 1717828892091365846684076064892883682017703463103787282882517153750855635900153818604393863839199749467322311341295338025397093164372345640643124462441044704926432932263135886176877681108866861536062170592689906124832998100579775014432993098143581263910023484421300282074223165849707074820756989259698694971666685325823288117090889397922707220787155999202539903183753735166) :=
      FastJacobian.slice_step (low := 443) (len := 192) (by decide +kernel)
    _ = run 251 (state 1875109718772668837611837962830220988161612329982467833010831951027205615680093172902818508321639963666911244398531828335684897980610984877995993221882983321462986311752534872768797716427015177289564548904996188659891813617213750342424597394395438049675674974269669460182031694598065834636640605408004562549754992311985366101155385547738461621787470890634481547247483445676 1938917561546047980453473566451189445118845051889576176151865584394119403855487145806277002413169221359250087600703502242575462736426358232804834899695486962367451842788004746797126295796368209990250582816689451012310680811651414053204783192992591777476343346307963417074373354439223778872092294837716617608687063192329713605267427404751396471506137147164386340020418107089 3155048624547084316503244952260190382546748492667562559458782761822994676097292736064903780559671320145146884991225587294199063064071535290321754171904769127590465298903735058549314981631020502743179568009090439251576619301748433183682536225056312539023675049641093962850453589793799893808342552063003356573881274612736056806518494843121103460918029871444613365550135236876) :=
      FastJacobian.slice_step (low := 251) (len := 192) (by decide +kernel)
    _ = run 59 (state 3254882351802433292007994378303510468065376320302873840233579237406184541201978761138242865891580467461463824123749011909123082809144645327074218690072471151090900079024616945751528035005973955249900437841341164174597836577440926077867614105215142828628658008366158245834085965696542135439634009816908310271458704003766027456765883626016423445342009917570339614800586336806 3835360785735616866363405755595642862116203644029489644136584819905512654890775515682741373306418852152611532874218769555823757945684022250486010211177772084662483456951786703918531112394025360861123380997334844416112769207612710571529768142475279590841078566297660330010727374647105778410767083648814090652007339268524971015196457078637174425996507514022986295728746938003 3193354401731129363025943148932081187667165037260505545707879105355613158368816889947470462164263440459408456736209208095228792923242858348837282507439143972920288392570930568244098635618957595556564880005162864243443687054477396044306449535736372243041581741270448718811693693872549468003374587407974430777780879157600882340638088631446952302549061745690025778233203482415) :=
      FastJacobian.slice_step (low := 59) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 59) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve14.prime checked

end Index87Curve13


namespace Index87Curve12
private def modulus : ℕ := 2439321197569243731086671398712006847453963245065879146306326770865523929466714329118213509613099779406879517524558386545011295685020621618468988174051339626474435932892602913466967134947316873992399224305228624329219576860969478636979711816735899102986994166472194717723717317437457043386736419436648335301532551687943397129201251010081118901616119296736326707762862783789261
private def coeffA : ℕ := 582296216438523914777137742201858317367400171206765756046225522421138694869527591614530829658777590850476021183454889789370979349034066318272463850600096994856641573854134700234291754397812371023782645521977004805247061683297643784679061823127032135248399870192237900691555011153989553185600248033164714587565558170681842179583073029676874404603423919681465745168009537862762
private def coeffB : ℕ := 1805140744585795984093594357453343741400257653371981387491357373566068716152031169819478583766509455407706196632615177530434580631159077355212435896848184935770710999552978891232501822041440264457053689186977540978311722766420430941662785394824029891322479716401330161907628662242391020166813293326352210383870570620472536490124432431741861800479853611732461909756393324917752
private def scalar : ℕ := 5766716779123507638502769264094578835588565591172291126019685037507148769424856570019417280409219336659289639537963088758891951974044022738697371569861322994029399368540432419543657529426372200191545763227670908908933505468861715421143912945732063152440692011203451638680759703136435399343929581170435796847320501057350513357326202505617938062337794907828285285563149477633
private def baseX : ℕ := 1004276697231354840947425174825671830861329865190036441195352736848645859094135727248175312299753550773735343923069418933841707947143067233243354804809673349443577351204094540086340045615818475134394321279581250646320267958970032999588353699737744339102700747724104314160931729650437329278828250388972574972310121340470995999579076711078497863994564702219092349419565307306141
private def baseY : ℕ := 592170009830490926735966043612642206408059233278224468157733404079117173347611716741604743777894740790630344863965913459883513918368475677934129720030265607697860574557243277576992062828222968948944400135342905222841675689151759740714693913141954461319592001102361024423338984188466238183331351010829944851117345967461782778756911416238894212089210619156464715076030519224292
private def discrInverse : ℕ := 1516861506534569581527260550381576402051492291093756371143378640995062386637164670226449853425910313751869281914105282402846952736099300465436915195457863792740106484717409497509475336627654561620532637469831640352333027464151770923687484996148984246580796842129083459588448789501807587497401416356318656760153667369829241699481636268516057695913776061211852105105700984851343
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 1239 none = some none
  calc
    _ = run 1047 (state 374624183062660410716208995311578486321400880586821490524795712267902980198382365700782060154381253318014553094489609972887424516045578746568611525488376404725643109704079494821204008011289254253774219102962991133157524475481458318643056291603719669685947712835055975434513721892022712316783484371966066592480334337755343788681500686278982191464539089730113368569678733681628 1523573143826936433196326193814026208426596439268805470584292388579893784595712928545780816156782729856652868603171720845852667995455142969079235250299763246001719870258579298728220887612866795184630562745616125530335808825351894062616929891013260006656926094531603387348567706989849687142149444873575071295337293141489223007393010924159275412816975531712626295545474446236149 1735724455056138347808145878127708787280619036946820844693229844191098675077746117566742303993326673482975618070562594682113966013984715045329757244210324291825052880545603663807710810712397920116379156330201135704765543402135465313538158565916324911132302075733626738648729548524949955936366825277891507841372365690921776536482473179401206716081515599515840186222004103704944) :=
      FastJacobian.slice_step (low := 1047) (len := 192) (by decide +kernel)
    _ = run 855 (state 2343443777120438651955565973246514795748749483259176046304860392021198356882643149008827851191067207170783681620213282842914935489237392984502329804470309384859811956451118920374732777809968983871729267554475719703250634002908417874330974304568298123919461852587199029165975194885507162738046809043210260505551501934685648116409690532509545057298236392073625168453912943621570 2058304490943692510213869502798866876661338225800041644098934452265722989359662541023724589974210507744389184653185357645011194243114787688481791750619671803036352714140146357725418221573198652092907365153616601188364680475636584903780512439953404246955023819042263821533060515488485950404744521555793624189589369769420416296070348154542009424477302251209592484476839254475120 851326163557522906745689895156443149642132607577196112714042170713606187464434490954033162782514534377711383608503981825370379506449551764320751856433078114431740042769946318089725839529045124092568812860895770075866832972373234777227910631198583257034815244005331075718341487772703562316372289869115125721607752347548941545078591875855046309758081994040235171411911034614015) :=
      FastJacobian.slice_step (low := 855) (len := 192) (by decide +kernel)
    _ = run 663 (state 2345982306285429617901796219947522802970150381860760362508704068548084318610814290586561669106560249093299821381872062881979231681751934228091477953366622354969113983196757668882254242415421225162891143209077315955168961328202288215484552090014658072761936308276947073189974525113932892407375744194226272233210009050105362185784772498127405303746877091549342661398211007992127 999731535723874026695323592264550478558669325330141488308003555169176257797023582212852429912698480634493063543857251599959793573111123003014900141921987963930947139902230431147052827001871819853977904104983069053523799793584571440443786257199575009841703260481615612890639839205549629404613762978137476422698232258426797437019090922938426142017821537758426697677161579591693 1057163400389001719087114269655403075770976099115194702842423015358581371718981680797822126080539965234604626456353663680790121316050815969732746550566904576563407275106170689869523804435183228670794747934262475813163735949013278383799184164682831278514062395465149159071884521892411312366335927166199835704820745320295406415355538835808213900455154295518417404939598627136389) :=
      FastJacobian.slice_step (low := 663) (len := 192) (by decide +kernel)
    _ = run 471 (state 1493760040745468436542960324889048694557140583121546315071730862614460795445834050625791960772574434534668451535371264287571277827081753998063010549825671861391195755455262180295754918407173002209493357046339290660750625686311297097140144648806051438675602246062030362434512861693657102186944258815759461426243916937735323233568428674526252284417471738452759578091706556799744 1960680670482015668366130690232138356722962163254247741269744064625546462395917555618291767194438030762755943519935042558530959751777555432170092912049578698241191645665850630891543667871502346483635383408838823423106748177793231629145944484845417739890928569145273410753546929863361480312828259213954518384791226469471832550110725119648695091791426846800387630277645515469542 883962595840922803662692035776817262680132450689211924760976631308043721146254056896200566013399320387147978850195552672453338962094378500398482090171106100300449643733469668707634615246341522479826945300033891350225809402961809360016169453500951071708012078813447945441305796094554571365553239750209362104191512515086750569566701290670858336681683110646414119421420991125128) :=
      FastJacobian.slice_step (low := 471) (len := 192) (by decide +kernel)
    _ = run 279 (state 325721310749868774145572754826308746620205951179873199575915341085103615106054492400360849900907358732058514372054297832827641442592938769775376405283773062235063828007679330161582752300176961554079760147845902960707929500583109071399568047784007846991610415398473830643256065274386165187539108472765465344787718819618129280538675848092673451092189332831442802703899068821388 149217328298136678951172450770633568482893326871011243633909746033221108758038919571441685295288187168239143773985360099296428089681233352694876369725877032435396950789857188106558471307890184560445054081820676661603386106774386655383989649252203019380880869850278234829064839581752871368633345518841206241853809346270679560407102912839279328629773208268491852170079598781629 724776711732401504561353917689880379839820151333051009568916654904685451844546241383305005206503781296059109551403186075305920953522033988634591793891184656497724191370102878785788985485509175275346126720851066086164428594539539335301188472961841334268179953001486460134698573528331556305544380657848730317428232223689149083996360928022315488625806754991856956290541478122046) :=
      FastJacobian.slice_step (low := 279) (len := 192) (by decide +kernel)
    _ = run 87 (state 1070923165402114304144646140221101326424596216851404167371128913235946442888065624111522490526566183831508286207738278054695331415378996001516847432454620642226607388785184295760373120868941938551564004849609714297577959651533703509378217958953748531499901882582758770607630233243097288910103167948490775399794079852799922277352671563007887584232044843879875083068317577117641 2016630062847603473314869982520327964830067426117892124987616518680856158092902500966896390593661734110284717633711825203728804190607466170395547108402374723315830800581489441698080735241894956483925974370834215524075936527334047267102438737551326033931916068782753390068192127591898603478361648967195725133081690218373471906174571531718134169461184193360671150619203733231382 2158033780013463288472028228530787798602598336311923053156794206501806814329919450450053034485556720996389041072738302030047369546796891208956036654143027885772234862083457576149280147579957019788274699082548100766543611533675726306831019025793344323442228700572854880553372881848294527694471153395776464773437561033912394838695177067380442503624354618960015512607642379890227) :=
      FastJacobian.slice_step (low := 87) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 87) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve13.prime checked

end Index87Curve12


namespace Index87Curve11
private def modulus : ℕ := 786374097643367013951894268489094302242151065259354483793227732380018041066491985142304329680039870251480288614389613987819453186857190626725564363969852668446013780595709905516437083206576572967477432093387205173902846642279784595912574548134491474207448390593265154116335964644960362101042294051110608399387560429815792571719962146252617723336030710037200364815284187659331791507741
private def coeffA : ℕ := 390959139525104873196229241324305783270116486279170663646106792440862049601380916532111400964087855091674619459572912553564942253913333646538084882925501582848703575143498166491006104864493750819766516084876685245221574534622136566221931245821953869840356568913898209819140318613325537898733864141319194313872859508751867912560767917158846496985947595060090584438634483493275585235347
private def coeffB : ℕ := 193573267690692155609460630906287604039425042249040687042891424597039456996128528744118672275805842128957004074418590585935363375863127291528144688176361780862581051125677934050002728957906250306717583291952758552641086711457499894697150886391013459447637224102379315934592440987816986965496157842266901308102938373741259688387429495728510205510093284101506922006280560882234334931886
private def scalar : ℕ := 2439321197569243731086671398712006847453963245065879146306326770865523929466714329118213509613099779406879517524558386545011295685020621618468988174051339626474435932892602913466967134947316873992399224305228624329219576860969478636979711816735899102986994166472194717723717317437457043386736419436648335301532551687943397129201251010081118901616119296736326707762862783789261
private def baseX : ℕ := 683736747330932760402059257264015505062225625215177815629527812177134771443089710371715187255901337817131970234320939671215297777800717444978977183790103747870161095048828479127014984824326015900334576996777456593362822489945470748436733296566149024993432864827845310141682422443837988947579984738359963670266640903028476520463806839233541423653142356206848439835254622624677022885865
private def baseY : ℕ := 217575661550410335789069850690201690563660912002643947127131197341113119921424399845974064558223782769462008741738384010463213552142219669256113232447695807298480230640114649548304988109259712137279713233569897271689618977869927273564751166618730944000205291197844272344847089261273974062562517417559313394256850966654387957095751557057918406658349205567994904026138823913785565211859
private def discrInverse : ℕ := 729086274132219326315339919087719994764852109510728788204694553122718782026397312338790505667008786360963464368881774252514279123155832082852607875216194987785465575117282472595848244548087779517356220574828232397447117102365008278900993087939996279244275404983286684411571148422243090092451468457462681308914794869069141460619625332118368929144724028991123145723037844813611053661651
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 1248 none = some none
  calc
    _ = run 1056 (state 773792923755742487864621817630286338322811584373038870153878608699814846837931622404969377131384721455975709625659519746884827947312817463006827525593956948763368354966838886038286873203256982759566903488105998654076661413286602892927357434904465553518655312195713978024373816765953331654013246003722071972610758178729479587339983080283481813694404335819774107541027664320744470304697 626069896388906576004532997517644774916214470750367392884903870667327800626742306486913091909364626715624248377022116199052672252152050570965866943052466592224203340308752775347520976984575826071851063850617847221653617409148967271153039956269965300212320776248620246797166153520495922063368462380034526581838569504668351632062634510182191526985067900463276108477550324377842174622528 546785599272962853823384767832999816325118473452433220907715228476289246489133341572235615992396694492118335185614217227550423535923117461283890165309430213371838190042131047080758753703004106478942630488679380242762764666005573144001210361174621295671644073776178846485786450552286270307931514121602907728999619185360629010264898515612821197129284036881359918222062844588239722056050) :=
      FastJacobian.slice_step (low := 1056) (len := 192) (by decide +kernel)
    _ = run 864 (state 346388507497377907036300231181050957812001878113289606920184186576401114981881031885712267551017892297428575267887425519812362311861329852533800907779417339135466010104507375490500148263727034824233303159683985592278383540241981778027911196819259915397771719970146687050818332719514158938687206596221973913180692299842040413515219026893039102119462382212868259136015591827416654342276 537350827028634566588121676831443837549132459079420026089833525696087940518576245381214542199165837057477559693766874312948482656912999734154767150150582384572908807340076222024809035295255371328412606186457890770965142413100572551408764119772676498034912728254081146558295345119772885974361502136674429863751614734998665886601144997687919177425236075231095544450639334381889066363757 206049152907020606451213117956074406463293647409226464353869863857220926824718123992954691251784209425849327956439879757619371293424847291270143533143020231148099981673082332245093398642546890503572981493810283166524573210023538398902131097135850238429037713226037681949734017207698906352932740284416461843360843120246732479928939606584721174610321218966717941486700156039541732403892) :=
      FastJacobian.slice_step (low := 864) (len := 192) (by decide +kernel)
    _ = run 672 (state 216591809382906312210337781618568465301331417458017058822241484560044726221190791208831847373687693927908846916703567642681417382676805797505783219700696228184201134590710917816060821393736954368063807288228799888772500181809222235405955966162929900329634838873372516563749641791295606677873628524356163122892727107582660083960392359231827362825119187097537232841072822123564629388428 604271027612614778033798868603669320023589486850805870631764772781052507558142607626825826077877235540226569126938262576395410902907713714317978045533445584250864345796719697690438283808690728577309017994319656037800567411419834185136993037275602656827518765006012011022222901553242447128330864181315850474566271290496668464537162064624289751874087155327756809151837386584343954566478 59244278439201144774106652356238868441664708077749479991612617473662876967627442809506388652000773952487350215406142726857564128749864819147604350738448021623650919008766246319224540393385343125589066850326742255922576154052096622238293211527399470773082642729787067236288529186514633642865970961597309728958685887957343045252008863622629775483932026643244168565302679618834623253412) :=
      FastJacobian.slice_step (low := 672) (len := 192) (by decide +kernel)
    _ = run 480 (state 566474513452005346050151826426475114407315827529911188951132147153315332161131336281687591724000515895039477222499454444674640423256357691687843076825338754258667873333526932722069457128261169121602168790996363071746231401482265006755422745066919360405625064151742022085628032886868613540450882378905085261701907552326196531500068931021528955070780618069545650364059626088783328914598 356042948947690321953507466749940393199003516975829111241195949433956534450965204442944462300978131299429436447725632786117808463235270910575215927720798756589963574906529231318772985115439095299214026112055504080327657068412568025500596378463076593837207062041354592270190924720534898176975044002292168099222934139702982087439451745215826193468587390764781713164300037832761669900912 373177216393625992666103593796769188498615552786125259915138463500510753608805043479238304536451032093489657253951992257652634040189153267027166504929033805345243475896079201221994468290717003686017608211269401590084336937311840740002646141282927247147050184293573953845423709996762444498770779668636397398523358639051896030501252662459661898806672685139523803699582669192793618799310) :=
      FastJacobian.slice_step (low := 480) (len := 192) (by decide +kernel)
    _ = run 288 (state 110803243964826514405668235761835409852931608413817550507356258105406063840035111209978466384274906367672243310855198199765374648037462103296138318558936067361983472033643121424363979746166268923100407356186873710300864964992819184280628348845282161011558101270796551244838040669673895838868772905185382012449371611742495307972573466693365834946585405959647022020549902095180003193154 122843635225262991868131410671499787667579323057149909860155385455112716168347094035665659609066710673483740103872728377392595628252252188057087684176518450425821026471538525489071725998645396557308315275515470583013557803452601471070862612810026574085982150341868297414143600099051016934735599741952723391062422603249328997204310157840115269304719193907445657306144033904678152968289 219783093894160502880173260579082731308518163141399334349782926647722362037714218379099419687189145227536647161692597844370236118498725325324076841252327879351076130086867680107168453671201541102847998317334755301724465213949444171630506856976194962538707011812169337870557740481699569133358243431084468025149415734358740573734725043599647372215144777362631457513015352610343386161892) :=
      FastJacobian.slice_step (low := 288) (len := 192) (by decide +kernel)
    _ = run 96 (state 237864963105461404528256024783891440918234918389920023822286627902743320366357833055568896115210872283198827733524386703465613365726574780543977804796847062723400242817578096522780202965485630560220208442246406033103256612701660715929303219432052325969141485454373635552363250177137548363765824916951103214813628564040163440604086112822120836941976204801782423405774372505275013513553 650737557015813308932860821208375965291094592863604547553142947876798009701214545031967500888607331990964043563689917105372014580095847566219709297977200641664698601829393718309623369462395843039731308686154989652466212436109062460538418658187705172377916155347575044332904779118977339135977552274181363515726638708021997555887509674328691675370216171061538954333830718322209952961899 380963773829028380860125491861116585596230793517370004999587605354175417578243192691892582398688857074397112426076311226803956961735070474035623569988021647895503760279750747533883792900751798500473821343072761008067919988323008061179167613871846238703542880011571627730291833766052262659487120802096871237415885182622682631756585909500185356753942437123799518520351917944366084550417) :=
      FastJacobian.slice_step (low := 96) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 96) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve12.prime checked

end Index87Curve11


namespace Index87Curve10
private def modulus : ℕ := 58775834116334743604104001087175340596718316570686071251373747199899824861328098374379737662764761105583676643212419629212381070419898290567698792966870207571338818744781452173120008555736559932902590040870578496209229379354408209574283204883571730524936134460490481856293578913130475749419929199639271241876549416456649371285652024955849115219887612100924117307560960840982186625295401798275693806708226679
private def coeffA : ℕ := 37664286039893955462832854976907237167305046468505722348398846784593050410907622884069048633828722616187378543132154387098541578044696405675141703409744207232492816822862686160831218886888063674299413274190924257000693322380687619045740097675663376600128086688120981092398571780433252233468629101018877107445900029620286393042728346271589886034736310439127716474062081964056438390831429805194738210262227615
private def coeffB : ℕ := 48106785326940196667701967580903452228376496218711122456889464968743100624037196331499675137816833436701992696830260144221737998804148734285282978837197663693911772379273777372300407477005211532449946316330153515308064024276643010594438097426316249363950223736816303823063332034176352732819987788345664884450994295580494928292482827652812816441495974481813386214328040220307070408780108775546063556277867769
private def scalar : ℕ := 786374097643367013951894268489094302242151065259354483793227732380018041066491985142304329680039870251480288614389613987819453186857190626725564363969852668446013780595709905516437083206576572967477432093387205173902846642279784595912574548134491474207448390593265154116335964644960362101042294051110608399387560429815792571719962146252617723336030710037200364815284187659331791507741
private def baseX : ℕ := 45612535169347277379875476118729923735583417143668450263269733985559441609864857484803335913452115979868434788704640645279792942339979989132031297947502400951538152970389759905793395798960896871558982731977215248838661969390371225623056220213527014133253833204630432521931250533288242948299597079119810513686182934310612174514416723459883888177381066777622742087673755975453697041512207261926139710018049356
private def baseY : ℕ := 11447529390087995918389277996450726473228208280946944659463407094910260087265254116559354766161308361874099441396090897469151645798929415105724650317839518777334096634141079314132844682645709131503779158799080989767579951793903329014267260119661156029086825299971839553726191176574625405743728797266399496646109765894947059209391225330090233794547111447149271954884455259132502303661018262545989683184613664
private def discrInverse : ℕ := 18563656872381710723607253667928050421212323144930012384751308640428606680418691065120204661870316620665878203840623897021692905429061601085643643954241896040412071353672915612604492204509979528312323559011105579697413825749783425360426405117311530135403316362187894221439966762112062322597085825334616126910751480920981682911231135468463431252028224254317524716053397897044482236530308050467895745278674124
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 1276 none = some none
  calc
    _ = run 1084 (state 4148807863858626307157750147342972719670162732730980687814913052943031081710694136893858826141156822842215661622334935441715313357614349571860919804193837811821436443286215880133016049036200693455095220553399367669043433889818713058587786998724747015868235694420605290807313866280515363497978040622152635051850909596262690472568987034659817550793360038690022013832405545879118035763788980728709537796020361 5448051551373813652145290028022335272577490300931585407945710564665528394336337696287939667618175070865890274127678597661501523630373745171733608581016155546317752427714110859916855945231731020340466994734912586388186780401787445680762537255470657774166409283130233200111228302918004906263847655464012263646423658349238185225870545832468127914428274397412497302648259302192676783682348710911552867032536093 42207857324064783125688468945752923205789180637529182653485368297737320418442314598810731685215279961147148919746531162351684637266590628786318203146065947729571211761859049402559719866610083377495879444109414837848280588470577737692284989097144111998985198903468198864631178149095953489922099302683036883995475734310228544745617361392182042843555225190375944115020696060884138041097731047892095192214304325) :=
      FastJacobian.slice_step (low := 1084) (len := 192) (by decide +kernel)
    _ = run 892 (state 16961395415454651820548687023167912928328856385173127341575566949526622736986562655117964946252978565850651913958512212417356474083273295774833667320123660365547248014583360842481149923545248256664185355747972868371665979206720142468754818034971385009666141311381739442907851222622850474396134691350362129493819425169942906309149183482649738488693639433687167512951080106881859835679182460840786210970486642 15613012787483608393397032947980801748363931984238031091693498531929114855473066140379802117212585148082800547334797693277199798044948936526045320316888461619376435197463983171773832162793291388372999540491394501842063422702252559736246763339860682457586303156262602242834178472861873134142471446250191547650513557082976647274725682456981475657110085493667495551644249844990387629633824327695913430133280054 3806308160709751045426629744688624878993661063840362755699519783138667267855838719870918810129310271938648990609597814766029638799801304084095830666419819557967214767953874540924516841628366785853129524784071491874299513705613989929996745281155196679958035979891019440141545849758437949955526065373364223783127986775407892184626455952881730851298904065184946406083912103565015508497762949108392410418798376) :=
      FastJacobian.slice_step (low := 892) (len := 192) (by decide +kernel)
    _ = run 700 (state 48241061294417323952152113662553318455736230390137932934488120448073157625562989840904255549435307356277750921386744211994861950605728217116022799588298705415663493482763414844013408059726951251836393438001154672507863086831843227607051885367758790852444136960856691488775077078074522550660970897968442935494688888740275135742981667463042328844481045213114237273070269199324091259638062352841446555503423295 12521985612192554342098593755287172610401774983897470700895554794643916071634938845752655005818535323802997954906282726530427961503832725489001843536863527825678245261058346141996249668669038510602365903583633238505038941948772115114115751984262377539313717935975126692166663649432034886235531934997545205745511990750502360609112887422092820850196549776924391381025526189561356365225198166703475895905940531 38909063283710905849010126282832489151779197179496701134187319095413515329197123499041038972641871699704888639133969634035529282820786991582831209984981515593561609741531028525529132616574766165163211274750367320699251692683366990657333946137851390453019741293437980859298311865919513592858170658532558307630798137617730233491080762960414788934430675057608011271392824458823578458734018625332046638688524244) :=
      FastJacobian.slice_step (low := 700) (len := 192) (by decide +kernel)
    _ = run 508 (state 33713393732962171916727423527777167771558695652626183470714031275667501547168625218953665004522973961609747290700890399839083164794928587720316718886996351993622781301204772669627782680508150426903526007699247115447519629887766431743502406553049295231876470325920285031646472477049005491565296743584993196269181361382088666500568600281516651287574143818009883182111163634333296775690470008329630587779300508 21628228817698526713990437991135552375788256870281356085783990105008963954792918468513466875869758119824019500021867292774688463643034248395460756784301007848899509579817497171082014136579071570443801487023516771414063170985693267602092292519980732843480836103080346877564194859400059502911739964596394987374600466438328619414971359953210222080532128315510917239088474688235826666578995645941678523553637589 34351953681122744272732712722814008221720902368030537569260056620631769717241950136196526293580856629014818435452609787379757915977563613920287417185520148866773507526823205171102022260416078733043049723428281905592087257577124003408019490376132996848025481228941791054010334814709100064399062843748636806382472276213975891955221559513733493966003746394599120842061794057278755114888394348623099330692415231) :=
      FastJacobian.slice_step (low := 508) (len := 192) (by decide +kernel)
    _ = run 316 (state 47425024563486976219790428106268621677650774461512118969983560992553887893484961152533124014752407417018928273628777191894386825748857665406322200042225575789615499538464826783442494418319994508488296778422890462488755391684757932480219038504258277206526552956740357192244012205247979545963054801411524363618817665452705026179606239603122290110458418419621764013210796418943058476028316716159102758625994235 8838520233966982912612442755236763018646309065016911555168145777026140142790560231124624864488878895158003173888876874074177997980895657402087379703465793515522515279523191618843455439211551259741742190086786706280471418009646013939909675228583853999982967849134643827326801300631934013096893918381898594366031780680369517419692433850029105313978991452365793506328844487415518421366725258719466532953922270 39863191986752412762628280047213609874805960360450400820794329286997719592686455910111786526986943957326977224738433964485989306227050151991345772145856225860111471699234971983587878270412405576144234555776918012909371265441157089704833157754652910227972503979450390353997135152373164122969007828924963906954658498004615357391535707478379972448401094815374898439033829772114598810192568267185122550697189920) :=
      FastJacobian.slice_step (low := 316) (len := 192) (by decide +kernel)
    _ = run 124 (state 54190104085252512113085269426045981214224035660474917254519488550002925952691115635962922807599758775561439845282390775002463485269235593997305113224794773756972192257535053386880452392558119693335197610404049070939358934742228203435355561014214364966721347605111064853646240792648869548841673198201302560997685995439399875217029853631934565339615259090597427062921799066853087133407668869049313031147996970 42888092234741711234554729746220521873184430725148621091037451217417822385149434662909985688481399138817614264025167961614244093797239642917550380605624544624447986294522775960250035264183735663017473088820456072714317200287866266680059785416720145690062574184462012516379018184708958274336983529104651738247699664820836696637666498993464531511909087026191440451781626025458417100742434860094342520988022236 40623063172235449020060731729169266004804949931269727816471779374856832650077708007326900872504366236298204453942614867004851136543410907690570812122095057968224312763545115659352432936535245979882631358427607008549900560661654703042537834476483014521343113978165379757585278681195998953237010801998401118187889633255141439591826160958918001649179587611754072257013289322464456889851934179736819015376307428) :=
      FastJacobian.slice_step (low := 124) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 124) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve11.prime checked

end Index87Curve10


namespace Index87Curve9
private def modulus : ℕ := 528982507047012692436936009784578065370464849136174641262363724799098423751952885369417638964882849950253089788911776662911429633779084615109289136701831868142049368703033069558080077001629039396123310366874968178496255419034123025002546099251040482671380632284880257555237140026484523685309263109330165747726153141937028649184881905758344068728436544182690985911167659329326146190230076931724814268311154007
private def coeffA : ℕ := 460828443237374745307677350908652392675447577098725843667969528240121603492887317108590405062610903455846213645308297953214570528944680232336462166681884553313376961561718902899339570384465928042627198265193368080699656895415065264258251049688949849177394439660748065563143382806816074481933299264383038191722976169528284548936356842413303715578968956729160355540982064688996340197181982930774846214689847823
private def coeffB : ℕ := 146014947550246154104897755902017681064912104438849908933504117420921020854813594725081455604672221298964418085594416687847235207737771606251166843816719633437430581620331070769094720675697402034657546179345843814013437314348947528140580570458478357788212079853166593010952965525276896656333874072593059845186580784756590654848251396801927594072756070975642389917146501445137689408472703555892661364533534275
private def scalar : ℕ := 58775834116334743604104001087175340596718316570686071251373747199899824861328098374379737662764761105583676643212419629212381070419898290567698792966870207571338818744781452173120008555736559932902590040870578496209229379354408209574283204883571730524936134460490481856293578913130475749419929199639271241876549416456649371285652024955849115219887612100924117307560960840982186625295401798275693806708226679
private def baseX : ℕ := 376595168292872318138297405801961568105478483193905179336298999444139897378718410858660114085670405302328436808341394721798812290842351346068703590481756905904950147880130286495153031573911913263169046229766289464141985642398060556205090049891735524316120400663935168530829292179401434593147458780235579219050974383093931745311505087784401179554078259708102772767134654294118265038058857500936505736798277445
private def baseY : ℕ := 457096896472588016467460742520488307404204501195386572765022894587622792374233895151377045111968680660514886032846204117757850348711761669324068787674561013690633768357428848311941574379157206673157250194984778521703299300212770997191009828820037259828493036908190333966307561640706231067485536626000579360242800691019131303259184125371608382234184928752868384562834098077256960386760872934068837516869403815
private def discrInverse : ℕ := 480624652469322994778363153086401206473429293631721152934972731850806922213828671356004046649057942815308971872360406818667684869485482030534736448046825987002150105971552970304302505255266978172259827352426408994007171051911296644460484211459851525792064512713479465168573980457693823262356169894792557046705458312813846106708341853280209990796872167320092207630766263391416485822464929655008629461976635399
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 1352 none = some none
  calc
    _ = run 1160 (state 142123502557572143346548544559090275759520695484955037817125442498084897947648253471518320824722317288552410535404027520379638844355439133670148712795139489399931987417507150133383664659293738747792919406097982342223058823372554187619607717725212172019173380629364369782856177215494145764124376382301084429230502613643532487724421429978551636775119129571287573482223934724076975103722592911864356978674619082 331709625491198674639210808256856506060531816399447071032477217845316425734977172607670986449679069831890873511001937621342639442297844815999241615137973120702218388187617760018721798479318775222674054038519512016622829640165774901310725463808456170989910316326270354919062793850034525902694217779353792945319925348148753835413728882504974966707220673220655245250818757636385857793630214936162479352510667703 341061015494081791806476978606779336681451496647460927254681374792135989508605990640905515967435283408066893675546659943710548147286096201745118086133746496123263501712362493402123860612593988710512629475391426846613256710765611639754988552863166513029546989914908492485773107460471495324656407928940204508797963145615302357096018570376913100684286104900851226414762077442463016783146743654694686642893911286) :=
      FastJacobian.slice_step (low := 1160) (len := 192) (by decide +kernel)
    _ = run 968 (state 334285305870111581269541237367690958069104234709448232831714977698639314963475185527475313274706540779810037965629456373933226776070420780341370083604388796704262859377198382273850666425651781519878862093490866568611020294592234441950330063909911856370519213627832230623248746255614915974771445663937238017601944927459780339205204849649350809182151459445483513429979162158942425813163383937386168849971248459 187126154298373899887861583541566642983475344869871356755946773318903469325698942338693777696450787353182344948624526114439007889795122790249837091246411894677994939337432068008157682709813269520544099400368370707546933922599523503364853016316356635768935407261209438571243487744056785028500577417816222744881108091339502899592682016126847808977552349059802619971163401142658798575626068425474344049253431623 177535677201378511562915636947984478199219074481005189433766749563792098278652243003798313525253060556073291431085011497545138223997326942708565889432284838817214389145217950527504222476052765053201397616391353525549410335558595430414193854804960860282483379704574121934532404496657278729037872918299486939648006452053078090562815980693283459820472579105953039848187726145282392938463567022457155971953529787) :=
      FastJacobian.slice_step (low := 968) (len := 192) (by decide +kernel)
    _ = run 776 (state 353062489805421948125599614377913909066753903660335175210895060342925359752367444022970189561700069346268022938144551729068842474982763822413780977019187288095222799345747326778836958367117919352512283158205302849562140320265150088618978705754924676159513400894317194118633489458880107516933349973583749622210374343542043454613811755040370802796330072290710710668942595672738114040696925704057688806607117919 74368078721996386238358885277468399513630598864795733677246669447469053966982207371064803820600939417504300153005668039684612567746527622464758746385868098064598873307774865425812535661969926631099207977664705044189166889665829191628121005530250283042981282698348895322872707513649890626454120450854566593711591995836286434606192470997397309995735031903762317007316941502780723954146034912010543527670688647 308908253738804394462175310013740649692533410317036402546029131235920154698041616983761239245206528544503864836561407468840040001631663265946457733876966460799818672127965138286957187496913483308453806385346653866383528541567515390088118858174484142589637851735468348360215246482804827155636000412958604153941916038773378202943914041378546832560419198935953998710241265807555447423850524462477108360890165634) :=
      FastJacobian.slice_step (low := 776) (len := 192) (by decide +kernel)
    _ = run 584 (state 187197605342818228726341227657018529851761169120863479499471953289501909587629803541210469493675054677483230979805900930298503627450806860766970340456596970588659369926117227068571651850854309225583581795677530204131247897640649623255778870277358667417823133990307235228769929068031081243016081829070795159671272487349180957578516089840539100862066066189287707565693746497108445786991211099385478893536915747 266137007944136520896462093755715501808517497326094085653031278816373734679719189987766641949352060073145947771239215288493227507719853113768971416027303861459192827903001258720447508979506407865661076425694431052205717844147705905289348684897570265021811495293953464342214735916754954716681832116420041047458253722250176623322155791264316245135419723260895385347845570768630848690351012426853888389834085193 479744834030416019268064056821697266218075959039221710231395408449714967683292359151449967165622470782010742935233140794457092219928843612649521349868723587078726438009497704071470121012051253843533173026755283274393432113691135074061088431207791871121857493545187983211818045789150433227472715500952155517632591264512411524276912203344671137018541580887502575023756191774542415523409730446077496760376425288) :=
      FastJacobian.slice_step (low := 584) (len := 192) (by decide +kernel)
    _ = run 392 (state 521653793624331688522497509437968523728827037781342532286998141551709870124991270035650785418630356450283603186970621737072333975723377859853800718301984522978541882598001802704535298929540131329410177396150848740026611928816184929086881180895673821912543611694454181728504891955701942021041620061929524359407467100801181796100367778248288892656115289839416368385434981867582487209000151267246248888637774131 466858703259248230767476104267713959663677087846651965808933646438250987784289143119195066490275790013759248028349604662185334612936396288204544866089661089561655620709381122558594508969608072185642531544508337814819347000033224990769710526199412362096993526900655519343623519110207581259410535896702742709301214450259824453061702988386187806586964096751581666315445177520371132060133528339344141479675262259 384019617652981456108417338694801191128871137827358402128188773217418708034063914247826442209563895864427766930934945772312409935358507758736535294546523480198835878054234494337264468409516400388508755640576161634554513439771305041021764428760624456831685638254798522959318098531249201874656591425857131687628819245283800225497080916887990031637324548446483833319721667208946509065062274497595632078076066499) :=
      FastJacobian.slice_step (low := 392) (len := 192) (by decide +kernel)
    _ = run 200 (state 387849633664130766246065907198728279945335149000491197697199781385469288929440581608303043706535542420774257435917070844978791111441827360523838734392032139083640096789673601869091602685170330920086798015368210751614879526141085596696754326936800765925922954053597979200467744032652795904356504938067590873117500753642087317372065337511244899421988447699899830038929490177869788641855755289697840890963930959 434479237767517782928423843856785796655228719900985259829588028442738459231415508908971415316092745288508840258035086370393830974005035083231332962615658453204301468306954879112605848376544459166006504137784800568821953337365056818634708587763010345779082718483693337948059913356418393206868399422590960199395803045343100744603296153683677255580356702051558667207202506224709446056122865043579089371355098254 286663375189973693748873364480271690825029930956073615977493744051169998004926973132601009010284875597502149043054532395290027661559819124568845017873773332916355388442373695137439183345065951970853768369503708837891790254152356721038693603488444603171589198973010963666677484158562297871883327241887426873926583877304327991859541697094800815163421604790790018225765244333941033908727533461245447001425995670) :=
      FastJacobian.slice_step (low := 200) (len := 192) (by decide +kernel)
    _ = run 8 (state 499938691580185747282400632452437420147535461096802683785677127443830624164603928192579863834345773802039354628396482546498426400815670435037335291829414931688271529545909392479436908638122561265007463578644614654554908599627628390564120710424552267871519446969299025108233785603880949865641252379958737036242464411152793557999250447712085173402949642051305153515949340176641271711819219342858632126697421632 64597251421031232444916791829970936282552421057551016958726494646169630276584814961506932745718222382361254345509844223553352063084570101959085167615284868239456149493008030256516026196889303902391434188701080939934144636333003364696330139182881884854969541918683939378381807468786078980631192894136520336710494471935462806383448206543707812052669705008565370804272131658893476077366264510645021833219834811 256358440664564324856815099849003086828031352414980580063229991838483604076294967534773380453585018345573150343814321514177413450953299397269600326513221990319452776400342247635201787726717651587992488494146024450510312295762775418923516088345485871848557168320246337167452631863532082832056639491715417241595347869628984811339405608210354159418212280779201734231551156754913263380298908462723705307445385376) :=
      FastJacobian.slice_step (low := 8) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 8) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve10.prime checked

end Index87Curve9


namespace Index87Curve8
private def modulus : ℕ := 229026150321046427266726067052291780870534979222601627982387948834118457153950513438001583295679819183061776742648087176867480928522457358619257387469878318303309126476190385663588117818317302380787963963201547505550161681175115451647409097306589542289277230778833986052498896794534471715408757500423244819910445806094369455722501181906895359921823994708213813215895702987579035016321362786397542969557832049793537
private def coeffA : ℕ := 26883062132754654575842216832803937599841082973122995563123255575833638060204567982222357168423901424514789866898281113651439031670856857235359194009726487711630530720929302322677043907234797970083086347127630659095153536020444071934604829438984979928398816177229859956219884682311929223529053343179915444863747877616457123737703465628259354354280228190702620440211994455351830008891221584737729338369033589148352
private def coeffB : ℕ := 7908644762441077455461672017164486072518797744566365565749666174762005178459927511830344787517898229205031050161225778900790099981884640459249754393995577540282530113336980778827009561894496397066967537695281466116475383315778655308671406862201668868868405090989179181534801422735321055775999856790882847258647137240289907472032450855941415229024457124728547606474425355020722910750608542994222162917477882354419
private def scalar : ℕ := 528982507047012692436936009784578065370464849136174641262363724799098423751952885369417638964882849950253089788911776662911429633779084615109289136701831868142049368703033069558080077001629039396123310366874968178496255419034123025002546099251040482671380632284880257555237140026484523685309263109330165747726153141937028649184881905758344068728436544182690985911167659329326146190230076931724814268311154007
private def baseX : ℕ := 61286060392136937664321436547150794706724100151927251711326625604825943252600528782860279064013953913948048627616442510170255016170069767969339009152292822959541743268439125770054193902345693852315420219224651282393622513403849003243932639053455816427487800308896257320387554104664269062366782305227850895350661661395929513544076588098768037707460037183848969572601235133886457780237632515880084435626959863798882
private def baseY : ℕ := 152546177296981535233020325434823369731226679594448527498981677076441346135746386307841718583895100904153976018083989280536188596127605713353104176480812267800555353239790098689252584208749052932477245121341254713949152070986573325298287480749618792496497575283500296412192318945066591101740230539175788245789756512693207705929003277278189769988432376071947784693441526924479451321299209345026485982883770362673822
private def discrInverse : ℕ := 219871246383757363926825457203415832467319309028195686872947296045244258698010252293216284294911495033858010876219065855563830381079010083307002885756677949360291870255605273390054344879546277736325373125266144853732223790411885092233431095090059667456888846223318069296098831648929900744102889058058193225283143469887118136133210969030304832370145508066289997862259445541459249205534702896848257510462409989692142
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 1355 none = some none
  calc
    _ = run 1163 (state 133242054168353599094171456394603091990796289777016319501335856674684525013556728371027253191213869153666112115720493690522226537975143805057566462386085941157225228214196749206463447051779096761891641840407066694305977364002442000705755929141754164894166946668814819766232047717879882511621423896524037638801101249842748164529904713526589557575537617574784648779951835257069604914416153918496995734581362828414686 73450206936988839137720184338884655086146420132636359828638980563681107725059788413014439287554166613151731240981514255736593446767190515617128949763873990999168207000075643044925795773807708972044063150522988091388436612475029958670402806324471448055255194174118769967748322851749404410271662085515933993738962038091705917517797502234749305248861536516149145824630916131515380999475852707743006662223759469167999 163335929682368803350706192187255180095123579400698999643492715889744044561067177065449078434038339265450230586636867066563760945447490941662735389094522609489943936532440090657366490560785641346936494967507210725567292458249812918429261111265309619873762990851613856870796596725500326235774503955091508807462778807481142495947762792446748954596614400427094350494037749651817149255558548661442168050570907195057211) :=
      FastJacobian.slice_step (low := 1163) (len := 192) (by decide +kernel)
    _ = run 971 (state 228794755427792669891253254582385497743715314949418952586455628809724340030511229584184266786066486304821591149033691749471019062207425075296231772254593461650490186791175020715967278000875021141708415025152026176142609722996026947164503941291874496641662203902973197872281019799282020135656760288947029239241736047497311956612311772767854260491851855154751579835989259981571534462522474792060637581209494196764635 221878104916127866408854243458116858627862289304372562749494317417123196801973312511026605979447460161701891571445201613392317153312689803167396963578565146609980745768537389809618390986106468167954328765738247778543598048732442889084349800352210087771621464293075805431351611481304936751141064137143462670375742941448389309592217742272555512453028754754182194469909953010063234635833627031677861846776288827984655 168830215930891383313368176837513885477058059095963270671476194801449416984737041533905113557606731443540420424442313998530005384369426900141867009777183127086968014796807469644771494222950007227970829511668135360858176687000006540180871415763891706280593891489402984204819343816522666522498912421079813052915083047458061811066139831096655808051801766091908564429725551311845343342631519727424782062885017289748175) :=
      FastJacobian.slice_step (low := 971) (len := 192) (by decide +kernel)
    _ = run 779 (state 37591408341423612307985615084050068407156802591294644841089718069334005421329863654854371342592401391956913576970742452917594445108372476404506501029269835334803209389940058746093248102159574460450205082114720140516906417793964985982436172156982888658319690747415483317165309486013940449939015577091202614123078986389379670046517319697007546574677317776709038791798148727061200408117867670837671335759589086100528 97836486708743272488265492524496453219679788718166197615452221968595535342618229418934562666813844484055344966817174969035415366094968328176171422855222978650171170927451349942005617947810586665842619303928479359664644959235270215994203535151163283083227718487971467446931496482965685061987042064542168702701458192439810114871008866669873477635854213423056162382559325111711883963000300167925023324380876308870352 48491790090377274920350151097594600257626649629302436427476016226407945637652806143380068087404468469531056217415026174223292504628779587222114414935991486530633459783654570387117019961969648374668264239904458338759863441790707771968308107942797504167643594355778937970441982657506697556716491857244119374952244283643495818060115110537665484664729475164773386348387863994261939693139295122558166068948823394210300) :=
      FastJacobian.slice_step (low := 779) (len := 192) (by decide +kernel)
    _ = run 587 (state 147283395863401531256146685554787352197974559675292338134712980786397754095873639798179829345813401280177561756583478028313788988322335868063156083930372689461212103716218203312132741232728247848182657929573354222540250731906764181663884868939416221037536480996227361606703337169618597974260961002060211959466613079821095440821475462219038571342364440159763203689345693646661905223320773974779552151515828055303572 117728369741508177646735993079213517721690139074871051567722457229079400859319869383935369997971096437114000790613047169814149514321103594479559461409847231659098652216664386918979650706687023400823639101325118047725719151783266263143614991816800936281620753110162563850933850515221555969069532504299616542611114034149149451337833203731215191125272377776589471036779670987721693624132737836047500480446892003495698 52192704522131847698050893799789409336936257834608488250283437215814984004393462276824467360448867194868775399459593981525936245459451569792311712467479681512214836625303964532511179876804996231478303940808556735296808010586592941922190959504809420551273527873366566829730578045346346313948714938160251849948359680209347609552708054366257012772935691132970080172962640899126292248857375372954660854946418535619460) :=
      FastJacobian.slice_step (low := 587) (len := 192) (by decide +kernel)
    _ = run 395 (state 137384493252362753844990094629520907555350634276054665265354518563878085742390373594153518839825201511451205000374527984295333968473894516217514164133319938434937421300360833670116873762604828590606551072829771962383087358886847270717052385091829522108148307603811817042602380781115405001332392970969980792702270937574091127199968853370600998116651975572273016699278746587162730907483436796561120379419994504154203 219426362639783693479513778105097507560603535477555290619114163680752479618132851746500444807774036637574680621434999230669243718034742948450267265276189809835935922049152499376996268404426771528219924792764369908559153010686768570457987911341721379204605084507710434821328888418438289683721050712260342384555124731628184540432960179949844947675171946039424894910969167521430526066510174516350797438133190546818518 44277234758475914611491969868696581080152180472745697811438298618419891335011182057692473842219683065047030753754471449937810104882699667920615086902893406275741652089537680257262550507227363219485422657258177978116709663997578290610193412740859745953257148844828543510814381866432841422456936657626661979763931453388801587658171056007310745452062179513575535913840440995338183580703250514515699651531622181392468) :=
      FastJacobian.slice_step (low := 395) (len := 192) (by decide +kernel)
    _ = run 203 (state 91174748554084111987964466417051944602973091713709468258108146482828348049951744824408243993512576195871735398883163902715061195040329758095146386890206659982095205740938342520849635471274787122785310918876233730590961814658964240986168417597813147485805080382640910654451860270979170097148120013882742426044155358316781913370635441446971760435713085599785728073419904754880561377709357871163599777187486530699089 83228800456378492464179758084481255181726319834366708799850274075426182712448383137497790926684669759933750106148404921173168562178995508884763752435296215307814634683417767555678565005608632124902878632014746911899917106560525665392303131158567994875604258618304525994521044767974083372569199162208540717078885649714244764024132523952164362263965766038280276588783852717132011134812109484560942213154044940694467 204481690744685910338602699386021208282277989001080203611278723066234933052015266431018308666049019805035829856742414207445456506470258400128643357515519181876440912929492283735977058686365983716403559283197849679599684970911987742468556006781789977196980920285658551984765791549388032960175479688304493746689834691081306850691081321503678443652132440348947861530892438272442242981739350312872304750898126511515762) :=
      FastJacobian.slice_step (low := 203) (len := 192) (by decide +kernel)
    _ = run 11 (state 225505462845429344076540114035811734264622874523689135256016425344012288138716874981050241714220927477981805986321977959507179630432620287113694811089999127525908045128672606128767980674884847876827570447933330384163085840334676055403953979204074973797863137632086622191169994300881028021600260259484170057016524265078631404702655351627542040202076732321207975971599909911987275775496045560938885748202390219846555 171997345806533259725984732587157245291214387438245831016626468773348243826370306692800526193893441357832421724214100503635479495572720065153219204511756862128814129146258582608623355245632659361259579888125881911619897959306721372513071768774858890782285215428419961946107437902925463968724787746525246972132749840928491536374082770436985627546931540614229016105658230861404378743241512848564049890448736662155303 64140872883966280999866191386890807665827724271352982186679026858626566356754658511381759640339375214956572215250162461269390756761767088603980320770618976977245062093588891183757605755249950111628084536625796188053656290418266855955796160434809164312049514313064812450369820041908991811380465037409591023896268369086530554165360431070129352000148771672533078378773697798421819691724081656892519057230733966373315) :=
      FastJacobian.slice_step (low := 11) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 11) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve9.prime checked

end Index87Curve8


namespace Index87Curve7
private def modulus : ℕ := 55653354528014281825814434293706902751539999951092195599720271566690785088409974765434384740850196061484011748463485183978797865630957138144479545155180431347704117733714263716251912629851104478531475243057961534353517597912740085826248529009995984571150327107135052129887062491092304403074728952505619998017239263672573767537676778642772629218669790919466930066881858035758126042292742906652100889014754197076813387
private def coeffA : ℕ := 55653354528014281825814434293706902751539999951092195599720271566690785088409974765434384740850196061484011748463485183978797865630957138144479545155180431347704117733714263716251912629851104478531475243057961534353517597912740085826248529009995984571150327107135052129887062491092304403074728952505619998017239263672573767537676778642772629218669790919466930066881858035758126042292742906652100889014754193685718603
private def coeffB : ℕ := 55653354528014281825814434293706902751539999951092195599720271566690785088409974765434384740850196061484011748463485183978797865630957138144479545155180431347704117733714263716251912629851104478531475243057961534353517597912740085826248529009995984571150327107135052129887062491092304403074728952505619998017239263672573767537676778642772629218669790919466930066881858035758126042292742906652100889014676210939700811
private def scalar : ℕ := 229026150321046427266726067052291780870534979222601627982387948834118457153950513438001583295679819183061776742648087176867480928522457358619257387469878318303309126476190385663588117818317302380787963963201547505550161681175115451647409097306589542289277230778833986052498896794534471715408757500423244819910445806094369455722501181906895359921823994708213813215895702987579035016321362786397542969557832049793537
private def baseX : ℕ := 32004903085455777846865769703088905965004093176142741930195846109471789079290359515898475531723333791021726361558734190061310989462003570675809978181977519363195929696142596611678699856341689292286429244826717384349439354634180645408740207552753074802554977873865239250522472939360333119889816216715504448987456461584365960189645255249743408490243018413132598562101295618713896153474429071258204001587379737292536243
private def baseY : ℕ := 29867351644196655642140540557898396559896086448117781049453510296261966258881585915198006318408603226507722837738750642002132248956242922743278858926090435128050065807119356973518392600336599826571873586440229697341695494718266899277367816019012626816009609278150326451304538023929623493159788787158847493010274891257710015225320872636435144698119431882863315955892208630016263459891144454575634726545226917879878476
private def discrInverse : ℕ := 9636604834718613743246869854535472601828308662007647936692927422538074481714224414239061397540600343725111695823539767267287211890937282270893613995263139129659188556338361945993890766193609224690286103414853706119728300445627337710277334937987812831943878349558274205531937459420640445929365545320544235509215987371456453329737705236974635535310032137707405370411122097248681004916071194283533368427508875474014094
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 1374 none = some none
  calc
    _ = run 1182 (state 38587099494627621349075358762873915520658679750633776009141529921560583913402366383602943005895281808525306866077818533979644646741264214909114114643989391124386224840347160963970309934305508134223048756101870309848398906160646607137575818006984563109557936002685517636218626657207274699361718157727495900498398571724610749534134485117352790506052820821657208905249494367765410885069803226987093005667887291427473766 38470760161762568066755864700138354390773339248484555050780657551830340656034374082366986002645492568344507774889638587605522530734067058387148117309344814409558949102790035996621561244066604148560765646701051627418419368089411827785457026537266482971870386659099381564306160366943825788339682017868614236383685198212112104901612613552715590477293576272880722658383524777561832460743043934082224310285868271893818835 8533954761502854249697967320126894886788571795184021938967645059449303800085181484927976208520583232236497182870256315106551974780202144124590122517784203350219343106876948280175875578011337773410375120108268993376600669695318599349315989066155327444196777056091098195810414955306786604890579040626156111196836134507011056735912363401982333992494683800651280492224135643522477393146215745342838516575426278950617940) :=
      FastJacobian.slice_step (low := 1182) (len := 192) (by decide +kernel)
    _ = run 990 (state 39127059405249776597411355876135086921673777330557468209281464002138170770832953208624366444420371226028595149251468630874352797954123840729921321656658649991391760677024763750888462235731056305679321867581379281480565737736268482269731987959544307105913419815296320171963976476475862322463785219376786670726334648912483255323721830756892189970762448961286905816013843483784579746441398992208638535207677774934907221 38971148174593339321199719242297649103096098358807909994812686946530789162062469606579966296896374071926523572285165761903390878423573394181655699114759042380663056374571307635298786402075818667489863720009624011263875811383544695675181288926010807940551472463308270820792690907308407424834052716846902239880439081429602476923540642939449625696243090763867099904608945664316824826163682433127214958972019731552540441 51657536142061629244370284980766149912781024810065397420028619701988845845674649803594392087408069917333366093287032158582451752603404576849043341482293960971145420125477387467785004578056141450771723697488119020676931640364466010253231337713473081279328281912094427122526615960310726897271207617500015550958054829541205150369005549292838750108984177052863398368695779543970522730772895800000986354669205207781351185) :=
      FastJacobian.slice_step (low := 990) (len := 192) (by decide +kernel)
    _ = run 798 (state 10011037881168382462735717137459053737226595030151073766036155138775787670946698979583177324835262402343241578952814466559444253028525729327084425401177232762682606581457804588395070021593216139344436648925237183513079827733606186028091962707267412005809365158020125871378848594483700724669496839067546942044529076409102777951865037227106742838650425523036797237046102557960001936430704000716225401676396612093301576 10720076956743269022154320488555297927133845247574289619742963117038086281106006419343691992402043862754186917616244021176788058031716014927166799396008804337170956114800189567716130969058794870801770192519487672396186178272135541410969762461672192846135103070961594575161059045170983524405970157528741150716232892129795451216631358236889388631652528835972953482296957921310114205908259941603532007545300788498674054 34291892792333795866668094848041011367043498416080396773082268599811304284033773784229965507975769666512958822427962652041262833506089669556675816992590314841185922811774346479473941372036120273203084524544403730193808518394042733739315309563916148257002041028045373491371815061569691121787894179217714488757605202650853324159304096065320173767116526421016776994530600306441956338719814581140698816014300338174484551) :=
      FastJacobian.slice_step (low := 798) (len := 192) (by decide +kernel)
    _ = run 606 (state 10010278538080091989491691298627174271888219288791406863190539398334588890255663460094185294482290371862351333656967576703892387611629363713651254247610708276254112596053302297124853885239793973105365886636100798625952954610581192035806800340487385420707708458750900194924251091175707309319588500129182658417365369584818686795573733026855893193935873656221125316403277496813668461943991988775747362585150386071678885 26748061705791058370684634286550510478710933958332006046414015297062523648626729913821555042798396959560095362134053911241274572100245759414122352472466539642084832805194839092428416717585094465915446719443545338287626892025130736132684700336739261447508303915058244863965880624971621075781187609007122962268376188038208510784221893706670889585158177159937848071371483435974031226501264920402949138313085787165638470 30037910820326762364607777885873833482115937910995233333405434548256945421289121703325121446728148491334753083769899361340919873708567944701990535032833303994325809352062821969670065995930762684289212400293140841692986542628041214847577611862726146126385472352953050662457044748515034377162879884722372053846498413201047468811613705581950467184287128482647812817612211564270313205638090886924365321091279064958685302) :=
      FastJacobian.slice_step (low := 606) (len := 192) (by decide +kernel)
    _ = run 414 (state 30655063038562599480151558303561455095166462953220394401169544572329440063342884549935634529941532376879882761573874654431652588242245334415189977535246718624909100773989153836672914707441176658391907846444087383426440755769654746556563899691931237673288568895205474318233953103943029615562183884814182041542385121687509482548511496219765964600827479584351232454594383873752041785111122555665870503584934939899580449 14068166177052966571793148390836016573960466933641500031203195728801555971687772024236354259643654207366735831342788893282875254567176812008257273605033655574923528182363748150377996912141011891371034312848520591489482654816216698737864367330190933072388598143380900218329100206689827498282199654590318618375305058534339234710711743396521638012099153461762076821037056181456430877894195008428845923141240736346702884 28816928328000097599013441048412803192144563087601378597120472329505918970982050813183841061720311603951296928810359065500132343960170064603087488665131149695058595137952946320178603684891231587157925749040646347584566391138166612994045308471880642188524839187878959794404479534510382893746632121417873525933839372331231676355260878147216729941882118111423895813595738838853682218814435890517620898342592591206421833) :=
      FastJacobian.slice_step (low := 414) (len := 192) (by decide +kernel)
    _ = run 222 (state 11716929268019884106581490980489316772012997668115678724824895385242709534818712670147436580882616753395856246517016994348433810368809570884035500396278840098346406669336674531446315773820791988106531476779039492273993358711833651466699203710606135577309211253005804440275860281503204929202256180129283794863740529782485672665430533837361301460473492205270265761526250386386493536437479363571170249174765701451391029 37382941314299080250146658635162792711724249771758526269388443604693560928556824684936150218107728511560526161468386579663062988478492515253033078254660474893651680058110284052547108415180864774978686586538763393596944204816411851021233303200223017873057068802403323885541568235117118552418345002927380054506483348920409247669780074338356469051658624623916721310467552218251632143747349357271226269995582923582755119 45365524457637741380228648111947587857254541016804086838314806195790506954945409624207407642339062616759748410660596805251816224390765254286371763888410364563443383301974021236424184481016706600095520361722293386859970515283120505178395810541254309376972265348277768331317243657863975208891204736431567574146559976711318131624678066377970756229361387714254574210833979215675542230916612169837563704268757343414239736) :=
      FastJacobian.slice_step (low := 222) (len := 192) (by decide +kernel)
    _ = run 30 (state 38665436416510403456402996592465603546280405791152955039114706636708809050679116156518552966404821169836079415212356381271862851476277125240187532012665557430607832918503020303451113803815663765528681533817775381349574708997456882019707909934162908031768852200106835562439360630524865559278640949810460692524359401441396092122089972635516777604152103311064443398377314959247495465561182248776230332361190991359635302 40681785067252523121455060754969267072747637581448956468213966752602872574608204583705315981711002692271777599191225564611815516918697252045952610061601301926239892877771975056272967699822716398565044668425955814564343184008511223129000542926539605194882410104664875089959402360024216077442465904726909585697232096544273314354078089961320218284051744239432039367886042490910281890903046839702449743166943914017357567 55122640454151023095984097997436307338609904446126512889231268512971859129435813935440862970053665013843772448174311432025285765311464181226884947490342106366261343698813019070985172396865039980657905905857204268463819141518361516326161723406043338203055783042707831222756566830424362823257483769713056672335003411695633747609657180101766119381307734996431494088354309723222428768123406999124904700973554767442129896) :=
      FastJacobian.slice_step (low := 30) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 30) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve8.prime checked

end Index87Curve7


namespace Index87Curve6
private def modulus : ℕ := 7029241290306315851727666309032356645130508153822748673027069179959312919806533452773424530308343163349676619877932032677258085620652410376200344471279909200940420886239046364417481572800713900056439449099192774369466203028560988020801265131364402607660499220351745160983846853884805399796959451482976807301261621636169702145239778998637044433917689619480420611694925950856615058041417984672199268026859798403877074957457
private def coeffA : ℕ := 4179028474941261892830034873673229874611270356895180219323123113297070925240257250617834479148156625573020195320162582428033543421664923008088697887323220102171641870903571158508775527231930931685348343100386300869818510059377358944995124992677101106467236745317477149870806840723367433044528371526788991848904165108543483553838510046161685552468950941699932023175366735892342954892416554267455887932485722575639777207381
private def coeffB : ℕ := 1236498724386237781138120317585645333012103579398047414122005488152152536200301504981277029943954150081653874806921904021777632153237437145031812518076582605961759041799136569424356430889538304638220949470971762357987849584256717098433986679887594945200188427557779567162096658846947591336081104815881034170237644118619486183186748688340188673934722134809208839066160032045570694002195002198263576276370964689537209980735
private def scalar : ℕ := 55653354528014281825814434293706902751539999951092195599720271566690785088409974765434384740850196061484011748463485183978797865630957138144479545155180431347704117733714263716251912629851104478531475243057961534353517597912740085826248529009995984571150327107135052129887062491092304403074728952505619998017239263672573767537676778642772629218669790919466930066881858035758126042292742906652100889014754197076813387
private def baseX : ℕ := 5129345617299850471289105005329864322099912271395814534861386670522252147084977736314143593104336284016669160088592788518389559876191582582045893431241074091582583257756429248168192882855259882080653713421229769165928061486308020255260395735473908251608072751539256553541357388964164008120127360529473921797620983138329106005262843693523427189887213835853734759946184252121777935564771301151994341422776522130147386461932
private def baseY : ℕ := 6083253796427373561753444115078572905863053180031489465360505110830227120697836075766236732582350717466170152388555980983602788885938183909000943549111334825529231682148939223724880621007082965742550466508441724580165245766056305408369199347309132285642543865466029671635751586826587911003296570134172230613641004213006565665564820985787629391770814708780966568997535175316276227272305552790160244382376260891674829740212
private def discrInverse : ℕ := 5539811789659013820992258202835537224521589469232336813070939199516946526043100352650656555799484185504812605314049123642402495511166196005349622818950337663647377622610272675160104974621418390201090152947151485628414649930551689945769510840434621262604813686640231080598821054918268407313783644286257520203144243758108093044795913785042641941981867941683568072083520373708341664362456494347486984869136420674897020160812
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 1382 none = some none
  calc
    _ = run 1190 (state 1819604903056356573587756761176157427960012620257069935501843299017399939623205640459371433204612772413546604161619438359539635997894978019453214546447841973947574774279689534689741678104364857721184225778837011739233942159438134553737597012555946323433986027565886244828448651443292319172652604758748988130280517978179555199172579772567632504041666229673652522938622030058191037526326964388354747709708152600869698370874 5639346055816492139190917935199853156619194605148976613676579466239964696096410598803544178187385249964282742573270668221198053555895619014361531907569725698056389441288102232696811194343235845193993413676435874113087030502585813285901861400418504320991203807135290821032325625202308054427339978667324429897867282073191235399551362073199986535391105102587921707432505764554510707254167492464830392621446731867242201182224 4993951357041034179184917168799645744098988036530498849293600100801614672412362558319420896373672663088118128782718508747903763679311356024775124461165788552076723456358508462177335728961197332332214807437475311476918116956033413296317658569978523753157120017054013226340463311800322032146475432333452251014435367125860441499898443258597491201754225654067722565065337312496863489286584584809487313397036602817986078311104) :=
      FastJacobian.slice_step (low := 1190) (len := 192) (by decide +kernel)
    _ = run 998 (state 552150671253481304080279046763553534763176604653998971831485376012598375752771259414770850161356614867257377521153538190805754477721647795035442819299172090906027648432566439177099498652196437038039571754150412683134637458507613514519480732431842639287580817120828603641157092185891030655265830776299307867381458181102146312933146159611577833376540116188522975172927955162085161636392058479635814940038053612005419299700 1351934214039943514037731760141162136317009626535536863022926439807535371481749072840596479203512533799425337716629742106242497333208481603477871434703122524913283347499544403433895260610189104227649736243657316282097733357977224951248982409549953450829443325813675878134013425283850947649250415066056431109780341269030896187182761729748016895223863894031284472569612770137464873205535729366811946012814911318838112103675 1922748822562677262813516257596204313774472065838781521285042991448973679366858103100762512053527393195547193540710704114059099689173616033343464802740639159186982746341621477014064893168499927807587422492728532149042293819946883251397536440663252420525745377065442661667380525214852929896029723031748224465825030726029575233473101885631868919420392908643518447982663786199672256336035726739594934147071983230676532952170) :=
      FastJacobian.slice_step (low := 998) (len := 192) (by decide +kernel)
    _ = run 806 (state 5645730345155813807504634655230631306252085765073118157643282705248284266062533027258974687708899279529359720672303723115688166251499878159247810975092720450299536788633891752663289767954794650865001470846343670263905212670989666867033281564992848133781405718996939509660748815262163401409197185123434988051124363054030708331047757964987186068477423878819375893580182937267752720150249445906488844555928445066872055724030 5116256480353644518611759143191444827308331526233227469503842534011947472699327280059234436722052401612712051825452602880693970494660498609912550654083041837151038054962040992171619436519653729891254201732866603801011513433943235023812370529670815276768597055850277237857398997833656863733800708842299529141082603837224565273881336381244034319319097641036274147684968729216062797813701909000940506902215075002629271356842 7014421060615322170664013270671396205786039586240411000394890092260992448964321804453047081838077847895786820984597468102304574136562803315680928522456245283766324916292587604024033736122328737990930599009528788790451698921622558992513304414527707764786628444343931221131092777494418702532660395357294879435866991510196376023811423362072177473325744024437823124821208400025706892244815770680395703265233570145140532908186) :=
      FastJacobian.slice_step (low := 806) (len := 192) (by decide +kernel)
    _ = run 614 (state 19651695046071803409557968266629593165847376631383695107880875832626878781153608728435897078418590268356751510168592134851344950230899484079949465594464135974368032122093219556152822353932125182417659366681048736373380711190940174449946536206841921775356093723250060120513265746329013100358235538776829949850087411215370409524721671786189789702723214252275890210848969427356802082753908634550964615289596383790625362471 3686504318747564131290887452267642384119095350681869665288126327211008520339291976244337991896179380563752353941959286045600727528265190361514308926408866189735024459880447171588084341366125575873974803053846140459435885726082813834244274533351416057571195684518004336424527816235337356429077597546233375559177237151227129129597078381447103763630687003900386315790941927832159296777366601942645191784542265641453333355978 6934005190721015896948788357231215915440690852946981867641538541183482381585954875601237589168951433080301845772953191255675325424129122980435928373458829732770925191350625343651661477461188901950351533121218889346267143556701495879272286241627576938430424919049434992472003804680442667455483849624247788011320536462070892035174390734667656919989525415044722962059115760416180904873579154615175894902611482025855218682237) :=
      FastJacobian.slice_step (low := 614) (len := 192) (by decide +kernel)
    _ = run 422 (state 913932801496139120603439646333255076105715443218084312145464213008129909234910505389540652553070825389514067162292771108148060485203733373788393948424236055428056745828361389225357220897873554960611741017576830608756592181213992490860584882475951724334160754228857505586928506052958919860409568400402351745776960367929115081522883864876490969273861215022393300083200761679337446264039443919680321750927080016071940866 4958852165219703449284593032287126984578356426005549161967812383543277420498094959305500120765013354195757832938910842546352461278832072809995773074432926293930575695673484043576117702514875996466592953252890203979824772539440466656115203881291315504902397452052193528630662467197321302359609208765002666192104695924021198907319257102453193697304364513626667091190224989056468159576376193526890659048118675278025748762022 820524240572880507423432172719422535448216234771150097580512786501617934901100798683329351126934542093826464675876448041016671965327255736834207395017212846654637334436083274589108282174154680975082399107818869524666940783239009125560097279800158515820142438582716043631934743771278834255022343543391304742764781151431003819157629449632312044418842810447842097248153805585030194163111378755850864390734887422162174135931) :=
      FastJacobian.slice_step (low := 422) (len := 192) (by decide +kernel)
    _ = run 230 (state 1379117396713890570068598231717858147435535584415439314509887610408948885602734975668952667600739749019035297111319126118175755331331271835293233620227933448804501439697419994366087149696821636605117889709875456102117603537761133811655484194714197781329995865075867908566707359047301003194554382685306729735442497374357405983959963363485365199080197086668562733433039536343707794912139382521147625015617912427004507409575 6882177347906650330044101239575867296163666170638420071980168355966506599945709676597218538292998649532480887119688086633814665093716166911035775525688941167925207618242244227518753849260408020560419539966390631597531013634657237825208556472979070560073661290567015228392230330802096660063215683338990458894903075754744741083976996306316503892028943048945184123856582538885744741402639909630071400921464337470210793180394 5676137515053455889268972978911518194874917068492074247961594484136302842114724519605228684117120228552999795659314888130002380210336526848175833014488458412598828366539148478098161117900413248561915337582053364429974018881689630579822308001128230308618580164937283549684625724236300622771556980579754447300157870020822560331514348276653623976303983201733558552625122449704602701614037648785666431125438222143242554074122) :=
      FastJacobian.slice_step (low := 230) (len := 192) (by decide +kernel)
    _ = run 38 (state 3631171035936173062623822467006181245109488940856779320881624800344645843530579009248072915243921301381737796258791941933875564531179799742905200681473465668052717340598718073712455595239277204164565174153181804599033180999147467388150609801513093033245531965957359693785838592467691563168247553835337997151742096289091307655607821649902450773662000343567310970909449527963073749168409432341951855420358186545312891111259 3215728485494363386007754675642929947554765869960570880030030700733919086564695562893979123235408584961833595341493742906868050217294019679583408169221442254954043165867149259731117066505598609110439533359591520036580799542488100090896844494011585271174366330751041789083842163480324313800967122615838514975914283267504766469984394335255927653456660227169158160627059352391727389539740787669321887828806973677026116083690 6959423796147949110656891405935741338480431050689195337561190889873448266228194756839317674937299132618177098809462749518406236866669155942146670888947610406607129223866505013933283966807825483109661657937406901257096745658698097186607330467120197215434699404774773410291320678308003981597592666441227742594691108005019525418929956799418281688779840498068784402058428189011109928922560329991736126756742496412493525599006) :=
      FastJacobian.slice_step (low := 38) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 38) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve7.prime checked

end Index87Curve6


namespace Index87Curve5
private def modulus : ℕ := 9714411463203328507087634839082716883570362268583038666123409606703770455172629231732872700886130251749253088671302069159970674327741631139908876059308834515699661664782362075624959533610586609877999318655084414289165180327126424551204451788795829749118605624368031785055372954530935511573429607554075830062910754202301238169608216009839590202115927388758679618041369415207176390884321054549012963760541726235889220583615663
private def coeffA : ℕ := 4623166192248819648024096601812844301921678739994437425249672156154781114074359819641619862767998748608293612677844284073727658984916813277518218679982561297952589400328776641577694912974907580165809399333318520292060757811545677038662789228182461991011026850859328856632970276560962972168453790365118291931627677991529091773350852569411486985112506996175108752794961673810544960815271005935818169946146032544101193101830374
private def coeffB : ℕ := 8012467364817241967145983926175541044159372451672824405802208303725967582164997711978094001416116287714569556592025358129967585449105631117321750982189873639551053462499880310094079109245376472341530265135266918620994619834630117896372037138499370795510615838224387497805856528051885176325469530112548638288476835907811328437777735398893760960244576723025778944787690171676165151791449426574312567629668267878044771612622742
private def scalar : ℕ := 7029241290306315851727666309032356645130508153822748673027069179959312919806533452773424530308343163349676619877932032677258085620652410376200344471279909200940420886239046364417481572800713900056439449099192774369466203028560988020801265131364402607660499220351745160983846853884805399796959451482976807301261621636169702145239778998637044433917689619480420611694925950856615058041417984672199268026859798403877074957457
private def baseX : ℕ := 3516783769138955191707575835233558800363308080538300470645785472227745640583138535559549216033303076951736501015472583298977459557697813914733139312619137322742950949740902889828207126584654307843318964013498006754648956652618976339676777535259825111103943447318534857250131161683551326809135367951112191715515763046796632393170641181384177119486539208331833071328291464218439379684768484635309425271348441759998305449766243
private def baseY : ℕ := 1219683925740959206800984352177272227615496099969433221036229574345103312663560705943216847672352293063844841552308199132969427639212896496570666488554407488041628685232973072811409206082311533282511458093403941554315618339829818732996248120430276576186695617268464352470724652770113963873700651222219579169319840012463808889971377250824379934337379719099367508182310679042305367321846315241926000734156191478071152379104786
private def discrInverse : ℕ := 8223541867998913151019295722229864559796142533721650309060348841620797110522033949097705515766145830150747419455567435662416095508308187055682025470114535340869533899481576732659418853305090517937284603508933362701711979415664827159746449857527852168137773829266729779348814951242307319288004974662693035020821286885352027500380864090107613086838648054941708082189071668478657613122789254153137554049216273729267062051003932
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 1399 none = some none
  calc
    _ = run 1207 (state 662229198720554541324319061164170026894251916703395537184053466894879686699061410867083793274932422686400017676019920140809595402254617223668311554194330178539617096411760580952117222074046393861936340749828941203265456217149486802845802440791211534220852845896009976902415738904792008949708284994514511185771112641739567533526520830742575211262581281474882188343781397972821877866237535323595913156475639517229313118902257 729044304724914717299542334377275621868586492918354207009836337689401931421326142942301189755478114989308533861215213286071557784193163164202981317441693170541796172168858722493349217265588984319467203584556656677504313326431612885054664771707119895231752885475605144098913485510189114712294437595161730763479567374477283161568431138312726878426685519205733373597754426841348651944271226320922839114659906501726899262850645 1188785229705903170794306838710984952522458515057230789278353048404000556304333029617065762901250367186481388958566642631049765012304184799251798272020270209356384507376226870108315777769186344301500808038444075423754436517351009031741946630841451360572939922640825064895783002489847084399508487971191927388426442604625884566480027593583422863076806802773428737344537646736627340068673330970174800641398880219974825204527915) :=
      FastJacobian.slice_step (low := 1207) (len := 192) (by decide +kernel)
    _ = run 1015 (state 5972049767376422686220953398483034159347126402357015221761120263229600615475513625875367658708588370784517731941976635522076913845841626612245840236058595732223926690437042683716350030740350272695314711849679211089576138609569381703479152837103128498126430925205904944028203933647511623197644074372281984125038016724192927468362616583814105888392544835148588820871584035618629196287862463197273974951812746765252521190804294 568745459350771928080494931254893462493443178773372217406769916458646388074464452830713672890777196196681353096505657127207854223148624028773162633260547624062650861393526315423871977638849258008278844143242064981736663487328902282614878505697797488992582345535459393900563884975724023935787088306512804444255387340660883755365293160559808372138960522261902345180919958494311727181537333902583754479615381788927873793616416 144842055437431859256348523474187380652032887071855714063133085211707814725291566951082576708526340161317698205464318268640727821112544156875387557817484027922280743807598419803157113001201112120436274857430652765203779339950251831658494419768328650988478886520970576905752097132156029423169801601956654161661882813230789503493603304620934264493502840908141364097288734634327849548595030990349087450378979558481667310072358) :=
      FastJacobian.slice_step (low := 1015) (len := 192) (by decide +kernel)
    _ = run 823 (state 3752635699575559882805685152492226409614595204701684084376294223842510986415455075161623123579264382786809706683455857616669999150268133865460590733159153454994917803500098442347373753940137966798164614057319128311329155765442200015819384539344880224113596231454183738493783504799029566269265495603725279716217813245738995090677615751309673413769080279429450535205705779508148141750978333823715486684742482881877014545517008 3182205764366560035824262027858937157042287062508412673654553593258069773477022918812803191248172686772826137650893192204911128913835162210534859223154217156680899915650984403645957810556280848915936205597238154914060008520014895332574063848521476124381559419306590292217963437075280904604708908506910231851098748566268834302565014913444159659644238290877435950583731179014889538767186371965109774368298252916607931388966108 3352399591937774316812883015429508130514609092005126621267217462007375603985128691839012994517414795213183361334476624503363389733019505088253552555525619431196451751211848722145340620723300857101102298362073372499004422511769625401832403723564326250747624725938448444037388654710737618707750702345753175823847728199276881780343582143826879974837094228409972975856200982531383202049341322069435111554820476162509478364247789) :=
      FastJacobian.slice_step (low := 823) (len := 192) (by decide +kernel)
    _ = run 631 (state 8279140768568969430977061537612346968222967681162021941765151542048455754180712511502242426595217571657847693221525095038400320159756081349158934128784730521192069818272266270225382652833751203357477716510815101474447795396920571407486437282658629313513829835396623837810061307706952099983149527678797951833593342751577869137521149252397833460286813511329700388744975499495816632583779209566766272559886419296722690013451117 1181905769028450091736767885591892879377960967272986751163900681709543740021479922562584733123179411818127578080917950951462882517195418469646621631808190941371887535057252164105218281259797063491792244581198096200884606363663321176720086402555636254361952809364502231911440463572799306326311068437286488041535418802598125592367023661676482860491279013694383942378146238745390174431164067613716771272408646693501844734809460 1426894126660614647832587080408878597844156511279844932129784991915693974252775779565551522976095995140981068036811989100343018938973232800024590114088363913729822550522829670276843470064977682972936863418009754164861759917500427419633273708217139535114064755626661870176523589755845173256231582398471929742236532528709708714920733521557101474101522421360736665042747465533950119592663966393284364219043691085442798045686600) :=
      FastJacobian.slice_step (low := 631) (len := 192) (by decide +kernel)
    _ = run 439 (state 7871622873466389286633049301794958827102069128148796164501918281531669848370904063178376485458908348926833752131937359445641952405961391125920643647734229809899721968784053168389681229920332036670934564302128244160911858311077755325534811322304421006346159822064574330642881801115718541359323861206801273840294295256532675382882189291381411708898115222545555052947060268771039087140012603475299699626104233986479990612710093 7461077530136045288859348076416783356905194112028016703005546179485812223024931002911368758159135485497485260456987786685874918921597282977954543011390241785529543630719007323547074930038431640746529770507857187506922941528340453094913574060501231794403377559965281487389459234037643695188273454690219256436956531155020866720002997285608767195608176309600891432492830011182520792008344524500216477761674476912272181943538484 7969683719254534265365419811491504790353399544128444466434177795450433730762046748866989248058194268521314685859394154532346321472200845249568781913351884690522380863691825789716423198609007719808160897248519206521161939416257490109474221344341772916426650527787281425060692526438006310211375687145397876051669058015892776030770284867261185321906068384633143078662137166397491033909079535324926509567599459227177850920642574) :=
      FastJacobian.slice_step (low := 439) (len := 192) (by decide +kernel)
    _ = run 247 (state 4884888332258123805067300761641362361094958594188898579995888832909754143418020021796552994615452978204189615018833340470774859641704939563189861090992554494586663761463186548404968942681397351874575136372081408539478362437715283281126511338965075149845420676453725941942773945385281501316920314302752091539183479209745227079476819469847162711600817783285498436515035197261288911386121264000356950250281220331950854209639071 871348448670559882531419474482851725437204136619231208684706145349143100875736907350223947138973789307470420721600712151289497684214646864545868973685866772035340329082680787207337427431333857530600306730628816276122251572275174759999757615343758173008234122932033249008262815080915373753617516372778362856918706557157245475524686361703914502538224427487708165073249395774378377035622730990642022255779819364143804414005094 196684637278423644177834143551314157436787475096756438750602352427803418326835161652505757780813036192327634663599982256352068207416559989010007713556651282055101995733696163522277661284196124178563182633945695903353202940977530747847270032962058943450157240073722396418020639169478587648748544309921772865935232366094304490938425043962309438447562587262209768057201101694758577174599429202899880049956570039483700327725275) :=
      FastJacobian.slice_step (low := 247) (len := 192) (by decide +kernel)
    _ = run 55 (state 3492121702899743880030024870691555776309711802705718310572771269511377986470039206839396930931995270368829719737098230182065972993195501835327321792355541311936684795768076871006655908712207746059598478094479540644444190224321113782180431428050324015380198171762310234590144161649793830264508840090402039467356699179654123421057703150513095958324399400002147014445301234423476732778734446297446609776247935069250058576537489 6761780816320528207783621698006496068386873900997662311646355893413523176821163514828062843374819444350588567876039897007536719239264547135361916111554977859849876197056409050294830809600732535721718716838073899663747891799288600697440869510574642402483260847686099752019686852135249991343243418758059698875741599490192844423424168673387011140701819232179105217365910075071487295041173350358448213599250104784757805686354128 7468401112159551602607159465574045811913292096999755489698868976959295160358223670335601911029936493556445337514241213790499266170683425851595920733041586313693513441013236495106892675163482158766522085641730850471778288546351783062938133391175871555477561299930000333568424635837104330336193389721915972248345819853915695755185370385517693748316141380623970244983578933061647399781015944314935572370900284507979316445085408) :=
      FastJacobian.slice_step (low := 55) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 55) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve6.prime checked

end Index87Curve5


namespace Index87Curve4
private def modulus : ℕ := 2418492718357852284271427845951156791371334199029441360618587122732090551840952311304472200485430434397498509756081012388441328182247576943009563670883871730417549697413569917746740189892515371392895230286871966984214854328361291378699978761311309031089599204256253745086961329821745296647539781788436450116909793425279469839732823614239643045416358625836032839005221589861001442900853715053935892411329979623695102063489465620990467
private def coeffA : ℕ := 1816474616551142057397699783937829132808354653598774604174690279233022994177143178956507542138657549116066791703809627788465778247862618686590936895195106807573716912093681860957160606796936256769394885147376720001821851273423576435669439236433278088675218710755907282490583851567599223577165453484233553783731775532707291808994945758161672578252499082242355219690024607261037991638594498880707521455766327539497624255680775932401214
private def coeffB : ℕ := 369062502599844731937789550115492023718935672587979414375120515984297721533059018611829469270268157065322962399280956681912628342440855171565026519142577653667924929157862930467621043565267134795395007469212211171277681065195963295550397900011562091078194331104015205313628141403613313745522406406746912276664670739499295188548640529217188520485644420489318365229842937876438185517781541645455795616521067876106121762381324401379594
private def scalar : ℕ := 9714411463203328507087634839082716883570362268583038666123409606703770455172629231732872700886130251749253088671302069159970674327741631139908876059308834515699661664782362075624959533610586609877999318655084414289165180327126424551204451788795829749118605624368031785055372954530935511573429607554075830062910754202301238169608216009839590202115927388758679618041369415207176390884321054549012963760541726235889220583615663
private def baseX : ℕ := 1650419919728551467126498670750793004851697517092199586009142939534772147710485594341582258651487102864455328384587033252665834345193314638029100637852460664655702544656252256675263389702064496306891762306839224166421093586164556885376382623041584272708461311988744553059347941451597110598546202446289006008224500478375992772263704793690443514076571683443149646710391584002263153157812325049006416720188847274206172517587226328849560
private def baseY : ℕ := 555017290904316156569822136869190114340398906066249272553049997252982383381279721800525487946304231346324259119809414011266162371095277419335451668925887225825971286030055889379815337190446986515290831778286155641861781071836594321491859908147096336670379241692688022185595443298854040509452874319055353489521524284831079799078387302927769585307054987663702462635865283911060774643317747255601739018433749775081552897579299046746972
private def discrInverse : ℕ := 516378411550151352498078480476717184465584670855792970931459013657687555322420806503529739532378045934034228472358796559982757146838754773187713573202890247565416814702399577167926653279256833659767352811092575094816189807733554926503712637020138540150469185527997740649241205990019251508166326342648192731086340558631104493849529082986380011638442605070698624573049349216389217320262653642377223249877689168102899739976492639585280
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 1409 none = some none
  calc
    _ = run 1217 (state 1671918465242721471231741324665563176615198173358493430163164838410245641549019160258208597006904249233919972888781295056921826998935259813692603221137886930365273556046217600634809145661447884874924611467101497764111789451717323775554594411866191532852269571775212511774238196330092579869246117276032428888990040980509912346400724233871593839710002333117401494759206358414405235628213677094130288147428668869941928539174937927447778 1107987932390052089358084509005044734160364562658946198018480266718915139327408012663443574968313693952862213365270297118271087167715267606124076035966930146633860212677952427228447376443819995704425589985376229535818816333847811657325400558220679450296836526328182310426549533897275181166096286436959219750728338963271960066681482106259175166424673272280097850479254323354016922163632252954722877432867122206622503415877661187416126 2026173282054963582561012466138250339379568055653444521972692453393897903915391090283639776335928208028319211142391051616929797333206398481619057319265815346659414505027644483753352585369443001798129402050465330737394470986138574467651766186122665127929771261838217335879463754564817537334641299495822635924006390002442560568164174588354869164582698891326189700079533028223974397378110921516139155656898724671666985046504209611056610) :=
      FastJacobian.slice_step (low := 1217) (len := 192) (by decide +kernel)
    _ = run 1025 (state 1191559441960508915337133582090326120516956023286538905707345418912444974169613328509906260438396955460668321504503177409560904123400873630139862795901713867168963137959529167103710515953099934636563678205303950676971416335571354292378729005751735431565486000501869629651388086393594112175130312256980583791486041363097193938619944067822973032786222258189273736883096511225573361038936372472137456770520036547778358681462861054248693 142828340659736274033033684544264015631621947480308078015085911500402890272608419990859553615314676875476190849795477425618384464982050790064857635227961638510183266478619961988061104993958131638454499126060752537842454562743299323741596731279782140380945580782565108040780256608370168968108994855717291587110560499827816186556766119965459524087107155481563282606198929379399589038745433206938334289573938764448860934782177030310023 1359627853935316788659340280680609251058351150699484762858741516643737044524253611694010730174532036616995957958476048457736617082770842208161671737478585540369203694519551278906665019002369789743674684040255313932659036433002431434126886634933272117900704811111175282695809441788054384846382562066031133996506573362289339679201899354410407189316652502728505882135922869047979891864746853508382717758190573797443149291356476668031823) :=
      FastJacobian.slice_step (low := 1025) (len := 192) (by decide +kernel)
    _ = run 833 (state 2015546004528719494152772992340657913125770364251485682604837015251239713432346579488689014444796793685054570421153989721622078065522695467548135434902375752454114994825873149088840295746776582061643372086867851729661719222701116346112105486940056306225965542425046923736571978194262531663096107914690571669695243175339254907663979305837663873849547967802077488652632524579704309603198804893779744857539611905824992389195246364276408 838906219757875511927939189091809971113851184041280944729161792207384445360048231151874507237225786827767887039201187553192085120144732237266033319053100603853128336077734858379275639705684185252864079570616234493364170045947384543197611685298462884240297347007494884762728388061672923637702428778606137605397943085649213342848157810189563071273510807209704657381624752735248654558627706509650514942271729206445624727379630094254194 1900111258727248367465614848850518500902109574817636943744003017650571826208458091751073609594992383252293827567236368381734202903051901012447952303927557676553716267169622134333654135151684411210915764901445587766055867640674019838044024927870008531982157583832608903220714939990972923819514668729067706826521175277938014152172963366522718430459139941191649507932743739303290912793438344128986810489887892144315081974941988781639682) :=
      FastJacobian.slice_step (low := 833) (len := 192) (by decide +kernel)
    _ = run 641 (state 2027496427850804815918529012489452986672483902026656374955827280046460406819579755524595015025706386769238057557682727237283023941690902687157133740974250479252360161393125577365204715758245580065959838553652548112516379239869980797209483233900034628531178714576102251083776838975307655092506564820790018641979932364343700839130009781256537331203002598940824456508914026276781105912774526819010985887811286197250448798656009437442952 409365266352655346170151223110912682332911225384614310198870927588355052470130759488371930696764869770844738790655133814859725695239650899624232437162537211179932962863319684155963423430670347423317924331204401055432022833059893303941712418838733879269367326276759148194830066768754433609193528455811334624726604434224344547988760857907644744798890888002019539001572552233706971385434612630208351819740962945578544905002816171871029 702529107143508137429186700488827662329212139608038562206049954664792114797302807241903557386789183995939482837787468069142587434913907517507449228732799594595402737223057948685264648616835933482159767375144463589154480240699168387307964175906171270320760535412952270428049428099794257202459316913346790778277570984943511662686306835094194123756301790784645211721314467086750279260911249234937909487192587504173619713243070598531182) :=
      FastJacobian.slice_step (low := 641) (len := 192) (by decide +kernel)
    _ = run 449 (state 604520721593253923619516072151375924546834077051414476974087799848950405339590226417292029373951923203425799318399786892094649922841591015736692082859754910464788877150336572627577288878548544368196933813598493905886237055184951676893260656150512202647643062390593398051248023705019367762252162406183080581694384985272084106785798922799293034047067851774938215231666665286595155999922666242831234484599397083014753664918184807396065 1840357274896587671288734440592776163211995226421862300506944021244055757507109928977489952488365600941360225977890071539825855537320933020753550801082563597925000036858072486332471011194934553760937574985862449127088887416838331336614214809071827145800874059294694567430330371884755231774299235966210097262777444452730539910208282877737521672159122177009299069683597716066396556174554973347697006276810117647152105919880289186230353 1883257236625462557977374080169224087843814749169473702112125169426349392422299388205352661400855251829911613352199686057064272957648577867883919064112763409873946940004494736063638795729805246844898627236027458664817740444830353825382259234486027340452225432748761299570155595590606199862680756396159479603859502956115739212020208523374892353459967312304669459350484640782625213156522823137365730515187391319600019283168363940663553) :=
      FastJacobian.slice_step (low := 449) (len := 192) (by decide +kernel)
    _ = run 257 (state 1256914577522054856261184545793968320945305822869345687227514462015531273290738461224087919234533781298059074701618062876676301159244887301374290403995011731088395544547192065624781101096549656407774553564338557388549137869693434772166489071559721997786568041306846134279230915194176378864304508554163584458251389901192869568275792874160853130216701146959233575588498326313613228281096194020828039636384430283211486921446746695364304 788315180728548355571918907630327489869523578866096108400367487369827873055553773007526783420775876513929031547587651272947985894327813314419965668161537303436082478530582849765325674351536655179326343895192657887600653084380506699688180598111655451864865740727582845244255406437481649785949695084919049392724744294790399116808753929813108683381768666499695554800425510336633065618829843881810082756936936349732600865341509109630249 1186035457668219782230209655979386976201086908825004971393956565847363944228750834504194171037525228920313182941098861601748293703430355779164354544597169729796103836184743513558758335675158370859438157701887283342080245865418245371602975965638838164550750659639879545615445452876864047565573962396435692630743324033624224651145838505567851695940665583280397656278427620976646256888115326593463125639006308111807992338757539681055347) :=
      FastJacobian.slice_step (low := 257) (len := 192) (by decide +kernel)
    _ = run 65 (state 1833556849102460777794215816179696619629189633059187103944304298671617462720230376910790043726877992829889251738797255094219751019194204565233712901839226376015186033131283368325901508006996916419608635973102117472988477969533796607349414706466392188743715702900751944713860387287889237088273260595809321767464689046683125035896596092133400834047446223943754205724730113877166726255878736995854796060153202940591291041436203867451787 1370878014579106646467375552944264140696434976545508163484913512121547270969787339081050890156926246651781417992598140072464524982470716921003745649043313753774330949307497226699684096003691593244475206466759306760580875966977132685734595204780491331625390257551349536680927976309503058291436247775676845164559065307862262214674471513131731640640817954837148926213296558510888967041128717781739614588122570134024489618952697481578587 1628790627316170435324266487347451530334026389313239831427950583904901594185878874388697410158484925845526929193161254218836139646194139806909209247563445679808609038003615463706102551850951550378006947705985540646282236110483052134053659027322611087021813405102293660130014262399706134458262194438196983055935150894386659908239326046115451832723613775947768162560288349634229139562895595901710702436354529020049932749834379420438048) :=
      FastJacobian.slice_step (low := 65) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 65) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve5.prime checked

end Index87Curve4


namespace Index87Curve3
private def modulus : ℕ := 365963899649191849803668190221483094513518919662936037247443984824697210214021062794281428905254847902595076997780422713606553339209521095439264165114476586375053202662923986383518978794345533483801513351779179172084406432938600577538565852230345792102534131698717507581561679956834999383381207784543917665911207065942251866800754646188610407826158944150244941198476290332896635379188491406009675847171591710973074209518294784816080276437
private def coeffA : ℕ := 88279254836697270659291935336343708596968093194888357346471445098498815936988862485289083773111413978946302231814308322425854006494380568986902192203660538872706057671770717269401740739504432006540277378412136689546599835901802812954761594849984320554866670233691295960492269759277895818480708268874044514240169024466343916794576439429638107345961123174656146297371706452099778011223760286930123936759038653357436673357536585014268040555
private def coeffB : ℕ := 364051592758009181034397593657384347280240900953897975069192810246309604722470478301865126578081891150910354817199644417506827084789646851560412873895865760367601854397252262793878106959470950146195915330205729526979316820671950257727067225259568671250369042210291819978639314771093819826108920771271409363281959360418345527745136870312254582770937929706665148553114055499954506213581661372286366964082301631213840061720119419230722209496
private def scalar : ℕ := 2418492718357852284271427845951156791371334199029441360618587122732090551840952311304472200485430434397498509756081012388441328182247576943009563670883871730417549697413569917746740189892515371392895230286871966984214854328361291378699978761311309031089599204256253745086961329821745296647539781788436450116909793425279469839732823614239643045416358625836032839005221589861001442900853715053935892411329979623695102063489465620990467
private def baseX : ℕ := 354523373429198729695037339004220263911724591820206189921452487711086165642568403667041228059340018555244621884020948730199483817980060333631597857336539065463870108071268327560137649896992867077281378828660319151206292524856275527631042051416907218594735981437179616071365927935112650953692332420860751917677314957581295417367829375347451225985263883162010452396719174985446589146895555481968372874362978528391738606606982364355495684124
private def baseY : ℕ := 330529197083720935890210089337910693093035031918308110411566421008568540934299434668891010595906731599405715495667254912778458124369002035879057483583096212069567515143735392354871966336302687282490425337518182619012093580894268381210319147354184291068133106331230142876889001517630876882341945588810515587433785731957236968188927620777442302475024436517129852183867456490340951962713249253291814852298047000999955936063636894733062448023
private def discrInverse : ℕ := 314749342099804417103907126934278514649303797624708480522371770152886069017826096918175288492830021704659689052860255700629236489496504037957153801828528652664468867115524348009115138568354917888833047186788024943571430348490786028812854523070729236635010436569594148172263871679409346834610747344475161166901911780388042507918437359095774961853875216744094975558750295662995862081128210707462805395565960974297637095376459295083768792044
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 1437 none = some none
  calc
    _ = run 1245 (state 179727359473349916536663488022512585558724464863628991983052268605528885972830643746343534467253299509086081351750431034072559999698113574328508880674550061999582479591305817688171670633006265741763348552332415349061035079711542215452531902845619857805490294135587347146381728975653805218481555038032266999241586768038345766128737761397721501031274482383126075922331357622543173963256874389058220921527187311242209209675067563786058794628 5656690443868225956053261700903359216910198693100552328585294057473570825215304337198845649897817524375793566264302382179588616744643045873589092300837593348414816199379904783478485106774963224505886221901916751393372875828616376284985422939739740632031253621243124130915330486676937189438164067020299551061174864799054321012275777846692605652630032716771992566293161484597324438777468178472955057941731661453237259362955541418338195561 305727314226957399811143162923908203221853573062586465956821665710270773240266045949858219291826612743377645980703793745865983452465527417050529772792822624576214833093941754562501102259408648674164338152170297904630415230029912315712769022785303221132415901696837653646441736199857603019111108851281190922267930652790702051624530132596025029974502490885848112093974107239388801895154621714614681343389976323160032780291422299530131200299) :=
      FastJacobian.slice_step (low := 1245) (len := 192) (by decide +kernel)
    _ = run 1053 (state 213035478538548129748764842345640061422740865207226620161642612533262294863161503119993128957030825210307125674369781873582532356073754984183205554545042852825484606539267818187209815616466136248941670475313168984711617124058790197605702839163222340866778451260369462652632084265379765504640191493479030304541923922848598810394034036068303984886588556626052922196029681091772154271466796547754820613286260504948263408687191234463643589107 255459885969117304485034054758440591662909256430260850883132407768609387104774941726608807405311040551184482429291562544806600638288095892928113440409559186289666062761416837634441965287116573860405408155352168079903151878791966282231370448508940190615591314581516369836648744800860785629706605421176815189158005833615519953525876252196981740158647847946343727839083987081014529647928410236212615073647332186946195193161230700306092892305 44216298778625932702776381237743046946178843816995320540284096807952381092323019060847257222292014684894715317336916380088962728329713194518827606361670001226126148118668285376754035776356136267951166999499115968147909292020379307938469468215986409214728410586400679088823646814152876949151768163463674899798907459400147837315157667269521749365122666505202346640639945412621656378862822902853529233616693628594261931026495201495401650061) :=
      FastJacobian.slice_step (low := 1053) (len := 192) (by decide +kernel)
    _ = run 861 (state 34698727835580974020745846607369447008638635320975531194282545880099856091119785713350393306116451461649126621930505478861207660290172419391989270261600201825228380229004751039900936964126749221445106499335755183357124313706871944102856129396781753495129093335507004570021559746148077100199105320686209576106801120369973753202901388045871496019662877370051242299662237115755609717785352831230925403908537092913922046614096823379836991228 233161615000765776551456552873950468555598015547053142146418101228246780251696003488034581027118666916570574785151443047155784405209454053437807890540507892455246773929822713300430386797952349160068617893439604117080712213143771875121645376929423321780727686803970528716817931624636611042671814617987961634251546990278029521736325365147309790233395827846287780601402924340463637316159784152873177221449752470731349964594548687824758798044 37811212995630437553547078537018063149040669385686681756134888917252575518640145494250132049224264808010538913765776591231002827240926284481023918813197624073310879307067026270098884651026966506357516864424910723318879463492501442130215727756177730516960656341570532492000416454021472019486714374366757007380537923485310735201304292407551994157005872839287097467236914019538711251800621631870959927651046751229230001222789211801446050306) :=
      FastJacobian.slice_step (low := 861) (len := 192) (by decide +kernel)
    _ = run 669 (state 335012318544450280426826969430492031331856345204175502663446212557459051092729198726044745026544512291341675087318433017231852690435886516067017942345542534531889055485808232011283383609305539162447694755038604997748270432129497984706650525211829009462276375027800274797843941754517009957639950089287936076212159995062357856030002529949261992259249678288947641043794315861030332684377470662600155771794621136352858653498427666580139107322 217068464740382364972557851271359224419528744421069063088422786132315596789492240926357908836292051193711794503198479501095995245290735212214152818600292984732574452766641186537585389675288236514098234986174298497955693167944499523129930043734871516724748410805145203365613103333876578256795667772829405142309089409179666572557040467914345465262439728360027199968825219246805334039216750376895277721358061783942037039192121866607529138892 361454154726400136661391489878031422381499855229192901044734047907479665336876514145335658065562519460630267361953687790002059125477883947338920954266164033840570572372638890850663781368592235241066386869635471557265063624267179524920147621270423115506049555054609438543664930978668009071882673152640960771818312850414255319350608491445549534635902951678340116240343877488594444225558179555829118299001242604890825887647430016616542823127) :=
      FastJacobian.slice_step (low := 669) (len := 192) (by decide +kernel)
    _ = run 477 (state 16581767154048245974562647077313381663056568470231834981102501519521193739107225273909341041565984212947034113030933220670595874931154179030284194096122476033274019587554977333433009830708126665141438404531303153979668144550152970160403043204653583198039450183089993007340917753385210180817753367357071093519505328364483541853967301606446699148962567337523023703573379617764367033846714190685628696483031804542323082296617478095268579203 351142950995713318654543227916459574016977121031849438700652563221991336618424394240104932135272640114066850806076588209094514078937128154412910793026156147058201890000355343941179993795217876702122843436671629507643496383295107183006382627415370918792222572933799327490672650362985156312610901936174449416285425296053130214216645462321358152527058312892844321220649249726101621765984101511892793048347986683656664719577815704088491184769 260648335256347257719380249120805385257199299592008216950258901057074550252737080392370651700048221412735192440294976793152878114071471486473770652712860813971694575651885211996119658767795909893158029076891337868981174017718875257665428668820590285906950496838151231197552251144973189077907374052434080169424256640065924913837277407451740638088097139493872072444815541897370326042683507699037383423603691394395579286153488181972821306592) :=
      FastJacobian.slice_step (low := 477) (len := 192) (by decide +kernel)
    _ = run 285 (state 230385941388655633908400828631670166065181161935628497928318813791351645673560808769894243146437449511078493147601130922116171366730405377886987685068160675542752786286768118529590942889217535452927493250570019143461992489943458164644415370223646142237483184095947793238837691460200697099446154547007811762350327356307703869383346367352574609806440632906057391785793098487367247328887513532366216338857203627923303597240770543965332678681 209060661776155584045175364377076802181785209748502845302898024225163665461057455724380767012066040944503371756767222720186787651304110425139916643772474933155126128877556430913702980248247755366173704280665945312035605878305586030112285257071837893387524409163268812555669455040300980024913543698491012980937919190350153934846040738077825642492686594975506016368924999789075045989687189157695328194841304833754276095614156597217855832867 249362571635949585286431624446142173967873589743901259538166288716816175213281311085961913938379327350793358846525829353143137240972451384458221087768273837856583284093060170813217810510650871644992519563575681850309277524886818835111287021359683466049245880922107003113714195784533945939732262247836933529635328318272718710696611546012976382364225389582152058446924379290942777547785193129821411918867064339549199431161565905591291259644) :=
      FastJacobian.slice_step (low := 285) (len := 192) (by decide +kernel)
    _ = run 93 (state 328924162824891687903983102475129019636659780263199037478991520672071287240074808951590530994948175714233908553211818371191118951289737739486823318664805419525406216242632520191569645508227386715085964035347190618608348540990085310466875426057207275459320605914007141848597098967910712613942167196651733760162943092299487793274262420398811185225834043165521972601878971286510738967038739789438840105039126149223411836475976901535576760664 351190153533003620370237341331868653814652533072252302324578553193945442752558545303438978802569175442819489698945834604308892327525055927254042097889268561505400666430095911465450973430807542544817795622212679811051942358970324957419327273706270192007539979633102326079558826204289869711072803827103461724006092333580256030602409729346899886580650515341564639040628786236146254025757109501615692587035967860101059965058722357449085134381 135288682498578980229746505779402556258277714155933748445817465215062014011723299619544841733307888343129282305237138770050570424642973467751624647720647626861350749215049460664297474296563073526910011101655068132630719652909671992576928671412152908953612908601463502353662123844057583615161251114377981633337639428889412564814792384412373208013813973680670164826521272384649546212488555903737423650250142242315119859643089459421539016115) :=
      FastJacobian.slice_step (low := 93) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 93) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve4.prime checked

end Index87Curve3


namespace Index87Curve2
private def modulus : ℕ := 1463855598596767399214672760885932378054075678651744148989775939298788840856084251177125715621019391610380307991121690854426213356838084381757056660457906345500212810651695945534075915177382133935206053407116716688337627175462081946708848223600828503657753103459166241076979817557491885823300279253781563387548242259258572930626385562502447417368704623927504014356822495138556312046653236833298763864157633983147653262853269753531739981129
private def coeffA : ℕ := 0
private def coeffB : ℕ := 1286613731696084163837664056649637731914505498432158423964571619353109887941798843721320058598448917890919928063608371883449341844955139545712226508913952388899298794616414398250742147742085145676150297187525851137351755936942127808610538687598384333246894396515868388269484705500235514276158588152919838694737967631303109079576013919195777024235153043352551333762551689521528596853111062964057063847561830488703909158107356368337627830121
private def scalar : ℕ := 365963899649191849803668190221483094513518919662936037247443984824697210214021062794281428905254847902595076997780422713606553339209521095439264165114476586375053202662923986383518978794345533483801513351779179172084406432938600577538565852230345792102534131698717507581561679956834999383381207784543917665911207065942251866800754646188610407826158944150244941198476290332896635379188491406009675847171591710973074209518294784816080276437
private def baseX : ℕ := 416584305688614867520190920983936278838292212791857493755612094957152459705613842894055543464766687994407266251597857687610845658944522559998544057261805975994988432585517604458831669802598285162533879346987462402051915979951350460936806747256165031302586645217609455778881909577906978887550289598471533839889331120985467601741138541385587414302527119423242906027883986031257864846177682884065572265896806080006416428187069272078272939606
private def baseY : ℕ := 376862732666404721343288256800511651627774109088478683853287507916220087187778117186591078017848477968460580960730133448387288337311930304082499237805300921933169833408642091722913125461088500322457151647530707433248025426430224146370937318425382317906351115519999402753440330595868241560740274722267071296731645741699049808685503909121258212945021798335372039144175394541328005152842647424084852088011283112676246147633937690255031012157
private def discrInverse : ℕ := 897623177248715108029446887362072622723597471479742187956404382580797182273856924668756186028252301822020941949811307209700461786580693091146983463668662447206943521477233157620145433767334439921755288695917562438234296524327452125246702814130313204079215002872096331479782154490160793262772475304109228322933842961584484706001966346738316010969791607599529907465452165228007112660151251182958188976160123551667870750179404592328020546079
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 1454 none = some none
  calc
    _ = run 1262 (state 818162740952467809792385039926904978160980260681685357317140617637686069502855258686483620723559038000581759106479022371431448648432371382763983102280878384225522928266480972967551878941391743384530268881791559335907569157612353811399039152091597986288714357010218571695179068269511027175533416726639926072704010040579092001451196124414036420563044274779318849691775016799444339731272467142345548113548520294281112919111203927435137200635 487153868902246445375081471713717998759554567598544506627062362073857462425185628901067432436642398866236761146922415294194319686167603771303186546953624243108444737609883695787149581796916538928363278351404912449933740309840292343826394532737508872677726220357628997551546298466920926521705915753634247954872923076355060092085208689868923352860055277161341644657421432380986151242743087216021738142736759005742540928448601999143170009152 327439383513929663755913419934822904302639376815924452136525264205340536236887914511230262080930853347911322973245334447234378626292366131659945364117555152100618384997799625700278691800537174775989366574708879972707767042831521742438290351924127655574207436275268804878194917701121667945793536698868831532880835840040935852151183373850056734928398546645706554639496767311433520821583524803367853449600334620021611693407569285591062346598) :=
      FastJacobian.slice_step (low := 1262) (len := 192) (by decide +kernel)
    _ = run 1070 (state 917890586469498768547996396903181864314092355143993088290408334943282514964386637515928693502275538562836096886465732928868073559312097060547079717696813915751314765265001724843915972498057213818174245479989200097210379099241426698258262113397709979490604571840245311463046984216614193948055792044567257991111209222314874736035642329331492171798170786292161337445115949513588368574346401096255368766234097301471209545212562241782796258604 1461257139953641603432162767523879550347221030620240329688262629329461988429733457899627502289671109980452051004655113932414261396741377492115752366582140231166399453030010476200482729756977129024185517417225513718956025587416240173522684626665875149238374997254195627468555312157615818563757073696708293986023799416506336641121991587613422950533143028131194382447261391333310254559578704718464514106466905421870593684671984405167385715585 541906657577284057098239224548723245443968904042661794520864470536967459204993050681557143759072528028045930683857887011446566185172262984145061074970753060383627709336551910200230279710693205553106505614515764711298171529943431660034733702493795777775866890198005570085573078226247133970446543993479738976640327002546208124824026672154939482274446254976958607870580252910172831969471743042485901603247899272480467588918427604459479947083) :=
      FastJacobian.slice_step (low := 1070) (len := 192) (by decide +kernel)
    _ = run 878 (state 1133439431138585272376402838660421841819305124910287904633980462615534352784586818993728545294099935800922880725376940415370197501880701272774651314396574266779858322847537480563101988633061825125871082947320608954960235861428122021379304247165993760001851227917654522810238329864132831318212780303764867410404621089758859878121603522987519652436130024616481188454926157882208990333207104479295968626015067433817441650313106534037317615083 811375642672019775312669248335156917897211841616136445442002185578055288411041384867887494932742721358871322119273538817081802684379711566022047445102577546656643460535805375304405085229891398481022060255180659968220127202884133357955757179073216843363749120574778427820879053331057885490646031259904006768617165219695516021999930799959204572026309861734696178396041227465833784516488564619657670667464028272256129125602611404071968984315 99476893171739166817992273904304286451056025287489476420589450740177196802835352608929719251100865149854306348729724329928466472086532366687324562915135528435402334323714620491278521901872120146580802370674717366842787606385124815953682916384986043106187549021645092195137495245316523663535752645056165157188140929435500681625903337207066353745027316038784257007701403325485966008658174893392647530765282284996778008299123577761664277373) :=
      FastJacobian.slice_step (low := 878) (len := 192) (by decide +kernel)
    _ = run 686 (state 863337482550360001773282587636743442282438135918970582733377749179296086103778219542262617372985591866372884191132094952455277246508765163667799298131729109821288622423732319981748946152368740236090615166735160883322550427345900141736745247095212084472146285559142936610378173816365645061017736636353424778258923187580911452888277605742724203446319067117681814862712707264751869612222478718480780594353608784516366560253994147692367142612 727105720834672200740821947667793293273526918112815391145059018623810132853123171607001838044404012557562186281331664119098075589078026083112188819002186654006735363468581548862741971062863886061904743822825063508823657169801942805740833336171230701944389277132389841805000591722700683534704887668134120028120713414396241317849417157161956458903207220939270307077138843460410039520563802836773294900396362525334454345583684888500463287803 408801105829915974812418998689796725062844514354216133577275283125781248318358167192465306061902059234840688791222626854615543643708884642314467568835378814065397028395390369546137225019017975832711320483826687827271618653231422803540807975819280480493338894655904433870034446504122762092849102936341150277089614896210062217980425951835176299285363035915504069065592641321502394568186214166836903096318746620302415294974726657929232460053) :=
      FastJacobian.slice_step (low := 686) (len := 192) (by decide +kernel)
    _ = run 494 (state 364952571608799810379771621616544707586586190892563083894665478109668439263361967998398112109595859401931475207781419052941915813881846464741975115655692805807568057456478697025183478238521988939592489110345761525430885658989744119975265634870688368326116834477195716726384927924043680301617982221216460663771575166525959845351573289826195909661069048549877275598140130230678746523864848397333529760113851057443274654704209559838089622195 108219923057395792228569777716841642764386278713250725103089079381334152916643601979732779543940934830609276064517612173477826433889553184919481426869432488726282178877880781679815373651203496281445019997812141862111025402016805788593442408714387487899182038473417474502834989128147027160971908895887154076455633268931143355197191853899160136077396419351524117116039845535854657835781936754698723926353832774077841707061809084276680850062 230726477606298951114216499785110032151125896112984907238229756783370294754504350939013556147606637697266579162283672622038301105718990004603978081839654176199307658762338746975240789799037926927268626508905299744481610898977853702280207384943719470570679180885311565358565081962512971075608683642351174597765987121863454957221241223773920659749876766951552161732050928052562805280719844420318573206601422088065820056133915343641119487866) :=
      FastJacobian.slice_step (low := 494) (len := 192) (by decide +kernel)
    _ = run 302 (state 365220233514173123753780996447224724369643715799441216953389494462234017733232385573308052385363168520088794799098721645863267695350653076474407116228622562930840778765878101940673647057063525545714201879574554130206878824551574268016407241818168695882671405199700826526901485621873693212777974524286101897326911568288341098947068602754917415636478899579547365665469381240024094547822674487263010029005633694396826701612092612430477129010 447060202382724302680701654217550741945064835699717938788960690294266706852908103488580426159967303482030255239454804574149295890645634766487284467609553065301310828465639778680811624089373516812145158519393416901957404022881402309895733711271966533622427625101649226374106560096433636469210122039174654674780295801655399433232739821424633318580778868093684657679966428727589386310362895472209435113305528422127709468531438477942859233009 584420572746092912492907235449386444870279577143989078912931986111289301340169684231547866651111902473020144303479735193360747108685410349876497170993970963889200561596766660805688851591445546205446206296273799157410727925609424168683105449912163662627962920614972496053190698330668614896816042294454731528687788156907147008459984059682401020012757092379684091275595130704534785026306252347386526264093400448189350945122881231969074563522) :=
      FastJacobian.slice_step (low := 302) (len := 192) (by decide +kernel)
    _ = run 110 (state 868522086432923519197072241729170489024957379589340898684852583153686329731182947773450836929119259910831784623560533832777408049435621689494293416716584839096957426697181612868045584093738693772279950532612340704798060032907682904305271881702232899333035543713714245130010726875400264328974424625780173762637677792744016793167165853871026459290319377339430450420894599986855029537253965745612660409552653143661921379260222948144399007163 1247210037372284505621672018659431951994780474023355522030250252468712191804091993123310126299351115475274487406370564703910109701773247985656650659218654048720960606358783452513699187443163220851247358689567431190108894694775005722593120404043283408955186709658608443076243514250528681641314231158359925930401755031021010292067988061185582221399020898298730815576696150288638486135513942021874480721727289296686228438138103604726922910281 541589285894622023652375171747268447980105386290603116711926429155736669074881096240820793482800355942914277952924420264165151148766547672822856620602614639518997776756574830615822430535590299073587447858619379733618072173944610087975429922242461971122004533089489487445925117956552018611212037212091344987528506742989622248169236320973783801424776434317233597369222315738336913833696342479169282321754773033170779782268935053990145052357) :=
      FastJacobian.slice_step (low := 110) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 110) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve3.prime checked

end Index87Curve2


namespace Index87Curve1
private def modulus : ℕ := 709397908117767755080711985490796111614071708019786954467545914000145892721660394368556965472038298005025812075894785601071093967001178883832794403663857553262657876002223578628863448402289996149218664599252747266362547095439926895208460406652018796146296098845650411188359811243029074243724506604191096990329444428367567284438393816289270715393658154343006928068848682254962108896113205009135850737554273000029785144392401363242960618795414792169
private def coeffA : ℕ := 465228956438626390920427113799637681587949185044859117174839808385481120502814531652477827509328749452508923897847462055012627260727962485673443056775559980189391673435371305038370928300510163572759541003390234794127705210791424729682984876396723993805438719274955061625768574690359535758787571170862354235044148081172595455017665635792602683038768855158220868382435276758713710960992600528126673305335747609344092617439569366903224782858962974093
private def coeffB : ℕ := 27364590702674231021670537902167579856384841599803094554957970126820008207185941852283251320705133330320544159458573679950986568760548393387543297510050216872226973854082461245724693841939474648795288324244903282725295651983381571983616235640924279167429367210845880540894987184305003809683631080116813172250564420605957172952626202097256102700180585942759854862856063464382191251413240218002126998212078284726485566501502696096707873955360192392
private def scalar : ℕ := 1463855598596767399214672760885932378054075678651744148989775939298788840856084251177125715621019391610380307991121690854426213356838084381757056660457906345500212810651695945534075915177382133935206053407116716688337627175462081946708848223600828503657753103459166241076979817557491885823300279253781563387548242259258572930626385562502447417368704623927504014356822495138556312046653236833298763864157633983147653262853269753531739981129
private def baseX : ℕ := 54651132511953683980727534014402863818436896426950792157894717410867372796431688871710074120703314012611682882928645050688470820691224423059965821245705454156495305165668007222003577199912349941188743285827583918534031155350505019261855559273968316951545181637146022320004423048007837802242554106898660854963482109341600768332715890971399118086835796391930242674048550551131263616194246596854758394119101435269557787665131635420870072014101881780
private def baseY : ℕ := 616850470319980967312816053962072868751416749406340246094160264651745428411372553381291060726431022762147588861892616324175760907622552998297813797470948510868285457898919267924992298115541668277132939817229731407475808210376159326063878233823644542508507492288751546371913205426565037545847974370719291911526833686973794871036725944207112740074473546808065254684280389174973522313378778761686989494061757752844237171817360117140260419324285810326
private def discrInverse : ℕ := 293864322084013482706509077266448917592640152606124745737120850547628563155717039347636206410508219005406889138226509080482346703657886417256919997254692580490445451937023905961003586471437155485265301631892415827271319824368497899656675233445410374452336918141897763432903965151710805007618993738005402329248284457709170936258227320587158186101995713811498279762998884942821746558612526182040966153538179762101201292051893022316332972338675396434
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 1456 none = some none
  calc
    _ = run 1264 (state 618984599168844935445664077776050613082601144856104092000055842013713395686066954434452871308159647265747214824798187358692571502615969927555858670895763162130415346585891375475226146573371884527978447259556489472483068542728332198508237058019178115956260319412326580481697293684753877245833918718993274516867965282068241798410189797648237137126258565658941107136820346813968594877885683640809987810551873698842868591739303573765722415327127905915 641085129551547357743134685907743077743611071775110494378548050552451152082640117819606851898791657626825463078483973222077911021548190370439852648738173734486578086596871889019899770528427001321391834302602358926711894160265937430586420280057036339808509138999187179972441508380142315657161098290053760541447269155547249902566512863547878787538493938680188822395969579953112025956988620170236463803113859364860983246588329298215279526162386183457 371334539708594835827200258325510911687835399368909972389785850870879012371611996440716838487322181118344094510475429990841860494089606939298523492451684037981348508174199643573185343803706278412376467313213945768980708497675078573202633811940868245670471282402485921984165976373431124409721854194325574774529763960222982639626209725954525497057009878521473239092204016476526499459069486995985074871853970728555687501911113662180238909381722663779) :=
      FastJacobian.slice_step (low := 1264) (len := 192) (by decide +kernel)
    _ = run 1072 (state 17262437810991470872451065247359824046157043391264203477018812689728313690187574645880607742152636993931154007007593093738455960827267745136087115971604784516658563636240651831096032590148748812159006520397998960449273114693463315032657901810544480533142872801525805560153646977381151722701616541888138660548016776884520407966850100916455967916636865838346083020984634402388315170735966656961697480998664429886449616055651480982937456861669716797 412910493075230599651592485024571093246931733691710193976881853048966668302888879607509704855727343985286244726706732775135858607253497914099344552503524232905429717581120350080844575440232436843839505801576875157116098339968715885764312732619152348640509880366368340857574842077053289727456831316542750124654694659878338994237307481008003138954886889099058506265060138873867294031544515291156786815912198063626460747655883358817078396850265211233 245400605338550062758995186793500048842186563168728877803547688506312476453140043326272471687948997721907396422554431829692522599450318971445603126391830680266697655081143920729293249590451549794833513089809028136451556163120631842106954339119095900689171761378656106389657227150746103919422011256768134251516577028560200423092750176769842112221368489288341038068433848574425630246070413605622735196225436340337340462944154689317915041950246393447) :=
      FastJacobian.slice_step (low := 1072) (len := 192) (by decide +kernel)
    _ = run 880 (state 378118746831225183268158399479359126438760537381371585714365846037283890026846648335271256664293027679803276909158667382732412554163699257660034534893386242419366937653016361802794879767600034003961758349987626228948120382965189064118270809413460828448006344875980385325573933837814593155710979811521926363918288982799365235519375693495993531111939107109943033806200647249553477507632507640085787148805048701362234321283948617629807553461001548408 328531794809688987255145555892526830923223666050898459630528821857485975332825353033191485159142038785131287361816176094856331402493270985232096927349384586662907286179161065549957042535445906754538080901561315426725659594435230502928660023070600089010825519293177409719781723304830262956681089916394028783455509099883559496230808810050151305313173811223601601658747873082833943308355037326740074692920155861280962140198469196788470307921145613421 255992262142948408102292946534888493463420865087487246118346683167139613402018963073807415913752238246757953247307764175821274378145835673941170124345888725149517899933270320319023299882422038549481636875962418337796518563192264626872578414999663092832368283314646828616655224262468955191407543916343742510505809509617058668062143138978045177078043442932437833848763081624724956525564364168794348462912192543692587397246117084221670721278709752086) :=
      FastJacobian.slice_step (low := 880) (len := 192) (by decide +kernel)
    _ = run 688 (state 7491263434301290210258374792991085892975235821577492821325955059413283518606471318913824060796225145734831495509382057701637449693263386655358633917977836194098333300538918517645688080363034641963674537098265943965865679242037612883253513950913794457673654525103342512346239941563900688984660161177275354746921846160183282425065996519659698447942241152337860926185422346662377598964554099487065466524463876454141286601535696478950086248829217950 84008269645507783991197470765134288961536120787693480991350978057724172565652795832067960711877695488433638261851541909892713033961359085163738908203475013547107417302034143243773784657947745280782625094793967948282453563545002667803584906158298716124444947806509461218074176754345241961284960494700468210509499385956449706825056234844831540620230541240492378485020511558295666529383353892332913872445390620434602035888593799367926952583975982987 478604154992995455996731606000684598307900004002483346156605610583673024159144725731716746811497732842661787965279323992074017108844835452364760700227509890098297366834156711629343424638223825035360893915991062535650003819882932385595522204270577935117957246415866682267841940948648237016956474401608280456770393089115329262682766229234977327290317927669772226089634326781665166561250208221686467833801778304227220916681042775108919191348844482953) :=
      FastJacobian.slice_step (low := 688) (len := 192) (by decide +kernel)
    _ = run 496 (state 283597016239870982642384816687783965468619848431791378311896992985369861551027191715104139584947054369866822286158735679553181466485201217402797378384293218594802473008682670045947022750087177213656830720935724644932561250134936324804788540835795815744288068189673476246416064651783748886644056764617664585050926506384761229598564394116792131571723261492354629083213405457262316067272850534024644716069805707060777693415691839233922883310470662207 91472413860179957068244532095388429219834261798583715181193526960575605854059024644534752557247728428416851556682932892654795932286490356256858727217411804686088020967115278743860157332143053009265412745861794271967859776618876451580756525904117289215514228466135901932715126924153189800171696570364472149916777620683020654158515061736351106119301161496453461235429337194606807126887185588288192140247614693791911527814476854268482219283891017554 631199643367974808049721493877606602791752338184148044209198229241388999391976185444833379233281505414068587831903525096600952395189922997387970953303821367296260917434445265330918350599151375819073561547284316195096291911505457789676388899749549985346936575007622764808517474238813497189619752616918864377792718956410267744928287771912347669749685025842936000226464794642624734467166455543632106331026846369437948971988263278056922333493368932130) :=
      FastJacobian.slice_step (low := 496) (len := 192) (by decide +kernel)
    _ = run 304 (state 471655199149337684396659036891528655770225992029222642642058036627580546126030785456873959250054593893994409770077175507216249212706886749880308568152432780494212639851886014624237890398801846023500452052826531511606811062973937530863767607529381019095402703698398018774277339636519035713028033360163584114837484924906914211018033506955641985042308238146991702119370059843701474896387025700918729108249294815741010260804820430939742395440682499746 183771820174851578007075267399329451943975716019981722331886253485833593906808775053696266157605966451344547754495629367081530821435532458891036742412311386072647636170784662988724371907369532669605952759523686999089509802781622935654679546897601036973804562911388768740320233140524241150850745338767020966376911554767969479130433294522407421632884431915837392375388929799860022837921177134702015151991452002623321971033975933880245787219496490894 168746979604785959193178285615320444329032913342180326725762377028656827101650089401343625502110230931849472448369996552160978845206712446505629118487122285692803692782353310216672717652310699048395755828189883715972531592895398292153009095422825959605142085309325436568375053339743821200825194111901462638248086135187705480001653059261864261238237643853771965236779380185098271697394943168201017450409972595100061824825047625673619007394359620329) :=
      FastJacobian.slice_step (low := 304) (len := 192) (by decide +kernel)
    _ = run 112 (state 448004983755637575875728482486077479370259185239233753397478149992217950003811536718198463966486677086753734780989331378478656273066402787721089012170952892667215313111972876829632337963098388229711022890548760376389869234534374167788368295910657189742354358726908129986160860959971379796402730723332007887364316584520022833781050179367823514225313688258997148327298965894359296621855975027523689238156419909197356163330823419084102352264684536058 93811084002068535628383689714036077968580136598507764313866596027329051759267058771166484032397213628030318137926310068523061279275540888076966400354274895026873109076200719295897450175999288073205596005686365458148265270706591149045457072050518792140941692510424746475206636613961946138915000655012529169511600787695365727520022356189598449726948925436760955602096970091009927870143367968972880477122729727029264875915120600222346795826749557000 52060813813567175430054818566447727027110673428259284649653076703458603996314852255086232725773111311190582838021007831136715068099915919216912414523427941138607212586104569173559309371941210556109912162844936182986645548040874745959162558207401613233413499070933920456475897533371270011573593255922092515698863348083544180030918068786185179321807226605600050117360726809920858800961734052024504507072948875337592108874080579129962225052987136998) :=
      FastJacobian.slice_step (low := 112) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 112) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve2.prime checked

end Index87Curve1


namespace Index87Curve0
private def modulus : ℕ := 77777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777449
private def coeffA : ℕ := 77777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777627249449
private def coeffB : ℕ := 629407744000
private def scalar : ℕ := 709397908117767755080711985490796111614071708019786954467545914000145892721660394368556965472038298005025812075894785601071093967001178883832794403663857553262657876002223578628863448402289996149218664599252747266362547095439926895208460406652018796146296098845650411188359811243029074243724506604191096990329444428367567284438393816289270715393658154343006928068848682254962108896113205009135850737554273000029785144392401363242960618795414792169
private def baseX : ℕ := 17516158034518563634056095314001655406441789964986815012945300561605931765346013937661783667679805113052887630246803147934353033960979870648310286388367496596503709172817741183295587907276509300013196949769113916486236874509016760458090568714057580008991341278912705922337423988466571728827632067921611151922136512770285953070919330648107037390222925638193089465702535831156322504794161091477924818998814009490865930083274756294999544455824554779329229945838844023
private def baseY : ℕ := 14038801460566006529950850666800731782128058027896341734182507152004184181992109074875610298579204919383050777417071061183384753963101284864016639718403099801836607156048644510564525105378262070072834084720596840200145313509112887277292346136501245261749633833635923361068319331478159429747217441118025775227850152311348121688884496273080147426884453992585192487969974417176593676562995709488345497202079419254731342614507786284286886825554656469812679555847491918
private def discrInverse : ℕ := 42911374839014078524782854296049427442983423906555000766431874526409896617440456341600069436379067311309192692635462537578082712740254265304698680366911882244142636331761919008659478593988049067636962255631088747605699561588997232239159899616876562353669800326971635908412937188670208005430126528502890889619327530143153948735642234407323713391315539254583857055735199786975196055431828249395689574078894029600439652492723658201691188632500808668831937600266297147
private def basePoint : FastJacobian.Raw modulus := ![(baseX : ZMod modulus), (baseY : ZMod modulus), 1]

private def state (x y z : ℕ) : Option (FastJacobian.Raw modulus) :=
  some ![(x : ZMod modulus), (y : ZMod modulus), (z : ZMod modulus)]

private noncomputable def run (height : ℕ) (s : Option (FastJacobian.Raw modulus)) :=
  FastJacobian.replay modulus coeffA coeffB scalar basePoint height s

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem replayed : run (scalar.log2 + 1) none = some none := by
  change run 1485 none = some none
  calc
    _ = run 1293 (state 31524051804047162615222732227097253334795765683029810640186905262453328210711584247606469364267439676633104781697288120690903346049758906443238904370983944306957581433787795705204191372467864149280916116657199826424486086277856550620616312793621233511049414897680029129043308198897190218832647822099745720728086622551966630012937435333753170741131148956998736316538434365803559020463174393304917520371980031604957257830091485356701853399332873511443875102071175716 19734529191893655537647139675972790890087518799771609997478513808696843549574315815777022132950156454767116212019679590459123461422981489795415648059946753550300597300669400362166584962266427676507438215817922837599427572126186979553968472708728452075890165108396181165849246607294280408478085866641173066002916962383035878627357994052197924078563737969581057711616930342341194434174608651290292870702368233311781803891723519608318498378208863594993529060662588703 12610658773049208605710264557912482156282312061925377468872175670242711773416924041208172767961592420941189456034834434520400272150948450412109676152172188293435321296199177761373859611996987939628257459058477184111636920975630500443597994273194857102678373288597759940154185326224856658909267817982791330361724148467948395682867900486185221223698570043922466776194729557895479904071477207215581872463229813280764395037711475559992135663131461996967193319699190411) :=
      FastJacobian.slice_step (low := 1293) (len := 192) (by decide +kernel)
    _ = run 1101 (state 36648743127489153993757525859971609621289626807911235528201386295696607571168315589097421213868526965346085395290632839636879776055813942910900816186095211436348570940705586573950435241357424150154534295242856985375321798608979885324483827631812861352525978069496052137362023392637483054702398797066966883431083529365904949190097275090537809080661076054923803679568524679929505849517452902156214898822494876639647397354136084898600121214525435306035443669715747307 74523571402550715076872806307746528879206884950950196395331164826337691282729584351138450144281686414478877460846893566786581725136507314519717033294113455576335413794397796230161177853007972298772617038802077724324939351758883846189777488551972142324117077729050666383062864228429144273394403877575329643297301476410689582642898426979113738970927020223965330726273287439153696121615392591737040699569275692564321669994057303570799507388016109621964950325227127953 24468134944619589718647243089474030625273369076337527316185608197001200843823866235760290109649311884457013506186039172586800958678045130742144717262853398812768380627658117743681947620180807935637396931494395128847361774161949547076999014860148437983368234649223467342789648149127596993008150975866611416165908043615677871618616146333254460940132609043356350336501611057069353500740984955719249393837285096722408345144317700653449825855623823021101395269769970547) :=
      FastJacobian.slice_step (low := 1101) (len := 192) (by decide +kernel)
    _ = run 909 (state 36356467469766884461925675265492542711181219471927691188572932884411132232547581888338637781519749645228198080950255731214423307834602834407647271459368425330620529493910334274325205577119972108039984893703716076794182668489694910872588387672677318516883564109350777156114441628369320538827826267272430735460803587710096931043599983594804538018221759312714695180449479630476921084045099405509133685614191136690789341501494499711488060649594997066832665819271720849 25454349996753838000769778258649882088351189481677747196365962401010547744002354900576019902314665318068621613342350840586090362461480876304192389879304433474850676930277199728462515071929646454858770855788522419624613289270678290255290816321093333171922103192779129520952002820806571103947474540076998490794515438001342046538463983592737312955085947293148173558462758715033539329149773718372993061982928971767294622091469920182995645967302692106230749926615655901 70315255364800432013548677639005793424427004364586264882772545151027411903261331371177340761818405133010437274594706250148970200856653230192464516144181352095089208320353028981339533249256049429877409339552612681782667845212256311849583101540578469591591130636490420632282339987372659738847508257720456661539560071232661924212876237717494752856552462356595854994212171935372572035998294999010148766595204695686663288002496743389461990717789005667408938460091018820) :=
      FastJacobian.slice_step (low := 909) (len := 192) (by decide +kernel)
    _ = run 717 (state 21628108913100812065108141940571069551008742922049551844463243830177931038493251158900599184771218049744931704792664668227247383570643307517539732373108606360410261744695772760020554359569726943965595694257334185641672549130193063734127998042970418252475065207964396438756131368873017403114178248285915378867362110586053348197124105731030406017186711053556801353072700288082354221111282670861411648961920492194253697043480612773065243123102241747766994276708582951 35993082021590913962301369196306804712308150479235498517274371249309945857265814834037841100848579730895157939189652445875748010631581232741133125810230673472865614490345849296353462323303871580212854738731251449362111748700587695624768683721604360900745197024959852878399802034151674586240213453750061203821858871707098793306985890812893770056096958000328109659532872634911903820575784026793905015304990877534167570397392991587107840042113419358223008970262474647 58712480980412461849628742856608440835067370843925954067815267932587699250682749191962938538455427022191737610732117496767774416907436373667006387001762967463904719526529707435032452335487360391350728783027338949490668764013865079827303951362136656997457272021231287814995385987207828710072071639993432545986316168517506916356818448689300061917830905952746143302933407292139112753047784088722079236927252719562111597728703881515488708014663598681933505965273953556) :=
      FastJacobian.slice_step (low := 717) (len := 192) (by decide +kernel)
    _ = run 525 (state 9544880908986638337723926700559471782942935716590112138541919267858221215139972092949071984509960611218617639889845499411671992132977359197793745108683133871736646057422856105632380124953283742676088987936325388081735540883961108271024799982773376196709030640706259474403931223996445790944889596360937841128521341675582154503651203478824791897684064054221009811362652877827241896991035691704663942969099896023913000610143023173352619714053068308048435110011953411 491511072303006071020530535173085643825128050352219767269863161900967576565236206623914138050070975510289183683369985523460893864850279122157514798625048735095139505038749258725528745289699832196093905151277242318889792454756114663580787937576003502065653863792656029538154427684077386914974767932229654429029636491266977218045694897578993670286969082174026059078370478595806111958837485991239610147904598880887231666371150186999247453233215922192679461933401163 15840460722043546710771860659717918793312068352967187895010613000877522062926983396100743567836528758790959218326918553258773127360017380576884365812192026634721678132076720842469922973629609062240663119532181772194761707944903589772792319346567526143768019463683816193637886801037164275654571301757195461704419145489045028561563675224643399550001565530850053735504480681245524634869995121721853620812895554482897961296157040661697082707402191442949253089464022641) :=
      FastJacobian.slice_step (low := 525) (len := 192) (by decide +kernel)
    _ = run 333 (state 45153304476095006477189345293979717860293506704530303293755218946108451451791644252717436197535074593242903488474684964647768899736413663889850650132956867753087205491164553660672738666268606545129420556052259865561550736121111046174560897860796438281327455637779435505181023386996031804524374770280666704331344887121191875552937491131612629859261098680585240768576094467401427882047715255652649080664651363011108495466493512906120558499202659584485744204216651854 70586261355584291477716793493819557049477314755463452554062153582036446145177353067280253593063655818789791519293488303676086662622478975658475704961719411034774462261754764180882271477348690424989805952235846161560776965977343287693273218089252715500815382184485527681409351862409311367964921602271694643130758524313659605092050247236314539720493469085308563507266088130895658198955292495995611702302352254907669372672009488093754894272837488450115995576670961524 11067252629339815612716956838388779919471273344289423732834186238180832335493970403766349871087441615204854083262231979109577244811402006619264855505204968701677798703099294247890702103754172969601018455643200786496978882596682433848226314568244354054635937381257341140932674809113905950295024536601724736351537724708525622453827569563905091369089701386499098245731461293165747318411069414806757170689445836181332317869655727635653750227369573331766390464702555933) :=
      FastJacobian.slice_step (low := 333) (len := 192) (by decide +kernel)
    _ = run 141 (state 4440697111235053543385619573320384935589928207288146175533391491585800470349011072626937471839554119747614524493325802718527733519743646767808351913889649584934325017937948719704259211674606145633119610463155593924121789082314697920832304286486413072461658837263106194188444903204414280029244286799166557263868220068348672565230443171966450292100116128717440387230698439166899639577230355125603118012413117983285473443646820577240720295925834524607623616706985840 59720247956875283346608958217464014915975287472310219793700730328980461815167382401121058392733991427788149654710868955875429842941845936181367567623536459075873642583112856327181558016916481368296133238754436297170323890804540094484423196898939223750473140399311101381298172900301750110297571428381723381255847191702153439132213450383439334008154470388398114441730991253401550441572401114373610255865448753516395339558755954040983909801350398419277464641247273095 42091253634978098482311496905970226937401507951896261820331688118750869026155756763691471874160536249683865431683157450199750764806204034552116076423729248270297295530463821043012113452308143441018220491516172807279233783212071132623668348540449344364675342409135484997467453700804372860449078111256418885598752292574679769053823034148283383590629705288825921313500254301104636243755867162824300539713320675435561598168833295874128921047742053975563356768915483651) :=
      FastJacobian.slice_step (low := 141) (len := 192) (by decide +kernel)
    _ = run 0 none :=
      FastJacobian.slice_step (low := 0) (len := 141) (by decide +kernel)
    _ = some none := rfl

theorem checked : FastJacobian.check modulus coeffA coeffB baseX baseY discrInverse scalar = true :=
  FastJacobian.checkedFromReplay modulus coeffA coeffB baseX baseY discrInverse scalar replayed (by decide +kernel)

theorem prime : Nat.Prime modulus := FastJacobian.checkPrime Index87Curve1.prime checked

end Index87Curve0
end OMA.A113889Witnesses

open OMA.A113889Witnesses OMA.S_oeis_a113889 in
theorem OMA.solution : OMA.R_oeis_a113889_R1_H1_R1.H2 := by
  have position : prime 87 = 449 := by
    simpa only [prime, rank_449] using
      (Nat.nth_count (p := Nat.Prime) (by decide +kernel : Nat.Prime 449))
  refine ⟨461, by decide, ?_⟩
  rw [position]
  have hvalue : prefixed 461 449 = 77777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777449 := by decide +kernel
  rw [hvalue]
  exact Index87Curve0.prime
