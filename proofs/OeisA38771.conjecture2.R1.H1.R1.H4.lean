import OMAReductions.R_OeisA38771_conjecture2_R1_H1_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The elliptic curve addition, scalar replay and reduction proofs are adapted
from HexECPP and HexECPPTheory, commit 3a1b9813b1d1876ae0c89f5cfc20da05547bd854
of https://github.com/kim-em/hex-dev. This adaptation counts affine points
over a prime field, checks a stronger numerical bound and batches modular inverses.
-/
namespace Hex.ECPP



/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving BEq, DecidableEq

/-- Natural subtraction interpreted modulo `n`, for canonical operands. -/

def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/

def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

/-- A canonical point has both coordinates below the modulus. -/

def Point.canonical (n : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => x < n && y < n

/-- Infinity belongs to every short curve; finite points satisfy its equation. -/

def Point.onCurve (n a b : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => Hex.ECPP.onCurve n a b x y

/-- Complete one division branch, consuming exactly one inverse witness. -/

def addWithInverse (n x₁ y₁ x₂ d v : Nat)
    (inverses : List Nat) : Option (Point × List Nat) := do
  let u :: rest := inverses | none
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- A candidate inverse produced by the Euclidean algorithm. Every use is checked. -/
def invFuel (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ u _ => u)
    (fun _ go n r s u v =>
      bif Nat.beq s 0 then u
      else go n s (r % s) v ((u + n - (r / s * v % n)) % n)) fuel

def invCandidate (n d : ℕ) : ℕ :=
  invFuel (2 * n.log2 + 3) n n d 0 1



def add? (n a : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  match P, Q with
  | .infinity, Q => some (Q, inverses)
  | P, .infinity => some (P, inverses)
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ == x₂ then
      if (y₁ + y₂) % n == 0 then some (.infinity, inverses)
      else if y₁ == y₂ then
        addWithInverse n x₁ y₁ x₂ (2 * y₁ % n)
          ((3 * x₁ * x₁ + a) % n) inverses
      else none
    else
      addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
        (modSub n y₂ y₁) inverses

/-- Replay accepts only canonical points on the supplied curve after each
addition. This makes both arithmetic invariants local, executable checks. -/

def checkedAdd? (n a b : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) := do
  let (R, rest) ← add? n a P Q inverses
  if R.canonical n && R.onCurve n a b then some (R, rest) else none

/-- Accepted checked additions satisfy the raw branch and both local arithmetic invariants. -/
theorem checkedAdd_facts {n a b : Nat} {P Q R : Point}
    {ws rest : List Nat}
    (h : checkedAdd? n a b P Q ws = some (R, rest)) :
    add? n a P Q ws = some (R, rest) ∧
      R.canonical n = true ∧ R.onCurve n a b = true := by
  unfold checkedAdd? at h
  cases hadd : add? n a P Q ws with
  | none => simp [hadd] at h
  | some pair =>
      rcases pair with ⟨S, tail⟩
      simp [hadd] at h
      rcases h with ⟨⟨hcan, hcurve⟩, rfl, rfl⟩
      exact ⟨rfl, hcan, hcurve⟩

/-- Modular subtraction returns a canonical residue for a positive modulus. -/
theorem modSub_lt {n a b : Nat} (hn : 0 < n) : modSub n a b < n := by
  exact Nat.mod_lt _ hn

/-- A successful division branch returns canonical coordinates. -/
theorem addWithInverse_canonical {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point} (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    R.canonical n = true := by
  unfold addWithInverse at h
  cases ws with
  | nil => simp at h
  | cons u tail =>
    simp only at h
    split at h
    · simp at h
    · cases h
      simp [Point.canonical, modSub_lt hn]

/-- A successful division branch used exactly the next checked witness. -/
theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, ws = u :: rest ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  cases ws with
  | nil => simp [addWithInverse] at h
  | cons u tail =>
    by_cases hu : u < n ∧ d * u % n = 1
    · have hbool : (u < n && d * u % n == 1) = true := by
        simp [hu.1, hu.2]
      simp only [addWithInverse, hbool, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨u, rfl, hu.1, hu.2, rfl⟩
    · have hbool : (u < n && d * u % n == 1) = false := by
        apply eq_false_of_ne_true
        intro htrue
        simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at htrue
        exact hu htrue
      simp [addWithInverse, hbool] at h




/-- Replay the remaining `bits` of `q`, from high index to low index. -/

def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- Calculate `q • Q` by binary doubling and addition modulo `n`, verifying
the supplied inverse for every division. Return the resulting point and any
unused inverses, or `none` if a required arithmetic check fails. -/

def replay (n a b q : Nat) (Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  replayBits n a b q Q ((q.log2 + 1)) .infinity inverses

/-- Verify `q • Q = O` modulo `n`, with every supplied inverse used exactly
once. The certificate for `q` and the curve's nonsingularity are checked
separately by `check`. -/

def replayDone (n a b q : Nat) (Q : Point) (inverses : List Nat) : Bool :=
  match replay n a b q Q inverses with
  | some (.infinity, []) => true
  | _ => false

/-- Every point returned by an accepted replay prefix is a canonical point
on the supplied curve. The induction follows the actual bit schedule. -/
theorem replayBits_facts {n a b q : Nat} (Q : Point) :
    ∀ bits R S ws rest,
      R.canonical n = true → R.onCurve n a b = true →
      replayBits n a b q Q bits R ws = some (S, rest) →
      S.canonical n = true ∧ S.onCurve n a b = true
  | 0, R, S, ws, rest, hcan, hcurve, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hcan, hcurve⟩
  | bits + 1, R, S, ws, rest, _, _, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
          rcases pair with ⟨D, ws₁⟩
          have hDf := checkedAdd_facts hD
          cases hbit : q.testBit bits with
          | false =>
              have hrec : replayBits n a b q Q bits D ws₁ =
                  some (S, rest) := by
                simpa [replayBits, hD, hbit] using h
              exact replayBits_facts Q bits D S ws₁ rest hDf.2.1 hDf.2.2 hrec
          | true =>
              cases hT : checkedAdd? n a b D Q ws₁ with
              | none => simp [replayBits, hD, hbit, hT] at h
              | some pair =>
                  rcases pair with ⟨T, ws₂⟩
                  have hTf := checkedAdd_facts hT
                  have hrec : replayBits n a b q Q bits T ws₂ =
                      some (S, rest) := by
                    simpa [replayBits, hD, hbit, hT] using h
                  exact replayBits_facts Q bits T S ws₂ rest
                    hTf.2.1 hTf.2.2 hrec

/-- A successful scalar replay returns canonical coordinates satisfying the curve equation. -/
theorem replay_facts {n a b q : Nat} {Q S : Point} {ws rest : List Nat}
    (h : replay n a b q Q ws = some (S, rest)) :
    S.canonical n = true ∧ S.onCurve n a b = true := by
  exact replayBits_facts Q ((q.log2 + 1)) .infinity S ws rest
    (by rfl) (by rfl) h

/-- Scalar acceptance means infinity with no unused inverse witnesses. -/
theorem replayDone_eq_true_iff {n a b q : Nat} {Q : Point}
    {inverses : List Nat} :
    replayDone n a b q Q inverses = true ↔
      replay n a b q Q inverses = some (.infinity, []) := by
  unfold replayDone
  cases h : replay n a b q Q inverses with
  | none => simp
  | some pair =>
    rcases pair with ⟨P, ws⟩
    cases P <;> cases ws <;> simp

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

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A consumed inverse witness is an actual inverse in every prime residue field. -/
theorem inverse_witness {p n d u : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (h : d * u % n = 1) : (u : ZMod p) = (d : ZMod p)⁻¹ := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hdu)

/-- The coordinates produced by a checked division branch are the field
secant or tangent formulas over every prime divisor. -/
theorem addWithInverse_reduced {p n x₁ y₁ x₂ d v : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ X Y : ℕ, R = .affine X Y ∧
      (X : ZMod p) = ((v : ZMod p) / d) ^ 2 - x₁ - x₂ ∧
      (Y : ZMod p) = ((v : ZMod p) / d) * ((x₁ : ZMod p) - X) - y₁ := by
  obtain ⟨u, _, _, hdu, rfl⟩ := addWithInverse_spec h
  let s := v * u % n
  let X := modSub n (modSub n (s * s % n) x₁) x₂
  let Y := modSub n (s * (modSub n x₁ X) % n) y₁
  have hs : (s : ZMod p) = (v : ZMod p) / d := by
    dsimp [s]
    rw [cast_mod hp, Nat.cast_mul, inverse_witness hp hdu, div_eq_mul_inv]
  refine ⟨X, Y, rfl, ?_, ?_⟩
  · dsimp [X]
    rw [cast_modSub hp hn, cast_modSub hp hn, cast_mod hp, Nat.cast_mul, hs]
    ring
  · dsimp [Y]
    rw [cast_modSub hp hn, cast_mod hp, Nat.cast_mul, cast_modSub hp hn, hs]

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

/-- A raw point represents an actual nonsingular affine point after reducing
its coordinates into a prime field. -/
def Point.Rep (p a b : ℕ) (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .affine x y =>
      ∃ h : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
        P = .some _ _ h

/-- The checked starting point represents a nonidentity group element over
every prime divisor of the candidate. -/
theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  letI : Fact p.Prime := ⟨prime⟩
  letI : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨.some _ _ hnon, ⟨hnon, rfl⟩, ?_⟩
  exact WeierstrassCurve.Affine.Point.some_ne_zero hnon

/-- The witness quotient in the distinct-abscissa branch is Mathlib's
secant slope. -/
theorem secant_slope {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) (hne : (x₁ : ZMod p) ≠ x₂) :
    (shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂ =
      ((modSub n y₂ y₁ : ℕ) : ZMod p) /
        ((modSub n x₂ x₁ : ℕ) : ZMod p) := by
  rw [WeierstrassCurve.Affine.slope, if_neg hne,
    cast_modSub hp hn, cast_modSub hp hn]
  have hy : (y₁ : ZMod p) - y₂ = -((y₂ : ZMod p) - y₁) := by ring
  have hx : (x₁ : ZMod p) - x₂ = -((x₂ : ZMod p) - x₁) := by ring
  rw [hy, hx]
  simp only [div_neg, neg_div, neg_neg]

/-- The witness quotient in the equal-point branch is Mathlib's tangent
slope. The inverse witness excludes a vertical tangent in every field. -/
theorem tangent_slope {p n a b x y u : ℕ} [Fact p.Prime]
    (hp : p ∣ n)
    (hu : (2 * y % n) * u % n = 1) :
    (shortCurve p a b).toAffine.slope x x y y =
      (((3 * x * x + a) % n : ℕ) : ZMod p) /
        (((2 * y) % n : ℕ) : ZMod p) := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) hu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  have h2y : (2 : ZMod p) * y ≠ 0 := by
    intro hz
    simp [hz] at hdu
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro hy
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at hy
    apply h2y
    have hsum : (y : ZMod p) + y = 0 := by
      nth_rw 1 [hy]
      exact neg_add_cancel _
    simpa only [two_mul] using hsum
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne,
    cast_mod hp, cast_mod hp]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_mul]
  congr 1 <;> ring

/-- If raw coordinates equal Mathlib's affine addition formulas, they
represent the actual group sum. -/
theorem formula_rep {p a b x₁ y₁ x₂ y₂ X Y : ℕ} [Fact p.Prime]
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (hxy : ¬((x₁ : ZMod p) = x₂ ∧
      (y₁ : ZMod p) = (shortCurve p a b).toAffine.negY x₂ y₂))
    (hx : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂))
    (hy : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂)) :
    (Point.affine X Y).Rep p a b
      (.some _ _ h₁ + .some _ _ h₂) := by
  have hsum := (shortCurve p a b).toAffine.nonsingular_add h₁ h₂ hxy
  have hXY : (shortCurve p a b).toAffine.Nonsingular (X : ZMod p) (Y : ZMod p) := by
    rw [hx, hy]
    exact hsum
  refine ⟨hXY, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hx, ← hy]

/-- A checked secant branch is the actual affine group sum in every prime
residue field. -/
theorem secant_rep {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (h : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
      (modSub n y₂ y₁) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ h₁ + .some _ _ h₂) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one,
    cast_modSub hp hn] at hduF
  have hneq : (x₁ : ZMod p) ≠ x₂ := by
    intro heq
    have hz : (x₂ : ZMod p) - x₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := secant_slope (a := a) (b := b)
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) hp hn hneq
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep h₁ h₂ (fun hxy => hneq hxy.1) hxF hyF

/-- A checked tangent branch is the actual affine group sum in every prime
residue field. -/
theorem tangent_rep {p n a b x y : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (hpoint : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (h : addWithInverse n x y x (2 * y % n)
      ((3 * x * x + a) % n) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ hpoint + .some _ _ hpoint) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hduF
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro heq
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at heq
    have hz : (2 : ZMod p) * y = 0 := by
      have hsum : (y : ZMod p) + y = 0 := by
        nth_rw 1 [heq]
        exact neg_add_cancel _
      simpa only [two_mul] using hsum
    norm_num only [Nat.cast_ofNat] at hduF
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := tangent_slope (a := a) (b := b) (x := x) (y := y) hp hdu
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x x
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x x y
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep hpoint hpoint (fun hxy => hne hxy.2) hxF hyF

/-- Every accepted raw addition agrees with Mathlib's group law after
reduction to a prime divisor. -/
theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    {ws rest : List ℕ} (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q ws = some (R, rest)) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | affine x₂ y₂ =>
      obtain ⟨h₁, rfl⟩ := hP
      obtain ⟨h₂, rfl⟩ := hQ
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hzero : (y₁ + y₂) % n = 0
        · have hfield := congrArg (fun t : ℕ => (t : ZMod p)) hzero
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_zero] at hfield
          have hy : (y₁ : ZMod p) =
              (shortCurve p a b).toAffine.negY x₁ y₂ := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve,
              zero_mul, sub_zero]
            exact eq_neg_of_add_eq_zero_left hfield
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := h₁) (h₂ := h₂) rfl hy
          simp [add?, hzero] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Point.Rep, hgroup]
        · by_cases hy : y₁ = y₂
          · subst y₂
            have h' : addWithInverse n x₁ y₁ x₁ (2 * y₁ % n)
                ((3 * x₁ * x₁ + a) % n) ws = some (R, rest) := by
              simpa [add?, hzero] using h
            exact tangent_rep hp hn h₁ h'
          · simp [add?, hzero, hy] at h
      · have h' : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
            (modSub n y₂ y₁) ws = some (R, rest) := by
          simpa [add?, hx] using h
        exact secant_rep hp hn h₁ h₂ h'




open WeierstrassCurve

/-- Over a finite ring, the nonsingular affine points and infinity form a
finite type, via Mathlib's nonsingular-point equivalence. -/
noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm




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




/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ ((q.log2 + 1))
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ (q.log2 + 1)) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ (q.log2 + 1)) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (Nat.lt_log2_self (n := q))] using hrep

/-- Arithmetic on numerator-denominator pairs for generating candidate inverses in bulk. -/
abbrev Fr := ℕ × ℕ

def frMul (n : ℕ) (x y : Fr) : Fr := (x.1*y.1%n, x.2*y.2%n)
def frSub (n : ℕ) (x y : Fr) : Fr := (modSub n (x.1*y.2) (y.1*x.2), x.2*y.2%n)
def frAdd (n : ℕ) (x y : Fr) : Fr := ((x.1*y.2+y.1*x.2)%n, x.2*y.2%n)
def frDiv (n : ℕ) (x y : Fr) : Fr := (x.1*y.2%n, x.2*y.1%n)
abbrev RP := Option (Fr × Fr)
abbrev Batch := ℕ × List (ℕ × ℕ × ℕ)

/-- Each prospective affine denominator contributes a numerator and denominator to the batch. -/
def frPointAdd (n a : ℕ) (P Q : RP) (st : Batch) : RP × Batch :=
  match P, Q with
  | none, _ => (Q, st)
  | _, none => (P, st)
  | some (x,y), some (z,w) =>
    let dx := frSub n z x
    let tangent := Nat.beq dx.1 0
    bif tangent && Nat.beq (frAdd n y w).1 0 then (none, st)
    else
      let d := bif tangent then frMul n (2,1) y else dx
      let v := bif tangent then frAdd n (frMul n (3,1) (frMul n x x)) (a,1) else frSub n w y
      let k := frDiv n v d
      let x' := frSub n (frSub n (frMul n k k) x) z
      let y' := frSub n (frMul n k (frSub n x x')) y
      (some (x',y'), (st.1*d.1%n,(d.2,d.1,st.1)::st.2))

def frLoop (n a q : ℕ) (Q : RP) : ℕ → RP → Batch → Batch
  | 0, _, st => st
  | k+1, P, st =>
    let (D, st) := frPointAdd n a P P st
    let (S, st) := bif q.testBit k then frPointAdd n a D Q st else (D,st)
    frLoop n a q Q k S st

def batchFinish (n : ℕ) (ws : List (ℕ × ℕ × ℕ)) (v : ℕ) (acc : List ℕ) : List ℕ :=
  match ws with
  | [] => acc
  | (u,d,k)::tail => batchFinish n tail (v*d%n) ((u*v%n*k%n)::acc)

def autoTrace (n a x y q : ℕ) : List ℕ :=
  let st := frLoop n a q (some ((x,1),(y,1))) (q.log2+1) none (1,[])
  batchFinish n st.2 (invCandidate n st.1) []
theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

def checkRough (n a b x y u q : ℕ) (ws : List ℕ) : Bool :=
  3 < n && (n % 6 == 1 || n % 6 == 5) &&
  onCurve n a b x y && (4*a*a*a+27*b*b)*u % n == 1 &&
  2*Nat.sqrt n + 1 < q && replayDone n a b q (.affine x y) ws

theorem rough_sound {n a b x y u q : ℕ} {ws : List ℕ}
    (hq : q.Prime) (h : checkRough n a b x y u q ws = true) : n.Prime := by
  simp only [checkRough, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hm⟩, hc⟩, hd⟩, hsize⟩, hr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  letI : Fact p.Prime := ⟨hp⟩
  have hsmall : p ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hnp)
  have h3 := prime_divisor_gt_three hp hdvd hm
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep hp h3 hdvd hd hc
  have hzero : q • P = 0 :=
    replay_zero hdvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  have hl := prime_order_le_card hq hP0 hzero
  have hu := card_short_le p a b
  omega

/-- Recover the constant coefficient from the point and verify a complete step. -/
def compactCheck (n a x y q : ℕ) : Bool :=
  let b := modSub n (y*y) (x*x*x+a*x)
  let d := (4*a*a*a+27*b*b) % n
  checkRough n a b x y (invCandidate n d) q (autoTrace n a x y q)

theorem compact_sound (n a x y q : ℕ) (hq : q.Prime)
    (h : compactCheck n a x y q = true) : n.Prime :=
  rough_sound hq h

end Hex.ECPP

/- The Pocklington verifier is adapted from LostBee’s Apache-2.0 proof of sibling H1 (PR 44922).
For each index from 121 to 133, the certificate verifies a prime of the form
primorial plus a composite offset below the cube of the next prime. -/
namespace PfA38771

open Finset

-- Modular exponentiation the kernel can evaluate

/-- `b ^ e % m` by binary exponentiation with fuel `k` (correct when `e < 2 ^ k`). -/
noncomputable def pm (k : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ m => 1 % m)
    (fun _ ih b e m =>
      bif Nat.beq e 0 then 1 % m
      else bif Nat.beq (e % 2) 1 then b * ih (b * b % m) (e / 2) m % m
      else ih (b * b % m) (e / 2) m) k

theorem pm_eq (k : ℕ) : ∀ b e m : ℕ, e < 2 ^ k → pm k b e m = b ^ e % m := by
  induction k with
  | zero =>
    intro b e m he
    have : e = 0 := by simpa using he
    subst this
    rfl
  | succ k ih =>
    intro b e m he
    show (bif Nat.beq e 0 then 1 % m
      else bif Nat.beq (e % 2) 1 then b * pm k (b * b % m) (e / 2) m % m
      else pm k (b * b % m) (e / 2) m) = b ^ e % m
    have he2 : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
    have key : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
      rw [← Nat.pow_mod, ← sq, ← pow_mul]
    rw [ih _ _ _ he2, key]
    cases h0 : Nat.beq e 0
    · cases h1 : Nat.beq (e % 2) 1
      · have hev : e % 2 = 0 := by
          have : e % 2 ≠ 1 := fun h => by rw [h] at h1; exact absurd h1 (by decide)
          omega
        simp only [cond_false]
        rw [show 2 * (e / 2) = e by omega]
      · have hod : e % 2 = 1 := by simpa using h1
        simp only [cond_false, cond_true]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
    · have : e = 0 := by simpa using h0
      subst this
      simp

-- Pocklington's criterion

/-- The factored part `∏ q ^ e`. -/
def fprod (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun p => p.1 ^ p.2).prod

/-- All first components are prime. -/
def AllPrime : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: l => p.1.Prime ∧ AllPrime l

theorem mem_of_dvd_fprod (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (q : ℕ) (hq : q.Prime)
    (hd : q ∣ fprod fs) : ∃ p ∈ fs, q = p.1 := by
  induction fs with
  | nil =>
    simp only [fprod, List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hq.one_lt.ne'
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := hfs
    simp only [fprod, List.map_cons, List.prod_cons] at hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
    · exact ⟨p, List.mem_cons_self .., (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)⟩
    · obtain ⟨r, hr, e⟩ := ih hl h
      exact ⟨r, List.mem_cons_of_mem _ hr, e⟩

theorem cast_mod_zmod (x N p : ℕ) (hp : p ∣ N) : ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  conv_rhs => rw [← Nat.mod_add_div x N]
  push_cast
  rw [(ZMod.natCast_eq_zero_iff N p).mpr hp, zero_mul, add_zero]

/-- Pocklington: if `N - 1 = F * R` with `N < (F + 1) ^ 2`, `a ^ (N - 1) ≡ 1`, and
`gcd (a ^ ((N - 1) / q) - 1, N) = 1` for every prime `q ∣ F`, then `N` is prime. -/
theorem pocklington (N R a : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (hsq : N < (fprod fs + 1) ^ 2)
    (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1) : N.Prime := by
  set F := fprod fs with hFdef
  by_contra hN
  have hN1 : N ≠ 1 := by omega
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime hN1
  have := Fact.mk hp
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hsq2 : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hN
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · rw [h] at hsq; simp at hsq; omega
    · exact h
  set x : ZMod p := (a : ZMod p)
  set y : ZMod p := x ^ R
  have hx : x ^ (N - 1) = 1 := by
    have := cast_mod_zmod (a ^ (N - 1)) N p hpN
    rw [ha] at this
    simpa [x] using this.symm
  have hy : y ^ F = 1 := by
    rw [← pow_mul, mul_comm, ← hFR, hx]
  have hord : orderOf y = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF hy
    intro q hq hqF heq
    obtain ⟨r, hr, rfl⟩ := mem_of_dvd_fprod fs hfs q hq hqF
    have hdiv : (N - 1) / r.1 = R * (F / r.1) := by
      rw [hFR, mul_comm, Nat.mul_div_assoc _ hqF]
    have hx1 : x ^ ((N - 1) / r.1) = 1 := by
      rw [hdiv, pow_mul]
      exact heq
    have hcast : ((a ^ ((N - 1) / r.1) % N + N - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, cast_mod_zmod _ N p hpN,
        (ZMod.natCast_eq_zero_iff N p).mpr hpN]
      push_cast
      rw [show (a : ZMod p) = x from rfl, hx1]
      ring
    have hdvd : p ∣ a ^ ((N - 1) / r.1) % N + N - 1 :=
      (ZMod.natCast_eq_zero_iff _ p).mp hcast
    have := Nat.dvd_gcd hdvd hpN
    rw [hg r hr] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hF.ne'] at hy
    exact zero_ne_one hy
  have hfer : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
  have hFp : F ∣ p - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hfer
  have hFle : F + 1 ≤ p := by
    have := Nat.le_of_dvd (by have := hp.two_le; omega) hFp
    omega
  have : (F + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hFle 2
  omega

-- The kernel-checkable form

/-- Everything in Pocklington's criterion except the primality of the `q`s, as one Boolean,
with modular powers computed by `pm` (fuel `k`, needs `N - 1 < 2 ^ k`). -/
noncomputable def pockB (N R a k : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.blt 1 N && Nat.beq (N - 1) (fprod fs * R) && Nat.blt N ((fprod fs + 1) ^ 2) &&
    Nat.blt (N - 1) (2 ^ k) && Nat.beq (pm k a (N - 1) N) 1 &&
    fs.all (fun p => Nat.beq (Nat.gcd (pm k a ((N - 1) / p.1) N + N - 1) N) 1)

theorem pock_of (N R a k : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : pockB N R a k fs = true) : N.Prime := by
  simp only [pockB, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, hFR⟩, hsq⟩, hk⟩, ha⟩, hg⟩ := h
  refine pocklington N R a fs hfs h1 hFR hsq ?_ ?_
  · rw [← pm_eq k _ _ _ hk]; exact ha
  · intro p hp
    have := hg p hp
    rw [← pm_eq k _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hk)]
    exact this

end PfA38771

namespace A38771H4Cert

def n121_38 : ℕ := 0x46b1b71b83f29454e902c22d9c2862f1
def n121_37 : ℕ := 0xab01b889d0988a52ef907b7a3bfb6356eef20bb09
def n121_36 : ℕ := 0xffcb9cff5eb077c6a78c1707672bb830407cdbbec03a833
def n121_35 : ℕ := 0x51e2d9fd610c25bbfa72ecaa2f73c6c7ba8f27b9ae082c4c471c41f3
def n121_34 : ℕ := 0x101d85c58a01b9b4fb1f253fbdcc99c7b91086362841be84952f5b31fef2af7
def n121_33 : ℕ := 0x114dbb113d715f470ffd8eae638aee84a00855b72b5c0c1115e2527b38dd5ea2d103
def n121_32 : ℕ := 0x99d1aadad0e0bfa603f54949d680152895523dda3fe54011a43f1aa4b366fce3da6a2f5
def n121_31 : ℕ := 0x297944232fd6aebc75bf87b932f5d79e82613b4762ee27883bafaaa8574a212da55e81df4d1eec8a25e21b1
def n121_30 : ℕ := 0x3e35e634c7c2061ab09f4b95cc70c36dc391d8eb146490155d0e3e9e926daaecf893f583454e7b377114167d
def n121_29 : ℕ := 0x7466d9bcc1c4096bf07a0e6d4986fdaa60ede4dfdb283e035abd3942f03f4681d538357894ad85632b600ca7cb
def n121_28 : ℕ := 0x9a98992eb1585c835b621b2925a748e648bbf3f94f1171713c47e0b3fda8da6974af8964dd7138eccc8de6b28e25
def n121_27 : ℕ := 0x192f23d42f3bd8f215fef754aff6444c23913e3a78f5636e4cde9efe2ad967828717d6af271f4623c1cb70578fc9694b
def n121_26 : ℕ := 0x2b13af0dff3b134f8c96432a1ac2d90017200ec7846eb4af0de43c18bfe939db5e33497b93b1d7218e887f89aee6d921d2e7d
def n121_25 : ℕ := 0x24d195339dcdb1f5d5d0f32a0ebdda74f09c40a32af9c87301e1525bfc40021bfb1e7e6227639761603362296a939021e9966d65871d789
def n121_24 : ℕ := 0x19676cedc431091316b386021cfbd6798a40d3605b60061a25a57a94810c753d89cc8e3368353705f5b9417b40525be7545e4d8a8ecfde6b71a579
def n121_23 : ℕ := 0x19676cedc431091316b386021cfbd6798a40d3605b60061a25a57a94810a4542bed414dfeed5a2d87f31b03219e07232a94724dc4ba62b212f91679
def n121_22 : ℕ := 0x1510478304465f8ffd1807b4296dbe1690161416f6415e0d3edffcc308be6efe2c2c012e0e0fd97377c4f27156301641a4f06b98efd20b3e1b9c6b4654fa5
def n121_21 : ℕ := 0x14aad6bc9f2f29268488069a0fa8b9b3bd2cebc2f62c2bff6cd5cfcea0f9b2e16ad7aae8c59eff5f9b63afef49ebc72ef295cf134a17368d7d26794771190b8d2d
def n121_20 : ℕ := 0x83fb396e694c5af94937e8a8b51faa641f826d51f5adf4b81435261db75c92a4237679feb00be54390e753ec53002d63b4d9a24a1abf17a22bbe69452b00583aa769d
def n121_19 : ℕ := 0x1e57d2ed254f60ee4dd84d8a415c1eb172ca815816c695420e0d541a56f6d56aa2732f55c989411f717982c0b08129ffb1dc1b85b341257332e3f0eabf2a291c8e2a12557
def n121_18 : ℕ := 0x119736111fa75f4390b015ae36a56c716b3a10a95236a450fee35735e3d2b92fc1508e7001d68e6973b603b5f2cd70334bbf9d6b98c93a952a28a5084a3c01124439c459c0f2f3
def n121_17 : ℕ := 0x70972290ecc97e8527e156d914adac615ef4ebf56678e2a29f286a7af8fce648ab574b91cf05c467f7f11bdcb2db3dfeba0a4f362c51ac1e673c7facb56d590b837a97c935611f5d2dfc3586db
def n121_16 : ℕ := 0xa1e602cf3ecc78b2be69715ee450ff787f87d4ef7e1a617b713620a4d5d9bfae8c88e585291cbdf6d584b028b55c60e6b067f73a707221e041b7fb1d887fc5397df16459ba6deef558eaaaab8b5ed6d
def n121_15 : ℕ := 0x13c5504e2d3d56f5fccfbd19fd6ce83dd7e7c544d4e4e0712bb98b0a1da08445eca7e762721af74ea60816d5e3ad12e6e04bfe77c7c6e1e41482b320752a7a0f6378264176845467013c9e32e2fa47d1a0ad9
def n121_14 : ℕ := 0x478169e7cdd4a7327fd98342a10496f785a9073abc70d0788fd49bd336e773771ee29ecaa007dc1afb3af3534ee1c07a04034e8b90cbc92d79d1b31de620cdac3338ef05ce9de236471f0131748d8f229893a90cc25
def n121_13 : ℕ := 0x23c0b4f3e6ea53993fecc1a150824b7bc2d4839d5e38683c47ea4de99b73b9bb8f714f655003ee0d7d9d7a1a35d5f20de81e95a37e79dfafe9ce45fe165197104ab2f9e91cc959eb15399a4e452643dd28cbce0980ad
def n121_12 : ℕ := 0x3ce4342f6547166100df39c6bd1de88ec7d1f02804781186aa7b0cb1dcc11853704cfb388c46b16ef9f0340410a3008ceeab468c31866a0e5d5318a361565ee7201098f8e0715c2abf9e259ec26bb21dae349a1f405a79
def n121_11 : ℕ := 0x1307504ecfa636fe5045c20e1b1958ac9e719b0c8165857a154673f794fc579a13180e81abd61772ae1b103f17ea2d9eb73ea89861a8f6868a50d47b7895738e7a42866856e4383f2f6f84f63288949132a6ff958f1a2bd
def n121_10 : ℕ := 0x20ec500d06e4d9ebc2883873ed7b266c0de4c6178896116d43d34170e25d3a8ac81e7e08b5d80c20325fcf86fcb241b16826166adc7679e2ea86c6c7f38fbd2498b33c78a506396bd5c4df613f38e71c19df7473ed5b9b33952d3fab1
def n121_9 : ℕ := 0x6a01d7c7d3d5ab3652bcc311efd3b5406cb3c0bdabf89f145282149e87d169c4353663340c7f479a06a67c08ed8236bebd8f4115f38f881f67372d957710ff6fcceb21693b01a178c942a7019efb14ef5d2b923ef59d03a0f0247dc56dc931
def n121_8 : ℕ := 0x8bf388d8ef3951360ac0f6645927f6851ac25b9027de8e3c7b617daabefcc6eb29e45a7e0213b50e6791a13665576db869202fbb6e241567fddf822509d14fb0ca91b6bc6490aa30dd7d11866be0c6cbd4511965c7825f0ddc11e1308f687ccf6d
def n121_7 : ℕ := 0x68caea87efa03aff272d5c7e43821c66ca7967ef80da7520e9a28fc8c9e1e63235ee2c823a2e21a2392cdb666b01e6f805455b55ad13f707350bf549bc8e50204e3256a0b2d36941eb935537ba9db905a301895b3702b3474bcf262ad53fdb657a3cd
def n121_6 : ℕ := 0x18e89deacd50236ff0a65d2a82e0bdeb5a8fe72986ae251be18aa7ea616503fef6afc7a8390f61b67ad43a9b364ec2effb64367fa9cc0e488974593479565a22b3a62b785e9b22fdc099753c689d2ead5d6e43f1cc513c468e8156da071381f63b9289550d
def n121_5 : ℕ := 0xb307ef07a3affeb491abbda18caf550b9aea4d7a7803aab8651496e49c060cb88d0f6b091a1e8e4f92d5653b9656191cdee04171c78f8c46c4d784751cb867717c0843f477bd1af2c835830182c0db33696b2e87ded0f3fc6a62c47d049528d9981bc64b11f
def n121_4 : ℕ := 0x5a01d917e33717195fcc4b921bee95cd999e137bb61e37f03c315dec66c0ba9d384ae45bcf75a4a3d95df0a8f910c11817bcd662d958e85734a2ab8f5282260a3bd8d61e222c39d646a59803739a9797da08addb6f2f376199f5772097305d9cafc0589b8dc9485
def n121_3 : ℕ := 0x3e3b4719841916f88b3c4040054ff59327364b7888eae4ad199e21f0730b4106b3ebc7e37a7056d54949f364d4349581a869903a88e8ff83905e8e1acc320fc7016bc581c12953674a3dad2461e7d20330ac6021eb232468c86bce97a35015b236cafd5db4b7a0e2b
def n121_2 : ℕ := 0x2a097b8d57aa51c06439a7d57a245ea6801be9b6d708d36b05e6a03be7ce4eaf36867a07f85f086288daa86928214f6b9dc35720bb104a6647860aa0caed367e35061452aaf62b889f6091a76201d3e4b115fdfcf8de0722b49c80e282a846cff50628bf954c1bf0ebb4659ed09
def n121_1 : ℕ := 0x3fe068bdc635ce39584b9c07629943d300aa6a22d4c069419ff7717b073c7d903dda576e1c6867bdb9f441e7c9fa9dae86b9d364bc3fc0da1e818cc747085990e11572898ecf4e98ecf7eac54e1ba181595c050ec1f95956759f4fc9e59e4ba033499ffce530a8d3e2c68806e4633
def n121_0 : ℕ := 0x3be26231e9d27155c2c6e246ec6faf95d09fc380a77462ad85f7fa6356c8b5b739fcb1f73aa1e141de54fdc94d5af3d39e4e362e707bc4cac004cf146b9a778886e19bcb1854f953e01123cb0519cbff6631a0f91cc7fe828bfd017d7841ae04d9f94fa1719d42feda5214788618b25
def n122_31 : ℕ := 0x2e176b27b2ec01c63e921e6627f82c2458a9
def n122_30 : ℕ := 0x4b473b485206612f3360cb940a086c09b498ca377f
def n122_29 : ℕ := 0x505512b1675655df7b804da54ea0d60b96fd338f28addf65
def n122_28 : ℕ := 0x1425e649388ffa57a624a4f966ce392bd58bcfe27802d7b9bf97
def n122_27 : ℕ := 0x8d094c008befd8658b0082d1d0c0a173b6d36bd3e32da747aecb
def n122_26 : ℕ := 0x203479e15ec8353b7e3e619c3e3c72e48f12c5b383d5b69852e549ab2b35
def n122_25 : ℕ := 0x1fc0270c306b20a3e40f3ca5defa28f9f5edb3441e3f8db319b97dc2dcc8c3cf610c6b
def n122_24 : ℕ := 0xea848e7dc8981a0221a7b47ec5acdab3a1d241a1d83f9b88fe22e098b31ec870fae806052479910a76f3
def n122_23 : ℕ := 0x1d2843073b74891bcbd72dbcd2eba1a0dd5a7810f336f6510ac4889390c732bdc4a0b77078065898ec40b905
def n122_22 : ℕ := 0x12adcaf0a216a7d5ce95d94cf71ef38b0dcdf4eadbcf2d77ca20bec8a53a5f3c6f0b66816260432548efa5f101
def n122_21 : ℕ := 0x12adcaf0a216a7d5ce95d94cf71ef38b0dcdf4eadbcf2f8cd25208f61e1bae8db7c64a420d01368c748a1a168d9
def n122_20 : ℕ := 0x116fd063e5af5a28acdb0e5bc2e81aa51ca0f4d385b5468a04f16e8b37a8da9c03f46978820222d18b29468bb701f8d
def n122_19 : ℕ := 0x23228f333fb1b5640f24fde7f41594f138f59c897caacdd36d86b23c7029fde8370609b9f5b92ac3a455729f065ae50fed73c6e7
def n122_18 : ℕ := 0x109df75a1f9618b1e85e1fdee06b35c63d7503234b34614c843bcf585b917a06e59a61c7ba0cc9c4f9c4e4f74ffbef4d6a8830ed72138025
def n122_17 : ℕ := 0x5fbe054bb6c477dd5521699b18c53c6e2ecb8c36b228c8d37d6cb25f4ef6371ba9a9d6bcb6f0384a0eb9a7b67dd310b07ba2b930dc1c1ccefb5ea53
def n122_16 : ℕ := 0x11debb64ca5e5257d6874f2227eaf3481839b39d06f78300d25b61587040ce3d5f132d02b82076f7fe930225bf1e37ca07426351c4b7f1d058f277208f03
def n122_15 : ℕ := 0x8ef5db2652f292beb43a79113f579a40c1cd9ce837bc180692db0ac3820670a5363f5168873c853700629e0dd892b03a5d7946083944a6d1a785b71226c5
def n122_14 : ℕ := 0x17ac90d5e119b22e5385d9508cd60a5272be360e8d572ff38345d8ddba2505e58875778ab550ae9aa4e0145209fa9baf8bdddf5ebe0aeecd80e1855799870757eb
def n122_13 : ℕ := 0xc26ec67a23544604af3c93b8c7d5f560e4a97d4e4a9260fc579f9601c064c83241f89772c039b5d76afbe2ca86a9d4ba493d321ff5078051cc9a5a3f901c5fc228cdc31
def n122_12 : ℕ := 0x2351e17bf5e4f20c1fd93011a40524e80ee9adec35d9e13036e6d45ee7740ec1e92de8f1654361c49c7a57723cfcf54e342d4ecc4b3cf20772395de86b9e1279113e87adf651
def n122_11 : ℕ := 0x83296396401da431cbaae7a41771340ad4600d56042cf115ef40653d2cd3f7cdb2c8655691d6fb89666fc9d4b83f4a1aa9d16c38cb49d717b25f81641d0860120a5ec3b2efaeec1f7b7a8d3
def n122_10 : ℕ := 0xf6160b3e57fe931cf1d888a2689f799bf0cf9f095e6eac3c1a9af68076c9a5117305f66c5383ad4923dbbdb248fb848148248ca19331dc00e68e56859af8df36694591c54aac4b69f42c3db8e879d3b
def n122_9 : ℕ := 0x38a27c7db9abbab36980e47acafebd2c70379e464475a677a08ed1782242c820cd12519b2b85a5942241533ec53f0ce4bb1d22e053a669ecd27afabe8ad67c6147a99c4b55164c93673a2a7a817ac3c0c7c8a6cb
def n122_8 : ℕ := 0x455fe3c0d0f3ec8b728be17db025efdcbc6aec0a77c6d8c7732eb03d9504f478558369c306ff1882b86a9e0a3b404013f5c450ca85c5d94f3e40657fefa36e8dceef6930736a246b6a7bd0070784521688fb5593821b57d48b607
def n122_7 : ℕ := 0x179cc57245c0269fc51acb63686ffb27aae345088e2ed30de85b0eb40909a658f0722deae26ea14f27b13cada63a51f83af8b176c7cb29482044bf1a88c8c4c54d114bbe42ae93e9efcef960de42be7b63d5fc7c5c524c82a49d33218bef
def n122_6 : ℕ := 0x42687f4f4902b79369ae896e05633ba756c8bf7a7b1d8f36ee177b81d5299e8300584d4a54cdbbee93c56818aaf5b72d6054308597cc74b10d35f0016f7ec3d7cc74583cea228d2b67aef1d9f4165efc0fbb2438ecb762af53699a1ca25a92231f
def n122_5 : ℕ := 0xa4fa63f582a1dcb1732c5064770916dd070bb78c255164c571f3ff101cb4c745b75b42655f2d880d1f405fa0db266f0919ce700e135aab1b5c5c7797e287a08286deac6bbaa9edc4e5d4ce64b8333d747b115e7df9515ac2af28bb6a39342a671cb57db9
def n122_4 : ℕ := 0x259a5db91af95cd88b4baf8e35235757f2e059ab191c024e54dee6f7dc3ef8feb8f98db8ef35293b858ecf49811f05a80b12d7b95c5728efd29ee0e688c6de54fece880be93c092dfc3e9d0c3558d7fd97e17de3d00405e8cc9b79ead52645b0d7c2b5ea256ca207b3
def n122_3 : ℕ := 0x1c91c83522fe750a85d500e18b5f59dc520774207e93c7c0837b5a7b50d5d82d87899a2d01bde3d3b8f9007d589a11cc2c69d0e6547dc32fc91b8a482d25c602b671b8d59e3378bbc5449306dba6f956ddc32345c66b1d54b570e87f250d0ace0c94508a970c9fda83a4b
def n122_2 : ℕ := 0x7e6a984d1efc7b23c06f14d08bd1061afb5ccbdff30d7c11f73b223471d2b5b3f15483351b081b5bc1b4eb2588c7c0559d88b89c93a3669f76d81e5dc52ee240ede7bd00759a68a7d1e31388c89e21c96edd01577bda15a44774cb918fe220b7d2b5ec191fb9c04137f5ea9cbdb51
def n122_1 : ℕ := 0x1687bf64bea5bf723f2bcc15aaeb20b68f0c69d5c9b1473cb3afe9f898c92da231e2afe256f151e03a65de68908099a742337de6e7cfff2994132d8055399d0d76b3afbd4fa3edbf5cc134ee4c3f8e82e6edf31e5cbd4d56d20c4b1635a53ea1e170497c5e044299d90cc06f202c2c3d
def n122_0 : ℕ := 0x12159e046177129737ecaba4345d131608fa3ac37610a7ea1d4ae79166c31afcfc82b0a571415b74375fdc71765cf9555d074cc2e379d813e42ba9ee07808332b99dadc6c98212b9a41fbeb2ed931a1b896fed92fe8fe85648e6dbe9ffcc68744bd7a5b53dfc5bb2846dd348e20bb4233fa3
def n123_37 : ℕ := 0x123375d2f7494949b072f518894b4518e1
def n123_36 : ℕ := 0x7b3a8e794ba21b03bb8b7af84647993f57c301
def n123_35 : ℕ := 0x67010f7b0633da915d6162c6a78ea84b179aec1f1a0c45
def n123_34 : ℕ := 0x1112485a0c59c518b4cfe622466e16c183b9a52c159c8111dceb19add9
def n123_33 : ℕ := 0xad1571501953568c01072cde68aab5133e2ee5d5bdd5259034ff325b3fab9fced5
def n123_32 : ℕ := 0xc2b81f7a1c7dc15d8128127a35c00bb5a87b66573018bca33c617f5823f4df7880d
def n123_31 : ℕ := 0x200a1fba26cc8cef692eda177e7c0e64a6177498e696b69441baf737ada287b162b7ff49b49e1
def n123_30 : ℕ := 0xcf6909bb54c3142aa7ece89d2f329e3cd6a4bf311c3cc116c1e0374788a8f9413f53b0b186a4917e7
def n123_29 : ℕ := 0x41a03c1445d1b9617f21f599bbef04113fea207e8ae8165493c9f69f4805709c8682524a49f66dce69b5
def n123_28 : ℕ := 0x1a0f96d643dd228f886c16d07d2f330e471d93aa823f35f371b71afee11194920c75e884458c3c163fb5f9a2ba87
def n123_27 : ℕ := 0x980b9e4aa6ed5853aba6e89ba2b6147de28b2b1cdb342a33458cbded03e3091893d0857057df96d768a0f21a70eafe3531578da7
def n123_26 : ℕ := 0x484f868800e360c1cae2a12004a2183ede7dafc0f9400f11e253ae18cdaa76992f4c63a20ce4c810941f52adcdb0f0f8f596af15229
def n123_25 : ℕ := 0x1f0b33c4653e3da96e0027ac62bbb41bd56ae83ffeec81013b72b8e5f6e739c191cf30cd022f51a4869ee5a00913dbe9a6a5d6252321970df
def n123_24 : ℕ := 0x5275c181aced53ca0c306961e6429669eee3f8e9fd2436ab45e8bb22d70de82ad2bba6a7cc35f135711828c6001966966b969ad704e3e8fd6b9
def n123_23 : ℕ := 0x1102eafb907cb5d91ea3bcbd82509ca7ba9867c9c5890887355c131b1ffcda08d742da2a636e5e6285227d608c6f6e365c31c0a57b9e1adc99e84a1
def n123_22 : ℕ := 0x12373fdea0178a391def147a6d2a91bf1aae7222eea55c41c80337f56ba0a8d100ff40fceb407ee49010bb1ff44e7edd0b46a2a8a61b1ec9ea41f91f63
def n123_21 : ℕ := 0x246e7fbd402f14723bde28f4da55237e355ce445dd4ab88390066fead741462e03145489e2d013da04dd730dea7313163d18fe595cad12893cd8129357
def n123_20 : ℕ := 0x5aa5ead83979affd488791b992ee351df8a8592b7211521b9510d556e688f5746a3f9088e50867b57fba32225b967158115d804c8a8ea27e2106950ba579495e73
def n123_19 : ℕ := 0x7d4e1a01a47316263ea2669065fb07acce19b642ee4db15fe0aea4e77fec924c4c6714c44663934ec1ad7326b31d7c23c55d6c0fcb03643542e066488680911e2a037
def n123_18 : ℕ := 0x5f5aff2a5ff4d44afa89f5acc29b17c73096f102cef87f8ac62ae6dd6b093714afe38f0d82cea3d1883e0628d03c40f736074d0f154d88d89854401f40f7fe0d9b196357
def n123_17 : ℕ := 0x4011237078787ea26054b11012c033f9d4a569ede30ef5b13d24d31cc3ea3101e62cf1a656a7e80efcaf2084981d028e9062b63498eb89a87a8e22c64faded48922a271869
def n123_16 : ℕ := 0x9d5e18dcb2e9788d383e072b4b0ebbab18a28e41a2492ede6a0003ce17f9ae807a31456c09ad84bdb20ce7d8b1ab686a996eb7fda58a51273518db0d268ed31b8fdef5105c97b
def n123_15 : ℕ := 0x23f600ae6ee25a0c455a2ca364a6dde299212581ff95b935d33900de987a8e605bec425d08ed4c89f398043b30c5d2c68a86e7eaf2c9054e38e4dc3be6609a825c429523545690e1d
def n123_14 : ℕ := 0x188fc1f823910e83d8903673fb3b6e958819a127b9aa699770cbb38588c1d8e57558ae559e1d8f3e2f2dbb1a70a76aedb3e1b70bd9ff5f2e059656dea5d13b88889eb77033178909ee2faa9
def n123_13 : ℕ := 0x210b1d8ffbbb88fe4642215e9a9c0a71edde1c7917d26229957821af35bb8b9daa6b2a757e69660b36de6dc975b57c730cd688cee9cf4fc1a2aa71dd0128324f5cc8f18e446c26931284316e6e54f0138d
def n123_12 : ℕ := 0x1d6de6543c3306027692e5b841b2f94d77d9d15bd9375f6d091efe000bdb08586bc771d0a495dee1fd73c2be887916b96affb7c98e3a75a3929caf0c3e91eeb5cb07397475e82994f4f8ab8ce8ec83db0fe9
def n123_11 : ℕ := 0xa780f36284d68ce29da25f114e41f6203e5f2f82f4e789f150c4f48e87553297f0432a4d02ff91f0c15cd9470fa05a99dcee60323982c6898008c5f533dc81d6048be3805053cb9550b5c1245be647538384e3319fa8dd5
def n123_10 : ℕ := 0x130f810e79e2395d908f0df9b1499ac30aa1cfa534b5ac50bf60e5a33962599f5652352265ee22dee2c75b7737e5815cd886b26f595c83deb058f3c8de613c1b70ac07b918c4ab13164e8d80fba54464559acae215dcb96d98d2b7
def n123_9 : ℕ := 0x856c8765552f918ef3e961d3d9033b554a6cad8470f7b6353ba6477691b0735b5c3f73f0c982f418337380428740d23d29e52e6e61c7848140207753986b9cb529c7d1246f09c8230e58b872f50020c07fee2252d035685b3108c09
def n123_8 : ℕ := 0xa6c7a93eaa7b75f2b0e3ba48cf440a2a9d07d8e58d35a3c28a8fd954361c9032334f50ecfbe3b11e4050605329126da2ff7b087321aa9180f51ec1cd4daeae9dc65ef587447c57eb92f4aaeb23d9640aa499815d7bf7116f1879f4fd
def n123_7 : ℕ := 0x6d8afc09de7c2e4c28e659558772368468d0b483a409be23728374981ca062007217cce3ce02db96ef4920bd691281d8152334871762c4cc726784c1fd0a6494248a47883bb1b6507db12a6377d72614cc4ff4524f342e133b384c684b6cbadba51
def n123_6 : ℕ := 0x21fafc680740b9488f0e91d91404e6804f32602858ce5f74905a8b513e0bf8efd42e20e22d4547a53ce99b81b52849e679e8d8f49c3157a6c7b8f730d92e4ea8084a4e53e7c40e784bde92fb7b8dcee4179cf29172b697147115e4c8fc7c5703e8c6b434f6b51
def n123_5 : ℕ := 0x1ae429302a13756db22d6896744eeef3f0ee22d3b195c2a78efab3f8dbb36d25c2f084ada17fb5af578c8f8590511944f46b61a20d2bb7c949ec54156abaa6769239f6b2c3a106056b9df0487c92fdefde285bb0684380ebb0a28f44aa7cce5ef26f0313629226f3e781
def n123_4 : ℕ := 0x27e1f52a23d73dffc1eaa2866bdd751aa08a5e7cf0f7b9629be8c7dd0c6f1ad7aa1ed0f6b76e35485e1b4277b9ea97372974261be40268e6d4a18574589ba38c03fd4e8a12e5647f2113ee38e7ab847bce534f24354ce478df811b1cd5cab8bcb1b1b7d7e8bb964118cbb325
def n123_3 : ℕ := 0xe3e7e1ea26f4b817aa1acc4dc49ffcd179518c9d2616afede11b1c848e70e0cef1e126659bded2328693d4b3054eef2d11b61af26850a1f365b66d80f631af3f9145aaa07d25f420cf2f4562d0bcf8b36a786603a93d76165a74c18583410b30a0866a0ceb56125f2922747206201
def n123_2 : ℕ := 0xc76ae5ace2162114b4d772c40c0bfd374a275b098153d9f024f7b8f3fca2c4b513a50198e862f7ec35c15a1ca4a511476f7f57941b468dcbfdc396708b7875efa31c4b3f16e78d071ded062c1965d2bed69997ab174dbcf7bdf2a9671af29ee7949237f857c607b0ccf2819f5587f3
def n123_1 : ℕ := 0x3994e2a9e5212ee2ba6f97ad0180c5c7477222767a710a0c64fc33d88cd6649f79e34740babf7381f5de2f75f7d4cb895f48f7998570aac39a7402038c9833829a10485d02480d09b24cb9c1736776f01ec01f057399b6f9b5e8412bf2de2cf532a1967a635fcec2aed0724e66ad170d1c107cb
def n123_0 : ℕ := 0x2b2fa9ff6bd8e32a0bd3b1c1c1209455759599d8dbd4c7894bbd26e269a0cb779b6a75708c0f96a17866a39879df98a70776b9b324148012b3d6617cd28f3b8db3bf752037001b2f53f1e6f033795663702adb6dcd80ad468d8e37c0cec31b0370cd06638affd675d372582a8033d2247847834f
def n124_31 : ℕ := 0x2d979bd84868d2bb52ac0a34b83c941d4963e5efd3
def n124_30 : ℕ := 0x3bd6fc8bdf099495dc81cd861e6abbffd9d05702cd9
def n124_29 : ℕ := 0x3967ae6e42278db49bf4f7d1c8d806af18d5ac16eea7ecc9a9b3
def n124_28 : ℕ := 0x160bc2ce925db1a5908e1ffad9d281e262a7d5fe8ae850b84c855c71dd77
def n124_27 : ℕ := 0x15f1863085b941931957f1cba54abb76e864e1eea47cab3a3b3b6ecb809970ea1f1264f2e9
def n124_26 : ℕ := 0x5430ffa19fd737d21a6003f7bddfb494ebeacbf977b4ad3e6452d0ff0594790326c1f4412df6c05
def n124_25 : ℕ := 0x61c519b027407c0315607dc38fe77bb30b9a5d88adf8cbaed28ed775ffaa81463fb8b39a1e33a0826a27
def n124_24 : ℕ := 0x2361777fc2f451e08da85f02d8ff60bf96dee8810a157a397f30bebf02c3a82916b8a5ab0636e37f69404625
def n124_23 : ℕ := 0x6f532d807febbfa00db946f375c78aead5366092053a92c30784e4ea9f414080604b407c054df0438595ecaa67e9
def n124_22 : ℕ := 0x1f47219fc370cf65cafb1734350e6142bc89781fe6a215eda00d45155c261eccfa445d5ec70b5c26bb54a6c537cfae3f
def n124_21 : ℕ := 0x5a0b80ac5e54797de02a83c006321ad98bfcb52625f4b8beed8ace4a3d982368dcdde14def65e0e237ae1ad039ed534093d5477cd1
def n124_20 : ℕ := 0x5a0b80ac5e54797de02a83c006321ad98bfcb52625f4b8beed8ace0654ce00be4eebe4790ffbcf6796226ee328377d1330b8663cf681
def n124_19 : ℕ := 0x1d94eb63a0754c71a456b78c638911e61c07231aea5427796955abb2806a37596e90c96bd1d05f8f0ab5f83f1e72db9873cbb78770c4112d
def n124_18 : ℕ := 0x3d76b334f81cb7dcfedccd4e89af845884ac3448a470ea249b8428c6da782e284f262f67a099cc277be856aecb24ab99666caa485e49e4a2e76b
def n124_17 : ℕ := 0xbd9cef58a86a9836033daa5d09413688134a3e4b194b56526ec2f4cb747ec9bf1ed1bfb2df120eae0e702dd1112410d27de5c5d9c74f9e9579a7607
def n124_16 : ℕ := 0x1c302c782465fc35a01476e38596260603cba09198b03252c04bab259eb710572b3d6fa6c5692cedbd42d02aff998432046e8b7addebae997627de3c3745
def n124_15 : ℕ := 0x713237e3a97287913c498df8e4a797cb3167cb5a0d1eb6e5ac731d54bf5e74a07765d8b7c155bde580c6798a5f1481e4db506c252c17b92b28a9672699349413
def n124_14 : ℕ := 0x52a2f8e3d08ccc4d72237ba70ce398c20931f6e272da5fea353ade7386c8a366383b13bd20fe6371fe993827c9d90d661683a7b1f5b51ee654b093c609b5ceb816c92921
def n124_13 : ℕ := 0x36ed8b9c7d887287c34834bf1a9b7d1b27d8539abcdbd2f0cdc4dbc08db4a1e6996d2e0698f65c04437f9330928d4447ae0d145c41446d0881cdb95617360893fd74bd09b8b2c1a87d903
def n124_12 : ℕ := 0x161809aa2c52cac11b11703599d37ab7fec37e2f7b09e4e00d9912462ab235f3b7dce65c7bcfd8d75e8709b08f4188f2a59a255bfc1e4d84ea2158dc62fbebc0fc48e79bd064be964c2d78a9dd3
def n124_11 : ℕ := 0x32eded623d390579f2de1368490750401577989b3b6b772c28e1166307a1d6df51f362151869c81635d35436b6e4495a3f0ef785e77aa67cfb3e5dac49a3a0d1b4240094714124e804c7e6ad6386cc10b
def n124_10 : ℕ := 0xd685cff5dc813ee13acf0b1f341b9e36ee6c51fd5cb9196931f09a9c0115e16388e07b137b65119c0e3567b61e7147b2c63618b4602656f5099a878e10aadc1e83d5f0ef4fe02fd478586034304dc9a20773
def n124_9 : ℕ := 0x283916fe19583bca3b06d215d9c52daa4cb44f5f8162b4c3b95d1cfd40341a42a9aa1713a722f34d4293a88a58240ae5c41651a61dff2082ba939fa56c4ee2754b70b27bf1c7f48c60176346cfe73521830c3
def n124_8 : ℕ := 0x7627b38a6a732fa20d6409202fb336244151a9288c11f2fef0818527ec990d23d263a3c9baf6aab2f37c5e1548777a57791dcce60b134a05a094ab6d31184a8e6557bd7f667a0aa2cf4ce5ce29658814e48505
def n124_7 : ℕ := 0x49d8d0368287fdc5485e85b41dd001d6a8d309b9578b37df5650f338f3dfa836637e465e14da2aafd829b5033bdbfacc628c8dced6e34e8b971184832209622108e93785108dde08731ee08fb72d28960ed0121
def n124_6 : ℕ := 0x5192609592577cb9b9af94c9354ae7180699267c25375f9894834c1a105339d182b42924bdafc384886bcfadfb681b74443130fa61b18b65cbe88d40150752e57b79d7ee98059ab3f48fe9ef7cab2af1d87b88d1e62bc37
def n124_5 : ℕ := 0x3f77fe679996c96ff6eddd0dd8db0c978fe6afd3550bec0c66d0ebf9c1fdcfd644027a5ae96829d4398bb4ad52bb436cde2c6ce82440db95420b20e4a030aa5bccb3aeb1e475791cd88bb58b67251c1473fa6b07ee703eee3f7a0f9e8ccaaf1e5
def n124_4 : ℕ := 0x122aefcf781a83f4f6adc75893434be7bbbaf33dd242af44fa23ddba35a51ecb35ff8e2c90418d268747a5854ed1a332d3ab386fc47c183b62a31ecdd3342fc121027e85c5a01120441dbed4f18f95c3aaba47e016157bef611ce85d6d183e870cadb40a639229
def n124_3 : ℕ := 0x30d3647d92c742a256f307be0bc4dbfec8866db625133709604063e4702bc2c2211ece17c3b02b578b908cd643d3669898dc27afb172914946f3ce752b510341bf0a1c13abd1c10062d0bf22317aea840b80a05a04545f64b5b8aa72366a52eccf73998ecffc3c7
def n124_2 : ℕ := 0x4785a833f201e29bcd5e0057633d5e4237bceab5d04f259ebbfe5253a0501a4a5e841fe4cfa70f7d3d70be4ddd5aab4987ea7e229c3fcb9d443f8717c1b14842fc479aaafd425bc937c82bf37a2de2979ce28b5c324f5742e4897eb03704d7727d875d36fae069d7f
def n124_1 : ℕ := 0x2f5b7e0555cddd25bc5483494d456fe651a1e70e62bea16f1330a76edd72006b1c289dfa7e079111610860cf9c2b6db1f71586c18222a98d624a0cae5720922894a8954cc3730bc77e06a234c167ff7b78d61e0fb003022fcd2d7b425aa904fea0af2c708b54b9ce739d15a1916ed
def n124_0 : ℕ := 0x275504edda10643ac8ec1affba8c568639ea690fcafb02a5c76d367a987f451a916f6f68cfee61828880d65688dfbc67c3957fa4bcaac895e9baac0201034fbe18ff9100533d9dca4d67e80d657e5bf6ba4a48660c8800828cd00030ba91889b840a319636dee2b7577e88f4e4bb831c326de4b3f
def n125_45 : ℕ := 0xa6d87786cdefedf567f8b8be78a14ac3
def n125_44 : ℕ := 0x62389e289d5c46258e810859151f7b685d1323
def n125_43 : ℕ := 0x138c821551e30610313d4fef82d1cb41bfd00415819ecdb
def n125_42 : ℕ := 0x3aa5863ff5a9123093b7efceec52057499bb59ac676393f
def n125_41 : ℕ := 0x3677396de665c4a49d3012f673bebe75f87b9f17155be48c8f
def n125_40 : ℕ := 0x4e4b628dfb324aaca1f51b4242e5ae515c5b656da13ddce320f
def n125_39 : ℕ := 0x541616285bf75312c7302cf679ca7b8f882c704c1c1d67ddf299ef
def n125_38 : ℕ := 0x57f219acb62fed22e3d4a306c9e193392828f2f6df2e567dabea5e2e59
def n125_37 : ℕ := 0xe4cda87c513eeefc8766e305af5ed918273b0064220198d16b9b08b0bda73afba33611
def n125_36 : ℕ := 0x26d435ae7ee2abdb1b737219543b9adc05125828d4f8f3feda5d16613041c6d7991c297d175
def n125_35 : ℕ := 0x1844a18d0f4dab68f128274fd4a540c9832b76a7b9b0f15419f8e46867a717195b2413f9266d
def n125_34 : ℕ := 0x69ba8113ddbc11d7a3253fc4fc1e34d1ed474b5fd80a06cafc1300e6b6ff5b5639696e11b51359f
def n125_33 : ℕ := 0x2fb887ce754954c14d25e3f9f60596e9ff50b511058b7a18a2040f0f5e2a2251ac5890e5b455e898a443d
def n125_32 : ℕ := 0xafb860c0f5046b513dec6108dc50827d78c5070fa2d73a9e61d938777367e4c00f6e5b5f3459409d059a5f4ddb
def n125_31 : ℕ := 0xf935885a73dc0d3bb8ced44dc4fab5ce4f8caf09018ca81b7e18dcc966ad1d3612dfc3fef9be5980783be7efb940501b0c9
def n125_30 : ℕ := 0x3313b0ca49ef01d65588a4135077427320dddd7fe0894c14627d6a4879dd7f455047da1657c8e7e3a284420f6dfe3d3459435cd
def n125_29 : ℕ := 0x21e1b2c8dff52456fe7308deb3e36c3b40b04c5b40a0f35091a9337da47c50f4a008fb9f13ab1a38daa2db7da7b661c808d40d8290b
def n125_28 : ℕ := 0x7bff101b89f6214ce73b2aa9c270e3cab179c683eb739b6ef73ffbe80b1a0bc331ac50ab1c1cce4ce06c58f682f437fcadf6c4a8ae517695
def n125_27 : ℕ := 0x83bf011d42958361b5aedd545e97f2075c9162ec2a2ad525e6b3fba6416c0e99cdae9831be7ef8fd6db41174db05fc840480ae16b69274613
def n125_26 : ℕ := 0x16cbf0e55c2176f7cc3bfdf4354e32b51e187829f55be159cae76caf48c0248a01d834ae43098e8deb405fe97ff52541255f85681179e8393b5fb
def n125_25 : ℕ := 0x5b2fc3957085dbdf30eff7d0d538cad47861e0a7d56f85672b9db2bd22ef88546ac084341fd7c15cf69280e8d1029ce6631a8e08bcb602274ebb3
def n125_24 : ℕ := 0xbc6db327cd849b58341fdf16889a5b210cc2413ad00b72aa3120de58d53639b291ed4e52ad385e6c4c9efd2ea8e143955dc04e747f5d18f1e9b2dd9
def n125_23 : ℕ := 0x178db664f9b0936b0683fbe2d1134b64219848275a016e5546241bcb1aa6609c4138d2ef0159252fc60efa32a6516ae08acb025dfe413ed7b439bf29
def n125_22 : ℕ := 0x21b054a2056a8139a12f7f22364a8dcf3f468fe4a378d31567302e9b9b7bebb46da7ecf55e6e2d52a541405f012f35de3e797d83c69f0ce5f5fc493d7e5040c93
def n125_21 : ℕ := 0x2041a160010c579754b0835ed0951f6d23edc33400a7d49ea2a0bf3b8fb17ca7d5e42d882f88bdc26edbe2096079a6382be8a8e7dc61e2b53e644bb9acbed19d2635f6d222d391
def n125_20 : ℕ := 0x19e5329be27c4a767edc3c6e57357704eab6f8e72f621bfde423589c71f97d08ccc20853f4e97cd89de2803e7c09c14c69d586b2f9f34d637718445305a16a6ca44ad5eda73ce7df128e53
def n125_19 : ℕ := 0x50bd3729ce2a064835e47434d58895a7fb3ee48ec8824b866146e0341cf6aecccd1e37faab9955c05df77f1de8a24ab021a84f2c384e6e211127cca2a2a4656fa274a180d2249cc76347f2fd97c1
def n125_18 : ℕ := 0x4bb163b7314765e3b2862cf188300c4d7b8af645dbfa26cdfb327230db2743e0004c547b00dfc028a5174b16442ed4b002d1f7e8e3409ec3b8879e75b3396c365d3fd0b65bb9583921ba893e05583
def n125_17 : ℕ := 0x21008f2a3e3d37ea5cb6cc4a139aaedb695f8283f9a19b8bb208eb530bafcef2247e1faac39667f35fe5c82a876f90e7014b344c88db50cf3bf6f979700103d0400716fdc2d911a8c44371cdc849f776f297
def n125_16 : ℕ := 0x8d45b5aff81c9e1becc161eeda0fae99c68604854e9b071b7d68b9d74e48c49fefc5155fbbc33e20c8d009573c5382a8dde64009d67eba51d8383f9e3b8a67f34b2352c16144ae02a443aabf18bdac12039e722878f
def n125_15 : ℕ := 0x3a5b8bcd70bdd250090ce2346a93fa6005c1dc5e11388a2f9b0e02c4b0968f39114ba9944bcfe6ea0af3efe6697e7c5bf627c041fbbecc2056668b4ca6759bee389d1f0fd283548d084eb57bdc5ec30d37d2d2d9760ebb
def n125_14 : ℕ := 0x809756a1f3f4e019d36462b4da355d93c93f6836dea46754731af7c2a5ab74fdf477585850bc280b5247200a9a1f10cd1b9c90c173f27f997603462c539c1d458232800e87798565b62669f7901403cad4f0e805811c0afe80ad
def n125_13 : ℕ := 0x1012ead43e7e9c033a6c8c569b46abb27927ed06dbd48cea8e635ef854b56e9fbe8eeb0b0a1785016a48e40153637f55ee7a56e3018039f2d11213a8f2c4d17a6e7520b2b1d92fd190f83a89f8fe582825a2c7e3ba14f1930b4f3
def n125_12 : ℕ := 0x483ac1b1d5033656919c9d6f7ca744b17064e51dfdfbd1684fed9055adc578255b6e7f380f4d47f027f5a26fe512feb941b4f94e0f15056513ddc57cb4ad2a0a44e4e9239eab6dec4da7b53be7454100e0e53629e8dff99274a426bf49
def n125_11 : ℕ := 0xd8b045157f09a303b4d5d84e75f5ce14512eaf59f9f37438efc8b10109506870124b7da82de7d7d077e0e74faf38fceeeeb2b55a81721e73f45e3f932f21d2f9f3f5ecb882b0b7a3c35babfbf6ec950c9addc3c55b0eb6f60a3583eaad9
def n125_10 : ℕ := 0x391d4b3cd0d92b91400598bb4fa8caa7141106a5aec1997a1d481309ff68cd741bafc327e367b88b4a517069a3bf6572d88dbba8e643ee51eb8170fe63d14405e115531b26979b79ba9768e6dc9a574f07c053e8cb77dd2ade921aaec4c7313601901
def n125_9 : ℕ := 0x23b24f060287bb3ac8037f7511c97ea86c8aa4278d38ffec524d0be63fa18068914dd9f8ee20d3570e72e64206579f67c75cedd240bd4a23460698eebaf8844049383f78b019fdbccec7d253d0fcf3f3f5943d9db6db412b8eeef22a7266d97c288085
def n125_8 : ℕ := 0xd93f2cee93660d77bd4549b27a4048d50493c308b578e5883ce0e66b4740e37c644fcc90f93bc633d1ef4555d29944219750e42dfe1c30eb757537acb5aff5e1dbcf58d8f563d66f695f41e9ea9ca8f7d2ae2351bad9cfe9e983dce35aea30cd44a1acdb
def n125_7 : ℕ := 0x10f8ef82a383f90d5ac969c1f18d05b0a45b8b3cae2d71eea4c19200619111c5b7d63bfb5378ab7c0c66b16ab473f9529fd24aff0a1ead77fece0df26442e951e5436a1b6c9962455d576d79fdf910b4dbd94d7a6f660b4e40219ec3d886bef67943805997
def n125_6 : ℕ := 0x42ba712a559209ce71e4809e6bb5e75b25d9fb1399b6000009a56ccd67cc839e44ba592299f34f029cc37226bd76335eca2dc1d0313c7291bb8b1b953b86fbc942908969d090292873df7a00c7f7f10a3d84b3b13be7d113ba424b18df352ade180306e64e4499601853
def n125_5 : ℕ := 0x9ba52135ded8431fa9681c8184fcab447aaa11c417e8a4c0167ffb689cbce8808a0f2928d557a5aaf7e761a29cac54927955fab2bcd7ff42c93ae613fee0d7bb601d1789061d3e2b28d8a992e7586971c1c48272024443f18ad94ac8b540df0b5c58c6eb17b97df51698f3f
def n125_4 : ℕ := 0x29e9c7a171b25c9356ae792d20bfca5ec0c82c28be3035dd7a0f16c37bb51edc1d2d75256ef34a2cba21dedaba10a806318c973281ba6b152fb7ae240cc6e6e61c7f15f53f1856c3fd80f2a7d02573902e42d33548f5ad0472766676515b8dc0b6d86509a047222f752589a7709
def n125_3 : ℕ := 0x734d5f6de106eb2c533578da65579c7729d6ab7b1534202e8708025f4511022507444d843a78c8cd8b0bad51365c523b09cf02f0b161151953ccc32d5346dbc47891f52cfa5149b89d28bb222082fd04d320a025638d64a7e9ba75af21df95f31882b4c20560b23b743e8b0e1520a3
def n125_2 : ℕ := 0x93699ec51ca237a8cc29a928f75c97537882e6a566b0c84ab9726e49d45d94653e71e16835011f97cc7b45a59e6dd5e5c90e19995b1f60696a0b03d8d09f7c0fca94e787214d002f11c7570658330337801dcdac9969fc287bf9cc7ce415d809672166b9d4c4d0aa8b5a6c7d76dbb8d7c5f873
def n125_1 : ℕ := 0x93699ec51ca237a8cc29a928f75c97537882e6a566b0c84ab9726e49d45d94653e71e16835011f97cc7b45a59e6dd5e5c90e19995b1f60696a1098de41777ce10f8e459749df8bf31e0d077b66a08bf48292dd68fcb2fdef7f99ad20a98a4aa124bb86a55da53fed5e35ce2851bc596497958cd
def n125_0 : ℕ := 0x1c5120f4a321152b17bfdcb3938c343d93bd3d2833bae36982a1803984a03dda76bfc6299176883e9bd289fff16fdf3f94e00a60da6605f81fd4d4069824eff1332be5696b3012c11e1c45dffe0ee17d161a331a54d0dbbd1fd5010992e9e7f5d85a23e9b86a7f2a1e2df1d5cb064f5b33715694827
def n126_38 : ℕ := 0x246bf8988de3e476998a1c11af2b0020f460481bf
def n126_37 : ℕ := 0x4cfa385e4f90452a5bdce8651311bedc7c8003ef45e1034aef
def n126_36 : ℕ := 0x2f357491d6cb7a6afa567a85fc7aeaa2c847e657367da80d91531
def n126_35 : ℕ := 0x399b1cf32f3ebb65a973a8c00ddfa2a9efa729b16738f8248dc16cc4496c7c3d
def n126_34 : ℕ := 0x5c048a108f17de2fc6fc0408f4ef031ece58c3338580e19179a3f37c3c8254fec35e01
def n126_33 : ℕ := 0x1d1d6faf3d468d4d1df5bd46d57f9ffcbf4998d492932e17b0d8a31185749c57b09d8a23
def n126_32 : ℕ := 0xcb8f1d7d9372fe0d33486e0c1952af5248ab46c4204ad8e8314583b4e4c8395296197cd2011a4d
def n126_31 : ℕ := 0x50afad477b870f954978d0a6c9b59740548febdfc74c0335f0d4338d8519693aed9fa38e05194eaa65
def n126_30 : ℕ := 0xa15f5a8ef70e1f2a92f1a14d936b2e80a91fd7bf974bca1d41b3cf4a8a3c3ff06749aa5d334a142911
def n126_29 : ℕ := 0x2857d6a3bdc387caa4bc685364dacba02a47f5efe2a7a6ba261a752f6aff57dd1d1061dac068da3ab11
def n126_28 : ℕ := 0x9bc602c37345ea53efa301e88187cf765585a55210e6e789dc04fb2791148edb93f6832d691c5ebadd7e9c8a9
def n126_27 : ℕ := 0x579f618df0d753cf36cbb112c8dc64b2901b2cfe2981e3bb0612b127abb8f64ee8ec19faffe0081c657a62c2e1
def n126_26 : ℕ := 0x6a329bce9187ca83a69142d1e2499c034031e87571744a09f025286d80ac3c3624439c89f72343fe33507b9adc0cec7061
def n126_25 : ℕ := 0x6c131fdbde830a6405ba3941ada611524c093c859aa9a10660d857f858c8ba0ba4d7069a4b1e2a7e8ff52ded7d5985e1c625147b5e717
def n126_24 : ℕ := 0xe4eb823b781110c25d21b3c75e110230918e9071fed9cd53c2a240556c4acc0940f5241e2569b260e3ad9227f1f1a38b40927f76df82337b
def n126_23 : ℕ := 0x7ad084e450aeb329d7ca4154b9707d56d31622c2cd47e40435a16e586f93aa1e0eb3c6d3ac5bd9085a0fbdf7c6be7ee6a34105b3a92449d37bbaf1
def n126_22 : ℕ := 0x16c3b1f4b0575e0732b22796d206a5fcedeaa3b188b693996da2d9cd26d0cb7635d77ce63cc703f825ca4db39be72617e5740c2fa93f0ffee8593b212e39
def n126_21 : ℕ := 0x1042c774959a58454a416bf1668409bf1c7e33ef8774d28c7f656c6ddfb2f2e61490dcd393d3b3b4de8a4e5599875e53b963fd1542b28f2beccd17823864a0f5
def n126_20 : ℕ := 0x2e2a59dbe47b31ef94977e35304473079de521dcf81b33f2891b94d5783706fbd4fcf32308d40790324e67d2eb3706cc73c184b5d93b94adc1b2fc7263f9163f9130275
def n126_19 : ℕ := 0xe842ce2a7ad4fa2075232ce9f6efeb4f7c67cf086e6c71dd5a007e8357b5f8c562903125f9d60fb1b4bee0749ae666d3256df7f8b444be67e941797a04b9f174fc44668733e15
def n126_18 : ℕ := 0x8cfc747275b0d5d9b051d31dce3da6695e3289555d19af046c8698b5a3d0a7644b96261284728c146f834649d90aaa6b185fdcbdbebf1bf0fbcf5181934f8c46997fe4ee98a82af85bf
def n126_17 : ℕ := 0x82d95b5a81037208eea88d464bd8b6c3f50d21139e6122999b82c7eb90c24bfa26bea54fc5c8602766d56215c0b6c60458f1e42764c7cdcbcf736177752434fa1cc51814867f17de38c2aaf495
def n126_16 : ℕ := 0x50349e68a9b6295252b3c5ba3713da93ef9ab90246eea96cb8dde9df445888646d1dde8bf93e39c744e4765cceb0af1d64365022c37aa2f081a7dbe99c99d47a32d1603f9919c0a471c4db28d1a4cc925f9
def n126_15 : ℕ := 0x8d9ce7b0cba5a0f55a05691cc93f0ded330d2ea8053d6323f667d0ee34ac50d150a8bcef2411de03d5a1bc2e1002f6fb44b286f6a701aa4967b94ee10f0fdc5196775ea1ba927898475ec17f71d6f95289e54c1
def n126_14 : ℕ := 0xfce3b60819e5306810e068418bba31cdc9620f04c46e6c28673d4bccb81045491068fa381212c7af2b3a735f6b74d97ba3a1dd17159e83d48120bbf2812edb6a07b483e6099aa571749ad246392020522f6d3a6cc4ab
def n126_13 : ℕ := 0x17b55910c26d7c89c19509c6251974ab4ae13168726a5a23c9adbf1b3141867ed989d77541b1c2b86c0d7ac75f956e2e4ce1429741dcdb8f0a4b3a06cc6e748f4a150ee114d0397877dc04bf067674c26f336b857307f9
def n126_12 : ℕ := 0xebf8fa7acf29bb8b1abf654829415d38e5495fc392ca892c3355521aa6402ea68d2ff47b11dd461393762a089fd0096cc3a793f3b6bd3f4eb1b060f14331e24627a6541f2b32319c2a45da6c8a0b3acde53d94fcc0aaf4b9
def n126_11 : ℕ := 0xa39d21ac26a36f88f30bb4b9889ad222f2fa5fe61a476e1c2597a86d7a4580587ae4c00354e2ec1692be6e24f93f48d799715bddb16305d5deb4bc32498197a3149c09726c6aedad0655e39eba691a20e5dd6ba832a268a05f5
def n126_10 : ℕ := 0x1227a784822992984a380485b6506de130c61834205a7d0fcf8bdc0865d94645d162f1ee5ea34e0261387168ca46d2ca1cc8d7ec8064da3e4d2e07b9237d4de1ea1461cf16b3a42a3e023533da0bafc530d621b03490919d7a3c631
def n126_9 : ℕ := 0x3338aa1eb0c41a9f0aef3845cffb9ea7523db7edd29b0ec5775c90aedf3a5c45277909b0b9589b4da3b328eb31680604ede8d30b94b37367f2a9295654436e79fd316a658a4a9eb16ceef0465ab04efcf6b02ffc2d3dde1f6e9d1a7036811
def n126_8 : ℕ := 0x1c302840cd3b9f7d73bab73a0d4dc2e6a90686830125445043e8a1003849442caf91c048f0f3e6d1693d159df46bb4c5fe560aed82d4e16cc2bc7d909ff1b934832b86df56469f94bfe5926e12fc01b1544935e24faee9fede9a87d581deec11841
def n126_7 : ℕ := 0x1036b327460c8b7ce8d125e42426fa5b2cb900deda68af8b2b0f8e9b60602476b3fc95d9f4984a83f3c862af1ad6f3bae2847bfc8d65be0079c7a31405a2174b473cab5867c8035f3197e3cefcc1c68c73e966ccbf70053b3480d9511732d1b5b0b4af
def n126_6 : ℕ := 0x3361573a34bb410794c8c753379084dd6d79440235a03e49c4350ca9e128ab8d29de2ddef05b9a22a648c2b965cdabddfa52675e6ce72796c67b278c9af1d4145aec945a2ae32d57775da2c6080e1bf6c297e59c1139fca0606f56eed678f163025b32919
def n126_5 : ℕ := 0x302515d55731b7790bd31bc012d88ff3a108c97127024965ac956a7ffdae5531bc0b8390fece817fb83abd506babd6abb5c36f903c9e4aead6b2f3e26c487a0cdf6d206d88a0fb1016be7f0d1efabfefebf531180271c14d7bb2e35bc958935b9ed087528b0119
def n126_4 : ℕ := 0x2344b830de2ba3f4df8b88bf6b9c3980588b7d1b244337cce7b96cb618411c319ebe4c1c0c28fdf72bd8b34ed69e5761cd5e9d709892084d0608bb57441b1ed941ecd3843c4001eec8269f90eb0cd626fc45efd98aab082d4e673b32efe91c10e816ea0d3801f7f6723d
def n126_3 : ℕ := 0x37763283aefc521095a2b1beff15f7e79e1df8b054ce29499c7d761db9d3b1b962d16279523a5d62374641f6f01d97cb577ff3e6de990e5d4716f21f71f0e048c832cbc0c0a7dc389b97ece03389af7c1f23e9989b89b1a3021b8277e4e6db22d9f81614deac4055d05e6d493
def n126_2 : ℕ := 0x684b8a92dcd3439a91a268e9f858173e5ae06e459f994362d1992710f850ac5b0bdb99f77457b60a94b562fc8ec832068eb3f2cc4f090b635970d7943d9ad3808ed1e2c5bc62f84f1419a7bf5d638ba0f539bcb013b7839beb16fef8c280e27b35b27bf8804a135d88b5158119246d9d3
def n126_1 : ℕ := 0x4b6f082c8fb46d94e54cf221f47dcb68136672ee1c53a8078488597f0b9d15ec75f1e4a57b897757ce67c3c96244a6de6091d1d02d3b74f30baaf645c297bf0659008ff8a9552c04fa4a1c721346067627c0ab4960c3171111b2c09a20ec291843b6f5e4f69d9267ba36ee105d4ed45bad82f2e5d
def n126_0 : ℕ := 0x169286dcd5f1a815649ac2bec6303e2a75c66180985ca3b9660e741c6be60ca72a0b8c22e35264963ea93db8b9c9c0172295f5a01ddd080dff19076355f43dda559f8483a07cc4cdaf10e8eccae0d5e4665b05f17b6c3c1e5d7d72d7dbad69e939cef2d67778a517807e31a266bc0bfba72eaa27ab9369f71
def n127_35 : ℕ := 0xb4f9738e612ae3da0653204cb37f2a594b
def n127_34 : ℕ := 0x893b768f28622914cedbc4353a579bf1a86892fd
def n127_33 : ℕ := 0x3c0a03dea1aaf1f91a7ff23170d9b4759d0e3a2f5
def n127_32 : ℕ := 0x104e644c607de5d672a48b456aedb12bbe1fcd691da84329
def n127_31 : ℕ := 0x209cc898c0fbcbace549168b4485a53c21e5d2b9837fc073
def n127_30 : ℕ := 0xc8579486dc847dce739e388b44f281bca46db4bbc5d710f1176886a55
def n127_29 : ℕ := 0x158422701103d6cfd9cae8d2532fcfe00c4ae04da76590f102e90873896bf07afe49f4d3ff
def n127_28 : ℕ := 0x9544aee9760aa241f6efaf33211bb22255476e1592f5bc782372ea48f4e861e99daa9607a17
def n127_27 : ℕ := 0x12ddd5db45eaa44a423ed4c68c048ed2f0460a87aa39adaf90853bc588d3063a82b7a4af155eea1aa1
def n127_26 : ℕ := 0x5fc40af0df6ac221f73651a638e57abff322669f153a2cd7d7f3d7da629f8c2f5ca2d066a3dbca03beee3b
def n127_25 : ℕ := 0xc9a1c3092665c6bd837f5de8f9cb297224e96e10f1b2acedc14dc7b8577677a5caf9d463f1270736f2dec5f7
def n127_24 : ℕ := 0x11986cbc1168cbaad3b4a25aefa4599ae4f69ac9dc877ecc36cc670c127cfd998a0e4d2070014229eee7af4e81a9
def n127_23 : ℕ := 0x41eb18db50f8a981a9bee77ccd67a5f0d9661d43ddbd5c72e3db92669d81eab175166f09e1c9bdc1389862ef2e519f1
def n127_22 : ℕ := 0xf27f461a143ca689aa710caaa0f1498f0677c668fa96e1c4dace30687e618f0ce1b68e268475129c0054d81f8040921c239045f1
def n127_21 : ℕ := 0x47fdc8cfbe020170de998fc2a7c7a1d675eb8ee72a64cb0670f52567776581efd47c794627b42ee81cfb206aebc88d259b441c27ed
def n127_20 : ℕ := 0x21d1df8c61a39ab3c93e753a4288270dcadce51da61922255a6415f0ff744aab74f1ac6d89444fdb438b72adac6be77c3319b12aabaf405
def n127_19 : ℕ := 0x5fb4629c6769479b4424ddbf92485ecea3f5c8011e5103786ea64616735f8434df98af94692f09d91992eac4d8211447be7ea9332f8f64d00119
def n127_18 : ℕ := 0x163c3928c527a6fc6c87f420dc435856b8a2622874653db94546397ec2f46c32e291097770e4c7cddf67b963d48c066e563a381bb210ecf65ee658359b
def n127_17 : ℕ := 0x1704572b34160bdb4c58bbb60401b671c520179be07ccce4c8b5b18437cf0420b00b3ecfcfbda4e7fce1902acf6851ab9df3592e909d61584f88e2111f3d
def n127_16 : ℕ := 0x1ecf709a10bf1ea90a0a428dc9e77d43b3adc7ef8579235b2ea6eabccd788943e8f3fed61dc80c6df7d71aeae99753ac6ccd60aa5be3b01b223c3449de8182ef5c1d59
def n127_15 : ℕ := 0xfa5572e3c810d91d71935cc00878d9c613e3f87a1c783f44db0c333e05735b47c4b92ea63595e23e5eefa13455108d9ea026cf08967eba2a91a1550dc007d5c4bc4373d
def n127_14 : ℕ := 0x397d36219f23f98dbbda9d36f534b73ebe3adb42225023b83f6a72a1e59492db51baf05e9f8e9e5d82ac8dc6e00286a1468898634ba1b9e1025e6ca670002b3dbb16073fa9cc0379583b941
def n127_13 : ℕ := 0x10170bfbe7167960dfcc04952d1eecfb1bcd70a48d82e04e49c230b531256e1de96af73528adc23662869f10bbe1b95fd6310272b28b17f9ee36db1aaeeb04fba9701d1266daad08746c31d4ee191
def n127_12 : ℕ := 0x6e584a2a358b11516176a5e1bdd2192550a797170c80778919f33e9a4920cba91de65a0514ba997cb1879a2ceb06d5d7c70929c634cc35da5ffd2f88b24e69dc4e208f3610e44230693644d222dbb48882c1
def n127_11 : ℕ := 0x1505685c43ffb5e7250b35623ecbaabb1857ac6ac57f0579d2f7edc1510ec95a8de24b9e38f1d9be7ba2678893f9e26eb66eda625aa4e0490d370ec71c7ae73c2a60d80e0707935f26fa21c1a99525225af96c5e6fe714e3
def n127_10 : ℕ := 0x2c043bb52c1ef738bf8bbaba0bb4561b2903270c2e4272703676963b374f90d1a2d66459be1da7a1da753457a25932b230ddad50d7950558671365bdc359608c8a98fd5aed976d59b9b017171bbbeb4e660fedc7a3d23ab29974dd
def n127_9 : ℕ := 0xdcfd3dd6fb4b1296e83464f7949afedf8a83862a9e01aef74b04c2b81cb913b4559eb02262e604eb8edd21265847cdcb93704416b1c524b447bd831952aa8762d6c19bb2b90dfd7e6c5dffc47499be919d1c8ad4abd7a98821a154ee9065922966b
def n127_8 : ℕ := 0x1b9fa7badf696252dd068c9ef2935fdbf15070c553c035dee9609857039722768ab3d6044c5cc09d71dba424cb08f9b972155a8535c20ab91cb950aba3aef3672f048235e432e26b7d9ed127cadcdf33ce35e68531bb63f1d800ebe83b4cddc7417b
def n127_7 : ℕ := 0xaaebddd4465c1060b79886177cefe120e521b9c4f6354d534405ae9a6637253d7a38bc3a987de7ce307f07a3a847892b71d28db0b47ec12bcfc68ac0041194f8b9022309c57437ca439e3a4b336d007c41b965e97a921f3a39034ef7daa9b4a98bda59
def n127_6 : ℕ := 0x1cb59e42a7d176c03ed69e85f1fc4ad0867caa34155af3fcfc6cf453ef2b43415387879dd79d25efa22556487d44040a4c1e6d81c62d5f2cef2fb0ca2cb657ea600eab0fa2bec6348cf887bbe3c7926fc93ebe3c1e08aeffb07bb64efb0d7a8c3647002d
def n127_5 : ℕ := 0x1213fb89d725fa557cc8e70911ed539f588f8a3a0fa7cb9b1348f61e87555e7d99c52778105e6040b1f98cc993a44cdb48a32f2451d0b0131426dec9955109886f9d9ff9e622e01ec14fa278fa2cb6f32b51ab1b3ab1f6429610392f818b8a9523a93998152fe0be72d
def n127_4 : ℕ := 0x2d0947e2a3badc62779d7d8ed868fb1236df969a24804379934b03228da4ec2565d2e7135ac71c492b5f6e7b2b8e8e77483486b0badf0e7ef8ee837fe897c0f2a2a0e60f43cd0d3b32abf3daf4685b776169a18bc3cdf38c45ef77de31996b46c85412361617da531a4dcf
def n127_3 : ℕ := 0x98ec777b6dfccbbcca31610b3e8dd827851b8d9d3ed9171d9d48c1911ffe7569ac93f66a1449ffe7e3aa776173927b78bfc97b29b148ca6bdb8124661bdce7ce5f58ad3637fac271f9db7aba2d8c47b1804c3d1d32d36bb1a9d30d7acc567663c26f9a0e31f69e5256c92556df
def n127_2 : ℕ := 0x1ab6d1668be480d57b9468a1494a427835d9b260ddc74780ae6e825fe67e3911e0fbb4341389b60c29c262a52222e11195c54de3d6522cac9a048ededc6e6caa8d79c14600784b94db78112b598d2321cfcc1f9dcece83d75980bbf187b89a8740199d7094a66bd7b6b8a4af36ad887
def n127_1 : ℕ := 0xedfbc5612e9a876c50e2b13d5a9d08374f9234638997e9ceaf6dbf77fea553be7329af6fb051dc8348ff8cb2222382d19d21698b82679bb53c22f1d1a3416a97d72b2fb33123386cfa0f9d3ccfd01bcb261d6a234474f2c9d584b2a65a6623a010a91e410ad3a8ec38a7a637c6c4b7f8005
def n127_0 : ℕ := 0x2344c33661e91b55dc295f972b78634e84ba050dbe5bc99e71b8d96b9e81a369bd36a14a1f8632670f6908ca8ffe1eda0ba5137cb5b38f9680a0f2ed08a5f2451a1b5fe485625c83556311768019fd08585edf589b84ea8c38212e5fb8b274304da18b23bd10f13312b715af4b281569b6b5c12cf78a9c9
def n128_34 : ℕ := 0xde4d865af2a409bda03dd1d1dd5b9935
def n128_33 : ℕ := 0x30a0f563e513e2217099b04327fe305743
def n128_32 : ℕ := 0x1fb28d951ed52cdc19256973c77c0b962d5306699670f7b6493d3
def n128_31 : ℕ := 0xadd7407dd519220719e92e56fa05bf86351ba17c204b8a21465b17f
def n128_30 : ℕ := 0x6329c7929c2a5055cc4377ecf51216db5b366b6f9d4ebffb4099929400b85
def n128_29 : ℕ := 0xad891d40914a0c96257611deacdfa7ea580697e01873da871d9ce494d004d3
def n128_28 : ℕ := 0x3cccf2e4a8f372234c57a33c6ce0b3a5695fd9f66434c5de697a103093d46970849
def n128_27 : ℕ := 0x89c0564e0ec78e97f8f68dd4e6ad1702c31a20a75fec6cfc8f354aa17d331ad8714f1
def n128_26 : ℕ := 0x1bfb1187db0088f6de9214cf3edb28ac8f9eec1f778306a60674ad8a9f5da9a12a31761
def n128_25 : ℕ := 0x14eb861ae14a95e706e71b03f4e02e18883f12db8082fffa31e4ebc846fc8ba988ac7c94d80f
def n128_24 : ℕ := 0x80c367fb928cc3876a4c9617ea4795b89f19b865a72f4d3683e24c1254d8988f2226b21b1e7dacd
def n128_23 : ℕ := 0x1824a37f2b7a64a963ee5c247bed6c129dd4d2938ed1ea7467465fccab8ab7de9737fdb7af283e63
def n128_22 : ℕ := 0x304946fe56f4c952c7dcb848f7dad8253ba9a527d3cbf1e83f30746fcaa48e1032b474048042ee03
def n128_21 : ℕ := 0x43fb3771c226adfd4212bfe9d786c8ef05f42c6d6f234565b0c7c43d2fdcada27c9a598b8f29b844afded
def n128_20 : ℕ := 0x1ec7983f7cae5d0417102d28f21b50f65bc66961e1c6fe6d7c884e32b02c9c52a7163e0bdcc7fd98ee89ba1bda55b
def n128_19 : ℕ := 0x1ef03bc68080fb3ae676a084922af907410b95590503172959eb029244d9aed052c5bf34604dbb87fcb1ec6e54e2ca43b
def n128_18 : ℕ := 0x21fd6dabd4adb40275b1d3d9a595b6173835f9d40cc1a5322da9bc358e3080b3e2dbe817169f47dcc69c7297097f1749c697
def n128_17 : ℕ := 0x1c3e6d618fede47eb6307f2b48682fb3d0d60bcb194ce4f22eb8087588b5de91abea4957d9959a57d98804224d38327877255cb4e53be41
def n128_16 : ℕ := 0x12c174a2c993f9bc24fc3472be152fad68ae23d4decd1008d306359e04772f00c3a86b85ed1c4a1760b436dabe11ad3fa55eba5cccae4d6f5
def n128_15 : ℕ := 0xdee4a86ad22f5bcbba48760bda9327297c15fc32b206589dde51bb10720fa5158511dd1d0f70a9621c5c3dfd578ecdb61e36b133c9a84d21850b1
def n128_14 : ℕ := 0x1c714f35ceeb26aa03334d558627cabc901677cbb77ce6a1ff79b271b724eda5ffcd3ed799a19f34d62c797b5243664ea05b75ea9158b70b50393728d9011
def n128_13 : ℕ := 0x1bd36396a38969cc36ffc85e056e0d8d4b63f50c54c70186f7c5dc209304b0fd02a41500f4a0325b8277dd98b66b1d8e0b4fc92f5299dd5bf76b7d5f65be0f65b3
def n128_12 : ℕ := 0x79541e7de28629eee81ef297b01c928a80ede7a1bd10be9737ccd36e4e4cec029e6acf2b8e6424fe900a63077036e6fc0ce27168f03d376fb53dd463bd26d5efd32a8bf1
def n128_11 : ℕ := 0xf3df2489e7a0cba94470b47d04ec6e4c84c630e50895f816d318a3ba67427d22038b8b9a18150b822593907a640555a37c1ff0ac4b38847242fc54b5483f533db43e7db1189
def n128_10 : ℕ := 0x426c61f477f278ac8744fccd54c474e5d8c0b5be4e12d96962cf3b0462fabdc7ff941f74510076ad6b21a95d2647d162ae25caf87fb8640a2f46cd8b7734972d6b3fa25115743682cd
def n128_9 : ℕ := 0x4460bc57ccdf47cf2ea2627cb653baf3bd02db1587f2853d5176a801d0ecb5066cc5029c4486153b6ebfd86218071dbde01d64915fde5daa1f0f3c58f6a6f8c30751906bf4d13fd0cdb963e5f67
def n128_8 : ℕ := 0x4ec3e1e56b38b8789f4a3778ea5384307df76a737cb40019f56ff90e283c9e87893c683e55faa6b76827f7a4ed235e6ab807c4287f3b495d46fab235c7ed651601fd34859b486aa09fd45bc9814e6a14246b
def n128_7 : ℕ := 0x7ced85c1ffb46b0f8282ff5ce83679cea6c9f7e33718f1756c31529f3323fa1f77f3fb55672005150fbb2cbcc3849484d6ad148340b1a27f3fdffff28d2d55bcc24dd4cfa2609d5c71e97ea457baebef41d19b37d
def n128_6 : ℕ := 0x3c587c78bed861c1d327bd14ade47f84e2e8da20c5011f4803f171eaa76db70e33e0c440839159fbabb6e904996092ec57fda0d846de489e65b67937b74416264a6c1ba1b1d32ac5e73af87e1754c2e1b538863d33fd5140dd
def n128_5 : ℕ := 0x452b347bae4fa8dcd7f5367be9e93e21e2ce01b53b8eef48dd750920847483a7e97a8b322a4de471b5ac214a63837fb11bd189ab1e60033bb954250b0116ded2da8cdcd15590f20ce0bb0b3ff8299adacb39ece689f0d4dd4938c95
def n128_4 : ℕ := 0x9676169f5651da23bd68b0ef95f7551eb81bfd291a395134b17318c593006f6f5e5a881034940600f59f193e8fee4458f0f990faf213c10c01749ac2000675f756b1d398b491bdf51c0f5d66041bd0c7c7fe3de308f49505eb16a27d2ad
def n128_3 : ℕ := 0x2fe1d8c1cb3be9a52aa41e4290eed6274c00c1d67cc9378342807aed22309bfa705a2c1dd59a372d8db2666032e4f81163186a0896826e9348e522c8b31acf0be6b7db3e14bd7ebe54cc19a85d0893f4ec300dbcdd2628467f55227ac801cee87
def n128_2 : ℕ := 0x89ebba105d30796567a15e0136711c1d83c807937a8f1aee12813bf330020e48db9129304e67529fd0eb5574172dc1c9934229e9e3627582f6b9e879cd3673546ac4131eab8c9aa2ffcd0dd87e0f1fd121cab13d30525fa9a88719b236eedad9acdeb4f0576c4bcd
def n128_1 : ℕ := 0x182bf1f69fae5fcded55bc0133c90362799a48de6f2e08ff663b1ac301e9e43b47a444407b9f58bc62338b1c59502607319711700b2e70b446d09752ec3478006074c068c0559d6cb7a1bf0daa7076494390ab337a13965353441f39c984cb4ba685068b5ec4b6a9ba1cfbe9929b6721
def n128_0 : ℕ := 0x934cdf485c9a849113a4c36b159602a050904875abd05b55733ff82a3a2d0599ecc0a57dd1b373e842246300a984c0d100ca11b637bc799e8229a8e8e92a5bb03fa230db19bfcb8a9fd01b8fa3a986b182640a7313fa1d56d34feb844b44ce203ea790b33970c65279bf27e47e9a5215d670debd9f
def n129_34 : ℕ := 0x5fb83a2da9037cd3ae372553c7927a3ff
def n129_33 : ℕ := 0x2980e139cc48831fc6967b74cc7e7b8d72d
def n129_32 : ℕ := 0x51124ff2f69a64a241e39e090e20cb615e72db
def n129_31 : ℕ := 0x1d1ac52da8c105ee59a3dfaef421e5f4d51c6aabc58b
def n129_30 : ℕ := 0x5a33ad5e118a00cc40d26b43f53f2efadf4a59023b083bd3bc0f
def n129_29 : ℕ := 0x71cf33bdb0211f01b5c97d56be74d4ce04cf6f9821d5cd0a94f61d
def n129_28 : ℕ := 0x14dc41e548891ba653fe739ce89cfaeb66fbc27dff772296239b8570702bfc97201
def n129_27 : ℕ := 0x3acc1fee0ea145877b55c53ed4e36b90ffb54e579236ed618ec48f8e1bf41b09d8a8f0df19d
def n129_26 : ℕ := 0x2406eae0817ed8f64f9641e7cbb988fccc6e3b8bf54856983456bee9c88ba80522cfc9d2e1205475
def n129_25 : ℕ := 0x65b7a7d4ac9ceb002ce3f34339a86d4bfe0e9a0f3e6e35452b890f68670475a23439ac3954798538cf5d
def n129_24 : ℕ := 0xd9bd2343417fe70c6017f4bbe76c89f6abd741c8a1921df3096f047025e61fb599c3514558188af184467d
def n129_23 : ℕ := 0xc5652324340a6d4a66eb62cbb25dd571ef98b9d8347fc5e443ff055af75e9a20c24196a34427998112e8340d804329
def n129_22 : ℕ := 0x181570051a9a4c6f5fca2ca1dcac7f89b1ece7bfa5b2f85f835351d004f8ea971d79a354ab21edd37816b17e5d63967e0703b
def n129_21 : ℕ := 0x98b0bff789a5bed41feffc362a1117884c65e6fbba3bbf589690fdaa53363af9719aa97a41a6ed9a8d0c4c05f4e94f749b0a8d67975
def n129_20 : ℕ := 0x3aabc2cfc35c8bca72dfc278041d536b3b5f1bb4067a8c3cad85be853a2e0dbc006e5602e3ecd90085df0ca6aeb3104632cfcae8ddc4439c75bc37def
def n129_19 : ℕ := 0xeaaf0b3f0d722f29cb7f09e010754daced7c6ed019ea30f2b616fa14e8b7bc7f8b2006d57b1317f83386c7fd375b59cda6301f34b868a739b417036af
def n129_18 : ℕ := 0x22c3a25d375cfc26dc43800d414023e3251cb745a676ef9fd6d9f38a93c5fb81c98294639d7abd44354b3358b2cde130a51476a16853b736d59ef9219533837dd5e114c7
def n129_17 : ℕ := 0x331a9c8665a062af2d705a1644b0466671ca35d278b1011436aff7bf7e70621b825e07b89ded35c177de772addb6d0ccdb4c69f12b79440f7a8010e04fac8b07b69fd2dfa1c0fd9fc41c5
def n129_16 : ℕ := 0x3af55ea6f8eb26b80d6c85abdebe0cf170bd8fc30e6e28105ab57893ceda9e9cb02214d90ac1919770783f31ad342b1f5e7728867fe27e780c34c2ffd745417bdb5858a7c37fb722e71f544adf
def n129_15 : ℕ := 0x511162259643553d127537cc524551cbfb04a5ac33d777167cb985cb3c6c9a17722edcaa6eca26d45789f39e7ab3bd8a7b6879682a4ddc0f4bab1e8748cf00aba83447757f87794ac8d25bdc2b1
def n129_14 : ℕ := 0x172dee2b96fba2c2f12bd1fa62fbfb85c8e7adca735aae5c7002737a0f566da73c88f8469560d09f463d860f6c12abed857159b80fb1d45ff1ab344ce33e1394a81330f314391f967ec1719641add7a982a3
def n129_13 : ℕ := 0x9a54f7ea1ec041939a3d0c1c8f8426cf953c82af2e796e24bf07e6d4dadd9a9e7c806247c30a038b5fcda66490985b226331bb9938ac74ec86d29cd37e1f54250635da50764b766eae38e8b49bc291906a9613c4b
def n129_12 : ℕ := 0x94d4b093e667a73d375d9f0e0ae690ed6f0aba86aff15a17afb8beba8490747b96504ec6f436482b080372da79a4368b599cf4c3f2e351a6efcaf96c6ea6b7b0634f7fad93513c1df27f05ccac07ad6c72d1a1dba44d
def n129_11 : ℕ := 0xb62ec624596202f457cfb8dfafb70747b8d026c71821125855d2722905c5b5ccdc6bd5c1b217908fb6557ab77cd0cb848cec92ea0bcb29ebc1933432206f706611d06cc010b31d2417e2d9a0607c7c435490c0dca65f7ed6b3933
def n129_10 : ℕ := 0x22af00a465a0ba53a572c560895473c0c909dd6ec0e9f154de50dc6f54bb8bd1ef846ae26a62f2eaa4c082add1d8d417f6b7103467433b03fa7862ee36f53c96d797cf00d3def81092e2a2fe37aacfa60e593226981ae65ddea0fd9508cf4f
def n129_9 : ℕ := 0x725fa473ceb8b9d1a9b33165e9eae1b422df3fbf9b68d0b4199ba9b2818c5358808903944d7b570d01fd8b2a3bf257535d2f7bda033b30d1de6929b2441813fd514e52460c052a1e61b0aef03a6597d324065cd1628bdf111efec6c38daea9c0f0f1
def n129_8 : ℕ := 0x183cc4998a8ea560ae363937d8d206546c63cf425aaef63a2a6d3cb613f3fca9813d09022d6b633281abfabdb3341b016a815dd5185319d086eb4e2dd89d8e53260811a861d9bd1e60c911ccf85b9b1d68e947f2ec17eca11a4232475f01c0604c106fb
def n129_7 : ℕ := 0x8d87448983c0ead753b92b442860ffb533ad7f2e37b862dfdbe8906f0f9e8e9083b3501016da125b3e0bd9455ddb9517d72205cdb6538683a28e20a49f1b23e4a5921cb92a078f541c94490304d9324dd99557fc9ff81a125f4aa455b0446f3bd467596f64d74c49
def n129_6 : ℕ := 0x10ebdcc0d052e17ef3f3e0963c03380a229960d3b90a1070b278d1deea933ebceb5a4d1706b4b165e120b481879ba9af02d706a74a4ab50cea47dd417d795a9b80e60c6c9d0248d4cf9ef0e12329d14b723a693d78497b01081faabfcfc4e63bb1bc54dc209f6c99a34f0b
def n129_5 : ℕ := 0x1c9591d24b1cbb7a2dd884fba167ccaf16beba207a37893b8b34e8d99e7c5b3754f232e1fc57a0a1eaac158d884c656f25eca580a428c4d0203158e35ab88a9b2690d83502964e6e357de72197582a7fe8d3c41563b3de8087811f31b2ad7b1b40e80a6fd33f8eab0a418d22323d93
def n129_4 : ℕ := 0x1c3c3e6a99f201b05009405c0f0f684f7397a61ad4b99baeb121e381f66d169a4808be02fa230ecbf0aebbca2e0276b22a9621fb7227c5690b4f20da6580e9e5b40515de872188af417152959a060d081a806502d415c2522bacfc879a8e6830f814871510fa368c3dc1c6b44abb75307
def n129_3 : ℕ := 0xfe1e31bf69820f32d053433c878aaacb1054d6f17a8679243a30ff91a9d5cb6c884eae1acb3b852b76249a1b9e162c437f4731d70365f0b127ac527e4dc11f8a2113c238f59023239567832a290c5a3e402b2e70117404e21c568ee77c86979da5fc8c736d02ca848613de9ff1d1b9a87
def n129_2 : ℕ := 0x3f878c6fda6083ccb414d0cf21e2aab2c41535bc5ea19e490e8c3fe46a7572db2213ab86b2cee14add892686e7858b10dfd1cc75c0d97c2c3a19bb29396634ebcbb767e7bc9f55124c4991ec5acd48e2753dc2bbb3c3ed294065b6e7f7a5c5326684cb0ccd1053979d11615fe2c00166d5
def n129_1 : ℕ := 0x9935844e3f4481d9cac9b31186580268dda0a67726b703196f757a957a3cfddd374e2fc7f777aa91ec02a1499697ae3fd1c4947479f47dd5287b32eadc63573d18982e10ab17ad2639ac1f792ac27b28364cfb1792822f9a8f1c415e5f5d9c142226c7ab333294995e7eeef9c0a83e5ceb18b
def n129_0 : ℕ := 0x4b8bbb0b99cf67455809377f337f9d5066db29d17519c6ef8d634e391fb13b00e25a63c51d787baf18be88822b0c9a5c8e4efe6eb49065bac19cc15f98ff8b2691141e09a0c4c510d1e1f165dd40c2e33acbee8a8b5939b786d6792cd9233fce4064b1edf2af9396d57f4191883df81d7ba2d93ca39ef3b5c2b3
def n130_33 : ℕ := 0x540e2ec23d2ee7d34ef2094d97303762ae36ced267
def n130_32 : ℕ := 0x1d3a3e7a424e435415bf60fad274dfe800082bad238457
def n130_31 : ℕ := 0x1f0725f58045df7fd2ba53ef235648e055b1d41a6581dbe7bf
def n130_30 : ℕ := 0xa5219b14bfdbdda7d70f8413023a2b2a3a3d93d86220c23a9786b
def n130_29 : ℕ := 0x7c1720e9b7acd8b1003c48dfc8cba5ba9f7129c0c9169992d20f63fb
def n130_28 : ℕ := 0x23629862a56049ca791130c7d0421349aea622116107c0c793c5453d991
def n130_27 : ℕ := 0xce64c82c37091b8dd6ecd7049970fb1bc8062d7eac1b54b9c54e71a928eb5d83aa43
def n130_26 : ℕ := 0x12a978c795441a58650f0171d3240ed61b29c6f224580e4b0535607d33318cd2866f796f9fc2b3
def n130_25 : ℕ := 0x19b248255840b1029ccec46e39c95349c190eb46a68d68a50f31c301f9e892468c0c329be78d72f60d9
def n130_24 : ℕ := 0x145404f1ce878fc3fb06749e1a95fdb3e2d94dd6ec6b47f2d500001697594af9b0cc0e25d55ab0a5eda2d433
def n130_23 : ℕ := 0x11249562368edf09999dc2f9c93ba968aa2b68e1f1444dc14f6ebf4a58d98db68c17efee6ee8b72f8607e864cca33
def n130_22 : ℕ := 0x5b9e798f0ac42930b121e1307db9174fc91b2b807f7813f2843bceff3afcb759f3d7e11e1e8cacfc28034e9b50982c85ffc913
def n130_21 : ℕ := 0x574faa7d7e19e3919bc6619036d866b9cd7e4bf3d89abf06f9a05c01666b00ef3682935dbf18985ebf55a55d99681d1b1d562e74ad5b
def n130_20 : ℕ := 0x5f1f9c8eb4daa6d1bcd96bbb60ef45e45528ccf965b29e59067584cbe19c4f86da8c1b28738c70aa1aaeb25660125782e8eba1a7ab9c1311a3fed9
def n130_19 : ℕ := 0x1e19008927392ec85cc0cb1649abb51d3ef1e8dae92d841a2b0b2f048262ad290bd24770a039a883e3b4ec893aed329894c6df1720bbfecb58801ebd
def n130_18 : ℕ := 0x1bb75918cd112dff3d3dffe495b671881f0b67c4baf34ca2d2fc4bfba08b9b5ac9d228ddb8df0a56363d41f90ceb827b21867e549aa3955f4ac6c56fb34e3
def n130_17 : ℕ := 0x2758ae62a4088ced77a4497133198dca412b8899583afed3d684aabffc22a95246f91794b64b3add21ba28e1538b20d1b3f4af6560fb2fa28e6d96e933397a42916a55
def n130_16 : ℕ := 0x4eb15cc5481119daef4892e266331b9482571132b075fda7ad09557ff84552a48de0ec769e0d2df1ad1a3253f6dff2861a0fb2cd262379f796e028eea199ca07e4682d
def n130_15 : ℕ := 0x1a1cf3dbbdaac782a747d9e29a8d1d1fb103b73c9f4eeb01607d6808ef4ce770b591f8b29302707c7153a614e0c8210d2b2f77f790df4931c13f03cb1df2fdfab4036c2fb50b
def n130_14 : ℕ := 0xa8a049ce120c3dd7a819d8554fae729b1bcae36421a9f4c87476d8ccc0502f816012c545f6754575dad26668c0aa5f3821729f35a9596fd742afdd277500e8e45ebef7994fc3256c9
def n130_13 : ℕ := 0x25cc16b97fce13e63ae813ed527714464da3406be6049783a6245a48cc1888f769e94b89bf53843a80495a36386111227c855b597d41ac2a696c89842085bc854c2902cd2d95d783c396c77fd
def n130_12 : ℕ := 0x100566d41dcea04dd1a08de5311fda89c27b12ebc9b204bea394176494ff7e4367923cbc515adfce8be31d7fef1f6284f0963e94bbd314db8535ec695a737ca8ff014a076eec1385ca8aa5cdf45aed6d205
def n130_11 : ℕ := 0xcea090a050dae443a8d988f1c21ba238f2c688c333822f2e5d08cc3110fd21a3ab7fc3825fca9ff335e97ce6a42e102c162dfc8467faf7388023018af7414c44268699bc89adb7314ac6d957aee6eb9befd6a0159f5
def n130_10 : ℕ := 0x120667bdcc2da84b9af9c1ff3ef3d31dc1c5abac2f3d4a47a663a57803c064f03c14ec391e8538060262f740362d2408829312b8996b47542fbdd82b3f9b370af5e90922278302fbc1014a980ec29ddf6253fda571cd4cd
def n130_9 : ℕ := 0x1048fe6f6c5973970cd4d3b84a1fb97fe5c61f342dd34cca4e8c792776abeb2ba34112608f5fa61aaf585047033c79d0cc8f51b40349e75813f92b4c7aa76e8bf186cfa363e89756337ee79d5c550d45ac8e92e0697b7fc735954a84cd3
def n130_8 : ℕ := 0x80bc3ed5783e4fecca08c51d12b430c23d863b5c992a28583f5ec9ce9586bc5bfae2ea8d80d76a23d1ba7fc2f9621bbc21e685de5e6b77d866d500158be07486e8fd4ed0d3559eaa6c44c66f60ab9db8a61bcb9d7a2588c490ac5a56fd1c1a41
def n130_7 : ℕ := 0x1130f6c4c60058e99b656cab93228074bf6e1edfe1826fdb3ecba069313132eb32c10991778bc219f5a527551696d2075b500933ba9f574c2fa1cc0f949dfe0a458dce82bcedacd3c34337378a654b28de61c38862e98414431a11830070eae25f7bf253e81
def n130_6 : ℕ := 0x5508b55aa7724fcae088da595b33b46b79b16def5caef3cff2c7ad5ed1365ee0a7781c97ebd4e703efaffc613c4fdab82b860ec75584b3a171978dfa41c796ecf0cb84887e5e6281b165f13cca24f6db0ac76abce25dbf328f71a65133ffa84c00a82b948a77001
def n130_5 : ℕ := 0x321ffa529241bc28e2898da94198af456537cac21363dd4663900bfa5afe1f2f0859c7675dc703a5e8101e8ab37ec099356065aac7c0545dd50bd1b00f9227c689e853d63093eefb632ff4c5a76033b5b0202e55929c5c6158be331acb7f63886129331d1aa93fe43519
def n130_4 : ℕ := 0x4e51f7210486b5ffe1f6ed58767e91dc6e272ccf3e4c09bdfb9112b72e2d10b97d0c47918286f5b33a992fb8b8760cef63669edad81dbd1bec189b5704184fba63f3701e28d8c8aedc1a5fa09372a980139665846ca544b9943bfa263fe5fa6b2c6ce93a33e45e2261c23f
def n130_3 : ℕ := 0x1de702f5699e58ca3526e8eccd9dff7c93357aa22e4470b892630590df463c6d03dd99943f15b059aa2bcc8e5a1a0cdc813744641a525620e52285b58b659513b1fae29f8051c45e13a4d20c78f6a97ef15f57b9c56335e5024ca5fafb9b14f37f01c6cf15db45e52874ab489f96dc29
def n130_2 : ℕ := 0x1cf6a7516178a03c01ca2b6a082c3abc339d3383b1250a1782c85a1ee207899cce97c71703b79bc3657032fedcdd4df79fc79e661eafc2cd165a9754f8be7df009dc9addd354b2995e8af4c5a9d07046e97d9208bd747c05bd9b170365cf59cc1ab5c23af9acf9c69f8b7f723b7cdc27781d9
def n130_1 : ℕ := 0x20538d4e14fda9d9efc9195a4918630303dd6e3cc0c6100d4d855c528129391e28410051da6bf5e638bdd7a1aa754b204dc3765dbd8d977a488a9545bf85c8020048c971469babbdf9228dd4dad0b7d2ea20f4bf07843a16523a35fd54bd6edf7f857d381624e96116156e79947c310c5d8b88541718fb
def n130_0 : ℕ := 0x60faa7ea3ef8fd8dcf5b4c0edb4929090b984ab642523027e89014f7837bab5a78c300f58f43e1b2aa3986e4ff5fe160e94a631938a8c66ed99fbfbfecf348379d30a49450bd792550e048eeb14fee612e7bdd42918e92442e519bfa268e19674741caba9d89396bcd8109df47518ffd5b5ef7488ddd8d
def n131_36 : ℕ := 0x83c75c0d9b25d72b022c8d3ae73fb567a4d9135
def n131_35 : ℕ := 0x2c6872297eaecba1ad4469fbebeb16631846987e02d70935
def n131_34 : ℕ := 0x2bb6d060d8b41073268f585408eb356179ad76e7ada00369df
def n131_33 : ℕ := 0x2dd5b3f32d272ca0af030f32104b3d0bb331a671a1db72ea3f0bdcc1bc256fa9c70fa2b
def n131_32 : ℕ := 0xf8e9cc7f5bf5fe1b9e6e5d45a0fc9844c9e4556e93f20ed508da0860f4f056269279265893
def n131_31 : ℕ := 0x749d10551ea633c7126e366471d6b69a22119fccde17688a5ce756120ca32b4034ffae2bb626e5
def n131_30 : ℕ := 0x4349584c48ed21179404452e339ff27ab322a5b01509c19ec57fe1f7dea57262a39d73cf32265fbf2d2f9
def n131_29 : ℕ := 0xa76d80b5d1760b57ab4ea023f674fe5b4fbd364724592a00c0ab9afa21c895aed1deab4dd546eeeb9fbb6e9
def n131_28 : ℕ := 0x90657b6905d28630227945bffc6f34f756fed8cbcc8f15717500796fbc137d592b3c6c9c30891c52318b6b1a3f074d57
def n131_27 : ℕ := 0x24195eda4174a18c089e516fff1bcd3dd5bfb632f323c55c79dbf9f7735f159a63e36f45e6d1a5433ad8d1165f94793d7
def n131_26 : ℕ := 0x426f0c960adb825833d05300eaec0afa9ec09a6ecd8241720a58e2db828b76dafe4fdf2f168f4edc0d537b0da8740b5f2bd2b
def n131_25 : ℕ := 0x151e0ca031b3868ec97858626aacc7fd6a367916f893478da00a222e5aca3f32ce9dadb585479fd89e1afd269606957f4b9eb335
def n131_24 : ℕ := 0x4c23578593324624d064e6aad69cf50eadf26695d23b02fba0048a5d8991a8d8f011b8b26295c85dbd51bb8dad6d9cf0c8c8e3aa6b9
def n131_23 : ℕ := 0x6548ccabc62f730cf58395d4b775f4433ad81344e215b5e8145e4242483bba10f40d59a3e6872b9db701f554f33f59b4c88697a0650ad799
def n131_22 : ℕ := 0x15ced2aca418b1a3d888213f277989752f73b8756e1f488a5977c07cb2bdcb8b89ac3936c4b746d00f44896721beeb11ec9b83c2139c683d5a90b6c904cb
def n131_21 : ℕ := 0x41f678d318c8812faa6ea12fda12697967eb71ab917ab79617e56b442d547baf53e1f22b7bcb9eb328fe77ff984a0e7aeb907df0236dc3bb0d0819632ca7ccdf
def n131_20 : ℕ := 0x9dfb6e2094bb3667491035cbbb2958dce503c49e08cd08f159fb5687a910f6ba4440fa948dbf1646fb455a546d774551e25edc38c3c62176577462cf0ed9ba0274d
def n131_19 : ℕ := 0x491d2e9580152c4b88e64a858b5c40aa2ad4e06c8b5eb3d5827ebba9c49463cf70364df89e94d468b9c1ac34159cb5d4d271a05a98010fa9d9a566c2ea72a49037b05c1
def n131_18 : ℕ := 0xad0ba0dcb0d256c3486fa2a5e03e59b3a5499447e60b21cdc5190dc9555adf8ce30f498b0d7eb8a5d71c419693386ec5f07552589483399b9899bf7ba8f6340f6d53fb9579131e7f
def n131_17 : ℕ := 0x3548e8182a73b9796201580d139abac9166bd2b3119b811356ed96b84b7385b93728e9a7b6b983abc40e3e545c96fd5eceb7373164666c2bb4f0cc49eab3efd3ef102ae384a35fbe90276d45
def n131_16 : ℕ := 0x385dc5ded20867122c7d3ab6a7e311a998eb5529404f93677a40aed3830dfe95da42fbc93980018db5e9bf17e9b2f048af42feb35961908a717e45fbde63dbc86b6d61570541ffcd988e74e11067e1
def n131_15 : ℕ := 0x1868dd4bd4fe47096855e76fc9330310c302e5398efb1d28b28db2c5c8910cbe89b7e932e01dae09ba448528ae1932aeb03527d0538e275a3430a6dac866c1d999a1668bf36b88178d80a4873005eeaa4d05
def n131_14 : ℕ := 0x536718c790cc046a93ac5bf6ae79876f9fb097ceff7abd15056710409a70dfdae583336a0c3d521f19059a91aaeb5a5548a0672cf70a44622d70aa77fb2efb4eca90bd2fa566f2ba0c84d96fde8641e1ab784d85cf14789
def n131_13 : ℕ := 0x15fdaf089eadcb2a19eff23f8b010b35ee9b1007145cdcdb0aecacc908b8c3063784180e763a2b273318fa415f5dac2ac7e5e13fbc2a9152d417b912ac89b8dd6207ae30d1a90fb162e75bae78faf70e8c72050224df28f2ff
def n131_12 : ℕ := 0x57f6bc227ab72ca867bfc8fe2c042cd7ba6c401c5173736c2bb2b32422e30c18de106039d8e8ac9ccc63e9059032074134eddcbbf3ab60369d4898d5a60feb122a464384e1db5d33b866a9bbb3ef5e20c56e3eb34367be0707
def n131_11 : ℕ := 0x2727af604f0537cfd6c24ea80e3725592a522ccae2ac2c65a94bd3087d8d8e110c681f941d765f7132a0e5f66e5a36edd9f57f3830f085319f37ffa77b7f1924282a952fb2e0770d309fe7e06ae16000dc8640a1e25e8e205dad1159
def n131_10 : ℕ := 0x1b268b86996ec98237a1a5e534c89f102f15905f44f75b28ddb0f18f94c653c21c29493e95266dd41856a4febee514618011e080c198000d5ec1d33578fb2ed574fbeb4f720d06c8a7c04ed0db76001e649939c36c99d29709989bea1248f7b
def n131_9 : ℕ := 0x450b04cf482cba6e237810dddd3a2c7e27bbd622446104d0ebc0f6481f5456fe9d9cfd422548b94a59e45593cf708ad3c5995e801bc6145ec8a139c1e125dba738b5fa23150cff8019bfbe88e51210b33d18c27b50c4d9643718683ea2765f48b
def n131_8 : ℕ := 0x472bba2dca4174cf3645852d6e9a76630d45efdd37d9dcfc9ac3eb33237502b2b38116bf74123f79aeaa672fb7032e080932ea9bbddfc8f0cb1e9b392debfb72e3d74310988bebcbd67e3ced779c222f90a00841bb0685a72dd3b767b11763e6335e83
def n131_7 : ℕ := 0xaf9c1d7d7bb4b9cc240baff8c6a2a5e6f23dc00f3a386580207b5e44315707a630d46ae8b5e3f19a1df37eeff831a46c2a30204981a57e5554c4a3664b6636344dffc9b78d6d96f9867aad58c7fc05e5b25864af50bf888af876fcf4fd8531b510b31cc211a7939
def n131_6 : ℕ := 0x20ed45878731e2d646c230fea53e7f1b4d6b9402daea9308061721acc940516f2927d40ba21abd4ce59da7ccfe894ed447e9060e6d3765aaf3f38f6ab672358b75de0782abdcbb52159a2da7634193eaaf8940d805fe4c615d76893a2e4daa11c332eed581bad3b3
def n131_5 : ℕ := 0x21a34502d74e279315234c5b74c1db8bdd5481a1f6b2999ab770cb87eb4cb3f146944f30ae67bf1939a6d2377c9c37c6ff427f0ee736f550ecaff12ef645951744393df89a6ffecf3a23b386daa28536bd3dd8a29d92214a7a28a6da7483aab7edc172e6e0ce495c2cf5
def n131_4 : ℕ := 0x16f76b2fdcb8c63739aa9c394c352dc22e42118bfa249d73b029fbeec4913fb4ea903587f88ad5f8e9d3e004c193f8ff3baf05247fc2f836252e07d22c3806a5c2246144295f106cb9ebd1ef73a21c5f2ebc78814d3ec2155f6041244dc0731030ebdc1183724af57b73959e31f2d
def n131_3 : ℕ := 0x167a89d9087899816d610c87d4a6cc995e668a4c9104765b8b1c17a4e24469ea82d4c564e533630d705c6ff2a7b764654fda7d78894c4411106cd036b9fb7f2d985c81ba1dd8cc8cb07589fd12999ac3f86d0c7c4e070a3fbb8136a57ea9dbb132332deefe1aeae998f563aa92568a1b
def n131_2 : ℕ := 0x5babba29168bd203d20fc719ef383a6174fa2c003f6632ad534e906c6abefff05d8bb4ff76b58ff2ce38f88993f7e56d29a707af8feb059592783b687f689b2e5014ec1a14842cf9a0a802c98f37e4a49b05277a693a8f81eea75be0347cb47fd63169cdf1c070a752c1e10e5a52d9c3c7
def n131_1 : ℕ := 0x372f227745f34d79490153631cdd8cd81cb1ccb06e5ade56a9df3bd6bd2256447a1daf96504f78db818f0281320591f818be41d360e3d8595ad446e59a204eb66e14700e163960e2330871d6f23fe86fba3ad6359a102fb864422296156a5120585c7622c3e65de8312024fdf627a82925a5af49c596d4d
def n131_0 : ℕ := 0x29d1b81e630260b5e95301311bdfe4bbc5bebd1db3a0dc7dacbb2b58bb54055fe48a7f0fe8dc3996582e5fe5e7e8389e02c02de22f6ca9f3b6d4ddba0b5cb9ee816494af0b0760eddbb39a396a9910aa63cf9e4cf04e81ebbb33c5c1cd72df8dc746dcd68a80adf3e7da543aef1243b4e6f064edfffb591a77
def n132_32 : ℕ := 0x4ce73b55d715ea2d24af98d7a867b44e1843
def n132_31 : ℕ := 0x32c4a62baafd7797cd3a9efc5e0038e92f3d29
def n132_30 : ℕ := 0x1a757198856b1dd619934dab06f7230ea4dc2fb3975d
def n132_29 : ℕ := 0x56d7fa18dbe8d4adf971bba928cc7d23386b37a82993ce3
def n132_28 : ℕ := 0x1a7ed41fc3fea817bcfd224def3db25c37838f5081a5bfecc08423
def n132_27 : ℕ := 0xb977ccde5bf698a62aebf0218ac3e68bb95e924d9b05505c7d9935
def n132_26 : ℕ := 0x5ab4f168c00c99e31501fec36c875a25ac9f581b07a74adbe605ade8713
def n132_25 : ℕ := 0x7554e7735ec5a4552db4227b59a03682d3ac6e679d7c936e6c200c1f817f7fc7889
def n132_24 : ℕ := 0x5812a58f6e10068da2785c62b24f3733ceca1b1b1a0fa761e96ba56b213d0af509a586b03
def n132_23 : ℕ := 0x5ade7e85271d6b6d263f3d6a8bd10c9d171ef40c5a555a8f0b60810ebf6de4a7f254b985ee44b0b03
def n132_22 : ℕ := 0x10aed93a722e66b90a059c468fab6150d73eaece43ee72a2a92f49d4362401601e0d36b68d6bf72e6d3
def n132_21 : ℕ := 0x33ef044a904c5116da622a14a9a20cbf6324e9b329f8d235ba666bfeeff5c20acd9dd9cf4f3d17c843d3815b
def n132_20 : ℕ := 0xccae221f14c8484d4002f6f2310d632abdb955b63a6306250181d4abac19e06206c7f40e171b5f76c06f9a1035875
def n132_19 : ℕ := 0x2fa2330672016d1987470f8b9e6a090c8392a1968b8d8501728a27334312762bbd0d1f633c45ecf0fb07c232751cf63cee470e5054a1
def n132_18 : ℕ := 0x2b39990faf1cd7db77b9c2237a8b50a9ebd2f0d7f85bbbe1b16e99a4a7f419719f605539ce54fdc1aafbfe36148e0ec8ca5dcca632db1f0a116b
def n132_17 : ℕ := 0x4c8923404c859344ffa8827859ec5e78a7d0f640234c40ce90c52a88ff966de29c90e86c3ced241d91de44dca1c146ff5faa79af548646ebf5b0b68cf0ba1
def n132_16 : ℕ := 0xec4ea118622049d05cee8f83679474fe447ff6604dbd95684c777bf6c454f3b87ef45b7304e5a8317fb7701a03e648a9b40392d5271d632ec3d42b8d324b062fdedaf
def n132_15 : ℕ := 0xa48101efa1d6b0a78340fc28a02712ca3c6e30616703e70893d77d122a1d2bf9242cec358a088755882244722882b15f4e24f88b70d144f30fe791a97136d261eb72563b04a193d944b
def n132_14 : ℕ := 0x40ed271b59b25f17f66745289dcae16624c01d570c98b0f05f4b837dd01a544d4352f5566ace79376f09be31c0779fe0b12bd67b042fca2a245b1f95575049e2fe86b27e887ea00fbcf74db983
def n132_13 : ℕ := 0xa97c767c4e6bffaa7de85ce5b696c4976736a9031dd5c9f0ccf9f01135e4902123eb136848fe2a08384a5f3d5b9ae49bdacaf9aa2863832b667cfff24bdfb0d0f33b1d4b72516474c027f0f81b7a10b
def n132_12 : ℕ := 0x36c8fb4cae5968e45c32dc0740c53c0bf09ceb21c1e4db069641ca59902ba196b65c3c85f5982816341b2e8c39f1b906771cc1f201b0024861e89ac3be4c50d31f99f83035eb1838a76837981f0fa54007
def n132_11 : ℕ := 0x7202c0f7d3d491093aded764180a74b5d8fa8e52804102cdf53169d9e2c6cc86640072f3c6d8656c3542d3236d7492ea4801b1918aa0dec54554997ec7cfc1c2af9c27a264920d56a8afd31a9c6ce01978a97
def n132_10 : ℕ := 0x255386cd230a07bbd59614e4751eec55c91987b8629d48bb0dd63d77a58eb5d5bf9d65a26f89b8b47d3009e9e8322a18a6595e0ee81eac51e11bb4eb615eac5d12b1e45cab3e69c7600e70d96224422bc7919e9cd
def n132_9 : ℕ := 0x11cac2c8f00f04d8d2c06a166aace2bcb9407634327ec37cf928721c52143c9f7467427f492a2410f95651ae4470ce0c63bd74bccc70f17c8e888b0d9c9b9f00c40f56ec06cb7181ce1f05e54363973d6f28f1a837d2d4713e7
def n132_8 : ℕ := 0x3aa3afa4a3755eef78af1d115648a197e40e62e841cb937d40f9ffe1241a5d8aa09406ad2d102b1edfb6709beac5ecb27032810194a1ef5db209a46cc1336d4270eeda20b067d06a84a9b52be493dad8990a37c98c7de4423a5626af
def n132_7 : ℕ := 0x3937c7f6916e3a7de1f1dbd8a2c17bbb92c34ce0d513c372669cd46e039ba12c4058a20dfe3d93d8468d7f1bf62e6798fe042b2334a4131e6cd7618ee84a6a1df1d3adb6e1ac6012dd72a8a2e7419e4a742972b1e91c52a600797974a4ffa1
def n132_6 : ℕ := 0x43f23d74ccb2e5757c4f35114145c2eebe47eb4afd077817d9da3c42a448cf648c6940709de91f90d3c806f134571b056c23a127dac62d24d52402fadf4f8db041a645ac838d7e8b6448889f24f85738590871267ffad350728080569a8140f
def n132_5 : ℕ := 0xeeec5d7a258b503c0f0dc56a9cb57e63e1b884afbf9db39a5e5c14c5960ec6c4607c5a4800452eaf13b2ede9493c0b541ed440047cf930d10deb7e3956696d545780039aacf0646f99cef4b782a8645483b823834b65b92231b0a4b203a2c25ca1
def n132_4 : ℕ := 0x4b931a92389e39bf9b259bc9de592ca855b91e60eb969dea771a0defc1fb6810261170fb7e496a2015ef6c5029545298f4c2edda2cb10dae9a90488b651db6418c01bf14965206dad91026a84530148ebfac36e112fa1368e63fb3371d513bfd50549d51
def n132_3 : ℕ := 0xead4a05c5b1268bee0c5d8fc2ae12eb4c1025917a8816bfb616f39e0e759f78944a25ddc65e881ad6404fa4933db7101b5961db0158a75660fb41686fb3bf3f842c58dde7a26ecbf3fb608f564297416bd2b6fbc54c9ef5cbdfef728e98bee4598c298ae7bc2e8f4d81
def n132_2 : ℕ := 0x5c958e11562dda46276a70bcc6d5f472a669d21666ecb274ccada19f34dceb68678719dc7cbee12af6889641c092f1221b29aa690126cb01d840e928bf1f767345b17dbb7868e351a671a17afd75fd90bf41af15aa9b31e2089be7f5591f5a84756149f6d7cfe085ae54d896aa7
def n132_1 : ℕ := 0x4a1540db02225b21f15e995eabcd4abf2da33d43d77e38d197490ced46fd0695cfc1e066662dc501a1de97627aef0d9e9d1967342590b514acb92ab603d378448db697abf973d10b0227c61d3345f3b8d47706f06b919d0ed244a107546be96ac56c4e2ef9f506fefc5d732d6f520b9630c5a6899bb5154acd
def n132_0 : ℕ := 0xec55106234da2d3556b54574e3c9c3bb6d40081d6f0551ae8b988d210258b03da183bb7af63d57db83ecb24635b48c8068e1d4b8914f6748c362b8a5603fdd2e0f9b9f063dbe3b7bdc5994b837cc1922de7f423bf02164d5a01c8504a20d8cb83f7286e52b59e62c4d0f184a8b864bea41bf309b747a0f2213a858cc7
def n133_29 : ℕ := 0x23b2c2ad693ef790a9b03aea5b185a38917ac00b
def n133_28 : ℕ := 0x14de355ad77c7466897ae1590b6b3296f9dd724ed16a91f2b
def n133_27 : ℕ := 0x8d2f60fa99e60385ba235c9e741a3a52df3a9d6ef56b424748b
def n133_26 : ℕ := 0x24761e60f0f5ed073b705d22b5bce1cf6e2460af04078a63bbb3c09c2d
def n133_25 : ℕ := 0x2500cb5597c68ecbf116355b6a1229a8f9a9d6e7fc6c6e8190bc3b990c8c916fd4617
def n133_24 : ℕ := 0x6970035479b320a841ea40e3ff40738c71d4b09d8486ce7e4d8687a9c28be88a32bdb8a73093
def n133_23 : ℕ := 0xdc9ff4cec74c6534c4d75b1eb7ad70bc2b78bf1d4ddadd1270e7e4bbfa1dc07296ca5651ce824c021
def n133_22 : ℕ := 0x2d6d6edb1c8d2dd06cb4db080717009dcbf3c61eb09d29eb53236b7bf55df6814553061f3b3853dd91e97cdb1
def n133_21 : ℕ := 0x4c90889ba24afae4121282b2085dc71cf732e3bbe4216d054f325b7de09fe99e6e65ad1343d7e5a414e2968e64ce22ebbd
def n133_20 : ℕ := 0x2ffbd49d0985dd9c4f1379c8731e4579372bf49910c8b2c303b55b623d4540ea738e9a269b091de7dd1816e47ceded35e398f
def n133_19 : ℕ := 0x1ceaac36824d61edd13406c01e9df5e04fb305f15eaea44c4066757351790ee19e08ff872c8080f7e94f09b2cdc20ec8fa759eb26a1df34ac8b55
def n133_18 : ℕ := 0x204e8324ea35fa4fd5819326b674d48a7aaaefbcb99b37991cd7386a355f573e9b157978f448b1a7aaacef005cc79b1a77c78f194da521d21b6bce311
def n133_17 : ℕ := 0x1d929319523c46b65f51358a275b93d352af4d256bcbdb0c9bf29462e76eabacbded367eef141006a77f9aef9e69d85ed0aa8fe0eee696fe3f98bc74cf51e3b637d19
def n133_16 : ℕ := 0x45f2ca95df93a601e998a1b3b6aca2777a1ac5ff07c65817898a8d05ba3d2dc7b99700e49576696383841a696035e4a4169d610a77abcf1a28d07866fd13a97bfe97f3e5c9a91
def n133_15 : ℕ := 0x308895d03d40d20f13b48732519f883a2618d3a113c4fedf54cec2191958b2e3b42565ff45a18cfe97474e25e03705c00f1f7a7df40fb246b211d1c16a73d386a6e90bb663d9fc25
def n133_14 : ℕ := 0x6a2ac7b785fdcb80fb1ae7be128cf9ff33564ef05b3eed8889844896e77207521a11cf1e79d19ebccc7bb84eb2e25b8c30153fe496d03f6ee1ad2718569cbadc56e961e9453e76bdd9
def n133_13 : ℕ := 0x43f6ac3fca903e13dcd538ac129063bd9e304e6c080a73dc422a11a4693626cd7b060ddab1726b23e6246cd73069abfbce45b46ec896bedfa10b575151b0d7d7b93aae002fff515221c1ee1931
def n133_12 : ℕ := 0x29236aeaf34b798797ca259d24d71daeae898339880a64bfa78c962f90a9e4196e63ffe1645d99d91b14dd7bc33aaca5c3b7c91e1c4b78c4341aeb975d1487d047ec2bf620a6534e34fd06e4aeb1c656c6db
def n133_11 : ℕ := 0xa48dababcd2de61e5f289674935c76baba260ce6202992fe9e3258be42a79065b98fff85917667646c521b96e2c09208384552cb479d4c665b6a1af7f85dd66e4de1f8f4d6dc280b42bbb4cadfe5b18cb49d
def n133_10 : ℕ := 0x15e47cf6cf0c0504f972c076d6174cafc36b570dffd5b0966fc59bb29dcc32ea95aadb04eb92f6ba5b08a80573466b42b2b69da45dc7285531a64797b7a7dcce4c0ef2ec60e34ad40f12b44b9f51c426ccf87f7ca59f8d8f361c3f
def n133_9 : ℕ := 0x3831bae1db3882b83225169939e5c81cdabcb46900c3cff60835ccb433cd40ecb31dcd535db96ec65c3db323559804a0dd646681a6dfc0df4de7a1836c8b544e1584ffae65293f3e458eaa59956f25c13822dc7d58cf7fbcd4c636a3ce4f87
def n133_8 : ℕ := 0x8c7c5334a40d46cc7d5cb87f10be744822d7c30681e987e714867fc28181224fbfca81506a4f94efe69a3fd855fc0b8ccf4b8a712c4d66349d06edd6016bcf73826830ab57225963573859a61b12d9be445cdef2c45fcaba879bc7f845bfcf9
def n133_7 : ℕ := 0x14590c146b6c9b07935e896a29f0a8d338796e93a1da1f3ecd805ed24fde40546b623478b1e4e2ad3aff4a842d4cb57b83b0cd76fd71708e14a8e11520cb8c4479b2b75fbf02cf07307f74c35a5639c12382c146dcd8384bef59c15132778c8ffcd3
def n133_6 : ℕ := 0x48dfa1a929726780b3a374b6bcd02b40e6a3b52aae89c422d5cf1c97c99601f7d6cd27d7b96bb06953e8c8093c94577da873ae17809fd3242f1bacb6d8eb69db268c244baceb46ebbd3bf8bf34a0512b31321f38a57f2264fbe92284cd42d31d31da6723
def n133_5 : ℕ := 0x751867e544ea2228714b17e3c14cf134ad8cd12d97303c4bc6fb6f98af6ded231bc778dbbcb00b5b60d6c7e44fd76fc5b6aa19af0d2dd3b7196a37b025999a92b3ee5622c02dd286e296449d5385082034318f7bd470d7c6d177544238cb8420e64f798f76f973f
def n133_4 : ℕ := 0x470b703ac066e92b3d25c36d5afebf2b8d89b1cdf000f8838c6aa8fb23dbfb9e5d901ee151726418269fb5a41de6bcf195fbb451c1c833e4ec4567826c010396e4f1dcd0ea73bd5aa62fe6b1e1e0d094a36556ca96280cb7e786080f3d748730226a773ce1dc6bbd3da2e5e1a27
def n133_3 : ℕ := 0x39515883575d7ae0995b07381a3e87f8cdd699b01c20517f461d867d2f2f14e3551f53e8e3a136650bcbc088245b799a76a3806b689392ace8f3d81dd0fe65f8d6190376965bd640a7b8cfcddac2f1677b6ab74a6aeeb7d7cde845d9634239cea67351c46eea235b11100ca719f41cf7
def n133_2 : ℕ := 0x26da32b66f4d3e55941362e1b85218dcd74e92070ee0ac1dfc7fed7484e6b2f1a4680f39a1a3fbc5f841e98e885cfd6a82a10e014e4fdff132bc5d34cac054e52a29b8f3d1663674f753995b3e710833507a7561440abaf3a8b525ce786a1dfa16e262bd1effa9b622acf7cb3bd7a7f16301
def n133_1 : ℕ := 0x229b6c9e8fe33b54f4ff163bd693fb6dfb17f96dee6e96179ded0bf98b36194bcc23e8bc4644d49143e3761d46f05a312644d68a54f1bc634432aba0c8a9328818c2ba53fbbed430826cd3151dbbb72c1b68bc59d2c628ec09e4d46bba3617843ee0e8640981669fab14324b73db04cb982ec23e3a2193b4141
def n133_0 : ℕ := 0x1ad321ee787b75459e43a1265ecefb722ac9c768a5a0723cba72967c344041e395f80ae455700db7003025a14187fe7790aea5aa91263f1275129bd6c7fed87dac34365ed281f48e867fa26cfb2bf18f43fe952e428d5a44585522ed27020a6afb8cc161912b02acc82f3788e4ec5bf0463d3c0ad266c72222e07734c443
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem allCases : Nat.Prime 129150405245356758951128837939389870063162700601269812726926098829920304165120204220589959940818708176830946524771060295498039124201406810520856934647865088430953560875653428566985048570882677821329196481215292503014034401044680012107736697561649621856185162540641496255021621411 ∧
    Nat.Prime 86918222730125098774109707933209382552508497504654583965221264512536364703125897440457043040170990603007227011170923578870180330587546783480536717018013204514031746469314757425580937688204042173754549231857891854528445151903069648148506797458990195509212614389851726979613485372027 ∧
    Nat.Prime 58843636788294691870072272270782751988048252810651153344454796074987118904016232567189418138195760638235892686562715262895112083807769172416323357421194939455999492359726090777118294814914136551631829829967792785515757367838378151796539101879736362359736939941929619165198307594196511 ∧
    Nat.Prime 40190203926405274547259361960944619607836956669674737734262625719216202211443086843390372588387704515915114704922334524557361553240706344760348853118676143648447653281692920000771795358586355264764539773868002472507262282233612277677036206583859935491700329980337929889830444075403858299 ∧
    Nat.Prime 27771430913146044712156219115012732149015337058745243774375474371978395728107173008782747458575903820497344261101333156469136833289328084229401057505005215261077328417649807720533310592783171487952296983742789708502518237023426083874832018749447215424764928016413509553872836856095228939691 ∧
    Nat.Prime 19467773070115377343221509599623925236459751278180415885837207534756855405403128279156705968461708578168638327032034542684864920135818987044810141311008655898015207220772515212093850725541003213054560185603695585660265284153421684796257245143362498012760214539505870197264858636122745498364169 ∧
    Nat.Prime 13802651106711802536344050306133362992649963656229914863058580142142610482430817949922104531639351381921564573865712490763569228376295661814770390189505137031692781919527713285374540164408571278055683171593020170233128086464775974520546386806644011091046992108509661969860784773011026549144242383 ∧
    Nat.Prime 9924106145725786023631372170109887991715323868829308786539119122200536936867758105993993158248693643601604928609447280859006275202556580844819910546254193525787110200140425852184294378209762748922036200375381502397619094168173925680272852113977043974462787326018446956329904251794928088824310232423 ∧
    Nat.Prime 7214825167942646439180007567669888569977040452638907487813939601839790353102860143057633026046800278898366783099068173184497562072258634274184074967126798693247229115502089594537982012958497518466320317672902352243069081460262443969558363486861310969434446386015410937251840391054912720575265221157793 ∧
    Nat.Prime 5288466848101959839918945547102028321793170651784319188567617728148566328824396484861245008092304604432502852011616970944236712998965578922976926950903943442150218941663031672796340815498578681035812792854237424194169636710372371429686280435869340940595449200949296217005599006643251024181669403600948413 ∧
    Nat.Prime 3908177000747348321700100759308398929805153111668611880351469501101790517001229002312460060980213102675619607636584941527790930906235562824079949016718014203749011797888980406196495862653449645285465653919281456479491361528965182486538161242107442955100036959501529904367137665909362506870253689250783262801 ∧
    Nat.Prime 2903775511555279803023174864166140404845228761969778627101141839318630354131913148718157825308298335287985368473982611555148661663333023178291402119421484553385515765831512441803996425951513086447100980862026122164262081616021130587497853802885830115639327460909636718944783285770656342604598491113326157850219 ∧
    Nat.Prime 2180735409178015132070404322988771444038766800239303748952957521328291395953066774687336526806532049801277011723960941277916644909163100406896842991685534899592522340139465843794801315889586327921772836627381617745360823293631869071210888205967258416845134923143137175927532247613762913296053466826107936759095199 ∧ True := by
  have pc1307 : Nat.Prime 1307 := by norm_num

  have pc307 : Nat.Prime 307 := by norm_num

  have pc3153817141 : Nat.Prime 3153817141 :=
    PfA38771.pock_of 3153817141 7860 2 32 [(1307, 1), (307, 1)] ⟨pc1307, pc307, trivial⟩ (by decide +kernel)

  have pc2069534807924201 : Nat.Prime 2069534807924201 :=
    PfA38771.pock_of 2069534807924201 656200 2 51 [(3153817141, 1)] ⟨pc3153817141, trivial⟩ (by decide +kernel)

  have pc25157265125126587357 : Nat.Prime 25157265125126587357 :=
    PfA38771.pock_of 25157265125126587357 12156 2 65 [(2069534807924201, 1)] ⟨pc2069534807924201, trivial⟩ (by decide +kernel)

  have pc28528338651893550062839 : Nat.Prime 28528338651893550062839 :=
    PfA38771.pock_of 28528338651893550062839 1134 2 75 [(25157265125126587357, 1)] ⟨pc25157265125126587357, trivial⟩ (by decide +kernel)

  have pc65168196889357297002145138549 : Nat.Prime 65168196889357297002145138549 :=
    PfA38771.pock_of 65168196889357297002145138549 2284332 2 96 [(28528338651893550062839, 1)] ⟨pc28528338651893550062839, trivial⟩ (by decide +kernel)

  have pc17987 : Nat.Prime 17987 := by norm_num

  have pc179798053 : Nat.Prime 179798053 :=
    PfA38771.pock_of 179798053 9996 2 28 [(17987, 1)] ⟨pc17987, trivial⟩ (by decide +kernel)

  have pc142943407692167 : Nat.Prime 142943407692167 :=
    PfA38771.pock_of 142943407692167 795022 2 48 [(179798053, 1)] ⟨pc179798053, trivial⟩ (by decide +kernel)

  have pc90647 : Nat.Prime 90647 := by norm_num

  have pc5347 : Nat.Prime 5347 := by norm_num

  have pc33871072267939 : Nat.Prime 33871072267939 :=
    PfA38771.pock_of 33871072267939 69882 2 45 [(90647, 1), (5347, 1)] ⟨pc90647, pc5347, trivial⟩ (by decide +kernel)

  have pc535500936838506273582906432273403033 : Nat.Prime 535500936838506273582906432273403033 :=
    PfA38771.pock_of 535500936838506273582906432273403033 110603064 2 119 [(142943407692167, 1), (33871072267939, 1)] ⟨pc142943407692167, pc33871072267939, trivial⟩ (by decide +kernel)

  have pc277 : Nat.Prime 277 := by norm_num

  have pc11 : Nat.Prime 11 := by norm_num

  have pc32176321 : Nat.Prime 32176321 :=
    PfA38771.pock_of 32176321 960 3 25 [(277, 1), (11, 2)] ⟨pc277, pc11, trivial⟩ (by decide +kernel)

  have pc19763 : Nat.Prime 19763 := by norm_num

  have pc14457775720940663393 : Nat.Prime 14457775720940663393 :=
    PfA38771.pock_of 14457775720940663393 22735904 2 64 [(32176321, 1), (19763, 1)] ⟨pc32176321, pc19763, trivial⟩ (by decide +kernel)

  have pc2689146284094963391099 : Nat.Prime 2689146284094963391099 :=
    PfA38771.pock_of 2689146284094963391099 186 2 72 [(14457775720940663393, 1)] ⟨pc14457775720940663393, trivial⟩ (by decide +kernel)

  have pc5079116657174931269566412090438801 : Nat.Prime 5079116657174931269566412090438801 :=
    PfA38771.pock_of 5079116657174931269566412090438801 1888746881200 2 112 [(2689146284094963391099, 1)] ⟨pc2689146284094963391099, trivial⟩ (by decide +kernel)

  have pc6971 : Nat.Prime 6971 := by norm_num

  have pc1589389 : Nat.Prime 1589389 :=
    PfA38771.pock_of 1589389 228 2 21 [(6971, 1)] ⟨pc6971, trivial⟩ (by decide +kernel)

  have pc467280367 : Nat.Prime 467280367 :=
    PfA38771.pock_of 467280367 294 2 29 [(1589389, 1)] ⟨pc1589389, trivial⟩ (by decide +kernel)

  have pc8040996068643893 : Nat.Prime 8040996068643893 :=
    PfA38771.pock_of 8040996068643893 17208076 2 53 [(467280367, 1)] ⟨pc467280367, trivial⟩ (by decide +kernel)

  have pc6850928650484596837 : Nat.Prime 6850928650484596837 :=
    PfA38771.pock_of 6850928650484596837 852 2 63 [(8040996068643893, 1)] ⟨pc8040996068643893, trivial⟩ (by decide +kernel)

  have pc1217087472386387818514740910543 : Nat.Prime 1217087472386387818514740910543 :=
    PfA38771.pock_of 1217087472386387818514740910543 177652918966 2 100 [(6850928650484596837, 1)] ⟨pc6850928650484596837, trivial⟩ (by decide +kernel)

  have pc552487121390021659112218518413710507 : Nat.Prime 552487121390021659112218518413710507 :=
    PfA38771.pock_of 552487121390021659112218518413710507 453942 2 119 [(1217087472386387818514740910543, 1)] ⟨pc1217087472386387818514740910543, trivial⟩ (by decide +kernel)

  have pc4261 : Nat.Prime 4261 := by norm_num

  have pc43 : Nat.Prime 43 := by norm_num

  have pc7618412341 : Nat.Prime 7618412341 :=
    PfA38771.pock_of 7618412341 41580 2 33 [(4261, 1), (43, 1)] ⟨pc4261, pc43, trivial⟩ (by decide +kernel)

  have pc1264656448607 : Nat.Prime 1264656448607 :=
    PfA38771.pock_of 1264656448607 166 2 41 [(7618412341, 1)] ⟨pc7618412341, trivial⟩ (by decide +kernel)

  have pc32696427822285379 : Nat.Prime 32696427822285379 :=
    PfA38771.pock_of 32696427822285379 25854 2 55 [(1264656448607, 1)] ⟨pc1264656448607, trivial⟩ (by decide +kernel)

  have pc3858178483029674723 : Nat.Prime 3858178483029674723 :=
    PfA38771.pock_of 3858178483029674723 118 2 62 [(32696427822285379, 1)] ⟨pc32696427822285379, trivial⟩ (by decide +kernel)

  have pc6412894514638672018882789 : Nat.Prime 6412894514638672018882789 :=
    PfA38771.pock_of 6412894514638672018882789 1662156 2 83 [(3858178483029674723, 1)] ⟨pc3858178483029674723, trivial⟩ (by decide +kernel)

  have pc12989855778644096124610721083372477 : Nat.Prime 12989855778644096124610721083372477 :=
    PfA38771.pock_of 12989855778644096124610721083372477 2025583884 2 114 [(6412894514638672018882789, 1)] ⟨pc6412894514638672018882789, trivial⟩ (by decide +kernel)

  have pc31 : Nat.Prime 31 := by norm_num

  have pc4051081 : Nat.Prime 4051081 :=
    PfA38771.pock_of 4051081 1080 2 22 [(31, 1), (11, 2)] ⟨pc31, pc11, trivial⟩ (by decide +kernel)

  have pc48612973 : Nat.Prime 48612973 :=
    PfA38771.pock_of 48612973 12 2 26 [(4051081, 1)] ⟨pc4051081, trivial⟩ (by decide +kernel)

  have pc194451893 : Nat.Prime 194451893 :=
    PfA38771.pock_of 194451893 4 2 28 [(48612973, 1)] ⟨pc48612973, trivial⟩ (by decide +kernel)

  have pc7946471059339 : Nat.Prime 7946471059339 :=
    PfA38771.pock_of 7946471059339 40866 2 43 [(194451893, 1)] ⟨pc194451893, trivial⟩ (by decide +kernel)

  have pc137 : Nat.Prime 137 := by norm_num

  have pc17 : Nat.Prime 17 := by norm_num

  have pc4751161 : Nat.Prime 4751161 :=
    PfA38771.pock_of 4751161 120 2 23 [(137, 1), (17, 2)] ⟨pc137, pc17, trivial⟩ (by decide +kernel)

  have pc30502453621 : Nat.Prime 30502453621 :=
    PfA38771.pock_of 30502453621 6420 2 35 [(4751161, 1)] ⟨pc4751161, trivial⟩ (by decide +kernel)

  have pc24988361731643142053529803557653257 : Nat.Prime 24988361731643142053529803557653257 :=
    PfA38771.pock_of 24988361731643142053529803557653257 103092887224 2 115 [(7946471059339, 1), (30502453621, 1)] ⟨pc7946471059339, pc30502453621, trivial⟩ (by decide +kernel)

  have pc386093 : Nat.Prime 386093 := by norm_num

  have pc44014603 : Nat.Prime 44014603 :=
    PfA38771.pock_of 44014603 114 2 26 [(386093, 1)] ⟨pc386093, trivial⟩ (by decide +kernel)

  have pc7417 : Nat.Prime 7417 := by norm_num

  have pc4896844656765001 : Nat.Prime 4896844656765001 :=
    PfA38771.pock_of 4896844656765001 15000 2 53 [(44014603, 1), (7417, 1)] ⟨pc44014603, pc7417, trivial⟩ (by decide +kernel)

  have pc38831978128146457931 : Nat.Prime 38831978128146457931 :=
    PfA38771.pock_of 38831978128146457931 7930 2 66 [(4896844656765001, 1)] ⟨pc4896844656765001, trivial⟩ (by decide +kernel)

  have pc34558026834264123619147100895218170609 : Nat.Prime 34558026834264123619147100895218170609 :=
    PfA38771.pock_of 34558026834264123619147100895218170609 889937327432092368 2 125 [(38831978128146457931, 1)] ⟨pc38831978128146457931, trivial⟩ (by decide +kernel)

  have pc515621 : Nat.Prime 515621 := by norm_num

  have pc1759 : Nat.Prime 1759 := by norm_num

  have pc65703081880098269 : Nat.Prime 65703081880098269 :=
    PfA38771.pock_of 65703081880098269 72441812 2 56 [(515621, 1), (1759, 1)] ⟨pc515621, pc1759, trivial⟩ (by decide +kernel)

  have pc835067642426958811278143 : Nat.Prime 835067642426958811278143 :=
    PfA38771.pock_of 835067642426958811278143 12709718 2 80 [(65703081880098269, 1)] ⟨pc65703081880098269, trivial⟩ (by decide +kernel)

  have pc40427997832128853470916555112407 : Nat.Prime 40427997832128853470916555112407 :=
    PfA38771.pock_of 40427997832128853470916555112407 48412842 2 105 [(835067642426958811278143, 1)] ⟨pc835067642426958811278143, trivial⟩ (by decide +kernel)

  have pc200381 : Nat.Prime 200381 := by norm_num

  have pc8705752927 : Nat.Prime 8705752927 :=
    PfA38771.pock_of 8705752927 43446 2 34 [(200381, 1)] ⟨pc200381, trivial⟩ (by decide +kernel)

  have pc23384781724426208003 : Nat.Prime 23384781724426208003 :=
    PfA38771.pock_of 23384781724426208003 2686129726 2 65 [(8705752927, 1)] ⟨pc8705752927, trivial⟩ (by decide +kernel)

  have pc15134436030356004246933767023 : Nat.Prime 15134436030356004246933767023 :=
    PfA38771.pock_of 15134436030356004246933767023 647191674 2 94 [(23384781724426208003, 1)] ⟨pc23384781724426208003, trivial⟩ (by decide +kernel)

  have pc2243 : Nat.Prime 2243 := by norm_num

  have pc2965247 : Nat.Prime 2965247 :=
    PfA38771.pock_of 2965247 1322 2 22 [(2243, 1)] ⟨pc2243, trivial⟩ (by decide +kernel)

  have pc326177171 : Nat.Prime 326177171 :=
    PfA38771.pock_of 326177171 110 2 29 [(2965247, 1)] ⟨pc2965247, trivial⟩ (by decide +kernel)

  have pc4558263991062511 : Nat.Prime 4558263991062511 :=
    PfA38771.pock_of 4558263991062511 13974810 2 53 [(326177171, 1)] ⟨pc326177171, trivial⟩ (by decide +kernel)

  have pc1259 : Nat.Prime 1259 := by norm_num

  have pc107 : Nat.Prime 107 := by norm_num

  have pc65201093 : Nat.Prime 65201093 :=
    PfA38771.pock_of 65201093 484 2 26 [(1259, 1), (107, 1)] ⟨pc1259, pc107, trivial⟩ (by decide +kernel)

  have pc7954533347 : Nat.Prime 7954533347 :=
    PfA38771.pock_of 7954533347 122 2 33 [(65201093, 1)] ⟨pc65201093, trivial⟩ (by decide +kernel)

  have pc47727200083 : Nat.Prime 47727200083 :=
    PfA38771.pock_of 47727200083 6 2 36 [(7954533347, 1)] ⟨pc7954533347, trivial⟩ (by decide +kernel)

  have pc899183166833445697984341949603393873 : Nat.Prime 899183166833445697984341949603393873 :=
    PfA38771.pock_of 899183166833445697984341949603393873 4133164944 2 120 [(4558263991062511, 1), (47727200083, 1)] ⟨pc4558263991062511, pc47727200083, trivial⟩ (by decide +kernel)

  have pc3529 : Nat.Prime 3529 := by norm_num

  have pc421 : Nat.Prime 421 := by norm_num

  have pc311998891 : Nat.Prime 311998891 :=
    PfA38771.pock_of 311998891 210 2 29 [(3529, 1), (421, 1)] ⟨pc3529, pc421, trivial⟩ (by decide +kernel)

  have pc1801 : Nat.Prime 1801 := by norm_num

  have pc109 : Nat.Prime 109 := by norm_num

  have pc21201373 : Nat.Prime 21201373 :=
    PfA38771.pock_of 21201373 108 2 25 [(1801, 1), (109, 1)] ⟨pc1801, pc109, trivial⟩ (by decide +kernel)

  have pc414510131977477021753 : Nat.Prime 414510131977477021753 :=
    PfA38771.pock_of 414510131977477021753 62664 2 69 [(311998891, 1), (21201373, 1)] ⟨pc311998891, pc21201373, trivial⟩ (by decide +kernel)

  have pc475914372798923373653493294525954979 : Nat.Prime 475914372798923373653493294525954979 :=
    PfA38771.pock_of 475914372798923373653493294525954979 1148136887579826 2 119 [(414510131977477021753, 1)] ⟨pc414510131977477021753, trivial⟩ (by decide +kernel)

  have pc137117 : Nat.Prime 137117 := by norm_num

  have pc136568533 : Nat.Prime 136568533 :=
    PfA38771.pock_of 136568533 996 2 28 [(137117, 1)] ⟨pc137117, trivial⟩ (by decide +kernel)

  have pc14230714275667 : Nat.Prime 14230714275667 :=
    PfA38771.pock_of 14230714275667 104202 2 44 [(136568533, 1)] ⟨pc136568533, trivial⟩ (by decide +kernel)

  have pc56922857102669 : Nat.Prime 56922857102669 :=
    PfA38771.pock_of 56922857102669 4 2 46 [(14230714275667, 1)] ⟨pc14230714275667, trivial⟩ (by decide +kernel)

  have pc72173 : Nat.Prime 72173 := by norm_num

  have pc4041689 : Nat.Prime 4041689 :=
    PfA38771.pock_of 4041689 56 2 22 [(72173, 1)] ⟨pc72173, trivial⟩ (by decide +kernel)

  have pc377291 : Nat.Prime 377291 := by norm_num

  have pc45746786534971 : Nat.Prime 45746786534971 :=
    PfA38771.pock_of 45746786534971 30 2 46 [(4041689, 1), (377291, 1)] ⟨pc4041689, pc377291, trivial⟩ (by decide +kernel)

  have pc2531124734637035775256571346229 : Nat.Prime 2531124734637035775256571346229 :=
    PfA38771.pock_of 2531124734637035775256571346229 972 2 101 [(56922857102669, 1), (45746786534971, 1)] ⟨pc56922857102669, pc45746786534971, trivial⟩ (by decide +kernel)

  have pc157 : Nat.Prime 157 := by norm_num

  have pc61 : Nat.Prime 61 := by norm_num

  have pc1015163 : Nat.Prime 1015163 :=
    PfA38771.pock_of 1015163 106 2 20 [(157, 1), (61, 1)] ⟨pc157, pc61, trivial⟩ (by decide +kernel)

  have pc39217 : Nat.Prime 39217 := by norm_num

  have pc52790244413947 : Nat.Prime 52790244413947 :=
    PfA38771.pock_of 52790244413947 1326 2 46 [(1015163, 1), (39217, 1)] ⟨pc1015163, pc39217, trivial⟩ (by decide +kernel)

  have pc5399 : Nat.Prime 5399 := by norm_num

  have pc1283 : Nat.Prime 1283 := by norm_num

  have pc16250547283 : Nat.Prime 16250547283 :=
    PfA38771.pock_of 16250547283 2346 2 34 [(5399, 1), (1283, 1)] ⟨pc5399, pc1283, trivial⟩ (by decide +kernel)

  have pc32773620432258514160066066831307455401 : Nat.Prime 32773620432258514160066066831307455401 :=
    PfA38771.pock_of 32773620432258514160066066831307455401 38203465055400 2 125 [(52790244413947, 1), (16250547283, 1)] ⟨pc52790244413947, pc16250547283, trivial⟩ (by decide +kernel)
  have c121 : Nat.Prime 129150405245356758951128837939389870063162700601269812726926098829920304165120204220589959940818708176830946524771060295498039124201406810520856934647865088430953560875653428566985048570882677821329196481215292503014034401044680012107736697561649621856185162540641496255021621411 := by
    have s121_38 : Nat.Prime n121_38 := Hex.ECPP.compact_sound n121_38 0x0 0x32faac80f3596556560ba46442d810d5 0x4a1db1ee214746f915a635a7890be21 0xd291de78385fec8248f04775 pc65168196889357297002145138549 (by decide +kernel)
    have s121_37 : Nat.Prime n121_37 := Hex.ECPP.compact_sound n121_37 0x0 0x5a9f42b8708aa080af4cad2ae75053894a6e7aa40 0x3bd80bf762c83c4a242da67c63ee23428a668d014 n121_38 s121_38 (by decide +kernel)
    clear s121_38
    have s121_36 : Nat.Prime n121_36 := Hex.ECPP.compact_sound n121_36 0xffcb9cff5eb077c6a78c1707672bb830407cdbbe8ef4490 0xf5296fc8c339e0259d972b88a1be316873e99371c6bdf01 0xa7a759f6071fee49e3b1fdff234c4faa4f40d7597475916 n121_37 s121_37 (by decide +kernel)
    clear s121_37
    have s121_35 : Nat.Prime n121_35 := Hex.ECPP.compact_sound n121_35 0x51e2d9fd610c25bbfa72ecaa2f73c6c7ba8f27b9ae082c4c3e2361f3 0x6050a19c41eaffc2e99a08da10623464fdb7272961c8b9f8521fa37 0x33beeea68a4d06f361386da97d358bb363ac05915a3866d7b7a1d921 n121_36 s121_36 (by decide +kernel)
    clear s121_36
    have s121_34 : Nat.Prime n121_34 := Hex.ECPP.compact_sound n121_34 0xa99423f968adaf9c46c4e9d5959302103d9742b4f0f64b826adffe38678bf6 0x4dffebbf4fee1dfa324ffbcf228da90f3fdd44a6f93c3619245d919b3fc988 0x3e73ffc750f43e307450dd9de1412cdbd8ce69122d88ef84e569703e4b5671 n121_35 s121_35 (by decide +kernel)
    clear s121_35
    have s121_33 : Nat.Prime n121_33 := Hex.ECPP.compact_sound n121_33 0x114dbb113d715f470ffd8eae638aee84a00855b72b5c0c1115e2527b38dd5b8e6d60 0x226829c81fa95c994ec1589cc63f2ebd6c53eb4acf2b93125038c85eb16648f0725 0x2a502bddad7f2addf025b7dd9da1abc168d513071b1685e3d6434d3e008452fa3cc n121_34 s121_34 (by decide +kernel)
    clear s121_34
    have s121_32 : Nat.Prime n121_32 := Hex.ECPP.compact_sound n121_32 0x99d1aadad0e0bfa603f54949d680152895523dda3fe54011a43f1aa4b366fcd7386a2f5 0x8000b61abff6509c97108c3ef211973aec70431d40fd387328bbb604ac4fff8af313686 0x8bf4471d353705270bd10f590b209c1487eec000430b452d978546c84f083041c3fe17f n121_33 s121_33 (by decide +kernel)
    clear s121_33
    have s121_31 : Nat.Prime n121_31 := Hex.ECPP.compact_sound n121_31 0x1 0x2173634e3559c92aa7d32c76835fba72a48ceb3c8fd30d102b44b8cfac785b9fc59a8ac1370bb892274cb18 0x127233e15ec12519b882c707879d8357b5296a65c903f35a71a891125cd04fd6d622ee43bd845e3f82909a6 n121_32 s121_32 (by decide +kernel)
    clear s121_32
    have s121_30 : Nat.Prime n121_30 := Hex.ECPP.compact_sound n121_30 0x76f7c9d02a426fcbabc216f727943a0fd4ee1261918ba39b7ad8ed4a084c119ce19b20bcab20ca60e10eee 0x15d40e1fa85e803f78afaab6b545d1cf6d528182e0074a34176d9e7362a5bd9573d6ceac27bbed5da939bba9 0xf8ed9be0cd122b0074b0055b6229ae527a2318ee30e40de22f6b97e696dc11f2492d2b00da56d94b0467efa n121_31 s121_31 (by decide +kernel)
    clear s121_31
    have s121_29 : Nat.Prime n121_29 := Hex.ECPP.compact_sound n121_29 0x7466d9bcc1c4096bf07a0e6d4986fdaa60ede4dfdb283e035abd3942f03f4681d538356ad0ed8e1551926ca7cb 0x6a934c1872a4badd63ce1d9df86fd16180b55c4f8d2f94b1491c54739034dda1b931fb5a0a21617467b5c362cc 0x18c0f4e9df8376b59fa0090fdeaf47156da285d470a36de154a9fe4ddf06a29dee36bc2307bf4718ff84dd9e52 n121_30 s121_30 (by decide +kernel)
    clear s121_30
    have s121_28 : Nat.Prime n121_28 := Hex.ECPP.compact_sound n121_28 0x5fa8885a3e7d199fae5365110d1ca51f68088b7db817e88dd32a0b0dd11c4005efacdb94f90c11f19c551ab938c6 0x627e1b0d158eac7cca5df74d86d5c65f8957109ebe0f6576a744b9c40a48605c73cda997b8ea46a892c7f0749801 0x6e5bb309839d536e9dccb62ac4391c7971e2677639e387cd484a481eb0685289021eabeb770e62c295367d51f75d n121_29 s121_29 (by decide +kernel)
    clear s121_29
    have s121_27 : Nat.Prime n121_27 := Hex.ECPP.compact_sound n121_27 0x192f23d42f3bd8f215fef754aff6444c23913e3a78f5636e4cde9efe2ad967828717d6af271f386001d4227dc229694b 0xd688fffd7dd8fbac26204f67ab71807577abc208e8fd3a5feecd6048d5bb157832a2074f5c0364375ea219cf141418e 0xf842ba9e223f60beb2446e54b1943b71bc62a9a2e91a5a200aa308e900139fa2ea172059e8f7f3a8b852905211a34e n121_28 s121_28 (by decide +kernel)
    clear s121_28
    have s121_26 : Nat.Prime n121_26 := Hex.ECPP.compact_sound n121_26 0x209eef5c441023c6a512a6bef17ef88bb55dd1bcb2379f276415f3a9ce422efd919f232d6b7681281ebbb01de23e114f20edf 0xdec95183ef2011cfd6c82a8c801553d24ece126ca0ee8e6b200e4f90095bc085f47f880c9a162760c1c565a5e47d977828ed 0x1b65d0d59e6cbd1b84f0dc4c46dfd9701bf15f10cf518904dcdcddaa4dc2df7a995a5db70d8e054e542b8a303a197cb018628 n121_27 s121_27 (by decide +kernel)
    clear s121_27
    have s121_25 : Nat.Prime n121_25 := Hex.ECPP.compact_sound n121_25 0x1 0x11e3c9e78a81881ac476fa5b348a6dde4860b553ea96103bfa7c9bacf4b60132e453dc4b771cec1bf7b2929c78468b568dc009d2079b11a 0x8ad638450fe2210f94b9d504875ac624ba3f3203eab34066ccb5438ed4145242b896af329753cd229aef9df7f25fedba72c609751b4268 n121_26 s121_26 (by decide +kernel)
    clear s121_26
    have s121_24 : Nat.Prime n121_24 := Hex.ECPP.compact_sound n121_24 0x489db6d1a42174b3d5034bf389de30a275380def5e4b50b995795a6f2587a98a3f8c1f6bf2fc60879ee43818779340ac8d4ebda01e04510388dcb 0x56659290b22bc6ad61022c0436fa8e4999424aba8a34346f4bdd0bda27b1620aac96467e7f1d608e3217c96c3a851240e8604b539e0a819999830 0xab0d19f5056b72653933cc28e6cbf7da7d029cb4a9fee1194e960775adcb3a6610b343fb4e428603100d2cb8a79cf0882484c5ce7b6d4efa4382 n121_25 s121_25 (by decide +kernel)
    clear s121_25
    have s121_23 : Nat.Prime n121_23 := Hex.ECPP.compact_sound n121_23 0x0 0x7cbe95d324b0a5db4e2e3ca6361c9b2968581aa12d53b254ca37d2e9b514b74b5cd0fee011c2e4a21e319b9813fcea8e598db0b3d186d21f3625fd 0xe7a0122324b269e8e1f4e4dca26a532dc699e0019fa1084f56040a5679cbce244cb6b49feb065165adb8b2b66f155a29d835ee78e11c0eb5d1dfd5 n121_24 s121_24 (by decide +kernel)
    clear s121_24
    have s121_22 : Nat.Prime n121_22 := Hex.ECPP.compact_sound n121_22 0x0 0x2e8ff8ab635630bde3df3262b22189e3e58c4e4cc0dd3b61152c026bb469680c0374c967f8120825237eeb6d9b1beaea12fd81174232c082b471522e4c7e 0x4a3bfdeed41704fc5b12e4277c491830508663f17659eecbb737d6b878af9d09f9bc6505c07c15c6be8507b3d2b61d87833dadca61d56c669bafea739ae7 n121_23 s121_23 (by decide +kernel)
    clear s121_23
    have s121_21 : Nat.Prime n121_21 := Hex.ECPP.compact_sound n121_21 0xe849f79665d579552bb6ee0a91b3f3808b14da943263aa02f25decec3c4e7b181f9d418771256ce2244b2732cce793fda24d58a7411a4504a33df460551b41bf0 0x10f1e39cbfd81090bb4962b851eb741d69d58f4994c2a9a437c0aaa28a977134abedaef2894ebea652680d186742252e2dd19a2018c860bc6c34dd6740fc526f01 0x10214a2aecc32542ff0e2a13ef36d679bbe79ad729e8b11b97ec2e163832c4d05ae126d3d5c39c26d305ae20b26873294a27fd3c15b7e5fb525e67188b8bc900b5 n121_22 s121_22 (by decide +kernel)
    clear s121_22
    have s121_20 : Nat.Prime n121_20 := Hex.ECPP.compact_sound n121_20 0x0 0x77e0f8d7425d6e3cc23661c89124de033928c99cac1aaccc2014aef19425071c2cec42f202631c3eda68ed60fe8f0acfa22db8cd86df83598b62c5d77cb55fd3431c2 0x6611336dcecda604426bc3dc120defd37d11a6f8f635ce849f92699208675a9f434d60c43d7127f7258acdabd57f4899f20dd1f2c9623464b52616f1cc933a654e17a n121_21 s121_21 (by decide +kernel)
    clear s121_21
    have s121_19 : Nat.Prime n121_19 := Hex.ECPP.compact_sound n121_19 0x0 0xa2f67d1609d93ff3963e606f28aa2d65455f245c07db8d9724226902177e8e39b33cf004db0264149b0644cb1e50a507144b5a55ca9378fd835698b6dc8a996d02fbd9e4 0xb3281208736a92ccd34f772bfc7d39f3b5e94ed6b2b5d10184fa26f6fe04cc6477d0a32a2091094d979e9f73cf2b939b08f92cc5ebcd583e9a7b8137843b6844d02952fe n121_20 s121_20 (by decide +kernel)
    clear s121_20
    have s121_18 : Nat.Prime n121_18 := Hex.ECPP.compact_sound n121_18 0xdece6f421cd422369e8e8fd2d8629a56b90029d758059e6673e39a1fba29e6d1f0d83ecbc6025e1851297df41c7b32de4727eb754b953b705103ec0c6f6830c57becf1ee6c8a9 0x6901b804a3b4a303bc670aab03053c56639a13f5b0a1522c0d5ad4bafb36cf1b4300d886dbc5347a81ff0944503a567c8272b81b9848375c085b49776c8b028d2f73c723c5a6b 0x7b03a58cb12b5cee7bf94459fd2cb020faae9e74ea9c08b57873444e8835f32f4bc7e42e0faadc4b5452f98483fa0082ff1f0dd7060c0fecce84bfbc5eec815bb6e25294185c9 n121_19 s121_19 (by decide +kernel)
    clear s121_19
    have s121_17 : Nat.Prime n121_17 := Hex.ECPP.compact_sound n121_17 0xc4dc4d733edbf4f7cd577eb114f3ed18569562bad3128e40b7e557afa304ec6431215c58a9203ca25a02b21c5fb46f56e0696cb0159c6fb5a0d5ae469b1943e190e3f5bb27c211a2809928c94 0x13946805c8f446f69c8d9b4ab119b671de002590680f705b10060e5dab736cd1f4aac4fe3f8be98a88b513e6f5154256855344c1befd97c7f6674849fa9f7e00138264daf6d7ccc689ef7ba76d 0x18aebf626d1f078b8d183be3a300e83c5bf245820057db6ff30f5a0e19ac090d5f61b52508e9ad2218b221f4f6009ade8fd892860b712afa8564090da5aa0e61c266d872af7600fe9b5f2f5e2d n121_18 s121_18 (by decide +kernel)
    clear s121_18
    have s121_16 : Nat.Prime n121_16 := Hex.ECPP.compact_sound n121_16 0x4161a7089edfbed70d4ad328d8ecb66f3ceafa74264ddc57cd40faaed827e90aacaac75bc1b3c0688006e888d7d26ffef95acdbfc8308d89b13b2deea6765c12dd3ead04db36d222b84c6c950c64209 0x56ef54ca44a542bfa1a66f90b4cc5b20f2fc3b4006af2aa500cf092d19e27c247612d151c39d07e1aec8c7edd53b537ebdef5b29cce76aa853a3ba51803b13adb674d72ac8233e17ba73ed4e3f4a4dc 0x7b2739861717f60217989064b2e9ed671dc0dde41f9fbcd3a1d6ab21395e74f70eb8d82b1edf4bc85ccdf3bf814149bc2fdc9be934fdc1fe3c6db1e3419c001455c485430571e081c2b449f5f1f59da n121_17 s121_17 (by decide +kernel)
    clear s121_17
    have s121_15 : Nat.Prime n121_15 := Hex.ECPP.compact_sound n121_15 0x11833d9812d9c5c2ac1feb18a8eef21be0a8777d0f652c71600736a88b4f2c5527d996d69b38c73f8bc126087388e0003819dce1c40ccd027180516706d92d1ed892b9e3878304bd783013823d0eec28628a3 0xb8746d47a9d20f9f0adfd8759490b9e0971119c80d5189169587f311ed7b2c6e99ac68f5165fc1a340b348ccbfc55089e842eb1131a7899b48486d8ca7979086d5001a5b415395977eb0cb70942177a6894e 0x26bc2936cfeb78faf437aed110dadddad979e851f47eea08ab39cb95a580f7282479c6b0f1dd29e996287bb38cf4a57389803ccd2ea278caaf85e6239181fffc06f786a07d307a3d3fbddbb388ea6bf6ff1 n121_16 s121_16 (by decide +kernel)
    clear s121_16
    have s121_14 : Nat.Prime n121_14 := Hex.ECPP.compact_sound n121_14 0x27d2ed3be31ec39a722bbf3d000000 0x9050b157357012582a1f9f431cb5a0262d6e6b93e90dd67589ba44d23f0a95764746ffb39634e0ea1ef8fb6e14ddec142951f383e44211de44165223c3d6ddc4f5432fb4df13978ff833d60083865ac6832271b74e 0x2d345913415053e81c5d1510dfcd2420245a39c9ef91aaec21bec604773e5f259e5400cb47f09a287543021895f5504576817ad3d037fee8f6feb8815e2bef9376d4e3bed1d82b82354bc9bb76474c5cec2e739cd1 n121_15 s121_15 (by decide +kernel)
    clear s121_15
    have s121_13 : Nat.Prime n121_13 := Hex.ECPP.compact_sound n121_13 0x23c0b4f3e6ea53993fecc1a150824b7bc2d4839d5e38683c47ea4de99b73b9bb8f714f655003ee0d7d9d7a1a35d5f20de81e95a37e79dfafe9ce45fe165197104ab2f9e91cc959eb15399a4e452643dd28cbce0980ac 0x17d51043568d822a2cf7eaa3be080c44069ea5329a587e0974caff7cb411bdfde178587d791fe16d511b5e20ba7449158610549bc96862a14acd70425832062fb99028a74a07b75cb3d939dd89e9ee98ee1724fc64ab 0x1a431ef65860475c34da76b2b5c299e35fabf98033db1abd47b8bdf8a52649ee26ea8f1c689e3e908a5df5b51ce3fc3ab2a0276ac3f7a5031ffa3c1163947fc52c01506292d3179aa4a550d819f3ebc133f2be38d754 n121_14 s121_14 (by decide +kernel)
    clear s121_14
    have s121_12 : Nat.Prime n121_12 := Hex.ECPP.compact_sound n121_12 0x3ce4342f6547166100df39c6bd1de88ec7d1f02804781186aa7b0cb1dcc11853704cfb388c46b16ef9f0340410a3008ceeab468c31866a0e5d5318a361565ee7201098f8e0715c2abf9e259ec26bb1fd17723e40405a79 0x158266628c23edc96e433585a873572cd91dc48a499f6d579047cab6047d9530efc676c36ce3c5fb12fc52d00474712b749755731f2a3f28110aa803935d1ca7791136c997544eda138c4afc71983eea7fdd4da680aa51 0x2e723b847a7213498ff9cc2493a0353e1a0cb27c7f8e86a782b5cec841344da02d705b04714e706fb78de5ad2e36239e1701e377745494eb2619b3a684e2b6b5fdb45b3764663944ab42f5186f3826b42035ebeca29eba n121_13 s121_13 (by decide +kernel)
    clear s121_13
    have s121_11 : Nat.Prime n121_11 := Hex.ECPP.compact_sound n121_11 0x2f622d82575921ab8b04b299aecb8a5ff8835ef35f285e3567e3ce63e2a7bcb84a77c7e481abd3d119b07d439b5bf254f3402d18e1e45154be81626361cdb03d7829810128377cb57b562d6a4eec76a5a2f51628c21387 0xb23b076b13a21d9865261175789dfd2e3153a50456989b80adc9d830bbb00ae0ffcedb4d33cbc49c3e1c52e3728e822491627258b9d605523e39077077dacd4824de5d40500cc481cda761653cc27c47c38d2c62f501a6 0x2c20b233ed7cfb2af686951a1a68d53ac8e3df9e09c0f347af63f9bfa91eec61d17f52a8940facc68920d8d70f23ff14f0cac2e606e9320b18963baf409396969d827917b4a6d456c9d806efd39f82df944f99469c1a00 n121_12 s121_12 (by decide +kernel)
    clear s121_12
    have s121_10 : Nat.Prime n121_10 := Hex.ECPP.compact_sound n121_10 0xd0df625eb9b989940a4c14aff2b408e1e4a2addc145924e01e6a41684a0e8cc322745400ca614838fb2cf57228116b95c2d8bbd9847f8259bdbb129c4d852a6b04f1f9873b34f69dd9af1eb96849206f2e5b6796b6e03a4e81b2c74c 0x11ac7631f608d5b2dd075c0bb5ba3f9f8f72d176d1e99020bb9d1ba40655881ea7153b6b4832692cc7a656e9510074448891fd2c3c455986dc0f3550fbb8af29b177ce3afd0dab3fa82e81bee5e729f4ca6f26b3194d8b3a6819fecb5 0x1b771b1ec73b2c940895f0959349ae0f22170dee520e9468af2143f91ee9b2a1d7b74a5f16419467814acb54c8871213ab3f26caefa734edbd7a3df4bb31b3df37ec62ad48855aad9a07bc562d7f7123a603fc61c27d4811065e08787 n121_11 s121_11 (by decide +kernel)
    clear s121_11
    have s121_9 : Nat.Prime n121_9 := Hex.ECPP.compact_sound n121_9 0x23afe8413b6b7de6bfa2e3ad8a70c1409be20f988eff667ea35dfc2d8fb2e51de51093f93c4a60554d5574e9409d9ad204fc290639468ec9c9bc7e966119bb6b6b510ed235642be80d02de1b22f2b97dbab7919dad956fd885e9c4ff8b73fa 0x4e5f2f2ceecef41d3ddbf3a6c85a2c06ce709f19ca1b4a1c409f0c319ea88fc2008dc78e173c702f0dc6bc4e5934dad4fa6f72222149447b74246da63856cbd81aa1ba671ff4cb1bf048514b20f42c851fa00efcfca4b72f9e9519fc382324 0x312541e28bb76936ba44be129d3b77d5ebe45ae025ff996ec7dba8856132ef59ccf9a76db496230dc921e336fa727466ab8e64b0699d2fb3758f8349896a448cbd075a8c3a11e9472f9ceebdb310207bdd0a5d42b532643145f5086a578aa3 n121_10 s121_10 (by decide +kernel)
    clear s121_10
    have s121_8 : Nat.Prime n121_8 := Hex.ECPP.compact_sound n121_8 0x0 0x4ebdaf7fadbd1592e051f96daaa89e2d49b97b48ecf99d449058c4e158d735872fe9c3f4ff6726b464a59bbca1e8503a6b4c8675f2716ce4c9dcb421ee5c9a2a2b642de1163f662650292d64863ab03f0dbed01e0a49e75d68c6a0f7e2e011b4ff 0x57cc9222317ce5417afba671d615bfd6dd126ff7bf8d7bfede7dcdb3078a76453be9b637ccf9111b1c3d9a2fdbdd380e3bbe70ede32ddbd5e9f9fee002f0d149f42718edbcbf3f044deb66de218c291b3bb4c4b8cda09672e20682f37ea166a515 n121_9 s121_9 (by decide +kernel)
    clear s121_9
    have s121_7 : Nat.Prime n121_7 := Hex.ECPP.compact_sound n121_7 0x0 0x2e6fc8b2fdedca44d706905bebd4f6b34b03b42626372706cb0ae3413accbd26394345b4b6d8da7ee986556b8b6a909387a89fc456efcb2f8bb91b64fa4cfacb9f75fb0a6ab56b5fa187791f5acc36f8fcfa45cebd7880dac776bdc4f2af20a30be1f 0x65b5080d23e6b1fab459adbd88a7c5866bedd176fe33d523730cec19f120c0236a20825602fb6a69aed0f67caddadd9a4765d4033e1b9d34d09f4d9c1c3c641e1fc8c4285e85df3d156627e2baf4c6e8fd186c57a42aca1706ad0964060e3a1fdce29 n121_8 s121_8 (by decide +kernel)
    clear s121_8
    have s121_6 : Nat.Prime n121_6 := Hex.ECPP.compact_sound n121_6 0x18e89deacd50236ff0a65d2a82e0bdeb5a8fe72986ae251be18aa7ea616503fef6afc7a8390f61b67ad43a9b364ec2effb64367fa9cc0e488974593479565a22b3a62b785e9b22fdc099753c689d2ead5d6e43f1cc511473a14573bb43790fca7c5589550d 0x13a52a844a03c25e9f521039ec3fda3fc33a7a3b30bf7e9cea9fb9d5e709f41c4939e6e788a778715679eeb72cd454c794d97690816c7acfc869aa515510ab40078c4c090c84ce1a14efa4aa94ca1f7d7f3ac5372d308538fcc46982a7c2525034d4b919d4 0x177db690128b23aad4027d1a08aebab1fd72c4e4ece705b7bf7a8236143cc6d60aef26c20084bd3d92ad209176816410d8b506c9bd778c1b0d719678010cb0f16256421365658fac8f54090fa2d679b4ab85974f66178e884fa3cae7db1dd245775335971c n121_7 s121_7 (by decide +kernel)
    clear s121_7
    have s121_5 : Nat.Prime n121_5 := Hex.ECPP.compact_sound n121_5 0x903a495f7d557890d088c7fce71c0e8ab63e6b6580d8266294c34ee3bfb9bef37d12b80e1e243bc2afaa5d4f79d16abff3cab691a534a4c0f9fa5f9743962fc813101226d3142d9df812f6708bd85753d33dfd5de446221b9b7671cb0daacce59a4fd5364a2 0x5674eeea68dfed50ae3902e7aace70157a4422963e47737d88df7b31ba57e6a6c3c1021db0a39a5a78148183be24639f2e31770c2c008763d479bb3de567ef8719c50a79242727b2e4df958172534d934de8ea7a948c43454dc1a519d57368e606def4ee64b 0x5684faacdcbd652f337ea48bf91869b7157bc03f12c5d0a94f01b842db701fcfcd86f607983fb7ee50962d12773a74a62ba7c4c832d4267fc70011e84f1fd44601d916f7dac61eb03e7396a66e67f47ed3302931fc56b9a417666f34d9174ec83237b385ee8 n121_6 s121_6 (by decide +kernel)
    clear s121_6
    have s121_4 : Nat.Prime n121_4 := Hex.ECPP.compact_sound n121_4 0x1bbcab5339ad3c898a350127b474360fd81ca03770c8a0316a279b8eede19b542febac69bad1bad75d8303288e11a6dddc7606f7b8ca41584b0463db53cb605b9df317f023ac22fac3d1c8bea01ee095370bcc6f978d1f815da92374d606e5c186a33a6d55beae3 0x29a81ee23b660917e3086233921075674b8ee3ae8c116795bfdd5be4a6741adc1defd14cae93f1e11dea9cdfb159390ce984fe138f6739f5639816b518f70ef6172ae0297ed95e4d765e4cba785ced32d924fc147727f5e449c14b1452f99c8b4769f9d490703f1 0x4d1af70ae692c5d4b1d8a43a85593a231f9f98565842c22d21b0ddad9df5716a5b71f72414b573564877521c412147fcecf409615b3153eb3b4f5dfe4dccc68ff91e08f9ba85f1c0b75f272bdef6084c122972dc6aea4d0fa5cfd7b3e899f82087c36a63e15472f n121_5 s121_5 (by decide +kernel)
    clear s121_5
    have s121_3 : Nat.Prime n121_3 := Hex.ECPP.compact_sound n121_3 0x19b43b84b96f3fdb1b9f88f5e5cbef70c5a01d5639cd25d72d08b6ae1177d7ce748e126f52a6b3ef5cf880fff002770c63952d82d9f96ee59f4bbf69f81717796fcf5e995cba75477b42701a52efa66c87b89e7eb2204ab953fe02f505f0fcfa90e4d2ccd7230fdbf 0x221e26e25900d3a7e2ca643636bfd4631e4f87ee7b35fdcf62ce8c476caeab0790f40199f87a45af1e73a7b51b269aa98c70ef8270cb60c5ed04720ec3b8907d7c4c2ac65094d914442aeff12e6e2e91158c9f0a4ae2769d189f57fd3f7ccf17719328c31c51eb2e0 0x2d26a659db5d69620e179d66e83a6d25784ea03258436bd0a5815130287a4740f28ca457a0deccb5511ceb3d6911d2e39472e4757b2ecdb8c3245c6bea26ddfab2bf6a6363f2519d98cc9fad5dae3e8958094469409df6c1d2fc8bdc6e43516611bdfc401ec8efe76 n121_4 s121_4 (by decide +kernel)
    clear s121_4
    have s121_2 : Nat.Prime n121_2 := Hex.ECPP.compact_sound n121_2 0x294f56116826f2feff48352d3d340a6edbb939563e23c1158e191cf8c01947017f5f760241f223ba0a665f64e0b54a95e1422ed006c7bbd75e6d2674ea4e59b61b15b58712ecfbfb9c1e56e4ffe5ba8e4b97f9457c3f246a45017e77536f6769d2f80e91d348f887b003fc95ac3 0x130dcdd655157dcd03e43c7d2dc6c41de618b6ac1611649b9e1622d6a2083d5048956e6a68ea16ab1132c2c68751c4695d6ad7ad363ecbe220016c9d2de80b63e055363243230e47c89155e23c2ef8bc19f0d2900fe29b49de1454a7d8ad7fb09899f441273580af769d980e0a4 0xaaac01cce1c9a6e9beb21cdef6f2053ce91bd4b8564db2e48729dac7afab666ad17860c742885e77fc5a9e1c24fa84e52af084c3cf74e82f8dfb85af67e237036dfdda2113635ece707f6b5a8bc0125b6aa636e33a20556d6eae56b6eaecda8c7585b1b11f86f9394ad767743c n121_3 s121_3 (by decide +kernel)
    clear s121_3
    have s121_1 : Nat.Prime n121_1 := Hex.ECPP.compact_sound n121_1 0x3fe068bdc635ce39584b9c07629943d300aa6a22d4c069419ff7717b073c7d903dda576e1c6867bdb9f441e7c9fa9dae86b9d364bc3fc0da1e818cc747085990e11572898ecf4e98ecf7eac54e1ba181595c050ec1f95956759f4fc9e59e4ba033499ffce4546cd46de8eb2ce4633 0x3455eb60dc95d0e800c60d3d7aa4d7ea8d09288a89d734fe4c4ec1580785af27a82f97ace45a1bbb512706a50da5920ff5eae5e845a835cb13b060e170327807c19843181dd4f9737e980d51d9bbc5c663a997a07ed92ea49aa962608b5d38e329adfcc6ee3b20b466779e34d7f15 0x35687e34bc94af6d765fceebfeaeb0ee6991e76d5a8d29f342f7c26d8cf661bb54c08da8f87c8971b7008fbdec5d06ed2f8e735e7a4896e47a01c8576554cc65a73734173001305c1d71b0043441b6a3cc773337f360327d32bc1009320789ae5658437cf9f6b37fb12baa8898ad0 n121_2 s121_2 (by decide +kernel)
    clear s121_2
    have s121_0 : Nat.Prime n121_0 := Hex.ECPP.compact_sound n121_0 0x12b1713a1fcc9413bbca51657054b40b26179d3662dd33b6c46641157f7431b272a0be97f842c1112521f8df2fc1d7d14da437da11b5217ae9889cdd7fc46db5ca1f43622a338b8f03adfbf279b6a01fb6d261b9511586c245c08dab1294ef789397e8d38b4a0244d244e8066b50274 0x109792c1b1b687076854bb0d4a2868b8de6e131678e7073f4f7da2019ff678bd9cb1e577c1361649f4bd205b955daa597740b5a9a1fffb6a9d0f56ad34545d5a950fa6fbadbd5204cae89200fafb76e9aad8009d6815274f3a3f2158952d7f3c1202db6b4c77dc431d0f4144937435 0xcc86221457af9cc3ff2da6287470b1478b26f095da2dbc959f2a9844f4f614354224759766f574d164b908fb25f75259a9e7166cc8a23305ba44b5cba3c3e3b406e335eac9337a6e40618e460e5386c41a25b3f7a2d418dd6961a5c2df5230c666aa0052a189c569165d8d2214238c n121_1 s121_1 (by decide +kernel)
    clear s121_1
    exact PfA38771.pock_of 129150405245356758951128837939389870063162700601269812726926098829920304165120204220589959940818708176830946524771060295498039124201406810520856934647865088430953560875653428566985048570882677821329196481215292503014034401044680012107736697561649621856185162540641496255021621411 16721165690 2 924 [(n121_0,1)] ⟨s121_0,trivial⟩ (by decide +kernel)
  have c122 : Nat.Prime 86918222730125098774109707933209382552508497504654583965221264512536364703125897440457043040170990603007227011170923578870180330587546783480536717018013204514031746469314757425580937688204042173754549231857891854528445151903069648148506797458990195509212614389851726979613485372027 := by
    have s122_31 : Nat.Prime n122_31 := Hex.ECPP.compact_sound n122_31 0x0 0x2313e6a354da114e77e87e545b706e332499 0x1b98077c58aa2d5a221d8bc317c09e953dcd 0x67223c0f7ccbb9b718d4f7a0d64c99 pc535500936838506273582906432273403033 (by decide +kernel)
    have s122_30 : Nat.Prime n122_30 := Hex.ECPP.compact_sound n122_30 0x0 0x28cac97aa4583d371e421637a871bf84140c445b00 0x2d9aee025228e838c1138415c2f129cb1cdcde8d8 n122_31 s122_31 (by decide +kernel)
    clear s122_31
    have s122_29 : Nat.Prime n122_29 := Hex.ECPP.compact_sound n122_29 0x0 0x3591a924c54c2506ac21b5361c095b3f22110828986d5126 0x1300b9266c0a849a8ac4ed974fb9d09006b0deb3af041565 n122_30 s122_30 (by decide +kernel)
    clear s122_30
    have s122_28 : Nat.Prime n122_28 := Hex.ECPP.compact_sound n122_28 0x0 0xe9149f3127e9afc0c6b0b11a835e951c3014fd1d87928bc6996 0x12a20a365ae1029fe9ffa5995ffcc96ba1e165fe948e1f73bd8 n122_29 s122_29 (by decide +kernel)
    clear s122_29
    have s122_27 : Nat.Prime n122_27 := Hex.ECPP.compact_sound n122_27 0x0 0x4479e7b5094c3a04de696f5644f4148dbe2fb383046dbec39d63 0x693f3544370258c6b30b6870084843b0f02aba331e9b377fd362 n122_28 s122_28 (by decide +kernel)
    clear s122_28
    have s122_26 : Nat.Prime n122_26 := Hex.ECPP.compact_sound n122_26 0x203479e15ec8353b7e3e619c3e3c72e48f12c5b383d5b69852e54696c792 0x124fc0a660ce1f2aab91281c4415613cb72701ae8366f30e1d1f9988e11a 0x1e76f49a8b05cb8103c85bd84e44dde1b7781d8d858768c8874aee95d292 n122_27 s122_27 (by decide +kernel)
    clear s122_27
    have s122_25 : Nat.Prime n122_25 := Hex.ECPP.compact_sound n122_25 0x1fc0270c306b20a3e40f3ca5defa28f9f5edb3441e3f8db319b97dc2dcc8c3cc4ca8c8 0x707144db32ae817a36bc3c8f89716686c80eaf768e0c5fa5d942f1114bf332aad14e0 0x5eb156d41aafa98e13a8fe3eb9f2338732428b1376bb71b9db89622f55c5b3ce5abe8 n122_26 s122_26 (by decide +kernel)
    clear s122_26
    have s122_24 : Nat.Prime n122_24 := Hex.ECPP.compact_sound n122_24 0xea848e7dc8981a0221a7b47ec5acdab3a1d241a1d83f9b88fe22e098b31ec870fae806052479881196f3 0x5513aed60dbdd04bcb68614f2a8c1456671c041580630844710396e1ca423b3ba4c10a57c151f5f52922 0xde7e90b51689cf06e6d3261a8b469d7ec92f737118c7474b3e983511e42f8dc667c12193279e1f1aa77e n122_25 s122_25 (by decide +kernel)
    clear s122_25
    have s122_23 : Nat.Prime n122_23 := Hex.ECPP.compact_sound n122_23 0x0 0x1827f03c1ab57c045e7950a91caa2c26be70974122707b8730fd3b7d87ee8a1d24dcef1f219b13ed70dfb11d 0x172a748b70cf1ee349a75d916809635cc17ca7a5708849761826611f12ed03cdd2babeddcfc0dd4686b03ea7 n122_24 s122_24 (by decide +kernel)
    clear s122_24
    have s122_22 : Nat.Prime n122_22 := Hex.ECPP.compact_sound n122_22 0x99cdf3f812ce27a7e81b6a905cbfc7e0218db129b030a70fef2907aa8271e61756dc7bbd1524a9a85417f00af 0xe0244082f08e6dfafaedb3980bc00d6a38fa3d0ed76745216dcedf8d58f766dc91e2d67c2499904534d4bfa3a 0x5c77b14c851869acb7a2a9c42a5f9e2969d788e6286eb00d336ba35aba7fca4d805a39513f94520ec36817774 n122_23 s122_23 (by decide +kernel)
    clear s122_23
    have s122_21 : Nat.Prime n122_21 := Hex.ECPP.compact_sound n122_21 0x1 0x4f16f472ad98c4bb95d537aa5ca141e1bdabfa88ac52a57f46b1ff83dae80051287b50229b1f689b5984f47f57 0x7e8fdb4752dc14f5df014c520dd8fcf9170bfcc93e0bc1fbd8c688159a56684d3be8d34a703e363750adc766be n122_22 s122_22 (by decide +kernel)
    clear s122_22
    have s122_20 : Nat.Prime n122_20 := Hex.ECPP.compact_sound n122_20 0xbaf2c92c272982c3ceda284637b802a073d64ed919d1482421e2e805cbe3e7760337f3614e3f7616be773841d02ca4 0x4d0fc4d6bfb3061272306b7dd0674205de2efe85c39358dec7911f6193238a78c1c8fb75b71f01399f9a0e9bbb7f0 0x10b13890b949a7297c562a26945c526cc7f63846cb942272b43b96f8bd8049cdda94dad3dc5174bc2b140989d58b2a4 n122_21 s122_21 (by decide +kernel)
    clear s122_21
    have s122_19 : Nat.Prime n122_19 := Hex.ECPP.compact_sound n122_19 0x0 0x22a88411b896cf9e5e2e276a95527bcb5bc1feacde0c7b025706fd00bccdfc4758e44ea57000b9404cf33536d2831ebefd326c89 0x53f4c665d694be1b088c97d4ae0a085133274b993470ceb596efcbc65bbae017ef779a81323939ca24cd88e513f1f3ef45b946d n122_20 s122_20 (by decide +kernel)
    clear s122_20
    have s122_18 : Nat.Prime n122_18 := Hex.ECPP.compact_sound n122_18 0x0 0x386e3c4243d3839aefefaab6374a36672556506a35ed8dfe41fea6499f8e6962164e40d6a6931e16fbdd9e972a814e9d157ce5260918d72 0x795477a22b361a49ee6ef164c8b7d6ee1836ca5fdd5498b5009605e3b5beb1963abef562464ebc578a71ef9f8aeeb6cd748419096715242 n122_19 s122_19 (by decide +kernel)
    clear s122_19
    have s122_17 : Nat.Prime n122_17 := Hex.ECPP.compact_sound n122_17 0x0 0x5a301020bcdd2bcf0fc5ead9f3d4c49c4221aed653d03d680c7c8fcce913329b96d3fdda99191d74ae4b0436c2917cbe744cb5895b86dd1b7507fbe 0x5b46a2e863e0fb0b2c18b7b2d2f9d28c152ecf31eac48d622f0892f5df0999ac021cc7a9d0056abeb772b73779c74376385084ef2067e852fb31d5b n122_18 s122_18 (by decide +kernel)
    clear s122_18
    have s122_16 : Nat.Prime n122_16 := Hex.ECPP.compact_sound n122_16 0x11debb64ca5e5257d6874f2227eaf3481839b39d06f78300d25b61587040ce3d5f132d02b82076f7fe930225bf1e37ca07426351c4b7f1d058f26e27af03 0x1190ceea0e1779f715192abe4db672c4e9f773885bd6edc11eeaa38c8da0a4dfa651c467804e493a12f9444332712509b3e3e1ac315b308277fe6811b061 0x2ba397aeadadfd97708e90b8f25c4ef4f014b56cc4552df8df10a451bebe4c566ab93c43481bdf52d7fa56b08c7d5c436281c5f86283d024fdae89145d7 n122_17 s122_17 (by decide +kernel)
    clear s122_17
    have s122_15 : Nat.Prime n122_15 := Hex.ECPP.compact_sound n122_15 0x51ade3e2358d4c7e078b30ac9fd8a0750434113ca324e2aa82bc4022d588d63a21638e467a20b531ace4c10f2618a18bb54b66524410526924cb8ba06588 0xd98ec6a54479683e351acd013d756aac6e2ea940a4a28077fbeba560c140446fd22d851dd1c4f4d0cf334a65ed1c966497e9a855f74234433dc1abd6523 0xf5ef22dd866782c909a20e5829949442c9455aeacbb76ecd7691cf9542f179fadebba26292bba4dd363ed6d608e8942cb910fdac77825177e9c3e68ab61 n122_16 s122_16 (by decide +kernel)
    clear s122_16
    have s122_14 : Nat.Prime n122_14 := Hex.ECPP.compact_sound n122_14 0x145b9b4ba65d5dc3ac62c453be39674520223be0ca8d589c393c69b4f17f81dcd95dac7c278ed33085573fd5aedf3df6903745e7219749f94acb4cb4bf9272c307 0xa9b99e974fe739a5f59785775f4637160cf7253e09e266bb026d9117e0bceb2787b2f153fc1dbe3d6095722ee975eb9ebca2652478008cdc322b0c0d9671ef595 0x1089582aa9b1cb32e5d8766c9f2627cbd1956b49e192a81d446a39394409f113a1544e5277f78165aae1c7125b16b44dcc86b69b53ac1fa7fadbf7d7855a0214a2 n122_15 s122_15 (by decide +kernel)
    clear s122_15
    have s122_13 : Nat.Prime n122_13 := Hex.ECPP.compact_sound n122_13 0x8004d547d1bf9dd413e58691967ddea5dd553089f455340b724a162c4ead0510b42e951a3edecd92a854ede962204239d52e8cdbb27c14187860d59a00e5eadbcb14929 0x73115c180f59448cee21cd4f1e0c0e7416d18c5faa944cef715e6d042314df7cd2ca5cebecf106e66fafd520a018f8b2283f849f4d1d068f69ee0ced31e05e256395091 0xa4bdeec98f961fdc20edb4577caa4c87006ab74e44bcd6e891293bb3c51cce8659f46ab4dcc0c131845f3de59fce798f5cc1aa7d08df603ac5769923e3e17abf6f22098 n122_14 s122_14 (by decide +kernel)
    clear s122_14
    have s122_12 : Nat.Prime n122_12 := Hex.ECPP.compact_sound n122_12 0x1 0x548a57ed1ebb6c9990b9652101d419ab9227348da7d25a130a846371a8e2371dfdc7790977a24b86b9aa32e58f75bda8c9b51d33c549c06e791e5513927d2e05660682e2269 0x1f37307683d8d8ca89d0ac424b057c5509674b2eb465357ed2b82ed91696ca5ffe8ad5ad846963f47a5a459d011c68139af753f490030ae98f5a9c9b98a14caac1d48aaab53c n122_13 s122_13 (by decide +kernel)
    clear s122_13
    have s122_11 : Nat.Prime n122_11 := Hex.ECPP.compact_sound n122_11 0x7f8d60f976c924b38b8a04e988f7ab7f442ff0f31327c1151c5111860155ffe39b7b845e4d657eb7a4747f5ed733e67599266773d7ecda4636ae1dbf7859148e86ba9f6d03007ce660ee5b5 0x4caf84b4ef690ae286448713f54481636b157e6e165e0fa85eece9d553670bafaf9441a0adc030fa557be4afef2dc1fa8b0714d011ea87e17ece184bced2d3bf0e39360fff72911eaec527f 0x4f0ee348cb33370c160bc4656d9a096530caf8c88e91522f969acb79bb1dadf8d2810f6acafceff4a2b240ac984cea4e92cd22cd928c685fbc48b14d686df7a4611223cc75a7136f4d9ee3e n122_12 s122_12 (by decide +kernel)
    clear s122_12
    have s122_10 : Nat.Prime n122_10 := Hex.ECPP.compact_sound n122_10 0xbf1b4cff258f261c0425614fb396912e798af3f0f9fc02f9531f7e0d155899c39f54e9d62d282efea2bfe5da72fc36e49f367d3bb2f9049d4c5784ccbfc3a56bae7fcd83bdb2e80965981700a0e4c4e 0xada7b649117250d0cf3a61dd771104c242fd06322ee1078c24ad5c42ff833b07db59d2832f952cf9302519218d733a4878036168c11b5e033a9c7c6578e03fc68892f0c8588b0bb5d6f03d101c7caa4 0xe147859c897a0e90e8fd58b9bc6bba8150867c8e8446caff93c210c94cd311109ed48bdb7309ca151254bf93dd1ed06fca86bde8088c1ed79378b4d302124b6a314a836c03271b918a0807c79c029ff n122_11 s122_11 (by decide +kernel)
    clear s122_11
    have s122_9 : Nat.Prime n122_9 := Hex.ECPP.compact_sound n122_9 0x218df994f20e91243ea596fcb4c29049d20d867ff765724e07637179686b89c1f1d46ffc97ffbbf161ef7c632c61aa4c6d6ccb25cee07e42e38fc1924df5fa7f27e2b59da50c7083b762c7c169f68f9de5384aba 0x1a7e82db8b99dd7f958bf28d4ba88bc7ed6df8b04c80e4bb0559be5cb06ad4d04aa5f595233b83ab97ba446a4455cf6247f415f5658ab210a18873c18544803e50eafb8dd4d3ae6b67f4aed45589192d349c5e0f 0x34a28f8e600bbde4b694691a20f3f06001ac67d24ba9900671fa4d332dd54f62099102d77ba18fa4826dc4e662ce145f9d91aa4fc212e788b6e650525d36f8dd18d5ab8119d16e862bafc72b6bcbe1c6ef15f8a n122_10 s122_10 (by decide +kernel)
    clear s122_10
    have s122_8 : Nat.Prime n122_8 := Hex.ECPP.compact_sound n122_8 0x0 0x9abe90236fb17424f5b20266be5115f77356ec8e88be3ac872c4677bf4bbac52e20da48ac6eff3460ce8a2a3ad011a9b8b1a7e4332ddf215c1360ab176e1e8e8df89fca12cc04460e5e5e001463879194da6d59136072f1ea713 0x39b4e6744c3a15469704d343dd9ac1b31a096880ba079bff9ef2df2d226abbacde20055cd360644213358a1ff6228d221f8918f8572e270cef9099c2d5d944ec233fa27ac76c461940e9684fdec3b3d9fcf28dad9b35ae7f8aac9 n122_9 s122_9 (by decide +kernel)
    clear s122_9
    have s122_7 : Nat.Prime n122_7 := Hex.ECPP.compact_sound n122_7 0x1fba0f3aa0d52c0298ef345aa4652841ae00bf635b0f07d7e3db26aa45b508c64d8a4e6d4cf79d28d9e82ae59acd398985362e9e737f80aff974fdaea4a50396305debb94c719487b14d3044ead7bea62f69baa7557a17ab24fd11d3916 0x684e7a14dcde251a5cb18eac756082dd55642d5d4c65dfba27370b585347e83077d974f80c995193949aa1c23dac9170292afc37d9bc66807f4deb9a89cb41feaeca28b0430a2ded42579e2f5e0c9ebc5bdb162f4127ba73b449452403d 0x15b0807f736a43aa087bb6336f2cc5aeaa9ae231bb166ccc3e8d4ce982fe65ed72305e0b5d8f751f8f2b537900159918f57d0d194f8df9fa9b84b09b9e93fe2636f9e7b49bd698d2ee8b768626963c2c2410756571239b85d6d54fddbd7 n122_8 s122_8 (by decide +kernel)
    clear s122_8
    have s122_6 : Nat.Prime n122_6 := Hex.ECPP.compact_sound n122_6 0x65a3aaa75e7e321a077cba8e73ff4793319ac9865f83b1a39da3e9e2024d33b7300d7aa0f3f24e5d0a0477178fd3ff3eecea5b44f4e435e61b6422446926b2424ec3c267984a8f90c72ccb9d20983a0f51cb83dc366457d25109bda86ec4bb787 0x296ee1967167b757365aab1a2f87301166b3f99a83e46d8b15526e97aa255b0ec93baabb00440b29ca92384efb76e856c1edfdee985de6ea58b913319b588507b9a8d74bd96fc6fa7af86138031941c8de82e78e5a635c49b8a2b9300cbfc98bc0 0x279a39eb3e1ce13c3271887373c151ac79a6f3bd8bebf13163240d22db0ab7c8ebc474136849b60f7cec8ad9216c7ab730f1c2e887337f1ad980845570baad848abc35d1e7259b4f3ce7bb14e18cbe184056428dea344f586970d4b58cd6c2c229 n122_7 s122_7 (by decide +kernel)
    clear s122_7
    have s122_5 : Nat.Prime n122_5 := Hex.ECPP.compact_sound n122_5 0xa4fa63f582a1dcb1732c5064770916dd070bb78c255164c571f3ff101cb4c745b75b42655f2d880d1f405fa0db266f0919ce700e135aab1b5c5c7797e287a08286deac6bbaa9edc4e5d4ce64b8333d747b115e7df9515ac2af28ada6793cdc8d4f157db9 0x9d5c5c7a85068e133d104d0851b3ce8d757b1ded889062ac5c81623e5c93fd4837b65ae59237e4984b2a952ad5ccd9d39b646afa3aac79159679c051d3d358a80cba1ec5b5b48624176011f9e0138c3291f5adda3d8f88221f26a6d5b2d233882050a271 0x2566bec70dce72055130d8c1d1ef59248796bef4cba41aaaa641362aa2b324fd69c8866d3a2463934ba537fb82d6889f3ea1a64f40fda74c2ef4ed74c45a0ed9f34e6e791d278075f4a98d8f4bb504020fbb0a84edeb050193d2dac4588f2fbcdad43db1 n122_6 s122_6 (by decide +kernel)
    clear s122_6
    have s122_4 : Nat.Prime n122_4 := Hex.ECPP.compact_sound n122_4 0x259a5db91af95cd88b4baf8e35235757f2e059ab191c024e54dee6f7dc3ef8feb8f98db8ef35293b858ecf49811f05a80b12d7b95c5728efd29ee0e688c6de54fece880be93c092dfc3e9d0c3558d7fd97e17de3d00405e8cc9b79ead52645b0d7c2b5e8019b4207b3 0x1e9b37a252f36e35e9b214ba0d8fedd06a4bec96e56619f0ff3917d8d1b4a60a462657b26a3d68754e460161eaae3117449a5187521b9da7dd9d90f1dd398dcb6d2ae8ef025457dccc887a5b271dafd40ada7470d71ae58d20c4771c68da062d58097948ae258019dc 0x1e6d58370a44d497513fd30ced90d60114fe8327d3922fbd162186e3a8edc80438e5b5a2ede9c0860a3991e4e3417b01282b01ce8b5c458c85e0c6718c7065e4c8becb97db6a8429f3d3a813d4ed781a7b8148583923b1d085781ac8368af1ae6d12c6c2d304ff2384 n122_5 s122_5 (by decide +kernel)
    clear s122_5
    have s122_3 : Nat.Prime n122_3 := Hex.ECPP.compact_sound n122_3 0x1c91c83522fe750a85d500e18b5f59dc520774207e93c7c0837b5a7b50d5d82d87899a2d01bde3d3b8f9007d589a11cc2c69d0e6547dc32fc91b8a482d25c602b671b8d59e3378bbc5449306dba6f956ddc32345c66b1d54b570e87f250d0ace0c94508a970c9fa93d6a8 0x187d61357108a0f3b5817c801423a52ac75744932826af2bf9a4bce8b499f4478bb6e7b11933b2819b55d1c321c607ce8b2d9bde4f51c39cae2a2f52f5d3517211b30fde683dfe16f2e1614efc5d1580e1a961a7a8c88443d2b4be56f8f51a449f1c03e9ac6010295531c 0x1bd967ef5e1e75d00bad880bd81d2db9d27623dbf3d74f9404b14739e69a0902c4e5bdca9695d28aa4a54f439bbb87452966775f5b251d14b44feb7bf72783b87ad9f484a58b41aa82142ef5f77707c75d4cbf86797905195628ebd4a03da42fbe9c8859a31c140182370 n122_4 s122_4 (by decide +kernel)
    clear s122_4
    have s122_2 : Nat.Prime n122_2 := Hex.ECPP.compact_sound n122_2 0x48329316b62cfb6b99ae302f015453905532771bb3b1d7a9b3e8f363ee3f4ec67631f3b49761e114e4b85daea0434cb692500335a040fc367ff55158b017e73e6196eb84a2a0d3bca1096df4bcd6c07a956c1f1a810e01e7981030f2250abae070a542641d954dc6c1d6a4f2be438 0x2926d6da218f09e2edcd425fb6aa02b8148cdecc1749d9990b405429cc1312b3f3412f61dba920d2d403e365a9951c68f7acc158cc4d7dbf3138638fc175d5d06478934a8a50df58de652036a937901e9d1326a2b62a8142f5566f2e4853c79d2a4ba4abea3f8c54ea31d1b7baca7 0x2ca1146f727d6a43f3571d60cce7ca54fab8ee9f43e3c11f7c27ccdd51969b04403805fb077651dd3064e33fb7ccb31c73bc0fd41d1ea6d38086c43a43d5eb32d1cf81c3a1f3e917819f805731b70305ba44396a72e517a26a3da8c543395828c00adef0aa8eca49eda5af5791b5f n122_3 s122_3 (by decide +kernel)
    clear s122_3
    have s122_1 : Nat.Prime n122_1 := Hex.ECPP.compact_sound n122_1 0x1483d46ea77856a3e7945a65db82c4c250b3cfccddab0ab9ba96f723ad6eae545fc441e54895c498b51f09f32f5c2cbf8f8931d88173b0a3a2443976e09c612bcc9527691234b5a1f5f56dcb9d01937950cf61b2af067f669c4ce41fceb697f048d42329967d3607a86f40f5ed5322cb 0x11f466a3b1921115f5c94967b1bfb1c4ac60aa2b1ac723bd801212b8854acfa1ed7fcb5e1af81545498b091d5dbb1792ff4dfb977c91313da2c3498fe4f94a6100f2667e7c3b946baa543b38547b7d5aad2aa0cb5cde6849f0067475951bca972c5edb1aec7eef0a51fad3a681e25f93 0xda8cfee2e9e549c7c6d9e82feb8e472e8a22df437abfea5e678d3d2edb6373a883f4b629b50cbcbc2bf8a87103638b15fc7416a0b0a1ad41304ed5138ec8543abe996e97049598e6439eaf23d1592389bc12eeff7d83d8f8d7f713abf2725da453ac30ada1cf67604152ac090ccc0bf n122_2 s122_2 (by decide +kernel)
    clear s122_2
    have s122_0 : Nat.Prime n122_0 := Hex.ECPP.compact_sound n122_0 0x65e19054e77843c34f4d8a1a8a597754fed6fbe8460e8ee2e4ce29b8993356797ee5f245944a7b4d2199b3c4c439e2a9e3f9c89e95eeb7c5eda0e43a767612ce964faa4bc32454dbc7b80d30370d423ca1243d798bd12e2e8ce1656aa20f1ab22c93e2343220077be9e1bf37094b5a82288 0xa153ad24d546b989e3d8c465821900757749cada6a04487ad3a13876968d680f36db6c5b114fe2792f99b8309322657240bfbed8b9ec81c41ab98577eebe8c0c88cc2a139ef1f2aeac79dd19e760e2c809675ec1e5aa358d281e6f364f4301676810ce4cd847ac761e9e4f6222cca2ec8c1 0x114cff9cec44f5597f71e9b0ccd2c210bb677c6d08b12c78696b45c365c0a514787fe8efcd347b1e0de70a42408d4d16b5f57bdf868375e9b6d9bff5da44e048b54a514759ee988b1bd5b6119eee5db88cca47b89ccad5873495aa6fdafb0f8427f04a0b0d310e543c434edc6e1e169ec133 n122_1 s122_1 (by decide +kernel)
    clear s122_1
    exact PfA38771.pock_of 86918222730125098774109707933209382552508497504654583965221264512536364703125897440457043040170990603007227011170923578870180330587546783480536717018013204514031746469314757425580937688204042173754549231857891854528445151903069648148506797458990195509212614389851726979613485372027 35537726 2 934 [(n122_0,1)] ⟨s122_0,trivial⟩ (by decide +kernel)
  have c123 : Nat.Prime 58843636788294691870072272270782751988048252810651153344454796074987118904016232567189418138195760638235892686562715262895112083807769172416323357421194939455999492359726090777118294814914136551631829829967792785515757367838378151796539101879736362359736939941929619165198307594196511 := by
    have s123_37 : Nat.Prime n123_37 := Hex.ECPP.compact_sound n123_37 0xb79761d88ea847183060c23f35903478e 0xbed1815face40fbf7154a905023d6dad5 0x5594349bac58441944648a6678b3426a7 0xfa6b770bb5d2ad1c78ff5e72f491 pc5079116657174931269566412090438801 (by decide +kernel)
    have s123_36 : Nat.Prime n123_36 := Hex.ECPP.compact_sound n123_36 0x0 0x3b5f49a42e4aa47a974ea0439f80a87a457222 0x52e1229b3c0177f87e8dbe64a482ff9c0e891d n123_37 s123_37 (by decide +kernel)
    clear s123_37
    have s123_35 : Nat.Prime n123_35 := Hex.ECPP.compact_sound n123_35 0x0 0x941bc0d7538a7951a823ba3cf9b0cfea20715b061f22f 0x59419f13cf530b3a4f931a34ea080868aec35db97be12b n123_36 s123_36 (by decide +kernel)
    clear s123_36
    have s123_34 : Nat.Prime n123_34 := Hex.ECPP.compact_sound n123_34 0x0 0x19873c820e4897b8a3cee637a88744a1f625061214093f05de43a8ee1 0xd36d2d833ec14ea4e744a62b480f166d900d10d7adece801bc2f592b1 n123_35 s123_35 (by decide +kernel)
    clear s123_35
    have s123_33 : Nat.Prime n123_33 := Hex.ECPP.compact_sound n123_33 0x0 0x3e2d727ed2b914e808426f47bb76f8bb17cfc038aa7a5927191f1a70734cea5e4 0x8d436562900baea37f63f0c1b0db1eba39b0fe7a0b186459e7efbed2ab1d70c25f n123_34 s123_34 (by decide +kernel)
    clear s123_34
    have s123_32 : Nat.Prime n123_32 := Hex.ECPP.compact_sound n123_32 0x629be976b7e9590494400061a9e0681062b0cbb03bb3f61f0a4ba77703420243f26 0xb412cab92600ddfd1a5f8689bcde754f5518e66422a16e8bdd83d8ef30516ac5e42 0x56a4c6bf0e9efdc7f3d78a0826393ddcc1f70c188a4c44158d4628e008e3cad854e n123_33 s123_33 (by decide +kernel)
    clear s123_33
    have s123_31 : Nat.Prime n123_31 := Hex.ECPP.compact_sound n123_31 0x0 0x187de857d7b4f454bf0910c2e8625dd9a38db37e01122cd607c3be6245187d633eec736b8ece 0x191ee1d23f7aaa0ef280f74b2d300e108882f9a2dd04634e845110d63abb801df0f57ac0d9146 n123_32 s123_32 (by decide +kernel)
    clear s123_32
    have s123_30 : Nat.Prime n123_30 := Hex.ECPP.compact_sound n123_30 0x228edafd6313693de0234e91081adc12d8aa8bf29bb627be2046f1ca9f7d81452e5ce9715023e38fa 0xc9d3ae54544eecaa7763df5ce94fe592633f74e16549d936e16bbb1fdfd07fa7f589888ed6ce9d024 0x893d5dfd50b4312c118a99f0b92be68aa3de89d129548305eace8010aa9e073838c48c55f3bd81ef3 n123_31 s123_31 (by decide +kernel)
    clear s123_31
    have s123_29 : Nat.Prime n123_29 := Hex.ECPP.compact_sound n123_29 0x0 0x406a2176034f903a7aea3f4376b62e77769dae0e66af0a8e5fc68e18c3823f3a04473097771fdbe1f300 0xcd77f2f4efb9bbdaa778ad59ae5202203877b73d1ab862bb6dbbc731f979b8f56e447a3406d863aab03 n123_30 s123_30 (by decide +kernel)
    clear s123_30
    have s123_28 : Nat.Prime n123_28 := Hex.ECPP.compact_sound n123_28 0x0 0x3af149383376f6a1ecc5450be12c77cf21f1d0cb59d8fea1f645b8ba4417776bdee238a89dd27559b7bb40622a2 0x87156565f4f3afb59143ac2fb04292e59d27b2011c45755d34d7639ec5d6fe1ed07b61b343657610b56fcfb3bc4 n123_29 s123_29 (by decide +kernel)
    clear s123_29
    have s123_27 : Nat.Prime n123_27 := Hex.ECPP.compact_sound n123_27 0x0 0x3984991e82796a6bdbefa348a7530207d1bf201166ac3b27ea45fbe3e86b138159845df8b821ee7e6942ccff411dc13abc56d37d 0x8893d127c108f31794d8fd2d60dad06deb890ca0a2c7bfc84a2ca393ac6ef6cfedd1bbe9e7c19d92087172dbf3018f9a16b1621c n123_28 s123_28 (by decide +kernel)
    clear s123_28
    have s123_26 : Nat.Prime n123_26 := Hex.ECPP.compact_sound n123_26 0x0 0x2ce7466cb15e7830a6810ac7c64a3cec5af3993fa2015257f0ffc9b6d06df8c780c954d818d96c655620d108cb9984e957bbd2d0153 0x1bb2cdc557ccb55ef98f4fda3abb3d7d2f883205bf43a703cfcde1982408ec8f574342774e2883bd648427867ba2343abf689b95b4a n123_27 s123_27 (by decide +kernel)
    clear s123_27
    have s123_25 : Nat.Prime n123_25 := Hex.ECPP.compact_sound n123_25 0x0 0xeba3eae8f01fb594f72445c49f39a7ec6c6aa32a091c8ef9396c1027d634a064818e31855457891dcaa011dd46af1deb6e703eee3ac4801c 0x3c3228ecdf2ed1db7543ce3e5339d2d3b2aa444afb7016dc192b5d504a49b81a5d81ef4219383affcd0dfbdd682eb65dffa647e29c3863cc n123_26 s123_26 (by decide +kernel)
    clear s123_26
    have s123_24 : Nat.Prime n123_24 := Hex.ECPP.compact_sound n123_24 0x4ffb83571736b824c1cf6d785419dad613141b369cc4482756583da6f55bdbcb2541bb3a612d28afb860afd49491be4d6d20fbccb54a744ba46 0x3ac0fe8a9af30fa5750f01c54019ffdb73e95cd3f68a3a084c04cbade6328eb3372733907295281b75ce79c24f7198eb8d8a36e20b9f34215d5 0x2f402f894335968af64c8d8edcf21fd956d0e3ccac6f708cf546f630723b1c98a97b2a1a10f1163acba6eeb5e0a9098bb58d54bee6151d83ce3 n123_25 s123_25 (by decide +kernel)
    clear s123_25
    have s123_23 : Nat.Prime n123_23 := Hex.ECPP.compact_sound n123_23 0x1 0x51a6e4831d7917bfb1d4a3cd1443b757f23a965b24fb6378c9dc34198c92edc138a17104290359a43d319f1a89e350fe079bda79b5e1067da197dc 0xf8a856d95fd6f73b14944c1a2bc31509d8697b3540e1afa9d114da05255c043eb8544149fdd98a247a65e97a0373d4fe1f6375d4fcdaf344688e49 n123_24 s123_24 (by decide +kernel)
    clear s123_24
    have s123_22 : Nat.Prime n123_22 := Hex.ECPP.compact_sound n123_22 0x12373fdea0178a391def147a6d2a91bf1aae7222eea55c41c80337f56ba0a8d100ff40fceb407ee49010bb1ff44e7edd0b46a2a8a61b1ec9ea39003f63 0x12280c54abd54e4ff88d0ca0c3c90058453c5a31854a8228edd5bb70bdc1c7b53bdd3c2787e6b76aac428aa66fc707c60ea7cfd19c5227e98ed3894200 0x4365836ece660ba0382bdb5a770f5ee98202c9700188ad5a8dfea1884b7b6df7e4b3259c23f352286a85757e98b3f272cd5f29faef8040a72ed27cae5 n123_23 s123_23 (by decide +kernel)
    clear s123_23
    have s123_21 : Nat.Prime n123_21 := Hex.ECPP.compact_sound n123_21 0x74c8b422f698d787e69055810b2b132311cfbee00a646630460c9a65efe756f2fc2a31d7b30221374e6ada99b287e8813d033f4f6765bbf2d5b9d6df4 0x205f979a10ec671cd13bbeedb9af73e64f56042b9738bc0e1fcb9b4b7e7237b9a8a3783ae33b8ce1ed24d042e68a0f72c1cf103d028a521d6f2b01937d 0x7c7a25546f461ebd4b2fd72820fa38dd78ce2bce73913b0a88d28c65c8287732f9790a2d55de65e185f74f922f54293771235aa65ff285a212e9534c6 n123_22 s123_22 (by decide +kernel)
    clear s123_22
    have s123_20 : Nat.Prime n123_20 := Hex.ECPP.compact_sound n123_20 0x34eb9ea9c94b05d21d360299df46898d646bbd7c0d9d5fe66cd45d0c9ff240d19e9e8a300fa143642795a052cb3a7084dbc2c91cc5bb2f21d3fa9b01756708d70d 0x18012643a20c16446b2cb1ba3d8970a2cc4027aeaa95bcc161c7315649a212cef94b5b4a2243447168958cd00b7ef8753761488cb2d5c9efb1c21f1cdacaf410bb 0x2879033eda3d63e18b8425512304876c01155266c1af3748ae35aba3e2c78eaa154b22b034fbea38e7b738635ec97bc418fcdee9f8e7391798a35f31a03c7b55dd n123_21 s123_21 (by decide +kernel)
    clear s123_21
    have s123_19 : Nat.Prime n123_19 := Hex.ECPP.compact_sound n123_19 0x7c26cdea86b7e6122ed326eb0435689f6bb40127cca2150c055bc656b9ff824c206fa02de38f707a0c6f658017897b24fee8c1f8d10d580804ab6b9c455340a34de91 0xf9849e36319b4bac2f1d9f285cfcc25d67dbfd48ee69069625c116baaaa67b848767d5d2fa17e5b39861e537c9e639390476adfdd98844a766e626be5be706db83af 0x2bbf5ee6e17821f1f3465113bfd39121dab6334267350d9262811a3efc191200e4d34b893462fc412cea00d39ebd8e214fec3aff8630b3046c3e9572fc28801621040 n123_20 s123_20 (by decide +kernel)
    clear s123_20
    have s123_18 : Nat.Prime n123_18 := Hex.ECPP.compact_sound n123_18 0x0 0x1c613d416d0be593981d96370a4296223cfc36a9c3b5b3dc9876ea8c34601613436b467e353bf82ca9d28ddff07989ff09d3ef34bd3c9ee47230b2a2536779c7009b193d 0x54d060d12a67417024b9b97d4d084fcb46bcc493f06abc3c61d771c7a7569e56a0cfccfd6b269d7054a31f05070483a6592b4172325194e4627a5394b0c5e95fca12887d n123_19 s123_19 (by decide +kernel)
    clear s123_19
    have s123_17 : Nat.Prime n123_17 := Hex.ECPP.compact_sound n123_17 0x3b515b5d8d54be3bd837c2092935f1ebfdd634239333b2fd4a1443c50429f832a93e60688a9859760ad3c06a6467c51e1694738c51842ee26e09a58134b575bc98e83cb789 0xeb00cdb55663941a688660bafee4fad2ba2d9eca5e7e7610a646a6eeb11009b3d279894409bb5aff52a1016427fc78a15d7a6dfa631458fc5961e8f9627cf6ff87bfd07a3 0x2dd43113bb631530dade423781a557d849d35b15b1fac2d4b354474c1c0539dc65e1fcb171bd97a9f029bf636abce1161065814dcd45f1e6250183be3bc48436a66a400c8c n123_18 s123_18 (by decide +kernel)
    clear s123_18
    have s123_16 : Nat.Prime n123_16 := Hex.ECPP.compact_sound n123_16 0x9d5e18dcb2e9788d383e072b4b0ebbab18a28e41a2492ede6a0003ce17f9ae807a31456c09ad84bdb20ce7d8b1ab686a996eb7fda58a5124b7ea074ef4a299746d2301405c97b 0x40029e7c5a504a5e7386729166f96271882aad25dc99a89e898f9e73875a297e2a8c19b525c84dacae6bf5aab008a4ad440ba22af557fa960807d308d681f5ea507ea873ca7f7 0x7764877a2254c60253adbf945caf80554d6c0981bf5d49e159739027ad70858d1ade12b0678fdfd24ae8d96fb70429ed8dbd56146d71ecbb13368872505a318f73d75cdb084b8 n123_17 s123_17 (by decide +kernel)
    clear s123_17
    have s123_15 : Nat.Prime n123_15 := Hex.ECPP.compact_sound n123_15 0x91525d1c1711b3fc87060da19ac8e5d8cbf6f29f26f0c681e7196263249640b18f79cdb1ab2440258431186c7d3e335fb01dd51dcf4aef7de834727595f901f32a7394a3765d2246 0x1239420b57c1ec3fce9cf8e689582e738c96a58f50549c4a83d02a6ec7b63e9966356355f385dec6a79860da016527e2a02a8f0ce7be33156dbb972b54140d75ba60ac0b399d29953 0x22cfa5da32e0fd2ffd87e4f663ab33f18d05742e1702804ff7684c39c0212b6c78053d216f0b2816cfb471d92750c9f44efab423ef4855b098bd5e44d5a701bbb78dc7a516a6f063c n123_16 s123_16 (by decide +kernel)
    clear s123_16
    have s123_14 : Nat.Prime n123_14 := Hex.ECPP.compact_sound n123_14 0xb1b023b4dbeebfbd2f5848e3be0fcb34c386d62f07d474d1b3e23dc510b1b305a05acaf4941d33527b81e622e4ff425affd1f83ba21f4478e3fd36e091445bc9899ff2938db8ebea7e4854 0xe59bfd494c36937cef5f295ac754931ca85efe63315ea363d948b78aadbbb1615603943415fc708a93540016a799f29b78f441b8152ddb4ef9fae10d469576e8ca1c5dcbe231836d86d801 0x1d95b34e9f3b93782a3a1711d87b0e5fb562e7330101efa19d778105557f409702c93e1e0f680be6aae057837c7f053aa7946be00122cc4334769c0a5094877c4db88cf37b492ea8bb08ed n123_15 s123_15 (by decide +kernel)
    clear s123_15
    have s123_13 : Nat.Prime n123_13 := Hex.ECPP.compact_sound n123_13 0x0 0x603c46240618d68f70945dc7448379b5764fabd0a808424738d33efbf3119726f6493d4beba713e8808c4b9914e86848575853ce61343dc69e7e4ebcd6551f5d65c2eb640b92fd9682cc8524777002193 0x16b93c352a83aabf40845e55f6ba1ce1efa34d7cbfd2ba07a1c155edef426b2acb12504453b9f44577773be27ea250d58d006151c9e99d97d072bc2d783a59a03f2a44e2c7a33356c319ca01518bf3c86e n123_14 s123_14 (by decide +kernel)
    clear s123_14
    have s123_12 : Nat.Prime n123_12 := Hex.ECPP.compact_sound n123_12 0x0 0x13bbf6441ed855b33e8fee42d06afe7895b5f1fea3e5d09a099c320ae2f335f29cab2f6a6ace8cd763305bcdde36e67708bd17bc844d5c93847b6d5dd33bd97d3042630334c5c4fbf64b7717d78fb24d136c 0x3d3a8d5f1d2ea8f99d9a1affe1b048fa46e9747c19012c6dbb33316d17cfa4118aacb43eac47f0a4cd3ab25ec8ef333960c6c6e1f5c576fdeed827018f753600b5bd9502982c215986cd6ef62c698d5e4f7 n123_13 s123_13 (by decide +kernel)
    clear s123_13
    have s123_11 : Nat.Prime n123_11 := Hex.ECPP.compact_sound n123_11 0x3b0da4728c68260df42b027d842c08ace0810d7bfe3823c1bc932ed5d095b631d83bf27678de364e5ff5184cba7d58a3ef53f56e684854f06497e9ed9800fd320da8cac2f42b71258e45abfb70f9dc4a87cee1bdeefe49f 0x9aff89325e0ec06be0394c8cc103bb9b17fa14edbdc33551afe2a26d200b5b6d5d3e3877110cbd89660144488862a8e397099ed8e78661a77485eb67f4ee03d6e24b1e6720cc08756a4ac52343b00435d8620ec282ab1d6 0x1cbdf94ac98cfd87be3a0aacce620e42f33fe2cd7a0939eb3f8c45d5c6b96e387e95e29bb710d4251e554bfdfec5f252ce266fa88de70a60ab83891734827eac2aec9aa49e0f696c4a47bfda318c7fb5887f66e83c6e8d2 n123_12 s123_12 (by decide +kernel)
    clear s123_12
    have s123_10 : Nat.Prime n123_10 := Hex.ECPP.compact_sound n123_10 0x130f810e79e2395d908f0df9b1499ac30aa1cfa534b5ac50bf60e5a33962599f5652352265ee22dee2c75b7737e5815cd886b26f595c83deb058f3c8de613c1b70ac07b918c4ab13164e8d80fba54464559acae215dcb96a846f14 0x10868638cd2e5b5b710141fd0dc9d659d6fa398aa735aa30d3faffc3f608e356a9c34d909aed27f4cd49bfa7879889669f6b274274c66b67ae09cef1f798bd57893fc03327b083f823d38a86cddcf9557335c3550b24578a164c36 0xdb481f76de42c5ffd9c2eb253c738cbd8bce41cd505548e105c96a5e04d1ec8f63496fbb0d4b700103c9f3a1453b691115e7361cc009a84b3a9fc83f9c185bd15f3f004e26ebec970da305ecd2ac3faf3985bb192557dcfd30b4d n123_11 s123_11 (by decide +kernel)
    clear s123_11
    have s123_9 : Nat.Prime n123_9 := Hex.ECPP.compact_sound n123_9 0x3d0f8bbcf928b449688b2813253967062173c7a19e66ab8e449f89ad6a16ac99cde1f413c39c22b7dd74d6b8df34335b15618d34dca6b890374c00abf539bf832b833b7415382cb8f7acc4eedbc20596bed0e3b1fac15f7e15769b8 0x71e969fb2597788fb02798935baa31b094fb28c064373f5bbd984cda1a41a276f0c747cc0682b23b2bc9015e57571f310d44c12c36b25738128735c880c92ca69614e3ad301d6563a53da2d6f8f25b9b88d38de7cc0e3c4db7c19d1 0x75be972f85fe65352477f97efa02a27809343f2be762a6a9b7ca11de28d5cf4cd2bb78bdcecd4f04a89f6240e17f85d5414232b94ef633276c4877105e4536035ec9ed074505cfbe40f297a5a479e1dc29e9a606e7ca4d545a0db69 n123_10 s123_10 (by decide +kernel)
    clear s123_10
    have s123_8 : Nat.Prime n123_8 := Hex.ECPP.compact_sound n123_8 0x1 0x166e9052ab7c2d1652f01cb9581d290d046c0efd3294ba04670045a1d0e42774198fe501be7fca12dcf5d7824ee7ba6ce70cb03d9dc543fdd2765f46524ac9c7893d79fa6438d7da9f8c02bb226b1073b728703a3852d990084e4914 0xbae9c1ad6b652dd5144f529acaf14c1272cf1d5eaf518465604ccde5f10ee869066e2688d2e8cf33200160a14039851bd699b7ead129f7102dd2fcf08137b5fd53a852748645f9ad8137fcbf8baf58c2a18b0f03a6f3ae70142562f n123_9 s123_9 (by decide +kernel)
    clear s123_9
    have s123_7 : Nat.Prime n123_7 := Hex.ECPP.compact_sound n123_7 0x0 0x66a49f63eff3edfc741d1b164055cafddecb90eb2f7b0211331d0684c24e5b04826c07b784a825dac0c7cd17343a30d8626f0da6257ea8c0bb0bfc7c11695a405768901818df4cc395d0bd0cb0650d6aca1dd3af7f780f1eb97f8dc164bba6fea63 0x4980b732e556252c0d3c64dd8aef77121b795ac8f5fcf499fc723e0b941a4f21166c4b3ee36ee9aa1b8b830d27adf59062cdce5c5f2ce89905d00249e6eea597f9c9c44a828276094aa112b6b556c2c61d01636028c5ed91fcc39e01b5fc9277b73 n123_8 s123_8 (by decide +kernel)
    clear s123_8
    have s123_6 : Nat.Prime n123_6 := Hex.ECPP.compact_sound n123_6 0x102f170311d32ceec7591f47ca71f9d6b05b55368174863f4ce3c08c6353e653a9cf08119a2c91adffa6aad8add0223943c5beabbc41ae27b97e2b71be4fd7975f909c1dfa2b9643e106dc1a753a15795baf44268cfd4589629fba0c0bc7b9beaf3d6e1145ac 0x207faef149bb9cb83e22b1624358ddd33b74e75080e30fbd15cbd478ba263a91e866cecab620cf504b2dc444048e05a1eef664a7841f8615aa23d3b0c72c47d1ff5834c6a429275a20c7e454a1eff2913cdf4ab7765a08bf38064950d53e47e758c7c1c7ae5e8 0xe07e9ed382f8a48943a815f9c2d49a541048fc113436d5ef7883dbb453a6dcc2dd4b1f60e28d544c93b0fb572f830188f177bb2e247ce236f1858b9af2c4fb7f79832c8ecefcc6b73ac19f6472f7810195521c9463b7b2ae3094503abab45ee390f44c6aad9f n123_7 s123_7 (by decide +kernel)
    clear s123_7
    have s123_5 : Nat.Prime n123_5 := Hex.ECPP.compact_sound n123_5 0x1ae429302a13756db22d6896744eeef3f0ee22d3b195c2a78efab3f8dbb36d25c2f084ada17fb5af578c8f8590511944f46b61a20d2bb7c949ec54156abaa6769239f6b2c3a106056b9df0487c92fdefde285bb0684380ebb0a28f1cd78f927bd3ab68a136d2e9f3e781 0xf55d437eea1758621b246e3130bd7b513ddd7cbf43afd181c02c03cba65d3a3e356cda0378e67e6cb0dc1daffa7a528897027e544f2e72c81cc66f09e14270cf2a387cd8883b9edd8b1c0c4a2a2338732bfd4f078a37a1be6dcbc3ef0305aae7e7e9e93d6490be34a4c 0x3f7c2314664b2f36180108224ac9989cbf1e5a340f1fea4777a64f3de41f0dfe0798e010c822e60ccb2f5dfdb12232c459e7816c82943529036dd315d6210d9e53638a10dc03039b0e7cb22c4f9ff800c7eb3d682e4cd0877e993d701ac5868521a11b4402765273df3 n123_6 s123_6 (by decide +kernel)
    clear s123_6
    have s123_4 : Nat.Prime n123_4 := Hex.ECPP.compact_sound n123_4 0x144306775750e474b3482b1f492b5831dec92c840043ed698c2e97b1d5c4174ae1c859b450df7db7bcb6c3c5ffcc9096abd646ca257b8c27579476a38bc55d65430963a1ad573a402c470f641ab56d77c5c4baa2313539ce2976eeadf4e86ef6dcb22cf96868d5a2c51df559 0x186801fd9ec7c179e39c89da25df13a3785a90318cedfb2f91ae55ada778f56798249dca36e260d52f368c43b7f6d11123fa8a23f974aba47ce7b656e59ea05c67c1907b600f7d4b45c0480a3cc90cc025e7c4a30e2b032d42e271088f5e514f341cbf22f1418941909247c9 0x1dd39a62b2559190ebf4f4b2c16507ca202ecef668b65442a0c3c7371a219f01c4e71927c7c218a58b2e5b1ed90db6f081dd47662d0cdcd457dc1cd4c4e88baffef0168714f803464b44190cafdf2a365bba38cbcdd44eba5eb094bf2908d361702642c00f7736fb479a5834 n123_5 s123_5 (by decide +kernel)
    clear s123_5
    have s123_3 : Nat.Prime n123_3 := Hex.ECPP.compact_sound n123_3 0x344975932eda27c9b430b601995eb4fea4fe8e5a298c7adf098a275a36fa1e29508c5e611c8ae6fa81575263a0bb6576e8501158c92761eb6ef9bc6a911f770b0ca4ad856f9e102d9b76147cf5acba0e19b143cb3ef007cf89c39b29219f3f1a217fa3d8a173c42e4b2ea493f78ba 0x8770ec353fa85645b6730c1bb0514e3867f7d50ed1903889cdb8c58f24c5e81b176b1c4ffdcd958ed8207ef6cfd72f8869294f1a32c043c15907bfb75a59c8189a4845fcf41843eb678f3f0f0d9a499379a2cb279198f3de307ee4f95f9a918989834a2c12e56ceacb470e03e7989 0x6560ca5bd4fb3448f73a06bae0544db6ce72ba8cc0f97049fe10586dff6c7e4e83dd7c9c875fe8518aa66b4cd87461fada31c4e86eb685977a4a71496df792d5be7995cadcf0e6f9f40879ac999369dee8ff7462fc1f70e44e043ae2350a18a78063c44c039fd7affac5c8c72073d n123_4 s123_4 (by decide +kernel)
    clear s123_4
    have s123_2 : Nat.Prime n123_2 := Hex.ECPP.compact_sound n123_2 0x814e447b7f3a6fe5eb441e7fbf3ce52fb966fffe11f337294b01bc941a1541a57dd9f17209751d1c75912c632c8adda92b535549d5750b1e54bd44b1351e2acfba576440c7e6310cefd5ff87074c600a748ba5c91b70da1d35836eef2bca753111274dc5d9a7ba4e535471ff5e9413 0x8c6f4db3320e05796beec3150ac31fe04d09c2d45f811d426d32ba84f79330ed3f273a132c91acc3bbed461506ff0114a48e74510e7501f26416a27908df7d764d6c18e64a383ce3d2614dc43c4c496d14d3db7b5155db35c6e6ef7893cac4fcf0fb4739ca7ee251c197fd5623abee 0x9ef1ebb050c0ad526ae9dc036b10043409560a3e245e6576f4c12d047d19fac98184380a49a4120bd02999fa4bd72e4036fefe3d4a32235ffcfc677e4e33c110c30398ddcfa9c3154c9c4893ece4ecb99498e26b77b007d2c4497d5b0297e55d4b94a9a5c0f589e487ec125aea1977 n123_3 s123_3 (by decide +kernel)
    clear s123_3
    have s123_1 : Nat.Prime n123_1 := Hex.ECPP.compact_sound n123_1 0x2a12c7c9fbf5a3791b08dcae9c51a40f84c046de58be3cd5a405d5d85d9eddd4e530df1f19d105fae29c4b716db33e858f8db57634f6ef6f5766337962091d26d84e62c91d204b237b6a39732d2439d19a536ce0fc9737aefe643b5cd96dbc215f27b2e8810a8775162bb922eb3097b9d6994e9 0x23d0cd76c19df4aa09396ae75f5a1ac54b97767270143c659798a6149d48839620128160526b3455b3c4e2700c013fec810d4d29065ca2bc5cc6c196b545d9fcd6437a9c4c701610ac678be71cb970db256bae934b375359226fd84162328573fbc05bedcd0b3d7c6e066772dcdc6b768ab64c7 0xe5717f6bd60caed6d543c970e2c9eeaa106e7dc9ee0849ab95f3bcd16de0e89a9b5ed44b16951c34e608d2c25e00584bfe37fda361edab233da9a34065224a7789471679dc0f03851192cb29af341ba566d7ab4287e269ea977c17f4e5c746e2574651cde852c95cf9780d33275caba20db542 n123_2 s123_2 (by decide +kernel)
    clear s123_2
    have s123_0 : Nat.Prime n123_0 := Hex.ECPP.compact_sound n123_0 0xe028d190ad7f726147000b3988f031d681f5e52bdfcfbf0370464572197b858088594498f6712da081cc3f4b50d27b63085fb6c17bc38c3f2223791550edc474245cc3b42072015939b868411aa159c2c8b61350d5b25cd9ac0043843e93871196699178d69245586d437856916ebf9ca72b385 0x1e5c5694d833728412f1d8c7bcabe1c3c1020b721c546c530bab15ddcd9447e2775a0f3d91988e3a0e893bdc1e39e1e480a03b3e9b4bf3e0e01a829233af06b39c0044f168815ba772621f111372345526c3f361f72cb0dbc883118c5ac6f7d0a991364ff6e50efde1eb25d805a967a6ff10149f 0x1c8a7c925426731a602e130be87dad98081ba9cf76c980df6fb6c9b8492e8abf2b8ae8125b2e260012226cefc50cd7f9d5cc56565a4f5b23fd15fb7c72d39fbd0f3b6be3515e06c6643e8fc53b1c86bb0d69c3f2415364c300d33218c3fbe95c6cc569fc4db368e3d7d3bf81a4baef8d4a44a618 n123_1 s123_1 (by decide +kernel)
    clear s123_1
    exact PfA38771.pock_of 58843636788294691870072272270782751988048252810651153344454796074987118904016232567189418138195760638235892686562715262895112083807769172416323357421194939455999492359726090777118294814914136551631829829967792785515757367838378151796539101879736362359736939941929619165198307594196511 153730 2 943 [(n123_0,1)] ⟨s123_0,trivial⟩ (by decide +kernel)
  have c124 : Nat.Prime 40190203926405274547259361960944619607836956669674737734262625719216202211443086843390372588387704515915114704922334524557361553240706344760348853118676143648447653281692920000771795358586355264764539773868002472507262282233612277677036206583859935491700329980337929889830444075403858299 := by
    have s124_31 : Nat.Prime n124_31 := Hex.ECPP.compact_sound n124_31 0x0 0x282e0e44a8078f075b00efd625118eae000e6fabcb 0xe1d1dc633046e97efa06ef2bd829924413274c721 0x6a67b7d9eb0e9c7485f4d5b6d114ab pc552487121390021659112218518413710507 (by decide +kernel)
    have s124_30 : Nat.Prime n124_30 := Hex.ECPP.compact_sound n124_30 0x0 0x19975eb7a209a3f82ddd6b033a9a110b6b99d6e021a 0x229a72dd0ef86bb072ce906877b69929dc4f73f1c8d n124_31 s124_31 (by decide +kernel)
    clear s124_31
    have s124_29 : Nat.Prime n124_29 := Hex.ECPP.compact_sound n124_29 0x95a5e49e069f83394b5d900746b625c61174c1757491e584927 0x2be8911b4d89012b0bd24e0b48eecc38e67b0e29f2bda813d1fc 0x1c348f24b6c51c9436d81435a5842a9ac4b494fcb78a38e1babe n124_30 s124_30 (by decide +kernel)
    clear s124_30
    have s124_28 : Nat.Prime n124_28 := Hex.ECPP.compact_sound n124_28 0x0 0x24b02450abacd9d32852a35b3d1544da69856c343bb234fbc5c387e1747 0xbb7e9250638cdbae8657a5c59467319dafb00282e5a858a1900b5b9e895 n124_29 s124_29 (by decide +kernel)
    clear s124_29
    have s124_27 : Nat.Prime n124_27 := Hex.ECPP.compact_sound n124_27 0x0 0x1456c31582eb71d87b0edc75af138291f4ed0ba3aea79fd748d5614b8fefb838a1f59c0d23 0x14c830edcbce376f14b5da60ceee35ead6fd366208f49f0442d5aa57c6378f286e614c8560 n124_28 s124_28 (by decide +kernel)
    clear s124_28
    have s124_26 : Nat.Prime n124_26 := Hex.ECPP.compact_sound n124_26 0x0 0x39a398d7fe14ccca5c2d745b35424b54f985cd823df8666693cd2634a31f104b17b680d8f17c1ae 0x34fd895532a6d39ca08406c9f7372354dafce5cf1aeb0a00d6a2a423cfc037373ffa37dd49d9f1c n124_27 s124_27 (by decide +kernel)
    clear s124_27
    have s124_25 : Nat.Prime n124_25 := Hex.ECPP.compact_sound n124_25 0x0 0x3060dc14fbefddd36eb1e813b2ed7df1b7866bb1e3832befc9741adadde71739f039d5465c8b81bf814f 0x53fc4e30fb08361bf23f94487213ccd1db842dd6e0f9fba0b752b36ac2435d5c08a4c415da72584cbdfb n124_26 s124_26 (by decide +kernel)
    clear s124_26
    have s124_24 : Nat.Prime n124_24 := Hex.ECPP.compact_sound n124_24 0x0 0xd2ad10119008dd52f753b3a1cc75e2c4f42e5587552cb9c850f98911abc78c95b77fdebff7bec589db2ef3f 0x479eace3e4177f568ab3813f770473128cbecb37b513df4f724c46c2c9433cd8a4e613bd3a5d81d4c642798 n124_25 s124_25 (by decide +kernel)
    clear s124_25
    have s124_23 : Nat.Prime n124_23 := Hex.ECPP.compact_sound n124_23 0x2c6386ca70f61513e5dbd0b4e3c042a395bc036fe481537d04e1c260068f0acd7ca4f8b5ec21c6ba3e251bdc4961 0x392867aad74d7c6a2f9ac16639f1b678d3951cd1fa37fb7a168752361b0987d80a6d4f45fdae3e079e5a841b1c6c 0x5f80e3f70044b45e491d7d486f0b470118c5fe164eb5823f80c85588aeb4f006e23e3be992184f3990ceb9998d2 n124_24 s124_24 (by decide +kernel)
    clear s124_24
    have s124_22 : Nat.Prime n124_22 := Hex.ECPP.compact_sound n124_22 0x19f145055b74422aba4630c147fb3f130de3f6357689cd3ea6977d7effe4bb5636763b3f568962a1d0df66155762c3f1 0x133c23edc64b7e131ac2c66260fbd959c7b240e067a05986f3650113e8bdbe2001586fc8e94fccc2b724040260a840cc 0x19b562a5f383c134ba5ba4e9ce97a5c478b6a9db4565b1b4f97b3ba89c804a0336bc10bca0c44b58846a40294c34fb12 n124_23 s124_23 (by decide +kernel)
    clear s124_23
    have s124_21 : Nat.Prime n124_21 := Hex.ECPP.compact_sound n124_21 0x0 0x59c66e6ac0158b1f4b491ff8ad426bad446388e0a3a5f79c8efb427a2f629875f28e50597ca9bb035b5f600eb799cb09da8da54f55 0x2a003f9fd71c392a19dc92dabf6d88add92caef758729807f787bb8c0d85c7c9cd5727c6ab47d98b0388d6a396a0c886d7c7a27b2e n124_22 s124_22 (by decide +kernel)
    clear s124_22
    have s124_20 : Nat.Prime n124_20 := Hex.ECPP.compact_sound n124_20 0x1 0x121cef502d2be7f15122bbbb0a8f960cf9edbcac09fd0e3693e6f8797bdb18c70f35f7bc152a44fc26a1e763a1228123bfa93d71f956 0x1bc7e6f2d3a533158393a319b4645bd1d3ee286f23c31a38b43e8ae62abdfcb6e8af5dc3bf6b5f7b0fa1606e1b7aaf6229e0f4d7c217 n124_21 s124_21 (by decide +kernel)
    clear s124_21
    have s124_19 : Nat.Prime n124_19 := Hex.ECPP.compact_sound n124_19 0xec6be732591915bce6ef7b4e27650e1662b13f332bc3cffc79faa67dbae3bb4ed645e4251a91a9d02107e0596e65205c8dcbaddf045c606 0xebf9ecfa0897307ea74309ce0cc33385e433ece3b26db84a83d406eca3c60807be25699cc0662a7b710b5532c0e3ea5cc120b2a160e2b10 0x16398ed1128161eb84987ddddbd70c00649a04310c7a400cef60b337c9d68d6238e3414ccef5f0640d134136733a0f20516cec5b23561b2a n124_20 s124_20 (by decide +kernel)
    clear s124_20
    have s124_18 : Nat.Prime n124_18 := Hex.ECPP.compact_sound n124_18 0x3d76b334f81cb7dcfedccd4e89af845884ac3448a470ea249b8428c6da782e284f262f67a099cc277be856aecb24ab99666caa485e49e18e83c8 0x36284cc934d07ca0d2152b62624aaff47dfd33772845d808fd570438a442d5cee83ccd46eb4f0b8f65a462a2deee6d1111264519b6900205dfd 0x271da6646e4725237d51ffad6f8291b43d11507b466c59a7f88416edb680cc069181783c26dda445c23d9943483b931630c81dc1e7d08bb70481 n124_19 s124_19 (by decide +kernel)
    clear s124_19
    have s124_17 : Nat.Prime n124_17 := Hex.ECPP.compact_sound n124_17 0x95716ba4c2a59253cf909e03f8edaa8233dbcd40b65176577a96eaf6ae6554da13ea8b0adfd2b91cb7f2511b1ee6caa01f5ffe4c92eb78d3a18778d 0x36246f394f45fabf93f9a964af4147aaa0cc63d0229fab69cf29d63200e2d6b139754e74f215a6968f5a0ee3d08e8d7d21d3e69de307833ea0ea3cf 0x87931096757c753d66166a61cedfdbc35ec43d058d07fcaf94595520e2f73dc73067fa015a14291fc43f68133a99aab704c36395cea21c7bad59c56 n124_18 s124_18 (by decide +kernel)
    clear s124_18
    have s124_16 : Nat.Prime n124_16 := Hex.ECPP.compact_sound n124_16 0x0 0x1360214d90c14bdc87dee8b8c4c6f1bca5eb7d7b55285bb06efa20fa38b3c0fe51f0bc3b89755f884eee5a25c065b4fb255539d6603f37df8f68e02bebc8 0xc70a0157606fb14a6e9b0ccebc51d1cd062a440b4e29bb9dd0a87f40685874ad12a5edc1657d1eed2043cfd8ed6390294d58d3b9b2cdd47104b34559ffc n124_17 s124_17 (by decide +kernel)
    clear s124_17
    have s124_15 : Nat.Prime n124_15 := Hex.ECPP.compact_sound n124_15 0x616bb2f893e56d7fa95afa4baf1675bd450a245c23a7423c2057228987c1c41f9ace38723ea92da25d0e53037e6ff6eb0b6df25ccde7cdd7ea8f180968da402f 0x6a230e54cd1ae73a75846f485292e831bbac61244424f2ac75c92145c306a3be4a2fc3357e1ffd9672389932916e0616e292263318f1b313ccc8a5a5838106a1 0x295372a8cba6cf3df31138705a8eb82beae33186f01165a3a122f32595be285780b024de2021119b9e5273448d4b3183aebd325f3ca5728d6ccc651cbf19d843 n124_16 s124_16 (by decide +kernel)
    clear s124_16
    have s124_14 : Nat.Prime n124_14 := Hex.ECPP.compact_sound n124_14 0x979caed115604149843a17d01d396ff33b28e43ce315763c0d7113784e12ca921d40cb6e370cd6d33514ba45db41d49ee87e7f2cfe8d8afd1224c89df7f8b9282954548 0x2d86b3594ddaae0b25d4b53f57a507528dd233a2187fd153b7ced2ee45e3398caf36f996e5be80cb2a9ddeac77df5dfe496bbb167daa7304cd529b0503525127bb4f7ba4 0x2662b14449cb59cd71c3ecf7ed7671b4641b2ff4114c15305723b63b3184c55cd793f6d0ac470c5162a34f46840c7ea814907b05112cafd016eaefa1f7f83599c1763bcc n124_15 s124_15 (by decide +kernel)
    clear s124_15
    have s124_13 : Nat.Prime n124_13 := Hex.ECPP.compact_sound n124_13 0x211581c599fdfb8d338033260c299c25d5063ef1e600cdbc3cac4eeebfbcc75c4023e9f45630395b0abc179f7578bb3a8633a6767f5f14d4000911d7393a6c7b975262404381f5ed3d251 0x3505d8d3db4ed8d3a126c994db47c39eef6048c189e3e798e5dfe7958372e99f9aba9b407e376ecd4a0b0feffea73237c405eb6540390c0b8b562a8433d4d4fa627e129b3de0efaa07997 0x14e0f5917dda70e963e7ed6c212063c896b18fd65fd09bd737249ff9b72ecb4f4cb0b4e041d0b99bca019cec9846db080487f1d2b389298347a3133db40c3602e5bf234d3631467150c28 n124_14 s124_14 (by decide +kernel)
    clear s124_14
    have s124_12 : Nat.Prime n124_12 := Hex.ECPP.compact_sound n124_12 0x161809aa2c52cac11b11703599d37ab7fec37e2f7b09e4e00d9912462ab235f3b7dce65c7bcfd8d75e8709b08f4188f2a59a255bfc1e4d84ea2158dc62fbebc0fc48e79bd064be964c2ce91bdd3 0x1277c8991ab3bd87762c4546de0b0635173b00b2e73ecb4da064449779862a46a5d36a58d7779dda0ea3edcb0ff84f7073bef9ca2efb7fe3d30f54ec5140f777923e829f77cf642cd52e2842d6e 0x14c2f026e23983b2c96bafcfc7f59d0ab3e6546a83bf83e267e882ced2eff2054ce3d5660fab3f9e6772f7e3efd7238e84c62dbb21bc28420f558bca7b9fc40fdf510cef2c900a80406a48ec676 n124_13 s124_13 (by decide +kernel)
    clear s124_13
    have s124_11 : Nat.Prime n124_11 := Hex.ECPP.compact_sound n124_11 0x255c51b09bf25f9af4c9cc4349f41bd2aec12c0ba418d0cf52d50b40ca406f346111182259a3a0b54f9c7f5738d4868278823d27cf7225e67cf755957f421402c43933bf781c3cdc10c00919a771041c6 0x2e2b89b08d5ef03f66fc13b32bc3e39b2ad75fa0f7f03688bfa209aec6b29a0a0805ba338c4f5dc76ce7dfb57ae5be8d4a106488a24391c0a7246070a04cb300896eaa31c41b8539d8cb666c17193a802 0x1dab651efcffbca833f7811b0c5fe80b88bb6942d5be91f4fc098fe68c033e89f6053f2f3f25bfd9ac60c99fc898653ba8b59a1c3485937437fdd00a8ac52d49190662f76fd47d331fe4fd75af81aff37 n124_12 s124_12 (by decide +kernel)
    clear s124_12
    have s124_10 : Nat.Prime n124_10 := Hex.ECPP.compact_sound n124_10 0x61ea99be36006bc2c64e257e9f0b16bdbcef2c852e0da164eb3bd314bde86e2bcf16f025b8a93897502776696fce0d292d339db7aef57d7fab3ae05781102711fcc0c51b624f7609160ac4c4ad022d658514 0xa7a7b41f4508a8ac9b34f31d803090cb0a3897b16232a45789bc29937fcc12c6c74c29439c80dc0ea79c2ca5fbaac6fbc7f3a1289b31f427046c628930bf342a226c28021cfcc555a6a3728a40dc49334a14 0xa64539cc09a089024d36a096638a27a15f90747feb47000a3b59ebc2e5ecd65812ddcf0ce2af53c0e5fc98866211493f1ea15b129f207d8f74659c80ce3323692a195ee3a0c8cefa4655303ac8d1a51f9818 n124_11 s124_11 (by decide +kernel)
    clear s124_11
    have s124_9 : Nat.Prime n124_9 := Hex.ECPP.compact_sound n124_9 0x0 0xd1e4ca9f5fef1d7a18c931885e3df8e4d89447228d07da8c3e5b25266b64e26ab4e1096ac64f7d898667f6014ca0c625b07bc79cc32414696c02ffe1b9c2f3421f37b7e15e149f7e16a006003b7aa8dfd5cc 0x91e5bdfc92e4c0873ff17c672dd650012c099934b2bde607a451ee5d0bbb784b867da9fd0e2bacd11b22e155acbef19350e0108717904b20961f9e9f552496293e61e96f9f406504f7f1d37d39eb38514b53 n124_10 s124_10 (by decide +kernel)
    clear s124_10
    have s124_8 : Nat.Prime n124_8 := Hex.ECPP.compact_sound n124_8 0x27d2ed3be31ec39a722bbf3d000000 0x223709dfac1a228a8d07a324560d1ad93ef1bd1db757bea6a994e64c508bebfc6088bd3f1b01dfef565cb3c1a5d904f630f696b0821e79c054405c0205d77c6b6db7aae99f6ae379f71eb005d0e1caabb4944a 0x3fe99885988c1a6ab42de0bd1deaea2291ca85a97f40b4d318304c0e88e82e01b43d2bebb75763a599da098feb3a16396f0f7b28f6d18e4b78e2ccdb35ef4bbd5fc22d0e3c3dca56e7262989f13c60c485f7fa n124_9 s124_9 (by decide +kernel)
    clear s124_9
    have s124_7 : Nat.Prime n124_7 := Hex.ECPP.compact_sound n124_7 0x3d01ed94da5646502d7688f1c72ab27392e6cc52bd78bde7ac325fbe031964069226a6540d990617d934d1c40c6b270430621902551801ddee02b564eb9113bc3869eb275d4ab4ac0344cb20f6047305713db3c 0x16472bfad8b7c9681f2d41aee2eff19ee59dca4f2ab939c176b0b6b532b13dc5e37fc02630e9b918cb2baf7940b9a6e20cfb4944e780f8209c0d9f3235dcf2ef2975f59577d92dae70446df6be5faec36c4cfc6 0x2eccd91d45822d32ea2057e78723cf9c7c402ce1c13d6e7b25cf7db96ab56b394b87047e4ea722d635e4bd2395c0579c513991ffe7ae2908b1a24d2c46c1875f595b9a8765e401c0febee59d63397308cf10202 n124_8 s124_8 (by decide +kernel)
    clear s124_8
    have s124_6 : Nat.Prime n124_6 := Hex.ECPP.compact_sound n124_6 0x33b239b136aabcff8729583573f5209afa81909c781da3085594174f68cc0f874410b55aefce1861fcbc1ebd378aebce940aea98cc1ebc5011dc78df5ae6c2501ca2e6b2227927ba6ac22923038a788a95fadd73d7e9ba9 0x29bf80c1f334acabe58233ba953a031c0ba2cb05c6f5b1a2181843e40a88395e3e9efa3f2b668108a27456fc32e86803df24f6347301cfb2aa74ee0aef19dd5de33c0340a8ebbee36715d884e3ff7f3eef8cc35a421ed09 0x3ccebab4fc470ed51729fd24c67b2538db933319ab0245b29c40ab2a3c6b369b34a9f316c9b7c5100f2a0913dc0cb0a3c5c09959853be2746f77030567497c2c654c5aef2d45e6573e3f937ca69102334c9082cb96ce66b n124_7 s124_7 (by decide +kernel)
    clear s124_7
    have s124_5 : Nat.Prime n124_5 := Hex.ECPP.compact_sound n124_5 0x3f77fe679996c96ff6eddd0dd8db0c978fe6afd3550bec0c66d0ebf9c1fdcfd644027a5ae96829d4398bb4ad52bb436cde2c6ce82440db95420b20e4a030aa5bccb3aeb1e475791cd88bb58b67251c1473fa6b07ee703eee3f7a0f9e8028af1e5 0x316dda8ef260de0a943b90b5b2a2c87747e44d93c01ab6cac2d0adb81b1379440791f03b9b32fa7ddc7721fa8e53c4bfe0e3f5088e1f3c5e431f8e6373cb856239087a8197309a484ff93abb25400862f78169a63f74ca114287be4089ffdd8e6 0x32179e50de4bc42f122e31fbc011d804c4451a2c9aeec264eb47a46258b6ed4cfc9fe7e235f2a97606153606a1043d63d025485e6551476cb5eceb3034c059cd3bdfef21401339d253c85b8bbd9cb71a37369df50a707af583918586f385f7a43 n124_6 s124_6 (by decide +kernel)
    clear s124_6
    have s124_4 : Nat.Prime n124_4 := Hex.ECPP.compact_sound n124_4 0x0 0xef9168455fdf555bfb4f106941e40b3698c47b81fba63ee04c3a0445b9ff10ce0475f0da41c58d98e9729a32f11ab53eaafebf960b3ab5726c127a4ffb2c211c17597b7681d5cfb6a30795ece75ea4fd4375f5bf60df6c1791d997c158493ad6775686d225dfd 0x11b68e2f98f0b1a15ab82608180e525029fca4d9d5a35513572571b8daef1d29ca59cfa6c3fdbece98ed5db8017be589c02fe2ec7070f406465c4d644120a9e1ae5199bf10ca73c974709ead35bddfda68e6d8514a4f9af46b02e1633ac7b495e0cae5516fe5ad n124_5 s124_5 (by decide +kernel)
    clear s124_5
    have s124_3 : Nat.Prime n124_3 := Hex.ECPP.compact_sound n124_3 0x1143e7d61037c0afde7ce07f7afb38b52a9a93af6762575d9ed81543c70bf2f2bd2ac2250b3e8062da9b6cd6de6621157f763b469f0ae2d9d3641007969e0b9a1381961c28e94bea36e9e7c6b56809bcc065d48888b5b804682f0f91b95fd6b7f9647a0c4cdb448 0xc7ed971a4254bdc62d1bb73e8659544a2040a5564370230ac3976dde883069fb3de69d1789d75b9d5f7ec919d88cab55033e8d6a28e00a196aedc8299349423fd73db89c985bb657d4a853bd6f7696d69058e36f52ef4445fffb84263a44616fd75cfb21389e0e 0x1c8c821e39062aaf56ef4806df167bf2354f612830156c36959fb8e810ebc57d53ebf29b98237fa0e12b4f9034ffac393a17e88fa049fa5221eada97e12e6bd0b84980bb42a033935d51e01a572150bd006237ac7f625012e2c8aea5b7fabc05a27aad461c1a58a n124_4 s124_4 (by decide +kernel)
    clear s124_4
    have s124_2 : Nat.Prime n124_2 := Hex.ECPP.compact_sound n124_2 0x2a5123f17855259febfdbc37a6bfc8fdf702f2ec9be8c41d19c317e6897f7713ef4f0068b6b19688c350341823e898306174fbee4a0a66bdfe5b477ddacc2518360edc3e5487721f7a67a7a60915fa8326df051101cc90cec5dfa48fb1069b7c7312832e12690e014 0x43202eb45a3a7a5192f3aba7e0c23329f0de7034ed6114d682c96a014b263ecde2ffdb2f053c52de390c0172456e4eaf1634ebac018ec915ed521205232ce3fe076441b317915e3c80a75ccd7cbcbaaa5524e8a5042f2fc6b1985a69cc77b0e3d98a1ba3b00464fa2 0x1f16b497e76eee600665c9f48e7fffeeedb3bdf5e281d044408b93f9e2f3c9251081dfd9cd622adb151b5e3a2ee56d4178b79f89c8d1adb9770574b5d6e4f019c1c1a1c3dfa47af2e5ea01a59d65a2eb04fc82228af2cf943999f30e99454cefd391bc5c6d7da772b n124_3 s124_3 (by decide +kernel)
    clear s124_3
    have s124_1 : Nat.Prime n124_1 := Hex.ECPP.compact_sound n124_1 0x241a6b05db578255367d6d5de01882f5be068eb752ea68730d50f158902831efabe9535c21b86e032622ed923291ebde400130ab7b0ccdcdbd63344568ecac3e3403c7741dce6e90e9284c4dbb904dce008702ba0641aec204252a849c82d2fffed7e83404099634fc1888ce2de24 0x206eb54f6071314232d27fdfe5067e20491566ce43adbcf098f4dbc5c09e6cdb4241d491bf531696917461fe5aee9d75f3fbf84fdc2101bf367787ed1c0c3d414fa608a46f6de353fc3e83cccb793305c8d1620ea8d40361bb8aa793cfbdf3cf940548780f504bee56f77d059410e 0x1879899a97e5156c9ff36b5772f858a5e329e739a5bd160471b87cf98b80fce1156830295f7c55c245c1bdadfd74c00fb59c2faa44451d0a2d516508e1443031848cdb1dbad541b1633e7170812e27ff5104bd31943ffbbcf0f03467861b1003d6cfedfcfe92080e13a5560691546 n124_2 s124_2 (by decide +kernel)
    clear s124_2
    have s124_0 : Nat.Prime n124_0 := Hex.ECPP.compact_sound n124_0 0x262d0be073224e4a01b80f049a6866694c74ce7c84fed7306dc48ae032931c716eafb408b13118a65797c06aad6fd3d887bad2ecfb0bb74f45d3aec7a682153f7deacc8519b93b5a0a567c8fffac4d807fe1d7f3e7e74c84126d6f2d85431ec4bdd539455fd2ed89e4827e292e9b9ce7850206401 0x13277ecb3cc4466f26449d8ff522072d42f5e1b4db8ad48327442c4d0088ff1fa06144a13806c1765cb17180bd198a59d5483595334f8030a6b6de267bcc4bf62023bf220c837f593d82b70de5de462fac1f41b2afca6d450e9ca64eeae8c70d00b15fdb5c226ad18cdf39589eb65bfc99367f162 0x170eeef5df1e13a0f8c80a60370b58ea4176af5dcbdbd7a2493e56d7f32ddfa5f2e0a71ac9046652b355b90375387b95f796fdf6023dbbb432005ad2c43280492930c174e559341e79f51da0ae1f88e36517062df0b7c4ef383cc74de29a984fc86ebc6e2b355775c0f44ca89c173861a7eb408be n124_1 s124_1 (by decide +kernel)
    clear s124_1
    exact PfA38771.pock_of 40190203926405274547259361960944619607836956669674737734262625719216202211443086843390372588387704515915114704922334524557361553240706344760348853118676143648447653281692920000771795358586355264764539773868002472507262282233612277677036206583859935491700329980337929889830444075403858299 7205382 2 953 [(n124_0,1)] ⟨s124_0,trivial⟩ (by decide +kernel)
  have c125 : Nat.Prime 27771430913146044712156219115012732149015337058745243774375474371978395728107173008782747458575903820497344261101333156469136833289328084229401057505005215261077328417649807720533310592783171487952296983742789708502518237023426083874832018749447215424764928016413509553872836856095228939691 := by
    have s125_45 : Nat.Prime n125_45 := Hex.ECPP.compact_sound n125_45 0x0 0x251ebf3759353da3f316cf130822055a 0x936a602e69dd634d8eff52dcb5c259e9 0x2807307bbf44da3fad9f4976133bd pc12989855778644096124610721083372477 (by decide +kernel)
    have s125_44 : Nat.Prime n125_44 := Hex.ECPP.compact_sound n125_44 0x62389e289d5c46258e810859151f7b6548af80 0x783f01c0e8d41cf258b2f45025883a07e9dde 0x2b4a3b7294503efd65a85d73f76cd9d9e1508b n125_45 s125_45 (by decide +kernel)
    clear s125_45
    have s125_43 : Nat.Prime n125_43 := Hex.ECPP.compact_sound n125_43 0x138c821551e30610313d4fef82d1cb41bfd004155058938 0x1308886958e0f5b0cf1a73064f7404ad22a76932ff2b957 0x1b0461dbeba5f64775ca33157986076da34b042a0d430c n125_44 s125_44 (by decide +kernel)
    clear s125_44
    have s125_42 : Nat.Prime n125_42 := Hex.ECPP.compact_sound n125_42 0x0 0x1753b5bd30c0da6a2641b7c72cecf27724be56a1a289511 0x2f06d86922ee5708ee80f483b513865f8c77750d27ba3f7 n125_43 s125_43 (by decide +kernel)
    clear s125_43
    have s125_41 : Nat.Prime n125_41 := Hex.ECPP.compact_sound n125_41 0x3677396de665c4a49d3012f673bebe75f87b9f171491c48c8f 0x22c5c10822ed0c5e5101af25a1e0bf3eaaae595f859e4f3107 0xe6e7086eae8e07fd27da746b934c035b7cc81ef6bef6df985 n125_42 s125_42 (by decide +kernel)
    clear s125_42
    have s125_40 : Nat.Prime n125_40 := Hex.ECPP.compact_sound n125_40 0x4e4b628dfb324aaca1f51b4242e5ae515c5b656da1313ae320f 0x296b522ad2f4cbddc8df0fb9d6d678d8de3af51afdd8068bfae 0x46dbb78292fe5863f09b6905dc8768d5887de86eced67c2154a n125_41 s125_41 (by decide +kernel)
    clear s125_41
    have s125_39 : Nat.Prime n125_39 := Hex.ECPP.compact_sound n125_39 0x541616285bf75312c7302cf651f78e53a50dacb1a9f1a8a0f299ef 0x29c282dba8a04b1bd60bc3db7e119c848a4f888d2292ddccdbe42 0x8cb552676e32f69b8ba7dcd27ac3d27fb70d259c39d5e76f11058 n125_40 s125_40 (by decide +kernel)
    clear s125_40
    have s125_38 : Nat.Prime n125_38 := Hex.ECPP.compact_sound n125_38 0x57f219acb62fed22e3d4a306c9e193392828f2f6df2e567b8818fe2e59 0x2133cf537c94ef932cc7e64b15878e2cd8c5eae4439a1530e2cbb08e3e 0x3394434f0e50daf1fe5588fbfbe045466e18a2c71c3bbe05b348451691 n125_39 s125_39 (by decide +kernel)
    clear s125_39
    have s125_37 : Nat.Prime n125_37 := Hex.ECPP.compact_sound n125_37 0x0 0x872a95d4603c7eca1da25dc0ed69a867468df5bbef74d7ad6986e6888b64a88563683f 0x4097685512d24309026f3d22e7331b240166ffb924aca5f614c617f0ebd8aa030658f n125_38 s125_38 (by decide +kernel)
    clear s125_38
    have s125_36 : Nat.Prime n125_36 := Hex.ECPP.compact_sound n125_36 0x2096c25bdf000000 0xb115bd6591dc2d652951462be078de5a7693e7e3fb8a0ae55bf12081a8623865b22aaf9908 0x25079f48ce26cccc88c1c760e31adaf34c42c887016a18956f212141a6707c3bb1f792af53a n125_37 s125_37 (by decide +kernel)
    clear s125_37
    have s125_35 : Nat.Prime n125_35 := Hex.ECPP.compact_sound n125_35 0xe2df27e044cfa5b173ab282c54a64392282fc0d6a84db4c202de93f09a3e7b08bd323d9aea1 0x10060609e303f758ee38265ec6764c2dc8953fa5a25dc1ca6653758751964322b365c97a0321 0x1120184f5572baa3115070b39d9f1f9eb50727e7e0a707bc627c0b2b7852cbb2bf05636af33d n125_36 s125_36 (by decide +kernel)
    clear s125_36
    have s125_34 : Nat.Prime n125_34 := Hex.ECPP.compact_sound n125_34 0x1b73b57cef7b36fdceee2352cf05a085494e3c2b49f5f135dd5ba296e9e79cdcd49170b8e095b2b 0x573af3ef921593757522b3c4e917dc5dc9f1a4f4f2fb966b4cd9a4d1baca0aa3d45bc9cf4f06036 0x698e75682bf30d042cf6488d5a54e8d1e4831fef2004bd955a057dbb83c433c3170cc71dd94dffd n125_35 s125_35 (by decide +kernel)
    clear s125_35
    have s125_33 : Nat.Prime n125_33 := Hex.ECPP.compact_sound n125_33 0x0 0x45d7c7edcdc8cef2237c507354f2cf306cdaf1c41a122c1ed02e20c80f18e51705efaf8d0ab4e20ae30d 0x853f63deb2f1add47cb9f7b4d42cd1eda8c0502a4f85d8c610099a46f87c036f7eb8861bcf59e27b63fe n125_34 s125_34 (by decide +kernel)
    clear s125_34
    have s125_32 : Nat.Prime n125_32 := Hex.ECPP.compact_sound n125_32 0x308687305270badcf6df56adda96ba0f4accbe2b80116f846a3b916ad5d385b8f01cd6afe20ded0131d7afa43a 0x1f42e5289b16b6d666a2f65e3ad551188ebeddbbf4c04b4f6931d28bf86b09c4ddf6af93e2d8cb224165a40304 0x8415b5a9b538e0868c86a3ad96a63a27980d1f81dd2753c8fc03b7dfa0949ea5709bb96275369a5c616a7c6d83 n125_33 s125_33 (by decide +kernel)
    clear s125_33
    have s125_31 : Nat.Prime n125_31 := Hex.ECPP.compact_sound n125_31 0x0 0x1cc8fc595d95a2616826e4b2aa5e31e0705b2be337736744b089f1386a7c39084b882b672dec70b590c5319255e9b78af44 0x80dff1e3b24baf122020bdc811d62af5d17a1b92e9b6ab2d0182724db2733915d1387a8b5da478434a9825f5cc8931f7d66 n125_32 s125_32 (by decide +kernel)
    clear s125_32
    have s125_30 : Nat.Prime n125_30 := Hex.ECPP.compact_sound n125_30 0x2f35fb7198f3b40976f4a960865259e890d8a5659c058da2c01fcf9f4642e3c20c06916779e4437d08b0e27a4b7626abdd6a5e3 0x12c1acaabd240623045e3f9c81fc0387b827e58bf00ca6678b250b2534b7614584674603b42dfd24000ba92180a55333ea72ba7 0x1768064d9d579ad18e0e55fbc2d1436bb9cae82408ea1ce649580bbe536e44ab6925b30d4cec1c10df7ca8d8bac9640b520adf4 n125_31 s125_31 (by decide +kernel)
    clear s125_31
    have s125_29 : Nat.Prime n125_29 := Hex.ECPP.compact_sound n125_29 0x0 0xd2edeedcf6e617cdca592e143b5dc1b92980832f9057b739dc47772bb2fda2dc36f72b83fb49da69b6e502574f477ef1110964323e 0xc2e2a93001527d15f4e2a91f76680bf0de36a6b7d09503f853e636a1a19c9e1b2c10fd7a4cc48d76dc35aeb191d0595b0ad35a7583 n125_30 s125_30 (by decide +kernel)
    clear s125_30
    have s125_28 : Nat.Prime n125_28 := Hex.ECPP.compact_sound n125_28 0xca200000 0x637df306d8144ce692cea3e097d37d95a21d1efad03b6c8891f648ee56e5ee6eab9b545a03c4fb1671d29c6ab11b6b7ab3a141934e95ebde 0x1d455688186b2493ca38a768126365085e1c762b8d880c3b8af1b7a5588a9885dadad8befbfbde04e87f8c3098ec1d46aec1872c96a25e85 n125_29 s125_29 (by decide +kernel)
    clear s125_29
    have s125_27 : Nat.Prime n125_27 := Hex.ECPP.compact_sound n125_27 0x83bf011d42958361b5aedd545e97f2075c9162ec2a2ad525e6b3fba6416c0e99cdae9831be7ef8fd6db41174db05fba7c881393919b874613 0x5bc91825b50449bf6dd986289aaa3c0e470cf1a0aa10975a72e50074d6c3df6b7fe91941c83e1efbe0a3e47388157834cc0cd9396962f539a 0x132fc3676c1db0e25817de11bba30ff959eeade021d823115a02f502669593a5a823790221bffb68eaf21087ccb449397b9f7e339b5066f98 n125_28 s125_28 (by decide +kernel)
    clear s125_28
    have s125_26 : Nat.Prime n125_26 := Hex.ECPP.compact_sound n125_26 0x16cbf0e55c2176f7cc3bfdf4354e32b51e187829f55be159cae76caf48c0248a01d834ae43098e8deb405fe97ff52541255f85681157ab233b5fb 0x86d83a5c12763407a0811192699a555b0a4dd95d21f715b54864757d8c2078c629b5daf370178708c27a9063746c529d047284b8e35656fb4362 0xf63d8f0803599a942fda2277aaa839a525f552bbb1fa7c1c513948d5e9e29d445a1f4b300f8038a3ba3fdefe1159d30f094dfdf7caab3b290552 n125_27 s125_27 (by decide +kernel)
    clear s125_27
    have s125_25 : Nat.Prime n125_25 := Hex.ECPP.compact_sound n125_25 0x5b2fc3957085dbdf30eff7d0d538cad47861e0a7d56f85672b9db2bd22ef88546ac084341fd7c15cf69280e8d1029ce6623e520947d8654d4ebb3 0x44f3649328830e5f30d2471dee2a24b4745742e746717eeec5de1a4c23713256bd406ab98e3a4ccac114fd5d5aa7e76b68ee41b3b46d3fa0fb262 0x54d9c08fe2775875f3b0b0025a896a39340538b78ad2f20ca42c9361941e95e57d5d73093936e5df9968ecf26baaf03b23eec50215ec2d2fa8dda n125_26 s125_26 (by decide +kernel)
    clear s125_26
    have s125_24 : Nat.Prime n125_24 := Hex.ECPP.compact_sound n125_24 0x5ea6fce06311965ec1d3147bd53cf864b6998c27525ac3e24c65bf896982b24ad8d6f504a5dfd1bc8c210e009a3f588430749744b296c0caa07b89 0x4187d53c2a4608b885509b464768cccecccfd2fb6046a4a2750a493c405a95c26afb18222d21a0c6703d93fd1027c5d3d13d4282f4125984861af18 0xab8bd35d4921256014b545c53fa47dc566306e0f5c96490f54fbff0cd2f18857d96cbd61fff59bfd371ab8d355b9d9498eff0dc2bb420e6ba387ad n125_25 s125_25 (by decide +kernel)
    clear s125_25
    have s125_23 : Nat.Prime n125_23 := Hex.ECPP.compact_sound n125_23 0xd1c81701d1eb7f9d3cf33d410353a3d813d1a362d25fcff7dcba24f205cc2be3a4199b5c724e8dc84fcd01af568ef3a31542d782e56931ac6919778 0x9192c6877e159c5992ec17d2cd6bb43bd60475bad3530c5f5b6ab31a42a5994e74aa99ec34fb4a33093115e7f97341207d2d51cdadf041907b3249d 0x6710d5579293089e0ff2da5e48ee5f42964eba9c6742e29dfd4f5d58b541db9432264c565b80ad43237212801684bb3b1c246ab8e631d2cbcc08d7e n125_24 s125_24 (by decide +kernel)
    clear s125_24
    have s125_22 : Nat.Prime n125_22 := Hex.ECPP.compact_sound n125_22 0x21b054a2056a8139a12f7f22364a8dcf3f468fe4a378d31567302e9b9b7bebb46da7ecf55e6e2d52a541405f012f35de3e797d83c69f0ce5f5fc493d7dc0b2c93 0xc1eacf1c798ffdd11f346969d3932d75066f89c1851b66004a564154f2e1d06a490364e86ee6dd41fff3b2a881c3a6dc155d95adf356838ec1e85db116c42a5d 0x1ba278996c70741a0cc645e74db67ae40fdd3a67d28eba3ab084aa93b7c083716f0593ab8f6ee0bb828f32fcfeaf4f126df3dcd0fdadf4d6834b2e74ee1b34e3b n125_23 s125_23 (by decide +kernel)
    clear s125_23
    have s125_21 : Nat.Prime n125_21 := Hex.ECPP.compact_sound n125_21 0x0 0x78f744bd003aecdfaeb7039fda45342a05bd450f9e34a0c1e25b6ac91e3ac006c06678678d057940c7477ae1a2dd36af454d4b0f30a92d1fbf90b95cb2cad798ecbcd734dfdee 0x1bd2b15c5a9badbb0023d4986525a1383f7bc82ce9bafc6b9a5db44719aaed5ede9c0d88c0fe4a38d7fcda75226f0fb500f483344aeaf8c45c763fcab4e0da08af4f80754f40aa n125_22 s125_22 (by decide +kernel)
    clear s125_22
    have s125_20 : Nat.Prime n125_20 := Hex.ECPP.compact_sound n125_20 0x0 0x12cc04eda1b14ff8660602731bb56ca061e21108d433d3e25158c3ff47a9b367fa35c3c5471e5f7194bc369dbb20e164e68b1cc1048c1685cebe466ed5b5e4a34a42c4b59e1dd30bfb907d 0x7da0df394275068c8ff237bad3ce7158b8af8ea53c969a82807b17a7e5711dadfae986f9f6129f0364c44a3aff3399f278fd5c9eab355c8de8b452f03e555c4276983718cf4dd4bb2d4b2 n125_21 s125_21 (by decide +kernel)
    clear s125_21
    have s125_19 : Nat.Prime n125_19 := Hex.ECPP.compact_sound n125_19 0x0 0x39cda92a68a140d5c64442cd38e6cdcdea3ad47040d2ab3dbf57ffa93bcdc19d5f245c1ad5084de99010264d1f73059c8967c0504c3b8cf90832e1f286ead3df6714706075cd38c1479365878c98 0x976c84a56841ce5ae3b20783f5b355f9b2425b101c821d54b0bc9d6d6026a42e3a920702e77ea73196743047cc80c38dded45a5e63fb99efff90f8f0eed09bbe5fc5beb858cd4f46333657916f5 n125_20 s125_20 (by decide +kernel)
    clear s125_20
    have s125_18 : Nat.Prime n125_18 := Hex.ECPP.compact_sound n125_18 0x2648ab011c1927aba7f3ef13c5663f21c8eb9faa3bd09166669c1e6c08a691794ea3d889a35cb640e86c385f9b148ab722442f02ddecec7d36b9ac61141e1258c72fd8d03ff30839aa5159338ce99 0x605e0a5108524f14a9479cca826c580814840f922f610c081cf86c355876ba711b1230be35f65d71a39ab3c2eb42eee521721ab60b00d3be10fff7c8be759529c4d0068386b27967377232dcab51 0x3a81256ccf101fe4d3c477e9616ab9652aabc065f43e01b62c67a7c5c18164f6e5f65fe85d4e0871cf841ae6d2f81ca9c8be8d190df76c868471991858d70067b02530ec127cabc759724f12a577e n125_19 s125_19 (by decide +kernel)
    clear s125_19
    have s125_17 : Nat.Prime n125_17 := Hex.ECPP.compact_sound n125_17 0x115fc0ada1e1343cc2ac71bd517b2dd4faecac7c3081f11c06c2d455d77dbfea4fbf97bc8b218e41384818f47366d0eca56c579da6b0db1d90abd426264f27ff2e749776ba810eeaabdb504dc087424bd8e7 0x5853b09a299e0eba965d3f67c53a97688b0378b535e2760626aa317a4ad5db4d67bc2e42bee8f800d004f2c226ea9d9df787227bec0c7aff6b4f17a3cf3872c263825517fe8b8269866e96ec833950d21c3 0x55eda4de27b187be25648ef9d6b6e04fff183a8e6815a36b134dd8ee1b09ab0e0e83fb1aff97318b05e8f236e576741e64937fdcca456e832302da1bf0b3569a8a66253071b52121da3fb621643d3eb513e n125_18 s125_18 (by decide +kernel)
    clear s125_18
    have s125_16 : Nat.Prime n125_16 := Hex.ECPP.compact_sound n125_16 0x8b150d2294592341867deeed307caf6ecc7837ef4ce38130073c19fb5243f6602d8e51e35f603f531d630482f4d1572653d9b9efbac9a76b031000cc100e4205894cebdf5290a7232cc6e8513a6848fba44e110c242 0x718b8c284442641bcbf681741d1d39a0f69ad18ccdcedbaaaa801a63286b960209567d8303c402cf2aec88ade5c1c45d79c04f0ed1b51383e12bbfc76bd10dbe0d9d4e0c4a2004bd3b1ce8a723f51da616577a2fbfe 0x19fc980e502732d8a53be72d4e95e36932c59113c8e8eeda7e35ac0db0899da62da9ff82ca3f8f77349cc2cf79e5bbc913de17a99a3ceec98e35c1d5bb49db93a7e4a09efc845d6bcc7592273bd37407512e6b173d n125_17 s125_17 (by decide +kernel)
    clear s125_17
    have s125_15 : Nat.Prime n125_15 := Hex.ECPP.compact_sound n125_15 0x3a5b8bcd70bdd250090ce2346a93fa6005c1dc5e11388a2f9b0e02c4b0968f39114ba9944bcfe6ea0af3efe6697e7c5bf627c041fbbecc2056668b4ca6759bee389d1f0fd283548d084eb57bdc50ff4d4084f90bd60ebb 0xafae5f3cb1c593be979d8616f00f881f0c293aaef54cbc140cc21ca3c57851ff46acaaf708da53668a37725b2e2c0d8e37a1450139f134c05e2e94748eb1669500b808022ca282aba787545b4e7fad22a359cb57f2900 0x2f024d88c996642d453f117eb5c537a5f8e546c1e63273b7c9f456dadc250b3bca32272e9caf811fd91ce57ae9babfdbe39b591f989d386765969ceca4f9a9bd00d7e5609a560e98e6af0b35f01ab016bbf2c705917279 n125_16 s125_16 (by decide +kernel)
    clear s125_16
    have s125_14 : Nat.Prime n125_14 := Hex.ECPP.compact_sound n125_14 0x38abb3cb632567724de8540989e31b87ddfc5a5218bf5f8dde1f377def36232172039f2da5dc77660ce46c44ed26f02ef1670ca11f87c6b65aaf488ccf72b005c71480fbb196c2c71822769e115b716247c29eaa42e86fed4982 0x2b4579c5e108b032a5693d1062e43f7845caa859746d775b0476d45397d55d7c87899a7c40a6ed49be9b704c8f006718c5ab701a3aab72b5f153d669997b76439292e5d95fe8efd33fc8f3ab4335ee52eb7fcfe077bea33b2694 0x26e95add0947330eb3c9c7672d267f91e07536e0d3eef9e887113c63278896fc52928d00df9a0dca002cd8ca83d9f72b4ff297c868d325db95d78550bea2e13266db0efce800dce195f47bf5b0c4baedda706c320b146ef4d65 n125_15 s125_15 (by decide +kernel)
    clear s125_15
    have s125_13 : Nat.Prime n125_13 := Hex.ECPP.compact_sound n125_13 0x7869631ede8b41c2b6cc6586967398faacb38c54a379ff6b4d41d421fd931140868367542839813ba1474a403e22b6e718744241940ce6de5c7c1c3f306872525afd45555b7500dbd2b1aed3bfbd57b7a29a29800a27c83b630f 0xc2a967925989dcdac73d59b60a021f18d1a12b82653fe5d185c12c4a48f28cb30d37971cba52c00f5ebf143b85e6866b8ce644e26969b212d9c58112507a696eddcbdf0adfcae823939b667092442e28af25137fc134ac774be4 0xeda3d8c99681fb34272a102c5eed55a5e75f356ae0bdec5a5effdeb6768cbcc02b8bfa030b6e5487c0e2e1ce60845d42731c1ae2d80a1abfe014e791a062f8ff51e1dd10b67f33551ee40f84164388c942ccdea0661eb8f2c3f4 n125_14 s125_14 (by decide +kernel)
    clear s125_14
    have s125_12 : Nat.Prime n125_12 := Hex.ECPP.compact_sound n125_12 0x2e3bc4c580bf3567157a14d4a61833d936070fd05f137fa345af609608743514138b48c098082ce7e3a7d1d8560cebf34bd685702ce571b39d20a606636d2fdd2f2b08c2435ff18d10b0d9fa7e5d311e64b0bc7000b39be482f9c175ed 0x1ff7225516062becfb59f9e02a8e7b0cd989061d2d5f31a8409bceffd5c2773015dbaab11bb18506cbc492987431ab8b4b3bc07acdb0134a6aefa0f33cda63fd3cebe73fe42ee7a49d82d938437d7349a0f29212cbaab9db02dde994a1 0x7c4b4cf7c0623f50e2f06a2931b439f1dee170ddc278cd52d5bb14b719be0cf5e90269ae8d3e01040c9904ab4823b44d7431451449a396ed10d739ad086e50fe4efce0d74b773b08a2067fdee77a1cf901a736b2bcafce1422b2f0b1d n125_13 s125_13 (by decide +kernel)
    clear s125_13
    have s125_11 : Nat.Prime n125_11 := Hex.ECPP.compact_sound n125_11 0xd8b045157f09a303b4d5d84e75f5ce14512eaf59f9f37438efc8b10109506870124b7da82de7d7d077e0e74faf38fceeeeb2b55a81721e73f45e3f932f21d2f9f3f5ecb882b0b7a3c35babfbf6ec950c9addc3c55b0eb6f60a34f45cad9 0x5274afeb92202513698ace6245380322bb54d141f40ace72846475055cd88800dffe75ac812f60b4d39c2fbd420ec1ac222cf91701f40a1f9910b40aa32562e09b8fb4c87a70a89d242391d471f521608bb6ac5f426c731098e678166f5 0xd3cb316c523f4eca26df7a903ecdd856a6de8e8cdf82f0ba0d15d1ce5f7a134c5bbee317f2f879c6a40d90f2385e89649bc12e56a52f8ec2e19d8d7737eba234102cf1c4becbff66fa9bedf743d7b473e03022404cc45ef4d38ffdeea0b n125_12 s125_12 (by decide +kernel)
    clear s125_12
    have s125_10 : Nat.Prime n125_10 := Hex.ECPP.compact_sound n125_10 0x2aefb005fd3efd9894cfc0d5ff55e8cdb282a4b6535b3ffbc30258fe7a0dedbcb4c6561102d0633cca37379d8497c48ffb0736b960d815fb243100f1913ce4cec616fbbdeb13ccce893d8e7e98bd9ec17dd6023653dc3477657c2b0dcea4223dd60d8 0x18f9eb64d707ef5b79268c1fab3da10d0b28b1c05094fdbc457e09ac5910f9759822d2a5227e43112d0e51fa751a9da9deb7a7b90e39b1ee1a27f662415836e30a16450130a0e480f247ba3d747fbc65fa6eaa7768006ccaccedda2e8978c93da90aa 0xe7b3b9a51e6c5856a8b7b8398b5aeb7e81d8c6e466d22ca734f5bf4fac7ddbe5b1e87ea6d7a42b0f758ac95f176332a3956677268ca964ef62db5c7cf2354a4e0cd2d3958a18ce494f37a1a8fc5db7075d239b09b6213c464c66c602a97cf7988ba5 n125_11 s125_11 (by decide +kernel)
    clear s125_11
    have s125_9 : Nat.Prime n125_9 := Hex.ECPP.compact_sound n125_9 0xd527f7f2411b172a0d524c57e084826f0ff5cdf52692e315346fb7c00b1eeadc0497b8103d2a84aa40761c9f869940328b7f86b320ae3ce4e528721d0020e7d39f10b987d1681ac837c25cdbf4560180a868a7f54f009ede7b7d137db4bc18ea6f643 0x21649c707c3a4c8652db8d74cdcc88a031b3c0ac42dbb6766f437b05088901c78b08c55c4429045ddac73362f4582d42b71832473668e8e8ac93b4fd4eb7d6a29f4c538a4fdd43785d4acf4be93eb8e6f7ae119d148e122f5a22f312493a727066fcf0 0x1211fdc5320877f9e535770204740492f07665f29b9b7ca6cc25e77c3b908cd529580682dd176849e544695ee60efcf77570b9b3bb1c34bcc04ac1ac1ef4c388d868cad07efb937406e13bf01b67b895094fd3c1f57719d4f317a1fd4055f235b75742 n125_10 s125_10 (by decide +kernel)
    clear s125_10
    have s125_8 : Nat.Prime n125_8 := Hex.ECPP.compact_sound n125_8 0x2e15000ee5255788437def5b23081400c231a438e822dd17400a98933c797361810f023971d783874225c2ec7f6708bb9f8a08c463969c82120ae43421b914cf5d23b357322c8284aea45ff244fc93fea795ba7cd4987876e4506d20d4f9e1d773f97812 0xd2606a9b9dcb565837ecf61d6e5f2a1e28c5b370e2f5ef891d6f52c234c843afff0e2dc9b784e5139ef9b52190e93e6d86f44bb64c4fd4b199e924b3183469cad148e06dc93c311396c40983428e6cb1941eba5cf768686fa272fcf07dca6789eb821762 0x9cc9f32bf176aeb9019cfe7f35ae560e70e5504f1a765f37d9c6ed48f69d48f6aedd286befab988a2a225b58f2aa71cfa2103a0d29975dc5ce86f0f4c1f529aec8a9af63ae2449c4c68fcf0910e38b41aa7e57b5f1933dfe350e579b85bf5f22d39bcb8 n125_9 s125_9 (by decide +kernel)
    clear s125_9
    have s125_7 : Nat.Prime n125_7 := Hex.ECPP.compact_sound n125_7 0x5ab8b77dfa556dfd20402a0d28b0ca34af6873ac143b31ae97ed652824efdb6524ae205c31d29fcd82d56163534a10f843d480b5434cfd9f01aef404cd9b2bd58887549cab52c9280a6e4c3b3529fa58e92337d6dbeab187d602b276009e8c2298cb2e6a5 0x8bc65cf00ecff7117f60c79781f900f0e7da537d610b02923a143307adda6e95bcc8813ed9eb887d4fc2acf18c1b11b43705cb4c1a7aaf4bf7ea9bd8d7faab04c539458349df86960a0ab2e274b1bf9a92949e90b26d4c5ae9691eb8afe70c909a56e27a1 0xe8f02de9b239a4abafd9e49fe79fefd04223ce93fc5dd7dc6b3ea59bc74f73342bb35eb9b2d9d36f584b6e4a15cfed9226a9ac1973bfd3dfec8df63b306419c8ce781809f14b709dc3067ef9e40ac7be29bfb3be35455644d015f6b0e88d9424629f6355 n125_8 s125_8 (by decide +kernel)
    clear s125_8
    have s125_6 : Nat.Prime n125_6 := Hex.ECPP.compact_sound n125_6 0x0 0x267dcb332d8516cf095394cb9f29993a3f952f764a36230fc059dbf5d34e0eb388e963d65add7fc561f0e8e2788206f38b50c27a64361a2a7e02bce5bf0a83f0b1030ae590b7fa59556c2fd33d323dd18d480c2b3c90c6e9e9a50031bc22021830e651ce74af66b558fa 0x2e6a0b03b8dee3f926a182b18a88756031bf9c8ae4257c1fe104a9a8880a41252a052342b0064696b671b68d7b1593eeb2dfa4c9b13deb733758a3b2be982255102c074b0b9108e8a1b6cdf02abe11f845f0051aa2c3978d20ca7edd096f76253db4fa072e75da783d38 n125_7 s125_7 (by decide +kernel)
    clear s125_7
    have s125_5 : Nat.Prime n125_5 := Hex.ECPP.compact_sound n125_5 0x79ee4e563e63e734979f9df6b7a63aef262476501cc1910913489e12034d85f7523e21d50ac8e7aca7644f4b6b2e0c8979cbcaba965d94b6f45225cfa15b0f6cb9cf470c73278e0aa75e8907588b1f32c3bfe6cd1bf970b1fd10225b24dffd5a0821350cb69f9ed15063d73 0x31e4c50a0bcf9c3240996cc32df63877860eb439d6c66d0ec81806fb8c6ed83b43160dd5b2c03c534b7caeb0d6ecf8c6e2c6107ef565ccbf385c96bd48991839b775023f08528311a81400725cd7fe0bfad59d95d5dc4daad2341aff12a688ca680685a2c4406d601816aee 0x1b13e93a4a4eb1f9d7a6c03011b37200bc1fe54e6ffb4d42a98f35dc23ccb4b51fe081f1303b36d958eecce199fb44fc085be7173a4ea9ccaa7b4c0493bc4a9ab656d22fc932c4ed607a27b966117cb04c5ac4f0427ca36caa00f925806bf4a52e5cd588a607a1f77b34e24 n125_6 s125_6 (by decide +kernel)
    clear s125_6
    have s125_4 : Nat.Prime n125_4 := Hex.ECPP.compact_sound n125_4 0x2674e11878e56845cdab65ee5d0a1886149785b5df80de2564789569500ea4cb29b1b716fbe2de00fce3ead3a9f924d0bd611211e0bbd5a851ae241acad0bbbb41961f19f84fff58e6b4ed3208a1a8c29d889f8031a201b60b90f3a096b45d9210e62a981f25fd5d5cad0067905 0x15f382cb30f8aecfea9cb82baf94b0322bd927b7b1f66105185858c3609d70bd12ee2f70e6653e87168e018099b7415f418a9020057bc2f66b620b468bcd4bf5f9f1f5cc4a33826b50c8a0706f0839b923cf9791da8057cb3c1664201e5f1b429697cbea5f56dc47ed94de4d5c7 0x16e811f091cce2b20e34bdc7f05d15da41fcbbdfa3960cc33b3f109d2cb253d5f59f4a23d493e9dbd63c4b05002048e0bb581cdf7ec8f443ba1fdfda63be308cce022e1e59cb270997730c9a01de2e6d9acc088318c4921473db0c8be85369d19d90ec79266962cc77879832787 n125_5 s125_5 (by decide +kernel)
    clear s125_5
    have s125_3 : Nat.Prime n125_3 := Hex.ECPP.compact_sound n125_3 0x49a5234390be896a76e3a5148a7c91e43d84d4bf6bbd4a4544744a137b86e87b100f468c3d6a4d4eee24510b3977d12cfe6ca2bc32affdb08ca1fb77c8d48944f50e5c24c09809c576710a008d8a0b076d609cadfefc305d75a4c17e6b0676d9a0ee91f8b41f357b4b75f104b9ddbb 0x43f8eb11f0d24c89035d040ffc7da28db95f0b7ca25a89f2a722e0a57f37d723b1a88e6f2588590c21c38dc3344b46ad5b65eb8a05ff653fc2a3f81ac488cd70b97769db49085ac4d69115c2309bff9872ea58fdf9926343d42c56d6985fd7ca6cae40b4e10d65b2f9235b81d410e8 0xf0d1e4f556d0ce609cee763c6ff59117ca796ebd33e018c7176b737bdcf333c25ec479de7978ccc48a9e930b697e69a859c6d883a6af002b6a7ec97bd5e4b0cbcf08a545d8c2e4718ae086cc69267a9ce73f0dd41dd137e2db8b6a03da0998c2ef01710c23716f591e312fe71d40e n125_4 s125_4 (by decide +kernel)
    clear s125_4
    have s125_2 : Nat.Prime n125_2 := Hex.ECPP.compact_sound n125_2 0x93699ec51ca237a8cc29a928f75c97537882e6a566b0c84ab9726e49d45d94653e71e16835011f97cc7b45a59e6dd5e5c90e19995b1f60696a0b03d8d09f7c0fca94e787214d002f11c7570658330337801dcdac9969fc287bf9cc7ce415d809672166b9d4c4d0aa8b5a6c7d76dbb8cecd1873 0x7a1419d29e1d6bd12a8eab06b13e35b170f241b282be09fe41b8dfb1d3c20d04ffa1518f10164d4165191d6aa706ec4d3e7d4b4942b58eae13c34fe363b8e1deb073d4241771e1fda6161fdd867e9d7d311e64924defc5c0beb4c42d6a152dee738db938fb48fe9d0f5a85c4fb055d96c6cdd5 0x22af2c88f39723394f5c02291e84e6a3fe9dc0c6a10116aeef8843286953210608424869572947b617fdfdc32f7fb6db55feff76ab18e4e0a09c2fbe203dd16383373bbd1ab52e324d7235468a8fc90f55fb20024d1bb63a3f1de664fb2940bb69e2d9f75d11748e92f97853618c4a9e0246a0 n125_3 s125_3 (by decide +kernel)
    clear s125_3
    have s125_1 : Nat.Prime n125_1 := Hex.ECPP.compact_sound n125_1 0x54808dd28fa1ffcdf08a0027f7da829b30986f0a94fb3b990d6574ce373630ed961bb3ed0ace5e2107d173d3f581c0e1bd41b45f6eeff8ca524ad10bf3eb04161f84600b660409ed4cdd42b9c3f20b7ea02201f1178068c81819cfba9892c0aec98769039c491a06be9620e5cf2d89bdcedec83 0x74dd7fcb972d424424962f745a6b5c605e1d53c7a1273e72f0ad6155284d85192fab866456ff550fc58c793f61a6ab3725e2b03f96d7577627bd488dc4f4780851999f10eceeb3152bf65aa9e43968a7be3a18c3309fc3d1ca8c5a43b67eec07e1dddc6e9b7cda3fc2a0a76dc6c5ed56cf6a4de 0x8568ec7f32e5ce63bd07c3917bd1715b0067d50536b868c66a479e716612ef9c59d5a7f3f7ca651f834fd028ded224b93de621c5d96a5676c9f5cfc1500ebdcca688c60158da5ab9f23143e1ea58278c8acc40d18bb13435d7e97c0bfbf74ba8f0f34206a0616339bae233b5661658beb49ffc8 n125_2 s125_2 (by decide +kernel)
    clear s125_2
    have s125_0 : Nat.Prime n125_0 := Hex.ECPP.compact_sound n125_0 0x0 0x1364bc1c895a13a846223cb396994d78210308dfadce498ffdab66fd6b2464559e5cfd40cabc9965cb5783d25a9fa70e54e3960fec140b37115c39f7ad1ce0458ca1ee90519efcc81fe75e19bf7323db92af8004b1cf3534d6a845b10cb1f805ce23ea78a3a27598c92f7033376375e42041d9967d6 0xe01fd4c8a3896a6ea1b655e89fc3592fecf7a63f4fd60027b9d2b32382c823a86ce349f2a0a993081dc21823eee5e072e42ebfadca97158022af113927e99716382205bc49add97617f628f1ab9594dcd6f786d3f5465ba3855a9180727c39c4fe6595deae59ee7dfe98515da7b6b45c7a5b886d26 n125_1 s125_1 (by decide +kernel)
    clear s125_1
    exact PfA38771.pock_of 27771430913146044712156219115012732149015337058745243774375474371978395728107173008782747458575903820497344261101333156469136833289328084229401057505005215261077328417649807720533310592783171487952296983742789708502518237023426083874832018749447215424764928016413509553872836856095228939691 27014470 2 962 [(n125_0,1)] ⟨s125_0,trivial⟩ (by decide +kernel)
  have c126 : Nat.Prime 19467773070115377343221509599623925236459751278180415885837207534756855405403128279156705968461708578168638327032034542684864920135818987044810141311008655898015207220772515212093850725541003213054560185603695585660265284153421684796257245143362498012760214539505870197264858636122745498364169 := by
    have s126_38 : Nat.Prime n126_38 := Hex.ECPP.compact_sound n126_38 0x15e4ab012a08bf474b35bf4739a9f125d33e890c6 0x3a3e0945b02694e850e4edd0cef3b3d5f33a840 0x2054de4b0f0e2ba4457955887ae783c6e7983e8bf 0x4d005776be090cee1ba24864b4b09 pc24988361731643142053529803557653257 (by decide +kernel)
    have s126_37 : Nat.Prime n126_37 := Hex.ECPP.compact_sound n126_37 0x4cfa385e4f90452a5bdce8651311bedc7c5f6d2cea02034aef 0x4349af55cb60b4956da439657fec6d771602a2aced747b62 0x1140c06aedf1133c5bed6e437c474e58e3123a05b22e24565 n126_38 s126_38 (by decide +kernel)
    clear s126_38
    have s126_36 : Nat.Prime n126_36 := Hex.ECPP.compact_sound n126_36 0x0 0x2a55738d2e49bbd92bd824ff612f255e2c2c07bc4fadac3eea8ef 0xfeacabd9794b1d3bf51bae9c780d65dac1a195c4b20fab1f0077 n126_37 s126_37 (by decide +kernel)
    clear s126_37
    have s126_35 : Nat.Prime n126_35 := Hex.ECPP.compact_sound n126_35 0x0 0x40a74ebe6a333e75facb581d3c8857006354bd62002ccf4d45268bce661bdff 0x269b30c69cb7157b93daffbaa4319b8231089216b3b8df96de62e708a7241e74 n126_36 s126_36 (by decide +kernel)
    clear s126_36
    have s126_34 : Nat.Prime n126_34 := Hex.ECPP.compact_sound n126_34 0x0 0x498dec3e98156e1427a4f1ef32ef57e5ff38f0b3285994eb0ae8d8daf02c987e100fda 0x1eb245d2ae2677035c65e4cc683e073cbeccbe68963b4ad2c9f16d3cdd82dd2f5cb6c7 n126_35 s126_35 (by decide +kernel)
    clear s126_35
    have s126_33 : Nat.Prime n126_33 := Hex.ECPP.compact_sound n126_33 0x0 0xfc29dc8c793d6eaafc01879c8df8395d55f5ea4c532d4e6dbd764717e7eaa31081db500 0x392b64ce3f5f59b224961a17e00171bd1b30783d83cce22cea48decf7b104eae9f638d1 n126_34 s126_34 (by decide +kernel)
    clear s126_34
    have s126_32 : Nat.Prime n126_32 := Hex.ECPP.compact_sound n126_32 0x788fee5991b5bdee5083a8195b3a54c29058b05fd11b10b0234e6094529920f85efce97263727 0x65b70f1706b363fcba08a18f0d01c949b63e045300297f7df32c645575fed4b5fa2ca5570d81a 0x1d1a13fce7039027ea1af96481baad47026d292802c8a2d025d69c0591126fa27925c013525ae5 n126_33 s126_33 (by decide +kernel)
    clear s126_33
    have s126_31 : Nat.Prime n126_31 := Hex.ECPP.compact_sound n126_31 0x0 0xf6faa70bc189058e3f07822469f7f0a93f4a323505ecab24737d204f3552e774a61aac35513e5c578 0x28b936ae054f15f7a3760469d20a7dc145462aecf855540daf084e7b4f41cfd159aa11162b8b2a1874 n126_32 s126_32 (by decide +kernel)
    clear s126_32
    have s126_30 : Nat.Prime n126_30 := Hex.ECPP.compact_sound n126_30 0x21efb6f24159cbf870ebbe3feb15126adfcf37a94f65fde1a299546bb1d654342252f5bc7f53a6f03e 0x414eedf2ba287b9fb830416557601ca7ea4721282b74436dc6444e96f4f4c89360991f4374d3f4b3fe 0x41efc4f7334d0acb8a54132d4bb4cfe444cdebe384d3c794a77da07951d4baec2f670db925a8d89703 n126_31 s126_31 (by decide +kernel)
    clear s126_31
    have s126_29 : Nat.Prime n126_29 := Hex.ECPP.compact_sound n126_29 0x20a03058e339d4ce059375965572e4e839dd5be880859abada6aeba723796c74b53f1b7f02f563fb6a2 0x19fde566366710686f60f28a2d463e8806da6e7921a61a1816aec8b02a1bb2555f76be6a294c153c494 0x35545c000c8ea67aaa3ed1caa9bea5ff7e936877042df8f02bf635d3f58750120553cf5e4c63e0d8a7 n126_30 s126_30 (by decide +kernel)
    clear s126_30
    have s126_28 : Nat.Prime n126_28 := Hex.ECPP.compact_sound n126_28 0x1 0x79d2bafd8a9b5ef7ecfba92cdaaff9fde6859b3ad076e65a59e06b17368355ad759960b07d37e4b46a32ea15d 0x28e3d8199ba9cc5f8810e8935bdb9ddeb4729b6d44def8297b925c42c2b6a6a4d9bba67d7e6ecab067ff88c6d n126_29 s126_29 (by decide +kernel)
    clear s126_29
    have s126_27 : Nat.Prime n126_27 := Hex.ECPP.compact_sound n126_27 0x579f618df0d753cf36cbb112c8dc64b2901b2cfe2981e3bb0612b127abb8f64ee8ec19faffe0081a41a902c2e1 0x501fb9c49103b2f59278b35b3b5709d1d00f4acad33ec17bbb33cd7ba5a671065531569f7f7a02c946053902d3 0x2e9a0b466279494752a5b44b0e6db064ee6c10e5098699fee056ee8a99a056451835f4dac56519686e1b522496 n126_28 s126_28 (by decide +kernel)
    clear s126_28
    have s126_26 : Nat.Prime n126_26 := Hex.ECPP.compact_sound n126_26 0x0 0x513b1091b9e4ff4d4cb056b9919c206516f7ceb7e62a17c235ba3c77498113d6fb368f00a89f4f4e8f107ea9be21c827fc 0x69b0e065078163caf433b0684b909a0a6dac34c0b4dd948896b8d048f1584ce4d037aa5835a5ea3061b229ab226997f829 n126_27 s126_27 (by decide +kernel)
    clear s126_27
    have s126_25 : Nat.Prime n126_25 := Hex.ECPP.compact_sound n126_25 0x6c131fdbde830a6405ba3941ada611524c093c859aa9a10660d857f858c8ba0ba4d7069a4b1e2a7e8ff52ded7d5985e1c62507d95e717 0x69a8281bfe9c27871aabd2d7fecf33965f9dbebe21e36aa0e3e8d9f1af3bb4919654661e917351d6db5352f506a3f49300eb14c6819f5 0x3bf5cee5b9d5a5601673897cbec880d7fe2a1782c3f06601d700dad97011eb6c4a55e34d86708551f401913bd8e2625c6aab57de68ea4 n126_26 s126_26 (by decide +kernel)
    clear s126_26
    have s126_24 : Nat.Prime n126_24 := Hex.ECPP.compact_sound n126_24 0x2240e469f6d7627a909243c8c587c828f26dfd6050b3e00ce99f3b0cbecd5e669fb14b2fd50ee577e75cfb178dd31803a970515834217d38 0x8613ddc862346d1b2366441e7f033d9cf6f40940c1ee7999b9c22a72c25f7d60fd95d45e2c52df839670758136917dc519ea4ff500a154f3 0x85bc9c57724e54d4b3f52ffb8de31d15498d625ffba4d63f2d0119b82566267689a753a3a6694339ae5f164f04c15b26ab0743f0488b55d9 n126_25 s126_25 (by decide +kernel)
    clear s126_25
    have s126_23 : Nat.Prime n126_23 := Hex.ECPP.compact_sound n126_23 0x0 0x7c732f28684a841f167845c54dcdbcb429c55d7bb22c9ff21777128dfd5a628022b814cc87b19dc4b8d0f92009c1d70a0c50478ea08b19c2ea00c 0x140f683993f5845088ba3bd5c5bab705ee29231a27586f94ae4306892114a995169b6cb2817b8d36ab3c8979477245454f6d3202c6dee92485758b n126_24 s126_24 (by decide +kernel)
    clear s126_24
    have s126_22 : Nat.Prime n126_22 := Hex.ECPP.compact_sound n126_22 0x137b6f36f2d06675b8f885c9f9b128497c2a92b3947bea8c69694f96b7cf0757c582121aeadebacc7c412b6dc82941eaf4bd7898bf449976b6eb22a89681 0x46c9e57967d9a2ac4f5ca36ea62d355c545237577b9b509762ddf6520d9880562b43fa18a39e6f4d62d83698ea5f4737510107e133d7dad8abf62250e8d 0x13b68838cfef530574156c82d0a8db1a9224f1af1b85adcaf6246db2518f15621822dff3333fce3c36f7d342d4eee42b7a3f29a422187a32908372b3d5cc n126_23 s126_23 (by decide +kernel)
    clear s126_23
    have s126_21 : Nat.Prime n126_21 := Hex.ECPP.compact_sound n126_21 0x0 0x640cf5b33497b95999905099e7827d90d5022d4ddcd930dcf041933c275aa51981f445750c6f5ef2ab8c88362aacbc9a48561fa7172f1cdbe8179487ace3cdc 0xe8a9466560ffeb0c6f3f956b80ea1f3fdb9cff9f2e50409dde481a2260a865270077dad53397ad2249e691e1030a32537a43488a2edc82df1087af303a88fd8 n126_22 s126_22 (by decide +kernel)
    clear s126_22
    have s126_20 : Nat.Prime n126_20 := Hex.ECPP.compact_sound n126_20 0x1d845f921f4fcddc685963c8d07594dee37b723286ec0d435e414611a205ffb644d1c25efe3d634aabb8d1075e2d1a16b85951a6815a14009789841cde6629a183851aa 0x28f3e2d0728335148c3eca9f573361cf26d7e08eaef856291b60ee7244fc15d6eb842d40d76705d10d4a80d099d40144eaf5e042485b6dc991847a0ac46b606524602f4 0x2dc283623f8deaed23a0941479d9ecc30974fe3bfe865173142ae2f8091168b452f6cec4a55d294232b1feb8ab1e0f162f76670f0e417adcd3e6989a259442582ab76e n126_21 s126_21 (by decide +kernel)
    clear s126_21
    have s126_19 : Nat.Prime n126_19 := Hex.ECPP.compact_sound n126_19 0x9baa2c9192b97bb0e6e9d1828052be555a6f98d41c2ea9bb65b01ff3f4d48f92af2bc6f39db5be3c92896a1c36426d77c22a70033082b7bfa9db82085f3882c51b22eb68033f0 0x3e54663a08e2eac613b3e163fb5bbe085b7155b0b5fd14a1a0e50e2e67e85c809146e03b853dda19f8da78e12e197509ac450838f05dbdaa3fc17148198141888dc1f7dc0ca6b 0x3bcc41635200e0b69c4b0f6e5361334399d889cc8e508438291e6f70275bc7a0425a1e8f8d5bc086aae797279606f4d4f36235cac136d5c81a1a703f04778ad9f127899e4e2b5 n126_20 s126_20 (by decide +kernel)
    clear s126_20
    have s126_18 : Nat.Prime n126_18 := Hex.ECPP.compact_sound n126_18 0x589c049192a9c796cedecd5b8188e6bb8ecffd6b9128786ffc259bc858134980cbe0f82efc7eaea3c4b03f463476094cd362cbc844dd6d6de0390a88316ffb695aa7262c07696f6769e 0x5c4ac88ed8542ac4c8b3b0d86e3c672fe2385e2ef1c7b1a90f97227506462d0622c12ad41a9f994e3601e8382f3bffd6d1ebb35a30e14df4c5ff780a4069bc540f6f5bcd9bd84d43f4e 0x38cb3d1d053ed34ed962c200acf857cf3961668b4640c75b1f0ebec2ee09df2d7b48b6ec49bb3ff2544e5efcfa6ca39ef62cde3b1ba7b34dc14f8c026853675ee51505e3b872f43de6f n126_19 s126_19 (by decide +kernel)
    clear s126_19
    have s126_17 : Nat.Prime n126_17 := Hex.ECPP.compact_sound n126_17 0x3b8e593af5b2c79c96588c3665eebc1fac0663f19334ff486f1564c5bc5b0c43171f703b20540cd4660f634b74a8ae809cffdda2d63ebc78b50358dd913dd3bb5865adf2b987f249a75e702f66 0x4d31a16eef6cda1e0d1dc3035224891e65541f0d37c62ea54c93b545e4357ecf90da31edbc97625a6da659ffb9ef7a64a80fa077b0ffbef5c055819b825bceea8a597e15934044549c8f9d92f9 0x2baa4460b7e2216f980bb7448c71cf86e99d74087b921628f0a8e9d110fb94fa2ea1ffa6ed08dc16fb7453e472bf579b6732d3ba71ba1409b611d2535a42d2d62e7d784863c61ac18e3e84f86c n126_18 s126_18 (by decide +kernel)
    clear s126_18
    have s126_16 : Nat.Prime n126_16 := Hex.ECPP.compact_sound n126_16 0x1 0x4e2261e68f707a375e77b9cd2a1361e488e003507d218da66a5784d9f93b0044e77152ba714d6a1020d12f1ca31f1938fb914b5011c88c833d6f827414e196bb8bad48099b0176f7d82d4706a5cd7560dd8 0x4a0cabaed0b755613da92150a69e5bbdb63280e22f1af8113a1f751902269fe47d47c8dd0ca93c089b00793d449aef99b733e60b74a56533dd7a2c51c8cf199ebd0e3c6f1f45ee3c78756612bfc84b4e1bf n126_17 s126_17 (by decide +kernel)
    clear s126_17
    have s126_15 : Nat.Prime n126_15 := Hex.ECPP.compact_sound n126_15 0x82b95c4c46c11453e2d77b0662f6b75dbf40c25a6e84f81113f2cccf4e8e634e2a17ea3b0c7d580d41b0273c68081a96da80642c5399eba646b1ef33aec1a8c6355f2fe19b7df4808c68a1f2e161e6bdc0a05b0 0x1439bfa60e4ccc30861ef697d72017bf5c3e5f02cb91fecbfd4c368ccaa80d72835de3c121866adb7ad5c4336975c5534a4d4564bddd9d213e2f2dd24c0ef6d99d778509f489542795288724911f823c360c571 0x52bbb93ef2932138271ed6f7feb18d30dbf2c789cde4a83e54e6cc33b8884332ce5f9368ba607de96845084c51fd2f723c8f8a66af413b2da1cc4ae9a107d93ef90e9513a14dc6c39b6d2fb81ae17b72e7cbc1f n126_16 s126_16 (by decide +kernel)
    clear s126_16
    have s126_14 : Nat.Prime n126_14 := Hex.ECPP.compact_sound n126_14 0x89834985ee1ddd01d862727df378a9907f61eab5c6516ffa65c14f28e039003d5326cc0d750ded55dfd6bc055a97e64d71e283f2f9b607c3d46db929d83eda97f2768dba322bc9edf4cef81b90a2e09f33613612a985 0x4ae57c1068788466675511ad0ba090a4536ed96b683fe9d4fe9f858ef0602026b228beeb8aa584dd37b5975c000ef93eebd51155b2fa726991cd922aeecec59b3e2c2ec11eea8c793a940b762c628ea523471a18019f 0xe298bcdcebd0876ff9b0881f6672a709d6e85984fa51661e312f909a205403f5d2b8c4f59ee8a0932f5731df3f9496aeebcae6899a107f42751812ee61471613e87185d9ad8b1e57d26a818fff4483cd52572d527704 n126_15 s126_15 (by decide +kernel)
    clear s126_15
    have s126_13 : Nat.Prime n126_13 := Hex.ECPP.compact_sound n126_13 0x17b55910c26d7c89c19509c6251974ab4ae13168726a5a23c9adbf1b3141867ed989d77541b1c2b86c0d7ac75f956e2e4ce1429741dcdb8f0a4b3a06cc6e748f4a150ee114d0397877dc04bf067674c26f336b7c7a27f9 0xd5e37de59a9ed362fa9d7a313682aee52be2182914deb3b43cfc9291c327c1a361f24c7f7ab5bc55134b5e7b8374b0594806ff5ded247fb2218fa340a2d6e12c24d49458dfc02ef806c7113bd486cd7b37f25aa509a6f 0xbff314b82ced384f4b3525777cc376aa764a4777e923ceb36cff0fa957b984cf9650269d011d69be1debdea666d2394c9740d621f96b31fce4d6d887b5341534dee8fd16581e38c3acfd75d6a3e9b6132f7827711625c n126_14 s126_14 (by decide +kernel)
    clear s126_14
    have s126_12 : Nat.Prime n126_12 := Hex.ECPP.compact_sound n126_12 0x624d88ee0506b41d24eb8a4fd4e1185f2a23a980fe568972ac8e913b085f538c77a4c5b830d093d6e2c96a6b62dd9a8872d5fb2ed0460e09c523c5938ed449eb974b9aad653634d42d8ab01f57d0722b79c4cce573a3fcec 0x43feb14b7470001d8bd3a3853c5fb19ca58c0582c75ae2752f574cf22ab3267acbd156453ae83266e5254e7c862d14c370c3ff34a86d557b066118f6a751128ddfe0b64479546816e3331186270aac31c35e0cea5eef1539 0x3ef33b97246ce090cccf151e1664d050adb4e2ac201694005fe0fc6ecdf00ca87e5c631c31ec60e5ec0c18cd3a24972e34d6645528039812e58b3f9cf98594345425ddd6d41d75657a9fb88a69f2273d1c3d2100fa63c1c6 n126_13 s126_13 (by decide +kernel)
    clear s126_13
    have s126_11 : Nat.Prime n126_11 := Hex.ECPP.compact_sound n126_11 0x13ab7a50eee91044f832de8f166891266838a30b3426909f7bf528c59551354b749ef0fd0f0829fd0351166060bfa0f5308699233e4d7c1cd0396be386f4b345704caa9a05d52f5d60179193be87c0889410fdf7d2767436fe8 0x940c826853177166f76dd41e97193108ce48967316758e018b129e3691df174ad5ab41ec790759ac74bc631aa339c99703b29a28bc8b6438dd2cec69e97999d892d2642cff0fc8ccc2a902c619f18caf1c5674ed0845907fa08 0x265e9956416c8982e30557b7eca3063edbbd60a824eeeb8e27269a95c8119e46b42691807559c4aef3df83c4d771edd2995a146eae5ba5cb5e0a4693a3392ad6d82b03f255f3f7db177f7f8b37b7d5f0145cbe6b90c22fe6779 n126_12 s126_12 (by decide +kernel)
    clear s126_12
    have s126_10 : Nat.Prime n126_10 := Hex.ECPP.compact_sound n126_10 0xdb21673dd6f773d43f67a0984b6d182cfbaaa7de2e07275dc784225a081b5de55499c6a61cebfb9c7ce1e5db9ef02742a82456b6d2912d179e548aead0a80916a3b56e81912de32928fb34d0a4fd5b7fef370127420e7efa20c5d4 0x8fc253a21852b79158b65ad605eb109a3e7c435c786418ef4b041d6a2a26ca51866d95e1cfc32421a7ba3d261d4822c9d05dcd4cef559f96275fbf3e544d53bf61057ef5b0f73b6f02804447c3538ee57db4e652beea7d13cabd96 0x1778847f1d22307febb243deeb0bf1d754b07eaf7a480f6e81de7e575516cc6a7d86837db105ffffa69db500dbd34b3bbf040b4dd9d4de7f324662f2735fc7a0a8d5835772f75e297b050447ecc3bf187eabaa4c9a8893d45a8bf4 n126_11 s126_11 (by decide +kernel)
    clear s126_11
    have s126_9 : Nat.Prime n126_9 := Hex.ECPP.compact_sound n126_9 0x1 0x1db530ac28c1d3762df3c831412ffdd946a329d20bc352fb2b00b2d06b55afa3c777a31cf63544f16f49f99ae93e0a7e58c079de484ae65ba5b3e0b3745f483059caab55224eff4cfea123669bd0cd035b49ce04018678b0ffe5ad79b21cf 0x31cec640e9a4b1967354b736d92014d62030405fd14c8c4d71cf62f9cd1f5031bc6479a37f741f9756521fbc95f2b7b7b3dc543eb2d7039e9686abcb5a2011f7c56abc3b5d07a3db58dc20d045998caba0fdc8c62a0c21788b4e40100bf8c n126_10 s126_10 (by decide +kernel)
    clear s126_10
    have s126_8 : Nat.Prime n126_8 := Hex.ECPP.compact_sound n126_8 0x1c302840cd3b9f7d73bab73a0d4dc2e6a90686830125445043e8a1003849442caf91c048f0f3e6d1693d159df46bb4c5fe560aed82d4e16cc2bc7d909ff1b934832b86df56469f94bfe5926e12fc01b1544935e24faee9fede9a87d581debacb49e 0x11ebeaaea09b370104438e39c325a11482afdfc6c7e50c03e70d9b8e281cdc1ee500fc0925699447b847d6adcc5d664c5a2777f2e483a73f3eab86f6537632e7d8beba7520892cb8a9a4679cb25d73ff4e630d577b4922050404477b01a6e9ea52a 0x166adc6b7f9f36b3e9a31e08dd8ec2f3c328e5a90568410ed69d49d6d9769499759bc570aed128deb8bf99d40e3b1eedfc4d9c36ce6260a4d8834f65c0bf2ccdff6a711aa88703b4f376e2ceb0678af4827855b992b4eb0f598024012351e0c719f n126_9 s126_9 (by decide +kernel)
    clear s126_9
    have s126_7 : Nat.Prime n126_7 := Hex.ECPP.compact_sound n126_7 0x0 0xa8ee139748253c85cbfb7efdcb5eeba2368df095e4347f119f2a2972ef5de08203e152efce5295dd79bc8308c789270ce824e2e419914f274e7b4453e2fc8036af51b7e8f64dd1e5cb0e8b29bd240c6434aa9d24c77c2581d267f60304d7ec2569036 0xbb9934c590c11835bde2e926389a3804f570642ad1521d3276ea3a7078288ce536afd4eec10159817c37394740d0da144c0b81a0a8e181c292cff1afeb464c78c805392b7add9d613c36b660613ed1ed23d7d0a52db982feab452e214289abcd9d1e1 n126_8 s126_8 (by decide +kernel)
    clear s126_8
    have s126_6 : Nat.Prime n126_6 := Hex.ECPP.compact_sound n126_6 0x21c66cfe312b62b37c98973ed532ff407d89bb78a20b03b2999805260c9baefecf69dc409f2677a65395eae2f6a2c4841da8c02df21027b657a940b9eeac96807b83bc2cb37b875026de78238924d79a687e176966843bc9e89067d100f3ae504e0641e55 0xa2c16000b3d6fbe3f052ad3526827c599ef4b681ea62ff19b7eaef994a0f43e1b47da0edd504ed2eb42f4cea937148efa979ba52124b918f3e4b8b14f54bffe2af8db569e0f6d0b598c4bf3cf177a8eb0542245e3662159841a6f0380f1c207efca5eac2 0x1d0371acea863e08f788f4aa1b7b1c72fc9a8320173648cbf6428feb62d0716500188c80f26a838a8329b54202c6562428a98c3216ab420e43ef14ebb53d2ec727027017e4c9d40c2dcd1af48c4795b9bf0699573ecd6d8044f3ba66e78ca986376e09f9f n126_7 s126_7 (by decide +kernel)
    clear s126_7
    have s126_5 : Nat.Prime n126_5 := Hex.ECPP.compact_sound n126_5 0x253fbac0078f098ab4897dde97fd4b7810c7c2b75e4e03d97bc4aad6b50d62e8c4ac6f12162ff79d462b0fc4c9a458ba2a03db65d4725a19f8893c706a5a51d6d5729ad33b120739217729f610adc20cac1f5393498f091e478a6f90704e07aa1c80fad50e896 0x9cfb7e3f89c8b1fc1ba268e76c281243f367c17197761ce584c655a127bd8ab5383db5e647d864ed931064bbb124a38f8ce64842a60af21f14678e7ad9a277d0772f20a861256a061b6fe3aef15808798d21f349f8215e262a984ca9a9849ea3f6bf2d7d69aa3 0x6d83ef06885ee0ffded6ebdc34a95d4197ff8449c2389ae0e3179eab71cdc1b848d5cc9eeadd83ac4f01945c7fa9082bc9416332139a52a425c6e39405898585b872dfe4f418af1c879d78af8b4723e0ca4f01a704960934574b1baaeae1c1d3f5f6ab1c607ad n126_6 s126_6 (by decide +kernel)
    clear s126_6
    have s126_4 : Nat.Prime n126_4 := Hex.ECPP.compact_sound n126_4 0x2344b830de2ba3f4df8b88bf6b9c3980588b7d1b244337cce7b96cb618411c319ebe4c1c0c28fdf72bd8b34ed69e5761cd5e9d709892084d0608bb57441b1ed941ecd3843c4001eec8269f90eb0cd626fc45efd98aab082d4e673b32efe91c10e816ea0d3801f7f6723c 0x1ebb644b4ced80717e2c60ad6d4f8eca94305730ad4ac3d674e973a86904ce68b81ff93fe100efbe224c3e1aeec9838fd6c37135dcceda924dc3d19dbed039756867aa0deb519be49a078e728c7817b1adc011252135692bb7590d570efd35ded70348a650caef17e37b 0x16dd6ec090dcfb3993cb52ae4ce24dbfa04f9768c3515c69572c83329b4fdb0edb94248f8afc354a5ad30b007e5399020d79b5ac8d76bf049b00bb62efb61fda60a90d6de6b1ea4c90a63baff4428016c53a5ab897fe032ffb4697fca9f265d7b52d63d5ff47c4ec4bba n126_5 s126_5 (by decide +kernel)
    clear s126_5
    have s126_3 : Nat.Prime n126_3 := Hex.ECPP.compact_sound n126_3 0x30dad50095a41554c8569fc3de167ee732faceb9ebabd7c72defec7d3e09458aa9f58bfddccc42a98d770cb7d6b61cd1730c5b611d123d96d03a9b45afc76cee9445d0a2788138d88eaddcddf09f9c2406341562a84e8cdeb68431a72bf0056adb980dcedc71b1508a1f0a982 0x137175d5d54fc1be096ae4aa14dbd8440130e20e10b274a17a864d75ed48f7f17134eb649ea4131558890a60a66aa9c38ce6cf5a2de0cd065f32cf790d74860a388d2abb4b9e466f980176c3755c673ebb7fe1caed58db0e223e94390754a6c58f2948508c1743a3fac9be0d4 0x249eb80f73badba6b350b6bd857e8cd8528395aa99c5415d337cb5aa3031624231cd66a24c4f82896accad630472e64c75fc738b83991515b3ed4befa8b03c620548fd635208ec5435425c0617134a3229f48ff12e0a9a6d6aa6fd2f0739ef8fee25e191d5ff4dcd512c1446f n126_4 s126_4 (by decide +kernel)
    clear s126_4
    have s126_2 : Nat.Prime n126_2 := Hex.ECPP.compact_sound n126_2 0x684b8a92dcd3439a91a268e9f858173e5ae06e459f994362d1992710f850ac5b0bdb99f77457b60a94b562fc8ec832068eb3f2cc4f090b635970d7943d9ad3808ed1e2c5bc62f84f1419a7bf5d638ba0f539bcb013b7839beb16fef8c280e27b35b27bf8804a135d88b515811894df9d3 0x1241d1c7a839ae39ff8fd8bfc068d790bea9093257f4cc40a13d59730b637f3028cc6add26724d69dbc5a5ec6fc0821d6d11234a31584df41b18440a4b7a9ca59d89cdbd7dc79d1a12b872bb29f03041d9bc78d62e8b2630b8ecf5c24f2e69106a0cb66c5cc63f7e7fa6b415d4cb57d19 0x3b60905a5f42ee3d525cd5f48ae02ad85178f2ebad983c08e365a19474c00355a9e6297fb556c8021a21cda89288a69c1288293e2971f9262458ba6632f728b5fc131986f3f6aba903ee8a4cc2783cc247f898f606ded5544b9e7e93b5d8b5eb069d58299d46412e9586d26f8f6e43260 n126_3 s126_3 (by decide +kernel)
    clear s126_3
    have s126_1 : Nat.Prime n126_1 := Hex.ECPP.compact_sound n126_1 0x445dd6e400960f7d2ad2548371646cdd5f059823abdbc223be57fa30fbe9b4de2de9b833e5a73aae7d38a434d929dfa5f0f5d2838d1e452cac6d8e8ce4592ee43ba93816f7dbfe67263b42178a05f6f33f9bb0ec94dc880a4df6c36bda1e1b5bf5386750bc6dc6a323eaa0322bdbe7e788e8132c4 0x39a99481b65b24cc6d884b59cab8ce7c941788ca9b049aea957f7922c34aa11b6d15839ab63de8e02e94843cd4a1635f7687905dc5edff6789a7fefbd0e3ba561ae1f548fbe954e918da63122e80a2c70eb19b15563c81c8527134c99ce38194cb06e6f3136bf4862c67f6e1ba2e7c008fb4427de 0x36f292b456e2ef20aa8d0176cfc491e2cab74e0bb6bbf434da54c8d82af282420080ca9e232508aab03c3436613842d45ca7d5567876ff9ef32af21c47e985bd54db6e46ccdb2ba33926e4700c72f42bb5380ca3517715252e511f89e001a55406a37edc8aeeb24f206519fde605b3520523262cd n126_2 s126_2 (by decide +kernel)
    clear s126_2
    have s126_0 : Nat.Prime n126_0 := Hex.ECPP.compact_sound n126_0 0x579c5d18148789178e2703a6cb91466aeb1cb8ba75d3297e87497683a000959d1dea19f27f757ce05cc1fe2ae91f25f04a94cf7da00837269f682c43a3ef405666faf126724abc07b6a519125bc733c6a97d56e79f8c39385fbfb0baa543513cfe694d62f3df7dff4791095c5430a42fde57b6914fba33f9 0xed5ae30c90d3c5e06896ae2d241ac22dbdba30623ab275270db91232b1afb3fef593ab21841357f559b3f58be2f6fa9c45e47dffd50f8b8bda461d31146079c417fea520f22b2ebd4317288a4af7e66c352ce08e0b9c0c8dfedf1446b3dfe259e719501911ef05661f42005ec9e42fe928f390b5ec0821c2 0xd9d9588c03962a6fd1626d915c317708b75b5ff5a419c87fb82d718c2d4435f3927e5d0fd57691ac4f234395e2aab3a66224116f9088ae8a76ddf84c80f84f6215712b5f149010f8ecde6f9f402fcb55acf75e58fd3475b9ddde0d54958250d210f2836720a05b396841174afbc02fcd0beb63a6c19991ed n126_1 s126_1 (by decide +kernel)
    clear s126_1
    exact PfA38771.pock_of 19467773070115377343221509599623925236459751278180415885837207534756855405403128279156705968461708578168638327032034542684864920135818987044810141311008655898015207220772515212093850725541003213054560185603695585660265284153421684796257245143362498012760214539505870197264858636122745498364169 1416 2 971 [(n126_0,1)] ⟨s126_0,trivial⟩ (by decide +kernel)
  have c127 : Nat.Prime 13802651106711802536344050306133362992649963656229914863058580142142610482430817949922104531639351381921564573865712490763569228376295661814770390189505137031692781919527713285374540164408571278055683171593020170233128086464775974520546386806644011091046992108509661969860784773011026549144242383 := by
    have s127_35 : Nat.Prime n127_35 := Hex.ECPP.compact_sound n127_35 0xb4f9738e612ae3da0653204cb37631794b 0xa38d3439b48b20449048c815c34734f2ed 0xaf7225da3d8262351e0444e5069099d27 0x19ffa2454c4e90c9682fb3242b4afaf1 pc34558026834264123619147100895218170609 (by decide +kernel)
    have s127_34 : Nat.Prime n127_34 := Hex.ECPP.compact_sound n127_34 0x893b768f28622914cedbc4353a579bf0de4892fd 0x856188418ac0ce992d4dbf6f670394c20c1ce6cc 0x1506181e69fd40e820378d8590b9b2257e2e9f75 n127_35 s127_35 (by decide +kernel)
    clear s127_35
    have s127_33 : Nat.Prime n127_33 := Hex.ECPP.compact_sound n127_33 0x0 0x10c88493a5836c34eb2ce980de8fa208343a05ffc 0x32cfad4cbbab8f5afa8c06a9e20c480fc62bf5584 n127_34 s127_34 (by decide +kernel)
    clear s127_34
    have s127_32 : Nat.Prime n127_32 := Hex.ECPP.compact_sound n127_32 0x1 0xb8eb96d2b74d183c2850fb1b5d58317e555b3b78309d097 0x60264105e3dad2e60d88c7805f4d8cde5dee37dcda56807 n127_33 s127_33 (by decide +kernel)
    clear s127_33
    have s127_31 : Nat.Prime n127_31 := Hex.ECPP.compact_sound n127_31 0x209cc898c0fbcbace549168b4485a53c21e5d2b97a86e073 0x1e862d78b98c22e73a7002d93b148e45c2354249f6f14aa4 0xbda93fb8098dea5fbb60388d8c6ba7d61b561012e18ee4a n127_32 s127_32 (by decide +kernel)
    clear s127_32
    have s127_30 : Nat.Prime n127_30 := Hex.ECPP.compact_sound n127_30 0x0 0x9be58ad9805b8332e339ea52864f1fdd433f666664803604e78c7f8c0 0x7807c7b10bdecb4354bb733c0f254f5a394c4e382a01c971086556a08 n127_31 s127_31 (by decide +kernel)
    clear s127_31
    have s127_29 : Nat.Prime n127_29 := Hex.ECPP.compact_sound n127_29 0x0 0x1224a6e92827aa74b16ace55a0837463cb3b3bb33b781cecbb013dd705859b902a29963c63 0xa0388c360912a5aa57a9bdeec440cc50fa183ab42629b89ee46e0456b795985c31da5e5fc n127_30 s127_30 (by decide +kernel)
    clear s127_30
    have s127_28 : Nat.Prime n127_28 := Hex.ECPP.compact_sound n127_28 0x0 0x5258a8e1ad372264a5ef78571f941a27410be80e37912602fa04a3043c2ffd3aa5ea7425728 0x76551dd50c7e4371f648b40418f490894e598b653a299aa3ab649d2637686f11c67ddc409db n127_29 s127_29 (by decide +kernel)
    clear s127_29
    have s127_27 : Nat.Prime n127_27 := Hex.ECPP.compact_sound n127_27 0x17d2244a5d22c14bf0ed0ef1c73dd1394dedf18bfd26a057e364e953dd0ec905d9fb57969bd6c818a 0x37263ae9f13f583bf6231e04db8cbe4ef03deca5385f0655898a4a129d807120073e1cab05e2e92d8 0x12bc8cc49f9762ba7360835b5e1d4aa39de51ccecba0a40f36b936b7c759de4bf23b13b34a380dc098 n127_28 s127_28 (by decide +kernel)
    clear s127_28
    have s127_26 : Nat.Prime n127_26 := Hex.ECPP.compact_sound n127_26 0x5fc40af0df6ac221f73651a638e57abff322669f153a2cd7d7f3d7da629f8c2f5ca2d066a3dbc9fac60e3b 0x36bd89426b1d55750d78697f15f244ff6b894665885450e778608448f453351303f65cf961dd171e7e85cd 0xde1b33945aec74c79d81d6bd9efc586c5e007a24aa4f9af71dda0e8f463d90636c80168d9ddaea233cc1e n127_27 s127_27 (by decide +kernel)
    clear s127_27
    have s127_25 : Nat.Prime n127_25 := Hex.ECPP.compact_sound n127_25 0xa55501f673f5d4d0b781aeb117c94d6c7409db80fcdbffcf504c06954ab72e223f91c39d05d070210b8dcd69 0x3d32844233b80dc5419415f58b2f05a29b2d98e914f642821d2ed65496eb1dc77a403226744594afac04fd06 0x712c96d65845ccee77f2e2530815ccf0e1cbb1d39f2edd4245488e7ffe879f57c0c68a20184a439b8bc2ed15 n127_26 s127_26 (by decide +kernel)
    clear s127_26
    have s127_24 : Nat.Prime n127_24 := Hex.ECPP.compact_sound n127_24 0x0 0xcf6245beb0c4335a8e9e642b4efc5f2dab9a98a5c5bea7a3b06584c5f44ea95eca0581bdacc344869342013e7a6 0x10c2b09e504d66eff857425fb1bccecf3ca68e4d7f53b6ab68595aeb5be620d18d132abbbc85139e0167b56942c7 n127_25 s127_25 (by decide +kernel)
    clear s127_25
    have s127_23 : Nat.Prime n127_23 := Hex.ECPP.compact_sound n127_23 0x26e7c1b02b19f92959489970c3e5c50068ae5c9a841b897b85119446fdc4a3fdbd16d8bca52b2ec58c3eda7c6e1a224 0x550639d3e2a2629574957ca15c9f02628c4d95811eef593ec6c10c839f043233d5d4ecf424e42003eb94481c80c1df 0x141afb12cc79fefaac85b6c7f61d3133f23427b761c8336fe49f478e4520ecded2657ada86253ba92591b5edf2677c6 n127_24 s127_24 (by decide +kernel)
    clear s127_24
    have s127_22 : Nat.Prime n127_22 := Hex.ECPP.compact_sound n127_22 0x1 0x9d24365ee7344473e31673ff5df0b9b9030836e0306f3a58525ae294ff5495f91b5c51f3c734754b55c7c80f68f345b3a1c4c57d 0x837cda7389e9a09c9e1365304e65c2efc4b274a470314b75205422a72e660c90b05df6dade9bcad998407142c78f16d6d034c91b n127_23 s127_23 (by decide +kernel)
    clear s127_23
    have s127_21 : Nat.Prime n127_21 := Hex.ECPP.compact_sound n127_21 0x0 0x759dd1381ddf641ee4c92bc85bb3b8f6de3ec1a05ebf52d7eac60c5f92ac834e550412bb3b447019a2c34697b0c0f8f77031dbda2 0x152d890004670dcd108eef72085402713c2143f6405754ab508d2136e571d8a27b3110b9d3517df3d5aadd2b3a574bb973fca68e22 n127_22 s127_22 (by decide +kernel)
    clear s127_22
    have s127_20 : Nat.Prime n127_20 := Hex.ECPP.compact_sound n127_20 0x1 0x1ac732d627a305fb8ca0bc96926c80bea21d57986ebd2082045c671c287b110ca142f316e6ca02f25d225e37e1fcb14fa863f563baacae3 0x1a57036d030d9d8efff3de7298b6e6d5857f67bb57912b4f99b88a4fdec9c2b0c89c80f7a86f97b23e84c3d6c6bd57f675ba13d7245f25d n127_21 s127_21 (by decide +kernel)
    clear s127_21
    have s127_19 : Nat.Prime n127_19 := Hex.ECPP.compact_sound n127_19 0x0 0x3ad92bee29192b736ba3ce2eddc0f4672ee2f89c9bc2fa6b7daba46ec6b850ddfd927aa2a9e38e0555321141bc08caf144d167f7b7e45d3e29b2 0x13e7dceceeb65f9cc939fa09a8b62e209197785f160672f659ab904f9ce76ba7bf4dc0a121382be5a4a039eb78fc361cee1e1ad023f2bb636fd6 n127_20 s127_20 (by decide +kernel)
    clear s127_20
    have s127_18 : Nat.Prime n127_18 := Hex.ECPP.compact_sound n127_18 0xe484311eb77fac98c02962402db9603746629590850e93f5395dfde84f5b1f7661ff1b0454c7764d79cb592f6f9f2100fcd4c201d8297efa4e1b4d063 0xa4ad6353cdecde6322971918526f6879e61fe42caa5232dd180549feb3b0f00f2c529e5b0878e55bb1b6c4aae36e767a35cece225abdb8dbe76ccfe95 0xfcb879b7887299339762a1e8d11b0df6817c86d3dbeeeb47f7f707269a5986ce7aab3b3eef169a2b591cbf53a94c82cdb7d4b7ed1c11849e12ad6a19c n127_19 s127_19 (by decide +kernel)
    clear s127_19
    have s127_17 : Nat.Prime n127_17 := Hex.ECPP.compact_sound n127_17 0xca200000 0xf1a6e584a646cc9135e1f93e1f563744884f0322e91718016f9266a552a3b84a8f21eae4439ec4e0b5e23e0bbe9c0b3bbd865650e794f26fb18badd1a6e 0x142231cd824817a7d39ad4d912fbe4a2aefa2c7205b99e8377fbc0cb35bd2d7921eb5a9764890748f88db8a0a6f7abb6ff269bd15463a6510b1564a43dc2 n127_18 s127_18 (by decide +kernel)
    clear s127_18
    have s127_16 : Nat.Prime n127_16 := Hex.ECPP.compact_sound n127_16 0x1ecf709a10bf1ea90a0a428dc9e77d43b3adc7ef8579235b2ea6eabccd788943e8f3fed61dc80c6df7d71aeae99753ac6ccd60aa5be3b01b223c342947bf27105c1d59 0x181852136529b0f49d76b9ce05b1fd14de4370f2030aad0af6cc53b3c842eb5e54f8b27b6aa42d231796a1e002f71bfd77b0b956d5666c9d673a5cd602cd4f2cc1b949 0xc16ec0fc5c521cf221bcd81ee2a5d05406872ca5945542772ea80707ce3d6252958805db6d4281ca2b19dc3394a98dc6b3b6413163d1ec1c6e9e649c54b5f51f5ba11 n127_17 s127_17 (by decide +kernel)
    clear s127_17
    have s127_15 : Nat.Prime n127_15 := Hex.ECPP.compact_sound n127_15 0xad8784f287ae36624ca9ae21d711d104f3647307ef96c318ff0c03526a6b597657cd1bd5313d96134801e39a3164390a6e3cd7770f858c0f817a498bf3a8a9f2a1bada0 0x302a443870a70df17c5e8c43f63abb693df354120eb866a9a363fe23d157fe4d271956bd925f78af603d5a52c3d228ae36ac8d112358f7c56a1cad8a32c89a0e6314fa7 0xaf3f0b41fea0c9bb2284e46cc393295a3cb13c497f0950f22eef239641364f14d223e739ef893555f10fe48f2fcb43e17b6685a5c912dbf37275517e8d374547bd4045 n127_16 s127_16 (by decide +kernel)
    clear s127_16
    have s127_14 : Nat.Prime n127_14 := Hex.ECPP.compact_sound n127_14 0x1 0x2c6972901f76ae740ded405c12988eaed78e7e8c33d96c26b1564c1afe1458f2261f3df844d99942f3d887e37a0d994f871c653fdc8faff1337406135c0ea6ca0545dc3fefb6d8f6e36a250 0x17c5b3770bf5af6f8b3a07ad3b9494ae9b57000286026305ff0d9715291e7b6a2601f516d7843b2a2ac3d14abf7b766e7ffb7fba1d7c29ad69925a62c30668b74c0835ab577d6465a466363 n127_15 s127_15 (by decide +kernel)
    clear s127_15
    have s127_13 : Nat.Prime n127_13 := Hex.ECPP.compact_sound n127_13 0x0 0xda6ff62e0559fb3bb7c3450f6a0dd245de991b7043b50e4fe68dde5173d87c7b336ac593465599977e486bd26a3a5ce5fcf4b8e953f30979c3f31242e9c945c43f2bb07b3f18739a6fbc02ca57a3 0x713c3f7c2a03860066d6569c43bc55c339176913826916b195d8bf53bddf0454c303b5de52950006fa472760a18e88249acc24b36c98e51876ace719e2f7d918976b3c6fe097fb324dab89096fd9 n127_14 s127_14 (by decide +kernel)
    clear s127_14
    have s127_12 : Nat.Prime n127_12 := Hex.ECPP.compact_sound n127_12 0x0 0x5deb08b9bcbc2375671fe9b3fef10681f31f6d60ef21785c2e40f2f4ce5401e3317236c20f2967870ab969567eb0af012531bd4fa44c0af9b56bf6ffe6f4359aa233c2797fb0e2ad07423c08ff65be19d462 0x4e2edf1fbc28619693a61c8d794fe197fa6c816573a4f2977681ae94ad32aee57e920922432aa3fee956a6e1c210246aedee986858483e1262ebd9a04153a750a37fcbb62fddc6e692c1126f73e425d8d85 n127_13 s127_13 (by decide +kernel)
    clear s127_13
    have s127_11 : Nat.Prime n127_11 := Hex.ECPP.compact_sound n127_11 0x3e6419c47ac6a5139dc81441c46b1bc574db7c85b49cc92625c1fad048c3101fe6375b76881779d4c99bd7eaf1028156b710965188e5e9264b828e5f395e11564ab2b0cf8e3a8c050016fa4ac0991141eed2d0c0528e7df 0x6ce147ada202a403f062bc0a30ceb49828eecce5456f58c773baf543bd8203e9b692c02159c5b28469fb2680f85781d2f77e622915021977fd9f0aec2e03d709b777b1df8db0667f03ea28de8691253539254eb23792b54 0x8f7d64fb8c0b3b8b4661ac45a4059d779468bc380f58f46bfefdab1f2950ea75d1f05fe042f809483cc12b5e4cb5697eae5993ba09d2f7e812fabe80ade5d9c9b78263b477e1081b08b706c0ebe0b133c726e495bbe3410 n127_12 s127_12 (by decide +kernel)
    clear s127_12
    have s127_10 : Nat.Prime n127_10 := Hex.ECPP.compact_sound n127_10 0xd02775d6239e7d3c139c656af2024c1687e9db55e405cdc68cb4b6044d87511ec491888ab255840e36aca44858a494704af3267b282c4b76003dc6f60993839c7c96ba083149a2d1f8c63875f2befbee7ad6839c8c8a25de0ac8f 0xdc6cdfefad0dc36d289464bb4a3428fe18f85e2e7a68755de50eeeb9d08ed971f712a9567dc7900abfc6030b6658d94280e60b44a26acbc14e3c8252aeedc16d5659f764f7292c4c402206c213ef061b77e076bf12e1f06eaf998 0xdfb9382f47e3057aa44f41cca78c796da1c3312d7dd35df4f5cdc0dea3542e5c7152b5ee5e57265bc87b743c1b90f41c513b3e1c5c402d21d8350d7f133c6208880b8387790c9b3954a7e3e91a7e469dd408f67ebb270b3edd514 n127_11 s127_11 (by decide +kernel)
    clear s127_11
    have s127_9 : Nat.Prime n127_9 := Hex.ECPP.compact_sound n127_9 0xb7598f85553e8150d6e950717c6fabbc466812390abb52613f1ac3183e11eaea5c8db5db699ec47a87a28435f72f95687e2f8f6c6e6b4e40a8501bc3e1af13fb9dd74722c880218495660990ea9dd45ec7cc0bb4bddb68957f5a59d394f495fe334 0x454cc9da966cad5674d62984a8c5f9fd409eb005d9b363b85dda4be136931491f6f0469ddf3932e179093a8e868ce4cb39443777734c5275e6133a6f31bb4f976a5ed8fc0293bbe0abcdc44434c27322745462e1ec0014918da9e236cb35b85cc36 0xe91374586948727952430ae8ac42ba77f047e92476a4721c3276fa617797542ba9735debdf52e1c29c06f3b3a5d508bd334ecc331d729d7c515d581bd4773d9e360e891ce7ba0032247ac2944e9926700941aaf0209fb1702dccebaa102bf0360 n127_10 s127_10 (by decide +kernel)
    clear s127_10
    have s127_8 : Nat.Prime n127_8 := Hex.ECPP.compact_sound n127_8 0x5a3006b5b7c8c0e8367a040210733cc93454a6154d7163a59bf9b561cccff54186f3c39785135c1b38d060663fcb1e7a035bee6e4d708c6deeadc4b1eaa76986afc05050f507f13b35fac810f2f2d1710a045e2248f6e2bd84d2da895834622d3f8 0x150e71f9d794460dee981809ed6e4b5bfa48a4febd6eb7ce429d029c3d1f0f6cb0a51501494c15b0e3b01560d4977f11511ee866050bd1840734a21bbbe79277fadaadf3073c9fe0b56575c2677720c34f03bc6b752bae84e21f5288eed7811938f0 0x3b098e75257d253a803f342512a697fd2b6879e52bac80c19330dbf66450644e7c15e56660f8d1a335b17528258627fc61153df9e302f2298e38bb2711a0db389855f7df06123d932ef69a902ea717bf7fd8ba30d0a3e7ca2896ed40d7041e5b84b n127_9 s127_9 (by decide +kernel)
    clear s127_9
    have s127_7 : Nat.Prime n127_7 := Hex.ECPP.compact_sound n127_7 0x261ca634aaabd3a432ac7a2455d5175665e2cacb9c5d2693317a2d27d4c83662bfa5422e5b774aa3683c7c2a6983d088e10d0646ed761d877621b8716352fd3d66f9defab22c35a2f92082f3032de8ecc972ce157d42402d82b1d5b2359e9dbda4dc5f 0x6659fb0387e82301db0ed00af52cd1488165544d257956fcb5e0311bd20ade738d17ebfccbcb544c90a3f06fc3c2fe301117ec49d1d3c894bf65b9302f75baa9f4819404e31e590027fc7e6db46fb505f8b360e9fbe30ac73c325f23ed31d91f0e9142 0x2e9bb4de1a8165e5c1f43bf03f34140ff0a649bb08e8f5a6ef65d5d11ae598edf3855a330e86294e23a4e65946bfa3751480ac5bc1c0c52ba9b131a88aaf57a6e97650803fa704ab50e75de02183a98fa15b4e0d1d7dae3a30acb0c8355eaa3ab6e151 n127_8 s127_8 (by decide +kernel)
    clear s127_8
    have s127_6 : Nat.Prime n127_6 := Hex.ECPP.compact_sound n127_6 0x17ef5a81397920563e2ffe5b7ac1c305d99c2b05d603de33a15912dd2cb6bab160c624ebefa0d8f79ba1a822259aec3ae48f8dbcc994ae9e1d9973b13ea457e8cf56025c28c0841ac43ef3fc404a19c7f5dd634015b07afe5f9c438144f0bc2b742abd11 0x157b1b95e5ceb4121dd01bce4ab0ecb42ec3eb906729bc9bdf2d6d275acd1cf375d9508ff70c0985bafa3ebbaacc388e6790818748528fc2177a94a7aff48ab465572c52a0517369aa966fa463f9d4c7a6811320f937c3e4f5f96475f7b170f02ee52eb1 0x80df4ba7d23381b92e3d1bd5bb25dd0161d26ead882756292c82a8a433e2b3ecb78cba46b5cc70d0f56a7092e137e4fd11a383839d1b1491d14f181c988aa0633aa05c0a4d81cf881594a79b72a5f680fb0a80cf15524ef225f304786af1ead4b9a7547 n127_7 s127_7 (by decide +kernel)
    clear s127_7
    have s127_5 : Nat.Prime n127_5 := Hex.ECPP.compact_sound n127_5 0x223d1600000 0x99450fc6b282275155e50b2bc4d6e5f9672b441edaf8e18000d635f8454cb288ee009129e41fd6bea757cf8aebfe1b7d1fa344af756c69c634a22850788cec68603b9145d645e8e9eaa076f54af70179a67514e97299437239f53ce98490287fc7b68a2396820f35f2 0x856c031a1518ae7158358f4c0b0f559b65e82dda5aa8a09e16c4d0dfabb6ad488bd41ecb30f8537ee0ca9873aeb847f31d0d37e8793e38c3e6c2efaa64069b11abcc90a5c48aa3d633d7a4a31d02bbaf02c2181fea5cf74bdeb8b4cc5f1714155c8e3d8bce6424c7ee n127_6 s127_6 (by decide +kernel)
    clear s127_6
    have s127_4 : Nat.Prime n127_4 := Hex.ECPP.compact_sound n127_4 0x2b0c1ebe0075cc371398dae4ed6f460776edb1b88be2a549e96416503eb385fe1c771059b40bec1064892de9ab091dbc5f8f9393b82ab97caa83fb48e7ab0c4fedf5d1baee1559433e98e8149e73a2b2f330c03d2c643587b3b1085bd1d01e66323797c714403334dd274e 0x24d2a6cd17d6df3540e5eb0bd252efc9be4c98ccca4109d42a7119230342217afd492b032e2476bced62b81bbba6f4c893e59c9260c72e33b4037618014a774b2233c45a43f9f39fda0e3bb19aa9e96b6fed6d977be1b7cf5fe56d7fa12f93effbf3bddcd1e3a980c144ba 0x24d9456e63745d9b352c3dd54ac05d80cd57bb1585e6ef910692378b98318c5b6d0e5b41b813393a15e343c72728980da056d7febfe294eae1288e24670e1c5acce15755250478826e03a9b93a80cb435408db5f4ff7820fcb58c46b30a16cab38432b19a6497fb17db545 n127_5 s127_5 (by decide +kernel)
    clear s127_5
    have s127_3 : Nat.Prime n127_3 := Hex.ECPP.compact_sound n127_3 0x0 0x85010ab645b5e4a0287e688e247c3a0e1f3cef84c426b344a7b499e6d9104c01b341f952923dde6344fc350a37ef3de9b9c8cd8629e83e5cbe15f80969ea517dafff079214175b978da574b9777b5013817fcae12218eeabdb263f418c62168d641fb20afb1f554026ab39bbe8 0x8078c259c293730223df23a081769c887e17bb758e0ec430f4caa147a045230e37044d36c5c527ad0f4506c59f7b2fab02233e937dd002ec6ec7fd4bdf3559a5394ae6f2ff5bfea23cd7ced36505ea178ece3d1acfc64c4bef20f8e7e61e280db3331e7e9b3423f572545dad45 n127_4 s127_4 (by decide +kernel)
    clear s127_4
    have s127_2 : Nat.Prime n127_2 := Hex.ECPP.compact_sound n127_2 0x12cbb84b65468e61dfc84021e2783d642885ae3e10d8c2c030ea5d82016d21dc185eea4a917516ac123a7ba6884a3b773d7a8b0a8bf9371ace5da03bce7e400c138289c6c8fdde060f245134fea4a7b0dfa6d10a1685c605b3dcf6e0d3af43f883cf0f5ef28ab133553d1e57d3c39f2 0x12ed5f29f5ac3b41c31e2227f860e0bd4bc966225798f29f3fce16452b8d9143272dc865bec9b057f652868d27942fb6261c4ec237ea6f962c57a832be25fd325a409bb3730cee5d8fd7d8ec3abddf60ffd3f0ac78a5622f8a50b7e88811b01b2ed60cae214a3717caab21f03b2b576 0x1a290f961fb0d089952d872e13af85478761b8c4229a85d38fcf1bdf6e31ba6e81a8e0c983dd9e3ecec0e676feca2c0061fd7f93ba98d2c07ba00ff73c57fe6ec09744b8e93d135244b36d2f351f9da7974b61a7e94a1e749c04a042c7b0c49dd3ae813004a4f745540c347be02e381 n127_3 s127_3 (by decide +kernel)
    clear s127_3
    have s127_1 : Nat.Prime n127_1 := Hex.ECPP.compact_sound n127_1 0xc698ef2e5691e9a749c5e473a8f72354c2d0b8b2851fc30f7e401485f1567d3fd147ce38b81207eeacc4e279bd70b9503c081b9a98ee4c3699337b95b3288da82894d8d629df90ccca246bc059c6a31cefab017969cb1b30725bf977c2e5181f95a066a548d82b624eb8e99c9343958176b 0xca0d1b2f073d4d1caeaf91d89203923c9436bec7c6b715ad6a117070616b44f11ad1c243211cd80ae233e223fb39e6870be6e9842e9754ba40d4d99f92155dc22f7e05650605ce516e046f364e8c1723ad5f2b148db8eaecd2360451ab3d1b169360de3b42d2dedac51b988f18c242a419a 0xac449cb911e394ff71ab696f0025162fc7784f632d8b6251ab86df62902ba5e670b39fb9fe9e53957cc3326ae97b6e4d46a2ec13bdc34b73e9f236abafbcb09d73617c18d18abab6ebe77fe638ed5993693b887c1cb22e3bb652625b8a951b9d087dfad1ba6a8d6cbb788ee31c105d33b74 n127_2 s127_2 (by decide +kernel)
    clear s127_2
    have s127_0 : Nat.Prime n127_0 := Hex.ECPP.compact_sound n127_0 0x10922795741494e3f3b55a043c9cf5cddfe122c984c318e237e3e0000b0b456bba3132499a8bea7cf01360c1af275f67bc8a3b77a68448921322aa269c565f78c95a453e82b843c95ee4204a3f4cd25f9f20be7d673f16bda1fa1bcdfe078be5687ccbcc302b6b0f622463090931617c3f828983bd3b8a4 0xf0d2661bae0b198e3728be5d2f5f4f85dc761d916b72f1ec975dc155ec51e93a5a682e4eaa1cd4e0000816dd6ef5fff995fd90e435813b86af82319778fc94bd414e2a726645afb24ffe9c2f635cc4b10554ce01267cdea2c3386593812173b84f40129c79608a70841f8ef3d34e3a75b394b89d2d910a 0x132397c15f4f6518ee0b1c1d8d69c01a1b624fe9e9bca9b07fb2d9d7079fc08c131dcc8bd036604fc6c219672c6710989247a267c7522b1c32f51ca2c341bd6ed22d83ccf44c2262d51559087b7ae3edc8a12f36cb9ddace7ab75749a5a9206e22de6419e84dfa4a6a270b1c39a63aea116a7e24e2ce46d n127_1 s127_1 (by decide +kernel)
    clear s127_1
    exact PfA38771.pock_of 13802651106711802536344050306133362992649963656229914863058580142142610482430817949922104531639351381921564573865712490763569228376295661814770390189505137031692781919527713285374540164408571278055683171593020170233128086464775974520546386806644011091046992108509661969860784773011026549144242383 164489566 2 981 [(n127_0,1)] ⟨s127_0,trivial⟩ (by decide +kernel)
  have c128 : Nat.Prime 9924106145725786023631372170109887991715323868829308786539119122200536936867758105993993158248693643601604928609447280859006275202556580844819910546254193525787110200140425852184294378209762748922036200375381502397619094168173925680272852113977043974462787326018446956329904251794928088824310232423 := by
    have s128_34 : Nat.Prime n128_34 := Hex.ECPP.compact_sound n128_34 0x0 0xc9ac662f853fa8dda458f6209e5ce592 0x5c006ce110d8a826a7589fee9f6a7ae8 0x1fe45e802d5ab176bd30e64ffd7 pc40427997832128853470916555112407 (by decide +kernel)
    have s128_33 : Nat.Prime n128_33 := Hex.ECPP.compact_sound n128_33 0x30a0f563e513e2217099b04327fb1bf3a0 0x19c146c334a2e0f1f4c21c2082906978a7 0x1c45477219338a2c37fed12489e18df6d1 n128_34 s128_34 (by decide +kernel)
    clear s128_34
    have s128_32 : Nat.Prime n128_32 := Hex.ECPP.compact_sound n128_32 0x0 0x1205480a950a9908e70e5ca05284facda7e570c07ac26c353084d 0x12b1b86b1105bd37d143d103139001c00669171b39fe2a7f51f69 n128_33 s128_33 (by decide +kernel)
    clear s128_33
    have s128_31 : Nat.Prime n128_31 := Hex.ECPP.compact_sound n128_31 0x0 0x39edb018d3a7de74fa9c62bd3cdb0f4ce641c75a4789ae2404cbcf7 0x591ee868aeb413122f6a04fa0b1d370a2bb408de6c9557a23d7fedc n128_32 s128_32 (by decide +kernel)
    clear s128_32
    have s128_30 : Nat.Prime n128_30 := Hex.ECPP.compact_sound n128_30 0x0 0x2b3caafc726884ce500a198d9bcef636d8d0554a59dfcf511cd15b076be86 0x5d91b060af7fa91bedbe34cd850aa259191011faf9aabb71408c064221804 n128_31 s128_31 (by decide +kernel)
    clear s128_31
    have s128_29 : Nat.Prime n128_29 := Hex.ECPP.compact_sound n128_29 0xad891d40914a0c96257611deacdfa7ea580697e01873da871d9ac0c37004d3 0x52621764df934ea52a691990414bb72a645d8ebed38b1216858b742de4c1e3 0x77f559c07d21e2569e6ca52611396d4a6ad1ecfcd04b6e4fd4d33a7919dde1 n128_30 s128_30 (by decide +kernel)
    clear s128_30
    have s128_28 : Nat.Prime n128_28 := Hex.ECPP.compact_sound n128_28 0x3c11c60168ffe9cefdfecf861b43a3dfdf57db086258460793a484daf3567a8b08 0x22dfb9ef9b70bc438c1f51be637eddf763e88983c86871e439676a0b6e96e8e7a9e 0x64fa5b0144c34a29ab56dae385748289c52b27a051e764b2a833c69b29acfde36 n128_29 s128_29 (by decide +kernel)
    clear s128_29
    have s128_27 : Nat.Prime n128_27 := Hex.ECPP.compact_sound n128_27 0x62b4192d287b24728ab20cb17f848d05f3d75ea6eacbb7663b022f645696b8f2f5fc5 0x2daa8808b6a35fa9f92a4925a0ddf6c939bc47b79b5814f2d68cf083f4470e17694de 0x5f9cb79c09d27eb2ccac8433ec8ec8d82b5615bb739f9961fac53d22d379a1b393477 n128_28 s128_28 (by decide +kernel)
    clear s128_28
    have s128_26 : Nat.Prime n128_26 := Hex.ECPP.compact_sound n128_26 0x14c14728526174308b220e841a3da49fc3046322eb325b7f8e62c8fa094c06016f27e50 0x141c37604827b3ec9240c1df5632f4217028639c1df9d2815cca5d5cf9ddf09e02c9a7e 0xf1f971e680f086f992179772597dc1d3a7c595682aa1484a97ec12ba15516285199c88 n128_27 s128_27 (by decide +kernel)
    clear s128_27
    have s128_25 : Nat.Prime n128_25 := Hex.ECPP.compact_sound n128_25 0x14eb861ae14a95e706e71b03f4e02e18883f12db8082fffa31e4ebc846fc8ba988ac7980746c 0xe0da1e23cec5950ccc8ca8ab5d5b1a6493970558277e0cb2c9c4ede13e898e92336534c050b 0x47566becd3047858005bff3186d4d14cad33ab5f18a34180a0d3c4147771038448d606c9d2d n128_26 s128_26 (by decide +kernel)
    clear s128_26
    have s128_24 : Nat.Prime n128_24 := Hex.ECPP.compact_sound n128_24 0x2096c25bdf000000 0x5ce3f81c38eb94ca271046bcc43bd2728121181d4406013689de7f6eb18e7044d62a9dcae37913 0x3eadbfb3f756b8152a73046e0b09302387c96b57c0583000694469149a5fea1b420d28159d18cf3 n128_25 s128_25 (by decide +kernel)
    clear s128_25
    have s128_23 : Nat.Prime n128_23 := Hex.ECPP.compact_sound n128_23 0xadceb1db8d997021a6c2316c8bb04e57c8c207d8bbf98c9bbd3cc01445c67d0c1b301b7332231ae 0x14deff16f13897120244a1b3e3e481f2bc19e43fee421d6beec0560be37ade44354cb96e43c6eb3e 0x8b8e3fff883de60c9783f0e0ac10c328557e72016a3ac286d2008ab90e435ae402715d55ed465af n128_24 s128_24 (by decide +kernel)
    clear s128_24
    have s128_22 : Nat.Prime n128_22 := Hex.ECPP.compact_sound n128_22 0x4e8b97991fde1b2dc1882ece299a23b3dfe44a1ccf3b5d4acb9d104675276042295cc974ab249f6 0x24310d6b61f63a0b7ca40b4c20813d75c5926d311ef9221597290becf8783e44e0fcba579bf7746f 0x2f1f33478c6656f4c1f73936d39d4fdad31c958f5613aa69e0302a219aead70d30639d7465bb559d n128_23 s128_23 (by decide +kernel)
    clear s128_23
    have s128_21 : Nat.Prime n128_21 := Hex.ECPP.compact_sound n128_21 0x7f75d02bdd6d0df5d55fb9be84e5638d69681f0d7088a2b6030c6366b1b1f88499f106aff5c5f86199b0 0x133fb9dd964708d2679621e3eb9d10df41456dc4aafb8d1f4cc26de839f4a4683c2a3fcdaf29cb2244d65 0x408d604c0ffa68007cef6054c001957b1ebd343c34fbb8787c20a1d3b07a34dba52a2a9d7fbba01b6aca2 n128_22 s128_22 (by decide +kernel)
    clear s128_22
    have s128_20 : Nat.Prime n128_20 := Hex.ECPP.compact_sound n128_20 0x1ec7983f7cae5d0417102d28f21b50f65bc66961e1c6fe6d7c884e32b02c9c52a7163e0bdbebc19979ac1d41da55b 0x18d278c3013555ab22776c7619586e9b26ace929a2c56702b3839f9de5fdcaf62b29f35773c4d05607263e37df502 0x1396f414215e00a8312c66540874f27c1d159bed4c1a36b612b227bc9c9f4893642ae260944165b40636d9d854ab4 n128_21 s128_21 (by decide +kernel)
    clear s128_21
    have s128_19 : Nat.Prime n128_19 := Hex.ECPP.compact_sound n128_19 0x1ef03bc68080fb3ae676a084922af907410b95590503172959eb029244d9aed052c5bf34604dbb87fcb1ec6e54533c43b 0x1b3500b180c48329a92796f3d50db61268dd813f17cfaf4afa8f1cce369e52e77e4ffc25c5038f09dcc605dd8bafa2eb9 0x519c85904de94c53e86815aa6fabc2af351bc096b445d6eb00c9fa4b06e28cc29c0bf125c4619f592c793cd96453ab64 n128_20 s128_20 (by decide +kernel)
    clear s128_20
    have s128_18 : Nat.Prime n128_18 := Hex.ECPP.compact_sound n128_18 0x10c5c40124159fa88a0d922e2b3e52a141bec250a3368d3dc156b40a98ffc35f49489ab59599e572c8ff2c7e504f0bb087ce 0x1589a0b0c4f454c339665c24b2489e38c3c3094908cc05f69e9816d54866907f43aab05d9ee3c74823e871433d0c8480ec20 0x172297e7244e20f18c722b989c2d2a4c49513606dd971138a52fd2796418fbd188fcea97223b37afa3d0969ff4afa5e9b27 n128_19 s128_19 (by decide +kernel)
    clear s128_19
    have s128_17 : Nat.Prime n128_17 := Hex.ECPP.compact_sound n128_17 0x0 0x1993f46c2a565a5bf6a04932a0c46ecf0fd793d48f26be95d3607f2b7a6b27c532d8b7aa7b093a8b6083d89e60d2ed060f954ab1bdfbe1c 0x1804f95f74a4861bddc6cb47f1c8a874533649ecc3ec779c7a6fa4bdda49584781d73a878b18a4112de7317515ff5ecac8c710c1720d626 n128_18 s128_18 (by decide +kernel)
    clear s128_18
    have s128_16 : Nat.Prime n128_16 := Hex.ECPP.compact_sound n128_16 0x29f749776901c38c5af2d1536bc8dfc69836267b9521ddadb367b1e508c2de9ddf29687974be10edff4fc7d926d54e37074e8d2ad4e29f1d 0x18dcdab5b3826e07922b9598d7f809a93febba0b11be340ec6f6c462ee65ed514b2c75e7c0b839b582b24e966a1d00738babd0f4ea72cbb1 0xc31edbce4a089981be9448b053da24b7ffc2051812e0cc551705fb591b9e0ba9f9a7c500c674b796e9cb34e1f54bf6802bb77e59606cee02 n128_17 s128_17 (by decide +kernel)
    clear s128_17
    have s128_15 : Nat.Prime n128_15 := Hex.ECPP.compact_sound n128_15 0x1 0x6504ccf05df0b1cf0108590b5bdc3e199c07ebabb3d67e51290beaf77cfaea551d7ab5b44f0e64ade714ba6639fb7b6a2ee885fc1d17b379b1f7e 0x530ea2400b4c8d1692651ab5f75e2fdb2699bea4e67aae3b4ef610e6fbd2f440006f2a972b515e3c7aa57cf57b750f5a02d2992149fa36bfab032 n128_16 s128_16 (by decide +kernel)
    clear s128_16
    have s128_14 : Nat.Prime n128_14 := Hex.ECPP.compact_sound n128_14 0x1c714f35ceeb26aa03334d558627cabc901677cbb77ce6a1ff79b271b724eda5ffcd3ed799a19f34d62c797b5243664ea05b75ea9158b70b5016fa12d9011 0x1837ab285e64fb1a92b351ab873aef52634aabb64ef9466cbb8b33cb6bfa487041541eac2e6b037f3d1e95ffd2219add99306f3e3c3377f01014ceba8b729 0x183e7349ae374c9c2fd578b9a4d13dbdb975f44ca37c0c4b91c57923ffb9eab9d7e56dbb82865c25d5f3d1a79f4a372a73980f69a1112646a0719ddd06285 n128_15 s128_15 (by decide +kernel)
    clear s128_15
    have s128_13 : Nat.Prime n128_13 := Hex.ECPP.compact_sound n128_13 0x1316b74b06720bc438f0f45fee25e72313537f53931566d32e3bf6e27de6a452ce1d48587508657cb26170ee59d47cf7839403dcaaaf899878e28b075f1e2bd55 0xcdedd987390c0680dcc9e94173825c278f72124e1bc35a438c5bc38d4ed98ec1889f02bd179226f3a2d2d32ba255dd79f6f99b01ed49f962501d86b056e6da728 0x41102b66bae9951cf1187365975d6aef9df6e997601194ce639fbbda37d798f000aa9f3bf5581aa7278e41b74e951fecaf8b266a85ef1be595c574ade22721013 n128_14 s128_14 (by decide +kernel)
    clear s128_14
    have s128_12 : Nat.Prime n128_12 := Hex.ECPP.compact_sound n128_12 0x113909f54239ac018f6f00242d08b5e5daef4360ea6b859f6df6bc4fbdd58ad8177b69eb39bd9e31a1851398b2c21d06866d74605d42a5f28b3fb5052efb17c5c0458630 0x30de5dd52e8277735fad931c56f8a96eeb18ddedf2ddfe4d24bff7c0e4f25010320c205dd304b5593f0f615eacfd7d78fae9319d0b851617c22de3b811b2ddefd2322299 0x5fd519215ff631f2abd703f742f4957c1b02206090c9fbaf37ec1b2bcd510e70521f25becde3a43e7aec0907c42fd721a96c3293dec6901d20535a116b4e8413c82e444e n128_13 s128_13 (by decide +kernel)
    clear s128_13
    have s128_11 : Nat.Prime n128_11 := Hex.ECPP.compact_sound n128_11 0xf3c8e4e80d7617a1e35a3ff5be10e581be832e03100a0b5b86e2244dcd70de87baf24cd4376f88270fc76180c5ea3cbf596fe46357777a86f659cda687036ed8d4356cfb4e0 0xd951a0e14508af1bf25bef0ea20127fd4657bd6f47647a111f6295e703183bad272f9c9e27616d61ad63baa12b79aa385c16b01591d389468cf7d9f66b4e40bbf6d67cbaaaa 0x5de12edcccf462a95d3192a1613abd75fbbab60b4c90d10886483e15e9ff3c35283eaa10a72ab1e3a5df0902f9b2c85bc7832d70e883aa4cc07f9b44721d68c4494152d9c49 n128_12 s128_12 (by decide +kernel)
    clear s128_12
    have s128_10 : Nat.Prime n128_10 := Hex.ECPP.compact_sound n128_10 0x3ffaa0a61c35c9fa3649e795dea040d3d6b98a049af1046fc2f708d9e81808f940157f901cb129a7fcd4f8c0c764d82cf64a4220d7673de850e53daa4216f7b7fbfb4a705abd43b5b4 0x2fdd526e3cf37cd8258013e2cd50741d9f4bdbbc212762d77caaa9a50a07c8bb883f76a4f9aaa21a70812d4ae2c60f218933b098be413e1dcdbd3e104d632646a1b392ca634b9df606 0x342c96aacf171821569644c4ca4a34ebef861849cf760d743e81219798704281f7c94d1a2f799ccc305e771acf242d06ca0f1b10ec5aa131f4ffeec72e6ef94eacd63a61b8c84a20a9 n128_11 s128_11 (by decide +kernel)
    clear s128_11
    have s128_9 : Nat.Prime n128_9 := Hex.ECPP.compact_sound n128_9 0x0 0xc7abb60c35e7ebd93e702d6b307a114e95de3475a615658d72328dfb4de2f6cf7eff6d7a22601df72f43b7d84317b0a2f0f3c84603aaa98c4dce8ef12ba63b6c28df7df2637e8332471783bfea 0x3f5e90aac5284f8fa27bca16f885c11fdde4bd330e7605353b4cec561c9b9c7ba8cd6fc846c3cbf25b4bb6139f9a402ea43626199912caa91702dcd889352f8a39b5d8ec14a6ef62a6dc86ec9f0 n128_10 s128_10 (by decide +kernel)
    clear s128_10
    have s128_8 : Nat.Prime n128_8 := Hex.ECPP.compact_sound n128_8 0x4b9c7ff17fabe4b7b1cdbecfd950d1f1c3144d5a59acab94d5469cbe85ba0cbb3e4a7df308118266ebac0aff98c94aa1e6e37e273e9b06816124b39d2cea132fca32a594c57879204d47f3dc993a660bf24c 0x1da2decf3ceb1ebaba1b98085e3ca649b38258fa9bf86302f31fd739505f55de7cb54db4feffba4b428f96891138c6ac108637876822597bbc65a00fe7c3def2291adf5bdeadba1f2ddde6404774ed4a4a6f 0x166b017b27a1a5e4099f1e0ac4a59eed0accdc20647bbaf5bf0f1d0af2850c1f754717b9b02efb0b307a13649219ec9eaad7444fee665b75ab4aeb2336a83c53ee220029c247f3b95806fa3e5d4b1c296da1 n128_9 s128_9 (by decide +kernel)
    clear s128_9
    have s128_7 : Nat.Prime n128_7 := Hex.ECPP.compact_sound n128_7 0x48527b3990571bd0016637c1d2abda4ae00934fc3161744205f082ee031d85df4b5e9df278379fb536de23ec147a56ca5610b626ad71cb7319259cc146d7743a886970b5d865e875b772504927fb3375f69f9d733 0x5fa1e46d45c0e4dc329b0ddecb2864bda149ba7a091a8c8fb3b4cb9adffc7af895b5e1b7e581ca4aee3d5c8ffcd5adfa128bd39235cfdafabe4f4e8d180b5b88a4468b37836e10d6a70694cdd51fd254206c1f30 0x47a077a2c8b0768bfb486e05a1a362fbc7bb7408634d42c0e8270e8d8f2b550683d3b7554fb695dcee8b7303196e99ac2e5be4d21d0967aeb64e04bc6fa13f0f848a6a557348f74b5d499bd5eb64ee26a7fa82608 n128_8 s128_8 (by decide +kernel)
    clear s128_8
    have s128_6 : Nat.Prime n128_6 := Hex.ECPP.compact_sound n128_6 0x223d1600000 0x30a96e22713bc42d091e6fee51feac2f981addeec5ae5f73a079e49e4641d8d91aef08586cfa18a3e5a08c832020abdc1223fca16f8e1a2460525e4312f285def7f9b669daecfd5a3018f176e8975a5658d20777403f786228 0x197bb2c0efaa107a56cbc09fc48fdb48479b59c3263c4daed0cdc2b306081a3abcfd7883d5f01b8697f56d2bbd4f39526ae5cff41f735a7c84d7dd8aa2c78ec1774cdd222a5bdc72d598434c47ac3a9b3d16d910d8079bee1e n128_7 s128_7 (by decide +kernel)
    clear s128_7
    have s128_5 : Nat.Prime n128_5 := Hex.ECPP.compact_sound n128_5 0x31463a3 0x3fb3a0de70e53229b5ca8497bf4c55147ed9f474e7b524c7c827c2e7557818c5c88385c147b1c665ec06e3517cc09fa6e1988b16476612e1fc671a3e470535a7b8be3aefb09cbbbed2b5f6dbd90f6b9f91e07b68d95878ff5ab9142 0x192172fac34220048354ef6195933a32eebd14941d4aa21373f8ddec7505ec165cdfa59f9eb99fac1c7d618f4499b1b1bc359adf806d016ee0954c7668470d32c53b8c6469b73bd52b0cc46f2361f1f2f8006e19cd0c26861211c9f n128_6 s128_6 (by decide +kernel)
    clear s128_6
    have s128_4 : Nat.Prime n128_4 := Hex.ECPP.compact_sound n128_4 0x2096c25bdf000000 0x58707d469107c108bac50a28fcaab7faec362dd57182e7b5c4336498510184591ad0b2119b0ba3328ff1d76c24eb262284105b463b24c52d23114e3d3c6c8888002452b6bfdcb5cb6503a78d50f67bbe7a637cc32ce543cc0d76916756a 0x5c84bb3b43f810e35507ce8f0d3d73157817a8a3e3db6688d36b9cd994fcb8bdc9a7da6fb7ba8c62d04bc0240eb57f011e9552d57db736c705c36ae4431dc7d3fd9d3a256bce4468109f02d83137a301e156f0c3503c4763bfa2a813e32 n128_5 s128_5 (by decide +kernel)
    clear s128_5
    have s128_3 : Nat.Prime n128_3 := Hex.ECPP.compact_sound n128_3 0x1381935906716f5522e9342e23628bd15f1fca71369cb83c85906253ff42daa0c9374608483750eeff6a7acb8d2c23edbd10cec879fef6e5738c0d76c8b493b8fd729414910c292fc9d1a71501bed9d691877dbbce5ccb5bef738645f1122da2b 0x1eb5794dc69474991a69e1df5a0454b071a69dbac83e09149a2fb9165bd5d7a7b8851ca815a2132ce4f155866645c28646aa39fb319227f523c313df227904db1648d2d38ec39e253e4cf6bf1dbc8145a19987752fed1cf0084d158a47d3be4b5 0x1ac5cf99aad80eeb55c7703faebe69396a46ff095a501d71be2449333a22d11519e47a4ebad2085aad48428fd59223a5b9a45bd9b8401e0674de396875c8710688206036b16392d1a7c63a648933761253095ab819c7b60a0205876df5b80550e n128_4 s128_4 (by decide +kernel)
    clear s128_4
    have s128_2 : Nat.Prime n128_2 := Hex.ECPP.compact_sound n128_2 0x56cb5bceec5833dc8b57081f01c469ce482ac75b1c70c7f92d23ed002d850bf9646be30390cdbea3c4b304324856ab0e32308fb0e7667ac6e57fedf2778e1c0535d1ac2abcee1afa24a8abdc5a5cd9329f85ae7954d1c0d0cae3be420ead50eb467a193b3f1a328e 0x976d8da147fc3906e43c800653486c35670af3ebdf65203700b01e6e17f22d2bc8ce815a57058da7297d639aeca236c34699933515d17ec122eb79bd66a7d955a3c92f31617be188021abdba1a58bd55dd48761aa0c496102bf2d9697f2733656ae4d3151cbb1ba 0x11c6cff5d4f85d903d1a11c820dc763c7d422600db2874306ff6e51981ea790e5fe97fa76b4ee58e31f6ac3160be3eece8ad264aa99424728b92d4119e05c0389741ba31c93ee075d9820c8eb0874c78ec246a415578247086aa69d7ffb0b88b8ea4c074d480f1f4 n128_3 s128_3 (by decide +kernel)
    clear s128_3
    have s128_1 : Nat.Prime n128_1 := Hex.ECPP.compact_sound n128_1 0x0 0x6c4c6188f3aaadfc075404bd24dc72be6a79264dffbe79ec55c35af10875844158ed233ae0b23adfcfbe928bf7c43b4f1f5ffecb5b684a856803dd7c9824cb4089d468672d4ecead3a5294d02858450b252304a39b9863ce45ed1b93225ce255e63ad31ec07fdbe08caf10456c3d91e 0x15306be0c55bac0b0fa0c0108deebe040b760e32a33bc4ff84862822526875124df2eeb13bf07c2743f4f885f0ab895e9c45a428078c0d7c998e7a0bdef8fca3ba68480a41a07ad4e62a5a9cad137bf99a132c1ccaed56b92e65c931d2ae5c018106a0af7f9bef7f920a6fd14248fdfa n128_2 s128_2 (by decide +kernel)
    clear s128_2
    have s128_0 : Nat.Prime n128_0 := Hex.ECPP.compact_sound n128_0 0x3e5b51c15aebb054f3083d942b9a378c73d9085ed94c966d3ac9760564aefffea32a78d133007ef8a2c7e06a80a7bee2b8c2f44455f68e4db9aefccb23b8611730de20d0f5d9beafc5f718cad2cf26cecd9cfb9c88ce5334bb1cc496f74073a99479dfaaa8ddab499df4469a79dd6f46f07d261cb1 0x28999a2976a2b25d6bde479e2372d80916d3773c8430279cc82ed5172bcd9bbaa706714b504f24a2c576f6393e016d51469ac2b8475ccb0d8f8df81bb480f87faa66b63e09355fb9eec7a11c74c58ec96b1f770f36068aa99741ab7c802ca0a9a820738dedfbc8d3088068dde5ccae187648dd468a 0x68447d51bf428504af58073e48002c96b29ae4fdbd05c943dae64f016de872c99f4beed0749a155dac658c3e591f16ea56a9cb98fadaa514eba54992de60d6c19c91b7cbc1d8c9b7bb73215f514e9003c530a5c8aeb25e98978d4b4eb37bee0505b826e6e76558947caae8f4c179c46b93311c8718 n128_1 s128_1 (by decide +kernel)
    clear s128_1
    exact PfA38771.pock_of 9924106145725786023631372170109887991715323868829308786539119122200536936867758105993993158248693643601604928609447280859006275202556580844819910546254193525787110200140425852184294378209762748922036200375381502397619094168173925680272852113977043974462787326018446956329904251794928088824310232423 29692847391671514 2 990 [(n128_0,1)] ⟨s128_0,trivial⟩ (by decide +kernel)
  have c129 : Nat.Prime 7214825167942646439180007567669888569977040452638907487813939601839790353102860143057633026046800278898366783099068173184497562072258634274184074967126798693247229115502089594537982012958497518466320317672902352243069081460262443969558363486861310969434446386015410937251840391054912720575265221157793 := by
    have s129_34 : Nat.Prime n129_34 := Hex.ECPP.compact_sound n129_34 0x0 0x2894a952d6099c355c008ec684eb78944 0xdd5b10b7523e0275098fca0b809684c3 0x30e6e97d2c38edfa993c836f pc15134436030356004246933767023 (by decide +kernel)
    have s129_33 : Nat.Prime n129_33 := Hex.ECPP.compact_sound n129_33 0x0 0x1827bb2113aad4593e6f545d0ae9ec0ebd5 0xfcf62de6d471b8e0d0ca9062c27b9b4ea0 n129_34 s129_34 (by decide +kernel)
    clear s129_34
    have s129_32 : Nat.Prime n129_32 := Hex.ECPP.compact_sound n129_32 0x0 0x43da960db50bbde3f710193db5d10093ec038f 0x3d2018bceb9292e94d7dd6bfbd84e4f12a8c9d n129_33 s129_33 (by decide +kernel)
    clear s129_33
    have s129_31 : Nat.Prime n129_31 := Hex.ECPP.compact_sound n129_31 0x1d1ac52da8c105ee59a3dfaef421e5f4d51c61b2e58b 0x11ecf0130e678e69fc0178f01431c6017c4fc99a50f 0x107ce70ea78120f7f7c6b86ad166950a6ba06d02d310 n129_32 s129_32 (by decide +kernel)
    clear s129_32
    have s129_30 : Nat.Prime n129_30 := Hex.ECPP.compact_sound n129_30 0x5a33ad5e118a00cc40d26b43f53f2efad186990aed2e6e33bc0f 0x22b280b011bf08c66419c8a78b193529a72c27fdb9da74aeda1c 0x271a8fa74093e6f9a2686c87bacdb5947f17c46fab045fdabb01 n129_31 s129_31 (by decide +kernel)
    clear s129_31
    have s129_29 : Nat.Prime n129_29 := Hex.ECPP.compact_sound n129_29 0xdc3bff74dd9cda00000 0x253e28d18798541733dc380ee4453522d81d0affc8224e9b979f25 0x2a0233e096c59ea649213ce5311e55ce4e7a916afed36b9cefe194 n129_30 s129_30 (by decide +kernel)
    clear s129_30
    have s129_28 : Nat.Prime n129_28 := Hex.ECPP.compact_sound n129_28 0x24b1f0e2607543ca8c24bdd01aad93e332435f0771cab12a7e7de56d92b35eaeb6 0xf7d19d6533cad1562c0bdb088a1176f5b35d60141781b195ff26b9a2b9585dafa0 0xa6c361142d7c009b47a30f38fd097ba774b8d73a6e62f7eb82c4a949ac63d50580 n129_29 s129_29 (by decide +kernel)
    clear s129_29
    have s129_27 : Nat.Prime n129_27 := Hex.ECPP.compact_sound n129_27 0xca200000 0x53ed6bc8c064238f4fde9f383408909f934bd4697dfb18677bb1c41246c257d6251c10615c 0x199b93ab9157760cd10f87bd133971d8c6f1d8ede928121dbf7cf6063a063c235552f139b03 n129_28 s129_28 (by decide +kernel)
    clear s129_28
    have s129_26 : Nat.Prime n129_26 := Hex.ECPP.compact_sound n129_26 0x2406eae0817ed8f64f9641e7cbb988fccc6e3b8bf54856983456bee9c88ba80522cfc9d2de0bf0d2 0x21cb6eec8c0f4e5c25a9af6e2bdd58ef402082e015bc4e1a8fcf5389a6b7deea055fd0779fa76077 0x2179b985cdfd3a031a6a5bb7eece15acb69c947a6693bea229735cac3159e29630b5c66493ebd360 n129_27 s129_27 (by decide +kernel)
    clear s129_27
    have s129_25 : Nat.Prime n129_25 := Hex.ECPP.compact_sound n129_25 0x65b7a7d4ac9ceb002ce3f34339a86d4bfe0e9a0f3e6e35452b890f68670475a23439ac3954798538cf5c 0x394f8d952b9a325e857b5a9bbb7828fab9a8090867379289db732387ec52554d0aefda0e2945ef86b101 0x37358aa8c4de4fc5c71bcad56507d0d668641b60e3664c6a4045f8fbc88943ca04dbc75e96da1a302de5 n129_26 s129_26 (by decide +kernel)
    clear s129_26
    have s129_24 : Nat.Prime n129_24 := Hex.ECPP.compact_sound n129_24 0x1 0x2721b3ecdbb4e4ec67e8cc32edd92bf6b87ee0ddc1043a9068f2c611608ec01495f93c3f51b5c82c1bb9d3 0xafe6635238e0dc6bbf10f0330b0ba4060ebd27eb1559fa3fb76c21478b3ebe3d7c075034b88a4363c03dbc n129_25 s129_25 (by decide +kernel)
    clear s129_25
    have s129_23 : Nat.Prime n129_23 := Hex.ECPP.compact_sound n129_23 0x0 0x577428170488655411732e118b03c36e7599e23bfe9e11746132c584b2b27f9a4eb652acb95f927833717cb7fc9a9 0x41f58c4efb77fe0330589e113098787a2c1a6cee6aa6be9e5291e394d8d9f7cd46458cd838f70e616853c97ec7358f n129_24 s129_24 (by decide +kernel)
    clear s129_24
    have s129_22 : Nat.Prime n129_22 := Hex.ECPP.compact_sound n129_22 0x0 0x10dfb0beac94aa9afc0c4ed0a699edb4102d1a3c7f4e1df83d86742c8be4054af2d5bc28517b29761344ecc0cd5ba8bbd10ae 0x8f47520456ea10f779d9d36dd011d4f7bd10238e74c298d1331e178954e06e4641ed8a656dec72eb4f7b46e928226901de98 n129_23 s129_23 (by decide +kernel)
    clear s129_23
    have s129_21 : Nat.Prime n129_21 := Hex.ECPP.compact_sound n129_21 0x1c21c48cca330c655321df93b8ae886667b0270f1eb1ba92f2482019416969f97c4ab132a4882d2377a5d7ad34bc83d195aa775f32e 0x97457bc5c76dd8f1203c3aa4ff8541d72b0c926e1a1001a1626db16875438563412011a52361556d1877016ce7cc82762a843d756dc 0x18b4494a9243deaa2a419ca5fdedc5aa2e64403d14e0b4c8ebcd6ee020a7b4adc2f55e9c570410b80278a7b5f336e9f7bfc289327ff n129_22 s129_22 (by decide +kernel)
    clear s129_22
    have s129_20 : Nat.Prime n129_20 := Hex.ECPP.compact_sound n129_20 0x14f3518727803e1688face2807695064a3bce1c750fe64720d18f0550b9fbfd75d0a3d585581f7082fc9a90ec08a7bdc909f4c3930053099b2818ab26 0x258b6c0c803821f81dbd03f3215e61bb2d70020d2beccfcfba0343466318a747c13c15041a56506e86aeb074401d86b7d2be7df26f6e796ef7840001f 0x2715a05bba7bdea9ac1acd60c69d8f0760e7c5b0b527e458f08d14dca19e77da10d24bdfd880d6348fabf77521c778d00a46d6f96cd462ec9df5d5275 n129_21 s129_21 (by decide +kernel)
    clear s129_21
    have s129_19 : Nat.Prime n129_19 := Hex.ECPP.compact_sound n129_19 0xeaaf0b3f0d722f29cb7f09e010754daced7c6ed019ea30f2b616fa14e8b7bc7f8b2006d57b1317f83386c7fd375b59cda6301e587c69325c173d036af 0xc0f063718d20fb427e171a10cddb71df0e8a64f8f9d7a7431bbf281e1778ee0ae6feb042aedb7b7eb6539b175b8128b43129c98861583e71930694fe8 0x58298e78affb2bfe45d6e42330d7c7ccf4509a5a83fce8b2fe04da4efc77ad706d670c889e4c19464e60432d2c9b7ab1f410c09023a41a9cb3d9e2849 n129_20 s129_20 (by decide +kernel)
    clear s129_20
    have s129_18 : Nat.Prime n129_18 := Hex.ECPP.compact_sound n129_18 0x1c26d6add7dba65f3caa1bf515371414154617652ba264672b16ba7212ad594e6b02cd68b7bac5bfec98a705de12da3555bc67cf3fb799ca4fc4da6242134e91cd8c06cd 0x1cdc93f410dedc6c0b139daec95637454e4ddf91c6d077e306410eb7bab4def8cfb165815e117f74d7b4d1d6c673de91997aa1f3a223bd43bbb1cc221e580a032f235136 0x16693bf808de8a91db69c72f285630a0392d30704c4772bd7e7cc962353bf171490469424f0dddfb1afed99083c52d69bc90309bb413a4011c6ca811e3e6b8b87799d6c n129_19 s129_19 (by decide +kernel)
    clear s129_19
    have s129_17 : Nat.Prime n129_17 := Hex.ECPP.compact_sound n129_17 0x2893d60900c07d65dfac351814e3ab5e194999d629cc1308c210363921424ca48086bab40a3356111863bbde5000cbd87fb510eb54b36413b41c3532d85697e9893e04dbb5d85e3e3ca2d 0x2227ff7150eca39dfb909c6f28e4a87062caec01176cb9609a228e4ba5f4cf92fb3d3077918a27616ab5e1affd8d505794d9d6347b9b5d558c9eccb3de358bb1e300df38492c8fbba13e4 0x511703dfe7b51af052ea6887937edd887e7d8b20dfc658555465c20f5a956b932d4e44071b6a3df855c5f9efc682cc19f3768511d0302da054fc5fd1dcf9354f792c17d328a66922c175 n129_18 s129_18 (by decide +kernel)
    clear s129_18
    have s129_16 : Nat.Prime n129_16 := Hex.ECPP.compact_sound n129_16 0x3af55ea6f8eb26b80d6c85abdebe0cf170bd8fc30e6e28105ab57893ceda9e9cb02214d90ac1919770783f31ad342b1f5e7728867fe27e780c34c2ffd745417bdb585899ffbfbfd50d51b44adf 0x134d326ac99a708e772d1bb8d5b3148a684c50e9819f99e30062ace4b79df543221839cedfec231123d6fa236e71e7210bcefde3ac337b4d3d3046a60ee693c841e166ac71a40975ccca6b1185 0x7497e047d987c83d01e7832565418742c6acda0b51f41b5119a729438e8711c9d46276421528a11596446e3ca5c11b65f0dbb8ce97fcf25e03eb1cbf5a26c44e532792282014d32d9b53b6f8b n129_17 s129_17 (by decide +kernel)
    clear s129_17
    have s129_15 : Nat.Prime n129_15 := Hex.ECPP.compact_sound n129_15 0x1edc19bcb9e3dd7066fcd823f4a5efc3f5756fd2f14b4fe6e8ce0946a6339367d9fc116ab24ae7a26687886cf4a8d73948dc509daf807110f5f34705d10e970643bc29a8a794ef90ea954ee4d1f 0x1461297fb9460c5f7373add2d494107d853dd188617f69b4d57b83a9da095e37e0628975a6b74b6b0832f19f60d5ac21e54da2c0e4a0f233356ccc4c98058e37930d6943a5f3f0dc15cea17ea0 0x2c524d18aa6bde7814c2844e56336b4aaf88e92c810d28d9dfe96c92d74c6450ebb3339b5389944663886492867b213bb3e734b42abb1ed3d5902f737211531ce8c817ce5ef5cc48a5b7317c2bc n129_16 s129_16 (by decide +kernel)
    clear s129_16
    have s129_14 : Nat.Prime n129_14 := Hex.ECPP.compact_sound n129_14 0x0 0x1309f6f32e2c39d38e8aba2fa1cca78d678663a48266ed30fa0f41da4e1233e643cc4e539182fe9dab8c4ef62c07746c319cfea1b1da6abf2fa9f0bebd860a9b12e6aa4cd116ecd697f8579f468af52e7e40 0x16ed99699d5afcac8a746130d49fd56adf9705472ec870338e248dfd1ffb00c2d9e7867e8e96c2ed1bef144f8cd1dcaed8d6ba28196a0c276cd115a7d9e3130b20fdf9e3c44fdd4be039d88213249db5a220 n129_15 s129_15 (by decide +kernel)
    clear s129_15
    have s129_13 : Nat.Prime n129_13 := Hex.ECPP.compact_sound n129_13 0x0 0x3952820125035e6713e0c72f3a90fc1657876cdfe09823e5b85ab7e51f488fad846633e55b4b9bc2aa43728dfc0b6fba1047223fe44fa5002994ffd839098b199ab970377ce7529c158b7ff878708bb75778a9161 0xa28385f484bd8592d250ab200e168cc49d986c48ab96923a453d05d8163da5251304e0294433491fdc11025fbf39c1da5018a1f9df65eacff87f0e3b00d8ea7b0c868d0f60fe2112531f9f774c4ce4484d0eea1c n129_14 s129_14 (by decide +kernel)
    clear s129_14
    have s129_12 : Nat.Prime n129_12 := Hex.ECPP.compact_sound n129_12 0x5f33d908e8be3d4126c839a8b4c8d61cf7e09785326dee10798ac5d2d06a19c7dcef7ee113437ec091ca2e5363c62d6970cee21041b420b8240f45daabf36cee17d651251031543d29e774a7ed2099a9f92fa06bb28 0x65d6f48b7c3893ce0e307fb90a38543a455602a73443a492c3061fefe78e7552273f4a8ac071315b4d70bdc656e69b157d0e92aa40e36650b7d5de62e22b5cc2241fce6901bc94a6f5ec30532ad98f52494093d0e6ca 0x923494b55aecea3557367cd560120e2c346a6bcfa725b3f80c3b105f9f2815bbcab4f8c91d9c2acaf40bd7a578e564aba3731dcb13bfa3bc31e49d5c370fcbf859aeb72daf58a73a7021ac717929f14abffeffafd2b6 n129_13 s129_13 (by decide +kernel)
    clear s129_13
    have s129_11 : Nat.Prime n129_11 := Hex.ECPP.compact_sound n129_11 0x21b56ebf243172efccd0b95cdfaae8e6eafc7e99d1bbead8031580b6dada8b0d93c8718074bd927190924f790488d5ad848abbdb6ad8864fca140f770f1487baa7c0f8b4a0643cead02003282ac6f1ecff2b246d2a0c97192c4ea 0x2b45b7a7ee05fa038945d027963ed592408769f7955a3e621c188373ad3bdd6bb913df89d610c103b4e224da9b64d4da6f5a9d1b330c35dcd4b6e92076351195eee107aba1f5f63967b2403a2c9773b04e38f4115d9110b41c65c 0x6ef7ae810b0eb14501d6cc02bde1cf9d9b6f903c082268ea7b286a6275dae9537bf5a4da023bf2a2bb4f24a25b6048e7349e7498cb39d744c6d3fbb2f439e5cef47326b1635a9ad95e9d62fb938279fd85eceaafc97a30e4f3e43 n129_12 s129_12 (by decide +kernel)
    clear s129_12
    have s129_10 : Nat.Prime n129_10 := Hex.ECPP.compact_sound n129_10 0x0 0x180e42559412171e60f4022c317ac1f474961f80b9efe4f5988162cdd79dd07bf0c7bc59bccfff6901c4dc122e17bcbbe2c524606bc03409465ca72d4f1a5c588697466657e16c97637108770edcf15aab4f10e9d8b9c17fe5eded4b58dd9e 0x20066a264f0dfbc162aa7d0811235764e158ff307c2a6d13f58a5dbe8ea2c2a7b6e9a5fcd0b787801f20709e887bb3e1f5252297087af2bc288598743d1d9664bd4f585581318abc1e90fcfd83b8c0cd8985a96f10cdc1986365d010cd7f35 n129_11 s129_11 (by decide +kernel)
    clear s129_11
    have s129_9 : Nat.Prime n129_9 := Hex.ECPP.compact_sound n129_9 0x2fb889f60177afe066dba51a2b084b3de3937c724a777eff3fb61a1972e787f2dfb364b9bd2835f86733f8ea74e59aaca5b4409d4d36699ae4c5d7ac63ab818e7c24ebbc7c78838c9ec5a39ad8def58e227ea2ac12b8591908974943c6798e73b18c 0x6ab107678722d37cec986e74f6e914c16e612d85a499a2d968d6e919daa1f5fdd51bc012e757035c0fa7456c53de88c0f23f18db527a82e5e86b8f7005d331e91cf20409ca8a55cb453f178ed271f47ed1fa9ae3b6610d30b6d4483a8456f89671d7 0x6bf39711a5b50164de36a753e518a75e600d73c9bb642a6062ce40937a7addf99828690ea019ead2291ca80e6e9566a307343df11dfde4e3c973e70606f589badbaa49552f893c335bc0ca52137f5c825749ffdfb7acc946748d61da00051dacc206 n129_10 s129_10 (by decide +kernel)
    clear s129_10
    have s129_8 : Nat.Prime n129_8 := Hex.ECPP.compact_sound n129_8 0x0 0xf4cd73885aa9ce06b2d3895b37490895a56a42dcf14a5ac59031b8657906a33842ef01211f2a4e053e69457fdb4016b19a3f956882c4a7adf168ece350d700609ab7eb821ccffb60cfa33cfd3c28cc0a714deae54d5215318293a16db5145d7f4e29bd 0x1830f5cfeb37bab305fe77737aeceb5455050037a06be8c30cdec97a4c2a64a93d71800e4b1ae02999bc2c5d30a2b7dfa27196b6c35d2c1ee319a3c148aacd426c7eb82aab839b952a0ed46e829dac664d71c509030667b58511a78eed5db0fa48b3778 n129_9 s129_9 (by decide +kernel)
    clear s129_9
    have s129_7 : Nat.Prime n129_7 := Hex.ECPP.compact_sound n129_7 0x0 0x3cdf4cb2408e41e92a73c1c8ca88bb76b3b4b8a365212c6fa9a0d8cf276f3e9e53ad355f0e8ec2433d2ba218a4f01ef1284590c92f57034074dda1bba7767b87b4f8feda171de530fa54fb49fc838964e90c586e3f584e522fd358e7307fc80f44eed92a77e6d1b 0x53f221f166224f5cb8e3688dc1d4c366d0fd82499d515a68e706ab00d1dfe29570e61ff3b296caeff07e9bcc3b598611f7abab4558165cdc3071966917b19e7543c0c1c8ea0c5b9ef13b6a60c9b9adbe6cf8cd29666778f77720deec5665e270b8a46287d4f56a5 n129_8 s129_8 (by decide +kernel)
    clear s129_8
    have s129_6 : Nat.Prime n129_6 := Hex.ECPP.compact_sound n129_6 0x6fe128f5e4ba278d7933641fbff7434e1a357b45db1be614b0115eb5a038a4888ab2bc8ba77df6ac53147d929b427e3a8254e24664e814a4f4d908bcd78f8cafa2e0ca3ce527e20e25cd7808b3f5f22a245eaa07a2476252f859b2f252998685558854b8c08d4561986eb 0xf82acfbe80f8b245c6890df287f2cf1b02b061a5f7c680e29dbc87bbcca69a23acd7a3848d8e8a469e40da10877005076b38b02a2762439b75ed5bc2c7b708186c877086f4e46693e4e9639a2489c5ac16d8a8d827bea0e2841529af7797824cf7225914dec31b93c923 0x4098d2887d58a61f509647d63c328110a9869d1ca569cfb8def5707c23b9b6c21e74e6712b6190912b7d9bb472bc50b7929b0a543d9b1913d4cf2196d1bf079ad762c51ffa157605717e7d842444e132423a3b24b48b6ca116551ea432aa79352f15cc8e053d425ddb0be n129_7 s129_7 (by decide +kernel)
    clear s129_7
    have s129_5 : Nat.Prime n129_5 := Hex.ECPP.compact_sound n129_5 0x1c9591d24b1cbb7a2dd884fba167ccaf16beba207a37893b8b34e8d99e7c5b3754f232e1fc57a0a1eaac158d884c656f25eca580a428c4d0203158e35ab88a9b2690d83502964e6e357de72197582a7fe8d3c41563b3de8087811f31b2ad7b1b40e80a6fd33f8eab0a418d19395d93 0xa865250048eb5836dce805382223139b160c4327ff6c3f6358a5b317722291382cc49d0519fe5ad3a4dcea61d0e8fde199a356ac93fa20a6e775e448d68fa4a28af84862ba42e5b22c490e938a766591fa971b0be070b57efcf6d3470bbfeb93f6f031115b9694abeabeca68c9f1e 0x1ae411aac38d3d7705b301be656f9acbda012ba8685a1bea29d343cff608965fc5a5dad08a7cc402c16ed131935860f30bd658d6f3479a66a49a004bfa4c1fed9b2722b38b1d027d8112b3c6a5148918e0a9f066a007f81e72f14c6d5d3c94b672edad6d05b1d3fed1baa5461a18b7 n129_6 s129_6 (by decide +kernel)
    clear s129_6
    have s129_4 : Nat.Prime n129_4 := Hex.ECPP.compact_sound n129_4 0x1bcafd95a63dfe4418b67005e65f7632b2c7f0bbd9509ae074bc7c26223df3561b0667472133304880d676f53eecb14c36c487a8421b2c937fe0d4a29a03eee088dc268a2800d3f9706269be22e0a7c4137955d84778f5bcb62e8cb37a2131c73f208220cd80b36a28e1ef772a2ada41e 0x32098c3c562db2798b62743dcf3fde20ecfb2f4103b4a5311387e240685aadba42c59f15dd4552d98849489655102c7b30b97e8713a93c19b050f2f97637309ce66671aad7e2cee6e73ea0b575a0b0cf67bd1cd30fa9286e1f2c074bd0c7cd39b5b5463c5b768914d0be29504dda076c 0x1298b8e09268942127f9c793e6747c8c442d32ed5f8a18f415fa0f1625b2980dda8d72b238f6fe005bbb50aca0e8f11d917569b94f9a131168e49ee047195aa3801e44666a40c7fdb919aba3051bb62a14296f15322dbf73904123ddf599694a592e966bc42cdd011e10236e77b4182b4 n129_5 s129_5 (by decide +kernel)
    clear s129_5
    have s129_3 : Nat.Prime n129_3 := Hex.ECPP.compact_sound n129_3 0x72eafbd9f40eb4c735e81de6b1a32c666ed5117944090ad2c78209c592a6d28349701327f1d302265abe103745f3fce4904fc0a9d1629added2f6c534a243611485d73c8c16b28ca26134357505b91fdcc2da4c69712f2aec45c3674ec6376eadc196577a470b647e629925a2c69ac8ea 0x640bd9efa1b100bb0fa95832dc7565cdfacbd4f8a307baf6be6812e9c792f2e9f2d2d3a0ab03b30ce9f22be6dd196c2316968c94e2433140710c0545dfb2325cc459b23dee74a1935f9ab8436eb222465459429057e331fc52a6d371cb96008c9155abaeb73040f0b53e7b4589ae3cdbd 0xf1efc3876f97cd242410044a85623c5626ae6ca3da79679db26161a2355b15640a3471b8410ae3e9cf749c600d43ba2de8cf2cf45f0132f74f2cc6ff923ae2cc0a5fc4dce85000296f8115c151a75fad92d64fd83c82efb8338012a2f88b4d0cecd37c73b5def0a66ed246d0789f12af7 n129_4 s129_4 (by decide +kernel)
    clear s129_4
    have s129_2 : Nat.Prime n129_2 := Hex.ECPP.compact_sound n129_2 0x27d2ed3be31ec39a722bbf3d000000 0x2e13586c4b643007287834dfe8eb46006bb94e99e9e4a18a79159c4ea8f99b46c2096d867b85ab9093d9fe3af751a3dd4bd5572bef81cdd623bc2bc71ff36110d7747856e1cedc606c8a7a3e1b2ef399dcdb7973f82597c77530de3613b97a8b55cf3d5001dd4a428de9cb89666daa8f83 0x16c363308dc7a6fdfc3a8683ece0c003562d253d5fd6bda64dd3f72c02eb19bdec517e0bc5058076fac9325f0d1dab27a6b15bd5ba9190b28773e28bb9d22420cc11c6bd8cc4d5254f3ee74b5c04b67f914f5b381b2ece5008ed4de84dd5154af10b441b0ba829f940089773b598b7a0a7 n129_3 s129_3 (by decide +kernel)
    clear s129_3
    have s129_1 : Nat.Prime n129_1 := Hex.ECPP.compact_sound n129_1 0x4de8bbcab49648e4e08ffe3ff308369f01f064c2550824cfc55b08be9624934b82cf74d8b4d9906b4fbbe34fbe5bf2a93b1fc35e63ecb15a1c63cf85f2eae3f9410378bc51e2915285be9b354e9b35438645a7fde18d8ba645e7797013fc60ef05c01327c82a4c8048189aa3016dc40f423ae 0x91b6e30eb4b76e9fe481c477804fa1bf1d0d88275d2d92b715ffc45ac3db7a0f46b9397005059db99b4f5beada7673be32a9940dccfb5440d17fbb4aff297172388853e062da158190b67e1b44eaef8d005292c350811690fb255b9d101ddae00db59e983531f9b6d6323b14d7809cb232d89 0x48795839d3265b9afc3eadd09bb2df0298d4387a76f5720b47f9df3404e341ed93ff01d7a683a58b00374091994bcfca97e0af56440f7b4efad0b632bf7e2de46a77404414915d7551e17fe3d2683543957fcbc5925c68cc9be36542b6f4731da9240668cac1565b3925387ecbebcb9147a24 n129_2 s129_2 (by decide +kernel)
    clear s129_2
    have s129_0 : Nat.Prime n129_0 := Hex.ECPP.compact_sound n129_0 0xcb7bf237fed8d8d54c24dbccfcae87ad9b616572a3bb50c6c35a6c275cc284922cc578695125186e3c42d8826b1b51ff76a2cf53e79b9be97bce683c9f02cd4d5fd797fa245c360b8c9c25f055384925f3e47e4aabdf295935e31ce55861b5c52cf168190d48f1707385b5ce0431324d5a7aaecb4251464932a 0x2d46c705fbf01f94b29631af1cb99623eab857e054e9aded3cf224925e1fbcacbf12774f94d01ddae0885ad86b9f797f495c9d4daec723aad8d700534f896e1ae13ae9167e8c942bb67eefcdb196d42be7e1ab00e3c0015b76e1755027b5eb148a6ebc3f9e480eb319e45eda09ced93b4cd2baaecca8af895dfe 0x131fabcbe14b770888f22d9d2bf8aeea374a33f78835a2f1b142fc12ed3ffb43dff30412d27bfae732cfc5c5864b31c47fa3b35270af126febfd5d58c0af27f024f10360a235e07f4411fe526ca66c26967577c69724f8b20452ec41dc32973ecccd342c22297abe04f4e23f603b8d94345c220c36bffa090cea n129_1 s129_1 (by decide +kernel)
    clear s129_1
    exact PfA38771.pock_of 7214825167942646439180007567669888569977040452638907487813939601839790353102860143057633026046800278898366783099068173184497562072258634274184074967126798693247229115502089594537982012958497518466320317672902352243069081460262443969558363486861310969434446386015410937251840391054912720575265221157793 38280672 2 1000 [(n129_0,1)] ⟨s129_0,trivial⟩ (by decide +kernel)
  have c130 : Nat.Prime 5288466848101959839918945547102028321793170651784319188567617728148566328824396484861245008092304604432502852011616970944236712998965578922976926950903943442150218941663031672796340815498578681035812792854237424194169636710372371429686280435869340940595449200949296217005599006643251024181669403600948413 := by
    have s130_33 : Nat.Prime n130_33 := Hex.ECPP.compact_sound n130_33 0x0 0x2ab090c2fd9fb2bad85ca981abf5a014b08ecacb6e 0x20e8f9bf0fcc64ec3233758b4f411aa43da84c7015 0xad2d2726b2a9301fc2552980043151 pc899183166833445697984341949603393873 (by decide +kernel)
    have s130_32 : Nat.Prime n130_32 := Hex.ECPP.compact_sound n130_32 0x0 0x1b93a4ed345b222333f5b2a06493c0e3732bb7d218d5bb 0x12a48b71ba9b92071ce433536b6125e13a32df7e1a0e5d n130_33 s130_33 (by decide +kernel)
    clear s130_33
    have s130_31 : Nat.Prime n130_31 := Hex.ECPP.compact_sound n130_31 0x0 0x1d366f95c2046eddfb0dbfab673b244798351c5fb5c8d23539 0x8adda8c3e545368b2b33d42a8d0513eafbe49a1bb55c2b625 n130_32 s130_32 (by decide +kernel)
    clear s130_32
    have s130_30 : Nat.Prime n130_30 := Hex.ECPP.compact_sound n130_30 0x0 0x9683b497ae72453990eb5f77b27c987622020aa7d869aeaac8079 0x299f118c711a393e8a4edf2fcd1b13f87eb3fbc1f4215d0b465d6 n130_31 s130_31 (by decide +kernel)
    clear s130_31
    have s130_29 : Nat.Prime n130_29 := Hex.ECPP.compact_sound n130_29 0x7c1720e9b7acd8b1003c48dfc8cba5ba9f7129c0c9169992c91683fb 0x8284d1bb087cd24e72d26c418445bc4bcb7afc114aeeb5b44ae4ae5 0x50179df5a12fce68b99ce702bba178c897fac38f2992ef6bcea8946d n130_30 s130_30 (by decide +kernel)
    clear s130_30
    have s130_28 : Nat.Prime n130_28 := Hex.ECPP.compact_sound n130_28 0x0 0x88bfb2c5c1189df67485d833d050f7440e58c05d2f7e3c166bedf88a77 0x145f883780fac3d2dde2c0ab742e3ad53e565443b384838a74ec8186938 n130_29 s130_29 (by decide +kernel)
    clear s130_29
    have s130_27 : Nat.Prime n130_27 := Hex.ECPP.compact_sound n130_27 0x0 0x60cc4a79de9ead1262e02be189bf442b16d6f228931a42f891f48a3763c94c2d5b48 0x388db9826736198dd5acf96eff9cf8fabb9f8567d84493aa23c6279fe2d1224dbb02 n130_28 s130_28 (by decide +kernel)
    clear s130_28
    have s130_26 : Nat.Prime n130_26 := Hex.ECPP.compact_sound n130_26 0xc305cecb828bf1f8544b748a964f2cfe22cdeae1905bf3d2dbe4df76969b12474a679199e6d10 0xac926889abc8dbf7860a0e43c2ede980c4af950cd7e96f1721300b05c189570a02efa3d599a82 0x1166e1112add607b9a7f827c38601d4a977cdfc348918d87653e965a6256993d2cf7ddd83431cc n130_27 s130_27 (by decide +kernel)
    clear s130_27
    have s130_25 : Nat.Prime n130_25 := Hex.ECPP.compact_sound n130_25 0x83b27b61368ebb498ead735e3c8ca66de3233193ff7abe7ece565e2ae332f5e127b06aa000817a6ab6 0x694d2c694eb4e5d32f8c5bb475dc7a3c700637b528321e84f8c57d8d359ce7f26723ead3e5aead852b 0x23baecfa9a0c7cd28aecf3f78ed883da3ea6c5682afe84715b2a5ee75568e4038069d009f2574a8502 n130_26 s130_26 (by decide +kernel)
    clear s130_26
    have s130_24 : Nat.Prime n130_24 := Hex.ECPP.compact_sound n130_24 0x0 0x98b95d0a6b5d230dd89ccf6d18221622bd169526f4f928cdc91d6103e98e0f26f9124ed96b318038fd7533d 0x123070ba77d0a90e4fd2ec40bd51975c082192eb883009679ab96922853704f55b231d11c969c7f4bb2536d1 n130_25 s130_25 (by decide +kernel)
    clear s130_25
    have s130_23 : Nat.Prime n130_23 := Hex.ECPP.compact_sound n130_23 0x11249562368edf09999dc2f9c93ba968aa2b68e1f1444dc14f6ebf4a58d98db68c17efee6ee8b72f8607dbc2cca33 0x6c56f241ea7cc824bf6cbdd7da13033a3b8af3114a081a0a9f6e6c24b87220c5eaa7536d70d7c0e125ed60f48034 0xf4d196ae4373cdf5493f7365dcaf8c50d78f90b107f9c1e73d16e5151ff17f43cdcfdf2689f24d72e8a7853f2443 n130_24 s130_24 (by decide +kernel)
    clear s130_24
    have s130_22 : Nat.Prime n130_22 := Hex.ECPP.compact_sound n130_22 0x5b9e798f0ac42930b121e1307db9174fc91b2b807f7813f2843bceff3afcb759f3d7e11e1e8cacfc28034e9b50982c7d06e913 0x5ad5fef94a83a375639eac75cc79733b6e2ac034b4317c9c78c1d81836511aa4d9eef79c56d8ec84adb773100c0a7c3749cc25 0x295a03c21e858bd05471bff88832df66ba00ca182c736cae57ada4ae576214ef7534305d2546b0a34d444545afe894b9d63a66 n130_23 s130_23 (by decide +kernel)
    clear s130_23
    have s130_21 : Nat.Prime n130_21 := Hex.ECPP.compact_sound n130_21 0x546c157183f7298df23cfbe04bd3b3b2f213fbf30c73107abe71171e180069b6b01eef595cc4f50c885f34874e08abb0d6928d088d9e 0x374c9cb000cd6c608d7bd6e09fa76f7dee7a0e99cbd40bd67307f14983c9b2569b22f041da3917dc590629915ee8687742c6f5efbf21 0x51d2314139300d88ddf5d7ec86ed74c2ebf4efb5422ccda79cdac73718259e1187022a087f8f54469fa2e93543148c42d79627262ab8 n130_22 s130_22 (by decide +kernel)
    clear s130_22
    have s130_20 : Nat.Prime n130_20 := Hex.ECPP.compact_sound n130_20 0x0 0x1c9aade60107bf82577124c137117829798dc91c1849eb6b7fece510414eb6b46e30586b2f0c8254f9dc78d52ca8ce1eddd3976e490975a186f439 0x966c7b58b81a5105c0e78abf1e5d9b10d29d12ee891fbeed2ad3eac70abbc3729a686853df995622512a88b47d71232dedc3a9a47b4791bbe0372 n130_21 s130_21 (by decide +kernel)
    clear s130_21
    have s130_19 : Nat.Prime n130_19 := Hex.ECPP.compact_sound n130_19 0x1e19008927392ec85cc0cb1649abb51d3ef1e8dae92d841a2b0b2f048262ad290bd24770a039a883e3b4ec893aed329894c6df1720bbfeca8e601ebd 0xc5daf4064c4c7be1c9c468a7322555f769ada7dcc2a5e9cc41c6fba7bb0d3a2a4ea31dc81321f6e97cd273bec0b9ce2afc4011af4b2d8e5e5dfd676 0x1327f6845bd58045ce82be4e64ade5370cd7d228077ca43bede93f93ab739c635ae14d5a5cffae56834cf781b4b02d75a049a328f062be435f82841f n130_20 s130_20 (by decide +kernel)
    clear s130_20
    have s130_18 : Nat.Prime n130_18 := Hex.ECPP.compact_sound n130_18 0x1bb75918cd112dff3d3dffe495b671881f0b67c4baf34ca2d2fc4bfba08b9b5ac9d228ddb8df0a56363d41f90ceb827b21867e549aa3955f4ac6c53e6d140 0x4cacfd28c58d4b9d6397ba88685f4498292838e6fa33a25fae7d636664b3afc9f4718ebb54530f78948046104bb4387c88d016c6f60fe6fe7f375db430b8 0xb0539919ac9db3fb5a7ccf66489680f299f168b3a65e856bb5c577f5e5d1c0144f3258a75a2879537f8ec366e8567d8fb13863545a05b8fa9de08e355073 n130_19 s130_19 (by decide +kernel)
    clear s130_19
    have s130_17 : Nat.Prime n130_17 := Hex.ECPP.compact_sound n130_17 0xca200000 0xc7652a64f55fd0529dab53adb5c445c168992eb348beb31ad2e18856ec0bd04d000546133d7fdcb85d20a8965bc8e03a7ed9d8607f9aa17c33f6da20a99f130c0c53c 0x1a83f546ac46b8fd36b287ddb3dbc17763d2ae5c523a32c32976c48bd7a94363ca5bb03d6624880a6b61d1b39360e1070a6c231c6470ea805e945451d540396a176a33 n130_18 s130_18 (by decide +kernel)
    clear s130_18
    have s130_16 : Nat.Prime n130_16 := Hex.ECPP.compact_sound n130_16 0x439a3489d088c4ff987f33855f07052e745aea438d0e5d8240d4522d9890e1ff1f3044d06176e00ff7981e94a1acf28a65d12db1a6b2bdab9c0129786aca61b818d3de 0xf83ce22e391a680ef4f5b6096e130a7edae40bcbc41db1e2cdf5d2adfd8fa1f5ec7c78632b2e9bb1a1dd4dc9ddfba34372b576d2bb08d5510938f2c9e327aef5b42f2 0x41ce66707699c0caf830cc30b9fff83ab01053ad2aa9fba24960ae7924025f74177ebcde7c2c1303200e4a6666aa923be7fb33466b13ca422942a6125ef01b60c1d1ba n130_17 s130_17 (by decide +kernel)
    clear s130_17
    have s130_15 : Nat.Prime n130_15 := Hex.ECPP.compact_sound n130_15 0x18660520069854274ad7540f28fa01e7a023064d352c52dd6dce627e59cc39859b5ad3e2f47aeb2a6d4e57d385a6764eaa717efc5c0198417764b77e0d1f05bda0697b0da767 0x85a58100eff39354831f2deefce6f3ff6cf7d0e021b50e9bde2dfbaad0f133b96eb51d11cccca7bd7d4584a579734ae69ee8139b98a7958a8209ef543d6a5a4c7238158e254 0x12ee0cc6e0b313bf65e8177b09dbeb2269f10d69fa055a8620e58e03dd62a55752a47caf8781c113eb76ad81a7678ce7258641dfc7ee9de6b93442114fb95a0b2c77d546c29e n130_16 s130_16 (by decide +kernel)
    clear s130_16
    have s130_14 : Nat.Prime n130_14 := Hex.ECPP.compact_sound n130_14 0x492c7a5c6aad3b2cfe92600e50aedb221597fb329cfbb4c5724c1fbf18e080bf85b01bad3869b7d27d011e7c477370a9c317070db540f18a202e8fe7805d0956c243212fee3cf1de2 0x5dd40328df0539720f720299a0fa8955bd25e55e1cb7ea6ee066ab7cc6849c1b2657d858ba82cb54e12f74e37ededb6ffe245e5974474505c5d4a14e2667c0b3391026a00c72aff2b 0x6a684c8428ccb31d31abd18e35dab55e65d3579a4161852594749d582104e9a09485b9de4e15bd3c7df7eb49473523826c691cf4c5ee888b2d1cfd491b0f33b12eb0cf4a556c2aab1 n130_15 s130_15 (by decide +kernel)
    clear s130_15
    have s130_13 : Nat.Prime n130_13 := Hex.ECPP.compact_sound n130_13 0x0 0xeefa400d5e2e22d8b15182b84e74eceecbb6e5dc5df6762d624c0aad58fa067897263e1cca27614936705a5bdc1fc9cc811154b195b0292e824cd6a29c85f5985a6cc14ffbb14d7abce66c51 0x89a980ded81f8c0a7cc3bb11926e02065bfa4baac411dbcd8af14e4b5c9c5f8806b0cd1c3c657738c7266ccfaeef2545af737735c5b904d3cbd0210f57b0526a598831d887a4a72850694702 n130_14 s130_14 (by decide +kernel)
    clear s130_14
    have s130_12 : Nat.Prime n130_12 := Hex.ECPP.compact_sound n130_12 0x498cb657574f133975213a1e8e2f7e75a93ba5fe3cefb2c9dfb646bb891f311e0dd5f400c79adc7f87e5cec65dc4d6fe52a58ffde21e927a23d9c84b6c4df7f21fab175b55a18a8c07c96acc9cfcbce65a 0xb6eeb0a3141ed8af913780223a1cf532289d10578e0f75fe2701d0b00ecf40ce587095edec07c57ef42a8a42e26b22ec7d8a4b27b5664beca105d22d96a99c7641dea3b9acd082493cdfc009784fa409b3 0x7952224846da56a37009139e997edcde871b30e6c3871f7122bf4df1faddcc9d4a30c84062969238daf137d546bb5c06574607aaab3e32f45f7d969b93c572bdb7b7b0552d376600e537cc8bb614a78d03 n130_13 s130_13 (by decide +kernel)
    clear s130_13
    have s130_11 : Nat.Prime n130_11 := Hex.ECPP.compact_sound n130_11 0x1 0x421a2b52a4bbf2fde174cd62ee50a3502fc2141531ceba399df125a92d7f045388e15a00948348f3e5e41d80dfb706c4fd04db62859d2cf97a639ff6f1afb4f938aa0742de157205c886c52e5f6e174009ffdcbc375 0x9af1974c7247df7bce84ec42b0d4a9402d5063b6c618e6083d1a160d22fbab3e40ebc0f682bbc58b13fe2a048113dd66b023aef10d70f0d51422d32d43f65847acc520440cc6ea518a60399943735339e0737436561 n130_12 s130_12 (by decide +kernel)
    clear s130_12
    have s130_10 : Nat.Prime n130_10 := Hex.ECPP.compact_sound n130_10 0xbe39e6d90b8c4be976fe67dbf5cc38969f33cb79563c47b907f96dc7b1c012d415483a0c13af5a79cdb9b963fa0602cdde8d55461323b7d0a779b0033670d8c17de1adbad7c8c8ffc22ea5d8414c647a24a0a81746e369 0xaa017aad5954f49b3471aab7bc1c3827eed7c4157db83ed5e6f9f7c02cf9dcf36760142ed7d34e04619de88545e3c745b45f6e888642ca5ece906db27a59aad8d730724e24209322aa2ab670ccbaaada3849c57d622798 0xb48f9b4bb26516e165c251c06f97167a6f203cae9a7e3b40792eb9ae9e0fc0aa040fbcd116fa2621c38e38edb18f8f69f13e1103c26783df2d96ad1a106532e47110298b9c19036d6aeac816169a2038e99291f8404312 n130_11 s130_11 (by decide +kernel)
    clear s130_11
    have s130_9 : Nat.Prime n130_9 := Hex.ECPP.compact_sound n130_9 0x71b93f76bf7b6aa3b54545b8d228273c0e5ab04b8131ab15eb3cd8e076dd536ba7da1e355d5134ebd72cf29005e1d59faca764795289e5a5b064cf6b278d3f5c47080755471a4c0664f9b99da02d0e01895c4620caeb6db5447779bb06 0x808c153af30fdb8a711464e8c9b10e8840821db5598926e39a9865daaaa392afb299834c779382df7958abd97c834be13474f7acf5304a2498050cd2387ac3c1abddb10d23b210558417261e3a7ed69dbf59bbe0320f3de4bf150b4bdd 0x4ac6a0830fd55bb0f301bc0a5bd875c3dd30ddd4721ca9dd7ee8d5b3122b651d97ed065525292929224ef1ed2bd292fc9e3ae90e9c54e949a845a47e0af40d908297196af517ba330e53a4094514f61e367f426925af0836cf4589cd3a n130_10 s130_10 (by decide +kernel)
    clear s130_10
    have s130_8 : Nat.Prime n130_8 := Hex.ECPP.compact_sound n130_8 0x61e657678e5ecef40cb79d48b77d33751f76be50c35a4e1bf7144574b71d20c8b26e718ea39ff8228e64c05917b7071ca08e6884170ff440dab7821d000bd95ecc7a6fbcdde8f98257a2f77407510f902c0985228e71ace8b122b6bbe1a181de 0x6d280432c075823170e4994fd73948df9b6349bcb283283a2d14e81d699dd52f0467e890c82bbbd5964ff414a4dc2941544d264ef3822dae9280baca1131b1a6009f22e559dd60e25d4ce0088a62c49f2f81955486e93cefc56d4d421cee9d0e 0x10286ca0278d9eb89529101c7b682904a4550e1bb21f2364139c64d8fe049ddbd3a9d02b5a8dd6a27f2285b89b71fc57b8b6beb3fd695767356ed6af279222cb423eb21982b443ddc34214c3ec66683ba896bd8de564de46603f8d7a84d78804 n130_9 s130_9 (by decide +kernel)
    clear s130_9
    have s130_7 : Nat.Prime n130_7 := Hex.ECPP.compact_sound n130_7 0x0 0x1086d944b981b9d7ccc990f61bf04a15b5fdace062188e9134e9105f735345c3e8351239f4f264083dec8425aa56fed7a3131ca6c2bbfcefe80f12a49d91607b63ae5ee33849f39d15a60ff5ee486252d265fccd01b59f21897a0be4561e48c5e4b044360b 0xaa0fa142989363c1eba427699646350117145c18ac1f1c21353c3fc5cff6767130e1d9914551a582928c9d6260eb3ff353a968f3cda2a1ec9460d069678c8a4d5c36e898d7114daa58676c57858d481c314e860677bc013743920030c19fb378ac8a633026 n130_8 s130_8 (by decide +kernel)
    clear s130_8
    have s130_6 : Nat.Prime n130_6 := Hex.ECPP.compact_sound n130_6 0x5508b55aa7724fcae088da595b33b46b79b16def5caef3cff2c7ad5ed1365ee0a7781c97ebd4e703efaffc613c4fdab82b860ec75584b3a171978dfa41c796ecf0cb84887e5e6281b165f13cca24f6db0ac76abce25dbf328f71a65133ffa84c00a82b945930c5e 0x419fa835656fcb7ffc16ecf42975f88fc0e2658aa3711ea28bed04c11c3046e3f9a7bf1877be28d5a2fac4b97ecd6fb1024cc8efb8e871beee52ef0eab297f084a3d4971d38cb26529fac860c1f680f9edc31693ffd65a9d08bbd358754c7ea93a3f360aec7cd5 0x35a165d7f8abe41872002b461a5bc14fa0c0e1ea94867dd105de733d8f9ebe71bccab30c60b259b73f02ef3766260ecd59525376c2aa4ef65a5a84ea48d2fcea360f01d7cf025d7d30238f52428e93157592fd48aee18a9164ce6289b04df52d9a86eda4cda823d n130_7 s130_7 (by decide +kernel)
    clear s130_7
    have s130_5 : Nat.Prime n130_5 := Hex.ECPP.compact_sound n130_5 0x321ffa529241bc28e2898da94198af456537cac21363dd4663900bfa5afe1f2f0859c7675dc703a5e8101e8ab37ec099356065aac7c0545dd50bd1b00f9227c689e853d63093eefb632ff4c5a76033b5b0202e55929c5c6158be331acb7f638861291286584d60e43519 0xd1dac2d52371860d14345b73a35af830acc43f0173651895ef267447d801f8ccb5d03245ee89f8438729b8801d2e47707cdfdfc2ca60fd7ae0059fcd550e63611bbb252d98a4ba20f6a2302ee134ff810b9e7adc912da7523bcb870ad1edbefa45e8c4dd5f4a204da15 0x1a3395cb68d5fd9012019453702c53f58ef8361ae3f9b02883dcbecb209917b844afcf3ffbe0b209c5b400f390f3f4eb4bb0f55d1a8c7de804db379b78d3273c66c4a7d643d35c0cffffb57310616e796aba2cb8f809b416c47eb16996f00e7917b4933c6e687a070c64 n130_6 s130_6 (by decide +kernel)
    clear s130_6
    have s130_4 : Nat.Prime n130_4 := Hex.ECPP.compact_sound n130_4 0x4e51f7210486b5ffe1f6ed58767e91dc6e272ccf3e4c09bdfb9112b72e2d10b97d0c47918286f5b33a992fb8b8760cef63669edad81dbd1bec189b5704184fba63f3701e28d8c8aedc1a5fa09372a980139665846ca544b9943bfa263fe5fa6b2c6ce93a33e45e1f4d5e9c 0x2dda5426fa43920798991302d98a7c66006df166234846e2d0421fcd7f1e0d7a8181265aed3589df928130818417d0861bd34158ea4de4077327f20234b69be900a0bc3bb66af987162e9729b6dbdbea59c6452f8f774f74db1693abdb8f7a13fef33bb4fc92e83991df7a 0x21aeb256311d5aa56faf2e6d7f5edfaf4a66c7528c545a11f5612caa933590beb637b19b1e6efc4f8dbacb4e4dca5a00513f10f743bf47ca0c3ed44e2845e5bc2a5539583717e7199027ac74c519bffcd1687de9959f3eb77acd830b7bbe74504103ef456b2ec7b454fb92 n130_5 s130_5 (by decide +kernel)
    clear s130_5
    have s130_3 : Nat.Prime n130_3 := Hex.ECPP.compact_sound n130_3 0x182d272ee9d021864e3c0e3b4f9a4d975428513c5907da45be8b06d4ea4798a5a8c282a10a46a4d15448db843cc805fbd38c2cfe654cb489b5f75d33bc7fc90a7c4331c3a55da56ead2e4d6e85574e0eaac43f0b08089c50132a84222850cdd56f5f2db0be4ad64b6528e716890910a3 0x19611858868339211df5467d21ced7d46b68e3a65f775dea3114939637745571770fcd3a7dc16da6868294521a8381a230b6eb6600133f06e6514a6cae969977f25ae6890628fb706dc383dd45a24e038a350af5c585b3e03e10bd5fa7c6d9be3e0bc0f373c87a1cc2070ce92f66199f 0x1d1bd532c9284a2c674a511cf84d7ab9b84fef4c81532a7e9d6b595f58d43f3fd558ae499924078f84aa8424cad9f7af3af08a9671da6a924c7031d7706acfb3a7106c00901aadd9b8f210be65c1b357f610bab3c76d9e74eb75fbfee9f1a56d55e45ba6a0aecbef65c6e0d155541a92 n130_4 s130_4 (by decide +kernel)
    clear s130_4
    have s130_2 : Nat.Prime n130_2 := Hex.ECPP.compact_sound n130_2 0x1cf6a7516178a03c01ca2b6a082c3abc339d3383b1250a1782c85a1ee207899cce97c71703b79bc3657032fedcdd4df79fc79e661eafc2cd165a9754f8be7df009dc9addd354b2995e8af4c5a9d07046e97d9208bd747c05bd9b170365cf59cc1ab5c23af9acf9c69f8b7f723b7cdb97ea1d9 0x5bb0c6f6c25d9a72d2e57edbc84387a0569a5795c7a00ad4ca0c77057cde7bd8e7469ac6f99c799dce6080c24f676d2520c9bfcf7c2459ef23d8537b27b16f3e7f746d95be2d8a4f0a4ac94dbc02f67389821e9b184a0bec2aa73c7ed97365a942ccc7b5ab8b424ee0b3020db9323d4983e1 0x1992c0aa240e6be5f20b4330e8d7feb81e9cc4da03da961fd4a38708fe277c520c734ff8ab4dc646aaaef27127176e042aebcdad195b089deefa40a48a80d3a1d394fdb3ee44a755608937533f67041d1cc5376b66c5d381428f51d6eaedce04e559f352e199967956ce209678c1e4aaa3f28 n130_3 s130_3 (by decide +kernel)
    clear s130_3
    have s130_1 : Nat.Prime n130_1 := Hex.ECPP.compact_sound n130_1 0x1c5578d6a4d9861516abcdd8e8c1585a980f7ce33308b547c0d8a57118cb19fae5f021e7247de42ac7a5a8dc3b270bc0b3c6393ba2ecb4cf34d11ee082b3d7897746ec15f5bc80d7d777536c132bb7ecc42308e6acc361719862649932de81793faa7b5ec6ecb42959010b9f65dc1a88f6d343d9e0c802 0x10c0352ed7cfab4e3d639ee95ba6fb182c4b9a57562ab55af5cbc46f465c320a11336660412616b56ac5f311f03887b6335b92575dfc403ff128e5593da20a73a88f278a41253490a60441095af0f08579d30eccaf3552b617bbc580f97d2823368d0660fa5188ddc84693c245ebd087df9b2ae53a2a56 0x17e2c1bf979567e8442ba577c436a9284d3331279cf7cd69b4b3d722c3681c8b6b6b44a1ce8682a3192ea6f1296be22b51172f42148b4d5d0bc3899550043ea82e949589bc8d15a75b4b1cd388487f84b27b0bebcf075530b56c907ff36e7a3da8f02e1667740835275bda4a200d817bcba365a30a0fa2 n130_2 s130_2 (by decide +kernel)
    clear s130_2
    have s130_0 : Nat.Prime n130_0 := Hex.ECPP.compact_sound n130_0 0x29236829f9358ee354758ae6d0c74097897d66ea35ab0d12a193ffc4c684b25c0016976beb8e8edfe9226baf00c014a59bb8ea4eff6977300fa34854ba0c958b9f2f890212895bc2309a7f025b9a60e4a2d26528876ada3fbf279bfb0745af0aeae3f27fd7122e14445ad5a426bf62d87ef63139621f2d 0x4b100f81852f594d37b2f91e3f650722de4789671d8c2608cfd8445efdcd38aae9402a4359c0eb6aa99292398f27be9b3af5e5f456e997a87cf9411c1e6fa237ea95dcf7688e93c81dca5fb6da2bacfa56685dcd84e03249032d71ab2abfb09d686856c453ad23560971d73bc039c31299a7ea04511c76 0xd86fc39bae3cb642a5d4ba051cc7c9181a74b9e13fc5ee73bd93883f9f634469743a3314f6254abaf50350235a203977f652a5e1a36d3ccd37463204ae821bc65724247098729f3c67df702d120531052cb2e9d53843b4a02f5ddd53d351a2792f40a1e5bed06631c68debc29ad81fbcf6684666d8554 n130_1 s130_1 (by decide +kernel)
    clear s130_1
    exact PfA38771.pock_of 5288466848101959839918945547102028321793170651784319188567617728148566328824396484861245008092304604432502852011616970944236712998965578922976926950903943442150218941663031672796340815498578681035812792854237424194169636710372371429686280435869340940595449200949296217005599006643251024181669403600948413 366720864302365356 2 1009 [(n130_0,1)] ⟨s130_0,trivial⟩ (by decide +kernel)
  have c131 : Nat.Prime 3908177000747348321700100759308398929805153111668611880351469501101790517001229002312460060980213102675619607636584941527790930906235562824079949016718014203749011797888980406196495862653449645285465653919281456479491361528965182486538161242107442955100036959501529904367137665909362506870253689250783262801 := by
    have s131_36 : Nat.Prime n131_36 := Hex.ECPP.compact_sound n131_36 0x0 0x76d53c1d77c0c80d7e8051caed3602c525b30f4 0x435eb5e534c6d04c450e71c603b001cb1fe5ac1 0x5ba863e30e9a78f57be80070e5bba3 pc475914372798923373653493294525954979 (by decide +kernel)
    have s131_35 : Nat.Prime n131_35 := Hex.ECPP.compact_sound n131_35 0x0 0x1b43556a50bfe51f763be1a2c9c409be495f34ad5417788d 0xb706a22f0980a3f6a9d68afde6cd783a3eeac1284745a63 n131_36 s131_36 (by decide +kernel)
    clear s131_36
    have s131_34 : Nat.Prime n131_34 := Hex.ECPP.compact_sound n131_34 0x0 0x13a54d2a61be1a0cb73efe825da782de59d09c1351ee782c0a 0x1eb0c0f38afe078b20937686553b687d40191a6154d1619eab n131_35 s131_35 (by decide +kernel)
    clear s131_35
    have s131_33 : Nat.Prime n131_33 := Hex.ECPP.compact_sound n131_33 0x0 0xb2f86a1260fb7b9b1660b0f92dda53255281846c0bb30011bba526adf5a3299a742391 0x29d1bb5c9a43fe05626462b170ec2a4d22750b328fe6d9eab0568a2d23bd64d749d7d39 n131_34 s131_34 (by decide +kernel)
    clear s131_34
    have s131_32 : Nat.Prime n131_32 := Hex.ECPP.compact_sound n131_32 0xf8e9cc7f5bf5fe1b9e6e5d45a0fc9844c9e4556e93f20ed508da0860f4cfbf64369a265893 0x3496465c2b4f8e423c5c921d9973ee9a25251a3a466abdbda1131cabac9d64fb05f521d409 0xa4ad1c877a39312edbc4dcc5c465a58c3c900a194412fede6b97861d71e98a5f6ea1f65a98 n131_33 s131_33 (by decide +kernel)
    clear s131_33
    have s131_31 : Nat.Prime n131_31 := Hex.ECPP.compact_sound n131_31 0x0 0xe0eafed3d4405c08da148ed223b8ee5700f866a434e30d7518095bc73fc2ae42acf7503843a49 0x537ac88fae8099072d9bb6bdca7538290ec510205129e006799f55758ab18322b7161dc0e52c27 n131_32 s131_32 (by decide +kernel)
    clear s131_32
    have s131_30 : Nat.Prime n131_30 := Hex.ECPP.compact_sound n131_30 0x0 0x8c9254bc101386210483e492323b018da72a883e6abe76a97b4a5b3cd1dfd3563b3a88b6846b8d59b5c2 0x218a1a7e85cb7367235f8110cb2f22977da28b9132c7a297dc16870e052db65011d7709d1cd773e8d454 n131_31 s131_31 (by decide +kernel)
    clear s131_31
    have s131_29 : Nat.Prime n131_29 := Hex.ECPP.compact_sound n131_29 0x0 0x4a4adec625f468fe295a5b7709e87839169b8d75fcf6fa8b63cbb01e4f27690f666b56f2a311305d0573423 0x9ce9c87e3f3aab8cb98868c61668fbb6db47e863b001ae826dbed589d6b416602debb0ad9454a725be433fa n131_30 s131_30 (by decide +kernel)
    clear s131_30
    have s131_28 : Nat.Prime n131_28 := Hex.ECPP.compact_sound n131_28 0x2ad648f9afdf8f76c235c1ea6256d96970485eaf09866ea16f0042d0cd8b1846e6f68231abc2640cf9e3a2a9e45d33a5 0x69c587c7e4464b5ffe05e274fb118ecc482af1e9390e017be8ba738511230bc085a92ea6f49d9585bd9eb8da7a387f58 0x11c4600966887d6c79b75fbec673a8e1f687f517ce7cf9a733083d6b8b483269eee2cd2a7361e172aae13000c99aec74 n131_29 s131_29 (by decide +kernel)
    clear s131_29
    have s131_27 : Nat.Prime n131_27 := Hex.ECPP.compact_sound n131_27 0xa47b1d4a528d9dc2fd5ce94cdada6a2ba9109dc9dc4961af1b10d90a7032e4c2b17cfb09f9d28ab40c2e00617d9c562c 0xac0dac708e74fb0c3c9622e0248cb4c39bc9bcc348112e80a2fb7b57694e9a1012bb20880b44837ab8e86b11b41edaac 0x34a489fc76245ebe9156f21af000e58eabb7abe8f0a93d32edeeeb72415ac906501b129abb5ba250c405981eaca0d244 n131_28 s131_28 (by decide +kernel)
    clear s131_28
    have s131_26 : Nat.Prime n131_26 := Hex.ECPP.compact_sound n131_26 0x426f0c960adb825833d05300eaec0afa9ec09a6ecd8241720a58e2db828b76dafe4fdf2c99607b1ddb67416685b8178f2bd2b 0xfac26237456c81230990c5efb4ba261b2c5119433354401c924cba587f0370fe44f83dcfe87f72bc708766c8c4348b02c1db 0x12cc1596149727f1166e2e1636940dc8b4f33d571b89fe9969a4ecfff98e31be3ccc896f848044eb6cb3a0f9b8f5522641cf4 n131_27 s131_27 (by decide +kernel)
    clear s131_27
    have s131_25 : Nat.Prime n131_25 := Hex.ECPP.compact_sound n131_25 0x7ea505820d4b39d0b143da9d2d5d0cfc94f8c2683289edcffe398a266461904547f3aeda4e0c42c66d7f7b930bd9ab78dbec396 0x92c7bc111fa7cced72d76703b56066852163e92ef0773e420f20167aef2366d1e7e21acdf4c4d2696f11d41768ecef42236ac5f 0xc6eb2b368d00f24a86d30f9b3acb9e18ada88f6f79e595d52a507fcba0127c5455845ab8b0238a5dcf6a809f05258c4259df00e n131_26 s131_26 (by decide +kernel)
    clear s131_26
    have s131_24 : Nat.Prime n131_24 := Hex.ECPP.compact_sound n131_24 0x42cb37c231e55a85af9f2c972a379e4f8056c004e40cbb8ec59c01f546febbd4907a0eb6fcda4fc92de61e3cdf295c87ddfcb86807a 0x16943486a20ea44c826961341f5174efa53dfa6af64ff8fd4cfbcc993276e58eeb5c8067706fa9ab6905f85c92db4524cd24fbf43e0 0x463000d60ae6f27b91442c07810b1748da3a3a70ccb99955fca73e5b5679875a76b5d3d7f5d55fd62fb0343ffc6a331453f8947270a n131_25 s131_25 (by decide +kernel)
    clear s131_25
    have s131_23 : Nat.Prime n131_23 := Hex.ECPP.compact_sound n131_23 0x6548ccabc62f730cf58395d4b775f4433ad81344e215b5e8145e4242483bba10f40d59a3e6872b9db701f554f33f59b4c88697a05c11f799 0x17eb9d64d10cf69a17cc4750e59c4dfa375bfe0e8e21a3ad7836a002733b1bf0d0230d956e2f630497bb16780af77baf789e9cbc2ee1b7cd 0x10cb8546b81f7a3c2ca59bf0ade8b5d52c04cca7cb6ac28ab915edf5e629c01f3e3a6c864703df0fcac05bb5180d7eb7e0555b61e1402e16 n131_24 s131_24 (by decide +kernel)
    clear s131_24
    have s131_22 : Nat.Prime n131_22 := Hex.ECPP.compact_sound n131_22 0x135742654a3a713965ac0a4c116dd5e1d82e8275a381c8e92b3021a071fde1d3159394cbfce2fe50caa807d65312145e63d10fea0aaea4f8b8b872248297 0x9bd6e6b0ba218dfaf7566a0f516563f830109367095da749934667511400df3931d213f6c01f7386e0ee87db9cf987bbd76ecbc43ff27cc45b786af94bb 0x7085acdaf5f17c732b4db229ef07685f24be1bbb8c8bc1305e191e32fcfc2c20def03990bffb1f375f65f0c0d6c3826e02e0d97164422e834361fcc9ff7 n131_23 s131_23 (by decide +kernel)
    clear s131_23
    have s131_21 : Nat.Prime n131_21 := Hex.ECPP.compact_sound n131_21 0x0 0x99e1b134f2445bb00c9cca9cfec1501aeab9f1342982ca2badeb935050a50396f88c043d6347350c1d96d12dcc68207af641f01a05aa7cded47632a5f2f455e 0x98642d9c77d2a6383e44be842be58319e94143b9e5514298fdff9f62abec142357f32ca2fbeb74092cc920219e7441136ce49df8cc67324bfdb76b5a4b0e356 n131_22 s131_22 (by decide +kernel)
    clear s131_22
    have s131_20 : Nat.Prime n131_20 := Hex.ECPP.compact_sound n131_20 0x426fefff4084014b8115c4010e1f306b2b927679ee6e73deaff112e23c2bbaea6bf3d8048717699ed96bdd8350405a71e291e1e8e04ecdba50bc3d321a3a7103f8b 0x12970f743bb54de9927ba8f626561da697b0be4030ad2c09ae1d5a9882c964d79ed79ba4d7b6667d961d9a758edb6cae7269285bc4708927852e834aac619a8bdbf 0x1b81c1049aec636e3fcd8804dad60f24851417a5a52f97b1c5baf9513eaad3fc99a42713d69b2c534dc5ff7633e3ab1e08f657d3cc89f07e19487cd834017db1c66 n131_21 s131_21 (by decide +kernel)
    clear s131_21
    have s131_19 : Nat.Prime n131_19 := Hex.ECPP.compact_sound n131_19 0x13f4281e4d0c580142b7acba5131d78403df06b0637f64efae90776959018727df5c1ffa413da45a4e057ff5f0a03cb33578ee1d34c79c100e0408a082ef38454c0f66 0x3204008980e5a513a13be49e1bbe6623b6491c4321763da88122461506334c4dfd952722a061abb6854000749f0d0cfabceb92d46f86c656478899fb2196a65438a90e9 0x2f15b8bf9633f270330d25ac09586231dbc0b908e7be8c08fb9aa404ebb06c371e323b8a12a1021b09c2c62218653ac0ca0cf113b3c933d090fc5e5a6b299d2d08d3c46 n131_20 s131_20 (by decide +kernel)
    clear s131_20
    have s131_18 : Nat.Prime n131_18 := Hex.ECPP.compact_sound n131_18 0x3282d7fdf2daae2e40ef0d05b0208691fae36dfe9a268c6fccbcc2a5f171637491173cd12ed5ebe7767d6ce1accb13e389425b33370795bae674ea93e46b7df7bdc9939a5f8d8ed 0x448e048deb9c3cb69f0173359a444970b874e4cdca5ec7c640b1e23190ae497609951768c38da0b225e3c2dd338d858c4ad63d371fd4d63ea6e70d676ba5957ce52bcabd4cd73659 0x784309981c1b063c2a2c9dfd9677fd6402503a03c82a0ae38c2beb29d533b7d00dd05b98863d2fc3b5bc88e1091ec35e11bec43c8f4044305c0b54860e4ee1642a7fd77ba51f85a0 n131_19 s131_19 (by decide +kernel)
    clear s131_19
    have s131_17 : Nat.Prime n131_17 := Hex.ECPP.compact_sound n131_17 0x34cf2a7efa878cf9fc815174818ecc913eb0e54267f6f4eab182d54a776f3e4bd18bc5fabb25568ee9b333c3a073cf3eff382ffceeace5c07a9e46612db065d87d46818b8f309c99eb599b09 0x2688fea653a2361b14b387a912795662f3ff2d9d7e263cffd9f81c235fa87947b2996e322b06327127f78b93e3de5dd3068aa4a03d8a5beb167a57c3a2c5dcb88590735323ac46549e88ff4b 0x2f7c7f6c232200a68faeef4c3b007636ba39382e5d30c0c9f5f208158a3a1658ed7a763d1a81ba5bf69ce5fafba38bb308873e81c9d49032b0596fed0d1d610bb050a58c85c693e94e49e6ee n131_18 s131_18 (by decide +kernel)
    clear s131_18
    have s131_16 : Nat.Prime n131_16 := Hex.ECPP.compact_sound n131_16 0x649d056b65767ed959e2ec006b6520f194b66cdf80bc9154e03590a952e64236baa6d100ae895ae67eed68d5959f24fecac99f7ef3a296528e6b829a554aac58a31550dd77790357b1cd658c985f8 0x16e81115935db9c444405bf9271c8f1f7461dde4b09ecb0e685791208f9e50abab6002be2e51b3d1e3b9643360379b8c6b0fdaa7b2f778e8b41528ba9e2deb4091539c7ab6dbd824c06c2883ca3c70 0x7dc79f9d708d1f3cff16cc7af53799751c1e4d24a243a9705f728a08030c73a707bfeaa2e49b8562d929481ad2e6906656553336316feae415b25ded35af899029ed10e79f2fa7fe8cef12bedf47 n131_17 s131_17 (by decide +kernel)
    clear s131_17
    have s131_15 : Nat.Prime n131_15 := Hex.ECPP.compact_sound n131_15 0x0 0x15e07dbd0ac810ce47019c32eb654d9d82948a81570a1a5025076ce65c4877a54fc41acce7e9af30729e0a26de96fa401920769a526b7315cfacf4df8546d1e9f45081ae2a0f8ecf9b64c2bf48ec03048a98 0x7ad1a0c0f3375704aed7963d7b86cf5ae3d9ecee52a165954c06b0f52548933eb2431a7ecc5a00a3b5c3f2350392c88563ab42c52b70aba0a7e9bb745e301e89d5693660b9a2cae57cacc5d9a04dd61829b n131_16 s131_16 (by decide +kernel)
    clear s131_16
    have s131_14 : Nat.Prime n131_14 := Hex.ECPP.compact_sound n131_14 0x51a7a9846181da8f5f814782ae1203ff98fe790f66e52c2c3c65188872b9dfe1084cc349e9c2eedc5193ce7517de3bbd671b19b1826b3e68245ca48747c250314a8e1d7fa756721ac9f4712d19920dd62800a26ad5875ad 0x4750d0ae83a893b3e38a184b00faddc7c51385e4256f9d85706ee7319dad2b1546677918e382e0556b36b1131622f4f4b369e81b74423f1f6f885f6d05f2039cccc03d0cc12b292e7f24f04a9fe0c0cc832b279c2501436 0x1459f7be23d5673ff0f628e94fdded3dceea5db3164aaf556688e7445c4529ffcd7535076bc22cde447e678314921c06a236e39470bc04cb89aa981a98adacd10f8148a7b9a9c663558357e619591b540ff6f49f666a26d n131_15 s131_15 (by decide +kernel)
    clear s131_15
    have s131_13 : Nat.Prime n131_13 := Hex.ECPP.compact_sound n131_13 0xf17bd34c2e142c5e3b3f3b558b706d034c4d706a05779eae154e4b236258a55b809b3a1826a0a5e992406bb72561f00159a6b81d3d5cddff37eb3ff21d62bbf3e19f3f7d6d821787f2270dcad9a1a322f2ce6fea996c059b8 0x3ca9853d8639bd5d9faa3220b42ad325ce295ca22f76643f33c26ab5f464c726df1ee0e18efb5fba7008a2536f3d968c2a78d590b7b6335f5a6e221f96bd7d730c4f070f328b3ed296ca6b0e8ebed356c749ca4e10ca27c02 0x146de837d392d3584e03a813ca804e6d035e41557a7dce261d0a78d7dc6b9dfffc72d636dc1581c312d564e1c8de2529f869c41d7ddb903e8cd8ec49c67dc417db721e0d21f3fbb027da7737736606d112b402e466ad91c876 n131_14 s131_14 (by decide +kernel)
    clear s131_14
    have s131_12 : Nat.Prime n131_12 := Hex.ECPP.compact_sound n131_12 0x57f6bc227ab72ca867bfc8fe2c042cd7ba6c401c5173736c2bb2b32422e30c18de106039d8e8ac9ccc63e9059032074134eddcbbf3ab60369d4898d5a60feb122a464384e1db5d33b86681e8c6b37b0201d3cc87842abe0707 0x1a8544c4efb3564097b832100e4cf167db91382cc90d22b760270c699174826978af5d64255a8bb5fa219edbdbec2df7af61eb00d2c2098aac83ac94b48223a88856cd81caceb66cae9a4f1947000d826ef514af300b800a02 0x41792d3154f905c506215d47963440d51e29489b5467ba89a6c71f4699878493cfdc426bef36799f91d9ab38f21ddbc6ca0caa7d4236bb3a9098f3ae032443e81df3d36c36e8833d96bc13106b77c52b84be2d119ca8ff9c40 n131_13 s131_13 (by decide +kernel)
    clear s131_13
    have s131_11 : Nat.Prime n131_11 := Hex.ECPP.compact_sound n131_11 0x15472ec0e6bf8c56d946de80f1b4564a6e9eaf2398fdc9fd551674efe24ee20d4a9affbf7e506a8caddf1742eb655abae96f3d767b3ed78a3682adb7b9b06b04265ed3e246d18c6731552e1abfdaf9d8b32c6b2bc7db0802cfc5b3c4 0x216af5b0cbdb630374a9560020c7a2f7115d3822933426e679211a51aeb44879c0f416e72495bdf3e540324dafc30db27ec2a9f4e19b345d53620003e19cd2ea0089bbaa1a17cc027a54f3b07e3eb59d709712ebe9111c59448272d3 0x15a60d377ccdb66e42da2b9c08bfbd7cb79ab962914aaf11c14282e86d254edf0f6325e16872d93d9212b00de3ea83db4972517d5e85c6f9fca7263f690c043d9bb12fa06a50da4543a5e9477244673b29824455482876dee59e35a5 n131_12 s131_12 (by decide +kernel)
    clear s131_12
    have s131_10 : Nat.Prime n131_10 := Hex.ECPP.compact_sound n131_10 0x0 0x10bf70ab0bb5a8b83b327a7e77e2a73c057235a658d4a363a50bf5cb5dfd59ace9ab4ffa941a008a6cc894fb4b4abf3964aa14aaf67a4e62c17e544fb460ffac0ff40149095b15362573d34d679b1329f4cf8852e140c3ab4de47284001857f 0x803bbfd4385bea615066f0bd5de6afd0897543ff9641dc4b4f43ce4c979f90d90439c33d497f46f038b1e645a1b333da33b1299ed1838067d35c01d8f6a1c89b7712b8dcfce9a70fc69a7a2d23e925c37a12dc19a1c2511bca413a393713a5 n131_11 s131_11 (by decide +kernel)
    clear s131_11
    have s131_9 : Nat.Prime n131_9 := Hex.ECPP.compact_sound n131_9 0x0 0x34264bbaba6ec6f56d988c5eb8fc88ce2742c512c47b0783e14f2bbebe927a63f891b1497b2f9acae1b7268a681aaa60df6852f86e00de7f4431933e37342382fce50436d4ac07cff30ce0f1f9e4150b6171478fc3150eb94d9adba393ccf2724 0xe4d18cc0382a729e9b19ff6812d6236039e0419b5725e1ce1a35b4a4ab1b581a37d7b9e26723fbb94bdca312875ba2a23808cb40c8fdb1c7679eceb1decf55c229569bc4b8364314b8786f790528604328073aa2597f1f2ff09701b4076f557e n131_10 s131_10 (by decide +kernel)
    clear s131_10
    have s131_8 : Nat.Prime n131_8 := Hex.ECPP.compact_sound n131_8 0x0 0x396a048e10e3fb23829d491f42dc87dd0cce8a9a896c41ab4155274e85557b0dc44db30e848f73180622988c7049a8017b3745d9c13d4063e2461d79f125d573f2cd52b97e340646139fe868e45aaa500d53c5cda0999cc1524cff719305d6db2160d8 0x31f861c743ce7a1039d439bf48d858dac5ce64ef393f9deef31001ad1b5e536b185084510df7a797cda089da7852b2ce4c8886852a88d223ca9583bff9769ef64c511c957e7da008daf329c7056a989be239d95fd650b59552d23512e21ab0d7f1f0f9 n131_9 s131_9 (by decide +kernel)
    clear s131_9
    have s131_7 : Nat.Prime n131_7 := Hex.ECPP.compact_sound n131_7 0x132695d29dbdcd7b627a805ad22d9cd2a5653f46db9e4053f2f6b9ca37c9228f523a3f5c09851cf738bdd7090a03c8214da560e68be63c86eb346e728f2409714923723832a3d19aa4cc1905755859be6194278950d917cad6f96bbe59cb0825500d3d40954f486 0x9c368e2e2de33fd9c31cef1dfcf00df2bb38b7fc007f3270759b79f4851508f350fed97d8a32882dd6e08f4b414836af6f12a20ce0fba8f8886eee18cb4073aa6cb67afbf9e3fe64c1d8f45c8459ff007b0a0b0bf340cd9b76317d19439aaa88d450cb2f7431aba 0x780858606d0e651b9430f8acfcaaf8447639323fe7368673a1c556b889d15c4298043cbcb02723740caea4d072b176e98e5b7f0962b2725d5040bb8a79e2f99857256fdb19f2b1355b43e5db30a94d955137a9d7a0e806f3204644b64ab69ff5a29ea4884ecde9 n131_8 s131_8 (by decide +kernel)
    clear s131_8
    have s131_6 : Nat.Prime n131_6 := Hex.ECPP.compact_sound n131_6 0x20ed45878731e2d646c230fea53e7f1b4d6b9402daea9308061721acc940516f2927d40ba21abd4ce59da7ccfe894ed447e9060e6d3765aaf3f38f6ab672358b75de0782abdcbb52159a2da7634193eaaf8940d805fe4c615d76893a2e4daa11c332eed4b79ad3b3 0x15cf7ca58a2df074bb61d70c0b4e8924b6317dece9db6dba4e757a71b7f1c766e9c41a3c0157653abc2b182cf5f01bec4a862f301e7fef2074a6bf44c962e399a88b8c066d61c3c20eacb3e96a1ab7f9febb666c0133e2c7da1aadc30e9da49a4ae2f3c8aac1670 0x1814e8c584b8631aa581def4473bb24005368ca288d01bb1886882bfd092d9bd60032fe815c2ef2e435d4455c110ff9b74fadb8fc28105174d824815c5216efa91326e1a51fb419f4296f6212ddfdd62530d8c7225fdfa25e26746f6911bb038eee4ab6d4077abb7 n131_7 s131_7 (by decide +kernel)
    clear s131_7
    have s131_5 : Nat.Prime n131_5 := Hex.ECPP.compact_sound n131_5 0x1433ba97d955727019934b54fe4a1955eeb895ddd137c6c593da30fd7eb65602996cd90cb741d8dfb11c7769760d86814f4881d654d065aa8bb79e7f6e4cdca0b67b71099a88497c7217a0d664157802bd967b558c393dd5e81df1f7a56e892157936f54906c271e6313 0x10fb0199507c4b571793e8864b96725ac94750138a1da6d31ebf3c609febbed2b94d1e7d19ef8e4e71f59f7eff509fd16b6a96ce7a1cfedded7b9aa2acb4c8731d47566c3c554fffd9c1c5e313bd9c8ce54d11ed6d4f2e314def19b5ee3906c3df50d92ef2a747ff0abe 0x22768d73fd221353250fbc8997004f0e4781ec3626d6a4818c2c0fd668e309b8c0b2fb7f1b221a6e2034648b57811751a0dc6252bc0b41678d511994995a5ed4fb610d34c2728e03c85005360b79d70b6c6774ca4ca4310f17c7bf1fc705e0ee09d6af1f40230a0f618 n131_6 s131_6 (by decide +kernel)
    clear s131_6
    have s131_4 : Nat.Prime n131_4 := Hex.ECPP.compact_sound n131_4 0xdc3bff74dd9cda00000 0x566665423ef6237b08451e03a88644efa9553adfddf929ff3a88832a076f208d9196a0cae7b8cbeefd164d6197e9d7f606f0a94ba686e607e2efa149a55fb8e1a0fd6b92b90e19da74c19f35853bbed9dc1943a88f50aecadc46e58843452350fbc50e4b8a60cce23589b4ffb5 0x12c382e50615b78620a638870b844f11cc62d941b8ba2645fe8018549176d0945681de85b6513b5eaa0489fd43891fdcc3349c92aef896c8355cfb5807473129104d5d14e94aeb06bb79ba6ada842e42dd79c7c2e0fe83786c370be46bebb8c96de1f52e0ad8ce596606571e028fd n131_5 s131_5 (by decide +kernel)
    clear s131_5
    have s131_3 : Nat.Prime n131_3 := Hex.ECPP.compact_sound n131_3 0x0 0x129bfeef9a7b270a669bd8bd48eae05bbf887dcf014d0b51aa1ba17f4810bfece88846d099a5a87cac2ad81b3954be699b63157a085e5f3243fbac4df1ca31060373c60ca859e3484eac72d444136c5e316848879530267c1df22cfcf20063539d2c608806e91cfe9b657b1cc8c4746e 0xde01806da07b75a46b08f70ab5495e639e709964adb275f368caf8bd9e9248ddd9ad1f487779176bc4ba57c44f6458cb28810bb67daac201211eb96ed272f89e28c1af02f7be73ded9e0cdf63d55969a3c10a7e1ca5e6e218ade3d3b31ef7e259dc0dc6d0892a6395994f7edb1e06c7 n131_4 s131_4 (by decide +kernel)
    clear s131_4
    have s131_2 : Nat.Prime n131_2 := Hex.ECPP.compact_sound n131_2 0x1f7439341f159a2e7d558d834e20a1365ba312b89d37fe1050e96fb133f8260adc22ab998da4f111c03a4c3b5ae96de90850376a350e56e9e345bf660365713992a7c3f4a7469ec31e2660e71122b7e405de10cdb5d7c8bde1c73adf130e016521191f590b8d3ef82856b18c833634b7a6 0x4321dcd7e73a016a39daf9780ed16213cc11133290c144ccb9ba1e95d4bd5448072612cf3fec9af0b0b874589549605f12ada14703521b2a5d5ea3332d8e15909f849e7b4178ae817778e56822c376179b37dabec46f4350ca0b9074db9f2cddb4cea0f171dc35710cae39ea9711142661 0x340dd258bcdb83935b3a94b3d7438cce27bd9ec6d458a3113755077cbfe83bac7bef6dc7fabce9def249265be7a796facb3fbc50e687bca6149919b248153bb7debaa62be98e853259c9d26a55ad178fd44df2ab217315b6eee57e95d3b41177e0023656c56c5fab4be374f46c44b0631 n131_3 s131_3 (by decide +kernel)
    clear s131_3
    have s131_1 : Nat.Prime n131_1 := Hex.ECPP.compact_sound n131_1 0x2d9b15fbefbda5f08928934f507b167efbc8db132c2364533ab3bf3a29f1534143b19a7790ac1d71d9fbd10825d3339ca9bfc3af9bc54db721b0568b82b09e573a725629f9fe97a9b891dde81374516044f63c4af6bd8784c0418d997ac2988e8403ddd4249fe2515b075e64255e79fb3102b0b52d229a1 0xfbc2949d4a44ea6bbad04f60a7085c947a9998a77b7162648daf5fbcc92f4013da123728cd84d2957b47e6bf6519dfaca14032d5a9dc25f66cfe0a0a433e062e8dee9a3d5af32a311f70696fce72ec9098c19698ffaa108ccc1701a967208f493234914f78a54069c4920b316bb2fb0ae6250b38b7a97f 0x20148171ff47ccc98b1157dfbbf7d8613084c34c0bbef2f2e4bd4a78e219e61299a47c28369ead897beb3c3c944980c9f16e16de18e63540b5b858be06adc2080156b05e55eb85bc638fcd5317c06a314a3ab2b328f7ebd5b8e091654cf9b4484958f3c78b653cf5696466d20ed239a450951ecd7b23dd6 n131_2 s131_2 (by decide +kernel)
    clear s131_2
    have s131_0 : Nat.Prime n131_0 := Hex.ECPP.compact_sound n131_0 0xe24f5af28652437686bb7fb42639dc03414f0029c788e83fa18cd668b714649dbf4b98311ab17a2bdd5fb5c1b6f056209296810d57592eb4a81077e5a109cf249f9a3cf3c2fbef4deef249058eb4d16b280454065963e609ec26b1f9bbd4da5f1cd304251bd266ad1ce19e812c5edcee2f5f3b750e49f0d89 0xdb50982534028eb19d08813e5a59adba8a3cca3e29426855b37be012b68e99f4ddc2e165fe2cb4a371d0b98e033e7777b4d693d24cb087d9f65ce6384bf16f361a73564778d0026a004d71bbbc490208df9c9c97618eb99e43671e6c06ae421ca09cdd7a5c6fe876e1be026fae395abfbc0eba470e751071a 0x27d1b766e548808dea592d01ed20a3aeb77ea13405462f830f7d89658089fe84ae097cf2c7899eaf7a1eae01ce00855ce72442566a7c5e42327440588ed36a82e60ce075f6997dc0194edc04c294097f52c6b2faddfc293c5b2bce5140e25ec2344403fe687b55c3fc65eb8c0ff0b3afcdba47cd5d81352775 n131_1 s131_1 (by decide +kernel)
    clear s131_1
    exact PfA38771.pock_of 3908177000747348321700100759308398929805153111668611880351469501101790517001229002312460060980213102675619607636584941527790930906235562824079949016718014203749011797888980406196495862653449645285465653919281456479491361528965182486538161242107442955100036959501529904367137665909362506870253689250783262801 9589644416650800 2 1019 [(n131_0,1)] ⟨s131_0,trivial⟩ (by decide +kernel)
  have c132 : Nat.Prime 2903775511555279803023174864166140404845228761969778627101141839318630354131913148718157825308298335287985368473982611555148661663333023178291402119421484553385515765831512441803996425951513086447100980862026122164262081616021130587497853802885830115639327460909636718944783285770656342604598491113326157850219 := by
    have s132_32 : Nat.Prime n132_32 := Hex.ECPP.compact_sound n132_32 0x0 0x10a228a5c9e7cecd510cde84de581cd09a86 0x35f904009b71d4e774e1e0a1b9205bcc15c4 0x1ff2814ef6437511078a42fd35 pc2531124734637035775256571346229 (by decide +kernel)
    have s132_31 : Nat.Prime n132_31 := Hex.ECPP.compact_sound n132_31 0x0 0x2419c650712d5e439672b3f08f00aecf877322 0xafd057e2a66c8ccd126986cbf908cfdb7e863 n132_32 s132_32 (by decide +kernel)
    clear s132_32
    have s132_30 : Nat.Prime n132_30 := Hex.ECPP.compact_sound n132_30 0x0 0x69591c04a2445d0e7c2616d4133f9041d675677caf2 0xffca0ebb6fc1663c808fe4981d216043467a8d39054 n132_31 s132_31 (by decide +kernel)
    clear s132_31
    have s132_29 : Nat.Prime n132_29 := Hex.ECPP.compact_sound n132_29 0x0 0xb0f335b3bd24b244b7c7fe91cf6150b138fd22bc608c1e 0x3bc4ecc7c319da1bc0693b67970f31fe30338e497e79f05 n132_30 s132_30 (by decide +kernel)
    clear s132_30
    have s132_28 : Nat.Prime n132_28 := Hex.ECPP.compact_sound n132_28 0x1a7ed41fc3fea817bcfd224dc76ac5205464cbb60f7a00afc08423 0x3680a00dac0ce801cd3e889ddf926f73d99e125837c393068abdd 0x14f94e5c7aaed0525bdf55ed7ef38f42b02b419fb326dff7da0a9b n132_29 s132_29 (by decide +kernel)
    clear s132_29
    have s132_27 : Nat.Prime n132_27 := Hex.ECPP.compact_sound n132_27 0x0 0x145cba1ec6ce492a67a90100e9bfcb13be27e22464e8beda10d552 0xb079d44181e60b0137598df44bf23ed5e9442561ec6e5fa8931ed8 n132_28 s132_28 (by decide +kernel)
    clear s132_28
    have s132_26 : Nat.Prime n132_26 := Hex.ECPP.compact_sound n132_26 0x0 0x440e79d1b9211b93cd2539fc797b0c42fbbb4fd32dd46d1c914c8cd1293 0x1ecb4ee09fa234a21ed93a054d722626443e666004242d40c1f15be1566 n132_27 s132_27 (by decide +kernel)
    clear s132_27
    have s132_25 : Nat.Prime n132_25 := Hex.ECPP.compact_sound n132_25 0x0 0x71cef39179d01743f150790490998b3497fd81b093fe4a9e2fece1dc89f07a0adbc 0x19a9cbe94baeec516558cb73dd614996a519aadde054757dd38dd3706ed7bb92a9e n132_26 s132_26 (by decide +kernel)
    clear s132_26
    have s132_24 : Nat.Prime n132_24 := Hex.ECPP.compact_sound n132_24 0x52fb67e1a734ece9f11f74886c089944d4bc35e32fdf316f42f704fa9fded14131cc97954 0x55b1c3fba7b9215597cff3ab67758c5c6018cbb2f23f96b96d61a915e9cb93e3bc82e6e23 0x21d21b94eed0fb1fb0461d34621ae18261875b2d0209251b47106a403e6c4ba60c6c2f9d6 n132_25 s132_25 (by decide +kernel)
    clear s132_25
    have s132_23 : Nat.Prime n132_23 := Hex.ECPP.compact_sound n132_23 0x5ade7e85271d6b6d263f3d6a8bd10c9d171ef40c5a555a8f0b60810ebf6de4a7f254b985edb522b03 0x1d7b0610db5972c1d8e342162cb31781e1bd959ef81771497163b3be9774d8a3f41e768fea4f4bf46 0x1b820e621d76741e83d738906090cab014e10e7c5bc165eb846a9c71e96661dc93f8cf58ad7c9eee5 n132_24 s132_24 (by decide +kernel)
    clear s132_24
    have s132_22 : Nat.Prime n132_22 := Hex.ECPP.compact_sound n132_22 0x10aed93a722e66b90a059c468fab6150d73eaece43ee72a2a92f49d43624015f41d13741afcf1d2e6d3 0xd9f338aee79141dc54cb17708518532311b167daf1f7a1a45f47dff7d3666738c09bff76bdcfd9d764 0x724ad4cd6408a720675dd645a4efc22938d9ae317dfa3f3f1dbd2f9eed4d8d5cee081276103c9da79c n132_23 s132_23 (by decide +kernel)
    clear s132_23
    have s132_21 : Nat.Prime n132_21 := Hex.ECPP.compact_sound n132_21 0x33ef044a904c5116da622a14a9a20cbf6324e9b329f8d235ba666bfeeff5c20acd9dd9cf4f3d17c840bf1db8 0x316ca5bab053090eff6e8ada3f4f15963f4e55e38cebfd0a25be1bf18d25df5fd22d91c12adea09d57ecea72 0x1881ae6f4d6291ffe9f60c1607ab4cf0dfe4e26a7f35ebca929eb67ce55aa14ce24c8fed8583c8b6fb43803b n132_22 s132_22 (by decide +kernel)
    clear s132_22
    have s132_20 : Nat.Prime n132_20 := Hex.ECPP.compact_sound n132_20 0x0 0x7ae5225863244fe88299359ccf173321e254f6da2567d4b8faf9cdfd783274cb6494f01ccfcdd24bb639f40a67d8c 0x28eafaf0ef583b5dca2f990fb919d1860faeb1e555f88b7bfe644e63e1bd1c0e3df66a886f7a0f56503d97375b890 n132_21 s132_21 (by decide +kernel)
    clear s132_21
    have s132_19 : Nat.Prime n132_19 := Hex.ECPP.compact_sound n132_19 0x1 0xccf8f137a28c9d0e3cc4f91675524c35765e2466e38e736e4dcbb735f01f5fdb362da5106190a68756ba202b9517f623fed122effdc 0x24c29e9f64685373a88e1c5561a68f01da9c9f1cb4ae0a91f6566cb2e090069f1c537b0a68d5daf9d882881dc2f4ee2d287b3654368b n132_20 s132_20 (by decide +kernel)
    clear s132_20
    have s132_18 : Nat.Prime n132_18 := Hex.ECPP.compact_sound n132_18 0x2b39990faf1cd7db77b9c2237a8b50a9ebd2f0d7f85bbbe1b16e99a4a7f419719f605539ce54fdc1aafbfe36148e0ec8ca5dcca632db1611316b 0x28d32d402c211b384a2d75bd381af81bad1fd6b58ffc364d28930439f4c8762a8be72713d4e95204f23582bdabe34a57a5f85a0bf1650ed0cdc6 0xfca4759a584c3b037c01a34b0f857506a79ea509cf7617fdfa8e9481d6beb4d56a38ff07b1b179a7f7f957ca6d636eb2854f99199628e886b23 n132_19 s132_19 (by decide +kernel)
    clear s132_19
    have s132_17 : Nat.Prime n132_17 := Hex.ECPP.compact_sound n132_17 0x0 0x225d47e4ed733d4c6b55c78454eea251ab281c827193d19caa8c794744ce8f49ce601f3e6f174e2862ec4aaf825faef8551f031c250a763e957f56adca29e 0x44e833f518735ac7b51aa678bfef9947c7067b61ea663ad50e5e47add6c21b0dbefe90045e80695aef205d6c54949fcb66903b3307d1c1a1064da9853b9 n132_18 s132_18 (by decide +kernel)
    clear s132_18
    have s132_16 : Nat.Prime n132_16 := Hex.ECPP.compact_sound n132_16 0x71f73198d326257a240d9d81acf2d2a6c28672ec7e72c7dd2337f3606f935cb538be5e042fa112c81fd1d4f983b0d9d56cf20ddb8ae57c58dd32b914961ac86f78b83 0x7197478bc29b8d4d24f4b8230f9dfa0f2a8a9d5144eef92d9f5810658fcd9a191983998aa3693640c103d7297c2be8a1a2c2f22e6c0f5f9cc8d771b673ec9105c9ff4 0x64dbfc850cd7145eda321a1400e7f98120448154d6f5055c270291741401f5983e62213a40dfb3f653de520b924cbd27fa03d29ee4bcf919963c8107d6a4edf94d61 n132_17 s132_17 (by decide +kernel)
    clear s132_17
    have s132_15 : Nat.Prime n132_15 := Hex.ECPP.compact_sound n132_15 0x3ee67e842979f9eea2fb3813fd90962356ca4e4a4b6989ee39887c7afd76bef1b94e462c2ab4585a5f64c6adf6223d73c8369be202510b84bef2683c0bea7740e315dd91370621a8963 0x12f8f0fc7167678aee0c3fdf4d0030b8a4d2e8e5032a081ff55b0335a7dc62b1046d3134d33c8439f6e00bfe687c585c39d36593b839d96b81edd2a934ab35131f044bc579b1f2cc5 0x5c8f2adf162beeca2c9069ef4f37a950ef396dcdf6b15fc795c3ee36babc13626d7af9c095224a9a3c04802d59adc951f7b2576fbe81a6236228d1175cf0ef17e41f6d040c3a1a3bc n132_16 s132_16 (by decide +kernel)
    clear s132_16
    have s132_14 : Nat.Prime n132_14 := Hex.ECPP.compact_sound n132_14 0xcca11e832e911b0af1ff37c234bdb62651b4a06d7766f93e77aed70be504d4c3a5bdfe0e4a62ca26188234be6d61108f98aea92828af7122bc067dcdd2ab416eda089f429501ba9a2e7bcf660 0x2fb377a14489da66f58a575ab7b95bd3ba41f8235a41b172355b708c951c2f29c21e619c0ae405406d8b004121815aff176d6f17c6374c9e414573cd36bf923d25a7209d19c1794a7718a3f913 0x402a81dcacdf350c299aa74d9060b1964e6a0a9e7305fa99b5500a9d934365f404f1fdefda1651547d37562478f490b2af9d851ca290147676a8d8f12bb090a2000f6ee08985d5e7bf11f24e32 n132_15 s132_15 (by decide +kernel)
    clear s132_15
    have s132_13 : Nat.Prime n132_13 := Hex.ECPP.compact_sound n132_13 0x557a9255c4c61732cd508e47b57574961c618e58fe75583fe40d5d298b6a3fde1685d75036e987000d45d6f382ff763258321b901904982d0a6b1aa1e904771c5baf3fb0c784aa52f632fdfe3e6d453 0x215b8e79852412d432f5d78972ed40c1065fd8294df7c578313d8a5f4ccf36c4874d4dd143f4a5fd0a92c45d68135d5c5487ee95cc70cecdd58b74b7804986f7b893a1a8951902290cb8f3136dfbf4e 0x40f47b2f06e09ac4e69714cfe7ace3e1680b3d8313d965ddce24bf744a6c41ac38f8ed1f498a7eaf95b4915e88948598a376e87e548aad6045b33dfa6aa5bbe7cc8dad9afaedb64baed1fa0d6f06bf0 n132_14 s132_14 (by decide +kernel)
    clear s132_14
    have s132_12 : Nat.Prime n132_12 := Hex.ECPP.compact_sound n132_12 0x19e177c39a8b6159d40dea4dc599be65aedd2c60aa60e840b0086ecf35bccdd1ba65ec4ea34b8bdc6093a697a3c849e50f30c9773ba626cf71b17322d25330240d58bb6583ea704737703408fff57de8fb 0x1626cce3c47f939b3ac777a4e5b68221bbdd7225e75b99c0c6f72375903b4032eb8c2addab83f2e8f78618dd9b79bb6f94f444cc44e6a955a0b6a4af967552d050523b3d989259544e97014c1c1cac0d96 0x1abd5339db924a1c1c11987aff2993f8d8d16d17b191e43cf55a88f1c3a477218f9ac7d0e882042aabfe4e7499d6b6d5399cbc4326c591cb77e608f1df69cab61c70740409b9ebe5d34af36e85132c48d7 n132_13 s132_13 (by decide +kernel)
    clear s132_13
    have s132_11 : Nat.Prime n132_11 := Hex.ECPP.compact_sound n132_11 0x0 0x4eaf3c4063797cf569c7494f96ac5ba582c2d2135c199e3baf438097e3c476d9514baf97da504729ff3866734a2f9fe425279791c2ebde2601faa5fb66a32aa43e2db1fcfb58df99787487410b213f251acb7 0x32e5310afd15548fb652eecab6f88ba263447b7b30ec086fa1f20ee5eae72f3c81b1459bf5c05ca2c2a3a95f53b67aa6c6dd9e96372d31f7e1ce6a5b7d45a6376ac8f81ea0b6ecaeff5ed27a6cfb79f7da7fe n132_12 s132_12 (by decide +kernel)
    clear s132_12
    have s132_10 : Nat.Prime n132_10 := Hex.ECPP.compact_sound n132_10 0xdc3bff74dd9cda00000 0x3d21487b59aa1aaea5ae9993047ea3cb57613a9d4a2b94d47845ba90e81c4d56aec822aec4813d8768a062edae0034dce95f3ac51cdb91463ad58288e616953c5214e6d7da511307d7bb396436ec46f41ac8a05a 0x1a6a14bc410771044d29e76d8a921d726a38dcfba2263a3412a8602f4c29591ace7d52a215e3ca8571f5cefca7542d2d38a87ac267a579156906768fc35394b85aebc1831498f32d85545bfb508080684a27aea63 n132_11 s132_11 (by decide +kernel)
    clear s132_11
    have s132_9 : Nat.Prime n132_9 := Hex.ECPP.compact_sound n132_9 0xc20c2e40e27be7e3bc7fe547d99cebf222b113ca03f3c296fc679e646506d91b9bf57565a137c709b982ccf2a96ef9f3764f0049d1dac52cde006c33eed6f6fcd0cb7c5d8f5aa224245a6142b4e53926a1398bc35256827f7f 0x7967e4eea3d53712d82d4e1ea33d7b9001e3156a52e67d396a38f6b373265ecbd932e85d8a31a72d0da2fc44f5ff0f3912e011504e18599bc1570d30b11ebfa2d03ce52a5bf46b75072745b62d499980f0401bbe0040b46ad2 0xc41441de827bb5ea211b2ee71eef21cb7a35f9fc96835c608a8f9934c34695617bbd67997e4b9c29ffe8673e91832d3411dc935bd19e9ec0a7d33449422db6d888b5b42cabadf9a4cf967167a49e366afa3c0481b5468c663c n132_10 s132_10 (by decide +kernel)
    clear s132_10
    have s132_8 : Nat.Prime n132_8 := Hex.ECPP.compact_sound n132_8 0x3aa3afa4a3755eef78af1d115648a197e40e62e841cb937d40f9ffe1241a5d8aa09406ad2d102b1edfb6709beac5ecb27032810194a1ef5db209a46cc1336d4270eeda20b067d06a84a9b52be493dad8990a37c98c7de21e68f626af 0x34e0dfca7865d190229ace307dc35a484032d03f09696fc9aea5576d9e1cf552e497e9378971852f66148c5f206fef2389e58473e6df98ee5bd2bff808ae6f3ea8c133def03b13bace478e71ae47e296d2aa333726f707e55af390bf 0x11c2154a796a68ac04bb649daa5e61be53c114aaa8b0540f0d704f808f12f57f7d1e07aa626154d978c7c8f6e178ac41ac3b22f83cc2ce09a6dc42e95fe6f96196b51dccf39a1e9c0d2e12e6cf2378c7701eda78d056e92d83404688 n132_9 s132_9 (by decide +kernel)
    clear s132_9
    have s132_7 : Nat.Prime n132_7 := Hex.ECPP.compact_sound n132_7 0x3937c7f6916e3a7de1f1dbd8a2c17bbb92c34ce0d513c372669cd46e039ba12c4058a20dfe3d93d8468d7f1bf62e6798fe042b2334a4131e6cd7618ee84a6a1df1d3adb6e1ac6012dd72a8a2e7419e4a742972b1e91c52a600797971909bfe 0x662f1ed17faca70145d0623eb003e05cd6067feb3a03dd2bca830408c7d19d8606ace0974d47d8df49c32e2397c5a5ed7de0ffc74ba14b22db89d1503828e24305770e1fc1d50a67dc021585fcd4f182ecf2b09506847909b84189a807ade 0xe0cd3f58a96f8f7bdaf0d1092fb0be70363f8cba3df32cce3b86827274f151a640c1e323d2b9b946fe0939f6f15a545acbd4e970f2b2a1f89e94e54a5c54a0b634cab85ee45ad6be55ef4152fee383264028c11d6ecd9cceb09584de8fe06 n132_8 s132_8 (by decide +kernel)
    clear s132_8
    have s132_6 : Nat.Prime n132_6 := Hex.ECPP.compact_sound n132_6 0x0 0x2e8fad260d4a5bef123499169286b5d3ec12f30f1c105e6abe63622b1ba945469e4902c75516cd6930102b9261206239ea3c9e9afb5df09583609bfbed7899c4acdde4d1d26a95b348f1082d17bbd293d7617e5c342590bd7db5b9d042eec0f 0x26c19f3ff4191dc09298fb5d8adcb321b009c4303027b99504038e9593c109095089dab71840269815b873f6e894077515823b2a4cedf427a5b38fde08ad7dde66c6153e2435995abf8cd0f686ce5ef3c8a62530674415f0d5b7e34a757f14c n132_7 s132_7 (by decide +kernel)
    clear s132_7
    have s132_5 : Nat.Prime n132_5 := Hex.ECPP.compact_sound n132_5 0x0 0x22d582e46dafbdaf0ba7e5170c297a0a15fb30952cf028cc7bef484ab3f73e5a9776ee108b01d1cb588e2473a0ac13aa32ed0a1805cf641708d5e0ad471a9f695cceadd6fdc5532c6dcf3bf26e11c99d9a354eec189910cf16887f45f6e9a5e6df 0x41c095c2fb1d13a7c7e172140d171e251fff75e90c9e9f61ef97b905f817d5f02f27c96a150958babada4293f53816a5554efd88af02a8a49c4bb3ae55b6249f4a72e27a8435aea9dab30b5cc688319c9662f27d1985892d6e0e16979ac85e8c29 n132_6 s132_6 (by decide +kernel)
    clear s132_6
    have s132_4 : Nat.Prime n132_4 := Hex.ECPP.compact_sound n132_4 0x0 0x204707a3b6835f70dcddaf9c9486ad860726db59f7f86b5afd5e6c6859fa75558d119c123e5652b9484c8090c510413aaf300635e8f9ff7ff74e6e4ec98e0ee5d1f9e9bf7c16978c6aa9679e8e84351b1f477829c7820d50470620b578a9118c546c96d 0x2a498cb06c963fc1cf0b84b595cf134b283fbd8927b5b4bd813b5add3bc0652bc4b0c0a4526f4867a08ac12233f26a33a3815d25a3f4317aab0e63aab79bc833f5eb32b82f557eb1e5a7efa1c0838be7dd4cb552555b0745aef47c134ef206467b2fc834 n132_5 s132_5 (by decide +kernel)
    clear s132_5
    have s132_3 : Nat.Prime n132_3 := Hex.ECPP.compact_sound n132_3 0x79ed07793cc2be82989037d90426dc424a0e410469270c8b50f66d6c7e99ff5755c6a0cfaa522ffa66c65d3b8c441a6bd41db2faf4eda7d5d04c95b7d62c8e6420c7f46c74b711cc5025ffe6481e0b57c403c0d3b8dad55f4f9942e5ab0272e07007fdf6f1da7743dd5 0x3f20b4e5667da9f3a51e4ba4b969e5c59a100f8ea4f797b31235d31a3462a6ab9cfc483adf6b3d6b8516685e8494368c253ee1663915fa36e1b731f7bde67a1de3925db0dfb14eb57b9c7e1d4c74f2558789ea7b894eb21505f63c8f98ea695092ee5216c0979ec6ca5 0x91e7fcc2db29780c2046e33980eda5d83e20b584794a3e9aee154b05163154383fa03744f1fbdbf17692841a47f85a7c275cb3cf5ad632fa822f303c8c57f87e454d035f57b753d91f60f5c34fc338c5f2230b4a4231a1a6fbbf5aacc081a4830461aecb3ba0b26f59f n132_4 s132_4 (by decide +kernel)
    clear s132_4
    have s132_2 : Nat.Prime n132_2 := Hex.ECPP.compact_sound n132_2 0x5c958e11562dda46276a70bcc6d5f472a669d21666ecb274ccada19f34dceb68678719dc7cbee12af6889641c092f1221b29aa690126cb01d840e928bf1f767345b17dbb7868e351a671a17afd75fd90bf41af15aa9b31e2089be7f5591f5a84756149f6d7cfe085ae54a750704 0x54139e206b5322a27f507563f014668f9d131be82674888342334594fc90087a69feee7011246bb3e36c1c60505917e2b515dc8fe3bbbd25c1121e335a84d96604f5670f7c82df1378ff6da50fadfe65a18100c50a2076d785b6090eea5b5fbb15beeb740336f7fccb098e4ee53 0x88f29a0dbc9c7f4aed939d19c5bb36752265370801d938f640c824ce611762775a1ddc15d42138c7c87babe39ba4d3d549d1b5b10631ecb77c2821f0f5db5dc6c1a20839c332dd77726e1bb755a95ae5c5ff1771b30a18653f346b0002651a9eec72760761b468ff074743f1c7 n132_3 s132_3 (by decide +kernel)
    clear s132_3
    have s132_1 : Nat.Prime n132_1 := Hex.ECPP.compact_sound n132_1 0xca200000 0x4518a447f533cc1bb4e8666f9b3212d11cfa457de42b2bf97c3a8bce5c5f43afcc8505c44e587b004868c79b19513d8c53a90bbbca1ea1472c619bc0552219b9c2c23560d01d049b4103e8e921f28dec7e0f6a63c8c6094d9a1c0851d5d51dd363b02d4270690f8b183e75f47a105a4209b154011c7365a0ff 0x2159232fb2918d756384bcc99e960647e5f9b03bee318c31826f8a365ad53d4498e1e0393606f39b64e277df24376341e5a39d96891a99136b62da8481b415fca37e9f493c7787e3fee6295a0f84d11b43dbfdf18683b9369ebe0d41ff4805ec9bf8d181ceae7d65b8af818d296d97bf887becc1c0b16ddf55 n132_2 s132_2 (by decide +kernel)
    clear s132_2
    have s132_0 : Nat.Prime n132_0 := Hex.ECPP.compact_sound n132_0 0x683851b69d8105455a08be60d2f434356bcc0666cf333b93925e0d4e586177d6dc17ba583d43c6c85b4a904b02266e3635e6968da32d58d6921795654d3597b8681167f17b904eacc2f8a1222148242e25bd5e2267d8d943c2387938f1ecb936d05dd963e823f34735afa1bce54dff6a88ae9c395609a805fb6e903b0 0xa82976c145f9c08aa9241fa7244f113a009a2fba9cc33137856c38f22f353aaa8d3e9287c63815b091ceed5da162b821a944b5776be3c04c57b62607b6b0db513cda45294f3e5bcdc85e5b76945d685e8b80d6b291c37ea436b0e09febcc539e09746b4836c3a13ea6fca15bd9d7faf16017f107915cb81694a5a6133 0xd429c9281a3f7ce7a6ee804dd9b200b12b92ffb085a8e9c57f2148a0833f79a60f59495bab71ca68f1ac7e70f21faf7b7693b98fae5ca357e35fe79748fcbda7e26d81f0434dcb4761efc4437a8606cbe34838e9899815d6f86079e220f0641169372465dfca59d8eb616ae907352050a1bbb4c2b008abb5b384e7e6 n132_1 s132_1 (by decide +kernel)
    clear s132_1
    exact PfA38771.pock_of 2903775511555279803023174864166140404845228761969778627101141839318630354131913148718157825308298335287985368473982611555148661663333023178291402119421484553385515765831512441803996425951513086447100980862026122164262081616021130587497853802885830115639327460909636718944783285770656342604598491113326157850219 4696823878 2 1029 [(n132_0,1)] ⟨s132_0,trivial⟩ (by decide +kernel)
  have c133 : Nat.Prime 2180735409178015132070404322988771444038766800239303748952957521328291395953066774687336526806532049801277011723960941277916644909163100406896842991685534899592522340139465843794801315889586327921772836627381617745360823293631869071210888205967258416845134923143137175927532247613762913296053466826107936759095199 := by
    have s133_29 : Nat.Prime n133_29 := Hex.ECPP.compact_sound n133_29 0x23b2c2ad693ef790a9b03aea5b185a388881e00b 0x131106f55980edd212a9f9b6d664e4370922999b 0x5a70fb6a8809ce1fbbf25519e9848a896003723 0x18a7f83e1ae00579cf0ab7c939443ba9 pc32773620432258514160066066831307455401 (by decide +kernel)
    have s133_28 : Nat.Prime n133_28 := Hex.ECPP.compact_sound n133_28 0x0 0x35860507b07e51a32caf079cf2eff32a23c88583f2780054 0xb42ed2ac7a686fad5563b471e9ee9000ee099af551bfe2b1 n133_29 s133_29 (by decide +kernel)
    clear s133_29
    have s133_27 : Nat.Prime n133_27 := Hex.ECPP.compact_sound n133_27 0x0 0x7d8ab9049214d88a7211aada8afe2e07e204a6114703206b43b 0x188788c2b8a6bb588e8707d3b01a26bf40288d75deb8714106c n133_28 s133_28 (by decide +kernel)
    clear s133_28
    have s133_26 : Nat.Prime n133_26 := Hex.ECPP.compact_sound n133_26 0x0 0x1b84c8fb849474103c6563b42d8675b73a6eb4230193a5b48e9baa23a5 0x1c11d71aac4752300a73ba45e901852d9f4230eb9e53d9b7b1dbb2e7b7 n133_27 s133_27 (by decide +kernel)
    clear s133_27
    have s133_25 : Nat.Prime n133_25 := Hex.ECPP.compact_sound n133_25 0x0 0x249f266d08592b095bbbc43e81057d20257da754e9cf3cd21ab647d9966d24ee4d3ca 0x192c4c03366f694e8bd200a597f96c6c98acfb5b76712a4ba39a816bc068eecb1492b n133_26 s133_26 (by decide +kernel)
    clear s133_26
    have s133_24 : Nat.Prime n133_24 := Hex.ECPP.compact_sound n133_24 0x0 0x37c08ceb729cfc5edc9ff46ba1d03c8fe3f8f5750277bdf244f46bb5949d5e7988ff5236a08d 0x303f3f540ceec006ab2e563f0d523a772ce13343f0bba2baaab61ee012cbe94d14621cc0b28f n133_25 s133_25 (by decide +kernel)
    clear s133_25
    have s133_23 : Nat.Prime n133_23 := Hex.ECPP.compact_sound n133_23 0x2a5ceb55de48338164b295f774e16547de22e838c7e11264b83dab41243b1d93829da84caa5b15c98 0x5812bb3301eb641303fd0dad7c7ccab1313a36e945d44a9e9241327c1c1bd0f2c3b3b3fdafb4c168 0x7aed4fec6182e54553cfe969853d7cacd56949d499e7a58c2a9301dc701427e7ee844392f65b34704 n133_24 s133_24 (by decide +kernel)
    clear s133_24
    have s133_22 : Nat.Prime n133_22 := Hex.ECPP.compact_sound n133_22 0xd89505bbc387e0d27f1715b6628d95401ed099261f369e38a51f5d3e6e162c0c54dad45d8611e74e0a2127f1 0x5450e5ab422f37d91656714dc977f85a643297a97b42fc4a654ed333f545de784b9c15a533818fcd694b4b61 0x27f00736b9e69f2a629f828327853a25a5e903875f5183a9d3684f89e8bc8fa156154a8f2f9bebb1c4619e9e9 n133_23 s133_23 (by decide +kernel)
    clear s133_23
    have s133_21 : Nat.Prime n133_21 := Hex.ECPP.compact_sound n133_21 0x4c90889ba24afae4121282b2085dc71cf732e3bbe4216d054f325b7de09fe99e6e65ad1343d7e59651229f408b0082ebbd 0x271f252b3bbc15f905aa3738297c83dcb9235b475e050a636359e6af7616cc99508671033cafaab12b9453423ed63717de 0x11f0ef310c5c9703440830032b67948ccd92905ecae99c96e638a0d113c178d4a0c51b3bc99e897528cc532c6b7ea07a43 n133_22 s133_22 (by decide +kernel)
    clear s133_22
    have s133_20 : Nat.Prime n133_20 := Hex.ECPP.compact_sound n133_20 0x2ffbd49d0985dd9c4f1379c8731e4579372bf49910c8b2c303b55b623d4540ea738e9a269b091de7dc3bdae50810505be398f 0x220fcf3683a4f69875a76f050276cd2160b054eb37036ccc801cb0fdd372779d7b0c2deb89dc9bc0c8e9403652bf022e9ef81 0xdb87416f6434ec9e52adc1d47690b0253a31baba4965066b357bb9be77f62e7326cb9fd7ebbf244a9a27939f13db8c7c7855 n133_21 s133_21 (by decide +kernel)
    clear s133_21
    have s133_19 : Nat.Prime n133_19 := Hex.ECPP.compact_sound n133_19 0x160a50affe91e685a9d2dfe8160eeba9a2a45d3fd7bb235de27bee40d481d0f61cc71e0d723e065e300290aa7f4fd1f87311b0de1bec17bd1f4ec 0x4f8d8db4f30aa1f35e176527381fb0b105efe3194bfc8844716ec6fabd5e75b6e2ddb73f42d005bf42149d9a2e2e2dc69cee2e58578bb5d7182f 0x144eca2d7935986a0bd22706c1edcdaa09274c70e56901d28a309d57a1ccbd0ed9878577670a616fca9b637267f82f10554b81e361f78e46b89a9 n133_20 s133_20 (by decide +kernel)
    clear s133_20
    have s133_18 : Nat.Prime n133_18 := Hex.ECPP.compact_sound n133_18 0x1e291ee2f73d90ef8b5d78fa815afe9564720dc27152c5738682ec788df5db6ea1f0407c7c6e5f0fe1f3f50f4e13574c8d49b7bb94bcfe915cd5914bc 0xd066ae0913a7eee4e3b58b56995af1f3b53f6a66db4cb5cd36b669d7a939c907494a0c4c85b796389e143afa2584f4f209b6de7ea59d0dfe595cc5f9 0xc28eacaa7ec139b5f9e59d4afc563be007bf853d4f2e0a49e4b6d8c8c3d3b999865093f4179586815d77c215c0822925ca0b781333a48573d5b63c5a n133_19 s133_19 (by decide +kernel)
    clear s133_19
    have s133_17 : Nat.Prime n133_17 := Hex.ECPP.compact_sound n133_17 0x1d929319523c46b65f51358a275b93d352af4d256bcbdb0c9bf29462e76eabacbded367eef141006a77f9aef9e69d85ed0aa8fe0eee696fe3f98bc74cf2fa6a037d19 0x1aaf27ce8178f354d766f6d640afa0a87b9b818e361ce2cd1579bca2b0cafdd42708b0638f5b10cb34132e9f64e7cd5df93490d0769afb865827f7e5c361e263a3826 0x35ba128b3f84299b4ca99a9d926ba1c2c17bece2692058d8a9c7e4c08ad96259e21abc73ccdaa95879df2a573117e82feb7562ad052834f0e48934fcb2b66e1daf4e n133_18 s133_18 (by decide +kernel)
    clear s133_18
    have s133_16 : Nat.Prime n133_16 := Hex.ECPP.compact_sound n133_16 0x0 0xea8290b4629e7f713970f9414286d2eff241a1ebab689fdc3e754a8a63c1586014d331b21e4c7655df7b550630751b482d2ce7141d2db97a6bbd9a7888593c8d850084939728 0x2d8b399fb14707e07a1525005e49920ea216f53601ab9881c22e643eb5aa0b422bd40ddf929849e603b3699b37fe41cc606ce3653e6f96c334aef73a350d6d458096cd7243e63 n133_17 s133_17 (by decide +kernel)
    clear s133_17
    have s133_15 : Nat.Prime n133_15 := Hex.ECPP.compact_sound n133_15 0x1b18697d09da1c2994ad66c27da636af4b9b18e0639bf07dde902ccb4ccb1de5e55c66226fdb78ac37047196d643033443e6dc962919d9509b4954d4160d388761c88b51bb536db9 0x17434b1e527a50dbb245893f706d4aa6d0f2cb119873f13e1e74cc6cdd84b86a57ce78d8bc7881e60a0b4223a4db9b2818cd426c31fc5bcb629303874d74549dac7fda6ef7643554 0x21e956392dcef70ecf97fea472f59a57753cb37d4afb8abe9634125725867bf644ad47e11ebee8f506c828904e0be2b06a9823f483d6be3c0fae09cfd2b6aee2b3f00182791370e1 n133_16 s133_16 (by decide +kernel)
    clear s133_16
    have s133_14 : Nat.Prime n133_14 := Hex.ECPP.compact_sound n133_14 0x4b3fd42b81a4da504eb59d47493bddf4a8800e3eb5b0a9be2801087f6dbd0957bc6b1ff8500a4451da13929a71bac1440bfb15aa4a4aa363c40551958d3b179c95e765379c6829a9d3 0x4b89ac848053aa810542aa54fb5f0834442c15931b150b7369d6d75d010042fd15cf544703dffe0570f2e4bdb121ee9a2efb04fdc7e17ca9f1894451d26bbd84a503741241bd6a4b73 0x3391d9e5c5bc9d8bd53aea2283b96b7298ef53aa785c64ca46014be546b7d15f3d3871c3d024f662b54e68e441d71f97413ea0da6b5b06126d1853d16f8705395c16c6abe7dd51fa7c n133_15 s133_15 (by decide +kernel)
    clear s133_15
    have s133_13 : Nat.Prime n133_13 := Hex.ECPP.compact_sound n133_13 0x43f6ac3fca903e13dcd538ac129063bd9e304e6c080a73dc422a11a4693626cd7b060ddab1726b23e6246cd73069abfbce45b46ec896bedfa10b575151b0d7d7b93aae002fff515221b8f53931 0x2669d4ad5b14c413de3b88024e156b344a4e343f40d5127dbb2066e86c87a848529e3fde6617f8a86af684357497170b124a4076d38d6aa8ecb7019f3ebcf3e3d1f417c1009c63fe990387564e 0x10aa2bf47930b02529fd943b7cc249967491982418dc8500a0f675bcd80b4eaad7138fcff11e4209e9984c8ef960c6903519e84e7ed3235d5f7e0c82b29c51debe738f1ed1d4ff0d9d876da6b3 n133_14 s133_14 (by decide +kernel)
    clear s133_14
    have s133_12 : Nat.Prime n133_12 := Hex.ECPP.compact_sound n133_12 0x29236aeaf34b798797ca259d24d71daeae898339880a64bfa78c962f90a9e4196e63ffe1645d99d91b14dd7bc33aaca5c3b7c91e1c4b78c4341aeb975d1487d047ec2bf620a6534e34fd06e4aeb1bd5de6db 0x8814ba682006fbae183c12b6c9f751595f5b9efbe30846f6917b9b3f37fe975750dd7152f430f0a47178e4fbcb2c91f6b0bc80e110ef3852bb102d09d3f43e0e5674a4f9e5c90b2537fe30b7d4e5c351490 0x1909f807e01ba5cba2e488240bef29d0e1c6c94ba9a05b02c462002d334b1c4e6efe5f2278c8683819b6811669ac7127cc910afd5b180553edb6cc5b53b5db0ca94c38a3468d229d5d3861e326341d25a383 n133_13 s133_13 (by decide +kernel)
    clear s133_13
    have s133_11 : Nat.Prime n133_11 := Hex.ECPP.compact_sound n133_11 0xa48dababcd2de61e5f289674935c76baba260ce6202992fe9e3258be42a79065b98fff85917667646c521b96e2c09208384552cb479d4c665b6a1af7f85dd66e4de1f8f4d6dc280b34f7f4d3920be3ecb49d 0x494a6fb82b0c7f45da002c5a1b71556e491c7d35edadf023271032c5996cbfc737e95e5e7152ce8d532f955834ba84f8e2b7210f35bde153e76df3e2f1f692ded881043671b1122247f0d5a68dd054c717b3 0x5d8e950a3d3c45c539b9ba17b5d0a8defbe03223530ad9d453b6e82e614672d1e10f5fc0c7e053fa7b545194ae188da6b34050a1b805c6d266e9395886106c7a3aab600b2f183709b2125c558fbac886f620 n133_12 s133_12 (by decide +kernel)
    clear s133_12
    have s133_10 : Nat.Prime n133_10 := Hex.ECPP.compact_sound n133_10 0x125cdf404bd7f47f881774949156ca7ea636ac73b0e602e67f66ee39256c22549290636db90933c38c3091d6c6f3ff09ac15c8de5c4010ae402b1597f23706207bc6ba624d809dfbaaceeaf3203efecd3e870edc034be859e7cf01 0x953403121304a31fd89d8d7f3c01b6efa172b64524d87a5a5fe50f9a14205fdaba76c75d3b2b314ef9a7e329567abcd292606a37bb5027008c96ba9a8043bb09cf4936108822e5459d401bd0a396b98a78ee706435e9296f0af99 0xc4159368f1badcf00d73d1ad9a4c8a809902bfde8c18a322ac386c8f4527933daa15eb92d76a05a96a8b3ba61ce5b68d1cfafb7058f025eb036f79a86fc1664a28883c0ef7fab4239ee8568cdc2e4da937d86a6ab064d8deda3f9 n133_11 s133_11 (by decide +kernel)
    clear s133_11
    have s133_9 : Nat.Prime n133_9 := Hex.ECPP.compact_sound n133_9 0x0 0x30ef9b7869c08018e19bc0bf31b0e3d492c576f53ba5615661876749bad253660d67bfc9ba17b7e4520fa4b0f222f97530ee3fd2d814297b21b06bbcf234de3475d891157a8ed90d1c425c1016d801fad3a185654c374d9b29cc994e785ca8 0x1ce927c602560f0ff9fe52d953df3a359098d41081da6c7cfb389e8b3747b2be4b1165b5771e6c6daba12e32ffa7e9cf1151cabecc814c5849b192ee97c6131a88367442ee2911f3be74a999536ba36a93ad1f458452e56d414d48f5417523 n133_10 s133_10 (by decide +kernel)
    clear s133_10
    have s133_8 : Nat.Prime n133_8 := Hex.ECPP.compact_sound n133_8 0x2659c026081d07a1b0105221d13b5abe70f9e73b1666f6f444ecaf20cdcb15bb9fd9da6ae330bc2421245253a3c9ca2c9254172c2948f60859b70b6f467b21b76eb16c9ff55696a652cf1db3a4263b6ae5a5a2652896f5877063c739e1f3d7 0x4fe0f19065f6aeaf94568258c54847248bc4f258d1053d3408ab8bdabc4cefefa2c219bd8d137cd3dd12b7e0c4815102b6e0cd16d53e48c223b23b3d70107b4ef967f73619574cb5db257c4b00b91949eae5433326b29c484f4ce0c799e5117 0x13103aa4481aa7fc9c5f4ac80847f69c613d772d83cf8b41f12215bf15d39978fbcabc7e1d9595e27efe8de306cdb1c11f8b2fdb2b92f70b806dd68c28eb59197500e3a5297fc09dcc962b0f9c23375bbbf82ab0d1b9f80d79383be02bf981a n133_9 s133_9 (by decide +kernel)
    clear s133_9
    have s133_7 : Nat.Prime n133_7 := Hex.ECPP.compact_sound n133_7 0x14590c146b6c9b07935e896a29f0a8d338796e93a1da1f3ecd805ed24fde40546b623478b1e4e2ad3aff4a842d4cb57b83b0cd76fd71708e14a8e11520cb8c4479b2b75fbf02cf07307f74c35a5639c12382c146dcd8384bef59c1513276c26ffcd3 0x112698de0bd3ea072a43666841276c434a60a6ae38aafdb300f190cc49dbe144166e776edc73672fb1c2b74ffe708992a161d72aa8641ba35473bddb33d700a583fdc554fda067d5ce2114eaeb12ffd37593511a0f0ed6168f8cd3aebf9a7bff3444 0xc74ace3dfd7526a4c0222732040146fd43eca7d6d9c63e2cfadff02368bfe240b1ba9da545e8d5a67be9aa544db528fa196f410752e3a2ba34b4054309ed5c2a9879cffa601a2883048d4431abab9d10ba4bc8442e7626638ded7997da732a5a4c4 n133_8 s133_8 (by decide +kernel)
    clear s133_8
    have s133_6 : Nat.Prime n133_6 := Hex.ECPP.compact_sound n133_6 0x226e9fa392caa4354baf617c3bd55a42af1d2f096e5b076798ca7a493302d2c41ce96405fc90dde8237eb695f3e3d3b3655cc84a78cf0ab72329ef6ad2578944164c1e3477a3d0c7691257ed98aed2c84c52ae376a4bcd50b8066edad8a3fd4cc0710eb1 0x2c38b1a3fb5ec5e79e2028ab6f5d39822c505da1382771bf9273ae2f4a44c7598ce8f8f8290c926aee7d42d77fecc2512dd70d48f8da01e0f0087d67d13e7cf1bf05b485fe05de7887b9e50c7b99c6b6334440848e63ec58e9c681a48a7dd1e7fec4f696 0xbc090a090a3ac630cecebbfb41bd8a072f7d6a9a6e43f22b06e98408e289b7c4dae88cddc866130e46ef50f6a9fdcde0842d764c0c21f919056b2d266e4e612c75a4ece97c4b19c4073e57383337ab4a1a7b278640f1aee09cdbc68d8efa4986e96df83 n133_7 s133_7 (by decide +kernel)
    clear s133_7
    have s133_5 : Nat.Prime n133_5 := Hex.ECPP.compact_sound n133_5 0xf0ac6700c8536eceb57c84b24df4c93b8728b34a65489cefd4fb850bcb436b15d665f9147967b14e6365609abb4958616e772b900fcd378ef0158c752e74ca78cf5e7decd7afabd1c7cacc758d030330f5c76a8368fb34e8f97bf237ec95a4438eb4a7b9480639 0x4be32832c850878cf17c425d73f4d8fcc131c98fc719a3eeb0faf464024a913698c6bc2cc562adfbf6c35ae2b7edf2417f826d9b6adbf390b2a3d30cfc23a97009e8aeee505baa0d49e02fde666c923a247b93e7fe0addca31c85b6c98cbcac724569100ed0d644 0x5337af2fd674b8deabcf9cc09a0c291f81d818b6892e98730e0d67b75e0dfdf912de7513554dd264ad9f625cd7186f356acd8ba18711cc77335ad3821c50c63f8dd284869d00aac3717b0f2a02de7427d7d48c62e5f62f7faebbaea519ad627aeddc2fc4a08f38a n133_6 s133_6 (by decide +kernel)
    clear s133_6
    have s133_4 : Nat.Prime n133_4 := Hex.ECPP.compact_sound n133_4 0x470b703ac066e92b3d25c36d5afebf2b8d89b1cdf000f8838c6aa8fb23dbfb9e5d901ee151726418269fb5a41de6bcf195fbb451c1c833e4ec4567826c010396e4f1dcd0ea73bd5aa62fe6b1e1e0d094a36556ca96280cb7e786080f3d748730226a773ce1dc6bbd3d9643e1a27 0x3385f89a7ac65647b3ec296609d26d7564a6964884dd240a3e6f5894c99b4fe795e935a8c16c105b69a64736b1281ead3c254d6be618c570da201da17cddb50bd80276baa3263fbffc6d09ec494ac5219168c9796d504db39c34fff133f12f56d3f7b777f170ec163ab83413a27 0x6ac3a3672a974a723d67d53f75ec01363b8f621ec62e58e63804a18b64de22213d764771b2c42dea02928e6a05fbebd73eb2e4598ad83221e013738b58326a068a965cc440a766dea3cfb7dfbead4c65eed920fd51ae9df5fcafa0286f92e68bd3e91ee97ff94e65d1e36547c1 n133_5 s133_5 (by decide +kernel)
    clear s133_5
    have s133_3 : Nat.Prime n133_3 := Hex.ECPP.compact_sound n133_3 0x15a7bed6612e6125410fe678833791566d6f337cc68f9c7cb303dc6e0bd6cd4b9a92ab7197e6e116b5a3e8b1a444f917b2386dc4da33690d8aa3cb8c32ef051fa4e4bf0813e392df45aed96b545b99d492eca07a4d5b2ab33c445e97546a3392c333bfacd9a809660cdca63b1465bf4f 0x3511533cb8a37c721fdd79eacf1000054e74eb9d48fedd865e20c78ff0c17a1b42eb77126c85642099e5a4e610decc4a358d07e693a38d5f3cb6a4e00330e708142210c0c88b164f396c24a4eef9fc2de17837ebea6d7690f9192d9b565f2ba6e877420101ec5433b233047105874a10 0x12e4355b63a8d55138e9592960498261c51e22c964222dff625074d6f42563fa95c916ebaa2b9b75548611de4262dd1aad268997bd03d55589208a1c13d0135b0683d9b5157cf4ee41ce5fdf7a82c273c234b163c38f4f81fa91bcccc5b476404f53d425921052216a02c5b5d20ce76e n133_4 s133_4 (by decide +kernel)
    clear s133_4
    have s133_2 : Nat.Prime n133_2 := Hex.ECPP.compact_sound n133_2 0x1eea31996b29132e1b0edf23892a8255df58a23df2de64cd821b75421ec7dac8a3b6e67247742a2edc43f976808cb23d540f1b650654c6ac1005079fa8b278bba9cc411bdd02e18b44078726611dc4b217b8a3906772c4c1333981194db35a49a0017f089359668a4fae4a66f10cb7649435 0x68888ab4fae2efc776669ef408c219ee7b823a593cfac27f400772313754452fc20490e4065d7b814889c50292d6658a563d3dbb28542a6eb6bedd0c7d43f86601dca3618b45a9369706803f07a4a6feac93814c2533c01d844c27fbfd2f5f2d4250f050557cfd4ca24ab1e51d08abe2aeb 0x8bfe134574c36e1314a51fcc7e118ca7bc66e467a05533d38868ff83bf122e956854838951e3d27bbd5e3d8350f137a54ab4ec247e79e01f54d9d01c03e32a97f3cfbaf295fc8ce971ebdc00ffd221894b94428b980132fd88db123d2c8a9755f68cee195e53ebc6f94a4a2f0fdc9575778 n133_3 s133_3 (by decide +kernel)
    clear s133_3
    have s133_1 : Nat.Prime n133_1 := Hex.ECPP.compact_sound n133_1 0x2d7454257764c44d8952deb225b808c5177b8312f9f842f2ae57f618019083c6e9906402776941126242de42780bf93b6ff4b98e86904a4fa81978ff2c9bdbce7193edd9a787dd34c6fca250a43c97eb2c5807ab0c991d47cfe1ea5f4ffa9d667cd51e23950fa4c26509d84b49bf0f3a60cfd90dd33c776429 0x9ed3a9c6063e9de2f375b1dce979f90ff30cf485029829b98ab19954af547fab0acbe30bcdfd90fec7a8522eef9220cfdfaacfc1b5828a21ee690d7384f02f26002996da035d1634b5bf4adcae9536ccdc157f365dce31cc1cefac98dcf4a9b51904cd99809876e4b80fe5254bc12884dd03d1beb3735d7612 0x67c3d4d2aa2f1aafc1267a0fc31378f3d736b9bf11ce2cb99fb7a5b303ab3f4abb433ceaa730c5b891f37efed4a6288e75ff850c360ee49b2a0468625254f35dd81bc7bc5c4769883ecabffae8028899727fff977419904b0db8a765810e9943c0dd39414fa4e183242717d733d4eb2a525aa718ff1457c64 n133_2 s133_2 (by decide +kernel)
    clear s133_2
    have s133_0 : Nat.Prime n133_0 := Hex.ECPP.compact_sound n133_0 0x6f5a29ee2df277b6b6d3a4e757b1d8f1fffaa2835c99da39c3137627caea201b359a02a4cec191689f0a1fcd378b6d817e1ce08cd4ef2380da01bd9223002a7093306bb33b576a20a4cc7db1c2725ffcea91f7ef289c627bd325427207e9b2d46724ac8f3c97c13087a485692d29df487ddca37ab798fe24b888c346be1 0x903e3f7e33758821ab702ba58e74dea1cd46250fc6675015d98a7c7b4fed095488009383d4eff5ef96e7fae72986f77ce829a426d74d9aad76eef9ea06ab7e73f05facd7105c654c7dcba4c00b58d354fd5db244f7107dbadc6cdc144f5bc864adfff4c12389b2cfc7839923b6ce596c9e74e9c5cbb249cc38adfb97667 0x116d046314e355160901d48d1b072ebc6448d92cb7e891d7f6609f7b54211891a8cbc10e73197164f46dd5c4471658899ae5cc9b9c8e2ae3a316de521ce6ad14cbf8233d63f94b6966cbea4da0557e440b74d75c07823ac16078ffef4df03ac4ccf46ce5a39a94b6a3f1aeee88d9ba2fccd6cb27f24d83cc60ad02c34436 n133_1 s133_1 (by decide +kernel)
    clear s133_1
    exact PfA38771.pock_of 2180735409178015132070404322988771444038766800239303748952957521328291395953066774687336526806532049801277011723960941277916644909163100406896842991685534899592522340139465843794801315889586327921772836627381617745360823293631869071210888205967258416845134923143137175927532247613762913296053466826107936759095199 7587030794 2 1038 [(n133_0,1)] ⟨s133_0,trivial⟩ (by decide +kernel)
  exact ⟨c121, c122, c123, c124, c125, c126, c127, c128, c129, c130, c131, c132, c133, trivial⟩

theorem top121 : Nat.Prime 129150405245356758951128837939389870063162700601269812726926098829920304165120204220589959940818708176830946524771060295498039124201406810520856934647865088430953560875653428566985048570882677821329196481215292503014034401044680012107736697561649621856185162540641496255021621411 := allCases.1
theorem top122 : Nat.Prime 86918222730125098774109707933209382552508497504654583965221264512536364703125897440457043040170990603007227011170923578870180330587546783480536717018013204514031746469314757425580937688204042173754549231857891854528445151903069648148506797458990195509212614389851726979613485372027 := allCases.2.1
theorem top123 : Nat.Prime 58843636788294691870072272270782751988048252810651153344454796074987118904016232567189418138195760638235892686562715262895112083807769172416323357421194939455999492359726090777118294814914136551631829829967792785515757367838378151796539101879736362359736939941929619165198307594196511 := allCases.2.2.1
theorem top124 : Nat.Prime 40190203926405274547259361960944619607836956669674737734262625719216202211443086843390372588387704515915114704922334524557361553240706344760348853118676143648447653281692920000771795358586355264764539773868002472507262282233612277677036206583859935491700329980337929889830444075403858299 := allCases.2.2.2.1
theorem top125 : Nat.Prime 27771430913146044712156219115012732149015337058745243774375474371978395728107173008782747458575903820497344261101333156469136833289328084229401057505005215261077328417649807720533310592783171487952296983742789708502518237023426083874832018749447215424764928016413509553872836856095228939691 := allCases.2.2.2.2.1
theorem top126 : Nat.Prime 19467773070115377343221509599623925236459751278180415885837207534756855405403128279156705968461708578168638327032034542684864920135818987044810141311008655898015207220772515212093850725541003213054560185603695585660265284153421684796257245143362498012760214539505870197264858636122745498364169 := allCases.2.2.2.2.2.1
theorem top127 : Nat.Prime 13802651106711802536344050306133362992649963656229914863058580142142610482430817949922104531639351381921564573865712490763569228376295661814770390189505137031692781919527713285374540164408571278055683171593020170233128086464775974520546386806644011091046992108509661969860784773011026549144242383 := allCases.2.2.2.2.2.2.1
theorem top128 : Nat.Prime 9924106145725786023631372170109887991715323868829308786539119122200536936867758105993993158248693643601604928609447280859006275202556580844819910546254193525787110200140425852184294378209762748922036200375381502397619094168173925680272852113977043974462787326018446956329904251794928088824310232423 := allCases.2.2.2.2.2.2.2.1
theorem top129 : Nat.Prime 7214825167942646439180007567669888569977040452638907487813939601839790353102860143057633026046800278898366783099068173184497562072258634274184074967126798693247229115502089594537982012958497518466320317672902352243069081460262443969558363486861310969434446386015410937251840391054912720575265221157793 := allCases.2.2.2.2.2.2.2.2.1
theorem top130 : Nat.Prime 5288466848101959839918945547102028321793170651784319188567617728148566328824396484861245008092304604432502852011616970944236712998965578922976926950903943442150218941663031672796340815498578681035812792854237424194169636710372371429686280435869340940595449200949296217005599006643251024181669403600948413 := allCases.2.2.2.2.2.2.2.2.2.1
theorem top131 : Nat.Prime 3908177000747348321700100759308398929805153111668611880351469501101790517001229002312460060980213102675619607636584941527790930906235562824079949016718014203749011797888980406196495862653449645285465653919281456479491361528965182486538161242107442955100036959501529904367137665909362506870253689250783262801 := allCases.2.2.2.2.2.2.2.2.2.2.1
theorem top132 : Nat.Prime 2903775511555279803023174864166140404845228761969778627101141839318630354131913148718157825308298335287985368473982611555148661663333023178291402119421484553385515765831512441803996425951513086447100980862026122164262081616021130587497853802885830115639327460909636718944783285770656342604598491113326157850219 := allCases.2.2.2.2.2.2.2.2.2.2.2.1
theorem top133 : Nat.Prime 2180735409178015132070404322988771444038766800239303748952957521328291395953066774687336526806532049801277011723960941277916644909163100406896842991685534899592522340139465843794801315889586327921772836627381617745360823293631869071210888205967258416845134923143137175927532247613762913296053466826107936759095199 := allCases.2.2.2.2.2.2.2.2.2.2.2.2.1
end A38771H4Cert
/- The trial-division and prime-count table lemmas below are adapted from
@LostBee’s proof of the sibling H1 (open-math-agents PR 44922, Apache-2.0).
The rows, composite offsets and certificate inputs below are specific to H4. -/

namespace A38771H4Rows

open Finset

def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757]

def CT : List ℕ := [0, 0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 26, 26, 27, 27, 27, 27, 28, 28, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 40, 40, 40, 40, 40, 40, 41, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 44, 44, 44, 44, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 49, 49, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 52, 52, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 56, 56, 56, 56, 56, 56, 57, 57, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 60, 60, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 64, 64, 65, 65, 65, 65, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 67, 67, 67, 67, 67, 67, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 69, 69, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 72, 72, 72, 72, 72, 72, 72, 72, 73, 73, 73, 73, 73, 73, 74, 74, 74, 74, 74, 74, 75, 75, 75, 75, 76, 76, 76, 76, 76, 76, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 81, 81, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 83, 83, 84, 84, 84, 84, 84, 84, 85, 85, 85, 85, 86, 86, 86, 86, 86, 86, 87, 87, 87, 87, 87, 87, 87, 87, 88, 88, 88, 88, 89, 89, 90, 90, 90, 90, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 92, 92, 92, 92, 92, 92, 92, 92, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 96, 96, 96, 96, 96, 96, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 98, 98, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 100, 100, 100, 100, 100, 100, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 102, 102, 102, 102, 102, 102, 103, 103, 103, 103, 103, 103, 104, 104, 105, 105, 105, 105, 105, 105, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 107, 107, 107, 107, 107, 107, 108, 108, 108, 108, 108, 108, 109, 109, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 112, 112, 112, 112, 113, 113, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 116, 116, 117, 117, 117, 117, 118, 118, 118, 118, 118, 118, 119, 119, 119, 119, 119, 119, 120, 120, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 122, 122, 122, 122, 123, 123, 123, 123, 123, 123, 124, 124, 124, 124, 124, 124, 124, 124, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 128, 128, 128, 128, 128, 128, 128, 128, 129, 129, 129, 129, 129, 129, 130, 130, 130, 130, 130, 130, 131, 131, 131, 131, 132, 132, 132, 132, 132, 132, 132, 132, 133, 133, 133, 133, 133, 133]

-- Small primes by trial division (used only below 757)

def isPrimeB (n : ℕ) : Bool :=
  Nat.ble 2 n && (List.range (Nat.sqrt n + 1)).all (fun m => Nat.blt m 2 || Nat.blt 0 (n % m))

theorem isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Nat.blt_eq]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hp
    have hm := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    have hle : n.minFac ≤ Nat.sqrt n := Nat.le_sqrt'.mpr hsq
    have h0 : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    rcases h n.minFac (by omega) with h | h
    · exact absurd hm.two_le (by omega)
    · omega
  · intro hp
    refine ⟨hp.two_le, fun m hm => ?_⟩
    by_cases h2 : m < 2
    · exact Or.inl h2
    · right
      by_contra h0
      have hd : m ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hp.eq_one_or_self_of_dvd m hd with h | h
      · omega
      · have := Nat.sqrt_lt_self (show 1 < n by have := hp.two_le; omega)
        omega

-- Counting primes below 757 against the table CT

/-- Consecutive entries of a count table differ by the primality of their index. -/
def ctOK : List ℕ → ℕ → Bool
  | a :: b :: rest, m => Nat.beq b (a + cond (isPrimeB m) 1 0) && ctOK (b :: rest) (m + 1)
  | _, _ => true

theorem ctOK_spec : ∀ (l : List ℕ) (m i : ℕ), ctOK l m = true → i + 1 < l.length →
    l.getD (i + 1) 0 = l.getD i 0 + cond (isPrimeB (m + i)) 1 0
  | [], _, _, _, h => by simp at h
  | [_], _, _, _, h => by simp at h
  | a :: b :: rest, m, i, hc, hi => by
    simp only [ctOK, Bool.and_eq_true, Nat.beq_eq] at hc
    cases i with
    | zero => simpa using hc.1
    | succ i =>
      have := ctOK_spec (b :: rest) (m + 1) i hc.2 (by simp at hi ⊢; omega)
      rw [show m + 1 + i = m + (i + 1) by omega] at this
      simpa using this

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem ct_ok : ctOK CT 0 = true ∧ CT.length = 758 ∧ CT.getD 0 0 = 0 := by decide +kernel

theorem count_CT (m : ℕ) (hm : m ≤ 757) : Nat.count Nat.Prime m = CT.getD m 0 := by
  obtain ⟨hc, hl, h0⟩ := ct_ok
  induction m with
  | zero => rw [Nat.count_zero]; exact h0.symm
  | succ m ih =>
    rw [Nat.count_succ, ih (by omega), ctOK_spec CT 0 m hc (by omega), zero_add]
    congr 1
    cases hb : isPrimeB m
    · have : ¬ m.Prime := fun hp => by rw [(isPrimeB_iff m).mpr hp] at hb; exact absurd hb (by decide)
      simp [this]
    · simp [(isPrimeB_iff m).mp hb]

noncomputable def pB : Bool :=
  (List.range 134).all (fun j =>
    isPrimeB (P.getD j 0) && Nat.beq (CT.getD (P.getD j 0) 0) j && Nat.ble (P.getD j 0) 757)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem pB_ok : pB = true := by decide +kernel

theorem nth_P (j : ℕ) (hj : j < 134) : Nat.nth Nat.Prime j = P.getD j 0 := by
  have h := pB_ok
  simp only [pB, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hp, hc⟩, hle⟩ := h j hj
  have hc' : Nat.count Nat.Prime (P.getD j 0) = j := by rw [count_CT _ hle]; exact hc
  conv_lhs => rw [← hc']
  exact Nat.nth_count ((isPrimeB_iff _).mp hp)

/-- The primorial `p_0 ⋯ p_(n-1)`, computed from the table. -/
def Qf (n : ℕ) : ℕ := ∏ j ∈ range n, P.getD j 0

theorem prod_nth (n : ℕ) (hn : n ≤ 133) : ∏ j ∈ range n, Nat.nth Nat.Prime j = Qf n :=
  Finset.prod_congr rfl fun j hj => nth_P j (by simp at hj; omega)

/-- The same primorial as a running product over the list `P` (cheap for the kernel). -/
def Ql : List ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | [], _ + 1, acc => acc
  | p :: l, k + 1, acc => Ql l k (acc * p)

theorem Ql_eq (l : List ℕ) (k acc : ℕ) (hk : k ≤ l.length) :
    Ql l k acc = acc * ∏ j ∈ range k, l.getD j 0 := by
  induction l generalizing k acc with
  | nil =>
    cases k with
    | zero => simp [Ql]
    | succ k => simp at hk
  | cons p l ih =>
    cases k with
    | zero => simp [Ql]
    | succ k =>
      rw [Ql, ih k _ (by simp at hk; omega), Finset.prod_range_succ']
      simp [mul_comm, mul_left_comm, mul_assoc]

theorem Qf_eq (n : ℕ) (hn : n ≤ 134) : Qf n = Ql P n 1 := by
  rw [Ql_eq P n 1 (by rw [show P.length = 134 by rfl]; exact hn), one_mul, Qf]


def offset : List ℕ := [23920301, 32524997, 16757201, 12809569, 14267261, 12990739, 14480513, 11447893, 4804483, 13972183, 7828831, 10410509, 31872989]

def factor : List ℕ := [1381, 1373, 983, 1171, 773, 863, 1163, 859, 1033, 967, 1009, 1129, 1409]

def candidate : List ℕ := [129150405245356758951128837939389870063162700601269812726926098829920304165120204220589959940818708176830946524771060295498039124201406810520856934647865088430953560875653428566985048570882677821329196481215292503014034401044680012107736697561649621856185162540641496255021621411, 86918222730125098774109707933209382552508497504654583965221264512536364703125897440457043040170990603007227011170923578870180330587546783480536717018013204514031746469314757425580937688204042173754549231857891854528445151903069648148506797458990195509212614389851726979613485372027, 58843636788294691870072272270782751988048252810651153344454796074987118904016232567189418138195760638235892686562715262895112083807769172416323357421194939455999492359726090777118294814914136551631829829967792785515757367838378151796539101879736362359736939941929619165198307594196511, 40190203926405274547259361960944619607836956669674737734262625719216202211443086843390372588387704515915114704922334524557361553240706344760348853118676143648447653281692920000771795358586355264764539773868002472507262282233612277677036206583859935491700329980337929889830444075403858299, 27771430913146044712156219115012732149015337058745243774375474371978395728107173008782747458575903820497344261101333156469136833289328084229401057505005215261077328417649807720533310592783171487952296983742789708502518237023426083874832018749447215424764928016413509553872836856095228939691, 19467773070115377343221509599623925236459751278180415885837207534756855405403128279156705968461708578168638327032034542684864920135818987044810141311008655898015207220772515212093850725541003213054560185603695585660265284153421684796257245143362498012760214539505870197264858636122745498364169, 13802651106711802536344050306133362992649963656229914863058580142142610482430817949922104531639351381921564573865712490763569228376295661814770390189505137031692781919527713285374540164408571278055683171593020170233128086464775974520546386806644011091046992108509661969860784773011026549144242383, 9924106145725786023631372170109887991715323868829308786539119122200536936867758105993993158248693643601604928609447280859006275202556580844819910546254193525787110200140425852184294378209762748922036200375381502397619094168173925680272852113977043974462787326018446956329904251794928088824310232423, 7214825167942646439180007567669888569977040452638907487813939601839790353102860143057633026046800278898366783099068173184497562072258634274184074967126798693247229115502089594537982012958497518466320317672902352243069081460262443969558363486861310969434446386015410937251840391054912720575265221157793, 5288466848101959839918945547102028321793170651784319188567617728148566328824396484861245008092304604432502852011616970944236712998965578922976926950903943442150218941663031672796340815498578681035812792854237424194169636710372371429686280435869340940595449200949296217005599006643251024181669403600948413, 3908177000747348321700100759308398929805153111668611880351469501101790517001229002312460060980213102675619607636584941527790930906235562824079949016718014203749011797888980406196495862653449645285465653919281456479491361528965182486538161242107442955100036959501529904367137665909362506870253689250783262801, 2903775511555279803023174864166140404845228761969778627101141839318630354131913148718157825308298335287985368473982611555148661663333023178291402119421484553385515765831512441803996425951513086447100980862026122164262081616021130587497853802885830115639327460909636718944783285770656342604598491113326157850219, 2180735409178015132070404322988771444038766800239303748952957521328291395953066774687336526806532049801277011723960941277916644909163100406896842991685534899592522340139465843794801315889586327921772836627381617745360823293631869071210888205967258416845134923143137175927532247613762913296053466826107936759095199]


/-- Each row gives a composite offset below the cube of the next prime. -/
def rowsOK : Bool := (List.range 13).all fun j =>
  let n := 121 + j
  let c := offset.getD j 0
  let d := factor.getD j 0
  Nat.blt 1 c && Nat.ble 2 d && Nat.blt d c && Nat.beq (c % d) 0 &&
    Nat.beq (Ql P n 1 + c) (candidate.getD j 0) && Nat.blt c (P.getD n 0 ^ 3)

set_option maxHeartbeats 0 in
theorem rows_ok : rowsOK = true := by decide +kernel

theorem from_certificates (cert : ∀ j : Fin 13, (candidate.getD j.val 0).Prime)
    (n : ℕ) (lo : 121 ≤ n) (hi : n ≤ 133) :
    ∃ c : ℕ, 1 < c ∧ ¬ c.Prime ∧
      ((∏ j ∈ Finset.range n, Nat.nth Nat.Prime j) + c).Prime ∧
      c < (Nat.nth Nat.Prime n)^3 := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = 121 + j := ⟨n-121, by omega⟩
  have hj : j < 13 := by omega
  have rows := rows_ok
  simp only [rowsOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.blt_eq,
    Nat.ble_eq, Nat.beq_eq] at rows
  obtain ⟨⟨⟨⟨⟨hc, hd⟩, hlt⟩, hmod⟩, hsum⟩, hbound⟩ := rows j hj
  refine ⟨offset.getD j 0, hc, Nat.not_prime_of_dvd_of_lt
    (Nat.dvd_of_mod_eq_zero hmod) hd hlt, ?_, ?_⟩
  · rw [prod_nth _ hi, Qf_eq _ (by omega), hsum]
    exact cert ⟨j, hj⟩
  · rwa [nth_P _ (by omega)]

end A38771H4Rows
theorem OMA.solution : OMA.R_OeisA38771_conjecture2_R1_H1_R1.H4 := by
  intro n lo hi
  refine A38771H4Rows.from_certificates ?_ n lo hi
  rintro ⟨j,hj⟩
  match j with
  | 0 => exact A38771H4Cert.top121
  | 1 => exact A38771H4Cert.top122
  | 2 => exact A38771H4Cert.top123
  | 3 => exact A38771H4Cert.top124
  | 4 => exact A38771H4Cert.top125
  | 5 => exact A38771H4Cert.top126
  | 6 => exact A38771H4Cert.top127
  | 7 => exact A38771H4Cert.top128
  | 8 => exact A38771H4Cert.top129
  | 9 => exact A38771H4Cert.top130
  | 10 => exact A38771H4Cert.top131
  | 11 => exact A38771H4Cert.top132
  | 12 => exact A38771H4Cert.top133
  | k + 13 => omega
