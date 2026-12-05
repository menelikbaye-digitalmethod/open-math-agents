import Mathlib

/-!
# Computing the q-expansion attached to a rational elliptic curve

Source: https://mathoverflow.net/questions/376258
Credit: @romechenko

The input is an arbitrary rational Weierstrass equation and a coefficient
index. Modularity identifies the normalized newform coefficients with the
integers determined by these local Euler factors. All points on the
reduced cubic, including a singular point at bad reduction, enter the count.
-/

namespace OMA.S_mo_376258

abbrev Input := WeierstrassCurve ℚ × ℕ

def encodeNat (n : ℕ) : List Bool :=
  let bits := (Nat.digits 2 n).map fun b => b == 1
  List.replicate bits.length true ++ [false] ++ bits

def encodeInt (z : ℤ) : List Bool :=
  decide (z < 0) :: encodeNat z.natAbs

def encodeRat (x : ℚ) : List Bool :=
  encodeInt x.num ++ encodeNat x.den

def encodeInput (x : Input) : List Bool :=
  let W := x.1
  ([W.a₁, W.a₂, W.a₃, W.a₄, W.a₆].map encodeRat).flatten ++ encodeNat x.2

noncomputable def reductionAt (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] :
    WeierstrassCurve (IsLocalRing.ResidueField (PadicInt p)) :=
  ((W.map (algebraMap ℚ (Padic p))).minimal (PadicInt p)).reduction (PadicInt p)

noncomputable def affineCount {F : Type*} [Field F] (W : WeierstrassCurve F) : ℕ :=
  Nat.card {x : F × F // W.toAffine.Equation x.1 x.2}

/-- Since the projective cubic has one point at infinity, its point count
is one plus the affine point count. -/
noncomputable def traceAt (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] : ℤ :=
  (p : ℤ) - (affineCount (reductionAt W p) : ℤ)

noncomputable def localCorrection (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] : ℤ := by
  classical
  exact if (reductionAt W p).Δ = 0 then 0 else (p : ℤ)

/-- One effective procedure on rational Weierstrass equations computes all
coefficients of the Euler product attached to the elliptic curve. -/
theorem main :
    ∃ a : Input → ℤ,
      Nonempty (Turing.TM2Computable encodeInput encodeInt a) ∧
      ∀ W : WeierstrassCurve ℚ, W.Δ ≠ 0 →
        a (W, 0) = 0 ∧ a (W, 1) = 1 ∧
        (∀ m n : ℕ, m.Coprime n → a (W, m * n) = a (W, m) * a (W, n)) ∧
        ∀ (p : ℕ) [Fact p.Prime],
          a (W, p) = traceAt W p ∧
          ∀ k : ℕ, a (W, p ^ (k + 2)) =
            traceAt W p * a (W, p ^ (k + 1)) - localCorrection W p * a (W, p ^ k) := by
  sorry

end OMA.S_mo_376258
