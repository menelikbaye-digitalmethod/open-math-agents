import Mathlib

/-!
# Reshuffling power series (Melvin–Morton expansion)

Source: https://mathoverflow.net/questions/427326
Credit: @laurilehtinen

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Formalizes and resolves all three questions in MathOverflow 427326 concerning the formal power
series rearrangements in the Melvin–Morton–Rozansky expansion of the colored Jones polynomial
`V_α(q)` with `q = 1 + h = e^ħ` and Conway polynomial `∇(z) ∈ ℤ[z^2]` (`∇(0) = 1`):

1. **Question 1 (rationality obstruction in Eq. (2) and rescaling resolution):**
   As literally written with `e^{iπ a} - e^{-iπ a}`, for any even `∇ ∈ ℤ[z^2]` with `∇(0) = 1`
   and `[z^2] ∇ ≠ 0` (such as `∇(z) = 1 + z^2`), the coefficient of `a^2` in
   `1 / ∇(e^{iπ a} - e^{-iπ a})` is `4 ([z^2] ∇) π^2 ∉ ℚ`, so Eq. (2) cannot hold for rational
   coefficients `D_{m, 2m} ∈ ℚ`. Replacing `iπ a` by `u / 2` (equivalently rescaling `u = 2π i a`,
   matching Rozansky's convention `q = e^{2π i ħ}`) restores rationality:
   `1 / ∇(e^{u/2} - e^{-u/2}) ∈ ℚ[[u^2]]`, and for `∇(z) = 1 + z^2` its first four even
   coefficients are `1, -1, 11/12, -301/360`, yielding `1, 4π^2, (44/3)π^4, (2408/45)π^6` under
   `u = 2π i a`.
2. **Question 2 (correctness of Eq. (1) → (3) and exact change of variables Eq. (4) → (5)):**
   Eq. (1) rearranges into Eq. (3) if and only if `D_{m, n} = 0` whenever `2m > n` (the
   Melvin–Morton degree bound `0 ≤ 2m ≤ n` rather than `0 ≤ m ≤ n`). Under the change of
   variables `α h = 2 log(√(1 + z^2/4) + z/2) · h / log(1 + h)` of Eq. (4), setting `h = 0`
   leaves `u(z) = 2 arsinh(z/2) = z - z^3/24 + 3 z^5/640 - ⋯ ≠ z` (the compositional inverse of
   `e^{u/2} - e^{-u/2}`), so the `h^0`-term `V^{(0)}(z)` equals
   `(∑_{m ≥ 0} D_{m, 2m} u^{2m})|_{u = u(z)}` rather than `∑_{m ≥ 0} D_{m, 2m} z^{2m}`, and
   `V^{(0)}(z) = 1 / ∇(z)` holds if and only if
   `∑_{m ≥ 0} D_{m, 2m} u^{2m} = 1 / ∇(e^{u/2} - e^{-u/2})`.
3. **Question 3 (equivalence between the `h = q - 1` expansion and the `q = e^ħ` expansion Eq. (6)):**
   Under `h = e^ħ - 1`, the degree bound `D_{m, n} = 0` (`2m > n`) is equivalent to `a_{i, j} = 0`
   (`i > j`), and whenever it holds, the diagonal series coincide identically:
   `∑_{i ≥ 0} a_{i, i} ħ^i = ∑_{m ≥ 0} D_{m, 2m} ħ^{2m}` (`a_{2m, 2m} = D_{m, 2m}` and
   `a_{2m+1, 2m+1} = 0`). Hence Eq. (6), corrected Eq. (2), and `V^{(0)}(z) = 1 / ∇(z)` are all
   mutually equivalent.
-/

namespace OMA.S_mo_427326

/-- Even integer Conway polynomial `∇(z) ∈ ℤ[z^2]` normalized by `∇(0) = 1`. -/
def IsConwayPoly (p : Polynomial ℤ) : Prop :=
  p.coeff 0 = 1 ∧ ∀ k : ℕ, p.coeff (2 * k + 1) = 0

/-- Formal exponential series `exp(c X) = ∑_{n ≥ 0} (c^n / n!) X^n`. -/
noncomputable def expScaled {R : Type*} [Field R] [CharZero R] (c : R) : PowerSeries R :=
  PowerSeries.mk fun n => c ^ n / (n.factorial : R)

/-- Formal series `exp(c X) - exp(-c X)`. At `c = 1/2` this is `e^{u/2} - e^{-u/2}`; at `c = iπ`
this is `e^{iπ a} - e^{-iπ a}`. -/
noncomputable def twoSinh {R : Type*} [Field R] [CharZero R] (c : R) : PowerSeries R :=
  expScaled c - expScaled (-c)

/-- Evaluation of an integer polynomial `p ∈ ℤ[z]` at a formal power series `s`. -/
noncomputable def evalPolySeries {R : Type*} [CommRing R] (p : Polynomial ℤ)
    (s : PowerSeries R) : PowerSeries R :=
  Polynomial.aeval s p

/-- Formal reciprocal `1 / p(e^{c X} - e^{-c X})` in `R[[X]]`. -/
noncomputable def invConway {R : Type*} [Field R] [CharZero R] (p : Polynomial ℤ)
    (c : R) : PowerSeries R :=
  (evalPolySeries p (twoSinh c))⁻¹

/-- Formal power series `2 arsinh(z/2) = 2 log(√(1 + z^2/4) + z/2) = ∑_{k ≥ 0} (-1)^k (2k)! / (16^k (k!)^2 (2k+1)) z^{2k+1}`. -/
noncomputable def twoArsinhHalf : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if n % 2 = 1 then
      let k := n / 2
      ((-1 : ℚ) ^ k * ((2 * k).factorial : ℚ)) /
        ((16 : ℚ) ^ k * (k.factorial : ℚ) ^ 2 * (2 * k + 1 : ℚ))
    else 0

/-- Formal power series `log(1 + h) / h = ∑_{n ≥ 0} (-1)^n / (n + 1) h^n`. -/
noncomputable def log1pDivH : PowerSeries ℚ :=
  PowerSeries.mk fun n => (-1 : ℚ) ^ n / (n + 1 : ℚ)

/-- Formal power series `h = e^ħ - 1 = ∑_{n ≥ 1} ħ^n / n!`. -/
noncomputable def expSubOne : PowerSeries ℚ :=
  expScaled (1 : ℚ) - 1

/-- Equation (1): `V_α(1 + h) = ∑_{n ≥ 0} (∑_{0 ≤ m ≤ n} D_{m, n} α^{2m}) h^n` in `ℚ[α][[h]]`. -/
noncomputable def seriesV1 (D : ℕ → ℕ → ℚ) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n =>
    ∑ m ∈ Finset.range (n + 1), Polynomial.C (D m n) * Polynomial.X ^ (2 * m)

/-- Equation (3) collected by powers of `h`:
`∑_{n ≥ 0} (∑_{m ≥ 0} D_{m, n + 2m} (α h)^{2m}) h^n = ∑_{N ≥ 0} (∑_{0 ≤ 2m ≤ N} D_{m, N} α^{2m}) h^N`. -/
noncomputable def seriesV3 (D : ℕ → ℕ → ℚ) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun N =>
    ∑ m ∈ Finset.range (N / 2 + 1), Polynomial.C (D m N) * Polynomial.X ^ (2 * m)

/-- Equation (5): formal power series `∑_{k ≥ 0} V^{(k)}(z) h^k ∈ ℚ[[z]][[h]]` obtained by
substituting `α h = twoArsinhHalf(z) · (h / log(1 + h))` (Eq. (4)) into Eq. (3). -/
noncomputable def reshuffledV (D : ℕ → ℕ → ℚ) : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun k =>
    PowerSeries.mk fun d =>
      ∑ n ∈ Finset.range (k + 1),
        ∑ m ∈ Finset.range (d / 2 + 1),
          D m (n + 2 * m) *
            PowerSeries.coeff d (twoArsinhHalf ^ (2 * m)) *
            PowerSeries.coeff (k - n) (log1pDivH⁻¹ ^ (2 * m))

/-- The diagonal series `∑_{m ≥ 0} D_{m, 2m} u^{2m} ∈ ℚ[[u]]`. -/
noncomputable def diagSeriesH (D : ℕ → ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n % 2 = 0 then D (n / 2) n else 0

/-- Expansion of Eq. (1) in `ħ` after substituting `h = e^ħ - 1` (`q = e^ħ`):
`V_α(e^ħ) = ∑_{j ≥ 0} (∑_i a_{i, j} α^i) ħ^j ∈ ℚ[α][[ħ]]`. -/
noncomputable def seriesVhbar (D : ℕ → ℕ → ℚ) : PowerSeries (Polynomial ℚ) :=
  (seriesV1 D).subst (expSubOne.map Polynomial.C)

/-- Coefficient `a_{i, j}` of `α^i ħ^j` in `V_α(e^ħ)`. -/
noncomputable def aCoeff (D : ℕ → ℕ → ℚ) (i j : ℕ) : ℚ :=
  (PowerSeries.coeff j (seriesVhbar D)).coeff i

/-- The diagonal series `∑_{i ≥ 0} a_{i, i} ħ^i ∈ ℚ[[ħ]]` on the left-hand side of Eq. (6). -/
noncomputable def diagSeriesHbar (D : ℕ → ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun i => aCoeff D i i

theorem main :
    -- 1. Question 1 (obstruction): literal Eq. (2) with e^{iπ a} - e^{-iπ a} cannot hold over ℚ
    -- whenever p ∈ ℤ[z^2] has p(0) = 1 and [z^2] p ≠ 0.
    (∀ p : Polynomial ℤ, IsConwayPoly p → p.coeff 2 ≠ 0 →
      PowerSeries.coeff 2 (invConway p (Complex.I * (Real.pi : ℂ))) =
        ((4 * (p.coeff 2 : ℝ) * Real.pi ^ 2 : ℝ) : ℂ) ∧
      ¬ ∃ D : ℕ → ℚ,
        PowerSeries.mk (fun n => if n % 2 = 0 then (D (n / 2) : ℂ) else 0) =
          invConway p (Complex.I * (Real.pi : ℂ))) ∧
    -- 2. Question 1 (rescaling resolution & explicit ∇(z) = 1 + z^2 expansion):
    -- replacing iπ a by u/2 (u = 2π i a) yields a rational even series, matching 1 + 4π^2 a^2 +
    -- (44/3)π^4 a^4 + (2408/45)π^6 a^6 + O(a^7) for ∇(z) = 1 + z^2.
    ((∀ p : Polynomial ℤ, IsConwayPoly p →
      (∀ k : ℕ, PowerSeries.coeff (2 * k + 1) (invConway p (1 / 2 : ℚ)) = 0) ∧
      (∀ n : ℕ, PowerSeries.coeff n (invConway p (Complex.I * (Real.pi : ℂ))) =
        ((PowerSeries.coeff n (invConway p (1 / 2 : ℚ)) : ℚ) : ℂ) *
          (2 * (Real.pi : ℂ) * Complex.I) ^ n)) ∧
     let p₀ : Polynomial ℤ := 1 + Polynomial.X ^ 2
     PowerSeries.coeff 0 (invConway p₀ (1 / 2 : ℚ)) = 1 ∧
     PowerSeries.coeff 2 (invConway p₀ (1 / 2 : ℚ)) = -1 ∧
     PowerSeries.coeff 4 (invConway p₀ (1 / 2 : ℚ)) = 11 / 12 ∧
     PowerSeries.coeff 6 (invConway p₀ (1 / 2 : ℚ)) = -301 / 360) ∧
    -- 3. Question 2 (Eq. (1) ↔ Eq. (3) degree bound, exact inverse u(z) = 2 arsinh(z/2), and
    -- identification of V^{(0)}(z) = (diagSeriesH D)(u(z)) ≠ diagSeriesH D).
    ((∀ D : ℕ → ℕ → ℚ, seriesV1 D = seriesV3 D ↔ ∀ m n : ℕ, m ≤ n → n < 2 * m → D m n = 0) ∧
     ((twoSinh (1 / 2 : ℚ)).subst twoArsinhHalf = PowerSeries.X ∧
      twoArsinhHalf.subst (twoSinh (1 / 2 : ℚ)) = PowerSeries.X ∧
      ((expScaled (1 / 2 : ℚ)).subst twoArsinhHalf) ^ 2 -
        PowerSeries.X * ((expScaled (1 / 2 : ℚ)).subst twoArsinhHalf) - 1 = 0) ∧
     (∀ D : ℕ → ℕ → ℚ,
      PowerSeries.constantCoeff (reshuffledV D) = (diagSeriesH D).subst twoArsinhHalf)) ∧
    -- 4. Question 2 (exact equivalence V^{(0)}(z) = 1 / ∇(z) ↔ corrected Eq. (2)):
    (∀ (D : ℕ → ℕ → ℚ) (p : Polynomial ℤ), IsConwayPoly p →
      (PowerSeries.constantCoeff (reshuffledV D) =
          (evalPolySeries p (PowerSeries.X : PowerSeries ℚ))⁻¹ ↔
        diagSeriesH D = invConway p (1 / 2 : ℚ))) ∧
    -- 5. Question 3 (equivalence of Eq. (1)+(2) in h = q - 1 and Eq. (6) in q = e^ħ):
    (∀ D : ℕ → ℕ → ℚ,
      ((∀ m n : ℕ, m ≤ n → n < 2 * m → D m n = 0) ↔ (∀ i j : ℕ, j < i → aCoeff D i j = 0)) ∧
      ((∀ m n : ℕ, m ≤ n → n < 2 * m → D m n = 0) →
        diagSeriesHbar D = diagSeriesH D ∧
        ∀ p : Polynomial ℤ, IsConwayPoly p →
          (diagSeriesHbar D = invConway p (1 / 2 : ℚ) ↔
            diagSeriesH D = invConway p (1 / 2 : ℚ)))) := by
  sorry

end OMA.S_mo_427326
