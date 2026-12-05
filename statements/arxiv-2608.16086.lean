import Mathlib

/-!
# Linear-term Rogers–Ramanujan identities for torus-knot gap posets

Source: Huang, Jiang, and Oblomkov, *Quot scheme of points on torus
knot singularities*, Conjecture 1.8, equations (2.1)–(2.5) and (9.2),
https://arxiv.org/abs/2608.16086.

The product is expressed using the cyclic positive tuple that indexes
a normalized W-algebra character. Only factors of degree at most k
affect the k-th coefficient. On the sum side the known bound
dinv(n) ≥ (max n)² on the cone permits the same coefficientwise
truncation: an assignment with a coordinate greater than k cannot
contribute. See also https://arxiv.org/abs/2609.20567, §1.1, for the
quadratic bound and the proof of the unshifted identity.
-/

namespace OMA.S_arxiv_2608_16086

def InSemigroup (a b m : ℕ) : Prop :=
  ∃ u v : ℕ, a * u + b * v = m

/-- Every gap of the coprime two-generator semigroup is below `a*b`. -/
noncomputable def gaps (a b : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (a * b)).filter fun m => ¬ InSemigroup a b m

abbrev Gap (a b : ℕ) := {g : ℕ // g ∈ gaps a b}

def InCone {a b : ℕ} (v : Gap a b → ℕ) : Prop :=
  ∀ g h, g.val ≤ h.val → InSemigroup a b (h.val - g.val) → v g ≤ v h

noncomputable def valueAt {a b : ℕ} (v : Gap a b → ℕ) (i : ℤ) : ℕ := by
  classical
  exact if h : 0 ≤ i ∧ i.toNat ∈ gaps a b then v ⟨i.toNat, h.2⟩ else 0

def stepIndicator (i : ℤ) : ℤ := if 0 ≤ i then 1 else 0

def kernel (a b : ℕ) (d : ℤ) : ℤ :=
  stepIndicator d - stepIndicator (d - a) - stepIndicator (d - b) +
    stepIndicator (d - (a : ℤ) - b)

noncomputable def dinv {a b : ℕ} (v : Gap a b → ℕ) : ℕ :=
  (∑ g : Gap a b, ∑ h : Gap a b,
    kernel a b ((h.val : ℤ) - g.val) * (v g : ℤ) * (v h : ℤ)).toNat

noncomputable def smallestGapSum {a b : ℕ} (v : Gap a b → ℕ) (r : ℕ) : ℕ :=
  ∑ g : Gap a b,
    if ((gaps a b).filter fun h => h < g.val).card < r then v g else 0

/-- The formal geometric series for `1 / (1 - q^i)`, used with `i > 0`. -/
noncomputable def geometric (i : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun k => if i ∣ k then 1 else 0

noncomputable def pochhammer (m : ℕ) : PowerSeries ℤ :=
  ∏ i ∈ Finset.range m, (1 - PowerSeries.X ^ (i + 1))

noncomputable def invPochhammer (m : ℕ) : PowerSeries ℤ :=
  ∏ i ∈ Finset.range m, geometric (i + 1)

noncomputable def gapMultinomial {a b : ℕ} (v : Gap a b → ℕ) : PowerSeries ℤ :=
  ∏ g : Gap a b,
    let i : ℤ := g.val
    pochhammer (v g - valueAt v (i - a - b)) *
      invPochhammer (v g - valueAt v (i - a)) *
      invPochhammer (v g - valueAt v (i - b))

noncomputable def sumCoeff (a b r k : ℕ) : ℤ := by
  classical
  exact ∑ assignment : Gap a b → Fin (k + 1),
    let v := fun g => (assignment g).val
    if InCone v then
      PowerSeries.coeff k
        (PowerSeries.X ^ (dinv v + smallestGapSum v r) * gapMultinomial v)
    else 0

/-- The exponent of the reciprocal factor of degree `i` in (9.2).
The label `j` is read periodically on the first `a` entries. -/
def characterExponent (a b : ℕ) (j : ℕ → ℕ) (i : ℕ) : ℤ :=
  let d := a + b
  let segments := (Finset.Ico 1 a) ×ˢ (Finset.range a)
  let count := (segments.filter fun (s, v) =>
    (∑ h ∈ Finset.range s, j ((v + h) % a)) % d = i % d).card
  (a : ℤ) - 1 - (if d ∣ i then (a : ℤ) - 1 else 0) - count

noncomputable def productCoeff (a b : ℕ) (j : ℕ → ℕ) (k : ℕ) : ℤ :=
  PowerSeries.coeff k (∏ i ∈ Finset.range k,
    geometric (i + 1) ^ (characterExponent a b j (i + 1)).toNat)

theorem main :
    ∀ a b : ℕ, 0 < a → a < b → Nat.Coprime a b →
      ∀ r : ℕ, r ≤ (a - 1) * (b - 1) / 2 →
        ∃ j : ℕ → ℕ,
          (∀ v < a, 0 < j v) ∧
          (∑ v ∈ Finset.range a, j v) = a + b ∧
          (∀ i, 0 ≤ characterExponent a b j i) ∧
          ∀ k, sumCoeff a b r k = productCoeff a b j k := by
  sorry

end OMA.S_arxiv_2608_16086
