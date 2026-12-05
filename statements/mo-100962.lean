import Mathlib

/-!
# Classifying faithful formal Heisenberg actions on the real plane

Each group element acts by a pair of real series in two variables under ordinary
composition. A separating arc is a single parametrized real curve whose
translates determine every plane coefficient. The finite linear dependencies
among those measurements classify the action up to simultaneous conjugacy.
Whether an independent array of univariate series is permitted can be tested
using its numerical rows. Finite sums of its shifted entries give representatives.
-/

namespace OMA.S_mo_100962

noncomputable section

/-- Upper unitriangular integer matrices, written by their three free entries. -/
structure H where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

instance : Group H where
  one := ⟨0, 0, 0⟩
  mul p q := ⟨p.a + q.a, p.b + q.b, p.c + q.c + p.a * q.b⟩
  inv p := ⟨-p.a, -p.b, -p.c + p.a * p.b⟩
  mul_assoc p q r := by
    change H.mk _ _ _ = H.mk _ _ _
    rw [H.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · exact add_assoc ..
    · exact add_assoc ..
    · change p.c + q.c + p.a * q.b + r.c + (p.a + q.a) * r.b =
        p.c + (q.c + r.c + q.a * r.b) + p.a * (q.b + r.b)
      ring
  one_mul p := by
    change H.mk _ _ _ = H.mk _ _ _
    rw [H.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · exact zero_add _
    · exact zero_add _
    · change 0 + p.c + 0 * p.b = p.c
      ring
  mul_one p := by
    change H.mk _ _ _ = H.mk _ _ _
    rw [H.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · exact add_zero _
    · exact add_zero _
    · change p.c + 0 + p.a * 0 = p.c
      ring
  inv_mul_cancel p := by
    change H.mk _ _ _ = H.mk _ _ _
    rw [H.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · exact neg_add_cancel _
    · exact neg_add_cancel _
    · change -p.c + p.a * p.b + p.c + -p.a * p.b = 0
      ring

/-- The two variable labels are some () for x and none for y. -/
abbrev V := Option Unit
abbrev D := V →₀ ℕ
abbrev A := MvPowerSeries V ℝ
abbrev B := PowerSeries ℝ
abbrev Weight := (H × ℕ) →₀ ℝ
abbrev Parameter := Set Weight

abbrev Measurements := (H × ℕ) → D → ℝ
abbrev RawArc := {u : V → B // ∀ s, MvPowerSeries.constantCoeff (u s) = 0}
abbrev RawTable := H → RawArc

/-- The entries are the four degree-one coefficients of a coordinate pair. -/
def linearPart (u : V → A) : Matrix V V ℝ :=
  fun i j => MvPowerSeries.coeff (Finsupp.single j 1) (u i)

/-- The exact constant-term and Jacobian conditions in the question. -/
def FormalPair (u : V → A) : Prop :=
  (∀ i, MvPowerSeries.constantCoeff (u i) = 0) ∧ (linearPart u).det ≠ 0

/-- Ordinary composition, with the right-hand coordinate pair substituted first. -/
def composePair (u v : V → A) : V → A := fun i => MvPowerSeries.subst v (u i)

/-- A homomorphism from the discrete Heisenberg group under ordinary composition of pairs. -/
def FormalAction (f : H → V → A) : Prop :=
  (∀ g, FormalPair (f g)) ∧ f 1 = MvPowerSeries.X ∧
    ∀ g h, f (g*h) = composePair (f g) (f h)

/-- The same invertible coordinate change intertwines every marked group element. -/
def CoordConjugate (f k : H → V → A) : Prop :=
  ∃ u : V → A, FormalPair u ∧ ∀ g, composePair u (f g) = composePair (k g) u

/-- Restriction of a plane function to one parametrized curve. -/
def readArc (q : RawArc) : A →ₐ[ℝ] B :=
  MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero q.property)

/-- A finitely supported row combination extracts exactly the coefficient at d. -/
def ReadsOne (M : Measurements) (d : D) (w : Weight) : Prop :=
  ∀ j : D, w.sum (fun i r => r * M i j) = if j = d then 1 else 0

def RowsSpan (M : Measurements) : Prop := ∀ d : D, ∃ w : Weight, ReadsOne M d w

/-- Linear relations among the rows. The weight w has finite support. -/
def rowKernel (M : Measurements) : Parameter :=
  {w | ∀ d : D, w.sum (fun i r => r * M i d) = 0}

/-- Keep the kernel for every arc whose rows extract all the plane coefficients. -/
def measuredKernels (m : RawArc → Measurements) : Set Parameter :=
  {K | ∃ q : RawArc, RowsSpan (m q) ∧ rowKernel (m q) = K}

/-- Coefficients measured on the inverse translates of the arc q, on input coordinates f. -/
def coordEntry (f : H → V → A) (q : RawArc) (i : H × ℕ) (d : D) : ℝ :=
  PowerSeries.coeff i.2 (d.prod (fun s k => (readArc q (f i.1⁻¹ s)) ^ k))

def coordSignature (f : H → V → A) : Set Parameter :=
  measuredKernels (coordEntry f)

/-- The two curve families have coordinates x=t and y=a*t+b*t^2. -/
def parabola (a b : ℝ) : RawArc :=
  ⟨(fun s => match s with
     | some _ => PowerSeries.X
     | none => algebraMap ℝ B a * PowerSeries.X + algebraMap ℝ B b * PowerSeries.X^2),
    by rintro (_ | ⟨⟩) <;> change PowerSeries.constantCoeff _ = 0 <;> simp⟩

/-- Row (g,n), column d is the coefficient of t^n in the d-th monomial of arc U g. -/
def tableEntry (U : RawTable) (i : H × ℕ) (d : D) : ℝ :=
  PowerSeries.coeff i.2 (readArc (U i.1) (MvPowerSeries.monomial d 1))

/-- Move the group index of each measurement by right multiplication. -/
def translate (w : Weight) (h : H) : Weight :=
  w.mapDomain (fun i => (i.1 * h, i.2))

/-- Three numerical tests on an arbitrary array of pairs of univariate series. -/
def Permitted (U : RawTable) : Prop :=
  let M := tableEntry U
  let K := rowKernel M
  RowsSpan M ∧ (∀ h w, w ∈ K → translate w h ∈ K) ∧
    ∀ h : H, h ≠ 1 → ∃ i : H × ℕ,
      Finsupp.single (i.1 * h, i.2) 1 - Finsupp.single i 1 ∉ K

def ReadsCoefficients (U : RawTable) (W : D → Weight) : Prop :=
  ∀ d, ReadsOne (tableEntry U) d (W d)

/-- The actual coordinate power series reconstructed from an allowed table.
The coefficient of degree d is a finite sum of entries of shifted curves. -/
def recovered (U : RawTable) (W : D → Weight) (h : H) (s : V) : A :=
  fun d => (W d).sum (fun i r => r * PowerSeries.coeff i.2 ((U (i.1*h)).val s))

/-- Matrix calculated after substituting one new real arc into the recovered series. -/
def newEntry (U : RawTable) (W : D → Weight) (q : RawArc) (i : H × ℕ) (d : D) : ℝ :=
  PowerSeries.coeff i.2 (d.prod (fun s k => (readArc q (recovered U W i.1 s)) ^ k))

def parameterFamily (U : RawTable) (W : D → Weight) : Set Parameter :=
  measuredKernels (newEntry U W)

/-- The group acts geometrically by inverse pullback of the reconstructed coordinates. -/
def representative (U : RawTable) (W : D → Weight) (g : H) : V → A :=
  recovered U W g⁻¹

/-- Recover the geometric conjugating pair from the target arc and source recovery weights. -/
def conjugatingPair (k : H → V → A) (r : RawArc) (W : D → Weight) (s : V) : A :=
  fun d => (W d).sum (fun i z => z * PowerSeries.coeff i.2 (readArc r (k i.1⁻¹ s)))

/-- A complete invariant for all faithful formal actions, its exact range, and
coordinate representatives determined solely by one-variable coefficient tables. -/
theorem main :
    (∀ (f : H → V → A), FormalAction f → Function.Injective f →
      ∃ a b : ℝ, (b = 0 ∨ b = 1) ∧ RowsSpan (coordEntry f (parabola a b))) ∧
    (∀ (f k : H → V → A), FormalAction f → FormalAction k →
      Function.Injective f → Function.Injective k →
      (CoordConjugate f k ↔ coordSignature f = coordSignature k) ∧
      (CoordConjugate f k ↔ ∃ K, K ∈ coordSignature f ∧ K ∈ coordSignature k) ∧
      (∀ q : RawArc, RowsSpan (coordEntry f q) →
        (CoordConjugate f k ↔ rowKernel (coordEntry f q) ∈ coordSignature k))) ∧
    (∀ f : H → V → A, FormalAction f → Function.Injective f →
      ∃ (U : RawTable) (W : D → Weight),
        Permitted U ∧ ReadsCoefficients U W ∧ representative U W = f) ∧
    (∀ S : Set Parameter,
      (∃ f : H → V → A, FormalAction f ∧ Function.Injective f ∧ coordSignature f = S) ↔
      ∃ (U : RawTable) (W : D → Weight),
        Permitted U ∧ ReadsCoefficients U W ∧ parameterFamily U W = S) ∧
    (∀ (U : RawTable) (W : D → Weight), Permitted U → ReadsCoefficients U W →
      FormalAction (representative U W) ∧ Function.Injective (representative U W) ∧
      rowKernel (tableEntry U) ∈ coordSignature (representative U W) ∧
      coordSignature (representative U W) = parameterFamily U W ∧
      ∀ W' : D → Weight, ReadsCoefficients U W' → representative U W' = representative U W) ∧
    (∀ (f k : H → V → A) (q r : RawArc) (W : D → Weight),
      FormalAction f → FormalAction k → (∀ d, ReadsOne (coordEntry f q) d (W d)) →
      RowsSpan (coordEntry k r) → rowKernel (coordEntry f q) = rowKernel (coordEntry k r) →
      FormalPair (conjugatingPair k r W) ∧ ∀ g,
        composePair (conjugatingPair k r W) (f g) = composePair (k g) (conjugatingPair k r W)) := by
  sorry

end

end OMA.S_mo_100962
