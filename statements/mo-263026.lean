import Mathlib

/-!
# Kac's lemma for amenable group actions

Classical Kac's lemma states that for a measure-preserving transformation `T` on a probability
space `(X, μ)` and a measurable set `A ⊆ X`, `∑_{k ≥ 1} k * μ(A_k) = μ(⋃_{n ≥ 0} T^{-n} A)`
(and equals `1` when `T` is ergodic and `μ(A) > 0`), where `A_k` is the set of points in `A`
whose first return to `A` occurs at time `k`.

For a countable (in particular, amenable) group `G` acting by measure-preserving maps on `(X, μ)`
along an exhausting sequence of finite subsets `F : ℕ → Finset G` (such as a monotone exhausting
Følner sequence), naive return-time sets can overlap because a point `x` may hit `A` through
multiple elements of `F n` at its first hitting level `n`. Weighting each nearest-hit landing by
the Voronoi multiplicity factor `1 / |nearestHits(x)|` resolves this overlap and yields an exact
Kac identity via the mass-transport principle:

1. **Exact Voronoi Kac's Lemma & Layer-Sum Identity** for countable measure-preserving group
   actions with an exhausting sequence `F : ℕ → Finset G`, together with the ergodic `= 1` case.
2. **Exact Recovery of Classical `ℤ`-Kac's Lemma** when `G = Multiplicative ℤ` and
   `F n = {0, 1, ..., n}`.
3. **Følner `L¹`-Invariance of Empirical Averages & Infinite-Group Poincaré Recurrence**.
4. **Finite Følner Window Ordered Kac Identity** for any finite window `K : Finset G` with an
   arbitrary linear enumeration `e : Fin m ≃ K`.
5. **Sharpness / Necessity of Voronoi Splitting** on `G = Multiplicative ℤ` acting ergodically on
   `ZMod 2` with symmetric Følner balls `[-n, n]` and `A = {0}`: the Voronoi integral is `1` while
   the naive unweighted integral is `3 / 2 > 1`.

Source: https://mathoverflow.net/questions/263026
-/

namespace OMA.S_mo_263026

open MeasureTheory Filter

/-- A measure-preserving left group action of `G` on a measurable space `(X, μ)`. -/
structure IsMPAction {G X : Type} [Group G] [MeasurableSpace X]
    (μ : Measure X) (act : G → X → X) : Prop where
  one_act : ∀ x, act 1 x = x
  mul_act : ∀ g h x, act (g * h) x = act g (act h x)
  measurePreserving : ∀ g, MeasurePreserving (act g) μ μ

/-- Ergodicity of a group action on a probability space: every `G`-invariant measurable set has
measure `0` or `1`. -/
def IsErgodicAction {G X : Type} [Group G] [MeasurableSpace X]
    (μ : Measure X) (act : G → X → X) : Prop :=
  ∀ E : Set X, MeasurableSet E → (∀ g : G, act g ⁻¹' E = E) → μ E = 0 ∨ μ E = 1

/-- A monotone exhausting sequence of finite subsets of `G` containing `1`. -/
structure IsExhausting {G : Type} [Group G] (F : ℕ → Finset G) : Prop where
  one_mem_zero : (1 : G) ∈ F 0
  mono : ∀ n, F n ⊆ F (n + 1)
  cover : ∀ g : G, ∃ n, g ∈ F n

/-- A left Følner sequence in a group `G`. -/
def IsLeftFolnerSeq {G : Type} [Group G] [DecidableEq G] (F : ℕ → Finset G) : Prop :=
  (∀ n, (F n).Nonempty) ∧
  ∀ g : G, Tendsto
    (fun n => ((symmDiff ((F n).image (g * ·)) (F n)).card : ℝ) / ((F n).card : ℝ))
    atTop (nhds 0)

/-- A right Følner sequence in a group `G`. -/
def IsRightFolnerSeq {G : Type} [Group G] [DecidableEq G] (F : ℕ → Finset G) : Prop :=
  (∀ n, (F n).Nonempty) ∧
  ∀ h : G, Tendsto
    (fun n => ((symmDiff ((F n).image (· * h)) (F n)).card : ℝ) / ((F n).card : ℝ))
    atTop (nhds 0)

/-- The `G`-orbit saturation of a set `A ⊆ X`. -/
def orbitSat {G X : Type} (act : G → X → X) (A : Set X) : Set X :=
  ⋃ g : G, act g ⁻¹' A

/-- The set of points reaching `A` through some element of `⋃ n, F n`. -/
def reachSet {G X : Type} (act : G → X → X) (F : ℕ → Finset G) (A : Set X) : Set X :=
  ⋃ n : ℕ, ⋃ g ∈ F n, act g ⁻¹' A

/-- The smallest level `n` at which `x` hits `A` via `F n` (or `0` if `x ∉ reachSet`). -/
noncomputable def hitLevel {G X : Type} (act : G → X → X) (F : ℕ → Finset G)
    (A : Set X) (x : X) : ℕ :=
  open Classical in
  if h : ∃ n, ∃ g ∈ F n, act g x ∈ A then Nat.find h else 0

/-- The finite set of group elements at the first hitting level sending `x` into `A`
(empty if `x ∉ reachSet`). -/
noncomputable def nearestHits {G X : Type} (act : G → X → X) (F : ℕ → Finset G)
    (A : Set X) (x : X) : Finset G :=
  open Classical in
  if ∃ n, ∃ g ∈ F n, act g x ∈ A then
    (F (hitLevel act F A x)).filter (fun g => act g x ∈ A)
  else ∅

/-- The Voronoi multiplicity-corrected return-cell weight at `a ∈ X`. -/
noncomputable def voronoiWeight {G X : Type} [Group G] (act : G → X → X)
    (F : ℕ → Finset G) (A : Set X) (a : X) : ENNReal :=
  open Classical in
  ∑' g : G,
    if g ∈ nearestHits act F A (act g⁻¹ a) then
      ((nearestHits act F A (act g⁻¹ a)).card : ENNReal)⁻¹
    else 0

/-- The level-`n` contribution to the Voronoi weight at `a ∈ X`. -/
noncomputable def voronoiLayer {G X : Type} [Group G] (act : G → X → X)
    (F : ℕ → Finset G) (A : Set X) (n : ℕ) (a : X) : ENNReal :=
  open Classical in
  ∑' g : G,
    if hitLevel act F A (act g⁻¹ a) = n ∧ g ∈ nearestHits act F A (act g⁻¹ a) then
      ((nearestHits act F A (act g⁻¹ a)).card : ENNReal)⁻¹
    else 0

/-- The naive unweighted nearest-hit count at `a ∈ X` (without multiplicity splitting). -/
noncomputable def naiveWeight {G X : Type} [Group G] (act : G → X → X)
    (F : ℕ → Finset G) (A : Set X) (a : X) : ENNReal :=
  open Classical in
  ∑' g : G, if g ∈ nearestHits act F A (act g⁻¹ a) then (1 : ENNReal) else 0

/-- The empirical average of `1_A` over a finite window `K : Finset G`. -/
noncomputable def empAvg {G X : Type} (act : G → X → X)
    (K : Finset G) (A : Set X) (x : X) : ℝ :=
  ((K.card : ℝ)⁻¹) * ∑ g ∈ K, A.indicator (fun _ => (1 : ℝ)) (act g x)

/-- The ordered first-hit weight for a finite window `K` equipped with a linear enumeration `e`. -/
noncomputable def orderedFirstWeight {G X : Type} [Group G] (act : G → X → X)
    {K : Finset G} {m : ℕ} (e : Fin m ≃ K) (A : Set X) (a : X) : ENNReal :=
  open Classical in
  ∑ i : Fin m,
    if act (e i : G) (act (e i : G)⁻¹ a) ∈ A ∧
        ∀ j : Fin m, j < i → act (e j : G) (act (e i : G)⁻¹ a) ∉ A then
      (1 : ENNReal)
    else 0

/-- The `Multiplicative ℤ` action generated by a measurable equivalence `T : X ≃ᵐ X`. -/
def zAction {X : Type} [MeasurableSpace X] (T : X ≃ᵐ X) (g : Multiplicative ℤ) (x : X) : X :=
  (T.toEquiv ^ Multiplicative.toAdd g) x

/-- One-sided balls `{0, 1, ..., n}` inside `Multiplicative ℤ`. -/
def oneSidedBalls (n : ℕ) : Finset (Multiplicative ℤ) :=
  (Finset.range (n + 1)).image (fun k : ℕ => Multiplicative.ofAdd (k : ℤ))

/-- Classical first-return set `A_k` for a map `T : X → X` (empty for `k = 0`). -/
def firstReturnSet {X : Type} (T : X → X) (A : Set X) (k : ℕ) : Set X :=
  if k = 0 then ∅
  else {a ∈ A | (T^[k]) a ∈ A ∧ ∀ j : ℕ, 1 ≤ j → j < k → (T^[j]) a ∉ A}

/-- Uniform probability measure on `ZMod 2`. -/
noncomputable def zmod2Uniform : Measure (ZMod 2) :=
  (2 : ENNReal)⁻¹ • Measure.count

/-- Ergodic translation action of `Multiplicative ℤ` on `ZMod 2`. -/
def zmod2Act (g : Multiplicative ℤ) (x : ZMod 2) : ZMod 2 :=
  x + ((Multiplicative.toAdd g : ℤ) : ZMod 2)

/-- Symmetric Følner balls `[-n, n]` inside `Multiplicative ℤ`. -/
noncomputable def symBalls (n : ℕ) : Finset (Multiplicative ℤ) :=
  (Finset.Icc (-(n : ℤ)) (n : ℤ)).image Multiplicative.ofAdd

theorem main :
    -- 1. Exact Voronoi Kac's Lemma & Layer-Sum Identity for countable group actions
    (∀ (G : Type) [Group G] [Countable G] [DecidableEq G]
        (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (act : G → X → X), IsMPAction μ act →
        ∀ (F : ℕ → Finset G), IsExhausting F →
        ∀ (A : Set X), MeasurableSet A →
          (∫⁻ a in A, voronoiWeight act F A a ∂μ = μ (orbitSat act A)) ∧
          (∫⁻ a in A, voronoiWeight act F A a ∂μ ≤ 1) ∧
          (∑' n : ℕ, ∫⁻ a in A, voronoiLayer act F A n a ∂μ = μ (orbitSat act A)) ∧
          (IsErgodicAction μ act → 0 < μ A →
            ∫⁻ a in A, voronoiWeight act F A a ∂μ = 1)) ∧
    -- 2. Exact Recovery of Classical ℤ-Kac's Lemma
    (∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (T : X ≃ᵐ X), MeasurePreserving T μ μ →
        ∀ (A : Set X), MeasurableSet A →
          (∀ x ∈ reachSet (zAction T) oneSidedBalls A,
            (nearestHits (zAction T) oneSidedBalls A x).card = 1) ∧
          (∀ k : ℕ, 1 ≤ k → ∀ a ∈ firstReturnSet T.symm A k,
            voronoiWeight (zAction T) oneSidedBalls A a = (k : ENNReal)) ∧
          (∫⁻ a in A, voronoiWeight (zAction T) oneSidedBalls A a ∂μ =
            ∑' k : ℕ, (k : ENNReal) * μ (firstReturnSet T A k)) ∧
          (∑' k : ℕ, (k : ENNReal) * μ (firstReturnSet T A k) =
            μ (⋃ n : ℕ, (T^[n]) ⁻¹' A)) ∧
          ((∀ E : Set X, MeasurableSet E → T ⁻¹' E = E → μ E = 0 ∨ μ E = 1) →
            0 < μ A →
            ∑' k : ℕ, (k : ENNReal) * μ (firstReturnSet T A k) = 1)) ∧
    -- 3. Følner L¹-Invariance & Infinite-Group Poincaré Recurrence
    (∀ (G : Type) [Group G] [Countable G] [DecidableEq G]
        (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (act : G → X → X), IsMPAction μ act →
        ∀ (A : Set X), MeasurableSet A →
          (∀ (K : Finset G), K.Nonempty → ∀ h : G,
            (∫ x, empAvg act K A x ∂μ = (μ A).toReal) ∧
            (∫ x, |empAvg act K A (act h x) - empAvg act K A x| ∂μ ≤
              ((symmDiff (K.image (· * h)) K).card : ℝ) / (K.card : ℝ))) ∧
          (∀ F : ℕ → Finset G, IsLeftFolnerSeq F →
            IsRightFolnerSeq (fun n => (F n).image (·⁻¹))) ∧
          (∀ F : ℕ → Finset G, IsRightFolnerSeq F → ∀ h : G,
            Tendsto
              (fun n => ∫ x, |empAvg act (F n) A (act h x) - empAvg act (F n) A x| ∂μ)
              atTop (nhds 0)) ∧
          (Infinite G → μ {a ∈ A | {g : G | act g a ∈ A}.Finite} = 0)) ∧
    -- 4. Finite Følner Window Ordered Kac Identity
    (∀ (G : Type) [Group G] [DecidableEq G]
        (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (act : G → X → X), IsMPAction μ act →
        ∀ (K : Finset G) (m : ℕ) (e : Fin m ≃ K) (A : Set X), MeasurableSet A →
          (∫⁻ a in A, orderedFirstWeight act e A a ∂μ = μ (⋃ g ∈ K, act g ⁻¹' A)) ∧
          (μ (⋃ g ∈ K, act g ⁻¹' A) ≤ 1)) ∧
    -- 5. Sharpness / Necessity of the Voronoi Multiplicity Splitting Factor on ZMod 2
    (IsProbabilityMeasure zmod2Uniform ∧
      IsMPAction zmod2Uniform zmod2Act ∧
      IsErgodicAction zmod2Uniform zmod2Act ∧
      IsExhausting symBalls ∧
      IsLeftFolnerSeq symBalls ∧
      (∫⁻ a in ({(0 : ZMod 2)} : Set (ZMod 2)),
        voronoiWeight zmod2Act symBalls {(0 : ZMod 2)} a ∂zmod2Uniform = 1) ∧
      (∫⁻ a in ({(0 : ZMod 2)} : Set (ZMod 2)),
        naiveWeight zmod2Act symBalls {(0 : ZMod 2)} a ∂zmod2Uniform = 3 / 2) ∧
      ((1 : ENNReal) < ∫⁻ a in ({(0 : ZMod 2)} : Set (ZMod 2)),
        naiveWeight zmod2Act symBalls {(0 : ZMod 2)} a ∂zmod2Uniform)) := by
  sorry

end OMA.S_mo_263026
