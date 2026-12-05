import Mathlib

open Filter MeasureTheory Topology

/-!
# Attainment of maximum (MathOverflow 462639)

We formalize positive and negative answers to MathOverflow 462639 on `[0, 1]`:
1. Strict transfer upper semicontinuity (Tian-Zhou 1992) strictly generalizes
   `UpperSemicontinuousOn` on `[0, 1]` and guarantees attainment of the supremum.
   Weak transfer upper semicontinuity gives an exact characterization of attainment.
2. Bounded Baire class 1, quasi-continuous, and cliquish functions on `[0, 1]`
   need not attain their supremum or essential supremum.
3. Essential upper semicontinuity (`IsEssUSCOn`) strictly generalizes
   `UpperSemicontinuousOn` on `[0, 1]` and guarantees attainment of at least the
   essential supremum.
-/

namespace OMA.S_mo_462639

/-- Strict transfer upper semicontinuity of `f` on `S`. -/
def IsStrictTransferUSCOn (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, (∃ y ∈ S, f x < f y) →
    ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ ∃ y ∈ S, ∀ z ∈ S ∩ U, f z < f y

/-- Weak transfer upper semicontinuity of `f` on `S`. -/
def IsWeakTransferUSCOn (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, (∃ y ∈ S, f x < f y) →
    ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ ∃ y ∈ S, ∀ z ∈ S ∩ U, f z ≤ f y

/-- Baire class 1 functions on `S` (pointwise limits of continuous functions on `S`). -/
def IsBaireOneOn (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∃ seq : ℕ → ℝ → ℝ, (∀ n, ContinuousOn (seq n) S) ∧
    ∀ x ∈ S, Tendsto (fun n => seq n x) atTop (𝓝 (f x))

/-- Quasi-continuous functions on `S` in the subspace topology. -/
def IsQuasiContinuousOn (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, ∀ U : Set ℝ, IsOpen U → x ∈ U → ∀ ε > 0,
    ∃ V : Set ℝ, IsOpen V ∧ V ⊆ U ∧ (S ∩ V).Nonempty ∧
      ∀ z ∈ S ∩ V, |f z - f x| < ε

/-- Cliquish functions on `S` in the subspace topology. -/
def IsCliquishOn (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, ∀ U : Set ℝ, IsOpen U → x ∈ U → ∀ ε > 0,
    ∃ V : Set ℝ, IsOpen V ∧ V ⊆ U ∧ (S ∩ V).Nonempty ∧
      ∀ z₁ ∈ S ∩ V, ∀ z₂ ∈ S ∩ V, |f z₁ - f z₂| < ε

/-- Essential supremum of `f` on `S` with respect to Lebesgue measure. -/
noncomputable def essSupOn (f : ℝ → ℝ) (S : Set ℝ) : ℝ :=
  sInf {c : ℝ | volume {z ∈ S | c < f z} = 0}

/-- Essential upper semicontinuity of `f` on `S`. -/
def IsEssUSCOn (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, ∀ c : ℝ, f x < c →
    ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ volume {z ∈ S ∩ U | c ≤ f z} = 0

/-- Positive generalizations of upper semicontinuity for supremum and essential
supremum attainment on `[0, 1]`, together with a bounded Baire-1, quasi-continuous,
and cliquish counterexample failing attainment. -/
theorem main :
    (∀ f : ℝ → ℝ, UpperSemicontinuousOn f (Set.Icc 0 1) →
      IsStrictTransferUSCOn f (Set.Icc 0 1)) ∧
    (∃ f : ℝ → ℝ, IsStrictTransferUSCOn f (Set.Icc 0 1) ∧
      ¬ UpperSemicontinuousOn f (Set.Icc 0 1)) ∧
    (∀ f : ℝ → ℝ, IsStrictTransferUSCOn f (Set.Icc 0 1) →
      ∃ x ∈ Set.Icc (0 : ℝ) 1,
        (∀ y ∈ Set.Icc (0 : ℝ) 1, f y ≤ f x) ∧ f x = sSup (f '' Set.Icc 0 1)) ∧
    (∀ f : ℝ → ℝ, (∃ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, f y ≤ f x) ↔
      IsWeakTransferUSCOn f (Set.Icc 0 1)) ∧
    (∃ f : ℝ → ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x ∧ f x < 1) ∧
      IsBaireOneOn f (Set.Icc 0 1) ∧ IsQuasiContinuousOn f (Set.Icc 0 1) ∧
      IsCliquishOn f (Set.Icc 0 1) ∧
      sSup (f '' Set.Icc (0 : ℝ) 1) = 1 ∧ essSupOn f (Set.Icc 0 1) = 1 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, f x < 1) ∧
    (∀ f : ℝ → ℝ, UpperSemicontinuousOn f (Set.Icc 0 1) →
      IsEssUSCOn f (Set.Icc 0 1)) ∧
    (∃ f : ℝ → ℝ, IsEssUSCOn f (Set.Icc 0 1) ∧
      ¬ UpperSemicontinuousOn f (Set.Icc 0 1)) ∧
    (∀ f : ℝ → ℝ, (∃ M : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ M) →
      IsEssUSCOn f (Set.Icc 0 1) →
      ∃ x ∈ Set.Icc (0 : ℝ) 1, essSupOn f (Set.Icc 0 1) ≤ f x) := by
  sorry

end OMA.S_mo_462639
