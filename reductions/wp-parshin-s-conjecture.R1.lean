import OMAStatements.S_wp_parshin_s_conjecture

-- Reduction wp-parshin-s-conjecture.R1 of Parshin's Conjecture

/-!
Zero-Cycle Exactness, Empty-Scheme and Negative-Dimension Vanishing, and Krull-Dimension Split

Proves unconditionally:
1. Zero-Cycle Exactness (`supportedIn_zero`, `boundaryCoeff_zero`, `exact_of_eq_zero`): the zero
   cycle `0 : Cycle X (n + 2)` satisfies `SupportedIn r 0` and `boundaryCoeff r 0 w = 0` for all
   `w`, resolving `a = 0` unconditionally via `b := 0`.
2. Empty-Scheme Vanishing (`cycle_eq_zero_of_isEmpty`) and Nonempty Krull-Dimension Lower Bound
   (`zero_le_krullDim_of_nonempty`): when `IsEmpty X`, the structural projection `Simplex X m ↘ X`
   forces `Simplex X m` to be empty and every cycle `a = 0`; when `Nonempty X`, a singleton
   irreducible-closure chain yields `(0 : WithBot ℕ∞) ≤ topologicalKrullDim X`.
3. Negative Cycle-Dimension Vanishing (`cycle_eq_zero_of_neg_dim`): whenever `r + (n + 1 : ℤ) < 0`
   and `SupportedIn r a`, `DimensionIs _ (r + (n + 1 : ℤ))` is impossible (`0 ≤ (k : ℤ)`), forcing
   `a = 0`.

Splits the remaining `Nonempty X`, `0 ≤ r + (n + 1 : ℤ)`, `a ≠ 0` cycles by `topologicalKrullDim X`:
* `H1`: `0`-dimensional schemes and smooth projective curves over finite fields
  (`0 ≤ topologicalKrullDim X ≤ 1` — proved theorems by D. Quillen 1972 and G. Harder 1977).
* `H2`: Smooth projective surfaces and higher-dimensional varieties over finite fields
  (`2 ≤ topologicalKrullDim X` — the open Parshin Conjecture).
-/

namespace OMA.R_wp_parshin_s_conjecture_R1

open AlgebraicGeometry CategoryTheory OMA.S_wp_parshin_s_conjecture
open scoped AlgebraicGeometry BigOperators

/-- The zero algebraic cycle on `Simplex X m` vacuously satisfies Bloch's `SupportedIn r`
condition. -/
private lemma supportedIn_zero {X : Scheme} {m : ℕ} (r : ℤ) :
    SupportedIn r (0 : Cycle X m) := by
  intro v hv
  exact absurd rfl hv

/-- Every boundary coefficient of the zero cycle vanishes identically. -/
private lemma boundaryCoeff_zero {X : Scheme} {m : ℕ} (r : ℤ) (w : Simplex X m) :
    boundaryCoeff r (0 : Cycle X (m + 1)) w = 0 := by
  unfold boundaryCoeff
  refine Finset.sum_eq_zero fun i _ => ?_
  have hzero :
      (fun v : Simplex X (m + 1) =>
        (0 : Cycle X (m + 1)) v * (faceMultiplicity r i.succAboveEmb v w : ℚ)) = fun _ => 0 :=
    funext fun v => zero_mul _
  rw [hzero, finsum_zero, mul_zero]

/-- Whenever `a = 0`, `b := 0` witnesses exactness at `a`. -/
private lemma exact_of_eq_zero {X : Scheme} {r : ℤ} {n : ℕ} {a : Cycle X (n + 1)}
    (ha0 : a = 0) :
    ∃ b : Cycle X (n + 2), SupportedIn r b ∧ ∀ w, boundaryCoeff r b w = a w := by
  subst ha0
  exact ⟨0, supportedIn_zero r, fun w => boundaryCoeff_zero r w⟩

/-- Over an empty scheme `X`, `Simplex X m` is empty, so every `a : Cycle X m` is `0`. -/
private lemma cycle_eq_zero_of_isEmpty {X : Scheme} {m : ℕ} (hX : IsEmpty X)
    (a : Cycle X m) : a = 0 :=
  DFunLike.ext a 0 fun v => (hX.false ((Simplex X m ↘ X).base v)).elim

/-- Whenever `r + (n + 1 : ℤ) < 0`, no subscheme has dimension `r + (n + 1 : ℤ)`, so every cycle
satisfying `SupportedIn r a` vanishes. -/
private lemma cycle_eq_zero_of_neg_dim {X : Scheme} {r : ℤ} {n : ℕ} {a : Cycle X (n + 1)}
    (hneg : r + (n + 1 : ℤ) < 0) (ha : SupportedIn r a) : a = 0 := by
  refine DFunLike.ext a 0 fun v => ?_
  by_contra hv
  obtain ⟨⟨k, hk_eq, -⟩, -⟩ := ha v hv
  omega

/-- Every nonempty scheme `X` has `(0 : WithBot ℕ∞) ≤ topologicalKrullDim X`. -/
private lemma zero_le_krullDim_of_nonempty {X : Scheme} (hX : Nonempty X) :
    (0 : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  obtain ⟨x₀⟩ := hX
  let Z₀ : TopologicalSpace.IrreducibleCloseds X :=
    ⟨closure {x₀}, isIrreducible_singleton.closure, isClosed_closure⟩
  let p₀ : LTSeries (TopologicalSpace.IrreducibleCloseds X) := RelSeries.singleton _ Z₀
  exact le_iSup (fun p : LTSeries (TopologicalSpace.IrreducibleCloseds X) =>
    (p.length : WithBot ℕ∞)) p₀

/-- Discreteness of `WithBot ℕ∞` above `1`: `¬ d ≤ 1` implies `2 ≤ d`. -/
private lemma two_le_of_not_le_one {d : WithBot ℕ∞} (h : ¬ d ≤ 1) :
    (2 : WithBot ℕ∞) ≤ d := by
  rcases d with _ | m
  · exact absurd bot_le h
  · rcases m with _ | k
    · exact WithBot.coe_le_coe.mpr le_top
    · have hk_not : ¬ k ≤ 1 := fun hk => h (WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr hk))
      have hk2 : 2 ≤ k := by omega
      exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr hk2)

/-- Quillen (1972) and Harder (1977) Theorem: rational higher Chow exactness holds for nonempty
smooth projective schemes of Krull dimension `0` or `1` over finite fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (X : Scheme) (f : X ⟶ FieldSpec K),
    Nonempty X → (0 : WithBot ℕ∞) ≤ topologicalKrullDim X →
    topologicalKrullDim X ≤ 1 →
    Smooth f → IsProjectiveOver f → ∀ (r : ℤ) (n : ℕ) (a : Cycle X (n + 1)),
      0 ≤ r + (n + 1 : ℤ) → a ≠ 0 →
      SupportedIn r a →
      (∀ w, boundaryCoeff r a w = 0) →
      ∃ b : Cycle X (n + 2), SupportedIn r b ∧ ∀ w, boundaryCoeff r b w = a w

/-- Open Parshin Conjecture: rational higher Chow exactness for smooth projective varieties of
Krull dimension `≥ 2` over finite fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (X : Scheme) (f : X ⟶ FieldSpec K),
    Nonempty X → (2 : WithBot ℕ∞) ≤ topologicalKrullDim X →
    Smooth f → IsProjectiveOver f → ∀ (r : ℤ) (n : ℕ) (a : Cycle X (n + 1)),
      0 ≤ r + (n + 1 : ℤ) → a ≠ 0 →
      SupportedIn r a →
      (∀ w, boundaryCoeff r a w = 0) →
      ∃ b : Cycle X (n + 2), SupportedIn r b ∧ ∀ w, boundaryCoeff r b w = a w

theorem main : H1 → H2 → type_of% @OMA.S_wp_parshin_s_conjecture.main := by
  intro h1 h2 K _ _ X f hsm hproj r n a hsupp hbdry
  by_cases ha0 : a = 0
  · exact exact_of_eq_zero ha0
  · by_cases hempty : IsEmpty X
    · exact absurd (cycle_eq_zero_of_isEmpty hempty a) ha0
    · by_cases hneg : r + (n + 1 : ℤ) < 0
      · exact absurd (cycle_eq_zero_of_neg_dim hneg hsupp) ha0
      · have hneX : Nonempty X := not_isEmpty_iff.mp hempty
        have hdim_nn : 0 ≤ r + (n + 1 : ℤ) := by omega
        by_cases hkrull1 : topologicalKrullDim X ≤ 1
        · exact h1 K X f hneX (zero_le_krullDim_of_nonempty hneX) hkrull1
            hsm hproj r n a hdim_nn ha0 hsupp hbdry
        · exact h2 K X f hneX (two_le_of_not_le_one hkrull1)
            hsm hproj r n a hdim_nn ha0 hsupp hbdry

end OMA.R_wp_parshin_s_conjecture_R1
