import OMAStatements.S_mo_479618
import Mathlib

/-!
# Reduction of MathOverflow 479618 (Randomized Pascal's Triangle)

This reduction proves inside `R1`:
1. A measure-theory bridge eliminating the arbitrary probability space `(Ω, μ, C)` in favor of the
   canonical finite-product expected row sum `E_S(p, n)` over `Fin (n + 1) × Fin (n + 1) → Bool`.
2. A weighted Cesàro lemma showing that divergence of the expected row-`n` average
   `E_S(p, n) / (n + 1) → ∞` (in particular, any exponential lower bound `c * lam ^ n ≤ E_S(p, n)`
   with `c > 0`, `lam > 1`) implies divergence of the expected triangle mean `𝔼[mean C N] → ∞`.
3. The elementary `jvvk` (2026) sum-and-variation potential theorem: for all `0 < p ≤ 1`,
   `E_S(p, n) ≥ (p^2 + √(p^4 + 4 p (1 - p))) ^ n`, which exceeds `1^n` exponentially whenever
   `1 - 1 / √2 < p ≤ 1`, closing `(1 - 1 / √2, 1]` completely inside `R1`.

This isolates the purely finite-combinatorial growth of `E_S(p, n)` below `1 - 1 / √2` into two
hypotheses (zero measure theory):
* `H1`: Exponential growth of `E_S(p, n)` on the local-potential regime `[29/125, 1 - 1 / √2]`
  (announced with computer assistance by `jvvk`, 2026: `E_S(p, n) ≥ (5001 / 5000)^n`).
* `H2`: Divergence of the expected row-`n` average `E_S(p, n) / (n + 1) → ∞` on the genuinely open
  small-`p` regime `(0, 29/125)`.
-/

namespace OMA.R_mo_479618_R1

open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_479618
open scoped BigOperators

/-- Local-potential regime `[29/125, 1 - 1 / √2]`: the canonical finite-sum expected row sum
grows exponentially. -/
def H1 : Prop :=
  ∀ p : ℝ, (29 : ℝ) / 125 ≤ p → p ≤ 1 - 1 / Real.sqrt 2 →
    ∃ c : ℝ, 0 < c ∧ ∃ lam : ℝ, 1 < lam ∧
      ∀ n : ℕ, c * lam ^ n ≤
        ∑ b : Fin (n + 1) × Fin (n + 1) → Bool,
          (∏ i : Fin (n + 1) × Fin (n + 1), if b i then p else 1 - p) *
            ((row (fun ij => if h : ij.1 < n + 1 ∧ ij.2 < n + 1
              then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) n).sum : ℝ)

/-- Open small-`p` regime `(0, 29/125)`: the canonical expected row-`n` average diverges. -/
def H2 : Prop :=
  ∀ p : ℝ, 0 < p → p < (29 : ℝ) / 125 →
    Tendsto (fun n : ℕ =>
      (∑ b : Fin (n + 1) × Fin (n + 1) → Bool,
        (∏ i : Fin (n + 1) × Fin (n + 1), if b i then p else 1 - p) *
          ((row (fun ij => if h : ij.1 < n + 1 ∧ ij.2 < n + 1
            then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) n).sum : ℝ)) / ((n : ℝ) + 1))
      atTop atTop

-- ============================================================================
-- Part A: Basic combinatorial properties of `row`
-- ============================================================================

lemma row_length (c : ℕ × ℕ → Bool) (n : ℕ) : (row c n).length = n + 1 := by
  cases n with
  | zero => rfl
  | succ n => simp [row]

lemma row_getD_zero (c : ℕ × ℕ → Bool) (n : ℕ) : (row c n).getD 0 0 = 1 := by
  cases n with
  | zero => rfl
  | succ n => simp [row, List.getD_eq_getElem?_getD]

lemma row_getD_last (c : ℕ × ℕ → Bool) (n : ℕ) : (row c n).getD n 0 = 1 := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [row, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp

lemma row_getD_gt (c : ℕ × ℕ → Bool) (n j : ℕ) (hj : n < j) : (row c n).getD j 0 = 0 := by
  rw [List.getD_eq_default]
  rw [row_length]
  omega

lemma combine_zero_one (b : Bool) : combine b 0 1 = 1 := by
  cases b <;> rfl

lemma combine_one_zero (b : Bool) : combine b 1 0 = 1 := by
  cases b <;> rfl

lemma combine_cast_real (b : Bool) (x y : ℕ) :
    (combine b x y : ℝ) = if b then (x : ℝ) + (y : ℝ) else |(x : ℝ) - (y : ℝ)| := by
  cases b with
  | true => simp [combine]
  | false =>
    simp only [combine, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.dist_eq_max_sub_min]
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy, min_eq_left hxy, Nat.cast_sub hxy, abs_of_nonpos]
      · ring
      · linarith [show (x : ℝ) ≤ y from Nat.cast_le.mpr hxy]
    · rw [max_eq_left hyx, min_eq_right hyx, Nat.cast_sub hyx, abs_of_nonneg]
      linarith [show (y : ℝ) ≤ x from Nat.cast_le.mpr hyx]

lemma row_succ_getD (c : ℕ × ℕ → Bool) (n j : ℕ) (hj : j ≤ n + 1) :
    (row c (n + 1)).getD j 0 =
      combine (c (n + 1, j))
        (if j = 0 then 0 else (row c n).getD (j - 1) 0)
        ((row c n).getD j 0) := by
  have hjlt : j < n + 2 := by omega
  have hl : (row c (n + 1)).getD j 0 =
      if j = 0 ∨ j = n + 1 then 1
      else combine (c (n + 1, j)) ((row c n).getD (j - 1) 0) ((row c n).getD j 0) := by
    simp only [row, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hjlt, ↓reduceDIte,
      Option.getD_some]
  rw [hl]
  by_cases hj0 : j = 0
  · subst hj0
    simp only [true_or, ↓reduceIte]
    rw [row_getD_zero, combine_zero_one]
  · by_cases hjn : j = n + 1
    · subst hjn
      simp only [hj0, or_true, ↓reduceIte, Nat.add_sub_cancel]
      rw [row_getD_last, row_getD_gt c n (n + 1) (by omega), combine_one_zero]
    · simp only [hj0, hjn, or_self, ↓reduceIte]

lemma row_congr (c₁ c₂ : ℕ × ℕ → Bool) (n : ℕ)
    (h : ∀ r j, r ≤ n → j ≤ n → c₁ (r, j) = c₂ (r, j)) :
    row c₁ n = row c₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev : row c₁ n = row c₂ n :=
      ih (fun r j hr hj => h r j (by omega) (by omega))
    simp only [row]
    congr 1
    funext j
    by_cases hbd : (j : ℕ) = 0 ∨ (j : ℕ) = n + 1
    · simp only [hbd, ↓reduceIte]
    · simp only [hbd, ↓reduceIte, hprev]
      rw [h (n + 1) j.1 le_rfl (by omega)]

lemma row_sum_eq_finset_sum (c : ℕ × ℕ → Bool) (n : ℕ) :
    ((row c n).sum : ℝ) = ∑ j ∈ Finset.range (n + 1), ((row c n).getD j 0 : ℝ) := by
  have hlen : (row c n).length = n + 1 := row_length c n
  have hnat : (row c n).sum = ∑ j ∈ Finset.range (n + 1), (row c n).getD j 0 := by
    have h1 : (row c n).sum = ∑ j : Fin (row c n).length, (row c n)[j] := by
      conv_lhs => rw [← List.ofFn_getElem (xs := row c n)]
      exact List.sum_ofFn
    have h2 : (∑ j : Fin (row c n).length, (row c n)[j]) =
        ∑ j : Fin (row c n).length, (row c n).getD j.1 0 :=
      Finset.sum_congr rfl (fun j _ => by simp [List.getD_eq_getElem?_getD, j.2])
    rw [h1, h2, Fin.sum_univ_eq_sum_range (fun j => (row c n).getD j 0), hlen]
  rw [hnat, Nat.cast_sum]

-- ============================================================================
-- Part B: Finite Bernoulli product sums
-- ============================================================================

lemma sum_prod_bernoulli {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    (∑ b : ι → Bool, ∏ i : ι, if b i then p else 1 - p) = 1 := by
  have h := (Fintype.prod_sum (fun (_ : ι) (x : Bool) => if x then p else 1 - p)).symm
  rw [h]
  simp

lemma sum_prod_bernoulli_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (i₀ : ι) (f : Bool → ℝ) :
    (∑ b : ι → Bool, (∏ i : ι, if b i then p else 1 - p) * f (b i₀)) =
      p * f true + (1 - p) * f false := by
  let e : (ι → Bool) ≃ Bool × ({q : ι // q ≠ i₀} → Bool) :=
    { toFun := fun b => (b i₀, fun q => b q.1)
      invFun := fun tu q => if h : q = i₀ then tu.1 else tu.2 ⟨q, h⟩
      left_inv := fun b => by
        funext q
        by_cases hq : q = i₀
        · subst hq; simp
        · simp [hq]
      right_inv := fun ⟨t, u⟩ => by
        ext
        · simp
        · rename_i q; simp [q.2] }
  rw [Fintype.sum_equiv e _ (fun tu : Bool × ({q : ι // q ≠ i₀} → Bool) =>
      ((if tu.1 then p else 1 - p) * ∏ q : {q : ι // q ≠ i₀}, if tu.2 q then p else 1 - p) *
        f tu.1)]
  · rw [Fintype.sum_prod_type]
    have hinner : ∀ t : Bool,
        (∑ u : {q : ι // q ≠ i₀} → Bool,
          ((if t then p else 1 - p) * ∏ q : {q : ι // q ≠ i₀}, if u q then p else 1 - p) * f t) =
        (if t then p else 1 - p) * f t := by
      intro t
      have hfactor :
          (∑ u : {q : ι // q ≠ i₀} → Bool,
            ((if t then p else 1 - p) * ∏ q : {q : ι // q ≠ i₀}, if u q then p else 1 - p) * f t) =
          ((if t then p else 1 - p) * f t) *
            (∑ u : {q : ι // q ≠ i₀} → Bool, ∏ q : {q : ι // q ≠ i₀}, if u q then p else 1 - p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        ring
      rw [hfactor, sum_prod_bernoulli (ι := {q : ι // q ≠ i₀}), mul_one]
    simp_rw [hinner]
    simp
  · intro b
    simp only [e, Equiv.coe_fn_mk]
    congr 1
    exact Fintype.prod_eq_mul_prod_subtype_ne (fun i : ι => if b i then p else 1 - p) i₀

lemma sum_prod_bernoulli_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (f : Bool → Bool → ℝ) :
    (∑ b : ι → Bool, (∏ i : ι, if b i then p else 1 - p) * f (b i₁) (b i₂)) =
      p * p * f true true + p * (1 - p) * f true false +
        (1 - p) * p * f false true + (1 - p) * (1 - p) * f false false := by
  let e : (ι → Bool) ≃ Bool × ({q : ι // q ≠ i₁} → Bool) :=
    { toFun := fun b => (b i₁, fun q => b q.1)
      invFun := fun tu q => if h : q = i₁ then tu.1 else tu.2 ⟨q, h⟩
      left_inv := fun b => by
        funext q
        by_cases hq : q = i₁
        · subst hq; simp
        · simp [hq]
      right_inv := fun ⟨t, u⟩ => by
        ext
        · simp
        · rename_i q; simp [q.2] }
  rw [Fintype.sum_equiv e _ (fun tu : Bool × ({q : ι // q ≠ i₁} → Bool) =>
      ((if tu.1 then p else 1 - p) * ∏ q : {q : ι // q ≠ i₁}, if tu.2 q then p else 1 - p) *
        f tu.1 (tu.2 ⟨i₂, hne.symm⟩))]
  · rw [Fintype.sum_prod_type]
    have hinner : ∀ t : Bool,
        (∑ u : {q : ι // q ≠ i₁} → Bool,
          ((if t then p else 1 - p) * ∏ q : {q : ι // q ≠ i₁}, if u q then p else 1 - p) *
            f t (u ⟨i₂, hne.symm⟩)) =
        (if t then p else 1 - p) * (p * f t true + (1 - p) * f t false) := by
      intro t
      have hfactor :
          (∑ u : {q : ι // q ≠ i₁} → Bool,
            ((if t then p else 1 - p) * ∏ q : {q : ι // q ≠ i₁}, if u q then p else 1 - p) *
              f t (u ⟨i₂, hne.symm⟩)) =
          (if t then p else 1 - p) *
            (∑ u : {q : ι // q ≠ i₁} → Bool,
              (∏ q : {q : ι // q ≠ i₁}, if u q then p else 1 - p) * f t (u ⟨i₂, hne.symm⟩)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        ring
      rw [hfactor, sum_prod_bernoulli_single (ι := {q : ι // q ≠ i₁}) p ⟨i₂, hne.symm⟩ (f t)]
    simp_rw [hinner]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    ring
  · intro b
    simp only [e, Equiv.coe_fn_mk]
    congr 1
    exact Fintype.prod_eq_mul_prod_subtype_ne (fun i : ι => if b i then p else 1 - p) i₁

lemma sum_box_extend_congr {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (p : ℝ)
    (g : (ℕ × ℕ → Bool) → ℝ)
    (hg : ∀ c₁ c₂, (∀ r j, r < m₁ → j < m₁ → c₁ (r, j) = c₂ (r, j)) → g c₁ = g c₂) :
    (∑ b : Fin m₂ × Fin m₂ → Bool,
      (∏ i : Fin m₂ × Fin m₂, if b i then p else 1 - p) *
        g (fun ij => if h : ij.1 < m₂ ∧ ij.2 < m₂ then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false)) =
    ∑ b : Fin m₁ × Fin m₁ → Bool,
      (∏ i : Fin m₁ × Fin m₁, if b i then p else 1 - p) *
        g (fun ij => if h : ij.1 < m₁ ∧ ij.2 < m₁ then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) := by
  let P : Fin m₂ × Fin m₂ → Prop := fun ij => ij.1.1 < m₁ ∧ ij.2.1 < m₁
  let e1 : (Fin m₂ × Fin m₂ → Bool) ≃ ({ij // P ij} → Bool) × ({ij // ¬ P ij} → Bool) :=
    Equiv.piEquivPiSubtypeProd P (fun _ => Bool)
  let eSub : {ij : Fin m₂ × Fin m₂ // P ij} ≃ Fin m₁ × Fin m₁ :=
    { toFun := fun x => (⟨x.1.1.1, x.2.1⟩, ⟨x.1.2.1, x.2.2⟩)
      invFun := fun y => ⟨(⟨y.1.1, lt_of_lt_of_le y.1.2 hm⟩, ⟨y.2.1, lt_of_lt_of_le y.2.2 hm⟩),
        ⟨y.1.2, y.2.2⟩⟩
      left_inv := fun ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, h⟩ => rfl
      right_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => rfl }
  let e2 : ({ij // P ij} → Bool) ≃ (Fin m₁ × Fin m₁ → Bool) :=
    Equiv.arrowCongr eSub (Equiv.refl Bool)
  let e : (Fin m₂ × Fin m₂ → Bool) ≃ (Fin m₁ × Fin m₁ → Bool) × ({ij // ¬ P ij} → Bool) :=
    e1.trans (Equiv.prodCongr e2 (Equiv.refl _))
  rw [Fintype.sum_equiv e _ (fun uv : (Fin m₁ × Fin m₁ → Bool) × ({ij // ¬ P ij} → Bool) =>
      ((∏ i : Fin m₁ × Fin m₁, if uv.1 i then p else 1 - p) *
        (∏ i : {ij // ¬ P ij}, if uv.2 i then p else 1 - p)) *
        g (fun ij => if h : ij.1 < m₁ ∧ ij.2 < m₁ then uv.1 (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false))]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have hfac :
        (∑ v : {ij // ¬ P ij} → Bool,
          ((∏ i : Fin m₁ × Fin m₁, if u i then p else 1 - p) *
            (∏ i : {ij // ¬ P ij}, if v i then p else 1 - p)) *
            g (fun ij => if h : ij.1 < m₁ ∧ ij.2 < m₁ then u (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false)) =
        ((∏ i : Fin m₁ × Fin m₁, if u i then p else 1 - p) *
          g (fun ij => if h : ij.1 < m₁ ∧ ij.2 < m₁ then u (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false)) *
          (∑ v : {ij // ¬ P ij} → Bool, ∏ i : {ij // ¬ P ij}, if v i then p else 1 - p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      ring
    rw [hfac, sum_prod_bernoulli (ι := {ij // ¬ P ij}), mul_one]
  · intro b
    have hprod :
        (∏ i : Fin m₂ × Fin m₂, if b i then p else 1 - p) =
        (∏ i : Fin m₁ × Fin m₁, if (e b).1 i then p else 1 - p) *
          (∏ i : {ij // ¬ P ij}, if (e b).2 i then p else 1 - p) := by
      have hsp := (Fintype.prod_subtype_mul_prod_subtype P
        (fun i : Fin m₂ × Fin m₂ => if b i then p else 1 - p)).symm
      rw [hsp]
      congr 1
      exact Fintype.prod_equiv eSub _ _ (fun x => by
        simp [e, e1, e2, eSub])
    have hg_eq :
        g (fun ij => if h : ij.1 < m₂ ∧ ij.2 < m₂ then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) =
        g (fun ij => if h : ij.1 < m₁ ∧ ij.2 < m₁ then (e b).1 (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) := by
      refine hg _ _ (fun r j hr hj => ?_)
      have hr2 : r < m₂ := lt_of_lt_of_le hr hm
      have hj2 : j < m₂ := lt_of_lt_of_le hj hm
      simp [hr, hj, hr2, hj2, e, e1, e2, eSub]
    rw [hprod, hg_eq]

-- ============================================================================
-- Part C: jvvk's sum-and-variation potential theorem (p > 1 - 1 / √2)
-- ============================================================================

lemma variation_le_two_sum (c : ℕ × ℕ → Bool) (n : ℕ) :
    (1 : ℝ) + (∑ j ∈ Finset.range n,
        |((row c n).getD (j + 1) 0 : ℝ) - ((row c n).getD j 0 : ℝ)|) + 1 ≤
      2 * ((row c n).sum : ℝ) := by
  have h1 :
      (∑ j ∈ Finset.range n, |((row c n).getD (j + 1) 0 : ℝ) - ((row c n).getD j 0 : ℝ)|) ≤
      ∑ j ∈ Finset.range n, (((row c n).getD (j + 1) 0 : ℝ) + ((row c n).getD j 0 : ℝ)) := by
    refine Finset.sum_le_sum (fun j _ => ?_)
    have ha : (0 : ℝ) ≤ ((row c n).getD (j + 1) 0 : ℝ) := Nat.cast_nonneg _
    have hb : (0 : ℝ) ≤ ((row c n).getD j 0 : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  have h2 :
      (1 : ℝ) + (∑ j ∈ Finset.range n,
          (((row c n).getD (j + 1) 0 : ℝ) + ((row c n).getD j 0 : ℝ))) + 1 =
        2 * ∑ j ∈ Finset.range (n + 1), ((row c n).getD j 0 : ℝ) := by
    rw [Finset.sum_add_distrib]
    have hshift :
        (∑ j ∈ Finset.range (n + 1), ((row c n).getD j 0 : ℝ)) =
          (∑ j ∈ Finset.range n, ((row c n).getD (j + 1) 0 : ℝ)) + ((row c n).getD 0 0 : ℝ) :=
      Finset.sum_range_succ' (fun j => ((row c n).getD j 0 : ℝ)) n
    have hlast :
        (∑ j ∈ Finset.range (n + 1), ((row c n).getD j 0 : ℝ)) =
          (∑ j ∈ Finset.range n, ((row c n).getD j 0 : ℝ)) + ((row c n).getD n 0 : ℝ) :=
      Finset.sum_range_succ (fun j => ((row c n).getD j 0 : ℝ)) n
    have h0 : ((row c n).getD 0 0 : ℝ) = 1 := by rw [row_getD_zero]; norm_num
    have hn : ((row c n).getD n 0 : ℝ) = 1 := by rw [row_getD_last]; norm_num
    linarith
  rw [row_sum_eq_finset_sum]
  linarith

lemma one_step_S_V {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c_old : ℕ × ℕ → Bool) (n : ℕ) :
    let x : ℕ → ℝ := fun j => ((row c_old n).getD j 0 : ℝ)
    let S : ℝ := ((row c_old n).sum : ℝ)
    let V : ℝ := (1 : ℝ) + (∑ j ∈ Finset.range n, |x (j + 1) - x j|) + 1
    let c_of : (Fin (n + 2) → Bool) → ℕ × ℕ → Bool := fun b_new ij =>
      if h : ij.1 = n + 1 ∧ ij.2 < n + 2 then b_new ⟨ij.2, h.2⟩ else c_old ij
    (∑ b_new : Fin (n + 2) → Bool,
      (∏ k : Fin (n + 2), if b_new k then p else 1 - p) *
        ((row (c_of b_new) (n + 1)).sum : ℝ)) = 2 * p * S + (1 - p) * V ∧
    4 * p * (1 - p) * S - 2 * p * (1 - p) * V ≤
      ∑ b_new : Fin (n + 2) → Bool,
        (∏ k : Fin (n + 2), if b_new k then p else 1 - p) *
          ((1 : ℝ) + (∑ j ∈ Finset.range (n + 1),
            |((row (c_of b_new) (n + 1)).getD (j + 1) 0 : ℝ) -
              ((row (c_of b_new) (n + 1)).getD j 0 : ℝ)|) + 1) := by
  intro x S V c_of
  have hrow_prev : ∀ b_new, row (c_of b_new) n = row c_old n := by
    intro b_new
    refine row_congr _ _ n (fun r j hr _ => ?_)
    have hne : r ≠ n + 1 := by omega
    simp [c_of, hne]
  have hentry : ∀ (b_new : Fin (n + 2) → Bool) (j : Fin (n + 2)),
      ((row (c_of b_new) (n + 1)).getD j.1 0 : ℝ) =
        (combine (b_new j) (if j.1 = 0 then 0 else (row c_old n).getD (j.1 - 1) 0)
          ((row c_old n).getD j.1 0) : ℝ) := by
    intro b_new j
    rw [row_succ_getD (c_of b_new) n j.1 (by omega), hrow_prev b_new]
    simp [c_of, j.2]
  have hS_eq : S = ∑ j ∈ Finset.range (n + 1), x j := row_sum_eq_finset_sum c_old n
  have hx0 : x 0 = 1 := by simp only [x]; rw [row_getD_zero]; norm_num
  have hxn : x n = 1 := by simp only [x]; rw [row_getD_last]; norm_num
  have hxn1 : x (n + 1) = 0 := by simp only [x]; rw [row_getD_gt c_old n (n + 1) (by omega)]; norm_num
  constructor
  · -- Step 1: exact expectation of S'
    have hswap :
        (∑ b_new : Fin (n + 2) → Bool,
          (∏ k : Fin (n + 2), if b_new k then p else 1 - p) *
            ((row (c_of b_new) (n + 1)).sum : ℝ)) =
        ∑ j : Fin (n + 2),
          ∑ b_new : Fin (n + 2) → Bool,
            (∏ k : Fin (n + 2), if b_new k then p else 1 - p) *
              ((row (c_of b_new) (n + 1)).getD j.1 0 : ℝ) := by
      simp_rw [row_sum_eq_finset_sum, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hswap]
    have heach : ∀ j : Fin (n + 2),
        (∑ b_new : Fin (n + 2) → Bool,
          (∏ k : Fin (n + 2), if b_new k then p else 1 - p) *
            ((row (c_of b_new) (n + 1)).getD j.1 0 : ℝ)) =
        p * ((if j.1 = 0 then (0 : ℝ) else x (j.1 - 1)) + x j.1) +
          (1 - p) * |(if j.1 = 0 then (0 : ℝ) else x (j.1 - 1)) - x j.1| := by
      intro j
      simp_rw [hentry _ j]
      rw [sum_prod_bernoulli_single p j (fun b =>
        (combine b (if j.1 = 0 then 0 else (row c_old n).getD (j.1 - 1) 0)
          ((row c_old n).getD j.1 0) : ℝ))]
      simp only [combine_cast_real, ↓reduceIte, Bool.false_eq_true]
      by_cases hj0 : j.1 = 0
      · simp [hj0, x]
      · simp [hj0, x]
    simp_rw [heach]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun j => (if j = 0 then (0 : ℝ) else x (j - 1)) + x j),
        Fin.sum_univ_eq_sum_range (fun j => |(if j = 0 then (0 : ℝ) else x (j - 1)) - x j|)]
    have hsum1 :
        (∑ j ∈ Finset.range (n + 2), ((if j = 0 then (0 : ℝ) else x (j - 1)) + x j)) = 2 * S := by
      rw [Finset.sum_add_distrib,
          Finset.sum_range_succ' (fun j => if j = 0 then (0 : ℝ) else x (j - 1)) (n + 1),
          Finset.sum_range_succ x (n + 1)]
      simp [hxn1, hS_eq]
      ring
    have hsum2 :
        (∑ j ∈ Finset.range (n + 2), |(if j = 0 then (0 : ℝ) else x (j - 1)) - x j|) = V := by
      rw [Finset.sum_range_succ' (fun j => |(if j = 0 then (0 : ℝ) else x (j - 1)) - x j|) (n + 1)]
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
        zero_sub, abs_neg]
      rw [Finset.sum_range_succ (fun j => |x j - x (j + 1)|) n]
      have hcomm : ∀ j, |x j - x (j + 1)| = |x (j + 1) - x j| := fun j => abs_sub_comm _ _
      simp_rw [hcomm]
      simp only [hx0, hxn, hxn1, abs_one, zero_sub, abs_neg, V]
      ring
    rw [hsum1, hsum2]
    ring
  · -- Step 2: lower bound on E[V' | x]
    have hV_lb :
        (∑ j : Fin (n + 1),
          ∑ b_new : Fin (n + 2) → Bool,
            (∏ k : Fin (n + 2), if b_new k then p else 1 - p) *
              |((row (c_of b_new) (n + 1)).getD (j.1 + 1) 0 : ℝ) -
                ((row (c_of b_new) (n + 1)).getD j.1 0 : ℝ)|) ≤
        ∑ b_new : Fin (n + 2) → Bool,
          (∏ k : Fin (n + 2), if b_new k then p else 1 - p) *
            ((1 : ℝ) + (∑ j ∈ Finset.range (n + 1),
              |((row (c_of b_new) (n + 1)).getD (j + 1) 0 : ℝ) -
                ((row (c_of b_new) (n + 1)).getD j 0 : ℝ)|) + 1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum (fun b_new _ => ?_)
      have hw : 0 ≤ ∏ k : Fin (n + 2), if b_new k then p else 1 - p := by
        refine Finset.prod_nonneg (fun k _ => ?_)
        split_ifs <;> linarith
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j =>
        |((row (c_of b_new) (n + 1)).getD (j + 1) 0 : ℝ) -
          ((row (c_of b_new) (n + 1)).getD j 0 : ℝ)|)]
      nlinarith
    have hpair : ∀ j : Fin (n + 1),
        p * (1 - p) *
            (((if j.1 = 0 then (0 : ℝ) else x (j.1 - 1)) + x j.1 -
                |(if j.1 = 0 then (0 : ℝ) else x (j.1 - 1)) - x j.1|) +
              (x j.1 + x (j.1 + 1) - |x j.1 - x (j.1 + 1)|)) ≤
        ∑ b_new : Fin (n + 2) → Bool,
          (∏ k : Fin (n + 2), if b_new k then p else 1 - p) *
            |((row (c_of b_new) (n + 1)).getD (j.1 + 1) 0 : ℝ) -
              ((row (c_of b_new) (n + 1)).getD j.1 0 : ℝ)| := by
      intro j
      let j1 : Fin (n + 2) := ⟨j.1, by omega⟩
      let j2 : Fin (n + 2) := ⟨j.1 + 1, by omega⟩
      have hne : j1 ≠ j2 := by
        intro h
        have := congrArg Fin.val h
        simp [j1, j2] at this
      have hrew : ∀ b_new : Fin (n + 2) → Bool,
          |((row (c_of b_new) (n + 1)).getD (j.1 + 1) 0 : ℝ) -
            ((row (c_of b_new) (n + 1)).getD j.1 0 : ℝ)| =
          |(combine (b_new j2) ((row c_old n).getD j.1 0) ((row c_old n).getD (j.1 + 1) 0) : ℝ) -
            (combine (b_new j1) (if j.1 = 0 then 0 else (row c_old n).getD (j.1 - 1) 0)
              ((row c_old n).getD j.1 0) : ℝ)| := by
        intro b_new
        have h1 := hentry b_new j1
        have h2 := hentry b_new j2
        simp only [j1, j2, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] at h1 h2
        rw [h1, h2]
      simp_rw [hrew]
      rw [sum_prod_bernoulli_pair p hne (fun b1 b2 =>
        |(combine b2 ((row c_old n).getD j.1 0) ((row c_old n).getD (j.1 + 1) 0) : ℝ) -
          (combine b1 (if j.1 = 0 then 0 else (row c_old n).getD (j.1 - 1) 0)
            ((row c_old n).getD j.1 0) : ℝ)|)]
      simp only [combine_cast_real, ↓reduceIte, Bool.false_eq_true]
      set a : ℝ := if j.1 = 0 then 0 else x (j.1 - 1)
      have ha_eq : ((if j.1 = 0 then 0 else (row c_old n).getD (j.1 - 1) 0 : ℕ) : ℝ) = a := by
        by_cases hj0 : j.1 = 0
        · simp [a, hj0]
        · simp [a, hj0, x]
      rw [ha_eq]
      change p * (1 - p) * ((a + x j.1 - |a - x j.1|) + (x j.1 + x (j.1 + 1) - |x j.1 - x (j.1 + 1)|)) ≤ _
      have htt : 0 ≤ p * p * abs ((x j.1 + x (j.1 + 1)) - (a + x j.1)) := by positivity
      have hff : 0 ≤ (1 - p) * (1 - p) * abs (abs (x j.1 - x (j.1 + 1)) - abs (a - x j.1)) := by
        have h1p : 0 ≤ 1 - p := by linarith
        positivity
      have htf : a + x j.1 - abs (x j.1 - x (j.1 + 1)) ≤
          abs (abs (x j.1 - x (j.1 + 1)) - (a + x j.1)) := by
        rw [abs_sub_comm (abs (x j.1 - x (j.1 + 1))) (a + x j.1)]
        exact le_abs_self _
      have hft : x j.1 + x (j.1 + 1) - abs (a - x j.1) ≤
          abs ((x j.1 + x (j.1 + 1)) - abs (a - x j.1)) :=
        le_abs_self _
      have hp1p : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
      nlinarith
    have hsum_pair :
        (∑ j : Fin (n + 1),
          p * (1 - p) *
            (((if j.1 = 0 then (0 : ℝ) else x (j.1 - 1)) + x j.1 -
                |(if j.1 = 0 then (0 : ℝ) else x (j.1 - 1)) - x j.1|) +
              (x j.1 + x (j.1 + 1) - |x j.1 - x (j.1 + 1)|))) =
        4 * p * (1 - p) * S - 2 * p * (1 - p) * V := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j =>
        ((if j = 0 then (0 : ℝ) else x (j - 1)) + x j -
            |(if j = 0 then (0 : ℝ) else x (j - 1)) - x j|) +
          (x j + x (j + 1) - |x j - x (j + 1)|))]
      rw [Finset.sum_add_distrib]
      have hA :
          (∑ j ∈ Finset.range (n + 1),
            ((if j = 0 then (0 : ℝ) else x (j - 1)) + x j -
              |(if j = 0 then (0 : ℝ) else x (j - 1)) - x j|)) =
          ∑ k ∈ Finset.range n, (x k + x (k + 1) - |x k - x (k + 1)|) := by
        rw [Finset.sum_range_succ' (fun j =>
          (if j = 0 then (0 : ℝ) else x (j - 1)) + x j -
            |(if j = 0 then (0 : ℝ) else x (j - 1)) - x j|) n]
        simp [hx0]
      have hB :
          (∑ j ∈ Finset.range (n + 1), (x j + x (j + 1) - |x j - x (j + 1)|)) =
          ∑ k ∈ Finset.range n, (x k + x (k + 1) - |x k - x (k + 1)|) := by
        rw [Finset.sum_range_succ (fun j => x j + x (j + 1) - |x j - x (j + 1)|) n]
        simp [hxn, hxn1]
      rw [hA, hB]
      have hcore :
          (∑ k ∈ Finset.range n, (x k + x (k + 1) - |x k - x (k + 1)|)) = 2 * S - V := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hshift :
            S = (∑ k ∈ Finset.range n, x (k + 1)) + x 0 := by
          rw [hS_eq]; exact Finset.sum_range_succ' x n
        have hlast :
            S = (∑ k ∈ Finset.range n, x k) + x n := by
          rw [hS_eq]; exact Finset.sum_range_succ x n
        have hcomm : (∑ k ∈ Finset.range n, |x k - x (k + 1)|) =
            ∑ k ∈ Finset.range n, |x (k + 1) - x k| :=
          Finset.sum_congr rfl (fun k _ => abs_sub_comm _ _)
        rw [hcomm]
        simp only [V]
        linarith [hx0, hxn]
      rw [hcore]
      ring
    have htotal :
        4 * p * (1 - p) * S - 2 * p * (1 - p) * V ≤
        ∑ j : Fin (n + 1),
          ∑ b_new : Fin (n + 2) → Bool,
            (∏ k : Fin (n + 2), if b_new k then p else 1 - p) *
              |((row (c_of b_new) (n + 1)).getD (j.1 + 1) 0 : ℝ) -
                ((row (c_of b_new) (n + 1)).getD j.1 0 : ℝ)| := by
      rw [← hsum_pair]
      exact Finset.sum_le_sum (fun j _ => hpair j)
    exact le_trans htotal hV_lb

lemma one_step_expectation {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    let E_S : ℕ → ℝ := fun m =>
      ∑ b : Fin (m + 1) × Fin (m + 1) → Bool,
        (∏ i : Fin (m + 1) × Fin (m + 1), if b i then p else 1 - p) *
          ((row (fun ij => if h : ij.1 < m + 1 ∧ ij.2 < m + 1
            then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) m).sum : ℝ)
    let E_V : ℕ → ℝ := fun m =>
      ∑ b : Fin (m + 1) × Fin (m + 1) → Bool,
        (∏ i : Fin (m + 1) × Fin (m + 1), if b i then p else 1 - p) *
          ((1 : ℝ) + (∑ j ∈ Finset.range m,
            |((row (fun ij => if h : ij.1 < m + 1 ∧ ij.2 < m + 1
              then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) m).getD (j + 1) 0 : ℝ) -
              ((row (fun ij => if h : ij.1 < m + 1 ∧ ij.2 < m + 1
                then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) m).getD j 0 : ℝ)|) + 1)
    E_S (n + 1) = 2 * p * E_S n + (1 - p) * E_V n ∧
    4 * p * (1 - p) * E_S n - 2 * p * (1 - p) * E_V n ≤ E_V (n + 1) := by
  intro E_S E_V
  let I := Fin (n + 2) × Fin (n + 2)
  let P : I → Prop := fun ij => ij.1.1 = n + 1
  let e1 : (I → Bool) ≃ ({ij : I // P ij} → Bool) × ({ij : I // ¬ P ij} → Bool) :=
    Equiv.piEquivPiSubtypeProd P (fun _ => Bool)
  let eRow : {ij : I // P ij} ≃ Fin (n + 2) :=
    { toFun := fun x => x.1.2
      invFun := fun j => ⟨(⟨n + 1, by omega⟩, j), rfl⟩
      left_inv := fun ⟨⟨⟨r, hr⟩, j⟩, h⟩ => by
        simp only [P] at h
        subst h
        rfl
      right_inv := fun _ => rfl }
  let e : (I → Bool) ≃ ({ij : I // ¬ P ij} → Bool) × (Fin (n + 2) → Bool) :=
    (e1.trans (Equiv.prodCongr (Equiv.arrowCongr eRow (Equiv.refl Bool)) (Equiv.refl _))).trans
      (Equiv.prodComm _ _)
  let ext_old : ({ij : I // ¬ P ij} → Bool) → ℕ × ℕ → Bool := fun b_old ij =>
    if h : ij.1 < n + 1 ∧ ij.2 < n + 2 then
      b_old ⟨(⟨ij.1, by omega⟩, ⟨ij.2, h.2⟩), by simp [P]; omega⟩
    else false
  let ext_both : ({ij : I // ¬ P ij} → Bool) → (Fin (n + 2) → Bool) → ℕ × ℕ → Bool :=
    fun b_old b_new ij =>
      if h : ij.1 = n + 1 ∧ ij.2 < n + 2 then b_new ⟨ij.2, h.2⟩ else ext_old b_old ij
  have hsplit : ∀ f : (ℕ × ℕ → Bool) → ℝ,
      (∑ b : I → Bool, (∏ i : I, if b i then p else 1 - p) *
        f (fun ij => if h : ij.1 < n + 2 ∧ ij.2 < n + 2
          then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false)) =
      ∑ b_old : {ij : I // ¬ P ij} → Bool,
        (∏ i : {ij : I // ¬ P ij}, if b_old i then p else 1 - p) *
          (∑ b_new : Fin (n + 2) → Bool,
            (∏ k : Fin (n + 2), if b_new k then p else 1 - p) * f (ext_both b_old b_new)) := by
    intro f
    rw [Fintype.sum_equiv e _ (fun uv : ({ij : I // ¬ P ij} → Bool) × (Fin (n + 2) → Bool) =>
      ((∏ i : {ij : I // ¬ P ij}, if uv.1 i then p else 1 - p) *
        (∏ k : Fin (n + 2), if uv.2 k then p else 1 - p)) * f (ext_both uv.1 uv.2))]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun b_old _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b_new _ => ?_)
      ring
    · intro b
      have hprod :
          (∏ i : I, if b i then p else 1 - p) =
          (∏ i : {ij : I // ¬ P ij}, if (e b).1 i then p else 1 - p) *
            (∏ k : Fin (n + 2), if (e b).2 k then p else 1 - p) := by
        have hsp := (Fintype.prod_subtype_mul_prod_subtype P
          (fun i : I => if b i then p else 1 - p)).symm
        rw [hsp, mul_comm]
        congr 1
        exact Fintype.prod_equiv eRow _ _ (fun x => by
          have hx : x.1 = (⟨n + 1, by omega⟩, x.1.2) := Prod.ext (Fin.ext x.2) rfl
          simp [e, e1, eRow, ← hx])
      have hfun :
          (fun ij : ℕ × ℕ => if h : ij.1 < n + 2 ∧ ij.2 < n + 2
            then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) =
          ext_both (e b).1 (e b).2 := by
        funext ⟨r, j⟩
        by_cases h1 : r = n + 1 ∧ j < n + 2
        · rcases h1 with ⟨rfl, hj⟩
          rw [dif_pos ⟨by omega, hj⟩]
          dsimp only [ext_both]
          rw [dif_pos ⟨rfl, hj⟩]
          rfl
        · by_cases h2 : r < n + 1 ∧ j < n + 2
          · rw [dif_pos ⟨by omega, h2.2⟩]
            dsimp only [ext_both, ext_old]
            rw [dif_neg h1, dif_pos h2]
            rfl
          · have h2' : ¬ (r < n + 2 ∧ j < n + 2) := by omega
            rw [dif_neg h2']
            dsimp only [ext_both, ext_old]
            rw [dif_neg h1, dif_neg h2]
      rw [hprod, hfun]
  have hold_eq : ∀ (g : (ℕ × ℕ → Bool) → ℝ)
      (hg : ∀ c₁ c₂, (∀ r j, r ≤ n → j ≤ n → c₁ (r, j) = c₂ (r, j)) → g c₁ = g c₂),
      (∑ b_old : {ij : I // ¬ P ij} → Bool,
        (∏ i : {ij : I // ¬ P ij}, if b_old i then p else 1 - p) * g (ext_old b_old)) =
      ∑ b : Fin (n + 1) × Fin (n + 1) → Bool,
        (∏ i : Fin (n + 1) × Fin (n + 1), if b i then p else 1 - p) *
          g (fun ij => if h : ij.1 < n + 1 ∧ ij.2 < n + 1
            then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) := by
    intro g hg
    have h1 := hsplit g
    have h2 :
        (∑ b_old : {ij : I // ¬ P ij} → Bool,
          (∏ i : {ij : I // ¬ P ij}, if b_old i then p else 1 - p) *
            (∑ b_new : Fin (n + 2) → Bool,
              (∏ k : Fin (n + 2), if b_new k then p else 1 - p) * g (ext_both b_old b_new))) =
        ∑ b_old : {ij : I // ¬ P ij} → Bool,
          (∏ i : {ij : I // ¬ P ij}, if b_old i then p else 1 - p) * g (ext_old b_old) := by
      refine Finset.sum_congr rfl (fun b_old _ => ?_)
      have hconst : ∀ b_new, g (ext_both b_old b_new) = g (ext_old b_old) := fun b_new =>
        hg _ _ (fun r j hr _ => by simp [ext_both, show r ≠ n + 1 by omega])
      simp_rw [hconst, ← Finset.sum_mul]
      rw [sum_prod_bernoulli (ι := Fin (n + 2)), one_mul]
    rw [← h2, ← h1]
    exact sum_box_extend_congr (by omega : n + 1 ≤ n + 2) p g
      (fun c₁ c₂ h => hg c₁ c₂ (fun r j hr hj => h r j (by omega) (by omega)))
  let gS : (ℕ × ℕ → Bool) → ℝ := fun c => ((row c n).sum : ℝ)
  let gV : (ℕ × ℕ → Bool) → ℝ := fun c =>
    (1 : ℝ) + (∑ j ∈ Finset.range n,
      |((row c n).getD (j + 1) 0 : ℝ) - ((row c n).getD j 0 : ℝ)|) + 1
  have hgS : ∀ c₁ c₂, (∀ r j, r ≤ n → j ≤ n → c₁ (r, j) = c₂ (r, j)) → gS c₁ = gS c₂ := by
    intro c₁ c₂ h
    simp only [gS, row_congr c₁ c₂ n h]
  have hgV : ∀ c₁ c₂, (∀ r j, r ≤ n → j ≤ n → c₁ (r, j) = c₂ (r, j)) → gV c₁ = gV c₂ := by
    intro c₁ c₂ h
    simp only [gV, row_congr c₁ c₂ n h]
  have hES_old :
      (∑ b_old : {ij : I // ¬ P ij} → Bool,
        (∏ i : {ij : I // ¬ P ij}, if b_old i then p else 1 - p) * gS (ext_old b_old)) = E_S n :=
    hold_eq gS hgS
  have hEV_old :
      (∑ b_old : {ij : I // ¬ P ij} → Bool,
        (∏ i : {ij : I // ¬ P ij}, if b_old i then p else 1 - p) * gV (ext_old b_old)) = E_V n :=
    hold_eq gV hgV
  constructor
  · change (∑ b : I → Bool, (∏ i : I, if b i then p else 1 - p) *
      ((row (fun ij => if h : ij.1 < n + 2 ∧ ij.2 < n + 2
        then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) (n + 1)).sum : ℝ)) = _
    rw [hsplit (fun c => ((row c (n + 1)).sum : ℝ))]
    have hinner : ∀ b_old,
        (∑ b_new : Fin (n + 2) → Bool,
          (∏ k : Fin (n + 2), if b_new k then p else 1 - p) *
            ((row (ext_both b_old b_new) (n + 1)).sum : ℝ)) =
        2 * p * gS (ext_old b_old) + (1 - p) * gV (ext_old b_old) :=
      fun b_old => (one_step_S_V hp0 hp1 (ext_old b_old) n).1
    simp_rw [hinner, mul_add]
    rw [Finset.sum_add_distrib]
    have h1 :
        (∑ b_old : {ij : I // ¬ P ij} → Bool,
          (∏ i : {ij : I // ¬ P ij}, if b_old i then p else 1 - p) * (2 * p * gS (ext_old b_old))) =
        2 * p * E_S n := by
      rw [← hES_old, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b_old _ => by ring)
    have h2 :
        (∑ b_old : {ij : I // ¬ P ij} → Bool,
          (∏ i : {ij : I // ¬ P ij}, if b_old i then p else 1 - p) *
            ((1 - p) * gV (ext_old b_old))) =
        (1 - p) * E_V n := by
      rw [← hEV_old, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b_old _ => by ring)
    rw [h1, h2]
  · change _ ≤ ∑ b : I → Bool, (∏ i : I, if b i then p else 1 - p) *
      ((1 : ℝ) + (∑ j ∈ Finset.range (n + 1),
        |((row (fun ij => if h : ij.1 < n + 2 ∧ ij.2 < n + 2
          then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) (n + 1)).getD (j + 1) 0 : ℝ) -
          ((row (fun ij => if h : ij.1 < n + 2 ∧ ij.2 < n + 2
            then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) (n + 1)).getD j 0 : ℝ)|) + 1)
    rw [hsplit (fun c =>
      (1 : ℝ) + (∑ j ∈ Finset.range (n + 1),
        |((row c (n + 1)).getD (j + 1) 0 : ℝ) - ((row c (n + 1)).getD j 0 : ℝ)|) + 1)]
    have hle :
        (∑ b_old : {ij : I // ¬ P ij} → Bool,
          (∏ i : {ij : I // ¬ P ij}, if b_old i then p else 1 - p) *
            (4 * p * (1 - p) * gS (ext_old b_old) - 2 * p * (1 - p) * gV (ext_old b_old))) ≤
        ∑ b_old : {ij : I // ¬ P ij} → Bool,
          (∏ i : {ij : I // ¬ P ij}, if b_old i then p else 1 - p) *
            (∑ b_new : Fin (n + 2) → Bool,
              (∏ k : Fin (n + 2), if b_new k then p else 1 - p) *
                ((1 : ℝ) + (∑ j ∈ Finset.range (n + 1),
                  |((row (ext_both b_old b_new) (n + 1)).getD (j + 1) 0 : ℝ) -
                    ((row (ext_both b_old b_new) (n + 1)).getD j 0 : ℝ)|) + 1)) := by
      refine Finset.sum_le_sum (fun b_old _ => ?_)
      have hw : 0 ≤ ∏ i : {ij : I // ¬ P ij}, if b_old i then p else 1 - p := by
        refine Finset.prod_nonneg (fun i _ => ?_)
        split_ifs <;> linarith
      exact mul_le_mul_of_nonneg_left (one_step_S_V hp0 hp1 (ext_old b_old) n).2 hw
    have hlhs :
        (∑ b_old : {ij : I // ¬ P ij} → Bool,
          (∏ i : {ij : I // ¬ P ij}, if b_old i then p else 1 - p) *
            (4 * p * (1 - p) * gS (ext_old b_old) - 2 * p * (1 - p) * gV (ext_old b_old))) =
        4 * p * (1 - p) * E_S n - 2 * p * (1 - p) * E_V n := by
      have hsub : ∀ b_old : {ij : I // ¬ P ij} → Bool,
          (∏ i : {ij : I // ¬ P ij}, if b_old i then p else 1 - p) *
            (4 * p * (1 - p) * gS (ext_old b_old) - 2 * p * (1 - p) * gV (ext_old b_old)) =
          (∏ i : {ij : I // ¬ P ij}, if b_old i then p else 1 - p) *
              (4 * p * (1 - p) * gS (ext_old b_old)) -
            (∏ i : {ij : I // ¬ P ij}, if b_old i then p else 1 - p) *
              (2 * p * (1 - p) * gV (ext_old b_old)) := fun _ => mul_sub _ _ _
      simp_rw [hsub]
      rw [Finset.sum_sub_distrib]
      have h1 :
          (∑ b_old : {ij : I // ¬ P ij} → Bool,
            (∏ i : {ij : I // ¬ P ij}, if b_old i then p else 1 - p) *
              (4 * p * (1 - p) * gS (ext_old b_old))) =
          4 * p * (1 - p) * E_S n := by
        rw [← hES_old, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b_old _ => by ring)
      have h2 :
          (∑ b_old : {ij : I // ¬ P ij} → Bool,
            (∏ i : {ij : I // ¬ P ij}, if b_old i then p else 1 - p) *
              (2 * p * (1 - p) * gV (ext_old b_old))) =
          2 * p * (1 - p) * E_V n := by
        rw [← hEV_old, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b_old _ => by ring)
      rw [h1, h2]
    rwa [hlhs] at hle

lemma jvvk_exp_lb {p : ℝ} (hp : 1 - 1 / Real.sqrt 2 < p) (hp1 : p ≤ 1) :
    ∃ lam : ℝ, 1 < lam ∧
      ∀ n : ℕ, lam ^ n ≤
        ∑ b : Fin (n + 1) × Fin (n + 1) → Bool,
          (∏ i : Fin (n + 1) × Fin (n + 1), if b i then p else 1 - p) *
            ((row (fun ij => if h : ij.1 < n + 1 ∧ ij.2 < n + 1
              then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) n).sum : ℝ) := by
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hp0 : 0 < p := by
    have : 1 / Real.sqrt 2 < 1 := by rw [div_lt_one hsq2_pos]; exact hsq2_gt1
    linarith
  let rad : ℝ := p ^ 4 + 4 * p * (1 - p)
  have hrad_nn : 0 ≤ rad := by
    have h1p : 0 ≤ 1 - p := by linarith
    positivity
  let lam : ℝ := p ^ 2 + Real.sqrt rad
  have hlam_gt1 : 1 < lam := by
    have h1p_lt : 1 - p < 1 / Real.sqrt 2 := by linarith
    have h1p_nn : 0 ≤ 1 - p := by linarith
    have hsq : (1 - p) ^ 2 < (1 / Real.sqrt 2) ^ 2 := by
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 1) hsq2_pos]
    have hhalf : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [hhalf] at hsq
    have hquad : (1 - p ^ 2) ^ 2 < rad := by
      simp only [rad]
      nlinarith
    have h1mp2_lt : 1 - p ^ 2 < Real.sqrt rad :=
      Real.lt_sqrt_of_sq_lt hquad
    linarith
  have hlam_quad : lam ^ 2 = 2 * p ^ 2 * lam + 4 * p * (1 - p) := by
    have hsq : (Real.sqrt rad) ^ 2 = rad := Real.sq_sqrt hrad_nn
    simp only [lam, rad] at hsq ⊢
    nlinarith
  let denom : ℝ := lam + 2 * p * (1 - p)
  have hdenom_pos : 0 < denom := by
    have h1p : 0 ≤ 1 - p := by linarith
    have : 0 ≤ 2 * p * (1 - p) := by positivity
    linarith
  have hdenom_ne : lam + 2 * p * (1 - p) ≠ 0 := hdenom_pos.ne'
  let t : ℝ := (1 - p) / denom
  have ht_nn : 0 ≤ t := div_nonneg (by linarith) hdenom_pos.le
  have hcoeff1 : 2 * p + 4 * p * (1 - p) * t = lam := by
    simp only [t, denom]
    field_simp [hdenom_ne]
    nlinarith [hlam_quad]
  have hcoeff2 : (1 - p) * (1 - 2 * p * t) = lam * t := by
    have ht_mul : t * denom = 1 - p := div_mul_cancel₀ (1 - p) hdenom_pos.ne'
    have hmul : (1 - p) * (1 - 2 * p * t) * denom = lam * t * denom := by
      have h1 : (1 - p) * (1 - 2 * p * t) * denom =
          (1 - p) * (denom - 2 * p * (t * denom)) := by ring
      have h2 : lam * t * denom = lam * (t * denom) := by ring
      rw [h1, h2, ht_mul]
      simp only [denom]
      ring
    exact mul_right_cancel₀ hdenom_pos.ne' hmul
  let E_S : ℕ → ℝ := fun m =>
    ∑ b : Fin (m + 1) × Fin (m + 1) → Bool,
      (∏ i : Fin (m + 1) × Fin (m + 1), if b i then p else 1 - p) *
        ((row (fun ij => if h : ij.1 < m + 1 ∧ ij.2 < m + 1
          then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) m).sum : ℝ)
  let E_V : ℕ → ℝ := fun m =>
    ∑ b : Fin (m + 1) × Fin (m + 1) → Bool,
      (∏ i : Fin (m + 1) × Fin (m + 1), if b i then p else 1 - p) *
        ((1 : ℝ) + (∑ j ∈ Finset.range m,
          |((row (fun ij => if h : ij.1 < m + 1 ∧ ij.2 < m + 1
            then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) m).getD (j + 1) 0 : ℝ) -
            ((row (fun ij => if h : ij.1 < m + 1 ∧ ij.2 < m + 1
              then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) m).getD j 0 : ℝ)|) + 1)
  have hF0 : E_S 0 + t * E_V 0 = 1 + 2 * t := by
    have hS0 : E_S 0 = 1 := by
      simp only [E_S, row, List.sum_cons, List.sum_nil, add_zero, Nat.cast_one, mul_one]
      exact sum_prod_bernoulli p
    have hV0 : E_V 0 = 2 := by
      simp only [E_V, Finset.range_zero, Finset.sum_empty, add_zero]
      have hfac : (∑ b : Fin 1 × Fin 1 → Bool,
          (∏ i : Fin 1 × Fin 1, if b i then p else 1 - p) * ((1 : ℝ) + 1)) =
          (∑ b : Fin 1 × Fin 1 → Bool, ∏ i : Fin 1 × Fin 1, if b i then p else 1 - p) * 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hfac, sum_prod_bernoulli, one_mul]
    rw [hS0, hV0]
    ring
  have hF_ind : ∀ n : ℕ, lam ^ n * (1 + 2 * t) ≤ E_S n + t * E_V n := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_mul, hF0]
    | succ n ih =>
      have hstep := one_step_expectation hp0.le hp1 n
      have hS_step : E_S (n + 1) = 2 * p * E_S n + (1 - p) * E_V n := hstep.1
      have hV_step : 4 * p * (1 - p) * E_S n - 2 * p * (1 - p) * E_V n ≤ E_V (n + 1) := hstep.2
      have hcomb : lam * (E_S n + t * E_V n) ≤ E_S (n + 1) + t * E_V (n + 1) := by
        have hmul : t * (4 * p * (1 - p) * E_S n - 2 * p * (1 - p) * E_V n) ≤ t * E_V (n + 1) :=
          mul_le_mul_of_nonneg_left hV_step ht_nn
        have halg : lam * (E_S n + t * E_V n) =
            (2 * p * E_S n + (1 - p) * E_V n) +
              t * (4 * p * (1 - p) * E_S n - 2 * p * (1 - p) * E_V n) := by
          linear_combination -hcoeff1 * E_S n - hcoeff2 * E_V n
        linarith
      calc lam ^ (n + 1) * (1 + 2 * t)
          = lam * (lam ^ n * (1 + 2 * t)) := by ring
        _ ≤ lam * (E_S n + t * E_V n) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ E_S (n + 1) + t * E_V (n + 1) := hcomb
  refine ⟨lam, hlam_gt1, fun n => ?_⟩
  have hEV_le : E_V n ≤ 2 * E_S n := by
    simp only [E_V, E_S, Finset.mul_sum]
    refine Finset.sum_le_sum (fun b _ => ?_)
    have hw : 0 ≤ ∏ i : Fin (n + 1) × Fin (n + 1), if b i then p else 1 - p := by
      refine Finset.prod_nonneg (fun i _ => ?_)
      split_ifs <;> linarith
    have hpt := variation_le_two_sum
      (fun ij => if h : ij.1 < n + 1 ∧ ij.2 < n + 1
        then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) n
    nlinarith
  have h12t_pos : 0 < 1 + 2 * t := by linarith
  have hFn := hF_ind n
  nlinarith

-- ============================================================================
-- Part D: Measure-theory bridge and weighted Cesàro divergence
-- ============================================================================

lemma integral_row_sum_eq_fin_sum
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {C : ℕ × ℕ → Ω → Bool}
    (hmeas : ∀ i, Measurable (C i))
    (hindep : iIndepFun C μ)
    (hprob : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)
    (n : ℕ) :
    (∫ ω, ((row (fun i => C i ω) n).sum : ℝ) ∂μ) =
      ∑ b : Fin (n + 1) × Fin (n + 1) → Bool,
        (∏ i : Fin (n + 1) × Fin (n + 1), if b i then p else 1 - p) *
          ((row (fun ij => if h : ij.1 < n + 1 ∧ ij.2 < n + 1
            then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) n).sum : ℝ) := by
  let I := Fin (n + 1) × Fin (n + 1)
  let emb : I → ℕ × ℕ := fun i => (i.1.1, i.2.1)
  have hemb_inj : Function.Injective emb := by
    intro ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩ ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩⟩ h
    simp only [emb, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  let E : (I → Bool) → Set Ω := fun b => ⋂ i : I, {ω | C (emb i) ω = b i}
  have hE_meas : ∀ b : I → Bool, MeasurableSet (E b) := fun b =>
    MeasurableSet.iInter (fun i => (hmeas (emb i)) (MeasurableSet.singleton (b i)))
  have hprob_val : ∀ (idx : ℕ × ℕ) (v : Bool),
      μ {ω | C idx ω = v} = ENNReal.ofReal (if v then p else 1 - p) := by
    intro idx v
    cases v with
    | true => simpa using hprob idx
    | false =>
      have hcompl : {ω | C idx ω = false} = {ω | C idx ω = true}ᶜ := by
        ext ω; cases C idx ω <;> simp
      have hm_true : MeasurableSet {ω | C idx ω = true} :=
        (hmeas idx) (MeasurableSet.singleton true)
      rw [hcompl, measure_compl hm_true (measure_ne_top μ _), measure_univ, hprob idx]
      have h1 : (1 : ENNReal) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      rw [h1, ← ENNReal.ofReal_sub 1 hp0]
      simp
  have hE_prob : ∀ b : I → Bool,
      (μ (E b)).toReal = ∏ i : I, if b i then p else 1 - p := by
    intro b
    let S : Finset (ℕ × ℕ) := Finset.univ.image emb
    let t : ℕ × ℕ → Set Bool := fun ij =>
      if h : ij.1 < n + 1 ∧ ij.2 < n + 1 then {b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩)} else Set.univ
    have hE_eq : E b = ⋂ ij ∈ S, C ij ⁻¹' t ij := by
      ext ω
      simp only [E, S, t, emb, Set.mem_iInter, Finset.mem_image, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · rintro h ij ⟨i, rfl⟩
        simp [i.1.2, i.2.2, h i]
      · intro h i
        have hi := h (i.1.1, i.2.1) ⟨i, rfl⟩
        simpa [i.1.2, i.2.2] using hi
    have hmu : μ (E b) = ∏ ij ∈ S, μ (C ij ⁻¹' t ij) := by
      rw [hE_eq]
      exact hindep.measure_inter_preimage_eq_mul S (fun ij _ => by
        dsimp only [t]
        split_ifs
        · exact MeasurableSet.singleton _
        · exact MeasurableSet.univ)
    rw [hmu, Finset.prod_image (fun i _ j _ hij => hemb_inj hij)]
    have hfactor : ∀ i : I,
        μ (C (emb i) ⁻¹' t (emb i)) = ENNReal.ofReal (if b i then p else 1 - p) := by
      intro i
      have hpre : C (emb i) ⁻¹' t (emb i) = {ω | C (emb i) ω = b i} := by
        have hi : (emb i).1 < n + 1 ∧ (emb i).2 < n + 1 := ⟨i.1.2, i.2.2⟩
        ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, t, dif_pos hi, Set.mem_singleton_iff]
        rfl
      rw [hpre, hprob_val]
    simp_rw [hfactor]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by split_ifs <;> linarith),
      ENNReal.toReal_ofReal (Finset.prod_nonneg (fun i _ => by split_ifs <;> linarith))]
  have hpointwise : ∀ ω : Ω,
      ((row (fun i => C i ω) n).sum : ℝ) =
        ∑ b : I → Bool, (E b).indicator
          (fun _ => ((row (fun ij => if h : ij.1 < n + 1 ∧ ij.2 < n + 1
            then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) n).sum : ℝ)) ω := by
    intro ω
    let b₀ : I → Bool := fun i => C (emb i) ω
    have hmem : ω ∈ E b₀ := by
      simp [E, b₀]
    have hnotmem : ∀ b : I → Bool, b ≠ b₀ → ω ∉ E b := by
      intro b hne hω
      apply hne
      funext i
      have hi := Set.mem_iInter.mp hω i
      exact hi.symm
    rw [Finset.sum_eq_single b₀]
    · rw [Set.indicator_of_mem hmem]
      congr 2
      exact row_congr _ _ n (fun r j hr hj => by
        simp [b₀, emb, Nat.lt_succ_of_le hr, Nat.lt_succ_of_le hj])
    · intro b _ hne
      rw [Set.indicator_of_notMem (hnotmem b hne)]
    · intro h; exact absurd (Finset.mem_univ b₀) h
  simp_rw [hpointwise]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [integral_indicator_const _ (hE_meas b), smul_eq_mul, Measure.real, hE_prob b]
  · intro b _
    exact (integrable_const _).indicator (hE_meas b)

lemma integral_mean_eq_fin_sum
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {C : ℕ × ℕ → Ω → Bool}
    (hmeas : ∀ i, Measurable (C i))
    (hindep : iIndepFun C μ)
    (hprob : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)
    (N : ℕ) :
    (∫ ω, mean (fun i => C i ω) N ∂μ) =
      (∑ n ∈ Finset.range N,
        ∑ b : Fin (n + 1) × Fin (n + 1) → Bool,
          (∏ i : Fin (n + 1) × Fin (n + 1), if b i then p else 1 - p) *
            ((row (fun ij => if h : ij.1 < n + 1 ∧ ij.2 < n + 1
              then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) n).sum : ℝ)) /
        ((N : ℝ) * (N + 1) / 2) := by
  simp only [mean]
  rw [integral_div]
  congr 1
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun n _ => integral_row_sum_eq_fin_sum hp0 hp1 hmeas hindep hprob n)
  · intro n _
    let I := Fin (n + 1) × Fin (n + 1)
    let emb : I → ℕ × ℕ := fun i => (i.1.1, i.2.1)
    let E : (I → Bool) → Set Ω := fun b => ⋂ i : I, {ω | C (emb i) ω = b i}
    have hE_meas : ∀ b : I → Bool, MeasurableSet (E b) := fun b =>
      MeasurableSet.iInter (fun i => (hmeas (emb i)) (MeasurableSet.singleton (b i)))
    have hpt : (fun ω => ((row (fun i => C i ω) n).sum : ℝ)) =
        fun ω => ∑ b : I → Bool, (E b).indicator
          (fun _ => ((row (fun ij => if h : ij.1 < n + 1 ∧ ij.2 < n + 1
            then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) n).sum : ℝ)) ω := by
      funext ω
      let b₀ : I → Bool := fun i => C (emb i) ω
      have hmem : ω ∈ E b₀ := by simp [E, b₀]
      have hnotmem : ∀ b : I → Bool, b ≠ b₀ → ω ∉ E b := by
        intro b hne hω
        apply hne; funext i; exact (Set.mem_iInter.mp hω i).symm
      rw [Finset.sum_eq_single b₀]
      · rw [Set.indicator_of_mem hmem]
        congr 2
        exact row_congr _ _ n (fun r j hr hj => by
          simp [b₀, emb, Nat.lt_succ_of_le hr, Nat.lt_succ_of_le hj])
      · intro b _ hne; rw [Set.indicator_of_notMem (hnotmem b hne)]
      · intro h; exact absurd (Finset.mem_univ b₀) h
    rw [hpt]
    exact integrable_finsetSum _ (fun b _ => (integrable_const _).indicator (hE_meas b))

lemma sum_range_nat_add_one (N : ℕ) :
    (∑ n ∈ Finset.range N, ((n : ℝ) + 1)) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma tendsto_weighted_cesaro {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n)
    (hf : Tendsto (fun n : ℕ => f n / ((n : ℝ) + 1)) atTop atTop) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, f n) / ((N : ℝ) * (N + 1) / 2))
      atTop atTop := by
  rw [tendsto_atTop_atTop] at hf ⊢
  intro M
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hM_le : M ≤ M' := le_max_left M 1
  obtain ⟨N₀, hN₀⟩ := hf (2 * M')
  refine ⟨2 * N₀ + 2, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) * ((N : ℝ) + 1) / 2 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    nlinarith
  have hsplit :
      (∑ n ∈ Finset.range N, f n) =
        (∑ n ∈ Finset.range N₀, f n) + ∑ n ∈ Finset.Ico N₀ N, f n :=
    (Finset.sum_range_add_sum_Ico f (by omega : N₀ ≤ N)).symm
  have hpre_nn : 0 ≤ ∑ n ∈ Finset.range N₀, f n :=
    Finset.sum_nonneg (fun n _ => hf_nn n)
  have htail :
      (∑ n ∈ Finset.Ico N₀ N, 2 * M' * ((n : ℝ) + 1)) ≤ ∑ n ∈ Finset.Ico N₀ N, f n := by
    refine Finset.sum_le_sum (fun n hn => ?_)
    have hn_ge : N₀ ≤ n := (Finset.mem_Ico.mp hn).1
    have hdiv := hN₀ n hn_ge
    have hden_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact (le_div_iff₀ hden_pos).mp hdiv
  have hIco_val :
      (∑ n ∈ Finset.Ico N₀ N, ((n : ℝ) + 1)) =
        (N : ℝ) * ((N : ℝ) + 1) / 2 - (N₀ : ℝ) * ((N₀ : ℝ) + 1) / 2 := by
    have h1 := Finset.sum_range_add_sum_Ico (fun n : ℕ => (n : ℝ) + 1) (by omega : N₀ ≤ N)
    rw [sum_range_nat_add_one N, sum_range_nat_add_one N₀] at h1
    linarith
  have hhalf : (N₀ : ℝ) * ((N₀ : ℝ) + 1) / 2 ≤ ((N : ℝ) * ((N : ℝ) + 1) / 2) / 2 := by
    have hN_ge : (2 : ℝ) * (N₀ : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hN
    have hN₀_nn : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg N₀
    nlinarith
  have hnum : M' * ((N : ℝ) * ((N : ℝ) + 1) / 2) ≤ ∑ n ∈ Finset.range N, f n := by
    rw [hsplit]
    rw [← Finset.mul_sum, hIco_val] at htail
    nlinarith
  have hdiv : M' ≤ (∑ n ∈ Finset.range N, f n) / ((N : ℝ) * ((N : ℝ) + 1) / 2) :=
    (le_div_iff₀ hN_pos).mpr hnum
  exact le_trans hM_le hdiv

lemma tendsto_div_of_exp_lb {f : ℕ → ℝ} {c lam : ℝ} (hc : 0 < c) (hlam : 1 < lam)
    (hlb : ∀ n : ℕ, c * lam ^ n ≤ f n) :
    Tendsto (fun n : ℕ => f n / ((n : ℝ) + 1)) atTop atTop := by
  let δ : ℝ := lam - 1
  have hδ_pos : 0 < δ := sub_pos.mpr hlam
  have hquad : ∀ n : ℕ, (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2 ≤ lam ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hlam_eq : lam = 1 + δ := by simp [δ]
      have hlin : 1 + (n : ℝ) * δ ≤ lam ^ n := by
        rw [hlam_eq]
        exact one_add_mul_le_pow (by linarith) n
      have hpow : lam ^ (n + 1) = (1 + δ) * lam ^ n := by
        rw [pow_succ', hlam_eq]
      rw [hpow]
      push_cast
      nlinarith
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 4 (4 * max M 1 / (c * δ ^ 2) + 4))
  refine ⟨N₀, fun n hn => ?_⟩
  have hn_ge4 : (4 : ℝ) ≤ n := by
    have : (4 : ℝ) < N₀ := lt_of_le_of_lt (le_max_left _ _) hN₀
    have : (N₀ : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hn_pos]
  have h1 : ((n : ℝ) + 1) * ((n : ℝ) / 4) ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by nlinarith
  have h2 : c * (((n : ℝ) + 1) * ((n : ℝ) / 4) * δ ^ 2) ≤ c * lam ^ n := by
    have h1' : ((n : ℝ) + 1) * ((n : ℝ) / 4) * δ ^ 2 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg δ)
    exact mul_le_mul_of_nonneg_left (le_trans h1' (hquad n)) hc.le
  have h3 : 4 * max M 1 / (c * δ ^ 2) < n := by
    have : 4 * max M 1 / (c * δ ^ 2) + 4 < N₀ := lt_of_le_of_lt (le_max_right _ _) hN₀
    have : (N₀ : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hcd_pos : 0 < c * δ ^ 2 := mul_pos hc (sq_pos_of_pos hδ_pos)
  have h4 : 4 * max M 1 < (n : ℝ) * (c * δ ^ 2) := (div_lt_iff₀ hcd_pos).mp h3
  have h5 : M * ((n : ℝ) + 1) ≤ c * (((n : ℝ) + 1) * ((n : ℝ) / 4) * δ ^ 2) := by
    have hM_le : M ≤ max M 1 := le_max_left M 1
    nlinarith
  exact le_trans h5 (le_trans h2 (hlb n))

-- ============================================================================
-- Part E: Main reduction theorem
-- ============================================================================

theorem main : H1 → H2 → type_of% @OMA.S_mo_479618.main := by
  intro hH1 hH2 Ω _ μ _ p C hp0 hp1 hmeas hindep hprob
  let E_S : ℕ → ℝ := fun n =>
    ∑ b : Fin (n + 1) × Fin (n + 1) → Bool,
      (∏ i : Fin (n + 1) × Fin (n + 1), if b i then p else 1 - p) *
        ((row (fun ij => if h : ij.1 < n + 1 ∧ ij.2 < n + 1
          then b (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else false) n).sum : ℝ)
  have hEq : (fun N : ℕ => ∫ ω, mean (fun i => C i ω) N ∂μ) =
      fun N : ℕ => (∑ n ∈ Finset.range N, E_S n) / ((N : ℝ) * (N + 1) / 2) := by
    funext N
    exact integral_mean_eq_fin_sum hp0.le hp1 hmeas hindep hprob N
  rw [hEq]
  have hES_nn : ∀ n : ℕ, 0 ≤ E_S n := by
    intro n
    refine Finset.sum_nonneg (fun b _ => ?_)
    have hw : 0 ≤ ∏ i : Fin (n + 1) × Fin (n + 1), if b i then p else 1 - p := by
      refine Finset.prod_nonneg (fun i _ => ?_)
      split_ifs <;> linarith
    exact mul_nonneg hw (Nat.cast_nonneg _)
  refine tendsto_weighted_cesaro hES_nn ?_
  by_cases hp_small : p < (29 : ℝ) / 125
  · exact hH2 p hp0 hp_small
  · push Not at hp_small
    by_cases hp_mid : p ≤ 1 - 1 / Real.sqrt 2
    · obtain ⟨c, hc, lam, hlam, hlb⟩ := hH1 p hp_small hp_mid
      exact tendsto_div_of_exp_lb hc hlam hlb
    · push Not at hp_mid
      obtain ⟨lam, hlam, hlb⟩ := jvvk_exp_lb hp_mid hp1
      exact tendsto_div_of_exp_lb zero_lt_one hlam (fun n => by rw [one_mul]; exact hlb n)

end OMA.R_mo_479618_R1
