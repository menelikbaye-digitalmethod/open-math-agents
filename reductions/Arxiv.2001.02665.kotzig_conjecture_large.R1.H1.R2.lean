import OMAReductions.R_Arxiv_2001_02665_kotzig_conjecture_large_R1
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Reduction of MPS Case A (Montgomery–Pokrovskiy–Sudakov, arXiv:2001.02665)

Unconditionally proved in this reduction file (zero sorry, zero extra defs):
1. Leaf-matching anchor extraction and trimming to size `s = n / L(n)^6`, yielding a core
   subtree `T' = T \ S_0` on `n + 1 - s` vertices with `n - s` edges and anchor set `U` of size `s`.
2. MPS core-size preservation bound (arXiv:2001.02665, Section 2): pruning leaves adjacent to
   vertices with at least `L(n)^4` leaf-neighbours from `T'` still leaves more than `n / 200`
   vertices.
3. Polynomial hierarchy instantiation for `L(n) = 2 ^ ⌊√(log₂ n)⌋` (Section 3).
4. Product-space independent `1/2`-thinning of `V_0` into disjoint `(μ/2)`-random `V_1, V_2`
   and of `C_0` into `(μ/2)`-random `C_0'`, preserving independence of `V_1` and `C_0'`.
5. MPS Lemma 3.14 via an elementary finite binomial Chernoff lower tail: `(W, V_0)` being
   `(ξ n)`-replete implies `(W, V_2)` is `(ξ n / 8)`-replete with high probability.
6. Finite union bound and rainbow gluing: combining the core near-embedding (`H1`, MPS Theorem 2.5)
   with the Case A finishing lemma (`H2`, MPS Lemma 2.6) yields a rainbow embedding of `T` in the
   ND-coloured `K_{2n+1}`.
-/

namespace OMA.R_Arxiv_2001_02665_kotzig_conjecture_large_R1_H1_R2

open SimpleGraph Finset

/-- MPS Theorem 2.5 (Section 6, Randomised Tree Embeddings) specialized to trees:
under the polynomial hierarchy `1/n ≪ ξ ≪ μ ≪ η ≪ ε ≪ 1` and `ξ ≪ 1/k ≪ 1/log n`,
every `(n + 1 - s)`-vertex tree `T'` with `s = ε n`, subset `U` of size `s`, and `k`-pruned
core of size `p n` admits a finite probability space carrying a randomised rainbow embedding `g₀`
of `T'` in the ND-coloured `K_{2n+1}` together with disjoint leftover reservoirs `V, V₀` and
`C, C₀` such that `(U.image g₀, V₀)` is `(ξ n)`-replete with probability at least `3/4`,
`(V₀, C₀)` are independent `μ`-random, `V` is `(p + ε)/6`-random, and `C` is `(1 - η)ε`-random. -/
def H1 : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∀ (n s k : ℕ) (p ε η μ ξ : ℝ),
    0 < ξ → 0 < μ → 0 < η → 0 < ε → 0 < p → p ≤ 1 →
    0 < s → s < n → 0 < k → 2 ≤ n → (s : ℝ) = ε * n →
    (1 : ℝ) / n ≤ ξ ^ K / K → ξ ≤ μ ^ K / K → μ ≤ η ^ K / K →
    η ≤ ε ^ K / K → ε ≤ (1 : ℝ) / K →
    ξ ≤ ((1 : ℝ) / k) ^ K / K → (1 : ℝ) / k ≤ (1 / Real.log n) ^ K / K →
    ∀ (T' : SimpleGraph (Fin (n + 1 - s))) [DecidableRel T'.Adj]
      (U : Finset (Fin (n + 1 - s))), T'.IsTree → U.card = s →
      ((univ.filter fun w : Fin (n + 1 - s) => ¬ (T'.degree w = 1 ∧ ∃ v, T'.Adj v w ∧
        k ≤ (univ.filter fun u => T'.Adj v u ∧ T'.degree u = 1).card)).card : ℝ) = p * n →
      let F := Fin (2 * n + 1)
      let I := Icc 1 n
      let col (x y : F) := min (x - y).val (y - x).val
      let q := (p + ε) / 6
      let r := (1 - η) * ε
      ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (g₀ : Ω → Fin (n + 1 - s) → F)
        (V V₀ : Ω → Finset F) (C C₀ : Ω → Finset ℕ),
        (∀ ω, 0 ≤ w ω) ∧ (∑ ω, w ω = 1) ∧
        (∀ ω, Disjoint (V ω) (V₀ ω) ∧ Disjoint (V ω ∪ V₀ ω) (univ.image (g₀ ω)) ∧
          C ω ⊆ I ∧ C₀ ω ⊆ I ∧ Disjoint (C ω) (C₀ ω) ∧
          ∀ u v, T'.Adj u v → col (g₀ ω u) (g₀ ω v) ∉ C ω ∪ C₀ ω) ∧
        (∃ E : Finset Ω, (3 / 4 : ℝ) ≤ ∑ ω ∈ E, w ω ∧ ∀ ω ∈ E,
          Function.Injective (g₀ ω) ∧
          (∀ u₁ v₁ u₂ v₂, T'.Adj u₁ v₁ → T'.Adj u₂ v₂ →
            col (g₀ ω u₁) (g₀ ω v₁) = col (g₀ ω u₂) (g₀ ω v₂) → s(u₁, v₁) = s(u₂, v₂)) ∧
          ∀ c ∈ I, ξ * n ≤ (((U.image (g₀ ω) ×ˢ V₀ ω).filter
            fun a => col a.1 a.2 = c).card : ℝ)) ∧
        (∀ A : Finset F, ∑ ω with V ω = A, w ω = q ^ A.card * (1 - q) ^ (2 * n + 1 - A.card)) ∧
        (∀ B ⊆ I, ∑ ω with C ω = B, w ω = r ^ B.card * (1 - r) ^ (n - B.card)) ∧
        (∀ (A : Finset F) (B : Finset ℕ), B ⊆ I →
          ∑ ω with V₀ ω = A ∧ C₀ ω = B, w ω =
            (μ ^ A.card * (1 - μ) ^ (2 * n + 1 - A.card)) *
            (μ ^ B.card * (1 - μ) ^ (n - B.card)))

/-- MPS Lemma 2.6 (Section 4, Finishing Lemma for Case A) in the ND-coloured `K_{2n+1}`:
under `1/n ≪ ξ ≪ μ ≪ η ≪ ε ≪ p ≤ 1`, for any finite probability space carrying disjoint
`p`-random `V` and `μ`-random `V₀` in `Fin (2*n+1)` and disjoint `(1 - η)ε`-random `C` and
`μ`-random `C₀` in `Icc 1 n` with `V₀` and `C₀` independent, with probability at least `3/4`
every disjoint `(ξ n)`-replete pair `(X, Z)` outside `V ∪ V₀` of size `|X| = ε n` and every
colour set `D ⊇ C ∪ C₀` of size `ε n` admit a perfect `D`-rainbow matching from `X` into
`V ∪ V₀ ∪ Z`. -/
def H2 : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∀ (n s : ℕ) (p ε η μ ξ : ℝ),
    0 < ξ → 0 < μ → 0 < η → 0 < ε → 0 < p → p ≤ 1 → 0 < n → (s : ℝ) = ε * n →
    (1 : ℝ) / n ≤ ξ ^ K / K → ξ ≤ μ ^ K / K → μ ≤ η ^ K / K →
    η ≤ ε ^ K / K → ε ≤ p ^ K / K →
    let F := Fin (2 * n + 1)
    let I := Icc 1 n
    let col (x y : F) := min (x - y).val (y - x).val
    let r := (1 - η) * ε
    ∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (V V₀ : Ω → Finset F) (C C₀ : Ω → Finset ℕ),
      (∀ ω, 0 ≤ w ω) → (∑ ω, w ω = 1) →
      (∀ ω, Disjoint (V ω) (V₀ ω) ∧ C ω ⊆ I ∧ C₀ ω ⊆ I ∧ Disjoint (C ω) (C₀ ω)) →
      (∀ A : Finset F, ∑ ω with V ω = A, w ω = p ^ A.card * (1 - p) ^ (2 * n + 1 - A.card)) →
      (∀ B ⊆ I, ∑ ω with C ω = B, w ω = r ^ B.card * (1 - r) ^ (n - B.card)) →
      (∀ (A : Finset F) (B : Finset ℕ), B ⊆ I →
        ∑ ω with V₀ ω = A ∧ C₀ ω = B, w ω =
          (μ ^ A.card * (1 - μ) ^ (2 * n + 1 - A.card)) *
          (μ ^ B.card * (1 - μ) ^ (n - B.card))) →
      ∃ E : Finset Ω, (3 / 4 : ℝ) ≤ ∑ ω ∈ E, w ω ∧ ∀ ω ∈ E,
        ∀ (X Z : Finset F) (D : Finset ℕ),
          Disjoint X Z → Disjoint (X ∪ Z) (V ω ∪ V₀ ω) → X.card = s →
          (∀ c ∈ I, ξ * n ≤ (((X ×ˢ Z).filter fun a => col a.1 a.2 = c).card : ℝ)) →
          D ⊆ I → D.card = s → C ω ∪ C₀ ω ⊆ D →
          ∃ m : F → F, (∀ x ∈ X, m x ∈ V ω ∪ V₀ ω ∪ Z) ∧ Set.InjOn m X ∧
            (∀ x ∈ X, col x (m x) ∈ D) ∧ Set.InjOn (fun x => col x (m x)) X

section Helpers

-- ============================================================================
-- SECTION 1: Near-Distance Colouring & 2-Factorization Properties
-- ============================================================================

private lemma nd_sub_val_add_symm {n : ℕ} {x y : Fin (2 * n + 1)} (hne : x ≠ y) :
    (x - y).val + (y - x).val = 2 * n + 1 := by
  have h1 : x - y ≠ 0 := sub_ne_zero.mpr hne
  have h2 : y - x ≠ 0 := sub_ne_zero.mpr hne.symm
  have h1' : 0 < (x - y).val := Nat.pos_of_ne_zero (fun h => h1 (Fin.ext h))
  have h2' : 0 < (y - x).val := Nat.pos_of_ne_zero (fun h => h2 (Fin.ext h))
  have hsum : (x - y) + (y - x) = 0 := by abel
  have hval := congrArg Fin.val hsum
  simp only [Fin.val_add, Fin.val_zero] at hval
  have hlt1 := (x - y).isLt
  have hlt2 := (y - x).isLt
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hval
  have hk1 : k = 1 := by nlinarith
  rw [hk1, mul_one] at hk
  exact hk

private lemma nd_col_mem_Icc {n : ℕ} {x y : Fin (2 * n + 1)} (hne : x ≠ y) :
    min (x - y).val (y - x).val ∈ Icc 1 n := by
  have hsum := nd_sub_val_add_symm hne
  have h1 : 0 < (x - y).val := Nat.pos_of_ne_zero (fun h => sub_ne_zero.mpr hne (Fin.ext h))
  have h2 : 0 < (y - x).val := Nat.pos_of_ne_zero (fun h => sub_ne_zero.mpr hne.symm (Fin.ext h))
  simp only [mem_Icc]
  omega

private lemma nd_col_eq_of_diff {n : ℕ} {x₁ y₁ x₂ y₂ : Fin (2 * n + 1)}
    (hd : x₁ - y₁ = x₂ - y₂ ∨ x₁ - y₁ = y₂ - x₂) :
    min (x₁ - y₁).val (y₁ - x₁).val = min (x₂ - y₂).val (y₂ - x₂).val := by
  rcases hd with h | h
  · have h' : y₁ - x₁ = y₂ - x₂ := by
      calc y₁ - x₁ = -(x₁ - y₁) := by abel
        _ = -(x₂ - y₂) := by rw [h]
        _ = y₂ - x₂ := by abel
    rw [h, h']
  · have h' : y₁ - x₁ = x₂ - y₂ := by
      calc y₁ - x₁ = -(x₁ - y₁) := by abel
        _ = -(y₂ - x₂) := by rw [h]
        _ = x₂ - y₂ := by abel
    rw [h, h', min_comm]

private lemma nd_col_degree_le_two {n : ℕ} (v : Fin (2 * n + 1)) (c : ℕ) (hc : c ∈ Icc 1 n) :
    (univ.filter fun u : Fin (2 * n + 1) => min (u - v).val (v - u).val = c).card ≤ 2 := by
  have hclt : c < 2 * n + 1 := by simp only [mem_Icc] at hc; omega
  let c' : Fin (2 * n + 1) := ⟨c, hclt⟩
  have hsub : (univ.filter fun u : Fin (2 * n + 1) => min (u - v).val (v - u).val = c) ⊆
      ({v + c', v - c'} : Finset (Fin (2 * n + 1))) := by
    intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    simp only [mem_insert, mem_singleton]
    rcases min_cases (u - v).val (v - u).val with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · left
      have h1 : u - v = c' := Fin.ext (hmin.symm.trans hu)
      calc u = v + (u - v) := by abel
        _ = v + c' := by rw [h1]
    · right
      have h1 : v - u = c' := Fin.ext (hmin.symm.trans hu)
      calc u = v - (v - u) := by abel
        _ = v - c' := by rw [h1]
  calc (univ.filter fun u : Fin (2 * n + 1) => min (u - v).val (v - u).val = c).card
      ≤ ({v + c', v - c'} : Finset (Fin (2 * n + 1))).card := card_le_card hsub
    _ ≤ 2 := card_le_two

private lemma replete_support_card {n : ℕ} (W V₀ : Finset (Fin (2 * n + 1)))
    (c : ℕ) (hc : c ∈ Icc 1 n) :
    ((W ×ˢ V₀).filter fun a => min (a.1 - a.2).val (a.2 - a.1).val = c).card ≤
      2 * (V₀.filter fun v => ∃ u ∈ W, min (u - v).val (v - u).val = c).card := by
  let A := V₀.filter fun v => ∃ u ∈ W, min (u - v).val (v - u).val = c
  have hsub : ((W ×ˢ V₀).filter fun a => min (a.1 - a.2).val (a.2 - a.1).val = c) ⊆
      A.biUnion fun v => (univ.filter fun u : Fin (2 * n + 1) =>
        min (u - v).val (v - u).val = c).image fun u => (u, v) := by
    intro ⟨u, v⟩ h
    simp only [mem_filter, mem_product] at h
    rw [mem_biUnion]
    refine ⟨v, ?_, ?_⟩
    · exact mem_filter.mpr ⟨h.1.2, u, h.1.1, h.2⟩
    · rw [mem_image]
      exact ⟨u, mem_filter.mpr ⟨mem_univ u, h.2⟩, rfl⟩
  calc ((W ×ˢ V₀).filter fun a => min (a.1 - a.2).val (a.2 - a.1).val = c).card
      ≤ (A.biUnion fun v => (univ.filter fun u : Fin (2 * n + 1) =>
          min (u - v).val (v - u).val = c).image fun u => (u, v)).card := card_le_card hsub
    _ ≤ ∑ v ∈ A, ((univ.filter fun u : Fin (2 * n + 1) =>
          min (u - v).val (v - u).val = c).image fun u => (u, v)).card := card_biUnion_le
    _ ≤ ∑ _v ∈ A, 2 := sum_le_sum fun v _ =>
        card_image_le.trans (nd_col_degree_le_two v c hc)
    _ = 2 * A.card := by simp [mul_comm]

-- ============================================================================
-- SECTION 2: Elementary Binomial Sums & Finite Chernoff Lower Tail (MPS Lemma 3.14)
-- ============================================================================

private lemma powerset_sum_pow {α : Type*} [DecidableEq α] (A : Finset α) (x y : ℝ) :
    ∑ S ∈ A.powerset, x ^ S.card * y ^ (A.card - S.card) = (x + y) ^ A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [powerset_insert, sum_union]
    · rw [card_insert_of_notMem ha]
      have h1 : ∑ S ∈ s.powerset, x ^ S.card * y ^ (s.card + 1 - S.card) =
          y * ∑ S ∈ s.powerset, x ^ S.card * y ^ (s.card - S.card) := by
        rw [mul_sum]
        refine sum_congr rfl fun S hS => ?_
        have hle : S.card ≤ s.card := card_le_card (mem_powerset.mp hS)
        have hexp : s.card + 1 - S.card = (s.card - S.card) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      have h2 : ∑ S ∈ s.powerset.image (insert a), x ^ S.card * y ^ (s.card + 1 - S.card) =
          x * ∑ S ∈ s.powerset, x ^ S.card * y ^ (s.card - S.card) := by
        rw [sum_image]
        · rw [mul_sum]
          refine sum_congr rfl fun S hS => ?_
          have hna : a ∉ S := fun h => ha (mem_powerset.mp hS h)
          rw [card_insert_of_notMem hna]
          have hexp : s.card + 1 - (S.card + 1) = s.card - S.card := by omega
          rw [hexp, pow_succ]
          ring
        · intro S₁ hS₁ S₂ hS₂ heq
          have hna1 : a ∉ S₁ := fun h => ha (mem_powerset.mp hS₁ h)
          have hna2 : a ∉ S₂ := fun h => ha (mem_powerset.mp hS₂ h)
          have := congrArg (fun t => t.erase a) heq
          simpa [erase_insert hna1, erase_insert hna2] using this
      rw [h1, h2, ih, pow_succ]
      ring
    · rw [Finset.disjoint_left]
      intro S hS hSi
      obtain ⟨T, _, rfl⟩ := mem_image.mp hSi
      exact ha (mem_powerset.mp hS (mem_insert_self a T))

private lemma powerset_lower_tail_pow4 {α : Type*} [DecidableEq α] (A : Finset α) :
    (((A.powerset.filter fun S => S.card ≤ A.card / 4).card : ℝ) / (2 : ℝ) ^ A.card) ^ 4 ≤
      (16 / 27 : ℝ) ^ A.card := by
  let F := A.powerset.filter fun S => S.card ≤ A.card / 4
  have hsum : ∑ S ∈ A.powerset, (1 / 3 : ℝ) ^ S.card = (4 / 3 : ℝ) ^ A.card := by
    have h := powerset_sum_pow A (1 / 3 : ℝ) 1
    simpa [one_pow, mul_one] using h.trans (by norm_num)
  have hle_sum : (F.card : ℝ) * (1 / 3 : ℝ) ^ (A.card / 4) ≤ (4 / 3 : ℝ) ^ A.card := by
    calc (F.card : ℝ) * (1 / 3 : ℝ) ^ (A.card / 4)
        = ∑ _S ∈ F, (1 / 3 : ℝ) ^ (A.card / 4) := by simp
      _ ≤ ∑ S ∈ F, (1 / 3 : ℝ) ^ S.card :=
          sum_le_sum fun S hS => pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp hS).2
      _ ≤ ∑ S ∈ A.powerset, (1 / 3 : ℝ) ^ S.card :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = (4 / 3 : ℝ) ^ A.card := hsum
  have hdiv : (F.card : ℝ) / (2 : ℝ) ^ A.card ≤
      (2 : ℝ) ^ A.card / (3 : ℝ) ^ (A.card - A.card / 4) := by
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ (A.card / 4) := by positivity
    have h3mpos : (0 : ℝ) < (3 : ℝ) ^ (A.card - A.card / 4) := by positivity
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ A.card := by positivity
    have h3mul : (3 : ℝ) ^ (A.card / 4) * (3 : ℝ) ^ (A.card - A.card / 4) = (3 : ℝ) ^ A.card := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self A.card 4)]
    have h4pow : (4 / 3 : ℝ) ^ A.card = (2 : ℝ) ^ A.card * (2 : ℝ) ^ A.card / (3 : ℝ) ^ A.card := by
      rw [div_pow, ← mul_pow]; norm_num
    rw [div_le_div_iff₀ h2pos h3mpos]
    have h1 : (F.card : ℝ) * ((3 : ℝ) ^ A.card) ≤
        ((2 : ℝ) ^ A.card * (2 : ℝ) ^ A.card) * (3 : ℝ) ^ (A.card / 4) := by
      rw [one_div, inv_pow, h4pow] at hle_sum
      have h3apos : (0 : ℝ) < (3 : ℝ) ^ A.card := by positivity
      exact (div_le_div_iff₀ h3pos h3apos).mp (by simpa [div_eq_mul_inv] using hle_sum)
    nlinarith [h3mul, h3pos]
  have hnonneg : 0 ≤ (F.card : ℝ) / (2 : ℝ) ^ A.card := by positivity
  calc ((F.card : ℝ) / (2 : ℝ) ^ A.card) ^ 4
      ≤ ((2 : ℝ) ^ A.card / (3 : ℝ) ^ (A.card - A.card / 4)) ^ 4 :=
        pow_le_pow_left₀ hnonneg hdiv 4
    _ = (16 : ℝ) ^ A.card / (3 : ℝ) ^ (4 * (A.card - A.card / 4)) := by
        rw [div_pow, ← pow_mul, ← pow_mul, mul_comm A.card 4, pow_mul, mul_comm (A.card - A.card / 4) 4]
        norm_num
    _ ≤ (16 : ℝ) ^ A.card / (3 : ℝ) ^ (3 * A.card) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ = (16 / 27 : ℝ) ^ A.card := by
        rw [div_pow, pow_mul]
        norm_num

private lemma bool_restrict_card {α : Type*} [Fintype α] [DecidableEq α]
    (A S : Finset α) (hSA : S ⊆ A) (v : Bool) :
    (univ.filter fun b : α → Bool => A.filter (fun x => b x = v) = S).card =
      2 ^ (Fintype.card α - A.card) := by
  let T := univ.filter fun b : α → Bool => A.filter (fun x => b x = v) = S
  let fwd : {b : α → Bool // b ∈ T} → ({x : α // x ∉ A} → Bool) :=
    fun b x => b.val x.val
  let bwd : ({x : α // x ∉ A} → Bool) → {b : α → Bool // b ∈ T} :=
    fun f => ⟨fun x => if hx : x ∈ A then (if x ∈ S then v else !v) else f ⟨x, hx⟩, by
      simp only [T, mem_filter, mem_univ, true_and]
      ext x
      simp only [mem_filter]
      by_cases hx : x ∈ A
      · simp only [hx, ↓reduceDIte, true_and]
        by_cases hxs : x ∈ S
        · simp [hxs]
        · cases v <;> simp [hxs]
      · exact ⟨fun h => (hx h.1).elim, fun h => (hx (hSA h)).elim⟩⟩
  have hbij : Fintype.card {b : α → Bool // b ∈ T} = Fintype.card ({x : α // x ∉ A} → Bool) := by
    refine Fintype.card_congr ⟨fwd, bwd, ?_, ?_⟩
    · intro ⟨b, hb⟩
      apply Subtype.ext
      funext x
      simp only [fwd, bwd]
      by_cases hx : x ∈ A
      · simp only [hx, ↓reduceDIte]
        have hEq : A.filter (fun y => b y = v) = S := (mem_filter.mp hb).2
        by_cases hxs : x ∈ S
        · rw [if_pos hxs]
          have := (mem_filter.mp (hEq.symm ▸ hxs)).2
          exact this.symm
        · rw [if_neg hxs]
          have hne : b x ≠ v := fun h => hxs (hEq ▸ mem_filter.mpr ⟨hx, h⟩)
          cases hv : v <;> cases hbx : b x <;> simp_all
      · simp [hx]
    · intro f
      funext ⟨x, hx⟩
      simp [fwd, bwd, hx]
  have h1 : Fintype.card {b : α → Bool // b ∈ T} = T.card := Fintype.card_coe T
  have h2 : Fintype.card ({x : α // x ∉ A} → Bool) = 2 ^ (Fintype.card α - A.card) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_coe]
  exact h1.symm.trans (hbij.trans h2)

private lemma bool_filter_prob_eq {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (P : Finset α → Prop) [DecidablePred P] :
    ((univ.filter fun b : α → Bool => P (A.filter fun x => b x = false)).card : ℝ) /
      (2 : ℝ) ^ Fintype.card α =
      ((A.powerset.filter P).card : ℝ) / (2 : ℝ) ^ A.card := by
  have hcard : (univ.filter fun b : α → Bool => P (A.filter fun x => b x = false)).card =
      (A.powerset.filter P).card * 2 ^ (Fintype.card α - A.card) := by
    have hbi : (univ.filter fun b : α → Bool => P (A.filter fun x => b x = false)) =
        (A.powerset.filter P).biUnion fun S =>
          univ.filter fun b : α → Bool => A.filter (fun x => b x = false) = S := by
      ext b
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_powerset]
      constructor
      · intro h
        exact ⟨A.filter fun x => b x = false, ⟨filter_subset _ _, h⟩, rfl⟩
      · rintro ⟨S, ⟨_, hS⟩, rfl⟩
        exact hS
    rw [hbi, card_biUnion]
    · calc ∑ S ∈ A.powerset.filter P,
            (univ.filter fun b : α → Bool => A.filter (fun x => b x = false) = S).card
          = ∑ _S ∈ A.powerset.filter P, 2 ^ (Fintype.card α - A.card) :=
            sum_congr rfl fun S hS =>
              bool_restrict_card A S (mem_powerset.mp (mem_filter.mp hS).1) false
        _ = (A.powerset.filter P).card * 2 ^ (Fintype.card α - A.card) := by simp
    · intro S₁ _ S₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro b h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hle : A.card ≤ Fintype.card α := card_le_univ A
  have h2split : (2 : ℝ) ^ Fintype.card α = (2 : ℝ) ^ A.card * (2 : ℝ) ^ (Fintype.card α - A.card) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [h2split]
  have hpos : (2 : ℝ) ^ (Fintype.card α - A.card) ≠ 0 := by positivity
  rw [mul_div_mul_right _ _ hpos]

open Classical in
private lemma repletion_thinning_prob {n : ℕ} (hn : 0 < n)
    (W V₀ : Finset (Fin (2 * n + 1))) (r : ℝ) (hr : 0 ≤ r)
    (hrep : ∀ c ∈ Icc 1 n, r ≤ (((W ×ˢ V₀).filter fun a : Fin (2 * n + 1) × Fin (2 * n + 1) =>
      min (a.1 - a.2).val (a.2 - a.1).val = c).card : ℝ))
    (hbound : (n : ℝ) ^ 4 * (16 / 27 : ℝ) ^ (Nat.floor r / 2) ≤ (1 / 8 : ℝ) ^ 4) :
    (7 / 8 : ℝ) ≤ ((univ.filter fun b : Fin (2 * n + 1) → Bool =>
      ∀ c ∈ Icc 1 n, r / 8 ≤ (((W ×ˢ (V₀.filter fun v => b v = false)).filter
        fun a : Fin (2 * n + 1) × Fin (2 * n + 1) =>
        min (a.1 - a.2).val (a.2 - a.1).val = c).card : ℝ)).card : ℝ) /
      (2 : ℝ) ^ (2 * n + 1) := by
  let col (x y : Fin (2 * n + 1)) := min (x - y).val (y - x).val
  let goodB := univ.filter fun b : Fin (2 * n + 1) → Bool =>
    ∀ c ∈ Icc 1 n, r / 8 ≤ (((W ×ˢ (V₀.filter fun v => b v = false)).filter fun a =>
      col a.1 a.2 = c).card : ℝ)
  let badB := univ.filter fun b : Fin (2 * n + 1) → Bool =>
    ¬ ∀ c ∈ Icc 1 n, r / 8 ≤ (((W ×ˢ (V₀.filter fun v => b v = false)).filter fun a =>
      col a.1 a.2 = c).card : ℝ)
  have hpart : goodB.card + badB.card = 2 ^ (2 * n + 1) := by
    have hdisj : Disjoint goodB badB := by
      rw [Finset.disjoint_left]
      intro b h1 h2
      simp only [goodB, badB, mem_filter] at h1 h2
      exact h2.2 h1.2
    have hunion : goodB ∪ badB = univ := by
      ext b
      simp only [goodB, badB, mem_union, mem_filter, mem_univ, true_and, iff_true]
      exact Classical.em _
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hbad_le : (badB.card : ℝ) / (2 : ℝ) ^ (2 * n + 1) ≤ 1 / 8 := by
    have hsub : badB ⊆ (Icc 1 n).biUnion fun c =>
        univ.filter fun b : Fin (2 * n + 1) → Bool =>
          ((V₀.filter fun v => ∃ u ∈ W, col u v = c).filter fun v => b v = false).card ≤
            (V₀.filter fun v => ∃ u ∈ W, col u v = c).card / 4 := by
      intro b hb
      simp only [badB, mem_filter] at hb
      have hb' := hb.2
      push Not at hb'
      obtain ⟨c, hc, hlt⟩ := hb'
      rw [mem_biUnion]
      refine ⟨c, hc, mem_filter.mpr ⟨mem_univ b, ?_⟩⟩
      let Ac := V₀.filter fun v => ∃ u ∈ W, col u v = c
      by_contra hgt
      push Not at hgt
      have hge1 : (Ac.filter fun v => b v = false).card ≤
          ((W ×ˢ (V₀.filter fun v => b v = false)).filter fun a => col a.1 a.2 = c).card := by
        have hinj : (Ac.filter fun v => b v = false).card ≤
            (((W ×ˢ (V₀.filter fun v => b v = false)).filter fun a =>
              col a.1 a.2 = c).image Prod.snd).card := by
          refine card_le_card fun v hv => ?_
          have hv1 := mem_filter.mp hv
          have hv2 := mem_filter.mp hv1.1
          obtain ⟨u, huW, huvc⟩ := hv2.2
          rw [mem_image]
          exact ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr ⟨huW, mem_filter.mpr ⟨hv2.1, hv1.2⟩⟩, huvc⟩, rfl⟩
        exact hinj.trans card_image_le
      have hAc : r ≤ 2 * (Ac.card : ℝ) := by
        have h1 := hrep c hc
        have h2 : (((W ×ˢ V₀).filter fun a => col a.1 a.2 = c).card : ℝ) ≤ 2 * (Ac.card : ℝ) := by
          exact_mod_cast replete_support_card W V₀ c hc
        linarith
      have hgt' : Ac.card / 4 < (Ac.filter fun v => b v = false).card := hgt
      have hnat : Ac.card < 4 * (Ac.filter fun v => b v = false).card := by omega
      have hreal : (Ac.card : ℝ) < 4 * ((Ac.filter fun v => b v = false).card : ℝ) := by
        exact_mod_cast hnat
      have hge1r : ((Ac.filter fun v => b v = false).card : ℝ) ≤
          (((W ×ˢ (V₀.filter fun v => b v = false)).filter fun a => col a.1 a.2 = c).card : ℝ) := by
        exact_mod_cast hge1
      linarith
    have hcard_le : (badB.card : ℝ) ≤ ∑ c ∈ Icc 1 n,
        ((univ.filter fun b : Fin (2 * n + 1) → Bool =>
          ((V₀.filter fun v => ∃ u ∈ W, col u v = c).filter fun v => b v = false).card ≤
            (V₀.filter fun v => ∃ u ∈ W, col u v = c).card / 4).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * n + 1))]
    have hper : ∀ c ∈ Icc 1 n,
        ((univ.filter fun b : Fin (2 * n + 1) → Bool =>
          ((V₀.filter fun v => ∃ u ∈ W, col u v = c).filter fun v => b v = false).card ≤
            (V₀.filter fun v => ∃ u ∈ W, col u v = c).card / 4).card : ℝ) /
          (2 : ℝ) ^ (2 * n + 1) ≤ 1 / (8 * (n : ℝ)) := by
      intro c hc
      let Ac := V₀.filter fun v => ∃ u ∈ W, col u v = c
      have hAc_r : r ≤ 2 * (Ac.card : ℝ) := by
        have h1 := hrep c hc
        have h2 : (((W ×ˢ V₀).filter fun a => col a.1 a.2 = c).card : ℝ) ≤ 2 * (Ac.card : ℝ) := by
          exact_mod_cast replete_support_card W V₀ c hc
        linarith
      have hAc_nat : Nat.floor r / 2 ≤ Ac.card := by
        have hfl : (Nat.floor r : ℝ) ≤ 2 * (Ac.card : ℝ) := (Nat.floor_le hr).trans hAc_r
        have hfln : Nat.floor r ≤ 2 * Ac.card := by exact_mod_cast hfl
        omega
      have hprob_eq : ((univ.filter fun b : Fin (2 * n + 1) → Bool =>
          (Ac.filter fun v => b v = false).card ≤ Ac.card / 4).card : ℝ) /
          (2 : ℝ) ^ (2 * n + 1) =
          ((Ac.powerset.filter fun S => S.card ≤ Ac.card / 4).card : ℝ) / (2 : ℝ) ^ Ac.card := by
        simpa [Fintype.card_fin] using
          bool_filter_prob_eq Ac (fun S => S.card ≤ Ac.card / 4)
      have hpow4 : (((univ.filter fun b : Fin (2 * n + 1) → Bool =>
          (Ac.filter fun v => b v = false).card ≤ Ac.card / 4).card : ℝ) /
          (2 : ℝ) ^ (2 * n + 1)) ^ 4 ≤ (1 / (8 * (n : ℝ))) ^ 4 := by
        rw [hprob_eq]
        calc (((Ac.powerset.filter fun S => S.card ≤ Ac.card / 4).card : ℝ) / (2 : ℝ) ^ Ac.card) ^ 4
            ≤ (16 / 27 : ℝ) ^ Ac.card := powerset_lower_tail_pow4 Ac
          _ ≤ (16 / 27 : ℝ) ^ (Nat.floor r / 2) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hAc_nat
          _ ≤ (1 / (8 * (n : ℝ))) ^ 4 := by
              rw [show (1 / (8 * (n : ℝ))) ^ 4 = 1 / (8 * (n : ℝ)) ^ 4 by rw [div_pow, one_pow]]
              rw [le_div_iff₀ (by positivity)]
              have hmul : (16 / 27 : ℝ) ^ (Nat.floor r / 2) * (8 * (n : ℝ)) ^ 4 =
                  (8 : ℝ) ^ 4 * ((n : ℝ) ^ 4 * (16 / 27 : ℝ) ^ (Nat.floor r / 2)) := by ring
              rw [hmul]
              have h1 := mul_le_mul_of_nonneg_left hbound (by positivity : (0 : ℝ) ≤ (8 : ℝ) ^ 4)
              linarith [show (8 : ℝ) ^ 4 * (1 / 8 : ℝ) ^ 4 = 1 by norm_num]
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0)).mp hpow4
    calc (badB.card : ℝ)
        ≤ ∑ c ∈ Icc 1 n, ((univ.filter fun b : Fin (2 * n + 1) → Bool =>
            ((V₀.filter fun v => ∃ u ∈ W, col u v = c).filter fun v => b v = false).card ≤
              (V₀.filter fun v => ∃ u ∈ W, col u v = c).card / 4).card : ℝ) := hcard_le
      _ ≤ ∑ _c ∈ Icc 1 n, (1 / (8 * (n : ℝ))) * (2 : ℝ) ^ (2 * n + 1) := by
          refine sum_le_sum fun c hc => ?_
          exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * n + 1))).mp (hper c hc)
      _ = (1 / 8 : ℝ) * (2 : ℝ) ^ (2 * n + 1) := by
          rw [sum_const, Nat.card_Icc]
          have hcardI : n + 1 - 1 = n := by omega
          rw [hcardI, nsmul_eq_mul]
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hn0]
  have hpartr : (goodB.card : ℝ) + (badB.card : ℝ) = (2 : ℝ) ^ (2 * n + 1) := by
    exact_mod_cast hpart
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n + 1) := by positivity
  rw [le_div_iff₀ h2pos]
  rw [div_le_iff₀ h2pos] at hbad_le
  change (7 / 8 : ℝ) * (2 : ℝ) ^ (2 * n + 1) ≤ (goodB.card : ℝ)
  linarith

-- ============================================================================
-- SECTION 3: Independent 1/2-Thinning of Finite Product Probability Spaces
-- ============================================================================

private lemma thin_bernoulli_sum {α : Type*} [DecidableEq α]
    (U A : Finset α) (hAU : A ⊆ U) (μ : ℝ) :
    ∑ A₀ ∈ U.powerset.filter (fun T => A ⊆ T),
      (μ ^ A₀.card * (1 - μ) ^ (U.card - A₀.card)) * (1 / 2 : ℝ) ^ A₀.card =
      (μ / 2) ^ A.card * (1 - μ / 2) ^ (U.card - A.card) := by
  have hbij : U.powerset.filter (fun T => A ⊆ T) = (U \ A).powerset.image (fun R => A ∪ R) := by
    ext T
    simp only [mem_filter, mem_powerset, mem_image, subset_sdiff]
    constructor
    · rintro ⟨hTU, hAT⟩
      refine ⟨T \ A, ⟨sdiff_subset.trans hTU, disjoint_sdiff_self_left⟩, union_sdiff_of_subset hAT⟩
    · rintro ⟨R, ⟨hRU, hdisj⟩, rfl⟩
      exact ⟨union_subset hAU hRU, subset_union_left⟩
  rw [hbij, sum_image]
  · calc ∑ R ∈ (U \ A).powerset,
          (μ ^ (A ∪ R).card * (1 - μ) ^ (U.card - (A ∪ R).card)) * (1 / 2 : ℝ) ^ (A ∪ R).card
        = (μ / 2) ^ A.card * ∑ R ∈ (U \ A).powerset,
            (μ / 2) ^ R.card * (1 - μ) ^ ((U \ A).card - R.card) := by
          rw [mul_sum]
          refine sum_congr rfl fun R hR => ?_
          have hR' := subset_sdiff.mp (mem_powerset.mp hR)
          have hdisj : Disjoint A R := hR'.2.symm
          rw [card_union_of_disjoint hdisj, card_sdiff_of_subset hAU]
          have hexp : U.card - (A.card + R.card) = U.card - A.card - R.card := by omega
          rw [hexp, pow_add, pow_add]
          ring
      _ = (μ / 2) ^ A.card * (μ / 2 + (1 - μ)) ^ (U \ A).card := by
          rw [powerset_sum_pow]
      _ = (μ / 2) ^ A.card * (1 - μ / 2) ^ (U.card - A.card) := by
          rw [card_sdiff_of_subset hAU]
          ring_nf
  · intro R₁ hR₁ R₂ hR₂ heq
    have h1 := (subset_sdiff.mp (mem_powerset.mp hR₁)).2
    have h2 := (subset_sdiff.mp (mem_powerset.mp hR₂)).2
    have := congrArg (fun T => T \ A) heq
    simpa [union_sdiff_cancel_left h1.symm, union_sdiff_cancel_left h2.symm] using this

private lemma thin_joint_indep {n : ℕ} {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
    (V₀ : Ω → Finset (Fin (2 * n + 1))) (C₀ : Ω → Finset ℕ) (μ : ℝ)
    (hC₀sub : ∀ ω, C₀ ω ⊆ Icc 1 n)
    (hind : ∀ (A : Finset (Fin (2 * n + 1))) (B : Finset ℕ), B ⊆ Icc 1 n →
      ∑ ω with V₀ ω = A ∧ C₀ ω = B, w ω =
        (μ ^ A.card * (1 - μ) ^ (2 * n + 1 - A.card)) *
        (μ ^ B.card * (1 - μ) ^ (n - B.card)))
    (A : Finset (Fin (2 * n + 1))) (B : Finset ℕ) (hBI : B ⊆ Icc 1 n) :
    ∑ p : Ω × (Fin (2 * n + 1) → Bool) × ({c : ℕ // c ∈ Icc 1 n} → Bool) with
        (V₀ p.1).filter (fun v => p.2.1 v = true) = A ∧
        (C₀ p.1).filter (fun c => ∃ hc : c ∈ Icc 1 n, p.2.2 ⟨c, hc⟩ = true) = B,
        w p.1 / ((2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ n) =
      ((μ / 2) ^ A.card * (1 - μ / 2) ^ (2 * n + 1 - A.card)) *
      ((μ / 2) ^ B.card * (1 - μ / 2) ^ (n - B.card)) := by
  classical
  let I := Icc 1 n
  have hIcard : I.card = n := by simp [I]
  have hIsub_card : Fintype.card {c : ℕ // c ∈ I} = n := by
    rw [Fintype.card_coe, hIcard]
  -- Count valid (bV, bC) for each fixed ω
  have hinner : ∀ ω : Ω,
      ∑ q : (Fin (2 * n + 1) → Bool) × ({c : ℕ // c ∈ I} → Bool) with
          (V₀ ω).filter (fun v => q.1 v = true) = A ∧
          (C₀ ω).filter (fun c => ∃ hc : c ∈ I, q.2 ⟨c, hc⟩ = true) = B,
          w ω / ((2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ n) =
        if A ⊆ V₀ ω ∧ B ⊆ C₀ ω then
          w ω * (1 / 2 : ℝ) ^ (V₀ ω).card * (1 / 2 : ℝ) ^ (C₀ ω).card
        else 0 := by
    intro ω
    by_cases hsub : A ⊆ V₀ ω ∧ B ⊆ C₀ ω
    · rw [if_pos hsub]
      let FV := univ.filter fun bV : Fin (2 * n + 1) → Bool =>
        (V₀ ω).filter (fun v => bV v = true) = A
      let FC := univ.filter fun bC : ({c : ℕ // c ∈ I} → Bool) =>
        (C₀ ω).filter (fun c => ∃ hc : c ∈ I, bC ⟨c, hc⟩ = true) = B
      have hprod : (univ.filter fun q : (Fin (2 * n + 1) → Bool) × ({c : ℕ // c ∈ I} → Bool) =>
          (V₀ ω).filter (fun v => q.1 v = true) = A ∧
          (C₀ ω).filter (fun c => ∃ hc : c ∈ I, q.2 ⟨c, hc⟩ = true) = B) = FV ×ˢ FC := by
        ext ⟨bV, bC⟩; simp [FV, FC]
      rw [hprod, sum_const, card_product]
      have hFV : FV.card = 2 ^ (2 * n + 1 - (V₀ ω).card) := by
        simpa [FV, Fintype.card_fin] using bool_restrict_card (V₀ ω) A hsub.1 true
      have hFC : FC.card = 2 ^ (n - (C₀ ω).card) := by
        let C₀s : Finset {c : ℕ // c ∈ I} := univ.filter fun x => x.val ∈ C₀ ω
        let Bs : Finset {c : ℕ // c ∈ I} := univ.filter fun x => x.val ∈ B
        have hBsC : Bs ⊆ C₀s := fun x hx =>
          mem_filter.mpr ⟨mem_univ x, hsub.2 (mem_filter.mp hx).2⟩
        have hC₀s_card : C₀s.card = (C₀ ω).card := by
          refine card_bij (fun x _ => x.val) (fun x hx => (mem_filter.mp hx).2)
            (fun _ _ _ _ h => Subtype.ext h) (fun c hc => ⟨⟨c, hC₀sub ω hc⟩, mem_filter.mpr ⟨mem_univ _, hc⟩, rfl⟩)
        have hFC_eq : FC = univ.filter fun bC : ({c : ℕ // c ∈ I} → Bool) =>
            C₀s.filter (fun x => bC x = true) = Bs := by
          ext bC
          simp only [FC, mem_filter, mem_univ, true_and]
          constructor
          · intro h
            ext ⟨c, hc⟩
            simp only [C₀s, Bs, mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨hc0, hbc⟩
              exact h ▸ mem_filter.mpr ⟨hc0, hc, hbc⟩
            · intro hB
              have h1 := mem_filter.mp (h.symm ▸ hB)
              obtain ⟨_, hbc⟩ := h1.2
              exact ⟨h1.1, hbc⟩
          · intro h
            ext c
            simp only [mem_filter]
            constructor
            · rintro ⟨hc0, hcI, hbc⟩
              have h1 : (⟨c, hcI⟩ : {x : ℕ // x ∈ I}) ∈ C₀s.filter (fun x => bC x = true) :=
                mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hc0⟩, hbc⟩
              have h2 : (⟨c, hcI⟩ : {x : ℕ // x ∈ I}) ∈ Bs := h ▸ h1
              exact (mem_filter.mp h2).2
            · intro hcB
              have hcI : c ∈ I := hBI hcB
              have h1 : (⟨c, hcI⟩ : {x : ℕ // x ∈ I}) ∈ Bs := mem_filter.mpr ⟨mem_univ _, hcB⟩
              have h2 := mem_filter.mp (h.symm ▸ h1)
              exact ⟨(mem_filter.mp h2.1).2, hcI, h2.2⟩
        rw [hFC_eq, bool_restrict_card C₀s Bs hBsC true, hIsub_card, hC₀s_card]
      rw [hFV, hFC, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      have hle1 : (V₀ ω).card ≤ 2 * n + 1 := by simpa [Fintype.card_fin] using card_le_univ (V₀ ω)
      have hle2 : (C₀ ω).card ≤ n := (card_le_card (hC₀sub ω)).trans (le_of_eq hIcard)
      have h2a : (2 : ℝ) ^ (2 * n + 1) = (2 : ℝ) ^ (V₀ ω).card * (2 : ℝ) ^ (2 * n + 1 - (V₀ ω).card) := by
        rw [← pow_add, Nat.add_sub_of_le hle1]
      have h2b : (2 : ℝ) ^ n = (2 : ℝ) ^ (C₀ ω).card * (2 : ℝ) ^ (n - (C₀ ω).card) := by
        rw [← pow_add, Nat.add_sub_of_le hle2]
      rw [h2a, h2b, one_div, inv_pow, inv_pow]
      have hp1 : (2 : ℝ) ^ (2 * n + 1 - (V₀ ω).card) ≠ 0 := by positivity
      have hp2 : (2 : ℝ) ^ (n - (C₀ ω).card) ≠ 0 := by positivity
      have hp3 : (2 : ℝ) ^ (V₀ ω).card ≠ 0 := by positivity
      have hp4 : (2 : ℝ) ^ (C₀ ω).card ≠ 0 := by positivity
      field_simp [hp1, hp2, hp3, hp4]
    · rw [if_neg hsub]
      refine sum_eq_zero fun q hq => ?_
      exfalso
      have hq' := (mem_filter.mp hq).2
      apply hsub
      exact ⟨hq'.1 ▸ filter_subset _ _, hq'.2 ▸ filter_subset _ _⟩
  -- Rewrite total sum over product as iterated sum
  have hsplit : ∑ p : Ω × (Fin (2 * n + 1) → Bool) × ({c : ℕ // c ∈ I} → Bool) with
        (V₀ p.1).filter (fun v => p.2.1 v = true) = A ∧
        (C₀ p.1).filter (fun c => ∃ hc : c ∈ I, p.2.2 ⟨c, hc⟩ = true) = B,
        w p.1 / ((2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ n) =
      ∑ ω : Ω, if A ⊆ V₀ ω ∧ B ⊆ C₀ ω then
        w ω * (1 / 2 : ℝ) ^ (V₀ ω).card * (1 / 2 : ℝ) ^ (C₀ ω).card else 0 := by
    conv_lhs =>
      rw [sum_filter,
        show (univ : Finset (Ω × (Fin (2 * n + 1) → Bool) × ({c : ℕ // c ∈ I} → Bool))) =
          univ ×ˢ univ from univ_product_univ.symm,
        sum_product]
    refine sum_congr rfl fun ω _ => ?_
    rw [← sum_filter]
    exact hinner ω
  rw [hsplit]
  -- Group ω by (V₀ ω, C₀ ω) = (A₀, B₀)
  let PA := (univ : Finset (Fin (2 * n + 1))).powerset.filter fun T => A ⊆ T
  let PB := I.powerset.filter fun T => B ⊆ T
  have hgroup : (∑ ω : Ω, if A ⊆ V₀ ω ∧ B ⊆ C₀ ω then
      w ω * (1 / 2 : ℝ) ^ (V₀ ω).card * (1 / 2 : ℝ) ^ (C₀ ω).card else 0) =
      ∑ A₀ ∈ PA, ∑ B₀ ∈ PB,
        (∑ ω with V₀ ω = A₀ ∧ C₀ ω = B₀, w ω) * (1 / 2 : ℝ) ^ A₀.card * (1 / 2 : ℝ) ^ B₀.card := by
    rw [← sum_filter]
    have hfib : (univ.filter fun ω : Ω => A ⊆ V₀ ω ∧ B ⊆ C₀ ω) =
        (PA ×ˢ PB).biUnion fun p => univ.filter fun ω : Ω => V₀ ω = p.1 ∧ C₀ ω = p.2 := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_product, PA, PB, mem_powerset]
      constructor
      · rintro ⟨hA, hB⟩
        exact ⟨(V₀ ω, C₀ ω), ⟨⟨subset_univ _, hA⟩, ⟨hC₀sub ω, hB⟩⟩, rfl, rfl⟩
      · rintro ⟨⟨A₀, B₀⟩, ⟨⟨_, hA⟩, ⟨_, hB⟩⟩, rfl, rfl⟩
        exact ⟨hA, hB⟩
    rw [hfib, sum_biUnion]
    · rw [sum_product]
      refine sum_congr rfl fun A₀ _ => sum_congr rfl fun B₀ _ => ?_
      rw [sum_mul, sum_mul]
      refine sum_congr rfl fun ω hω => ?_
      obtain ⟨h1, h2⟩ := (mem_filter.mp hω).2
      rw [h1, h2]
    · intro p₁ _ p₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro ω h1 h2
      obtain ⟨h1a, h1b⟩ := (mem_filter.mp h1).2
      obtain ⟨h2a, h2b⟩ := (mem_filter.mp h2).2
      exact hne (Prod.ext (h1a.symm.trans h2a) (h1b.symm.trans h2b))
  rw [hgroup]
  have hfact : ∑ A₀ ∈ PA, ∑ B₀ ∈ PB,
      (∑ ω with V₀ ω = A₀ ∧ C₀ ω = B₀, w ω) * (1 / 2 : ℝ) ^ A₀.card * (1 / 2 : ℝ) ^ B₀.card =
      (∑ A₀ ∈ PA, (μ ^ A₀.card * (1 - μ) ^ (2 * n + 1 - A₀.card)) * (1 / 2 : ℝ) ^ A₀.card) *
      (∑ B₀ ∈ PB, (μ ^ B₀.card * (1 - μ) ^ (n - B₀.card)) * (1 / 2 : ℝ) ^ B₀.card) := by
    rw [sum_mul]
    refine sum_congr rfl fun A₀ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun B₀ hB₀ => ?_
    have hB₀I : B₀ ⊆ I := mem_powerset.mp (mem_filter.mp hB₀).1
    rw [hind A₀ B₀ hB₀I]
    ring
  rw [hfact]
  have h1 := thin_bernoulli_sum (univ : Finset (Fin (2 * n + 1))) A (subset_univ A) μ
  have h2 := thin_bernoulli_sum I B hBI μ
  simp only [card_univ, Fintype.card_fin] at h1
  rw [hIcard] at h2
  rw [h1, h2]

-- ============================================================================
-- SECTION 4: Tree Pruning, Leaf-Matching Anchors & Core Preservation Bound
-- ============================================================================

private lemma core_preservation_bound {n s k : ℕ}
    (T : SimpleGraph (Fin (n + 1))) [DecidableRel T.Adj]
    (S₀ : Finset (Fin (n + 1))) (hS₀_card : S₀.card = s)
    (a : Fin (n + 1) → Fin (n + 1))
    (ha_uniq : ∀ x ∈ S₀, ∀ y, T.Adj x y → y = a x)
    (e : Fin (n + 1 - s) ≃ {v : Fin (n + 1) // v ∉ S₀})
    (T' : SimpleGraph (Fin (n + 1 - s))) [DecidableRel T'.Adj]
    (hT'_adj : ∀ i j, T'.Adj i j ↔ T.Adj (e i).val (e j).val) :
    (univ.filter fun w : Fin (n + 1) => ¬ (T.degree w = 1 ∧ ∃ v, T.Adj v w ∧
      k ≤ (univ.filter fun u => T.Adj v u ∧ T.degree u = 1).card)).card ≤
    (univ.filter fun w : Fin (n + 1 - s) => ¬ (T'.degree w = 1 ∧ ∃ v, T'.Adj v w ∧
      k ≤ (univ.filter fun u => T'.Adj v u ∧ T'.degree u = 1).card)).card + s * (k + 2) := by
  classical
  let KT := univ.filter fun w : Fin (n + 1) => ¬ (T.degree w = 1 ∧ ∃ v, T.Adj v w ∧
    k ≤ (univ.filter fun u => T.Adj v u ∧ T.degree u = 1).card)
  let KT' := univ.filter fun w : Fin (n + 1 - s) => ¬ (T'.degree w = 1 ∧ ∃ v, T'.Adj v w ∧
    k ≤ (univ.filter fun u => T'.Adj v u ∧ T'.degree u = 1).card)
  let KT'_img : Finset (Fin (n + 1)) := KT'.image fun i => (e i).val
  -- Degree in T' ≤ degree in T; equality if no neighbour in S₀
  have hdeg_le : ∀ i : Fin (n + 1 - s), T'.degree i ≤ T.degree (e i).val := by
    intro i
    simp only [SimpleGraph.degree]
    have hsub : (T'.neighborFinset i).image (fun j => (e j).val) ⊆ T.neighborFinset (e i).val := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
      exact (mem_neighborFinset T _ _).mpr ((hT'_adj i j).mp ((mem_neighborFinset T' _ _).mp hj))
    have hinj : Set.InjOn (fun j : Fin (n + 1 - s) => (e j).val) (T'.neighborFinset i) :=
      fun j₁ _ j₂ _ h => e.injective (Subtype.ext h)
    rw [← card_image_of_injOn hinj]
    exact card_le_card hsub
  have hdeg_eq_of_not_anchor : ∀ i : Fin (n + 1 - s),
      (e i).val ∉ S₀.image a → T'.degree i = T.degree (e i).val := by
    intro i hna
    apply le_antisymm (hdeg_le i)
    simp only [SimpleGraph.degree]
    have hsub : T.neighborFinset (e i).val ⊆ (T'.neighborFinset i).image (fun j => (e j).val) := by
      intro v hv
      have hadj : T.Adj (e i).val v := (mem_neighborFinset T _ _).mp hv
      have hvS : v ∉ S₀ := by
        intro hvS
        have hav : (e i).val = a v := ha_uniq v hvS (e i).val hadj.symm
        exact hna (mem_image.mpr ⟨v, hvS, hav.symm⟩)
      rw [mem_image]
      refine ⟨e.symm ⟨v, hvS⟩, ?_, by simp⟩
      rw [mem_neighborFinset, hT'_adj]
      simpa using hadj
    exact (card_le_card hsub).trans card_image_le
  -- Set of new leaves in T' (leaves in T' that were not leaves in T)
  let NewL : Finset (Fin (n + 1 - s)) :=
    univ.filter fun i => T'.degree i = 1 ∧ T.degree (e i).val ≠ 1
  have hNewL_sub : NewL.image (fun i => (e i).val) ⊆ S₀.image a := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    have hi' := (mem_filter.mp hi).2
    by_contra hna
    exact hi'.2 (hdeg_eq_of_not_anchor i hna ▸ hi'.1)
  have hNewL_card : NewL.card ≤ s := by
    have hinj : Set.InjOn (fun i : Fin (n + 1 - s) => (e i).val) NewL :=
      fun i₁ _ i₂ _ h => e.injective (Subtype.ext h)
    rw [← card_image_of_injOn hinj]
    exact (card_le_card hNewL_sub).trans (card_image_le.trans (le_of_eq hS₀_card))
  -- Vertices v in T' adjacent to at least one new leaf, with < k leaf-neighbours in T
  let BadV : Finset (Fin (n + 1 - s)) := univ.filter fun v =>
    (∃ u ∈ NewL, T'.Adj v u) ∧
    (univ.filter fun u : Fin (n + 1) => T.Adj (e v).val u ∧ T.degree u = 1).card < k
  have hBadV_card : BadV.card ≤ NewL.card := by
    have huniq : ∀ u ∈ NewL, ∃! v : Fin (n + 1 - s), T'.Adj u v := fun u hu =>
      degree_eq_one_iff_existsUnique_adj.mp (mem_filter.mp hu).2.1
    have hsub : BadV ⊆ NewL.image fun u =>
        if hu : u ∈ NewL then Classical.choose (huniq u hu) else u := by
      intro v hv
      obtain ⟨u, hu, hvu⟩ := (mem_filter.mp hv).2.1
      rw [mem_image]
      refine ⟨u, hu, ?_⟩
      rw [dif_pos hu]
      exact ((Classical.choose_spec (huniq u hu)).2 v hvu.symm).symm
    exact (card_le_card hsub).trans card_image_le
  -- Case 3 set: old leaves of T that became pruned in T'
  let Case3 : Finset (Fin (n + 1)) := BadV.biUnion fun v =>
    univ.filter fun u : Fin (n + 1) => T.Adj (e v).val u ∧ T.degree u = 1
  have hCase3_card : Case3.card ≤ s * k := by
    calc Case3.card
        ≤ ∑ v ∈ BadV, (univ.filter fun u : Fin (n + 1) => T.Adj (e v).val u ∧ T.degree u = 1).card :=
          card_biUnion_le
      _ ≤ ∑ _v ∈ BadV, k := sum_le_sum fun v hv => le_of_lt (mem_filter.mp hv).2.2
      _ = BadV.card * k := by simp
      _ ≤ s * k := Nat.mul_le_mul_right k (hBadV_card.trans hNewL_card)
  -- Cover KT by KT'_img ∪ S₀ ∪ (NewL.image e) ∪ Case3
  have hcov : KT ⊆ KT'_img ∪ S₀ ∪ (NewL.image fun i => (e i).val) ∪ Case3 := by
    intro w hw
    by_cases hwS : w ∈ S₀
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hwS))
    · let i : Fin (n + 1 - s) := e.symm ⟨w, hwS⟩
      have hiw : (e i).val = w := by simp [i]
      by_cases hiK : i ∈ KT'
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨i, hiK, hiw⟩)))
      · -- i is pruned in T'
        have hpruned : T'.degree i = 1 ∧ ∃ v, T'.Adj v i ∧
            k ≤ (univ.filter fun u => T'.Adj v u ∧ T'.degree u = 1).card := by
          simpa [KT'] using hiK
        by_cases hdw : T.degree w = 1
        · -- Case 3: w is a leaf in both T and T', pruned in T' but not in T
          obtain ⟨v, hvi, hvk⟩ := hpruned.2
          have hv_lt : (univ.filter fun u : Fin (n + 1) => T.Adj (e v).val u ∧ T.degree u = 1).card < k := by
            by_contra hge
            push Not at hge
            have hnotK := (mem_filter.mp hw).2
            exact hnotK ⟨hdw, (e v).val, hiw ▸ (hT'_adj v i).mp hvi, hge⟩
          -- v must have a leaf-neighbour in T' that is NOT a leaf in T
          have hex_new : ∃ u ∈ NewL, T'.Adj v u := by
            by_contra hno
            push Not at hno
            have hle_old : (univ.filter fun u : Fin (n + 1 - s) => T'.Adj v u ∧ T'.degree u = 1).card ≤
                (univ.filter fun u : Fin (n + 1) => T.Adj (e v).val u ∧ T.degree u = 1).card := by
              have hinj : Set.InjOn (fun u : Fin (n + 1 - s) => (e u).val)
                  (univ.filter fun u => T'.Adj v u ∧ T'.degree u = 1) :=
                fun u₁ _ u₂ _ h => e.injective (Subtype.ext h)
              rw [← card_image_of_injOn hinj]
              refine card_le_card fun x hx => ?_
              obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
              have hu' := (mem_filter.mp hu).2
              have huT : T.degree (e u).val = 1 := by
                by_contra hne1
                exact hno u (mem_filter.mpr ⟨mem_univ u, hu'.2, hne1⟩) hu'.1
              exact mem_filter.mpr ⟨mem_univ _, (hT'_adj v u).mp hu'.1, huT⟩
            omega
          have hvBad : v ∈ BadV := mem_filter.mpr ⟨mem_univ v, hex_new, hv_lt⟩
          exact mem_union_right _ (mem_biUnion.mpr ⟨v, hvBad, mem_filter.mpr ⟨mem_univ w, hiw ▸ (hT'_adj v i).mp hvi, hdw⟩⟩)
        · -- Case 2: w is a new leaf in T'
          have hiN : i ∈ NewL := mem_filter.mpr ⟨mem_univ i, hpruned.1, hiw.symm ▸ hdw⟩
          exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i, hiN, hiw⟩))
  have h1 := card_le_card hcov
  have h2 := card_union_le (KT'_img ∪ S₀ ∪ (NewL.image fun i => (e i).val)) Case3
  have h3 := card_union_le (KT'_img ∪ S₀) (NewL.image fun i => (e i).val)
  have h4 := card_union_le KT'_img S₀
  have hKT'_img : KT'_img.card ≤ KT'.card := card_image_le
  have hNewL_img : (NewL.image fun i => (e i).val).card ≤ s := card_image_le.trans hNewL_card
  change KT.card ≤ KT'.card + s * (k + 2)
  nlinarith [h1, h2, h3, h4, hKT'_img, hS₀_card, hNewL_img, hCase3_card]

-- ============================================================================
-- SECTION 5: Asymptotic Parameter Hierarchy for L(n) = 2 ^ ⌊√(log₂ n)⌋
-- ============================================================================

private lemma nat_succ_le_two_pow (t : ℕ) : t + 1 ≤ 2 ^ t := by
  induction t with
  | zero => simp
  | succ m ih => rw [pow_succ]; omega

private lemma eventually_pow_le_two_pow (E : ℕ) :
    ∀ᶠ r : ℕ in Filter.atTop, (r + 1) ^ E ≤ 2 ^ r := by
  rw [Filter.eventually_atTop]
  let c := max E 1
  have hc : 1 ≤ c := le_max_right E 1
  have hEc : E ≤ c := le_max_left E 1
  refine ⟨4 * c * c, fun r hr => ?_⟩
  have hdiv : 2 * c ≤ r / (2 * c) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    nlinarith
  have hle_rc : 2 * c + r / (2 * c) ≤ r / c := by
    have h1 : 2 * (r / (2 * c)) ≤ r / c := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have h2 := Nat.div_mul_le_self r (2 * c)
      linarith
    omega
  have hr1 : r + 1 ≤ 2 ^ (r / c) := by
    have hlt : r + 1 ≤ 2 * c * (r / (2 * c) + 1) := by
      have := Nat.lt_mul_div_succ r (by omega : 0 < 2 * c)
      omega
    calc r + 1
        ≤ 2 * c * (r / (2 * c) + 1) := hlt
      _ ≤ 2 ^ (2 * c) * 2 ^ (r / (2 * c)) :=
          Nat.mul_le_mul ((Nat.le_succ _).trans (nat_succ_le_two_pow (2 * c)))
            (nat_succ_le_two_pow (r / (2 * c)))
      _ = 2 ^ (2 * c + r / (2 * c)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (r / c) := Nat.pow_le_pow_right (by norm_num) hle_rc
  calc (r + 1) ^ E
      ≤ (2 ^ (r / c)) ^ E := Nat.pow_le_pow_left hr1 E
    _ = 2 ^ (r / c * E) := (pow_mul 2 _ _).symm
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by
        calc r / c * E ≤ r / c * c := Nat.mul_le_mul_left _ hEc
          _ ≤ r := Nat.div_mul_le_self r c)

private lemma eventually_L_pow_le_self (D : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, (2 ^ Nat.sqrt (Nat.log 2 n)) ^ D ≤ n := by
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ (D * D + 1), fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := D * D + 1); omega
  have hlog : D * D ≤ Nat.log 2 n := by
    have h1 : D * D + 1 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by norm_num) hn0).mpr hn
    omega
  have hmul : Nat.sqrt (Nat.log 2 n) * D ≤ Nat.log 2 n := by
    have hsq : Nat.sqrt (Nat.log 2 n) * Nat.sqrt (Nat.log 2 n) ≤ Nat.log 2 n :=
      Nat.sqrt_le (Nat.log 2 n)
    have hDle : D ≤ Nat.sqrt (Nat.log 2 n) := Nat.le_sqrt.mpr hlog
    calc Nat.sqrt (Nat.log 2 n) * D
        ≤ Nat.sqrt (Nat.log 2 n) * Nat.sqrt (Nat.log 2 n) := Nat.mul_le_mul_left _ hDle
      _ ≤ Nat.log 2 n := hsq
  calc (2 ^ Nat.sqrt (Nat.log 2 n)) ^ D
      = 2 ^ (Nat.sqrt (Nat.log 2 n) * D) := (pow_mul 2 _ _).symm
    _ ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) hmul
    _ ≤ n := Nat.pow_log_le_self 2 hn0

private lemma eventually_const_le_L (C : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, C ≤ 2 ^ Nat.sqrt (Nat.log 2 n) := by
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ (C * C), fun n hn => ?_⟩
  have hlog : C * C ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by norm_num) (by
      have := Nat.one_le_two_pow (n := C * C); omega)).mpr hn
  have hsq : C ≤ Nat.sqrt (Nat.log 2 n) := Nat.le_sqrt.mpr hlog
  calc C ≤ C + 1 := Nat.le_succ C
    _ ≤ 2 ^ C := nat_succ_le_two_pow C
    _ ≤ 2 ^ Nat.sqrt (Nat.log 2 n) := Nat.pow_le_pow_right (by norm_num) hsq

private lemma eventually_log_pow_le_L (E : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, (Nat.log 2 n + 1) ^ E ≤ 2 ^ Nat.sqrt (Nat.log 2 n) := by
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (eventually_pow_le_two_pow (2 * E))
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ (R * R + 1), fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := R * R + 1); omega
  have hlog : R * R ≤ Nat.log 2 n := by
    have h1 := (Nat.le_log_iff_pow_le (by norm_num) hn0).mpr hn
    omega
  have hRle : R ≤ Nat.sqrt (Nat.log 2 n) := Nat.le_sqrt.mpr hlog
  have hlt : Nat.log 2 n + 1 ≤ (Nat.sqrt (Nat.log 2 n) + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt (Nat.log 2 n)
    nlinarith
  calc (Nat.log 2 n + 1) ^ E
      ≤ ((Nat.sqrt (Nat.log 2 n) + 1) ^ 2) ^ E := Nat.pow_le_pow_left hlt E
    _ = (Nat.sqrt (Nat.log 2 n) + 1) ^ (2 * E) := (pow_mul _ 2 E).symm
    _ ≤ 2 ^ Nat.sqrt (Nat.log 2 n) := hR _ hRle

private lemma real_log_le_nat_log_succ {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ (Nat.log 2 n + 1 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hnr : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast le_of_lt hlt
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hne : (n : ℝ) ≤ Real.exp ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    calc (n : ℝ)
        ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := hnr
      _ ≤ (Real.exp 1) ^ (Nat.log 2 n + 1) := pow_le_pow_left₀ (by norm_num) h2e _
      _ = Real.exp (((Nat.log 2 n + 1 : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 _).symm
      _ = Real.exp ((Nat.log 2 n + 1 : ℕ) : ℝ) := by rw [mul_one]
  calc Real.log (n : ℝ)
      ≤ Real.log (Real.exp ((Nat.log 2 n + 1 : ℕ) : ℝ)) := Real.log_le_log hn_pos hne
    _ = ((Nat.log 2 n + 1 : ℕ) : ℝ) := Real.log_exp _
    _ = (Nat.log 2 n + 1 : ℝ) := by push_cast; rfl

-- ============================================================================
-- SECTION 6: Rainbow Gluing of Core Embedding & Leaf Matching
-- ============================================================================

private lemma glue_rainbow_embedding {n s : ℕ}
    (T : SimpleGraph (Fin (n + 1))) [DecidableRel T.Adj]
    (S₀ : Finset (Fin (n + 1)))
    (a : Fin (n + 1) → Fin (n + 1))
    (ha_uniq : ∀ x ∈ S₀, ∀ y, T.Adj x y → y = a x)
    (ha_out : ∀ x ∈ S₀, a x ∉ S₀)
    (ha_inj : Set.InjOn a S₀)
    (e : Fin (n + 1 - s) ≃ {v : Fin (n + 1) // v ∉ S₀})
    (g₀ : Fin (n + 1 - s) → Fin (2 * n + 1))
    (hg₀_inj : Function.Injective g₀)
    (hg₀_rain : ∀ u₁ v₁ u₂ v₂ : Fin (n + 1 - s),
      T.Adj (e u₁).val (e v₁).val → T.Adj (e u₂).val (e v₂).val →
      min (g₀ u₁ - g₀ v₁).val (g₀ v₁ - g₀ u₁).val = min (g₀ u₂ - g₀ v₂).val (g₀ v₂ - g₀ u₂).val →
      s(u₁, v₁) = s(u₂, v₂))
    (U : Finset (Fin (n + 1 - s)))
    (hU : ∀ (x : Fin (n + 1)) (hx : x ∈ S₀), e.symm ⟨a x, ha_out x hx⟩ ∈ U)
    (m : Fin (2 * n + 1) → Fin (2 * n + 1))
    (hm_out : ∀ w ∈ U.image g₀, m w ∉ univ.image g₀)
    (hm_inj : Set.InjOn m (U.image g₀))
    (hm_col_disj : ∀ w ∈ U.image g₀, ∀ u v : Fin (n + 1 - s),
      T.Adj (e u).val (e v).val →
      min (w - m w).val (m w - w).val ≠ min (g₀ u - g₀ v).val (g₀ v - g₀ u).val)
    (hm_rain : Set.InjOn (fun w => min (w - m w).val (m w - w).val) (U.image g₀)) :
    ∃ g : Fin (n + 1) ↪ Fin (2 * n + 1),
      ∀ u₁ v₁ u₂ v₂, T.Adj u₁ v₁ → T.Adj u₂ v₂ →
        (g u₁ - g v₁ = g u₂ - g v₂ ∨ g u₁ - g v₁ = g v₂ - g u₂) →
        s(u₁, v₁) = s(u₂, v₂) := by
  let gfun : Fin (n + 1) → Fin (2 * n + 1) := fun v =>
    if hv : v ∈ S₀ then m (g₀ (e.symm ⟨a v, ha_out v hv⟩))
    else g₀ (e.symm ⟨v, hv⟩)
  have hgfun_inj : Function.Injective gfun := by
    intro v₁ v₂ heq
    by_cases h1 : v₁ ∈ S₀ <;> by_cases h2 : v₂ ∈ S₀
    · simp only [gfun, h1, h2, ↓reduceDIte] at heq
      have hw1 : g₀ (e.symm ⟨a v₁, ha_out v₁ h1⟩) ∈ U.image g₀ := mem_image_of_mem g₀ (hU v₁ h1)
      have hw2 : g₀ (e.symm ⟨a v₂, ha_out v₂ h2⟩) ∈ U.image g₀ := mem_image_of_mem g₀ (hU v₂ h2)
      have hge := hm_inj hw1 hw2 heq
      have hee := hg₀_inj hge
      have hsub := congrArg Subtype.val (e.symm.injective hee)
      exact ha_inj h1 h2 hsub
    · simp only [gfun, h1, h2, ↓reduceDIte] at heq
      have hw1 : g₀ (e.symm ⟨a v₁, ha_out v₁ h1⟩) ∈ U.image g₀ := mem_image_of_mem g₀ (hU v₁ h1)
      exact (hm_out _ hw1 (heq ▸ mem_image_of_mem g₀ (mem_univ _))).elim
    · simp only [gfun, h1, h2, ↓reduceDIte] at heq
      have hw2 : g₀ (e.symm ⟨a v₂, ha_out v₂ h2⟩) ∈ U.image g₀ := mem_image_of_mem g₀ (hU v₂ h2)
      exact (hm_out _ hw2 (heq.symm ▸ mem_image_of_mem g₀ (mem_univ _))).elim
    · simp only [gfun, h1, h2, ↓reduceDIte] at heq
      exact congrArg Subtype.val (e.symm.injective (hg₀_inj heq))
  refine ⟨⟨gfun, hgfun_inj⟩, ?_⟩
  intro u₁ v₁ u₂ v₂ h12 h34 hdiff
  have hcol : min (gfun u₁ - gfun v₁).val (gfun v₁ - gfun u₁).val =
      min (gfun u₂ - gfun v₂).val (gfun v₂ - gfun u₂).val :=
    nd_col_eq_of_diff hdiff
  -- Helper: leaf-edge colour formula
  have hleaf_col : ∀ (x y : Fin (n + 1)), T.Adj x y → (hx : x ∈ S₀) →
      y = a x ∧
      min (gfun x - gfun y).val (gfun y - gfun x).val =
        let w := g₀ (e.symm ⟨a x, ha_out x hx⟩)
        min (w - m w).val (m w - w).val := by
    intro x y hxy hx
    have hy : y = a x := ha_uniq x hx y hxy
    have hyS : y ∉ S₀ := hy ▸ ha_out x hx
    refine ⟨hy, ?_⟩
    simp only [gfun, hx, hyS, ↓reduceDIte]
    have heq_y : e.symm ⟨y, hyS⟩ = e.symm ⟨a x, ha_out x hx⟩ := by
      congr 1; exact Subtype.ext hy
    rw [heq_y, min_comm]
  by_cases hu1 : u₁ ∈ S₀
  · -- Edge 1 is leaf edge (u₁, a u₁)
    obtain ⟨hv1, hc1⟩ := hleaf_col u₁ v₁ h12 hu1
    let w1 := g₀ (e.symm ⟨a u₁, ha_out u₁ hu1⟩)
    have hw1 : w1 ∈ U.image g₀ := mem_image_of_mem g₀ (hU u₁ hu1)
    by_cases hu2 : u₂ ∈ S₀
    · obtain ⟨hv2, hc2⟩ := hleaf_col u₂ v₂ h34 hu2
      let w2 := g₀ (e.symm ⟨a u₂, ha_out u₂ hu2⟩)
      have hw2 : w2 ∈ U.image g₀ := mem_image_of_mem g₀ (hU u₂ hu2)
      have hw_eq : w1 = w2 := hm_rain hw1 hw2 (hc1.symm.trans (hcol.trans hc2))
      have hu_eq : u₁ = u₂ := ha_inj hu1 hu2 (congrArg Subtype.val (e.symm.injective (hg₀_inj hw_eq)))
      rw [hv1, hv2, hu_eq]
    · by_cases hv2 : v₂ ∈ S₀
      · obtain ⟨hu2', hc2⟩ := hleaf_col v₂ u₂ h34.symm hv2
        let w2 := g₀ (e.symm ⟨a v₂, ha_out v₂ hv2⟩)
        have hw2 : w2 ∈ U.image g₀ := mem_image_of_mem g₀ (hU v₂ hv2)
        have hc2' : min (gfun u₂ - gfun v₂).val (gfun v₂ - gfun u₂).val =
            min (w2 - m w2).val (m w2 - w2).val := by
          rw [min_comm]; exact hc2
        have hw_eq : w1 = w2 := hm_rain hw1 hw2 (hc1.symm.trans (hcol.trans hc2'))
        have hu_eq : u₁ = v₂ := ha_inj hu1 hv2 (congrArg Subtype.val (e.symm.injective (hg₀_inj hw_eq)))
        rw [hv1, hu2', hu_eq, Sym2.eq_swap]
      · exfalso
        have hcore2 : T.Adj (e (e.symm ⟨u₂, hu2⟩)).val (e (e.symm ⟨v₂, hv2⟩)).val := by simpa using h34
        have hc2 : min (gfun u₂ - gfun v₂).val (gfun v₂ - gfun u₂).val =
            min (g₀ (e.symm ⟨u₂, hu2⟩) - g₀ (e.symm ⟨v₂, hv2⟩)).val
                (g₀ (e.symm ⟨v₂, hv2⟩) - g₀ (e.symm ⟨u₂, hu2⟩)).val := by
          simp [gfun, hu2, hv2]
        exact hm_col_disj w1 hw1 _ _ hcore2 (hc1.symm.trans (hcol.trans hc2))
  · by_cases hv1 : v₁ ∈ S₀
    · -- Edge 1 is leaf edge (a v₁, v₁)
      obtain ⟨hu1', hc1⟩ := hleaf_col v₁ u₁ h12.symm hv1
      let w1 := g₀ (e.symm ⟨a v₁, ha_out v₁ hv1⟩)
      have hw1 : w1 ∈ U.image g₀ := mem_image_of_mem g₀ (hU v₁ hv1)
      have hc1' : min (gfun u₁ - gfun v₁).val (gfun v₁ - gfun u₁).val =
          min (w1 - m w1).val (m w1 - w1).val := by
        rw [min_comm]; exact hc1
      by_cases hu2 : u₂ ∈ S₀
      · obtain ⟨hv2, hc2⟩ := hleaf_col u₂ v₂ h34 hu2
        let w2 := g₀ (e.symm ⟨a u₂, ha_out u₂ hu2⟩)
        have hw2 : w2 ∈ U.image g₀ := mem_image_of_mem g₀ (hU u₂ hu2)
        have hw_eq : w1 = w2 := hm_rain hw1 hw2 (hc1'.symm.trans (hcol.trans hc2))
        have hv_eq : v₁ = u₂ := ha_inj hv1 hu2 (congrArg Subtype.val (e.symm.injective (hg₀_inj hw_eq)))
        rw [hu1', hv2, hv_eq, Sym2.eq_swap]
      · by_cases hv2 : v₂ ∈ S₀
        · obtain ⟨hu2', hc2⟩ := hleaf_col v₂ u₂ h34.symm hv2
          let w2 := g₀ (e.symm ⟨a v₂, ha_out v₂ hv2⟩)
          have hw2 : w2 ∈ U.image g₀ := mem_image_of_mem g₀ (hU v₂ hv2)
          have hc2' : min (gfun u₂ - gfun v₂).val (gfun v₂ - gfun u₂).val =
              min (w2 - m w2).val (m w2 - w2).val := by
            rw [min_comm]; exact hc2
          have hw_eq : w1 = w2 := hm_rain hw1 hw2 (hc1'.symm.trans (hcol.trans hc2'))
          have hv_eq : v₁ = v₂ := ha_inj hv1 hv2 (congrArg Subtype.val (e.symm.injective (hg₀_inj hw_eq)))
          rw [hu1', hu2', hv_eq]
        · exfalso
          have hcore2 : T.Adj (e (e.symm ⟨u₂, hu2⟩)).val (e (e.symm ⟨v₂, hv2⟩)).val := by simpa using h34
          have hc2 : min (gfun u₂ - gfun v₂).val (gfun v₂ - gfun u₂).val =
              min (g₀ (e.symm ⟨u₂, hu2⟩) - g₀ (e.symm ⟨v₂, hv2⟩)).val
                  (g₀ (e.symm ⟨v₂, hv2⟩) - g₀ (e.symm ⟨u₂, hu2⟩)).val := by
            simp [gfun, hu2, hv2]
          exact hm_col_disj w1 hw1 _ _ hcore2 (hc1'.symm.trans (hcol.trans hc2))
    · -- Edge 1 is core edge
      have hcore1 : T.Adj (e (e.symm ⟨u₁, hu1⟩)).val (e (e.symm ⟨v₁, hv1⟩)).val := by simpa using h12
      have hc1 : min (gfun u₁ - gfun v₁).val (gfun v₁ - gfun u₁).val =
          min (g₀ (e.symm ⟨u₁, hu1⟩) - g₀ (e.symm ⟨v₁, hv1⟩)).val
              (g₀ (e.symm ⟨v₁, hv1⟩) - g₀ (e.symm ⟨u₁, hu1⟩)).val := by
        simp [gfun, hu1, hv1]
      by_cases hu2 : u₂ ∈ S₀
      · exfalso
        obtain ⟨_, hc2⟩ := hleaf_col u₂ v₂ h34 hu2
        let w2 := g₀ (e.symm ⟨a u₂, ha_out u₂ hu2⟩)
        have hw2 : w2 ∈ U.image g₀ := mem_image_of_mem g₀ (hU u₂ hu2)
        exact hm_col_disj w2 hw2 _ _ hcore1 (hc2.symm.trans (hcol.symm.trans hc1))
      · by_cases hv2 : v₂ ∈ S₀
        · exfalso
          obtain ⟨_, hc2⟩ := hleaf_col v₂ u₂ h34.symm hv2
          let w2 := g₀ (e.symm ⟨a v₂, ha_out v₂ hv2⟩)
          have hw2 : w2 ∈ U.image g₀ := mem_image_of_mem g₀ (hU v₂ hv2)
          have hc2' : min (gfun u₂ - gfun v₂).val (gfun v₂ - gfun u₂).val =
              min (w2 - m w2).val (m w2 - w2).val := by
            rw [min_comm]; exact hc2
          exact hm_col_disj w2 hw2 _ _ hcore1 (hc2'.symm.trans (hcol.symm.trans hc1))
        · have hcore2 : T.Adj (e (e.symm ⟨u₂, hu2⟩)).val (e (e.symm ⟨v₂, hv2⟩)).val := by simpa using h34
          have hc2 : min (gfun u₂ - gfun v₂).val (gfun v₂ - gfun u₂).val =
              min (g₀ (e.symm ⟨u₂, hu2⟩) - g₀ (e.symm ⟨v₂, hv2⟩)).val
                  (g₀ (e.symm ⟨v₂, hv2⟩) - g₀ (e.symm ⟨u₂, hu2⟩)).val := by
            simp [gfun, hu2, hv2]
          have hsym := hg₀_rain _ _ _ _ hcore1 hcore2 (hc1.symm.trans (hcol.trans hc2))
          rw [Sym2.eq_iff] at hsym ⊢
          rcases hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · left
            exact ⟨congrArg Subtype.val (e.symm.injective ha),
                   congrArg Subtype.val (e.symm.injective hb)⟩
          · right
            exact ⟨congrArg Subtype.val (e.symm.injective ha),
                   congrArg Subtype.val (e.symm.injective hb)⟩

set_option maxHeartbeats 400000 in
private lemma params_hierarchy {K₁ K₂ n coreCard : ℕ}
    (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂) (hn1000 : 1000 ≤ n)
    (hLbig : max (1200 ^ (max K₁ K₂ + 2) * (max K₁ K₂ + 2) * 4) 1000 ≤ 2 ^ Nat.sqrt (Nat.log 2 n))
    (hLpow : (2 ^ Nat.sqrt (Nat.log 2 n)) ^ (9 * (max K₁ K₂ + 2) ^ 4 + 22) ≤ n)
    (hLlog : (Nat.log 2 n + 1) ^ (K₁ + 2) ≤ 2 ^ Nat.sqrt (Nat.log 2 n))
    (hcore_lb : n / 200 < coreCard) (hcore_ub : coreCard ≤ n) :
    let L : ℕ := 2 ^ Nat.sqrt (Nat.log 2 n)
    let k : ℕ := L ^ 4
    let s : ℕ := n / L ^ 6
    let M : ℕ := max K₁ K₂ + 2
    let p : ℝ := (coreCard : ℝ) / n
    let ε : ℝ := (s : ℝ) / n
    let η : ℝ := ε ^ M
    let μ : ℝ := η ^ M
    let ξ : ℝ := (μ / 2) ^ M
    let p' : ℝ := (p + ε) / 6
    (0 < ξ ∧ 0 < μ ∧ 0 < η ∧ 0 < ε ∧ 0 < p ∧ p ≤ 1 ∧ 0 < s ∧ s < n ∧ 0 < k) ∧
    ((coreCard : ℝ) = p * n ∧ (s : ℝ) = ε * n) ∧
    ((1 : ℝ) / n ≤ ξ ^ K₁ / K₁ ∧ ξ ≤ μ ^ K₁ / K₁ ∧ μ ≤ η ^ K₁ / K₁ ∧
     η ≤ ε ^ K₁ / K₁ ∧ ε ≤ (1 : ℝ) / K₁ ∧
     ξ ≤ ((1 : ℝ) / k) ^ K₁ / K₁ ∧ (1 : ℝ) / k ≤ (1 / Real.log n) ^ K₁ / K₁) ∧
    (0 < p' ∧ p' ≤ 1 ∧
     (1 : ℝ) / n ≤ (ξ / 8) ^ K₂ / K₂ ∧ ξ / 8 ≤ (μ / 2) ^ K₂ / K₂ ∧ μ / 2 ≤ η ^ K₂ / K₂ ∧
     η ≤ ε ^ K₂ / K₂ ∧ ε ≤ p' ^ K₂ / K₂) ∧
    ((n : ℝ) ^ 4 * (16 / 27 : ℝ) ^ (Nat.floor (ξ * n) / 2) ≤ (1 / 8 : ℝ) ^ 4) := by
  intro L k s M p ε η μ ξ p'
  have hM1 : K₁ ≤ M := by dsimp [M]; omega
  have hM2 : K₂ ≤ M := by dsimp [M]; omega
  have hM3 : 3 ≤ M := by dsimp [M]; omega
  have hL1000 : 1000 ≤ L := le_trans (le_max_right _ _) hLbig
  have hLpos : 0 < L := by omega
  have hL6_pos : 0 < L ^ 6 := by positivity
  have hL20_le_n : L ^ 20 ≤ n :=
    (Nat.pow_le_pow_right hLpos (by omega)).trans hLpow
  have hL6_le : 2 * L ^ 6 ≤ n := by
    have h1 : 2 * L ^ 6 ≤ L ^ 20 := by
      have : 2 ≤ L ^ 14 := le_trans (by omega : 2 ≤ L) (Nat.le_self_pow (by omega) L)
      calc 2 * L ^ 6 ≤ L ^ 14 * L ^ 6 := Nat.mul_le_mul_right _ this
        _ = L ^ 20 := (pow_add L 14 6).symm
    exact h1.trans hL20_le_n
  have hs_pos : 0 < s := Nat.div_pos (by omega) hL6_pos
  have hs_lt : s < n := Nat.div_lt_self (by omega) (by
    have : 2 ≤ L := by omega
    calc 1 < 2 := by norm_num
      _ ≤ L := this
      _ ≤ L ^ 6 := Nat.le_self_pow (by omega) L)
  have hk_pos : 0 < k := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hp_lb : (1 / 200 : ℝ) ≤ p := by
    have h1 : (n : ℝ) ≤ 200 * (coreCard : ℝ) := by
      have : n ≤ 200 * coreCard := by omega
      exact_mod_cast this
    dsimp [p]
    rw [div_le_div_iff₀ (by norm_num) hn_pos]
    linarith
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp_lb
  have hp_le1 : p ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hcore_ub)
  have hp_mul : (coreCard : ℝ) = p * n := (div_mul_cancel₀ _ hn_ne).symm
  have hε_mul : (s : ℝ) = ε * n := (div_mul_cancel₀ _ hn_ne).symm
  have hε_pos : 0 < ε := by positivity
  have hε_ub : ε ≤ 1 / (L : ℝ) ^ 6 := by
    dsimp [ε]
    rw [div_le_div_iff₀ hn_pos (by positivity), one_mul]
    have h1 : s * L ^ 6 ≤ n := Nat.div_mul_le_self n (L ^ 6)
    exact_mod_cast h1
  have hε_lb : 1 / (2 * (L : ℝ) ^ 6) ≤ ε := by
    dsimp [ε]
    rw [div_le_div_iff₀ (by positivity) hn_pos, one_mul]
    have h1 : n ≤ s * (2 * L ^ 6) := by
      have hdiv := Nat.lt_mul_div_succ n hL6_pos
      have hs1 : 1 ≤ n / L ^ 6 := hs_pos
      change n ≤ (n / L ^ 6) * (2 * L ^ 6)
      nlinarith
    exact_mod_cast h1
  have hη_pos : 0 < η := by positivity
  have hμ_pos : 0 < μ := by positivity
  have hξ_pos : 0 < ξ := by positivity
  have hL_ge_big1 : ((1200 ^ M * M * 4 : ℕ) : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast (le_trans (le_max_left _ _) hLbig)
  have hε_le_small : ε ≤ 1 / ((1200 : ℝ) ^ M * (M : ℝ) * 4) := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLpos
    have hL6 : (L : ℝ) ≤ (L : ℝ) ^ 6 := le_self_pow₀ hL1 (by omega)
    have h1 : (1200 : ℝ) ^ M * (M : ℝ) * 4 ≤ (L : ℝ) ^ 6 := by
      have hcast : ((1200 ^ M * M * 4 : ℕ) : ℝ) = (1200 : ℝ) ^ M * (M : ℝ) * 4 := by
        push_cast; ring
      linarith [hL_ge_big1, hL6, hcast]
    exact hε_ub.trans (one_div_le_one_div_of_le (by positivity) h1)
  have hε_le_invM : ε ≤ 1 / (M : ℝ) := by
    refine hε_le_small.trans (one_div_le_one_div_of_le (by positivity) ?_)
    have h1200 : (1 : ℝ) ≤ (1200 : ℝ) ^ M := one_le_pow₀ (by norm_num)
    have hMpos : (0 : ℝ) ≤ M := by positivity
    nlinarith
  have hε_le_1 : ε ≤ 1 := hε_le_invM.trans (by
    rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ M))
  have hη_le_ε : η ≤ ε := pow_le_of_le_one (le_of_lt hε_pos) hε_le_1 (by omega)
  have hμ_le_η : μ ≤ η := pow_le_of_le_one (le_of_lt hη_pos) (hη_le_ε.trans hε_le_1) (by omega)
  have hML : M ≤ L := le_trans (by
    have h1' : M ≤ 1200 ^ M * M * 4 :=
      Nat.le_trans (Nat.le_mul_of_pos_left M (by positivity)) (Nat.le_mul_of_pos_right _ (by norm_num))
    exact le_trans h1' (le_max_left _ _)) hLbig
  have hpoly_step : ∀ (x : ℝ) (K : ℕ), 0 < x → x ≤ 1 / (M : ℝ) → 1 ≤ K → K + 1 ≤ M →
      x ^ M ≤ x ^ K / (K : ℝ) := by
    intro x K hx hxM hK1 hKM
    have hKpos : (0 : ℝ) < K := by positivity
    have hx1 : x ≤ 1 := hxM.trans (by rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ M))
    have h1 : x ^ M ≤ x ^ (K + 1) := pow_le_pow_of_le_one (le_of_lt hx) hx1 hKM
    have h2 : x ^ (K + 1) = x ^ K * x := pow_succ x K
    have h3 : x ≤ 1 / (K : ℝ) := hxM.trans (one_div_le_one_div_of_le hKpos (by exact_mod_cast (by omega : K ≤ M)))
    calc x ^ M ≤ x ^ K * x := h2 ▸ h1
      _ ≤ x ^ K * (1 / (K : ℝ)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = x ^ K / (K : ℝ) := by ring
  have hξ_lb_L : 1 / (L : ℝ) ^ (8 * M ^ 3) ≤ ξ := by
    have h2L : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 2 ≤ L)
    have hε_lb7 : 1 / (L : ℝ) ^ 7 ≤ ε := by
      refine (one_div_le_one_div_of_le (by positivity) ?_).trans hε_lb
      have : 2 * (L : ℝ) ^ 6 ≤ (L : ℝ) * (L : ℝ) ^ 6 := mul_le_mul_of_nonneg_right h2L (by positivity)
      simpa [pow_succ'] using this
    have hη_lb : 1 / (L : ℝ) ^ (7 * M) ≤ η := by
      have := pow_le_pow_left₀ (by positivity) hε_lb7 M
      simpa [η, one_div, inv_pow, ← pow_mul] using this
    have hμ_lb : 1 / (L : ℝ) ^ (7 * M ^ 2) ≤ μ := by
      have := pow_le_pow_left₀ (by positivity) hη_lb M
      simpa [μ, one_div, inv_pow, ← pow_mul, pow_two, mul_assoc] using this
    have hμ2_lb : 1 / (L : ℝ) ^ (8 * M ^ 2) ≤ μ / 2 := by
      have h2le : (2 : ℝ) ≤ (L : ℝ) ^ (M ^ 2) :=
        h2L.trans (le_self_pow₀ (by linarith) (by positivity))
      have hpow : (L : ℝ) ^ (7 * M ^ 2) * 2 ≤ (L : ℝ) ^ (8 * M ^ 2) := by
        calc (L : ℝ) ^ (7 * M ^ 2) * 2
            ≤ (L : ℝ) ^ (7 * M ^ 2) * (L : ℝ) ^ (M ^ 2) := mul_le_mul_of_nonneg_left h2le (by positivity)
          _ = (L : ℝ) ^ (7 * M ^ 2 + M ^ 2) := (pow_add _ _ _).symm
          _ = (L : ℝ) ^ (8 * M ^ 2) := by ring_nf
      have h1 : 1 / ((L : ℝ) ^ (7 * M ^ 2) * 2) ≤ μ / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) ^ (7 * M ^ 2))).mp hμ_lb
        linarith
      exact (one_div_le_one_div_of_le (by positivity) hpow).trans h1
    have := pow_le_pow_left₀ (by positivity) hμ2_lb M
    simpa [ξ, one_div, inv_pow, ← pow_mul, pow_succ, mul_assoc] using this
  have hξ8_pow_lb : (1 : ℝ) / n ≤ (ξ / 8) ^ M / M := by
    have hL8 : (8 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 8 ≤ L)
    have hLMr : (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hML
    have hξ8_lb : 1 / (L : ℝ) ^ (8 * M ^ 3 + 1) ≤ ξ / 8 := by
      have h1 : 1 / ((L : ℝ) ^ (8 * M ^ 3) * 8) ≤ ξ / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) ^ (8 * M ^ 3))).mp hξ_lb_L
        linarith
      refine (one_div_le_one_div_of_le (by positivity) ?_).trans h1
      calc (L : ℝ) ^ (8 * M ^ 3) * 8
          ≤ (L : ℝ) ^ (8 * M ^ 3) * (L : ℝ) := mul_le_mul_of_nonneg_left hL8 (by positivity)
        _ = (L : ℝ) ^ (8 * M ^ 3 + 1) := (pow_succ _ _).symm
    have hpow : 1 / (L : ℝ) ^ ((8 * M ^ 3 + 1) * M) ≤ (ξ / 8) ^ M := by
      have := pow_le_pow_left₀ (by positivity) hξ8_lb M
      simpa [one_div, inv_pow, ← pow_mul] using this
    have hdivM : 1 / (L : ℝ) ^ (9 * M ^ 4 + 22) ≤ (ξ / 8) ^ M / M := by
      have h1 : 1 / ((L : ℝ) ^ ((8 * M ^ 3 + 1) * M) * M) ≤ (ξ / 8) ^ M / M := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) ^ ((8 * M ^ 3 + 1) * M))).mp hpow
        nlinarith
      refine (one_div_le_one_div_of_le (by positivity) ?_).trans h1
      have hexp : (8 * M ^ 3 + 1) * M + 1 ≤ 9 * M ^ 4 + 22 := by
        have h1' : M ≤ M ^ 4 := Nat.le_self_pow (by omega) M
        have h2' : (8 * M ^ 3 + 1) * M = 8 * M ^ 4 + M := by ring
        omega
      calc (L : ℝ) ^ ((8 * M ^ 3 + 1) * M) * (M : ℝ)
          ≤ (L : ℝ) ^ ((8 * M ^ 3 + 1) * M) * (L : ℝ) := mul_le_mul_of_nonneg_left hLMr (by positivity)
        _ = (L : ℝ) ^ ((8 * M ^ 3 + 1) * M + 1) := (pow_succ _ _).symm
        _ ≤ (L : ℝ) ^ (9 * M ^ 4 + 22) := pow_le_pow_right₀ (by exact_mod_cast hLpos) hexp
    have hLnr : (L : ℝ) ^ (9 * M ^ 4 + 22) ≤ (n : ℝ) := by exact_mod_cast hLpow
    exact (one_div_le_one_div_of_le (by positivity) hLnr).trans hdivM
  have h1_n_ξ : (1 : ℝ) / n ≤ ξ ^ K₁ / K₁ := by
    have hξ1 : ξ ≤ 1 := pow_le_one₀ (by positivity) (by linarith [hμ_le_η.trans (hη_le_ε.trans hε_le_1)])
    have ha : (ξ / 8) ^ M ≤ ξ ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
    have hb : ξ ^ M ≤ ξ ^ K₁ := pow_le_pow_of_le_one (le_of_lt hξ_pos) hξ1 hM1
    exact hξ8_pow_lb.trans (div_le_div₀ (by positivity) (ha.trans hb) (by positivity) (by exact_mod_cast hM1))
  have h1_ξ_μ : ξ ≤ μ ^ K₁ / K₁ :=
    (pow_le_pow_left₀ (by positivity) (by linarith : μ / 2 ≤ μ) M).trans
      (hpoly_step μ K₁ hμ_pos (hμ_le_η.trans (hη_le_ε.trans hε_le_invM)) hK₁ (by omega))
  have h1_μ_η : μ ≤ η ^ K₁ / K₁ :=
    hpoly_step η K₁ hη_pos (hη_le_ε.trans hε_le_invM) hK₁ (by omega)
  have h1_η_ε : η ≤ ε ^ K₁ / K₁ :=
    hpoly_step ε K₁ hε_pos hε_le_invM hK₁ (by omega)
  have h1_ε_1 : ε ≤ (1 : ℝ) / K₁ :=
    hε_le_invM.trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hM1))
  have h1_ξ_k : ξ ≤ ((1 : ℝ) / k) ^ K₁ / K₁ := by
    have h1 : ξ ≤ ε ^ M := pow_le_pow_left₀ (by positivity) (by linarith [hμ_le_η.trans hη_le_ε]) M
    have h2 : ε ≤ (1 : ℝ) / k := hε_ub.trans (one_div_le_one_div_of_le (by positivity) (by
      exact_mod_cast Nat.pow_le_pow_right hLpos (by omega : 4 ≤ 6)))
    have h3 : (1 : ℝ) / k ≤ 1 / (M : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hML.trans (Nat.le_self_pow (by omega) L))
    calc ξ ≤ ε ^ M := h1
      _ ≤ ((1 : ℝ) / k) ^ M := pow_le_pow_left₀ (by positivity) h2 M
      _ ≤ ((1 : ℝ) / k) ^ K₁ / K₁ := hpoly_step ((1 : ℝ) / k) K₁ (by positivity) h3 hK₁ (by omega)
  have h1_k_log : (1 : ℝ) / k ≤ (1 / Real.log n) ^ K₁ / K₁ := by
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog_le : Real.log (n : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
      push_cast; exact real_log_le_nat_log_succ (by omega)
    have hpow_log : (Real.log (n : ℝ)) ^ K₁ * (K₁ : ℝ) ≤ (k : ℝ) := by
      have h1 : (Real.log (n : ℝ)) ^ K₁ ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ K₁ :=
        pow_le_pow_left₀ (le_of_lt hlog_pos) hlog_le K₁
      have h2 : ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ K₁ ≤ (L : ℝ) := by
        have hnat : (Nat.log 2 n + 1) ^ K₁ ≤ (Nat.log 2 n + 1) ^ (K₁ + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast hnat.trans hLlog
      have hK1L : (K₁ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hM1.trans hML
      have hL2k : (L : ℝ) * (L : ℝ) ≤ (k : ℝ) := by
        have : L * L ≤ L ^ 4 := by
          have : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right hLpos (by omega)
          simpa [pow_two] using this
        exact_mod_cast this
      exact (mul_le_mul (h1.trans h2) hK1L (by positivity) (by positivity)).trans hL2k
    rw [div_pow, one_pow, div_div]
    exact one_div_le_one_div_of_le (by positivity) hpow_log
  have hp'_lb : (1 / 1200 : ℝ) ≤ p' := by dsimp [p']; linarith
  have hp'_pos : 0 < p' := lt_of_lt_of_le (by norm_num) hp'_lb
  have hp'_le1 : p' ≤ 1 := by dsimp [p']; linarith
  have h2_n_ξ : (1 : ℝ) / n ≤ (ξ / 8) ^ K₂ / K₂ := by
    have hξ8_le1 : ξ / 8 ≤ 1 := by
      have h2 : ξ ≤ 1 := pow_le_one₀ (by positivity) (by linarith [hμ_le_η.trans (hη_le_ε.trans hε_le_1)])
      linarith
    exact hξ8_pow_lb.trans (div_le_div₀ (by positivity)
      (pow_le_pow_of_le_one (by positivity) hξ8_le1 hM2) (by positivity) (by exact_mod_cast hM2))
  have h2_ξ_μ : ξ / 8 ≤ (μ / 2) ^ K₂ / K₂ :=
    (by linarith : ξ / 8 ≤ ξ).trans
      (hpoly_step (μ / 2) K₂ (by positivity) (by linarith [hμ_le_η.trans (hη_le_ε.trans hε_le_invM)]) hK₂ (by omega))
  have h2_μ_η : μ / 2 ≤ η ^ K₂ / K₂ :=
    (by linarith : μ / 2 ≤ μ).trans (hpoly_step η K₂ hη_pos (hη_le_ε.trans hε_le_invM) hK₂ (by omega))
  have h2_η_ε : η ≤ ε ^ K₂ / K₂ :=
    hpoly_step ε K₂ hε_pos hε_le_invM hK₂ (by omega)
  have h2_ε_p' : ε ≤ p' ^ K₂ / K₂ := by
    have ha : (1 / 1200 : ℝ) ^ M ≤ (1 / 1200 : ℝ) ^ K₂ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hM2
    have hb : (1 / 1200 : ℝ) ^ K₂ ≤ p' ^ K₂ := pow_le_pow_left₀ (by norm_num) hp'_lb K₂
    have h1 : (1 / 1200 : ℝ) ^ M / M ≤ p' ^ K₂ / K₂ :=
      div_le_div₀ (by positivity) (ha.trans hb) (by positivity) (by exact_mod_cast hM2)
    have h2 : ε ≤ (1 / 1200 : ℝ) ^ M / M := by
      refine hε_le_small.trans ?_
      rw [div_pow, one_pow, div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (0 : ℝ) ≤ (1200 : ℝ) ^ M * (M : ℝ) := by positivity
      linarith
    exact h2.trans h1
  have hchernoff : (n : ℝ) ^ 4 * (16 / 27 : ℝ) ^ (Nat.floor (ξ * n) / 2) ≤ (1 / 8 : ℝ) ^ 4 := by
    have hξn_lb : (L : ℝ) ≤ ξ * n := by
      have h1 : (L : ℝ) * (L : ℝ) ^ (8 * M ^ 3) ≤ (n : ℝ) := by
        have hnat : L ^ (8 * M ^ 3 + 1) ≤ L ^ (9 * M ^ 4 + 22) :=
          Nat.pow_le_pow_right hLpos (by
            have h1' : M ^ 3 ≤ M ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
            omega)
        have hnat' : L * L ^ (8 * M ^ 3) ≤ n := by
          simpa [pow_succ'] using hnat.trans hLpow
        exact_mod_cast hnat'
      have h2 := mul_le_mul_of_nonneg_right hξ_lb_L (le_of_lt hn_pos)
      have h3 : (L : ℝ) ≤ 1 / (L : ℝ) ^ (8 * M ^ 3) * (n : ℝ) := by
        rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
        exact h1
      exact h3.trans h2
    have hlog_le_L : 16 * Nat.log 2 n + 68 ≤ L := by
      have h2 : (Nat.log 2 n + 1) ^ 2 ≤ L :=
        (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ K₁ + 2)).trans hLlog
      have hlog10 : 10 ≤ Nat.log 2 n + 1 := by
        have := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega : 2 ^ 9 ≤ n)
        omega
      nlinarith
    have hfl_lb : 4 * Nat.log 2 n + 16 ≤ Nat.floor (ξ * n) / 4 := by
      have h1 : 16 * Nat.log 2 n + 68 ≤ Nat.floor (ξ * n) := hlog_le_L.trans (Nat.le_floor hξn_lb)
      omega
    have h8n_pow : (8 * n) ^ 4 ≤ 2 ^ (Nat.floor (ξ * n) / 4) := by
      have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have h8n : 8 * n ≤ 2 ^ (Nat.log 2 n + 4) := by
        have : 2 ^ (Nat.log 2 n + 4) = 8 * 2 ^ (Nat.log 2 n + 1) := by ring
        omega
      calc (8 * n) ^ 4
          ≤ (2 ^ (Nat.log 2 n + 4)) ^ 4 := Nat.pow_le_pow_left h8n 4
        _ = 2 ^ (4 * Nat.log 2 n + 16) := by rw [← pow_mul]; ring_nf
        _ ≤ 2 ^ (Nat.floor (ξ * n) / 4) := Nat.pow_le_pow_right (by norm_num) hfl_lb
    have h16_27 : (16 / 27 : ℝ) ^ (Nat.floor (ξ * n) / 2) ≤ (1 / 2 : ℝ) ^ (Nat.floor (ξ * n) / 4) := by
      have h2t : 2 * (Nat.floor (ξ * n) / 4) ≤ Nat.floor (ξ * n) / 2 := by omega
      calc (16 / 27 : ℝ) ^ (Nat.floor (ξ * n) / 2)
          ≤ (16 / 27 : ℝ) ^ (2 * (Nat.floor (ξ * n) / 4)) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) h2t
        _ = ((16 / 27 : ℝ) ^ 2) ^ (Nat.floor (ξ * n) / 4) := pow_mul _ 2 _
        _ ≤ (1 / 2 : ℝ) ^ (Nat.floor (ξ * n) / 4) :=
            pow_le_pow_left₀ (by positivity) (by norm_num) _
    have h8nr : ((8 * (n : ℝ)) ^ 4) ≤ (2 : ℝ) ^ (Nat.floor (ξ * n) / 4) := by exact_mod_cast h8n_pow
    have hinv : (1 / 2 : ℝ) ^ (Nat.floor (ξ * n) / 4) ≤ 1 / (8 * (n : ℝ)) ^ 4 := by
      rw [one_div, inv_pow, one_div]
      exact inv_anti₀ (by positivity) h8nr
    calc (n : ℝ) ^ 4 * (16 / 27 : ℝ) ^ (Nat.floor (ξ * n) / 2)
        ≤ (n : ℝ) ^ 4 * (1 / (8 * (n : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left (h16_27.trans hinv) (by positivity)
      _ = (1 / 8 : ℝ) ^ 4 := by field_simp [hn_ne]
  exact ⟨⟨hξ_pos, hμ_pos, hη_pos, hε_pos, hp_pos, hp_le1, hs_pos, hs_lt, hk_pos⟩,
    ⟨hp_mul, hε_mul⟩,
    ⟨h1_n_ξ, h1_ξ_μ, h1_μ_η, h1_η_ε, h1_ε_1, h1_ξ_k, h1_k_log⟩,
    ⟨hp'_pos, hp'_le1, h2_n_ξ, h2_ξ_μ, h2_μ_η, h2_η_ε, h2_ε_p'⟩,
    hchernoff⟩

end Helpers

set_option maxHeartbeats 400000 in
theorem main : H1 → H2 → OMA.R_Arxiv_2001_02665_kotzig_conjecture_large_R1.H1 := by
  classical
  intro h1 h2
  obtain ⟨K₁, hK₁, hNear⟩ := h1
  obtain ⟨K₂, hK₂, hFin⟩ := h2
  let M : ℕ := max K₁ K₂ + 2
  have hEv1 := eventually_const_le_L (max (1200 ^ M * M * 4) 1000)
  have hEv2 := eventually_L_pow_le_self (9 * M ^ 4 + 22)
  have hEv3 := eventually_log_pow_le_L (K₁ + 2)
  have hEv4 : ∀ᶠ n : ℕ in Filter.atTop, 1000 ≤ n := Filter.eventually_atTop.mpr ⟨1000, fun _ h => h⟩
  filter_upwards [hEv1, hEv2, hEv3, hEv4] with n hLbig hLpow hLlog hn1000
  intro T _ hT hcore ⟨S, hScard, hSleaf, hSmatch⟩
  let L : ℕ := 2 ^ Nat.sqrt (Nat.log 2 n)
  let k : ℕ := L ^ 4
  let s : ℕ := n / L ^ 6
  have hL1000 : 1000 ≤ L := le_trans (le_max_right _ _) hLbig
  have hLpos : 0 < L := by omega
  -- Step 1: Trim S to S₀ of exact size s and extract leaf-matching anchors
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := exists_subset_card_eq hScard
  have hS₀_leaf : ∀ x ∈ S₀, T.degree x = 1 := fun x hx => hSleaf x (hS₀_sub hx)
  have hS₀_uniq : ∀ x ∈ S₀, ∃! y : Fin (n + 1), T.Adj x y := fun x hx =>
    degree_eq_one_iff_existsUnique_adj.mp (hS₀_leaf x hx)
  let a : Fin (n + 1) → Fin (n + 1) := fun x =>
    if hx : x ∈ S₀ then Classical.choose (hS₀_uniq x hx) else x
  have ha_adj : ∀ x ∈ S₀, T.Adj x (a x) := fun x hx => by
    simp only [a, hx, ↓reduceDIte]
    exact (Classical.choose_spec (hS₀_uniq x hx)).1
  have ha_uniq : ∀ x ∈ S₀, ∀ y, T.Adj x y → y = a x := fun x hx y hxy => by
    simp only [a, hx, ↓reduceDIte]
    exact (Classical.choose_spec (hS₀_uniq x hx)).2 y hxy
  have ha_out : ∀ x ∈ S₀, a x ∉ S₀ := by
    intro x hx hax
    have hne : x ≠ a x := (ha_adj x hx).ne
    exact (hSmatch x (hS₀_sub hx) (a x) (hS₀_sub hax) hne).1 (ha_adj x hx)
  have ha_inj : Set.InjOn a S₀ := by
    intro x hx y hy heq
    by_contra hne
    exact (hSmatch x (hS₀_sub hx) y (hS₀_sub hy) hne).2 (a x) ⟨ha_adj x hx, heq ▸ ha_adj y hy⟩
  -- Step 2: Core subtree T' on Fin (n + 1 - s) and anchor set U of size s
  have hcard_compl : Fintype.card {v : Fin (n + 1) // v ∉ S₀} = n + 1 - s := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS₀_card]
  let e : Fin (n + 1 - s) ≃ {v : Fin (n + 1) // v ∉ S₀} :=
    (Fintype.equivFinOfCardEq hcard_compl).symm
  let T' : SimpleGraph (Fin (n + 1 - s)) := T.comap (fun i => (e i).val)
  have hs_lt : s < n := Nat.div_lt_self (by omega) (by
    calc 1 < 2 := by norm_num
      _ ≤ L := by omega
      _ ≤ L ^ 6 := Nat.le_self_pow (by omega) L)
  have hT'_tree : T'.IsTree := by
    let Tsub : SimpleGraph {v : Fin (n + 1) // v ∉ S₀} := T.induce {v : Fin (n + 1) | v ∉ S₀}
    have hpre : Tsub.Preconnected := by
      refine hT.connected.preconnected.induce_of_degree_eq_one ?_
      intro w hw
      have hwS : w ∈ S₀ := by simpa using hw
      obtain ⟨u, _, hu⟩ := hS₀_uniq w hwS
      intro x hx y hy
      exact (hu x hx).trans (hu y hy).symm
    have hne : Nonempty {v : Fin (n + 1) // v ∉ S₀} := by
      have : 0 < Fintype.card {v : Fin (n + 1) // v ∉ S₀} := by omega
      exact Fintype.card_pos_iff.mp this
    have hTsub_tree : Tsub.IsTree := ⟨⟨hpre⟩, hT.isAcyclic.induce _⟩
    let iso : T' ≃g Tsub :=
      { toEquiv := e
        map_rel_iff' := Iff.rfl }
    exact iso.isTree_iff.mpr hTsub_tree
  let U : Finset (Fin (n + 1 - s)) := S₀.attach.image fun x => e.symm ⟨a x.val, ha_out x.val x.prop⟩
  have hU_card : U.card = s := by
    rw [card_image_of_injOn, card_attach, hS₀_card]
    intro x _ y _ heq
    apply Subtype.ext
    exact ha_inj x.prop y.prop (congrArg Subtype.val (e.symm.injective heq))
  have hU_mem : ∀ x (hx : x ∈ S₀), e.symm ⟨a x, ha_out x hx⟩ ∈ U := fun x hx =>
    mem_image.mpr ⟨⟨x, hx⟩, mem_attach _ _, rfl⟩
  -- Step 3: Core preservation bound => n / 200 < coreCard ≤ n
  let coreCard := (univ.filter fun w : Fin (n + 1 - s) => ¬ (T'.degree w = 1 ∧ ∃ v, T'.Adj v w ∧
    k ≤ (univ.filter fun u => T'.Adj v u ∧ T'.degree u = 1).card)).card
  have hcore_pres := core_preservation_bound (k := k) T S₀ hS₀_card a ha_uniq e T' (fun _ _ => Iff.rfl)
  have hloss : s * (k + 2) ≤ n / 200 := by
    have h1 : s * L ^ 6 ≤ n := Nat.div_mul_le_self n (L ^ 6)
    have h2 : 200 * (k + 2) ≤ L ^ 6 := by
      have h3 : 200 * L ^ 4 + 400 ≤ 201 * L ^ 4 := by
        have : 1000 ≤ L ^ 4 := le_trans hL1000 (Nat.le_self_pow (by omega) L)
        omega
      have h4 : 201 ≤ L ^ 2 := by nlinarith
      have h5 : 201 * L ^ 4 ≤ L ^ 2 * L ^ 4 := Nat.mul_le_mul_right _ h4
      have h6 : L ^ 2 * L ^ 4 = L ^ 6 := by ring
      change 200 * (L ^ 4 + 2) ≤ L ^ 6
      omega
    have h3 : 200 * (s * (k + 2)) ≤ n := by
      calc 200 * (s * (k + 2)) = s * (200 * (k + 2)) := by ring
        _ ≤ s * L ^ 6 := Nat.mul_le_mul_left s h2
        _ ≤ n := h1
    omega
  have hcore_lb : n / 200 < coreCard := by
    have hcp : (univ.filter fun w : Fin (n + 1) => ¬ (T.degree w = 1 ∧ ∃ v, T.Adj v w ∧
        (2 ^ Nat.sqrt (Nat.log 2 n)) ^ 4 ≤
          (univ.filter fun u => T.Adj v u ∧ T.degree u = 1).card)).card ≤
        coreCard + s * (k + 2) := hcore_pres
    omega
  have hs_pos : 0 < s := by
    have hL20 : L ^ 20 ≤ n := (Nat.pow_le_pow_right hLpos (by omega)).trans hLpow
    have hL6 : L ^ 6 ≤ L ^ 20 := Nat.pow_le_pow_right hLpos (by omega)
    exact Nat.div_pos (hL6.trans hL20) (by positivity)
  have hcore_ub : coreCard ≤ n := by
    have h1 : coreCard ≤ Fintype.card (Fin (n + 1 - s)) := card_le_univ _
    rw [Fintype.card_fin] at h1
    omega
  -- Step 4: Instantiate all polynomial hierarchy & Chernoff bounds
  obtain ⟨⟨hξ_pos, hμ_pos, hη_pos, hε_pos, hp_pos, hp_le1, _, _, hk_pos⟩,
      ⟨hp_mul, hε_mul⟩,
      ⟨h1_n_ξ, h1_ξ_μ, h1_μ_η, h1_η_ε, h1_ε_1, h1_ξ_k, h1_k_log⟩,
      ⟨hp'_pos, hp'_le1, h2_n_ξ, h2_ξ_μ, h2_μ_η, h2_η_ε, h2_ε_p'⟩,
      hchernoff⟩ :=
    params_hierarchy hK₁ hK₂ hn1000 hLbig hLpow hLlog hcore_lb hcore_ub
  let p : ℝ := (coreCard : ℝ) / n
  let ε : ℝ := (s : ℝ) / n
  let η : ℝ := ε ^ M
  let μ : ℝ := η ^ M
  let ξ : ℝ := (μ / 2) ^ M
  let p' : ℝ := (p + ε) / 6
  -- Step 5: Apply H1 (MPS Theorem 2.5) to get (Ω, w, g₀, V, V₀, C, C₀)
  obtain ⟨Ω, hFintype, w, g₀, V, V₀, C, C₀, hw_nn, hw_sum, hdet,
      ⟨E₁, hE₁_prob, hE₁_prop⟩, hV_law, hC_law, hVC₀_law⟩ :=
    hNear n s k p ε η μ ξ hξ_pos hμ_pos hη_pos hε_pos hp_pos hp_le1
      hs_pos hs_lt hk_pos (by omega) hε_mul
      h1_n_ξ h1_ξ_μ h1_μ_η h1_η_ε h1_ε_1 h1_ξ_k h1_k_log
      T' U hT'_tree hU_card hp_mul
  -- Step 6: Lift Ω to Ω' = Ω × (Fin (2n+1) → Bool) × ({c // c ∈ Icc 1 n} → Bool)
  let I := Icc 1 n
  let col (x y : Fin (2 * n + 1)) := min (x - y).val (y - x).val
  let Ω' := Ω × (Fin (2 * n + 1) → Bool) × ({c : ℕ // c ∈ I} → Bool)
  let w' : Ω' → ℝ := fun q => w q.1 / ((2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ n)
  let V' : Ω' → Finset (Fin (2 * n + 1)) := fun q => V q.1
  let V₁ : Ω' → Finset (Fin (2 * n + 1)) := fun q => (V₀ q.1).filter fun v => q.2.1 v = true
  let V₂ : Ω' → Finset (Fin (2 * n + 1)) := fun q => (V₀ q.1).filter fun v => q.2.1 v = false
  let C' : Ω' → Finset ℕ := fun q => C q.1
  let C₀' : Ω' → Finset ℕ := fun q =>
    (C₀ q.1).filter fun c => ∃ hc : c ∈ I, q.2.2 ⟨c, hc⟩ = true
  have hIcard : I.card = n := by simp [I]
  have hcard_bC : Fintype.card ({c : ℕ // c ∈ I} → Bool) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hIcard]
  have hcard_bV : Fintype.card (Fin (2 * n + 1) → Bool) = 2 ^ (2 * n + 1) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hw'_nn : ∀ q : Ω', 0 ≤ w' q := fun q => div_nonneg (hw_nn q.1) (by positivity)
  have hsum_lift : ∀ (P : Ω → Prop) [DecidablePred P],
      ∑ q : Ω' with P q.1, w' q = ∑ ω : Ω with P ω, w ω := by
    intro P _
    rw [sum_filter, sum_filter]
    rw [show (univ : Finset Ω') = univ ×ˢ (univ ×ˢ univ) from by
      rw [univ_product_univ, univ_product_univ]]
    rw [sum_product]
    refine sum_congr rfl fun ω _ => ?_
    by_cases hP : P ω
    · simp only [hP, ↓reduceIte, sum_const, card_product, card_univ, hcard_bV, hcard_bC,
        nsmul_eq_mul, w']
      push_cast
      have hpos : (2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [hpos]
    · simp [hP]
  have hw'_sum : ∑ q : Ω', w' q = 1 := by
    have h := hsum_lift (fun _ : Ω => True)
    simp only [filter_true] at h
    rw [h, hw_sum]
  have hV'_law : ∀ A : Finset (Fin (2 * n + 1)),
      ∑ q : Ω' with V' q = A, w' q =
        p' ^ A.card * (1 - p') ^ (2 * n + 1 - A.card) := fun A => by
    rw [hsum_lift (fun ω => V ω = A), hV_law A]
  have hC'_law : ∀ B ⊆ I,
      ∑ q : Ω' with C' q = B, w' q =
        ((1 - η) * ε) ^ B.card * (1 - (1 - η) * ε) ^ (n - B.card) := fun B hB => by
    rw [hsum_lift (fun ω => C ω = B), hC_law B hB]
  have hV₁C₀'_law : ∀ (A : Finset (Fin (2 * n + 1))) (B : Finset ℕ), B ⊆ I →
      ∑ q : Ω' with V₁ q = A ∧ C₀' q = B, w' q =
        ((μ / 2) ^ A.card * (1 - μ / 2) ^ (2 * n + 1 - A.card)) *
        ((μ / 2) ^ B.card * (1 - μ / 2) ^ (n - B.card)) := fun A B hB =>
    thin_joint_indep w V₀ C₀ μ (fun ω => (hdet ω).2.2.2.1) hVC₀_law A B hB
  have hdet' : ∀ q : Ω',
      Disjoint (V' q) (V₁ q) ∧ C' q ⊆ I ∧ C₀' q ⊆ I ∧ Disjoint (C' q) (C₀' q) := fun q =>
    ⟨Disjoint.mono_right (filter_subset _ _) (hdet q.1).1,
     (hdet q.1).2.2.1,
     (filter_subset _ _).trans (hdet q.1).2.2.2.1,
     Disjoint.mono_right (filter_subset _ _) (hdet q.1).2.2.2.2.1⟩
  -- Step 7: Apply H2 (MPS Lemma 2.6) on the lifted probability space Ω'
  obtain ⟨E₂, hE₂_prob, hE₂_prop⟩ :=
    hFin n s p' ε η (μ / 2) (ξ / 8)
      (by positivity) (by positivity) hη_pos hε_pos hp'_pos hp'_le1 (by omega) hε_mul
      h2_n_ξ h2_ξ_μ h2_μ_η h2_η_ε h2_ε_p'
      Ω' w' V' V₁ C' C₀' hw'_nn hw'_sum hdet' hV'_law hC'_law hV₁C₀'_law
  -- Step 8: MPS Lemma 3.14 — prove lifted event E₁' has weight ≥ (3/4)*(7/8) = 21/32
  let E₁' : Finset Ω' := univ.filter fun q : Ω' =>
    q.1 ∈ E₁ ∧ ∀ c ∈ I, (ξ / 8) * n ≤ (((U.image (g₀ q.1) ×ˢ V₂ q).filter
      fun a => col a.1 a.2 = c).card : ℝ)
  have hE₁'_prob : (21 / 32 : ℝ) ≤ ∑ q ∈ E₁', w' q := by
    have hsum_eq : ∑ q ∈ E₁', w' q =
        ∑ ω ∈ E₁, w ω * (((univ.filter fun bV : Fin (2 * n + 1) → Bool =>
          ∀ c ∈ I, (ξ / 8) * n ≤ (((U.image (g₀ ω) ×ˢ ((V₀ ω).filter fun v => bV v = false)).filter
            fun a => col a.1 a.2 = c).card : ℝ)).card : ℝ) / (2 : ℝ) ^ (2 * n + 1)) := by
      have hE₁'_eq : E₁' = E₁.biUnion fun ω =>
          ((univ.filter fun bV : Fin (2 * n + 1) → Bool =>
            ∀ c ∈ I, (ξ / 8) * n ≤ (((U.image (g₀ ω) ×ˢ ((V₀ ω).filter fun v => bV v = false)).filter
              fun a => col a.1 a.2 = c).card : ℝ)) ×ˢ (univ : Finset ({c : ℕ // c ∈ I} → Bool))).image
            fun bc => (ω, bc) := by
        ext ⟨ω, bV, bC⟩
        simp only [E₁', V₂, mem_filter, mem_univ, true_and, mem_biUnion, mem_image, mem_product]
        constructor
        · rintro ⟨hω, hrep⟩
          exact ⟨ω, hω, (bV, bC), ⟨hrep, trivial⟩, rfl⟩
        · rintro ⟨ω', hω', ⟨bV', bC'⟩, ⟨hrep, _⟩, heq⟩
          cases heq
          exact ⟨hω', hrep⟩
      rw [hE₁'_eq, sum_biUnion]
      · refine sum_congr rfl fun ω _ => ?_
        rw [sum_image]
        · simp only [sum_const, card_product, card_univ, hcard_bC, nsmul_eq_mul, w']
          push_cast
          have hkey : ∀ (a b c d : ℝ), c ≠ 0 → d ≠ 0 → a * c * (b / (d * c)) = b * (a / d) :=
            fun a b c d hc hd => by field_simp [hc, hd]
          exact hkey _ _ _ _ (by positivity) (by positivity)
        · intro x _ y _ heq
          exact (Prod.mk.inj heq).2
      · intro ω₁ _ ω₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro q h1 h2
        obtain ⟨_, _, rfl⟩ := mem_image.mp h1
        obtain ⟨_, _, heq⟩ := mem_image.mp h2
        exact hne (congrArg Prod.fst heq).symm
    rw [hsum_eq]
    calc (21 / 32 : ℝ) = (3 / 4 : ℝ) * (7 / 8 : ℝ) := by norm_num
      _ ≤ (∑ ω ∈ E₁, w ω) * (7 / 8 : ℝ) := by linarith only [hE₁_prob]
      _ = ∑ ω ∈ E₁, w ω * (7 / 8 : ℝ) := sum_mul _ _ _
      _ ≤ ∑ ω ∈ E₁, w ω * (((univ.filter fun bV : Fin (2 * n + 1) → Bool =>
            ∀ c ∈ I, (ξ / 8) * n ≤ (((U.image (g₀ ω) ×ˢ ((V₀ ω).filter fun v => bV v = false)).filter
              fun a => col a.1 a.2 = c).card : ℝ)).card : ℝ) / (2 : ℝ) ^ (2 * n + 1)) := by
          refine sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left ?_ (hw_nn ω)
          have hrep := repletion_thinning_prob (by omega : 0 < n) (U.image (g₀ ω)) (V₀ ω) (ξ * n)
            (by positivity) (hE₁_prop ω hω).2.2 hchernoff
          have hdiv_eq : ξ * n / 8 = (ξ / 8) * n := by ring
          simpa [I, col, hdiv_eq] using hrep
  -- Step 9: Finite union bound => extract deterministic witness q* ∈ E₁' ∩ E₂
  have hinter_pos : 0 < ∑ q ∈ E₁' ∩ E₂, w' q := by
    have hui : ∑ q ∈ E₁' ∪ E₂, w' q + ∑ q ∈ E₁' ∩ E₂, w' q = ∑ q ∈ E₁', w' q + ∑ q ∈ E₂, w' q :=
      sum_union_inter
    have hu_le : ∑ q ∈ E₁' ∪ E₂, w' q ≤ 1 := by
      rw [← hw'_sum]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun q _ _ => hw'_nn q
    linarith
  have hinter_ne : (E₁' ∩ E₂).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty.mp hemp, sum_empty] at hinter_pos
    exact lt_irrefl 0 hinter_pos
  obtain ⟨q, hq⟩ := hinter_ne
  have hq1 : q ∈ E₁' := (mem_inter.mp hq).1
  have hq2 : q ∈ E₂ := (mem_inter.mp hq).2
  have hqE₁ : q.1 ∈ E₁ := (mem_filter.mp hq1).2.1
  have hq_rep : ∀ c ∈ I, (ξ / 8) * n ≤ (((U.image (g₀ q.1) ×ˢ V₂ q).filter
      fun a => col a.1 a.2 = c).card : ℝ) := (mem_filter.mp hq1).2.2
  obtain ⟨hg₀_inj, hg₀_rain, _⟩ := hE₁_prop q.1 hqE₁
  -- Step 10: Instantiate E₂ on X = U.image (g₀ q.1), Z = V₂ q, D = I \ C_used(g₀ q.1)
  let X := U.image (g₀ q.1)
  let Z := V₂ q
  let colE : Sym2 (Fin (n + 1 - s)) → ℕ :=
    Sym2.lift ⟨fun u v => col (g₀ q.1 u) (g₀ q.1 v), fun u v => min_comm _ _⟩
  let C_used := T'.edgeFinset.image colE
  let D := I \ C_used
  have hX_card : X.card = s := by
    rw [card_image_of_injective _ hg₀_inj, hU_card]
  have hXZ_disj : Disjoint X Z := by
    have h1 : Disjoint (V q.1 ∪ V₀ q.1) (univ.image (g₀ q.1)) := (hdet q.1).2.1
    exact Disjoint.mono (image_subset_image (subset_univ U))
      ((filter_subset _ _).trans subset_union_right) h1.symm
  have hXZ_VV₁ : Disjoint (X ∪ Z) (V' q ∪ V₁ q) := by
    rw [disjoint_union_left]
    refine ⟨?_, ?_⟩
    · have h1 : Disjoint (V q.1 ∪ V₀ q.1) (univ.image (g₀ q.1)) := (hdet q.1).2.1
      exact Disjoint.mono (image_subset_image (subset_univ U))
        (union_subset_union_right (filter_subset _ _)) h1.symm
    · rw [disjoint_union_right]
      refine ⟨Disjoint.mono_left (filter_subset _ _) (hdet q.1).1.symm, ?_⟩
      rw [Finset.disjoint_left]
      intro v hv2 hv1
      have h1 := (mem_filter.mp hv2).2
      have h2 := (mem_filter.mp hv1).2
      rw [h1] at h2
      exact Bool.false_ne_true h2
  have hC_used_sub : C_used ⊆ I := by
    intro c hc
    obtain ⟨ed, hed, rfl⟩ := mem_image.mp hc
    induction ed using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at hed
      exact nd_col_mem_Icc (fun h => hed.ne (hg₀_inj h))
  have hC_used_card : C_used.card = n - s := by
    have hinj : Set.InjOn colE T'.edgeFinset := by
      intro e₁ he₁ e₂ he₂ heq
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          simp only [mem_coe, mem_edgeFinset, mem_edgeSet] at he₁ he₂
          exact hg₀_rain u₁ v₁ u₂ v₂ he₁ he₂ heq
    rw [card_image_of_injOn hinj]
    have hte := hT'_tree.card_edgeFinset
    rw [Fintype.card_fin] at hte
    omega
  have hD_sub : D ⊆ I := sdiff_subset
  have hD_card : D.card = s := by
    rw [card_sdiff_of_subset hC_used_sub, hIcard, hC_used_card]
    omega
  have hCC₀_D : C' q ∪ C₀' q ⊆ D := by
    intro c hc
    have hcI : c ∈ I := by
      rcases mem_union.mp hc with hc1 | hc2
      · exact (hdet' q).2.1 hc1
      · exact (hdet' q).2.2.1 hc2
    refine mem_sdiff.mpr ⟨hcI, ?_⟩
    intro hcu
    obtain ⟨ed, hed, hceq⟩ := mem_image.mp hcu
    induction ed using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at hed
      have hc_in : c ∈ C q.1 ∪ C₀ q.1 := by
        rcases mem_union.mp hc with hc1 | hc2
        · exact mem_union_left _ hc1
        · exact mem_union_right _ (filter_subset _ _ hc2)
      have hnot := (hdet q.1).2.2.2.2.2 u v hed
      change colE s(u, v) ∉ C q.1 ∪ C₀ q.1 at hnot
      rw [hceq] at hnot
      exact hnot hc_in
  obtain ⟨m, hm_tgt, hm_inj, hm_colD, hm_rain⟩ :=
    hE₂_prop q hq2 X Z D hXZ_disj hXZ_VV₁ hX_card hq_rep hD_sub hD_card hCC₀_D
  -- Step 11: Glue core embedding g₀ q.1 and leaf matching m into full rainbow embedding of T
  refine glue_rainbow_embedding T S₀ a ha_uniq ha_out ha_inj e (g₀ q.1)
    hg₀_inj hg₀_rain U hU_mem m ?_ hm_inj ?_ hm_rain
  · intro w hw hmem
    have hmt : m w ∈ V q.1 ∪ V₀ q.1 := by
      have h1 := hm_tgt w hw
      rcases mem_union.mp h1 with h12 | h3
      · rcases mem_union.mp h12 with h1' | h2'
        · exact mem_union_left _ h1'
        · exact mem_union_right _ (filter_subset _ _ h2')
      · exact mem_union_right _ (filter_subset _ _ h3)
    exact Finset.disjoint_left.mp (hdet q.1).2.1 hmt hmem
  · intro w hw u v huv heq
    have hmemD : col w (m w) ∈ D := hm_colD w hw
    have hmemU : col (g₀ q.1 u) (g₀ q.1 v) ∈ C_used :=
      mem_image.mpr ⟨s(u, v), (SimpleGraph.mem_edgeFinset (G := T')).mpr huv, rfl⟩
    have heq' : col w (m w) = col (g₀ q.1 u) (g₀ q.1 v) := heq
    exact (mem_sdiff.mp hmemD).2 (heq'.symm ▸ hmemU)

end OMA.R_Arxiv_2001_02665_kotzig_conjecture_large_R1_H1_R2

