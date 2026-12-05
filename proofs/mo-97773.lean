import OMAStatements.S_mo_97773
import Mathlib

/-
The answer is yes, in a strong form: there is a partition `K_1, ..., K_n` of `G` with
`μ_j(K_i) = 1/n` for all `i` and `j` (so every inequality of the question holds with equality).
The hypothesis that the means are distinct is not used. The argument is ours; it is an elementary
form of the Lyapunov convexity theorem for finitely additive measures on a power set, which is the
step the answer on the page leaves open.

Write `ν_j(A) = μ_j(A)` for the value of `μ_j` on the indicator of `A`. Each `ν_j` is a finitely
additive probability measure on all subsets of `G`, invariant under left translation
(`onSet_nonneg`, `onSet_union`, `onSet_univ`, `onSet_smul`).

1. Small pieces (`small_chOf`). Let `N ≥ 1` and pick `N` distinct elements of `G` (`G` is
   infinite). By Zorn's lemma there is a maximal set `P` whose translates `a P` by these elements
   are pairwise disjoint. Then `N ν_j(P) ≤ 1`, and by maximality `G` is covered by `P` and the
   finitely many translates `a⁻¹ b P`. So `G` has finite covers by sets of measure `≤ 1/N` for all
   `ν_j` at once.
2. Rounding (`round`). If `v_1, ..., v_M ∈ ℝ^n` and `x ∈ [0,1]^M`, there is `z ∈ [0,1]^M` with
   `∑ z_i v_i = ∑ x_i v_i` and at most `n` coordinates different from `0` and `1`: as long as more
   than `n` coordinates are fractional, the corresponding vectors are linearly dependent, and one
   moves along a dependency until a coordinate reaches `0` or `1`.
3. One step (`step`). Call a vector `p ∈ ℝ^n` a fractional value of a set `Y` (`Rep`) if
   `p_j = ∑_i x_i ν_j(W_i)` for a finite partition `(W_i)` of `Y` and coefficients `x_i ∈ [0,1]`.
   Refine the partition by a cover with small pieces and round: one gets `P, Y' ⊆ Y` disjoint with
   `p_j = ν_j(P) + p'_j`, where `p'` is a fractional value of `Y'`, and `Y'` is a union of at most
   `n` small pieces, so `ν_j(Y') ≤ δ`.
4. Exact splitting (`split`). Starting from `Y` and `p = t ν(Y)` and iterating step 3 with
   `δ → 0` gives disjoint sets `P_0, P_1, ...` and remainders `Y_k`. For `A = ⋃ P_k`, finite
   additivity and monotonicity give `p_j - ν_j(Y_k) ≤ ν_j(A) ≤ p_j + ν_j(Y_k)` for all `k`, hence
   `ν_j(A) = t ν_j(Y)` for all `j`.
5. Equal division (`equi`). Cutting off a `1/(m+1)` share and recursing gives a partition of `G`
   into `n` sets with `ν_j(K_i) = 1/n` for all `i, j`. These sets are not empty because the empty
   set has measure `0`.
-/

namespace OMA.Aux97773

open Finset

universe u

/-- A finite family of finitely additive nonnegative set functions on all subsets of `X`. -/
structure Ch (X : Type u) (n : ℕ) where
  ν : Fin n → Set X → ℝ
  nonneg : ∀ j A, 0 ≤ ν j A
  add : ∀ j A B, Disjoint A B → ν j (A ∪ B) = ν j A + ν j B

namespace Ch

variable {X : Type u} {n : ℕ} (c : Ch X n)

lemma empty (j : Fin n) : c.ν j ∅ = 0 := by
  have h := c.add j ∅ ∅ (Set.disjoint_empty _)
  rw [Set.union_empty] at h
  linarith

lemma mono (j : Fin n) {A B : Set X} (h : A ⊆ B) : c.ν j A ≤ c.ν j B := by
  have h1 := c.add j A (B \ A) Set.disjoint_sdiff_right
  rw [Set.union_sdiff_cancel h] at h1
  have := c.nonneg j (B \ A)
  linarith

lemma union_le (j : Fin n) (A B : Set X) : c.ν j (A ∪ B) ≤ c.ν j A + c.ν j B := by
  have h1 := c.add j A (B \ A) Set.disjoint_sdiff_right
  rw [Set.union_sdiff_self] at h1
  have := c.mono j (Set.sdiff_subset : B \ A ⊆ B)
  linarith

lemma sdiff (j : Fin n) {A B : Set X} (h : A ⊆ B) : c.ν j (B \ A) = c.ν j B - c.ν j A := by
  have h1 := c.add j A (B \ A) Set.disjoint_sdiff_right
  rw [Set.union_sdiff_cancel h] at h1
  linarith

lemma biUnion {ι : Type*} (j : Fin n) (s : Finset ι) (A : ι → Set X)
    (hd : ∀ i ∈ s, ∀ i' ∈ s, i ≠ i' → Disjoint (A i) (A i')) :
    c.ν j (⋃ i ∈ s, A i) = ∑ i ∈ s, c.ν j (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [c.empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, c.add, ih, Finset.sum_insert ha]
    · intro i hi i' hi' hne
      exact hd i (mem_insert_of_mem hi) i' (mem_insert_of_mem hi') hne
    · rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hd a (mem_insert_self a s) i (mem_insert_of_mem hi) (by rintro rfl; exact ha hi)

lemma iUnion {ι : Type*} [Fintype ι] (j : Fin n) (A : ι → Set X)
    (hd : ∀ i i', i ≠ i' → Disjoint (A i) (A i')) :
    c.ν j (⋃ i, A i) = ∑ i, c.ν j (A i) := by
  have := c.biUnion j Finset.univ A (fun i _ i' _ h => hd i i' h)
  simpa using this

end Ch

/-- Rounding: a fractional combination of vectors in `ℝ^n` can be replaced by one with the same
value and at most `n` coefficients different from `0` and `1`. -/
lemma round_aux {ι : Type u} [Fintype ι] [DecidableEq ι] {n : ℕ} (v : ι → Fin n → ℝ) :
    ∀ (k : ℕ) (x : ι → ℝ), (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
      (univ.filter fun i => x i ≠ 0 ∧ x i ≠ 1).card ≤ k →
      ∃ z : ι → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧ (∑ i, z i • v i = ∑ i, x i • v i) ∧
        (univ.filter fun i => z i ≠ 0 ∧ z i ≠ 1).card ≤ n := by
  intro k
  induction k with
  | zero =>
    intro x hx hk
    exact ⟨x, hx, rfl, le_trans hk (Nat.zero_le n)⟩
  | succ k ih =>
    intro x hx hk
    by_cases hn : (univ.filter fun i => x i ≠ 0 ∧ x i ≠ 1).card ≤ n
    · exact ⟨x, hx, rfl, hn⟩
    push Not at hn
    set F := univ.filter fun i => x i ≠ 0 ∧ x i ≠ 1 with hF
    have hdep : ¬ LinearIndependent ℝ (fun i : F => v i) := by
      intro hli
      have h1 := hli.fintype_card_le_finrank
      rw [Fintype.card_coe, Module.finrank_fin_fun] at h1
      omega
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨g, hg, i0, hi0⟩ := hdep
    let c : ι → ℝ := fun i => if h : i ∈ F then g ⟨i, h⟩ else 0
    have hc0 : ∀ i, i ∉ F → c i = 0 := fun i hi => by simp [c, hi]
    have hcF : ∀ i, c i ≠ 0 → i ∈ F := fun i hi => by
      by_contra h
      exact hi (hc0 i h)
    have hcsum : ∑ i, c i • v i = 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ F) (fun i _ hi => by simp [hc0 i hi]),
        ← Finset.sum_coe_sort F, ← hg]
      apply Finset.sum_congr rfl
      intro i _
      simp [c, i.2]
    let T := univ.filter fun i => c i ≠ 0
    have hT : T.Nonempty := ⟨i0, by simp [T, c, i0.2, hi0]⟩
    let b : ι → ℝ := fun i => if 0 < c i then (1 - x i) / c i else x i / (- c i)
    obtain ⟨i1, hi1T, hi1⟩ := T.exists_min_image b hT
    have hfrac : ∀ i, i ∈ F → 0 < x i ∧ x i < 1 := by
      intro i hi
      simp only [hF, mem_filter, mem_univ, true_and] at hi
      exact ⟨lt_of_le_of_ne (hx i).1 (Ne.symm hi.1), lt_of_le_of_ne (hx i).2 hi.2⟩
    have hbpos : ∀ i, c i ≠ 0 → 0 < b i := by
      intro i hi
      have hf := hfrac i (hcF i hi)
      by_cases hpos : 0 < c i
      · simp only [b, hpos, if_true]
        exact div_pos (by linarith) hpos
      · have hneg : c i < 0 := lt_of_le_of_ne (not_lt.mp hpos) hi
        simp only [b, hpos, if_false]
        exact div_pos hf.1 (by linarith)
    have hc1 : c i1 ≠ 0 := by simpa [T] using hi1T
    have hs0 : 0 < b i1 := hbpos i1 hc1
    let z : ι → ℝ := fun i => x i + b i1 * c i
    have hzb : ∀ i, 0 ≤ z i ∧ z i ≤ 1 := by
      intro i
      by_cases hi : c i = 0
      · simp only [z, hi, mul_zero, add_zero]
        exact hx i
      · have hf := hfrac i (hcF i hi)
        have hle : b i1 ≤ b i := hi1 i (by simp [T, hi])
        by_cases hpos : 0 < c i
        · have hb : b i = (1 - x i) / c i := by simp [b, hpos]
          have h2 : b i1 * c i ≤ 1 - x i := by
            calc b i1 * c i ≤ b i * c i := mul_le_mul_of_nonneg_right hle hpos.le
              _ = 1 - x i := by rw [hb]; field_simp
          have h3 : 0 ≤ b i1 * c i := mul_nonneg hs0.le hpos.le
          simp only [z]
          constructor <;> linarith
        · have hneg : c i < 0 := lt_of_le_of_ne (not_lt.mp hpos) hi
          have hb : b i = x i / (- c i) := by simp [b, hpos]
          have h2 : b i1 * (- c i) ≤ x i := by
            calc b i1 * (- c i) ≤ b i * (- c i) :=
                  mul_le_mul_of_nonneg_right hle (by linarith)
              _ = x i := by rw [hb]; field_simp
          have h3 : 0 ≤ b i1 * (- c i) := mul_nonneg hs0.le (by linarith)
          simp only [z]
          constructor <;> nlinarith
    have hzsum : ∑ i, z i • v i = ∑ i, x i • v i := by
      have : ∑ i, z i • v i = ∑ i, x i • v i + b i1 • ∑ i, c i • v i := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [z, add_smul, mul_smul]
      rw [this, hcsum, smul_zero, add_zero]
    have hz1 : z i1 = 0 ∨ z i1 = 1 := by
      by_cases hpos : 0 < c i1
      · right
        have hb : b i1 = (1 - x i1) / c i1 := by simp [b, hpos]
        simp only [z]
        rw [hb]
        field_simp
        ring
      · left
        have hneg : c i1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc1
        have hb : b i1 = x i1 / (- c i1) := by simp [b, hpos]
        simp only [z]
        rw [hb]
        field_simp
        ring
    have hsub : (univ.filter fun i => z i ≠ 0 ∧ z i ≠ 1) ⊆ F.erase i1 := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro rfl
        rcases hz1 with h | h
        · exact hi.1 h
        · exact hi.2 h
      · by_contra hiF
        have : z i = x i := by simp [z, hc0 i hiF]
        rw [this] at hi
        exact hiF (by simp [hF, hi])
    have hcard : (univ.filter fun i => z i ≠ 0 ∧ z i ≠ 1).card ≤ k := by
      have h1 := Finset.card_le_card hsub
      have h2 : (F.erase i1).card = F.card - 1 := Finset.card_erase_of_mem (hcF i1 hc1)
      omega
    obtain ⟨z', hz', hz'sum, hz'card⟩ := ih z hzb hcard
    exact ⟨z', hz', hz'sum.trans hzsum, hz'card⟩

lemma round {ι : Type u} [Fintype ι] [DecidableEq ι] {n : ℕ} (v : ι → Fin n → ℝ)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ z : ι → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧ (∑ i, z i • v i = ∑ i, x i • v i) ∧
      (univ.filter fun i => z i ≠ 0 ∧ z i ≠ 1).card ≤ n :=
  round_aux v _ x hx le_rfl


variable {X : Type u} {n : ℕ}

/-- `p` is a fractional value of `Y`: a finite partition of `Y` with a coefficient in `[0,1]` on
each piece, whose weighted measures add up to `p`. -/
def Rep (c : Ch X n) (Y : Set X) (p : Fin n → ℝ) : Prop :=
  ∃ (ι : Type u) (_ : Fintype ι) (W : ι → Set X) (x : ι → ℝ),
    (∀ i i', i ≠ i' → Disjoint (W i) (W i')) ∧ (⋃ i, W i) = Y ∧ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
    ∀ j, p j = ∑ i, x i * c.ν j (W i)

/-- Strong continuity: finite covers by sets that are small for every measure of the family. -/
def Small (c : Ch X n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (κ : Type u) (_ : Fintype κ) (C : κ → Set X),
    (⋃ k, C k) = Set.univ ∧ ∀ k j, c.ν j (C k) < ε

lemma Rep.nonneg {c : Ch X n} {Y : Set X} {p : Fin n → ℝ} (h : Rep c Y p) (j : Fin n) :
    0 ≤ p j := by
  obtain ⟨ι, _, W, x, -, -, hx, hp⟩ := h
  rw [hp]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i).1 (c.nonneg j _)

lemma Rep.le {c : Ch X n} {Y : Set X} {p : Fin n → ℝ} (h : Rep c Y p) (j : Fin n) :
    p j ≤ c.ν j Y := by
  obtain ⟨ι, _, W, x, hd, hu, hx, hp⟩ := h
  rw [hp, ← hu, c.iUnion j W hd]
  apply Finset.sum_le_sum
  intro i _
  have := c.nonneg j (W i)
  nlinarith [(hx i).2]

lemma step (c : Ch X n) (hs : Small c) {Y : Set X} {p : Fin n → ℝ} (hr : Rep c Y p)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (P Y' : Set X) (p' : Fin n → ℝ), P ⊆ Y ∧ Y' ⊆ Y ∧ Disjoint P Y' ∧ Rep c Y' p' ∧
      (∀ j, p j = c.ν j P + p' j) ∧ ∀ j, c.ν j Y' ≤ δ := by
  classical
  obtain ⟨ι, _, W, x, hWd, hWu, hx, hp⟩ := hr
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨κ, _, C, hCu, hCs⟩ := hs (δ / (n + 1)) (div_pos hδ hn1)
  obtain ⟨D, hDle, hDsup, hDd⟩ := Fintype.exists_disjointed_le C
  have hDu : (⋃ k, D k) = Set.univ := by
    have h1 : (⋃ k, D k) = Finset.univ.sup D := by
      rw [Finset.sup_univ_eq_iSup]; rfl
    have h2 : (⋃ k, C k) = Finset.univ.sup C := by
      rw [Finset.sup_univ_eq_iSup]; rfl
    rw [h1, hDsup, ← h2, hCu]
  let V : ι × κ → Set X := fun k => W k.1 ∩ D k.2
  have hVd : ∀ k k', k ≠ k' → Disjoint (V k) (V k') := by
    intro k k' hne
    by_cases h1 : k.1 = k'.1
    · have h2 : k.2 ≠ k'.2 := fun h2 => hne (Prod.ext h1 h2)
      exact (hDd h2).mono Set.inter_subset_right Set.inter_subset_right
    · exact (hWd _ _ h1).mono Set.inter_subset_left Set.inter_subset_left
  have hVsub : ∀ k, V k ⊆ Y := fun k => by
    rw [← hWu]
    exact Set.inter_subset_left.trans (Set.subset_iUnion W k.1)
  have hWsum : ∀ j a, c.ν j (W a) = ∑ b, c.ν j (W a ∩ D b) := by
    intro j a
    rw [← c.iUnion j (fun b => W a ∩ D b)
      (fun b b' hb => (hDd hb).mono Set.inter_subset_right Set.inter_subset_right),
      ← Set.inter_iUnion, hDu, Set.inter_univ]
  have hVsmall : ∀ k j, c.ν j (V k) ≤ δ / (n + 1) := by
    intro k j
    have h1 : c.ν j (V k) ≤ c.ν j (C k.2) :=
      c.mono j (Set.inter_subset_right.trans (hDle k.2))
    exact h1.trans (hCs k.2 j).le
  let v : ι × κ → Fin n → ℝ := fun k j => c.ν j (V k)
  obtain ⟨z, hz, hzsum, hzcard⟩ := round v (fun k => x k.1) (fun k => hx k.1)
  set F := univ.filter fun k => z k ≠ 0 ∧ z k ≠ 1 with hF
  set S1 := univ.filter fun k => z k = 1 with hS1
  have hpz : ∀ j, p j = ∑ k, z k * c.ν j (V k) := by
    intro j
    have h1 := congrFun hzsum j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v] at h1
    rw [h1, hp j, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [hWsum j a, Finset.mul_sum]
  refine ⟨⋃ k ∈ S1, V k, ⋃ k ∈ F, V k, fun j => ∑ k ∈ F, z k * c.ν j (V k), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Set.iUnion₂_subset fun k _ => hVsub k
  · exact Set.iUnion₂_subset fun k _ => hVsub k
  · rw [Set.disjoint_iUnion₂_left]
    intro k hk
    rw [Set.disjoint_iUnion₂_right]
    intro k' hk'
    apply hVd
    rintro rfl
    simp only [hS1, hF, mem_filter, mem_univ, true_and] at hk hk'
    exact hk'.2 hk
  · refine ⟨F, inferInstance, fun k => V k, fun k => z k, ?_, ?_, fun k => hz k, ?_⟩
    · intro k k' hne
      exact hVd _ _ (fun h => hne (Subtype.ext h))
    · ext y
      simp only [Set.mem_iUnion, Subtype.exists, exists_prop]
    · intro j
      exact (Finset.sum_coe_sort F fun k => z k * c.ν j (V k)).symm
  · intro j
    rw [hpz j, c.biUnion j S1 V (fun k _ k' _ h => hVd k k' h),
      ← Finset.sum_filter_add_sum_filter_not univ (fun k => z k ≠ 0 ∧ z k ≠ 1), add_comm]
    congr 1
    rw [hS1, Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h1 : z k = 1
    · simp [h1]
    · by_cases h0 : z k = 0
      · simp [h0]
      · simp [h0, h1]
  · intro j
    rw [c.biUnion j F V (fun k _ k' _ h => hVd k k' h)]
    have h1 : ∑ k ∈ F, c.ν j (V k) ≤ ∑ _k ∈ F, δ / (n + 1) :=
      Finset.sum_le_sum fun k _ => hVsmall k j
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (F.card : ℝ) ≤ n := by exact_mod_cast hzcard
    have h3 : (F.card : ℝ) * (δ / (n + 1)) ≤ n * (δ / (n + 1)) :=
      mul_le_mul_of_nonneg_right h2 (div_pos hδ hn1).le
    have h4 : (n : ℝ) * (δ / (n + 1)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ hn1]
      nlinarith
    linarith


lemma split (c : Ch X n) (hs : Small c) (Y : Set X) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ A, A ⊆ Y ∧ ∀ j, c.ν j A = t * c.ν j Y := by
  classical
  have H : ∀ (s : {s : Set X × (Fin n → ℝ) // Rep c s.1 s.2}) (k : ℕ),
      ∃ (P : Set X) (s' : {s : Set X × (Fin n → ℝ) // Rep c s.1 s.2}),
        P ⊆ s.1.1 ∧ s'.1.1 ⊆ s.1.1 ∧ Disjoint P s'.1.1 ∧
        (∀ j, s.1.2 j = c.ν j P + s'.1.2 j) ∧ ∀ j, c.ν j s'.1.1 ≤ 1 / ((k : ℝ) + 1) := by
    intro s k
    obtain ⟨P, Y', p', h1, h2, h3, h4, h5, h6⟩ :=
      step c hs s.2 (δ := 1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨P, ⟨(Y', p'), h4⟩, h1, h2, h3, h5, h6⟩
  choose fP fS h1 h2 h3 h4 h5 using H
  have hrep0 : Rep c Y (fun j => t * c.ν j Y) :=
    ⟨PUnit, inferInstance, fun _ => Y, fun _ => t,
      fun i i' h => absurd (Subsingleton.elim i i') h, Set.iUnion_const Y,
      fun _ => ⟨ht0, ht1⟩, fun j => by simp⟩
  let s0 : {s : Set X × (Fin n → ℝ) // Rep c s.1 s.2} := ⟨(Y, fun j => t * c.ν j Y), hrep0⟩
  let seq : ℕ → {s : Set X × (Fin n → ℝ) // Rep c s.1 s.2} :=
    fun k => Nat.rec s0 (fun k s => fS s k) k
  let Yk : ℕ → Set X := fun k => (seq k).1.1
  let pk : ℕ → Fin n → ℝ := fun k => (seq k).1.2
  let Pk : ℕ → Set X := fun k => fP (seq k) k
  have hY : ∀ k, Yk (k + 1) ⊆ Yk k := fun k => h2 (seq k) k
  have hYanti : ∀ k m, k ≤ m → Yk m ⊆ Yk k := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact subset_rfl
    | succ m _ ih => exact (hY m).trans ih
  have hPY : ∀ k, Pk k ⊆ Yk k := fun k => h1 (seq k) k
  have hPd : ∀ k, Disjoint (Pk k) (Yk (k + 1)) := fun k => h3 (seq k) k
  have hpk : ∀ k j, pk k j = c.ν j (Pk k) + pk (k + 1) j := fun k j => h4 (seq k) k j
  have hYs : ∀ k j, c.ν j (Yk (k + 1)) ≤ 1 / ((k : ℝ) + 1) := fun k j => h5 (seq k) k j
  have hrep : ∀ k, Rep c (Yk k) (pk k) := fun k => (seq k).2
  refine ⟨⋃ k, Pk k, ?_, ?_⟩
  · exact Set.iUnion_subset fun k => (hPY k).trans (hYanti 0 k (Nat.zero_le k))
  · intro j
    have hPdis : ∀ k k', k ≠ k' → Disjoint (Pk k) (Pk k') := by
      intro k k' hne
      wlog hlt : k < k' generalizing k k'
      · exact (this k' k hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
      exact (hPd k).mono_right ((hPY k').trans (hYanti (k + 1) k' hlt))
    have hB : ∀ K, c.ν j (⋃ k ∈ Finset.range K, Pk k) = pk 0 j - pk K j := by
      intro K
      rw [c.biUnion j _ Pk (fun k _ k' _ h => hPdis k k' h)]
      induction K with
      | zero => simp
      | succ K ih => rw [Finset.sum_range_succ, ih, hpk K j]; ring
    have hlow : ∀ K, pk 0 j - c.ν j (Yk K) ≤ c.ν j (⋃ k, Pk k) := by
      intro K
      have h := c.mono j (show (⋃ k ∈ Finset.range K, Pk k) ⊆ ⋃ k, Pk k from
        Set.iUnion₂_subset fun k _ => Set.subset_iUnion Pk k)
      rw [hB K] at h
      have := (hrep K).le j
      linarith
    have hup : ∀ K, c.ν j (⋃ k, Pk k) ≤ pk 0 j + c.ν j (Yk K) := by
      intro K
      have hsub : (⋃ k, Pk k) ⊆ (⋃ k ∈ Finset.range K, Pk k) ∪ Yk K := by
        intro y hy
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy
        by_cases hkK : k < K
        · left
          exact Set.mem_biUnion (Finset.mem_range.mpr hkK) hk
        · right
          exact hYanti K k (not_lt.mp hkK) (hPY k hk)
      have h := (c.mono j hsub).trans (c.union_le j _ _)
      rw [hB K] at h
      have := (hrep K).nonneg j
      linarith
    have hp0 : pk 0 j = t * c.ν j Y := rfl
    rw [← hp0]
    by_contra hne
    have hpos : 0 < |c.ν j (⋃ k, Pk k) - pk 0 j| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
    have h6 := hYs k j
    have h7 := hlow (k + 1)
    have h8 := hup (k + 1)
    have : |c.ν j (⋃ k, Pk k) - pk 0 j| ≤ 1 / ((k : ℝ) + 1) := by
      rw [abs_le]
      constructor <;> linarith
    linarith

lemma equi (c : Ch X n) (hs : Small c) : ∀ (m : ℕ) (Y : Set X), ∃ K : Fin (m + 1) → Set X,
    (∀ i i', i ≠ i' → Disjoint (K i) (K i')) ∧ (⋃ i, K i) = Y ∧
    ∀ i j, c.ν j (K i) = c.ν j Y / ((m : ℝ) + 1) := by
  intro m
  induction m with
  | zero =>
    intro Y
    exact ⟨fun _ => Y, fun i i' h => absurd (Fin.ext (by have := i.2; have := i'.2; omega)) h,
      Set.iUnion_const Y, fun i j => by simp⟩
  | succ m ih =>
    intro Y
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    obtain ⟨A, hAY, hA⟩ := split c hs Y (1 / ((m : ℝ) + 2)) (by positivity)
      (by rw [div_le_one (by positivity)]; linarith)
    obtain ⟨K', hd, hu, hK'⟩ := ih (Y \ A)
    have hK'sub : ∀ i, K' i ⊆ Y \ A := fun i => by
      rw [← hu]
      exact Set.subset_iUnion K' i
    refine ⟨Fin.cons A K', ?_, ?_, ?_⟩
    · intro i i' hne
      induction i using Fin.cases with
      | zero =>
        induction i' using Fin.cases with
        | zero => exact absurd rfl hne
        | succ i' =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact Set.disjoint_sdiff_right.mono_right (hK'sub i')
      | succ i =>
        induction i' using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact Set.disjoint_sdiff_left.mono_left (hK'sub i)
        | succ i' =>
          simp only [Fin.cons_succ]
          exact hd i i' (fun h => hne (by rw [h]))
    · ext y
      constructor
      · intro hy
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
        induction i using Fin.cases with
        | zero => exact hAY (by simpa using hi)
        | succ i => exact (hK'sub i (by simpa using hi)).1
      · intro h
        by_cases hyA : y ∈ A
        · exact Set.mem_iUnion.mpr ⟨0, by simpa using hyA⟩
        · have hy' : y ∈ ⋃ i, K' i := by
            rw [hu]
            exact ⟨h, hyA⟩
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy'
          exact Set.mem_iUnion.mpr ⟨i.succ, by simpa using hi⟩
    · intro i j
      have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      induction i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        rw [hA j]
        ring
      | succ i =>
        simp only [Fin.cons_succ]
        rw [hK' i j, c.sdiff j hAY, hA j]
        field_simp
        ring

section Group

open OMA.S_mo_97773 Pointwise

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]

lemma onSet_nonneg (m : LeftInvariantMean G) (A : Set G) : 0 ≤ m.onSet A := by
  apply m.nonneg'
  intro x
  simp only [BoundedContinuousFunction.indicator_apply]
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) x

lemma onSet_union (m : LeftInvariantMean G) {A B : Set G} (h : Disjoint A B) :
    m.onSet (A ∪ B) = m.onSet A + m.onSet B := by
  unfold LeftInvariantMean.onSet
  rw [← map_add]
  congr 1
  ext x
  simp [Set.indicator_union_of_disjoint h]

lemma onSet_univ (m : LeftInvariantMean G) : m.onSet Set.univ = 1 := by
  unfold LeftInvariantMean.onSet
  rw [← m.map_one']
  congr 1
  ext x
  simp

lemma onSet_smul (m : LeftInvariantMean G) (g : G) (A : Set G) :
    m.onSet (g • A) = m.onSet A := by
  unfold LeftInvariantMean.onSet
  rw [← m.map_translate' g (BoundedContinuousFunction.indicator A (isClopen_discrete A))]
  congr 1
  ext x
  have hx : x ∈ g • A ↔ g⁻¹ * x ∈ A := Set.mem_smul_set_iff_inv_smul_mem
  by_cases h : g⁻¹ * x ∈ A
  · have h' := hx.mpr h
    simp [Set.indicator, h, h']
  · have h' := mt hx.mp h
    simp [Set.indicator, h, h']

/-- The values of the means on subsets, as a family of finitely additive set functions. -/
noncomputable def chOf {n : ℕ} (μ : Fin n → LeftInvariantMean G) : Ch G n where
  ν := fun j A => (μ j).onSet A
  nonneg := fun j A => onSet_nonneg (μ j) A
  add := fun j _ _ h => onSet_union (μ j) h

lemma small_chOf [Infinite G] {n : ℕ} (μ : Fin n → LeftInvariantMean G) : Small (chOf μ) := by
  classical
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq G (N + 1)
  let S : Set (Set G) := {P | ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (a • P) (b • P)}
  obtain ⟨P, hP⟩ := zorn_subset S (by
    intro ch hch hchain
    refine ⟨⋃₀ ch, ?_, fun t ht => Set.subset_sUnion_of_mem ht⟩
    intro a ha b hb hab
    rw [Set.disjoint_left]
    rintro x ⟨y, ⟨t, ht, hyt⟩, rfl⟩ ⟨y', ⟨t', ht', hyt'⟩, hxy⟩
    rcases hchain.total ht ht' with h | h
    · exact Set.disjoint_left.mp (hch ht' a ha b hb hab) ⟨y, h hyt, rfl⟩ ⟨y', hyt', hxy⟩
    · exact Set.disjoint_left.mp (hch ht a ha b hb hab) ⟨y, hyt, rfl⟩ ⟨y', h hyt', hxy⟩)
  have hPS : P ∈ S := hP.prop
  have hmax : ∀ x, x ∉ P → ∃ a ∈ s, ∃ b ∈ s, x ∈ (a⁻¹ * b) • P := by
    intro x hx
    have hnot : insert x P ∉ S := fun h =>
      hx (hP.le_of_ge h (Set.subset_insert x P) (Set.mem_insert x P))
    simp only [S, Set.mem_ofPred_eq] at hnot
    push Not at hnot
    obtain ⟨a, ha, b, hb, hab, hnd⟩ := hnot
    rw [Set.not_disjoint_iff] at hnd
    obtain ⟨w, ⟨y, hy, hyw⟩, ⟨y', hy', hyw'⟩⟩ := hnd
    have heq : a * y = b * y' := hyw.trans hyw'.symm
    rcases hy with rfl | hy
    · rcases hy' with rfl | hy'
      · exact absurd (mul_right_cancel heq) hab
      · refine ⟨a, ha, b, hb, y', hy', ?_⟩
        show a⁻¹ * b * y' = y
        rw [mul_assoc, ← heq, inv_mul_cancel_left]
    · rcases hy' with rfl | hy'
      · refine ⟨b, hb, a, ha, y, hy, ?_⟩
        show b⁻¹ * a * y = y'
        rw [mul_assoc, heq, inv_mul_cancel_left]
      · exact (Set.disjoint_left.mp (hPS a ha b hb hab) ⟨y, hy, rfl⟩ ⟨y', hy', heq.symm⟩).elim
  have hPsmall : ∀ j, (chOf μ).ν j P ≤ 1 / ((N : ℝ) + 1) := by
    intro j
    have h1 := (chOf μ).biUnion j s (fun a => a • P) (fun a ha b hb hab => hPS a ha b hb hab)
    have h2 : ∀ a ∈ s, (chOf μ).ν j (a • P) = (chOf μ).ν j P := fun a _ => onSet_smul (μ j) a P
    rw [Finset.sum_congr rfl h2, Finset.sum_const, hs, nsmul_eq_mul] at h1
    have h3 : (chOf μ).ν j (⋃ a ∈ s, a • P) ≤ 1 := by
      have := (chOf μ).mono j (Set.subset_univ (⋃ a ∈ s, a • P))
      have h4 : (chOf μ).ν j Set.univ = 1 := onSet_univ (μ j)
      linarith
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hN1]
    push_cast at h1
    linarith
  refine ⟨Option (s × s), inferInstance,
    fun o => o.elim P (fun ab => ((ab.1 : G)⁻¹ * (ab.2 : G)) • P), ?_, ?_⟩
  · rw [Set.eq_univ_iff_forall]
    intro x
    rw [Set.mem_iUnion]
    by_cases hx : x ∈ P
    · exact ⟨none, hx⟩
    · obtain ⟨a, ha, b, hb, hxab⟩ := hmax x hx
      exact ⟨some (⟨a, ha⟩, ⟨b, hb⟩), hxab⟩
  · intro o j
    have : (chOf μ).ν j (o.elim P (fun ab => ((ab.1 : G)⁻¹ * (ab.2 : G)) • P)) =
        (chOf μ).ν j P := by
      cases o with
      | none => rfl
      | some ab => exact onSet_smul (μ j) _ P
    rw [this]
    exact lt_of_le_of_lt (hPsmall j) hN

end Group

end OMA.Aux97773

theorem OMA.solution : type_of% @OMA.S_mo_97773.main := by
  intro G _ _ _ _ n hn μ _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨K, hd, hu, hK⟩ :=
    OMA.Aux97773.equi (OMA.Aux97773.chOf μ) (OMA.Aux97773.small_chOf μ) m Set.univ
  have huniv : ∀ j, (OMA.Aux97773.chOf μ).ν j Set.univ = 1 :=
    fun j => OMA.Aux97773.onSet_univ (μ j)
  refine ⟨K, ?_, hd, hu, ?_⟩
  · intro i
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    have h1 := hK i 0
    rw [he, (OMA.Aux97773.chOf μ).empty, huniv] at h1
    have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  · intro j l _
    have h1 := hK l j
    have h2 := hK j j
    change (OMA.Aux97773.chOf μ).ν j (K l) ≤ (OMA.Aux97773.chOf μ).ν j (K j)
    rw [h1, h2]
