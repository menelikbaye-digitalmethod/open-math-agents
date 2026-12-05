import OMAStatements.S_oeis_a238342

/-!
# Proof of OEIS A238342 conjecture: compositions by multiplicity of the smallest part

For fixed `k ≥ 1`, let `count n k` be the number of compositions of `n` in which the smallest part
occurs exactly `k` times. Partitioning by the value `m ≥ 1` of the smallest part gives
`count n k = ∑ m ∈ Finset.Icc 1 n, countMin n k m`.

Splitting a composition at its `k` occurrences of `m` identifies `countMin n k m` (for `k * m ≤ n`)
with the `(k + 1)`-fold Cauchy convolution of `compGe (m + 1)` evaluated at `n - k * m`, where
`compGe d N` counts compositions of `N` into parts `≥ d`.

1. For `m = 1`, `compGe 2` satisfies the Fibonacci recurrence with Binet formula
   `(compGe 2 N : ℝ) = (1 / (φ * √5)) * φ ^ N + (φ / √5) * ψ ^ N`, where `φ = (1 + √5) / 2` and
   `ψ = (1 - √5) / 2`. An induction on the convolution order `r` shows that the `(k + 1)`-fold
   convolution is `(1 / (φ * √5)) ^ (k + 1) * C(N + k, k) * φ ^ N + O((N + 1) ^ (k - 1) * φ ^ N)`.
2. For `m ≥ 2`, `compGe (m + 1) N ≤ compGe 3 N ≤ (3 / 2) ^ N`, so the entire tail
   `∑_{m ≥ 2} countMin n k m` is bounded by `n * (n + k) ^ k * (3 / 2) ^ n`, which is
   exponentially smaller than `n ^ k * φ ^ n` since `3 / 2 < φ`.

Combining both parts yields
`count n k ~ n ^ k * φ ^ n / (φ ^ (2 * k + 1) * (√5) ^ (k + 1) * k!)`.
-/

namespace OMA.P_oeis_a238342

open Filter Topology OMA.S_oeis_a238342

noncomputable section

/-! ### Part 1: Combinatorial decomposition of `count n k` -/

/-- Compositions of `n` whose parts are all `≥ m` and in which `m` occurs exactly `k` times. -/
private def countMinSet (n k m : ℕ) : Finset (Composition n) :=
  open Classical in
  Finset.univ.filter fun c : Composition n =>
    (∀ j ∈ c.blocks, m ≤ j) ∧ c.blocks.count m = k

private def countMin (n k m : ℕ) : ℕ :=
  (countMinSet n k m).card

/-- Compositions of `N` whose parts are all `≥ d` (as a `Finset (Composition N)`). -/
private def compGeSet (d N : ℕ) : Finset (Composition N) :=
  open Classical in
  Finset.univ.filter fun c : Composition N => ∀ j ∈ c.blocks, d ≤ j

private def compGe (d N : ℕ) : ℕ :=
  (compGeSet d N).card

/-- `(r + 1)`-fold Cauchy convolution of a sequence `f : ℕ → ℕ`. -/
private def convNat (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, N => f N
  | r + 1, N => ∑ j ∈ Finset.range (N + 1), f j * convNat f r (N - j)

private lemma count_eq_sum_countMin {n k : ℕ} (hk : 0 < k) :
    count n k = ∑ m ∈ Finset.Icc 1 n, countMin n k m := by
  classical
  unfold count countMin
  have hbi : (Finset.univ.filter fun c : Composition n => ∃ m ∈ c.blocks,
      (∀ j ∈ c.blocks, m ≤ j) ∧ c.blocks.count m = k) =
      (Finset.Icc 1 n).biUnion (fun m => countMinSet n k m) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Icc, countMinSet]
    constructor
    · rintro ⟨m, hm_mem, hm_le, hm_cnt⟩
      have hm_pos : 1 ≤ m := c.blocks_pos hm_mem
      have hm_le_n : m ≤ n := by
        rw [← c.blocks_sum]
        exact List.le_sum_of_mem hm_mem
      exact ⟨m, ⟨hm_pos, hm_le_n⟩, hm_le, hm_cnt⟩
    · rintro ⟨m, ⟨_, _⟩, hm_le, hm_cnt⟩
      have hm_mem : m ∈ c.blocks := by
        rw [← List.count_pos_iff]
        omega
      exact ⟨m, hm_mem, hm_le, hm_cnt⟩
  rw [hbi, Finset.card_biUnion]
  intro m1 _ m2 _ hne
  change Disjoint (countMinSet n k m1) (countMinSet n k m2)
  rw [Finset.disjoint_left]
  intro c h1 h2
  simp only [countMinSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  have hm1_mem : m1 ∈ c.blocks := by rw [← List.count_pos_iff]; omega
  have hm2_mem : m2 ∈ c.blocks := by rw [← List.count_pos_iff]; omega
  have hle12 : m1 ≤ m2 := h1.1 m2 hm2_mem
  have hle21 : m2 ≤ m1 := h2.1 m1 hm1_mem
  exact hne (le_antisymm hle12 hle21)

private lemma list_mul_count_le_sum (l : List ℕ) (m : ℕ) : l.count m * m ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.count_cons, List.sum_cons, beq_iff_eq]
    split_ifs with h
    · subst h; nlinarith
    · nlinarith

private lemma countMin_eq_zero_of_lt {n k m : ℕ} (hlt : n < k * m) : countMin n k m = 0 := by
  classical
  unfold countMin
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro c hc
  simp only [countMinSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  have hle := list_mul_count_le_sum c.blocks m
  rw [hc.2, c.blocks_sum] at hle
  omega

/-- Split a list containing `m` at the first occurrence of `m`. -/
private def splitFirst (m : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | x :: xs =>
    if x = m then ([], xs)
    else
      let p := splitFirst m xs
      (x :: p.1, p.2)

private lemma splitFirst_spec {m : ℕ} {l : List ℕ} (hm : m ∈ l) :
    let p := splitFirst m l
    l = p.1 ++ m :: p.2 ∧ m ∉ p.1 := by
  induction l with
  | nil => simp at hm
  | cons x xs ih =>
    by_cases hxm : x = m
    · subst hxm
      simp [splitFirst]
    · have hxs : m ∈ xs := by
        rcases List.mem_cons.mp hm with rfl | h
        · exact absurd rfl hxm
        · exact h
      have hspec := ih hxs
      simp only [splitFirst, hxm, ↓reduceIte, List.cons_append, List.mem_cons, not_or]
      exact ⟨congrArg (x :: ·) hspec.1, ⟨Ne.symm hxm, hspec.2⟩⟩

private lemma splitFirst_append {m : ℕ} {p s : List ℕ} (hp : m ∉ p) :
    splitFirst m (p ++ m :: s) = (p, s) := by
  induction p with
  | nil => simp [splitFirst]
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hp
    have hxm : x ≠ m := Ne.symm hp.1
    simp only [List.cons_append, splitFirst, hxm, ↓reduceIte, ih hp.2]

private lemma countMin_zero {n m : ℕ} : countMin n 0 m = compGe (m + 1) n := by
  classical
  unfold countMin compGe
  congr 1
  ext c
  simp only [countMinSet, compGeSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hle, hcnt⟩ j hj
    have hne : j ≠ m := by
      intro hjm
      subst hjm
      have : 0 < c.blocks.count j := List.count_pos_iff.mpr hj
      omega
    have := hle j hj
    omega
  · intro hge
    refine ⟨fun j hj => by have := hge j hj; omega, ?_⟩
    rw [List.count_eq_zero]
    intro hm
    have := hge m hm
    omega

private lemma sigma_comp_blocks_eq {n m : ℕ}
    {x y : Σ j : ℕ, Composition j × Composition (n - m - j)} (h : x = y) :
    x.2.1.blocks = y.2.1.blocks ∧ x.2.2.blocks = y.2.2.blocks := by
  subst h; exact ⟨rfl, rfl⟩

private lemma sigma_comp_eq_of_blocks {n m j1 j2 : ℕ}
    {a1 : Composition j1} {b1 : Composition (n - m - j1)}
    {a2 : Composition j2} {b2 : Composition (n - m - j2)}
    (ha : a1.blocks = a2.blocks) (hb : b1.blocks = b2.blocks) :
    (⟨j1, (a1, b1)⟩ : Σ j : ℕ, Composition j × Composition (n - m - j)) = ⟨j2, (a2, b2)⟩ := by
  have hj : j1 = j2 := by rw [← a1.blocks_sum, ha, a2.blocks_sum]
  subst hj
  congr 1
  exact Prod.ext (Composition.ext_iff.mpr ha) (Composition.ext_iff.mpr hb)

private lemma countMin_succ {n k m : ℕ} (hm : 1 ≤ m) (hle : (k + 1) * m ≤ n) :
    countMin n (k + 1) m =
      ∑ j ∈ Finset.range (n - (k + 1) * m + 1), compGe (m + 1) j * countMin (n - m - j) k m := by
  classical
  let T : Finset (Σ j : ℕ, Composition j × Composition (n - m - j)) :=
    (Finset.range (n - (k + 1) * m + 1)).sigma fun j =>
      compGeSet (m + 1) j ×ˢ countMinSet (n - m - j) k m
  have hT_card : T.card =
      ∑ j ∈ Finset.range (n - (k + 1) * m + 1), compGe (m + 1) j * countMin (n - m - j) k m := by
    simp [T, compGe, countMin]
  rw [← hT_card]
  unfold countMin
  refine Finset.card_bij
    (fun (c : Composition n) (_ : c ∈ countMinSet n (k + 1) m) =>
      let p := splitFirst m c.blocks
      have hc_spec : c.blocks = p.1 ++ m :: p.2 ∧ m ∉ p.1 := by
        by_cases hmem : m ∈ c.blocks
        · exact splitFirst_spec hmem
        · exfalso
          have := List.count_eq_zero.mpr hmem
          simp only [countMinSet, Finset.mem_filter, Finset.mem_univ, true_and] at *
          omega
      ⟨p.1.sum,
        (⟨p.1, fun {i} hi => c.blocks_pos (by rw [hc_spec.1]; exact List.mem_append_left _ hi), rfl⟩,
         ⟨p.2, fun {i} hi => c.blocks_pos (by rw [hc_spec.1]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hi)),
          by
            have hsum := congrArg List.sum hc_spec.1
            rw [c.blocks_sum, List.sum_append, List.sum_cons] at hsum
            omega⟩)⟩)
    ?_ ?_ ?_
  · intro c hc
    simp only [countMinSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hmem : m ∈ c.blocks := by rw [← List.count_pos_iff]; omega
    have hspec := splitFirst_spec hmem
    have hsum : n = (splitFirst m c.blocks).1.sum + (m + (splitFirst m c.blocks).2.sum) := by
      have := congrArg List.sum hspec.1
      rw [c.blocks_sum, List.sum_append, List.sum_cons] at this
      exact this
    have hcnt : (splitFirst m c.blocks).2.count m = k := by
      have h1 := congrArg (List.count m) hspec.1
      rw [hc.2, List.count_append, List.count_cons_self, List.count_eq_zero.mpr hspec.2] at h1
      omega
    have hp2_ge : k * m ≤ (splitFirst m c.blocks).2.sum := by
      have := list_mul_count_le_sum (splitFirst m c.blocks).2 m
      rw [hcnt] at this
      exact this
    have hkm : (k + 1) * m = k * m + m := by ring
    simp only [T, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, compGeSet, countMinSet,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by omega, ?_, ?_, hcnt⟩
    · intro j hj
      have hle_j := hc.1 j (by rw [hspec.1]; exact List.mem_append_left _ hj)
      have hne : j ≠ m := fun h => hspec.2 (h ▸ hj)
      omega
    · intro j hj
      exact hc.1 j (by rw [hspec.1]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hj))
  · intro c1 hc1 c2 hc2 heq
    simp only [countMinSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
    have hmem1 : m ∈ c1.blocks := by rw [← List.count_pos_iff]; omega
    have hmem2 : m ∈ c2.blocks := by rw [← List.count_pos_iff]; omega
    have hs1 := splitFirst_spec hmem1
    have hs2 := splitFirst_spec hmem2
    have hbl := sigma_comp_blocks_eq heq
    dsimp only at hbl
    rw [Composition.ext_iff, hs1.1, hs2.1, hbl.1, hbl.2]
  · rintro ⟨j, ⟨c1, c2⟩⟩ hT
    simp only [T, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, compGeSet, countMinSet,
      Finset.mem_filter, Finset.mem_univ, true_and] at hT
    rcases hT with ⟨hj, hc1, hc2_ge, hc2_cnt⟩
    have hkm : (k + 1) * m = k * m + m := by ring
    let l : List ℕ := c1.blocks ++ m :: c2.blocks
    have hl_pos : ∀ {i}, i ∈ l → 0 < i := by
      intro i hi
      simp only [l, List.mem_append, List.mem_cons] at hi
      rcases hi with h | rfl | h
      · exact c1.blocks_pos h
      · omega
      · exact c2.blocks_pos h
    have hl_sum : l.sum = n := by
      simp only [l, List.sum_append, List.sum_cons, c1.blocks_sum, c2.blocks_sum]
      omega
    let c : Composition n := ⟨l, hl_pos, hl_sum⟩
    have hm_not : m ∉ c1.blocks := fun hm1 => by have := hc1 m hm1; omega
    have hsp : splitFirst m c.blocks = (c1.blocks, c2.blocks) := splitFirst_append hm_not
    refine ⟨c, ?_, ?_⟩
    · simp only [countMinSet, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro i hi
        simp only [c, l, List.mem_append, List.mem_cons] at hi
        rcases hi with h | rfl | h
        · have := hc1 i h; omega
        · exact le_rfl
        · exact hc2_ge i h
      · simp only [c, l, List.count_append, List.count_cons_self, List.count_eq_zero.mpr hm_not,
          hc2_cnt, zero_add]
    · exact sigma_comp_eq_of_blocks (by simp [hsp]) (by simp [hsp])

private lemma countMin_eq_convNat {n k m : ℕ} (hm : 1 ≤ m) (hle : k * m ≤ n) :
    countMin n k m = convNat (compGe (m + 1)) k (n - k * m) := by
  induction k generalizing n with
  | zero =>
    simp [countMin_zero, convNat]
  | succ r ih =>
    rw [countMin_succ hm hle]
    have hsub : n - (r + 1) * m = n - m - r * m := by
      have : (r + 1) * m = m + r * m := by ring
      omega
    simp only [convNat]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hle' : r * m ≤ n - m - j := by
      have : (r + 1) * m = m + r * m := by ring
      omega
    rw [ih hle']
    have heq : n - m - j - r * m = n - (r + 1) * m - j := by
      have : (r + 1) * m = m + r * m := by ring
      omega
    rw [heq]

/-! ### Part 2: Exact recurrence and Binet formula for `compGe 2`, upper bound for `compGe 3` -/

private lemma compGe_zero (d : ℕ) : compGe d 0 = 1 := by
  classical
  unfold compGe
  have h : compGeSet d 0 = {⟨[], fun h => by simp at h, rfl⟩} := by
    ext c
    simp only [compGeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Composition.ext_iff]
    constructor
    · intro _
      cases hbl : c.blocks with
      | nil => rfl
      | cons x xs =>
        have hpos : 0 < x := c.blocks_pos (by rw [hbl]; simp)
        have hsum := c.blocks_sum
        rw [hbl, List.sum_cons] at hsum
        omega
    · intro h; simp [h]
  rw [h, Finset.card_singleton]

private lemma compGe_eq_zero_of_lt {d N : ℕ} (hN : 0 < N) (hlt : N < d) : compGe d N = 0 := by
  classical
  unfold compGe
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro c hc
  simp only [compGeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  cases hbl : c.blocks with
  | nil =>
    have := c.blocks_sum
    rw [hbl] at this
    simp at this
    omega
  | cons x xs =>
    have hx : d ≤ x := hc x (by rw [hbl]; simp)
    have hsum := c.blocks_sum
    rw [hbl, List.sum_cons] at hsum
    omega

private lemma compGe_pos_rec {d N : ℕ} (hd : 1 ≤ d) (hN : 0 < N) :
    compGe d N = ∑ x ∈ Finset.Icc d N, compGe d (N - x) := by
  classical
  let T : Finset (Σ x : ℕ, Composition (N - x)) :=
    (Finset.Icc d N).sigma fun x => compGeSet d (N - x)
  have hT_card : T.card = ∑ x ∈ Finset.Icc d N, compGe d (N - x) := by
    simp [T, compGe]
  rw [← hT_card]
  unfold compGe
  refine Finset.card_bij
    (fun (c : Composition N) (hc : c ∈ compGeSet d N) =>
      match hbl : c.blocks with
      | [] =>
        absurd (by have := c.blocks_sum; rw [hbl] at this; exact this) (by simp; omega)
      | x :: xs =>
        ⟨x, ⟨xs, fun {i} hi => c.blocks_pos (by rw [hbl]; exact List.mem_cons_of_mem _ hi),
          by have := c.blocks_sum; rw [hbl, List.sum_cons] at this; omega⟩⟩)
    ?_ ?_ ?_
  · intro c hc
    simp only [compGeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    split
    · rename_i hbl
      have := c.blocks_sum; rw [hbl] at this; simp at this; omega
    · rename_i x xs hbl
      simp only [T, Finset.mem_sigma, Finset.mem_Icc, compGeSet, Finset.mem_filter,
        Finset.mem_univ, true_and]
      have hx : d ≤ x := hc x (by rw [hbl]; simp)
      have hsum := c.blocks_sum
      rw [hbl, List.sum_cons] at hsum
      exact ⟨⟨hx, by omega⟩, fun j hj => hc j (by rw [hbl]; exact List.mem_cons_of_mem _ hj)⟩
  · intro c1 hc1 c2 hc2 heq
    split at heq
    · rename_i h1
      have := c1.blocks_sum; rw [h1] at this; simp at this; omega
    · rename_i x1 xs1 h1
      split at heq
      · rename_i h2
        have := c2.blocks_sum; rw [h2] at this; simp at this; omega
      · rename_i x2 xs2 h2
        have hx : x1 = x2 := congrArg Sigma.fst heq
        subst hx
        have hxs : xs1 = xs2 := congrArg Composition.blocks (eq_of_heq (Sigma.ext_iff.mp heq).2)
        rw [Composition.ext_iff, h1, h2, hxs]
  · rintro ⟨x, c'⟩ hT
    simp only [T, Finset.mem_sigma, Finset.mem_Icc, compGeSet, Finset.mem_filter,
      Finset.mem_univ, true_and] at hT
    rcases hT with ⟨⟨hdx, hxN⟩, hc'⟩
    let c : Composition N :=
      ⟨x :: c'.blocks,
        fun {i} hi => by
          rcases List.mem_cons.mp hi with rfl | h
          · omega
          · exact c'.blocks_pos h,
        by simp [c'.blocks_sum]; omega⟩
    refine ⟨c, ?_, ?_⟩
    · simp only [compGeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j hj
      simp only [c, List.mem_cons] at hj
      rcases hj with rfl | h
      · exact hdx
      · exact hc' j h
    · refine Sigma.ext rfl ?_
      apply heq_of_eq
      rw [Composition.ext_iff]

private lemma compGe_step {d N : ℕ} (hd : 2 ≤ d) :
    compGe d (N + d) = compGe d (N + d - 1) + compGe d N := by
  rw [compGe_pos_rec (by omega) (by omega)]
  have hIcc : Finset.Icc d (N + d) = insert d (Finset.Icc (d + 1) (N + d)) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have hsub : N + d - d = N := by omega
  rw [hsub, add_comm]
  congr 1
  by_cases hN : N = 0
  · subst hN
    have h1 : compGe d (0 + d - 1) = 0 := compGe_eq_zero_of_lt (by omega) (by omega)
    rw [h1]
    have hempty : Finset.Icc (d + 1) (0 + d) = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty]; simp
  · rw [compGe_pos_rec (by omega) (by omega)]
    refine Finset.sum_bij (fun x _ => x - 1) ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
    · intro x1 h1 x2 h2 h; simp only [Finset.mem_Icc] at h1 h2; omega
    · intro y hy
      simp only [Finset.mem_Icc] at hy
      exact ⟨y + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro x hx
      simp only [Finset.mem_Icc] at hx
      congr 1; omega

private lemma compGe_mono {d1 d2 N : ℕ} (h : d1 ≤ d2) : compGe d2 N ≤ compGe d1 N := by
  classical
  unfold compGe
  refine Finset.card_le_card ?_
  intro c hc
  simp only [compGeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  intro j hj
  exact le_trans h (hc j hj)

private lemma compGe_three_le (N : ℕ) : (compGe 3 N : ℝ) ≤ (3 / 2 : ℝ) ^ N := by
  induction N using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [compGe_zero]
    | 1 =>
      rw [compGe_eq_zero_of_lt (by omega) (by omega)]
      norm_num
    | 2 =>
      rw [compGe_eq_zero_of_lt (by omega) (by omega)]
      norm_num
    | m + 3 =>
      have hrec := compGe_step (d := 3) (N := m) (by omega)
      have h1 : m + 3 - 1 = m + 2 := by omega
      rw [h1] at hrec
      rw [hrec, Nat.cast_add]
      have ih1 := ih (m + 2) (by omega)
      have ih2 := ih m (by omega)
      have hp : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ m := by positivity
      calc (compGe 3 (m + 2) : ℝ) + (compGe 3 m : ℝ)
          ≤ (3 / 2 : ℝ) ^ (m + 2) + (3 / 2 : ℝ) ^ m := add_le_add ih1 ih2
        _ = (13 / 4 : ℝ) * (3 / 2 : ℝ) ^ m := by ring
        _ ≤ (27 / 8 : ℝ) * (3 / 2 : ℝ) ^ m := by nlinarith
        _ = (3 / 2 : ℝ) ^ (m + 3) := by ring

/-! ### Part 3: Golden ratio identities and Binet formula for `compGe 2` -/

private def psi : ℝ := (1 - Real.sqrt 5) / 2
private def cA : ℝ := 1 / (phi * Real.sqrt 5)
private def cB : ℝ := phi / Real.sqrt 5

private lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private lemma sqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt5_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  have h : (2 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by rw [sqrt5_sq]; norm_num
  nlinarith [sqrt5_pos]
private lemma sqrt5_lt_three : Real.sqrt 5 < 3 := by
  have h : Real.sqrt 5 ^ 2 < (3 : ℝ) ^ 2 := by rw [sqrt5_sq]; norm_num
  nlinarith [sqrt5_pos]

private lemma phi_gt_three_halves : (3 / 2 : ℝ) < phi := by
  unfold phi; linarith [sqrt5_gt_two]

private lemma phi_pos : 0 < phi := by linarith [phi_gt_three_halves]
private lemma phi_gt_one : 1 < phi := by linarith [phi_gt_three_halves]

private lemma phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi; nlinarith [sqrt5_sq]

private lemma psi_sq : psi ^ 2 = psi + 1 := by
  unfold psi; nlinarith [sqrt5_sq]

private lemma phi_mul_psi : phi * psi = -1 := by
  unfold phi psi; nlinarith [sqrt5_sq]

private lemma phi_sub_psi : phi - psi = Real.sqrt 5 := by
  unfold phi psi; ring

private lemma abs_psi_lt_one : |psi| < 1 := by
  rw [abs_lt]
  unfold psi
  constructor <;> linarith [sqrt5_gt_two, sqrt5_lt_three]

private lemma cA_pos : 0 < cA := by
  unfold cA; exact div_pos one_pos (mul_pos phi_pos sqrt5_pos)

private lemma cA_eq_neg_psi_div : cA = -psi / Real.sqrt 5 := by
  unfold cA
  have hphi : phi ≠ 0 := ne_of_gt phi_pos
  have hsq : Real.sqrt 5 ≠ 0 := ne_of_gt sqrt5_pos
  field_simp
  linarith [phi_mul_psi]

private lemma compGe_two_binet (N : ℕ) : (compGe 2 N : ℝ) = cA * phi ^ N + cB * psi ^ N := by
  induction N using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      rw [compGe_zero, Nat.cast_one, pow_zero, pow_zero, mul_one, mul_one, cA_eq_neg_psi_div]
      unfold cB
      have hsq : Real.sqrt 5 ≠ 0 := ne_of_gt sqrt5_pos
      field_simp
      linarith [phi_sub_psi]
    | 1 =>
      rw [compGe_eq_zero_of_lt (by omega) (by omega), Nat.cast_zero, pow_one, pow_one,
        cA_eq_neg_psi_div]
      unfold cB
      have hsq : Real.sqrt 5 ≠ 0 := ne_of_gt sqrt5_pos
      field_simp
      ring
    | m + 2 =>
      have hrec := compGe_step (d := 2) (N := m) (by omega)
      have h1 : m + 2 - 1 = m + 1 := by omega
      rw [h1] at hrec
      rw [hrec, Nat.cast_add, ih (m + 1) (by omega), ih m (by omega)]
      have hphi2 : phi ^ (m + 2) = phi ^ (m + 1) + phi ^ m := by
        calc phi ^ (m + 2) = phi ^ m * phi ^ 2 := by ring
          _ = phi ^ m * (phi + 1) := by rw [phi_sq]
          _ = phi ^ (m + 1) + phi ^ m := by ring
      have hpsi2 : psi ^ (m + 2) = psi ^ (m + 1) + psi ^ m := by
        calc psi ^ (m + 2) = psi ^ m * psi ^ 2 := by ring
          _ = psi ^ m * (psi + 1) := by rw [psi_sq]
          _ = psi ^ (m + 1) + psi ^ m := by ring
      rw [hphi2, hpsi2]
      ring

/-! ### Part 4: Real-valued Cauchy convolution bounds and asymptotics -/

private def convR (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, N => f N
  | r + 1, N => ∑ j ∈ Finset.range (N + 1), f j * convR f r (N - j)

private lemma convNat_cast (f : ℕ → ℕ) (r N : ℕ) :
    (convNat f r N : ℝ) = convR (fun j => (f j : ℝ)) r N := by
  induction r generalizing N with
  | zero => simp [convNat, convR]
  | succ s ih =>
    simp only [convNat, convR, Nat.cast_sum, Nat.cast_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih]

private lemma convR_nonneg {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) :
    ∀ r N, 0 ≤ convR f r N := by
  intro r
  induction r with
  | zero => intro N; exact hf N
  | succ s ih =>
    intro N
    simp only [convR]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hf j) (ih (N - j))

private lemma convR_mono {f g : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (hfg : ∀ j, f j ≤ g j) :
    ∀ r N, convR f r N ≤ convR g r N := by
  intro r
  induction r with
  | zero => intro N; exact hfg N
  | succ s ih =>
    intro N
    simp only [convR]
    refine Finset.sum_le_sum fun j _ => ?_
    have hnonneg : 0 ≤ convR f s (N - j) := convR_nonneg hf s (N - j)
    have hg0 : 0 ≤ g j := le_trans (hf j) (hfg j)
    exact mul_le_mul (hfg j) (ih (N - j)) hnonneg hg0

private lemma sum_choose_hockey (r N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), Nat.choose (N - j + r) r = Nat.choose (N + r + 1) (r + 1) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have h0 : m + 1 - 0 + r = m + r + 1 := by omega
    rw [h0]
    have hshift : ∑ k ∈ Finset.range (m + 1), Nat.choose (m + 1 - (k + 1) + r) r =
        ∑ k ∈ Finset.range (m + 1), Nat.choose (m - k + r) r := by
      refine Finset.sum_congr rfl fun k _ => by congr 1; omega
    rw [hshift, ih]
    have hadd : m + 1 + r + 1 = (m + r + 1) + 1 := by omega
    rw [hadd, Nat.choose_succ_succ (m + r + 1) r, add_comm]

private lemma convR_geom (α : ℝ) (r N : ℕ) :
    convR (fun j => α ^ j) r N = (Nat.choose (N + r) r : ℝ) * α ^ N := by
  induction r generalizing N with
  | zero => simp [convR]
  | succ s ih =>
    simp only [convR]
    have hterm : ∀ j ∈ Finset.range (N + 1),
        α ^ j * convR (fun j => α ^ j) s (N - j) =
          (Nat.choose (N - j + s) s : ℝ) * α ^ N := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [ih (N - j)]
      have hpow : α ^ j * α ^ (N - j) = α ^ N := by
        rw [← pow_add]; congr 1; omega
      calc α ^ j * ((Nat.choose (N - j + s) s : ℝ) * α ^ (N - j))
          = (Nat.choose (N - j + s) s : ℝ) * (α ^ j * α ^ (N - j)) := by ring
        _ = (Nat.choose (N - j + s) s : ℝ) * α ^ N := by rw [hpow]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum, sum_choose_hockey]
    have heq : N + (s + 1) = N + s + 1 := by omega
    rw [heq]

private lemma choose_le_pow (N r : ℕ) : (Nat.choose (N + r) r : ℝ) ≤ (N + 1 : ℝ) ^ r := by
  induction r generalizing N with
  | zero => simp
  | succ s ih =>
    have heq : N + (s + 1) = N + s + 1 := by omega
    rw [heq, ← sum_choose_hockey s N, Nat.cast_sum]
    calc ∑ j ∈ Finset.range (N + 1), (Nat.choose (N - j + s) s : ℝ)
        ≤ ∑ _j ∈ Finset.range (N + 1), (N + 1 : ℝ) ^ s := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine le_trans (ih (N - j)) ?_
          have hle : (((N - j : ℕ) : ℝ) + 1) ≤ (N + 1 : ℝ) := by
            have : N - j ≤ N := Nat.sub_le N j
            exact_mod_cast Nat.add_le_add_right this 1
          exact pow_le_pow_left₀ (by positivity) hle s
      _ = (N + 1 : ℝ) * (N + 1 : ℝ) ^ s := by simp
      _ = (N + 1 : ℝ) ^ (s + 1) := by ring

private lemma geom_sum_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), q ^ j ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  have hid : (1 - q) * ∑ j ∈ Finset.range (N + 1), q ^ j = 1 - q ^ (N + 1) := by
    rw [mul_comm, geom_sum_mul_neg]
  have hpos : 0 ≤ q ^ (N + 1) := pow_nonneg hq0 _
  rw [le_div_iff₀ h1q]
  nlinarith

private def f2 (j : ℕ) : ℝ := cA * phi ^ j + cB * psi ^ j

private lemma f2_eq_compGe (j : ℕ) : f2 j = (compGe 2 j : ℝ) := (compGe_two_binet j).symm

private lemma f2_abs_le (j : ℕ) : |f2 j| ≤ (cA + cB) * phi ^ j := by
  have hA : 0 ≤ cA := le_of_lt cA_pos
  have hB : 0 ≤ cB := div_nonneg (le_of_lt phi_pos) (le_of_lt sqrt5_pos)
  have hpsi : |psi| ≤ phi := le_trans (le_of_lt abs_psi_lt_one) (le_of_lt phi_gt_one)
  have hpow : |psi| ^ j ≤ phi ^ j := pow_le_pow_left₀ (abs_nonneg _) hpsi j
  calc |cA * phi ^ j + cB * psi ^ j|
      ≤ |cA * phi ^ j| + |cB * psi ^ j| := abs_add_le _ _
    _ = cA * phi ^ j + cB * |psi| ^ j := by
        rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hB,
          abs_of_nonneg (pow_nonneg (le_of_lt phi_pos) _), abs_pow]
    _ ≤ cA * phi ^ j + cB * phi ^ j := by nlinarith
    _ = (cA + cB) * phi ^ j := by ring

private lemma convR_f2_abs_le (r : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, |convR f2 r N| ≤ K * (N + 1 : ℝ) ^ r * phi ^ N := by
  have hM : 0 ≤ cA + cB := add_nonneg (le_of_lt cA_pos) (div_nonneg (le_of_lt phi_pos) (le_of_lt sqrt5_pos))
  refine ⟨(cA + cB) ^ (r + 1), pow_nonneg hM _, fun N => ?_⟩
  have hconv : ∀ r N, |convR f2 r N| ≤ (cA + cB) ^ (r + 1) * convR (fun j => phi ^ j) r N := by
    intro r
    induction r with
    | zero =>
      intro N
      simp only [convR, zero_add, pow_one]
      exact f2_abs_le N
    | succ s ih =>
      intro N
      simp only [convR]
      calc |∑ j ∈ Finset.range (N + 1), f2 j * convR f2 s (N - j)|
          ≤ ∑ j ∈ Finset.range (N + 1), |f2 j * convR f2 s (N - j)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range (N + 1), |f2 j| * |convR f2 s (N - j)| := by
            refine Finset.sum_congr rfl fun j _ => abs_mul _ _
        _ ≤ ∑ j ∈ Finset.range (N + 1),
              ((cA + cB) * phi ^ j) * ((cA + cB) ^ (s + 1) * convR (fun j => phi ^ j) s (N - j)) := by
            refine Finset.sum_le_sum fun j _ =>
              mul_le_mul (f2_abs_le j) (ih (N - j)) (abs_nonneg _) (mul_nonneg hM (pow_nonneg (le_of_lt phi_pos) _))
        _ = (cA + cB) ^ (s + 2) * ∑ j ∈ Finset.range (N + 1), phi ^ j * convR (fun j => phi ^ j) s (N - j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
  calc |convR f2 r N|
      ≤ (cA + cB) ^ (r + 1) * convR (fun j => phi ^ j) r N := hconv r N
    _ = (cA + cB) ^ (r + 1) * ((Nat.choose (N + r) r : ℝ) * phi ^ N) := by rw [convR_geom]
    _ ≤ (cA + cB) ^ (r + 1) * ((N + 1 : ℝ) ^ r * phi ^ N) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (choose_le_pow N r) (pow_nonneg (le_of_lt phi_pos) _))
          (pow_nonneg hM _)
    _ = (cA + cB) ^ (r + 1) * (N + 1 : ℝ) ^ r * phi ^ N := by ring

private def errScale : ℕ → ℕ → ℝ
  | 0, N => |psi| ^ N
  | r + 1, N => (N + 1 : ℝ) ^ r * phi ^ N

private lemma convR_f2_approx (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |convR f2 r N - cA ^ (r + 1) * (Nat.choose (N + r) r : ℝ) * phi ^ N| ≤ C * errScale r N := by
  have hB0 : 0 ≤ cB := div_nonneg (le_of_lt phi_pos) (le_of_lt sqrt5_pos)
  have hA0 : 0 ≤ cA := le_of_lt cA_pos
  have hq0 : 0 ≤ |psi| / phi := div_nonneg (abs_nonneg _) (le_of_lt phi_pos)
  have hq1 : |psi| / phi < 1 := by
    rw [div_lt_one phi_pos]
    exact lt_trans abs_psi_lt_one phi_gt_one
  have hG0 : 0 ≤ 1 / (1 - |psi| / phi) := div_nonneg zero_le_one (by linarith)
  induction r with
  | zero =>
    refine ⟨cB, hB0, fun N => ?_⟩
    simp only [convR, f2, errScale, zero_add, pow_one, Nat.choose_zero_right, Nat.cast_one,
      mul_one]
    have hsub : cA * phi ^ N + cB * psi ^ N - cA * phi ^ N = cB * psi ^ N := by ring
    rw [hsub, abs_mul, abs_of_nonneg hB0, abs_pow]
  | succ s ih =>
    rcases ih with ⟨Cs, hCs0, hCs⟩
    rcases convR_f2_abs_le s with ⟨Ks, hKs0, hKs⟩
    have hC1 : 0 ≤ cB * Ks * (1 / (1 - |psi| / phi)) := mul_nonneg (mul_nonneg hB0 hKs0) hG0
    have hC2 : 0 ≤ cA * Cs * max (1 / (1 - |psi| / phi)) 1 :=
      mul_nonneg (mul_nonneg hA0 hCs0) (le_trans zero_le_one (le_max_right _ _))
    refine ⟨cB * Ks * (1 / (1 - |psi| / phi)) + cA * Cs * max (1 / (1 - |psi| / phi)) 1,
      add_nonneg hC1 hC2, fun N => ?_⟩
    -- Rewrite the target main term as a convolution sum via hockey-stick
    have hmain : cA ^ (s + 2) * (Nat.choose (N + (s + 1)) (s + 1) : ℝ) * phi ^ N =
        ∑ j ∈ Finset.range (N + 1),
          (cA * phi ^ j) * (cA ^ (s + 1) * (Nat.choose (N - j + s) s : ℝ) * phi ^ (N - j)) := by
      have hterm : ∀ j ∈ Finset.range (N + 1),
          (cA * phi ^ j) * (cA ^ (s + 1) * (Nat.choose (N - j + s) s : ℝ) * phi ^ (N - j)) =
            cA ^ (s + 2) * (Nat.choose (N - j + s) s : ℝ) * phi ^ N := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hpow : phi ^ j * phi ^ (N - j) = phi ^ N := by
          rw [← pow_add]; congr 1; omega
        calc (cA * phi ^ j) * (cA ^ (s + 1) * (Nat.choose (N - j + s) s : ℝ) * phi ^ (N - j))
            = cA ^ (s + 2) * (Nat.choose (N - j + s) s : ℝ) * (phi ^ j * phi ^ (N - j)) := by ring
          _ = cA ^ (s + 2) * (Nat.choose (N - j + s) s : ℝ) * phi ^ N := by rw [hpow]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum, ← Nat.cast_sum,
        sum_choose_hockey]
      have heq : N + (s + 1) = N + s + 1 := by omega
      rw [heq]
    simp only [convR, errScale]
    rw [hmain, ← Finset.sum_sub_distrib]
    have hsplit : ∀ j ∈ Finset.range (N + 1),
        f2 j * convR f2 s (N - j) -
          cA * phi ^ j * (cA ^ (s + 1) * (Nat.choose (N - j + s) s : ℝ) * phi ^ (N - j)) =
        (cB * psi ^ j) * convR f2 s (N - j) +
          (cA * phi ^ j) * (convR f2 s (N - j) -
            cA ^ (s + 1) * (Nat.choose (N - j + s) s : ℝ) * phi ^ (N - j)) := by
      intro j _; unfold f2; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    -- Bound part 1: ∑ (cB * psi^j) * convR f2 s (N - j)
    have hpart1 : |∑ j ∈ Finset.range (N + 1), cB * psi ^ j * convR f2 s (N - j)| ≤
        cB * Ks * (1 / (1 - |psi| / phi)) * ((N + 1 : ℝ) ^ s * phi ^ N) := by
      calc |∑ j ∈ Finset.range (N + 1), cB * psi ^ j * convR f2 s (N - j)|
          ≤ ∑ j ∈ Finset.range (N + 1), |cB * psi ^ j * convR f2 s (N - j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (N + 1),
              (cB * Ks * (N + 1 : ℝ) ^ s * phi ^ N) * (|psi| / phi) ^ j := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [Finset.mem_range] at hj
            rw [abs_mul, abs_mul, abs_of_nonneg hB0, abs_pow]
            have h1 := hKs (N - j)
            have hpow_le : (((N - j : ℕ) : ℝ) + 1) ^ s ≤ (N + 1 : ℝ) ^ s := by
              refine pow_le_pow_left₀ (by positivity) ?_ s
              have : N - j ≤ N := Nat.sub_le N j
              exact_mod_cast Nat.add_le_add_right this 1
            have hphi_split : phi ^ N * (|psi| / phi) ^ j = |psi| ^ j * phi ^ (N - j) := by
              rw [div_pow]
              have hne : phi ^ j ≠ 0 := pow_ne_zero j (ne_of_gt phi_pos)
              have hadd : phi ^ N = phi ^ j * phi ^ (N - j) := by
                rw [← pow_add]; congr 1; omega
              rw [hadd]
              field_simp
            have hterm_le : |convR f2 s (N - j)| ≤ Ks * (N + 1 : ℝ) ^ s * phi ^ (N - j) := by
              calc |convR f2 s (N - j)|
                  ≤ Ks * (((N - j : ℕ) : ℝ) + 1) ^ s * phi ^ (N - j) := h1
                _ ≤ Ks * (N + 1 : ℝ) ^ s * phi ^ (N - j) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hpow_le hKs0)
                      (pow_nonneg (le_of_lt phi_pos) _)
            calc cB * |psi| ^ j * |convR f2 s (N - j)|
                ≤ cB * |psi| ^ j * (Ks * (N + 1 : ℝ) ^ s * phi ^ (N - j)) :=
                  mul_le_mul_of_nonneg_left hterm_le (mul_nonneg hB0 (pow_nonneg (abs_nonneg _) _))
              _ = cB * Ks * (N + 1 : ℝ) ^ s * (|psi| ^ j * phi ^ (N - j)) := by ring
              _ = (cB * Ks * (N + 1 : ℝ) ^ s * phi ^ N) * (|psi| / phi) ^ j := by
                  rw [← hphi_split]; ring
        _ = (cB * Ks * (N + 1 : ℝ) ^ s * phi ^ N) * ∑ j ∈ Finset.range (N + 1), (|psi| / phi) ^ j := by
            rw [← Finset.mul_sum]
        _ ≤ (cB * Ks * (N + 1 : ℝ) ^ s * phi ^ N) * (1 / (1 - |psi| / phi)) := by
            refine mul_le_mul_of_nonneg_left (geom_sum_le hq0 hq1 N)
              (mul_nonneg (mul_nonneg (mul_nonneg hB0 hKs0) (by positivity)) (pow_nonneg (le_of_lt phi_pos) _))
        _ = cB * Ks * (1 / (1 - |psi| / phi)) * ((N + 1 : ℝ) ^ s * phi ^ N) := by ring
    -- Bound part 2: ∑ (cA * phi^j) * (convR f2 s (N - j) - main)
    have hpart2 : |∑ j ∈ Finset.range (N + 1),
          cA * phi ^ j * (convR f2 s (N - j) -
            cA ^ (s + 1) * (Nat.choose (N - j + s) s : ℝ) * phi ^ (N - j))| ≤
        cA * Cs * max (1 / (1 - |psi| / phi)) 1 * ((N + 1 : ℝ) ^ s * phi ^ N) := by
      calc |∑ j ∈ Finset.range (N + 1),
              cA * phi ^ j * (convR f2 s (N - j) -
                cA ^ (s + 1) * (Nat.choose (N - j + s) s : ℝ) * phi ^ (N - j))|
          ≤ ∑ j ∈ Finset.range (N + 1),
              |cA * phi ^ j * (convR f2 s (N - j) -
                cA ^ (s + 1) * (Nat.choose (N - j + s) s : ℝ) * phi ^ (N - j))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (N + 1), cA * phi ^ j * (Cs * errScale s (N - j)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg hA0, abs_of_nonneg (pow_nonneg (le_of_lt phi_pos) _)]
            exact mul_le_mul_of_nonneg_left (hCs (N - j))
              (mul_nonneg hA0 (pow_nonneg (le_of_lt phi_pos) _))
        _ = cA * Cs * ∑ j ∈ Finset.range (N + 1), phi ^ j * errScale s (N - j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ cA * Cs * (max (1 / (1 - |psi| / phi)) 1 * ((N + 1 : ℝ) ^ s * phi ^ N)) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hA0 hCs0)
            cases s with
            | zero =>
              simp only [errScale, pow_zero, one_mul]
              have hsum_eq : ∑ j ∈ Finset.range (N + 1), phi ^ j * |psi| ^ (N - j) =
                  phi ^ N * ∑ j ∈ Finset.range (N + 1), (|psi| / phi) ^ j := by
                rw [Finset.mul_sum]
                refine Finset.sum_bij (fun j _ => N - j) ?_ ?_ ?_ ?_
                · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
                · intro j1 h1 j2 h2 h; rw [Finset.mem_range] at h1 h2; omega
                · intro k hk
                  rw [Finset.mem_range] at hk
                  exact ⟨N - k, by rw [Finset.mem_range]; omega, by omega⟩
                · intro j hj
                  rw [Finset.mem_range] at hj
                  rw [div_pow]
                  have hne : phi ^ (N - j) ≠ 0 := pow_ne_zero _ (ne_of_gt phi_pos)
                  have hadd : phi ^ N = phi ^ j * phi ^ (N - j) := by
                    rw [← pow_add]; congr 1; omega
                  rw [hadd]; field_simp
              rw [hsum_eq]
              calc phi ^ N * ∑ j ∈ Finset.range (N + 1), (|psi| / phi) ^ j
                  ≤ phi ^ N * (1 / (1 - |psi| / phi)) :=
                    mul_le_mul_of_nonneg_left (geom_sum_le hq0 hq1 N) (pow_nonneg (le_of_lt phi_pos) _)
                _ ≤ phi ^ N * max (1 / (1 - |psi| / phi)) 1 :=
                    mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_nonneg (le_of_lt phi_pos) _)
                _ = max (1 / (1 - |psi| / phi)) 1 * phi ^ N := by ring
            | succ t =>
              simp only [errScale]
              calc ∑ j ∈ Finset.range (N + 1), phi ^ j * ((((N - j : ℕ) : ℝ) + 1) ^ t * phi ^ (N - j))
                  ≤ ∑ _j ∈ Finset.range (N + 1), (N + 1 : ℝ) ^ t * phi ^ N := by
                    refine Finset.sum_le_sum fun j hj => ?_
                    rw [Finset.mem_range] at hj
                    have hpow : phi ^ j * phi ^ (N - j) = phi ^ N := by
                      rw [← pow_add]; congr 1; omega
                    have hle : (((N - j : ℕ) : ℝ) + 1) ^ t ≤ (N + 1 : ℝ) ^ t := by
                      refine pow_le_pow_left₀ (by positivity) ?_ t
                      have : N - j ≤ N := Nat.sub_le N j
                      exact_mod_cast Nat.add_le_add_right this 1
                    calc phi ^ j * ((((N - j : ℕ) : ℝ) + 1) ^ t * phi ^ (N - j))
                        = (((N - j : ℕ) : ℝ) + 1) ^ t * (phi ^ j * phi ^ (N - j)) := by ring
                      _ = (((N - j : ℕ) : ℝ) + 1) ^ t * phi ^ N := by rw [hpow]
                      _ ≤ (N + 1 : ℝ) ^ t * phi ^ N :=
                          mul_le_mul_of_nonneg_right hle (pow_nonneg (le_of_lt phi_pos) _)
                _ = (N + 1 : ℝ) ^ (t + 1) * phi ^ N := by
                    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
                      Nat.cast_one]
                    ring
                _ = 1 * ((N + 1 : ℝ) ^ (t + 1) * phi ^ N) := (one_mul _).symm
                _ ≤ max (1 / (1 - |psi| / phi)) 1 * ((N + 1 : ℝ) ^ (t + 1) * phi ^ N) :=
                    mul_le_mul_of_nonneg_right (le_max_right _ _)
                      (mul_nonneg (by positivity) (pow_nonneg (le_of_lt phi_pos) _))
        _ = cA * Cs * max (1 / (1 - |psi| / phi)) 1 * ((N + 1 : ℝ) ^ s * phi ^ N) := by ring
    calc |∑ j ∈ Finset.range (N + 1), cB * psi ^ j * convR f2 s (N - j) +
            ∑ j ∈ Finset.range (N + 1), cA * phi ^ j *
              (convR f2 s (N - j) - cA ^ (s + 1) * (Nat.choose (N - j + s) s : ℝ) * phi ^ (N - j))|
        ≤ |∑ j ∈ Finset.range (N + 1), cB * psi ^ j * convR f2 s (N - j)| +
          |∑ j ∈ Finset.range (N + 1), cA * phi ^ j *
            (convR f2 s (N - j) - cA ^ (s + 1) * (Nat.choose (N - j + s) s : ℝ) * phi ^ (N - j))| :=
          abs_add_le _ _
      _ ≤ cB * Ks * (1 / (1 - |psi| / phi)) * ((N + 1 : ℝ) ^ s * phi ^ N) +
          cA * Cs * max (1 / (1 - |psi| / phi)) 1 * ((N + 1 : ℝ) ^ s * phi ^ N) :=
          add_le_add hpart1 hpart2
      _ = (cB * Ks * (1 / (1 - |psi| / phi)) + cA * Cs * max (1 / (1 - |psi| / phi)) 1) *
            ((N + 1 : ℝ) ^ s * phi ^ N) := by ring

/-! ### Part 5: Tail bound for `m ≥ 2` and convergence to `1` -/

private lemma tail_bound {n k : ℕ} (_hk : 0 < k) :
    (∑ m ∈ Finset.Icc 2 n, (countMin n k m : ℝ)) ≤
      (n : ℝ) * (n + 1 : ℝ) ^ k * (3 / 2 : ℝ) ^ n := by
  have hterm : ∀ m ∈ Finset.Icc 2 n,
      (countMin n k m : ℝ) ≤ (n + 1 : ℝ) ^ k * (3 / 2 : ℝ) ^ n := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    by_cases hle : k * m ≤ n
    · rw [countMin_eq_convNat (by omega) hle, convNat_cast]
      have h1 : convR (fun j => (compGe (m + 1) j : ℝ)) k (n - k * m) ≤
          convR (fun j => (3 / 2 : ℝ) ^ j) k (n - k * m) := by
        refine convR_mono (fun j => Nat.cast_nonneg _) (fun j => ?_) k (n - k * m)
        exact le_trans (by exact_mod_cast compGe_mono (show 3 ≤ m + 1 by omega)) (compGe_three_le j)
      rw [convR_geom] at h1
      refine le_trans h1 ?_
      have hch : (Nat.choose (n - k * m + k) k : ℝ) ≤ (n + 1 : ℝ) ^ k := by
        refine le_trans (choose_le_pow (n - k * m) k) ?_
        refine pow_le_pow_left₀ (by positivity) ?_ k
        have : n - k * m ≤ n := Nat.sub_le n _
        exact_mod_cast Nat.add_le_add_right this 1
      have hpow : (3 / 2 : ℝ) ^ (n - k * m) ≤ (3 / 2 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le n _)
      exact mul_le_mul hch hpow (by positivity) (by positivity)
    · rw [countMin_eq_zero_of_lt (by omega), Nat.cast_zero]
      positivity
  calc ∑ m ∈ Finset.Icc 2 n, (countMin n k m : ℝ)
      ≤ ∑ _m ∈ Finset.Icc 2 n, (n + 1 : ℝ) ^ k * (3 / 2 : ℝ) ^ n := Finset.sum_le_sum hterm
    _ = ((Finset.Icc 2 n).card : ℝ) * ((n + 1 : ℝ) ^ k * (3 / 2 : ℝ) ^ n) := by
        simp [Finset.sum_const]
    _ ≤ (n : ℝ) * ((n + 1 : ℝ) ^ k * (3 / 2 : ℝ) ^ n) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hcard : (Finset.Icc 2 n).card ≤ n := by simp [Nat.card_Icc]
        exact_mod_cast hcard
    _ = (n : ℝ) * (n + 1 : ℝ) ^ k * (3 / 2 : ℝ) ^ n := by ring

private lemma tendsto_nat_mul_pow_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * r ^ n) atTop (𝓝 0) := by
  let s : ℝ := (1 + r) / 2
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hrs : r < s := by dsimp [s]; linarith
  let a : ℝ := s / r
  have ha1 : 1 < a := by dsimp [a]; rw [one_lt_div hr0]; exact hrs
  have hbernoulli : ∀ n : ℕ, (n : ℝ) * (a - 1) ≤ a ^ n := by
    intro n
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ a - 1 by linarith) n
    have h1 : 1 + (a - 1) = a := by ring
    rw [h1] at h
    linarith
  have hbound : ∀ n : ℕ, (n : ℝ) * r ^ n ≤ (1 / (a - 1)) * s ^ n := by
    intro n
    have ha0 : 0 < a - 1 := by linarith
    have hs_eq : s ^ n = a ^ n * r ^ n := by
      have ha_def : a = s / r := rfl
      rw [ha_def, div_pow s r n, div_mul_cancel₀ _ (pow_ne_zero n (ne_of_gt hr0))]
    rw [hs_eq]
    have h1 : (n : ℝ) * (a - 1) * r ^ n ≤ a ^ n * r ^ n :=
      mul_le_mul_of_nonneg_right (hbernoulli n) (pow_nonneg (le_of_lt hr0) _)
    have h2 : (n : ℝ) * r ^ n * (a - 1) ≤ a ^ n * r ^ n := by linarith
    calc (n : ℝ) * r ^ n = ((n : ℝ) * r ^ n * (a - 1)) / (a - 1) := by field_simp
      _ ≤ (a ^ n * r ^ n) / (a - 1) := div_le_div_of_nonneg_right h2 (le_of_lt ha0)
      _ = 1 / (a - 1) * (a ^ n * r ^ n) := by ring
  refine squeeze_zero (fun n => by positivity) hbound ?_
  have hs_lim : Tendsto (fun n : ℕ => s ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1
  simpa using hs_lim.const_mul (1 / (a - 1))

private lemma tendsto_choose_ratio (k : ℕ) :
    Tendsto (fun n : ℕ => (Nat.choose n k : ℝ) * (k.factorial : ℝ) / (n : ℝ) ^ k) atTop (𝓝 1) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      (Nat.choose n k : ℝ) * (k.factorial : ℝ) / (n : ℝ) ^ k =
        ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop (max k 1)] with n hn
    have hnk : k ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hdesc : (Nat.choose n k : ℝ) * (k.factorial : ℝ) = (Nat.descFactorial n k : ℝ) := by
      have := Nat.descFactorial_eq_factorial_mul_choose n k
      rw [mul_comm] at this
      exact_mod_cast this.symm
    rw [hdesc, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    have hpow : (n : ℝ) ^ k = ∏ _i ∈ Finset.range k, (n : ℝ) := by simp
    rw [hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hni : i ≤ n := by omega
    rw [Nat.cast_sub hni]
    field_simp
  rw [tendsto_congr' hev]
  have hprod : Tendsto (fun n : ℕ => ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ)))
      atTop (𝓝 (∏ _i ∈ Finset.range k, (1 : ℝ))) := by
    refine tendsto_finsetProd _ fun i _ => ?_
    have h0 : Tendsto (fun n : ℕ => (i : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub h0
  simpa using hprod

private lemma tendsto_one_add_inv_pow (k : ℕ) :
    Tendsto (fun n : ℕ => ((n + 1 : ℝ) / (n : ℝ)) ^ k) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (n + 1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hev : ∀ᶠ n : ℕ in atTop, (n + 1 : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp
    rw [tendsto_congr' hev]
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add h0
  simpa using h1.pow k

private theorem main_proof : ∀ k : ℕ, 0 < k → Asymptotics.IsEquivalent atTop
    (fun n : ℕ => (count n k : ℝ))
    (fun n : ℕ => (n : ℝ) ^ k * phi ^ n /
      (phi ^ (2 * k + 1) * (Real.sqrt 5) ^ (k + 1) * k.factorial)) := by
  intro k hk
  set D : ℝ := phi ^ (2 * k + 1) * (Real.sqrt 5) ^ (k + 1) * (k.factorial : ℝ)
  have hDpos : 0 < D := by
    dsimp only [D]
    have h1 : 0 < phi ^ (2 * k + 1) := pow_pos phi_pos _
    have h2 : 0 < (Real.sqrt 5) ^ (k + 1) := pow_pos sqrt5_pos _
    have h3 : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    positivity
  let v : ℕ → ℝ := fun n => (n : ℝ) ^ k * phi ^ n / D
  have hv_ne : ∀ᶠ n : ℕ in atTop, v n ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    dsimp only [v]
    have hn0 : (0 : ℝ) < (n : ℝ) ^ k := pow_pos (by exact_mod_cast hn) k
    have hphi0 : 0 < phi ^ n := pow_pos phi_pos n
    exact ne_of_gt (div_pos (mul_pos hn0 hphi0) hDpos)
  rw [Asymptotics.isEquivalent_iff_tendsto_one hv_ne]
  rcases convR_f2_approx k with ⟨Ck, hCk0, hCk⟩
  -- Compare (count n k : ℝ) / v n to (Nat.choose n k * k!) / n^k
  let mainRatio : ℕ → ℝ := fun n => (Nat.choose n k : ℝ) * (k.factorial : ℝ) / (n : ℝ) ^ k
  have hdiff_zero : Tendsto (fun n : ℕ => (count n k : ℝ) / v n - mainRatio n) atTop (𝓝 0) := by
    let err1 : ℕ → ℝ := fun n =>
      D * Ck * ((n + 1 : ℝ) / (n : ℝ)) ^ (k - 1) * (1 / (n : ℝ))
    let err2 : ℕ → ℝ := fun n =>
      D * ((n + 1 : ℝ) / (n : ℝ)) ^ k * ((n : ℝ) * ((3 / 2 : ℝ) / phi) ^ n)
    have herr_lim : Tendsto (fun n : ℕ => err1 n + err2 n) atTop (𝓝 0) := by
      have h1 : Tendsto err1 atTop (𝓝 0) := by
        have hpow := tendsto_one_add_inv_pow (k - 1)
        have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa [err1] using (hpow.const_mul (D * Ck)).mul hinv
      have h2 : Tendsto err2 atTop (𝓝 0) := by
        have hpow := tendsto_one_add_inv_pow k
        have hq0 : 0 < (3 / 2 : ℝ) / phi := div_pos (by norm_num) phi_pos
        have hq1 : (3 / 2 : ℝ) / phi < 1 := (div_lt_one phi_pos).mpr phi_gt_three_halves
        have hgeom := tendsto_nat_mul_pow_zero hq0 hq1
        simpa [err2] using (hpow.const_mul D).mul hgeom
      simpa using h1.add h2
    have hbound : ∀ᶠ n : ℕ in atTop,
        |(count n k : ℝ) / v n - mainRatio n| ≤ err1 n + err2 n := by
      filter_upwards [Filter.eventually_ge_atTop (max k 1)] with n hn
      have hnk : k ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hvn_pos : 0 < v n := div_pos (mul_pos (pow_pos hn_pos k) (pow_pos phi_pos n)) hDpos
      -- Split count n k = countMin n k 1 + ∑_{m=2}^n countMin n k m
      have hsplit_sum : (count n k : ℝ) =
          (countMin n k 1 : ℝ) + ∑ m ∈ Finset.Icc 2 n, (countMin n k m : ℝ) := by
        rw [count_eq_sum_countMin hk, Nat.cast_sum]
        have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
          ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
      have hm1_eq : (countMin n k 1 : ℝ) = convR f2 k (n - k) := by
        rw [countMin_eq_convNat (m := 1) le_rfl (by omega), convNat_cast]
        have h1 : n - k * 1 = n - k := by omega
        rw [h1]
        have hfn : (fun j => (compGe (1 + 1) j : ℝ)) = f2 := funext fun j => (f2_eq_compGe j).symm
        rw [hfn]
      -- Main term of m = 1 equals mainRatio n * v n
      have hmain_eq : cA ^ (k + 1) * (Nat.choose (n - k + k) k : ℝ) * phi ^ (n - k) =
          mainRatio n * v n := by
        have hnk_eq : n - k + k = n := Nat.sub_add_cancel hnk
        rw [hnk_eq]
        dsimp only [mainRatio, v, D, cA]
        have hphi_split : phi ^ n = phi ^ k * phi ^ (n - k) := by
          rw [← pow_add, add_comm, Nat.sub_add_cancel hnk]
        have hphi_2k : phi ^ (2 * k + 1) = phi ^ (k + 1) * phi ^ k := by
          rw [← pow_add]; congr 1; omega
        have hne_n : (n : ℝ) ^ k ≠ 0 := pow_ne_zero k (ne_of_gt hn_pos)
        have hne_phi : phi ≠ 0 := ne_of_gt phi_pos
        have hne_sq : Real.sqrt 5 ≠ 0 := ne_of_gt sqrt5_pos
        have hne_fac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
        rw [hphi_split, hphi_2k, one_div, inv_pow, mul_pow]
        field_simp
      -- Bound |countMin n k 1 - mainRatio n * v n|
      have herr1_raw : |(countMin n k 1 : ℝ) - mainRatio n * v n| ≤
          Ck * (n + 1 : ℝ) ^ (k - 1) * phi ^ n := by
        rw [hm1_eq, ← hmain_eq]
        have h := hCk (n - k)
        cases hk_eq : k with
        | zero => omega
        | succ s =>
          simp only [hk_eq, errScale] at h ⊢
          have hsub1 : s + 1 - 1 = s := by omega
          rw [hsub1]
          refine le_trans h ?_
          have h1 : (((n - (s + 1) : ℕ) : ℝ) + 1) ^ s ≤ (n + 1 : ℝ) ^ s := by
            refine pow_le_pow_left₀ (by positivity) ?_ s
            have : n - (s + 1) ≤ n := Nat.sub_le n _
            exact_mod_cast Nat.add_le_add_right this 1
          have h2 : phi ^ (n - (s + 1)) ≤ phi ^ n :=
            pow_le_pow_right₀ (le_of_lt phi_gt_one) (Nat.sub_le n _)
          calc Ck * ((((n - (s + 1) : ℕ) : ℝ) + 1) ^ s * phi ^ (n - (s + 1)))
              ≤ Ck * ((n + 1 : ℝ) ^ s * phi ^ n) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul h1 h2 (pow_nonneg (le_of_lt phi_pos) _) (by positivity)) hCk0
            _ = Ck * (n + 1 : ℝ) ^ s * phi ^ n := by ring
      -- Bound tail ∑_{m=2}^n countMin n k m
      have herr2_raw : |∑ m ∈ Finset.Icc 2 n, (countMin n k m : ℝ)| ≤
          (n : ℝ) * (n + 1 : ℝ) ^ k * (3 / 2 : ℝ) ^ n := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)]
        exact tail_bound hk
      -- Divide by v n
      have hdiv_eq : (count n k : ℝ) / v n - mainRatio n =
          ((countMin n k 1 : ℝ) - mainRatio n * v n) / v n +
            (∑ m ∈ Finset.Icc 2 n, (countMin n k m : ℝ)) / v n := by
        rw [hsplit_sum]
        have hv0 : v n ≠ 0 := ne_of_gt hvn_pos
        field_simp
        ring
      rw [hdiv_eq]
      have hd1 : |((countMin n k 1 : ℝ) - mainRatio n * v n) / v n| ≤ err1 n := by
        rw [abs_div, abs_of_pos hvn_pos]
        refine le_trans (div_le_div_of_nonneg_right herr1_raw (le_of_lt hvn_pos)) ?_
        dsimp only [v, err1]
        have hnk_pow : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
          cases hk_eq : k with
          | zero => omega
          | succ s => simp [pow_succ]
        rw [div_pow, hnk_pow]
        have hne_n : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        have hne_nk1 : (n : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hne_n
        have hne_phi : phi ^ n ≠ 0 := pow_ne_zero n (ne_of_gt phi_pos)
        have hne_D : D ≠ 0 := ne_of_gt hDpos
        have heq : Ck * (n + 1 : ℝ) ^ (k - 1) * phi ^ n / ((n : ℝ) ^ (k - 1) * (n : ℝ) * phi ^ n / D) =
            D * Ck * ((n + 1 : ℝ) ^ (k - 1) / (n : ℝ) ^ (k - 1)) * (1 / (n : ℝ)) := by
          field_simp
        rw [heq]
      have hd2 : |(∑ m ∈ Finset.Icc 2 n, (countMin n k m : ℝ)) / v n| ≤ err2 n := by
        rw [abs_div, abs_of_pos hvn_pos]
        refine le_trans (div_le_div_of_nonneg_right herr2_raw (le_of_lt hvn_pos)) ?_
        dsimp only [v, err2]
        rw [div_pow (n + 1 : ℝ) (n : ℝ), div_pow (3 / 2 : ℝ) phi]
        have hne_n : (n : ℝ) ^ k ≠ 0 := pow_ne_zero k (ne_of_gt hn_pos)
        have hne_phi : phi ^ n ≠ 0 := pow_ne_zero n (ne_of_gt phi_pos)
        have hne_D : D ≠ 0 := ne_of_gt hDpos
        have heq : (n : ℝ) * (n + 1 : ℝ) ^ k * (3 / 2 : ℝ) ^ n / ((n : ℝ) ^ k * phi ^ n / D) =
            D * ((n + 1 : ℝ) ^ k / (n : ℝ) ^ k) * ((n : ℝ) * ((3 / 2 : ℝ) ^ n / phi ^ n)) := by
          field_simp
        rw [heq]
      exact le_trans (abs_add_le _ _) (add_le_add hd1 hd2)
    exact squeeze_zero_norm' hbound herr_lim
  have hmain_lim : Tendsto mainRatio atTop (𝓝 1) := tendsto_choose_ratio k
  have hsum : Tendsto (fun n : ℕ => ((count n k : ℝ) / v n - mainRatio n) + mainRatio n)
      atTop (𝓝 (0 + 1)) := hdiff_zero.add hmain_lim
  simpa [Pi.div_def] using hsum

end

end OMA.P_oeis_a238342

theorem OMA.solution : type_of% @OMA.S_oeis_a238342.main :=
  OMA.P_oeis_a238342.main_proof
