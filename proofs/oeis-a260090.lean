import OMAStatements.S_oeis_a260090
import Mathlib

/-!
# Proof of OEIS A260090

We prove that for every `n ≥ 1` with `n ≠ 3`, the maximum number of kings on an `n × n` board
such that each king attacks at most one other king is
`a(n) = n(n+2)/3 + [n mod 3 = 2]/3 - [n mod 6 = 2]`,
which equals `⌊(n + 1)^2 / 3⌋ - [n mod 6 = 2]`.

## Proof outline
1. **Corner-set encoding & upper bound**: Assign each square `(x, y) ∈ Fin n × Fin n` its four unit
   corners `cornerSet (x, y) = {x, x+1} × {y, y+1} ⊆ Fin (n+1) × Fin (n+1)`. Two distinct kings
   attack each other iff their corner sets intersect, and in that case they share at most 2 corners.
   In any `good` placement `S`, each corner of `U = ⋃_{p ∈ S} cornerSet p` is covered once or twice,
   yielding `4 |S| = |U| + |U₂|`. Double-counting corners in `U₂` against the set `M` of ordered
   attacking pairs in `S × S` gives `|U₂| ≤ |M| ≤ |S|` with `|M|` even. Hence `3 |S| ≤ (n + 1)^2`,
   and when `|S|` is odd, `|M| ≤ |S| - 1` yields the stronger bound `3 |S| + 1 ≤ (n + 1)^2`,
   accounting for the `-1` adjustment when `n ≡ 2 (mod 6)`.
2. **Tile packing & lower bound**: Any collection of pairwise disjoint subregions of
   `Fin (n+1) × Fin (n+1)` packed with `good` king placements merges into a `good` placement.
   Using `3×2`, `2×3`, and `2×2` atomic tiles, rectangular strips, and pinwheel packings for
   `5×5`, `7×7`, and `10×10`, we pack `(n+1) × (n+1)` in each residue class `n + 1 (mod 6)`
   to match the upper bound exactly.
-/

namespace OMA.A260090Proof

open OMA.S_oeis_a260090 Finset

/-- The target integer value `⌊(n + 1)^2 / 3⌋ - [n mod 6 = 2]`. -/
def target (n : ℕ) : ℕ :=
  (n + 1) ^ 2 / 3 - if n % 6 = 2 then 1 else 0

/-- The four grid corners of the unit square `p : Fin n × Fin n` inside `Fin (n+1) × Fin (n+1)`. -/
def cornerSet {n : ℕ} (p : Fin n × Fin n) : Finset (Fin (n + 1) × Fin (n + 1)) :=
  {(⟨p.1.val, Nat.lt_succ_of_lt p.1.isLt⟩, ⟨p.2.val, Nat.lt_succ_of_lt p.2.isLt⟩),
   (⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩, ⟨p.2.val, Nat.lt_succ_of_lt p.2.isLt⟩),
   (⟨p.1.val, Nat.lt_succ_of_lt p.1.isLt⟩, ⟨p.2.val + 1, Nat.succ_lt_succ p.2.isLt⟩),
   (⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩, ⟨p.2.val + 1, Nat.succ_lt_succ p.2.isLt⟩)}

lemma mem_cornerSet {n : ℕ} {p : Fin n × Fin n} {v : Fin (n + 1) × Fin (n + 1)} :
    v ∈ cornerSet p ↔
      (v.1.val = p.1.val ∨ v.1.val = p.1.val + 1) ∧
      (v.2.val = p.2.val ∨ v.2.val = p.2.val + 1) := by
  constructor
  · intro hv
    simp only [cornerSet, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp
  · rintro ⟨h1, h2⟩
    simp only [cornerSet, mem_insert, mem_singleton, Prod.ext_iff, Fin.ext_iff]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))

lemma cornerSet_card {n : ℕ} (p : Fin n × Fin n) : (cornerSet p).card = 4 := by
  simp only [cornerSet]
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp [Prod.ext_iff, Fin.ext_iff]
  · simp [Prod.ext_iff, Fin.ext_iff]
  · simp [Prod.ext_iff, Fin.ext_iff]

lemma adj_symm {n : ℕ} {p q : Fin n × Fin n} (h : adj p q) : adj q p := by
  refine ⟨h.1.symm, ?_, ?_⟩
  · have := h.2.1; omega
  · have := h.2.2; omega

lemma adj_irrefl {n : ℕ} (p : Fin n × Fin n) : ¬ adj p p :=
  fun h => h.1 rfl

lemma adj_of_mem_cornerSet {n : ℕ} {p q : Fin n × Fin n} {v : Fin (n + 1) × Fin (n + 1)}
    (hpq : p ≠ q) (hp : v ∈ cornerSet p) (hq : v ∈ cornerSet q) : adj p q := by
  rw [mem_cornerSet] at hp hq
  refine ⟨hpq, ?_, ?_⟩ <;> omega

lemma exists_mem_cornerSet_of_adj {n : ℕ} {p q : Fin n × Fin n} (h : adj p q) :
    ∃ v : Fin (n + 1) × Fin (n + 1), v ∈ cornerSet p ∧ v ∈ cornerSet q := by
  refine ⟨(⟨max p.1.val q.1.val, by omega⟩, ⟨max p.2.val q.2.val, by omega⟩), ?_, ?_⟩
  · rw [mem_cornerSet]
    dsimp only
    have h1 := h.2.1; have h2 := h.2.2
    constructor <;> omega
  · rw [mem_cornerSet]
    dsimp only
    have h1 := h.2.1; have h2 := h.2.2
    constructor <;> omega

lemma card_cornerSet_inter_le_two {n : ℕ} {p q : Fin n × Fin n} (hpq : p ≠ q) :
    (cornerSet p ∩ cornerSet q).card ≤ 2 := by
  have hdiff : p.1.val ≠ q.1.val ∨ p.2.val ≠ q.2.val := by
    by_contra h
    push Not at h
    exact hpq (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  rcases hdiff with h1 | h2
  · rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hsub : cornerSet p ∩ cornerSet q ⊆
          {(⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩, ⟨p.2.val, Nat.lt_succ_of_lt p.2.isLt⟩),
           (⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩,
            ⟨p.2.val + 1, Nat.succ_lt_succ p.2.isLt⟩)} := by
        intro v hv
        rw [mem_inter, mem_cornerSet, mem_cornerSet] at hv
        simp only [mem_insert, mem_singleton, Prod.ext_iff, Fin.ext_iff]
        omega
      exact (card_le_card hsub).trans (card_le_two)
    · have hsub : cornerSet p ∩ cornerSet q ⊆
          {(⟨p.1.val, Nat.lt_succ_of_lt p.1.isLt⟩, ⟨p.2.val, Nat.lt_succ_of_lt p.2.isLt⟩),
           (⟨p.1.val, Nat.lt_succ_of_lt p.1.isLt⟩,
            ⟨p.2.val + 1, Nat.succ_lt_succ p.2.isLt⟩)} := by
        intro v hv
        rw [mem_inter, mem_cornerSet, mem_cornerSet] at hv
        simp only [mem_insert, mem_singleton, Prod.ext_iff, Fin.ext_iff]
        omega
      exact (card_le_card hsub).trans (card_le_two)
  · rcases lt_or_gt_of_ne h2 with hlt | hgt
    · have hsub : cornerSet p ∩ cornerSet q ⊆
          {(⟨p.1.val, Nat.lt_succ_of_lt p.1.isLt⟩, ⟨p.2.val + 1, Nat.succ_lt_succ p.2.isLt⟩),
           (⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩,
            ⟨p.2.val + 1, Nat.succ_lt_succ p.2.isLt⟩)} := by
        intro v hv
        rw [mem_inter, mem_cornerSet, mem_cornerSet] at hv
        simp only [mem_insert, mem_singleton, Prod.ext_iff, Fin.ext_iff]
        omega
      exact (card_le_card hsub).trans (card_le_two)
    · have hsub : cornerSet p ∩ cornerSet q ⊆
          {(⟨p.1.val, Nat.lt_succ_of_lt p.1.isLt⟩, ⟨p.2.val, Nat.lt_succ_of_lt p.2.isLt⟩),
           (⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩,
            ⟨p.2.val, Nat.lt_succ_of_lt p.2.isLt⟩)} := by
        intro v hv
        rw [mem_inter, mem_cornerSet, mem_cornerSet] at hv
        simp only [mem_insert, mem_singleton, Prod.ext_iff, Fin.ext_iff]
        omega
      exact (card_le_card hsub).trans (card_le_two)

/-! ### Part 1: Upper bound via corner double counting -/

section UpperBound

lemma cover_card_le_two {n : ℕ} {S : Finset (Fin n × Fin n)} (hS : good S)
    (v : Fin (n + 1) × Fin (n + 1)) :
    (S.filter fun p => v ∈ cornerSet p).card ≤ 2 := by
  by_contra h
  push Not at h
  set C := S.filter fun p => v ∈ cornerSet p
  have hne : C.Nonempty := card_pos.mp (by omega)
  obtain ⟨p, hp⟩ := hne
  have hpS : p ∈ S := (mem_filter.mp hp).1
  have hpv : v ∈ cornerSet p := (mem_filter.mp hp).2
  have hsub : C.erase p ⊆ S.filter fun q => adj p q := by
    intro q hq
    rw [mem_erase] at hq
    rw [mem_filter]
    exact ⟨(mem_filter.mp hq.2).1, adj_of_mem_cornerSet hq.1.symm hpv (mem_filter.mp hq.2).2⟩
  have hle : (C.erase p).card ≤ (S.filter fun q => adj p q).card := card_le_card hsub
  have herase : (C.erase p).card = C.card - 1 := card_erase_of_mem hp
  have hgood := hS p hpS
  omega

lemma even_card_adj_pairs {n : ℕ} (S : Finset (Fin n × Fin n)) :
    Even ((S ×ˢ S).filter fun pq => adj pq.1 pq.2).card := by
  set M := (S ×ˢ S).filter fun pq => adj pq.1 pq.2
  let idx : Fin n × Fin n → ℕ := fun p => p.1.val * n + p.2.val
  have hidx_inj : Function.Injective idx := by
    intro p q h
    dsimp [idx] at h
    have hp2 := p.2.isLt
    have hq2 := q.2.isLt
    have h1 : p.1.val = q.1.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · nlinarith
      · nlinarith
    have h2 : p.2.val = q.2.val := by rw [h1] at h; omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  set M₁ := M.filter fun pq => idx pq.1 < idx pq.2
  set M₂ := M.filter fun pq => idx pq.2 < idx pq.1
  have hdisj : Disjoint M₁ M₂ := by
    rw [disjoint_left]
    intro pq h1 h2
    simp only [M₁, M₂, mem_filter] at h1 h2
    omega
  have hunion : M₁ ∪ M₂ = M := by
    ext pq
    simp only [M₁, M₂, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hM
      have hne : pq.1 ≠ pq.2 := (mem_filter.mp hM).2.1
      have hidx_ne : idx pq.1 ≠ idx pq.2 := fun heq => hne (hidx_inj heq)
      rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
      · exact Or.inl ⟨hM, hlt⟩
      · exact Or.inr ⟨hM, hgt⟩
  have hcard_eq : M₁.card = M₂.card := by
    refine card_bij (fun pq _ => pq.swap) ?_ ?_ ?_
    · intro pq hpq
      simp only [M₁, M₂, M, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hpq ⊢
      exact ⟨⟨⟨hpq.1.1.2, hpq.1.1.1⟩, adj_symm hpq.1.2⟩, hpq.2⟩
    · intro a _ b _ hab
      exact Prod.swap_injective hab
    · intro pq hpq
      refine ⟨pq.swap, ?_, Prod.swap_swap pq⟩
      simp only [M₁, M₂, M, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hpq ⊢
      exact ⟨⟨⟨hpq.1.1.2, hpq.1.1.1⟩, adj_symm hpq.1.2⟩, hpq.2⟩
  rw [← hunion, card_union_of_disjoint hdisj, hcard_eq]
  exact ⟨M₂.card, rfl⟩

lemma upper_bound_core {n : ℕ} {S : Finset (Fin n × Fin n)} (hS : good S) :
    3 * S.card ≤ (n + 1) ^ 2 ∧ (Odd S.card → 3 * S.card + 1 ≤ (n + 1) ^ 2) := by
  set U := S.biUnion cornerSet
  set cover : Fin (n + 1) × Fin (n + 1) → Finset (Fin n × Fin n) :=
    fun v => S.filter fun p => v ∈ cornerSet p
  set U₂ := U.filter fun v => (cover v).card = 2
  set M := (S ×ˢ S).filter fun pq => adj pq.1 pq.2
  -- 1. |U| ≤ (n + 1)^2
  have hU_le : U.card ≤ (n + 1) ^ 2 := by
    calc U.card ≤ (univ : Finset (Fin (n + 1) × Fin (n + 1))).card := card_le_univ U
      _ = (n + 1) ^ 2 := by simp [sq]
  -- 2. 4 * |S| = |U| + |U₂|
  have h4S : 4 * S.card = U.card + U₂.card := by
    have hsum1 : ∑ p ∈ S, (cornerSet p).card = 4 * S.card := by
      simp [cornerSet_card, mul_comm]
    have hsum2 : ∑ p ∈ S, (cornerSet p).card = ∑ v ∈ U, (cover v).card := by
      calc ∑ p ∈ S, (cornerSet p).card
          = ∑ p ∈ S, ∑ v ∈ U, if v ∈ cornerSet p then 1 else 0 := by
            refine sum_congr rfl fun p hp => ?_
            rw [sum_boole, Nat.cast_id]
            congr 1
            ext v
            simp only [mem_filter, U, mem_biUnion]
            exact ⟨fun h => ⟨⟨p, hp, h⟩, h⟩, fun h => h.2⟩
        _ = ∑ v ∈ U, ∑ p ∈ S, if v ∈ cornerSet p then 1 else 0 := sum_comm
        _ = ∑ v ∈ U, (cover v).card := by
            refine sum_congr rfl fun v _ => ?_
            rw [sum_boole, Nat.cast_id]
    have hsum3 : ∑ v ∈ U, (cover v).card = U.card + U₂.card := by
      have hterm : ∀ v ∈ U, (cover v).card = 1 + if (cover v).card = 2 then 1 else 0 := by
        intro v hv
        have hpos : 1 ≤ (cover v).card := by
          rw [mem_biUnion] at hv
          obtain ⟨p, hp, hpv⟩ := hv
          exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hpv⟩⟩
        have hle2 : (cover v).card ≤ 2 := cover_card_le_two hS v
        split_ifs <;> omega
      rw [sum_congr rfl hterm, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      congr 1
      rw [sum_boole, Nat.cast_id]
    omega
  -- 3. |M| ≤ |S|
  have hM_le : M.card ≤ S.card := by
    have hM_eq : M.card = ∑ p ∈ S, (S.filter fun q => adj p q).card := by
      dsimp only [M]
      rw [card_eq_sum_ones, sum_filter, sum_product]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_boole, Nat.cast_id]
    calc M.card = ∑ p ∈ S, (S.filter fun q => adj p q).card := hM_eq
      _ ≤ ∑ _p ∈ S, 1 := sum_le_sum fun p hp => hS p hp
      _ = S.card := by simp
  -- 4. |U₂| ≤ |M|
  have hU2_le : U₂.card ≤ M.card := by
    have hlow : 2 * U₂.card ≤
        ∑ v ∈ U₂, ∑ pq ∈ M, if v ∈ cornerSet pq.1 ∧ v ∈ cornerSet pq.2 then 1 else 0 := by
      have h1 : ∀ v ∈ U₂,
          2 ≤ ∑ pq ∈ M, if v ∈ cornerSet pq.1 ∧ v ∈ cornerSet pq.2 then 1 else 0 := by
        intro v hv
        have hc2 : (cover v).card = 2 := (mem_filter.mp hv).2
        obtain ⟨p, q, hpq, hcov⟩ := card_eq_two.mp hc2
        have hp : p ∈ cover v := by rw [hcov]; simp
        have hq : q ∈ cover v := by rw [hcov]; simp
        have hpS : p ∈ S := (mem_filter.mp hp).1
        have hpv : v ∈ cornerSet p := (mem_filter.mp hp).2
        have hqS : q ∈ S := (mem_filter.mp hq).1
        have hqv : v ∈ cornerSet q := (mem_filter.mp hq).2
        have hadj1 : adj p q := adj_of_mem_cornerSet hpq hpv hqv
        have hadj2 : adj q p := adj_symm hadj1
        have hmem1 : (p, q) ∈ M := mem_filter.mpr ⟨mem_product.mpr ⟨hpS, hqS⟩, hadj1⟩
        have hmem2 : (q, p) ∈ M := mem_filter.mpr ⟨mem_product.mpr ⟨hqS, hpS⟩, hadj2⟩
        have hne : (p, q) ≠ (q, p) := fun h => hpq (congrArg Prod.fst h)
        rw [sum_boole, Nat.cast_id]
        have hsub : ({(p, q), (q, p)} : Finset _) ⊆
            M.filter fun pq => v ∈ cornerSet pq.1 ∧ v ∈ cornerSet pq.2 := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_filter.mpr ⟨hmem1, hpv, hqv⟩
          · exact mem_filter.mpr ⟨hmem2, hqv, hpv⟩
        calc 2 = ({(p, q), (q, p)} : Finset _).card := (card_pair hne).symm
          _ ≤ (M.filter fun pq => v ∈ cornerSet pq.1 ∧ v ∈ cornerSet pq.2).card :=
              card_le_card hsub
      calc 2 * U₂.card = ∑ _v ∈ U₂, 2 := by simp [mul_comm]
        _ ≤ ∑ v ∈ U₂, ∑ pq ∈ M, if v ∈ cornerSet pq.1 ∧ v ∈ cornerSet pq.2 then 1 else 0 :=
            sum_le_sum h1
    have hhigh :
        (∑ v ∈ U₂, ∑ pq ∈ M, if v ∈ cornerSet pq.1 ∧ v ∈ cornerSet pq.2 then 1 else 0) ≤
          2 * M.card := by
      rw [sum_comm]
      calc (∑ pq ∈ M, ∑ v ∈ U₂, if v ∈ cornerSet pq.1 ∧ v ∈ cornerSet pq.2 then 1 else 0)
          ≤ ∑ _pq ∈ M, 2 := by
            refine sum_le_sum fun pq hpq => ?_
            rw [sum_boole, Nat.cast_id]
            have hsub : (U₂.filter fun v => v ∈ cornerSet pq.1 ∧ v ∈ cornerSet pq.2) ⊆
                cornerSet pq.1 ∩ cornerSet pq.2 := by
              intro v hv
              exact mem_inter.mpr (mem_filter.mp hv).2
            exact (card_le_card hsub).trans
              (card_cornerSet_inter_le_two (mem_filter.mp hpq).2.1)
        _ = 2 * M.card := by simp [mul_comm]
    omega
  -- 5. Combine with Even |M|
  have hMeven : Even M.card := even_card_adj_pairs S
  refine ⟨by omega, fun hodd => ?_⟩
  obtain ⟨m, hm⟩ := hMeven
  obtain ⟨s, hs⟩ := hodd
  omega

lemma card_le_target {n : ℕ} {S : Finset (Fin n × Fin n)} (hS : good S) :
    S.card ≤ target n := by
  have ⟨h1, h2⟩ := upper_bound_core hS
  unfold target
  split_ifs with hmod
  · set q := n / 6
    have hn : n = 6 * q + 2 := by omega
    have hsq : (n + 1) ^ 2 = 3 * (12 * q ^ 2 + 12 * q + 3) := by rw [hn]; ring
    have hdiv : (n + 1) ^ 2 / 3 = 12 * q ^ 2 + 12 * q + 3 := by omega
    rw [hdiv]
    by_contra hgt
    have heq : S.card = 12 * q ^ 2 + 12 * q + 3 := by omega
    have hodd : Odd S.card := ⟨6 * q ^ 2 + 6 * q + 1, by omega⟩
    have := h2 hodd
    omega
  · omega

lemma a_le_target (n : ℕ) : a n ≤ target n := by
  unfold a
  refine Finset.sup_le fun S hS => ?_
  exact card_le_target (mem_filter.mp hS).2

end UpperBound

/-! ### Part 2: Tile-packing framework and lower bound -/

section LowerBound

/-- An axis-aligned rectangle `[a, b) × [c, d)` inside `Fin (n+1) × Fin (n+1)`. -/
def rect (n a b c d : ℕ) : Finset (Fin (n + 1) × Fin (n + 1)) :=
  univ.filter fun v => a ≤ v.1.val ∧ v.1.val < b ∧ c ≤ v.2.val ∧ v.2.val < d

/-- `S` is a valid king placement whose corner sets all lie inside `R`. -/
def Packed (n : ℕ) (R : Finset (Fin (n + 1) × Fin (n + 1))) (S : Finset (Fin n × Fin n)) : Prop :=
  good S ∧ ∀ p ∈ S, cornerSet p ⊆ R

lemma good_of_card_le_two {n : ℕ} {S : Finset (Fin n × Fin n)} (hc : S.card ≤ 2) : good S := by
  intro p hp
  have hsub : (S.filter fun q => adj p q) ⊆ S.erase p := by
    intro q hq
    rw [mem_filter] at hq
    exact mem_erase.mpr ⟨hq.2.1.symm, hq.1⟩
  have hle := card_le_card hsub
  rw [card_erase_of_mem hp] at hle
  omega

lemma packed_empty (n : ℕ) (R : Finset (Fin (n + 1) × Fin (n + 1))) :
    ∃ S, Packed n R S ∧ S.card = 0 :=
  ⟨∅, ⟨by simp [good], by simp⟩, rfl⟩

lemma packed_mono {n : ℕ} {R R' : Finset (Fin (n + 1) × Fin (n + 1))}
    {S : Finset (Fin n × Fin n)} (h : Packed n R S) (hsub : R ⊆ R') : Packed n R' S :=
  ⟨h.1, fun p hp => (h.2 p hp).trans hsub⟩

lemma packed_union {n : ℕ} {R₁ R₂ : Finset (Fin (n + 1) × Fin (n + 1))}
    {S₁ S₂ : Finset (Fin n × Fin n)}
    (h1 : Packed n R₁ S₁) (h2 : Packed n R₂ S₂) (hdisj : Disjoint R₁ R₂) :
    Packed n (R₁ ∪ R₂) (S₁ ∪ S₂) ∧ (S₁ ∪ S₂).card = S₁.card + S₂.card := by
  have hno_cross : ∀ p ∈ S₁, ∀ q ∈ S₂, ¬ adj p q := by
    intro p hp q hq hadj
    obtain ⟨v, hvp, hvq⟩ := exists_mem_cornerSet_of_adj hadj
    exact disjoint_left.mp hdisj (h1.2 p hp hvp) (h2.2 q hq hvq)
  have hdisjS : Disjoint S₁ S₂ := by
    rw [disjoint_left]
    intro p hp1 hp2
    have hv : (⟨p.1.val, Nat.lt_succ_of_lt p.1.isLt⟩, ⟨p.2.val, Nat.lt_succ_of_lt p.2.isLt⟩) ∈
        cornerSet p := by simp [cornerSet]
    exact disjoint_left.mp hdisj (h1.2 p hp1 hv) (h2.2 p hp2 hv)
  refine ⟨⟨?_, ?_⟩, card_union_of_disjoint hdisjS⟩
  · intro p hp
    rw [mem_union] at hp
    rcases hp with hp1 | hp2
    · have hfilt : (S₁ ∪ S₂).filter (adj p) = S₁.filter (adj p) := by
        ext q
        simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨hq1 | hq2, hadj⟩
          · exact ⟨hq1, hadj⟩
          · exact absurd hadj (hno_cross p hp1 q hq2)
        · rintro ⟨hq1, hadj⟩
          exact ⟨Or.inl hq1, hadj⟩
      rw [hfilt]
      exact h1.1 p hp1
    · have hfilt : (S₁ ∪ S₂).filter (adj p) = S₂.filter (adj p) := by
        ext q
        simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨hq1 | hq2, hadj⟩
          · exact absurd (adj_symm hadj) (hno_cross q hq1 p hp2)
          · exact ⟨hq2, hadj⟩
        · rintro ⟨hq2, hadj⟩
          exact ⟨Or.inr hq2, hadj⟩
      rw [hfilt]
      exact h2.1 p hp2
  · intro p hp
    rw [mem_union] at hp
    rcases hp with hp1 | hp2
    · exact (h1.2 p hp1).trans subset_union_left
    · exact (h2.2 p hp2).trans subset_union_right

lemma packed_hsplit {n a m b c d k₁ k₂ : ℕ} (ham : a ≤ m) (hmb : m ≤ b)
    (h1 : ∃ S, Packed n (rect n a m c d) S ∧ S.card = k₁)
    (h2 : ∃ S, Packed n (rect n m b c d) S ∧ S.card = k₂) :
    ∃ S, Packed n (rect n a b c d) S ∧ S.card = k₁ + k₂ := by
  obtain ⟨S₁, hP1, hc1⟩ := h1
  obtain ⟨S₂, hP2, hc2⟩ := h2
  have hdisj : Disjoint (rect n a m c d) (rect n m b c d) := by
    rw [disjoint_left]
    intro v hv1 hv2
    simp only [rect, mem_filter] at hv1 hv2
    omega
  have hsub : rect n a m c d ∪ rect n m b c d ⊆ rect n a b c d := by
    intro v hv
    simp only [mem_union, rect, mem_filter, mem_univ, true_and] at hv ⊢
    omega
  obtain ⟨hPu, hcu⟩ := packed_union hP1 hP2 hdisj
  exact ⟨S₁ ∪ S₂, packed_mono hPu hsub, by omega⟩

lemma packed_vsplit {n a b c m d k₁ k₂ : ℕ} (hcm : c ≤ m) (hmd : m ≤ d)
    (h1 : ∃ S, Packed n (rect n a b c m) S ∧ S.card = k₁)
    (h2 : ∃ S, Packed n (rect n a b m d) S ∧ S.card = k₂) :
    ∃ S, Packed n (rect n a b c d) S ∧ S.card = k₁ + k₂ := by
  obtain ⟨S₁, hP1, hc1⟩ := h1
  obtain ⟨S₂, hP2, hc2⟩ := h2
  have hdisj : Disjoint (rect n a b c m) (rect n a b m d) := by
    rw [disjoint_left]
    intro v hv1 hv2
    simp only [rect, mem_filter] at hv1 hv2
    omega
  have hsub : rect n a b c m ∪ rect n a b m d ⊆ rect n a b c d := by
    intro v hv
    simp only [mem_union, rect, mem_filter, mem_univ, true_and] at hv ⊢
    omega
  obtain ⟨hPu, hcu⟩ := packed_union hP1 hP2 hdisj
  exact ⟨S₁ ∪ S₂, packed_mono hPu hsub, by omega⟩

lemma packed_2x2 {n a c : ℕ} (ha : a + 2 ≤ n + 1) (hc : c + 2 ≤ n + 1) :
    ∃ S, Packed n (rect n a (a + 2) c (c + 2)) S ∧ S.card = 1 := by
  let p : Fin n × Fin n := (⟨a, by omega⟩, ⟨c, by omega⟩)
  refine ⟨{p}, ⟨good_of_card_le_two (by simp), ?_⟩, by simp⟩
  intro q hq
  rw [mem_singleton.mp hq]
  intro v hv
  rw [mem_cornerSet] at hv
  dsimp [p] at hv
  simp only [rect, mem_filter, mem_univ, true_and]
  omega

lemma packed_3x2 {n a c : ℕ} (ha : a + 3 ≤ n + 1) (hc : c + 2 ≤ n + 1) :
    ∃ S, Packed n (rect n a (a + 3) c (c + 2)) S ∧ S.card = 2 := by
  let p₁ : Fin n × Fin n := (⟨a, by omega⟩, ⟨c, by omega⟩)
  let p₂ : Fin n × Fin n := (⟨a + 1, by omega⟩, ⟨c, by omega⟩)
  have hne : p₁ ≠ p₂ := by
    intro h
    have := congrArg (fun x => x.1.val) h
    dsimp [p₁, p₂] at this
    omega
  have hcard : ({p₁, p₂} : Finset _).card = 2 := card_pair hne
  refine ⟨{p₁, p₂}, ⟨good_of_card_le_two (by omega), ?_⟩, hcard⟩
  intro q hq v hv
  rw [mem_cornerSet] at hv
  simp only [mem_insert, mem_singleton] at hq
  simp only [rect, mem_filter, mem_univ, true_and]
  rcases hq with rfl | rfl <;> dsimp [p₁, p₂] at hv <;> omega

lemma packed_2x3 {n a c : ℕ} (ha : a + 2 ≤ n + 1) (hc : c + 3 ≤ n + 1) :
    ∃ S, Packed n (rect n a (a + 2) c (c + 3)) S ∧ S.card = 2 := by
  let p₁ : Fin n × Fin n := (⟨a, by omega⟩, ⟨c, by omega⟩)
  let p₂ : Fin n × Fin n := (⟨a, by omega⟩, ⟨c + 1, by omega⟩)
  have hne : p₁ ≠ p₂ := by
    intro h
    have := congrArg (fun x => x.2.val) h
    dsimp [p₁, p₂] at this
    omega
  have hcard : ({p₁, p₂} : Finset _).card = 2 := card_pair hne
  refine ⟨{p₁, p₂}, ⟨good_of_card_le_two (by omega), ?_⟩, hcard⟩
  intro q hq v hv
  rw [mem_cornerSet] at hv
  simp only [mem_insert, mem_singleton] at hq
  simp only [rect, mem_filter, mem_univ, true_and]
  rcases hq with rfl | rfl <;> dsimp [p₁, p₂] at hv <;> omega

lemma packed_3x2_strip {n a c q : ℕ} (ha : a + 3 ≤ n + 1) (hc : c + 2 * q ≤ n + 1) :
    ∃ S, Packed n (rect n a (a + 3) c (c + 2 * q)) S ∧ S.card = 2 * q := by
  induction q with
  | zero =>
    simpa using packed_empty n (rect n a (a + 3) c c)
  | succ q ih =>
    have h1 := ih (by omega)
    have h2 : ∃ S, Packed n (rect n a (a + 3) (c + 2 * q) (c + 2 * q + 2)) S ∧ S.card = 2 :=
      packed_3x2 ha (by omega)
    have h := packed_vsplit (m := c + 2 * q) (by omega) (by omega) h1 h2
    have heq : c + 2 * (q + 1) = c + 2 * q + 2 := by ring
    rw [heq]
    obtain ⟨S, hP, hcard⟩ := h
    exact ⟨S, hP, by omega⟩

lemma packed_3mul_2mul {n a c p q : ℕ} (ha : a + 3 * p ≤ n + 1) (hc : c + 2 * q ≤ n + 1) :
    ∃ S, Packed n (rect n a (a + 3 * p) c (c + 2 * q)) S ∧ S.card = 2 * p * q := by
  induction p with
  | zero =>
    simpa using packed_empty n (rect n a a c (c + 2 * q))
  | succ p ih =>
    have h1 := ih (by omega)
    have h2 : ∃ S, Packed n (rect n (a + 3 * p) (a + 3 * p + 3) c (c + 2 * q)) S ∧
        S.card = 2 * q :=
      packed_3x2_strip (by omega) hc
    have h := packed_hsplit (m := a + 3 * p) (by omega) (by omega) h1 h2
    have heq : a + 3 * (p + 1) = a + 3 * p + 3 := by ring
    rw [heq]
    obtain ⟨S, hP, hcard⟩ := h
    exact ⟨S, hP, by ring_nf at hcard ⊢; omega⟩

lemma packed_2x3_strip {n a c q : ℕ} (ha : a + 2 ≤ n + 1) (hc : c + 3 * q ≤ n + 1) :
    ∃ S, Packed n (rect n a (a + 2) c (c + 3 * q)) S ∧ S.card = 2 * q := by
  induction q with
  | zero =>
    simpa using packed_empty n (rect n a (a + 2) c c)
  | succ q ih =>
    have h1 := ih (by omega)
    have h2 : ∃ S, Packed n (rect n a (a + 2) (c + 3 * q) (c + 3 * q + 3)) S ∧ S.card = 2 :=
      packed_2x3 ha (by omega)
    have h := packed_vsplit (m := c + 3 * q) (by omega) (by omega) h1 h2
    have heq : c + 3 * (q + 1) = c + 3 * q + 3 := by ring
    rw [heq]
    obtain ⟨S, hP, hcard⟩ := h
    exact ⟨S, hP, by omega⟩

lemma packed_2mul_3mul {n a c p q : ℕ} (ha : a + 2 * p ≤ n + 1) (hc : c + 3 * q ≤ n + 1) :
    ∃ S, Packed n (rect n a (a + 2 * p) c (c + 3 * q)) S ∧ S.card = 2 * p * q := by
  induction p with
  | zero =>
    simpa using packed_empty n (rect n a a c (c + 3 * q))
  | succ p ih =>
    have h1 := ih (by omega)
    have h2 : ∃ S, Packed n (rect n (a + 2 * p) (a + 2 * p + 2) c (c + 3 * q)) S ∧
        S.card = 2 * q :=
      packed_2x3_strip (by omega) hc
    have h := packed_hsplit (m := a + 2 * p) (by omega) (by omega) h1 h2
    have heq : a + 2 * (p + 1) = a + 2 * p + 2 := by ring
    rw [heq]
    obtain ⟨S, hP, hcard⟩ := h
    exact ⟨S, hP, by ring_nf at hcard ⊢; omega⟩

lemma packed_four {n : ℕ} {R R₁ R₂ R₃ R₄ : Finset (Fin (n + 1) × Fin (n + 1))}
    {k₁ k₂ k₃ k₄ : ℕ}
    (hs1 : R₁ ⊆ R) (hs2 : R₂ ⊆ R) (hs3 : R₃ ⊆ R) (hs4 : R₄ ⊆ R)
    (d12 : Disjoint R₁ R₂) (d13 : Disjoint R₁ R₃) (d14 : Disjoint R₁ R₄)
    (d23 : Disjoint R₂ R₃) (d24 : Disjoint R₂ R₄) (d34 : Disjoint R₃ R₄)
    (h1 : ∃ S, Packed n R₁ S ∧ S.card = k₁)
    (h2 : ∃ S, Packed n R₂ S ∧ S.card = k₂)
    (h3 : ∃ S, Packed n R₃ S ∧ S.card = k₃)
    (h4 : ∃ S, Packed n R₄ S ∧ S.card = k₄) :
    ∃ S, Packed n R S ∧ S.card = k₁ + k₂ + k₃ + k₄ := by
  obtain ⟨S₁, hP1, hc1⟩ := h1
  obtain ⟨S₂, hP2, hc2⟩ := h2
  obtain ⟨S₃, hP3, hc3⟩ := h3
  obtain ⟨S₄, hP4, hc4⟩ := h4
  obtain ⟨hP12, hc12⟩ := packed_union hP1 hP2 d12
  obtain ⟨hP123, hc123⟩ := packed_union hP12 hP3 (disjoint_union_left.mpr ⟨d13, d23⟩)
  obtain ⟨hP1234, hc1234⟩ := packed_union hP123 hP4
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨d14, d24⟩, d34⟩)
  have hsub : ((R₁ ∪ R₂) ∪ R₃) ∪ R₄ ⊆ R :=
    union_subset (union_subset (union_subset hs1 hs2) hs3) hs4
  exact ⟨((S₁ ∪ S₂) ∪ S₃) ∪ S₄, packed_mono hP1234 hsub, by omega⟩

lemma packed_5x5 {n a c : ℕ} (ha : a + 5 ≤ n + 1) (hc : c + 5 ≤ n + 1) :
    ∃ S, Packed n (rect n a (a + 5) c (c + 5)) S ∧ S.card = 8 := by
  have h := packed_four
    (R := rect n a (a + 5) c (c + 5))
    (R₁ := rect n a (a + 3) c (c + 2))
    (R₂ := rect n (a + 3) (a + 5) c (c + 3))
    (R₃ := rect n (a + 2) (a + 5) (c + 3) (c + 5))
    (R₄ := rect n a (a + 2) (c + 2) (c + 5))
    (by intro v hv; simp only [rect, mem_filter, mem_univ, true_and] at hv ⊢; omega)
    (by intro v hv; simp only [rect, mem_filter, mem_univ, true_and] at hv ⊢; omega)
    (by intro v hv; simp only [rect, mem_filter, mem_univ, true_and] at hv ⊢; omega)
    (by intro v hv; simp only [rect, mem_filter, mem_univ, true_and] at hv ⊢; omega)
    (by rw [disjoint_left]; intro v h1 h2; simp only [rect, mem_filter] at h1 h2; omega)
    (by rw [disjoint_left]; intro v h1 h2; simp only [rect, mem_filter] at h1 h2; omega)
    (by rw [disjoint_left]; intro v h1 h2; simp only [rect, mem_filter] at h1 h2; omega)
    (by rw [disjoint_left]; intro v h1 h2; simp only [rect, mem_filter] at h1 h2; omega)
    (by rw [disjoint_left]; intro v h1 h2; simp only [rect, mem_filter] at h1 h2; omega)
    (by rw [disjoint_left]; intro v h1 h2; simp only [rect, mem_filter] at h1 h2; omega)
    (packed_3x2 (by omega) (by omega))
    (by simpa [Nat.add_assoc] using packed_2x3 (n := n) (a := a + 3) (c := c) (by omega) (by omega))
    (by simpa [Nat.add_assoc] using
      packed_3x2 (n := n) (a := a + 2) (c := c + 3) (by omega) (by omega))
    (by simpa [Nat.add_assoc] using
      packed_2x3 (n := n) (a := a) (c := c + 2) (by omega) (by omega))
  simpa using h

lemma packed_7x7 {n a c : ℕ} (ha : a + 7 ≤ n + 1) (hc : c + 7 ≤ n + 1) :
    ∃ S, Packed n (rect n a (a + 7) c (c + 7)) S ∧ S.card = 16 := by
  have h := packed_four
    (R := rect n a (a + 7) c (c + 7))
    (R₁ := rect n a (a + 3) c (c + 4))
    (R₂ := rect n (a + 3) (a + 7) c (c + 3))
    (R₃ := rect n (a + 4) (a + 7) (c + 3) (c + 7))
    (R₄ := rect n a (a + 4) (c + 4) (c + 7))
    (by intro v hv; simp only [rect, mem_filter, mem_univ, true_and] at hv ⊢; omega)
    (by intro v hv; simp only [rect, mem_filter, mem_univ, true_and] at hv ⊢; omega)
    (by intro v hv; simp only [rect, mem_filter, mem_univ, true_and] at hv ⊢; omega)
    (by intro v hv; simp only [rect, mem_filter, mem_univ, true_and] at hv ⊢; omega)
    (by rw [disjoint_left]; intro v h1 h2; simp only [rect, mem_filter] at h1 h2; omega)
    (by rw [disjoint_left]; intro v h1 h2; simp only [rect, mem_filter] at h1 h2; omega)
    (by rw [disjoint_left]; intro v h1 h2; simp only [rect, mem_filter] at h1 h2; omega)
    (by rw [disjoint_left]; intro v h1 h2; simp only [rect, mem_filter] at h1 h2; omega)
    (by rw [disjoint_left]; intro v h1 h2; simp only [rect, mem_filter] at h1 h2; omega)
    (by rw [disjoint_left]; intro v h1 h2; simp only [rect, mem_filter] at h1 h2; omega)
    (by simpa [Nat.add_assoc] using
      packed_3mul_2mul (n := n) (a := a) (c := c) (p := 1) (q := 2) (by omega) (by omega))
    (by simpa [Nat.add_assoc] using
      packed_2mul_3mul (n := n) (a := a + 3) (c := c) (p := 2) (q := 1) (by omega) (by omega))
    (by simpa [Nat.add_assoc] using
      packed_3mul_2mul (n := n) (a := a + 4) (c := c + 3) (p := 1) (q := 2) (by omega) (by omega))
    (by simpa [Nat.add_assoc] using
      packed_2mul_3mul (n := n) (a := a) (c := c + 4) (p := 2) (q := 1) (by omega) (by omega))
  simpa using h

lemma packed_10x10 {n a c : ℕ} (ha : a + 10 ≤ n + 1) (hc : c + 10 ≤ n + 1) :
    ∃ S, Packed n (rect n a (a + 10) c (c + 10)) S ∧ S.card = 33 := by
  set R₁ := rect n a (a + 4) c (c + 6)
  set R₂ := rect n (a + 4) (a + 10) c (c + 4)
  set R₃ := rect n (a + 6) (a + 10) (c + 4) (c + 10)
  set R₄ := rect n a (a + 6) (c + 6) (c + 10)
  set R₅ := rect n (a + 4) (a + 6) (c + 4) (c + 6)
  have houter : ∃ S, Packed n (((R₁ ∪ R₂) ∪ R₃) ∪ R₄) S ∧ S.card = 32 := by
    have h := packed_four
      (R := ((R₁ ∪ R₂) ∪ R₃) ∪ R₄)
      (R₁ := R₁) (R₂ := R₂) (R₃ := R₃) (R₄ := R₄)
      (subset_union_left.trans (subset_union_left.trans subset_union_left))
      (subset_union_right.trans (subset_union_left.trans subset_union_left))
      (subset_union_right.trans subset_union_left)
      subset_union_right
      (by rw [disjoint_left]; intro v h1 h2; simp only [R₁, R₂, rect, mem_filter] at h1 h2; omega)
      (by rw [disjoint_left]; intro v h1 h2; simp only [R₁, R₃, rect, mem_filter] at h1 h2; omega)
      (by rw [disjoint_left]; intro v h1 h2; simp only [R₁, R₄, rect, mem_filter] at h1 h2; omega)
      (by rw [disjoint_left]; intro v h1 h2; simp only [R₂, R₃, rect, mem_filter] at h1 h2; omega)
      (by rw [disjoint_left]; intro v h1 h2; simp only [R₂, R₄, rect, mem_filter] at h1 h2; omega)
      (by rw [disjoint_left]; intro v h1 h2; simp only [R₃, R₄, rect, mem_filter] at h1 h2; omega)
      (by simpa [R₁, Nat.add_assoc] using
        packed_2mul_3mul (n := n) (a := a) (c := c) (p := 2) (q := 2) (by omega) (by omega))
      (by simpa [R₂, Nat.add_assoc] using
        packed_3mul_2mul (n := n) (a := a + 4) (c := c) (p := 2) (q := 2) (by omega) (by omega))
      (by simpa [R₃, Nat.add_assoc] using
        packed_2mul_3mul (n := n) (a := a + 6) (c := c + 4) (p := 2) (q := 2) (by omega) (by omega))
      (by simpa [R₄, Nat.add_assoc] using
        packed_3mul_2mul (n := n) (a := a) (c := c + 6) (p := 2) (q := 2) (by omega) (by omega))
    simpa using h
  obtain ⟨S₁, hP1, hc1⟩ := houter
  obtain ⟨S₂, hP2, hc2⟩ := by
    simpa [R₅, Nat.add_assoc] using
      packed_2x2 (n := n) (a := a + 4) (c := c + 4) (by omega) (by omega)
  have hdisj5 : Disjoint (((R₁ ∪ R₂) ∪ R₃) ∪ R₄) R₅ := by
    rw [disjoint_left]
    intro v hv1 hv2
    simp only [mem_union, R₁, R₂, R₃, R₄, R₅, rect, mem_filter] at hv1 hv2
    omega
  obtain ⟨hPu, hcu⟩ := packed_union hP1 hP2 hdisj5
  have hsub : ((((R₁ ∪ R₂) ∪ R₃) ∪ R₄) ∪ R₅) ⊆ rect n a (a + 10) c (c + 10) := by
    intro v hv
    simp only [mem_union, R₁, R₂, R₃, R₄, R₅, rect, mem_filter, mem_univ, true_and] at hv ⊢
    omega
  exact ⟨S₁ ∪ S₂, packed_mono hPu hsub, by omega⟩

lemma packed_quadrants {n q r k_tr k_bl k_br : ℕ} (hM : 6 * q + r = n + 1)
    (htr : ∃ S, Packed n (rect n 0 (6 * q) (6 * q) (6 * q + r)) S ∧ S.card = k_tr)
    (hbl : ∃ S, Packed n (rect n (6 * q) (6 * q + r) 0 (6 * q)) S ∧ S.card = k_bl)
    (hbr : ∃ S, Packed n (rect n (6 * q) (6 * q + r) (6 * q) (6 * q + r)) S ∧ S.card = k_br) :
    ∃ S, Packed n (rect n 0 (n + 1) 0 (n + 1)) S ∧ S.card = 12 * q ^ 2 + k_tr + k_bl + k_br := by
  have htl : ∃ S, Packed n (rect n 0 (6 * q) 0 (6 * q)) S ∧ S.card = 12 * q ^ 2 := by
    have h := packed_3mul_2mul (n := n) (a := 0) (c := 0) (p := 2 * q) (q := 3 * q)
      (by omega) (by omega)
    obtain ⟨S, hP, hcard⟩ := h
    have h1 : 0 + 3 * (2 * q) = 6 * q := by ring
    have h2 : 0 + 2 * (3 * q) = 6 * q := by ring
    rw [h1, h2] at hP
    exact ⟨S, hP, by nlinarith⟩
  have hleft := packed_vsplit (m := 6 * q) (by omega) (by omega) htl htr
  have hright := packed_vsplit (m := 6 * q) (by omega) (by omega) hbl hbr
  have hall := packed_hsplit (m := 6 * q) (by omega) (by omega) hleft hright
  rw [hM] at hall
  obtain ⟨S, hP, hcard⟩ := hall
  exact ⟨S, hP, by omega⟩

lemma exists_good_card_eq_target {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≠ 3) :
    ∃ S : Finset (Fin n × Fin n), good S ∧ S.card = target n := by
  set k := n / 6
  have hmod : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by
    omega
  rcases hmod with h0 | h1 | h2 | h3 | h4 | h5
  · -- n = 6k, k ≥ 1; M = 6(k-1) + 7
    have hk : 1 ≤ k := by omega
    set q := k - 1
    have hM : 6 * q + 7 = n + 1 := by omega
    have ht : target n = 12 * q ^ 2 + 14 * q + 14 * q + 16 := by
      unfold target
      rw [if_neg (by omega)]
      have hsq : (n + 1) ^ 2 = 3 * (12 * q ^ 2 + 28 * q + 16) + 1 := by
        have : n + 1 = 6 * q + 7 := by omega
        rw [this]; ring
      omega
    have htr : ∃ S, Packed n (rect n 0 (6 * q) (6 * q) (6 * q + 7)) S ∧ S.card = 14 * q := by
      have htr1 : ∃ S, Packed n (rect n 0 (6 * q) (6 * q) (6 * q + 4)) S ∧ S.card = 8 * q := by
        have h := packed_3mul_2mul (n := n) (a := 0) (c := 6 * q) (p := 2 * q) (q := 2)
          (by omega) (by omega)
        obtain ⟨S, hP, hc⟩ := h
        have ha1 : 0 + 3 * (2 * q) = 6 * q := by ring
        have hc1 : 6 * q + 2 * 2 = 6 * q + 4 := by ring
        rw [ha1, hc1] at hP
        exact ⟨S, hP, by omega⟩
      have htr2 : ∃ S, Packed n (rect n 0 (6 * q) (6 * q + 4) (6 * q + 7)) S ∧ S.card = 6 * q := by
        have h := packed_2mul_3mul (n := n) (a := 0) (c := 6 * q + 4) (p := 3 * q) (q := 1)
          (by omega) (by omega)
        obtain ⟨S, hP, hc⟩ := h
        have ha1 : 0 + 2 * (3 * q) = 6 * q := by ring
        have hc1 : 6 * q + 4 + 3 * 1 = 6 * q + 7 := by ring
        rw [ha1, hc1] at hP
        exact ⟨S, hP, by omega⟩
      obtain ⟨S, hP, hc⟩ := packed_vsplit (m := 6 * q + 4) (by omega) (by omega) htr1 htr2
      exact ⟨S, hP, by omega⟩
    have hbl : ∃ S, Packed n (rect n (6 * q) (6 * q + 7) 0 (6 * q)) S ∧ S.card = 14 * q := by
      have hbl1 : ∃ S, Packed n (rect n (6 * q) (6 * q + 4) 0 (6 * q)) S ∧ S.card = 8 * q := by
        have h := packed_2mul_3mul (n := n) (a := 6 * q) (c := 0) (p := 2) (q := 2 * q)
          (by omega) (by omega)
        obtain ⟨S, hP, hc⟩ := h
        have ha1 : 6 * q + 2 * 2 = 6 * q + 4 := by ring
        have hc1 : 0 + 3 * (2 * q) = 6 * q := by ring
        rw [ha1, hc1] at hP
        exact ⟨S, hP, by omega⟩
      have hbl2 : ∃ S, Packed n (rect n (6 * q + 4) (6 * q + 7) 0 (6 * q)) S ∧ S.card = 6 * q := by
        have h := packed_3mul_2mul (n := n) (a := 6 * q + 4) (c := 0) (p := 1) (q := 3 * q)
          (by omega) (by omega)
        obtain ⟨S, hP, hc⟩ := h
        have ha1 : 6 * q + 4 + 3 * 1 = 6 * q + 7 := by ring
        have hc1 : 0 + 2 * (3 * q) = 6 * q := by ring
        rw [ha1, hc1] at hP
        exact ⟨S, hP, by omega⟩
      obtain ⟨S, hP, hc⟩ := packed_hsplit (m := 6 * q + 4) (by omega) (by omega) hbl1 hbl2
      exact ⟨S, hP, by omega⟩
    have hbr : ∃ S, Packed n (rect n (6 * q) (6 * q + 7) (6 * q) (6 * q + 7)) S ∧ S.card = 16 :=
      packed_7x7 (by omega) (by omega)
    obtain ⟨S, hP, hc⟩ := packed_quadrants hM htr hbl hbr
    exact ⟨S, hP.1, by omega⟩
  · -- n = 6k + 1; M = 6k + 2
    have hM : 6 * k + 2 = n + 1 := by omega
    have ht : target n = 12 * k ^ 2 + 4 * k + 4 * k + 1 := by
      unfold target
      rw [if_neg (by omega)]
      have hsq : (n + 1) ^ 2 = 3 * (12 * k ^ 2 + 8 * k + 1) + 1 := by
        have : n + 1 = 6 * k + 2 := by omega
        rw [this]; ring
      omega
    have htr : ∃ S, Packed n (rect n 0 (6 * k) (6 * k) (6 * k + 2)) S ∧ S.card = 4 * k := by
      have h := packed_3mul_2mul (n := n) (a := 0) (c := 6 * k) (p := 2 * k) (q := 1)
        (by omega) (by omega)
      obtain ⟨S, hP, hc⟩ := h
      have ha1 : 0 + 3 * (2 * k) = 6 * k := by ring
      have hc1 : 6 * k + 2 * 1 = 6 * k + 2 := by ring
      rw [ha1, hc1] at hP
      exact ⟨S, hP, by omega⟩
    have hbl : ∃ S, Packed n (rect n (6 * k) (6 * k + 2) 0 (6 * k)) S ∧ S.card = 4 * k := by
      have h := packed_2mul_3mul (n := n) (a := 6 * k) (c := 0) (p := 1) (q := 2 * k)
        (by omega) (by omega)
      obtain ⟨S, hP, hc⟩ := h
      have ha1 : 6 * k + 2 * 1 = 6 * k + 2 := by ring
      have hc1 : 0 + 3 * (2 * k) = 6 * k := by ring
      rw [ha1, hc1] at hP
      exact ⟨S, hP, by omega⟩
    have hbr : ∃ S, Packed n (rect n (6 * k) (6 * k + 2) (6 * k) (6 * k + 2)) S ∧ S.card = 1 :=
      packed_2x2 (by omega) (by omega)
    obtain ⟨S, hP, hc⟩ := packed_quadrants hM htr hbl hbr
    exact ⟨S, hP.1, by omega⟩
  · -- n = 6k + 2; M = 6k + 3
    have hM : 6 * k + 3 = n + 1 := by omega
    have ht : target n = 12 * k ^ 2 + 6 * k + 6 * k + 2 := by
      unfold target
      rw [if_pos h2]
      have hsq : (n + 1) ^ 2 = 3 * (12 * k ^ 2 + 12 * k + 3) := by
        have : n + 1 = 6 * k + 3 := by omega
        rw [this]; ring
      omega
    have htr : ∃ S, Packed n (rect n 0 (6 * k) (6 * k) (6 * k + 3)) S ∧ S.card = 6 * k := by
      have h := packed_2mul_3mul (n := n) (a := 0) (c := 6 * k) (p := 3 * k) (q := 1)
        (by omega) (by omega)
      obtain ⟨S, hP, hc⟩ := h
      have ha1 : 0 + 2 * (3 * k) = 6 * k := by ring
      have hc1 : 6 * k + 3 * 1 = 6 * k + 3 := by ring
      rw [ha1, hc1] at hP
      exact ⟨S, hP, by omega⟩
    have hbl : ∃ S, Packed n (rect n (6 * k) (6 * k + 3) 0 (6 * k)) S ∧ S.card = 6 * k := by
      have h := packed_3mul_2mul (n := n) (a := 6 * k) (c := 0) (p := 1) (q := 3 * k)
        (by omega) (by omega)
      obtain ⟨S, hP, hc⟩ := h
      have ha1 : 6 * k + 3 * 1 = 6 * k + 3 := by ring
      have hc1 : 0 + 2 * (3 * k) = 6 * k := by ring
      rw [ha1, hc1] at hP
      exact ⟨S, hP, by omega⟩
    have hbr : ∃ S, Packed n (rect n (6 * k) (6 * k + 3) (6 * k) (6 * k + 3)) S ∧ S.card = 2 := by
      obtain ⟨S, hP, hc⟩ := packed_3x2 (n := n) (a := 6 * k) (c := 6 * k) (by omega) (by omega)
      have hsub : rect n (6 * k) (6 * k + 3) (6 * k) (6 * k + 2) ⊆
          rect n (6 * k) (6 * k + 3) (6 * k) (6 * k + 3) := by
        intro v hv; simp only [rect, mem_filter, mem_univ, true_and] at hv ⊢; omega
      exact ⟨S, packed_mono hP hsub, hc⟩
    obtain ⟨S, hP, hc⟩ := packed_quadrants hM htr hbl hbr
    exact ⟨S, hP.1, by omega⟩
  · -- n = 6k + 3, k ≥ 1 (since n ≠ 3); M = 6(k-1) + 10
    have hk : 1 ≤ k := by omega
    set q := k - 1
    have hM : 6 * q + 10 = n + 1 := by omega
    have ht : target n = 12 * q ^ 2 + 20 * q + 20 * q + 33 := by
      unfold target
      rw [if_neg (by omega)]
      have hsq : (n + 1) ^ 2 = 3 * (12 * q ^ 2 + 40 * q + 33) + 1 := by
        have : n + 1 = 6 * q + 10 := by omega
        rw [this]; ring
      omega
    have htr : ∃ S, Packed n (rect n 0 (6 * q) (6 * q) (6 * q + 10)) S ∧ S.card = 20 * q := by
      have h := packed_3mul_2mul (n := n) (a := 0) (c := 6 * q) (p := 2 * q) (q := 5)
        (by omega) (by omega)
      obtain ⟨S, hP, hc⟩ := h
      have ha1 : 0 + 3 * (2 * q) = 6 * q := by ring
      have hc1 : 6 * q + 2 * 5 = 6 * q + 10 := by ring
      rw [ha1, hc1] at hP
      exact ⟨S, hP, by omega⟩
    have hbl : ∃ S, Packed n (rect n (6 * q) (6 * q + 10) 0 (6 * q)) S ∧ S.card = 20 * q := by
      have h := packed_2mul_3mul (n := n) (a := 6 * q) (c := 0) (p := 5) (q := 2 * q)
        (by omega) (by omega)
      obtain ⟨S, hP, hc⟩ := h
      have ha1 : 6 * q + 2 * 5 = 6 * q + 10 := by ring
      have hc1 : 0 + 3 * (2 * q) = 6 * q := by ring
      rw [ha1, hc1] at hP
      exact ⟨S, hP, by omega⟩
    have hbr : ∃ S, Packed n (rect n (6 * q) (6 * q + 10) (6 * q) (6 * q + 10)) S ∧ S.card = 33 :=
      packed_10x10 (by omega) (by omega)
    obtain ⟨S, hP, hc⟩ := packed_quadrants hM htr hbl hbr
    exact ⟨S, hP.1, by omega⟩
  · -- n = 6k + 4; M = 6k + 5
    have hM : 6 * k + 5 = n + 1 := by omega
    have ht : target n = 12 * k ^ 2 + 10 * k + 10 * k + 8 := by
      unfold target
      rw [if_neg (by omega)]
      have hsq : (n + 1) ^ 2 = 3 * (12 * k ^ 2 + 20 * k + 8) + 1 := by
        have : n + 1 = 6 * k + 5 := by omega
        rw [this]; ring
      omega
    have htr : ∃ S, Packed n (rect n 0 (6 * k) (6 * k) (6 * k + 5)) S ∧ S.card = 10 * k := by
      have htr1 : ∃ S, Packed n (rect n 0 (6 * k) (6 * k) (6 * k + 2)) S ∧ S.card = 4 * k := by
        have h := packed_3mul_2mul (n := n) (a := 0) (c := 6 * k) (p := 2 * k) (q := 1)
          (by omega) (by omega)
        obtain ⟨S, hP, hc⟩ := h
        have ha1 : 0 + 3 * (2 * k) = 6 * k := by ring
        have hc1 : 6 * k + 2 * 1 = 6 * k + 2 := by ring
        rw [ha1, hc1] at hP
        exact ⟨S, hP, by omega⟩
      have htr2 : ∃ S, Packed n (rect n 0 (6 * k) (6 * k + 2) (6 * k + 5)) S ∧ S.card = 6 * k := by
        have h := packed_2mul_3mul (n := n) (a := 0) (c := 6 * k + 2) (p := 3 * k) (q := 1)
          (by omega) (by omega)
        obtain ⟨S, hP, hc⟩ := h
        have ha1 : 0 + 2 * (3 * k) = 6 * k := by ring
        have hc1 : 6 * k + 2 + 3 * 1 = 6 * k + 5 := by ring
        rw [ha1, hc1] at hP
        exact ⟨S, hP, by omega⟩
      obtain ⟨S, hP, hc⟩ := packed_vsplit (m := 6 * k + 2) (by omega) (by omega) htr1 htr2
      exact ⟨S, hP, by omega⟩
    have hbl : ∃ S, Packed n (rect n (6 * k) (6 * k + 5) 0 (6 * k)) S ∧ S.card = 10 * k := by
      have hbl1 : ∃ S, Packed n (rect n (6 * k) (6 * k + 2) 0 (6 * k)) S ∧ S.card = 4 * k := by
        have h := packed_2mul_3mul (n := n) (a := 6 * k) (c := 0) (p := 1) (q := 2 * k)
          (by omega) (by omega)
        obtain ⟨S, hP, hc⟩ := h
        have ha1 : 6 * k + 2 * 1 = 6 * k + 2 := by ring
        have hc1 : 0 + 3 * (2 * k) = 6 * k := by ring
        rw [ha1, hc1] at hP
        exact ⟨S, hP, by omega⟩
      have hbl2 : ∃ S, Packed n (rect n (6 * k + 2) (6 * k + 5) 0 (6 * k)) S ∧ S.card = 6 * k := by
        have h := packed_3mul_2mul (n := n) (a := 6 * k + 2) (c := 0) (p := 1) (q := 3 * k)
          (by omega) (by omega)
        obtain ⟨S, hP, hc⟩ := h
        have ha1 : 6 * k + 2 + 3 * 1 = 6 * k + 5 := by ring
        have hc1 : 0 + 2 * (3 * k) = 6 * k := by ring
        rw [ha1, hc1] at hP
        exact ⟨S, hP, by omega⟩
      obtain ⟨S, hP, hc⟩ := packed_hsplit (m := 6 * k + 2) (by omega) (by omega) hbl1 hbl2
      exact ⟨S, hP, by omega⟩
    have hbr : ∃ S, Packed n (rect n (6 * k) (6 * k + 5) (6 * k) (6 * k + 5)) S ∧ S.card = 8 :=
      packed_5x5 (by omega) (by omega)
    obtain ⟨S, hP, hc⟩ := packed_quadrants hM htr hbl hbr
    exact ⟨S, hP.1, by omega⟩
  · -- n = 6k + 5; M = 6(k + 1) + 0
    set q := k + 1
    have hM : 6 * q + 0 = n + 1 := by omega
    have ht : target n = 12 * q ^ 2 + 0 + 0 + 0 := by
      unfold target
      rw [if_neg (by omega)]
      have hsq : (n + 1) ^ 2 = 3 * (12 * q ^ 2) := by
        have : n + 1 = 6 * q := by omega
        rw [this]; ring
      omega
    obtain ⟨S, hP, hc⟩ := packed_quadrants hM
      (packed_empty n _) (packed_empty n _) (packed_empty n _)
    exact ⟨S, hP.1, by omega⟩

lemma target_le_a {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≠ 3) : target n ≤ a n := by
  obtain ⟨S, hgood, hcard⟩ := exists_good_card_eq_target hn1 hn3
  rw [← hcard]
  unfold a
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ S, hgood⟩)

end LowerBound

/-! ### Part 3: Rational identity and main theorem -/

lemma target_cast_rat (n : ℕ) :
    (target n : ℚ) = (n : ℚ) * (n + 2) / 3 + (if n % 3 = 2 then 1 / 3 else 0) -
      (if n % 6 = 2 then 1 else 0) := by
  set k := n / 6
  have hmod : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by
    omega
  rcases hmod with h0 | h1 | h2 | h3 | h4 | h5
  · have hn : n = 6 * k := by omega
    have h3 : ¬ n % 3 = 2 := by omega
    have h6 : ¬ n % 6 = 2 := by omega
    have ht : target n = 12 * k ^ 2 + 4 * k := by
      unfold target
      rw [if_neg h6]
      have : (n + 1) ^ 2 = 3 * (12 * k ^ 2 + 4 * k) + 1 := by rw [hn]; ring
      omega
    rw [ht, if_neg h3, if_neg h6, hn]
    push_cast
    ring
  · have hn : n = 6 * k + 1 := by omega
    have h3 : ¬ n % 3 = 2 := by omega
    have h6 : ¬ n % 6 = 2 := by omega
    have ht : target n = 12 * k ^ 2 + 8 * k + 1 := by
      unfold target
      rw [if_neg h6]
      have : (n + 1) ^ 2 = 3 * (12 * k ^ 2 + 8 * k + 1) + 1 := by rw [hn]; ring
      omega
    rw [ht, if_neg h3, if_neg h6, hn]
    push_cast
    ring
  · have hn : n = 6 * k + 2 := by omega
    have h3 : n % 3 = 2 := by omega
    have h6 : n % 6 = 2 := by omega
    have ht : target n = 12 * k ^ 2 + 12 * k + 2 := by
      unfold target
      rw [if_pos h6]
      have : (n + 1) ^ 2 = 3 * (12 * k ^ 2 + 12 * k + 3) := by rw [hn]; ring
      omega
    rw [ht, if_pos h3, if_pos h6, hn]
    push_cast
    ring
  · have hn : n = 6 * k + 3 := by omega
    have h3 : ¬ n % 3 = 2 := by omega
    have h6 : ¬ n % 6 = 2 := by omega
    have ht : target n = 12 * k ^ 2 + 16 * k + 5 := by
      unfold target
      rw [if_neg h6]
      have : (n + 1) ^ 2 = 3 * (12 * k ^ 2 + 16 * k + 5) + 1 := by rw [hn]; ring
      omega
    rw [ht, if_neg h3, if_neg h6, hn]
    push_cast
    ring
  · have hn : n = 6 * k + 4 := by omega
    have h3 : ¬ n % 3 = 2 := by omega
    have h6 : ¬ n % 6 = 2 := by omega
    have ht : target n = 12 * k ^ 2 + 20 * k + 8 := by
      unfold target
      rw [if_neg h6]
      have : (n + 1) ^ 2 = 3 * (12 * k ^ 2 + 20 * k + 8) + 1 := by rw [hn]; ring
      omega
    rw [ht, if_neg h3, if_neg h6, hn]
    push_cast
    ring
  · have hn : n = 6 * k + 5 := by omega
    have h3 : n % 3 = 2 := by omega
    have h6 : ¬ n % 6 = 2 := by omega
    have ht : target n = 12 * k ^ 2 + 24 * k + 12 := by
      unfold target
      rw [if_neg h6]
      have : (n + 1) ^ 2 = 3 * (12 * k ^ 2 + 24 * k + 12) := by rw [hn]; ring
      omega
    rw [ht, if_pos h3, if_neg h6, hn]
    push_cast
    ring

lemma main_proof : ∀ n : ℕ, 1 ≤ n → n ≠ 3 →
    (a n : ℚ) = (n : ℚ) * (n + 2) / 3 + (if n % 3 = 2 then 1 / 3 else 0) -
      (if n % 6 = 2 then 1 else 0) := by
  intro n hn1 hn3
  have ha : a n = target n := le_antisymm (a_le_target n) (target_le_a hn1 hn3)
  rw [ha]
  exact target_cast_rat n

end OMA.A260090Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a260090.main :=
  OMA.A260090Proof.main_proof
