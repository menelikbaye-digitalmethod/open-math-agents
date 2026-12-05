import OMAStatements.S_arxiv_2401_12883
import Mathlib

-- Disproof of arxiv-2401.12883 (the chromatic pairs polynomial refines the chromatic polynomial).
-- Credit: @SulkBash
--
-- Counterexample: two 8-vertex chordal graphs with 10 edges each.
--   A: K4 on 0123, vertex 4 joined to 0 and 1, pendants 5-0 and 6-1, and an isolated vertex 7.
--   B: two disjoint diamonds (K4 minus an edge), on 0123 and on 4567.
-- Their colouring graphs have the same number of edges for every k,
--   P2_A(k) = P2_B(k) = 2 k^2 (k-1)^2 (k-2)^3 (k-3) (2k-5),
-- but their chromatic polynomials differ:
--   pi_A(k) = k^2 (k-1)^3 (k-2)^2 (k-3)  and  pi_B(k) = k^2 (k-1)^2 (k-2)^4,
-- so at k = 3 there are 0 proper colourings of A and 36 of B.
--
-- Proof: an edge of the colouring graph changes the colour of exactly one vertex u, so the edge count
-- is a sum over u of the pairs that differ only at u, smaller colour first (`pairs_eq`). Both graphs
-- are built along a perfect elimination order (each new vertex is joined to a clique of earlier
-- ones, `Gr`), and adding such a vertex multiplies the colouring count and each per-vertex pair
-- count by an explicit factor (`chrom_ext`, `pairs_last`, `pairs_cast`). This yields closed forms
-- (`chrom_cl`, `pairs_cl`), and the pair counts agree for every k (`poly_eq`: small k by evaluation,
-- k = m + 4 by a polynomial identity over the rationals).

/-! ## Disproof -/

namespace OMA.Disproof_arxiv_2401_12883

open OMA.S_arxiv_2401_12883 Classical

/-- Ordered pairs of proper colourings that differ exactly at `u`, smaller colour first. -/
def PairsAt {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (u : Fin n) : Type :=
  {p : ProperColoring G k × ProperColoring G k // p.1.1 u < p.2.1 u ∧ ∀ i, i ≠ u → p.1.1 i = p.2.1 i}

noncomputable instance {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (u : Fin n) :
    Fintype (PairsAt G k u) := by unfold PairsAt; infer_instance

noncomputable def pairsAt {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (u : Fin n) : ℕ :=
  Nat.card (PairsAt G k u)

theorem adj_iff {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (c d : ProperColoring G k) :
    (coloringGraph G k).Adj c d ↔ ∃ u, c.1 u ≠ d.1 u ∧ ∀ i, i ≠ u → c.1 i = d.1 i := by
  show Set.ncard {i : Fin n | c.1 i ≠ d.1 i} = 1 ↔ _
  rw [Set.ncard_eq_one]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_, fun i hi => ?_⟩
    · have : u ∈ {i : Fin n | c.1 i ≠ d.1 i} := by rw [hu]; rfl
      exact this
    · by_contra h
      have : i ∈ {i : Fin n | c.1 i ≠ d.1 i} := h
      rw [hu] at this
      exact hi this
  · rintro ⟨u, hu, h⟩
    refine ⟨u, Set.ext fun i => ?_⟩
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro hi; by_contra h'; exact hi (h i h')
    · rintro rfl; exact hu

theorem pairs_eq {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    pairsCount G k = ∑ u, pairsAt G k u := by
  unfold pairsCount pairsAt
  rw [← Nat.card_sigma]
  apply Nat.card_congr
  symm
  refine Equiv.ofBijective (fun q => ⟨s(q.2.1.1, q.2.1.2), ?_⟩) ⟨?_, ?_⟩
  · rw [SimpleGraph.mem_edgeSet, adj_iff]
    exact ⟨q.1, ne_of_lt q.2.2.1, q.2.2.2⟩
  · rintro ⟨u, ⟨⟨c, d⟩, h1, h2⟩⟩ ⟨u', ⟨⟨c', d'⟩, h1', h2'⟩⟩ he
    simp only [Subtype.mk.injEq, Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have huu : u = u' := by
        by_contra hne
        exact (ne_of_lt h1) (h2' u hne)
      subst huu
      rfl
    · have huu : u = u' := by
        by_contra hne
        exact (ne_of_lt h1) (h2' u hne).symm
      subst huu
      exact absurd (h1.trans h1') (lt_irrefl _)
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h c d =>
      rw [SimpleGraph.mem_edgeSet, adj_iff] at he
      obtain ⟨u, hu, h⟩ := he
      rcases lt_or_gt_of_ne hu with hlt | hgt
      · exact ⟨⟨u, ⟨(c, d), hlt, h⟩⟩, rfl⟩
      · refine ⟨⟨u, ⟨(d, c), hgt, fun i hi => (h i hi).symm⟩⟩, ?_⟩
        simp only [Subtype.mk.injEq]
        exact Sym2.eq_swap

end OMA.Disproof_arxiv_2401_12883

namespace OMA.Disproof_arxiv_2401_12883

open OMA.S_arxiv_2401_12883 Classical

/-- Ordered pairs `a < b` inside `T` are counted by `T.card.choose 2`. -/
theorem card_lt_pairs {k : ℕ} (T : Finset (Fin k)) :
    Nat.card {ab : Fin k × Fin k // ab.1 < ab.2 ∧ ab.1 ∈ T ∧ ab.2 ∈ T} = T.card.choose 2 := by
  rw [← Finset.card_powersetCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun ab _ => ({ab.1, ab.2} : Finset (Fin k))) ?_ ?_ ?_
  · intro ab hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair (ne_of_lt hab.1)⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hab.2.1
    · exact hab.2.2
  · intro ab hab ab' hab' he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab hab'
    have h1 : ab.1 ∈ ({ab'.1, ab'.2} : Finset (Fin k)) := by rw [← he]; simp
    have h2 : ab.2 ∈ ({ab'.1, ab'.2} : Finset (Fin k)) := by rw [← he]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1 ▸ h2 ▸ hab.1) (lt_irrefl _)
    · exact Prod.ext h1 h2
    · exact absurd (lt_trans hab'.1 (h1 ▸ h2 ▸ hab.1)) (lt_irrefl _)
    · exact absurd (h1 ▸ h2 ▸ hab.1) (lt_irrefl _)
  · intro S hS
    rw [Finset.mem_powersetCard, Finset.card_eq_two] at hS
    obtain ⟨hST, x, y, hxy, rfl⟩ := hS
    rcases lt_or_gt_of_ne hxy with h | h
    · refine ⟨(x, y), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h, hST (by simp), hST (by simp)⟩
    · refine ⟨(y, x), ?_, Finset.pair_comm _ _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h, hST (by simp), hST (by simp)⟩

section ext

variable {n : ℕ} (H : SimpleGraph (Fin (n + 1))) (H' : SimpleGraph (Fin n)) (N : Finset (Fin n))
  (k : ℕ)
  (hres : ∀ x y : Fin n, H.Adj x.castSucc y.castSucc ↔ H'.Adj x y)
  (hlast : ∀ x : Fin n, H.Adj (Fin.last n) x.castSucc ↔ x ∈ N)
  (hclq : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → H'.Adj x y)

/-- Extend a colouring of the first `n` vertices by the colour `a` on the last vertex. -/
def extC (c : Fin n → Fin k) (a : Fin k) : Fin (n + 1) → Fin k := fun i => Fin.lastCases a c i

include hres hlast in
theorem extC_proper (c : ProperColoring H' k) (a : Fin k) (ha : ∀ x ∈ N, c.1 x ≠ a) :
    ∀ i j, H.Adj i j → extC k c.1 a i ≠ extC k c.1 a j := by
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact absurd hij (H.loopless.irrefl _)
    | cast y => simp only [extC, Fin.lastCases_last, Fin.lastCases_castSucc]
                exact (ha y ((hlast y).1 hij)).symm
  | cast x =>
    induction j using Fin.lastCases with
    | last => simp only [extC, Fin.lastCases_last, Fin.lastCases_castSucc]
              exact ha x ((hlast x).1 hij.symm)
    | cast y => simp only [extC, Fin.lastCases_castSucc]
                exact c.2 x y ((hres x y).1 hij)

include hres in
theorem restr_proper (c : ProperColoring H k) :
    ∀ x y, H'.Adj x y → c.1 x.castSucc ≠ c.1 y.castSucc :=
  fun x y h => c.2 _ _ ((hres x y).2 h)

include hlast in
theorem restr_avoid (c : ProperColoring H k) : ∀ x ∈ N, c.1 x.castSucc ≠ c.1 (Fin.last n) :=
  fun x hx => (c.2 _ _ ((hlast x).2 hx)).symm

include hclq in
/-- The colours available at the last vertex. -/
theorem card_avail (c : ProperColoring H' k) :
    Nat.card {a : Fin k // ∀ x ∈ N, c.1 x ≠ a} = k - N.card := by
  have hinj : Set.InjOn c.1 N := by
    intro x hx y hy hxy
    by_contra hne
    exact c.2 x y (hclq x hx y hy hne) hxy
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : (Finset.univ.filter fun a => ∀ x ∈ N, c.1 x ≠ a) = Finset.univ \ N.image c.1 := by
    ext a; simp
  rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_image_of_injOn hinj]

include hres hlast hclq in
theorem chrom_ext : chromCount H k = chromCount H' k * (k - N.card) := by
  unfold chromCount
  have e : ProperColoring H k ≃ Σ c : ProperColoring H' k, {a : Fin k // ∀ x ∈ N, c.1 x ≠ a} :=
    { toFun := fun c => ⟨⟨fun x => c.1 x.castSucc, restr_proper H H' k hres c⟩,
        ⟨c.1 (Fin.last n), restr_avoid H N k hlast c⟩⟩
      invFun := fun q => ⟨extC k q.1.1 q.2.1, extC_proper H H' N k hres hlast q.1 q.2.1 q.2.2⟩
      left_inv := fun c => by
        apply Subtype.ext; funext i
        induction i using Fin.lastCases <;> simp [extC]
      right_inv := fun q => by
        rcases q with ⟨c, a⟩
        exact Sigma.subtype_ext (Subtype.ext (funext fun x => by simp [extC])) (by simp [extC]) }
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [card_avail H' N k hclq, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card]

include hres hlast hclq in
theorem pairs_last : pairsAt H k (Fin.last n) = chromCount H' k * (k - N.card).choose 2 := by
  unfold pairsAt chromCount
  have e : PairsAt H k (Fin.last n) ≃ Σ c : ProperColoring H' k,
      {ab : Fin k × Fin k // ab.1 < ab.2 ∧ ab.1 ∈ Finset.univ \ N.image c.1 ∧
        ab.2 ∈ Finset.univ \ N.image c.1} :=
    { toFun := fun p => ⟨⟨fun x => p.1.1.1 x.castSucc, restr_proper H H' k hres p.1.1⟩,
        ⟨(p.1.1.1 (Fin.last n), p.1.2.1 (Fin.last n)), p.2.1, by
          have hag : ∀ x : Fin n, p.1.1.1 x.castSucc = p.1.2.1 x.castSucc :=
            fun x => p.2.2 _ (Fin.castSucc_ne_last x)
          refine ⟨?_, ?_⟩
          · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists,
              not_and]
            exact fun x hx => restr_avoid H N k hlast p.1.1 x hx
          · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists,
              not_and]
            intro x hx; rw [hag x]; exact restr_avoid H N k hlast p.1.2 x hx⟩⟩
      invFun := fun q => ⟨(⟨extC k q.1.1 q.2.1.1, extC_proper H H' N k hres hlast q.1 q.2.1.1
          (by have := q.2.2.2.1; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image,
            true_and, not_exists, not_and] at this; exact this)⟩,
          ⟨extC k q.1.1 q.2.1.2, extC_proper H H' N k hres hlast q.1 q.2.1.2
          (by have := q.2.2.2.2; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image,
            true_and, not_exists, not_and] at this; exact this)⟩),
        by simp only [extC, Fin.lastCases_last]; exact q.2.2.1,
        fun i hi => by
          induction i using Fin.lastCases with
          | last => exact absurd rfl hi
          | cast x => simp [extC]⟩
      left_inv := fun p => by
        rcases p with ⟨⟨c, d⟩, h1, h2⟩
        apply Subtype.ext
        simp only [Prod.mk.injEq]
        refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩ <;> funext i <;>
          induction i using Fin.lastCases <;> simp [extC]
        all_goals exact h2 _ (Fin.castSucc_ne_last _)
      right_inv := fun q => by
        rcases q with ⟨c, ⟨a, b⟩, h⟩
        exact Sigma.subtype_ext (Subtype.ext (funext fun x => by simp [extC])) (by simp [extC]) }
  rw [Nat.card_congr e, Nat.card_sigma]
  have hc : ∀ c : ProperColoring H' k, Nat.card {ab : Fin k × Fin k // ab.1 < ab.2 ∧
      ab.1 ∈ Finset.univ \ N.image c.1 ∧ ab.2 ∈ Finset.univ \ N.image c.1} = (k - N.card).choose 2 := by
    intro c
    rw [card_lt_pairs]
    have hinj : Set.InjOn c.1 N := by
      intro x hx y hy hxy
      by_contra hne
      exact c.2 x y (hclq x hx y hy hne) hxy
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injOn hinj]
  simp only [hc, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

end ext

end OMA.Disproof_arxiv_2401_12883

namespace OMA.Disproof_arxiv_2401_12883

open OMA.S_arxiv_2401_12883 Classical

section ext2

variable {n : ℕ} (H : SimpleGraph (Fin (n + 1))) (H' : SimpleGraph (Fin n)) (N : Finset (Fin n))
  (k : ℕ)
  (hres : ∀ x y : Fin n, H.Adj x.castSucc y.castSucc ↔ H'.Adj x y)
  (hlast : ∀ x : Fin n, H.Adj (Fin.last n) x.castSucc ↔ x ∈ N)
  (hclq : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → H'.Adj x y)

include hclq in
theorem card_avail2 (u : Fin n) (p : PairsAt H' k u) :
    (Finset.univ \ (N.image p.1.1.1 ∪ N.image p.1.2.1)).card =
      k - (N.card + if u ∈ N then 1 else 0) := by
  rcases p with ⟨⟨c, d⟩, h1, h2⟩
  have hinj : Set.InjOn c.1 N := fun x hx y hy hxy => by
    by_contra hne; exact c.2 x y (hclq x hx y hy hne) hxy
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  congr 1
  by_cases hu : u ∈ N
  · have hT : N.image c.1 ∪ N.image d.1 = insert (d.1 u) (N.image c.1) := by
      ext a
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert]
      constructor
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact Or.inr ⟨x, hx, rfl⟩
        · by_cases hxu : x = u
          · exact Or.inl (by rw [hxu])
          · exact Or.inr ⟨x, hx, h2 x hxu⟩
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · exact Or.inr ⟨u, hu, rfl⟩
        · exact Or.inl ⟨x, hx, rfl⟩
    have hnot : d.1 u ∉ N.image c.1 := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro x hx hcx
      by_cases hxu : x = u
      · subst hxu; exact (ne_of_lt h1) hcx
      · rw [h2 x hxu] at hcx
        exact d.2 x u (hclq x hx u hu hxu) hcx
    rw [hT, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj, if_pos hu]
  · have hT : N.image c.1 ∪ N.image d.1 = N.image c.1 := by
      have : N.image d.1 = N.image c.1 :=
        Finset.image_congr (fun x hx => (h2 x (fun h => hu (h ▸ hx))).symm)
      rw [this, Finset.union_self]
    rw [hT, Finset.card_image_of_injOn hinj, if_neg hu, add_zero]

include hres hlast hclq in
theorem pairs_cast (u : Fin n) :
    pairsAt H k u.castSucc = pairsAt H' k u * (k - (N.card + if u ∈ N then 1 else 0)) := by
  unfold pairsAt
  have e : PairsAt H k u.castSucc ≃ Σ p : PairsAt H' k u,
      {a : Fin k // a ∈ Finset.univ \ (N.image p.1.1.1 ∪ N.image p.1.2.1)} :=
    { toFun := fun p => ⟨⟨(⟨fun x => p.1.1.1 x.castSucc, restr_proper H H' k hres p.1.1⟩,
          ⟨fun x => p.1.2.1 x.castSucc, restr_proper H H' k hres p.1.2⟩), p.2.1,
          fun i hi => p.2.2 _ (fun h => hi (Fin.castSucc_injective _ h))⟩,
        ⟨p.1.1.1 (Fin.last n), by
          have hag : p.1.1.1 (Fin.last n) = p.1.2.1 (Fin.last n) :=
            p.2.2 _ (Fin.castSucc_ne_last u).symm
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Finset.mem_image,
            true_and, not_or, not_exists, not_and]
          exact ⟨fun x hx => restr_avoid H N k hlast p.1.1 x hx,
            fun x hx => by rw [hag]; exact restr_avoid H N k hlast p.1.2 x hx⟩⟩⟩
      invFun := fun q => ⟨(⟨extC k q.1.1.1.1 q.2.1, extC_proper H H' N k hres hlast q.1.1.1 q.2.1
            (by have := q.2.2; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
                  Finset.mem_image, true_and, not_or, not_exists, not_and] at this
                exact this.1)⟩,
          ⟨extC k q.1.1.2.1 q.2.1, extC_proper H H' N k hres hlast q.1.1.2 q.2.1
            (by have := q.2.2; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
                  Finset.mem_image, true_and, not_or, not_exists, not_and] at this
                exact this.2)⟩),
        by simp only [extC, Fin.lastCases_castSucc]; exact q.1.2.1,
        fun i hi => by
          induction i using Fin.lastCases with
          | last => simp [extC]
          | cast x =>
            simp only [extC, Fin.lastCases_castSucc]
            exact q.1.2.2 x (fun h => hi (by rw [h]))⟩
      left_inv := fun p => by
        rcases p with ⟨⟨c, d⟩, h1, h2⟩
        apply Subtype.ext
        simp only [Prod.mk.injEq]
        refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩ <;> funext i <;>
          induction i using Fin.lastCases <;> simp [extC]
        all_goals exact h2 _ (Fin.castSucc_ne_last u).symm
      right_inv := fun q => by
        rcases q with ⟨⟨⟨c, d⟩, h1, h2⟩, a, ha⟩
        exact Sigma.subtype_ext (Subtype.ext (Prod.ext
          (Subtype.ext (funext fun x => by simp [extC]))
          (Subtype.ext (funext fun x => by simp [extC])))) (by simp [extC]) }
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [Nat.card_eq_finsetCard, card_avail2 H' N k hclq u]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

end ext2

theorem chrom_zero (G : SimpleGraph (Fin 0)) (k : ℕ) : chromCount G k = 1 := by
  unfold chromCount
  rw [Nat.card_eq_one_iff_exists]
  exact ⟨⟨Fin.elim0, fun i => i.elim0⟩, fun c => Subtype.ext (funext fun i => i.elim0)⟩

/-- Graph on `Fin i` in which vertex `y` is joined to each earlier vertex listed in `Ns y`. -/
def Gr (Ns : ℕ → Finset ℕ) (i : ℕ) : SimpleGraph (Fin i) :=
  SimpleGraph.fromRel fun x y => x.val ∈ Ns y.val

/-- The earlier neighbours of the new vertex `i`, as vertices of `Fin i`. -/
def Nf (Ns : ℕ → Finset ℕ) (i : ℕ) : Finset (Fin i) := Finset.univ.filter fun x => x.val ∈ Ns i

theorem gr_res (Ns : ℕ → Finset ℕ) (i : ℕ) (x y : Fin i) :
    (Gr Ns (i + 1)).Adj x.castSucc y.castSucc ↔ (Gr Ns i).Adj x y := by
  simp [Gr, SimpleGraph.fromRel_adj, Fin.castSucc_inj]

theorem gr_last (Ns : ℕ → Finset ℕ) (i : ℕ) (hwf : ∀ j < i, ∀ m ∈ Ns j, m < j) (x : Fin i) :
    (Gr Ns (i + 1)).Adj (Fin.last i) x.castSucc ↔ x ∈ Nf Ns i := by
  simp only [Gr, SimpleGraph.fromRel_adj, Nf, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.val_last, Fin.coe_castSucc]
  constructor
  · rintro ⟨-, h | h⟩
    · have := hwf x.val x.2 i h
      omega
    · exact h
  · intro h
    exact ⟨(Fin.castSucc_lt_last x).ne', Or.inr h⟩

theorem gr_clq (Ns : ℕ → Finset ℕ) (i : ℕ)
    (hcl : ∀ a ∈ Ns i, ∀ b ∈ Ns i, a < b → a ∈ Ns b) :
    ∀ x ∈ Nf Ns i, ∀ y ∈ Nf Ns i, x ≠ y → (Gr Ns i).Adj x y := by
  intro x hx y hy hxy
  simp only [Nf, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  simp only [Gr, SimpleGraph.fromRel_adj]
  refine ⟨hxy, ?_⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with h | h
  · exact Or.inl (hcl _ hx _ hy h)
  · exact Or.inr (hcl _ hy _ hx h)

theorem card_Nf (Ns : ℕ → Finset ℕ) (i : ℕ) (h : ∀ m ∈ Ns i, m < i) :
    (Nf Ns i).card = (Ns i).card := by
  have : (Nf Ns i).map Fin.valEmbedding = Ns i := by
    ext m
    simp only [Finset.mem_map, Nf, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hm; exact ⟨⟨m, h m hm⟩, hm, rfl⟩
  rw [← this, Finset.card_map]

/-- Closed form for the number of proper `k`-colourings along the elimination order. -/
def chromCl (Ns : ℕ → Finset ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | i + 1, k => chromCl Ns i k * (k - (Ns i).card)

/-- Closed form for the colouring-graph edges changing vertex `u`. -/
def pairsCl (Ns : ℕ → Finset ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | i + 1, u, k => if u = i then chromCl Ns i k * (k - (Ns i).card).choose 2
      else pairsCl Ns i u k * (k - ((Ns i).card + if u ∈ Ns i then 1 else 0))

section cl

variable (Ns : ℕ → Finset ℕ) (L : ℕ) (hwf : ∀ j < L, ∀ m ∈ Ns j, m < j)
  (hcl : ∀ j < L, ∀ a ∈ Ns j, ∀ b ∈ Ns j, a < b → a ∈ Ns b)

include hwf hcl in
theorem chrom_cl (k : ℕ) : ∀ i ≤ L, chromCount (Gr Ns i) k = chromCl Ns i k := by
  intro i
  induction i with
  | zero => intro _; rw [chrom_zero]; rfl
  | succ i ih =>
    intro hi
    rw [chrom_ext (Gr Ns (i + 1)) (Gr Ns i) (Nf Ns i) k (gr_res Ns i)
      (gr_last Ns i (fun j hj => hwf j (by omega))) (gr_clq Ns i (hcl i (by omega))),
      ih (by omega), card_Nf Ns i (hwf i (by omega))]
    rfl

include hwf hcl in
theorem pairs_cl (k : ℕ) : ∀ i ≤ L, ∀ u : Fin i, pairsAt (Gr Ns i) k u = pairsCl Ns i u.val k := by
  intro i
  induction i with
  | zero => intro _ u; exact u.elim0
  | succ i ih =>
    intro hi u
    induction u using Fin.lastCases with
    | last =>
      rw [pairs_last (Gr Ns (i + 1)) (Gr Ns i) (Nf Ns i) k (gr_res Ns i)
        (gr_last Ns i (fun j hj => hwf j (by omega))) (gr_clq Ns i (hcl i (by omega))),
        chrom_cl Ns L hwf hcl k i (by omega), card_Nf Ns i (hwf i (by omega))]
      simp [pairsCl]
    | cast u =>
      rw [pairs_cast (Gr Ns (i + 1)) (Gr Ns i) (Nf Ns i) k (gr_res Ns i)
        (gr_last Ns i (fun j hj => hwf j (by omega))) (gr_clq Ns i (hcl i (by omega))),
        ih (by omega) u, card_Nf Ns i (hwf i (by omega))]
      simp [pairsCl, Nat.ne_of_lt u.2, Nf]

include hwf hcl in
theorem pairs_sum (k : ℕ) :
    pairsCount (Gr Ns L) k = ∑ u ∈ Finset.range L, pairsCl Ns L u k := by
  rw [pairs_eq, Finset.sum_congr rfl (fun u _ => pairs_cl Ns L hwf hcl k L le_rfl u)]
  exact Fin.sum_univ_eq_sum_range (fun u => pairsCl Ns L u k) L

end cl

/-- `K4` with two simplicial vertices on the edge `01`, pendants at `0` and `1`, and an isolated
vertex. -/
def NsA : ℕ → Finset ℕ
  | 1 => {0}
  | 2 => {0, 1}
  | 3 => {0, 1, 2}
  | 4 => {0, 1}
  | 5 => {0}
  | 6 => {1}
  | _ => ∅

/-- Two disjoint diamonds `K4 - e`. -/
def NsB : ℕ → Finset ℕ
  | 1 => {0}
  | 2 => {0, 1}
  | 3 => {0, 1}
  | 5 => {4}
  | 6 => {4, 5}
  | 7 => {4, 5}
  | _ => ∅

theorem wfA : ∀ j < 8, ∀ m ∈ NsA j, m < j := by decide
theorem wfB : ∀ j < 8, ∀ m ∈ NsB j, m < j := by decide
theorem clA : ∀ j < 8, ∀ a ∈ NsA j, ∀ b ∈ NsA j, a < b → a ∈ NsA b := by decide
theorem clB : ∀ j < 8, ∀ a ∈ NsB j, ∀ b ∈ NsB j, a < b → a ∈ NsB b := by decide

theorem poly_eq (k : ℕ) :
    ∑ u ∈ Finset.range 8, pairsCl NsA 8 u k = ∑ u ∈ Finset.range 8, pairsCl NsB 8 u k := by
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k <;> decide
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
    have e1 : m + 4 - 1 = m + 3 := by omega
    have e2 : m + 4 - 2 = m + 2 := by omega
    have e3 : m + 4 - 3 = m + 1 := by omega
    have e4 : m + 4 - 4 = m := by omega
    simp [Finset.sum_range_succ, pairsCl, chromCl, NsA, NsB, e1, e2, e3, e4]
    apply Nat.cast_injective (R := ℚ)
    push_cast [Nat.cast_choose_two]
    ring

end OMA.Disproof_arxiv_2401_12883

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2401_12883.main) := by
  intro h
  have h3 := h 8 8 (OMA.Disproof_arxiv_2401_12883.Gr OMA.Disproof_arxiv_2401_12883.NsA 8)
    (OMA.Disproof_arxiv_2401_12883.Gr OMA.Disproof_arxiv_2401_12883.NsB 8)
    (fun k => by
      rw [OMA.Disproof_arxiv_2401_12883.pairs_sum _ 8 OMA.Disproof_arxiv_2401_12883.wfA
          OMA.Disproof_arxiv_2401_12883.clA,
        OMA.Disproof_arxiv_2401_12883.pairs_sum _ 8 OMA.Disproof_arxiv_2401_12883.wfB
          OMA.Disproof_arxiv_2401_12883.clB]
      exact OMA.Disproof_arxiv_2401_12883.poly_eq k) 3
  rw [OMA.Disproof_arxiv_2401_12883.chrom_cl _ 8 OMA.Disproof_arxiv_2401_12883.wfA
      OMA.Disproof_arxiv_2401_12883.clA 3 8 le_rfl,
    OMA.Disproof_arxiv_2401_12883.chrom_cl _ 8 OMA.Disproof_arxiv_2401_12883.wfB
      OMA.Disproof_arxiv_2401_12883.clB 3 8 le_rfl] at h3
  exact absurd h3 (by decide)
