import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1

-- Credit: @malotho

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R3

open EuclideanGeometry Finset
open scoped Classical

/-- An anchor or the intersection of two secants of the anchor set. -/
private abbrev Gen (B : Finset ℝ²) (p : ℝ²) : Prop :=
  p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
    a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
    p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]

/-- Clean subsets of anchors cannot generate almost all of the ambient configuration. -/
private abbrev DeletionSparse (s : ℕ) (T B : Finset ℝ²) : Prop :=
  ∀ G ⊆ B,
    let U := T.filter fun p => ¬ Gen G p
    (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
      3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
      ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
    T.card ^ 2 ≤ s * U.card ^ 2

/-- Chosen anchor supports for non-anchors, with uniformly small anchor fibers. -/
private abbrev BoundedSupports (U B : Finset ℝ²) (S : ℝ² → Finset ℝ²) : Prop :=
  (∀ p ∈ U, S p ⊆ B ∧ p ∉ S p ∧ Gen (S p) p ∧ (S p).card ≤ 4) ∧
  ∀ b ∈ B, (U.filter (fun p => b ∈ S p)).card ≤ 2 * B.card

/-- On every surviving core line, the four generating supports are mutually disjoint. -/
private abbrev Transversal (U : Finset ℝ²) (S : ℝ² → Finset ℝ²) (l : AffineSubspace ℝ ℝ²) : Prop :=
  ∀ p ∈ U, ∀ q ∈ U, p ∈ l → q ∈ l → p ≠ q → Disjoint (S p) (S q)

private lemma card_bad {U B : Finset ℝ²} {S : ℝ² → Finset ℝ²}
    (hS : BoundedSupports U B S) (L : Finset (AffineSubspace ℝ ℝ²))
    (hL : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    (L.filter (fun l => ¬ Transversal U S l)).card ≤ 4 * B.card ^ 3 := by
  let F (b : ℝ²) := U.filter (fun p => b ∈ S p)
  let A (b : ℝ²) := ((F b) ×ˢ (F b)).image (fun pq => line[ℝ, pq.1, pq.2])
  have hsub : L.filter (fun l => ¬ Transversal U S l) ⊆ B.biUnion A := by
    intro l hl
    obtain ⟨hl, hbad⟩ := Finset.mem_filter.mp hl
    unfold Transversal at hbad
    push Not at hbad
    obtain ⟨p, hp, q, hq, hpl, hql, hpq, hnd⟩ := hbad
    rw [Finset.disjoint_left] at hnd
    push Not at hnd
    obtain ⟨b, hb1, hb2⟩ := hnd
    refine Finset.mem_biUnion.mpr ⟨b, (hS.1 p hp).1 hb1, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨(p, q), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp, hb1⟩,
      Finset.mem_filter.mpr ⟨hq, hb2⟩⟩, ?_⟩
    obtain ⟨⟨a, _, c, _, _, rfl⟩, _⟩ := hL l hl
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpl hql hpq
  calc
    _ ≤ (B.biUnion A).card := Finset.card_le_card hsub
    _ ≤ ∑ b ∈ B, (A b).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ B, (2 * B.card) ^ 2 := by
      apply Finset.sum_le_sum
      intro b hb
      change (((F b) ×ˢ (F b)).image (fun pq => line[ℝ, pq.1, pq.2])).card ≤ _
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, ← sq]
      exact Nat.pow_le_pow_left (hS.2 b hb) 2
    _ = 4 * B.card ^ 3 := by simp; ring

/-- Prune low-degree points, charging at most `n` per removed point in the weighted count. -/
private lemma prune {n k : ℕ} (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)) :
    ∃ V ⊆ U, ∃ M ⊆ L,
      (∀ l ∈ M, ∀ p ∈ U, p ∈ l → p ∈ V) ∧
      k * L.card ≤ k * M.card + n * U.card ∧
      (∀ p ∈ V, n ≤ k * (M.filter (p ∈ ·)).card) := by
  let M (V : Finset ℝ²) := L.filter fun l => ∀ p ∈ U, p ∈ l → p ∈ V
  let score (V : Finset ℝ²) : ℤ := (k : ℤ) * (M V).card - (n : ℤ) * V.card
  have hU : U ∈ U.powerset := Finset.mem_powerset.mpr (fun _ hp => hp)
  obtain ⟨V, hV, hmax⟩ := Finset.exists_max_image U.powerset score ⟨U, hU⟩
  have hVU := Finset.mem_powerset.mp hV
  refine ⟨V, hVU, M V, Finset.filter_subset _ _, fun l hl => (Finset.mem_filter.mp hl).2, ?_, ?_⟩
  · have hMU : M U = L := by
      ext l
      simp only [M, Finset.mem_filter]
      exact ⟨fun h => h.1, fun h => ⟨h, fun _ hp _ => hp⟩⟩
    have h := hmax U hU
    dsimp only [score] at h
    rw [hMU] at h
    have hnon : (0 : ℤ) ≤ (n : ℤ) * V.card := by positivity
    exact_mod_cast (show (k : ℤ) * L.card ≤ (k : ℤ) * (M V).card + (n : ℤ) * U.card by linarith)
  · intro p hp
    have hsub : V.erase p ⊆ U := (Finset.erase_subset _ _).trans hVU
    have heq : M (V.erase p) = (M V).filter (fun l => p ∉ l) := by
      ext l
      simp only [M, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hl, h⟩
        exact ⟨⟨hl, fun q hq hql => (h q hq hql).2⟩, fun hpl => (h p (hVU hp) hpl).1 rfl⟩
      · rintro ⟨⟨hl, h⟩, hpl⟩
        refine ⟨hl, fun q hq hql => ⟨?_, h q hq hql⟩⟩
        rintro rfl
        exact hpl hql
    have hpart := Finset.card_filter_add_card_filter_not (s := M V) (p := fun l => p ∈ l)
    rw [← heq] at hpart
    have hcards : ((V.erase p).card : ℤ) + 1 = V.card := by
      have hpos : 0 < V.card := Finset.card_pos.mpr ⟨p, hp⟩
      exact_mod_cast (show (V.erase p).card + 1 = V.card by rw [Finset.card_erase_of_mem hp]; omega)
    have h := hmax (V.erase p) (Finset.mem_powerset.mpr hsub)
    dsimp only [score] at h
    have hpz : ((M (V.erase p)).card : ℤ) + ((M V).filter (p ∈ ·)).card = (M V).card := by
      have hpz' : (M (V.erase p)).card + ((M V).filter (p ∈ ·)).card = (M V).card := by
        simpa only [Nat.add_comm] using hpart
      exact_mod_cast hpz'
    rw [← hpz, ← hcards] at h
    simp only [mul_add, mul_one] at h
    exact_mod_cast (show (n : ℤ) ≤ (k : ℤ) * ((M V).filter (p ∈ ·)).card by linarith)

/-- Linear fiber bound from the fact that a secant has at most two non-anchor points. -/
def H1 : Prop :=
  ∀ T B U : Finset ℝ², NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → U ⊆ T →
    Disjoint U B → (∀ p ∈ U, Gen B p) →
    ∃ S : ℝ² → Finset ℝ², BoundedSupports U B S

/-- The remaining geometric problem, restricted to transversal four-point lines.
The dense family is allowed a constant-factor loss in size and degree. -/
def H2 : Prop :=
  ∀ s C : ℕ, 4 ≤ s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, Gen B p) → DeletionSparse s T B →
    ¬ ∃ (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)) (S : ℝ² → Finset ℝ²),
      U ⊆ T ∧ Disjoint U B ∧ BoundedSupports U B S ∧ T.card ^ 2 ≤ 16 * s * L.card ∧
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
        (∀ b ∈ B, b ∉ l) ∧ Transversal U S l) ∧
      (∀ p ∈ U, T.card ≤ 16 * s * (L.filter (p ∈ ·)).card)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1.H2 := by
  intro h1 h2 s C hs
  obtain ⟨N, hN⟩ := h2 s C hs
  refine ⟨max N ((32 * s * C)^2 * C + 1), ?_⟩
  rintro T B hT hcap hBT hBC hgen hdel ⟨U, L, hUT, _, hden, hL, hdeg⟩
  let n := T.card
  let b := B.card
  have hlarge : (32 * s * C)^2 * C < n := by
    have := (le_max_right N _).trans hT
    dsimp [n]
    omega
  have hn : 0 < n := (Nat.zero_le _).trans_lt hlarge
  have hdis : Disjoint U B := by
    apply Finset.disjoint_left.mpr
    intro p hpU hpB
    have hpos : 0 < (L.filter (p ∈ ·)).card := by
      by_contra! hh
      have he : (L.filter (p ∈ ·)).card = 0 := Nat.eq_zero_of_le_zero hh
      have h := hdeg p hpU
      rw [he, mul_zero] at h
      exact (not_le_of_gt hn) h
    obtain ⟨l, hl⟩ := Finset.card_pos.mp hpos
    obtain ⟨hlL, hpl⟩ := Finset.mem_filter.mp hl
    exact (hL l hlL).2 p hpB hpl
  obtain ⟨S, hS⟩ := h1 T B U hcap hBT hUT hdis (fun p hp => hgen p (hUT hp))
  let A := L.filter (Transversal U S)
  have hbad := card_bad hS L (fun l hl => (hL l hl).1)
  have hpart := Finset.card_filter_add_card_filter_not (s := L) (p := Transversal U S)
  change A.card + _ = _ at hpart
  have hbprod : 32 * s * C * b < n := by
    by_contra! hc
    have hsq := Nat.pow_le_pow_left hc 2
    have hmul := Nat.mul_le_mul_left ((32 * s * C)^2) hBC
    have hlt := Nat.mul_lt_mul_of_pos_right hlarge hn
    change (32 * s * C)^2 * b^2 ≤ (32 * s * C)^2 * (C * n) at hmul
    rw [mul_pow] at hsq
    rw [pow_two n] at hsq
    exact (not_lt_of_ge (hsq.trans hmul)) (by simpa [mul_assoc] using hlt)
  have herr : 8 * s * (4 * b^3) < n^2 := by
    calc
      _ = (32 * s * b) * b^2 := by ring
      _ ≤ (32 * s * b) * (C * n) := Nat.mul_le_mul_left _ hBC
      _ = (32 * s * C * b) * n := by ring
      _ < n^2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right hbprod hn
  have hdense : n^2 ≤ 8 * s * A.card := by
    have h1 := Nat.mul_le_mul_left 2 hden
    have h2 := Nat.mul_le_mul_left (8 * s) hbad
    have hp := congrArg (fun x : ℕ => 8 * s * x) hpart
    change 8 * s * (A.card + (L.filter (fun l => ¬ Transversal U S l)).card) = 8 * s * L.card at hp
    rw [Nat.mul_add] at hp
    have he : 2 * (4 * s * L.card) = 8 * s * L.card := by ring
    rw [he] at h1
    change 2 * n^2 ≤ _ at h1
    change _ ≤ 8 * s * (4 * b^3) at h2
    omega
  obtain ⟨V, hVU, M, hMA, hkeep, hcount, hmindeg⟩ := prune (n := n) (k := 16 * s) U A
  have hM : n^2 ≤ 16 * s * M.card := by
    have hm := Nat.mul_le_mul_left n (Finset.card_le_card hUT)
    have hd := Nat.mul_le_mul_left 2 hdense
    have he : 2 * (8 * s * A.card) = 16 * s * A.card := by ring
    rw [he] at hd
    change n * U.card ≤ n * n at hm
    rw [← pow_two] at hm
    omega
  have hSL : BoundedSupports V B S := by
    refine ⟨fun p hp => hS.1 p (hVU hp), fun a ha => ?_⟩
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hVU)).trans (hS.2 a ha)
  apply hN T B ((le_max_left _ _).trans hT) hcap hBT hBC hgen hdel
  refine ⟨V, M, S, hVU.trans hUT, Finset.disjoint_left.mpr (fun _ hp =>
    Finset.disjoint_left.mp hdis (hVU hp)), hSL, hM, ?_, hmindeg⟩
  intro l hl
  obtain ⟨hlL, ht⟩ := Finset.mem_filter.mp (hMA hl)
  obtain ⟨⟨p, hp, q, hq, hne, he⟩, hc⟩ := (hL l hlL).1
  have hpl : p ∈ l := by rw [← he]; exact left_mem_affineSpan_pair ℝ p q
  have hql : q ∈ l := by rw [← he]; exact right_mem_affineSpan_pair ℝ p q
  refine ⟨⟨⟨p, hkeep l hl p hp hpl, q, hkeep l hl q hq hql, hne, he⟩, ?_⟩,
    (hL l hlL).2, fun p hp q hq => ht p (hVU hp) q (hVU hq)⟩
  have hset : (l : Set ℝ²) ∩ (V : Set ℝ²) = (l : Set ℝ²) ∩ (U : Set ℝ²) := by
    ext p
    exact ⟨fun h => ⟨h.1, hVU h.2⟩, fun h => ⟨h.1, hkeep l hl p h.2 h.1⟩⟩
  rw [hset]
  exact hc

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R3
