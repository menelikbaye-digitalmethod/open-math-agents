import OMAReductions.R_Erdos561_erdos_561_R1_H2_R2_H1_R1

-- Step Erdos561.erdos_561.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction Erdos561.erdos_561.R1.H2.R2.H1.R1
-- Credit: @ehsanmok

/-!
# Hosts without a matching of size t+1 (Claim B for the Erdős 561 lower bound)

A host with fewer edges than the diagonal sum and no matching of size t+1 avoids the pair
of star forests F(n), F(m) when n has at least two stars, one with at least two edges.
Suppose not. Colouring the edges at one vertex red shows that F(m) embeds in G - v for every
vertex v, so the Tutte separator of the parent reduction is empty and the classes of the
partition hold exactly floor(size/2) stars of every copy of F(m). A class with r >= 1 stars
must force (F(n), r K_2) on its own, which costs r n_1 + n_2 + ... + n_s edges by the pure
matching bound of the parent reduction. Deleting a vertex of such a class shows that all
m_j are at most 2 and that fewer classes carry a two-edge star than there are such classes.
A direct estimate of the diagonal sum then contradicts the edge count.
The argument follows Chunlin You (arXiv:2610.25958), with the separator partition of the
parent reduction in place of Gallai's lemma.

To use this as the proof of the step H1 of the reduction Erdos561.erdos_561.R1.H2.R2.H1.R1,
`theorem OMA.solution : OMA.R_Erdos561_erdos_561_R1_H2_R2_H1_R1.H1 := OMA.ClaimB.claimB`
(the step is stated over the same private definitions of the parent reduction).
-/

open Finset SimpleGraph

open private edges edges_eq Matching total avoiding diagonal diagonalIndices constant_one_base
  constant_one_succ fibre matching_or_partition forest spoke_adj forest_neighbor hit_card
  without blue_cover avoiding_swap copy_budget forest_edge_count edges_of_copy degree_of_copy
  from OMAReductions.R_Erdos561_erdos_561_R1_H2_R2

namespace OMA.ClaimB

private def upper (ν : ℕ → ℕ) (s t p k : ℕ) : ℕ :=
  if k < p + 2 then ν 0 + 1
  else if k < t + 2 then ν 0 + (if ν (k - p - 1) = ν 0 then 1 else 0)
  else ν (k - t - 1) + (if k - p - 1 < s then 1 else 0)

private theorem upper_sum (ν : ℕ → ℕ) (s t p : ℕ) (hs : 2 ≤ s) (hp : 1 ≤ p) (hpt : p < t)
    (h1 : ∀ i, i < s → 1 ≤ ν i) (h0 : ∀ i, s ≤ i → ν i = 0) (h2 : 2 ≤ ν 0) :
    ∑ k ∈ Icc 2 (s + t), upper ν s t p k ≤
      t * ν 0 + (p + 1) * ∑ x ∈ range (s - 1), ν (x + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 2 := ⟨s - 2, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, t = p + (q + 1) := ⟨t - p - 1, by omega⟩
  have hI : Icc 2 (r + 2 + (p + (q + 1))) = Ico 2 (2 + (p + ((q + 1) + (r + 1)))) := by
    ext k
    simp only [mem_Icc, mem_Ico]
    omega
  have hsub : 2 + (p + ((q + 1) + (r + 1))) - 2 = p + ((q + 1) + (r + 1)) := by omega
  have hr : r + 2 - 1 = r + 1 := by omega
  rw [hI, sum_Ico_eq_sum_range, hsub, sum_range_add, sum_range_add, hr]
  have e1 : ∑ x ∈ range p, upper ν (r + 2) (p + (q + 1)) p (2 + x) = p * (ν 0 + 1) := by
    have : ∀ x ∈ range p, upper ν (r + 2) (p + (q + 1)) p (2 + x) = ν 0 + 1 := by
      intro x hx
      have := mem_range.mp hx
      unfold upper
      rw [if_pos (by omega)]
    rw [sum_congr rfl this]
    simp
  have e2 : ∑ x ∈ range (q + 1), upper ν (r + 2) (p + (q + 1)) p (2 + (p + x)) ≤
      (q + 1) * ν 0 + ∑ x ∈ range (r + 1), (ν (x + 1) - 1) := by
    have hterm : ∀ x ∈ range (q + 1), upper ν (r + 2) (p + (q + 1)) p (2 + (p + x)) ≤
        ν 0 + (ν (x + 1) - 1) := by
      intro x hx
      have := mem_range.mp hx
      unfold upper
      have hx1 : 2 + (p + x) - p - 1 = x + 1 := by omega
      rw [if_neg (by omega), if_pos (by omega), hx1]
      split_ifs with h
      · omega
      · omega
    refine (sum_le_sum hterm).trans ?_
    rw [sum_add_distrib]
    have hc : ∑ x ∈ range (q + 1), ν 0 = (q + 1) * ν 0 := by simp
    rw [hc]
    apply Nat.add_le_add_left
    apply sum_le_sum_of_ne_zero
    intro x _ hx
    apply mem_range.mpr
    by_contra hlt
    have := h0 (x + 1) (by omega)
    omega
  have e3 : ∑ x ∈ range (r + 1), upper ν (r + 2) (p + (q + 1)) p (2 + (p + (q + 1 + x))) ≤
      ∑ x ∈ range (r + 1), (ν (x + 1) + (if x < r then 1 else 0)) := by
    apply sum_le_sum
    intro x hx
    unfold upper
    have hx1 : 2 + (p + (q + 1 + x)) - (p + (q + 1)) - 1 = x + 1 := by omega
    rw [if_neg (by omega), if_neg (by omega), hx1]
    split_ifs
    all_goals omega
  have e4 : ∑ x ∈ range (r + 1), (ν (x + 1) - 1) +
      ∑ x ∈ range (r + 1), (ν (x + 1) + (if x < r then 1 else 0)) + 1 ≤
      2 * ∑ x ∈ range (r + 1), ν (x + 1) := by
    rw [← sum_add_distrib, two_mul, ← sum_add_distrib, sum_range_succ, sum_range_succ]
    have hlast := h1 (r + 1) (by omega)
    have hrest : ∑ x ∈ range r, (ν (x + 1) - 1 + (ν (x + 1) + (if x < r then 1 else 0))) ≤
        ∑ x ∈ range r, (ν (x + 1) + ν (x + 1)) := by
      apply sum_le_sum
      intro x hx
      have := mem_range.mp hx
      have := h1 (x + 1) (by omega)
      split_ifs
      all_goals omega
    rw [if_neg (lt_irrefl r)]
    omega
  rw [e1]
  have hS : 1 ≤ ∑ x ∈ range (r + 1), ν (x + 1) := by omega
  have hprod := Nat.mul_le_mul hp hS
  nlinarith [e2, e3, e4, hprod]

private theorem diagonal_le_upper {s t : ℕ} (n : Fin s → ℕ) (m : Fin t → ℕ) (ν : ℕ → ℕ)
    (p : ℕ) (hν : ∀ i : Fin s, n i = ν i.val) (hanti : ∀ i j, i ≤ j → ν j ≤ ν i)
    (hm1 : ∀ j, 1 ≤ m j) (hm2 : ∀ j, m j ≤ 2) (hp : ∀ j : Fin t, m j = 2 → j.val < p)
    (k : ℕ) : diagonal n m k ≤ upper ν s t p k := by
  apply Finset.sup_le
  intro q hq
  have he := (mem_filter.mp hq).2
  have hi := q.1.isLt
  have hj := q.2.isLt
  have h1 := hm1 q.2
  have h2 := hm2 q.2
  have a0 := hanti 0 q.1.val (Nat.zero_le _)
  have a3 := hanti (k - t - 1) q.1.val (by omega)
  have a2 := hanti 0 (k - p - 1) (Nat.zero_le _)
  rw [hν q.1]
  unfold upper
  by_cases hjp : q.2.val < p
  · have a1 := hanti (k - p - 1) q.1.val (by omega)
    split_ifs <;> omega
  · have hone : m q.2 = 1 := by
      by_contra hne
      exact hjp (hp q.2 (by omega))
    split_ifs <;> omega

private theorem ones_total {s : ℕ} (n : Fin s → ℕ) (hn : Antitone n) (z : Fin s)
    (hz : z.val = 0) :
    ∀ r, 1 ≤ r → total n (fun _ : Fin r => 1) + n z = r * n z + ∑ i, n i := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro _
    by_cases hr : 1 ≤ r
    · have h := constant_one_succ hr n hn z hz
      have h' := ih hr
      rw [h, Nat.succ_mul]
      omega
    · obtain rfl : r = 0 := by omega
      have h := constant_one_base n
      change total n (fun _ : Fin 1 => 1) + n z = 1 * n z + ∑ i, n i
      rw [h]
      omega

private theorem counting {s t : ℕ} (hs : 2 ≤ s) (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hna : Antitone n) (hma : Antitone m) (hn : ∀ i, 1 ≤ n i) (z : Fin s) (hz : z.val = 0)
    (hz2 : 2 ≤ n z) (hm1 : ∀ j, 1 ≤ m j) (hm2 : ∀ j, m j ≤ 2) (c : ℕ)
    (hp : (univ.filter (fun j => m j = 2)).card < c) (hct : c ≤ t) :
    total n m + c * n z ≤ t * n z + c * ∑ i, n i := by
  have hp2 : ∀ j : Fin t, m j = 2 → j.val < (univ.filter (fun j => m j = 2)).card := by
    intro j hj
    have hsub : Iic j ⊆ univ.filter (fun j => m j = 2) := by
      intro j' hj'
      have h := hma (mem_Iic.mp hj')
      exact mem_filter.mpr ⟨mem_univ _, by have := hm2 j'; omega⟩
    have := card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  generalize (univ.filter (fun j => m j = 2)).card = p at hp hp2
  have hN : n z ≤ ∑ i, n i := single_le_sum (fun i _ => Nat.zero_le (n i)) (mem_univ z)
  by_cases hp0 : p = 0
  · have hm : m = fun _ => 1 := by
      funext j
      have := hm1 j
      have := hm2 j
      by_contra hne
      have := hp2 j (by omega)
      omega
    subst hm
    have h := ones_total n hna z hz t (by omega)
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    nlinarith [Nat.mul_le_mul_left c' hN]
  · let ν : ℕ → ℕ := fun i => if h : i < s then n ⟨i, h⟩ else 0
    have hν : ∀ i : Fin s, n i = ν i.val := fun i => by simp [ν]
    have hanti : ∀ i j, i ≤ j → ν j ≤ ν i := by
      intro i j hij
      by_cases hj : j < s
      · have hi : i < s := by omega
        simp only [ν, dif_pos hj, dif_pos hi]
        exact hna (Fin.mk_le_mk.mpr hij)
      · simp [ν, hj]
    have hν0 : ν 0 = n z := by rw [hν z, hz]
    have hsum : ∑ i, n i = ν 0 + ∑ x ∈ range (s - 1), ν (x + 1) := by
      have h : ∑ i, n i = ∑ i : Fin s, ν i.val := sum_congr rfl (fun i _ => hν i)
      rw [h, Fin.sum_univ_eq_sum_range ν s]
      obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
      rw [sum_range_succ']
      simp only [Nat.add_sub_cancel]
      omega
    have hT : total n m ≤ t * ν 0 + (p + 1) * ∑ x ∈ range (s - 1), ν (x + 1) := by
      unfold total
      refine le_trans (sum_le_sum fun k _ =>
        diagonal_le_upper n m ν p hν hanti hm1 hm2 hp2 k) ?_
      refine upper_sum ν s t p hs (by omega) (by omega) ?_ ?_ (by rw [hν0]; exact hz2)
      · intro i hi
        simp only [ν, dif_pos hi]
        exact hn _
      · intro i hi
        simp only [ν, dif_neg (by omega : ¬ i < s)]
    rw [hsum, ← hν0]
    have hmul := Nat.mul_le_mul_right (∑ x ∈ range (s - 1), ν (x + 1)) (by omega : p + 1 ≤ c)
    nlinarith [hT, hmul]

private def lift {U V : Type} {F : SimpleGraph U} {H G : SimpleGraph V} (e : F.Copy H)
    (h : H ≤ G) : F.Copy G :=
  ⟨⟨e, fun hab => h (e.toHom.map_adj hab)⟩, e.injective⟩

private theorem blue_copy {V : Type} {s t : ℕ} {G : SimpleGraph V} {n : Fin s → ℕ}
    {m : Fin t → ℕ} (hn : ∀ i, 1 ≤ n i) (h : ¬ avoiding G n m) (B : Finset V)
    (hB : B.card < s) : (forest m).IsContained (without G B) := by
  by_contra hc
  exact h (avoiding_swap (blue_cover G n hn B hB hc))

private theorem packing {V C : Type} [Fintype V] [DecidableEq V] [DecidableEq C] {t : ℕ}
    (G : SimpleGraph V) (m : Fin t → ℕ) (g : V → C) (hg : ∀ u v, G.Adj u v → g u = g v)
    (e : (forest m).Copy G) (X : Finset V) (hX : ∀ x, e x ∉ X) (c : C) :
    ∑ i ∈ univ.filter (fun i => g (e ⟨i, 0⟩) = c), (m i + 1) ≤
      ((univ.filter (fun v => g v = c)) \ X).card := by
  have hall (i : Fin t) (a : Fin (m i + 1)) : g (e ⟨i, a⟩) = g (e ⟨i, 0⟩) := by
    induction a using Fin.cases with
    | zero => rfl
    | succ a => exact (hg _ _ (e.toHom.map_adj (spoke_adj m i a))).symm
  let T : Finset (Σ i, Fin (m i + 1)) :=
    (univ.filter (fun i => g (e ⟨i, 0⟩) = c)).sigma (fun i => univ)
  have hT : T.card = ∑ i ∈ univ.filter (fun i => g (e ⟨i, 0⟩) = c), (m i + 1) := by
    simp [T, card_sigma]
  rw [← hT, ← card_image_of_injective T e.injective]
  apply card_le_card
  intro v hv
  obtain ⟨⟨i, a⟩, hx, rfl⟩ := mem_image.mp hv
  have hi := (mem_filter.mp (mem_sigma.mp hx).1).2
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (hall i a).trans hi⟩, hX _⟩

private theorem count_eq {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {t : ℕ} (G : SimpleGraph V) (m : Fin t → ℕ) (hm : ∀ j, 1 ≤ m j) (g : V → C)
    (hg : ∀ u v, G.Adj u v → g u = g v)
    (hw : ∑ c, (univ.filter (fun v => g v = c)).card / 2 ≤ t)
    (e : (forest m).Copy G) (c : C) :
    (univ.filter (fun i => g (e ⟨i, 0⟩) = c)).card =
      (univ.filter (fun v => g v = c)).card / 2 := by
  have hle : ∀ c, (univ.filter (fun i => g (e ⟨i, 0⟩) = c)).card ≤
      (univ.filter (fun v => g v = c)).card / 2 := by
    intro c
    have h := packing G m g hg e ∅ (fun _ => notMem_empty _) c
    rw [sdiff_empty] at h
    have h2 : ∑ i ∈ univ.filter (fun i => g (e ⟨i, 0⟩) = c), 2 ≤
        ∑ i ∈ univ.filter (fun i => g (e ⟨i, 0⟩) = c), (m i + 1) :=
      sum_le_sum (fun i _ => by have := hm i; omega)
    rw [sum_const, smul_eq_mul] at h2
    omega
  have hsum : ∑ c, (univ.filter (fun i => g (e ⟨i, 0⟩) = c)).card = t := by
    have h := card_eq_sum_card_fiberwise (f := fun i : Fin t => g (e ⟨i, 0⟩))
      (s := univ) (t := univ) (fun _ _ => mem_univ _)
    rw [← h]
    simp
  by_contra hne
  have hlt : ∑ c, (univ.filter (fun i => g (e ⟨i, 0⟩) = c)).card <
      ∑ c, (univ.filter (fun v => g v = c)).card / 2 :=
    sum_lt_sum (fun c _ => hle c) ⟨c, mem_univ _, lt_of_le_of_ne (hle c) hne⟩
  omega

private theorem class_partition {V : Type} [Fintype V] {s t : ℕ} {G : SimpleGraph V}
    {n : Fin s → ℕ} {m : Fin t → ℕ} (hs : 2 ≤ s) (hn : ∀ i, 1 ≤ n i) (hm : ∀ j, 1 ≤ m j)
    (hav : ¬ avoiding G n m) (hmat : ¬ ∃ M ≤ G, Matching M ∧ t + 1 ≤ edges M) :
    ∃ (C : Type) (_ : Fintype C) (g : V → C), (∀ u v, G.Adj u v → g u = g v) ∧
      ∑ c, (Set.ncard {v | g v = c}) / 2 ≤ t := by
  classical
  rcases matching_or_partition G (t + 1) with h | ⟨S, C, iC, f, hf, hB⟩
  · exact (hmat h).elim
  have hS : S = ∅ := by
    by_contra hne
    obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨e⟩ := blue_copy (m := m) hn hav {v} (by rw [card_singleton]; omega)
    have hnv : ∀ x, e x ≠ v := by
      intro x hx
      obtain ⟨y, hy⟩ := forest_neighbor hm x
      have h := e.toHom.map_adj hy
      exact h.2.1 (mem_singleton.mpr hx)
    let I : Finset (Fin t) := univ.filter (fun i => ∀ a : Fin (m i + 1), e ⟨i, a⟩ ∉ S)
    have h1 := copy_budget G m S f hf (lift e (fun _ _ h => h.1)) I
      (fun i hi a => (mem_filter.mp hi).2 a)
    have h2 : Iᶜ.card ≤ (S.toFinset.erase v).card := by
      apply hit_card m e.injective
      intro i hi
      have hex : ¬ ∀ a : Fin (m i + 1), e ⟨i, a⟩ ∉ S :=
        fun h => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _, h⟩)
      obtain ⟨a, ha⟩ := not_forall.mp hex
      exact ⟨a, mem_erase.mpr ⟨hnv _, Set.mem_toFinset.mpr (not_not.mp ha)⟩⟩
    have h3 : I.card ≤ ∑ i ∈ I, (m i + 1) / 2 := by
      rw [card_eq_sum_ones]
      exact sum_le_sum (fun i _ => by have := hm i; omega)
    have h4 : (S.toFinset.erase v).card + 1 = S.ncard := by
      rw [Set.ncard_eq_toFinset_card', card_erase_of_mem (Set.mem_toFinset.mpr hv)]
      have : 0 < S.toFinset.card := card_pos.mpr ⟨v, Set.mem_toFinset.mpr hv⟩
      omega
    have h5 : I.card + Iᶜ.card = t := by
      rw [card_add_card_compl, Fintype.card_fin]
    omega
  subst hS
  have hmem (v : V) : v ∈ ((∅ : Set V)ᶜ : Set V) := fun h => h
  refine ⟨C, iC, fun v => f ⟨v, hmem v⟩, fun u v h => hf ⟨u, hmem u⟩ ⟨v, hmem v⟩ h, ?_⟩
  have hfib (c : C) : Set.ncard {v | f ⟨v, hmem v⟩ = c} = (fibre f c).ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext v
    constructor
    · intro h
      exact ⟨⟨v, hmem v⟩, h, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact hu
  simp only [hfib]
  rw [Set.ncard_empty] at hB
  omega

private theorem pure_cover {V : Type} [Fintype V] {s : ℕ}
    (hs : 1 ≤ s) (n : Fin s → ℕ) (hna : Antitone n) :
    ∀ t, 1 ≤ t → ∀ G : SimpleGraph V, edges G < total n (fun _ : Fin t => 1) →
      ∃ B : Finset V, B.card < t ∧ ¬ (forest n).IsContained (without G B) := by
  classical
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    intro _ G hG
    by_cases h : (forest n).IsContained G
    · by_cases ht : 1 ≤ t
      · let z : Fin s := ⟨0, by omega⟩
        obtain ⟨v, hv⟩ := degree_of_copy n G h z
        let G' := G.deleteIncidenceSet v
        have hsize : edges G' = edges G - G.degree v := by
          simp only [edges_eq, G', card_edgeFinset_deleteIncidenceSet]
        have hdegree : G.degree v ≤ edges G := by
          rw [edges_eq]
          exact G.degree_le_card_edgeFinset v
        have hsum := constant_one_succ ht n hna z rfl
        obtain ⟨B, hB, he⟩ := ih ht G' (by omega)
        refine ⟨insert v B, (card_insert_le _ _).trans_lt (by omega), fun hh => he ?_⟩
        refine hh.trans (IsContained.of_le (fun u w hw => ⟨?_, ?_, ?_⟩))
        · have hu : u ≠ v := fun h => hw.2.1 (h ▸ mem_insert_self _ _)
          have hv : w ≠ v := fun h => hw.2.2 (h ▸ mem_insert_self _ _)
          exact deleteIncidenceSet_adj.mpr ⟨hw.1, hu, hv⟩
        · exact fun hu => hw.2.1 (mem_insert_of_mem hu)
        · exact fun hv => hw.2.2 (mem_insert_of_mem hv)
      · have ht' : t = 0 := by omega
        subst t
        have he := edges_of_copy (forest n) G h
        rw [forest_edge_count] at he
        rw [constant_one_base] at hG
        omega
    · exact ⟨∅, by simp, fun hh => h (hh.trans (IsContained.of_le (fun _ _ h => h.1)))⟩

private def inside {V C : Type} (G : SimpleGraph V) (g : V → C) (c : C) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ g u = c ∧ g v = c
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem block_bound {V C : Type} [Fintype V] [DecidableEq C] {s t : ℕ}
    {G : SimpleGraph V} {n : Fin s → ℕ} {m : Fin t → ℕ} (hs : 1 ≤ s) (hna : Antitone n)
    (hm : ∀ j, 1 ≤ m j) (hav : ¬ avoiding G n m) (g : V → C)
    (hg : ∀ u v, G.Adj u v → g u = g v) (w : C → ℕ)
    (hcount : ∀ e : (forest m).Copy G, ∀ c,
      (univ.filter (fun i => g (e ⟨i, 0⟩) = c)).card = w c)
    (c : C) (hc : 1 ≤ w c) :
    total n (fun _ : Fin (w c) => 1) ≤ edges (inside G g c) := by
  by_contra hlt
  obtain ⟨B, hB, hno⟩ := pure_cover hs n hna _ hc (inside G g c) (by omega)
  have hR : without (inside G g c) B ≤ G := fun _ _ h => h.1.1
  have hblue : (forest m).IsContained (G \ without (inside G g c) B) := by
    by_contra hb
    exact hav ⟨_, hR, hno, hb⟩
  obtain ⟨e⟩ := hblue
  have hk : (univ.filter (fun i => g (e ⟨i, 0⟩) = c)).card = w c :=
    hcount (lift e sdiff_le) c
  have hhit : (univ.filter (fun i => g (e ⟨i, 0⟩) = c)).card ≤ B.card := by
    apply hit_card m e.injective
    intro i hi
    have hic := (mem_filter.mp hi).2
    let a : Fin (m i) := ⟨0, hm i⟩
    have ha := e.toHom.map_adj (spoke_adj m i a)
    by_cases hv : e ⟨i, 0⟩ ∈ B
    · exact ⟨0, hv⟩
    · refine ⟨a.succ, Classical.byContradiction fun hw => ?_⟩
      exact ha.2 ⟨⟨ha.1, hic, (hg _ _ ha.1).symm.trans hic⟩, hv, hw⟩
  omega

private theorem inside_edges {V C : Type} [Fintype V] [DecidableEq C] (G : SimpleGraph V)
    (g : V → C) (A : Finset C) : ∑ c ∈ A, edges (inside G g c) ≤ edges G := by
  classical
  simp only [edges_eq]
  rw [← card_biUnion]
  · apply card_le_card
    intro x hx
    obtain ⟨c, _, hxc⟩ := mem_biUnion.mp hx
    have hle : inside G g c ≤ G := fun _ _ h => h.1
    exact mem_edgeFinset.mpr (edgeSet_mono hle (mem_edgeFinset.mp hxc))
  · intro c _ c' _ hne
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have h1 := mem_edgeFinset.mp hx
    have h2 := mem_edgeFinset.mp hx'
    induction x using Sym2.inductionOn with
    | _ a b =>
      rw [mem_edgeSet] at h1 h2
      exact hne (h1.2.1.symm.trans h2.2.1)

/-- Claim B: the shared hypothesis Ha (= H1 of the reduction Erdos561.erdos_561.R1.H2.R2.H1.R1). -/
theorem claimB : ∀ {V : Type} [Fintype V] {s t : ℕ}, 2 ≤ s → 1 ≤ t →
    ∀ (n : Fin s → ℕ) (m : Fin t → ℕ), Antitone n → Antitone m →
      (∀ i, 1 ≤ n i) → (∃ i, 2 ≤ n i) → (∀ j, 1 ≤ m j) →
      ∀ G : SimpleGraph V, edges G < total n m →
        (¬ ∃ M ≤ G, Matching M ∧ t + 1 ≤ edges M) → avoiding G n m := by
  intro V _ s t hs ht n m hna hma hn hn2 hm G hG hmat
  classical
  by_contra hav
  obtain ⟨C, iC, g, hg, hw0⟩ := class_partition hs hn hm hav hmat
  let z : Fin s := ⟨0, by omega⟩
  have hz2 : 2 ≤ n z := by
    obtain ⟨i, hi⟩ := hn2
    exact hi.trans (hna (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  obtain ⟨w, hwdef⟩ : ∃ w : C → ℕ, ∀ c, w c = (univ.filter (fun v => g v = c)).card :=
    ⟨_, fun _ => rfl⟩
  have hwn (c : C) : Set.ncard {v | g v = c} = w c := by
    rw [hwdef, Set.ncard_eq_toFinset_card']
    congr 1
    ext v
    simp
  simp only [hwn] at hw0
  have hcount : ∀ e : (forest m).Copy G, ∀ c,
      (univ.filter (fun i => g (e ⟨i, 0⟩) = c)).card = w c / 2 := by
    intro e c
    rw [hwdef]
    refine count_eq G m hm g hg ?_ e c
    simpa only [hwdef] using hw0
  obtain ⟨e0⟩ := blue_copy (m := m) hn hav ∅ (by rw [card_empty]; omega)
  have hρ : ∑ c, w c / 2 = t := by
    have h := card_eq_sum_card_fiberwise (f := fun i : Fin t => g (e0 ⟨i, 0⟩))
      (s := univ) (t := univ) (fun _ _ => mem_univ _)
    rw [card_univ, Fintype.card_fin] at h
    rw [h]
    exact sum_congr rfl (fun c _ => (hcount (lift e0 (fun _ _ h => h.1)) c).symm)
  let A : Finset C := univ.filter (fun c => 1 ≤ w c / 2)
  have hAsum : ∑ c ∈ A, w c / 2 = t := by
    rw [← hρ]
    exact sum_filter_of_ne (fun c _ h => by omega)
  have hAt : A.card ≤ t := by
    rw [← hAsum, card_eq_sum_ones]
    exact sum_le_sum (fun c hc => (mem_filter.mp hc).2)
  obtain ⟨c0, hc0⟩ : A.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hA
    rw [hA, sum_empty] at hAsum
    omega
  have hc0' : 1 ≤ w c0 / 2 := (mem_filter.mp hc0).2
  obtain ⟨v0, hv0⟩ : (univ.filter (fun v => g v = c0)).Nonempty := by
    apply card_pos.mp
    rw [← hwdef]
    omega
  obtain ⟨e⟩ := blue_copy (m := m) hn hav {v0} (by rw [card_singleton]; omega)
  have hnv : ∀ x, e x ∉ ({v0} : Finset V) := by
    intro x
    obtain ⟨y, hy⟩ := forest_neighbor hm x
    exact (e.toHom.map_adj hy).2.1
  let L : C → Finset (Fin t) := fun c => univ.filter (fun i => g (e ⟨i, 0⟩) = c)
  have hk : ∀ c, (L c).card = w c / 2 := fun c => hcount (lift e (fun _ _ h => h.1)) c
  have hpack : ∀ c, ∑ i ∈ L c, (m i + 1) ≤
      ((univ.filter (fun v => g v = c)) \ {v0}).card :=
    fun c => packing G m g hg (lift e (fun _ _ h => h.1)) {v0} hnv c
  have hsplit : ∀ c, ∑ i ∈ L c, (m i + 1) = ∑ i ∈ L c, (m i - 1) + 2 * (L c).card := by
    intro c
    rw [mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by have := hm i; omega)
  have hX : ∀ c, ∑ i ∈ L c, (m i - 1) + (if c = c0 then 1 else 0) ≤
      (if c ∈ A then 1 else 0) := by
    intro c
    have h1 := hpack c
    rw [hsplit c, hk c] at h1
    have hcard : ((univ.filter (fun v => g v = c)) \ {v0}).card +
        (if c = c0 then 1 else 0) ≤ w c := by
      rw [hwdef c]
      by_cases hc : c = c0
      · have hmem : v0 ∈ univ.filter (fun v => g v = c) := by rw [hc]; exact hv0
        have hpos : 0 < (univ.filter (fun v => g v = c)).card := card_pos.mpr ⟨v0, hmem⟩
        rw [if_pos hc, sdiff_singleton_eq_erase, card_erase_of_mem hmem]
        omega
      · rw [if_neg hc]
        exact card_le_card sdiff_subset
    by_cases hcA : c ∈ A
    · rw [if_pos hcA]
      split_ifs at hcard ⊢
      all_goals omega
    · have hz : w c / 2 = 0 := by
        have := mt (fun h : 1 ≤ w c / 2 => mem_filter.mpr ⟨mem_univ c, h⟩) hcA
        omega
      have hne : c ≠ c0 := fun h => hcA (h ▸ hc0)
      have hempty : L c = ∅ := card_eq_zero.mp ((hk c).trans hz)
      rw [if_neg hcA, if_neg hne, hempty, sum_empty]
  have hs1 : ∑ c : C, (if c = c0 then 1 else 0) = 1 := by simp
  have hs2 : ∑ c : C, (if c ∈ A then 1 else 0) = A.card := by simp
  have hfib : ∑ c, ∑ i ∈ L c, (m i - 1) = ∑ i, (m i - 1) :=
    sum_fiberwise univ (fun i => g (e ⟨i, 0⟩)) (fun i => m i - 1)
  have hXsum : ∑ i, (m i - 1) + 1 ≤ A.card := by
    have h := sum_le_sum (fun c (_ : c ∈ (univ : Finset C)) => hX c)
    rw [sum_add_distrib, hs1, hs2, hfib] at h
    exact h
  have hm2 : ∀ j, m j ≤ 2 := by
    intro j
    have h := hX (g (e ⟨j, 0⟩))
    have hj : m j - 1 ≤ ∑ i ∈ L (g (e ⟨j, 0⟩)), (m i - 1) :=
      single_le_sum (f := fun i => m i - 1) (fun _ _ => Nat.zero_le _)
        (mem_filter.mpr ⟨mem_univ j, rfl⟩)
    split_ifs at h
    all_goals omega
  have hp : (univ.filter (fun j => m j = 2)).card ≤ ∑ i, (m i - 1) := by
    rw [card_eq_sum_ones, sum_filter]
    exact sum_le_sum (fun i _ => by split_ifs <;> omega)
  have hcnt := counting hs n m hna hma hn z rfl hz2 hm hm2 A.card (by omega) hAt
  have hblock : ∀ c ∈ A, total n (fun _ : Fin (w c / 2) => 1) ≤ edges (inside G g c) :=
    fun c hc => block_bound (by omega) hna hm hav g hg (fun c => w c / 2) hcount c
      (mem_filter.mp hc).2
  have hones : ∀ c ∈ A, total n (fun _ : Fin (w c / 2) => 1) + n z =
      (w c / 2) * n z + ∑ i, n i :=
    fun c hc => ones_total n hna z rfl _ (mem_filter.mp hc).2
  have hE := inside_edges G g A
  have h1 : ∑ c ∈ A, total n (fun _ : Fin (w c / 2) => 1) ≤
      ∑ c ∈ A, edges (inside G g c) := sum_le_sum hblock
  have h2 : ∑ c ∈ A, (total n (fun _ : Fin (w c / 2) => 1) + n z) =
      ∑ c ∈ A, ((w c / 2) * n z + ∑ i, n i) := sum_congr rfl hones
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, ← sum_mul, hAsum, smul_eq_mul,
    smul_eq_mul] at h2
  linarith

end OMA.ClaimB


theorem OMA.solution : OMA.R_Erdos561_erdos_561_R1_H2_R2_H1_R1.H1 := OMA.ClaimB.claimB
