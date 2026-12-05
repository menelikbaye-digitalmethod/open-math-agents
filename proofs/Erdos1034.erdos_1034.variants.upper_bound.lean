import FormalConjectures.ErdosProblems.«1034»
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open Filter Finset SimpleGraph
open scoped BigOperators

namespace N0

def L0 (b : ℕ) (i : Fin 7) : ℕ :=
  if i = 6 then 682 * b else 1026 * b

abbrev L1 (b : ℕ) := Σ i : Fin 7, Fin (L0 b i)

abbrev L2 (b r : ℕ) := Fin (3162 * b) ⊕ (L1 b ⊕ Fin r)

def L3 (b r : ℕ) : SimpleGraph (L2 b r) where
  Adj u v := match u, v with
    | .inl _, .inr (.inl _) => True
    | .inr (.inl _), .inl _ => True
    | .inr (.inl u), .inr (.inl v) => u.1 = v.1 ∧ u ≠ v
    | _, _ => False
  symm := ⟨by
    rintro (u | (u | u)) (v | (v | v)) <;> simp [eq_comm]⟩
  loopless := ⟨by rintro (u | (u | u)) <;> simp⟩

private instance (b r : ℕ) : DecidableRel (L3 b r).Adj := by
  rintro (u | (u | u)) (v | (v | v)) <;> dsimp [L3] <;> infer_instance

def L4 (b r : ℕ) : Fin (3162 * b) ↪ L2 b r :=
  ⟨Sum.inl, Sum.inl_injective⟩

def L5 (b r : ℕ) : L1 b ↪ L2 b r :=
  ⟨fun v => Sum.inr (Sum.inl v),
    fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩

def L6 (b r : ℕ) (i : Fin 7) : Fin (L0 b i) ↪ L2 b r :=
  ⟨fun x => L5 b r ⟨i, x⟩, fun _ _ h => by
    simpa using (L5 b r).injective h⟩

lemma L7 (b r : ℕ) (v : L1 b) :
    L5 b r v = Sum.inr (Sum.inl v) := rfl

lemma L8 (b r : ℕ) (i : Fin 7) (x : Fin (L0 b i)) :
    L6 b r i x = Sum.inr (Sum.inl ⟨i, x⟩) := rfl

def L9 (b r : ℕ) : Finset (L2 b r) :=
  univ.map (L4 b r)

def L10 (b r : ℕ) : Finset (L2 b r) :=
  univ.map (L5 b r)

def L11 (b r : ℕ) (i : Fin 7) : Finset (L2 b r) :=
  univ.map (L6 b r i)

lemma L12 {b r : ℕ} (v : L1 b) (i : Fin 7) :
    L5 b r v ∈ L11 b r i ↔ v.1 = i := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨w, _, hw⟩ := mem_map.1 h
    exact congrArg Sigma.fst ((L5 b r).injective hw : (⟨i, w⟩ : L1 b) = v).symm
  · rintro rfl
    exact mem_map.2 ⟨v.2, mem_univ _, rfl⟩

lemma L13 (b r : ℕ) (i : Fin 7) :
    Disjoint (L9 b r) (L11 b r i) := by
  refine disjoint_left.2 fun v hv hw => ?_
  obtain ⟨a, _, rfl⟩ := mem_map.1 hv
  obtain ⟨x, _, hx⟩ := mem_map.1 hw
  cases hx

lemma L14 (b : ℕ) : (∑ i : Fin 7, L0 b i) = 6838 * b := by
  norm_num [Fin.sum_univ_succ, L0, Fin.ext_iff]
  omega

lemma L15 (b r : ℕ) : Fintype.card (L2 b r) = 10000 * b + r := by
  simp only [L2, L1, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, L14]
  omega

lemma L16 (b r : ℕ) (a : Fin (3162 * b)) :
    (L3 b r).degree (Sum.inl a) = 6838 * b := by
  have h : (L3 b r).neighborFinset (Sum.inl a) = L10 b r := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    rcases x with x | (x | x) <;> simp [L3, L10, L7]
  simp [SimpleGraph.degree, h, L10, L1, Fintype.card_sigma, L14]

lemma L17 (b r : ℕ) (v : L1 b) :
    (L3 b r).degree (L5 b r v) = 3162 * b + (L0 b v.1 - 1) := by
  let L := L11 b r v.1
  have hv : L5 b r v ∈ L := (L12 v v.1).2 rfl
  have h : (L3 b r).neighborFinset (L5 b r v) =
      L9 b r ∪ L.erase (L5 b r v) := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    rcases x with x | (x | x)
    · change True ↔ (Sum.inl x : L2 b r) ∈ L9 b r ∪ L.erase _
      exact ⟨fun _ => Finset.mem_union_left _ (Finset.mem_map.2 ⟨x, Finset.mem_univ _, rfl⟩),
        fun _ => trivial⟩
    · change (v.1 = x.1 ∧ v ≠ x) ↔ L5 b r x ∈ L9 b r ∪ L.erase _
      have hcenter : L5 b r x ∉ L9 b r := by
        simp [L9, L4, L5, Finset.mem_map]
      have hne : L5 b r x ≠ L5 b r v ↔ x ≠ v :=
        (L5 b r).injective.ne_iff
      simp only [Finset.mem_union, hcenter, false_or, Finset.mem_erase, hne, L, L12]
      exact ⟨fun ⟨hs, hd⟩ => ⟨hd.symm, hs.symm⟩, fun ⟨hd, hs⟩ => ⟨hs.symm, hd.symm⟩⟩
    · change False ↔ (Sum.inr (Sum.inr x) : L2 b r) ∈ L9 b r ∪ L.erase _
      simp [L9, L4, L, L11, Finset.mem_map, L8]
  have h0 : Disjoint (L9 b r) (L.erase (L5 b r v)) :=
    (L13 b r v.1).mono_right (Finset.erase_subset _ _)
  rw [SimpleGraph.degree, h, Finset.card_union_of_disjoint h0, Finset.card_erase_of_mem hv]
  simp [L9, L, L11]

lemma L18 (b r : ℕ) (v : Fin r) :
    (L3 b r).degree (Sum.inr (Sum.inr v)) = 0 := by
  rw [← card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
  rintro (x | (x | x)) h <;> exact False.elim ((mem_neighborFinset _ _ _).1 h)

lemma L19 (b r : ℕ) (hb : 1 ≤ b) :
    2 * ((L3 b r).edgeSet.ncard : ℝ) =
      50024692 * (b : ℝ) ^ 2 - 6838 * (b : ℝ) := by
  have h := (L3 b r).sum_degrees_eq_twice_card_edges
  simp only [L2, Fintype.sum_sum_type] at h
  have h1 (v : L1 b) :
      (L3 b r).degree (Sum.inr (Sum.inl v)) = 3162 * b + (L0 b v.1 - 1) :=
    L17 b r v
  simp only [L16, h1, L18, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_zero, add_zero] at h
  change 3162 * b * (6838 * b) +
    (∑ v : Σ i : Fin 7, Fin (L0 b i), (3162 * b + (L0 b v.1 - 1))) =
    2 * ((L3 b r).edgeFinset.card) at h
  simp only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  norm_num [Fin.sum_univ_succ, L0] at h
  have h2 : 1 ≤ 1026 * b := by omega
  have h3 : 1 ≤ 682 * b := by omega
  have hr := congrArg (fun x : ℕ => (x : ℝ)) h
  push_cast [Nat.cast_sub h2, Nat.cast_sub h3] at hr
  change _ = 2 * ((L3 b r).edgeFinset.card : ℝ) at hr
  rw [Set.ncard_eq_toFinset_card']
  change 2 * ((L3 b r).edgeFinset.card : ℝ) = _
  linarith only [hr]

def L20 (b r : ℕ) (i : Fin 7) : Finset (L2 b r) :=
  L9 b r ∪ L11 b r i

lemma L21 {b r : ℕ} {i : Fin 7} {v : L1 b} (hv : v.1 = i)
    {y : L2 b r} (hy : (L3 b r).Adj y (L5 b r v)) :
    y ∈ L20 b r i := by
  rcases y with y | (y | y)
  · exact Finset.mem_union_left _ (Finset.mem_map.2 ⟨y, Finset.mem_univ _, rfl⟩)
  · have hy' : y.1 = v.1 := hy.1
    exact Finset.mem_union_right _ ((L12 y i).2 (hy'.trans hv))
  · exact False.elim hy

lemma L22 {b r : ℕ} {T Y : Finset (L2 b r)}
    (hT : (L3 b r).IsNClique 3 T) (hY : Erdos1034.JoinedToTwo (L3 b r) T Y) :
    Y.card ≤ 4188 * b := by
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 (by rw [hT.card_eq]; decide)
  have h4 := hT.isClique hu hv huv
  have h5 : ∃ t : L1 b, L5 b r t ∈ T := by
    rcases u with u | (u | u) <;> rcases v with v | (v | v) <;>
      first | exact ⟨u, hu⟩ | exact ⟨v, hv⟩ | exact False.elim h4
  obtain ⟨t, ht⟩ := h5
  let i := t.1
  have h6 : T ⊆ L20 b r i := by
    intro x hx
    by_cases he : x = L5 b r t
    · subst x
      exact Finset.mem_union_right _ ((L12 t i).2 rfl)
    · exact L21 rfl (hT.isClique hx ht he)
  have h7 : Y ⊆ L20 b r i := by
    intro y hy
    by_contra hnot
    obtain ⟨x, hx, z, hz, hxz, hyx, hyz⟩ := hY y hy
    have hcenter {w : L2 b r} (hw : w ∈ T) (hyw : (L3 b r).Adj y w) :
        ∃ a : Fin (3162 * b), w = Sum.inl a := by
      rcases w with w | (w | w)
      · exact ⟨w, rfl⟩
      · have hwr := Finset.mem_union.1 (h6 hw)
        have hnc : L5 b r w ∉ L9 b r := by
          simp [L9, L4, L5, Finset.mem_map]
        have hwi : w.1 = i := (L12 w i).1 (hwr.resolve_left hnc)
        exact False.elim (hnot (L21 hwi hyw))
      · rcases y with y | (y | y) <;> exact False.elim hyw
    obtain ⟨a, rfl⟩ := hcenter hx hyx
    obtain ⟨c, rfl⟩ := hcenter hz hyz
    exact hT.isClique hx hz hxz
  calc
    Y.card ≤ (L20 b r i).card := Finset.card_le_card h7
    _ ≤ (L9 b r).card + (L11 b r i).card := Finset.card_union_le _ _
    _ = 3162 * b + L0 b i := by simp [L9, L11]
    _ ≤ 4188 * b := by unfold L0; split <;> omega

lemma L23 (n b r : ℕ) (hb : 5000 ≤ b) (hn : n < 10000 * (b + 1)) :
    (n : ℝ) ^ 2 / 4 < ((L3 b r).edgeSet.ncard : ℝ) := by
  have h := L19 b r (by omega)
  have hbR : (5000 : ℝ) ≤ b := by exact_mod_cast hb
  have h8 : (0 : ℝ) < b := by linarith
  have hnR : (n : ℝ) < 10000 * ((b : ℝ) + 1) := by exact_mod_cast hn
  have h9 : (0 : ℝ) < 10000 * ((b : ℝ) + 1) + (n : ℝ) := by positivity
  have hsq := mul_pos (sub_pos.mpr hnR) h9
  have h10 : (10000 : ℝ) < 24692 * (b : ℝ) - 100006838 := by linarith
  have hp := mul_pos (sub_pos.mpr h10) h8
  nlinarith only [h, hsq, hp, hbR]

end N0

open N0 in
theorem OMA.solution : type_of% @Erdos1034.erdos_1034.variants.upper_bound := by
  intro ε hε
  filter_upwards [Filter.eventually_ge_atTop (50000000 : ℕ)] with n hn
  let b := n / 10000
  let r := n - 10000 * b
  have hb : 5000 ≤ b := by dsimp [b]; omega
  have hl : 10000 * b ≤ n := Nat.mul_div_le _ _
  have hu : n < 10000 * (b + 1) := Nat.lt_mul_div_succ _ (by decide)
  have hc : Fintype.card (L2 b r) = n := by rw [L15]; dsimp [r]; omega
  let e := Fintype.equivFinOfCardEq hc
  let G := (L3 b r).comap e.symm
  let I : G ≃g L3 b r := SimpleGraph.Iso.comap e.symm (L3 b r)
  classical
  refine ⟨G, ?_, ?_⟩
  · have he : G.edgeSet.ncard = (L3 b r).edgeSet.ncard := by
      rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
      exact I.card_edgeFinset_eq
    rw [he]
    exact L23 n b r hb hu
  · intro T hT Y hY
    have ht : (L3 b r).IsNClique 3 (T.map e.symm.toEmbedding) := by
      refine ⟨?_, (Finset.card_map _).trans hT.card_eq⟩
      intro x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hy
      exact hT.isClique hu hv (fun huv => hxy (congrArg e.symm huv))
    have hy : Erdos1034.JoinedToTwo (L3 b r) (T.map e.symm.toEmbedding)
        (Y.map e.symm.toEmbedding) := by
      intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hy
      obtain ⟨u, hu, w, hw, huw, hvu, hvw⟩ := hY v hv
      exact ⟨e.symm u, Finset.mem_map.2 ⟨u, hu, rfl⟩,
        e.symm w, Finset.mem_map.2 ⟨w, hw, rfl⟩,
        fun h => huw (e.symm.injective h), hvu, hvw⟩
    have hhR : (Y.card : ℝ) ≤ 4188 * (b : ℝ) := by
      exact_mod_cast (card_map _).symm.trans_le (L22 ht hy)
    have hlR : (10000 : ℝ) * (b : ℝ) ≤ n := by exact_mod_cast hl
    have hs : Real.sqrt (5 / 2) ≤ (15812 : ℝ) / 10000 := by
      rw [Real.sqrt_le_iff]
      norm_num
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - Real.sqrt (5 / 2) + ε - 4188 / 10000)
      (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
