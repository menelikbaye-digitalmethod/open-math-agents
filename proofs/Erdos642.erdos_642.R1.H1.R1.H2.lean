import OMAReductions.R_Erdos642_erdos_642_R1_H1_R1

/-! Transfer from four-uniform incidence systems to arbitrary admissible graphs. -/

namespace OMA642Transfer

open Finset SimpleGraph
open scoped BigOperators Classical

-- The chord injection is the one used in the merged regular-expander reduction
-- Erdos642.erdos_642.variants.upper_bound_n_log_pow_eight.R1.
private theorem thin_of_hom {V W : Type*} [Finite W] {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H →g G) (hf : Function.Injective f)
    (hG : Erdos642.CyclesHaveMoreVerticesThanChords G) :
    Erdos642.CyclesHaveMoreVerticesThanChords H := by
  intro v c hc
  have hmap : Set.MapsTo (Sym2.map f) {e | c.IsChord e} {e | (c.map f).IsChord e} := by
    intro e
    refine Sym2.inductionOn e ?_
    intro a b he
    obtain ⟨hab, hn, ha, hb⟩ := Walk.isChord_sym2Mk.mp he
    change (c.map f).IsChord (Sym2.map f s(a, b))
    rw [Sym2.map_mk, Walk.isChord_sym2Mk]
    refine ⟨f.map_adj hab, ?_, ?_, ?_⟩
    · rw [Walk.edges_map]
      intro hedges
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hedges
      have heq' : e' = s(a, b) := Sym2.map.injective hf (heq.trans (Sym2.map_mk f a b).symm)
      exact hn (heq' ▸ he')
    · rw [Walk.support_map]
      exact List.mem_map.mpr ⟨a, ha, rfl⟩
    · rw [Walk.support_map]
      exact List.mem_map.mpr ⟨b, hb, rfl⟩
  have hcard := Set.ncard_le_ncard_of_injOn _ hmap (Sym2.map.injective hf).injOn (Set.toFinite _)
  have hlt := hG (f v) (c.map f) (hc.map hf)
  rw [Walk.length_map] at hlt
  exact hcard.trans_lt hlt

private abbrev K := completeBipartiteGraph (Fin 4) (Fin 4)
private abbrev l (i : Fin 4) : Fin 4 ⊕ Fin 4 := Sum.inl i
private abbrev r (i : Fin 4) : Fin 4 ⊕ Fin 4 := Sum.inr i

-- The alternating Hamilton cycle in K₄,₄ leaves eight chords.
private theorem not_thin_K : ¬ Erdos642.CyclesHaveMoreVerticesThanChords K := by
  let p : K.Walk (r 0) (l 0) :=
    .cons (v := l 1) (by simp [K]) <|
    .cons (v := r 1) (by simp [K]) <|
    .cons (v := l 2) (by simp [K]) <|
    .cons (v := r 2) (by simp [K]) <|
    .cons (v := l 3) (by simp [K]) <|
    .cons (v := r 3) (by simp [K]) <|
    .cons (by simp [K]) .nil
  let c : K.Walk (l 0) (l 0) := .cons (by simp [K]) p
  have hc : c.IsCycle := by
    apply (Walk.cons_isCycle_iff p _).2
    refine ⟨Walk.IsPath.mk' ?_, ?_⟩ <;> dsimp [p] <;> decide
  have hlen : c.length = 8 := rfl
  let es : List (Sym2 (Fin 4 ⊕ Fin 4)) :=
    [s(l 0, r 1), s(l 0, r 2), s(l 1, r 2), s(l 1, r 3),
     s(l 2, r 0), s(l 2, r 3), s(l 3, r 0), s(l 3, r 1)]
  have hes : es.toFinset.card = 8 := by decide
  have hch : (↑es.toFinset : Set _) ⊆ {e | c.IsChord e} := by
    intro e he
    change e ∈ es.toFinset at he
    simp only [List.mem_toFinset, es, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | h | h | h | h | h | h | h <;> subst e <;>
      apply Walk.isChord_sym2Mk.mpr <;>
      refine ⟨by simp [K], by dsimp [c, p]; decide, by simp [c, p], by simp [c, p]⟩
  have hcard := Set.ncard_le_ncard hch (Set.toFinite _)
  rw [Set.ncard_coe_finset, hes] at hcard
  intro h
  exact (Nat.not_lt_of_ge (hlen ▸ hcard)) (h _ c hc)

private theorem no_four_columns {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : Erdos642.CyclesHaveMoreVerticesThanChords G) {R T : Finset V}
    (hR : 4 ≤ R.card) (hT : T.card = 4)
    (hAdj : ∀ x ∈ R, ∀ y ∈ T, G.Adj x y) : False := by
  classical
  obtain ⟨R', hsub, hcard⟩ := Finset.exists_subset_card_eq hR
  have hcont : K ⊑ G := by
    apply SimpleGraph.completeBipartiteGraph_isContained_iff.mpr
    exact ⟨R', T, by simpa using hcard, by simpa using hT,
      fun x hx y hy => hAdj x (hsub hx) y hy⟩
  obtain ⟨f⟩ := hcont
  exact not_thin_K (thin_of_hom f.toHom f.injective hG)

-- Maximizing edges minus a linear vertex cost is the peeling argument from
-- the merged proof Erdos642.erdos_642.variants.upper_bound_n_pow_three_halves.
private theorem exists_dense_support {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (h : k * Fintype.card V < G.edgeFinset.card) :
    ∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S, k ≤ (S.filter (G.Adj v)).card := by
  classical
  let eS (S : Finset V) := (G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)).card
  let obj (S : Finset V) : ℤ := eS S - (k : ℤ) * S.card
  obtain ⟨S, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset V)) obj
    ⟨∅, Finset.mem_univ _⟩
  have hp : 0 < obj univ := by
    simpa [obj, eS, sub_pos] using (show (k : ℤ) * Fintype.card V < G.edgeFinset.card by exact_mod_cast h)
  have hS : 0 < obj S := hp.trans_le (hmax _ (Finset.mem_univ _))
  have hempty : eS ∅ = 0 := by
    apply Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
    intro e _
    induction e using Sym2.ind with
    | _ a b =>
      intro he
      exact Finset.notMem_empty a (he a (Sym2.mem_mk_left a b))
  refine ⟨S, ?_, ?_⟩
  · by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn] at hS
    simp [obj, hempty] at hS
  · intro v hv
    have hsplit : eS S ≤ eS (S.erase v) + (S.filter (G.Adj v)).card := by
      have hsub : G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S) ⊆
          G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S.erase v) ∪
            (S.filter (G.Adj v)).image (fun w => s(v, w)) := by
        intro e he
        obtain ⟨heE, hall⟩ := Finset.mem_filter.mp he
        by_cases hve : v ∈ e
        · apply Finset.mem_union_right
          obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
          exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr
            ⟨hall w (Sym2.mem_mk_right v w), G.mem_edgeFinset.mp heE⟩, rfl⟩
        · apply Finset.mem_union_left
          refine Finset.mem_filter.mpr ⟨heE, fun u hu => Finset.mem_erase.mpr ⟨?_, hall u hu⟩⟩
          exact fun heq => hve (heq ▸ hu)
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_image_le _))
    have hm := hmax (S.erase v) (Finset.mem_univ _)
    have hc := Finset.card_erase_add_one hv
    have hc' : ((S.erase v).card : ℤ) + 1 = S.card := by exact_mod_cast hc
    have hs : (eS S : ℤ) ≤ eS (S.erase v) + (S.filter (G.Adj v)).card := by exact_mod_cast hsplit
    have hk : (k : ℤ) ≤ (S.filter (G.Adj v)).card := by
      dsimp [obj] at hm
      rw [← hc', mul_add, mul_one] at hm
      linarith
    exact_mod_cast hk

-- Isolating one coordinate in a uniform random function.
private theorem expect_coordinate_mul {α β : Type*} [Fintype α] [Fintype β]
    (i : α) (f : β → ℝ) (g : ({j // j ≠ i} → β) → ℝ) :
    (𝔼 c : α → β, f (c i) * g (fun j => c j)) =
      (𝔼 b : β, f b) * (𝔼 d, g d) := by
  classical
  rw [Finset.expect_mul_expect]
  have he := Fintype.expect_equiv (Equiv.funSplitAt i β)
    (fun c => f (c i) * g (fun j => c j)) (fun p => f p.1 * g p.2) (fun _ => rfl)
  rw [← Finset.univ_product_univ, Finset.expect_product] at he
  exact he

private theorem expect_coordinate {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (i : α) (f : β → ℝ) :
    (𝔼 c : α → β, f (c i)) = (𝔼 b : β, f b) := by
  classical
  simpa only [mul_one, Fintype.expect_const] using
    (expect_coordinate_mul i f (fun _ => 1))

private theorem expect_color {q : ℕ} (z : Fin q) :
    (𝔼 b : Fin q, (if b = z then 1 else 0 : ℝ)) = (q : ℝ)⁻¹ := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  simp [one_div]

-- Among 8q coordinates the number colored z has mean 8 and variance at most 8.
private theorem expect_four {V : Type} [Fintype V] {q : ℕ} (z : Fin q)
    (A : Finset V) (hA : A.card = 8 * q) :
    (17 / 25 : ℝ) ≤ 𝔼 c : V → Fin q,
      (if 4 ≤ (A.filter (fun x => c x = z)).card then 1 else 0 : ℝ) := by
  classical
  let _ : Nonempty (Fin q) := ⟨z⟩
  let p : ℝ := (q : ℝ)⁻¹
  let W (b : Fin q) : ℝ := if b = z then 1 else 0
  let Z (b : Fin q) : ℝ := W b - p
  have hq : 0 < q := z.isLt.pos
  have hW : (𝔼 b : Fin q, W b) = p := expect_color z
  have hZ : (𝔼 b : Fin q, Z b) = 0 := by
    simp only [Z, Finset.expect_sub_distrib, Fintype.expect_const, hW, sub_self]
  have hZsq : (𝔼 b : Fin q, Z b ^ 2) ≤ p := by
    have hsq (b) : Z b ^ 2 = W b - 2 * p * W b + p ^ 2 := by
      by_cases h : b = z
      · simp [Z, W, h]
        ring
      · simp [Z, W, h]
    simp_rw [hsq, Finset.expect_add_distrib, Finset.expect_sub_distrib,
      ← Finset.mul_expect, Fintype.expect_const, hW]
    nlinarith [sq_nonneg p]
  have hpair (i j : V) :
      (𝔼 c : V → Fin q, Z (c i) * Z (c j)) ≤ if i = j then p else 0 := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl]
      calc
        (𝔼 c : V → Fin q, Z (c i) * Z (c i)) = (𝔼 b : Fin q, Z b * Z b) :=
          expect_coordinate i (fun b => Z b * Z b)
        _ ≤ p := by simpa only [pow_two] using hZsq
    · rw [if_neg h]
      have he := expect_coordinate_mul i Z (fun d => Z (d ⟨j, Ne.symm h⟩))
      rw [hZ, zero_mul] at he
      exact le_of_eq he
  have hAp : (A.card : ℝ) * p = 8 := by
    dsimp [p]
    rw [hA, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hX (c : V → Fin q) :
      (∑ i ∈ A, Z (c i)) = ((A.filter (fun x => c x = z)).card : ℝ) - 8 := by
    simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hAp]
    rw [show (∑ i ∈ A, W (c i)) = ((A.filter (fun x => c x = z)).card : ℝ) by
      exact Finset.sum_boole _ _]
  have hvar : (𝔼 c : V → Fin q, (∑ i ∈ A, Z (c i)) ^ 2) ≤ 8 := calc
    _ = ∑ i ∈ A, ∑ j ∈ A, 𝔼 c : V → Fin q, Z (c i) * Z (c j) := by
      simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum, Finset.expect_sum_comm]
    _ ≤ ∑ i ∈ A, ∑ j ∈ A, if i = j then p else 0 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ = 8 := by simp [hAp]
  have hpoint (c : V → Fin q) :
      1 - (∑ i ∈ A, Z (c i)) ^ 2 / 25 ≤
        (if 4 ≤ (A.filter (fun x => c x = z)).card then 1 else 0 : ℝ) := by
    rw [hX]
    split_ifs with h
    · nlinarith [sq_nonneg (((A.filter (fun x => c x = z)).card : ℝ) - 8)]
    · have hnat : (A.filter (fun x => c x = z)).card ≤ 3 := by omega
      have hr : ((A.filter (fun x => c x = z)).card : ℝ) ≤ 3 := by exact_mod_cast hnat
      nlinarith [sq_nonneg (((A.filter (fun x => c x = z)).card : ℝ) - 3)]
  have h := Finset.expect_le_expect (s := (Finset.univ : Finset (V → Fin q)))
    (fun c _ => hpoint c)
  rw [Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.expect_div] at h
  linarith

private theorem extract_incidence {V : Type} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) (hS : S.Nonempty) (D : ℕ)
    (hdeg : ∀ v ∈ S, 16 * (D + 1) ≤ (S.filter (G.Adj v)).card) :
    ∃ (R T : Finset V) (F : V → Finset V),
      Disjoint R T ∧ (∀ x ∈ R, F x ⊆ T ∧ (F x).card = 4 ∧ ∀ y ∈ F x, G.Adj x y) ∧
      D * T.card < R.card := by
  classical
  let q := 2 * (D + 1)
  let z : Fin q := ⟨0, by dsimp [q]; omega⟩
  let _ : Nonempty (Fin q) := ⟨z⟩
  let T (c : V → Fin q) := S.filter (fun x => c x = z)
  let B (c : V → Fin q) := S.filter (fun x => 4 ≤ ((T c).filter (G.Adj x)).card)
  have hB (v : V) (hv : v ∈ S) :
      (17 / 25 : ℝ) ≤ 𝔼 c : V → Fin q,
        (if 4 ≤ ((T c).filter (G.Adj v)).card then 1 else 0 : ℝ) := by
    have h : 8 * q ≤ (S.filter (G.Adj v)).card := by simpa [q, ← Nat.mul_assoc] using hdeg v hv
    obtain ⟨A, hsub, hA⟩ := Finset.exists_subset_card_eq h
    refine (expect_four z A hA).trans (Finset.expect_le_expect fun c _ => ?_)
    have hf : A.filter (fun x => c x = z) ⊆ (T c).filter (G.Adj v) := by
      intro x hx
      obtain ⟨hAx, hcx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hSx, hGx⟩ := Finset.mem_filter.mp (hsub hAx)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hSx, hcx⟩, hGx⟩
    have hc := Finset.card_le_card hf
    by_cases hA' : 4 ≤ (A.filter (fun x => c x = z)).card
    · have hT' := hA'.trans hc
      simp [hA', hT']
    · simp only [if_neg hA']
      split_ifs <;> norm_num
  have hBavg : (17 / 25 : ℝ) * S.card ≤ 𝔼 c : V → Fin q, ((B c).card : ℝ) := calc
    _ = ∑ v ∈ S, (17 / 25 : ℝ) := by simp [mul_comm]
    _ ≤ ∑ v ∈ S, 𝔼 c : V → Fin q,
        (if 4 ≤ ((T c).filter (G.Adj v)).card then 1 else 0 : ℝ) :=
      Finset.sum_le_sum hB
    _ = _ := by rw [← Finset.expect_sum_comm]; simp only [Finset.sum_boole, B]
  have hTavg : (𝔼 c : V → Fin q, ((T c).card : ℝ)) = (S.card : ℝ) * (q : ℝ)⁻¹ := calc
    _ = ∑ v ∈ S, 𝔼 c : V → Fin q, (if c v = z then 1 else 0 : ℝ) := by
      rw [← Finset.expect_sum_comm]; simp only [Finset.sum_boole, T]
    _ = _ := by
      simp_rw [expect_coordinate _ (fun b : Fin q => if b = z then (1 : ℝ) else 0),
        expect_color, Finset.sum_const, nsmul_eq_mul]
  have hex : ∃ c, (D + 1) * (T c).card < (B c).card := by
    by_contra! hbad
    have hb := Finset.expect_le_expect (s := (Finset.univ : Finset (V → Fin q)))
      (f := fun c => ((B c).card : ℝ)) (g := fun c => ((D : ℝ) + 1) * (T c).card)
      (fun c _ => by exact_mod_cast hbad c)
    rw [← Finset.mul_expect, hTavg] at hb
    have heq : ((D : ℝ) + 1) * ((S.card : ℝ) * (q : ℝ)⁻¹) = (S.card : ℝ) / 2 := by
      have hq : (q : ℝ) = 2 * ((D : ℝ) + 1) := by norm_num [q]
      rw [hq]
      field_simp
    rw [heq] at hb
    have hs : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    linarith
  obtain ⟨c, hc⟩ := hex
  let R := B c \ T c
  have hR : (B c).card ≤ R.card + (T c).card := by
    have hsub : B c ⊆ R ∪ T c := by
      intro x hx
      by_cases h : x ∈ T c
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hfour (x : V) (hx : x ∈ R) :
      ∃ F : Finset V, F ⊆ (T c).filter (G.Adj x) ∧ F.card = 4 :=
    Finset.exists_subset_card_eq (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
  let F (x : V) := if hx : x ∈ R then Classical.choose (hfour x hx) else ∅
  refine ⟨R, T c, F, ?_, ?_, ?_⟩
  · exact Finset.disjoint_left.mpr fun x hx hz => (Finset.mem_sdiff.mp hx).2 hz
  · intro x hx
    simp only [F, dif_pos hx]
    obtain ⟨hsub, hcard⟩ := Classical.choose_spec (hfour x hx)
    exact ⟨hsub.trans (Finset.filter_subset _ _), hcard,
      fun y hy => (Finset.mem_filter.mp (hsub hy)).2⟩
  · rw [Nat.add_mul, one_mul] at hc
    omega

private theorem sparse_cover_bound {D a b t s k u v w : ℕ}
    (hD : 3 ≤ D) (hta : a < t) (htb : b < t) (ht : 4 ≤ t)
    (hab : a + b = t + s) (hk : s + k ≤ 3) (hw : w ≤ u + v + k)
    (hu : u ≤ D * (a - 3)) (hv : v ≤ D * (b - 3)) :
    w ≤ D * (t - 3) := by
  have hm (j : ℕ) : j ≤ D * j := by
    simpa only [one_mul] using Nat.mul_le_mul_right j (show 1 ≤ D by omega)
  have hh : D ≤ D * (t - 3) := by
    simpa only [mul_one] using Nat.mul_le_mul_left D (show 1 ≤ t - 3 by omega)
  suffices D * (a - 3) + D * (b - 3) + k ≤ D * (t - 3) by omega
  by_cases ha : 4 ≤ a <;> by_cases hb : 4 ≤ b
  · have h : a - 3 + (b - 3) + k ≤ t - 3 := by omega
    have h' := Nat.mul_le_mul_left D h
    simp only [Nat.mul_add] at h'
    have := hm k
    omega
  · have h : a - 3 + 1 ≤ t - 3 := by omega
    have h' := Nat.mul_le_mul_left D h
    simp only [Nat.mul_add, mul_one] at h'
    have : b - 3 = 0 := by omega
    rw [this, mul_zero]
    omega
  · have h : b - 3 + 1 ≤ t - 3 := by omega
    have h' := Nat.mul_le_mul_left D h
    simp only [Nat.mul_add, mul_one] at h'
    have : a - 3 = 0 := by omega
    rw [this, mul_zero]
    omega
  · have ha' : a - 3 = 0 := by omega
    have hb' : b - 3 = 0 := by omega
    rw [ha', hb', mul_zero]
    omega

-- Choose a least column set with a strict surplus after the three-column offset.
private theorem refine_incidence {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : Erdos642.CyclesHaveMoreVerticesThanChords G) {R T : Finset V} (F : V → Finset V)
    (hRT : Disjoint R T)
    (hF : ∀ x ∈ R, F x ⊆ T ∧ (F x).card = 4 ∧ ∀ y ∈ F x, G.Adj x y)
    {N d C D : ℕ} (hD : 3 ≤ D) (hN : N ≤ D) (hd : d ≤ D) (hC : 4 * C ≤ D)
    (hlarge : D * T.card < R.card) :
    ∃ R' T' : Finset V,
      Disjoint R' T' ∧ (∀ x ∈ R', F x ⊆ T' ∧ (F x).card = 4) ∧
      Erdos642.CyclesHaveMoreVerticesThanChords
        (SimpleGraph.fromRel (fun x y => x ∈ R' ∧ y ∈ F x)) ∧
      N ≤ R'.card + T'.card ∧ (∀ y ∈ T', d < (R'.filter (fun x => y ∈ F x)).card) ∧
      (∀ A B : Finset V, A ⊂ T' → B ⊂ T' → A ∪ B = T' →
        4 ≤ (A ∩ B).card + (R'.filter (fun x => ¬ F x ⊆ A ∧ ¬ F x ⊆ B)).card) ∧
      C * T'.card < R'.card := by
  classical
  let rows (A : Finset V) := R.filter (fun x => F x ⊆ A)
  have rows_sub (A : Finset V) : rows A ⊆ R := Finset.filter_subset _ _
  have small_rows (A : Finset V) (hA : A.card < 4) : rows A = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro x hx hsub
    have hh := Finset.card_le_card hsub
    rw [(hF x hx).2.1] at hh
    omega
  let candidates := T.powerset.filter (fun A => 4 ≤ A.card ∧ D * (A.card - 3) < (rows A).card)
  have hTm : T ∈ candidates := by
    have hrows : rows T = R := Finset.filter_eq_self.mpr (fun x hx => (hF x hx).1)
    have hT : 4 ≤ T.card := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < R.card by omega)
      simpa [(hF x hx).2.1] using Finset.card_le_card (hF x hx).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hT, by
      simpa only [hrows] using
        (Nat.mul_le_mul_left D (Nat.sub_le T.card 3)).trans_lt hlarge⟩
  obtain ⟨U, hU, hmin⟩ := Finset.exists_min_image candidates Finset.card ⟨T, hTm⟩
  obtain ⟨hUT : U ⊆ T, ht, hSur⟩ : U ⊆ T ∧ 4 ≤ U.card ∧ D * (U.card - 3) < (rows U).card := by
    simpa only [candidates, Finset.mem_filter, Finset.mem_powerset] using hU
  have proper_bound (A : Finset V) (hA : A ⊂ U) : (rows A).card ≤ D * (A.card - 3) := by
    by_cases hca : 4 ≤ A.card
    · by_contra! hl
      have hh := hmin A (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (hA.le.trans hUT), hca, hl⟩)
      exact (Nat.not_le_of_lt (Finset.card_lt_card hA)) hh
    · rw [small_rows A (by omega), Finset.card_empty]
      exact Nat.zero_le _
  have hrow4 : 4 ≤ (rows U).card := by
    have hh := Nat.mul_le_mul_left D (show 1 ≤ U.card - 3 by omega)
    rw [mul_one] at hh
    omega
  have hgt : 4 < U.card := by
    by_contra! hle
    refine no_four_columns (T := U) hG hrow4 (by omega) ?_
    intro x hx y hy
    have hxR : x ∈ R := rows_sub U hx
    have hs : F x ⊆ U := (Finset.mem_filter.mp hx).2
    have heq := Finset.eq_of_subset_of_card_le hs (by rw [(hF x hxR).2.1]; exact hle)
    exact (hF x hxR).2.2 y (heq ▸ hy)
  have hdis : Disjoint (rows U) U := hRT.mono (rows_sub U) hUT
  refine ⟨rows U, U, hdis, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨(Finset.mem_filter.mp hx).2, (hF x (rows_sub U hx)).2.1⟩
  · apply thin_of_hom (f := ⟨id, ?_⟩) Function.injective_id hG
    intro x y hxy
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp hxy).2 with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact (hF x (rows_sub U hx)).2.2 y hy
    · exact ((hF y (rows_sub U hy)).2.2 x hx).symm
  · have hh := Nat.mul_le_mul_left D (show 1 ≤ U.card - 3 by omega)
    rw [mul_one] at hh
    omega
  · intro y hy
    let B := U.erase y
    have hB : B ⊂ U := Finset.erase_ssubset hy
    have hcard : B.card + 1 = U.card := Finset.card_erase_add_one hy
    have hpartition : (rows U).card ≤ (rows B).card + ((rows U).filter (fun x => y ∈ F x)).card := by
      have hsubset : rows U ⊆ rows B ∪ (rows U).filter (fun x => y ∈ F x) := by
        intro x hx
        by_cases hyx : y ∈ F x
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hyx⟩)
        · apply Finset.mem_union_left
          exact Finset.mem_filter.mpr ⟨rows_sub U hx, fun z hz =>
            Finset.mem_erase.mpr ⟨fun hz' => hyx (hz' ▸ hz),
              (Finset.mem_filter.mp hx).2 hz⟩⟩
      exact (Finset.card_le_card hsubset).trans (Finset.card_union_le _ _)
    have hbound := proper_bound B hB
    have heq : U.card - 3 = (B.card - 3) + 1 := by omega
    rw [heq, Nat.mul_add, mul_one] at hSur
    omega
  · intro A B hA hB hab
    by_contra! hK
    let X := (rows U).filter (fun x => ¬ F x ⊆ A ∧ ¬ F x ⊆ B)
    change (A ∩ B).card + X.card < 4 at hK
    have hpartition : (rows U).card ≤ (rows A).card + (rows B).card + X.card := by
      have hsubset : rows U ⊆ (rows A ∪ rows B) ∪ X := by
        intro x hx
        by_cases hxA : F x ⊆ A
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨rows_sub U hx, hxA⟩))
        · by_cases hxB : F x ⊆ B
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨rows_sub U hx, hxB⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hxA, hxB⟩)
      exact (Finset.card_le_card hsubset).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hcards := Finset.card_union_add_card_inter A B
    rw [hab] at hcards
    exact (Nat.not_le_of_lt hSur) (sparse_cover_bound hD (Finset.card_lt_card hA)
      (Finset.card_lt_card hB) ht hcards.symm (show (A ∩ B).card + X.card ≤ 3 by omega)
      hpartition (proper_bound A hA) (proper_bound B hB))
  · have hmul := Nat.mul_le_mul_right (U.card - 3) hC
    have huc : U.card ≤ 4 * (U.card - 3) := by omega
    have hct := Nat.mul_le_mul_left C huc
    calc
      C * U.card ≤ C * (4 * (U.card - 3)) := hct
      _ = (4 * C) * (U.card - 3) := by ac_rfl
      _ ≤ D * (U.card - 3) := hmul
      _ < (rows U).card := hSur

end OMA642Transfer

theorem OMA.solution : OMA.R_Erdos642_erdos_642_R1_H1_R1.H2 := by
  classical
  intro N d C hInc n G hG
  let D := max 3 (max (4 * C) (max N d))
  have hD : 3 ≤ D := le_max_left _ _
  have hD' : max (4 * C) (max N d) ≤ D := le_max_right _ _
  have hC : 4 * C ≤ D := (le_max_left _ _).trans hD'
  have hNd : max N d ≤ D := (le_max_right _ _).trans hD'
  have hN : N ≤ D := (le_max_left _ _).trans hNd
  have hd : d ≤ D := (le_max_right _ _).trans hNd
  by_contra! hDense
  have hEdges : 16 * (D + 1) * Fintype.card (Fin n) < G.edgeFinset.card := by
    rw [Fintype.card_fin, ← Set.ncard_coe_finset, G.coe_edgeFinset]
    exact (Nat.mul_le_mul_right n (Nat.le_add_right _ 3)).trans_lt hDense
  obtain ⟨S, hS, hSdeg⟩ := OMA642Transfer.exists_dense_support G (16 * (D + 1)) hEdges
  obtain ⟨R, T, F, hRT, hF, hLarge⟩ := OMA642Transfer.extract_incidence G S hS D hSdeg
  obtain ⟨R', T', hRT', hF', hG', hN', hd', hsep, hLarge'⟩ :=
    OMA642Transfer.refine_incidence hG F hRT hF hD hN hd hC hLarge
  exact (Nat.not_le_of_lt hLarge') (hInc (Fin n) R' T' F hRT' hF' hG' hN' hd' hsep)
