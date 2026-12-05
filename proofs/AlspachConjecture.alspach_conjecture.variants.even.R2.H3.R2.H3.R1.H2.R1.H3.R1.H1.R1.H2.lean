import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H3_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Circulant

namespace Alspach16H2

open SimpleGraph AlspachConjecture Multiset

abbrev G3 : SimpleGraph (Fin 16) :=
  circulantGraph (G := Fin 16) {d | d.val ∈ Finset.Icc 1 3}

def edgeCode (u v : ℕ) : ℕ :=
  let d := (v + 16 - u) % 16
  if d = 1 ∨ d = 2 ∨ d = 3 then u * 3 + (d - 1)
  else
    let d' := (u + 16 - v) % 16
    if d' = 1 ∨ d' = 2 ∨ d' = 3 then v * 3 + (d' - 1)
    else 48

lemma edgeCode_symm (u v : Fin 16) : edgeCode u.val v.val = edgeCode v.val u.val := by
  have hu := u.isLt
  have hv := v.isLt
  unfold edgeCode
  dsimp only
  split_ifs <;> omega

def sym2Code : Sym2 (Fin 16) → ℕ :=
  Sym2.lift ⟨fun u v => edgeCode u.val v.val, edgeCode_symm⟩

@[simp] lemma sym2Code_mk (u v : Fin 16) : sym2Code s(u, v) = edgeCode u.val v.val := rfl

lemma fin_sub_val (a b : Fin 16) : (a - b).val = (a.val + 16 - b.val) % 16 := by
  have ha := a.isLt
  have hb := b.isLt
  rw [Fin.val_sub]
  omega

lemma adj_iff_edgeCode_lt (u v : Fin 16) : G3.Adj u v ↔ edgeCode u.val v.val < 48 := by
  have hu := u.isLt
  have hv := v.isLt
  simp only [G3, circulantGraph_adj, Set.mem_ofPred_eq, Finset.mem_Icc, fin_sub_val, edgeCode]
  constructor
  · rintro ⟨_, h1 | h2⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
  · intro h
    split_ifs at h with h1 h2
    · refine ⟨?_, Or.inr ?_⟩
      · intro heq; subst heq; omega
      · omega
    · refine ⟨?_, Or.inl ?_⟩
      · intro heq; subst heq; omega
      · omega
    · omega

lemma sym2Code_lt_of_mem_edgeFinset [DecidableRel G3.Adj] (e : Sym2 (Fin 16))
    (he : e ∈ G3.edgeFinset) : sym2Code e < 48 := by
  rw [mem_edgeFinset] at he
  induction e using Sym2.ind with
  | h u v =>
    exact (adj_iff_edgeCode_lt u v).mp he

lemma sym2Code_inj {e₁ e₂ : Sym2 (Fin 16)} (h1 : sym2Code e₁ < 48)
    (heq : sym2Code e₁ = sym2Code e₂) : e₁ = e₂ := by
  induction e₁ using Sym2.ind with
  | h u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | h u₂ v₂ =>
      simp only [sym2Code_mk, edgeCode] at h1 heq
      have hu₁ := u₁.isLt; have hv₁ := v₁.isLt
      have hu₂ := u₂.isLt; have hv₂ := v₂.isLt
      split_ifs at h1 heq <;> first
        | omega
        | (have h : u₁ = u₂ ∧ v₁ = v₂ := ⟨Fin.ext (by omega), Fin.ext (by omega)⟩; rw [h.1, h.2])
        | (have h : u₁ = v₂ ∧ v₁ = u₂ := ⟨Fin.ext (by omega), Fin.ext (by omega)⟩; rw [h.1, h.2, Sym2.eq_swap])

def pathCodes (a : ℕ) : List ℕ → ℕ → List ℕ
  | [], b => [edgeCode a b]
  | c :: rest, b => edgeCode a c :: pathCodes c rest b

def cycleCodes : List ℕ → List ℕ
  | [] => []
  | a :: rest => pathCodes a rest a

def nodupNat : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && nodupNat xs

def checkVerts (L : List ℕ) : Bool :=
  decide (3 ≤ L.length) && L.all (fun v => decide (v < 16)) && nodupNat L

def checkAllCodes (cs : List ℕ) : Bool :=
  (cs.length == 48) && (List.range 48).all (fun k => cs.elem k)

def checkDecomp (Ds : List (List ℕ)) : Bool :=
  Ds.all checkVerts && checkAllCodes (Ds.flatMap cycleCodes)

lemma nodup_of_nodupNat : ∀ L : List ℕ, nodupNat L = true → L.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnot : x ∉ xs := by
      intro hmem
      have he : xs.elem x = true := by simpa using hmem
      exact Bool.false_ne_true (h.1.symm.trans he)
    exact List.nodup_cons.mpr ⟨hnot, nodup_of_nodupNat xs h.2⟩

lemma checkAllCodes_props {cs : List ℕ} (h : checkAllCodes cs = true) :
    cs.Nodup ∧ (∀ x ∈ cs, x < 48) ∧ (∀ k < 48, cs.count k = 1) := by
  simp only [checkAllCodes, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hlen, hcov_raw⟩ := h
  have hcov : ∀ k < 48, k ∈ cs := fun k hk => by simpa using hcov_raw k hk
  have hsub : (List.range 48).toFinset ⊆ cs.toFinset := by
    intro k hk
    rw [List.mem_toFinset] at hk ⊢
    rw [List.mem_range] at hk
    exact hcov k hk
  have hcard_range : (List.range 48).toFinset.card = 48 := by
    rw [List.toFinset_card_of_nodup (List.nodup_range), List.length_range]
  have hle1 : 48 ≤ cs.toFinset.card := hcard_range ▸ Finset.card_le_card hsub
  have hle2 : cs.toFinset.card ≤ 48 := hlen ▸ List.toFinset_card_le cs
  have hcard_eq : cs.toFinset.card = cs.length := by omega
  have hnd : cs.Nodup := by
    rw [← List.dedup_eq_self]
    apply List.Sublist.eq_of_length (List.dedup_sublist cs)
    have hded : cs.dedup.toFinset = cs.toFinset := by ext x; simp
    have h1 : cs.dedup.length = cs.toFinset.card := by
      rw [← List.toFinset_card_of_nodup (List.nodup_dedup cs), hded]
    omega
  have hfin_eq : cs.toFinset = (List.range 48).toFinset :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  refine ⟨hnd, ?_, ?_⟩
  · intro x hx
    have : x ∈ (List.range 48).toFinset := hfin_eq ▸ List.mem_toFinset.mpr hx
    exact List.mem_range.mp (List.mem_toFinset.mp this)
  · intro k hk
    exact List.count_eq_one_of_mem hnd (hcov k hk)

def toWalk (a : Fin 16) : (L : List (Fin 16)) → (b : Fin 16) →
    (∀ c ∈ pathCodes a.val (L.map Fin.val) b.val, c < 48) → G3.Walk a b
  | [], b, h =>
    Walk.cons ((adj_iff_edgeCode_lt a b).mpr (h _ (by simp [pathCodes]))) Walk.nil
  | c :: rest, b, h =>
    Walk.cons ((adj_iff_edgeCode_lt a c).mpr (h _ (by simp [pathCodes])))
      (toWalk c rest b (fun x hx => h x (by simp [pathCodes, hx])))

lemma toWalk_length (a : Fin 16) : ∀ (L : List (Fin 16)) (b : Fin 16)
    (h : ∀ c ∈ pathCodes a.val (L.map Fin.val) b.val, c < 48),
    (toWalk a L b h).length = L.length + 1
  | [], b, h => by simp [toWalk]
  | c :: rest, b, h => by simp [toWalk, toWalk_length c rest b]

lemma toWalk_support (a : Fin 16) : ∀ (L : List (Fin 16)) (b : Fin 16)
    (h : ∀ c ∈ pathCodes a.val (L.map Fin.val) b.val, c < 48),
    (toWalk a L b h).support = a :: (L ++ [b])
  | [], b, h => by simp [toWalk]
  | c :: rest, b, h => by simp [toWalk, toWalk_support c rest b]

lemma toWalk_edges_map (a : Fin 16) : ∀ (L : List (Fin 16)) (b : Fin 16)
    (h : ∀ c ∈ pathCodes a.val (L.map Fin.val) b.val, c < 48),
    (toWalk a L b h).edges.map sym2Code = pathCodes a.val (L.map Fin.val) b.val
  | [], b, h => by simp [toWalk, pathCodes]
  | c :: rest, b, h => by simp [toWalk, pathCodes, toWalk_edges_map c rest b]

lemma toWalk_ne_nil (a : Fin 16) : ∀ (L : List (Fin 16))
    (h : ∀ c ∈ pathCodes a.val (L.map Fin.val) a.val, c < 48),
    toWalk a L a h ≠ Walk.nil
  | [], h => by simp [toWalk]
  | c :: rest, h => by simp [toWalk]

lemma fin_ofNat_val_eq {n : ℕ} (hn : n < 16) : (Fin.ofNat 16 n).val = n := by
  simp [Fin.ofNat, Nat.mod_eq_of_lt hn]

lemma map_fin_ofNat_val : ∀ (L : List ℕ), (∀ v ∈ L, v < 16) →
    (L.map (Fin.ofNat 16)).map Fin.val = L
  | [], _ => rfl
  | x :: xs, h => by
    have hx : x < 16 := h x (by simp)
    have hxs : ∀ v ∈ xs, v < 16 := fun v hv => h v (by simp [hv])
    simp only [List.map_cons, fin_ofNat_val_eq hx, map_fin_ofNat_val xs hxs]

def mkCycle (vs : List ℕ) (hv : checkVerts vs = true)
    (hc : ∀ c ∈ cycleCodes vs, c < 48) (hnd : (cycleCodes vs).Nodup) : Cycle G3 :=
  match vs, hv, hc, hnd with
  | [], hv, _, _ => by simp [checkVerts] at hv
  | a :: rest, hv, hc, hnd =>
    let hall : ∀ v ∈ a :: rest, v < 16 := by
      simp only [checkVerts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
      exact hv.1.2
    let hvnodup : (a :: rest).Nodup := by
      simp only [checkVerts, Bool.and_eq_true] at hv
      exact nodup_of_nodupNat _ hv.2
    let a' : Fin 16 := Fin.ofNat 16 a
    let rest' : List (Fin 16) := rest.map (Fin.ofNat 16)
    let hval_a : a'.val = a := fin_ofNat_val_eq (hall a (by simp))
    let hval_rest : rest'.map Fin.val = rest := map_fin_ofNat_val rest (fun v hv' => hall v (by simp [hv']))
    let hpc : ∀ c ∈ pathCodes a'.val (rest'.map Fin.val) a'.val, c < 48 := by
      rw [hval_a, hval_rest]
      exact hc
    Cycle.mk a' (toWalk a' rest' a' hpc) (by
      rw [Walk.isCycle_def, Walk.isTrail_def]
      refine ⟨?_, toWalk_ne_nil a' rest' hpc, ?_⟩
      · apply List.Nodup.of_map sym2Code
        rw [toWalk_edges_map, hval_a, hval_rest]
        exact hnd
      · rw [toWalk_support]
        simp only [List.tail_cons]
        have hnd' : (a' :: rest').Nodup := by
          apply List.Nodup.of_map Fin.val
          simp only [List.map_cons, hval_a, hval_rest]
          exact hvnodup
        rw [List.nodup_cons] at hnd'
        rw [List.nodup_append]
        refine ⟨hnd'.2, List.nodup_singleton a', ?_⟩
        intro x hx y hy hxy
        simp only [List.mem_singleton] at hy
        subst hy
        subst hxy
        exact hnd'.1 hx)

lemma mkCycle_length (vs : List ℕ) (hv : checkVerts vs = true)
    (hc : ∀ c ∈ cycleCodes vs, c < 48) (hnd : (cycleCodes vs).Nodup) :
    (mkCycle vs hv hc hnd).length = vs.length := by
  cases vs with
  | nil => simp [checkVerts] at hv
  | cons a rest =>
    dsimp [mkCycle, SimpleGraph.Cycle.length]
    rw [toWalk_length]
    simp

lemma mkCycle_edges_map (vs : List ℕ) (hv : checkVerts vs = true)
    (hc : ∀ c ∈ cycleCodes vs, c < 48) (hnd : (cycleCodes vs).Nodup) :
    (mkCycle vs hv hc hnd).edges.map sym2Code = cycleCodes vs := by
  cases vs with
  | nil => simp [checkVerts] at hv
  | cons a rest =>
    dsimp [mkCycle, SimpleGraph.Cycle.edges, cycleCodes]
    rw [toWalk_edges_map]
    have hall : ∀ v ∈ a :: rest, v < 16 := by
      simp only [checkVerts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
      exact hv.1.2
    have ha : a < 16 := hall a (by simp)
    rw [map_fin_ofNat_val rest (fun v hv' => hall v (by simp [hv']))]
    simp [Fin.val_natCast, Nat.mod_eq_of_lt ha]

lemma mem_mkCycle_edges_iff (vs : List ℕ) (hv : checkVerts vs = true)
    (hc : ∀ c ∈ cycleCodes vs, c < 48) (hnd : (cycleCodes vs).Nodup)
    (e : Sym2 (Fin 16)) (he : sym2Code e < 48) :
    e ∈ (mkCycle vs hv hc hnd).edges ↔ sym2Code e ∈ cycleCodes vs := by
  rw [← mkCycle_edges_map vs hv hc hnd, List.mem_map]
  constructor
  · rintro he'; exact ⟨e, he', rfl⟩
  · rintro ⟨e', he', heq⟩
    have := sym2Code_inj he heq.symm
    subst this
    exact he'

def buildCycles : (Ds : List (List ℕ)) →
    (∀ vs ∈ Ds, checkVerts vs = true) →
    (∀ c ∈ Ds.flatMap cycleCodes, c < 48) →
    (Ds.flatMap cycleCodes).Nodup → List (Cycle G3)
  | [], _, _, _ => []
  | vs :: rest, hv, hc, hnd =>
    let hv1 := hv vs (by simp)
    let hv2 := fun u hu => hv u (by simp [hu])
    let hc1 := fun c hc' => hc c (by simp [hc'])
    let hc2 := fun c hc' => hc c (by simp [hc'])
    let hnd1 := (List.nodup_append.mp (by simpa [List.flatMap_cons] using hnd)).1
    let hnd2 := (List.nodup_append.mp (by simpa [List.flatMap_cons] using hnd)).2.1
    mkCycle vs hv1 hc1 hnd1 :: buildCycles rest hv2 hc2 hnd2

lemma buildCycles_lengths : ∀ (Ds : List (List ℕ))
    (hv : ∀ vs ∈ Ds, checkVerts vs = true)
    (hc : ∀ c ∈ Ds.flatMap cycleCodes, c < 48)
    (hnd : (Ds.flatMap cycleCodes).Nodup),
    (buildCycles Ds hv hc hnd).map SimpleGraph.Cycle.length = Ds.map List.length
  | [], _, _, _ => rfl
  | vs :: rest, hv, hc, hnd => by
    simp only [buildCycles, List.map_cons, mkCycle_length]
    congr 1
    exact buildCycles_lengths rest _ _ _

open Classical in
lemma buildCycles_filter_length : ∀ (Ds : List (List ℕ))
    (hv : ∀ vs ∈ Ds, checkVerts vs = true)
    (hc : ∀ c ∈ Ds.flatMap cycleCodes, c < 48)
    (hnd : (Ds.flatMap cycleCodes).Nodup)
    (e : Sym2 (Fin 16)), sym2Code e < 48 →
    ((buildCycles Ds hv hc hnd).filter (fun c => decide (e ∈ c.edges))).length =
      (Ds.flatMap cycleCodes).count (sym2Code e)
  | [], _, _, _, _, _ => rfl
  | vs :: rest, hv, hc, hnd, e, he => by
    simp only [buildCycles, List.filter_cons, List.flatMap_cons, List.count_append]
    have hnd1 : (cycleCodes vs).Nodup := (List.nodup_append.mp (by simpa [List.flatMap_cons] using hnd)).1
    have hiff := mem_mkCycle_edges_iff vs (hv vs (by simp))
      (fun c hc' => hc c (by simp [hc'])) hnd1 e he
    have ih := buildCycles_filter_length rest (fun u hu => hv u (by simp [hu]))
      (fun c hc' => hc c (by simp [hc']))
      (List.nodup_append.mp (by simpa [List.flatMap_cons] using hnd)).2.1 e he
    by_cases hmem : sym2Code e ∈ cycleCodes vs
    · have hmem' : e ∈ (mkCycle vs (hv vs (by simp)) (fun c hc' => hc c (by simp [hc'])) hnd1).edges :=
        hiff.mpr hmem
      simp only [decide_eq_true_eq, hmem', ↓reduceIte, List.length_cons,
        List.count_eq_one_of_mem hnd1 hmem, ih]
      omega
    · have hmem' : ¬ (e ∈ (mkCycle vs (hv vs (by simp)) (fun c hc' => hc c (by simp [hc'])) hnd1).edges) := by
        intro h; exact hmem (hiff.mp h)
      simp only [decide_eq_true_eq, hmem', ↓reduceIte,
        List.count_eq_zero.mpr hmem, ih, Nat.zero_add]

open Classical in
theorem of_checkDecomp [instD : DecidableRel G3.Adj] (Ds : List (List ℕ)) (h : checkDecomp Ds = true) :
    ∃ C : Multiset (Cycle G3),
      @IsCycleDecomposition (Fin 16) _ _ G3 instD C ∧ lengths C = ↑(Ds.map List.length) := by
  simp only [checkDecomp, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hv, hall⟩ := h
  obtain ⟨hnd, hlt, hcnt⟩ := checkAllCodes_props hall
  let L := buildCycles Ds hv hlt hnd
  refine ⟨(L : Multiset (Cycle G3)), ?_, ?_⟩
  · intro e he
    have hcode_lt : sym2Code e < 48 := @sym2Code_lt_of_mem_edgeFinset instD e he
    have hfilt : ((L : Multiset (Cycle G3)).filter (fun c => e ∈ c.edges)).card =
        (L.filter (fun c => decide (e ∈ c.edges))).length := by
      rw [Multiset.filter_coe, Multiset.coe_card]
    rw [hfilt, buildCycles_filter_length Ds hv hlt hnd e hcode_lt, hcnt _ hcode_lt]
  · simp only [lengths, Multiset.map_coe, L, buildCycles_lengths]

def targetLengths (x y z e : ℕ) : List ℕ :=
  List.replicate x 3 ++ List.replicate y 4 ++ List.replicate z 5 ++
    (if e = 0 then [] else [e]) ++ [16]

def checkEntry (entry : (ℕ × ℕ × ℕ × ℕ) × List (List ℕ)) : Bool :=
  let ((x, y, z, e), Ds) := entry
  checkDecomp Ds && (Ds.map List.length == targetLengths x y z e)

def table0 : List ((ℕ × ℕ × ℕ × ℕ) × List (List ℕ)) := [
  ((0, 0, 4, 12), [[10, 11, 13, 15, 12], [8, 6, 9, 7, 5], [2, 0, 3, 1, 4], [14, 15, 0, 13, 12], [8, 9, 11, 14, 1, 2, 3, 5, 6, 4, 7, 10], [0, 1, 15, 2, 5, 4, 3, 6, 7, 8, 11, 12, 9, 10, 13, 14]]),
  ((0, 0, 5, 7), [[1, 4, 7, 5, 2], [10, 8, 9, 6, 7], [0, 14, 12, 11, 13], [15, 0, 3, 4, 2], [12, 9, 10, 13, 15], [6, 5, 8, 11, 14, 1, 3], [0, 1, 15, 14, 13, 12, 10, 11, 9, 7, 8, 6, 4, 5, 3, 2]]),
  ((0, 1, 3, 13), [[13, 12, 11, 10], [8, 5, 6, 7, 9], [0, 14, 15, 1, 2], [4, 3, 0, 15, 2], [9, 11, 13, 14, 1, 4, 7, 5, 3, 6, 8, 10, 12], [0, 1, 3, 2, 5, 4, 6, 9, 10, 7, 8, 11, 14, 12, 15, 13]]),
  ((0, 1, 4, 8), [[3, 1, 0, 2], [15, 14, 12, 10, 13], [6, 7, 5, 8, 9], [4, 3, 6, 5, 2], [11, 13, 12, 9, 10], [0, 14, 11, 8, 7, 4, 1, 15], [0, 3, 5, 4, 6, 8, 10, 7, 9, 11, 12, 15, 2, 1, 14, 13]]),
  ((0, 2, 2, 14), [[3, 5, 8, 6], [13, 12, 14, 0], [11, 10, 7, 9, 8], [15, 1, 4, 2, 0], [4, 5, 2, 3, 1, 14, 11, 12, 15, 13, 10, 9, 6, 7], [0, 1, 2, 15, 14, 13, 11, 9, 12, 10, 8, 7, 5, 6, 4, 3]]),
  ((0, 2, 3, 9), [[12, 15, 0, 13], [6, 5, 8, 7], [4, 2, 1, 3, 6], [9, 10, 11, 14, 12], [14, 0, 3, 4, 1], [8, 10, 7, 5, 2, 15, 13, 11, 9], [0, 1, 15, 14, 13, 10, 12, 11, 8, 6, 9, 7, 4, 5, 3, 2]]),
  ((0, 3, 1, 15), [[1, 14, 0, 3], [2, 4, 5, 3], [7, 10, 8, 6], [9, 11, 13, 15, 12], [13, 10, 9, 8, 7, 4, 6, 5, 2, 0, 1, 15, 14, 11, 12], [0, 15, 2, 1, 4, 3, 6, 9, 7, 5, 8, 11, 10, 12, 14, 13]]),
  ((0, 3, 2, 10), [[13, 12, 11, 10], [8, 5, 6, 9], [0, 14, 1, 3], [4, 7, 6, 3, 2], [15, 0, 13, 11, 14], [5, 7, 8, 10, 9, 12, 15, 2, 1, 4], [0, 1, 15, 13, 14, 12, 10, 7, 9, 11, 8, 6, 4, 3, 5, 2]]),
  ((0, 3, 4, 0), [[5, 3, 4, 7], [9, 6, 8, 10], [0, 14, 1, 2], [11, 9, 12, 14, 13], [2, 15, 0, 1, 3], [4, 6, 7, 8, 5], [10, 13, 15, 12, 11], [0, 3, 6, 5, 2, 4, 1, 15, 14, 11, 8, 9, 7, 10, 12, 13]]),
  ((0, 4, 1, 11), [[3, 5, 8, 6], [13, 12, 14, 0], [11, 10, 7, 9], [2, 15, 1, 4], [15, 13, 10, 9, 12], [11, 14, 1, 0, 3, 2, 5, 4, 6, 7, 8], [0, 2, 1, 3, 4, 7, 5, 6, 9, 8, 10, 12, 11, 13, 14, 15]]),
  ((0, 4, 2, 6), [[10, 11, 13, 12], [3, 0, 15, 1], [2, 5, 4, 1], [7, 9, 6, 8], [14, 13, 15, 2, 0], [4, 7, 5, 6, 3], [11, 14, 12, 9, 10, 8], [0, 1, 14, 15, 12, 11, 9, 8, 5, 3, 2, 4, 6, 7, 10, 13]]),
  ((0, 5, 0, 12), [[1, 14, 0, 3], [2, 4, 5, 3], [7, 10, 11, 9], [13, 12, 15, 0], [6, 8, 10, 9], [12, 14, 13, 15, 1, 2, 5, 6, 4, 7, 8, 11], [0, 1, 4, 3, 6, 7, 5, 8, 9, 12, 10, 13, 11, 14, 15, 2]]),
  ((0, 5, 1, 7), [[1, 14, 13, 15], [9, 8, 6, 7], [9, 10, 11, 12], [7, 8, 5, 4], [3, 0, 2, 1], [5, 3, 2, 4, 6], [12, 10, 13, 11, 14, 0, 15], [0, 1, 4, 3, 6, 9, 11, 8, 10, 7, 5, 2, 15, 14, 12, 13]]),
  ((0, 6, 0, 8), [[2, 5, 7, 4], [14, 0, 13, 11], [6, 9, 8, 5], [12, 10, 8, 11], [1, 15, 12, 14], [3, 4, 1, 2], [13, 15, 0, 3, 6, 7, 9, 10], [0, 1, 3, 5, 4, 6, 8, 7, 10, 11, 9, 12, 13, 14, 15, 2]]),
  ((0, 8, 0, 0), [[2, 3, 0, 15], [14, 1, 0, 13], [8, 5, 6, 9], [11, 10, 7, 9], [4, 1, 2, 5], [12, 11, 8, 10], [14, 12, 13, 15], [4, 3, 6, 7], [0, 2, 4, 6, 8, 7, 5, 3, 1, 15, 12, 9, 10, 13, 11, 14]])
]
def table1 : List ((ℕ × ℕ × ℕ × ℕ) × List (List ℕ)) := [
  ((1, 0, 3, 14), [[3, 5, 2], [1, 0, 13, 11, 14], [12, 15, 13, 10, 9], [4, 7, 8, 6, 3], [7, 10, 8, 5, 4, 1, 2, 15, 0, 14, 12, 11, 9, 6], [0, 2, 4, 6, 5, 7, 9, 8, 11, 10, 12, 13, 14, 15, 1, 3]]),
  ((1, 0, 4, 9), [[14, 0, 15], [7, 9, 6, 4, 5], [10, 8, 11, 12, 13], [2, 1, 3, 6, 5], [3, 4, 1, 0, 2], [9, 11, 14, 13, 15, 12, 10, 7, 8], [0, 3, 5, 8, 6, 7, 4, 2, 15, 1, 14, 12, 9, 10, 11, 13]]),
  ((1, 1, 2, 15), [[1, 14, 0], [8, 9, 11, 10], [5, 7, 6, 3, 4], [2, 15, 12, 13, 0], [7, 10, 13, 15, 14, 11, 12, 9, 6, 4, 1, 3, 2, 5, 8], [0, 3, 5, 6, 8, 11, 13, 14, 12, 10, 9, 7, 4, 2, 1, 15]]),
  ((1, 1, 3, 10), [[13, 12, 14], [0, 1, 4, 3], [15, 2, 5, 3, 1], [7, 10, 8, 6, 9], [11, 13, 10, 9, 12], [11, 14, 15, 0, 2, 4, 6, 7, 5, 8], [0, 13, 15, 12, 10, 11, 9, 8, 7, 4, 5, 6, 3, 2, 1, 14]]),
  ((1, 1, 5, 0), [[15, 2, 1], [10, 11, 8, 9], [14, 0, 15, 12, 13], [6, 4, 2, 3, 5], [1, 14, 11, 13, 0], [9, 7, 8, 10, 12], [4, 5, 7, 6, 3], [0, 2, 5, 8, 6, 9, 11, 12, 14, 15, 13, 10, 7, 4, 1, 3]]),
  ((1, 2, 2, 11), [[3, 5, 2], [1, 0, 13, 15], [8, 11, 9, 10], [4, 7, 6, 8, 5], [12, 14, 1, 2, 15], [14, 0, 3, 4, 6, 9, 7, 10, 11, 12, 13], [0, 2, 4, 1, 3, 6, 5, 7, 8, 9, 12, 10, 13, 11, 14, 15]]),
  ((1, 2, 3, 6), [[3, 6, 5], [1, 4, 2, 0], [9, 8, 10, 7], [6, 4, 5, 7, 8], [11, 9, 10, 13, 12], [13, 11, 14, 12, 15], [2, 3, 0, 14, 15, 1], [0, 13, 14, 1, 3, 4, 7, 6, 9, 12, 10, 11, 8, 5, 2, 15]]),
  ((1, 3, 1, 12), [[1, 14, 0], [8, 9, 11, 10], [5, 7, 6, 3], [13, 12, 15, 0], [4, 2, 5, 8, 7], [9, 10, 12, 14, 11, 13, 15, 1, 2, 3, 4, 6], [0, 2, 15, 14, 13, 10, 7, 9, 12, 11, 8, 6, 5, 4, 1, 3]]),
  ((1, 3, 2, 7), [[11, 12, 9], [5, 7, 10, 8], [0, 15, 1, 2], [14, 13, 10, 11], [6, 4, 3, 2, 5], [0, 13, 12, 15, 14], [6, 9, 8, 7, 4, 1, 3], [0, 1, 14, 12, 10, 9, 7, 6, 8, 11, 13, 15, 2, 4, 5, 3]]),
  ((1, 4, 0, 13), [[6, 8, 9], [7, 5, 2, 4], [14, 15, 12, 11], [10, 13, 11, 9], [0, 3, 1, 14], [3, 6, 7, 8, 10, 12, 13, 0, 2, 15, 1, 4, 5], [0, 1, 2, 3, 4, 6, 5, 8, 11, 10, 7, 9, 12, 14, 13, 15]]),
  ((1, 4, 1, 8), [[6, 5, 7], [11, 13, 12, 14], [15, 2, 1, 0], [8, 9, 10, 11], [3, 4, 2, 5], [8, 7, 9, 12, 10], [14, 13, 15, 1, 4, 6, 3, 0], [0, 2, 3, 1, 14, 15, 12, 11, 9, 6, 8, 5, 4, 7, 10, 13]]),
  ((1, 5, 0, 9), [[2, 3, 1], [7, 6, 5, 4], [13, 10, 8, 11], [14, 0, 15, 12], [9, 6, 8, 7], [11, 9, 10, 12], [4, 3, 5, 2, 0, 13, 14, 15, 1], [0, 3, 6, 4, 2, 15, 13, 12, 9, 8, 5, 7, 10, 11, 14, 1]]),
  ((1, 6, 1, 0), [[2, 3, 1], [8, 11, 13, 10], [1, 14, 12, 15], [5, 7, 9, 8], [9, 12, 11, 10], [4, 5, 6, 7], [14, 15, 0, 13], [0, 2, 4, 6, 3], [0, 1, 4, 3, 5, 2, 15, 13, 12, 10, 7, 8, 6, 9, 11, 14]]),
  ((2, 0, 3, 11), [[5, 2, 4], [13, 10, 11], [5, 3, 6, 9, 7], [14, 11, 8, 9, 12], [15, 0, 3, 1, 14], [0, 13, 12, 10, 8, 6, 7, 4, 1, 15, 2], [0, 1, 2, 3, 4, 6, 5, 8, 7, 10, 9, 11, 12, 15, 13, 14]]),
  ((2, 0, 4, 6), [[3, 4, 1], [15, 2, 0], [6, 4, 5, 7, 8], [11, 9, 10, 13, 12], [13, 11, 10, 12, 14], [6, 7, 9, 8, 5], [2, 3, 0, 14, 15, 1], [0, 1, 14, 11, 8, 10, 7, 4, 2, 5, 3, 6, 9, 12, 15, 13]])
]
def table2 : List ((ℕ × ℕ × ℕ × ℕ) × List (List ℕ)) := [
  ((2, 1, 2, 12), [[8, 6, 9], [3, 2, 4], [15, 1, 14, 0], [3, 1, 4, 7, 5], [8, 11, 13, 12, 10], [10, 11, 9, 12, 14, 15, 13, 0, 2, 5, 6, 7], [0, 1, 2, 15, 12, 11, 14, 13, 10, 9, 7, 8, 5, 4, 6, 3]]),
  ((2, 1, 3, 7), [[13, 12, 14], [0, 1, 15], [2, 4, 7, 5], [6, 8, 9, 10, 7], [11, 14, 15, 12, 9], [3, 2, 1, 4, 6], [3, 0, 13, 11, 10, 8, 5], [0, 2, 15, 13, 10, 12, 11, 8, 7, 9, 6, 5, 4, 3, 1, 14]]),
  ((2, 2, 1, 13), [[6, 8, 9], [7, 5, 4], [1, 14, 12, 15], [2, 0, 3, 1], [11, 13, 10, 12, 9], [4, 3, 2, 15, 13, 0, 14, 11, 10, 7, 8, 5, 6], [0, 1, 4, 2, 5, 3, 6, 7, 9, 10, 8, 11, 12, 13, 14, 15]]),
  ((2, 2, 2, 8), [[2, 5, 4], [1, 3, 0], [14, 11, 12, 13], [6, 7, 9, 8], [10, 12, 15, 0, 13], [8, 11, 9, 10, 7], [15, 2, 3, 5, 6, 4, 1, 14], [0, 2, 1, 15, 13, 11, 10, 8, 5, 7, 4, 3, 6, 9, 12, 14]]),
  ((2, 3, 0, 14), [[1, 4, 2], [11, 14, 12], [3, 5, 8, 6], [9, 10, 7, 8], [0, 13, 15, 1], [9, 6, 4, 7, 5, 2, 3, 0, 15, 14, 13, 11, 10, 12], [0, 2, 15, 12, 13, 10, 8, 11, 9, 7, 6, 5, 4, 3, 1, 14]]),
  ((2, 3, 1, 9), [[6, 5, 3], [1, 14, 15], [13, 11, 9, 12], [15, 2, 0, 13], [8, 11, 10, 9], [8, 5, 2, 4, 7], [12, 14, 0, 1, 3, 4, 6, 7, 10], [0, 3, 2, 1, 4, 5, 7, 9, 6, 8, 10, 13, 14, 11, 12, 15]]),
  ((2, 4, 0, 10), [[12, 15, 13], [0, 2, 3], [14, 11, 9, 12], [6, 4, 7, 8], [5, 2, 1, 3], [10, 9, 8, 11], [14, 13, 10, 7, 6, 5, 4, 1, 0, 15], [0, 13, 11, 12, 10, 8, 5, 7, 9, 6, 3, 4, 2, 15, 1, 14]]),
  ((2, 4, 2, 0), [[10, 11, 13], [14, 1, 15], [9, 7, 6, 8], [2, 4, 5, 3], [0, 13, 12, 15], [0, 2, 1, 3], [6, 5, 8, 7, 4], [12, 10, 9, 11, 14], [0, 1, 4, 3, 6, 9, 12, 11, 8, 10, 7, 5, 2, 15, 13, 14]]),
  ((2, 5, 0, 6), [[10, 11, 13], [3, 0, 1], [9, 12, 14, 11], [7, 5, 4, 6], [15, 2, 1, 14], [8, 10, 7, 9], [0, 13, 12, 15], [6, 8, 5, 2, 4, 3], [0, 2, 3, 5, 6, 9, 10, 12, 11, 8, 7, 4, 1, 15, 13, 14]]),
  ((3, 0, 2, 13), [[6, 8, 9], [7, 5, 4], [1, 14, 0], [15, 2, 3, 4, 1], [13, 11, 10, 12, 15], [6, 3, 5, 2, 0, 13, 10, 8, 11, 14, 12, 9, 7], [0, 3, 1, 2, 4, 6, 5, 8, 7, 10, 9, 11, 12, 13, 14, 15]]),
  ((3, 0, 3, 8), [[13, 0, 14], [9, 7, 10], [8, 6, 5], [11, 12, 13, 10, 8], [15, 14, 11, 9, 12], [3, 2, 15, 1, 4], [2, 0, 1, 3, 5, 7, 6, 4], [0, 3, 6, 9, 8, 7, 4, 5, 2, 1, 14, 12, 10, 11, 13, 15]]),
  ((3, 1, 1, 14), [[1, 4, 2], [11, 14, 12], [3, 5, 6], [9, 10, 7, 8], [13, 0, 15, 1, 14], [8, 5, 4, 3, 0, 2, 15, 13, 11, 10, 12, 9, 7, 6], [0, 1, 3, 2, 5, 7, 4, 6, 9, 11, 8, 10, 13, 12, 15, 14]]),
  ((3, 1, 2, 9), [[1, 14, 0], [8, 9, 11], [7, 5, 6], [3, 2, 15, 0], [13, 12, 10, 11, 14], [4, 1, 2, 5, 3], [15, 13, 10, 8, 6, 4, 7, 9, 12], [0, 2, 4, 5, 8, 7, 10, 9, 6, 3, 1, 15, 14, 12, 11, 13]]),
  ((3, 2, 0, 15), [[9, 7, 8], [14, 13, 0], [5, 6, 3], [4, 1, 15, 2], [11, 10, 12, 13], [0, 2, 3, 1, 14, 11, 8, 6, 4, 5, 7, 10, 9, 12, 15], [0, 1, 2, 5, 8, 10, 13, 15, 14, 12, 11, 9, 6, 7, 4, 3]]),
  ((3, 2, 1, 10), [[6, 7, 5], [13, 14, 15], [9, 10, 12], [4, 2, 0, 1], [11, 8, 7, 9], [3, 4, 6, 8, 5], [14, 0, 3, 2, 1, 15, 12, 13, 10, 11], [0, 13, 11, 12, 14, 1, 3, 6, 9, 8, 10, 7, 4, 5, 2, 15]])
]
def table3 : List ((ℕ × ℕ × ℕ × ℕ) × List (List ℕ)) := [
  ((3, 2, 3, 0), [[6, 9, 7], [13, 15, 14], [11, 8, 10], [12, 15, 0, 14], [1, 4, 2, 3], [5, 4, 6, 8, 7], [0, 1, 2, 5, 3], [9, 11, 13, 12, 10], [0, 2, 15, 1, 14, 11, 12, 9, 8, 5, 6, 3, 4, 7, 10, 13]]),
  ((3, 3, 0, 11), [[10, 8, 7], [2, 1, 3], [15, 13, 12], [9, 11, 14, 12], [5, 6, 4, 3], [0, 1, 14, 15], [4, 2, 0, 13, 11, 10, 9, 8, 6, 7, 5], [0, 3, 6, 9, 7, 4, 1, 15, 2, 5, 8, 11, 12, 10, 13, 14]]),
  ((3, 3, 1, 6), [[1, 14, 0], [8, 9, 11], [7, 5, 6], [3, 2, 15, 0], [13, 12, 10, 11], [4, 5, 2, 1], [4, 3, 6, 8, 7], [14, 12, 9, 10, 13, 15], [0, 2, 4, 6, 9, 7, 10, 8, 5, 3, 1, 15, 12, 11, 14, 13]]),
  ((3, 4, 0, 7), [[6, 7, 5], [13, 14, 15], [9, 10, 12], [4, 2, 0, 1], [11, 8, 7, 9], [3, 4, 5, 2], [14, 1, 15, 12], [6, 3, 0, 13, 11, 10, 8], [0, 15, 2, 1, 3, 5, 8, 9, 6, 4, 7, 10, 13, 12, 11, 14]]),
  ((4, 0, 1, 15), [[9, 7, 8], [14, 13, 0], [5, 6, 3], [4, 1, 2], [15, 12, 10, 11, 13], [0, 2, 5, 4, 7, 10, 9, 6, 8, 11, 12, 14, 15, 1, 3], [0, 1, 14, 11, 9, 12, 13, 10, 8, 5, 7, 6, 4, 3, 2, 15]]),
  ((4, 0, 2, 10), [[12, 15, 13], [0, 2, 3], [14, 11, 13], [4, 1, 2], [9, 10, 8, 6, 7], [5, 7, 10, 11, 8], [1, 0, 15, 14, 12, 9, 6, 5, 4, 3], [0, 13, 10, 12, 11, 9, 8, 7, 4, 6, 3, 5, 2, 15, 1, 14]]),
  ((4, 0, 4, 0), [[2, 4, 1], [10, 12, 13], [9, 8, 7], [5, 6, 3], [11, 14, 0, 15, 12], [5, 7, 4, 3, 2], [6, 8, 10, 11, 9], [14, 15, 1, 0, 13], [0, 2, 15, 13, 11, 8, 5, 4, 6, 7, 10, 9, 12, 14, 1, 3]]),
  ((4, 1, 1, 11), [[10, 8, 7], [2, 1, 3], [15, 13, 12], [9, 11, 10], [0, 14, 11, 13], [4, 6, 3, 5, 7], [12, 14, 1, 0, 15, 2, 4, 5, 8, 6, 9], [0, 2, 5, 6, 7, 9, 8, 11, 12, 10, 13, 14, 15, 1, 4, 3]]),
  ((4, 1, 2, 6), [[12, 15, 13], [10, 8, 9], [0, 1, 14], [2, 4, 5], [3, 6, 7, 4], [11, 10, 12, 14, 13], [2, 0, 15, 1, 3], [11, 8, 7, 5, 6, 9], [0, 3, 5, 8, 6, 4, 1, 2, 15, 14, 11, 12, 9, 7, 10, 13]]),
  ((4, 2, 0, 12), [[9, 7, 8], [14, 13, 0], [5, 6, 3], [4, 1, 2], [15, 12, 10, 13], [11, 12, 9, 10], [3, 2, 0, 1, 15, 14, 11, 8, 6, 7, 5, 4], [0, 3, 1, 14, 12, 13, 11, 9, 6, 4, 7, 10, 8, 5, 2, 15]]),
  ((4, 2, 1, 7), [[7, 5, 8], [12, 15, 14], [4, 6, 3], [1, 2, 0], [11, 13, 10, 9], [10, 12, 11, 8], [1, 15, 0, 13, 14], [7, 9, 6, 5, 3, 2, 4], [0, 3, 1, 4, 5, 2, 15, 13, 12, 9, 8, 6, 7, 10, 11, 14]]),
  ((4, 3, 0, 8), [[1, 4, 2], [11, 14, 12], [3, 5, 6], [9, 10, 7], [13, 0, 15, 12], [8, 11, 9, 6], [3, 1, 14, 0], [2, 15, 13, 10, 8, 7, 4, 5], [0, 1, 15, 14, 13, 11, 10, 12, 9, 8, 5, 7, 6, 4, 3, 2]]),
  ((4, 5, 0, 0), [[1, 14, 0], [8, 9, 11], [7, 5, 6], [3, 2, 4], [15, 13, 10, 12], [10, 9, 7, 8], [13, 12, 14, 11], [5, 4, 6, 3], [15, 0, 2, 1], [0, 3, 1, 4, 7, 10, 11, 12, 9, 6, 8, 5, 2, 15, 14, 13]]),
  ((5, 0, 1, 12), [[9, 7, 8], [14, 13, 0], [5, 6, 3], [4, 1, 2], [15, 12, 13], [10, 11, 8, 5, 7], [1, 14, 11, 12, 10, 9, 6, 4, 3, 2, 15, 0], [0, 2, 5, 4, 7, 6, 8, 10, 13, 11, 9, 12, 14, 15, 1, 3]]),
  ((5, 0, 2, 7), [[7, 5, 8], [12, 15, 14], [4, 6, 3], [1, 2, 0], [11, 13, 10], [9, 7, 6, 8, 10], [12, 9, 11, 14, 13], [4, 1, 15, 0, 3, 2, 5], [0, 14, 1, 3, 5, 6, 9, 8, 11, 12, 10, 7, 4, 2, 15, 13]])
]
def table4 : List ((ℕ × ℕ × ℕ × ℕ) × List (List ℕ)) := [
  ((5, 1, 0, 13), [[7, 8, 5], [12, 11, 13], [0, 2, 3], [1, 14, 15], [6, 4, 3], [9, 10, 11, 8], [4, 2, 5, 6, 9, 7, 10, 13, 15, 12, 14, 0, 1], [0, 15, 2, 1, 3, 5, 4, 7, 6, 8, 10, 12, 9, 11, 14, 13]]),
  ((5, 1, 1, 8), [[13, 10, 11], [6, 4, 3], [2, 0, 1], [7, 8, 5], [14, 15, 12], [7, 6, 8, 9], [1, 3, 2, 5, 4], [10, 9, 11, 14, 0, 15, 13, 12], [0, 3, 5, 6, 9, 12, 11, 8, 10, 7, 4, 2, 15, 1, 14, 13]]),
  ((5, 2, 0, 9), [[7, 6, 4], [13, 15, 14], [9, 11, 8], [1, 0, 2], [3, 5, 6], [10, 12, 11, 13], [1, 14, 0, 3], [8, 5, 4, 2, 15, 12, 9, 10, 7], [0, 13, 12, 14, 11, 10, 8, 6, 9, 7, 5, 2, 3, 4, 1, 15]]),
  ((5, 3, 1, 0), [[0, 15, 14], [4, 5, 7], [9, 6, 8], [12, 11, 10], [1, 3, 2], [13, 15, 1, 0], [7, 8, 10, 9], [13, 12, 14, 11], [5, 2, 4, 6, 3], [0, 2, 15, 12, 9, 11, 8, 5, 6, 7, 10, 13, 14, 1, 4, 3]]),
  ((6, 0, 0, 14), [[13, 10, 11], [8, 5, 6], [14, 0, 1], [12, 15, 13], [4, 3, 2], [9, 7, 6], [10, 12, 14, 15, 2, 0, 3, 1, 4, 5, 7, 8, 11, 9], [0, 13, 14, 11, 12, 9, 8, 10, 7, 4, 6, 3, 5, 2, 1, 15]]),
  ((6, 0, 1, 9), [[7, 6, 4], [13, 15, 14], [9, 11, 8], [1, 0, 2], [3, 5, 6], [10, 12, 11], [4, 1, 14, 0, 3], [9, 10, 13, 12, 15, 2, 5, 8, 7], [0, 13, 11, 14, 12, 9, 6, 8, 10, 7, 5, 4, 2, 3, 1, 15]]),
  ((6, 1, 0, 10), [[12, 15, 14], [10, 7, 8], [11, 9, 8], [13, 0, 15], [3, 2, 4], [1, 2, 0], [5, 3, 6, 7], [6, 9, 12, 10, 13, 11, 14, 1, 4, 5], [0, 3, 1, 15, 2, 5, 8, 6, 4, 7, 9, 10, 11, 12, 13, 14]]),
  ((6, 1, 2, 0), [[0, 15, 14], [4, 5, 7], [9, 6, 8], [12, 11, 10], [1, 3, 2], [13, 15, 12], [9, 7, 8, 10], [5, 6, 3, 4, 2], [1, 0, 13, 11, 14], [0, 2, 15, 1, 4, 6, 7, 10, 13, 14, 12, 9, 11, 8, 5, 3]]),
  ((6, 2, 0, 6), [[15, 12, 13], [11, 8, 10], [4, 6, 3], [7, 9, 8], [14, 0, 1], [5, 2, 3], [0, 2, 1, 15], [6, 5, 4, 7], [14, 13, 10, 9, 12, 11], [0, 3, 1, 4, 2, 15, 14, 12, 10, 7, 5, 8, 6, 9, 11, 13]]),
  ((7, 0, 0, 11), [[13, 0, 14], [3, 1, 2], [11, 12, 9], [6, 8, 7], [5, 4, 2], [15, 14, 12], [10, 11, 8], [10, 9, 6, 3, 5, 7, 4, 1, 0, 15, 13], [0, 2, 15, 1, 14, 11, 13, 12, 10, 7, 9, 8, 5, 6, 4, 3]]),
  ((7, 0, 1, 6), [[9, 7, 8], [14, 13, 0], [5, 6, 3], [4, 1, 2], [15, 12, 13], [10, 11, 12], [3, 0, 1], [9, 6, 4, 7, 10], [15, 14, 11, 8, 5, 2], [0, 2, 3, 4, 5, 7, 6, 8, 10, 13, 11, 9, 12, 14, 1, 15]]),
  ((7, 1, 0, 7), [[7, 8, 5], [12, 11, 13], [0, 2, 3], [1, 14, 15], [6, 4, 3], [9, 10, 12], [6, 7, 9], [1, 2, 5, 4], [11, 14, 0, 15, 13, 10, 8], [0, 1, 3, 5, 6, 8, 9, 11, 10, 7, 4, 2, 15, 12, 14, 13]]),
  ((8, 0, 0, 8), [[13, 0, 14], [3, 1, 2], [11, 12, 9], [6, 8, 7], [5, 4, 2], [15, 14, 12], [10, 11, 8], [5, 3, 6], [10, 13, 15, 0, 1, 4, 7, 9], [0, 2, 15, 1, 14, 11, 13, 12, 10, 7, 5, 8, 9, 6, 4, 3]]),
  ((8, 2, 0, 0), [[9, 7, 8], [14, 13, 0], [5, 6, 3], [4, 1, 2], [15, 12, 13], [10, 11, 12], [3, 2, 0], [15, 1, 14], [6, 7, 5, 4], [9, 10, 8, 11], [0, 1, 3, 4, 7, 10, 13, 11, 14, 12, 9, 6, 8, 5, 2, 15]]),
  ((9, 0, 1, 0), [[14, 15, 1], [4, 2, 5], [12, 13, 10], [8, 6, 7], [11, 9, 8], [0, 3, 2], [9, 10, 7], [14, 11, 12], [15, 13, 0], [6, 4, 1, 3, 5], [0, 1, 2, 15, 12, 9, 6, 3, 4, 7, 5, 8, 10, 11, 13, 14]])
]

def allTable : List ((ℕ × ℕ × ℕ × ℕ) × List (List ℕ)) :=
  table0 ++ table1 ++ table2 ++ table3 ++ table4

set_option maxHeartbeats 2000000 in
lemma table0_ok : table0.all checkEntry = true := by rfl

set_option maxHeartbeats 2000000 in
lemma table1_ok : table1.all checkEntry = true := by rfl

set_option maxHeartbeats 2000000 in
lemma table2_ok : table2.all checkEntry = true := by rfl

set_option maxHeartbeats 2000000 in
lemma table3_ok : table3.all checkEntry = true := by rfl

set_option maxHeartbeats 2000000 in
lemma table4_ok : table4.all checkEntry = true := by rfl

lemma allTable_ok : ∀ entry ∈ allTable, checkEntry entry = true := by
  intro entry h
  have h0 := List.all_eq_true.mp table0_ok
  have h1 := List.all_eq_true.mp table1_ok
  have h2 := List.all_eq_true.mp table2_ok
  have h3 := List.all_eq_true.mp table3_ok
  have h4 := List.all_eq_true.mp table4_ok
  simp only [allTable, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact h0 _ h
  · exact h1 _ h
  · exact h2 _ h
  · exact h3 _ h
  · exact h4 _ h

def allKeys : List (ℕ × ℕ × ℕ × ℕ) := allTable.map Prod.fst

def checkCovered : Bool :=
  ([0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).all fun e =>
    (List.range 7).all fun z =>
      (List.range 9).all fun y =>
        let s := e + 5 * z + 4 * y
        !(decide (s ≤ 32) && ((32 - s) % 3 == 0)) || allKeys.elem ((32 - s) / 3, y, z, e)

set_option maxHeartbeats 2000000 in
lemma covered_ok : checkCovered = true := by rfl

lemma key_mem_allKeys (x y z e : ℕ)
    (he : e = 0 ∨ (6 ≤ e ∧ e < 16)) (hsum : 3 * x + 4 * y + 5 * z + e = 32) :
    (x, y, z, e) ∈ allKeys := by
  have he_mem : e ∈ [0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by
    simp
    omega
  have hz_mem : z ∈ List.range 7 := List.mem_range.mpr (by omega)
  have hy_mem : y ∈ List.range 9 := List.mem_range.mpr (by omega)
  have hcov := covered_ok
  simp only [checkCovered, List.all_eq_true] at hcov
  have h1 := hcov e he_mem z hz_mem y hy_mem
  have hs : e + 5 * z + 4 * y ≤ 32 := by omega
  have hmod : (32 - (e + 5 * z + 4 * y)) % 3 = 0 := by omega
  have hx : (32 - (e + 5 * z + 4 * y)) / 3 = x := by omega
  simp only [hs, hmod, decide_true, beq_self_eq_true, Bool.and_self, Bool.not_true,
    Bool.false_or, hx] at h1
  simpa using h1

open Classical in
lemma solve_case [instD : DecidableRel G3.Adj] (x y z e : ℕ) (he : e = 0 ∨ (6 ≤ e ∧ e < 16))
    (hsum : 3 * x + 4 * y + 5 * z + e = 32) :
    ∃ C : Multiset (Cycle G3),
      @IsCycleDecomposition (Fin 16) _ _ G3 instD C ∧
      lengths C = Multiset.replicate x 3 + Multiset.replicate y 4 + Multiset.replicate z 5 +
        (if e = 0 then 0 else {e}) + Multiset.replicate 1 16 := by
  have hmem := key_mem_allKeys x y z e he hsum
  simp only [allKeys, List.mem_map] at hmem
  obtain ⟨⟨k, Ds⟩, hmem_tab, hk⟩ := hmem
  dsimp only at hk
  subst hk
  have hchk := allTable_ok _ hmem_tab
  simp only [checkEntry, Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨C, hdec, hlen⟩ := @of_checkDecomp instD Ds hchk.1
  refine ⟨C, hdec, ?_⟩
  rw [hlen, hchk.2]
  unfold targetLengths
  split_ifs
  · simp only [List.append_nil, ← Multiset.coe_add]
    simp [Multiset.replicate]
  · simp only [← Multiset.coe_add]
    simp [Multiset.replicate]

end Alspach16H2

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro n _ _ _
  dsimp only
  intro w x y z l E ⟨hn16, hl1⟩ hw _ _ _ hEcard hErange _ hsum
  subst hn16
  subst hl1
  have hw3 : w = 3 := by omega
  subst hw3
  suffices hmain : ∀ (G' : SimpleGraph (Fin 16)) (instD : DecidableRel G'.Adj), G' = Alspach16H2.G3 →
      ∃ C : Multiset (SimpleGraph.Cycle G'),
        @AlspachConjecture.IsCycleDecomposition (Fin 16) _ _ G' instD C ∧
        AlspachConjecture.lengths C =
          Multiset.replicate x 3 + Multiset.replicate y 4 + Multiset.replicate z 5 + E + Multiset.replicate 1 16 by
    exact hmain _ _ (by simp [Alspach16H2.G3])
  rintro G' instD rfl
  rcases Nat.eq_zero_or_pos E.card with hE0 | hEpos
  · have hE : E = 0 := Multiset.card_eq_zero.mp hE0
    subst hE
    have hs : 3 * x + 4 * y + 5 * z + 0 = 32 := by
      simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, Multiset.sum_zero] at hsum
      omega
    simpa using @Alspach16H2.solve_case instD x y z 0 (Or.inl rfl) hs
  · have hE1 : E.card = 1 := by omega
    obtain ⟨e, rfl⟩ := Multiset.card_eq_one.mp hE1
    have he_rng : 6 ≤ e ∧ e < 16 := hErange e (by simp)
    have he_ne : e ≠ 0 := by omega
    have hs : 3 * x + 4 * y + 5 * z + e = 32 := by
      simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, Multiset.sum_singleton] at hsum
      omega
    simpa [he_ne] using @Alspach16H2.solve_case instD x y z e (Or.inr he_rng) hs
