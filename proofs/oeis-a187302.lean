import OMAStatements.S_oeis_a187302

namespace OMA.S_oeis_a187302

open Finset

/-! ## Tours as a starting square and a displacement sequence -/

/-- Prefix sums of a displacement sequence. -/
def preN {m : ℕ} (D : Fin m → ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => 0
  | i + 1 => preN D i + (if h : i < m then D ⟨i, h⟩ else 0)

def pre {m : ℕ} (D : Fin m → ℤ × ℤ) (i : Fin (m + 1)) : ℤ × ℤ := preN D i.val

/-- The displacements of a walk. -/
def disp {n m : ℕ} (p : Fin (m + 1) → Fin n × Fin n) (j : Fin m) : ℤ × ℤ :=
  toZ (p j.succ) - toZ (p j.castSucc)

lemma toZ_inj {n : ℕ} {q q' : Fin n × Fin n} (h : toZ q = toZ q') : q = q' := by
  simpa [toZ, Prod.ext_iff, Fin.ext_iff] using h

lemma pre_succ {m : ℕ} (D : Fin m → ℤ × ℤ) (j : Fin m) : pre D j.succ = pre D j.castSucc + D j := by
  simp [pre, preN]

lemma pos_eq {n m : ℕ} (p : Fin (m + 1) → Fin n × Fin n) (i : Fin (m + 1)) :
    toZ (p i) = toZ (p 0) + pre (disp p) i := by
  induction i using Fin.induction with
  | zero => simp [pre, preN]
  | succ j ih => rw [pre_succ, ← add_assoc, ← ih, disp]; abel

/-- `z` lies on the n X n board. -/
def InB (n : ℕ) (z : ℤ × ℤ) : Prop := 0 ≤ z.1 ∧ z.1 < n ∧ 0 ≤ z.2 ∧ z.2 < n

instance (n : ℕ) (z : ℤ × ℤ) : Decidable (InB n z) := by unfold InB; infer_instance

lemma toZ_inB {n : ℕ} (q : Fin n × Fin n) : InB n (toZ q) := by simp [InB, toZ]

/-- The square with integer coordinates `z`, when `z` is on the board. -/
def sqOf {n : ℕ} (z : ℤ × ℤ) (h : InB n z) : Fin n × Fin n :=
  (⟨z.1.toNat, by cases h; omega⟩, ⟨z.2.toNat, by cases h; omega⟩)

lemma toZ_sqOf {n : ℕ} (z : ℤ × ℤ) (h : InB n z) : toZ (sqOf z h) = z :=
  Prod.ext (Int.toNat_of_nonneg h.1) (Int.toNat_of_nonneg h.2.2.1)

lemma isTour_iff {n m : ℕ} (p : Fin (m + 1) → Fin n × Fin n) :
    IsTour n (m + 1) p ↔ Function.Injective p ∧ ∀ j : Fin m, disp p j ∈ moves := by
  refine and_congr_right fun _ => ⟨fun hs j => hs j.castSucc j.succ (by simp), fun hs i j hij => ?_⟩
  have hi : (i : ℕ) < m := by have := j.isLt; omega
  rw [show j = (⟨i, hi⟩ : Fin m).succ from Fin.ext (by simp [hij])]
  exact hs _

/-- The starting squares of a walk with displacements `D` that stay on the board. -/
def starts (n : ℕ) {m : ℕ} (D : Fin m → ℤ × ℤ) : Finset (Fin n × Fin n) :=
  univ.filter (fun s => ∀ i : Fin (m + 1), InB n (toZ s + pre D i))

theorem count_eq (n m : ℕ) :
    ((univ : Finset (Fin (m + 1) → Fin n × Fin n)).filter (IsTour n (m + 1))).card =
      ∑ D ∈ Fintype.piFinset (fun _ : Fin m => moves.toFinset),
        if Function.Injective (pre D) then (starts n D).card else 0 := by
  rw [card_eq_sum_card_fiberwise (f := disp) (t := Fintype.piFinset fun _ : Fin m => moves.toFinset)]
  · refine sum_congr rfl fun D hD => ?_
    rw [Fintype.mem_piFinset] at hD
    split_ifs with hSA
    · refine card_bij' (fun p _ => p 0)
        (fun s hs i => sqOf (toZ s + pre D i) ((mem_filter.1 hs).2 i)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_univ, true_and, starts] at hp ⊢
        exact fun i => hp.2 ▸ pos_eq p i ▸ toZ_inB _
      · intro s hs
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨(isTour_iff _).2 ⟨fun i i' h => hSA (by simpa [toZ_sqOf] using congrArg toZ h), fun j => ?_⟩, funext fun j => ?_⟩
        · simpa [disp, toZ_sqOf, pre_succ, List.mem_toFinset] using hD j
        · simp [disp, toZ_sqOf, pre_succ]
      · intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp
        funext i
        exact toZ_inj (by rw [toZ_sqOf, ← hp.2, ← pos_eq])
      · exact fun s _ => toZ_inj ((toZ_sqOf _ _).trans (add_zero _))
    · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun p hp hd => hSA fun i i' h =>
        ((isTour_iff p).1 (mem_filter.1 hp).2).1 (toZ_inj ?_))
      rw [pos_eq p i, pos_eq p i', hd, h]
  · intro p hp
    simpa [List.mem_toFinset] using ((isTour_iff p).1 (mem_filter.1 hp).2).2

/-! ## Counting the starting squares -/

/-- The squares `x` of a line of length n with `0 ≤ x + c i < n` for every `i`. -/
def line (n : ℕ) {m : ℕ} (c : Fin (m + 1) → ℤ) : Finset (Fin n) :=
  univ.filter (fun x => ∀ i, 0 ≤ (x : ℤ) + c i ∧ (x : ℤ) + c i < n)

lemma starts_eq (n : ℕ) {m : ℕ} (D : Fin m → ℤ × ℤ) :
    (starts n D).card = (line n (fun i => (pre D i).1)).card * (line n (fun i => (pre D i).2)).card := by
  rw [← card_product]
  congr 1
  ext s
  simp [starts, line, InB, toZ, forall_and, and_assoc]

/-- The width of the offsets `c`: largest minus smallest. -/
def width {m : ℕ} (c : Fin (m + 1) → ℤ) : ℕ :=
  ((univ.sup' univ_nonempty c) - (univ.inf' univ_nonempty c)).toNat

lemma card_line (n : ℕ) {m : ℕ} (c : Fin (m + 1) → ℤ) (h0 : c 0 = 0) :
    (line n c).card = n - width c := by
  set S := univ.sup' univ_nonempty c with hS
  set I := univ.inf' univ_nonempty c with hI
  have hle : ∀ i, c i ≤ S := fun i => le_sup' c (mem_univ i)
  have hge : ∀ i, I ≤ c i := fun i => inf'_le c (mem_univ i)
  obtain ⟨iS, -, hiS⟩ := exists_mem_eq_sup' univ_nonempty c
  obtain ⟨iI, -, hiI⟩ := exists_mem_eq_inf' univ_nonempty c
  have := hle 0
  have := hge 0
  have e : (line n c).map Fin.valEmbedding = Ico (-I).toNat (n - S.toNat) := by
    ext x
    simp only [line, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    refine ⟨fun ⟨y, h, hy⟩ => ?_, fun h => ⟨⟨x, by omega⟩, fun i => ?_, rfl⟩⟩
    · have := h iI
      have := h iS
      omega
    · have := hle i
      have := hge i
      dsimp only
      omega
  rw [← card_map Fin.valEmbedding, e, Nat.card_Ico, width, ← hS, ← hI]
  omega

/-- The width and height of the walk with displacements `D`. -/
def wX {m : ℕ} (D : Fin m → ℤ × ℤ) : ℕ := width (fun i => (pre D i).1)
def wY {m : ℕ} (D : Fin m → ℤ × ℤ) : ℕ := width (fun i => (pre D i).2)

theorem a_formula (n : ℕ) : a n = ∑ D ∈ Fintype.piFinset (fun _ : Fin 6 => moves.toFinset),
    if Function.Injective (pre D) then (n - wX D) * (n - wY D) else 0 := by
  unfold a
  rw [count_eq n 6]
  refine Finset.sum_congr rfl (fun D _ => ?_)
  split_ifs
  · rw [starts_eq, card_line _ _ (by simp [pre, preN]), card_line _ _ (by simp [pre, preN])]
    rfl
  · rfl

/-! ## The entry's formulas -/

/-- The self-avoiding displacement sequences. -/
def SA : Finset (Fin 6 → ℤ × ℤ) :=
  (Fintype.piFinset (fun _ : Fin 6 => moves.toFinset)).filter (fun D => Function.Injective (pre D))

theorem a_formula' (n : ℕ) : a n = ∑ D ∈ SA, (n - wX D) * (n - wY D) := by
  rw [a_formula, SA, Finset.sum_filter]

/-- A sum over the displacement sequences, one move at a time. -/
lemma sum_pi_succ {β : Type*} [AddCommMonoid β] {m : ℕ} (S : Finset (ℤ × ℤ))
    (F : (Fin (m + 1) → ℤ × ℤ) → β) :
    ∑ D ∈ Fintype.piFinset (fun _ : Fin (m + 1) => S), F D =
      ∑ v ∈ S, ∑ D ∈ Fintype.piFinset (fun _ : Fin m => S), F (Fin.cons v D) := by
  rw [← sum_product' (f := fun v D => F (Fin.cons v D))]
  refine sum_bij' (fun D _ => (D 0, Fin.tail D)) (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_ <;>
    simp [Fin.forall_fin_succ, Fin.tail]

/-! ## Enumerating the move sequences as lists (cheap for the kernel) -/

/-- The squares visited from `p` along the moves `L`. -/
def walkFrom (p : ℤ × ℤ) : List (ℤ × ℤ) → List (ℤ × ℤ)
  | [] => [p]
  | v :: L => p :: walkFrom (p + v) L

/-- Width of a list of integers together with 0: largest minus smallest. -/
def lw (l : List ℤ) : ℕ := (l.foldr max 0 - l.foldr min 0).toNat

/-- All lists of `m` moves. -/
def allL : ℕ → List (List (ℤ × ℤ))
  | 0 => [[]]
  | m + 1 => moves.flatMap (fun v => (allL m).map (v :: ·))

/-- The summand of a statistic `φ (w, h)` for the move list `L` (0 unless self-avoiding). -/
def term {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) (L : List (ℤ × ℤ)) : M :=
  if (walkFrom 0 L).Nodup then
    φ (lw ((walkFrom 0 L).map Prod.fst)) (lw ((walkFrom 0 L).map Prod.snd)) else 0

lemma walkFrom_shift (p : ℤ × ℤ) (L : List (ℤ × ℤ)) :
    walkFrom p L = (walkFrom 0 L).map (p + ·) := by
  induction L generalizing p with
  | nil => simp [walkFrom]
  | cons v L ih =>
    rw [walkFrom, walkFrom, ih (p + v), ih (0 + v)]
    simp [Function.comp_def, add_assoc]

lemma preN_cons {m : ℕ} (v : ℤ × ℤ) (D : Fin m → ℤ × ℤ) :
    ∀ i ≤ m, preN (Fin.cons v D : Fin (m + 1) → ℤ × ℤ) (i + 1) = v + preN D i
  | 0, _ => by simp [preN]
  | i + 1, h => by
    rw [preN, preN_cons v D i (by omega), preN, dif_pos (by omega), dif_pos (by omega), add_assoc]
    rfl

lemma ofFn_pre : ∀ {m : ℕ} (D : Fin m → ℤ × ℤ), List.ofFn (pre D) = walkFrom 0 (List.ofFn D)
  | 0, D => by simp [pre, preN, walkFrom]
  | m + 1, D => by
    have key (i : Fin (m + 1)) : pre D i.succ = D 0 + pre (Fin.tail D) i :=
      (congrArg (preN · (i + 1)) (Fin.cons_self_tail D)).symm.trans (preN_cons _ _ i i.is_le)
    rw [List.ofFn_succ (f := pre D)]
    simp only [key]
    rw [show (List.ofFn fun i => D 0 + pre (Fin.tail D) i) = (List.ofFn (pre (Fin.tail D))).map (D 0 + ·)
      from List.map_ofFn.symm, ofFn_pre (Fin.tail D), ← walkFrom_shift,
      List.ofFn_succ (f := D), walkFrom, zero_add]
    rfl

lemma foldr_max_le {l : List ℤ} {b M : ℤ} : l.foldr max b ≤ M ↔ b ≤ M ∧ ∀ x ∈ l, x ≤ M := by
  induction l <;> simp_all [and_left_comm]

lemma le_foldr_min {l : List ℤ} {b M : ℤ} : M ≤ l.foldr min b ↔ M ≤ b ∧ ∀ x ∈ l, M ≤ x := by
  induction l <;> simp_all [and_left_comm]

lemma width_eq {m : ℕ} (c : Fin (m + 1) → ℤ) (h0 : c 0 = 0) : width c = lw (List.ofFn c) := by
  rw [width, lw, le_antisymm ((sup'_le_iff _ _).2 fun i _ => (foldr_max_le.1 le_rfl).2 _ (List.mem_ofFn.2 ⟨i, rfl⟩))
      (foldr_max_le.2 ⟨h0 ▸ le_sup' c (mem_univ 0), List.forall_mem_ofFn_iff.2 fun i => le_sup' c (mem_univ i)⟩),
    le_antisymm (le_foldr_min.2 ⟨h0 ▸ inf'_le c (mem_univ 0), List.forall_mem_ofFn_iff.2 fun i => inf'_le c (mem_univ i)⟩)
      ((le_inf'_iff _ _).2 fun i _ => (le_foldr_min.1 le_rfl).2 _ (List.mem_ofFn.2 ⟨i, rfl⟩))]

lemma term_eq {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) {m : ℕ} (D : Fin m → ℤ × ℤ) :
    term φ (List.ofFn D) = if Function.Injective (pre D) then φ (wX D) (wY D) else 0 := by
  unfold term wX wY
  rw [← ofFn_pre, List.map_ofFn, List.map_ofFn,
    width_eq (fun i => (pre D i).1) (by simp [pre, preN]),
    width_eq (fun i => (pre D i).2) (by simp [pre, preN])]
  by_cases h : Function.Injective (pre D)
  · rw [if_pos (List.nodup_ofFn.2 h), if_pos h]
    rfl
  · rw [if_neg (mt List.nodup_ofFn.1 h), if_neg h]

lemma moves_nodup : moves.Nodup := by decide

lemma sum_flatMap_map {M : Type*} [AddCommMonoid M] (l : List (ℤ × ℤ))
    (g : ℤ × ℤ → List (List (ℤ × ℤ))) (F : List (ℤ × ℤ) → M) :
    ((l.flatMap g).map F).sum = (l.map (fun v => ((g v).map F).sum)).sum := by
  induction l <;> simp [*]

lemma sum_allL {M : Type*} [AddCommMonoid M] : ∀ (m : ℕ) (F : List (ℤ × ℤ) → M),
    ∑ D ∈ Fintype.piFinset (fun _ : Fin m => moves.toFinset), F (List.ofFn D) =
      ((allL m).map F).sum
  | 0, F => by simp [allL]
  | m + 1, F => by
    rw [sum_pi_succ, List.sum_toFinset _ moves_nodup, allL, sum_flatMap_map]
    simp [← sum_allL m, Function.comp_def]

/-- A statistic summed over the self-avoiding sequences, as a list computation. -/
lemma sa_sum_list {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) :
    ∑ D ∈ SA, φ (wX D) (wY D) = ((allL 6).map (term φ)).sum := by
  rw [SA, Finset.sum_filter, ← sum_allL]
  exact Finset.sum_congr rfl (fun D _ => (term_eq φ D).symm)

/-! ## Depth-first enumeration: only the self-avoiding walks are visited -/

/-- The squares visited after following the moves `L` from the head of `vis`, most recent first. -/
def ext : List (ℤ × ℤ) → List (ℤ × ℤ) → List (ℤ × ℤ)
  | vis, [] => vis
  | vis, v :: L => ext ((vis.headD 0 + v) :: vis) L

/-- The summand of `φ` for the continuation `L` of the visited squares `vis`. -/
def termV {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) (vis L : List (ℤ × ℤ)) : M :=
  if (ext vis L).Nodup then
    φ (lw ((ext vis L).map Prod.fst)) (lw ((ext vis L).map Prod.snd)) else 0

/-- Depth-first sum of `φ (w, h)` over the self-avoiding continuations by `m` moves of the visited
squares `vis` (most recent first); a branch stops at its first repeated square. -/
def dfs {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) : ℕ → List (ℤ × ℤ) → M
  | 0, vis => φ (lw (vis.map Prod.fst)) (lw (vis.map Prod.snd))
  | m + 1, vis => (moves.map (fun v =>
      if vis.headD 0 + v ∈ vis then 0 else dfs φ m ((vis.headD 0 + v) :: vis))).sum

lemma ext_suffix : ∀ (vis L : List (ℤ × ℤ)), ∃ l, ext vis L = l ++ vis
  | vis, [] => ⟨[], rfl⟩
  | vis, v :: L => by
    obtain ⟨l, hl⟩ := ext_suffix (_ :: vis) L
    exact ⟨l ++ [_], by rw [ext, hl, List.append_assoc, List.singleton_append]⟩

lemma dfs_eq {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) :
    ∀ (m : ℕ) (vis : List (ℤ × ℤ)), vis.Nodup → dfs φ m vis = ((allL m).map (termV φ vis)).sum
  | 0, vis, h => by simp [dfs, allL, termV, ext, h]
  | m + 1, vis, h => by
    rw [dfs, allL, sum_flatMap_map]
    simp only [List.map_map, Function.comp_def]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    split_ifs with hm
    · refine (List.sum_eq_zero fun x hx => ?_).symm
      obtain ⟨L, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨l, hl⟩ := ext_suffix (_ :: vis) L
      refine if_neg fun hn => ?_
      rw [ext, hl] at hn
      exact (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).1 hm
    · exact dfs_eq φ m _ (List.nodup_cons.2 ⟨hm, h⟩)

lemma ext_cons : ∀ (p : ℤ × ℤ) (vis L : List (ℤ × ℤ)),
    ext (p :: vis) L = (walkFrom p L).reverse ++ vis
  | p, vis, [] => by simp [ext, walkFrom]
  | p, vis, v :: L => by
    rw [ext, List.headD_cons, ext_cons (p + v) (p :: vis) L, walkFrom, List.reverse_cons,
      List.append_assoc]
    rfl

lemma lw_map_reverse (f : ℤ × ℤ → ℤ) (l : List (ℤ × ℤ)) : lw (l.reverse.map f) = lw (l.map f) := by
  simp only [lw, List.map_reverse, (List.reverse_perm _).foldr_eq]

lemma term_eq_termV {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) (L : List (ℤ × ℤ)) :
    term φ L = termV φ [0] L := by
  unfold term termV
  rw [ext_cons, List.append_nil, lw_map_reverse, lw_map_reverse]
  simp only [List.nodup_reverse]

lemma sum_term_dfs {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) (m : ℕ) :
    ((allL m).map (term φ)).sum = dfs φ m [0] := by
  rw [dfs_eq φ m [0] (List.nodup_singleton _)]
  congr 1
  exact List.map_congr_left (fun L _ => term_eq_termV φ L)

/-! The statistics needed, a few at a time in one pass over the walks each: the count,
the sums of w + h and w h, the number of walks wider than the bound, and the small values. -/

def stat0 (w h : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (1, w + h, w * h, if 12 < w ∨ 12 < h then 1 else 0, (1 - w) * (1 - h), 0)

lemma stats0 : ∑ D ∈ SA, stat0 (wX D) (wY D) =
    (2776, 19580, 30728, 0, 0, 0) := by
  rw [sa_sum_list, sum_term_dfs]
  decide +kernel

def stat1 (w h : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  ((2 - w) * (2 - h), (3 - w) * (3 - h), (4 - w) * (4 - h), (5 - w) * (5 - h), (6 - w) * (6 - h), 0)

lemma stats1 : ∑ D ∈ SA, stat1 (wX D) (wY D) =
    (0, 108, 1368, 6264, 15596, 0) := by
  rw [sa_sum_list, sum_term_dfs]
  decide +kernel

def stat2 (w h : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  ((7 - w) * (7 - h), (8 - w) * (8 - h), (9 - w) * (9 - h), (10 - w) * (10 - h), (11 - w) * (11 - h), 0)

lemma stats2 : ∑ D ∈ SA, stat2 (wX D) (wY D) =
    (31172, 52256, 79634, 112568, 151266, 0) := by
  rw [sa_sum_list, sum_term_dfs]
  decide +kernel

lemma sa_card : SA.card = 2776 := by
  have h := congrArg (fun p => p.1) stats0
  simp only [Prod.fst_sum, Prod.snd_sum, stat0] at h
  rw [Finset.card_eq_sum_ones]
  exact h

lemma sa_sum : ∑ D ∈ SA, (wX D + wY D) = 19580 := by
  have h := congrArg (fun p => p.2.1) stats0
  simp only [Prod.fst_sum, Prod.snd_sum, stat0] at h
  exact h

lemma sa_prod : ∑ D ∈ SA, wX D * wY D = 30728 := by
  have h := congrArg (fun p => p.2.2.1) stats0
  simp only [Prod.fst_sum, Prod.snd_sum, stat0] at h
  exact h

lemma sa_max : ∀ D ∈ SA, wX D ≤ 12 ∧ wY D ≤ 12 := by
  have h : ∑ D ∈ SA, (if 12 < wX D ∨ 12 < wY D then 1 else 0) = 0 := by
    have h := congrArg (fun p => p.2.2.2.1) stats0
    simp only [Prod.fst_sum, Prod.snd_sum, stat0] at h
    exact h
  intro D hD
  have := (Finset.sum_eq_zero_iff.1 h) D hD
  by_cases hc : 12 < wX D ∨ 12 < wY D
  · rw [if_pos hc] at this; exact absurd this one_ne_zero
  · omega

/-- The quadratic, for n ≥ 12. -/
theorem quadratic (n : ℕ) (hn : 12 ≤ n) : (a n : ℤ) = 2776 * n ^ 2 - 19580 * n + 30728 := by
  rw [a_formula', Nat.cast_sum]
  have e : ∀ D ∈ SA, (((n - wX D) * (n - wY D) : ℕ) : ℤ) =
      (n : ℤ) ^ 2 - ((wX D + wY D : ℕ) : ℤ) * n + ((wX D * wY D : ℕ) : ℤ) := by
    intro D hD
    have := sa_max D hD
    push_cast [Nat.cast_sub (show wX D ≤ n by omega), Nat.cast_sub (show wY D ≤ n by omega)]
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    ← Finset.sum_mul, sa_card]
  have h1 : ∑ D ∈ SA, ((wX D + wY D : ℕ) : ℤ) = 19580 := by exact_mod_cast sa_sum
  have h2 : ∑ D ∈ SA, ((wX D * wY D : ℕ) : ℤ) = 30728 := by exact_mod_cast sa_prod
  rw [h1, h2]
  simp

/-- The values below the quadratic range, computed in the kernel. -/
lemma a_list (n : ℕ) : a n = ((allL 6).map (term (fun w h => (n - w) * (n - h)))).sum := by
  rw [a_formula']
  exact sa_sum_list (fun w h => (n - w) * (n - h))

lemma small1 : a 1 = 0 := by
  have h := congrArg (fun p => p.2.2.2.2.1) stats0
  simp only [Prod.fst_sum, Prod.snd_sum, stat0] at h
  rw [a_formula']
  exact h

lemma small2 : a 2 = 0 := by
  have h := congrArg (fun p => p.1) stats1
  simp only [Prod.fst_sum, Prod.snd_sum, stat1] at h
  rw [a_formula']
  exact h

lemma small3 : a 3 = 108 := by
  have h := congrArg (fun p => p.2.1) stats1
  simp only [Prod.fst_sum, Prod.snd_sum, stat1] at h
  rw [a_formula']
  exact h

lemma small4 : a 4 = 1368 := by
  have h := congrArg (fun p => p.2.2.1) stats1
  simp only [Prod.fst_sum, Prod.snd_sum, stat1] at h
  rw [a_formula']
  exact h

lemma small5 : a 5 = 6264 := by
  have h := congrArg (fun p => p.2.2.2.1) stats1
  simp only [Prod.fst_sum, Prod.snd_sum, stat1] at h
  rw [a_formula']
  exact h

lemma small6 : a 6 = 15596 := by
  have h := congrArg (fun p => p.2.2.2.2.1) stats1
  simp only [Prod.fst_sum, Prod.snd_sum, stat1] at h
  rw [a_formula']
  exact h

lemma small7 : a 7 = 31172 := by
  have h := congrArg (fun p => p.1) stats2
  simp only [Prod.fst_sum, Prod.snd_sum, stat2] at h
  rw [a_formula']
  exact h

lemma small8 : a 8 = 52256 := by
  have h := congrArg (fun p => p.2.1) stats2
  simp only [Prod.fst_sum, Prod.snd_sum, stat2] at h
  rw [a_formula']
  exact h

lemma small9 : a 9 = 79634 := by
  have h := congrArg (fun p => p.2.2.1) stats2
  simp only [Prod.fst_sum, Prod.snd_sum, stat2] at h
  rw [a_formula']
  exact h

lemma small10 : a 10 = 112568 := by
  have h := congrArg (fun p => p.2.2.2.1) stats2
  simp only [Prod.fst_sum, Prod.snd_sum, stat2] at h
  rw [a_formula']
  exact h

lemma small11 : a 11 = 151266 := by
  have h := congrArg (fun p => p.2.2.2.2.1) stats2
  simp only [Prod.fst_sum, Prod.snd_sum, stat2] at h
  rw [a_formula']
  exact h

theorem small : a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 108 ∧ a 4 = 1368 ∧ a 5 = 6264 ∧ a 6 = 15596 ∧ a 7 = 31172 ∧ a 8 = 52256 ∧ a 9 = 79634 ∧ a 10 = 112568 ∧ a 11 = 151266 :=
  ⟨small1, small2, small3, small4, small5, small6, small7, small8, small9, small10, small11⟩

theorem a_zero : a 0 = 0 := by
  rw [a_formula']
  apply Finset.sum_eq_zero
  intro D _
  simp

theorem vals : (a 0 : ℤ) = 0 ∧ (a 1 : ℤ) = 0 ∧ (a 2 : ℤ) = 0 ∧ (a 3 : ℤ) = 108 ∧ (a 4 : ℤ) = 1368 ∧ (a 5 : ℤ) = 6264 ∧ (a 6 : ℤ) = 15596 ∧ (a 7 : ℤ) = 31172 ∧ (a 8 : ℤ) = 52256 ∧ (a 9 : ℤ) = 79634 ∧ (a 10 : ℤ) = 112568 ∧ (a 11 : ℤ) = 151266 ∧ (a 12 : ℤ) = 195512 ∧ (a 13 : ℤ) = 245332 ∧ (a 14 : ℤ) = 300704 ∧ (a 15 : ℤ) = 361628 := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := small
  exact ⟨by rw [a_zero]; norm_num,
    by rw [s1]; norm_num,
    by rw [s2]; norm_num,
    by rw [s3]; norm_num,
    by rw [s4]; norm_num,
    by rw [s5]; norm_num,
    by rw [s6]; norm_num,
    by rw [s7]; norm_num,
    by rw [s8]; norm_num,
    by rw [s9]; norm_num,
    by rw [s10]; norm_num,
    by rw [s11]; norm_num,
    by rw [quadratic 12 (by norm_num)]; norm_num,
    by rw [quadratic 13 (by norm_num)]; norm_num,
    by rw [quadratic 14 (by norm_num)]; norm_num,
    by rw [quadratic 15 (by norm_num)]; norm_num⟩

/-- Hardin's empirical quadratic, for n > 11. -/
theorem quadratic' (n : ℕ) (hn : 11 < n) : (a n : ℤ) = 2776 * n ^ 2 - 19580 * n + 30728 := by
  exact quadratic n (by omega)

/-- Barker's recurrence, for n > 14. -/
theorem recurrence (n : ℕ) (hn : 14 < n) :
    (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
  rcases Nat.lt_or_ge n 15 with h | h
  · omega
  rw [quadratic n (by omega), quadratic (n - 1) (by omega), quadratic (n - 2) (by omega),
    quadratic (n - 3) (by omega)]
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 3 ≤ n by omega)]
  ring

open PowerSeries in
/-- Barker's g.f., with a(0) = 0 for the empty board. -/
theorem gf : mk (fun n => (a n : ℤ)) * (1 - X) ^ 3 = 2 * X ^ 3 * (54 + 522 * X + 1242 * X ^ 2 + 400 * X ^ 3 + 904 * X ^ 4 - 368 * X ^ 5 + 393 * X ^ 6 - 369 * X ^ 7 + 104 * X ^ 8 - 108 * X ^ 9 + 13 * X ^ 10 - 11 * X ^ 11) := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩ := vals
  set A : PowerSeries ℤ := mk (fun n => (a n : ℤ)) with hA
  have h3 : (C (3 : ℤ) : PowerSeries ℤ) = 3 := map_ofNat C 3
  have hD : A * (1 - X) ^ 3 = A - C 3 * (A * X ^ 1) + C 3 * (A * X ^ 2) - A * X ^ 3 := by
    rw [h3]; ring
  have hN : (2 * X ^ 3 * (54 + 522 * X + 1242 * X ^ 2 + 400 * X ^ 3 + 904 * X ^ 4 - 368 * X ^ 5 + 393 * X ^ 6 - 369 * X ^ 7 + 104 * X ^ 8 - 108 * X ^ 9 + 13 * X ^ 10 - 11 * X ^ 11) : PowerSeries ℤ) =
      C 108 * X ^ 3 + C 1044 * X ^ 4 + C 2484 * X ^ 5 + C 800 * X ^ 6 + C 1808 * X ^ 7 - C 736 * X ^ 8 + C 786 * X ^ 9 - C 738 * X ^ 10 + C 208 * X ^ 11 - C 216 * X ^ 12 + C 26 * X ^ 13 - C 22 * X ^ 14 := by
    simp only [map_ofNat]; ring
  rw [hD, hN]
  ext n
  simp only [map_sub, map_add, map_neg, coeff_C_mul, coeff_mul_X_pow', hA, coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge n 16 with h | h
  · interval_cases n <;>
      simp only [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, coeff_C, pow_zero, Nat.zero_le, Nat.sub_zero, Nat.sub_self, if_true, if_false] <;> norm_num
  · have hq : (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
      rw [quadratic n (by omega), quadratic (n - 1) (by omega), quadratic (n - 2) (by omega),
        quadratic (n - 3) (by omega)]
      push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
        Nat.cast_sub (show 3 ≤ n by omega)]
      ring
    simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show n ≠ 3 by omega, show 3 ≤ n by omega, show n - 3 ≠ 0 by omega, show n ≠ 4 by omega, show 4 ≤ n by omega, show n - 4 ≠ 0 by omega, show n ≠ 5 by omega, show 5 ≤ n by omega, show n - 5 ≠ 0 by omega, show n ≠ 6 by omega, show 6 ≤ n by omega, show n - 6 ≠ 0 by omega, show n ≠ 7 by omega, show 7 ≤ n by omega, show n - 7 ≠ 0 by omega, show n ≠ 8 by omega, show 8 ≤ n by omega, show n - 8 ≠ 0 by omega, show n ≠ 9 by omega, show 9 ≤ n by omega, show n - 9 ≠ 0 by omega, show n ≠ 10 by omega, show 10 ≤ n by omega, show n - 10 ≠ 0 by omega, show n ≠ 11 by omega, show 11 ≤ n by omega, show n - 11 ≠ 0 by omega, show n ≠ 12 by omega, show 12 ≤ n by omega, show n - 12 ≠ 0 by omega, show n ≠ 13 by omega, show 13 ≤ n by omega, show n - 13 ≠ 0 by omega, show n ≠ 14 by omega, show 14 ≤ n by omega, show n - 14 ≠ 0 by omega, coeff_C, if_true, if_false]
    linear_combination hq

/-- Controls: the entry's terms a(1..13). -/
theorem controls : a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 108 ∧ a 4 = 1368 ∧ a 5 = 6264 ∧ a 6 = 15596 ∧ a 7 = 31172 ∧ a 8 = 52256 ∧ a 9 = 79634 ∧ a 10 = 112568 ∧ a 11 = 151266 ∧ a 12 = 195512 ∧ a 13 = 245332 := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩ := vals
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Hardin's quadratic and Barker's conjectures. -/
theorem conjecture :
    (∀ n : ℕ, 11 < n → (a n : ℤ) = 2776 * n ^ 2 - 19580 * n + 30728) ∧
    PowerSeries.mk (fun n => (a n : ℤ)) * (1 - PowerSeries.X) ^ 3 = 2 * PowerSeries.X ^ 3 * (54 + 522 * PowerSeries.X + 1242 * PowerSeries.X ^ 2 + 400 * PowerSeries.X ^ 3 + 904 * PowerSeries.X ^ 4 - 368 * PowerSeries.X ^ 5 + 393 * PowerSeries.X ^ 6 - 369 * PowerSeries.X ^ 7 + 104 * PowerSeries.X ^ 8 - 108 * PowerSeries.X ^ 9 + 13 * PowerSeries.X ^ 10 - 11 * PowerSeries.X ^ 11) ∧
    (∀ n : ℕ, 14 < n → (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)) :=
  ⟨quadratic', gf, recurrence⟩

end OMA.S_oeis_a187302

theorem OMA.solution : type_of% @OMA.S_oeis_a187302.main :=
  OMA.S_oeis_a187302.conjecture
