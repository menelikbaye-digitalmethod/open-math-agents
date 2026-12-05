import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2

-- Reduction Erdos1182.erdos_1182.variants.small_values.R2.H1.R1 of step Erdos1182.erdos_1182.variants.small_values.R2.H1
-- Credit: @tenfef

/-! # Nine-vertex sparse covering and reduction of R2.H1

Template 2251801971660822 on 9 vertices has two universal vertices (7 and 8, with no
forbidden edges) and a 7-vertex core T_7 with 9 forbidden edges.

1. Every connected 9-vertex, 16-edge graph G has two distinct vertices u, v such that
   deleting {u, v} leaves at most 8 edges.
2. Normalizing a maximum-degree vertex of H = G - {u, v} to Fin.last 6 reduces H to a
   15-bit graph on Fin 6. Eighteen 15-bit covers_spec certificates (1,113 rows total)
   either embed H into T_7 (hence G into template 2251801971660822 via u, v -> 7, 8)
   or certify an isomorphism from H to one of 21 canonical bad 7-vertex graphs B_0..B_20.
3. For each B_r, the 15 edges incident to {7, 8} form a 15-bit mask of weight 16 - e(B_r).
   Twenty-one 15-bit covers_spec certificates (209 rows total) cover every mask by either
   a graph cut contradicting G.Connected or a valid 9-vertex embedding.

The remaining cases n = 10, 11, 12 are split into H1, H2, H3. -/

open SimpleGraph Finset

namespace NineSparse

lemma univ78 : ∀ a b : Fin 9, (7 ≤ a.val ∨ 7 ≤ b.val) →
    (2251801971660822 : ℕ).testBit ((min a b).val * 9 + (max a b).val) = false := by
  decide

lemma zeroCount_eq_card (n d : ℕ) :
    (Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ))) : ℕ → ℕ → ℕ) n d =
      ((Finset.range n).filter (fun t => d.testBit t = false)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    change (Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ))) : ℕ → ℕ → ℕ) n d +
        (if d.testBit n then (0 : ℕ) else (1 : ℕ)) = _
    rw [ih, Finset.range_add_one, Finset.filter_insert]
    cases h : d.testBit n <;> simp [h]

lemma low_bit_15 (x i : ℕ) (hi : i < 15) :
    (x % 2 ^ 15).testBit i = x.testBit i := by
  rw [Nat.testBit_mod_two_pow]
  simp [hi]

lemma low_count_mask_15 (x e k : ℕ) (hk : k ≤ 6) (hke : k ≤ e)
    (norm : ∀ i < 6, x.testBit (15 + i) = decide (i < k))
    (edges : ((Finset.range 21).filter fun i => x.testBit i = true).card = e) :
    ((Finset.range 15).filter (fun i => (x % 2 ^ 15).testBit i = true)).card = e - k := by
  let count (m y : ℕ) := ((Finset.range m).filter (fun i => y.testBit i = true)).card
  have count_succ (m y : ℕ) : count (m + 1) y = count m y + (if y.testBit m then 1 else 0) := by
    classical
    by_cases h : y.testBit m <;>
      simp [count, Finset.range_add_one, Finset.filter_insert, h, Finset.mem_filter]
  have tail (t : ℕ) (ht : t ≤ 6) : count (15 + t) x = count 15 x + min t k := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.add_succ, count_succ, ih (by omega), norm _ (by omega)]
      by_cases h : t < k
      · simp [h, Nat.min_eq_left (Nat.le_of_lt h), Nat.add_assoc]
      · simp [h, Nat.min_eq_right (Nat.le_of_not_lt h), Nat.min_eq_right (by omega : k ≤ t + 1)]
  have allTail := tail 6 (by omega)
  rw [Nat.min_eq_right hk] at allTail
  change count 21 x = count 15 x + k at allTail
  have allCount : count 21 x = e := edges
  have low : count 15 (x % 2 ^ 15) = count 15 x := by
    unfold count
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    by_cases hi : i < 15
    · rw [low_bit_15 _ _ hi]
    · simp [hi]
  change count 15 (x % 2 ^ 15) = e - k
  omega

lemma high_count_mask_15 (x eB : ℕ) (hB : eB ≤ 16)
    (lowCard : ((Finset.range 21).filter fun i => x.testBit i = true).card = eB)
    (edges : ((Finset.range 36).filter fun i => x.testBit i = true).card = 16) :
    ((Finset.range 15).filter (fun i => (x >>> 21).testBit i = true)).card = 16 - eB := by
  let count (m y : ℕ) := ((Finset.range m).filter (fun i => y.testBit i = true)).card
  have count_succ (m y : ℕ) : count (m + 1) y = count m y + (if y.testBit m then 1 else 0) := by
    classical
    by_cases h : y.testBit m <;>
      simp [count, Finset.range_add_one, Finset.filter_insert, h, Finset.mem_filter]
  have split_add (t : ℕ) : count (21 + t) x = count 21 x + count t (x >>> 21) := by
    induction t with
    | zero => simp [count]
    | succ t ih =>
      rw [Nat.add_succ, count_succ (21 + t) x, count_succ t (x >>> 21), ih, Nat.testBit_shiftRight, Nat.add_assoc]
  have h36 := split_add 15
  change count 36 x = count 21 x + count 15 (x >>> 21) at h36
  have hc36 : count 36 x = 16 := edges
  have hc21 : count 21 x = eB := lowCard
  change count 15 (x >>> 21) = 16 - eB
  omega

lemma addr_lt_15 {i j : Fin 7} (hij : i < j) (hj : j.val ≠ 6) : j.val.choose 2 + i.val < 15 := by
  have h1 : j.val.choose 2 + i.val < (j.val + 1).choose 2 := by
    rw [Nat.choose_succ_succ' j.val 1, Nat.choose_one_right]
    change j.val.choose 2 + i.val < j.val + j.val.choose 2
    omega
  have h2 : j.val + 1 ≤ 6 := by have := j.isLt; omega
  exact h1.trans_le (Nat.choose_le_choose 2 h2)

lemma addr_lt_21 {i j : Fin 7} (hij : i < j) : j.val.choose 2 + i.val < 21 := by
  have h1 : j.val.choose 2 + i.val < (j.val + 1).choose 2 := by
    rw [Nat.choose_succ_succ' j.val 1, Nat.choose_one_right]
    change j.val.choose 2 + i.val < j.val + j.val.choose 2
    omega
  exact h1.trans_le (Nat.choose_le_choose 2 j.isLt)

lemma addr_lt_36 {i j : Fin 9} (hij : i < j) : j.val.choose 2 + i.val < 36 := by
  have h1 : j.val.choose 2 + i.val < (j.val + 1).choose 2 := by
    rw [Nat.choose_succ_succ' j.val 1, Nat.choose_one_right]
    change j.val.choose 2 + i.val < j.val + j.val.choose 2
    omega
  exact h1.trans_le (Nat.choose_le_choose 2 j.isLt)

lemma addr_ge_21 {i j : Fin 9} (hj : ¬ j.val < 7) : 21 ≤ j.val.choose 2 + i.val := by
  have h1 : 7 ≤ j.val := by omega
  have h2 : (7 : ℕ).choose 2 ≤ j.val.choose 2 := Nat.choose_le_choose 2 h1
  change 21 ≤ j.val.choose 2 at h2
  omega

lemma addr_surj_21 (t : ℕ) (ht : t < 21) :
    ∃ i j : Fin 7, i < j ∧ j.val.choose 2 + i.val = t := by
  revert t
  decide

lemma bit_eq_not_of_avoid (z d q : ℕ)
    (hz : ((Finset.range 15).filter (fun t => z.testBit t = true)).card = q)
    (hd : ((Finset.range 15).filter (fun t => d.testBit t = false)).card = q)
    (avoid : ∀ t < 15, z.testBit t = true → d.testBit t = false) :
    ∀ t < 15, z.testBit t = !d.testBit t := by
  have hsub : (Finset.range 15).filter (fun t => z.testBit t = true) ⊆
      (Finset.range 15).filter (fun t => d.testBit t = false) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
    exact ⟨ht.1, avoid t ht.1 ht.2⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  intro t ht
  have hmem : t ∈ (Finset.range 15).filter (fun t => z.testBit t = true) ↔
      t ∈ (Finset.range 15).filter (fun t => d.testBit t = false) := by rw [heq]
  simp only [Finset.mem_filter, Finset.mem_range, ht, true_and] at hmem
  cases hz' : z.testBit t <;> cases hd' : d.testBit t <;> simp_all

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
lemma step2_cert_5_2 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (2 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 3) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 3 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 3 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,326619,1456), (0,259599,24652), (0,326925,2658), (0,287517,6536), (0,356271,29201), (0,381549,5206), (0,288411,17932), (0,396555,13601), (0,380343,10394), (0,695409,499), (0,286353,9796)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
lemma step2_cert_5_3 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (3 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 2) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 2 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 2 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,423591,1628), (0,396549,14625), (0,376227,18642), (0,173205,18060), (0,695409,499)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
lemma step2_cert_5_4 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (4 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 1) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 1 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 1 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,695331,478), (0,637791,7213), (0,695409,499)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
lemma step2_cert_5_5 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (5 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 0) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 0 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 0 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,800025,1467)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
lemma step2_cert_6_2 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (2 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 4) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 4 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 4 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,326619,1456), (0,259599,24652), (0,326925,2658), (0,287517,6536), (0,261069,20562), (0,322797,1812), (0,326913,1700), (0,265185,12426), (0,158703,26913), (0,288399,18962), (0,297807,6256), (0,190755,13121), (0,192813,21033), (0,563907,10439), (0,289869,18700), (0,422721,8995), (0,653955,13341), (0,650427,21639), (0,645135,25809), (0,699531,381)] ++
    [(0,459165,2762), (0,391221,19596), (0,662403,3526), (0,463869,2158)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
lemma step2_cert_6_3 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (3 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 3) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 3 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 3 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,423591,1628), (0,396549,14625), (0,376227,18642), (0,173109,21153), (0,169083,10890), (0,376215,17740), (0,578751,1462), (0,168993,13073), (0,173151,19218), (0,620319,13357), (0,699525,443), (0,169047,9828), (0,533331,3481), (0,522843,6572), (0,797259,4602), (0,670713,6203), (0,699531,381), (0,662403,3526), (2,742185,32760)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
lemma step2_cert_6_4 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (4 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 2) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 2 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 2 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,695331,478), (0,637791,7213), (0,521673,10899), (0,522873,5490), (0,521691,9805), (0,521499,13093), (0,522843,6572), (0,523035,3305), (0,694449,734)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
lemma step2_cert_6_5 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (5 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 1) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 1 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 1 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,800025,1467), (0,800625,2679), (0,793557,1773), (0,793389,1886)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
lemma step2_cert_6_6 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (6 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 0) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 0 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 0 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(18,800667,32767)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
lemma step2_cert_7_2 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (2 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 5) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 5 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 5 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,326619,1456), (0,259599,24652), (0,326925,2658), (0,287517,6536), (0,261069,20562), (0,322797,1812), (0,326913,1700), (0,265185,12426), (0,288399,18962), (0,297807,6256), (0,289869,18700), (0,190755,13121), (0,192225,24867), (0,261057,20620), (0,298101,10340), (0,286341,10882), (0,265173,12372), (0,259587,24722), (0,159885,22049), (0,326631,2408)] ++
    [(0,322809,2826), (0,423303,4913), (0,387147,26369), (0,297819,5288), (0,287529,5456), (0,298113,9378), (0,289881,17682), (0,288411,17932), (0,286353,9796), (0,374793,25249), (0,396555,13601), (0,699153,254), (0,662403,3526), (0,658875,3800), (0,620949,7198), (0,375969,20897), (0,671007,10287), (0,356271,29201), (0,692349,877), (0,650433,22599)] ++
    [(0,697179,923), (0,637371,13363), (0,631197,21891), (0,615657,11480), (0,391251,19538), (0,391221,19596), (0,644133,27209), (0,695409,499), (0,424767,1366), (0,425649,1740), (0,425619,2770), (0,670719,5181), (0,633675,7493), (0,457665,1430), (0,432663,1450), (0,460047,2506), (0,432921,2676), (0,426747,2956), (0,447033,5300), (0,381177,6316)] ++
    [(0,443211,17812), (0,376509,18002), (0,399993,22612), (0,694995,883), (0,457077,1692), (0,457107,2650), (0,459165,2762), (0,447069,6250), (0,440895,6474), (0,380295,10418), (0,382647,10836), (0,376215,17740), (11,488577,32736), (11,494751,32568), (11,495339,32550), (20,643845,31668), (20,643857,30570), (11,523563,29688), (11,524151,29670), (11,526209,29502)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
lemma step2_cert_7_3 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (3 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 4) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 4 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 4 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,423591,1628), (0,396549,14625), (0,376227,18642), (0,173109,21153), (0,169083,10890), (0,158757,28748), (0,158709,25889), (0,173151,19218), (0,169047,9828), (0,168993,13073), (0,533163,5546), (0,158793,25746), (0,633675,7493), (0,699531,381), (0,173163,18188), (0,637785,7219), (0,523035,3305), (0,522801,6556), (0,696987,758), (0,670635,3134)] ++
    [(0,578895,4315), (0,662403,3526), (0,173115,21089), (0,158799,26700), (0,697053,939), (0,637347,14381), (0,631197,21891), (0,631131,22726), (0,561903,3508), (0,522873,5490), (0,533325,3417), (0,169089,9812), (0,653955,13341), (0,158703,26913), (0,158745,28818), (0,169035,10914), (0,168999,13065), (0,173205,18060), (0,173199,19026), (0,694947,862)] ++
    [(0,533091,6388), (0,561927,3434), (0,562137,5337), (8,605961,32752), (8,605979,32744), (8,606063,32728), (8,610077,32696), (8,610095,32632), (8,610179,32504), (3,711315,32248), (8,624483,31736), (8,624501,30712), (8,624585,28664), (3,740127,24568), (3,742185,16376)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
lemma step2_cert_7_4 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (4 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 3) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 3 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 3 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,695331,478), (0,637791,7213), (0,521673,10899), (0,522873,5490), (0,521691,9805), (0,521499,13093), (0,523329,3299), (0,637305,14366), (0,522843,6572), (0,521799,13097), (0,523041,3313), (0,521991,9836), (0,695115,749), (0,694995,883), (0,523161,5459), (0,523143,6541), (0,521961,10930), (0,637371,13363), (0,694929,926), (0,637491,11309)] ++
    [(0,695415,493), (0,695409,499), (0,694449,734), (0,694383,947), (0,523209,5462), (0,522825,5466), (0,523185,6542), (0,522801,6556), (8,723663,32760), (11,724239,32756), (11,724257,32746), (8,724545,32742), (11,724341,32729), (8,724629,32725), (8,724635,32715), (11,724635,32711)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
lemma step2_cert_7_5 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (5 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 2) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 2 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 2 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,800025,1467), (0,800625,2679), (0,793821,4574), (0,793557,1773), (0,798567,2959), (0,793485,4979), (0,800037,2429), (0,797505,1774), (0,800571,1823), (0,793851,1523), (0,797337,1529), (0,797211,1530), (0,800613,1711), (0,798513,1767), (0,798555,1879), (0,797673,1885), (0,793389,1886), (0,793863,2541), (0,797199,2556), (0,793569,2803)] ++
    [(0,797493,2806), (0,797685,2971), (0,793377,2974), (0,799995,4350), (0,797577,4981), (0,797601,5035), (0,793461,5037), (0,793233,8926), (0,793191,9069), (0,793167,9139)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
lemma step2_cert_7_6 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (6 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 1) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 1 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 1 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(20,761499,32766), (20,761709,32765), (20,761733,32763), (20,762885,32759), (20,762909,32751), (20,763035,32735), (20,769059,32703), (20,769083,32639), (20,769209,32511), (20,769797,32255), (20,797871,31743), (20,797895,30719), (20,798021,28671), (20,798609,24575), (20,800667,16383)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
lemma step2_cert_8_3 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (3 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 5) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 5 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 5 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,423591,1628), (0,425361,5025), (0,380343,10394), (0,158709,25889), (0,158757,28748), (0,173151,19218), (0,173205,18060), (0,169035,10914), (0,168993,13073), (0,173115,21089), (0,158793,25746), (0,169047,9828), (0,376227,18642), (0,396549,14625), (0,396837,11340), (0,376215,17740), (0,522873,5490), (0,561903,3508), (0,535509,5291), (0,578727,2411)] ++
    [(0,523185,6542), (0,425619,2770), (0,662487,5573), (0,535491,6261), (0,168999,13065), (0,699525,443), (0,670719,5181), (0,158745,28818), (0,158799,26700), (0,533331,3481), (0,697005,750), (0,637497,11315), (0,631323,19843), (0,637707,7198), (0,169089,9812), (0,173163,18188), (0,697173,861), (0,631149,21702), (0,173109,21153), (0,523035,3305)] ++
    [(0,173199,19026), (0,645603,22851), (0,533163,5546), (0,158703,26913), (0,562137,5337), (0,533133,6516), (0,169083,10890), (0,390375,22817), (0,695121,755), (0,653835,14379), (0,695415,493), (0,695331,478), (0,662403,3526), (0,522801,6556), (0,637491,11309), (0,631317,19781), (0,523161,5459), (0,561975,6506), (0,578751,1462), (0,637323,13342)] ++
    [(0,697179,923), (0,423513,2738), (0,653769,11318), (0,637305,14366), (0,645579,21893), (0,697029,885), (0,694971,941), (0,535677,3355), (0,380091,12585), (0,653811,13365), (0,645729,22723), (0,523335,3301), (0,578901,4317), (0,423309,4905), (0,561945,5556), (0,533091,6388), (0,522843,6572), (0,637785,7219), (0,633669,7555), (0,523041,3313)] ++
    [(0,533325,3417), (0,561927,3434), (0,533115,5354), (0,522825,5466), (0,562143,6361), (0,380331,9324), (0,653787,11310), (0,390663,19532), (0,375975,20833), (0,695115,749), (0,694947,862), (0,425649,1740), (0,396807,11410), (0,653955,13341), (0,645555,19782), (0,390585,22674), (0,631173,22853), (0,695409,499), (0,696987,758), (0,694995,883)] ++
    [(0,694929,926), (0,697053,939), (0,633675,7493), (0,637371,13363), (0,653961,14363), (0,637347,14381), (0,645537,19846), (0,645723,21701), (0,631197,21891), (0,631131,22726), (0,699447,254), (0,797337,1529), (0,797211,1530), (0,797343,2553), (0,797199,2556), (0,670635,3134), (0,797259,4602), (0,797241,4604), (0,662481,6595), (0,637791,7213)] ++
    [(0,768525,7289), (0,768399,7290), (0,768531,7353), (0,768387,7356), (0,768447,7482), (0,768429,7484), (0,758235,7625), (0,758109,7626), (0,758241,7633), (0,758097,7636), (0,758157,7650), (0,758139,7652), (0,699531,381), (0,692391,734), (0,692349,877), (0,694383,947), (0,800613,1711), (0,798513,1767), (0,800571,1823), (0,798555,1879)] ++
    [(0,800625,2679), (0,798519,2791), (0,800577,2847), (0,798567,2959), (0,800667,4727), (0,800661,4783), (0,423303,4913), (0,798603,4951), (0,798609,5007), (0,670713,6203), (0,633591,7366), (0,620361,11294), (0,769701,11367), (0,769707,11431), (0,620319,13357), (0,769743,13399), (0,769791,13591), (0,620295,14387), (0,769755,14479), (0,769797,14607)] ++
    [(0,612129,19654), (0,626493,21829), (0,612063,22915), (14,488283,32736), (14,488409,32720), (14,488421,32712), (7,606591,32708), (7,606615,32706), (7,606741,32705), (16,593613,32688), (6,475935,32680), (15,591807,32676), (6,476061,32664), (15,591891,32660), (6,473877,32624), (16,593631,32616), (15,591819,32610), (6,476073,32600), (15,591915,32586), (14,492399,32568)] ++
    [(15,595923,32564), (15,595935,32554), (13,478581,32550), (1,712491,32519), (6,474003,32496), (6,474015,32488), (16,593715,32472), (15,591987,32465), (15,591999,32457), (14,492525,32440), (15,596007,32436), (15,596103,32409), (13,478791,32405), (1,712617,32391), (14,492537,32376), (15,596031,32362), (15,596115,32345), (13,478815,32331), (1,712629,32327), (7,614823,32316)] ++
    [(7,614847,32314), (7,614973,32313), (1,718665,32295), (1,718791,32279), (1,718803,32271), (10,591555,32240), (10,591573,32232), (10,591657,32216), (10,593613,32184), (10,593631,32120), (10,593715,31992), (16,622425,31728), (6,504747,31720), (15,606213,31716), (6,504873,31704), (15,606297,31700), (16,624483,31672), (21,624483,31668), (6,506805,31608), (5,507687,31590)] ++
    [(15,612387,31548), (5,511803,31534), (6,506931,31480), (5,507939,31445), (15,612471,31420), (5,512055,31389), (9,624483,31224), (6,488283,30704), (16,622443,30696), (15,606225,30690), (6,504885,30680), (15,606321,30666), (6,492399,30648), (5,493281,30630), (16,624501,30584), (21,624501,30570), (15,612399,30522), (5,495339,30518), (6,506943,30456), (5,507969,30411)] ++
    [(15,612495,30330), (5,512085,30299), (9,624501,30200), (14,506805,29688), (15,639141,29684), (15,639153,29674), (13,521799,29670), (1,741303,29639), (15,641199,29628), (5,526209,29614), (15,641211,29562), (5,524151,29558), (13,525915,29502), (1,751593,29247), (6,488409,28656), (6,488421,28648), (16,622527,28632), (15,606393,28625), (15,606405,28617), (6,492525,28600)] ++
    [(5,493533,28565), (6,492537,28536), (5,493563,28491), (16,624585,28408), (21,624585,28377), (15,612567,28345), (5,495591,28341), (15,612579,28281), (5,495621,28267), (9,624585,28152), (14,506931,27640), (15,639225,27636), (15,639321,27609), (13,522009,27605), (1,741429,27591), (15,641283,27580), (5,526461,27549), (15,641379,27385), (5,524403,27381), (13,526125,27325)] ++
    [(1,751719,27199), (14,506943,26616), (15,639249,26602), (15,639333,26585), (13,522033,26571), (1,741441,26567), (15,641307,26490), (5,526491,26459), (15,641391,26361), (5,524433,26347), (13,526149,26235), (1,751731,26175), (7,658041,25596), (7,658065,25594), (7,658191,25593), (1,790695,25575), (1,790821,25559), (1,790833,25551), (1,794811,25407), (1,794937,25279)] ++
    [(1,794949,25215), (10,605961,24560), (10,605979,24552), (10,606063,24536), (9,610077,24504), (9,610095,24440), (9,610179,24312), (4,723663,24056), (10,622425,23544), (10,622443,22520), (10,622527,20472), (9,605961,16368), (9,605979,16360), (9,606063,16344), (10,610077,16312), (10,610095,16248), (10,610179,16120), (4,727779,15864), (10,624483,15352), (10,624501,14328)] ++
    [(10,624585,12280), (4,742185,8184)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
lemma step2_cert_8_4 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (4 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 4) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 4 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 4 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,695331,478), (0,637791,7213), (0,521673,10899), (0,522873,5490), (0,521691,9805), (0,521499,13093), (0,523329,3299), (0,637305,14366), (0,522843,6572), (0,694995,883), (0,637371,13363), (0,695115,749), (0,521991,9836), (0,523041,3313), (0,523161,5459), (0,521961,10930), (0,523143,6541), (0,521799,13097), (0,694929,926), (0,637491,11309)] ++
    [(0,694449,734), (0,695415,493), (0,695409,499), (0,694947,862), (0,694383,947), (0,695121,755), (0,694407,877), (0,694971,941), (0,637707,7198), (0,637785,7219), (0,636825,11294), (0,637497,11315), (0,637323,13342), (0,636783,13357), (0,637347,14381), (0,636759,14387), (0,523209,5462), (0,522825,5466), (0,523185,6542), (0,522801,6556)] ++
    [(0,523335,3301), (0,523035,3305), (0,521649,9806), (0,522033,9820), (0,521625,10902), (0,522009,10906), (0,521505,13091), (0,521793,13105), (0,800025,1467), (0,797337,1529), (0,797211,1530), (0,800613,1711), (0,798513,1767), (0,797505,1774), (0,800571,1823), (0,798555,1879), (0,797673,1885), (0,800037,2429), (0,797343,2553), (0,797199,2556)] ++
    [(0,800625,2679), (0,798519,2791), (0,797493,2806), (0,798567,2959), (0,797685,2971), (0,799995,4350), (0,797259,4602), (0,797241,4604), (0,798603,4951), (0,797577,4981), (0,798609,5007), (0,797601,5035), (0,768525,7289), (0,768399,7290), (0,768531,7353), (0,768387,7356), (0,768447,7482), (0,768429,7484), (0,797847,8942), (0,797829,8950)] ++
    [(0,798015,9053), (0,797871,9077), (0,798021,9115), (0,797895,9131), (0,769701,11367), (0,768693,11374), (0,769707,11431), (0,768681,11446), (0,769035,11822), (0,769017,11830), (0,769743,13399), (0,768861,13405), (0,769791,13591), (0,768765,13621), (0,769203,13853), (0,769059,13877), (0,769755,14479), (0,768873,14491), (0,769797,14607), (0,768789,14635)] ++
    [(0,769209,14875), (0,769083,14891), (0,800577,2847), (0,800667,4727), (0,800661,4783), (0,800289,8446), (0,800373,8573), (0,800367,8635), (14,723609,32752), (14,723621,32744), (14,724197,32740), (14,724209,32738), (7,724635,32737), (14,723663,32728), (14,724239,32724), (7,724593,32722), (14,724335,32721), (7,724005,32716), (14,724257,32714), (14,724341,32713)] ++
    [(14,724545,32710), (14,724629,32709), (14,724635,32707), (6,711261,32696), (17,592185,32692), (13,709461,32682), (6,712143,32678), (13,709587,32665), (6,712227,32661), (10,710229,32651), (13,710175,32647), (6,711273,32632), (13,709455,32628), (17,592209,32618), (6,712155,32614), (13,709599,32601), (10,710223,32597), (6,712251,32587), (13,710187,32583), (6,711315,32504)] ++
    [(13,709539,32500), (13,709557,32490), (10,710139,32486), (17,592335,32473), (6,712323,32469), (6,712335,32459), (13,710229,32455), (10,709257,32248), (13,709833,32244), (13,709851,32234), (6,712491,32230), (13,709935,32217), (6,712617,32213), (6,712629,32203), (17,592923,32199), (6,740073,31736), (17,606591,31732), (13,723867,31722), (6,740955,31718), (13,723993,31705)] ++
    [(6,741039,31701), (10,724635,31691), (13,724581,31687), (5,740031,31612), (5,711225,31610), (5,740619,31606), (5,711813,31598), (5,740073,31484), (5,711309,31481), (5,740745,31477), (5,711981,31453), (5,740955,31222), (5,741039,31221), (5,712485,31207), (5,712569,31191), (6,740085,30712), (13,723861,30708), (17,606615,30698), (6,740967,30694), (13,724005,30681)] ++
    [(10,724629,30677), (6,741063,30667), (13,724593,30663), (5,711219,30652), (5,740037,30650), (5,711807,30646), (5,740625,30638), (5,740085,30458), (5,711315,30457), (5,740769,30443), (5,711999,30427), (5,740967,30190), (5,741063,30187), (5,712491,30183), (5,712587,30159), (6,740127,28664), (13,723945,28660), (13,723963,28650), (10,724545,28646), (17,606741,28633)] ++
    [(6,741135,28629), (6,741147,28619), (13,724635,28615), (5,711261,28604), (5,740121,28601), (5,711933,28597), (5,740793,28573), (5,711273,28538), (5,740127,28537), (5,711957,28523), (5,740811,28507), (5,741135,28125), (5,741147,28123), (5,712617,28119), (5,712629,28111), (10,723663,24568), (13,724239,24564), (13,724257,24554), (6,741303,24550), (13,724341,24537)] ++
    [(6,741429,24533), (6,741441,24523), (17,607329,24519), (5,712143,24502), (5,712227,24501), (5,741297,24487), (5,741381,24471), (5,712155,24430), (5,712251,24427), (5,741303,24423), (5,741399,24399), (5,712323,24285), (5,712335,24283), (5,741429,24279), (5,741441,24271), (9,723663,16376), (12,724239,16372), (12,724257,16362), (9,724545,16358), (12,724341,16345)] ++
    [(9,724629,16341), (9,724635,16331), (12,724635,16327)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
lemma step2_cert_8_5 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (5 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 3) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 3 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 3 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(0,800025,1467), (0,800625,2679), (0,793821,4574), (0,793191,9069), (0,797505,1774), (0,798567,2959), (0,797343,2553), (0,798555,1879), (0,793167,9139), (0,800289,8446), (0,793461,5037), (0,795963,17139), (0,795789,17246), (0,800571,1823), (0,797673,1885), (0,798519,2791), (0,797241,4604), (0,793851,1523), (0,797211,1530), (0,800613,1711)] ++
    [(0,793557,1773), (0,800037,2429), (0,793863,2541), (0,797493,2806), (0,797685,2971), (0,793377,2974), (0,793485,4979), (0,797577,4981), (0,797601,5035), (0,793233,8926), (0,797337,1529), (0,798513,1767), (0,793389,1886), (0,797199,2556), (0,793569,2803), (0,800577,2847), (0,799995,4350), (0,797259,4602), (0,800667,4727), (0,800661,4783)] ++
    [(0,798603,4951), (0,798609,5007), (0,800373,8573), (0,800367,8635), (0,797847,8942), (0,797829,8950), (0,798015,9053), (0,797871,9077), (0,798021,9115), (0,797895,9131), (0,796173,16862), (0,796257,16877), (0,796251,16883), (0,795291,17118), (0,795957,17133), (0,795249,17261), (0,795837,17267), (0,795771,17310), (0,795813,17325), (0,795225,17331)] ++
    [(16,711315,32760), (17,709833,32756), (15,709461,32754), (15,709587,32753), (15,709167,32748), (17,709851,32746), (15,709599,32745), (16,712491,32742), (15,710175,32741), (15,710187,32739), (15,709251,32732), (15,709557,32730), (17,709935,32729), (15,710133,32726), (16,712617,32725), (15,710229,32723), (15,709851,32718), (15,709935,32717), (16,712629,32715), (17,710229,32711)] ++
    [(17,716007,32700), (15,713577,32698), (15,713703,32697), (17,716595,32694), (17,716637,32693), (15,713871,32686), (15,714879,32679), (15,714039,32669), (15,714921,32663), (15,711225,32636), (17,716025,32634), (15,713715,32633), (15,711813,32630), (17,716613,32622), (17,716661,32619), (15,714891,32615), (15,714057,32603), (15,714939,32591), (16,718665,32574), (15,718407,32573)] ++
    [(15,718419,32571), (15,718995,32567), (15,719007,32559), (15,711309,32508), (15,713673,32506), (17,716109,32505), (15,711981,32501), (15,711999,32491), (17,716781,32477), (17,716787,32475), (15,715017,32471), (15,715023,32463), (15,718365,32446), (16,718791,32445), (15,718461,32443), (15,719037,32439), (15,719133,32415), (15,716025,32382), (15,716109,32381), (16,718803,32379)] ++
    [(15,719055,32367), (15,719139,32351), (17,718461,32319), (15,712485,32246), (15,712569,32245), (15,714555,32238), (15,712587,32235), (17,717285,32231), (15,714723,32221), (15,714729,32219), (17,717369,32215), (17,717375,32207), (15,718659,32190), (15,718743,32189), (16,719379,32183), (15,719343,32175), (15,719427,32159), (15,716613,32126), (15,718761,32123), (15,717285,32119)] ++
    [(16,719391,32111), (15,719433,32095), (17,719343,32063), (15,716781,31997), (15,716787,31995), (15,717369,31991), (15,717375,31983), (16,719433,31967), (17,719427,31935), (17,719433,31871)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
lemma step2_cert_8_6 :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (6 ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == 2) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 2 &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 2 := by
  intro badB addr digit7 forbidden7 zeroCount rowOK2 join free exactSize
  let rs : List (ℕ × ℕ × ℕ) :=
    [(21,742131,32764), (21,742143,32762), (21,742185,32761), (21,743307,32758), (21,743433,32757), (19,724635,32755), (21,743319,32750), (19,724341,32749), (21,743463,32747), (21,743655,32743), (19,724257,32734), (21,743529,32733), (21,743547,32731), (21,743823,32727), (21,743841,32719), (21,749481,32702), (21,749607,32701), (19,734925,32699), (21,750195,32695), (19,736101,32687)] ++
    [(19,736227,32671), (21,749493,32638), (19,732573,32637), (21,749637,32635), (19,734043,32631), (21,750225,32623), (19,736239,32607), (21,751887,32575), (19,732489,32510), (21,749703,32509), (21,749721,32507), (19,734169,32503), (19,734181,32495), (21,750393,32479), (21,752055,32447), (21,752073,32383), (19,733371,32254), (19,733581,32253), (19,733593,32251), (21,750879,32247)] ++
    [(21,750897,32239), (21,750981,32223), (21,752937,32191), (21,752955,32127), (21,753039,31999), (21,778293,31742), (21,778419,31741), (19,792549,31739), (21,779007,31735), (19,793725,31727), (19,793851,31711), (21,781065,31679), (19,799899,31615), (19,800025,31487), (19,800613,31231), (21,778305,30718), (19,775791,30717), (21,778449,30715), (19,777261,30711), (21,779037,30703)] ++
    [(19,793863,30687), (19,785493,30655), (21,781095,30591), (19,800037,30463), (19,800625,30207), (21,795105,29695), (19,775707,28670), (21,778515,28669), (21,778533,28667), (19,777387,28663), (19,777399,28655), (21,779205,28639), (19,785619,28607), (19,785631,28543), (21,781263,28415), (19,800667,28159), (21,795273,27647), (21,795291,26623), (19,776589,24574), (19,776799,24573)] ++
    [(19,776811,24571), (21,779691,24567), (21,779709,24559), (21,779793,24543), (19,786207,24511), (19,786219,24447), (19,786261,24319), (21,782145,24063), (21,796155,23551), (21,796173,22527), (21,796257,20479), (19,780705,16382), (19,780915,16381), (19,780927,16379), (19,782091,16375), (19,782103,16367), (19,782145,16351), (21,785865,16319), (21,785883,16255), (21,785967,16127)] ++
    [(21,786261,15871), (21,800271,15359), (21,800289,14335), (21,800373,12287), (21,800667,8191)]
  exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
lemma step2_cert_all (e k : ℕ)
    (he : e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8)
    (hklo : 2 * e ≤ 7 * k) (hkhi : k ≤ 6) (hke : k ≤ e) :
    let badB : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let addr (i j : ℕ) := j.choose 2 + i
    let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
    let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
      if j.val = 6 then decide (k ≤ i.val) else d.testBit (addr i.val j.val)
    let zeroCount : ℕ → ℕ → ℕ := Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))
    let rowOK2 (r : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := r
      if tag = 0 then
        decide ((∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) ∧
          ∀ i j : Fin 7, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit7 p i) (digit7 p j)).val * 9 + (max (digit7 p i) (digit7 p j)).val) = true →
            forbidden7 d i j = true)
      else
        let bi : ℕ := tag - 1
        let bm : ℕ := badB.getD bi 0
        decide (bi < 21) &&
        (zeroCount 15 d == e - k) &&
        decide (∀ i j : Fin 7, i < j → digit7 p i ≠ digit7 p j) &&
        decide (∀ i j : Fin 7, i < j →
          (!(forbidden7 d i j)) =
            bm.testBit (addr (min (digit7 p i) (digit7 p j)).val (max (digit7 p i) (digit7 p j)).val))
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK2 = true ∧
      exactSize 15 (e - k) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (e - k) := by
  rcases he with rfl | rfl | rfl | rfl
  · have : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact step2_cert_5_2
    · exact step2_cert_5_3
    · exact step2_cert_5_4
    · exact step2_cert_5_5
  · have : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact step2_cert_6_2
    · exact step2_cert_6_3
    · exact step2_cert_6_4
    · exact step2_cert_6_5
    · exact step2_cert_6_6
  · have : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact step2_cert_7_2
    · exact step2_cert_7_3
    · exact step2_cert_7_4
    · exact step2_cert_7_5
    · exact step2_cert_7_6
  · have : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact step2_cert_8_3
    · exact step2_cert_8_4
    · exact step2_cert_8_5
    · exact step2_cert_8_6

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
lemma step3_cert (r : Fin 21) :
    let badB : Fin 21 → ℕ := ![878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
    let badBe : Fin 21 → ℕ := ![8, 6, 7, 8, 8, 8, 8, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 6, 8, 7, 8]
    let B := badB r
    let q := 16 - badBe r
    let addr (i j : ℕ) := j.choose 2 + i
    let digit9 (p : ℕ) (i : Fin 9) : Fin 9 := ⟨p / 9 ^ i.val % 9, Nat.mod_lt _ (by decide)⟩
    let forbidden9 (d : ℕ) (i j : Fin 9) : Bool :=
      if j.val < 7 then !(B.testBit (addr i.val j.val)) else d.testBit (addr i.val j.val - 21)
    let rowOK3 (row : ℕ × ℕ × ℕ) : Bool :=
      let (tag, p, d) := row
      if tag = 0 then
        decide ((∃ i : Fin 9, p.testBit i.val = false) ∧ (∃ j : Fin 9, p.testBit j.val = true) ∧
          ∀ i j : Fin 9, i < j → p.testBit i.val ≠ p.testBit j.val → forbidden9 d i j = true)
      else
        decide ((∀ i j : Fin 9, i < j → digit9 p i ≠ digit9 p j) ∧
          ∀ i j : Fin 9, i < j →
            (2251801971660822 : ℕ).testBit ((min (digit9 p i) (digit9 p j)).val * 9 + (max (digit9 p i) (digit9 p j)).val) = true →
            forbidden9 d i j = true)
    let join (w a b : ℕ) := a % 2 ^ w ||| (b <<< w)
    let free : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun u rec mask =>
      let low := rec mask
      join (2 ^ u) low (if mask.testBit u then 0 else low))
    let exactSize : ℕ → ℕ → ℕ := Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
      join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all rowOK3 = true ∧
      exactSize 15 q &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 q := by
  intro badB badBe B q addr digit9 forbidden9 rowOK3 join free exactSize
  fin_cases r
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,367116804,9), (1,366538124,18), (1,364251476,36), (1,214061796,1152), (1,213483116,2304), (1,211196468,4608), (1,283374972,16448), (1,212148684,8320), (1,254669868,9216), (1,366526460,10), (1,367128468,17), (1,366537404,24), (1,352672164,7), (1,364258908,33)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,374715580,8), (1,374703916,16), (1,374966596,32), (1,375911140,64), (1,298188076,1024), (1,298176412,2048), (1,298439092,4096), (1,299383636,8192), (0,1,129), (0,2,258), (0,4,516)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,374715596,8), (1,374703932,16), (1,374966596,32), (1,375911372,64), (1,298188092,1024), (1,298176428,2048), (1,298439092,4096), (1,299383868,8192), (0,1,129), (0,6,774)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,374715820,8), (1,374704156,16), (1,374966596,32), (1,375911372,64), (1,298188316,1024), (1,298176652,2048), (1,298439092,4096), (1,299383868,8192), (0,7,903)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,375644484,16), (1,375539508,32), (1,376011828,64), (1,299116980,2048), (1,299012004,4096), (1,299484324,8192), (1,367115900,6), (1,214060892,768), (1,286888556,16385)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,375621156,8), (1,375644484,16), (1,375504516,32), (1,375976836,64), (1,299093652,1024), (1,299116980,2048), (1,298977012,4096), (1,299449332,8192), (0,1,129)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,367613820,5), (1,367562612,10), (1,367407028,48), (1,214558812,640), (1,214507604,1280), (1,214352020,6144), (1,365439692,68), (1,212384684,8704), (0,1,129), (1,284840820,16392), (1,367308596,18), (1,367413572,34), (1,212380148,9216), (1,214253588,2304), (1,214358564,4352), (1,214507532,1536)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,375306156,8), (1,375294492,16), (1,375504444,32), (1,375911140,64), (1,298778652,1024), (1,298766988,2048), (1,298976940,4096), (1,299383636,8192), (0,1,129), (0,2,258)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,375306156,8), (1,375294492,16), (1,375504444,32), (1,375911140,64), (1,298778652,1024), (1,298766988,2048), (1,298976940,4096), (1,299383636,8192), (0,3,387)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,376972580,8), (1,377001964,16), (1,377106932,32), (1,375911372,64), (1,300445076,1024), (1,300474460,2048), (1,300579428,4096), (1,299383868,8192), (0,1,129)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,375624972,4), (1,375627564,8), (1,375645060,16), (1,377106700,32), (1,376161916,64), (1,299097468,512), (1,299100060,1024), (1,299117556,2048), (1,300579196,4096), (0,1,129)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,375624972,4), (1,375627564,8), (1,375645060,16), (1,377106700,32), (1,376161916,64), (1,299097468,512), (1,299100060,1024), (1,299117556,2048), (0,3,387)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,375645060,16), (1,377095700,32), (1,376150916,64), (1,299117556,2048), (1,300568196,4096), (1,299623412,8192), (1,367115940,5), (1,214060932,640), (1,286888572,16386)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,375621084,8), (1,375644412,16), (1,377106700,32), (1,376161916,64), (1,299093580,1024), (1,299116908,2048), (1,300579196,4096), (1,299634412,8192), (0,1,129)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,376878852,4), (1,377038260,8), (1,377002372,16), (1,377106700,32), (1,376013180,64), (1,300351348,512), (1,300510756,1024), (1,300474868,2048), (1,367590420,3)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,376972564,8), (1,377001964,16), (1,377106700,32), (1,375911372,64), (1,300445060,1024), (1,300474460,2048), (1,300579196,4096), (1,299383868,8192), (0,1,129)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,377042148,4), (1,377044740,8), (1,377062236,16), (1,377106700,32), (1,376170644,64), (1,300514644,512), (1,300517236,1024), (1,300534732,2048), (0,1,129)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,376870604,1), (1,376975588,2), (1,376870828,4), (1,376972564,8), (1,376885732,16), (1,377106700,32), (1,300343100,128), (1,300448084,256), (1,300343324,512), (1,300445060,1024), (1,300358228,2048)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,376978316,1), (1,376995836,2), (1,376870828,4), (1,376979044,8), (1,377002372,16), (1,377106700,32), (1,300450812,128), (1,300468332,256), (1,300343324,512)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,376970396,1), (1,376970404,2), (1,376970692,4), (1,376972564,8), (1,376885732,16), (1,377106700,32), (1,300442892,128), (1,300442900,256), (1,300443188,512), (1,300445060,1024)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,377041964,1), (1,377036172,2), (1,377042148,4), (1,376972564,8), (1,377001964,16), (1,377106700,32), (1,300514460,128), (1,300508668,256), (1,300514644,512)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

lemma badB_card (r : Fin 21) :
    ((Finset.range 21).filter (fun t => ((![878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960] : Fin 21 → ℕ) r).testBit t = true)).card =
      (![8, 6, 7, 8, 8, 8, 8, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 6, 8, 7, 8] : Fin 21 → ℕ) r := by
  fin_cases r <;> decide +kernel

lemma badB_le_16 (r : Fin 21) : (![8, 6, 7, 8, 8, 8, 8, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 6, 8, 7, 8] : Fin 21 → ℕ) r ≤ 16 := by
  fin_cases r <;> decide

lemma badB_getD (idx : ℕ) (h : idx < 21) :
    ([878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960] : List ℕ).getD idx 0 = (![878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960] : Fin 21 → ℕ) ⟨idx, h⟩ := by
  interval_cases idx <;> rfl

lemma step3_embed (r : Fin 21) (G : SimpleGraph (Fin 9)) (conn : G.Connected)
    (edges : G.edgeSet.ncard = 16)
    (hsub : ∀ i j : Fin 7, i < j →
      (G.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔
        ((![878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960] : Fin 21 → ℕ) r).testBit (j.val.choose 2 + i.val) = true)) :
    ∃ e : Fin 9 ↪ Fin 9, ∀ i j, G.Adj i j →
      (2251801971660822 : ℕ).testBit ((min (e i) (e j)).val * 9 + (max (e i) (e j)).val) = false := by
  let badB : Fin 21 → ℕ := ![878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
  let badBe : Fin 21 → ℕ := ![8, 6, 7, 8, 8, 8, 8, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 6, 8, 7, 8]
  let B := badB r
  let eB := badBe r
  let q := 16 - eB
  let addr (i j : ℕ) := j.choose 2 + i
  let digit9 (p : ℕ) (i : Fin 9) : Fin 9 := ⟨p / 9 ^ i.val % 9, Nat.mod_lt _ (by decide)⟩
  let forbidden9 (d : ℕ) (i j : Fin 9) : Bool :=
    if j.val < 7 then !(B.testBit (addr i.val j.val)) else d.testBit (addr i.val j.val - 21)
  let rowOK3 (row : ℕ × ℕ × ℕ) : Bool :=
    let (tag, p, d) := row
    if tag = 0 then
      decide ((∃ i : Fin 9, p.testBit i.val = false) ∧ (∃ j : Fin 9, p.testBit j.val = true) ∧
        ∀ i j : Fin 9, i < j → p.testBit i.val ≠ p.testBit j.val → forbidden9 d i j = true)
    else
      decide ((∀ i j : Fin 9, i < j → digit9 p i ≠ digit9 p j) ∧
        ∀ i j : Fin 9, i < j →
          (2251801971660822 : ℕ).testBit ((min (digit9 p i) (digit9 p j)).val * 9 + (max (digit9 p i) (digit9 p j)).val) = true →
          forbidden9 d i j = true)
  obtain ⟨X, hXlt, hXbits, hXcount⟩ := SmallCover.Seven.encoding_spec G
  have hlowbit : ∀ t < 21, X.testBit t = B.testBit t := by
    intro t ht
    obtain ⟨i, j, hij, rfl⟩ := addr_surj_21 t ht
    have h1 := hXbits ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
    have h2 := hsub i j hij
    cases hx : X.testBit (j.val.choose 2 + i.val) <;>
      cases hb : B.testBit (j.val.choose 2 + i.val) <;> simp_all [B, badB]
  have hlowcard : ((Finset.range 21).filter fun t => X.testBit t = true).card = eB := by
    have heq : (Finset.range 21).filter (fun t => X.testBit t = true) =
        (Finset.range 21).filter (fun t => B.testBit t = true) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range]
      by_cases ht : t < 21
      · simp [ht, hlowbit t ht]
      · simp [ht]
    rw [heq]
    exact badB_card r
  have h36 : ((Finset.range 36).filter fun t => X.testBit t = true).card = 16 :=
    hXcount.symm.trans edges
  let y := X >>> 21
  have hylt : y < 2 ^ 15 := by
    dsimp only [y]
    rw [Nat.shiftRight_eq_div_pow]
    have hXlt' : X < 2 ^ 15 * 2 ^ 21 := by
      have h36c : Nat.choose 9 2 = 15 + 21 := by decide
      rw [h36c, Nat.pow_add] at hXlt
      exact hXlt
    exact Nat.div_lt_of_lt_mul hXlt'
  have hycard : ((Finset.range 15).filter fun t => y.testBit t = true).card = q :=
    high_count_mask_15 X eB (badB_le_16 r) hlowcard h36
  obtain ⟨rs, hvalid, hcov⟩ := step3_cert r
  obtain ⟨d, hd, havoid⟩ := SmallCover.Seven.covers_spec 15 q y (rs.map (fun row => row.2.2)) hylt hycard hcov
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hd
  have hok : rowOK3 row = true := List.all_eq_true.mp hvalid row hrow
  obtain ⟨tag, p, d⟩ := row
  have habsent {i j : Fin 9} (hij : i < j) (hG : G.Adj i j) : forbidden9 d i j = false := by
    dsimp only [forbidden9]
    split
    next hj7 =>
      have hi7 : i.val < 7 := lt_trans hij hj7
      have hB : B.testBit (j.val.choose 2 + i.val) = true := (hsub ⟨i.val, hi7⟩ ⟨j.val, hj7⟩ hij).mp hG
      dsimp only [addr]
      simp [hB]
    next hj7 =>
      dsimp only [addr]
      have hge := addr_ge_21 (i := i) (j := j) hj7
      have hlt := addr_lt_36 hij
      have hidx : j.val.choose 2 + i.val - 21 < 15 := by omega
      have hbit : y.testBit (j.val.choose 2 + i.val - 21) = true := by
        dsimp only [y]
        rw [Nat.testBit_shiftRight, show 21 + (j.val.choose 2 + i.val - 21) = j.val.choose 2 + i.val by omega]
        exact (hXbits i j hij).mpr hG
      exact havoid _ hidx hbit
  by_cases hcut : tag = 0
  · simp only [rowOK3, hcut, if_true, decide_eq_true_eq] at hok
    obtain ⟨h0, h1, hmask⟩ := hok
    obtain ⟨i, j, hG, hne⟩ := SmallCover.Seven.seven_connected_cut conn (fun z : Fin 9 => p.testBit z.val) h0 h1
    exfalso
    rcases lt_or_gt_of_ne hG.ne with lt | gt
    · have := hmask i j lt hne
      simp [habsent lt hG] at this
    · have := hmask j i gt (Ne.symm hne)
      simp [habsent gt hG.symm] at this
  · simp only [rowOK3, hcut, if_false, decide_eq_true_eq] at hok
    obtain ⟨hinj, hm⟩ := hok
    let e : Fin 9 ↪ Fin 9 := ⟨digit9 p, fun i j eq => by
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact hinj i j lt eq
      · exact hinj j i gt eq.symm⟩
    refine ⟨e, ?_⟩
    have forward {i j : Fin 9} (lt : i < j) (hG : G.Adj i j) :
        (2251801971660822 : ℕ).testBit ((min (e i) (e j)).val * 9 + (max (e i) (e j)).val) = false := by
      cases bit : (2251801971660822 : ℕ).testBit ((min (e i) (e j)).val * 9 + (max (e i) (e j)).val) with
      | false => rfl
      | true =>
        have h := hm i j lt bit
        simp [habsent lt hG] at h
    intro i j hG
    rcases lt_or_gt_of_ne hG.ne with lt | gt
    · exact forward lt hG
    · simpa only [min_comm (e j) (e i), max_comm (e j) (e i)] using forward gt hG.symm

set_option maxRecDepth 64000 in
lemma step2_classify (H : SimpleGraph (Fin 7)) (e : ℕ)
    (he : e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8) (hcard : H.edgeSet.ncard = e) :
    (∃ e7 : Fin 7 ↪ Fin 7, ∀ i j, H.Adj i j →
      (2251801971660822 : ℕ).testBit ((min (e7 i) (e7 j)).val * 9 + (max (e7 i) (e7 j)).val) = false) ∨
    (∃ (r : Fin 21) (q : Equiv.Perm (Fin 7)), ∀ i j : Fin 7, i < j →
      (H.Adj (q i) (q j) ↔ ((![878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960] : Fin 21 → ℕ) r).testBit (j.val.choose 2 + i.val) = true)) := by
  classical
  obtain ⟨w, _, hwmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 7)) (fun v => H.degree v) Finset.univ_nonempty
  have hsum : ∑ v : Fin 7, H.degree v = 2 * e := by
    rw [H.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard, hcard]
  have hmax_ge : 2 * e ≤ 7 * H.degree w := by
    have hle : ∑ v : Fin 7, H.degree v ≤ ∑ _v : Fin 7, H.degree w :=
      Finset.sum_le_sum (fun v _ => hwmax v (Finset.mem_univ v))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  let σ : Equiv.Perm (Fin 7) := Equiv.swap (Fin.last 6) w
  let H₀ := H.comap σ
  obtain ⟨τ, kfin, hτlast, hτnorm⟩ := SmallEight.normalize_last (n := 6) H₀
  let π : Equiv.Perm (Fin 7) := τ.trans σ
  let H₁ := H.comap π
  have hH₁_eq : H₁ = H₀.comap τ := rfl
  let iso : H₁ ≃g H := SimpleGraph.Iso.comap π H
  have hcard₁ : H₁.edgeSet.ncard = e := by
    have h := iso.card_edgeFinset_eq
    simp only [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] at h
    exact h.trans hcard
  have hnorm₁ : ∀ i : Fin 6, H₁.Adj i.castSucc (Fin.last 6) ↔ i.val < kfin.val := by
    intro i
    change H₀.Adj (τ i.castSucc) (τ (Fin.last 6)) ↔ i.val < kfin.val
    exact hτnorm i
  have hk_eq_deg : kfin.val = H.degree w := by
    have hdeg₁ : H₁.degree (Fin.last 6) = H.degree w := by
      have h1 := iso.degree_eq (Fin.last 6)
      have h2 : iso (Fin.last 6) = w := by
        change σ (τ (Fin.last 6)) = w
        rw [hτlast]
        simp [σ]
      have hdeg : ∀ a b : Fin 7, a = b → H.degree a = H.degree b := by rintro a _ rfl; rfl
      exact h1.symm.trans (hdeg _ _ h2)
    have hnb : H₁.neighborFinset (Fin.last 6) =
        Finset.univ.filter (fun x : Fin 7 => x.val < kfin.val) := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hx : x = Fin.last 6
      · subst x
        have : ¬ (6 < kfin.val) := by have := kfin.isLt; omega
        simp [this]
      · have hx6 : x.val < 6 := by have := x.isLt; have : x.val ≠ 6 := fun h => hx (Fin.ext h); omega
        have hxcast : (⟨x.val, hx6⟩ : Fin 6).castSucc = x := Fin.ext rfl
        rw [H₁.adj_comm, ← hxcast]
        exact hnorm₁ ⟨x.val, hx6⟩
    have hcard_nb : (Finset.univ.filter (fun x : Fin 7 => x.val < kfin.val)).card = kfin.val := by
      let f : Fin kfin.val → Fin 7 := fun i => ⟨i.val, lt_trans i.isLt kfin.isLt⟩
      have himg : (Finset.univ : Finset (Fin kfin.val)).image f =
          Finset.univ.filter (fun x : Fin 7 => x.val < kfin.val) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Fin.ext_iff, f]
        constructor
        · rintro ⟨i, hi⟩; rw [← hi]; exact i.isLt
        · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa [f, Fin.ext_iff] using h)),
        Finset.card_univ, Fintype.card_fin]
    rw [← hdeg₁, ← H₁.card_neighborFinset_eq_degree, hnb, hcard_nb]
  have hklo : 2 * e ≤ 7 * kfin.val := by rw [hk_eq_deg]; exact hmax_ge
  have hkhi : kfin.val ≤ 6 := Nat.lt_succ_iff.mp kfin.isLt
  have hke : kfin.val ≤ e := by
    have hle : H.degree w ≤ H.edgeFinset.card := by
      rw [← H.card_incidenceFinset_eq_degree]
      exact Finset.card_le_card (H.incidenceFinset_subset w)
    rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard, hcard] at hle
    omega
  obtain ⟨x, _, hxbits, hxcount⟩ := SmallCover.Seven.encoding_spec H₁
  have hcutbit (i : ℕ) (hi : i < 6) : x.testBit (15 + i) = decide (i < kfin.val) := by
    have hit := (hxbits _ _ (Fin.castSucc_lt_last (⟨i, hi⟩ : Fin 6))).trans (hnorm₁ ⟨i, hi⟩)
    change x.testBit (15 + i) = true ↔ i < kfin.val at hit
    cases hb : x.testBit (15 + i)
    · have hnot : ¬ (i < kfin.val) := fun h => by have := hit.mpr h; simp [hb] at this
      simp [hnot]
    · have hlt : i < kfin.val := hit.mp hb
      simp [hlt]
  have hqty : ((Finset.range 21).filter fun i => x.testBit i = true).card = e :=
    hxcount.symm.trans hcard₁
  let z := x % 2 ^ 15
  have hzlt : z < 2 ^ 15 := Nat.mod_lt _ (by decide)
  have hzcard := low_count_mask_15 x e kfin.val hkhi hke hcutbit hqty
  let badBList : List ℕ := [878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960]
  let addr (i j : ℕ) := j.choose 2 + i
  let digit7 (p : ℕ) (i : Fin 7) : Fin 7 := ⟨p / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩
  let forbidden7 (d : ℕ) (i j : Fin 7) : Bool :=
    if j.val = 6 then decide (kfin.val ≤ i.val) else d.testBit (addr i.val j.val)
  obtain ⟨rs, hvalid, hcov⟩ := step2_cert_all e kfin.val he hklo hkhi hke
  obtain ⟨d, hd, havoid⟩ := SmallCover.Seven.covers_spec 15 (e - kfin.val) z (rs.map (fun r => r.2.2)) hzlt hzcard hcov
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hd
  have hok := List.all_eq_true.mp hvalid row hrow
  obtain ⟨tag, p, d⟩ := row
  by_cases htag : tag = 0
  · left
    simp only [htag, ↓reduceIte, decide_eq_true_eq] at hok
    obtain ⟨hinj, hm⟩ := hok
    have habsent {i j : Fin 7} (hij : i < j) (hH : H₁.Adj i j) : forbidden7 d i j = false := by
      dsimp only [forbidden7]
      split
      next hj6 =>
        have hi6 : i.val < 6 := lt_of_lt_of_eq hij hj6
        have hjlast : j = Fin.last 6 := Fin.ext hj6
        have hlt := (hnorm₁ ⟨i.val, hi6⟩).mp (hjlast ▸ hH)
        simpa only [decide_eq_false_iff_not, not_le] using hlt
      next hj6 =>
        have h15 := addr_lt_15 hij hj6
        exact havoid _ h15 (by simpa only [z, addr, low_bit_15 _ _ h15] using (hxbits i j hij).mpr hH)
    let e₁ : Fin 7 ↪ Fin 7 := ⟨digit7 p, fun i j eq => by
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact hinj i j lt eq
      · exact hinj j i gt eq.symm⟩
    have forward {i j : Fin 7} (lt : i < j) (hH : H₁.Adj i j) :
        (2251801971660822 : ℕ).testBit ((min (e₁ i) (e₁ j)).val * 9 + (max (e₁ i) (e₁ j)).val) = false := by
      cases bit : (2251801971660822 : ℕ).testBit ((min (e₁ i) (e₁ j)).val * 9 + (max (e₁ i) (e₁ j)).val) with
      | false => rfl
      | true =>
        have h : forbidden7 d i j = true := hm i j lt bit
        simp [habsent lt hH] at h
    refine ⟨π.symm.toEmbedding.trans e₁, fun i j hG => ?_⟩
    have hH₁ : H₁.Adj (π.symm i) (π.symm j) := by
      change H.Adj (π (π.symm i)) (π (π.symm j))
      simpa using hG
    change (2251801971660822 : ℕ).testBit
      ((min (e₁ (π.symm i)) (e₁ (π.symm j))).val * 9 + (max (e₁ (π.symm i)) (e₁ (π.symm j))).val) = false
    rcases lt_or_gt_of_ne hH₁.ne with lt | gt
    · exact forward lt hH₁
    · simpa only [min_comm (e₁ (π.symm j)) (e₁ (π.symm i)), max_comm (e₁ (π.symm j)) (e₁ (π.symm i))] using
        forward gt hH₁.symm
  · right
    simp only [htag, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨⟨hbi, hzc⟩, hinj⟩, hiso⟩ := hok
    have hdcard : ((Finset.range 15).filter (fun t => d.testBit t = false)).card = e - kfin.val :=
      (zeroCount_eq_card 15 d).symm.trans hzc
    have hzeq := bit_eq_not_of_avoid z d (e - kfin.val) hzcard hdcard havoid
    have hqinj : Function.Injective (digit7 p) := fun i j eq => by
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact hinj i j lt eq
      · exact hinj j i gt eq.symm
    let q : Equiv.Perm (Fin 7) := Equiv.ofBijective (digit7 p) (Finite.injective_iff_bijective.mp hqinj)
    let rfin : Fin 21 := ⟨tag - 1, hbi⟩
    have hbm : badBList.getD (tag - 1) 0 = (![878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960] : Fin 21 → ℕ) rfin :=
      badB_getD (tag - 1) hbi
    have hH₁_iff : ∀ a b : Fin 7, a < b →
        (H₁.Adj a b ↔ ((![878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960] : Fin 21 → ℕ) rfin).testBit
          ((max (q a) (q b)).val.choose 2 + (min (q a) (q b)).val) = true) := by
      intro a b hab
      have hspec : (!(forbidden7 d a b)) = (badBList.getD (tag - 1) 0).testBit
          ((max (q a) (q b)).val.choose 2 + (min (q a) (q b)).val) := hiso a b hab
      rw [hbm] at hspec
      dsimp only [forbidden7] at hspec
      by_cases hb6 : b.val = 6
      · have ha6 : a.val < 6 := lt_of_lt_of_eq hab hb6
        have hblast : b = Fin.last 6 := Fin.ext hb6
        have h1 : H₁.Adj a b ↔ a.val < kfin.val := by
          rw [hblast]; exact hnorm₁ ⟨a.val, ha6⟩
        simp only [hb6, ↓reduceIte] at hspec
        have hneg : (!decide (kfin.val ≤ a.val)) = decide (a.val < kfin.val) := by
          by_cases hlt : a.val < kfin.val
          · have hge : ¬ (kfin.val ≤ a.val) := by omega
            simp [hlt, hge]
          · have hge : kfin.val ≤ a.val := by omega
            simp [hlt, hge]
        rw [hneg] at hspec
        rw [h1, ← hspec, decide_eq_true_eq]
      · have h15 := addr_lt_15 hab hb6
        have h1 : H₁.Adj a b ↔ x.testBit (b.val.choose 2 + a.val) = true := (hxbits a b hab).symm
        have h2 : x.testBit (b.val.choose 2 + a.val) = (!d.testBit (b.val.choose 2 + a.val)) := by
          rw [← low_bit_15 x _ h15]
          exact hzeq _ h15
        simp only [hb6, ↓reduceIte, addr] at hspec
        rw [h1, h2, hspec]
    refine ⟨rfin, q.symm.trans π, fun i j hij => ?_⟩
    change H₁.Adj (q.symm i) (q.symm j) ↔ _
    rcases lt_or_gt_of_ne (q.symm.injective.ne hij.ne) with hlt | hgt
    · have h := hH₁_iff (q.symm i) (q.symm j) hlt
      simpa only [Equiv.apply_symm_apply, max_eq_right hij.le, min_eq_left hij.le] using h
    · have h := hH₁_iff (q.symm j) (q.symm i) hgt
      rw [H₁.adj_comm]
      simpa only [Equiv.apply_symm_apply, max_eq_left hij.le, min_eq_right hij.le] using h

lemma exists_two_drop (G : SimpleGraph (Fin 9)) [DecidableRel G.Adj] (conn : G.Connected) (edges : G.edgeSet.ncard = 16) :
    ∃ u v : Fin 9, u ≠ v ∧
      8 ≤ G.degree u + G.degree v - (if G.Adj u v then 1 else 0) := by
  have hsum : ∑ x : Fin 9, G.degree x = 32 := by
    rw [G.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard, edges]
  have hpos : ∀ x : Fin 9, 1 ≤ G.degree x := by
    intro x
    have h0 : ∃ a : Fin 9, decide (a = x) = false := by
      by_cases hx : x = 0
      · exact ⟨1, by simp [hx]⟩
      · exact ⟨0, by simp [Ne.symm hx]⟩
    have h1 : ∃ a : Fin 9, decide (a = x) = true := ⟨x, by simp⟩
    obtain ⟨a, b, hab, hne⟩ := SmallCover.Seven.seven_connected_cut conn (fun z => decide (z = x)) h0 h1
    by_cases ha : a = x
    · subst ha
      have : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨b, this⟩
    · have hb : b = x := by
        by_contra hb
        simp [ha, hb] at hne
      subst hb
      have : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hab.symm
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨a, this⟩
  obtain ⟨u, _, humax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 9)) (fun v => G.degree v) Finset.univ_nonempty
  have hdeg_le : ∀ x : Fin 9, G.degree x ≤ G.degree u := fun x => humax x (Finset.mem_univ x)
  have hdu_ge : 4 ≤ G.degree u := by
    have hle : ∑ x : Fin 9, G.degree x ≤ ∑ _x : Fin 9, G.degree u :=
      Finset.sum_le_sum (fun x _ => hdeg_le x)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  have hdu_le : G.degree u ≤ 8 := by
    have := G.degree_lt_card_verts u
    simp only [Fintype.card_fin] at this
    omega
  have hcases : G.degree u = 4 ∨ G.degree u = 5 ∨ G.degree u = 6 ∨ G.degree u = 7 ∨ G.degree u = 8 := by omega
  rcases hcases with hdu4 | hdu5 | hdu6 | hdu7 | hdu8
  · let S : Finset (Fin 9) := Finset.univ.filter (fun x => G.degree x = 4)
    have hScard : 5 ≤ S.card := by
      have h1 : ∑ x ∈ S, G.degree x = 4 * S.card := by
        calc ∑ x ∈ S, G.degree x = ∑ _x ∈ S, 4 :=
              Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
          _ = 4 * S.card := by simp [mul_comm]
      have h2 : ∑ x ∈ Finset.univ \ S, G.degree x ≤ 3 * (Finset.univ \ S).card := by
        calc ∑ x ∈ Finset.univ \ S, G.degree x ≤ ∑ _x ∈ Finset.univ \ S, 3 := by
              refine Finset.sum_le_sum (fun x hx => ?_)
              have hnot : G.degree x ≠ 4 := by
                intro h4; exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h4⟩)
              have hle := hdeg_le x
              omega
          _ = 3 * (Finset.univ \ S).card := by simp [mul_comm]
      have hpart : ∑ x ∈ Finset.univ \ S, G.degree x + ∑ x ∈ S, G.degree x = 32 := by
        rw [Finset.sum_sdiff (Finset.subset_univ S), hsum]
      have hcpart : S.card + (Finset.univ \ S).card = 9 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
        have : S.card ≤ 9 := by simpa using Finset.card_le_univ S
        omega
      omega
    have hSlt9 : S.card < 9 := by
      by_contra hge
      have hS9 : S = Finset.univ := Finset.eq_univ_of_card S (by
        rw [Fintype.card_fin]
        have : S.card ≤ 9 := by simpa using Finset.card_le_univ S
        omega)
      have : ∑ x : Fin 9, G.degree x = 36 := by
        rw [← hS9]
        calc ∑ x ∈ S, G.degree x = ∑ _x ∈ S, 4 :=
              Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
          _ = 4 * S.card := by simp [mul_comm]
          _ = 36 := by rw [hS9]; decide
      omega
    by_contra! hbad
    have hclique : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b := by
      intro a ha b hb hne
      by_contra hno
      have hda := (Finset.mem_filter.mp ha).2
      have hdb := (Finset.mem_filter.mp hb).2
      have := hbad a b hne
      simp [hno, hda, hdb] at this
    have h0 : ∃ a : Fin 9, decide (a ∈ S) = false := by
      have hne : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
        omega)
      obtain ⟨a, ha⟩ := hne
      exact ⟨a, by simp [(Finset.mem_sdiff.mp ha).2]⟩
    have h1 : ∃ a : Fin 9, decide (a ∈ S) = true := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact ⟨a, by simp [ha]⟩
    obtain ⟨a, b, hab, hne⟩ := SmallCover.Seven.seven_connected_cut conn (fun z => decide (z ∈ S)) h0 h1
    have hcut_in : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S := by
      intro x hx y hxy
      have hsub : S.erase x ⊆ G.neighborFinset x := by
        intro z hz
        obtain ⟨hzne, hzS⟩ := Finset.mem_erase.mp hz
        exact (G.mem_neighborFinset x z).mpr (hclique x hx z hzS hzne.symm)
      have hcard_er : (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hx
      have hdegx : (G.neighborFinset x).card = 4 := by
        rw [G.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hx).2]
      have hS5 : S.card = 5 := by
        have := Finset.card_le_card hsub
        omega
      have heq : S.erase x = G.neighborFinset x :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hy : y ∈ S.erase x := heq ▸ (G.mem_neighborFinset x y).mpr hxy
      exact (Finset.mem_erase.mp hy).2
    by_cases ha : a ∈ S
    · have hb : b ∈ S := hcut_in a ha b hab
      simp [ha, hb] at hne
    · have hb : b ∈ S := by
        by_contra hb
        simp [ha, hb] at hne
      have : a ∈ S := hcut_in b hb a hab.symm
      exact ha this
  · let N := G.neighborFinset u
    let M := (Finset.univ.erase u) \ N
    have hNsub : N ⊆ Finset.univ.erase u := fun x hx =>
      Finset.mem_erase.mpr ⟨(G.mem_neighborFinset u x).mp hx |>.ne.symm, Finset.mem_univ x⟩
    have hNcard : N.card = 5 := by rw [G.card_neighborFinset_eq_degree, hdu5]
    have hMcard : M.card = 3 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNsub, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
        Fintype.card_fin, hNcard]
    by_cases hM3 : ∃ v ∈ M, 3 ≤ G.degree v
    · obtain ⟨v, hvM, hdv⟩ := hM3
      obtain ⟨hver, hvN⟩ := Finset.mem_sdiff.mp hvM
      have hne : u ≠ v := (Finset.mem_erase.mp hver).1.symm
      have hno : ¬ G.Adj u v := fun h => hvN ((G.mem_neighborFinset u v).mpr h)
      exact ⟨u, v, hne, by simp [hno, hdu5]; omega⟩
    · push Not at hM3
      have hMsum : ∑ v ∈ M, G.degree v ≤ 6 := by
        calc ∑ v ∈ M, G.degree v ≤ ∑ _v ∈ M, 2 := Finset.sum_le_sum (fun v hv => by have := hM3 v hv; omega)
          _ = 2 * M.card := by simp [mul_comm]
          _ = 6 := by rw [hMcard]
      have hsplit : ∑ v ∈ M, G.degree v + ∑ v ∈ N, G.degree v + G.degree u = 32 := by
        have h1 : ∑ v ∈ M, G.degree v + ∑ v ∈ N, G.degree v = ∑ v ∈ Finset.univ.erase u, G.degree v :=
          Finset.sum_sdiff hNsub
        have h2 : ∑ v ∈ Finset.univ.erase u, G.degree v + G.degree u = ∑ v : Fin 9, G.degree v :=
          Finset.sum_erase_add _ _ (Finset.mem_univ u)
        omega
      have hNsum : 21 ≤ ∑ v ∈ N, G.degree v := by omega
      have hN5 : ∃ v ∈ N, 5 ≤ G.degree v := by
        by_contra! hlt
        have : ∑ v ∈ N, G.degree v ≤ 20 := by
          calc ∑ v ∈ N, G.degree v ≤ ∑ _v ∈ N, 4 := Finset.sum_le_sum (fun v hv => by have := hlt v hv; omega)
            _ = 4 * N.card := by simp [mul_comm]
            _ = 20 := by rw [hNcard]
        omega
      obtain ⟨v, hvN, hdv⟩ := hN5
      have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp hvN
      exact ⟨u, v, hadj.ne, by simp [hadj, hdu5]; omega⟩
  · let N := G.neighborFinset u
    let M := (Finset.univ.erase u) \ N
    have hNsub : N ⊆ Finset.univ.erase u := fun x hx =>
      Finset.mem_erase.mpr ⟨(G.mem_neighborFinset u x).mp hx |>.ne.symm, Finset.mem_univ x⟩
    have hNcard : N.card = 6 := by rw [G.card_neighborFinset_eq_degree, hdu6]
    have hMcard : M.card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNsub, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
        Fintype.card_fin, hNcard]
    by_cases hM2 : ∃ v ∈ M, 2 ≤ G.degree v
    · obtain ⟨v, hvM, hdv⟩ := hM2
      obtain ⟨hver, hvN⟩ := Finset.mem_sdiff.mp hvM
      have hne : u ≠ v := (Finset.mem_erase.mp hver).1.symm
      have hno : ¬ G.Adj u v := fun h => hvN ((G.mem_neighborFinset u v).mpr h)
      exact ⟨u, v, hne, by simp [hno, hdu6]; omega⟩
    · push Not at hM2
      have hMsum : ∑ v ∈ M, G.degree v ≤ 2 := by
        calc ∑ v ∈ M, G.degree v ≤ ∑ _v ∈ M, 1 := Finset.sum_le_sum (fun v hv => by have := hM2 v hv; omega)
          _ = 1 * M.card := by simp [mul_comm]
          _ = 2 := by rw [hMcard]
      have hsplit : ∑ v ∈ M, G.degree v + ∑ v ∈ N, G.degree v + G.degree u = 32 := by
        have h1 : ∑ v ∈ M, G.degree v + ∑ v ∈ N, G.degree v = ∑ v ∈ Finset.univ.erase u, G.degree v :=
          Finset.sum_sdiff hNsub
        have h2 : ∑ v ∈ Finset.univ.erase u, G.degree v + G.degree u = ∑ v : Fin 9, G.degree v :=
          Finset.sum_erase_add _ _ (Finset.mem_univ u)
        omega
      have hNsum : 24 ≤ ∑ v ∈ N, G.degree v := by omega
      have hN4 : ∃ v ∈ N, 4 ≤ G.degree v := by
        by_contra! hlt
        have : ∑ v ∈ N, G.degree v ≤ 18 := by
          calc ∑ v ∈ N, G.degree v ≤ ∑ _v ∈ N, 3 := Finset.sum_le_sum (fun v hv => by have := hlt v hv; omega)
            _ = 3 * N.card := by simp [mul_comm]
            _ = 18 := by rw [hNcard]
        omega
      obtain ⟨v, hvN, hdv⟩ := hN4
      have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp hvN
      exact ⟨u, v, hadj.ne, by simp [hadj, hdu6]; omega⟩
  · let N := G.neighborFinset u
    let M := (Finset.univ.erase u) \ N
    have hNsub : N ⊆ Finset.univ.erase u := fun x hx =>
      Finset.mem_erase.mpr ⟨(G.mem_neighborFinset u x).mp hx |>.ne.symm, Finset.mem_univ x⟩
    have hNcard : N.card = 7 := by rw [G.card_neighborFinset_eq_degree, hdu7]
    have hMcard : M.card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNsub, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
        Fintype.card_fin, hNcard]
    obtain ⟨v, hvM⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
    obtain ⟨hver, hvN⟩ := Finset.mem_sdiff.mp hvM
    have hne : u ≠ v := (Finset.mem_erase.mp hver).1.symm
    have hno : ¬ G.Adj u v := fun h => hvN ((G.mem_neighborFinset u v).mpr h)
    have hdv := hpos v
    exact ⟨u, v, hne, by simp [hno, hdu7]; omega⟩
  · obtain ⟨v, hne⟩ : ∃ v : Fin 9, u ≠ v := by
      by_cases hu0 : u = 0
      · exact ⟨1, by simp [hu0]⟩
      · exact ⟨0, hu0⟩
    have hdv := hpos v
    exact ⟨u, v, hne, by by_cases hadj : G.Adj u v <;> simp [hadj, hdu8]; omega⟩

lemma sub7_card_le (G : SimpleGraph (Fin 9)) [DecidableRel G.Adj] (edges : G.edgeSet.ncard = 16)
    (hdrop : 8 ≤ G.degree (7 : Fin 9) + G.degree (8 : Fin 9) - (if G.Adj (7 : Fin 9) (8 : Fin 9) then 1 else 0)) :
    (G.comap (Fin.castLEEmb (by decide : 7 ≤ 9))).edgeSet.ncard ≤ 8 := by
  let ι : Fin 7 ↪ Fin 9 := Fin.castLEEmb (by decide : 7 ≤ 9)
  let H := G.comap ι
  let mapE : Sym2 (Fin 7) → Sym2 (Fin 9) := Sym2.map ι
  have hmap_inj : Function.Injective mapE := Sym2.map.injective ι.injective
  let E7 : Finset (Sym2 (Fin 9)) := H.edgeFinset.image mapE
  let I78 : Finset (Sym2 (Fin 9)) := G.incidenceFinset 7 ∪ G.incidenceFinset 8
  have hE7sub : E7 ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.inductionOn with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset] at he' ⊢
      exact he'
  have hIsub : I78 ⊆ G.edgeFinset :=
    Finset.union_subset (G.incidenceFinset_subset 7) (G.incidenceFinset_subset 8)
  have hdisj : Disjoint E7 I78 := by
    rw [Finset.disjoint_left]
    intro e he7 heI
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he7
    rcases Finset.mem_union.mp heI with h7 | h8
    · have hm : (7 : Fin 9) ∈ Sym2.map ι e' := (G.mem_incidenceFinset 7 _).mp h7 |>.2
      obtain ⟨x, _, hx⟩ := Sym2.mem_map.mp hm
      have hx7 : x.val = 7 := by simpa [ι, Fin.ext_iff] using hx
      have := x.isLt
      omega
    · have hm : (8 : Fin 9) ∈ Sym2.map ι e' := (G.mem_incidenceFinset 8 _).mp h8 |>.2
      obtain ⟨x, _, hx⟩ := Sym2.mem_map.mp hm
      have hx8 : x.val = 8 := by simpa [ι, Fin.ext_iff] using hx
      have := x.isLt
      omega
  have hinter : (G.incidenceFinset 7 ∩ G.incidenceFinset 8).card =
      if G.Adj (7 : Fin 9) (8 : Fin 9) then 1 else 0 := by
    by_cases hadj : G.Adj (7 : Fin 9) (8 : Fin 9)
    · have heq : G.incidenceFinset 7 ∩ G.incidenceFinset 8 = {s((7 : Fin 9), (8 : Fin 9))} := by
        ext e
        simp only [Finset.mem_inter, G.mem_incidenceFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, h7⟩, ⟨_, h8⟩⟩
          induction e using Sym2.inductionOn with
          | _ a b =>
            simp only [Sym2.mem_iff] at h7 h8
            rcases h7 with rfl | rfl <;> rcases h8 with h8 | h8
            · exact absurd h8 (by decide)
            · subst h8; rfl
            · subst h8; exact Sym2.eq_swap
            · exact absurd h8 (by decide)
        · rintro rfl
          exact ⟨⟨hadj, by simp⟩, ⟨hadj, by simp⟩⟩
      rw [if_pos hadj, heq, Finset.card_singleton]
    · have heq : G.incidenceFinset 7 ∩ G.incidenceFinset 8 = ∅ := by
        ext e
        simp only [Finset.mem_inter, G.mem_incidenceFinset, Finset.notMem_empty, iff_false]
        rintro ⟨⟨he, h7⟩, ⟨_, h8⟩⟩
        induction e using Sym2.inductionOn with
        | _ a b =>
          simp only [Sym2.mem_iff] at h7 h8
          rcases h7 with rfl | rfl <;> rcases h8 with h8 | h8
          · exact absurd h8 (by decide)
          · subst h8; exact hadj he
          · subst h8; exact hadj he.symm
          · exact absurd h8 (by decide)
      rw [if_neg hadj, heq, Finset.card_empty]
  have hIcard : I78.card = G.degree 7 + G.degree 8 - (if G.Adj (7 : Fin 9) (8 : Fin 9) then 1 else 0) := by
    have hu := Finset.card_union_add_card_inter (G.incidenceFinset 7) (G.incidenceFinset 8)
    rw [G.card_incidenceFinset_eq_degree, G.card_incidenceFinset_eq_degree, hinter] at hu
    dsimp only [I78]
    omega
  have hsum_le : E7.card + I78.card ≤ G.edgeFinset.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hE7sub hIsub)
  have hE7card : E7.card = H.edgeSet.ncard := by
    rw [Finset.card_image_of_injective _ hmap_inj, SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard]
  have hGcard : G.edgeFinset.card = 16 := by
    rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard, edges]
  change H.edgeSet.ncard ≤ 8
  omega

lemma lift_embed7 (G : SimpleGraph (Fin 9)) (e7 : Fin 7 ↪ Fin 7)
    (he7 : ∀ i j : Fin 7, G.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ →
      (2251801971660822 : ℕ).testBit ((min (e7 i) (e7 j)).val * 9 + (max (e7 i) (e7 j)).val) = false) :
    ∃ e : Fin 9 ↪ Fin 9, ∀ i j, G.Adj i j →
      (2251801971660822 : ℕ).testBit ((min (e i) (e j)).val * 9 + (max (e i) (e j)).val) = false := by
  let f : Fin 9 → Fin 9 := fun x =>
    if hx : x.val < 7 then ⟨(e7 ⟨x.val, hx⟩).val, by omega⟩ else x
  have hfinj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    split_ifs at hab with ha hb hb
    · have : e7 ⟨a.val, ha⟩ = e7 ⟨b.val, hb⟩ := Fin.ext (by simpa [Fin.ext_iff] using hab)
      have := e7.injective this
      exact Fin.ext (by simpa [Fin.ext_iff] using this)
    · have : (e7 ⟨a.val, ha⟩).val = b.val := by simpa [Fin.ext_iff] using hab
      omega
    · have : a.val = (e7 ⟨b.val, hb⟩).val := by simpa [Fin.ext_iff] using hab
      omega
    · exact hab
  refine ⟨⟨f, hfinj⟩, fun i j hij => ?_⟩
  change (2251801971660822 : ℕ).testBit ((min (f i) (f j)).val * 9 + (max (f i) (f j)).val) = false
  by_cases hi : i.val < 7
  · by_cases hj : j.val < 7
    · have h := he7 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
      have hfi : (f i).val = (e7 ⟨i.val, hi⟩).val := by simp [f, hi]
      have hfj : (f j).val = (e7 ⟨j.val, hj⟩).val := by simp [f, hj]
      have hmin : (min (f i) (f j)).val = (min (e7 ⟨i.val, hi⟩) (e7 ⟨j.val, hj⟩)).val := by
        by_cases hle : (f i).val ≤ (f j).val
        · have h1 : f i ≤ f j := hle
          have h2 : e7 ⟨i.val, hi⟩ ≤ e7 ⟨j.val, hj⟩ := by show (e7 _).val ≤ (e7 _).val; omega
          rw [min_eq_left h1, min_eq_left h2, hfi]
        · have h1 : f j ≤ f i := by show (f j).val ≤ (f i).val; omega
          have h2 : e7 ⟨j.val, hj⟩ ≤ e7 ⟨i.val, hi⟩ := by show (e7 _).val ≤ (e7 _).val; omega
          rw [min_eq_right h1, min_eq_right h2, hfj]
      have hmax : (max (f i) (f j)).val = (max (e7 ⟨i.val, hi⟩) (e7 ⟨j.val, hj⟩)).val := by
        by_cases hle : (f i).val ≤ (f j).val
        · have h1 : f i ≤ f j := hle
          have h2 : e7 ⟨i.val, hi⟩ ≤ e7 ⟨j.val, hj⟩ := by show (e7 _).val ≤ (e7 _).val; omega
          rw [max_eq_right h1, max_eq_right h2, hfj]
        · have h1 : f j ≤ f i := by show (f j).val ≤ (f i).val; omega
          have h2 : e7 ⟨j.val, hj⟩ ≤ e7 ⟨i.val, hi⟩ := by show (e7 _).val ≤ (e7 _).val; omega
          rw [max_eq_left h1, max_eq_left h2, hfi]
      rw [hmin, hmax]
      exact h
    · apply univ78 (f i) (f j)
      right
      simp [f, hj]
      omega
  · apply univ78 (f i) (f j)
    left
    simp [f, hi]
    omega

theorem nine_sparse (G : SimpleGraph (Fin 9)) (conn : G.Connected) (edges : G.edgeSet.ncard = 16) :
    ∃ m ∈ ([2251801971660822] : List ℕ), ∃ e : Fin 9 ↪ Fin 9, ∀ i j, G.Adj i j →
      m.testBit ((min (e i) (e j)).val * 9 + (max (e i) (e j)).val) = false := by
  classical
  obtain ⟨u, v, huv, hdrop⟩ := exists_two_drop G conn edges
  let σ₁ : Equiv.Perm (Fin 9) := Equiv.swap 7 u
  let w : Fin 9 := σ₁.symm v
  have hw7 : w ≠ 7 := by
    intro h
    apply huv
    have : σ₁ w = σ₁ 7 := congrArg σ₁ h
    simp [w, σ₁] at this
    exact this.symm
  let σ₂ : Equiv.Perm (Fin 9) := Equiv.swap 8 w
  let f : Equiv.Perm (Fin 9) := σ₂.trans σ₁
  have hf7 : f 7 = u := by
    simp only [f, Equiv.trans_apply, σ₂, Equiv.swap_apply_of_ne_of_ne (by decide : (7 : Fin 9) ≠ 8) hw7.symm,
      σ₁, Equiv.swap_apply_left]
  have hf8 : f 8 = v := by
    simp only [f, Equiv.trans_apply, σ₂, Equiv.swap_apply_left, w, Equiv.apply_symm_apply]
  let G' := G.comap f
  let isoG : G' ≃g G := SimpleGraph.Iso.comap f G
  have hconn' : G'.Connected := isoG.connected_iff.mpr conn
  have hedges' : G'.edgeSet.ncard = 16 := by
    have h := isoG.card_edgeFinset_eq
    simp only [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] at h
    exact h.trans edges
  have hdrop' : 8 ≤ G'.degree 7 + G'.degree 8 - (if G'.Adj 7 8 then 1 else 0) := by
    have hdeg : ∀ a b : Fin 9, a = b → G.degree a = G.degree b := by rintro a _ rfl; rfl
    have hd7 : G'.degree 7 = G.degree u := (isoG.degree_eq 7).symm.trans (hdeg _ _ hf7)
    have hd8 : G'.degree 8 = G.degree v := (isoG.degree_eq 8).symm.trans (hdeg _ _ hf8)
    have ha78 : G'.Adj 7 8 ↔ G.Adj u v := by rw [← hf7, ← hf8]; rfl
    rw [hd7, hd8]
    by_cases h : G.Adj u v
    · rw [if_pos (ha78.mpr h)]
      rw [if_pos h] at hdrop
      exact hdrop
    · rw [if_neg (mt ha78.mp h)]
      rw [if_neg h] at hdrop
      exact hdrop
  let H : SimpleGraph (Fin 7) := G'.comap (Fin.castLEEmb (by decide : 7 ≤ 9))
  have hHle8 : H.edgeSet.ncard ≤ 8 := sub7_card_le G' hedges' hdrop'
  suffices hG' : ∃ e : Fin 9 ↪ Fin 9, ∀ i j, G'.Adj i j →
      (2251801971660822 : ℕ).testBit ((min (e i) (e j)).val * 9 + (max (e i) (e j)).val) = false by
    obtain ⟨e, he⟩ := hG'
    refine ⟨2251801971660822, by decide, f.symm.toEmbedding.trans e, fun i j hij => ?_⟩
    apply he
    change G.Adj (f (f.symm i)) (f (f.symm j))
    simpa using hij
  by_cases hH5 : H.edgeSet.ncard ≤ 5
  · obtain ⟨H', hHH', hH'5⟩ := SmallTable.Sparse.enlarge H hH5 (by decide)
    rcases step2_classify H' 5 (Or.inl rfl) hH'5 with ⟨e7, he7⟩ | ⟨r, q, hq⟩
    · exact lift_embed7 G' e7 (fun i j hij => he7 i j (hHH' hij))
    · exfalso
      have hBge6 : 6 ≤ (![8, 6, 7, 8, 8, 8, 8, 7, 8, 8, 7, 8, 8, 8, 8, 8, 8, 6, 8, 7, 8] : Fin 21 → ℕ) r := by fin_cases r <;> decide
      let H'' := H'.comap q
      have hcard'' : H''.edgeSet.ncard = 5 := by
        have h := (SimpleGraph.Iso.comap q H').card_edgeFinset_eq
        simp only [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] at h
        exact h.trans hH'5
      obtain ⟨x, _, hxbits, hxcount⟩ := SmallCover.Seven.encoding_spec H''
      have hbit : ∀ t < 21, x.testBit t = ((![878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960] : Fin 21 → ℕ) r).testBit t := by
        intro t ht
        obtain ⟨i, j, hij, rfl⟩ := addr_surj_21 t ht
        have h1 : x.testBit (j.val.choose 2 + i.val) = true ↔ H'.Adj (q i) (q j) := hxbits i j hij
        have h2 := hq i j hij
        cases hx : x.testBit (j.val.choose 2 + i.val) <;>
          cases hb : ((![878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960] : Fin 21 → ℕ) r).testBit (j.val.choose 2 + i.val) <;> simp_all
      have hflt : (Finset.range 21).filter (fun t => x.testBit t = true) =
          (Finset.range 21).filter (fun t => ((![878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960] : Fin 21 → ℕ) r).testBit t = true) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range]
        by_cases ht : t < 21
        · simp [ht, hbit t ht]
        · simp [ht]
      have h5 : ((Finset.range 21).filter (fun t => x.testBit t = true)).card = 5 :=
        hxcount.symm.trans hcard''
      rw [hflt, badB_card r] at h5
      omega
  · have hHcases : H.edgeSet.ncard = 6 ∨ H.edgeSet.ncard = 7 ∨ H.edgeSet.ncard = 8 := by omega
    rcases step2_classify H H.edgeSet.ncard (Or.inr hHcases) rfl with ⟨e7, he7⟩ | ⟨r, q, hq⟩
    · exact lift_embed7 G' e7 he7
    · let g : Fin 9 → Fin 9 := fun x => if hx : x.val < 7 then ⟨(q ⟨x.val, hx⟩).val, by omega⟩ else x
      let ginv : Fin 9 → Fin 9 := fun x => if hx : x.val < 7 then ⟨(q.symm ⟨x.val, hx⟩).val, by omega⟩ else x
      let π9 : Equiv.Perm (Fin 9) :=
        { toFun := g
          invFun := ginv
          left_inv := fun x => by
            dsimp only [g, ginv]
            by_cases hx : x.val < 7
            · simp [hx]
            · simp [hx]
          right_inv := fun x => by
            dsimp only [g, ginv]
            by_cases hx : x.val < 7
            · simp [hx]
            · simp [hx] }
      let G₂ := G'.comap π9
      let iso₂ : G₂ ≃g G' := SimpleGraph.Iso.comap π9 G'
      have hconn₂ : G₂.Connected := iso₂.connected_iff.mpr hconn'
      have hedges₂ : G₂.edgeSet.ncard = 16 := by
        have h := iso₂.card_edgeFinset_eq
        simp only [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] at h
        exact h.trans hedges'
      have hsub₂ : ∀ i j : Fin 7, i < j →
          (G₂.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔
            ((![878880, 1860096, 1860100, 1860102, 1929280, 1929728, 1979136, 1991168, 1991169, 1991172, 1994752, 1994753, 1994880, 1995264, 2052608, 2056704, 2060288, 2064384, 2068992, 2080768, 2088960] : Fin 21 → ℕ) r).testBit (j.val.choose 2 + i.val) = true) := by
        intro i j hij
        have h1 : G₂.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔ H.Adj (q i) (q j) := by
          change G'.Adj (π9 ⟨i.val, by omega⟩) (π9 ⟨j.val, by omega⟩) ↔ _
          simp only [π9, Equiv.coe_fn_mk, g, i.isLt, j.isLt, dite_true]
          rfl
        exact h1.trans (hq i j hij)
      obtain ⟨e₂, he₂⟩ := step3_embed r G₂ hconn₂ hedges₂ hsub₂
      refine ⟨π9.symm.toEmbedding.trans e₂, fun i j hij => ?_⟩
      apply he₂
      change G'.Adj (π9 (π9.symm i)) (π9 (π9.symm j))
      simpa using hij

end NineSparse

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H1_R1

def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 10), G.Connected → G.edgeSet.ncard = 18 →
    ∃ m ∈ ([618970019714747783169716278, 72057645653176374] : List ℕ),
      ∃ e : Fin 10 ↪ Fin 10, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val * 10 + (max (e i) (e j)).val) = false

def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 11), G.Connected → G.edgeSet.ncard = 23 →
    ∃ m ∈ ([158495020111019088292975255562, 9444734656926049394710] : List ℕ),
      ∃ e : Fin 11 ↪ Fin 11, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val * 11 + (max (e i) (e j)).val) = false

def H3 : Prop :=
  ∀ G : SimpleGraph (Fin 12), G.Connected → G.edgeSet.ncard = 23 →
    ∃ m ∈ ([14855280693082744087392632874, 4951760378943817067685560330, 604831853708092460023990, 40564825856395375891792278241302] : List ℕ),
      ∃ e : Fin 12 ↪ Fin 12, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val * 12 + (max (e i) (e j)).val) = false

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2.H1 := by
  intro h10 h11 h12 k
  fin_cases k
  · exact NineSparse.nine_sparse
  · exact h10
  · exact h11
  · exact h12

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H1_R1
