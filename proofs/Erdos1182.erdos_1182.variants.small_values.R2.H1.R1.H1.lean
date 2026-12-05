import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H1_R1

-- Proof of step Erdos1182.erdos_1182.variants.small_values.R2.H1.R1.H1
-- Credit: @tenfef

/-! # Ten-vertex sparse covering (n = 10, q = 18)

Template T1 = 72057645653176374 on 10 vertices has two universal vertices (8 and 9, with no
forbidden edges) and an 8-vertex core C_8 with 12 forbidden edges. Backup template
T0 = 618970019714747783169716278 handles the 39 remaining 10-vertex extensions.

1. Every 10-vertex, 18-edge graph G has two distinct vertices u, v such that deleting {u, v}
   leaves at most 10 edges (by averaging degrees twice).
2. On H = G - {u, v} (on Fin 8, e <= 10):
   - If e <= 6, enlarge H to e = 6 (every 6-edge graph embeds in C_8).
   - If e = 10, Delta(H) = 3, and every pair of degree-3 vertices is adjacent, then H consists
     of a K_4 component and a 4-vertex complement with at most 4 edges, embedding directly in
     C_8 via {0, 3, 6, 7} (independent in forbidden edges) and {1, 2, 4, 5} (only (1, 2) forbidden).
   - Otherwise, normalize two vertices (v7 of max degree k7, and v6 of max degree k6 in H - v7,
     preferring non-neighbors of v7) to Fin 8 vertices 7 and 6, partitioning Fin 6 into 4 adjacency
     classes. The remaining unknown graph on Fin 6 is a 15-bit mask of weight e - k7 - k6.
     214 15-bit covers_spec certificates (3,042 rows total) either embed H in C_8 or certify
     an isomorphism H ~= B_r to one of 71 canonical bad 8-vertex graphs B_0..B_70.
3. For each B_r, the 17 edges incident to {8, 9} form a 17-bit mask of weight 18 - e(B_r).
   71 17-bit covers_spec certificates (794 rows total) cover every mask by a graph cut
   (contradicting G.Connected), a T1 embedding, or a T0 embedding. -/

open SimpleGraph Finset

namespace TenSparse

private def T0 : ℕ := 618970019714747783169716278
private def T1 : ℕ := 72057645653176374

private def badBList : List ℕ := [41069312, 59666432, 59666433, 60448788, 104403489, 110764556, 110764564, 119276704, 119277836, 121442560, 127795200, 127795201, 127796352, 127797248, 127797249, 127797376, 127799808, 127811584, 127811585, 127811600, 129957888, 131858435, 131989504, 131989505, 131990528, 131991552, 132005888, 132055040, 134086656, 203631424, 208564224, 214720672, 214720776, 215237280, 220811780, 237185792, 238621216, 238637568, 239481600, 240021504, 240787976, 243672704, 244998656, 245106848, 252469254, 252604416, 253494432, 253497616, 253497632, 253511936, 253517824, 253517828, 253518080, 253518336, 260857860, 261906432, 262012928, 262012929, 262014976, 262029312, 265052160, 266207232, 266338304, 266408448, 266616832, 267386880, 267665408, 267911168, 267911200, 267927552, 268173312]
private def badBArr : Fin 71 → ℕ := ![41069312, 59666432, 59666433, 60448788, 104403489, 110764556, 110764564, 119276704, 119277836, 121442560, 127795200, 127795201, 127796352, 127797248, 127797249, 127797376, 127799808, 127811584, 127811585, 127811600, 129957888, 131858435, 131989504, 131989505, 131990528, 131991552, 132005888, 132055040, 134086656, 203631424, 208564224, 214720672, 214720776, 215237280, 220811780, 237185792, 238621216, 238637568, 239481600, 240021504, 240787976, 243672704, 244998656, 245106848, 252469254, 252604416, 253494432, 253497616, 253497632, 253511936, 253517824, 253517828, 253518080, 253518336, 260857860, 261906432, 262012928, 262012929, 262014976, 262029312, 265052160, 266207232, 266338304, 266408448, 266616832, 267386880, 267665408, 267911168, 267911200, 267927552, 268173312]
private def badBeArr : Fin 71 → ℕ := ![10, 9, 10, 10, 10, 10, 10, 9, 10, 10, 8, 9, 10, 9, 10, 10, 10, 9, 10, 10, 10, 10, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 9, 10, 10, 10, 10, 10, 9, 10, 10, 10, 10, 10, 7, 10, 9, 8, 10, 9, 10, 10, 10]

private def addr (i j : ℕ) : ℕ := j.choose 2 + i

private def zeroCount : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ => (0 : ℕ)) (fun t rec (x : ℕ) => rec x + (if x.testBit t then (0 : ℕ) else (1 : ℕ)))

private def join (w a b : ℕ) : ℕ := a % 2 ^ w ||| (b <<< w)

private def free : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ => 1) (fun u rec mask =>
    let low := rec mask
    join (2 ^ u) low (if mask.testBit u then 0 else low))

private def exactSize : ℕ → ℕ → ℕ :=
  Nat.rec (fun q => if q = 0 then 1 else 0) (fun u rec q =>
    join (2 ^ u) (rec q) (if q = 0 then 0 else rec (q - 1)))

private def digit8 (p : ℕ) (i : Fin 8) : Fin 8 := ⟨p / 8 ^ i.val % 8, Nat.mod_lt _ (by decide)⟩

private def digit10 (p : ℕ) (i : Fin 10) : Fin 10 := ⟨p / 10 ^ i.val % 10, Nat.mod_lt _ (by decide)⟩

private def forbidden8 (k7 k6 adj7 c d : ℕ) (i j : Fin 8) : Bool :=
  if j.val = 7 then
    if i.val = 6 then decide (adj7 = 0)
    else !(decide (i.val < c ∨ (k6 ≤ i.val ∧ i.val < k6 + (k7 - adj7 - c))))
  else if j.val = 6 then decide (k6 ≤ i.val)
  else d.testBit (addr i.val j.val)

private def rowOK2 (e k7 k6 adj7 c : ℕ) (r : ℕ × ℕ × ℕ) : Bool :=
  let (tag, p, d) := r
  if tag = 0 then
    decide ((∀ i j : Fin 8, i < j → digit8 p i ≠ digit8 p j) ∧
      ∀ i j : Fin 8, i < j →
        T1.testBit ((min (digit8 p i) (digit8 p j)).val * 10 + (max (digit8 p i) (digit8 p j)).val) = true →
        forbidden8 k7 k6 adj7 c d i j = true)
  else
    let bi : ℕ := tag - 1
    let bm : ℕ := badBList.getD bi 0
    decide (bi < 71) &&
    (zeroCount 15 d == e - k7 - k6) &&
    decide (∀ i j : Fin 8, i < j → digit8 p i ≠ digit8 p j) &&
    decide (∀ i j : Fin 8, i < j →
      (!(forbidden8 k7 k6 adj7 c d i j)) =
        bm.testBit (addr (min (digit8 p i) (digit8 p j)).val (max (digit8 p i) (digit8 p j)).val))

private def forbidden10 (B d : ℕ) (i j : Fin 10) : Bool :=
  if j.val < 8 then !(B.testBit (addr i.val j.val)) else d.testBit (addr i.val j.val - 28)

private def rowOK3 (B : ℕ) (row : ℕ × ℕ × ℕ) : Bool :=
  let (tag, p, d) := row
  if tag = 0 then
    decide ((∃ i : Fin 10, p.testBit i.val = false) ∧ (∃ j : Fin 10, p.testBit j.val = true) ∧
      ∀ i j : Fin 10, i < j → p.testBit i.val ≠ p.testBit j.val → forbidden10 B d i j = true)
  else
    let tm : ℕ := if tag = 1 then T1 else T0
    decide ((∀ i j : Fin 10, i < j → digit10 p i ≠ digit10 p j) ∧
      ∀ i j : Fin 10, i < j →
        tm.testBit ((min (digit10 p i) (digit10 p j)).val * 10 + (max (digit10 p i) (digit10 p j)).val) = true →
        forbidden10 B d i j = true)

private lemma univ89 : ∀ a b : Fin 10, (8 ≤ a.val ∨ 8 ≤ b.val) →
    T1.testBit ((min a b).val * 10 + (max a b).val) = false := by
  decide

private lemma k4_set_ok : ∀ a b : Fin 8,
    (a.val = 0 ∨ a.val = 3 ∨ a.val = 6 ∨ a.val = 7) →
    (b.val = 0 ∨ b.val = 3 ∨ b.val = 6 ∨ b.val = 7) →
    T1.testBit ((min a b).val * 10 + (max a b).val) = false := by
  decide

private lemma c4_set_ok : ∀ a b : Fin 8,
    (a.val = 1 ∨ a.val = 2 ∨ a.val = 4 ∨ a.val = 5) →
    (b.val = 1 ∨ b.val = 2 ∨ b.val = 4 ∨ b.val = 5) →
    ¬ (a.val = 1 ∧ b.val = 2) → ¬ (a.val = 2 ∧ b.val = 1) →
    T1.testBit ((min a b).val * 10 + (max a b).val) = false := by
  decide

private lemma zeroCount_eq_card (n d : ℕ) :
    zeroCount n d = ((Finset.range n).filter (fun t => d.testBit t = false)).card := by
  induction n with
  | zero => simp [zeroCount]
  | succ n ih =>
    change zeroCount n d + (if d.testBit n then (0 : ℕ) else (1 : ℕ)) = _
    rw [ih, Finset.range_add_one, Finset.filter_insert]
    cases h : d.testBit n <;> simp [h]

private lemma low_bit_15 (x i : ℕ) (hi : i < 15) :
    (x % 2 ^ 15).testBit i = x.testBit i := by
  rw [Nat.testBit_mod_two_pow]
  simp [hi]

private lemma low_count_mask_15_from_28 (x e k7 k6 adj7 c : ℕ)
    (hk6 : k6 ≤ 6) (hck6 : c ≤ k6) (hck7 : c ≤ k7 - adj7)
    (hrem : k6 + (k7 - adj7 - c) ≤ 6) (hadj : adj7 = 0 ∨ adj7 = 1) (hadjle : adj7 ≤ k7)
    (hke : k7 + k6 ≤ e)
    (norm6 : ∀ i < 6, x.testBit (15 + i) = decide (i < k6))
    (norm7 : ∀ i < 6, x.testBit (21 + i) = decide (i < c ∨ (k6 ≤ i ∧ i < k6 + (k7 - adj7 - c))))
    (norm67 : x.testBit 27 = decide (adj7 = 1))
    (edges : ((Finset.range 28).filter fun i => x.testBit i = true).card = e) :
    ((Finset.range 15).filter (fun i => (x % 2 ^ 15).testBit i = true)).card = e - k7 - k6 := by
  let count (m y : ℕ) := ((Finset.range m).filter (fun i => y.testBit i = true)).card
  have count_succ (m y : ℕ) : count (m + 1) y = count m y + (if y.testBit m then 1 else 0) := by
    classical
    by_cases h : y.testBit m <;>
      simp [count, Finset.range_add_one, Finset.filter_insert, h, Finset.mem_filter]
  have tail6 (t : ℕ) (ht : t ≤ 6) : count (15 + t) x = count 15 x + min t k6 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.add_succ, count_succ, ih (by omega), norm6 _ (by omega)]
      by_cases h : t < k6
      · simp [h, Nat.min_eq_left (Nat.le_of_lt h), Nat.add_assoc]
      · simp [h, Nat.min_eq_right (Nat.le_of_not_lt h), Nat.min_eq_right (by omega : k6 ≤ t + 1)]
  have h21 : count 21 x = count 15 x + k6 := by
    have := tail6 6 (by omega)
    rw [Nat.min_eq_right hk6] at this
    exact this
  let aRem := k7 - adj7 - c
  have tail7 (t : ℕ) (ht : t ≤ 6) :
      count (21 + t) x = count 21 x + min t c + (if t ≤ k6 then 0 else min (t - k6) aRem) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.add_succ, count_succ, ih (by omega), norm7 _ (by omega)]
      change _ + (if decide (t < c ∨ (k6 ≤ t ∧ t < k6 + aRem)) = true then 1 else 0) = _
      by_cases h1 : t < c
      · have ht2 : t + 1 ≤ k6 := by omega
        have ht3 : t ≤ k6 := by omega
        have hm1 : min t c = t := Nat.min_eq_left (by omega)
        simp [h1, ht2, ht3, hm1, Nat.add_assoc]
      · by_cases h2 : k6 ≤ t ∧ t < k6 + aRem
        · have hnotle : ¬ (t + 1 ≤ k6) := by omega
          have hmc1 : min t c = c := Nat.min_eq_right (by omega)
          have hmc2 : min (t + 1) c = c := Nat.min_eq_right (by omega)
          by_cases htk : t ≤ k6
          · have hteq : t = k6 := by omega
            subst hteq
            have hlt1 : 1 ≤ aRem := by omega
            simp [h1, h2, hnotle, hmc1, hmc2, Nat.min_eq_left hlt1, Nat.add_assoc]
          · have hm1 : min (t - k6) aRem = t - k6 := Nat.min_eq_left (by omega)
            have hm2 : min (t + 1 - k6) aRem = t - k6 + 1 := by
              rw [Nat.min_eq_left (by omega)]; omega
            simp [h1, h2, htk, hnotle, hmc1, hmc2, hm1, hm2, Nat.add_assoc]
        · have hmc1 : min t c = c := Nat.min_eq_right (by omega)
          have hmc2 : min (t + 1) c = c := Nat.min_eq_right (by omega)
          by_cases htk : t + 1 ≤ k6
          · have htk' : t ≤ k6 := by omega
            simp [h1, h2, htk, htk', hmc1, hmc2]
          · by_cases htk' : t ≤ k6
            · have hteq : t = k6 := by omega
              subst hteq
              have ha0 : aRem = 0 := by omega
              simp [h1, htk, ha0, hmc1, hmc2]
            · have hm1 : min (t - k6) aRem = aRem := Nat.min_eq_right (by omega)
              have hm2 : min (t + 1 - k6) aRem = aRem := Nat.min_eq_right (by omega)
              simp [h1, h2, htk, htk', hmc1, hmc2, hm1, hm2]
  have h27 : count 27 x = count 21 x + c + aRem := by
    have h6 : count 27 x = count 21 x + min 6 c + (if 6 ≤ k6 then 0 else min (6 - k6) aRem) := tail7 6 (by omega)
    have hmc : min 6 c = c := Nat.min_eq_right (by omega)
    by_cases hk : 6 ≤ k6
    · have ha0 : aRem = 0 := by dsimp only [aRem]; omega
      simp only [hk, ↓reduceIte, hmc, add_zero] at h6
      omega
    · have hma : min (6 - k6) aRem = aRem := Nat.min_eq_right (by dsimp only [aRem]; omega)
      simp only [hk, ↓reduceIte, hmc, hma] at h6
      exact h6
  have h28 : count 28 x = count 27 x + adj7 := by
    have hs := count_succ 27 x
    rw [norm67] at hs
    rcases hadj with rfl | rfl <;> simpa using hs
  have hlow : count 15 (x % 2 ^ 15) = count 15 x := by
    unfold count
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    by_cases hi : i < 15
    · rw [low_bit_15 _ _ hi]
    · simp [hi]
  have hall : count 28 x = e := edges
  change count 15 (x % 2 ^ 15) = e - k7 - k6
  dsimp only [aRem] at h27
  omega

private lemma high_count_mask_17 (x eB : ℕ) (_hB : eB ≤ 18)
    (lowCard : ((Finset.range 28).filter fun i => x.testBit i = true).card = eB)
    (edges : ((Finset.range 45).filter fun i => x.testBit i = true).card = 18) :
    ((Finset.range 17).filter (fun i => (x >>> 28).testBit i = true)).card = 18 - eB := by
  let count (m y : ℕ) := ((Finset.range m).filter (fun i => y.testBit i = true)).card
  have count_succ (m y : ℕ) : count (m + 1) y = count m y + (if y.testBit m then 1 else 0) := by
    classical
    by_cases h : y.testBit m <;>
      simp [count, Finset.range_add_one, Finset.filter_insert, h, Finset.mem_filter]
  have split_add (t : ℕ) : count (28 + t) x = count 28 x + count t (x >>> 28) := by
    induction t with
    | zero => simp [count]
    | succ t ih =>
      rw [Nat.add_succ, count_succ (28 + t) x, count_succ t (x >>> 28), ih, Nat.testBit_shiftRight, Nat.add_assoc]
  have h45 := split_add 17
  change count 45 x = count 28 x + count 17 (x >>> 28) at h45
  have hc45 : count 45 x = 18 := edges
  have hc28 : count 28 x = eB := lowCard
  change count 17 (x >>> 28) = 18 - eB
  omega

private lemma addr_lt_15 {i j : Fin 8} (hij : i < j) (hj6 : j.val ≠ 6) (hj7 : j.val ≠ 7) :
    j.val.choose 2 + i.val < 15 := by
  have h1 : j.val.choose 2 + i.val < (j.val + 1).choose 2 := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    show j.val.choose 2 + i.val < j.val + j.val.choose 2
    have : i.val < j.val := hij
    omega
  have h2 : j.val + 1 ≤ 6 := by have := j.isLt; omega
  exact h1.trans_le (Nat.choose_le_choose 2 h2)

private lemma addr_lt_28 {i j : Fin 8} (hij : i < j) : j.val.choose 2 + i.val < 28 := by
  have h1 : j.val.choose 2 + i.val < (j.val + 1).choose 2 := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    show j.val.choose 2 + i.val < j.val + j.val.choose 2
    have : i.val < j.val := hij
    omega
  exact h1.trans_le (Nat.choose_le_choose 2 j.isLt)

private lemma addr_lt_45 {i j : Fin 10} (hij : i < j) : j.val.choose 2 + i.val < 45 := by
  have h1 : j.val.choose 2 + i.val < (j.val + 1).choose 2 := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    show j.val.choose 2 + i.val < j.val + j.val.choose 2
    have : i.val < j.val := hij
    omega
  exact h1.trans_le (Nat.choose_le_choose 2 j.isLt)

private lemma addr_ge_28 {i j : Fin 10} (hj : ¬ j.val < 8) : 28 ≤ j.val.choose 2 + i.val := by
  have h1 : 8 ≤ j.val := by omega
  have h2 : (8 : ℕ).choose 2 ≤ j.val.choose 2 := Nat.choose_le_choose 2 h1
  change 28 ≤ j.val.choose 2 at h2
  omega

private lemma addr_surj_28 (t : ℕ) (ht : t < 28) :
    ∃ i j : Fin 8, i < j ∧ j.val.choose 2 + i.val = t := by
  revert t
  decide

private lemma bit_eq_not_of_avoid (z d q : ℕ)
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
private lemma step2_cert_6_2_2 (adj7 c : ℕ)
    (hk6le : 2 + adj7 ≤ 2)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (6 - 2) + (7 - 2) ≤ 7 * 2)
    (hclo : 2 - adj7 ≤ 6 - 2 + c) (hchi : c ≤ 2) (hck7 : c ≤ 2 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 6 2 2 adj7 c) = true ∧
      exactSize 15 (6 - 2 - 2) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (6 - 2 - 2) := by
  have hcases : (adj7 = 0 ∧ c = 0) ∨ (adj7 = 0 ∧ c = 1) ∨ (adj7 = 0 ∧ c = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,3123568,206), (0,6636014,9745), (0,2723175,6560), (0,8039969,4430)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,3130694,158), (0,4558645,5441), (0,5148983,10848), (0,6649902,5157), (0,5714191,433)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,6444158,108), (0,6433399,402), (0,6464318,1616), (0,6460734,1672), (0,2848293,1054), (0,4668965,1222)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_6_3_1 (adj7 c : ℕ)
    (hk6le : 1 + adj7 ≤ 3)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (6 - 3) + (7 - 3) ≤ 7 * 1)
    (hclo : 3 - adj7 ≤ 6 - 1 + c) (hchi : c ≤ 1) (hck7 : c ≤ 3 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 6 3 1 adj7 c) = true ∧
      exactSize 15 (6 - 3 - 1) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (6 - 3 - 1) := by
  have hcases : (adj7 = 0 ∧ c = 0) ∨ (adj7 = 0 ∧ c = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,3123568,206), (0,2722615,13072), (0,2980768,5161), (0,2981216,9251), (0,11406934,16805)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,2863525,218), (0,2748725,5161), (0,9032079,19217), (0,11111884,3268), (0,13541927,4908), (0,11219215,433)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_6_3_2 (adj7 c : ℕ)
    (hk6le : 2 + adj7 ≤ 3)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (6 - 3) + (7 - 3) ≤ 7 * 2)
    (hclo : 3 - adj7 ≤ 6 - 2 + c) (hchi : c ≤ 2) (hck7 : c ≤ 3 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 6 3 2 adj7 c) = true ∧
      exactSize 15 (6 - 3 - 2) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (6 - 3 - 2) := by
  have hcases : (adj7 = 0 ∧ c = 0) ∨ (adj7 = 0 ∧ c = 1) ∨ (adj7 = 0 ∧ c = 2) ∨ (adj7 = 1 ∧ c = 0) ∨ (adj7 = 1 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,5032944,5208), (0,11411078,2950)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,3123526,214), (0,2951998,18184)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,2863525,218), (0,11133052,5164), (0,11219047,434)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,10849972,5444), (0,10847718,10888)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,5714380,220), (0,3223934,25890)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,6444158,108), (0,6433399,402)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_6_3_3 (adj7 c : ℕ)
    (hk6le : 3 + adj7 ≤ 3)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (6 - 3) + (7 - 3) ≤ 7 * 3)
    (hclo : 3 - adj7 ≤ 6 - 3 + c) (hchi : c ≤ 3) (hck7 : c ≤ 3 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 6 3 3 adj7 c) = true ∧
      exactSize 15 (6 - 3 - 3) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (6 - 3 - 3) := by
  have hcases : (adj7 = 0 ∧ c = 0) ∨ (adj7 = 0 ∧ c = 1) ∨ (adj7 = 0 ∧ c = 2) ∨ (adj7 = 0 ∧ c = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,7827722,1209)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,12534466,1467)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16199778,1530)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9908682,1245)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_6_4_1 (adj7 c : ℕ)
    (hk6le : 1 + adj7 ≤ 4)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (6 - 4) + (7 - 4) ≤ 7 * 1)
    (hclo : 4 - adj7 ≤ 6 - 1 + c) (hchi : c ≤ 1) (hck7 : c ≤ 4 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 6 4 1 adj7 c) = true ∧
      exactSize 15 (6 - 4 - 1) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (6 - 4 - 1) := by
  have hcases : (adj7 = 0 ∧ c = 0) ∨ (adj7 = 0 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 0) ∨ (adj7 = 1 ∧ c = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,11488848,2151), (0,11277630,29320)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,13543880,1229), (0,13541479,9010)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,10850070,6529), (0,13542200,1626)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,11219404,220), (0,8827070,25890)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_6_4_2 (adj7 c : ℕ)
    (hk6le : 2 + adj7 ≤ 4)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (6 - 4) + (7 - 4) ≤ 7 * 2)
    (hclo : 4 - adj7 ≤ 6 - 2 + c) (hchi : c ≤ 2) (hck7 : c ≤ 4 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 6 4 2 adj7 c) = true ∧
      exactSize 15 (6 - 4 - 2) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (6 - 4 - 2) := by
  have hcases : (adj7 = 0 ∧ c = 0) ∨ (adj7 = 0 ∧ c = 1) ∨ (adj7 = 0 ∧ c = 2) ∨ (adj7 = 1 ∧ c = 0) ∨ (adj7 = 1 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,11433072,1338)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16199946,1529)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,13543544,1358)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16199946,1529)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,13084204,798)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,11219068,364)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_6_5_1 (adj7 c : ℕ)
    (hk6le : 1 + adj7 ≤ 5)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (6 - 5) + (7 - 5) ≤ 7 * 1)
    (hclo : 5 - adj7 ≤ 6 - 1 + c) (hchi : c ≤ 1) (hck7 : c ≤ 5 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 6 5 1 adj7 c) = true ∧
      exactSize 15 (6 - 5 - 1) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (6 - 5 - 1) := by
  have hcases : (adj7 = 0 ∧ c = 0) ∨ (adj7 = 0 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 0) ∨ (adj7 = 1 ∧ c = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9426312,2425)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,15518608,3181)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16199953,2553)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,13543880,1229)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_6_6_0 (adj7 c : ℕ)
    (hk6le : 0 + adj7 ≤ 6)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (6 - 6) + (7 - 6) ≤ 7 * 0)
    (hclo : 6 - adj7 ≤ 6 - 0 + c) (hchi : c ≤ 0) (hck7 : c ≤ 6 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 6 6 0 adj7 c) = true ∧
      exactSize 15 (6 - 6 - 0) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (6 - 6 - 0) := by
  have hcases : (adj7 = 0 ∧ c = 0) := by omega
  rcases hcases with ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,15151381,3576)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_7_2_2 (adj7 c : ℕ)
    (hk6le : 2 + adj7 ≤ 2)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (7 - 2) + (7 - 2) ≤ 7 * 2)
    (hclo : 2 - adj7 ≤ 6 - 2 + c) (hchi : c ≤ 2) (hck7 : c ≤ 2 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 7 2 2 adj7 c) = true ∧
      exactSize 15 (7 - 2 - 2) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (7 - 2 - 2) := by
  have hcases : (adj7 = 0 ∧ c = 0) ∨ (adj7 = 0 ∧ c = 1) ∨ (adj7 = 0 ∧ c = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,3123568,206), (0,6636014,9745), (0,2723175,6560), (0,7052332,16662), (0,2894654,28744), (0,6823845,19970), (0,3025848,1384), (0,6876716,12422), (0,7016940,2840), (0,3123974,220)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,3130694,158), (0,4558645,5441), (0,5148983,10848), (0,4571637,17929), (0,11111527,6530), (0,7033383,16684), (0,6865327,9748), (0,6564334,26689), (0,11219047,434), (0,3123526,214)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,6444158,108), (0,6433399,402), (0,6464318,1616), (0,6343358,6154), (0,6334839,17540), (0,6378295,10376), (0,6346942,6210), (0,6342007,9236), (0,6429367,340), (0,6429374,394)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_7_3_2 (adj7 c : ℕ)
    (hk6le : 2 + adj7 ≤ 3)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (7 - 3) + (7 - 3) ≤ 7 * 2)
    (hclo : 3 - adj7 ≤ 6 - 2 + c) (hchi : c ≤ 2) (hck7 : c ≤ 3 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 7 3 2 adj7 c) = true ∧
      exactSize 15 (7 - 3 - 2) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (7 - 3 - 2) := by
  have hcases : (adj7 = 0 ∧ c = 0) ∨ (adj7 = 0 ∧ c = 1) ∨ (adj7 = 0 ∧ c = 2) ∨ (adj7 = 1 ∧ c = 0) ∨ (adj7 = 1 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,5032944,5208), (0,5033798,10374), (0,2976120,17674), (0,2976071,18708), (0,7737226,16595), (0,11412464,1768)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,3123526,214), (0,2951998,18184), (0,7687183,14597), (0,7684495,14865), (0,2894206,28738)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,2863525,218), (0,11133052,5164), (0,8757742,19025), (0,11111527,6530), (0,9343166,10146)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,10849972,5444), (0,10847718,10888), (0,3909976,222), (0,11633342,13106), (0,10043208,19859), (0,3508666,9794)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,5714380,220), (0,5628175,6193), (0,3514812,18184), (0,13087788,742), (0,3510164,3268)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,6444158,108), (0,6433399,402), (0,6464318,1616), (0,6460734,1672), (0,6472830,1068), (0,6465662,1348)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_7_3_3 (adj7 c : ℕ)
    (hk6le : 3 + adj7 ≤ 3)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (7 - 3) + (7 - 3) ≤ 7 * 3)
    (hclo : 3 - adj7 ≤ 6 - 3 + c) (hchi : c ≤ 3) (hck7 : c ≤ 3 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 7 3 3 adj7 c) = true ∧
      exactSize 15 (7 - 3 - 3) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (7 - 3 - 3) := by
  have hcases : (adj7 = 0 ∧ c = 0) ∨ (adj7 = 0 ∧ c = 1) ∨ (adj7 = 0 ∧ c = 2) ∨ (adj7 = 0 ∧ c = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,7827722,1209), (0,13994106,14150), (0,7856394,2169)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,2968518,3224), (0,11408439,4976), (0,11412023,5032)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,4558757,3266), (0,10138639,21173), (0,9800826,5454)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9908682,1245), (0,12158055,15266), (0,9908346,1390)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_7_4_1 (adj7 c : ℕ)
    (hk6le : 1 + adj7 ≤ 4)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (7 - 4) + (7 - 4) ≤ 7 * 1)
    (hclo : 4 - adj7 ≤ 6 - 1 + c) (hchi : c ≤ 1) (hck7 : c ≤ 4 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 7 4 1 adj7 c) = true ∧
      exactSize 15 (7 - 4 - 1) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (7 - 4 - 1) := by
  have hcases : (adj7 = 0 ∧ c = 0) ∨ (adj7 = 0 ∧ c = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,11488848,2151), (0,11277630,29320), (0,9344496,3928), (0,9370704,9495), (0,13277383,6640), (0,11499656,4239)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,13543880,1229), (0,13541479,9010), (0,13457479,6294), (0,11297447,14632), (0,13542200,1626), (0,13543439,4517)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_7_4_2 (adj7 c : ℕ)
    (hk6le : 2 + adj7 ≤ 4)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (7 - 4) + (7 - 4) ≤ 7 * 2)
    (hclo : 4 - adj7 ≤ 6 - 2 + c) (hchi : c ≤ 2) (hck7 : c ≤ 4 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 7 4 2 adj7 c) = true ∧
      exactSize 15 (7 - 4 - 2) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (7 - 4 - 2) := by
  have hcases : (adj7 = 0 ∧ c = 0) ∨ (adj7 = 0 ∧ c = 1) ∨ (adj7 = 0 ∧ c = 2) ∨ (adj7 = 1 ∧ c = 0) ∨ (adj7 = 1 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,11433072,1338), (0,11316998,26820)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,11485831,4284), (0,16091530,11971), (0,16205322,1823)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,13543544,1358), (0,9799055,10929)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,12940837,12318), (0,16199946,1529), (0,16201738,1767)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,10849972,5444), (0,8750574,10889)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,11219068,364), (0,8729070,25745)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_7_4_3 (adj7 c : ℕ)
    (hk6le : 3 + adj7 ≤ 4)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (7 - 4) + (7 - 4) ≤ 7 * 3)
    (hclo : 4 - adj7 ≤ 6 - 3 + c) (hchi : c ≤ 3) (hck7 : c ≤ 4 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 7 4 3 adj7 c) = true ∧
      exactSize 15 (7 - 4 - 3) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (7 - 4 - 3) := by
  have hcases : (adj7 = 0 ∧ c = 1) ∨ (adj7 = 0 ∧ c = 2) ∨ (adj7 = 0 ∧ c = 3) ∨ (adj7 = 1 ∧ c = 0) ∨ (adj7 = 1 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 2) ∨ (adj7 = 1 ∧ c = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,10212545,1467)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16199778,1530)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9801162,3277)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,10212545,1467)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,12534466,1467)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16199778,1530)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9908682,1245)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_7_5_1 (adj7 c : ℕ)
    (hk6le : 1 + adj7 ≤ 5)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (7 - 5) + (7 - 5) ≤ 7 * 1)
    (hclo : 5 - adj7 ≤ 6 - 1 + c) (hchi : c ≤ 1) (hck7 : c ≤ 5 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 7 5 1 adj7 c) = true ∧
      exactSize 15 (7 - 5 - 1) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (7 - 5 - 1) := by
  have hcases : (adj7 = 0 ∧ c = 0) ∨ (adj7 = 0 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 0) ∨ (adj7 = 1 ∧ c = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9426312,2425), (0,9232048,13510), (0,9431688,2831)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,15518608,3181), (0,9185911,29074)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,12941509,6195), (0,15509872,17614), (0,16199953,2553)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,13543880,1229), (0,13541479,9010)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_7_5_2 (adj7 c : ℕ)
    (hk6le : 2 + adj7 ≤ 5)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (7 - 5) + (7 - 5) ≤ 7 * 2)
    (hclo : 5 - adj7 ≤ 6 - 2 + c) (hchi : c ≤ 2) (hck7 : c ≤ 5 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 7 5 2 adj7 c) = true ∧
      exactSize 15 (7 - 5 - 2) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (7 - 5 - 2) := by
  have hcases : (adj7 = 0 ∧ c = 1) ∨ (adj7 = 0 ∧ c = 2) ∨ (adj7 = 1 ∧ c = 0) ∨ (adj7 = 1 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16199946,1529)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,15518384,5214)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16199946,1529)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16199946,1529)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,13543544,1358)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_7_6_1 (adj7 c : ℕ)
    (hk6le : 1 + adj7 ≤ 6)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (7 - 6) + (7 - 6) ≤ 7 * 1)
    (hclo : 6 - adj7 ≤ 6 - 1 + c) (hchi : c ≤ 1) (hck7 : c ≤ 6 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 7 6 1 adj7 c) = true ∧
      exactSize 15 (7 - 6 - 1) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (7 - 6 - 1) := by
  have hcases : (adj7 = 0 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 0) ∨ (adj7 = 1 ∧ c = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,15151381,3576)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16199953,2553)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,15518608,3181)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_7_7_0 (adj7 c : ℕ)
    (hk6le : 0 + adj7 ≤ 7)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (7 - 7) + (7 - 7) ≤ 7 * 0)
    (hclo : 7 - adj7 ≤ 6 - 0 + c) (hchi : c ≤ 0) (hck7 : c ≤ 7 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 7 7 0 adj7 c) = true ∧
      exactSize 15 (7 - 7 - 0) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (7 - 7 - 0) := by
  have hcases : (adj7 = 1 ∧ c = 0) := by omega
  rcases hcases with ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(63,16434824,32767)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_8_2_2 (adj7 c : ℕ)
    (hk6le : 2 + adj7 ≤ 2)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (8 - 2) + (7 - 2) ≤ 7 * 2)
    (hclo : 2 - adj7 ≤ 6 - 2 + c) (hchi : c ≤ 2) (hck7 : c ≤ 2 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 8 2 2 adj7 c) = true ∧
      exactSize 15 (8 - 2 - 2) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (8 - 2 - 2) := by
  have hcases : (adj7 = 0 ∧ c = 0) ∨ (adj7 = 0 ∧ c = 1) ∨ (adj7 = 0 ∧ c = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,3123568,206), (0,6636014,9745), (0,2723175,6560), (0,7052332,16662), (0,2894654,28744), (0,6823845,19970), (0,3025848,1384), (0,2968903,10404), (0,6639150,5381), (0,7016940,2840), (0,6852076,20688), (0,6648229,12314), (0,6876709,12358), (0,6693365,8841), (0,2980614,3100), (0,6880293,20494), (0,6852517,24770), (0,3026247,2724), (0,4987703,28752), (0,11428536,1338)] ++
    [(0,7848330,2587), (0,11403959,17196)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,3130694,158), (0,4558645,5441), (0,5148983,10848), (0,4571637,17929), (0,11111527,6530), (0,7033383,16684), (0,4987703,28752), (0,5040903,3604), (0,5714191,433), (0,2723749,3266), (0,2965886,9762), (0,6571502,26633), (0,5628175,6193), (0,6986791,12612), (0,5016375,18192), (0,6714414,4141), (0,3751748,18757), (0,4698421,361), (0,6649902,5157)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,6444158,108), (0,6433399,402), (0,6464318,1616), (0,6343358,6154), (0,6334839,17540), (0,6378295,10376), (0,6461623,2372), (0,6374270,9234), (0,6334846,18498), (0,6428030,650), (0,6472830,1068), (0,11658255,10805), (0,6363966,17544), (0,10062521,14147), (0,6428023,596), (0,6363959,18512), (0,6379639,6274), (0,6443703,172), (0,6343351,5140), (0,6443710,114)] ++
    [(0,6346039,9360), (0,9799097,9833), (11,11568830,32737), (11,11579582,32569), (11,11580478,32551), (11,11636926,29689), (11,11637822,29671), (11,11641406,29503)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_8_3_2 (adj7 c : ℕ)
    (hk6le : 2 + adj7 ≤ 3)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (8 - 3) + (7 - 3) ≤ 7 * 2)
    (hclo : 3 - adj7 ≤ 6 - 2 + c) (hchi : c ≤ 2) (hck7 : c ≤ 3 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 8 3 2 adj7 c) = true ∧
      exactSize 15 (8 - 3 - 2) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (8 - 3 - 2) := by
  have hcases : (adj7 = 0 ∧ c = 0) ∨ (adj7 = 0 ∧ c = 1) ∨ (adj7 = 0 ∧ c = 2) ∨ (adj7 = 1 ∧ c = 0) ∨ (adj7 = 1 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,5032944,5208), (0,5033798,10374), (0,2976120,17674), (0,2976519,18964), (0,6623141,20674), (0,11412464,1768), (0,2968455,6320), (0,6650924,12310), (0,6852524,24772), (0,2968952,9314), (0,13152573,26984), (0,13283879,21164)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,3123526,214), (0,2951998,18184), (0,6696494,4421), (0,6636014,9745), (0,2894654,28744), (0,8752814,6531), (0,11428487,2364), (0,9231495,7844), (0,2722237,9794), (0,11485831,4284), (0,15020341,26985), (0,13542200,1626)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,2863525,218), (0,11133052,5164), (0,11111527,6530), (0,8757742,19025), (0,8729070,25745), (0,11219068,364), (0,11111548,5444), (0,8750574,10889), (0,2748837,3098), (0,15413797,1766), (0,9908409,4459), (0,11219047,434), (0,11133031,6194), (0,4665829,1240)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,10849972,5444), (0,10847718,10888), (0,10849958,6530), (0,10847732,9808), (0,3909976,222), (0,3750264,18186), (0,3750215,19220), (0,3778936,28746), (0,3778887,28820), (0,3766616,3102), (0,16199946,1529), (0,16201738,1767), (0,13084204,798), (0,9801162,3277), (0,9801610,3283)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,5714380,220), (0,5628175,6193), (0,3514812,18184), (0,11111527,6530), (0,3507644,9824), (0,10826228,26696), (0,5714191,433), (0,3798340,13333), (0,3909444,685), (0,11219068,364), (0,13423879,11412)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,6444158,108), (0,6433399,402), (0,6464318,1616), (0,6343358,6154), (0,6334839,17540), (0,6378295,10376), (0,6346942,6210), (0,6342007,9236), (0,6429367,340), (0,6429374,394)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_8_3_3 (adj7 c : ℕ)
    (hk6le : 3 + adj7 ≤ 3)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (8 - 3) + (7 - 3) ≤ 7 * 3)
    (hclo : 3 - adj7 ≤ 6 - 3 + c) (hchi : c ≤ 3) (hck7 : c ≤ 3 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 8 3 3 adj7 c) = true ∧
      exactSize 15 (8 - 3 - 3) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (8 - 3 - 3) := by
  have hcases : (adj7 = 0 ∧ c = 0) ∨ (adj7 = 0 ∧ c = 1) ∨ (adj7 = 0 ∧ c = 2) ∨ (adj7 = 0 ∧ c = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,7827722,1209), (0,11315262,22880), (0,11412408,1880), (0,13994071,15238), (0,12103448,27846), (0,7856394,2169), (0,7834785,1506), (0,7827554,1338), (0,7856226,4218)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,2968518,3224), (0,2971710,5472), (0,7757911,8374), (0,7671055,27009), (0,14008785,19995), (0,11408439,4976), (0,12168961,21709)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,4558757,3266), (0,9347646,6000), (0,11633559,10908), (0,14037177,24939), (0,9800847,6565), (0,14008505,22059), (0,9800826,5454)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9908682,1245), (0,9908311,2486), (0,9908409,4459), (0,12158433,11978), (0,4031860,14164), (0,4031790,15241), (0,15049006,23153), (0,9822393,5419), (0,9908346,1390), (0,9822673,3227), (0,11635897,5475)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_8_4_2 (adj7 c : ℕ)
    (hk6le : 2 + adj7 ≤ 4)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (8 - 4) + (7 - 4) ≤ 7 * 2)
    (hclo : 4 - adj7 ≤ 6 - 2 + c) (hchi : c ≤ 2) (hck7 : c ≤ 4 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 8 4 2 adj7 c) = true ∧
      exactSize 15 (8 - 4 - 2) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (8 - 4 - 2) := by
  have hcases : (adj7 = 0 ∧ c = 0) ∨ (adj7 = 0 ∧ c = 1) ∨ (adj7 = 0 ∧ c = 2) ∨ (adj7 = 1 ∧ c = 0) ∨ (adj7 = 1 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,11433072,1338), (0,11316998,26820), (0,11412464,1768), (0,11335814,22550), (0,13243951,13140), (0,13157949,15114), (0,11355078,11440)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,11485831,4284), (0,11278519,28996), (0,16091530,11971), (0,13210092,20248), (0,13250671,25010), (0,9368198,3638), (0,9346694,3974)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,13543544,1358), (0,8750574,10889), (0,13283900,21106), (0,9210551,22292), (0,8752814,6531), (0,9801162,3277), (0,13543495,2454)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,12940837,12318), (0,12926501,20678), (0,12923372,24792), (0,16113930,7289), (0,16115722,11367), (0,16333128,20363), (0,16337601,7603), (0,13733461,7652), (0,16113937,7353)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,10849972,5444), (0,8750574,10889), (0,13084204,798), (0,13456184,9306), (0,13457479,6294), (0,9801610,3283)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,11219068,364), (0,11133031,6194), (0,8757749,18057), (0,11111548,5444), (0,13543495,2454)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_8_4_3 (adj7 c : ℕ)
    (hk6le : 3 + adj7 ≤ 4)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (8 - 4) + (7 - 4) ≤ 7 * 3)
    (hclo : 4 - adj7 ≤ 6 - 3 + c) (hchi : c ≤ 3) (hck7 : c ≤ 4 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 8 4 3 adj7 c) = true ∧
      exactSize 15 (8 - 4 - 3) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (8 - 4 - 3) := by
  have hcases : (adj7 = 0 ∧ c = 1) ∨ (adj7 = 0 ∧ c = 2) ∨ (adj7 = 0 ∧ c = 3) ∨ (adj7 = 1 ∧ c = 0) ∨ (adj7 = 1 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 2) ∨ (adj7 = 1 ∧ c = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,11408775,2800), (0,10051265,7563), (0,11408439,4976)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9347646,6000), (0,13971916,26844), (0,9344062,6056)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9801162,3277), (0,14000231,23346), (0,9800826,5454)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,10212545,1467), (0,15847510,23157), (0,13733545,7626)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,12534466,1467), (0,15847510,23157), (0,13733545,7626)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9801162,3277), (0,15831214,23347), (0,16199778,1530)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9908682,1245), (0,10322606,15267), (0,9908346,1390)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_8_4_4 (adj7 c : ℕ)
    (hk6le : 4 + adj7 ≤ 4)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (8 - 4) + (7 - 4) ≤ 7 * 4)
    (hclo : 4 - adj7 ≤ 6 - 4 + c) (hchi : c ≤ 4) (hck7 : c ≤ 4 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 8 4 4 adj7 c) = true ∧
      exactSize 15 (8 - 4 - 4) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (8 - 4 - 4) := by
  have hcases : (adj7 = 0 ∧ c = 2) ∨ (adj7 = 0 ∧ c = 3) ∨ (adj7 = 0 ∧ c = 4) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,12297761,1886)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,14587160,3806)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(11,16288538,32767)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_8_5_1 (adj7 c : ℕ)
    (hk6le : 1 + adj7 ≤ 5)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (8 - 5) + (7 - 5) ≤ 7 * 1)
    (hclo : 5 - adj7 ≤ 6 - 1 + c) (hchi : c ≤ 1) (hck7 : c ≤ 5 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 8 5 1 adj7 c) = true ∧
      exactSize 15 (8 - 5 - 1) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (8 - 5 - 1) := by
  have hcases : (adj7 = 0 ∧ c = 0) ∨ (adj7 = 0 ∧ c = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9426312,2425), (0,9232048,13510), (0,13342469,17069), (0,13225485,19734), (0,13243965,13194), (0,9219560,22097), (0,9428104,2663), (0,13349133,2552)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,15518608,3181), (0,9185911,29074), (0,15526560,5899), (0,13276935,10980), (0,15525160,9867), (0,9182383,22896), (0,13288975,13077)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_8_5_2 (adj7 c : ℕ)
    (hk6le : 2 + adj7 ≤ 5)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (8 - 5) + (7 - 5) ≤ 7 * 2)
    (hclo : 5 - adj7 ≤ 6 - 2 + c) (hchi : c ≤ 2) (hck7 : c ≤ 5 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 8 5 2 adj7 c) = true ∧
      exactSize 15 (8 - 5 - 2) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (8 - 5 - 2) := by
  have hcases : (adj7 = 0 ∧ c = 1) ∨ (adj7 = 0 ∧ c = 2) ∨ (adj7 = 1 ∧ c = 0) ∨ (adj7 = 1 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9368646,3388), (0,13155884,28870), (0,16199946,1529)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,15518384,5214), (0,13971727,27057), (0,15521968,5326)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16199946,1529), (0,13694485,30750), (0,16201738,1767)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,12940844,12318), (0,16199946,1529), (0,16201738,1767)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,13543544,1358), (0,9799055,10929)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_8_5_3 (adj7 c : ℕ)
    (hk6le : 3 + adj7 ≤ 5)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (8 - 5) + (7 - 5) ≤ 7 * 3)
    (hclo : 5 - adj7 ≤ 6 - 3 + c) (hchi : c ≤ 3) (hck7 : c ≤ 5 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 8 5 3 adj7 c) = true ∧
      exactSize 15 (8 - 5 - 3) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (8 - 5 - 3) := by
  have hcases : (adj7 = 0 ∧ c = 2) ∨ (adj7 = 0 ∧ c = 3) ∨ (adj7 = 1 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 2) ∨ (adj7 = 1 ∧ c = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16199778,1530)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16307480,11486)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,10212545,1467)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16199778,1530)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9801162,3277)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_8_6_1 (adj7 c : ℕ)
    (hk6le : 1 + adj7 ≤ 6)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (8 - 6) + (7 - 6) ≤ 7 * 1)
    (hclo : 6 - adj7 ≤ 6 - 1 + c) (hchi : c ≤ 1) (hck7 : c ≤ 6 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 8 6 1 adj7 c) = true ∧
      exactSize 15 (8 - 6 - 1) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (8 - 6 - 1) := by
  have hcases : (adj7 = 0 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 0) ∨ (adj7 = 1 ∧ c = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,15151381,3576), (0,15152452,13141), (0,15156869,5805)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16199953,2553), (0,16091313,14150), (0,16205441,4783)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,15518608,3181), (0,15259188,13194), (0,15519056,3187)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_8_6_2 (adj7 c : ℕ)
    (hk6le : 2 + adj7 ≤ 6)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (8 - 6) + (7 - 6) ≤ 7 * 2)
    (hclo : 6 - adj7 ≤ 6 - 2 + c) (hchi : c ≤ 2) (hck7 : c ≤ 6 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 8 6 2 adj7 c) = true ∧
      exactSize 15 (8 - 6 - 2) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (8 - 6 - 2) := by
  have hcases : (adj7 = 0 ∧ c = 2) ∨ (adj7 = 1 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,15151269,5624)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16199946,1529)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,15518384,5214)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_8_7_1 (adj7 c : ℕ)
    (hk6le : 1 + adj7 ≤ 7)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (8 - 7) + (7 - 7) ≤ 7 * 1)
    (hclo : 7 - adj7 ≤ 6 - 1 + c) (hchi : c ≤ 1) (hck7 : c ≤ 7 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 8 7 1 adj7 c) = true ∧
      exactSize 15 (8 - 7 - 1) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (8 - 7 - 1) := by
  have hcases : (adj7 = 1 ∧ c = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(66,16397381,32767)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_9_3_2 (adj7 c : ℕ)
    (hk6le : 2 + adj7 ≤ 3)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (9 - 3) + (7 - 3) ≤ 7 * 2)
    (hclo : 3 - adj7 ≤ 6 - 2 + c) (hchi : c ≤ 2) (hck7 : c ≤ 3 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 9 3 2 adj7 c) = true ∧
      exactSize 15 (9 - 3 - 2) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (9 - 3 - 2) := by
  have hcases : (adj7 = 0 ∧ c = 0) ∨ (adj7 = 0 ∧ c = 1) ∨ (adj7 = 0 ∧ c = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,5032944,5208), (0,5033798,10374), (0,2976120,17674), (0,2976519,18964), (0,6623141,20674), (0,2968455,6320), (0,2968952,9314), (0,6622693,24776), (0,6650924,12310), (0,11415110,2532), (0,11289271,28716), (0,11408838,2968), (0,11432624,1582), (0,13207677,14148), (0,6877605,24602), (0,12162500,26513), (0,7758282,8285), (0,13154351,22180), (0,7761418,4183), (0,13157949,15114)] ++
    [(0,2972088,5448), (0,7737226,16595), (0,12164768,23363), (0,11511878,4564), (0,2968903,10404), (0,6873580,12440), (0,13152573,26984), (0,7765002,4239), (0,11281207,29320), (0,11368518,7444), (0,2972984,9794), (0,16199946,1529), (0,13234277,7480), (0,13209189,7648), (0,13234725,11814), (0,13206333,14160), (0,13207663,15234), (0,13221999,23090)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,3123526,214), (0,2951998,18184), (0,6696494,4421), (0,6636014,9745), (0,2894654,28744), (0,2980614,3100), (0,8752814,6531), (0,2722748,9824), (0,11404407,17202), (0,9012143,10892), (0,11289719,28722), (0,2723196,5472), (0,12955180,19718), (0,6693358,8785), (0,13283879,21164), (0,6639150,5381), (0,9801610,3283), (0,9248071,26852), (0,13209903,23152), (0,13152559,26032)] ++
    [(0,11428487,2364), (0,9801162,3277), (0,6869415,10000), (0,13973561,22115), (0,15020341,26985), (0,7741839,9105), (0,13162044,15114), (0,9248582,20102), (0,13283452,24940), (0,15049013,22185), (0,11289271,28716), (0,5040455,3348), (0,11403959,17196)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,2863525,218), (0,11133052,5164), (0,11111527,6530), (0,2723756,3268), (0,2748837,3098), (0,11219068,364), (0,8750581,9809), (0,11111548,5444), (0,8750574,10889), (0,11219047,434), (0,11133031,6194), (0,8757749,18057), (0,8729077,26697), (0,9015727,19028), (0,8958383,25748), (0,4558309,3272), (0,9245054,26274), (0,9184119,29324), (0,9908409,4459), (0,11657359,6453)] ++
    [(0,7383607,21936), (0,9241470,26386), (0,9216382,27234), (0,9241463,27404), (0,9180535,29268), (0,7509047,7024), (0,13973519,23205), (0,13977145,14091), (0,15413797,1766), (0,15406636,2846), (0,15327781,11366), (0,15327788,11430), (18,11306302,32737), (18,11313470,32569), (14,11547774,32551), (18,11342142,29689), (14,11633790,29671), (14,11640958,29503)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_9_3_3 (adj7 c : ℕ)
    (hk6le : 3 + adj7 ≤ 3)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (9 - 3) + (7 - 3) ≤ 7 * 3)
    (hclo : 3 - adj7 ≤ 6 - 3 + c) (hchi : c ≤ 3) (hck7 : c ≤ 3 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 9 3 3 adj7 c) = true ∧
      exactSize 15 (9 - 3 - 3) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (9 - 3 - 3) := by
  have hcases : (adj7 = 0 ∧ c = 0) ∨ (adj7 = 0 ∧ c = 1) ∨ (adj7 = 0 ∧ c = 2) ∨ (adj7 = 0 ∧ c = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,7827722,1209), (0,11315262,22880), (0,11412408,1880), (0,11322822,14488), (0,7834785,1506), (0,7630420,7332), (0,7827540,2364), (0,7834708,4564), (0,7630602,7249), (0,7834890,2505), (0,14008505,22059), (0,7856226,4218), (0,12132120,20166), (0,12296900,9139), (0,7634018,7434), (0,11412023,5032), (0,11412422,2800), (0,7634004,7444), (0,14554792,10099), (0,11322808,11368)] ++
    [(0,14562128,18331), (0,11344312,21704), (0,14554960,9971), (0,14554946,10989), (0,14554757,11181), (0,14554666,13150)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,2968518,3224), (0,2971710,5472), (0,7757911,8374), (0,6623022,17793), (0,7692559,26673), (0,11412023,5032), (0,11344263,22736), (0,12186657,11374), (0,14008505,22059), (0,16340492,15134), (0,12186881,13405), (0,7670887,29058), (0,13994169,14147), (0,14037177,24939), (0,16430148,19317), (0,13994449,11971), (0,16340548,15021), (0,5889548,19734), (0,11412359,2968)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,4558757,3266), (0,9347646,6000), (0,11633559,10908), (0,9800847,6565), (0,13152636,26984), (0,5872188,26018), (0,11633594,9818), (0,10138681,21099), (0,13209980,22184), (0,9800826,5454), (0,4013100,28886), (0,4041772,20246), (0,13206375,15240), (0,14008463,23093), (0,13807759,25013), (0,4558764,3268), (0,10081337,25899), (0,9800791,6550), (0,5868156,14148), (0,9344055,7024)] ++
    [(0,16199778,1530), (0,16199764,2556), (0,9800889,5475), (0,9344062,6056), (0,14020769,7290), (0,16113748,7356), (0,16333408,22411), (0,16333380,23381), (8,9777726,16191), (8,9806398,13311)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9908682,1245), (0,9908311,2486), (0,9908409,4459), (0,12158433,11978), (0,12165244,22316), (0,12158223,15249), (0,15049006,23153), (0,4039077,20250), (0,4010286,26033), (0,4010405,28890), (0,4010356,26988), (0,4031860,14164), (0,9822295,6326), (0,9800847,6565), (0,15049013,22185), (0,11657674,3165), (0,4031909,12002), (0,9801162,3277), (0,9908367,4533), (0,11657359,6453)] ++
    [(0,11743697,2267), (0,9801169,3283), (0,9908346,1390), (0,9822673,3227), (0,11657338,5230), (0,11635834,5454), (0,11635897,5475), (0,4031790,15241), (0,12158412,11988), (51,9245173,32760), (2,16288538,32711), (2,16306458,32319), (8,16322915,31583), (8,16319331,31471), (8,16294243,30623), (8,16287075,30455), (8,16261987,28591), (8,16258403,28535), (2,16421146,25599)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_9_4_2 (adj7 c : ℕ)
    (hk6le : 2 + adj7 ≤ 4)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (9 - 4) + (7 - 4) ≤ 7 * 2)
    (hclo : 4 - adj7 ≤ 6 - 2 + c) (hchi : c ≤ 2) (hck7 : c ≤ 4 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 9 4 2 adj7 c) = true ∧
      exactSize 15 (9 - 4 - 2) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (9 - 4 - 2) := by
  have hcases : (adj7 = 0 ∧ c = 0) ∨ (adj7 = 0 ∧ c = 1) ∨ (adj7 = 0 ∧ c = 2) ∨ (adj7 = 1 ∧ c = 0) ∨ (adj7 = 1 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,11433072,1338), (0,11316998,26820), (0,11412464,1768), (0,11335814,22550), (0,11511920,4554), (0,11367174,11796), (0,11411120,1862), (0,11412422,2800), (0,11322864,13400), (0,13222447,26924), (0,11518598,8374), (0,11367216,11786), (0,11344326,19856), (0,13154351,22180), (0,13251133,21106), (0,11433030,2364), (0,13243965,13194), (0,11415152,1506), (0,11519046,4284)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,11485831,4284), (0,11278519,28996), (0,12923372,24792), (0,9346694,3974), (0,11289719,28722), (0,13206508,12000), (0,13210092,20248), (0,11479111,16790), (0,13977145,14091), (0,16115722,11367), (0,15022133,23139), (0,9264199,14982), (0,16092426,7625), (0,14137361,1767), (0,15518384,5214), (0,9219399,20132), (0,13283452,24940), (0,13348972,4600), (0,16113930,7289), (0,11282551,29058)] ++
    [(0,11486279,8374), (0,12940844,12318)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,13543544,1358), (0,8750574,10889), (0,13457479,6294), (0,8750581,9809), (0,9340023,19250), (0,9196670,28780), (0,13226108,22060), (0,9800889,5475), (0,13283431,25010), (0,9800847,6565), (0,15510320,17626), (0,13276711,13140), (0,15043749,7656), (0,15510278,18652), (0,15406629,1822), (0,15152165,9958), (0,8752821,5445), (0,15309861,19726), (0,15252517,20686)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,12940837,12318), (0,12926501,20678), (0,12923372,24792), (0,16113930,7289), (0,16115722,11367), (0,13737493,20358), (0,16205322,1823), (0,16092321,7650), (0,13734357,20376), (0,16091537,11973), (0,13702703,29524), (0,10347624,15019), (0,10329221,21933), (0,10327429,26291), (0,16199953,2553), (0,10333288,23379), (0,13807738,24942), (0,15774038,27059), (0,13730794,12008), (0,13801018,13258)] ++
    [(0,16105873,19997), (0,13808186,21114), (0,16092433,7633), (0,13800983,13268), (0,14501445,15021), (0,16108554,19727), (0,16114700,11830), (0,16105866,19995), (0,16205329,2847), (0,16337608,7533), (14,16008846,32693), (14,16008881,32619)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,10849972,5444), (0,10847732,9808), (0,8752814,6531), (0,13542151,2716), (0,12940844,12318), (0,8750574,10889), (0,12955180,19718), (0,12926508,20678), (0,12923372,24792), (0,12952044,19992), (0,13084204,798), (0,9800889,5475), (0,12530756,9077), (0,12444292,13621), (0,14496552,26507), (0,14525224,31307), (0,13543544,1358), (0,13457479,6294), (18,16025268,32746)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,11219068,364), (0,11133031,6194), (0,8757749,18057), (0,11111548,5444), (0,9012157,9810), (0,13456135,10396), (0,11111527,6530), (0,11219047,434), (0,11133052,5164), (0,9799055,10929), (0,8729077,26697), (0,15413797,1766), (0,15406629,1822), (0,15263269,12382), (51,15798517,32760)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_9_4_3 (adj7 c : ℕ)
    (hk6le : 3 + adj7 ≤ 4)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (9 - 4) + (7 - 4) ≤ 7 * 3)
    (hclo : 4 - adj7 ≤ 6 - 3 + c) (hchi : c ≤ 3) (hck7 : c ≤ 4 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 9 4 3 adj7 c) = true ∧
      exactSize 15 (9 - 4 - 3) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (9 - 4 - 3) := by
  have hcases : (adj7 = 0 ∧ c = 1) ∨ (adj7 = 0 ∧ c = 2) ∨ (adj7 = 0 ∧ c = 3) ∨ (adj7 = 1 ∧ c = 0) ∨ (adj7 = 1 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 2) ∨ (adj7 = 1 ∧ c = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,11408775,2800), (0,11322423,13616), (0,13206375,15240), (0,14008785,19995), (0,14037177,24939), (0,11315255,21920), (0,14037457,24795), (0,13994449,11971)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9347646,6000), (0,9261623,14760), (0,13971937,25818), (0,14008463,23093), (0,12168737,19790), (0,13807759,25013), (0,13994127,15237), (0,12186657,11374), (0,9344062,6056)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9801162,3277), (0,9800889,5475), (0,9800791,6550), (0,14000609,20058), (0,15049076,22188), (0,15049006,23153), (0,15020334,26033), (0,15020341,26985), (0,15020453,28890), (0,15049125,20250)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,10212545,1467), (0,13734231,23280), (0,10051272,7509), (0,15829646,15246), (0,13676922,28008), (0,10282216,13997), (0,15905162,28891), (0,10267992,20198), (0,14554666,13150), (0,10425541,10163), (0,10282328,12062), (0,10212552,2429), (0,10155201,6267)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,12534466,1467), (0,13734231,23280), (0,10081295,26933), (0,13733545,7626), (0,10327366,29342), (0,10155201,6267), (0,14500584,13677), (0,15829898,12003), (0,10329130,19806), (0,15829590,15245), (0,15829618,14163)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9801162,3277), (0,9800889,5475), (0,9800791,6550), (0,11633594,9818), (0,11634063,10929), (0,15831221,22317), (0,10138681,21099), (0,12530210,1774), (0,16199764,2556)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9908682,1245), (0,9908311,2486), (0,9908409,4459), (0,9822673,3227), (0,11657338,5230), (0,11657359,6453), (0,9801162,3277), (0,9801169,3283), (0,10326442,20062), (0,11743697,2267), (0,9908367,4533), (0,9800847,6565), (51,16322845,32764), (51,16322859,32762), (51,16322915,32761)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_9_4_4 (adj7 c : ℕ)
    (hk6le : 4 + adj7 ≤ 4)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (9 - 4) + (7 - 4) ≤ 7 * 4)
    (hclo : 4 - adj7 ≤ 6 - 4 + c) (hchi : c ≤ 4) (hck7 : c ≤ 4 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 9 4 4 adj7 c) = true ∧
      exactSize 15 (9 - 4 - 4) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (9 - 4 - 4) := by
  have hcases : (adj7 = 0 ∧ c = 2) ∨ (adj7 = 0 ∧ c = 3) ∨ (adj7 = 0 ∧ c = 4) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,12297761,1886), (0,16339652,14771), (0,16340548,15021)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,13993441,11978), (0,14490336,21869), (0,14587076,7091)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(18,16287404,32766), (18,16287572,32765), (18,16287586,32763), (18,16288468,32759), (18,16288482,32751), (18,16288538,32735), (14,16259285,32703), (14,16259306,32639), (14,16259418,32511), (14,16259866,32255), (14,16287957,31743), (14,16287978,30719), (14,16288090,28671), (14,16288538,24575), (12,16288538,16383)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_9_5_2 (adj7 c : ℕ)
    (hk6le : 2 + adj7 ≤ 5)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (9 - 5) + (7 - 5) ≤ 7 * 2)
    (hclo : 5 - adj7 ≤ 6 - 2 + c) (hchi : c ≤ 2) (hck7 : c ≤ 5 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 9 5 2 adj7 c) = true ∧
      exactSize 15 (9 - 5 - 2) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (9 - 5 - 2) := by
  have hcases : (adj7 = 0 ∧ c = 1) ∨ (adj7 = 0 ∧ c = 2) ∨ (adj7 = 1 ∧ c = 0) ∨ (adj7 = 1 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9368646,3388), (0,13155884,28870), (0,9344391,6896), (0,15025717,15115), (0,15057973,25907), (0,9409862,17054), (0,16394952,5613), (0,16115722,11367), (0,9344454,3992)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,15518384,5214), (0,13283431,25010), (0,15041838,15241), (0,15022133,23139), (0,13283452,24940), (0,15041964,12004), (0,15051820,20246), (0,13283879,21164)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16199946,1529), (0,13694485,30750), (0,16201745,2791), (0,16205322,1823), (0,13680170,29894), (0,13730794,12008), (0,13734378,20312), (0,16337601,7603), (0,16199953,2553), (0,16115722,11367), (0,16336705,11949), (0,10212440,4350), (0,16092433,7633)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,12940844,12318), (0,12926508,20678), (0,12923372,24792), (0,16113930,7289), (0,16115722,11367), (0,16333128,20363), (0,16092300,7652), (0,16307396,14771), (0,16113804,7484)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,13543544,1358), (0,8750574,10889), (0,13457479,6294), (0,8750581,9809), (0,8752821,5445), (0,9014383,6546), (0,15406629,1822), (0,15263269,12382), (0,13542151,2716)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_9_5_3 (adj7 c : ℕ)
    (hk6le : 3 + adj7 ≤ 5)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (9 - 5) + (7 - 5) ≤ 7 * 3)
    (hclo : 5 - adj7 ≤ 6 - 3 + c) (hchi : c ≤ 3) (hck7 : c ≤ 5 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 9 5 3 adj7 c) = true ∧
      exactSize 15 (9 - 5 - 3) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (9 - 5 - 3) := by
  have hcases : (adj7 = 0 ∧ c = 2) ∨ (adj7 = 0 ∧ c = 3) ∨ (adj7 = 1 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 2) ∨ (adj7 = 1 ∧ c = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9347646,6000), (0,16426564,11181), (0,16337496,7390)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,15041957,12002), (0,15049132,20252), (0,15020453,28890)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,10212545,1467), (0,15847510,23157), (0,13733545,7626)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16199778,1530), (0,16340548,15021), (0,15829618,14163)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9801162,3277), (0,15831214,23347), (0,9800826,5454)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_9_5_4 (adj7 c : ℕ)
    (hk6le : 4 + adj7 ≤ 5)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (9 - 5) + (7 - 5) ≤ 7 * 4)
    (hclo : 5 - adj7 ≤ 6 - 4 + c) (hchi : c ≤ 4) (hck7 : c ≤ 5 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 9 5 4 adj7 c) = true ∧
      exactSize 15 (9 - 5 - 4) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (9 - 5 - 4) := by
  have hcases : (adj7 = 0 ∧ c = 3) ∨ (adj7 = 0 ∧ c = 4) ∨ (adj7 = 1 ∧ c = 2) ∨ (adj7 = 1 ∧ c = 3) ∨ (adj7 = 1 ∧ c = 4) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16425752,3806)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(23,16259866,32767)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,14555800,3550)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,14587160,3806)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(57,16288538,32767)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_9_6_1 (adj7 c : ℕ)
    (hk6le : 1 + adj7 ≤ 6)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (9 - 6) + (7 - 6) ≤ 7 * 1)
    (hclo : 6 - adj7 ≤ 6 - 1 + c) (hchi : c ≤ 1) (hck7 : c ≤ 6 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 9 6 1 adj7 c) = true ∧
      exactSize 15 (9 - 6 - 1) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (9 - 6 - 1) := by
  have hcases : (adj7 = 0 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 0) ∨ (adj7 = 1 ∧ c = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,15151381,3576), (0,15152452,13141), (0,15025990,11942), (0,15088661,20702), (0,15083061,13195), (0,15057077,22061), (0,15057973,25907), (0,15086981,19059), (0,15156757,3870), (0,15043749,7656)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16199953,2553), (0,16091313,14150), (0,16105873,19997), (0,16108673,21671), (0,16135217,21114), (0,16099713,26065), (0,16068913,28008), (0,16205441,4783), (0,16201857,4951), (0,16113825,7482)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,15518608,3181), (0,15259188,13194), (0,15510824,18003), (0,15509830,18646), (0,15516718,12589), (0,15264452,6707), (0,15259524,11145), (0,15521814,6501), (0,15520806,12652), (0,15519056,3187)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_9_6_2 (adj7 c : ℕ)
    (hk6le : 2 + adj7 ≤ 6)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (9 - 6) + (7 - 6) ≤ 7 * 2)
    (hclo : 6 - adj7 ≤ 6 - 2 + c) (hchi : c ≤ 2) (hck7 : c ≤ 6 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 9 6 2 adj7 c) = true ∧
      exactSize 15 (9 - 6 - 2) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (9 - 6 - 2) := by
  have hcases : (adj7 = 0 ∧ c = 2) ∨ (adj7 = 1 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,15151269,5624), (0,15152172,10982), (0,15025710,14101)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16199946,1529), (0,16082444,30750), (0,16201738,1767)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,15518384,5214), (0,15774038,27059), (0,16307424,13677)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_9_6_3 (adj7 c : ℕ)
    (hk6le : 3 + adj7 ≤ 6)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (9 - 6) + (7 - 6) ≤ 7 * 3)
    (hclo : 6 - adj7 ≤ 6 - 3 + c) (hchi : c ≤ 3) (hck7 : c ≤ 6 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 9 6 3 adj7 c) = true ∧
      exactSize 15 (9 - 6 - 3) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (9 - 6 - 3) := by
  have hcases : (adj7 = 0 ∧ c = 3) ∨ (adj7 = 1 ∧ c = 2) ∨ (adj7 = 1 ∧ c = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,15041957,12002)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16199778,1530)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16307480,11486)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_9_7_1 (adj7 c : ℕ)
    (hk6le : 1 + adj7 ≤ 7)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (9 - 7) + (7 - 7) ≤ 7 * 1)
    (hclo : 7 - adj7 ≤ 6 - 1 + c) (hchi : c ≤ 1) (hck7 : c ≤ 7 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 9 7 1 adj7 c) = true ∧
      exactSize 15 (9 - 7 - 1) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (9 - 7 - 1) := by
  have hcases : (adj7 = 1 ∧ c = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(68,16097830,32766), (68,16098054,32765), (65,16322915,32763), (68,16099398,32759), (65,16325155,32751), (65,16325379,32735), (68,16106566,32703), (65,16339491,32639), (65,16339715,32511), (65,16341059,32255), (68,16135238,31743), (65,16425507,30719), (65,16425731,28671), (65,16427075,24575), (65,16434243,16383)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_9_7_2 (adj7 c : ℕ)
    (hk6le : 2 + adj7 ≤ 7)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (9 - 7) + (7 - 7) ≤ 7 * 2)
    (hclo : 7 - adj7 ≤ 6 - 2 + c) (hchi : c ≤ 2) (hck7 : c ≤ 7 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 9 7 2 adj7 c) = true ∧
      exactSize 15 (9 - 7 - 2) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (9 - 7 - 2) := by
  have hcases : (adj7 = 1 ∧ c = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(68,16359980,32767)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_10_3_3 (adj7 c : ℕ)
    (hk6le : 3 + adj7 ≤ 3)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (10 - 3) + (7 - 3) ≤ 7 * 3)
    (hclo : 3 - adj7 ≤ 6 - 3 + c) (hchi : c ≤ 3) (hck7 : c ≤ 3 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 10 3 3 adj7 c) = true ∧
      exactSize 15 (10 - 3 - 3) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (10 - 3 - 3) := by
  have hcases : (adj7 = 0 ∧ c = 0) ∨ (adj7 = 0 ∧ c = 1) ∨ (adj7 = 0 ∧ c = 2) ∨ (adj7 = 0 ∧ c = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,7827722,1209), (0,11315262,22880), (0,11412408,1880), (0,11322822,14488), (0,7834785,1506), (0,7630420,7332), (0,7827540,2364), (0,7630602,7249), (0,7834722,4554), (0,11412422,2800), (0,11354686,13616), (0,11322808,11368), (0,11315591,19856), (0,11412023,5032), (0,7856226,4218), (0,7634018,7434), (0,11344312,21704), (0,7834890,2505), (0,7834708,4564), (0,12296984,8926)] ++
    [(0,12153568,13869), (0,13994127,15237), (0,12293316,17331), (0,14008785,19995), (0,12103448,27846), (0,12293344,17261), (0,14008407,23094), (0,13994169,14147), (0,14037450,24797), (0,12121284,30771), (0,7827554,1338), (0,7802452,2532), (0,11315255,21920), (0,7802634,1489), (0,7856394,2169), (0,11408838,2968), (0,7856212,4284), (0,11408439,4976), (0,7630434,7266), (0,7634186,7305)] ++
    [(0,7634004,7444), (0,14554960,9971), (0,14554792,10099), (0,14554946,10989), (0,14554757,11181), (0,11322759,11440), (0,14554666,13150), (0,16426508,13214), (0,11355064,13400), (0,11354679,14632), (0,14562128,18331), (0,16430176,18347), (0,14562114,19293), (0,14561925,19317), (0,11315640,19784), (0,16430113,21230), (0,16430092,21238), (0,11315654,22736), (0,14533162,27950), (0,14533141,27958)] ++
    [(0,14533442,29853), (0,14533253,29877), (0,14533456,30811), (0,14533288,30827), (0,11408824,1768), (0,14037114,24942), (0,14468944,11891), (0,14468930,11949), (0,14468776,13939), (0,16340513,14110), (0,14468741,15021), (0,14468629,15134), (0,12132120,20166), (0,14465346,20309), (0,14465360,20363), (0,14465066,22246), (0,14465192,22411), (0,14465045,23270), (0,14465157,23381), (0,16362017,28006)] ++
    [(0,14522389,28070), (0,14522690,29909), (0,14522501,30101), (0,14522704,30923), (0,14522536,31051), (6,5045292,32551), (6,5045572,32407), (6,5045600,32335), (6,5217324,29671), (6,5235244,29503), (6,5217604,27607), (6,5235524,27327), (6,5217632,26575), (6,5235552,26239)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,2968518,3224), (0,2971710,5472), (0,6648110,9265), (0,6623078,17794), (0,11354679,14632), (0,11344263,22736), (0,7757911,8374), (0,7736463,16805), (0,11412359,2968), (0,7692391,28722), (0,5896772,13589), (0,13210092,20248), (0,13206508,12000), (0,11408439,4976), (0,7671055,27009), (0,5889604,21669), (0,12186657,11374), (0,14008505,22059), (0,13152748,28888), (0,13994169,14147)] ++
    [(0,5889548,19734), (0,11412023,5032), (0,7692559,26673), (0,13994071,15238), (0,10155201,6267), (0,13994449,11971), (0,12168961,21709), (0,14037177,24939), (0,5884487,28822), (0,14533456,30811), (0,11408775,2800), (0,12168737,19790), (0,5884431,26917), (0,12201665,6603), (0,5896716,11430), (0,12186881,13405), (0,16340492,15134), (0,14008785,19995), (0,14008463,23093), (0,16333324,23270)] ++
    [(0,14533288,30827), (0,5036423,3472), (0,16340548,15021), (0,16333380,23381), (0,13808081,24795), (0,6873447,9520), (0,14587412,13214), (0,13206375,15240), (0,14594580,21238), (0,13209903,23152), (0,13152636,26984), (0,14496300,29414), (0,14489132,29470), (0,12534466,1467), (0,2968126,5416), (0,7757967,8501), (0,14587524,11181), (0,11355015,14488), (0,7736407,16790), (0,6623022,17793)] ++
    [(0,16430148,19317), (0,11343927,22880), (0,14489412,27309), (0,14496580,27477), (0,7670887,29058), (0,14522704,30923), (0,14522536,31051), (4,7872277,32589), (4,13386877,32527), (4,7872165,32462), (4,13387213,32399), (4,7893781,32365), (4,13379709,32359), (4,7893669,32350), (4,13380045,32343), (7,5012833,32335), (30,10270120,26463), (30,10266536,26351), (1,14527072,22367), (1,14527240,20207)] ++
    [(30,10126970,18303), (30,10127306,18175), (1,14537824,14063), (1,14537992,12127), (30,10137722,10223), (30,10138058,10207), (30,15788752,8031), (30,15785168,7919), (30,13803034,6111), (30,13824538,5887), (30,13803202,4079), (30,13824706,3967)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,4558757,3266), (0,4558764,3268), (0,9347646,6000), (0,11634063,10929), (0,13152636,26984), (0,9800791,6550), (0,13209980,22184), (0,9800826,5454), (0,5872188,26018), (0,11633594,9818), (0,5814844,23138), (0,13206375,15240), (0,9800847,6565), (0,11634105,9833), (0,11633559,10908), (0,5868156,14148), (0,4041772,20246), (0,4013100,28886), (0,9229367,13744), (0,10081295,26933)] ++
    [(0,10138639,21173), (0,9247287,22896), (0,14037177,24939), (0,14008505,22059), (0,7508151,11108), (0,7381367,26276), (0,4041765,20238), (0,15049125,20250), (0,15049132,20252), (0,4013093,28878), (0,15020453,28890), (0,15020460,28892), (0,2723308,3280), (0,9800889,5475), (0,14008463,23093), (0,12165692,26418), (0,12137020,29298), (0,16199778,1530), (0,16199764,2556), (0,14020769,7290)] ++
    [(0,16113748,7356), (0,16333408,22411), (0,16333380,23381), (0,13807759,25013), (0,7410039,27236), (0,16362052,30101), (0,16362080,31051), (0,16422084,7091), (0,7508158,10146), (0,13206396,14160), (0,9229374,14696), (0,5868135,15234), (0,16296672,21869), (0,12165671,27436), (0,12136999,29356), (0,12530210,1774), (0,12530196,2806), (0,12444194,11374), (0,12444180,11446), (0,7393463,13988)] ++
    [(0,7393470,14946), (0,10138681,21099), (0,10081337,25899), (0,12168737,19790), (0,12168716,19862), (0,14000609,20058), (0,14000588,20124), (0,12140065,21710), (0,9247294,21928), (0,12140044,22742), (0,13971937,25818), (0,14496608,26507), (0,13971916,26844), (0,14496580,27477), (0,13971559,29106), (0,14525252,30357), (0,14525280,31307), (0,9344062,6056), (0,9344055,7024), (0,14594720,18347)] ++
    [(0,16430148,19317), (0,14000252,22316), (0,14000231,23346), (0,13971580,29036), (0,16372804,29877), (0,14537376,30827), (17,9733822,32737), (20,7611198,32569), (20,11282558,32551), (34,9970667,32411), (4,14424802,32399), (34,9970653,32349), (4,14424788,32343), (48,7619262,32318), (7,8151724,32287), (4,16258914,32155), (34,13643371,32143), (4,16258900,32093), (34,13643357,32087), (48,11289726,32062)] ++
    [(7,15492204,32031), (4,7349167,31931), (4,9186415,31919), (4,5000527,31903), (4,7349181,31869), (4,9186429,31863), (4,5000569,31839), (32,7369845,31807), (37,9733822,31582), (35,12072039,31519), (36,12076687,30911), (37,9705150,30622), (35,12072060,30495), (36,12076729,29823), (20,7668542,29689), (20,11339902,29671), (35,12158055,29599), (35,12158076,29535), (13,9806398,29503), (6,8183980,28223)] ++
    [(34,10028011,27611), (4,14453474,27599), (34,10027997,26589), (4,14453460,26583), (48,7733950,25598), (7,8323756,25567), (6,8327340,25343), (6,15524908,23871), (4,16287586,23515), (34,13700715,23503), (4,16287572,22493), (34,13700701,22487), (48,11404414,21502), (7,15664236,21471), (6,15668268,20991), (4,7406511,19451), (4,9243759,19439), (4,5115215,19423), (36,12191375,19391), (4,7406525,18429)] ++
    [(4,9243773,18423), (4,5115257,18399), (36,12191417,18303), (32,7570549,17407), (47,9777726,16190), (42,12107935,16189), (42,12107963,16187), (42,13943839,16183), (42,13943867,16175), (9,9712766,16159), (33,7401653,15935), (33,9237557,15679), (5,14524972,15199), (42,9789983,15167), (30,12076687,14591), (5,14496300,14239), (42,9790011,14143), (30,12076729,13567), (47,9806398,13310), (42,12193951,13309)] ++
    [(42,12193979,13307), (42,14029855,13303), (42,14029883,13295), (9,9798782,13279), (42,9904671,13247), (42,9904699,13183), (9,7741566,13055), (9,11412030,12799), (9,7684222,12095), (33,7573685,9215), (9,11354686,7999), (33,9409589,5119), (30,12191375,4031), (30,12191417,3967)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9908682,1245), (0,9908311,2486), (0,9908409,4459), (0,9822673,3227), (0,11657338,5230), (0,11657359,6453), (0,4031909,12002), (0,4031797,14161), (0,9800791,6550), (0,9800847,6565), (0,4039084,20252), (0,15049013,22185), (0,4039014,23154), (0,4010286,26033), (0,4010356,26988), (0,4010405,28890), (0,9801162,3277), (0,15041894,15242), (0,11657674,3165), (0,9908367,4533)] ++
    [(0,9822295,6326), (0,12158412,11988), (0,12158076,14180), (0,11635834,5454), (0,12136761,25961), (0,11743697,2267), (0,9822393,5419), (0,12158223,15249), (0,9801169,3283), (0,14000609,20058), (0,4010342,26034), (0,15049076,22188), (0,12165391,23217), (0,13971916,26844), (0,9908346,1390), (0,11635897,5475), (0,12165433,22121), (0,13971727,27057), (0,12158265,14153), (0,12165223,23346)] ++
    [(0,12136572,29036), (0,12158433,11978), (0,12158055,15266), (0,12165580,20124), (0,12165244,22316), (0,12136929,25818), (0,4010293,26985), (0,12136551,29106), (0,4031860,14164), (0,4031916,12004), (0,4031790,15241), (0,4039077,20250), (0,15049006,23153), (0,4010412,28892), (56,9209263,32752), (56,9209277,32744), (46,9209333,32737), (56,9209333,32728), (46,9209277,32722), (46,9209263,32716)] ++
    [(49,11568830,32710), (49,11569110,32709), (49,11569138,32707), (56,9216431,32696), (61,13902623,32692), (39,13899991,32647), (56,9216445,32632), (61,13902651,32618), (39,13900026,32583), (46,9216501,32569), (16,11547774,32551), (32,13902623,32535), (32,13902651,32527), (56,9216501,32504), (61,13902819,32473), (39,13900250,32455), (46,9216445,32442), (32,13899039,32423), (16,11548110,32407), (32,13902819,32399)] ++
    [(46,9216431,32380), (32,13899067,32359), (32,13899235,32343), (16,11548145,32335), (49,11579582,32318), (49,11579862,32317), (49,11579890,32315), (39,13910743,32311), (39,13910778,32303), (39,13911002,32287), (52,9184245,32248), (55,13899039,32244), (55,13899067,32234), (48,11540158,32230), (55,13899235,32217), (48,11540438,32213), (48,11540466,32203), (39,6823852,32199), (55,13902623,32188), (44,11547774,32174)] ++
    [(44,11548110,32157), (7,16258914,32143), (55,13902651,32122), (44,11544190,32118), (44,11548145,32091), (7,16258900,32087), (48,11547326,32062), (7,16265900,32031), (55,13902819,31993), (44,11544526,31989), (44,11544561,31979), (7,16258732,31975), (48,11547606,31933), (7,16266068,31919), (48,11547634,31867), (7,16266082,31863), (39,6845356,31807), (56,9245103,31736), (61,13959967,31732), (39,13928663,31687)] ++
    [(61,13963551,31676), (10,11568830,31591), (41,11604222,31582), (41,11600862,31581), (41,11543539,31579), (33,13927711,31575), (33,13899067,31567), (10,11579582,31535), (33,13934823,31519), (41,11600638,31470), (41,11604446,31469), (41,11539955,31467), (33,13927655,31463), (10,11569110,31447), (33,13899235,31439), (33,13934879,31407), (10,11579862,31391), (33,13902651,31343), (33,13902819,31327), (39,13942999,31295)] ++
    [(6,16287586,31183), (9,16261987,31071), (9,16258403,30959), (6,16298338,30847), (56,9245117,30712), (61,13959995,30698), (39,13928698,30663), (10,11540158,30631), (41,11575550,30622), (41,11543518,30621), (41,11600883,30619), (33,13899039,30615), (33,13927739,30607), (61,13963579,30586), (10,11547326,30519), (33,13934844,30495), (41,11568382,30454), (41,11539934,30453), (41,11604467,30451), (33,13927676,30439)] ++
    [(33,13899228,30423), (10,11569138,30415), (33,13902623,30391), (33,13902812,30367), (33,13934907,30327), (10,11579890,30303), (39,13943034,30271), (6,16287572,30167), (9,16261980,30111), (9,16258396,29943), (6,16298324,29887), (46,9245173,29689), (16,11633790,29671), (32,13959967,29655), (32,13959995,29647), (10,11636926,29615), (33,13963495,29599), (10,11633342,29559), (33,13963516,29535), (16,11640958,29503)] ++
    [(33,13959911,29431), (33,13959932,29423), (32,13963551,29375), (32,13963579,29311), (56,9245173,28664), (61,13960163,28633), (39,13928922,28615), (41,11543294,28590), (41,11575774,28589), (41,11568627,28587), (33,13898983,28583), (10,11540438,28567), (33,13927907,28559), (41,11539710,28534), (41,11568606,28533), (41,11575795,28531), (33,13899004,28519), (33,13927900,28503), (10,11540466,28495), (33,13902567,28471)] ++
    [(33,13902588,28463), (61,13963747,28409), (10,11547606,28343), (33,13935068,28335), (33,13935075,28279), (10,11547634,28271), (39,13943258,28223), (6,16287404,28135), (9,16261868,28079), (9,16258284,28023), (6,16298156,27967), (46,9245117,27642), (32,13927711,27623), (16,11634126,27607), (32,13960163,27599), (33,13963551,27567), (10,11637206,27551), (33,13959967,27511), (33,13960156,27487), (32,13934879,27455)] ++
    [(10,11633622,27383), (33,13963740,27375), (16,11641294,27327), (32,13963747,27263), (46,9245103,26620), (32,13927739,26599), (32,13927907,26583), (16,11634161,26575), (33,13959995,26543), (33,13960163,26527), (33,13963579,26487), (10,11637234,26463), (32,13934907,26431), (33,13963747,26359), (10,11633650,26351), (32,13935075,26303), (16,11641329,26239), (49,11636926,25598), (49,11637206,25597), (49,11637234,25595)] ++
    [(39,14025431,25591), (39,14025466,25583), (39,14025690,25567), (39,14029015,25535), (39,14029050,25471), (39,14029274,25343), (3,16421146,25087), (52,9241589,24568), (55,13927711,24564), (55,13927739,24554), (48,11568830,24550), (55,13927907,24537), (48,11569110,24533), (48,11569138,24523), (39,6852524,24519), (6,16258914,24463), (6,16258900,24407), (6,16258732,24295), (3,16306458,24127), (45,13927711,24060)] ++
    [(45,13927739,24058), (45,13927907,24057), (55,13959967,23548), (44,11633790,23534), (44,11634126,23517), (7,16287586,23503), (9,16319324,23391), (9,16319212,23279), (55,13959995,22522), (44,11601534,22518), (44,11634161,22491), (7,16287572,22487), (9,16319331,22431), (9,16286956,22263), (48,11633342,21502), (7,16351916,21471), (6,16355500,21247), (55,13960163,20473), (44,11601870,20469), (44,11601905,20459)] ++
    [(7,16287404,20455), (9,16287075,20399), (9,16287068,20343), (48,11633622,19453), (7,16352084,19439), (6,16355668,19327), (48,11633650,18427), (7,16352098,18423), (6,16355682,18367), (39,7046060,17407), (52,9245173,16376), (3,16288538,16327), (55,13934879,16316), (55,13934907,16250), (48,11579582,16190), (6,16265900,16159), (55,13935075,16121), (48,11579862,16061), (6,16266068,16047), (48,11579890,15995)] ++
    [(6,16266082,15991), (39,6877612,15935), (45,13934879,15868), (45,13934907,15866), (45,13935075,15865), (55,13963551,15356), (44,11640958,15230), (9,16322796,15199), (44,11641294,15101), (9,16322908,15087), (7,16298338,14975), (55,13963579,14330), (44,11612286,14270), (9,16294124,14239), (44,11641329,14075), (9,16322915,14071), (7,16298324,14015), (48,11636926,13310), (6,16351916,13279), (7,16355500,13055)] ++
    [(55,13963747,12281), (44,11612622,12221), (9,16294236,12207), (44,11612657,12155), (9,16294243,12151), (7,16298156,12095), (48,11637206,11261), (6,16352084,11247), (7,16355668,11135), (48,11637234,10235), (6,16352098,10231), (7,16355682,10175), (39,7049644,9215), (45,13963551,8188), (45,13963579,8186), (45,13963747,8185)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_10_4_2 (adj7 c : ℕ)
    (hk6le : 2 + adj7 ≤ 4)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (10 - 4) + (7 - 4) ≤ 7 * 2)
    (hclo : 4 - adj7 ≤ 6 - 2 + c) (hchi : c ≤ 2) (hck7 : c ≤ 4 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 10 4 2 adj7 c) = true ∧
      exactSize 15 (10 - 4 - 2) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (10 - 4 - 2) := by
  have hcases : (adj7 = 0 ∧ c = 0) ∨ (adj7 = 0 ∧ c = 1) ∨ (adj7 = 0 ∧ c = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,11433072,1338), (0,11316998,26820), (0,11412464,1768), (0,11335814,22550), (0,11511920,4554), (0,11367174,11796), (0,11411120,1862), (0,11519046,4284), (0,11344326,19856), (0,11506992,16986), (0,11357808,7266), (0,11411078,2950), (0,11322864,13400), (0,11518598,8374), (0,11335856,21518), (0,13152573,26984), (0,11367216,11786), (0,11412422,2800), (0,11433030,2364), (0,11511878,4564)] ++
    [(0,13206319,15240), (0,11317040,25794), (0,13154351,22180), (0,11518640,8302), (0,11506950,17052), (0,11344368,19784), (0,13221999,23090), (0,13243951,13140), (0,13211709,26018), (0,13206333,14160), (0,11322822,14488), (0,13222013,22060), (0,13243965,13194), (0,13154365,23138), (0,11357766,7332), (0,13250685,24940), (0,13222461,25906), (0,13207677,14148), (0,13157949,15114), (0,13251133,21106)] ++
    [(0,13209917,22184), (0,11368518,7444), (0,11325062,14470), (0,13207663,15234), (0,13250671,25010), (0,11415110,2532), (0,11432582,2614), (0,13348965,4600), (0,13234277,7480), (0,13209189,7648), (0,11510534,8916), (0,13349413,8934), (0,13234725,11814), (0,16336705,11949), (0,13157935,14100), (0,13342252,17182), (0,13209903,23152), (24,13026951,31669), (24,13027000,30571), (45,15423688,19711)] ++
    [(45,15420104,11743), (45,15362760,7903)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,11485831,4284), (0,11278519,28996), (0,12923372,24792), (0,11479111,16790), (0,11289719,28722), (0,11474183,8916), (0,11281207,29320), (0,13234732,11814), (0,13209196,7648), (0,13210092,20248), (0,15518384,5214), (0,12926508,20678), (0,13207663,15234), (0,13222447,26924), (0,9348038,3824), (0,9235079,7956), (0,13209903,23152), (0,13977145,14091), (0,9248582,20102), (0,15050805,26019)] ++
    [(0,11486279,8374), (0,15057077,22061), (0,13234284,7480), (0,16199946,1529), (0,12940844,12318), (0,16092426,7625), (0,13349420,8934), (0,15517040,9310), (0,16091530,11971), (0,13973561,22115), (0,13971769,25961), (0,16108554,19727), (0,13348972,4600), (0,15041845,14161), (0,11477767,17052), (0,13342252,17182), (0,9231495,7844), (0,16115722,11367), (0,13971727,27057), (0,16105866,19995)] ++
    [(0,9344454,3992), (0,11475079,4564), (0,16113930,7289), (0,9350726,3556), (0,15025717,15115), (0,14588112,5613), (0,9233735,12052), (0,15509872,17614), (0,9364551,18998), (0,14497896,22411), (0,15022133,23139), (0,9248071,26852), (0,15020341,26985), (0,9347975,7064), (0,16337608,7533), (0,9346183,10724), (0,16336712,11891), (0,13243951,13140), (0,9261959,14744), (0,13283879,21164)] ++
    [(0,11277623,29264), (0,16205322,1823), (0,9344391,6896), (0,15521072,9434), (0,14599760,9847), (0,9350215,11142), (0,13206508,12000), (0,12186692,13621), (0,9364103,18748), (0,9218951,19888), (0,13213228,20230), (0,16333128,20363), (0,10083969,21647), (0,10070977,25811), (0,16370312,30799), (0,16368968,30811), (0,16361800,30923), (26,12863165,32618), (37,15502228,28621), (37,15520148,28285)] ++
    [(37,15502676,24531), (37,15522836,23927), (35,15337357,19451), (35,15338701,19439), (37,15524180,16059), (37,15526420,15791), (35,15348109,11259), (35,15360205,11135), (35,15350797,7151), (35,15361549,7039), (15,15156869,3071)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,13543544,1358), (0,8750574,10889), (0,13457479,6294), (0,8750581,9809), (0,8752821,5445), (0,8752814,6531), (0,9340023,19250), (0,9196670,28780), (0,13542200,1626), (0,13456135,10396), (0,9340030,18220), (0,9196663,28850), (0,13276711,13140), (0,13276732,13194), (0,13226556,25906), (0,13542151,2716), (0,13457528,5198), (0,13162044,15114), (0,15022126,22181), (0,15050798,26981)] ++
    [(0,9801610,3283), (0,15043749,7656), (0,15041957,12002), (0,15049006,23153), (0,13162023,14100), (0,9800889,5475), (0,15249829,24794), (0,13283879,21164), (0,15020334,26033), (0,15406629,1822), (0,9799097,9833), (0,13226535,26924), (0,13543495,2454), (0,13226087,23090), (0,15263269,12382), (0,13283900,21106), (0,15406636,2846), (0,9801162,3277), (0,15263276,12446), (0,15049013,22185)] ++
    [(0,15050805,26019), (0,9800847,6565), (0,15043756,7664), (0,13456184,9306), (0,15152172,10982), (0,15041964,12004), (0,15307180,19996), (0,13283452,24940), (0,15020341,26985), (0,15066149,11878), (0,15066156,11942), (0,12157628,14192), (0,12157607,15272), (0,9339575,19244), (0,15309861,19726), (0,15252517,20686), (0,13226108,22060), (0,13283431,25010), (0,9014397,5452), (0,9014383,6546)] ++
    [(0,15152165,9958), (0,9339582,18226), (0,9196222,28786), (0,9196215,28844), (46,15239413,32737), (43,15500716,32728), (43,15502508,32710), (40,15475509,32569), (40,15476853,32551), (50,11281214,32504), (48,15211756,32455), (50,11282558,32230), (48,15210412,32217), (44,14955948,31993), (44,15473430,31989), (44,15473458,31979), (44,14957740,31975), (16,14968492,31807), (40,15532853,29689), (40,15534197,29671)] ++
    [(31,15835701,29503), (50,11338558,28664), (48,15240428,28615), (36,15536556,27263), (36,15507884,26303), (50,11339902,24550), (48,15239084,24537), (36,15539244,22911), (36,15510572,21951), (44,15041964,20473), (44,15502102,20469), (44,15502130,20459), (44,15043756,20455), (16,15140524,17407), (10,15261932,15935), (10,15263276,15679), (10,15405292,9215), (10,15406636,5119)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_10_4_3 (adj7 c : ℕ)
    (hk6le : 3 + adj7 ≤ 4)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (10 - 4) + (7 - 4) ≤ 7 * 3)
    (hclo : 4 - adj7 ≤ 6 - 3 + c) (hchi : c ≤ 3) (hck7 : c ≤ 4 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 10 4 3 adj7 c) = true ∧
      exactSize 15 (10 - 4 - 3) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (10 - 4 - 3) := by
  have hcases : (adj7 = 0 ∧ c = 1) ∨ (adj7 = 0 ∧ c = 2) ∨ (adj7 = 0 ∧ c = 3) ∨ (adj7 = 1 ∧ c = 0) ∨ (adj7 = 1 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 2) ∨ (adj7 = 1 ∧ c = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,11408775,2800), (0,11322423,13616), (0,11412023,5032), (0,11315591,19856), (0,11355015,14488), (0,11343927,22880), (0,13994449,11971), (0,14008785,19995), (0,14037457,24795), (0,13994169,14147), (0,14008505,22059), (0,14037177,24939), (0,10212545,1467), (0,12153540,14899), (0,12201665,6603), (0,10058433,7283), (0,13206508,12000), (0,13206396,14160), (0,13994127,15237), (0,12293316,17331)] ++
    [(0,14554960,9971), (0,14554792,10099), (0,14562128,18331), (0,16430176,18347), (0,13210092,20248), (0,13209980,22184), (0,13209903,23152), (0,13152559,26032), (0,14533456,30811), (0,14533288,30827), (0,10051265,7563), (0,13733545,7626)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9347646,6000), (0,9261623,14760), (0,13209980,22184), (0,13152615,26032), (0,12168737,19790), (0,13209959,23152), (0,13994169,14147), (0,13971916,26844), (0,13994127,15237), (0,14037177,24939), (0,12186657,11374), (0,15049125,20250), (0,16092244,7636), (0,10081295,26933), (0,15020453,28890), (0,12186636,11446), (0,16199778,1530), (0,16199764,2556), (0,16113748,7356), (0,15041957,12002)] ++
    [(0,12168716,19862), (0,14008505,22059), (0,14489412,27309), (0,9347639,7080), (0,13206396,14160), (0,13807759,25013), (0,16337496,7390), (0,16340576,13939), (0,9229374,14696), (0,16333408,22411), (0,16333380,23381), (0,13971937,25818), (0,14598808,3326), (0,14588056,3550), (0,9344062,6056), (0,16340548,15021), (0,10070585,25955), (34,15740109,32471), (34,15740137,32463), (34,15754445,32415)] ++
    [(34,15754473,32351), (41,15539244,24551), (33,15602741,21503), (41,15557164,16191), (33,15606325,13311)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9801162,3277), (0,9800889,5475), (0,9800791,6550), (0,14000609,20058), (0,15020334,26033), (0,15020404,26988), (0,15049076,22188), (0,15049006,23153), (0,15020453,28890), (0,15041838,15241), (0,15041908,14164), (0,15041957,12002), (0,15049125,20250), (0,9801169,3283), (0,9800826,5454), (0,9800847,6565), (0,14000252,22316), (0,14000399,23217), (0,13971937,25818), (0,13971727,27057)] ++
    [(0,13971580,29036), (0,14000588,20124), (0,14000441,22121), (0,14000231,23346), (0,13971769,25961), (0,13971916,26844), (0,13971559,29106), (53,9209333,32760), (49,15240547,32711), (39,15475628,32319), (32,15742069,32063), (32,15742349,31935), (32,15742377,31871), (42,15500716,31583), (42,15500660,31471), (42,15472044,30623), (42,15500646,30455), (42,15471988,28591), (42,15471974,28535), (39,15532972,25599)] ++
    [(32,15828085,21503), (32,15828365,19455), (32,15828393,18431), (33,15741621,16191), (33,15741845,16063), (33,15741866,15999), (35,15798517,15231), (35,15798685,15103), (35,15769845,14271), (35,15798699,14079), (33,15827637,13311), (35,15770013,12223), (35,15770027,12159), (33,15827861,11263), (33,15827882,10239)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,10212545,1467), (0,13734231,23280), (0,10051272,7509), (0,13676922,28008), (0,13730647,15256), (0,10212440,4350), (0,10058440,7341), (0,13730493,14192), (0,10137176,3558), (0,10137281,6603), (0,10212552,2429), (0,13677034,29912), (0,10058328,7454), (0,14468944,11891), (0,13734077,22440), (0,15904854,26037), (0,15847818,20251), (0,14533288,30827), (0,14554666,13150), (0,14465066,22246)] ++
    [(0,14554946,10989), (0,16337601,7603), (0,15829646,15246), (0,14522389,28070), (0,16405592,3326), (0,16394840,3550), (0,14562128,18331), (0,15847510,23157), (0,14533253,29877), (0,16405704,5501), (0,16394952,5613), (0,16405697,6587), (0,16394945,6643), (0,16337496,7390), (0,16337608,7533), (0,15829618,14163), (0,14516908,16352), (0,14562114,19293), (0,14520597,24248), (0,14463316,27128)] ++
    [(0,15905162,28891), (0,16199778,1530), (0,13873237,4604), (0,13758633,7290), (0,13758549,7484), (0,16092426,7625), (0,13733517,7636), (0,14554960,9971), (0,14554792,10099), (0,14554757,11181), (0,14468930,11949), (0,16426508,13214), (0,14468776,13939), (0,16340513,14110), (0,14468741,15021), (0,14468629,15134), (0,16430176,18347), (0,14561925,19317), (0,14465346,20309), (0,14465360,20363)] ++
    [(0,16430113,21230), (0,16430092,21238), (0,14465192,22411), (0,14465045,23270), (0,14465157,23381), (0,14533162,27950), (0,14533141,27958), (0,16362017,28006), (0,14533442,29853), (0,14522690,29909), (0,14522501,30101), (0,14533456,30811), (0,14522704,30923), (0,14522536,31051), (31,16288538,32711), (31,16306458,32319), (31,14562373,31671), (31,14562408,30575), (31,14562632,28383), (31,16421146,25599)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,12534466,1467), (0,13734231,23280), (0,10081295,26933), (0,10137281,6603), (0,13709801,25818), (0,16113804,7484), (0,12425266,25955), (0,10070599,29078), (0,13730479,15272), (0,10058433,7283), (0,12424580,26289), (0,10347330,13661), (0,10329410,21741), (0,15847818,20251), (0,16092244,7636), (0,12522692,9139), (0,10347050,11502), (0,12424244,26418), (0,10070543,27045), (0,14533288,30827)] ++
    [(0,16199764,2556), (0,14496580,27477), (0,16199820,4604), (0,16113748,7356), (0,14465192,22411), (0,14496300,29414), (0,16340492,15134), (0,12526276,17331), (0,16113930,7289), (0,16337608,7533), (0,16092300,7652), (0,16340548,15021), (0,12428164,26513), (0,16337496,7390), (0,14468944,11891), (0,14468776,13939), (0,14465360,20363), (0,15847566,23158), (0,13808081,24795), (0,14598808,3326)] ++
    [(0,14588056,3550), (0,14598864,5501), (0,14588112,5613), (0,16092426,7625), (0,13733545,7626), (0,13807801,24939), (0,12436354,25755), (0,12425602,25811), (0,12436018,25899), (0,14533456,30811), (0,14522704,30923), (0,14522536,31051), (40,16259796,32711), (40,14431340,32622), (40,14431564,32477), (40,16274132,32319)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9801162,3277), (0,9800889,5475), (0,11634063,10929), (0,9800791,6550), (0,11633594,9818), (0,10138681,21099), (0,13807759,25013), (0,9800826,5454), (0,11633559,10908), (0,13750415,23093), (0,10081337,25899), (0,9800847,6565), (0,11634105,9833), (0,11636618,3283), (0,16333408,22411), (0,14496580,27477), (0,16199778,1530), (0,16113748,7356), (0,14525252,30357), (0,14537376,30827)] ++
    [(0,12530196,2806), (0,12420002,11978), (0,16296672,21869), (0,10041871,23205), (0,10070543,27045), (0,16362080,31051), (0,16092244,7636), (0,14594720,18347), (0,16430148,19317), (0,10271786,21726), (0,13738361,22121), (0,13709689,25961), (53,10257653,32760), (43,12355252,32754), (43,16024820,32748), (53,15763125,32742), (46,14452067,32729), (46,16288419,32711), (50,12329716,32698), (50,16000628,32686)] ++
    [(50,12329702,32636), (50,16000614,32630), (50,9712766,32574), (44,14423724,32543), (50,12387060,31738), (50,16057972,31726), (38,14524972,31614), (50,12387046,30716), (50,16057958,30710), (38,14496300,30654), (50,9798782,29694), (44,14452396,29663), (41,14431340,16191), (37,14524972,15231), (37,14496300,14271), (41,14517356,13311)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9908682,1245), (0,9908311,2486), (0,9908409,4459), (0,9822673,3227), (0,11657338,5230), (0,11657359,6453), (0,9801162,3277), (0,9801169,3283), (0,11743697,2267), (0,11657674,3165), (0,9908367,4533), (0,9800847,6565), (0,11635834,5454), (0,9908346,1390), (0,9822393,5419), (0,11635897,5475), (0,9822295,6326), (0,9800791,6550), (0,14587160,3806), (0,14587104,5997)] ++
    [(0,14587076,7091), (54,16322915,32760), (56,13927711,32756), (53,16286956,32754), (53,16287068,32753), (53,16286949,32748), (56,13927739,32746), (53,16287075,32745), (43,16287404,32742), (53,16287005,32732), (53,16287019,32730), (56,13927907,32729), (43,16287572,32725), (43,16287586,32715), (49,16287075,32711), (56,13934879,32700), (53,16294124,32698), (53,16294236,32697), (50,16261868,32686), (50,16261980,32669)] ++
    [(48,16258403,32655), (53,16294117,32636), (56,13934907,32634), (53,16294243,32633), (50,16258284,32630), (50,16261987,32603), (48,16258396,32599), (43,16298156,32574), (48,16261868,32543), (53,16294173,32508), (53,16294187,32506), (56,13935075,32505), (50,16258396,32501), (50,16258403,32491), (48,16258284,32487), (43,16298324,32445), (48,16261980,32431), (43,16298338,32379), (48,16261987,32375), (49,16294243,32319)] ++
    [(52,16261917,32252), (52,16261931,32250), (52,16261987,32249), (56,13963551,31740), (53,16322796,31738), (53,16322908,31737), (50,16319212,31726), (50,16319324,31709), (48,16287075,31695), (50,16322796,31614), (47,16322915,31583), (50,16322908,31485), (47,16319331,31471), (48,16294243,31359), (53,16322789,30716), (56,13963579,30714), (53,16322915,30713), (50,16286956,30710), (50,16319331,30683), (48,16287068,30679)] ++
    [(50,16294124,30654), (47,16294243,30623), (50,16322915,30459), (47,16287075,30455), (48,16294236,30399), (43,16355500,29694), (48,16319212,29663), (48,16322796,29439), (53,16322845,28668), (53,16322859,28666), (56,13963747,28665), (50,16287068,28661), (50,16287075,28651), (48,16286956,28647), (50,16294236,28605), (47,16261987,28591), (50,16294243,28539), (47,16258403,28535), (48,16294124,28479), (43,16355668,27645)] ++
    [(48,16319324,27631), (48,16322908,27519), (43,16355682,26619), (48,16319331,26615), (48,16322915,26559), (49,16322915,25599), (52,16319261,24572), (52,16319275,24570), (52,16319331,24569), (52,16322845,16380), (52,16322859,16378), (52,16322915,16377)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_10_4_4 (adj7 c : ℕ)
    (hk6le : 4 + adj7 ≤ 4)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (10 - 4) + (7 - 4) ≤ 7 * 4)
    (hclo : 4 - adj7 ≤ 6 - 4 + c) (hchi : c ≤ 4) (hck7 : c ≤ 4 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 10 4 4 adj7 c) = true ∧
      exactSize 15 (10 - 4 - 4) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (10 - 4 - 4) := by
  have hcases : (adj7 = 0 ∧ c = 2) ∨ (adj7 = 0 ∧ c = 3) ∨ (adj7 = 0 ∧ c = 4) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,12297761,1886), (0,13732495,15237), (0,13995681,7626), (0,13993420,11988), (0,16340576,13939), (0,16339680,13677), (0,12154380,14494), (0,16425668,7091), (0,14464352,26507), (0,13995660,7636), (0,10135097,13131), (0,12297740,2974), (0,14555800,3550), (0,14554456,3806), (0,13993441,11978), (0,10049081,14091), (0,13731193,14153)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,13993441,11978), (0,12165244,22316), (0,13993231,15249), (0,14490392,19678), (0,12165223,23346), (0,16339680,13677), (0,13993420,11988), (0,16339652,14771), (0,13993273,14153), (0,13993084,14180), (0,12165601,20058), (0,12165580,20124), (0,14587160,3806), (0,13993063,15266), (0,12165433,22121), (0,12165391,23217), (10,14487788,29695), (10,14487900,27647), (10,14487907,26623)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(46,13927711,32764), (46,13927739,32762), (46,13927907,32761), (46,13928607,32758), (46,13928663,32757), (17,16288538,32755), (46,13928635,32750), (17,16288090,32749), (46,13928698,32747), (46,13930147,32743), (17,16287978,32734), (46,13928915,32733), (46,13928922,32731), (46,13930259,32727), (46,13930266,32719), (40,13899431,32702), (40,13899543,32701), (20,16258403,32699), (40,13899991,32695), (20,16259747,32687)] ++
    [(20,16259859,32671), (40,13899452,32638), (20,16258396,32637), (40,13899578,32635), (20,16259740,32631), (40,13900026,32623), (20,16259866,32607), (16,16258732,32575), (20,16258284,32510), (40,13899732,32509), (40,13899746,32507), (20,16259796,32503), (20,16259810,32495), (40,13900250,32479), (16,16258900,32447), (16,16258914,32383), (20,16258732,32254), (20,16258900,32253), (20,16258914,32251), (40,13901524,32247)] ++
    [(40,13901538,32239), (40,13901594,32223), (16,16259796,32191), (16,16259810,32127), (16,16259866,31999), (40,13928103,31742), (40,13928215,31741), (20,16287075,31739), (40,13928663,31735), (20,16288419,31727), (20,16288531,31711), (31,13928663,31679), (13,16287404,31615), (13,16287572,31487), (13,16288468,31231), (40,13928124,30718), (20,16287068,30717), (40,13928250,30715), (20,16288412,30711), (40,13928698,30703)] ++
    [(20,16288538,30687), (13,16258732,30655), (31,13928698,30591), (13,16287586,30463), (13,16288482,30207), (16,16287404,29695), (20,16286956,28670), (40,13928404,28669), (40,13928418,28667), (20,16288468,28663), (20,16288482,28655), (40,13928922,28639), (13,16258900,28607), (13,16258914,28543), (31,13928922,28415), (13,16288538,28159), (16,16287572,27647), (16,16287586,26623), (20,16287404,24574), (20,16287572,24573)] ++
    [(20,16287586,24571), (40,13930196,24567), (40,13930210,24559), (40,13930266,24543), (13,16259796,24511), (13,16259810,24447), (13,16259866,24319), (31,13930266,24063), (16,16288468,23551), (16,16288482,22527), (16,16288538,20479), (19,16287404,16382), (19,16287572,16381), (19,16287586,16379), (19,16288468,16375), (19,16288482,16367), (19,16288538,16351), (15,16259285,16319), (15,16259306,16255), (15,16259418,16127)] ++
    [(15,16259866,15871), (15,16287957,15359), (15,16287978,14335), (15,16288090,12287), (15,16288538,8191)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_10_5_2 (adj7 c : ℕ)
    (hk6le : 2 + adj7 ≤ 5)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (10 - 5) + (7 - 5) ≤ 7 * 2)
    (hclo : 5 - adj7 ≤ 6 - 2 + c) (hchi : c ≤ 2) (hck7 : c ≤ 5 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 10 5 2 adj7 c) = true ∧
      exactSize 15 (10 - 5 - 2) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (10 - 5 - 2) := by
  have hcases : (adj7 = 0 ∧ c = 1) ∨ (adj7 = 0 ∧ c = 2) ∨ (adj7 = 1 ∧ c = 0) ∨ (adj7 = 1 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9368646,3388), (0,13155884,28870), (0,9344391,6896), (0,13342252,17182), (0,13234732,11814), (0,13206319,15240), (0,13152559,26032), (0,15041845,14161), (0,15049013,22185), (0,15020341,26985), (0,14054929,12383), (0,9248582,20102), (0,9219014,22744), (0,13221999,23090), (0,13209196,7648), (0,13349420,8934), (0,9344454,3992), (0,16108554,19727), (0,13348972,4600), (0,9262022,11504)] ++
    [(0,9392775,20668), (0,15057077,22061), (0,14137361,1767), (0,16205322,1823), (0,16115722,11367), (0,14040593,20687)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,15518384,5214), (0,13283431,25010), (0,13283879,21164), (0,13276711,13140), (0,13276732,13194), (0,15521030,10460), (0,15022133,23139), (0,13971769,25961), (0,15051813,20238), (0,15043756,7664), (0,15066156,11942), (0,15510320,17626), (0,15057966,26925), (0,15518342,6302), (0,15521968,5326), (0,15025710,14101), (0,15509830,18646), (0,15042741,14149), (0,15057070,23091), (0,15049006,23153)] ++
    [(0,15041845,14161), (0,15050798,26981), (0,15517040,9310), (0,13283900,21106), (0,15521072,9434), (0,15510278,18652), (0,15065260,7608), (22,14899409,4095)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16199946,1529), (0,10056536,11806), (0,16137226,20687), (0,16092321,7650), (0,13873685,8950), (0,16108561,19735), (0,13677013,30936), (0,16091537,11973), (0,13758549,7484), (0,13866538,17246), (0,16105866,19995), (0,16147985,12447), (0,16115722,11367), (0,13737493,20358), (0,15835505,22252), (0,15848497,26042), (0,16199953,2553), (0,16091530,11971), (0,16105873,19997), (0,16137233,20695)] ++
    [(0,16406145,10927), (0,16147978,12383), (0,16201738,1767), (0,13758570,7482), (0,16092433,7633), (0,16108554,19727), (0,15837710,27116), (0,16114700,11830), (0,15902222,14292), (0,16197132,17310), (0,16134538,24795), (0,15904945,26990), (0,16205322,1823), (0,16201745,2791), (0,16205329,2847), (0,13873237,4604), (0,16405704,5501), (0,16405697,6587), (0,16394945,6643), (0,16113930,7289)] ++
    [(0,16113937,7353), (0,16337608,7533), (0,16337601,7603), (0,16092426,7625), (0,16406152,9847), (0,16394056,9971), (0,16336712,11891), (0,16336705,11949), (0,15902257,15306), (0,15816206,16212), (0,15816241,16266), (0,16398984,18319), (0,16398977,19287), (0,16397633,19293), (0,15905806,22204), (0,15905841,23162), (0,15904910,26038), (25,16041606,32693), (25,16041648,32619), (25,16127622,31733)] ++
    [(25,16134790,31677), (25,16135238,31671), (25,16127664,30699), (25,16134832,30587), (25,16135280,30575)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,12940844,12318), (0,12926508,20678), (0,12923372,24792), (0,16113930,7289), (0,16115722,11367), (0,16100364,20358), (0,16205322,1823), (0,16092300,7652), (0,16097676,20376), (0,16091530,11971), (0,13702703,29524), (0,16307396,14771), (0,16307844,15021), (0,16090508,12016), (0,16108554,19727), (0,16105866,19995), (0,15783474,14219), (0,15776306,22131), (0,15774066,25965), (0,16092426,7625)] ++
    [(0,16199820,4604), (0,16200716,8950), (0,16113804,7484), (0,16114700,11830), (0,16197132,17310), (0,13808151,21180), (0,16296644,22963), (0,15847566,23158), (0,13807703,25014), (0,15848462,27004), (0,15837710,27116), (0,15773877,29037), (0,15774773,29299), (0,15771189,29579), (27,15996596,32746), (59,16008846,32693), (27,16003764,32634), (27,16004212,32622), (26,16008881,32619)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,13543544,1358), (0,8750574,10889), (0,13457479,6294), (0,8750581,9809), (0,8752821,5445), (0,15307173,19994), (0,8752814,6531), (0,15249836,24796), (0,13805113,13131), (0,13542151,2716), (0,13456184,9306), (0,13805071,13205), (0,15309868,19734), (0,15252517,20686), (0,15406629,1822), (0,15832110,27437), (0,15263269,12382), (0,16300704,22411), (0,9014397,5452), (0,9014383,6546)] ++
    [(0,15263276,12446), (0,15831214,23347), (0,13543495,2454), (0,13457528,5198), (0,9800847,6565), (0,9012157,9810), (0,9012143,10892), (56,15762677,32760), (60,16025254,32756), (60,16025268,32746), (56,15763125,32742), (55,16259747,32487), (55,16258403,32249), (55,16288419,28647), (55,16287075,24569)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_10_5_3 (adj7 c : ℕ)
    (hk6le : 3 + adj7 ≤ 5)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (10 - 5) + (7 - 5) ≤ 7 * 3)
    (hclo : 5 - adj7 ≤ 6 - 3 + c) (hchi : c ≤ 3) (hck7 : c ≤ 5 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 10 5 3 adj7 c) = true ∧
      exactSize 15 (10 - 5 - 3) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (10 - 5 - 3) := by
  have hcases : (adj7 = 0 ∧ c = 2) ∨ (adj7 = 0 ∧ c = 3) ∨ (adj7 = 1 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 2) ∨ (adj7 = 1 ∧ c = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9347646,6000), (0,9261623,14760), (0,15049125,20250), (0,15020460,28892), (0,15041957,12002), (0,14037135,25013), (0,14008505,22059), (0,9218622,22888), (0,13994169,14147)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,15041957,12002), (0,15049132,20252), (0,15020453,28890), (0,15049013,22185), (0,15041845,14161), (0,15020341,26985), (0,16307396,14771), (0,16296644,22963), (0,15041838,15241), (0,15049006,23153), (0,13971937,25818), (22,16261987,8191)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,10212545,1467), (0,13734231,23280), (0,10137281,6603), (0,16113804,7484), (0,14468944,11891), (0,16362052,30101), (0,16426564,11181), (0,15847538,22187), (0,14533456,30811), (0,16394840,3550), (0,16199820,4604), (0,16092300,7652), (0,16405704,5501), (0,16337608,7533)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16199778,1530), (0,10081295,26933), (0,16113748,7356), (0,16092258,7626), (0,16340576,13939), (0,14496608,26507), (0,16333380,23381), (0,16340548,15021), (0,13807801,24939), (0,15774101,26846), (0,15828085,14193), (0,16113762,7290), (0,16092244,7636), (0,10070585,25955)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,9801162,3277), (0,9800889,5475), (0,9800791,6550), (0,15831466,20062), (0,15831221,22317), (0,15831382,23219), (0,15774122,25822), (0,15774038,27059), (0,15773877,29037), (0,9801169,3283), (0,9800826,5454), (0,9800847,6565), (56,16287005,32764), (56,16287019,32762), (56,16287075,32761)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_10_5_4 (adj7 c : ℕ)
    (hk6le : 4 + adj7 ≤ 5)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (10 - 5) + (7 - 5) ≤ 7 * 4)
    (hclo : 5 - adj7 ≤ 6 - 4 + c) (hchi : c ≤ 4) (hck7 : c ≤ 5 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 10 5 4 adj7 c) = true ∧
      exactSize 15 (10 - 5 - 4) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (10 - 5 - 4) := by
  have hcases : (adj7 = 0 ∧ c = 3) ∨ (adj7 = 0 ∧ c = 4) ∨ (adj7 = 1 ∧ c = 2) ∨ (adj7 = 1 ∧ c = 3) ∨ (adj7 = 1 ∧ c = 4) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,13993441,11978), (0,16425696,5997), (0,16339652,14771)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(27,16258732,32766), (27,16258900,32765), (27,16258914,32763), (27,16259796,32759), (27,16259810,32751), (27,16259866,32735), (26,16259285,32703), (26,16259306,32639), (26,16259418,32511), (26,16259866,32255), (25,16259285,31743), (25,16259306,30719), (25,16259418,28671), (25,16259866,24575), (24,16259866,16383)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,10135097,13131), (0,14555800,3550), (0,14521668,30357)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,14587160,3806), (0,16339680,13677), (0,14587076,7091)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(60,16287404,32766), (60,16287572,32765), (60,16287586,32763), (60,16288468,32759), (60,16288482,32751), (60,16288538,32735), (59,16259285,32703), (59,16259306,32639), (59,16259418,32511), (59,16259866,32255), (59,16287957,31743), (59,16287978,30719), (59,16288090,28671), (59,16288538,24575), (58,16288538,16383)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_10_5_5 (adj7 c : ℕ)
    (hk6le : 5 + adj7 ≤ 5)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (10 - 5) + (7 - 5) ≤ 7 * 5)
    (hclo : 5 - adj7 ≤ 6 - 5 + c) (hchi : c ≤ 5) (hck7 : c ≤ 5 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 10 5 5 adj7 c) = true ∧
      exactSize 15 (10 - 5 - 5) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (10 - 5 - 5) := by
  have hcases : (adj7 = 0 ∧ c = 4) ∨ (adj7 = 0 ∧ c = 5) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(21,14453530,32767)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(28,16275665,32767)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_10_6_2 (adj7 c : ℕ)
    (hk6le : 2 + adj7 ≤ 6)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (10 - 6) + (7 - 6) ≤ 7 * 2)
    (hclo : 6 - adj7 ≤ 6 - 2 + c) (hchi : c ≤ 2) (hck7 : c ≤ 6 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 10 6 2 adj7 c) = true ∧
      exactSize 15 (10 - 6 - 2) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (10 - 6 - 2) := by
  have hcases : (adj7 = 0 ∧ c = 2) ∨ (adj7 = 1 ∧ c = 1) ∨ (adj7 = 1 ∧ c = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,15151269,5624), (0,15152172,10982), (0,15025710,14101), (0,15148588,19230), (0,15020341,26985), (0,15049013,22185), (0,15085742,25011), (0,15033893,28766), (0,15083061,13195), (0,15043756,7664)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16199946,1529), (0,16082444,30750), (0,16091530,11971), (0,16092300,7652), (0,16205322,1823), (0,16200716,8950), (0,16359756,24248), (0,15816206,16212), (0,16137226,20687), (0,16108554,19727), (0,16331084,27128), (0,16113930,7289), (0,16114700,11830)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,15518384,5214), (0,15516998,10398), (0,16300704,22411), (0,16300676,23381), (0,15774066,25965), (0,16307872,13939), (0,16307844,15021), (0,15774038,27059), (0,15509872,17614), (0,15252524,20694), (0,15521072,9434), (0,15521030,10460), (61,16261987,32761), (61,16263779,32743), (61,16274531,32575)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_10_6_3 (adj7 c : ℕ)
    (hk6le : 3 + adj7 ≤ 6)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (10 - 6) + (7 - 6) ≤ 7 * 3)
    (hclo : 6 - adj7 ≤ 6 - 3 + c) (hchi : c ≤ 3) (hck7 : c ≤ 6 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 10 6 3 adj7 c) = true ∧
      exactSize 15 (10 - 6 - 3) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (10 - 6 - 3) := by
  have hcases : (adj7 = 0 ∧ c = 3) ∨ (adj7 = 1 ∧ c = 2) ∨ (adj7 = 1 ∧ c = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,15041957,12002), (0,15049132,20252), (0,15020453,28890)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16199778,1530), (0,16340548,15021), (0,15829618,14163)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16307480,11486), (0,16296672,21869), (0,16307396,14771)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_10_6_4 (adj7 c : ℕ)
    (hk6le : 4 + adj7 ≤ 6)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (10 - 6) + (7 - 6) ≤ 7 * 4)
    (hclo : 6 - adj7 ≤ 6 - 4 + c) (hchi : c ≤ 4) (hck7 : c ≤ 6 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 10 6 4 adj7 c) = true ∧
      exactSize 15 (10 - 6 - 4) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (10 - 6 - 4) := by
  have hcases : (adj7 = 0 ∧ c = 4) ∨ (adj7 = 1 ∧ c = 3) ∨ (adj7 = 1 ∧ c = 4) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(29,16288538,32767)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(0,16425752,3806)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(62,16259866,32767)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_10_7_1 (adj7 c : ℕ)
    (hk6le : 1 + adj7 ≤ 7)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (10 - 7) + (7 - 7) ≤ 7 * 1)
    (hclo : 7 - adj7 ≤ 6 - 1 + c) (hchi : c ≤ 1) (hck7 : c ≤ 7 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 10 7 1 adj7 c) = true ∧
      exactSize 15 (10 - 7 - 1) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (10 - 7 - 1) := by
  have hcases : (adj7 = 1 ∧ c = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(71,16060702,32764), (67,15798517,32762), (67,15798685,32761), (71,16062494,32758), (71,16062662,32757), (69,16025814,32755), (67,15799861,32750), (69,16025366,32749), (69,15502130,32747), (67,15801373,32743), (69,16025254,32734), (67,15800197,32733), (69,15502242,32731), (67,15801541,32727), (69,15502690,32719), (71,16073246,32702), (71,16073414,32701), (69,16040150,32699), (71,16074310,32695), (69,16041494,32687)] ++
    [(69,16041606,32671), (67,15807029,32638), (69,16036118,32637), (69,15520050,32635), (69,16037910,32631), (69,15521842,32623), (64,16275665,32607), (67,15819293,32575), (69,16036006,32510), (67,15807365,32509), (69,15520162,32507), (69,16038022,32503), (64,16272081,32495), (69,15522178,32479), (67,15819461,32447), (69,15524194,32383), (69,16036902,32254), (69,16037126,32253), (64,16271185,32251), (67,15809605,32247)] ++
    [(69,15522850,32239), (69,15523074,32223), (67,15820357,32191), (69,15526434,32127), (69,15526658,31999), (71,16130590,31742), (71,16130758,31741), (69,16126166,31739), (71,16131654,31735), (69,16127510,31727), (69,16127622,31711), (71,16135238,31679), (69,16134678,31615), (69,16134790,31487), (69,16135238,31231), (67,15835701,30718), (69,16093462,30717), (69,15634738,30715), (69,16095254,30711), (69,15636530,30703)] ++
    [(64,16419025,30687), (69,16106006,30655), (69,15647282,30591), (64,16433361,30463), (64,16434705,30207), (67,15933981,29695), (69,16093350,28670), (67,15836037,28669), (69,15634850,28667), (69,16095366,28663), (64,16386769,28655), (69,15636866,28639), (69,16106118,28607), (64,16404689,28543), (69,15647618,28415), (64,16434817,28159), (67,15934149,27647), (69,15667554,26623), (69,16094246,24574), (69,16094470,24573)] ++
    [(64,16385873,24571), (67,15838277,24567), (69,15637538,24559), (69,15637762,24543), (69,16106566,24511), (64,16406033,24447), (64,16406145,24319), (69,15649858,24063), (67,15935045,23551), (69,15669794,22527), (69,15670018,20479), (69,16097830,16382), (69,16098054,16381), (64,16396625,16379), (69,16099398,16375), (64,16398865,16367), (64,16398977,16351), (67,15852613,16319), (69,15655458,16255), (69,15655682,16127)] ++
    [(69,15657026,15871), (67,15938629,15359), (69,15684130,14335), (69,15684354,12287), (69,15685698,8191)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_10_7_2 (adj7 c : ℕ)
    (hk6le : 2 + adj7 ≤ 7)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (10 - 7) + (7 - 7) ≤ 7 * 2)
    (hclo : 7 - adj7 ≤ 6 - 2 + c) (hchi : c ≤ 2) (hck7 : c ≤ 7 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 10 7 2 adj7 c) = true ∧
      exactSize 15 (10 - 7 - 2) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (10 - 7 - 2) := by
  have hcases : (adj7 = 1 ∧ c = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(70,16359980,32766), (67,16322845,32765), (67,16322859,32763), (67,16324637,32759), (67,16324651,32751), (69,16287404,32735), (67,16335389,32703), (67,16335403,32639), (69,16298156,32511), (69,16299052,32255), (67,16392733,31743), (67,16392747,30719), (69,16355500,28671), (69,16356396,24575), (69,16359980,16383)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step2_cert_10_7_3 (adj7 c : ℕ)
    (hk6le : 3 + adj7 ≤ 7)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (10 - 7) + (7 - 7) ≤ 7 * 3)
    (hclo : 7 - adj7 ≤ 6 - 3 + c) (hchi : c ≤ 3) (hck7 : c ≤ 7 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 10 7 3 adj7 c) = true ∧
      exactSize 15 (10 - 7 - 3) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (10 - 7 - 3) := by
  have hcases : (adj7 = 1 ∧ c = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(71,16322915,32767)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

private lemma step2_cert_6_2 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (6 - 2) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 2) (hk6rem : k6 ≤ 6 - 2)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (6 - 2) + (7 - 2) ≤ 7 * k6)
    (hnotk4 : ¬ (6 = 10 ∧ 2 = 3 ∧ k6 = 2))
    (hclo : 2 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 2 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 6 2 k6 adj7 c) = true ∧
      exactSize 15 (6 - 2 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (6 - 2 - k6) := by
  have hcases : k6 = 2 := by omega
  rcases hcases with rfl
  · exact step2_cert_6_2_2 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_6_3 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (6 - 3) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 3) (hk6rem : k6 ≤ 6 - 3)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (6 - 3) + (7 - 3) ≤ 7 * k6)
    (hnotk4 : ¬ (6 = 10 ∧ 3 = 3 ∧ k6 = 2))
    (hclo : 3 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 3 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 6 3 k6 adj7 c) = true ∧
      exactSize 15 (6 - 3 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (6 - 3 - k6) := by
  have hcases : k6 = 1 ∨ k6 = 2 ∨ k6 = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact step2_cert_6_3_1 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_6_3_2 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_6_3_3 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_6_4 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (6 - 4) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 4) (hk6rem : k6 ≤ 6 - 4)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (6 - 4) + (7 - 4) ≤ 7 * k6)
    (hnotk4 : ¬ (6 = 10 ∧ 4 = 3 ∧ k6 = 2))
    (hclo : 4 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 4 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 6 4 k6 adj7 c) = true ∧
      exactSize 15 (6 - 4 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (6 - 4 - k6) := by
  have hcases : k6 = 1 ∨ k6 = 2 := by omega
  rcases hcases with rfl | rfl
  · exact step2_cert_6_4_1 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_6_4_2 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_6_5 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (6 - 5) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 5) (hk6rem : k6 ≤ 6 - 5)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (6 - 5) + (7 - 5) ≤ 7 * k6)
    (hnotk4 : ¬ (6 = 10 ∧ 5 = 3 ∧ k6 = 2))
    (hclo : 5 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 5 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 6 5 k6 adj7 c) = true ∧
      exactSize 15 (6 - 5 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (6 - 5 - k6) := by
  have hcases : k6 = 1 := by omega
  rcases hcases with rfl
  · exact step2_cert_6_5_1 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_6_6 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (6 - 6) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 6) (hk6rem : k6 ≤ 6 - 6)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (6 - 6) + (7 - 6) ≤ 7 * k6)
    (hnotk4 : ¬ (6 = 10 ∧ 6 = 3 ∧ k6 = 2))
    (hclo : 6 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 6 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 6 6 k6 adj7 c) = true ∧
      exactSize 15 (6 - 6 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (6 - 6 - k6) := by
  have hcases : k6 = 0 := by omega
  rcases hcases with rfl
  · exact step2_cert_6_6_0 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_7_2 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (7 - 2) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 2) (hk6rem : k6 ≤ 7 - 2)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (7 - 2) + (7 - 2) ≤ 7 * k6)
    (hnotk4 : ¬ (7 = 10 ∧ 2 = 3 ∧ k6 = 2))
    (hclo : 2 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 2 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 7 2 k6 adj7 c) = true ∧
      exactSize 15 (7 - 2 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (7 - 2 - k6) := by
  have hcases : k6 = 2 := by omega
  rcases hcases with rfl
  · exact step2_cert_7_2_2 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_7_3 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (7 - 3) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 3) (hk6rem : k6 ≤ 7 - 3)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (7 - 3) + (7 - 3) ≤ 7 * k6)
    (hnotk4 : ¬ (7 = 10 ∧ 3 = 3 ∧ k6 = 2))
    (hclo : 3 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 3 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 7 3 k6 adj7 c) = true ∧
      exactSize 15 (7 - 3 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (7 - 3 - k6) := by
  have hcases : k6 = 2 ∨ k6 = 3 := by omega
  rcases hcases with rfl | rfl
  · exact step2_cert_7_3_2 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_7_3_3 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_7_4 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (7 - 4) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 4) (hk6rem : k6 ≤ 7 - 4)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (7 - 4) + (7 - 4) ≤ 7 * k6)
    (hnotk4 : ¬ (7 = 10 ∧ 4 = 3 ∧ k6 = 2))
    (hclo : 4 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 4 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 7 4 k6 adj7 c) = true ∧
      exactSize 15 (7 - 4 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (7 - 4 - k6) := by
  have hcases : k6 = 1 ∨ k6 = 2 ∨ k6 = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact step2_cert_7_4_1 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_7_4_2 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_7_4_3 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_7_5 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (7 - 5) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 5) (hk6rem : k6 ≤ 7 - 5)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (7 - 5) + (7 - 5) ≤ 7 * k6)
    (hnotk4 : ¬ (7 = 10 ∧ 5 = 3 ∧ k6 = 2))
    (hclo : 5 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 5 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 7 5 k6 adj7 c) = true ∧
      exactSize 15 (7 - 5 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (7 - 5 - k6) := by
  have hcases : k6 = 1 ∨ k6 = 2 := by omega
  rcases hcases with rfl | rfl
  · exact step2_cert_7_5_1 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_7_5_2 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_7_6 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (7 - 6) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 6) (hk6rem : k6 ≤ 7 - 6)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (7 - 6) + (7 - 6) ≤ 7 * k6)
    (hnotk4 : ¬ (7 = 10 ∧ 6 = 3 ∧ k6 = 2))
    (hclo : 6 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 6 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 7 6 k6 adj7 c) = true ∧
      exactSize 15 (7 - 6 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (7 - 6 - k6) := by
  have hcases : k6 = 1 := by omega
  rcases hcases with rfl
  · exact step2_cert_7_6_1 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_7_7 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (7 - 7) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 7) (hk6rem : k6 ≤ 7 - 7)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (7 - 7) + (7 - 7) ≤ 7 * k6)
    (hnotk4 : ¬ (7 = 10 ∧ 7 = 3 ∧ k6 = 2))
    (hclo : 7 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 7 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 7 7 k6 adj7 c) = true ∧
      exactSize 15 (7 - 7 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (7 - 7 - k6) := by
  have hcases : k6 = 0 := by omega
  rcases hcases with rfl
  · exact step2_cert_7_7_0 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_8_2 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (8 - 2) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 2) (hk6rem : k6 ≤ 8 - 2)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (8 - 2) + (7 - 2) ≤ 7 * k6)
    (hnotk4 : ¬ (8 = 10 ∧ 2 = 3 ∧ k6 = 2))
    (hclo : 2 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 2 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 8 2 k6 adj7 c) = true ∧
      exactSize 15 (8 - 2 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (8 - 2 - k6) := by
  have hcases : k6 = 2 := by omega
  rcases hcases with rfl
  · exact step2_cert_8_2_2 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_8_3 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (8 - 3) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 3) (hk6rem : k6 ≤ 8 - 3)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (8 - 3) + (7 - 3) ≤ 7 * k6)
    (hnotk4 : ¬ (8 = 10 ∧ 3 = 3 ∧ k6 = 2))
    (hclo : 3 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 3 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 8 3 k6 adj7 c) = true ∧
      exactSize 15 (8 - 3 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (8 - 3 - k6) := by
  have hcases : k6 = 2 ∨ k6 = 3 := by omega
  rcases hcases with rfl | rfl
  · exact step2_cert_8_3_2 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_8_3_3 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_8_4 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (8 - 4) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 4) (hk6rem : k6 ≤ 8 - 4)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (8 - 4) + (7 - 4) ≤ 7 * k6)
    (hnotk4 : ¬ (8 = 10 ∧ 4 = 3 ∧ k6 = 2))
    (hclo : 4 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 4 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 8 4 k6 adj7 c) = true ∧
      exactSize 15 (8 - 4 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (8 - 4 - k6) := by
  have hcases : k6 = 2 ∨ k6 = 3 ∨ k6 = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact step2_cert_8_4_2 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_8_4_3 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_8_4_4 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_8_5 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (8 - 5) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 5) (hk6rem : k6 ≤ 8 - 5)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (8 - 5) + (7 - 5) ≤ 7 * k6)
    (hnotk4 : ¬ (8 = 10 ∧ 5 = 3 ∧ k6 = 2))
    (hclo : 5 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 5 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 8 5 k6 adj7 c) = true ∧
      exactSize 15 (8 - 5 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (8 - 5 - k6) := by
  have hcases : k6 = 1 ∨ k6 = 2 ∨ k6 = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact step2_cert_8_5_1 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_8_5_2 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_8_5_3 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_8_6 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (8 - 6) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 6) (hk6rem : k6 ≤ 8 - 6)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (8 - 6) + (7 - 6) ≤ 7 * k6)
    (hnotk4 : ¬ (8 = 10 ∧ 6 = 3 ∧ k6 = 2))
    (hclo : 6 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 6 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 8 6 k6 adj7 c) = true ∧
      exactSize 15 (8 - 6 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (8 - 6 - k6) := by
  have hcases : k6 = 1 ∨ k6 = 2 := by omega
  rcases hcases with rfl | rfl
  · exact step2_cert_8_6_1 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_8_6_2 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_8_7 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (8 - 7) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 7) (hk6rem : k6 ≤ 8 - 7)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (8 - 7) + (7 - 7) ≤ 7 * k6)
    (hnotk4 : ¬ (8 = 10 ∧ 7 = 3 ∧ k6 = 2))
    (hclo : 7 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 7 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 8 7 k6 adj7 c) = true ∧
      exactSize 15 (8 - 7 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (8 - 7 - k6) := by
  have hcases : k6 = 1 := by omega
  rcases hcases with rfl
  · exact step2_cert_8_7_1 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_9_3 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (9 - 3) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 3) (hk6rem : k6 ≤ 9 - 3)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (9 - 3) + (7 - 3) ≤ 7 * k6)
    (hnotk4 : ¬ (9 = 10 ∧ 3 = 3 ∧ k6 = 2))
    (hclo : 3 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 3 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 9 3 k6 adj7 c) = true ∧
      exactSize 15 (9 - 3 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (9 - 3 - k6) := by
  have hcases : k6 = 2 ∨ k6 = 3 := by omega
  rcases hcases with rfl | rfl
  · exact step2_cert_9_3_2 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_9_3_3 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_9_4 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (9 - 4) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 4) (hk6rem : k6 ≤ 9 - 4)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (9 - 4) + (7 - 4) ≤ 7 * k6)
    (hnotk4 : ¬ (9 = 10 ∧ 4 = 3 ∧ k6 = 2))
    (hclo : 4 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 4 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 9 4 k6 adj7 c) = true ∧
      exactSize 15 (9 - 4 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (9 - 4 - k6) := by
  have hcases : k6 = 2 ∨ k6 = 3 ∨ k6 = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact step2_cert_9_4_2 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_9_4_3 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_9_4_4 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_9_5 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (9 - 5) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 5) (hk6rem : k6 ≤ 9 - 5)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (9 - 5) + (7 - 5) ≤ 7 * k6)
    (hnotk4 : ¬ (9 = 10 ∧ 5 = 3 ∧ k6 = 2))
    (hclo : 5 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 5 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 9 5 k6 adj7 c) = true ∧
      exactSize 15 (9 - 5 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (9 - 5 - k6) := by
  have hcases : k6 = 2 ∨ k6 = 3 ∨ k6 = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact step2_cert_9_5_2 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_9_5_3 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_9_5_4 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_9_6 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (9 - 6) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 6) (hk6rem : k6 ≤ 9 - 6)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (9 - 6) + (7 - 6) ≤ 7 * k6)
    (hnotk4 : ¬ (9 = 10 ∧ 6 = 3 ∧ k6 = 2))
    (hclo : 6 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 6 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 9 6 k6 adj7 c) = true ∧
      exactSize 15 (9 - 6 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (9 - 6 - k6) := by
  have hcases : k6 = 1 ∨ k6 = 2 ∨ k6 = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact step2_cert_9_6_1 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_9_6_2 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_9_6_3 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_9_7 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (9 - 7) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 7) (hk6rem : k6 ≤ 9 - 7)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (9 - 7) + (7 - 7) ≤ 7 * k6)
    (hnotk4 : ¬ (9 = 10 ∧ 7 = 3 ∧ k6 = 2))
    (hclo : 7 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 7 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 9 7 k6 adj7 c) = true ∧
      exactSize 15 (9 - 7 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (9 - 7 - k6) := by
  have hcases : k6 = 1 ∨ k6 = 2 := by omega
  rcases hcases with rfl | rfl
  · exact step2_cert_9_7_1 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_9_7_2 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_10_3 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (10 - 3) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 3) (hk6rem : k6 ≤ 10 - 3)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (10 - 3) + (7 - 3) ≤ 7 * k6)
    (hnotk4 : ¬ (10 = 10 ∧ 3 = 3 ∧ k6 = 2))
    (hclo : 3 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 3 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 10 3 k6 adj7 c) = true ∧
      exactSize 15 (10 - 3 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (10 - 3 - k6) := by
  have hcases : k6 = 3 := by omega
  rcases hcases with rfl
  · exact step2_cert_10_3_3 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_10_4 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (10 - 4) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 4) (hk6rem : k6 ≤ 10 - 4)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (10 - 4) + (7 - 4) ≤ 7 * k6)
    (hnotk4 : ¬ (10 = 10 ∧ 4 = 3 ∧ k6 = 2))
    (hclo : 4 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 4 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 10 4 k6 adj7 c) = true ∧
      exactSize 15 (10 - 4 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (10 - 4 - k6) := by
  have hcases : k6 = 2 ∨ k6 = 3 ∨ k6 = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact step2_cert_10_4_2 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_10_4_3 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_10_4_4 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_10_5 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (10 - 5) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 5) (hk6rem : k6 ≤ 10 - 5)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (10 - 5) + (7 - 5) ≤ 7 * k6)
    (hnotk4 : ¬ (10 = 10 ∧ 5 = 3 ∧ k6 = 2))
    (hclo : 5 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 5 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 10 5 k6 adj7 c) = true ∧
      exactSize 15 (10 - 5 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (10 - 5 - k6) := by
  have hcases : k6 = 2 ∨ k6 = 3 ∨ k6 = 4 ∨ k6 = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact step2_cert_10_5_2 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_10_5_3 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_10_5_4 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_10_5_5 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_10_6 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (10 - 6) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 6) (hk6rem : k6 ≤ 10 - 6)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (10 - 6) + (7 - 6) ≤ 7 * k6)
    (hnotk4 : ¬ (10 = 10 ∧ 6 = 3 ∧ k6 = 2))
    (hclo : 6 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 6 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 10 6 k6 adj7 c) = true ∧
      exactSize 15 (10 - 6 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (10 - 6 - k6) := by
  have hcases : k6 = 2 ∨ k6 = 3 ∨ k6 = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact step2_cert_10_6_2 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_10_6_3 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_10_6_4 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_10_7 (k6 adj7 c : ℕ)
    (hk6lo : 2 * (10 - 7) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ 7) (hk6rem : k6 ≤ 10 - 7)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (10 - 7) + (7 - 7) ≤ 7 * k6)
    (hnotk4 : ¬ (10 = 10 ∧ 7 = 3 ∧ k6 = 2))
    (hclo : 7 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ 7 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 10 7 k6 adj7 c) = true ∧
      exactSize 15 (10 - 7 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (10 - 7 - k6) := by
  have hcases : k6 = 1 ∨ k6 = 2 ∨ k6 = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact step2_cert_10_7_1 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_10_7_2 adj7 c hk6le hadj hadj_tight hclo hchi hck7
  · exact step2_cert_10_7_3 adj7 c hk6le hadj hadj_tight hclo hchi hck7

private lemma step2_cert_all (e k7 k6 adj7 c : ℕ)
    (he : e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 9 ∨ e = 10)
    (hk7lo : 2 * e ≤ 8 * k7) (hk7hi : k7 ≤ 7) (hk7e : k7 ≤ e)
    (hk6lo : 2 * (e - k7) ≤ 7 * k6) (hk6hi : k6 ≤ 6) (hk6le : k6 + adj7 ≤ k7) (hk6rem : k6 ≤ e - k7)
    (hadj : adj7 = 0 ∨ adj7 = 1)
    (hadj_tight : adj7 = 1 → 2 * (e - k7) + (7 - k7) ≤ 7 * k6)
    (hnotk4 : ¬ (e = 10 ∧ k7 = 3 ∧ k6 = 2))
    (hclo : k7 - adj7 ≤ 6 - k6 + c) (hchi : c ≤ k6) (hck7 : c ≤ k7 - adj7) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK2 e k7 k6 adj7 c) = true ∧
      exactSize 15 (e - k7 - k6) &&& (rs.map (fun r => r.2.2)).foldr (fun m acc => free 15 m ||| acc) 0 =
        exactSize 15 (e - k7 - k6) := by
  rcases he with rfl | rfl | rfl | rfl | rfl
  · have hk7 : k7 = 2 ∨ k7 = 3 ∨ k7 = 4 ∨ k7 = 5 ∨ k7 = 6 := by omega
    rcases hk7 with rfl | rfl | rfl | rfl | rfl
    · exact step2_cert_6_2 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7
    · exact step2_cert_6_3 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7
    · exact step2_cert_6_4 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7
    · exact step2_cert_6_5 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7
    · exact step2_cert_6_6 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7
  · have hk7 : k7 = 2 ∨ k7 = 3 ∨ k7 = 4 ∨ k7 = 5 ∨ k7 = 6 ∨ k7 = 7 := by omega
    rcases hk7 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact step2_cert_7_2 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7
    · exact step2_cert_7_3 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7
    · exact step2_cert_7_4 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7
    · exact step2_cert_7_5 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7
    · exact step2_cert_7_6 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7
    · exact step2_cert_7_7 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7
  · have hk7 : k7 = 2 ∨ k7 = 3 ∨ k7 = 4 ∨ k7 = 5 ∨ k7 = 6 ∨ k7 = 7 := by omega
    rcases hk7 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact step2_cert_8_2 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7
    · exact step2_cert_8_3 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7
    · exact step2_cert_8_4 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7
    · exact step2_cert_8_5 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7
    · exact step2_cert_8_6 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7
    · exact step2_cert_8_7 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7
  · have hk7 : k7 = 3 ∨ k7 = 4 ∨ k7 = 5 ∨ k7 = 6 ∨ k7 = 7 := by omega
    rcases hk7 with rfl | rfl | rfl | rfl | rfl
    · exact step2_cert_9_3 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7
    · exact step2_cert_9_4 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7
    · exact step2_cert_9_5 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7
    · exact step2_cert_9_6 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7
    · exact step2_cert_9_7 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7
  · have hk7 : k7 = 3 ∨ k7 = 4 ∨ k7 = 5 ∨ k7 = 6 ∨ k7 = 7 := by omega
    rcases hk7 with rfl | rfl | rfl | rfl | rfl
    · exact step2_cert_10_3 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7
    · exact step2_cert_10_4 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7
    · exact step2_cert_10_5 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7
    · exact step2_cert_10_6 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7
    · exact step2_cert_10_7 k6 adj7 c hk6lo hk6hi hk6le hk6rem hadj hadj_tight hnotk4 hclo hchi hck7

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step3_cert_chunk_0 (r : Fin 71) (hlo : 0 ≤ r.val) (hhi : r.val < 10) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK3 (badBArr r)) = true ∧
      exactSize 17 (18 - badBeArr r) &&& (rs.map (fun row => row.2.2)).foldr (fun m acc => free 17 m ||| acc) 0 =
        exactSize 17 (18 - badBeArr r) := by
  have hr : r = (0 : Fin 71) ∨ r = (1 : Fin 71) ∨ r = (2 : Fin 71) ∨ r = (3 : Fin 71) ∨ r = (4 : Fin 71) ∨ r = (5 : Fin 71) ∨ r = (6 : Fin 71) ∨ r = (7 : Fin 71) ∨ r = (8 : Fin 71) ∨ r = (9 : Fin 71) := by
    rcases r with ⟨rv, hrv⟩
    simp only [Fin.ext_iff]
    dsimp only at hlo hhi ⊢
    omega
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9476852130,3), (1,9457683012,12), (1,4976852130,768), (1,4957683012,3072), (1,9478136052,20), (1,9471830625,24), (1,9487316502,34), (1,9483715620,65), (1,4978136052,5120), (1,4971830625,6144), (1,4987316502,8704), (1,4983715620,16640), (1,9438175260,129), (1,9431872506,130), (1,9417380265,40), (1,9413782056,68), (1,4938175260,33024), (1,4931872506,33280), (1,4917380265,10240), (1,4913782056,17408)] ++
    [(1,3025146798,61680)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9617248530,36), (1,9612745830,72), (1,9627154830,144), (0,1,257), (0,2,514), (1,6917248530,9216), (1,6912745830,18432), (1,6927154830,36864), (1,9617245830,40), (1,9612748530,68), (2,7986541230,1152), (1,6917245830,10240), (1,6912754830,20480), (1,9671254830,48), (2,9786541230,32772), (1,7469830152,1048), (1,7413069825,32864), (1,7469813025,4108), (1,4713069825,24704), (1,9612754830,80)] ++
    [(1,7143069852,65633), (1,6543079812,65888), (1,7469831025,2068), (1,7169830452,65561), (1,6579830412,65816)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9617248530,36), (1,9612745830,72), (1,9627154830,144), (1,6917248530,9216), (1,6912745830,18432), (1,6927154830,36864), (0,3,771), (1,9617245830,40), (1,9612748530,68), (2,7986541230,1152), (1,6917245830,10240), (1,6912754830,20480), (1,9671254830,48), (2,9786541230,32772), (1,7469830152,1048), (1,7413069825,32864), (1,1743069852,90368), (1,1769830452,71936), (1,6517249830,73731), (1,9612754830,80)] ++
    [(1,7469813025,4108), (1,7143069852,65633), (1,7549862130,1043), (1,7430169852,8384)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9712456830,128), (1,7912456830,32768), (1,9412756830,3), (1,9468307152,48), (1,4912756830,768), (1,4968307152,12288), (1,9487521360,5), (1,9468517302,6), (1,9463801752,80), (1,9543076812,104), (1,4987521360,1280), (1,4968517302,1536)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9768415230,16), (1,9768142530,32), (1,9741683052,64), (1,9714683025,128), (1,7968415230,4096), (1,7968142530,8192), (1,7941683052,16384), (1,7914683025,32768), (1,9468172530,3)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9768415302,16), (1,9768145302,32), (1,9741683520,64), (1,9714683520,128), (1,7968415302,4096), (1,7968145302,8192), (1,7941683520,16384), (1,7914683520,32768), (1,9468175302,6)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9468307152,48), (1,9430785612,192), (0,1,257), (1,4968307152,12288), (1,4930785612,49152), (1,9612457830,80), (1,9612547830,96), (1,9621457830,144), (1,9621547830,160), (1,6912457830,20480), (1,6912547830,24576), (1,6921457830,36864), (1,6921547830,40960), (1,4598176302,1550), (1,2945783160,3840), (1,3479681250,69121), (1,9245783160,15), (1,4379681250,65806)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9768431502,8), (1,9768413052,16), (1,9768143025,32), (1,9741568302,64), (1,9714568302,128), (1,7968431502,2048), (1,7968413052,4096), (1,7968143025,8192), (1,7941568302,16384), (1,9417685230,3)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9768413520,16), (1,9768143250,32), (1,9741685302,64), (1,9714685302,128), (1,7968413520,4096), (1,7968143250,8192), (1,7941685302,16384), (1,7914685302,32768), (1,9471685302,6)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9768413520,16), (1,9768143520,32), (1,7968413520,4096), (1,7968143520,8192), (1,9478562130,3), (1,4978562130,768), (1,9465781320,5), (1,9456781302,6), (1,4563790281,18632), (1,4965781320,1280), (1,4956781302,1536)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step3_cert_chunk_1 (r : Fin 71) (hlo : 10 ≤ r.val) (hhi : r.val < 20) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK3 (badBArr r)) = true ∧
      exactSize 17 (18 - badBeArr r) &&& (rs.map (fun row => row.2.2)).foldr (fun m acc => free 17 m ||| acc) 0 =
        exactSize 17 (18 - badBeArr r) := by
  have hr : r = (10 : Fin 71) ∨ r = (11 : Fin 71) ∨ r = (12 : Fin 71) ∨ r = (13 : Fin 71) ∨ r = (14 : Fin 71) ∨ r = (15 : Fin 71) ∨ r = (16 : Fin 71) ∨ r = (17 : Fin 71) ∨ r = (18 : Fin 71) ∨ r = (19 : Fin 71) := by
    rcases r with ⟨rv, hrv⟩
    simp only [Fin.ext_iff]
    dsimp only at hlo hhi ⊢
    omega
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9768304125,4), (1,9768341025,8), (1,9768314025,16), (1,9768130425,32), (1,7968304125,1024), (1,7968341025,2048), (1,7968314025,4096), (1,7968130425,8192), (2,9865741230,65536), (0,1,257), (0,2,514)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9768304125,4), (1,9768341025,8), (1,9768314025,16), (1,9768130425,32), (1,7968304125,1024), (1,7968341025,2048), (1,7968314025,4096), (1,7968130425,8192), (2,9865741230,65536), (0,3,771)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9768413052,16), (1,9768143025,32), (1,7968413052,4096), (1,7968143025,8192), (1,9478652310,5), (1,9478563201,10), (1,4978652310,1280), (1,4978563201,2560), (1,9645781230,68), (1,9478653210,9), (2,7412986530,16387)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9768430125,4), (1,9768431025,8), (1,9768413052,16), (1,9768130452,32), (1,7968430125,1024), (1,7968431025,2048), (1,7968413052,4096), (1,7968130452,8192), (2,9865741230,65536), (0,1,257)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9768430125,4), (1,9768431025,8), (1,9768413052,16), (1,9768130452,32), (1,7968430125,1024), (1,7968431025,2048), (1,7968413052,4096), (1,7968130452,8192), (2,9865741230,65536)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9768413052,16), (1,9768143052,32), (1,7968413052,4096), (1,7968143052,8192), (1,9478562310,5), (1,9645782130,72), (1,4978562310,1280), (1,6945782130,18432), (1,9654781230,132), (1,9478563210,9), (0,1,257), (1,6954781230,33792)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9768430125,4), (1,9768341025,8), (1,9768314025,16), (1,9768130425,32), (1,7968430125,1024), (1,7968341025,2048), (1,7968314025,4096), (1,7968130425,8192), (0,1,257)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9768304125,4), (1,9768301452,8), (1,9768413052,16), (1,9768143025,32), (1,7968304125,1024), (1,7968301452,2048), (1,7968413052,4096), (1,7968143025,8192), (0,1,257), (0,2,514)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9768304125,4), (1,9768301452,8), (1,9768413052,16), (1,9768143025,32), (1,7968304125,1024), (1,7968301452,2048), (1,7968413052,4096), (1,7968143025,8192), (0,3,771)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9768304125,4), (1,9768301452,8), (1,9748516230,16), (1,9748156230,32), (1,7968304125,1024), (1,7968301452,2048), (1,7948516230,4096), (1,7948156230,8192), (0,1,257)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step3_cert_chunk_2 (r : Fin 71) (hlo : 20 ≤ r.val) (hhi : r.val < 30) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK3 (badBArr r)) = true ∧
      exactSize 17 (18 - badBeArr r) &&& (rs.map (fun row => row.2.2)).foldr (fun m acc => free 17 m ||| acc) 0 =
        exactSize 17 (18 - badBeArr r) := by
  have hr : r = (20 : Fin 71) ∨ r = (21 : Fin 71) ∨ r = (22 : Fin 71) ∨ r = (23 : Fin 71) ∨ r = (24 : Fin 71) ∨ r = (25 : Fin 71) ∨ r = (26 : Fin 71) ∨ r = (27 : Fin 71) ∨ r = (28 : Fin 71) ∨ r = (29 : Fin 71) := by
    rcases r with ⟨rv, hrv⟩
    simp only [Fin.ext_iff]
    dsimp only at hlo hhi ⊢
    omega
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9678304215,5), (1,9687302451,10), (1,9478302516,48), (1,6978304215,1280), (1,6987302451,2560), (1,4978302516,12288), (1,9687304251,6), (1,9678342015,9), (1,9478253016,12), (1,9678324015,17), (1,9678230415,33), (1,6987304251,1536), (1,6978342015,2304), (1,4978253016,3072), (1,6978324015,4352), (1,6978230415,8448), (1,9687320451,18), (1,9478235016,20), (1,9478530216,24), (1,9687230451,34)] ++
    [(1,9478362015,36), (1,9478320516,40), (2,9586741230,32835)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9786304215,2), (1,9786304125,4), (1,9784251306,8), (1,9785214306,16), (1,9785124306,32), (1,7986304215,512), (1,7986304125,1024), (1,7984251306,2048), (1,7985214306,4096)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9786304125,4), (1,9786341025,8), (1,9786314025,16), (1,9786130425,32), (1,7986304125,1024), (1,7986341025,2048), (1,7986314025,4096), (1,7986130425,8192), (2,9865741230,65536), (0,1,257)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9786304125,4), (1,9786341025,8), (1,9786314025,16), (1,9786130425,32), (1,7986304125,1024), (1,7986341025,2048), (1,7986314025,4096), (1,7986130425,8192), (2,9865741230,65536)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9786430125,4), (1,9786431025,8), (1,9786413052,16), (1,9786130425,32), (1,7986430125,1024), (1,7986431025,2048), (1,7986413052,4096), (1,7986130425,8192), (2,9865741230,65536)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9786430125,4), (1,9786431025,8), (1,9786413052,16), (1,9786130452,32), (1,7986430125,1024), (1,7986431025,2048), (1,7986413052,4096), (1,7986130452,8192), (0,1,257)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9786304125,4), (1,9786301452,8), (1,9786413052,16), (1,9786143025,32), (1,7986304125,1024), (1,7986301452,2048), (1,7986413052,4096), (1,7986143025,8192), (0,1,257)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9678304251,6), (1,9478230561,24), (0,1,257), (1,6978304251,1536), (1,4978230561,6144), (1,9678230451,34), (1,9478325061,36), (1,6978230451,8704), (1,4978325061,9216), (1,9678302451,10), (1,9478253061,12), (1,9678320451,18), (1,9478235061,20), (1,9478320561,40), (1,9478302561,48), (1,6978302451,2560), (1,4978253061,3072), (1,6978320451,4608), (1,4978235061,5120), (1,4978320561,10240)] ++
    [(1,4978302561,12288)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9786304125,4), (1,9786341025,8), (1,9786314025,16), (1,9786130425,32), (1,7986304125,1024), (1,7986341025,2048), (1,7986314025,4096), (1,7986130425,8192), (2,9865741230,65536)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9476582310,5), (1,9418673205,10), (1,4976582310,1280), (1,4918673205,2560), (1,9482136750,17), (1,9418537026,20), (1,9476358102,34), (1,9481370562,40), (1,4982136750,4352), (1,4918537026,5120), (1,4976358102,8704), (1,4981370562,10240), (1,9473651802,66), (1,9483175062,68), (1,9536782140,193), (1,9415830726,24), (1,4130725968,49392)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step3_cert_chunk_3 (r : Fin 71) (hlo : 30 ≤ r.val) (hhi : r.val < 40) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK3 (badBArr r)) = true ∧
      exactSize 17 (18 - badBeArr r) &&& (rs.map (fun row => row.2.2)).foldr (fun m acc => free 17 m ||| acc) 0 =
        exactSize 17 (18 - badBeArr r) := by
  have hr : r = (30 : Fin 71) ∨ r = (31 : Fin 71) ∨ r = (32 : Fin 71) ∨ r = (33 : Fin 71) ∨ r = (34 : Fin 71) ∨ r = (35 : Fin 71) ∨ r = (36 : Fin 71) ∨ r = (37 : Fin 71) ∨ r = (38 : Fin 71) ∨ r = (39 : Fin 71) := by
    rcases r with ⟨rv, hrv⟩
    simp only [Fin.ext_iff]
    dsimp only at hlo hhi ⊢
    omega
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9746830152,4), (1,9746831025,8), (1,9746813025,16), (1,7946830152,1024), (1,7946831025,2048), (1,7946813025,4096), (2,9876541230,65536), (1,9657834012,129), (1,6957834012,33024)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9784165230,32), (1,9781465230,64), (1,7984165230,8192), (1,7981465230,16384), (1,9481765230,3), (1,9476813052,12), (1,4981765230,768), (1,4976813052,3072), (1,9467835102,18), (1,7419832560,32785)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9746813520,16), (1,9764185302,32), (1,9761485302,64), (1,7946813520,4096), (1,7964185302,8192), (1,7961485302,16384), (1,9481756230,3), (1,9657843210,132), (1,4981756230,768)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9785164230,32), (1,9781546320,64), (1,7985164230,8192), (1,7981546320,16384), (1,9475281630,3), (1,9681475230,12), (1,4975281630,768), (1,6981475230,3072), (1,9684157320,18), (1,9472518360,5), (1,4307615982,98329)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9746815302,16), (1,9764183520,32), (1,9761483250,64), (1,7946815302,4096), (1,7964183520,8192), (1,7961483250,16384), (1,9487152630,3), (1,9657842301,136), (1,4987152630,768)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9476852130,3), (1,9476538012,20), (1,9475360182,40), (1,4976852130,768), (1,4976538012,5120), (1,4975360182,10240), (1,9483215670,65), (1,9473651802,66), (1,4983215670,16640), (1,4973651802,16896), (1,9475630812,24), (1,7419863025,32780), (1,9482316570,33), (1,9476358102,34), (1,9473561082,68), (1,4719863025,3200), (1,4975630812,6144), (1,4172306985,12528), (1,4976582310,1280), (1,4716982305,1664)] ++
    [(1,4973561082,17408)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9768415230,16), (1,9768142530,32), (1,9741683052,64), (1,9714683025,128), (1,7968415230,4096), (1,7968142530,8192), (1,7941683052,16384), (1,7914683025,32768), (1,9468172530,3)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9746815302,16), (1,9746183502,32), (1,9741683052,64), (1,9714683025,128), (1,7946815302,4096), (1,7946183502,8192), (1,7941683052,16384), (1,7914683025,32768), (1,9245783016,15)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9674851230,20), (1,9674582130,40), (0,1,257), (2,7984126530,4224), (1,6974581230,9216), (1,6975482130,18432), (1,9675481230,68), (2,9784126530,32784), (1,9675482130,72), (1,7193046825,65634), (1,5637984201,98820), (1,6974851230,5120), (1,6974582130,10240), (2,9478651230,16387), (1,4716983052,3200), (1,1792564830,82688), (1,5963047812,57344), (1,6975481230,17408), (1,7493106825,8272)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9746813025,16), (1,9716843052,128), (1,7946813025,4096), (1,7916843052,32768), (1,9457826310,5), (1,9674582130,40), (1,4957826310,1280), (1,6974582130,10240), (1,9675481230,68), (1,9457823610,9), (0,1,257), (1,6975481230,17408)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step3_cert_chunk_4 (r : Fin 71) (hlo : 40 ≤ r.val) (hhi : r.val < 50) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK3 (badBArr r)) = true ∧
      exactSize 17 (18 - badBeArr r) &&& (rs.map (fun row => row.2.2)).foldr (fun m acc => free 17 m ||| acc) 0 =
        exactSize 17 (18 - badBeArr r) := by
  have hr : r = (40 : Fin 71) ∨ r = (41 : Fin 71) ∨ r = (42 : Fin 71) ∨ r = (43 : Fin 71) ∨ r = (44 : Fin 71) ∨ r = (45 : Fin 71) ∨ r = (46 : Fin 71) ∨ r = (47 : Fin 71) ∨ r = (48 : Fin 71) ∨ r = (49 : Fin 71) := by
    rcases r with ⟨rv, hrv⟩
    simp only [Fin.ext_iff]
    dsimp only at hlo hhi ⊢
    omega
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9768415302,16), (1,9768145302,32), (1,9741683520,64), (1,9714683250,128), (1,7968415302,4096), (1,7968145302,8192), (1,7941683520,16384), (1,7914683250,32768), (1,9485176230,3)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9745681230,8), (1,9763418052,16), (1,9763148025,32), (1,9781436502,64), (1,7945681230,2048), (1,7963418052,4096), (1,7963148025,8192), (1,7981436502,16384), (1,9475681230,3)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9745816230,16), (1,9745186230,32), (1,9741683502,64), (1,9714683502,128), (1,7945816230,4096), (1,7945186230,8192), (1,7941683502,16384), (1,7914683502,32768), (1,9245783106,15)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9768413052,16), (1,9768143052,32), (1,9741685230,64), (1,9714682530,128), (1,7968413052,4096), (1,7968143052,8192), (1,7941685230,16384), (1,7914682530,32768), (1,9468713052,12)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9745821306,8), (1,9745812306,16), (1,9752148306,32), (1,9751248306,64), (1,7945821306,2048), (1,7945812306,4096), (1,7952148306,8192), (1,7951248306,16384), (0,7,1799)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9754821630,8), (1,9754812630,16), (1,9714856230,128), (1,7954821630,2048), (1,7954812630,4096), (1,7914856230,32768), (1,9648517230,36), (0,1,257), (0,2,514)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9768431502,8), (1,9768413052,16), (1,9768143025,32), (1,9741568302,64), (1,9714568302,128), (1,7968431502,2048), (1,7968413052,4096), (1,7968143025,8192), (1,7941568302,16384)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9768413502,16), (1,9748126530,32), (1,9741586230,64), (1,9714586230,128), (1,7968413502,4096), (1,7948126530,8192), (1,7941586230,16384), (1,7914586230,32768), (1,9468173502,10)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9648172530,12), (1,9645127830,80), (1,9654217830,160), (0,1,257), (0,2,514), (1,6948172530,3072), (1,6945127830,20480), (1,6954217830,40960), (1,9648127530,20), (1,9645172830,72), (1,9648271530,36), (1,9654172830,136), (1,7430698152,1216), (1,7469301852,2096), (1,7469310825,4136), (1,7651498230,16516), (1,7469130825,8216), (1,7615498230,32836), (1,7169430852,65561), (1,7130698452,65729)] ++
    [(1,6579430812,65816), (1,6530798412,65984)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9745812630,16), (1,9754182360,32), (1,9741685302,64), (1,9714685302,128), (1,7945812630,4096), (1,7954182360,8192), (1,7941685302,16384), (1,7914685302,32768), (1,9245781306,15)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step3_cert_chunk_5 (r : Fin 71) (hlo : 50 ≤ r.val) (hhi : r.val < 60) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK3 (badBArr r)) = true ∧
      exactSize 17 (18 - badBeArr r) &&& (rs.map (fun row => row.2.2)).foldr (fun m acc => free 17 m ||| acc) 0 =
        exactSize 17 (18 - badBeArr r) := by
  have hr : r = (50 : Fin 71) ∨ r = (51 : Fin 71) ∨ r = (52 : Fin 71) ∨ r = (53 : Fin 71) ∨ r = (54 : Fin 71) ∨ r = (55 : Fin 71) ∨ r = (56 : Fin 71) ∨ r = (57 : Fin 71) ∨ r = (58 : Fin 71) ∨ r = (59 : Fin 71) := by
    rcases r with ⟨rv, hrv⟩
    simp only [Fin.ext_iff]
    dsimp only at hlo hhi ⊢
    omega
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9745821306,8), (1,9745812306,16), (1,9748156302,32), (1,9741856302,64), (1,9714856302,128), (1,7945821306,2048), (1,7945812306,4096), (1,7948156302,8192), (1,7941856302,16384), (0,1,257)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9745821306,8), (1,9745812306,16), (1,9748156302,32), (1,9741856302,64), (1,9714856302,128), (1,7945821306,2048), (1,7945812306,4096), (1,7948156302,8192), (0,1,257)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9745812630,16), (1,9748165302,32), (1,9741865302,64), (1,9714865302,128), (1,7945812630,4096), (1,7948165302,8192), (1,7941865302,16384), (1,7914865302,32768), (1,9245871306,15)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9467830125,24), (1,9463078125,96), (0,1,257), (0,2,514), (0,4,1028), (1,4967830125,6144), (1,4963078125,24576), (1,9437680125,136), (1,9437608125,144), (1,4937680125,34816), (1,4937608125,36864)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9745821630,8), (1,9745812630,16), (1,9742158630,32), (1,9741258630,64), (1,7945821630,2048), (1,7945812630,4096), (1,7942158630,8192), (1,7941258630,16384), (1,9485617302,6)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9745821630,8), (1,9745812630,16), (1,9748156230,32), (1,9741856230,64), (1,7945821630,2048), (1,7945812630,4096), (1,7948156230,8192), (1,7941856230,16384), (1,9654817230,132)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9768304125,4), (1,9768341025,8), (1,9768314025,16), (1,9768130425,32), (1,7968304125,1024), (1,7968341025,2048), (1,7968314025,4096), (1,7968130425,8192), (0,1,257), (0,2,514)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9768304125,4), (1,9768341025,8), (1,9768314025,16), (1,9768130425,32), (1,7968304125,1024), (1,7968341025,2048), (1,7968314025,4096), (1,7968130425,8192), (0,3,771)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9768430125,4), (1,9768431025,8), (1,9768413052,16), (1,9768130452,32), (1,7968430125,1024), (1,7968431025,2048), (1,7968413052,4096), (1,7968130452,8192), (0,1,257)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9768304125,4), (1,9768301452,8), (1,9768413052,16), (1,9768143025,32), (1,7968304125,1024), (1,7968301452,2048), (1,7968413052,4096), (1,7968143025,8192), (0,1,257)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step3_cert_chunk_6 (r : Fin 71) (hlo : 60 ≤ r.val) (hhi : r.val < 70) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK3 (badBArr r)) = true ∧
      exactSize 17 (18 - badBeArr r) &&& (rs.map (fun row => row.2.2)).foldr (fun m acc => free 17 m ||| acc) 0 =
        exactSize 17 (18 - badBeArr r) := by
  have hr : r = (60 : Fin 71) ∨ r = (61 : Fin 71) ∨ r = (62 : Fin 71) ∨ r = (63 : Fin 71) ∨ r = (64 : Fin 71) ∨ r = (65 : Fin 71) ∨ r = (66 : Fin 71) ∨ r = (67 : Fin 71) ∨ r = (68 : Fin 71) ∨ r = (69 : Fin 71) := by
    rcases r with ⟨rv, hrv⟩
    simp only [Fin.ext_iff]
    dsimp only at hlo hhi ⊢
    omega
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9784521306,8), (1,9784512306,16), (1,9782145306,32), (1,9781254306,64), (1,7984521306,2048), (1,7984512306,4096), (1,7982145306,8192), (1,7981254306,16384), (1,9485617230,3)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9786304125,4), (1,9786341025,8), (1,9786314025,16), (1,9786130425,32), (1,7986304125,1024), (1,7986341025,2048), (1,7986314025,4096), (1,7986130425,8192), (0,1,257)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9783042561,1), (1,9783024516,2), (1,9782304156,4), (1,9782301456,8), (1,9783014256,16), (1,9783102456,32), (1,9781302456,64), (1,7983042561,256), (1,7983024516,512), (1,7982304156,1024), (1,7982301456,2048), (1,7983014256,4096)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9784530261,1), (1,9784230516,2), (1,9782430156,4), (1,9782341056,8), (1,9782314056,16), (1,9782130456,32), (1,9781324056,64), (1,7984530261,256), (1,7984230516,512)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9784302561,1), (1,9782304516,2), (1,9782304156,4), (1,9785301246,8), (1,9783510246,16), (1,9783150246,32), (1,9781304256,64), (1,7984302561,256), (1,7982304516,512), (1,7982304156,1024)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9783042561,1), (1,9783024516,2), (1,9783042156,4), (1,9783021456,8), (1,9783014256,16), (1,9784123056,32), (1,9781523046,64), (1,7983042561,256), (1,7983024516,512), (1,7983042156,1024), (1,7983021456,2048)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9786304251,1), (1,9786304215,2), (1,9786304125,4), (1,9784251306,8), (1,9782415306,16), (1,9786143025,32), (1,9781425306,64), (1,7986304251,256), (1,7986304215,512)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9782453061,1), (1,9782453016,2), (1,9782453106,4), (1,9782451306,8), (1,9785213046,16), (1,9784123056,32), (1,9781543026,64), (1,7982453061,256), (1,7982453016,512), (1,7982453106,1024)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9782453061,1), (1,9782453016,2), (1,9786304125,4), (1,9783061425,8), (1,9785213046,16), (1,9784123056,32), (1,9781543026,64), (1,7982453061,256), (1,7982453016,512)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9782453061,1), (1,9782453016,2), (1,9782453106,4), (1,9782451306,8), (1,9784513026,16), (1,9784153026,32), (1,9781543026,64), (1,7982453061,256), (1,7982453016,512)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 32000000 in
private lemma step3_cert_chunk_7 (r : Fin 71) (hlo : 70 ≤ r.val) (hhi : r.val < 71) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK3 (badBArr r)) = true ∧
      exactSize 17 (18 - badBeArr r) &&& (rs.map (fun row => row.2.2)).foldr (fun m acc => free 17 m ||| acc) 0 =
        exactSize 17 (18 - badBeArr r) := by
  have hr : r = (70 : Fin 71) := by
    rcases r with ⟨rv, hrv⟩
    simp only [Fin.ext_iff]
    dsimp only at hlo hhi ⊢
    omega
  rcases hr with rfl
  · let rs : List (ℕ × ℕ × ℕ) :=
    [(1,9786304251,1), (1,9786304215,2), (1,9786304125,4), (1,9784251306,8), (1,9785214306,16), (1,9785124306,32), (1,9781456302,64), (1,7986304251,256), (1,7986304215,512)]
    exact ⟨rs, by decide +kernel, by decide +kernel⟩

private lemma step3_cert (r : Fin 71) :
    ∃ rs : List (ℕ × ℕ × ℕ), rs.all (rowOK3 (badBArr r)) = true ∧
      exactSize 17 (18 - badBeArr r) &&& (rs.map (fun row => row.2.2)).foldr (fun m acc => free 17 m ||| acc) 0 =
        exactSize 17 (18 - badBeArr r) := by
  by_cases h0 : r.val < 10
  · exact step3_cert_chunk_0 r (by omega) h0
  · by_cases h1 : r.val < 20
    · exact step3_cert_chunk_1 r (by omega) h1
    · by_cases h2 : r.val < 30
      · exact step3_cert_chunk_2 r (by omega) h2
      · by_cases h3 : r.val < 40
        · exact step3_cert_chunk_3 r (by omega) h3
        · by_cases h4 : r.val < 50
          · exact step3_cert_chunk_4 r (by omega) h4
          · by_cases h5 : r.val < 60
            · exact step3_cert_chunk_5 r (by omega) h5
            · by_cases h6 : r.val < 70
              · exact step3_cert_chunk_6 r (by omega) h6
              · exact step3_cert_chunk_7 r (by omega) r.isLt

set_option maxHeartbeats 8000000 in
private lemma badB_card (r : Fin 71) :
    ((Finset.range 28).filter (fun t => (badBArr r).testBit t = true)).card = badBeArr r := by
  fin_cases r <;> decide +kernel

private lemma badB_le_18 (r : Fin 71) : badBeArr r ≤ 18 := by
  fin_cases r <;> decide

private lemma badB_ge_7 (r : Fin 71) : 7 ≤ badBeArr r := by
  fin_cases r <;> decide

set_option maxRecDepth 8192 in
private lemma badB_getD (idx : ℕ) (h : idx < 71) :
    badBList.getD idx 0 = badBArr ⟨idx, h⟩ := by
  interval_cases idx <;> rfl

private lemma step3_embed (r : Fin 71) (G : SimpleGraph (Fin 10)) (conn : G.Connected)
    (edges : G.edgeSet.ncard = 18)
    (hsub : ∀ i j : Fin 8, i < j →
      (G.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔
        (badBArr r).testBit (j.val.choose 2 + i.val) = true)) :
    ∃ m ∈ ([T0, T1] : List ℕ), ∃ e : Fin 10 ↪ Fin 10, ∀ i j, G.Adj i j →
      m.testBit ((min (e i) (e j)).val * 10 + (max (e i) (e j)).val) = false := by
  let B := badBArr r
  let eB := badBeArr r
  let q := 18 - eB
  obtain ⟨X, hXlt, hXbits, hXcount⟩ := SmallCover.Seven.encoding_spec G
  have hlowbit : ∀ t < 28, X.testBit t = B.testBit t := by
    intro t ht
    obtain ⟨i, j, hij, rfl⟩ := addr_surj_28 t ht
    have h1 := hXbits ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
    have h2 := hsub i j hij
    cases hx : X.testBit (j.val.choose 2 + i.val) <;>
      cases hb : B.testBit (j.val.choose 2 + i.val) <;> simp_all [B]
  have hlowcard : ((Finset.range 28).filter fun t => X.testBit t = true).card = eB := by
    have heq : (Finset.range 28).filter (fun t => X.testBit t = true) =
        (Finset.range 28).filter (fun t => B.testBit t = true) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range]
      by_cases ht : t < 28
      · simp [ht, hlowbit t ht]
      · simp [ht]
    rw [heq]
    exact badB_card r
  have h45 : ((Finset.range 45).filter fun t => X.testBit t = true).card = 18 :=
    hXcount.symm.trans edges
  let y := X >>> 28
  have hylt : y < 2 ^ 17 := by
    dsimp only [y]
    rw [Nat.shiftRight_eq_div_pow]
    have hXlt' : X < 2 ^ 17 * 2 ^ 28 := by
      have h45c : Nat.choose 10 2 = 17 + 28 := by decide
      rw [h45c, Nat.pow_add] at hXlt
      exact hXlt
    exact Nat.div_lt_of_lt_mul hXlt'
  have hycard : ((Finset.range 17).filter fun t => y.testBit t = true).card = q :=
    high_count_mask_17 X eB (badB_le_18 r) hlowcard h45
  obtain ⟨rs, hvalid, hcov⟩ := step3_cert r
  dsimp only [exactSize, free, join] at hcov
  obtain ⟨d, hd, havoid⟩ := SmallCover.Seven.covers_spec 17 q y (rs.map (fun row => row.2.2)) hylt hycard hcov
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hd
  have hok : rowOK3 B row = true := List.all_eq_true.mp hvalid row hrow
  obtain ⟨tag, p, d⟩ := row
  have habsent {i j : Fin 10} (hij : i < j) (hG : G.Adj i j) : forbidden10 B d i j = false := by
    dsimp only [forbidden10]
    split
    next hj8 =>
      have hi8 : i.val < 8 := lt_trans hij hj8
      have hB : B.testBit (j.val.choose 2 + i.val) = true := (hsub ⟨i.val, hi8⟩ ⟨j.val, hj8⟩ hij).mp hG
      dsimp only [addr]
      simp [hB]
    next hj8 =>
      dsimp only [addr]
      have hge := addr_ge_28 (i := i) (j := j) hj8
      have hlt := addr_lt_45 hij
      have hidx : j.val.choose 2 + i.val - 28 < 17 := by omega
      have hbit : y.testBit (j.val.choose 2 + i.val - 28) = true := by
        dsimp only [y]
        rw [Nat.testBit_shiftRight, show 28 + (j.val.choose 2 + i.val - 28) = j.val.choose 2 + i.val by omega]
        exact (hXbits i j hij).mpr hG
      exact havoid _ hidx hbit
  by_cases hcut : tag = 0
  · simp only [rowOK3, hcut, ↓reduceIte, decide_eq_true_eq] at hok
    obtain ⟨h0, h1, hmask⟩ := hok
    obtain ⟨i, j, hG, hne⟩ := SmallCover.Seven.seven_connected_cut conn (fun z : Fin 10 => p.testBit z.val) h0 h1
    exfalso
    rcases lt_or_gt_of_ne hG.ne with lt | gt
    · have := hmask i j lt hne
      simp [habsent lt hG] at this
    · have := hmask j i gt (Ne.symm hne)
      simp [habsent gt hG.symm] at this
  · simp only [rowOK3, hcut, ↓reduceIte, decide_eq_true_eq] at hok
    obtain ⟨hinj, hm⟩ := hok
    let tm : ℕ := if tag = 1 then T1 else T0
    have htm_mem : tm ∈ ([T0, T1] : List ℕ) := by
      dsimp only [tm]
      by_cases h1 : tag = 1
      · simp [h1]
      · simp [h1]
    let e : Fin 10 ↪ Fin 10 := ⟨digit10 p, fun i j eq => by
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact hinj i j lt eq
      · exact hinj j i gt eq.symm⟩
    refine ⟨tm, htm_mem, e, ?_⟩
    have forward {i j : Fin 10} (lt : i < j) (hG : G.Adj i j) :
        tm.testBit ((min (e i) (e j)).val * 10 + (max (e i) (e j)).val) = false := by
      cases bit : tm.testBit ((min (e i) (e j)).val * 10 + (max (e i) (e j)).val) with
      | false => rfl
      | true =>
        have h := hm i j lt bit
        simp [habsent lt hG] at h
    intro i j hG
    rcases lt_or_gt_of_ne hG.ne with lt | gt
    · exact forward lt hG
    · simpa only [min_comm (e j) (e i), max_comm (e j) (e i)] using forward gt hG.symm

private lemma perm_partition_fin (n : ℕ) (P : Fin n → Prop) [DecidablePred P] :
    ∃ (f : Equiv.Perm (Fin n)) (c : ℕ), c ≤ n ∧ ∀ i : Fin n, P (f i) ↔ i.val < c := by
  let c := Fintype.card {i : Fin n // P i}
  have small : c ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
      (Subtype.val : {i : Fin n // P i} → Fin n) Subtype.val_injective
  let first : {i : Fin n // i.val < c} ≃ Fin c :=
    { toFun := fun i => ⟨i.val.val, i.property⟩
      invFun := fun i => ⟨⟨i.val, i.isLt.trans_le small⟩, i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let front := first.trans (Fintype.equivFin {i : Fin n // P i}).symm
  let f : Equiv.Perm (Fin n) := front.extendSubtype
  refine ⟨f, c, small, fun i => ?_⟩
  constructor
  · intro hx
    by_contra miss
    exact front.extendSubtype_not_mem i miss hx
  · exact front.extendSubtype_mem i

private lemma normalize_two (H : SimpleGraph (Fin 8)) [DecidableRel H.Adj]
    (v7 v6 : Fin 8) (hne : v7 ≠ v6) :
    ∃ (π : Equiv.Perm (Fin 8)) (k6 c aRem : ℕ),
      π 7 = v7 ∧ π 6 = v6 ∧
      k6 ≤ 6 ∧ c ≤ k6 ∧ k6 + aRem ≤ 6 ∧
      (∀ i : Fin 6, H.Adj (π ⟨i.val, by omega⟩) v6 ↔ i.val < k6) ∧
      (∀ i : Fin 6, H.Adj (π ⟨i.val, by omega⟩) v7 ↔ (i.val < c ∨ (k6 ≤ i.val ∧ i.val < k6 + aRem))) := by
  let σ₁ : Equiv.Perm (Fin 8) := Equiv.swap 7 v7
  let w : Fin 8 := σ₁.symm v6
  have hw7 : w ≠ 7 := by
    intro h
    apply hne
    have : σ₁ w = σ₁ 7 := congrArg σ₁ h
    simp [w, σ₁] at this
    exact this.symm
  let σ₂ : Equiv.Perm (Fin 8) := Equiv.swap 6 w
  let σ : Equiv.Perm (Fin 8) := σ₂.trans σ₁
  have hσ7 : σ 7 = v7 := by
    simp only [σ, Equiv.trans_apply, σ₂, Equiv.swap_apply_of_ne_of_ne (by decide : (7 : Fin 8) ≠ 6) hw7.symm,
      σ₁, Equiv.swap_apply_left]
  have hσ6 : σ 6 = v6 := by
    simp only [σ, Equiv.trans_apply, σ₂, Equiv.swap_apply_left, w, Equiv.apply_symm_apply]
  let P6 (i : Fin 6) : Prop := H.Adj (σ ⟨i.val, by omega⟩) v6
  obtain ⟨f1, k6, hk6le, hf1⟩ := perm_partition_fin 6 P6
  let Q1 (i : Fin k6) : Prop := H.Adj (σ ⟨(f1 ⟨i.val, lt_of_lt_of_le i.isLt hk6le⟩).val, by omega⟩) v7
  obtain ⟨f2, c, hck6, hf2⟩ := perm_partition_fin k6 Q1
  let Q2 (i : Fin (6 - k6)) : Prop := H.Adj (σ ⟨(f1 ⟨k6 + i.val, by omega⟩).val, by omega⟩) v7
  obtain ⟨f3, aRem, haRem, hf3⟩ := perm_partition_fin (6 - k6) Q2
  let eqSplit : Fin 6 ≃ Fin k6 ⊕ Fin (6 - k6) :=
    (finCongr (by omega : 6 = k6 + (6 - k6))).trans finSumFinEquiv.symm
  let g2 : Equiv.Perm (Fin 6) := eqSplit.trans ((Equiv.sumCongr f2 f3).trans eqSplit.symm)
  let g : Equiv.Perm (Fin 6) := g2.trans f1
  have hg_lt (i : Fin 6) (hi : i.val < k6) :
      g i = f1 ⟨(f2 ⟨i.val, hi⟩).val, lt_of_lt_of_le (f2 ⟨i.val, hi⟩).isLt hk6le⟩ := by
    have hsplit : eqSplit i = Sum.inl ⟨i.val, hi⟩ := by
      dsimp only [eqSplit, Equiv.trans_apply, finCongr]
      exact finSumFinEquiv_symm_apply_castAdd ⟨i.val, hi⟩
    have hback : eqSplit.symm (Sum.inl (f2 ⟨i.val, hi⟩)) =
        ⟨(f2 ⟨i.val, hi⟩).val, lt_of_lt_of_le (f2 ⟨i.val, hi⟩).isLt hk6le⟩ := by
      ext
      simp [eqSplit, finSumFinEquiv_apply_left]
    simp only [g, g2, Equiv.trans_apply, hsplit, Equiv.sumCongr_apply, Sum.map_inl, hback]
  have hg_ge (i : Fin 6) (hi : ¬ i.val < k6) :
      g i = f1 ⟨k6 + (f3 ⟨i.val - k6, by omega⟩).val, by omega⟩ := by
    have hsplit : eqSplit i = Sum.inr ⟨i.val - k6, by omega⟩ := by
      change finSumFinEquiv.symm (Fin.cast (by omega : 6 = k6 + (6 - k6)) i) = Sum.inr ⟨i.val - k6, by omega⟩
      rw [show Fin.cast (by omega : 6 = k6 + (6 - k6)) i = Fin.natAdd k6 ⟨i.val - k6, by omega⟩ from
        Fin.ext (by dsimp [Fin.natAdd]; omega)]
      exact finSumFinEquiv_symm_apply_natAdd ⟨i.val - k6, by omega⟩
    have hback : eqSplit.symm (Sum.inr (f3 ⟨i.val - k6, by omega⟩)) =
        ⟨k6 + (f3 ⟨i.val - k6, by omega⟩).val, by omega⟩ := by
      ext
      simp [eqSplit, finSumFinEquiv_apply_right]
    simp only [g, g2, Equiv.trans_apply, hsplit, Equiv.sumCongr_apply, Sum.map_inr, hback]
  let ext8 : Equiv.Perm (Fin 8) :=
    { toFun := fun x => if hx : x.val < 6 then ⟨(g ⟨x.val, hx⟩).val, by omega⟩ else x
      invFun := fun x => if hx : x.val < 6 then ⟨(g.symm ⟨x.val, hx⟩).val, by omega⟩ else x
      left_inv := fun x => by by_cases hx : x.val < 6 <;> simp [hx]
      right_inv := fun x => by by_cases hx : x.val < 6 <;> simp [hx] }
  let π : Equiv.Perm (Fin 8) := ext8.trans σ
  refine ⟨π, k6, c, aRem, ?_, ?_, hk6le, hck6, by omega, ?_, ?_⟩
  · simp [π, ext8, hσ7]
  · simp [π, ext8, hσ6]
  · intro i
    have hπ : π ⟨i.val, by omega⟩ = σ ⟨(g i).val, by omega⟩ := by
      simp [π, ext8, i.isLt]
    rw [hπ]
    by_cases hi : i.val < k6
    · have hgi : (⟨(g i).val, by omega⟩ : Fin 8) =
          ⟨(f1 ⟨(f2 ⟨i.val, hi⟩).val, lt_of_lt_of_le (f2 ⟨i.val, hi⟩).isLt hk6le⟩).val, by omega⟩ :=
        Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) (hg_lt i hi))
      rw [hgi]
      have h1 : P6 (f1 ⟨(f2 ⟨i.val, hi⟩).val, lt_of_lt_of_le (f2 ⟨i.val, hi⟩).isLt hk6le⟩) :=
        (hf1 _).mpr (f2 ⟨i.val, hi⟩).isLt
      exact ⟨fun _ => hi, fun _ => h1⟩
    · have hgi : (⟨(g i).val, by omega⟩ : Fin 8) =
          ⟨(f1 ⟨k6 + (f3 ⟨i.val - k6, by omega⟩).val, by omega⟩).val, by omega⟩ :=
        Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) (hg_ge i hi))
      rw [hgi]
      have h1 : ¬ P6 (f1 ⟨k6 + (f3 ⟨i.val - k6, by omega⟩).val, by omega⟩) := by
        rw [hf1]; dsimp; omega
      exact ⟨fun h => absurd h h1, fun h => absurd h hi⟩
  · intro i
    have hπ : π ⟨i.val, by omega⟩ = σ ⟨(g i).val, by omega⟩ := by
      simp [π, ext8, i.isLt]
    rw [hπ]
    by_cases hi : i.val < k6
    · have hgi : (⟨(g i).val, by omega⟩ : Fin 8) =
          ⟨(f1 ⟨(f2 ⟨i.val, hi⟩).val, lt_of_lt_of_le (f2 ⟨i.val, hi⟩).isLt hk6le⟩).val, by omega⟩ :=
        Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) (hg_lt i hi))
      rw [hgi]
      have h1 := hf2 ⟨i.val, hi⟩
      change H.Adj (σ ⟨(f1 ⟨(f2 ⟨i.val, hi⟩).val, lt_of_lt_of_le (f2 ⟨i.val, hi⟩).isLt hk6le⟩).val, by omega⟩) v7 ↔
          i.val < c at h1
      rw [h1]
      constructor
      · intro hc; exact Or.inl hc
      · rintro (hc | ⟨hge, _⟩)
        · exact hc
        · omega
    · have hgi : (⟨(g i).val, by omega⟩ : Fin 8) =
          ⟨(f1 ⟨k6 + (f3 ⟨i.val - k6, by omega⟩).val, by omega⟩).val, by omega⟩ :=
        Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) (hg_ge i hi))
      rw [hgi]
      have h1 := hf3 ⟨i.val - k6, by omega⟩
      change H.Adj (σ ⟨(f1 ⟨k6 + (f3 ⟨i.val - k6, by omega⟩).val, by omega⟩).val, by omega⟩) v7 ↔
          i.val - k6 < aRem at h1
      rw [h1]
      constructor
      · intro ha; exact Or.inr ⟨by omega, by omega⟩
      · rintro (hc | ⟨_, hlt⟩)
        · omega
        · omega

private lemma embed_k4_c4 (H : SimpleGraph (Fin 8)) [DecidableRel H.Adj]
    (hcard : H.edgeSet.ncard = 10)
    (hdegle : ∀ v : Fin 8, H.degree v ≤ 3)
    (hclique : ∀ a b : Fin 8, a ≠ b → H.degree a = 3 → H.degree b = 3 → H.Adj a b) :
    ∃ e8 : Fin 8 ↪ Fin 8, ∀ i j, H.Adj i j →
      T1.testBit ((min (e8 i) (e8 j)).val * 10 + (max (e8 i) (e8 j)).val) = false := by
  classical
  have hsum : ∑ v : Fin 8, H.degree v = 20 := by
    rw [H.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard, hcard]
  let S : Finset (Fin 8) := Finset.univ.filter (fun v => H.degree v = 3)
  let T : Finset (Fin 8) := Finset.univ \ S
  have hSTcard : S.card + T.card = 8 := by
    dsimp only [T]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    have : S.card ≤ 8 := by simpa using Finset.card_le_univ S
    omega
  have hSge4 : 4 ≤ S.card := by
    have h1 : ∑ v ∈ S, H.degree v = 3 * S.card := by
      calc ∑ v ∈ S, H.degree v = ∑ _v ∈ S, 3 :=
            Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)
        _ = 3 * S.card := by simp [mul_comm]
    have h2 : ∑ v ∈ T, H.degree v ≤ 2 * T.card := by
      calc ∑ v ∈ T, H.degree v ≤ ∑ _v ∈ T, 2 := by
            refine Finset.sum_le_sum (fun v hv => ?_)
            have hnot : H.degree v ≠ 3 := by
              intro h3; exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h3⟩)
            have := hdegle v
            omega
        _ = 2 * T.card := by simp [mul_comm]
    have hpart : ∑ v ∈ T, H.degree v + ∑ v ∈ S, H.degree v = 20 := by
      dsimp only [T]
      rw [Finset.sum_sdiff (Finset.subset_univ S), hsum]
    omega
  have hSeq4 : S.card = 4 := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hsub : S.erase u ⊆ H.neighborFinset u := by
      intro w hw
      obtain ⟨hwne, hwS⟩ := Finset.mem_erase.mp hw
      exact (H.mem_neighborFinset u w).mpr (hclique u w hwne.symm (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hwS).2)
    have hc1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hu, H.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hu).2] at hc1
    omega
  have hTeq4 : T.card = 4 := by omega
  have hno_cross : ∀ u ∈ S, ∀ v, H.Adj u v → v ∈ S := by
    intro u hu v huv
    have hsub : S.erase u ⊆ H.neighborFinset u := by
      intro w hw
      obtain ⟨hwne, hwS⟩ := Finset.mem_erase.mp hw
      exact (H.mem_neighborFinset u w).mpr (hclique u w hwne.symm (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hwS).2)
    have hcer : (S.erase u).card = 3 := by rw [Finset.card_erase_of_mem hu, hSeq4]
    have hdeg : (H.neighborFinset u).card = 3 := by
      rw [H.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hu).2]
    have heq : S.erase u = H.neighborFinset u := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hv : v ∈ S.erase u := heq ▸ (H.mem_neighborFinset u v).mpr huv
    exact (Finset.mem_erase.mp hv).2
  -- Find a non-edge {x, y} inside T
  obtain ⟨x, hxT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hnonadj : ∃ y ∈ T.erase x, ¬ H.Adj x y := by
    by_contra! hall
    have hsub : T.erase x ⊆ H.neighborFinset x := fun y hy => (H.mem_neighborFinset x y).mpr (hall y hy)
    have hc1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hxT, hTeq4, H.card_neighborFinset_eq_degree] at hc1
    have hnot3 : H.degree x ≠ 3 := by
      intro h3; exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h3⟩)
    have := hdegle x
    omega
  obtain ⟨y, hyTer, hxy_no⟩ := hnonadj
  obtain ⟨hyx, hyT⟩ := Finset.mem_erase.mp hyTer
  let Trest : Finset (Fin 8) := (T.erase x).erase y
  have hTrest_card : Trest.card = 2 := by
    dsimp only [Trest]
    rw [Finset.card_erase_of_mem hyTer, Finset.card_erase_of_mem hxT, hTeq4]
  let eqS : {v : Fin 8 // v ∈ S} ≃ Fin 4 :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSeq4]))
  let eqR : {v : Fin 8 // v ∈ Trest} ≃ Fin 2 :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTrest_card]))
  let imgS : Fin 4 → Fin 8 := ![0, 3, 6, 7]
  let imgR : Fin 2 → Fin 8 := ![4, 5]
  let f : Fin 8 → Fin 8 := fun v =>
    if hvS : v ∈ S then imgS (eqS ⟨v, hvS⟩)
    else if hvx : v = x then 1
    else if hvy : v = y then 2
    else imgR (eqR ⟨v, by
      have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩
      exact Finset.mem_erase.mpr ⟨hvy, Finset.mem_erase.mpr ⟨hvx, hvT⟩⟩⟩)
  have hfS_mem (v : Fin 8) (hv : v ∈ S) :
      (f v).val = 0 ∨ (f v).val = 3 ∨ (f v).val = 6 ∨ (f v).val = 7 := by
    simp only [f, hv, dite_true]
    generalize eqS ⟨v, hv⟩ = k
    fin_cases k <;> simp [imgS]
  have hfT_mem (v : Fin 8) (hv : v ∉ S) :
      (f v).val = 1 ∨ (f v).val = 2 ∨ (f v).val = 4 ∨ (f v).val = 5 := by
    simp only [f, hv, dite_false]
    by_cases hvx : v = x
    · simp [hvx]
    · by_cases hvy : v = y
      · simp [hvy, hyx]
      · simp only [hvx, hvy, dite_false]
        generalize eqR _ = k
        fin_cases k <;> simp [imgR]
  have himgS_inj : Function.Injective imgS := by decide
  have himgR_inj : Function.Injective imgR := by decide
  have hfinj : Function.Injective f := by
    intro a b hab
    by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
    · simp only [f, haS, hbS, dite_true] at hab
      have := eqS.injective (himgS_inj hab)
      exact congrArg Subtype.val this
    · have h1 := hfS_mem a haS
      have h2 := hfT_mem b hbS
      rw [hab] at h1
      omega
    · have h1 := hfT_mem a haS
      have h2 := hfS_mem b hbS
      rw [hab] at h1
      omega
    · simp only [f, haS, hbS, dite_false] at hab
      by_cases hax : a = x <;> by_cases hbx : b = x
      · exact hax.trans hbx.symm
      · by_cases hby : b = y
        · simp [hax, hby, hyx] at hab
        · simp only [hax, hbx, hby, dite_true, dite_false] at hab
          generalize eqR _ = k at hab
          fin_cases k <;> simp [imgR] at hab
      · by_cases hay : a = y
        · simp [hbx, hay, hyx] at hab
        · simp only [hax, hbx, hay, dite_true, dite_false] at hab
          generalize eqR _ = k at hab
          fin_cases k <;> simp [imgR] at hab
      · by_cases hay : a = y <;> by_cases hby : b = y
        · exact hay.trans hby.symm
        · simp only [hbx, hay, hby, dite_true, dite_false] at hab
          generalize eqR _ = k at hab
          fin_cases k <;> simp [imgR, hyx] at hab
        · simp only [hax, hay, hby, dite_true, dite_false] at hab
          generalize eqR _ = k at hab
          fin_cases k <;> simp [imgR, hyx] at hab
        · simp only [hax, hbx, hay, hby, dite_false] at hab
          have := eqR.injective (himgR_inj hab)
          exact congrArg Subtype.val this
  refine ⟨⟨f, hfinj⟩, fun a b hab => ?_⟩
  by_cases haS : a ∈ S
  · have hbS : b ∈ S := hno_cross a haS b hab
    exact k4_set_ok (f a) (f b) (hfS_mem a haS) (hfS_mem b hbS)
  · have hbS : b ∉ S := fun hbS => haS (hno_cross b hbS a hab.symm)
    have hfx : f x = 1 := by
      have hxnotS : x ∉ S := (Finset.mem_sdiff.mp hxT).2
      simp [f, hxnotS]
    have hfy : f y = 2 := by
      have hynotS : y ∉ S := (Finset.mem_sdiff.mp hyT).2
      simp [f, hynotS, hyx]
    apply c4_set_ok (f a) (f b) (hfT_mem a haS) (hfT_mem b hbS)
    · rintro ⟨h1, h2⟩
      have hax : a = x := hfinj (Fin.ext (by rw [h1, hfx]; rfl))
      have hby : b = y := hfinj (Fin.ext (by rw [h2, hfy]; rfl))
      subst hax; subst hby
      exact hxy_no hab
    · rintro ⟨h1, h2⟩
      have hay : a = y := hfinj (Fin.ext (by rw [h1, hfy]; rfl))
      have hbx : b = x := hfinj (Fin.ext (by rw [h2, hfx]; rfl))
      subst hay; subst hbx
      exact hxy_no hab.symm

private lemma step2_classify (H : SimpleGraph (Fin 8)) (e : ℕ)
    (he : e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 9 ∨ e = 10) (hcard : H.edgeSet.ncard = e) :
    (∃ e8 : Fin 8 ↪ Fin 8, ∀ i j, H.Adj i j →
      T1.testBit ((min (e8 i) (e8 j)).val * 10 + (max (e8 i) (e8 j)).val) = false) ∨
    (∃ (r : Fin 71) (q : Equiv.Perm (Fin 8)), ∀ i j : Fin 8, i < j →
      (H.Adj (q i) (q j) ↔ (badBArr r).testBit (j.val.choose 2 + i.val) = true)) := by
  classical
  have hsum : ∑ v : Fin 8, H.degree v = 2 * e := by
    rw [H.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard, hcard]
  obtain ⟨v0, _, hv0max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 8)) (fun v => H.degree v) Finset.univ_nonempty
  let k7 := H.degree v0
  have hdegle : ∀ v : Fin 8, H.degree v ≤ k7 := fun v => hv0max v (Finset.mem_univ v)
  have hk7lo : 2 * e ≤ 8 * k7 := by
    have hle : ∑ v : Fin 8, H.degree v ≤ ∑ _v : Fin 8, k7 := Finset.sum_le_sum (fun v _ => hdegle v)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  have hk7hi : k7 ≤ 7 := by
    have := H.degree_lt_card_verts v0
    simp only [Fintype.card_fin] at this
    omega
  have hk7e : k7 ≤ e := by
    have hle : H.degree v0 ≤ H.edgeFinset.card := by
      rw [← H.card_incidenceFinset_eq_degree]
      exact Finset.card_le_card (H.incidenceFinset_subset v0)
    rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard, hcard] at hle
    omega
  by_cases hk4 : e = 10 ∧ k7 = 3 ∧ (∀ a b : Fin 8, a ≠ b → H.degree a = 3 → H.degree b = 3 → H.Adj a b)
  · left
    exact embed_k4_c4 H (hcard.trans hk4.1) (fun v => hk4.2.1 ▸ hdegle v) hk4.2.2
  -- Choose v7 of degree k7; if e = 10 and k7 = 3, choose v7 with a non-adjacent degree-3 vertex!
  have hv7_ex : ∃ v7 : Fin 8, H.degree v7 = k7 ∧
      (e = 10 → k7 = 3 → ∃ u : Fin 8, u ≠ v7 ∧ H.degree u = 3 ∧ ¬ H.Adj u v7) := by
    by_cases h103 : e = 10 ∧ k7 = 3
    · have hnot : ¬ (∀ a b : Fin 8, a ≠ b → H.degree a = 3 → H.degree b = 3 → H.Adj a b) :=
        fun h => hk4 ⟨h103.1, h103.2, h⟩
      push Not at hnot
      obtain ⟨a, b, hab, hda, hdb, hno⟩ := hnot
      exact ⟨a, by omega, fun _ _ => ⟨b, hab.symm, hdb, fun h => hno h.symm⟩⟩
    · exact ⟨v0, rfl, fun h1 h2 => absurd ⟨h1, h2⟩ h103⟩
  obtain ⟨v7, hv7deg, hv7_k4⟩ := hv7_ex
  let remV : Finset (Fin 8) := Finset.univ.erase v7
  have hremV_card : remV.card = 7 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v7), Finset.card_univ, Fintype.card_fin]
  let deg' (v : Fin 8) : ℕ := H.degree v - (if H.Adj v v7 then 1 else 0)
  obtain ⟨v6_raw, hv6_raw_mem, hv6_raw_max⟩ := Finset.exists_max_image remV deg' (Finset.card_pos.mp (by omega))
  let k6 := deg' v6_raw
  -- Prefer a non-neighbor of v7 achieving k6 if one exists
  have hv6_ex : ∃ v6 ∈ remV, deg' v6 = k6 ∧
      (H.Adj v6 v7 → ∀ u ∈ remV, ¬ H.Adj u v7 → deg' u < k6) := by
    by_cases hnon : ∃ u ∈ remV, ¬ H.Adj u v7 ∧ deg' u = k6
    · obtain ⟨u, hu, hno, hdu⟩ := hnon
      exact ⟨u, hu, hdu, fun hadj => absurd hadj hno⟩
    · push Not at hnon
      refine ⟨v6_raw, hv6_raw_mem, rfl, fun _ u hu hno => ?_⟩
      have hle := hv6_raw_max u hu
      have hne := hnon u hu hno
      omega
  obtain ⟨v6, hv6_mem, hv6_deg', hv6_pref⟩ := hv6_ex
  have hne76 : v7 ≠ v6 := (Finset.mem_erase.mp hv6_mem).1.symm
  let adj7 : ℕ := if H.Adj v6 v7 then 1 else 0
  have hadj_or : adj7 = 0 ∨ adj7 = 1 := by
    dsimp only [adj7]; split_ifs <;> simp
  have hsum_deg' : ∑ v ∈ remV, deg' v = 2 * (e - k7) := by
    have hge : ∀ v ∈ remV, (if H.Adj v v7 then 1 else 0) ≤ H.degree v := by
      intro v _
      split_ifs with h
      · rw [← H.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v7, (H.mem_neighborFinset v v7).mpr h⟩
      · omega
    have hsum1 : ∑ v ∈ remV, H.degree v = 2 * e - k7 := by
      have := Finset.sum_erase_add (Finset.univ : Finset (Fin 8)) (fun v => H.degree v) (Finset.mem_univ v7)
      change ∑ v ∈ remV, H.degree v + H.degree v7 = ∑ v : Fin 8, H.degree v at this
      omega
    have hsum2 : ∑ v ∈ remV, (if H.Adj v v7 then 1 else 0) = k7 := by
      have hflt : remV.filter (fun v => H.Adj v v7) = H.neighborFinset v7 := by
        ext v
        simp only [Finset.mem_filter, remV, Finset.mem_erase, Finset.mem_univ, and_true, H.mem_neighborFinset]
        exact ⟨fun h => h.2.symm, fun h => ⟨h.ne.symm, h.symm⟩⟩
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one,
        hflt, H.card_neighborFinset_eq_degree, hv7deg]
    have hadd : ∑ v ∈ remV, deg' v + ∑ v ∈ remV, (if H.Adj v v7 then 1 else 0) = ∑ v ∈ remV, H.degree v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      have := hge v hv
      dsimp only [deg']
      omega
    omega
  have hk6lo : 2 * (e - k7) ≤ 7 * k6 := by
    have hle : ∑ v ∈ remV, deg' v ≤ ∑ _v ∈ remV, k6 := Finset.sum_le_sum (fun v hv => hv6_raw_max v hv)
    simp only [Finset.sum_const, hremV_card, smul_eq_mul] at hle
    omega
  have hk6le : k6 + adj7 ≤ k7 := by
    have hdv6 : H.degree v6 ≤ k7 := hdegle v6
    have hge : (if H.Adj v6 v7 then 1 else 0) ≤ H.degree v6 := by
      split_ifs with h
      · rw [← H.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v7, (H.mem_neighborFinset v6 v7).mpr h⟩
      · omega
    dsimp only [adj7]
    rw [← hv6_deg']
    dsimp only [deg']
    omega
  have hk6hi : k6 ≤ 6 := by
    have hsub : (H.neighborFinset v6).erase v7 ⊆ remV.erase v6 := by
      intro x hx
      obtain ⟨hx7, hxN⟩ := Finset.mem_erase.mp hx
      have hadj := (H.mem_neighborFinset v6 x).mp hxN
      exact Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_erase.mpr ⟨hx7, Finset.mem_univ x⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv6_mem, hremV_card] at hc
    have hcard_er : ((H.neighborFinset v6).erase v7).card = deg' v6 := by
      by_cases h : H.Adj v6 v7
      · have hmem : v7 ∈ H.neighborFinset v6 := (H.mem_neighborFinset v6 v7).mpr h
        rw [Finset.card_erase_of_mem hmem, H.card_neighborFinset_eq_degree]
        dsimp only [deg']; simp [h]
      · have hnot : v7 ∉ H.neighborFinset v6 := fun hm => h ((H.mem_neighborFinset v6 v7).mp hm)
        rw [Finset.erase_eq_of_notMem hnot, H.card_neighborFinset_eq_degree]
        dsimp only [deg']; simp [h]
    omega
  have hk6rem : k6 ≤ e - k7 := by
    have hsub : H.incidenceFinset v6 \ H.incidenceFinset v7 ⊆ H.edgeFinset \ H.incidenceFinset v7 :=
      Finset.sdiff_subset_sdiff (H.incidenceFinset_subset v6) (Finset.Subset.refl _)
    have hc := Finset.card_le_card hsub
    have hGcard : (H.edgeFinset \ H.incidenceFinset v7).card = e - k7 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (H.incidenceFinset_subset v7),
        H.card_incidenceFinset_eq_degree, hv7deg, SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard, hcard]
    have hinter : (H.incidenceFinset v6 ∩ H.incidenceFinset v7).card = if H.Adj v6 v7 then 1 else 0 := by
      by_cases hadj : H.Adj v6 v7
      · have heq : H.incidenceFinset v6 ∩ H.incidenceFinset v7 = {s(v6, v7)} := by
          ext ed
          simp only [Finset.mem_inter, H.mem_incidenceFinset, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨_, h6⟩, ⟨_, h7⟩⟩
            induction ed using Sym2.inductionOn with
            | _ a b =>
              simp only [Sym2.mem_iff] at h6 h7
              rcases h6 with rfl | rfl <;> rcases h7 with h7 | h7
              · exact absurd h7.symm hne76.symm
              · subst h7; rfl
              · subst h7; exact Sym2.eq_swap
              · exact absurd h7.symm hne76.symm
          · rintro rfl; exact ⟨⟨hadj, by simp⟩, ⟨hadj, by simp⟩⟩
        rw [if_pos hadj, heq, Finset.card_singleton]
      · have heq : H.incidenceFinset v6 ∩ H.incidenceFinset v7 = ∅ := by
          ext ed
          simp only [Finset.mem_inter, H.mem_incidenceFinset, Finset.notMem_empty, iff_false]
          rintro ⟨⟨hed, h6⟩, ⟨_, h7⟩⟩
          induction ed using Sym2.inductionOn with
          | _ a b =>
            simp only [Sym2.mem_iff] at h6 h7
            rcases h6 with rfl | rfl <;> rcases h7 with h7 | h7
            · exact absurd h7.symm hne76.symm
            · subst h7; exact hadj hed
            · subst h7; exact hadj hed.symm
            · exact absurd h7.symm hne76.symm
        rw [if_neg hadj, heq, Finset.card_empty]
    have h6card : (H.incidenceFinset v6 \ H.incidenceFinset v7).card = deg' v6 := by
      rw [Finset.card_sdiff, Finset.inter_comm, hinter, H.card_incidenceFinset_eq_degree]
    omega
  have hadj_tight : adj7 = 1 → 2 * (e - k7) + (7 - k7) ≤ 7 * k6 := by
    intro h1
    have hadj67 : H.Adj v6 v7 := by
      dsimp only [adj7] at h1
      by_contra hno; simp [hno] at h1
    let N7 := H.neighborFinset v7
    let M7 := remV \ N7
    have hN7sub : N7 ⊆ remV := fun x hx =>
      Finset.mem_erase.mpr ⟨((H.mem_neighborFinset v7 x).mp hx).ne.symm, Finset.mem_univ x⟩
    have hN7card : N7.card = k7 := by rw [H.card_neighborFinset_eq_degree, hv7deg]
    have hM7card : M7.card = 7 - k7 := by
      dsimp only [M7]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hN7sub, hremV_card, hN7card]
    have h1s : ∑ v ∈ N7, deg' v ≤ k7 * k6 := by
      calc ∑ v ∈ N7, deg' v ≤ ∑ _v ∈ N7, k6 := Finset.sum_le_sum (fun v hv => hv6_raw_max v (hN7sub hv))
        _ = k7 * k6 := by simp [hN7card]
    have h2s : ∑ v ∈ M7, (deg' v + 1) ≤ (7 - k7) * k6 := by
      calc ∑ v ∈ M7, (deg' v + 1) ≤ ∑ _v ∈ M7, k6 := by
            refine Finset.sum_le_sum (fun v hv => ?_)
            obtain ⟨hvrem, hvnotN⟩ := Finset.mem_sdiff.mp hv
            have hno : ¬ H.Adj v v7 := fun h => hvnotN ((H.mem_neighborFinset v7 v).mpr h.symm)
            have hlt := hv6_pref hadj67 v hvrem hno
            omega
        _ = (7 - k7) * k6 := by simp [hM7card]
    have h2s' : ∑ v ∈ M7, deg' v + (7 - k7) ≤ (7 - k7) * k6 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hM7card] at h2s
      exact h2s
    have hpart : ∑ v ∈ M7, deg' v + ∑ v ∈ N7, deg' v = ∑ v ∈ remV, deg' v := Finset.sum_sdiff hN7sub
    have hmul : k7 * k6 + (7 - k7) * k6 = 7 * k6 := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hk7hi]
    omega
  have hnotk4 : ¬ (e = 10 ∧ k7 = 3 ∧ k6 = 2) := by
    rintro ⟨he10, hk73, hk62⟩
    obtain ⟨u, hun, hdu, hno⟩ := hv7_k4 he10 hk73
    have hmem : u ∈ remV := Finset.mem_erase.mpr ⟨hun, Finset.mem_univ u⟩
    have hle := hv6_raw_max u hmem
    have hdu' : deg' u = 3 := by dsimp only [deg']; simp [hno, hdu]
    omega
  obtain ⟨π, k6n, c, aRem, hπ7, hπ6, hk6nle, hck6n, haRem_le, hnorm6, hnorm7⟩ := normalize_two H v7 v6 hne76
  let H₁ := H.comap π
  let iso : H₁ ≃g H := SimpleGraph.Iso.comap π H
  have hcard₁ : H₁.edgeSet.ncard = e := by
    have h := iso.card_edgeFinset_eq
    simp only [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] at h
    exact h.trans hcard
  have hnorm6₁ : ∀ i : Fin 6, H₁.Adj ⟨i.val, by omega⟩ 6 ↔ i.val < k6n := by
    intro i; change H.Adj (π ⟨i.val, by omega⟩) (π 6) ↔ _; rw [hπ6]; exact hnorm6 i
  have hnorm7₁ : ∀ i : Fin 6, H₁.Adj ⟨i.val, by omega⟩ 7 ↔ (i.val < c ∨ (k6n ≤ i.val ∧ i.val < k6n + aRem)) := by
    intro i; change H.Adj (π ⟨i.val, by omega⟩) (π 7) ↔ _; rw [hπ7]; exact hnorm7 i
  have hnorm67₁ : H₁.Adj 6 7 ↔ adj7 = 1 := by
    change H.Adj (π 6) (π 7) ↔ _
    rw [hπ6, hπ7]
    dsimp only [adj7]
    by_cases h : H.Adj v6 v7 <;> simp [h]
  -- Prove k6n = k6 and c + aRem + adj7 = k7
  have hk6n_eq : k6n = k6 := by
    have hdeg6 : H₁.degree 6 = H.degree v6 := by
      have h1 := iso.degree_eq 6
      have hdeg : ∀ a b : Fin 8, a = b → H.degree a = H.degree b := by rintro a _ rfl; rfl
      exact h1.symm.trans (hdeg _ _ hπ6)
    have hnb6 : (H₁.neighborFinset 6).erase 7 = Finset.univ.filter (fun x : Fin 8 => x.val < k6n) := by
      ext x
      simp only [Finset.mem_erase, H₁.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hx6 : x.val < 6
      · have hx7 : x ≠ 7 := fun h => by subst h; omega
        rw [H₁.adj_comm]
        have := hnorm6₁ ⟨x.val, hx6⟩
        exact ⟨fun h => this.mp h.2, fun h => ⟨hx7, this.mpr h⟩⟩
      · have hnot : ¬ (x.val < k6n) := by omega
        constructor
        · rintro ⟨hx7, hadj⟩
          have hx6eq : x = 6 := by
            have := x.isLt
            have hx7v : x.val ≠ 7 := fun h => hx7 (Fin.ext h)
            exact Fin.ext (by omega)
          subst hx6eq
          exact absurd hadj (H₁.loopless.irrefl 6)
        · intro h; exact absurd h hnot
    have hcard_flt : (Finset.univ.filter (fun x : Fin 8 => x.val < k6n)).card = k6n := by
      let f : Fin k6n → Fin 8 := fun i => ⟨i.val, by omega⟩
      have himg : (Finset.univ : Finset (Fin k6n)).image f = Finset.univ.filter (fun x : Fin 8 => x.val < k6n) := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Fin.ext_iff, f]
        exact ⟨fun ⟨i, hi⟩ => by rw [← hi]; exact i.isLt, fun hx => ⟨⟨x.val, hx⟩, rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa [f, Fin.ext_iff] using h)),
        Finset.card_univ, Fintype.card_fin]
    have hcard_er : ((H₁.neighborFinset 6).erase 7).card = deg' v6 := by
      by_cases h : H.Adj v6 v7
      · have h7 : (7 : Fin 8) ∈ H₁.neighborFinset 6 := (H₁.mem_neighborFinset 6 7).mpr (by
          change H.Adj (π 6) (π 7); rw [hπ6, hπ7]; exact h)
        rw [Finset.card_erase_of_mem h7, H₁.card_neighborFinset_eq_degree, hdeg6]
        dsimp only [deg']; simp [h]
      · have h7 : (7 : Fin 8) ∉ H₁.neighborFinset 6 := fun hm => h (by
          have := (H₁.mem_neighborFinset 6 7).mp hm
          change H.Adj (π 6) (π 7) at this; rw [hπ6, hπ7] at this; exact this)
        rw [Finset.erase_eq_of_notMem h7, H₁.card_neighborFinset_eq_degree, hdeg6]
        dsimp only [deg']; simp [h]
    rw [hnb6, hcard_flt] at hcard_er
    omega
  subst hk6n_eq
  have haRem_eq : c + aRem + adj7 = k7 := by
    have hdeg7 : H₁.degree 7 = k7 := by
      have h1 := iso.degree_eq 7
      have hdeg : ∀ a b : Fin 8, a = b → H.degree a = H.degree b := by rintro a _ rfl; rfl
      exact h1.symm.trans ((hdeg _ _ hπ7).trans hv7deg)
    let S1 : Finset (Fin 8) := Finset.univ.filter (fun x : Fin 8 => x.val < c)
    let S2 : Finset (Fin 8) := Finset.univ.filter (fun x : Fin 8 => k6 ≤ x.val ∧ x.val < k6 + aRem)
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      omega
    have hnb7 : (H₁.neighborFinset 7).erase 6 = S1 ∪ S2 := by
      ext x
      simp only [Finset.mem_erase, H₁.mem_neighborFinset, Finset.mem_union, S1, S2,
        Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hx6 : x.val < 6
      · have hx6ne : x ≠ 6 := fun h => by subst h; omega
        rw [H₁.adj_comm]
        have := hnorm7₁ ⟨x.val, hx6⟩
        exact ⟨fun h => this.mp h.2, fun h => ⟨hx6ne, this.mpr h⟩⟩
      · constructor
        · rintro ⟨hx6ne, hadj⟩
          have hx7 : x = 7 := by
            have := x.isLt
            have hx6v : x.val ≠ 6 := fun h => hx6ne (Fin.ext h)
            exact Fin.ext (by omega)
          subst hx7
          exact absurd hadj (H₁.loopless.irrefl 7)
        · rintro (h | ⟨_, h⟩) <;> omega
    have hS1c : S1.card = c := by
      let f : Fin c → Fin 8 := fun i => ⟨i.val, by omega⟩
      have himg : (Finset.univ : Finset (Fin c)).image f = S1 := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, S1, Finset.mem_filter, Fin.ext_iff, f]
        exact ⟨fun ⟨i, hi⟩ => by rw [← hi]; exact i.isLt, fun hx => ⟨⟨x.val, hx⟩, rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa [f, Fin.ext_iff] using h)),
        Finset.card_univ, Fintype.card_fin]
    have hS2c : S2.card = aRem := by
      let f : Fin aRem → Fin 8 := fun i => ⟨k6 + i.val, by omega⟩
      have himg : (Finset.univ : Finset (Fin aRem)).image f = S2 := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, S2, Finset.mem_filter, Fin.ext_iff, f]
        exact ⟨fun ⟨i, hi⟩ => by rw [← hi]; exact ⟨by omega, by omega⟩,
          fun ⟨h1, h2⟩ => ⟨⟨x.val - k6, by omega⟩, by dsimp; omega⟩⟩
      rw [← himg, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
        have : k6 + a.val = k6 + b.val := by simpa [f, Fin.ext_iff] using h
        omega)), Finset.card_univ, Fintype.card_fin]
    have hcard_er : ((H₁.neighborFinset 7).erase 6).card = k7 - adj7 := by
      by_cases h : H.Adj v6 v7
      · have h6 : (6 : Fin 8) ∈ H₁.neighborFinset 7 := (H₁.mem_neighborFinset 7 6).mpr (by
          change H.Adj (π 7) (π 6); rw [hπ7, hπ6]; exact h.symm)
        rw [Finset.card_erase_of_mem h6, H₁.card_neighborFinset_eq_degree, hdeg7]
        dsimp only [adj7]; simp [h]
      · have h6 : (6 : Fin 8) ∉ H₁.neighborFinset 7 := fun hm => h (by
          have := (H₁.mem_neighborFinset 7 6).mp hm
          change H.Adj (π 7) (π 6) at this; rw [hπ7, hπ6] at this; exact this.symm)
        rw [Finset.erase_eq_of_notMem h6, H₁.card_neighborFinset_eq_degree, hdeg7]
        dsimp only [adj7]; simp [h]
    rw [hnb7, Finset.card_union_of_disjoint hdisj, hS1c, hS2c] at hcard_er
    have hadjle : adj7 ≤ k7 := by omega
    omega
  -- Encode H₁ and apply Step 2 certificate
  obtain ⟨x, _, hxbits, hxcount⟩ := SmallCover.Seven.encoding_spec H₁
  have hcut6 (i : ℕ) (hi : i < 6) : x.testBit (15 + i) = decide (i < k6) := by
    have hit := (hxbits ⟨i, by omega⟩ 6 (by show i < 6; omega)).trans (hnorm6₁ ⟨i, hi⟩)
    change x.testBit (15 + i) = true ↔ i < k6 at hit
    cases hb : x.testBit (15 + i)
    · have hnot : ¬ (i < k6) := fun h => by have := hit.mpr h; simp [hb] at this
      simp [hnot]
    · have hlt : i < k6 := hit.mp hb
      simp [hlt]
  have hcut7 (i : ℕ) (hi : i < 6) :
      x.testBit (21 + i) = decide (i < c ∨ (k6 ≤ i ∧ i < k6 + (k7 - adj7 - c))) := by
    have haeq : k7 - adj7 - c = aRem := by omega
    rw [haeq]
    have hit := (hxbits ⟨i, by omega⟩ 7 (by show i < 7; omega)).trans (hnorm7₁ ⟨i, hi⟩)
    change x.testBit (21 + i) = true ↔ (i < c ∨ (k6 ≤ i ∧ i < k6 + aRem)) at hit
    cases hb : x.testBit (21 + i)
    · have hnot : ¬ (i < c ∨ (k6 ≤ i ∧ i < k6 + aRem)) := fun h => by have := hit.mpr h; simp [hb] at this
      simp [hnot]
    · have hlt := hit.mp hb
      simp [hlt]
  have hcut67 : x.testBit 27 = decide (adj7 = 1) := by
    have hit := (hxbits 6 7 (by decide)).trans hnorm67₁
    change x.testBit 27 = true ↔ adj7 = 1 at hit
    cases hb : x.testBit 27
    · have hnot : ¬ (adj7 = 1) := fun h => by have := hit.mpr h; simp [hb] at this
      simp [hnot]
    · have hlt := hit.mp hb
      simp [hlt]
  have hqty : ((Finset.range 28).filter fun i => x.testBit i = true).card = e :=
    hxcount.symm.trans hcard₁
  let z := x % 2 ^ 15
  have hzlt : z < 2 ^ 15 := Nat.mod_lt _ (by decide)
  have hzcard := low_count_mask_15_from_28 x e k7 k6 adj7 c hk6hi hck6n (by omega) (by omega)
    hadj_or (by omega) (by omega) hcut6 hcut7 hcut67 hqty
  obtain ⟨rs, hvalid, hcov⟩ := step2_cert_all e k7 k6 adj7 c he hk7lo hk7hi hk7e hk6lo hk6hi hk6le hk6rem
    hadj_or hadj_tight hnotk4 (by omega) hck6n (by omega)
  dsimp only [exactSize, free, join] at hcov
  obtain ⟨d, hd, havoid⟩ := SmallCover.Seven.covers_spec 15 (e - k7 - k6) z (rs.map (fun r => r.2.2)) hzlt hzcard hcov
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hd
  have hok : rowOK2 e k7 k6 adj7 c row = true := List.all_eq_true.mp hvalid row hrow
  obtain ⟨tag, p, d⟩ := row
  by_cases htag : tag = 0
  · left
    simp only [rowOK2, htag, ↓reduceIte, decide_eq_true_eq] at hok
    obtain ⟨hinj, hm⟩ := hok
    have habsent {i j : Fin 8} (hij : i < j) (hH : H₁.Adj i j) : forbidden8 k7 k6 adj7 c d i j = false := by
      dsimp only [forbidden8]
      by_cases hj7 : j.val = 7
      · simp only [hj7, ↓reduceIte]
        have hj7eq : j = 7 := Fin.ext hj7
        by_cases hi6 : i.val = 6
        · simp only [hi6, ↓reduceIte]
          have hi6eq : i = 6 := Fin.ext hi6
          rw [hi6eq, hj7eq] at hH
          have h1 := hnorm67₁.mp hH
          simp [h1]
        · simp only [hi6, ↓reduceIte]
          have hi6lt : i.val < 6 := by omega
          have h1 := (hnorm7₁ ⟨i.val, hi6lt⟩).mp (hj7eq ▸ hH)
          have haeq : k7 - adj7 - c = aRem := by omega
          rw [haeq]
          simp [h1]
      · simp only [hj7, ↓reduceIte]
        by_cases hj6 : j.val = 6
        · simp only [hj6, ↓reduceIte]
          have hj6eq : j = 6 := Fin.ext hj6
          have hi6lt : i.val < 6 := by omega
          have h1 := (hnorm6₁ ⟨i.val, hi6lt⟩).mp (hj6eq ▸ hH)
          simpa only [decide_eq_false_iff_not, not_le] using h1
        · simp only [hj6, ↓reduceIte]
          have h15 := addr_lt_15 hij hj6 hj7
          exact havoid _ h15 (by simpa only [z, low_bit_15 _ _ h15, addr] using (hxbits i j hij).mpr hH)
    let e₁ : Fin 8 ↪ Fin 8 := ⟨digit8 p, fun i j eq => by
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact hinj i j lt eq
      · exact hinj j i gt eq.symm⟩
    have forward {i j : Fin 8} (lt : i < j) (hH : H₁.Adj i j) :
        T1.testBit ((min (e₁ i) (e₁ j)).val * 10 + (max (e₁ i) (e₁ j)).val) = false := by
      cases bit : T1.testBit ((min (e₁ i) (e₁ j)).val * 10 + (max (e₁ i) (e₁ j)).val) with
      | false => rfl
      | true =>
        have h : forbidden8 k7 k6 adj7 c d i j = true := hm i j lt bit
        simp [habsent lt hH] at h
    refine ⟨π.symm.toEmbedding.trans e₁, fun i j hG => ?_⟩
    have hH₁ : H₁.Adj (π.symm i) (π.symm j) := by
      change H.Adj (π (π.symm i)) (π (π.symm j))
      simpa using hG
    change T1.testBit ((min (e₁ (π.symm i)) (e₁ (π.symm j))).val * 10 + (max (e₁ (π.symm i)) (e₁ (π.symm j))).val) = false
    rcases lt_or_gt_of_ne hH₁.ne with lt | gt
    · exact forward lt hH₁
    · simpa only [min_comm (e₁ (π.symm j)) (e₁ (π.symm i)), max_comm (e₁ (π.symm j)) (e₁ (π.symm i))] using
        forward gt hH₁.symm
  · right
    simp only [rowOK2, htag, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨⟨hbi, hzc⟩, hinj⟩, hiso⟩ := hok
    have hdcard : ((Finset.range 15).filter (fun t => d.testBit t = false)).card = e - k7 - k6 :=
      (zeroCount_eq_card 15 d).symm.trans hzc
    have hzeq := bit_eq_not_of_avoid z d (e - k7 - k6) hzcard hdcard havoid
    have hqinj : Function.Injective (digit8 p) := fun i j eq => by
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact hinj i j lt eq
      · exact hinj j i gt eq.symm
    let q : Equiv.Perm (Fin 8) := Equiv.ofBijective (digit8 p) (Finite.injective_iff_bijective.mp hqinj)
    let rfin : Fin 71 := ⟨tag - 1, hbi⟩
    have hbm : badBList.getD (tag - 1) 0 = badBArr rfin := badB_getD (tag - 1) hbi
    have hH₁_iff : ∀ a b : Fin 8, a < b →
        (H₁.Adj a b ↔ (badBArr rfin).testBit ((max (q a) (q b)).val.choose 2 + (min (q a) (q b)).val) = true) := by
      intro a b hab
      have hspec : (!(forbidden8 k7 k6 adj7 c d a b)) =
          (badBList.getD (tag - 1) 0).testBit ((max (q a) (q b)).val.choose 2 + (min (q a) (q b)).val) := hiso a b hab
      rw [hbm] at hspec
      dsimp only [forbidden8] at hspec
      by_cases hb7 : b.val = 7
      · have hb7eq : b = 7 := Fin.ext hb7
        simp only [hb7, ↓reduceIte] at hspec
        by_cases ha6 : a.val = 6
        · have ha6eq : a = 6 := Fin.ext ha6
          simp only [ha6, ↓reduceIte] at hspec
          have hneg : (!decide (adj7 = 0)) = decide (adj7 = 1) := by
            rcases hadj_or with ha0 | ha1
            · simp [ha0]
            · simp [ha1]
          rw [hneg] at hspec
          rw [← hspec, ha6eq, hb7eq, hnorm67₁, decide_eq_true_eq]
        · simp only [ha6, ↓reduceIte] at hspec
          have ha6lt : a.val < 6 := by omega
          have haeq : k7 - adj7 - c = aRem := by omega
          rw [haeq, Bool.not_not] at hspec
          have h1 : H₁.Adj a b ↔ (a.val < c ∨ (k6 ≤ a.val ∧ a.val < k6 + aRem)) := by
            rw [hb7eq]; exact hnorm7₁ ⟨a.val, ha6lt⟩
          rw [h1, ← hspec, decide_eq_true_eq]
      · simp only [hb7, ↓reduceIte] at hspec
        by_cases hb6 : b.val = 6
        · have hb6eq : b = 6 := Fin.ext hb6
          have ha6lt : a.val < 6 := by omega
          simp only [hb6, ↓reduceIte] at hspec
          have hneg : (!decide (k6 ≤ a.val)) = decide (a.val < k6) := by
            by_cases hlt : a.val < k6
            · have hge : ¬ (k6 ≤ a.val) := by omega
              simp [hlt, hge]
            · have hge : k6 ≤ a.val := by omega
              simp [hlt, hge]
          rw [hneg] at hspec
          have h1 : H₁.Adj a b ↔ a.val < k6 := by rw [hb6eq]; exact hnorm6₁ ⟨a.val, ha6lt⟩
          rw [h1, ← hspec, decide_eq_true_eq]
        · simp only [hb6, ↓reduceIte] at hspec
          have h15 := addr_lt_15 hab hb6 hb7
          have h1 : H₁.Adj a b ↔ x.testBit (addr a.val b.val) = true := (hxbits a b hab).symm
          have h2 : x.testBit (addr a.val b.val) = !d.testBit (addr a.val b.val) := by
            dsimp only [addr]
            rw [← low_bit_15 x _ h15]
            exact hzeq _ h15
          rw [h1, h2, hspec]
    refine ⟨rfin, q.symm.trans π, fun i j hij => ?_⟩
    change H₁.Adj (q.symm i) (q.symm j) ↔ _
    rcases lt_or_gt_of_ne (q.symm.injective.ne hij.ne) with hlt | hgt
    · have h := hH₁_iff (q.symm i) (q.symm j) hlt
      simpa only [Equiv.apply_symm_apply, max_eq_right hij.le, min_eq_left hij.le] using h
    · have h := hH₁_iff (q.symm j) (q.symm i) hgt
      rw [H₁.adj_comm]
      simpa only [Equiv.apply_symm_apply, max_eq_left hij.le, min_eq_right hij.le] using h

private lemma exists_two_drop_10 (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj] (edges : G.edgeSet.ncard = 18) :
    ∃ u v : Fin 10, u ≠ v ∧
      8 ≤ G.degree u + G.degree v - (if G.Adj u v then 1 else 0) := by
  have hsum : ∑ x : Fin 10, G.degree x = 36 := by
    rw [G.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard, edges]
  obtain ⟨u, _, humax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 10)) (fun v => G.degree v) Finset.univ_nonempty
  have hdu_ge : 4 ≤ G.degree u := by
    have hle : ∑ x : Fin 10, G.degree x ≤ ∑ _x : Fin 10, G.degree u :=
      Finset.sum_le_sum (fun x _ => humax x (Finset.mem_univ x))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  let s : Finset (Fin 10) := Finset.univ.erase u
  have hscard : s.card = 9 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  let d' (v : Fin 10) : ℕ := G.degree v - (if G.Adj u v then 1 else 0)
  have hge : ∀ v ∈ s, (if G.Adj u v then 1 else 0) ≤ G.degree v := by
    intro v _
    split_ifs with h
    · rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr h.symm⟩
    · omega
  have hsum_d' : ∑ v ∈ s, d' v + 2 * G.degree u = 36 := by
    have hsum1 : ∑ v ∈ s, G.degree v + G.degree u = 36 := by
      have h := Finset.sum_erase_add (Finset.univ : Finset (Fin 10)) (fun v => G.degree v) (Finset.mem_univ u)
      change ∑ v ∈ s, G.degree v + G.degree u = ∑ v : Fin 10, G.degree v at h
      omega
    have hsum2 : ∑ v ∈ s, (if G.Adj u v then 1 else 0) = G.degree u := by
      have hflt : s.filter (fun v => G.Adj u v) = G.neighborFinset u := by
        ext v
        simp only [Finset.mem_filter, s, Finset.mem_erase, Finset.mem_univ, and_true, G.mem_neighborFinset]
        exact ⟨fun h => h.2, fun h => ⟨h.ne.symm, h⟩⟩
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one,
        hflt, G.card_neighborFinset_eq_degree]
    have hadd : ∑ v ∈ s, d' v + ∑ v ∈ s, (if G.Adj u v then 1 else 0) = ∑ v ∈ s, G.degree v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      have := hge v hv
      dsimp only [d']
      omega
    omega
  obtain ⟨v, hvs, hvmax⟩ := Finset.exists_max_image s d' (Finset.card_pos.mp (by omega))
  have h9 : 36 ≤ 2 * G.degree u + 9 * d' v := by
    have hle : ∑ x ∈ s, d' x ≤ ∑ _x ∈ s, d' v := Finset.sum_le_sum (fun x hx => hvmax x hx)
    simp only [Finset.sum_const, hscard, smul_eq_mul] at hle
    omega
  have hne : u ≠ v := (Finset.mem_erase.mp hvs).1.symm
  have hgev := hge v hvs
  refine ⟨u, v, hne, ?_⟩
  dsimp only [d'] at h9
  omega

private lemma sub8_card_le (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj] (edges : G.edgeSet.ncard = 18)
    (hdrop : 8 ≤ G.degree (8 : Fin 10) + G.degree (9 : Fin 10) - (if G.Adj (8 : Fin 10) (9 : Fin 10) then 1 else 0)) :
    (G.comap (Fin.castLEEmb (by decide : 8 ≤ 10))).edgeSet.ncard ≤ 10 := by
  let ι : Fin 8 ↪ Fin 10 := Fin.castLEEmb (by decide : 8 ≤ 10)
  let H := G.comap ι
  let mapE : Sym2 (Fin 8) → Sym2 (Fin 10) := Sym2.map ι
  have hmap_inj : Function.Injective mapE := Sym2.map.injective ι.injective
  let E8 : Finset (Sym2 (Fin 10)) := H.edgeFinset.image mapE
  let I89 : Finset (Sym2 (Fin 10)) := G.incidenceFinset 8 ∪ G.incidenceFinset 9
  have hE8sub : E8 ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.inductionOn with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset] at he' ⊢
      exact he'
  have hIsub : I89 ⊆ G.edgeFinset :=
    Finset.union_subset (G.incidenceFinset_subset 8) (G.incidenceFinset_subset 9)
  have hdisj : Disjoint E8 I89 := by
    rw [Finset.disjoint_left]
    intro e he8 heI
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he8
    rcases Finset.mem_union.mp heI with h8 | h9
    · have hm : (8 : Fin 10) ∈ Sym2.map ι e' := (G.mem_incidenceFinset 8 _).mp h8 |>.2
      obtain ⟨x, _, hx⟩ := Sym2.mem_map.mp hm
      have hx8 : x.val = 8 := by simpa [ι, Fin.ext_iff] using hx
      have := x.isLt
      omega
    · have hm : (9 : Fin 10) ∈ Sym2.map ι e' := (G.mem_incidenceFinset 9 _).mp h9 |>.2
      obtain ⟨x, _, hx⟩ := Sym2.mem_map.mp hm
      have hx9 : x.val = 9 := by simpa [ι, Fin.ext_iff] using hx
      have := x.isLt
      omega
  have hinter : (G.incidenceFinset 8 ∩ G.incidenceFinset 9).card =
      if G.Adj (8 : Fin 10) (9 : Fin 10) then 1 else 0 := by
    by_cases hadj : G.Adj (8 : Fin 10) (9 : Fin 10)
    · have heq : G.incidenceFinset 8 ∩ G.incidenceFinset 9 = {s((8 : Fin 10), (9 : Fin 10))} := by
        ext e
        simp only [Finset.mem_inter, G.mem_incidenceFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, h8⟩, ⟨_, h9⟩⟩
          induction e using Sym2.inductionOn with
          | _ a b =>
            simp only [Sym2.mem_iff] at h8 h9
            rcases h8 with rfl | rfl <;> rcases h9 with h9 | h9
            · exact absurd h9 (by decide)
            · subst h9; rfl
            · subst h9; exact Sym2.eq_swap
            · exact absurd h9 (by decide)
        · rintro rfl
          exact ⟨⟨hadj, by simp⟩, ⟨hadj, by simp⟩⟩
      rw [if_pos hadj, heq, Finset.card_singleton]
    · have heq : G.incidenceFinset 8 ∩ G.incidenceFinset 9 = ∅ := by
        ext e
        simp only [Finset.mem_inter, G.mem_incidenceFinset, Finset.notMem_empty, iff_false]
        rintro ⟨⟨he, h8⟩, ⟨_, h9⟩⟩
        induction e using Sym2.inductionOn with
        | _ a b =>
          simp only [Sym2.mem_iff] at h8 h9
          rcases h8 with rfl | rfl <;> rcases h9 with h9 | h9
          · exact absurd h9 (by decide)
          · subst h9; exact hadj he
          · subst h9; exact hadj he.symm
          · exact absurd h9 (by decide)
      rw [if_neg hadj, heq, Finset.card_empty]
  have hIcard : I89.card = G.degree 8 + G.degree 9 - (if G.Adj (8 : Fin 10) (9 : Fin 10) then 1 else 0) := by
    have hu := Finset.card_union_add_card_inter (G.incidenceFinset 8) (G.incidenceFinset 9)
    rw [G.card_incidenceFinset_eq_degree, G.card_incidenceFinset_eq_degree, hinter] at hu
    dsimp only [I89]
    omega
  have hsum_le : E8.card + I89.card ≤ G.edgeFinset.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hE8sub hIsub)
  have hE8card : E8.card = H.edgeSet.ncard := by
    rw [Finset.card_image_of_injective _ hmap_inj, SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard]
  have hGcard : G.edgeFinset.card = 18 := by
    rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard, edges]
  change H.edgeSet.ncard ≤ 10
  omega

private lemma lift_embed8 (G : SimpleGraph (Fin 10)) (e8 : Fin 8 ↪ Fin 8)
    (he8 : ∀ i j : Fin 8, G.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ →
      T1.testBit ((min (e8 i) (e8 j)).val * 10 + (max (e8 i) (e8 j)).val) = false) :
    ∃ m ∈ ([T0, T1] : List ℕ), ∃ e : Fin 10 ↪ Fin 10, ∀ i j, G.Adj i j →
      m.testBit ((min (e i) (e j)).val * 10 + (max (e i) (e j)).val) = false := by
  let f : Fin 10 → Fin 10 := fun x =>
    if hx : x.val < 8 then ⟨(e8 ⟨x.val, hx⟩).val, by omega⟩ else x
  have hfinj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    split_ifs at hab with ha hb hb
    · have : e8 ⟨a.val, ha⟩ = e8 ⟨b.val, hb⟩ := Fin.ext (by simpa [Fin.ext_iff] using hab)
      have := e8.injective this
      exact Fin.ext (by simpa [Fin.ext_iff] using this)
    · have : (e8 ⟨a.val, ha⟩).val = b.val := by simpa [Fin.ext_iff] using hab
      omega
    · have : a.val = (e8 ⟨b.val, hb⟩).val := by simpa [Fin.ext_iff] using hab
      omega
    · exact hab
  refine ⟨T1, by simp, ⟨f, hfinj⟩, fun i j hij => ?_⟩
  change T1.testBit ((min (f i) (f j)).val * 10 + (max (f i) (f j)).val) = false
  by_cases hi : i.val < 8
  · by_cases hj : j.val < 8
    · have h := he8 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
      have hfi : (f i).val = (e8 ⟨i.val, hi⟩).val := by simp [f, hi]
      have hfj : (f j).val = (e8 ⟨j.val, hj⟩).val := by simp [f, hj]
      have hmin : (min (f i) (f j)).val = (min (e8 ⟨i.val, hi⟩) (e8 ⟨j.val, hj⟩)).val := by
        by_cases hle : (f i).val ≤ (f j).val
        · have h1 : f i ≤ f j := hle
          have h2 : e8 ⟨i.val, hi⟩ ≤ e8 ⟨j.val, hj⟩ := by show (e8 _).val ≤ (e8 _).val; omega
          rw [min_eq_left h1, min_eq_left h2, hfi]
        · have h1 : f j ≤ f i := by show (f j).val ≤ (f i).val; omega
          have h2 : e8 ⟨j.val, hj⟩ ≤ e8 ⟨i.val, hi⟩ := by show (e8 _).val ≤ (e8 _).val; omega
          rw [min_eq_right h1, min_eq_right h2, hfj]
      have hmax : (max (f i) (f j)).val = (max (e8 ⟨i.val, hi⟩) (e8 ⟨j.val, hj⟩)).val := by
        by_cases hle : (f i).val ≤ (f j).val
        · have h1 : f i ≤ f j := hle
          have h2 : e8 ⟨i.val, hi⟩ ≤ e8 ⟨j.val, hj⟩ := by show (e8 _).val ≤ (e8 _).val; omega
          rw [max_eq_right h1, max_eq_right h2, hfj]
        · have h1 : f j ≤ f i := by show (f j).val ≤ (f i).val; omega
          have h2 : e8 ⟨j.val, hj⟩ ≤ e8 ⟨i.val, hi⟩ := by show (e8 _).val ≤ (e8 _).val; omega
          rw [max_eq_left h1, max_eq_left h2, hfi]
      rw [hmin, hmax]
      exact h
    · apply univ89 (f i) (f j)
      right
      simp [f, hj]
      omega
  · apply univ89 (f i) (f j)
    left
    simp [f, hi]
    omega

theorem ten_sparse (G : SimpleGraph (Fin 10)) (conn : G.Connected) (edges : G.edgeSet.ncard = 18) :
    ∃ m ∈ ([618970019714747783169716278, 72057645653176374] : List ℕ),
      ∃ e : Fin 10 ↪ Fin 10, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val * 10 + (max (e i) (e j)).val) = false := by
  classical
  obtain ⟨u, v, huv, hdrop⟩ := exists_two_drop_10 G edges
  let σ₁ : Equiv.Perm (Fin 10) := Equiv.swap 8 u
  let w : Fin 10 := σ₁.symm v
  have hw8 : w ≠ 8 := by
    intro h
    apply huv
    have : σ₁ w = σ₁ 8 := congrArg σ₁ h
    simp [w, σ₁] at this
    exact this.symm
  let σ₂ : Equiv.Perm (Fin 10) := Equiv.swap 9 w
  let f : Equiv.Perm (Fin 10) := σ₂.trans σ₁
  have hf8 : f 8 = u := by
    simp only [f, Equiv.trans_apply, σ₂, Equiv.swap_apply_of_ne_of_ne (by decide : (8 : Fin 10) ≠ 9) hw8.symm,
      σ₁, Equiv.swap_apply_left]
  have hf9 : f 9 = v := by
    simp only [f, Equiv.trans_apply, σ₂, Equiv.swap_apply_left, w, Equiv.apply_symm_apply]
  let G' := G.comap f
  let isoG : G' ≃g G := SimpleGraph.Iso.comap f G
  have hconn' : G'.Connected := isoG.connected_iff.mpr conn
  have hedges' : G'.edgeSet.ncard = 18 := by
    have h := isoG.card_edgeFinset_eq
    simp only [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] at h
    exact h.trans edges
  have hdrop' : 8 ≤ G'.degree 8 + G'.degree 9 - (if G'.Adj 8 9 then 1 else 0) := by
    have hdeg : ∀ a b : Fin 10, a = b → G.degree a = G.degree b := by rintro a _ rfl; rfl
    have hd8 : G'.degree 8 = G.degree u := (isoG.degree_eq 8).symm.trans (hdeg _ _ hf8)
    have hd9 : G'.degree 9 = G.degree v := (isoG.degree_eq 9).symm.trans (hdeg _ _ hf9)
    have ha89 : G'.Adj 8 9 ↔ G.Adj u v := by rw [← hf8, ← hf9]; rfl
    rw [hd8, hd9]
    by_cases h : G.Adj u v
    · rw [if_pos (ha89.mpr h)]
      rw [if_pos h] at hdrop
      exact hdrop
    · rw [if_neg (mt ha89.mp h)]
      rw [if_neg h] at hdrop
      exact hdrop
  let H : SimpleGraph (Fin 8) := G'.comap (Fin.castLEEmb (by decide : 8 ≤ 10))
  have hHle10 : H.edgeSet.ncard ≤ 10 := sub8_card_le G' hedges' hdrop'
  suffices hG' : ∃ m ∈ ([T0, T1] : List ℕ), ∃ e : Fin 10 ↪ Fin 10, ∀ i j, G'.Adj i j →
      m.testBit ((min (e i) (e j)).val * 10 + (max (e i) (e j)).val) = false by
    obtain ⟨m, hm, e, he⟩ := hG'
    refine ⟨m, hm, f.symm.toEmbedding.trans e, fun i j hij => ?_⟩
    apply he
    change G.Adj (f (f.symm i)) (f (f.symm j))
    simpa using hij
  by_cases hH6 : H.edgeSet.ncard ≤ 6
  · obtain ⟨H', hHH', hH'6⟩ := SmallTable.Sparse.enlarge H hH6 (by decide)
    rcases step2_classify H' 6 (Or.inl rfl) hH'6 with ⟨e8, he8⟩ | ⟨r, q, hq⟩
    · exact lift_embed8 G' e8 (fun i j hij => he8 i j (hHH' hij))
    · exfalso
      have hBge7 := badB_ge_7 r
      let H'' := H'.comap q
      have hcard'' : H''.edgeSet.ncard = 6 := by
        have h := (SimpleGraph.Iso.comap q H').card_edgeFinset_eq
        simp only [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] at h
        exact h.trans hH'6
      obtain ⟨x, _, hxbits, hxcount⟩ := SmallCover.Seven.encoding_spec H''
      have hbit : ∀ t < 28, x.testBit t = (badBArr r).testBit t := by
        intro t ht
        obtain ⟨i, j, hij, rfl⟩ := addr_surj_28 t ht
        have h1 : x.testBit (j.val.choose 2 + i.val) = true ↔ H'.Adj (q i) (q j) := hxbits i j hij
        have h2 := hq i j hij
        cases hx : x.testBit (j.val.choose 2 + i.val) <;>
          cases hb : (badBArr r).testBit (j.val.choose 2 + i.val) <;> simp_all
      have hflt : (Finset.range 28).filter (fun t => x.testBit t = true) =
          (Finset.range 28).filter (fun t => (badBArr r).testBit t = true) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range]
        by_cases ht : t < 28
        · simp [ht, hbit t ht]
        · simp [ht]
      have h6 : ((Finset.range 28).filter (fun t => x.testBit t = true)).card = 6 :=
        hxcount.symm.trans hcard''
      rw [hflt, badB_card r] at h6
      omega
  · have hHcases : H.edgeSet.ncard = 7 ∨ H.edgeSet.ncard = 8 ∨ H.edgeSet.ncard = 9 ∨ H.edgeSet.ncard = 10 := by omega
    rcases step2_classify H H.edgeSet.ncard (Or.inr hHcases) rfl with ⟨e8, he8⟩ | ⟨r, q, hq⟩
    · exact lift_embed8 G' e8 he8
    · let g : Fin 10 → Fin 10 := fun x => if hx : x.val < 8 then ⟨(q ⟨x.val, hx⟩).val, by omega⟩ else x
      let ginv : Fin 10 → Fin 10 := fun x => if hx : x.val < 8 then ⟨(q.symm ⟨x.val, hx⟩).val, by omega⟩ else x
      let π10 : Equiv.Perm (Fin 10) :=
        { toFun := g
          invFun := ginv
          left_inv := fun x => by dsimp only [g, ginv]; by_cases hx : x.val < 8 <;> simp [hx]
          right_inv := fun x => by dsimp only [g, ginv]; by_cases hx : x.val < 8 <;> simp [hx] }
      let G₂ := G'.comap π10
      let iso₂ : G₂ ≃g G' := SimpleGraph.Iso.comap π10 G'
      have hconn₂ : G₂.Connected := iso₂.connected_iff.mpr hconn'
      have hedges₂ : G₂.edgeSet.ncard = 18 := by
        have h := iso₂.card_edgeFinset_eq
        simp only [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] at h
        exact h.trans hedges'
      have hsub₂ : ∀ i j : Fin 8, i < j →
          (G₂.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔
            (badBArr r).testBit (j.val.choose 2 + i.val) = true) := by
        intro i j hij
        have h1 : G₂.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔ H.Adj (q i) (q j) := by
          change G'.Adj (π10 ⟨i.val, by omega⟩) (π10 ⟨j.val, by omega⟩) ↔ _
          simp only [π10, Equiv.coe_fn_mk, g, i.isLt, j.isLt, dite_true]
          rfl
        exact h1.trans (hq i j hij)
      obtain ⟨m, hm, e₂, he₂⟩ := step3_embed r G₂ hconn₂ hedges₂ hsub₂
      refine ⟨m, hm, π10.symm.toEmbedding.trans e₂, fun i j hij => ?_⟩
      apply he₂
      change G'.Adj (π10 (π10.symm i)) (π10 (π10.symm j))
      simpa using hij

end TenSparse

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H1_R1.H1 := by
  exact TenSparse.ten_sparse
