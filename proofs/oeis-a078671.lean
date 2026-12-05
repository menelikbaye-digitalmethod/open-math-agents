import OMAStatements.S_oeis_a078671



private def hits (p : List ℕ) (s : List ℕ) : ℕ :=
  ((List.range (s.length + 1)).filter (fun i => p.isPrefixOf (s.drop i))).length

private theorem hits_finset (p s : List ℕ) :
    hits p s = ((Finset.range (s.length + 1)).filter (fun i => p <+: s.drop i)).card := by
  unfold hits
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext i
  simp [List.isPrefixOf_iff_prefix]

private theorem window_reverse (p s : List ℕ) (i : ℕ) (hi : i + p.length ≤ s.length) :
    p <+: s.reverse.drop i ↔ p.reverse <+: s.drop (s.length - (i + p.length)) := by
  rw [List.prefix_iff_eq_take, List.prefix_iff_eq_take, List.drop_reverse, List.take_reverse]
  have he : (s.take (s.length - i)).length - p.length = s.length - (i + p.length) := by
    rw [List.length_take, min_eq_left (Nat.sub_le _ _)]
    omega
  rw [he]
  have htake : (s.take (s.length - i)).drop (s.length - (i + p.length)) =
      (s.drop (s.length - (i + p.length))).take p.length := by
    rw [List.drop_take]
    congr 1
    omega
  rw [htake]
  exact ⟨fun h => by simpa using congrArg List.reverse h, fun h => by simpa using congrArg List.reverse h⟩

private theorem hits_reverse (p s : List ℕ) : hits p s.reverse = hits p.reverse s := by
  rw [hits_finset, hits_finset]
  simp only [List.length_reverse]
  apply Finset.card_bij (fun i _ => s.length - (i + p.length))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    have hl := hi.2.length_le
    simp only [List.length_drop, List.length_reverse] at hl
    exact ⟨by omega, (window_reverse p s i (by omega)).1 hi.2⟩
  · intro i hi j hj he
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    have hli := hi.2.length_le
    have hlj := hj.2.length_le
    simp only [List.length_drop, List.length_reverse] at hli hlj
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    have hl := hj.2.length_le
    simp only [List.length_drop, List.length_reverse] at hl
    let i := s.length - (j + p.length)
    have he : s.length - (i + p.length) = j := by dsimp [i]; omega
    have hi : i + p.length ≤ s.length := by dsimp [i]; omega
    refine ⟨i, ?_, he⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, (window_reverse p s i hi).2 (he ▸ hj.2)⟩

private def scan (p : List ℕ) : List ℕ → ℕ
  | [] => if p.isPrefixOf [] then 1 else 0
  | x :: xs => (if p.isPrefixOf (x :: xs) then 1 else 0) + scan p xs

private theorem hits_eq_scan (p s : List ℕ) : hits p s = scan p s := by
  induction s with
  | nil => cases p <;> simp [hits, scan, List.range_succ]
  | cons x xs ih =>
    rw [hits, List.length_cons, List.range_succ_eq_map, List.filter_cons]
    have step : (List.filter (fun i => p.isPrefixOf (List.drop i (x :: xs)))
        (List.map Nat.succ (List.range (xs.length + 1)))).length = hits p xs := by
      rw [List.filter_map, List.length_map]
      rfl
    split <;> simp_all [scan, Nat.add_comm]



private def littleDigits (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => n % 10 :: littleDigits (n / 10) k

private theorem littleDigits_eq (n k : ℕ) (h : n < 10 ^ k) :
    littleDigits n k = Nat.digitsAppend 10 k n := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [littleDigits, Nat.digitsAppend, hn]
  | succ k ih =>
    have hd : n / 10 < 10 ^ k :=
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using h)
    rw [littleDigits, ih _ hd]
    by_cases hn : n = 0
    · subst n
      simp [Nat.digitsAppend, List.replicate_succ]
    · have he := Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn
      simp only [Nat.digitsAppend, he, List.cons_append, List.length_cons, Nat.succ_sub_succ_eq_sub]


private def positions (m p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w + 1, n => (if n % m = p then 1 else 0) + positions m p w (n / 10)

private theorem scalar_iff_prefix (p : List ℕ) (hp : ∀ x ∈ p, x < 10)
    (hpv : 10 ^ (p.length - 1) ≤ Nat.ofDigits 10 p) (w n : ℕ) (hn : n < 10 ^ w) :
    n % 10 ^ p.length = Nat.ofDigits 10 p ↔ p <+: Nat.digitsAppend 10 w n := by
  let s := Nat.digitsAppend 10 w n
  have hlen : s.length = w := Nat.length_digitsAppend (by decide) w hn
  have hd : ∀ x ∈ s, x < 10 := fun x => Nat.lt_of_mem_digitsAppend (by decide) w x
  have hs : Nat.ofDigits 10 s = n := by
    simp only [s, Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  change n % 10 ^ p.length = Nat.ofDigits 10 p ↔ p <+: s
  by_cases hw : p.length ≤ w
  · have hl : (s.take p.length).length = p.length := by simp [hlen, min_eq_left hw]
    rw [← hs, Nat.ofDigits_mod_pow_eq_ofDigits_take _ (by decide) _ hd, List.prefix_iff_eq_take]
    constructor
    · intro he
      exact (Nat.ofDigits_inj_of_len_eq (by decide) hl (fun x hx => hd x (List.mem_of_mem_take hx))
        hp he).symm
    · intro he
      conv_rhs => rw [he]
  · have hn' : n < 10 ^ (p.length - 1) :=
      hn.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hmod : n % 10 ^ p.length ≤ n := Nat.mod_le _ _
    exact ⟨fun he => by omega, fun h => (hw (h.length_le.trans_eq hlen)).elim⟩

private theorem positions_eq_scan (p : List ℕ) (hp : ∀ x ∈ p, x < 10)
    (hpv : 10 ^ (p.length - 1) ≤ Nat.ofDigits 10 p) (w n : ℕ) (hn : n < 10 ^ w) :
    positions (10 ^ p.length) (Nat.ofDigits 10 p) w n =
      scan p (Nat.digitsAppend 10 w n) := by
  induction w generalizing n with
  | zero =>
    have hne : p ≠ [] := by rintro rfl; simp [Nat.ofDigits] at hpv
    have hz : n = 0 := by simpa using hn
    simp [positions, scan, Nat.digitsAppend, hz, hne]
  | succ w ih =>
    have hd : n / 10 < 10 ^ w :=
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hn)
    have hprefix := scalar_iff_prefix p hp hpv (w + 1) n hn
    rw [← littleDigits_eq _ _ hn, littleDigits, littleDigits_eq _ _ hd] at hprefix
    rw [positions, ih _ hd, ← littleDigits_eq _ _ hn, littleDigits, littleDigits_eq _ _ hd, scan]
    simp only [List.isPrefixOf_iff_prefix, hprefix]
private theorem positions_append (m p k l n : ℕ) :
    positions m p (k + l) n =
      positions m p k n + positions m p l (n / 10 ^ k) := by
  induction k generalizing n with
  | zero => simp [positions]
  | succ k ih =>
    rw [show k + 1 + l = k + l + 1 by omega, positions, ih, positions,
      Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm 10, Nat.add_assoc]

private theorem positions_mod (m p w n : ℕ) :
    positions m p w (n % (10 ^ w * m)) = positions m p w n := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    rw [positions, positions, Nat.mod_mul_left_mod, pow_succ, ← Nat.mul_right_comm,
      Nat.mod_mul_left_div_self, ih]

private def count (m p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | w + 1, n, acc => count m p w (n / 10) (if n % m = p then acc + 1 else acc)

private theorem count_eq (m p w n acc : ℕ) :
    count m p w n acc = acc + positions m p w n := by
  induction w generalizing n acc with
  | zero => simp [count, positions]
  | succ w ih =>
    rw [count, ih, positions]
    split <;> simp_all [Nat.add_assoc]

private def radix : ℕ → ℕ
  | 0 => 10 ^ 64
  | k + 1 => let b := radix k; b * b

private theorem radix_eq (n : ℕ) : radix n = 10 ^ (64 * 2 ^ n) := by
  induction n with
  | zero => simp only [radix, pow_zero, Nat.mul_one]
  | succ n ih =>
    rw [radix, ih, pow_succ 2 n, ← Nat.mul_assoc, pow_mul (10 : ℕ) (64 * 2 ^ n), pow_two]

private def blocks (m p : ℕ) : ℕ → ℕ → ℕ
  | 0, n => count m p 64 n 0
  | k + 1, n => blocks m p k (n % (radix k * m)) + blocks m p k (n / radix k)

private theorem blocks_eq (m p depth n : ℕ) :
    blocks m p depth n = positions m p (64 * 2 ^ depth) n := by
  induction depth generalizing n with
  | zero => simp [blocks, count_eq]
  | succ depth ih =>
    have hw : 64 * 2 ^ (depth + 1) = 64 * 2 ^ depth + 64 * 2 ^ depth := by
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    rw [blocks, ih, ih, hw, positions_append, radix_eq, positions_mod]
private def fermat (n : ℕ) : ℕ := ((1 : ℕ) <<< (2 ^ n)) + 1

private theorem fermat_eq (n : ℕ) : fermat n = 2 ^ (2 ^ n) + 1 := by
  simp [fermat, Nat.shiftLeft_eq]


private def powerByBits (b i : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) 1
    (fun bit _ v => v * v * (if bit then b else 1)) i

private theorem powerByBits_eq (b i : ℕ) : powerByBits b i = b ^ i := by
  induction i using Nat.binaryRec with
  | zero => simp [powerByBits]
  | bit bit n ih =>
    rw [powerByBits, Nat.binaryRec_eq bit n (Or.inl (by simp)), ← powerByBits, ih,
      Nat.bit_val, pow_add, Nat.mul_comm 2 n, pow_mul, pow_two]
    cases bit <;> simp

private def chunkPower (i : ℕ) : ℕ := powerByBits (radix 10) i

private theorem chunkPower_eq (i : ℕ) : chunkPower i = 10 ^ (65536 * i) := by
  rw [chunkPower, powerByBits_eq, radix_eq, ← pow_mul, show (64 : ℕ) * 2 ^ 10 = 65536 from rfl]

private def window (m i n : ℕ) : ℕ := n / chunkPower i % (radix 10 * m)

private def total (m p n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => total m p n i + blocks m p 10 (window m i n)

private theorem total_eq (m p n i : ℕ) : total m p n i = positions m p (65536 * i) n := by
  induction i with
  | zero => simp [total, positions]
  | succ i ih =>
    rw [total, ih, blocks_eq, window, chunkPower_eq, radix_eq, positions_mod, Nat.mul_succ,
      positions_append, show (64 : ℕ) * 2 ^ 10 = 65536 from rfl]

private theorem less_decimal (a b c : ℕ) (hc : 0 < c)
    (h1 : a ≤ 93 * c) (h2 : 28 * c ≤ b) : (2 : ℕ) ^ a + 1 < 10 ^ b := by
  have hsmall : (2 : ℕ) ^ 93 < 10 ^ 28 := by decide +kernel
  have h2c : (2 : ℕ) ^ a ≤ (2 ^ 93) ^ c := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) h1
  have h10c : ((10 : ℕ) ^ 28) ^ c ≤ 10 ^ b := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) h2
  have hs : (2 : ℕ) ^ a < 10 ^ b := h2c.trans_lt ((Nat.pow_lt_pow_left hsmall hc.ne').trans_le h10c)
  have ha : Even ((2 : ℕ) ^ a) ∨ a = 0 := by
    by_cases hz : a = 0
    · exact Or.inr hz
    · exact Or.inl (even_two.pow_of_ne_zero hz)
  have hb : Even ((10 : ℕ) ^ b) := (show Even (10 : ℕ) by decide).pow_of_ne_zero (by omega)
  rcases ha with ⟨x,hx⟩ | rfl
  · obtain ⟨y,hy⟩ := hb
    omega
  · have hlarge : 10 ≤ (10 : ℕ) ^ b := Nat.le_pow (by omega)
    simp only [pow_zero]
    omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_0 : PLift (blocks 100 97 10 (window 100 0 (fermat 25)) = 646) := ⟨by decide +kernel⟩

private theorem sum25_1 : total 100 97 (fermat 25) 1 = 646 := by
  rw [total, chunk25_0.down]
  rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_1 : PLift (blocks 100 97 10 (window 100 1 (fermat 25)) = 645) := ⟨by decide +kernel⟩

private theorem sum25_2 : total 100 97 (fermat 25) 2 = 1291 := by
  rw [total, sum25_1, chunk25_1.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_2 : PLift (blocks 100 97 10 (window 100 2 (fermat 25)) = 672) := ⟨by decide +kernel⟩

private theorem sum25_3 : total 100 97 (fermat 25) 3 = 1963 := by
  rw [total, sum25_2, chunk25_2.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_3 : PLift (blocks 100 97 10 (window 100 3 (fermat 25)) = 618) := ⟨by decide +kernel⟩

private theorem sum25_4 : total 100 97 (fermat 25) 4 = 2581 := by
  rw [total, sum25_3, chunk25_3.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_4 : PLift (blocks 100 97 10 (window 100 4 (fermat 25)) = 699) := ⟨by decide +kernel⟩

private theorem sum25_5 : total 100 97 (fermat 25) 5 = 3280 := by
  rw [total, sum25_4, chunk25_4.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_5 : PLift (blocks 100 97 10 (window 100 5 (fermat 25)) = 662) := ⟨by decide +kernel⟩

private theorem sum25_6 : total 100 97 (fermat 25) 6 = 3942 := by
  rw [total, sum25_5, chunk25_5.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_6 : PLift (blocks 100 97 10 (window 100 6 (fermat 25)) = 629) := ⟨by decide +kernel⟩

private theorem sum25_7 : total 100 97 (fermat 25) 7 = 4571 := by
  rw [total, sum25_6, chunk25_6.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_7 : PLift (blocks 100 97 10 (window 100 7 (fermat 25)) = 596) := ⟨by decide +kernel⟩

private theorem sum25_8 : total 100 97 (fermat 25) 8 = 5167 := by
  rw [total, sum25_7, chunk25_7.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_8 : PLift (blocks 100 97 10 (window 100 8 (fermat 25)) = 675) := ⟨by decide +kernel⟩

private theorem sum25_9 : total 100 97 (fermat 25) 9 = 5842 := by
  rw [total, sum25_8, chunk25_8.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_9 : PLift (blocks 100 97 10 (window 100 9 (fermat 25)) = 680) := ⟨by decide +kernel⟩

private theorem sum25_10 : total 100 97 (fermat 25) 10 = 6522 := by
  rw [total, sum25_9, chunk25_9.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_10 : PLift (blocks 100 97 10 (window 100 10 (fermat 25)) = 655) := ⟨by decide +kernel⟩

private theorem sum25_11 : total 100 97 (fermat 25) 11 = 7177 := by
  rw [total, sum25_10, chunk25_10.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_11 : PLift (blocks 100 97 10 (window 100 11 (fermat 25)) = 632) := ⟨by decide +kernel⟩

private theorem sum25_12 : total 100 97 (fermat 25) 12 = 7809 := by
  rw [total, sum25_11, chunk25_11.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_12 : PLift (blocks 100 97 10 (window 100 12 (fermat 25)) = 657) := ⟨by decide +kernel⟩

private theorem sum25_13 : total 100 97 (fermat 25) 13 = 8466 := by
  rw [total, sum25_12, chunk25_12.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_13 : PLift (blocks 100 97 10 (window 100 13 (fermat 25)) = 648) := ⟨by decide +kernel⟩

private theorem sum25_14 : total 100 97 (fermat 25) 14 = 9114 := by
  rw [total, sum25_13, chunk25_13.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_14 : PLift (blocks 100 97 10 (window 100 14 (fermat 25)) = 610) := ⟨by decide +kernel⟩

private theorem sum25_15 : total 100 97 (fermat 25) 15 = 9724 := by
  rw [total, sum25_14, chunk25_14.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_15 : PLift (blocks 100 97 10 (window 100 15 (fermat 25)) = 681) := ⟨by decide +kernel⟩

private theorem sum25_16 : total 100 97 (fermat 25) 16 = 10405 := by
  rw [total, sum25_15, chunk25_15.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_16 : PLift (blocks 100 97 10 (window 100 16 (fermat 25)) = 671) := ⟨by decide +kernel⟩

private theorem sum25_17 : total 100 97 (fermat 25) 17 = 11076 := by
  rw [total, sum25_16, chunk25_16.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_17 : PLift (blocks 100 97 10 (window 100 17 (fermat 25)) = 641) := ⟨by decide +kernel⟩

private theorem sum25_18 : total 100 97 (fermat 25) 18 = 11717 := by
  rw [total, sum25_17, chunk25_17.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_18 : PLift (blocks 100 97 10 (window 100 18 (fermat 25)) = 633) := ⟨by decide +kernel⟩

private theorem sum25_19 : total 100 97 (fermat 25) 19 = 12350 := by
  rw [total, sum25_18, chunk25_18.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_19 : PLift (blocks 100 97 10 (window 100 19 (fermat 25)) = 669) := ⟨by decide +kernel⟩

private theorem sum25_20 : total 100 97 (fermat 25) 20 = 13019 := by
  rw [total, sum25_19, chunk25_19.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_20 : PLift (blocks 100 97 10 (window 100 20 (fermat 25)) = 651) := ⟨by decide +kernel⟩

private theorem sum25_21 : total 100 97 (fermat 25) 21 = 13670 := by
  rw [total, sum25_20, chunk25_20.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_21 : PLift (blocks 100 97 10 (window 100 21 (fermat 25)) = 664) := ⟨by decide +kernel⟩

private theorem sum25_22 : total 100 97 (fermat 25) 22 = 14334 := by
  rw [total, sum25_21, chunk25_21.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_22 : PLift (blocks 100 97 10 (window 100 22 (fermat 25)) = 655) := ⟨by decide +kernel⟩

private theorem sum25_23 : total 100 97 (fermat 25) 23 = 14989 := by
  rw [total, sum25_22, chunk25_22.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_23 : PLift (blocks 100 97 10 (window 100 23 (fermat 25)) = 627) := ⟨by decide +kernel⟩

private theorem sum25_24 : total 100 97 (fermat 25) 24 = 15616 := by
  rw [total, sum25_23, chunk25_23.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_24 : PLift (blocks 100 97 10 (window 100 24 (fermat 25)) = 666) := ⟨by decide +kernel⟩

private theorem sum25_25 : total 100 97 (fermat 25) 25 = 16282 := by
  rw [total, sum25_24, chunk25_24.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_25 : PLift (blocks 100 97 10 (window 100 25 (fermat 25)) = 682) := ⟨by decide +kernel⟩

private theorem sum25_26 : total 100 97 (fermat 25) 26 = 16964 := by
  rw [total, sum25_25, chunk25_25.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_26 : PLift (blocks 100 97 10 (window 100 26 (fermat 25)) = 712) := ⟨by decide +kernel⟩

private theorem sum25_27 : total 100 97 (fermat 25) 27 = 17676 := by
  rw [total, sum25_26, chunk25_26.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_27 : PLift (blocks 100 97 10 (window 100 27 (fermat 25)) = 642) := ⟨by decide +kernel⟩

private theorem sum25_28 : total 100 97 (fermat 25) 28 = 18318 := by
  rw [total, sum25_27, chunk25_27.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_28 : PLift (blocks 100 97 10 (window 100 28 (fermat 25)) = 613) := ⟨by decide +kernel⟩

private theorem sum25_29 : total 100 97 (fermat 25) 29 = 18931 := by
  rw [total, sum25_28, chunk25_28.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_29 : PLift (blocks 100 97 10 (window 100 29 (fermat 25)) = 650) := ⟨by decide +kernel⟩

private theorem sum25_30 : total 100 97 (fermat 25) 30 = 19581 := by
  rw [total, sum25_29, chunk25_29.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_30 : PLift (blocks 100 97 10 (window 100 30 (fermat 25)) = 642) := ⟨by decide +kernel⟩

private theorem sum25_31 : total 100 97 (fermat 25) 31 = 20223 := by
  rw [total, sum25_30, chunk25_30.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk25_31 : PLift (blocks 100 97 10 (window 100 31 (fermat 25)) = 634) := ⟨by decide +kernel⟩

private theorem sum25_32 : total 100 97 (fermat 25) 32 = 20857 := by
  rw [total, sum25_31, chunk25_31.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_0 : PLift (blocks 1000 101 10 (window 1000 0 (fermat 26)) = 60) := ⟨by decide +kernel⟩

private theorem sum26_1 : total 1000 101 (fermat 26) 1 = 60 := by
  rw [total, chunk26_0.down]
  rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_1 : PLift (blocks 1000 101 10 (window 1000 1 (fermat 26)) = 51) := ⟨by decide +kernel⟩

private theorem sum26_2 : total 1000 101 (fermat 26) 2 = 111 := by
  rw [total, sum26_1, chunk26_1.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_2 : PLift (blocks 1000 101 10 (window 1000 2 (fermat 26)) = 66) := ⟨by decide +kernel⟩

private theorem sum26_3 : total 1000 101 (fermat 26) 3 = 177 := by
  rw [total, sum26_2, chunk26_2.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_3 : PLift (blocks 1000 101 10 (window 1000 3 (fermat 26)) = 69) := ⟨by decide +kernel⟩

private theorem sum26_4 : total 1000 101 (fermat 26) 4 = 246 := by
  rw [total, sum26_3, chunk26_3.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_4 : PLift (blocks 1000 101 10 (window 1000 4 (fermat 26)) = 67) := ⟨by decide +kernel⟩

private theorem sum26_5 : total 1000 101 (fermat 26) 5 = 313 := by
  rw [total, sum26_4, chunk26_4.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_5 : PLift (blocks 1000 101 10 (window 1000 5 (fermat 26)) = 61) := ⟨by decide +kernel⟩

private theorem sum26_6 : total 1000 101 (fermat 26) 6 = 374 := by
  rw [total, sum26_5, chunk26_5.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_6 : PLift (blocks 1000 101 10 (window 1000 6 (fermat 26)) = 62) := ⟨by decide +kernel⟩

private theorem sum26_7 : total 1000 101 (fermat 26) 7 = 436 := by
  rw [total, sum26_6, chunk26_6.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_7 : PLift (blocks 1000 101 10 (window 1000 7 (fermat 26)) = 82) := ⟨by decide +kernel⟩

private theorem sum26_8 : total 1000 101 (fermat 26) 8 = 518 := by
  rw [total, sum26_7, chunk26_7.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_8 : PLift (blocks 1000 101 10 (window 1000 8 (fermat 26)) = 67) := ⟨by decide +kernel⟩

private theorem sum26_9 : total 1000 101 (fermat 26) 9 = 585 := by
  rw [total, sum26_8, chunk26_8.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_9 : PLift (blocks 1000 101 10 (window 1000 9 (fermat 26)) = 63) := ⟨by decide +kernel⟩

private theorem sum26_10 : total 1000 101 (fermat 26) 10 = 648 := by
  rw [total, sum26_9, chunk26_9.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_10 : PLift (blocks 1000 101 10 (window 1000 10 (fermat 26)) = 72) := ⟨by decide +kernel⟩

private theorem sum26_11 : total 1000 101 (fermat 26) 11 = 720 := by
  rw [total, sum26_10, chunk26_10.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_11 : PLift (blocks 1000 101 10 (window 1000 11 (fermat 26)) = 77) := ⟨by decide +kernel⟩

private theorem sum26_12 : total 1000 101 (fermat 26) 12 = 797 := by
  rw [total, sum26_11, chunk26_11.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_12 : PLift (blocks 1000 101 10 (window 1000 12 (fermat 26)) = 71) := ⟨by decide +kernel⟩

private theorem sum26_13 : total 1000 101 (fermat 26) 13 = 868 := by
  rw [total, sum26_12, chunk26_12.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_13 : PLift (blocks 1000 101 10 (window 1000 13 (fermat 26)) = 66) := ⟨by decide +kernel⟩

private theorem sum26_14 : total 1000 101 (fermat 26) 14 = 934 := by
  rw [total, sum26_13, chunk26_13.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_14 : PLift (blocks 1000 101 10 (window 1000 14 (fermat 26)) = 68) := ⟨by decide +kernel⟩

private theorem sum26_15 : total 1000 101 (fermat 26) 15 = 1002 := by
  rw [total, sum26_14, chunk26_14.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_15 : PLift (blocks 1000 101 10 (window 1000 15 (fermat 26)) = 66) := ⟨by decide +kernel⟩

private theorem sum26_16 : total 1000 101 (fermat 26) 16 = 1068 := by
  rw [total, sum26_15, chunk26_15.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_16 : PLift (blocks 1000 101 10 (window 1000 16 (fermat 26)) = 73) := ⟨by decide +kernel⟩

private theorem sum26_17 : total 1000 101 (fermat 26) 17 = 1141 := by
  rw [total, sum26_16, chunk26_16.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_17 : PLift (blocks 1000 101 10 (window 1000 17 (fermat 26)) = 64) := ⟨by decide +kernel⟩

private theorem sum26_18 : total 1000 101 (fermat 26) 18 = 1205 := by
  rw [total, sum26_17, chunk26_17.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_18 : PLift (blocks 1000 101 10 (window 1000 18 (fermat 26)) = 76) := ⟨by decide +kernel⟩

private theorem sum26_19 : total 1000 101 (fermat 26) 19 = 1281 := by
  rw [total, sum26_18, chunk26_18.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_19 : PLift (blocks 1000 101 10 (window 1000 19 (fermat 26)) = 54) := ⟨by decide +kernel⟩

private theorem sum26_20 : total 1000 101 (fermat 26) 20 = 1335 := by
  rw [total, sum26_19, chunk26_19.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_20 : PLift (blocks 1000 101 10 (window 1000 20 (fermat 26)) = 57) := ⟨by decide +kernel⟩

private theorem sum26_21 : total 1000 101 (fermat 26) 21 = 1392 := by
  rw [total, sum26_20, chunk26_20.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_21 : PLift (blocks 1000 101 10 (window 1000 21 (fermat 26)) = 80) := ⟨by decide +kernel⟩

private theorem sum26_22 : total 1000 101 (fermat 26) 22 = 1472 := by
  rw [total, sum26_21, chunk26_21.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_22 : PLift (blocks 1000 101 10 (window 1000 22 (fermat 26)) = 69) := ⟨by decide +kernel⟩

private theorem sum26_23 : total 1000 101 (fermat 26) 23 = 1541 := by
  rw [total, sum26_22, chunk26_22.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_23 : PLift (blocks 1000 101 10 (window 1000 23 (fermat 26)) = 83) := ⟨by decide +kernel⟩

private theorem sum26_24 : total 1000 101 (fermat 26) 24 = 1624 := by
  rw [total, sum26_23, chunk26_23.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_24 : PLift (blocks 1000 101 10 (window 1000 24 (fermat 26)) = 59) := ⟨by decide +kernel⟩

private theorem sum26_25 : total 1000 101 (fermat 26) 25 = 1683 := by
  rw [total, sum26_24, chunk26_24.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_25 : PLift (blocks 1000 101 10 (window 1000 25 (fermat 26)) = 62) := ⟨by decide +kernel⟩

private theorem sum26_26 : total 1000 101 (fermat 26) 26 = 1745 := by
  rw [total, sum26_25, chunk26_25.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_26 : PLift (blocks 1000 101 10 (window 1000 26 (fermat 26)) = 55) := ⟨by decide +kernel⟩

private theorem sum26_27 : total 1000 101 (fermat 26) 27 = 1800 := by
  rw [total, sum26_26, chunk26_26.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_27 : PLift (blocks 1000 101 10 (window 1000 27 (fermat 26)) = 71) := ⟨by decide +kernel⟩

private theorem sum26_28 : total 1000 101 (fermat 26) 28 = 1871 := by
  rw [total, sum26_27, chunk26_27.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_28 : PLift (blocks 1000 101 10 (window 1000 28 (fermat 26)) = 70) := ⟨by decide +kernel⟩

private theorem sum26_29 : total 1000 101 (fermat 26) 29 = 1941 := by
  rw [total, sum26_28, chunk26_28.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_29 : PLift (blocks 1000 101 10 (window 1000 29 (fermat 26)) = 65) := ⟨by decide +kernel⟩

private theorem sum26_30 : total 1000 101 (fermat 26) 30 = 2006 := by
  rw [total, sum26_29, chunk26_29.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_30 : PLift (blocks 1000 101 10 (window 1000 30 (fermat 26)) = 77) := ⟨by decide +kernel⟩

private theorem sum26_31 : total 1000 101 (fermat 26) 31 = 2083 := by
  rw [total, sum26_30, chunk26_30.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_31 : PLift (blocks 1000 101 10 (window 1000 31 (fermat 26)) = 61) := ⟨by decide +kernel⟩

private theorem sum26_32 : total 1000 101 (fermat 26) 32 = 2144 := by
  rw [total, sum26_31, chunk26_31.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_32 : PLift (blocks 1000 101 10 (window 1000 32 (fermat 26)) = 76) := ⟨by decide +kernel⟩

private theorem sum26_33 : total 1000 101 (fermat 26) 33 = 2220 := by
  rw [total, sum26_32, chunk26_32.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_33 : PLift (blocks 1000 101 10 (window 1000 33 (fermat 26)) = 81) := ⟨by decide +kernel⟩

private theorem sum26_34 : total 1000 101 (fermat 26) 34 = 2301 := by
  rw [total, sum26_33, chunk26_33.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_34 : PLift (blocks 1000 101 10 (window 1000 34 (fermat 26)) = 59) := ⟨by decide +kernel⟩

private theorem sum26_35 : total 1000 101 (fermat 26) 35 = 2360 := by
  rw [total, sum26_34, chunk26_34.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_35 : PLift (blocks 1000 101 10 (window 1000 35 (fermat 26)) = 66) := ⟨by decide +kernel⟩

private theorem sum26_36 : total 1000 101 (fermat 26) 36 = 2426 := by
  rw [total, sum26_35, chunk26_35.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_36 : PLift (blocks 1000 101 10 (window 1000 36 (fermat 26)) = 66) := ⟨by decide +kernel⟩

private theorem sum26_37 : total 1000 101 (fermat 26) 37 = 2492 := by
  rw [total, sum26_36, chunk26_36.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_37 : PLift (blocks 1000 101 10 (window 1000 37 (fermat 26)) = 65) := ⟨by decide +kernel⟩

private theorem sum26_38 : total 1000 101 (fermat 26) 38 = 2557 := by
  rw [total, sum26_37, chunk26_37.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_38 : PLift (blocks 1000 101 10 (window 1000 38 (fermat 26)) = 79) := ⟨by decide +kernel⟩

private theorem sum26_39 : total 1000 101 (fermat 26) 39 = 2636 := by
  rw [total, sum26_38, chunk26_38.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_39 : PLift (blocks 1000 101 10 (window 1000 39 (fermat 26)) = 69) := ⟨by decide +kernel⟩

private theorem sum26_40 : total 1000 101 (fermat 26) 40 = 2705 := by
  rw [total, sum26_39, chunk26_39.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_40 : PLift (blocks 1000 101 10 (window 1000 40 (fermat 26)) = 58) := ⟨by decide +kernel⟩

private theorem sum26_41 : total 1000 101 (fermat 26) 41 = 2763 := by
  rw [total, sum26_40, chunk26_40.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_41 : PLift (blocks 1000 101 10 (window 1000 41 (fermat 26)) = 58) := ⟨by decide +kernel⟩

private theorem sum26_42 : total 1000 101 (fermat 26) 42 = 2821 := by
  rw [total, sum26_41, chunk26_41.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_42 : PLift (blocks 1000 101 10 (window 1000 42 (fermat 26)) = 76) := ⟨by decide +kernel⟩

private theorem sum26_43 : total 1000 101 (fermat 26) 43 = 2897 := by
  rw [total, sum26_42, chunk26_42.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_43 : PLift (blocks 1000 101 10 (window 1000 43 (fermat 26)) = 76) := ⟨by decide +kernel⟩

private theorem sum26_44 : total 1000 101 (fermat 26) 44 = 2973 := by
  rw [total, sum26_43, chunk26_43.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_44 : PLift (blocks 1000 101 10 (window 1000 44 (fermat 26)) = 63) := ⟨by decide +kernel⟩

private theorem sum26_45 : total 1000 101 (fermat 26) 45 = 3036 := by
  rw [total, sum26_44, chunk26_44.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_45 : PLift (blocks 1000 101 10 (window 1000 45 (fermat 26)) = 69) := ⟨by decide +kernel⟩

private theorem sum26_46 : total 1000 101 (fermat 26) 46 = 3105 := by
  rw [total, sum26_45, chunk26_45.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_46 : PLift (blocks 1000 101 10 (window 1000 46 (fermat 26)) = 68) := ⟨by decide +kernel⟩

private theorem sum26_47 : total 1000 101 (fermat 26) 47 = 3173 := by
  rw [total, sum26_46, chunk26_46.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_47 : PLift (blocks 1000 101 10 (window 1000 47 (fermat 26)) = 70) := ⟨by decide +kernel⟩

private theorem sum26_48 : total 1000 101 (fermat 26) 48 = 3243 := by
  rw [total, sum26_47, chunk26_47.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_48 : PLift (blocks 1000 101 10 (window 1000 48 (fermat 26)) = 49) := ⟨by decide +kernel⟩

private theorem sum26_49 : total 1000 101 (fermat 26) 49 = 3292 := by
  rw [total, sum26_48, chunk26_48.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_49 : PLift (blocks 1000 101 10 (window 1000 49 (fermat 26)) = 76) := ⟨by decide +kernel⟩

private theorem sum26_50 : total 1000 101 (fermat 26) 50 = 3368 := by
  rw [total, sum26_49, chunk26_49.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_50 : PLift (blocks 1000 101 10 (window 1000 50 (fermat 26)) = 60) := ⟨by decide +kernel⟩

private theorem sum26_51 : total 1000 101 (fermat 26) 51 = 3428 := by
  rw [total, sum26_50, chunk26_50.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_51 : PLift (blocks 1000 101 10 (window 1000 51 (fermat 26)) = 80) := ⟨by decide +kernel⟩

private theorem sum26_52 : total 1000 101 (fermat 26) 52 = 3508 := by
  rw [total, sum26_51, chunk26_51.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_52 : PLift (blocks 1000 101 10 (window 1000 52 (fermat 26)) = 56) := ⟨by decide +kernel⟩

private theorem sum26_53 : total 1000 101 (fermat 26) 53 = 3564 := by
  rw [total, sum26_52, chunk26_52.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_53 : PLift (blocks 1000 101 10 (window 1000 53 (fermat 26)) = 68) := ⟨by decide +kernel⟩

private theorem sum26_54 : total 1000 101 (fermat 26) 54 = 3632 := by
  rw [total, sum26_53, chunk26_53.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_54 : PLift (blocks 1000 101 10 (window 1000 54 (fermat 26)) = 79) := ⟨by decide +kernel⟩

private theorem sum26_55 : total 1000 101 (fermat 26) 55 = 3711 := by
  rw [total, sum26_54, chunk26_54.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_55 : PLift (blocks 1000 101 10 (window 1000 55 (fermat 26)) = 61) := ⟨by decide +kernel⟩

private theorem sum26_56 : total 1000 101 (fermat 26) 56 = 3772 := by
  rw [total, sum26_55, chunk26_55.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_56 : PLift (blocks 1000 101 10 (window 1000 56 (fermat 26)) = 84) := ⟨by decide +kernel⟩

private theorem sum26_57 : total 1000 101 (fermat 26) 57 = 3856 := by
  rw [total, sum26_56, chunk26_56.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_57 : PLift (blocks 1000 101 10 (window 1000 57 (fermat 26)) = 54) := ⟨by decide +kernel⟩

private theorem sum26_58 : total 1000 101 (fermat 26) 58 = 3910 := by
  rw [total, sum26_57, chunk26_57.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_58 : PLift (blocks 1000 101 10 (window 1000 58 (fermat 26)) = 55) := ⟨by decide +kernel⟩

private theorem sum26_59 : total 1000 101 (fermat 26) 59 = 3965 := by
  rw [total, sum26_58, chunk26_58.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_59 : PLift (blocks 1000 101 10 (window 1000 59 (fermat 26)) = 64) := ⟨by decide +kernel⟩

private theorem sum26_60 : total 1000 101 (fermat 26) 60 = 4029 := by
  rw [total, sum26_59, chunk26_59.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_60 : PLift (blocks 1000 101 10 (window 1000 60 (fermat 26)) = 63) := ⟨by decide +kernel⟩

private theorem sum26_61 : total 1000 101 (fermat 26) 61 = 4092 := by
  rw [total, sum26_60, chunk26_60.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_61 : PLift (blocks 1000 101 10 (window 1000 61 (fermat 26)) = 65) := ⟨by decide +kernel⟩

private theorem sum26_62 : total 1000 101 (fermat 26) 62 = 4157 := by
  rw [total, sum26_61, chunk26_61.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_62 : PLift (blocks 1000 101 10 (window 1000 62 (fermat 26)) = 84) := ⟨by decide +kernel⟩

private theorem sum26_63 : total 1000 101 (fermat 26) 63 = 4241 := by
  rw [total, sum26_62, chunk26_62.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_63 : PLift (blocks 1000 101 10 (window 1000 63 (fermat 26)) = 61) := ⟨by decide +kernel⟩

private theorem sum26_64 : total 1000 101 (fermat 26) 64 = 4302 := by
  rw [total, sum26_63, chunk26_63.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_64 : PLift (blocks 1000 101 10 (window 1000 64 (fermat 26)) = 61) := ⟨by decide +kernel⟩

private theorem sum26_65 : total 1000 101 (fermat 26) 65 = 4363 := by
  rw [total, sum26_64, chunk26_64.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_65 : PLift (blocks 1000 101 10 (window 1000 65 (fermat 26)) = 72) := ⟨by decide +kernel⟩

private theorem sum26_66 : total 1000 101 (fermat 26) 66 = 4435 := by
  rw [total, sum26_65, chunk26_65.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_66 : PLift (blocks 1000 101 10 (window 1000 66 (fermat 26)) = 69) := ⟨by decide +kernel⟩

private theorem sum26_67 : total 1000 101 (fermat 26) 67 = 4504 := by
  rw [total, sum26_66, chunk26_66.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_67 : PLift (blocks 1000 101 10 (window 1000 67 (fermat 26)) = 60) := ⟨by decide +kernel⟩

private theorem sum26_68 : total 1000 101 (fermat 26) 68 = 4564 := by
  rw [total, sum26_67, chunk26_67.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_68 : PLift (blocks 1000 101 10 (window 1000 68 (fermat 26)) = 66) := ⟨by decide +kernel⟩

private theorem sum26_69 : total 1000 101 (fermat 26) 69 = 4630 := by
  rw [total, sum26_68, chunk26_68.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_69 : PLift (blocks 1000 101 10 (window 1000 69 (fermat 26)) = 61) := ⟨by decide +kernel⟩

private theorem sum26_70 : total 1000 101 (fermat 26) 70 = 4691 := by
  rw [total, sum26_69, chunk26_69.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_70 : PLift (blocks 1000 101 10 (window 1000 70 (fermat 26)) = 65) := ⟨by decide +kernel⟩

private theorem sum26_71 : total 1000 101 (fermat 26) 71 = 4756 := by
  rw [total, sum26_70, chunk26_70.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_71 : PLift (blocks 1000 101 10 (window 1000 71 (fermat 26)) = 61) := ⟨by decide +kernel⟩

private theorem sum26_72 : total 1000 101 (fermat 26) 72 = 4817 := by
  rw [total, sum26_71, chunk26_71.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_72 : PLift (blocks 1000 101 10 (window 1000 72 (fermat 26)) = 64) := ⟨by decide +kernel⟩

private theorem sum26_73 : total 1000 101 (fermat 26) 73 = 4881 := by
  rw [total, sum26_72, chunk26_72.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_73 : PLift (blocks 1000 101 10 (window 1000 73 (fermat 26)) = 68) := ⟨by decide +kernel⟩

private theorem sum26_74 : total 1000 101 (fermat 26) 74 = 4949 := by
  rw [total, sum26_73, chunk26_73.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_74 : PLift (blocks 1000 101 10 (window 1000 74 (fermat 26)) = 57) := ⟨by decide +kernel⟩

private theorem sum26_75 : total 1000 101 (fermat 26) 75 = 5006 := by
  rw [total, sum26_74, chunk26_74.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_75 : PLift (blocks 1000 101 10 (window 1000 75 (fermat 26)) = 59) := ⟨by decide +kernel⟩

private theorem sum26_76 : total 1000 101 (fermat 26) 76 = 5065 := by
  rw [total, sum26_75, chunk26_75.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_76 : PLift (blocks 1000 101 10 (window 1000 76 (fermat 26)) = 52) := ⟨by decide +kernel⟩

private theorem sum26_77 : total 1000 101 (fermat 26) 77 = 5117 := by
  rw [total, sum26_76, chunk26_76.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_77 : PLift (blocks 1000 101 10 (window 1000 77 (fermat 26)) = 60) := ⟨by decide +kernel⟩

private theorem sum26_78 : total 1000 101 (fermat 26) 78 = 5177 := by
  rw [total, sum26_77, chunk26_77.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_78 : PLift (blocks 1000 101 10 (window 1000 78 (fermat 26)) = 56) := ⟨by decide +kernel⟩

private theorem sum26_79 : total 1000 101 (fermat 26) 79 = 5233 := by
  rw [total, sum26_78, chunk26_78.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_79 : PLift (blocks 1000 101 10 (window 1000 79 (fermat 26)) = 63) := ⟨by decide +kernel⟩

private theorem sum26_80 : total 1000 101 (fermat 26) 80 = 5296 := by
  rw [total, sum26_79, chunk26_79.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_80 : PLift (blocks 1000 101 10 (window 1000 80 (fermat 26)) = 68) := ⟨by decide +kernel⟩

private theorem sum26_81 : total 1000 101 (fermat 26) 81 = 5364 := by
  rw [total, sum26_80, chunk26_80.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_81 : PLift (blocks 1000 101 10 (window 1000 81 (fermat 26)) = 52) := ⟨by decide +kernel⟩

private theorem sum26_82 : total 1000 101 (fermat 26) 82 = 5416 := by
  rw [total, sum26_81, chunk26_81.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_82 : PLift (blocks 1000 101 10 (window 1000 82 (fermat 26)) = 73) := ⟨by decide +kernel⟩

private theorem sum26_83 : total 1000 101 (fermat 26) 83 = 5489 := by
  rw [total, sum26_82, chunk26_82.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_83 : PLift (blocks 1000 101 10 (window 1000 83 (fermat 26)) = 68) := ⟨by decide +kernel⟩

private theorem sum26_84 : total 1000 101 (fermat 26) 84 = 5557 := by
  rw [total, sum26_83, chunk26_83.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_84 : PLift (blocks 1000 101 10 (window 1000 84 (fermat 26)) = 72) := ⟨by decide +kernel⟩

private theorem sum26_85 : total 1000 101 (fermat 26) 85 = 5629 := by
  rw [total, sum26_84, chunk26_84.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_85 : PLift (blocks 1000 101 10 (window 1000 85 (fermat 26)) = 57) := ⟨by decide +kernel⟩

private theorem sum26_86 : total 1000 101 (fermat 26) 86 = 5686 := by
  rw [total, sum26_85, chunk26_85.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_86 : PLift (blocks 1000 101 10 (window 1000 86 (fermat 26)) = 73) := ⟨by decide +kernel⟩

private theorem sum26_87 : total 1000 101 (fermat 26) 87 = 5759 := by
  rw [total, sum26_86, chunk26_86.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_87 : PLift (blocks 1000 101 10 (window 1000 87 (fermat 26)) = 53) := ⟨by decide +kernel⟩

private theorem sum26_88 : total 1000 101 (fermat 26) 88 = 5812 := by
  rw [total, sum26_87, chunk26_87.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_88 : PLift (blocks 1000 101 10 (window 1000 88 (fermat 26)) = 58) := ⟨by decide +kernel⟩

private theorem sum26_89 : total 1000 101 (fermat 26) 89 = 5870 := by
  rw [total, sum26_88, chunk26_88.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_89 : PLift (blocks 1000 101 10 (window 1000 89 (fermat 26)) = 63) := ⟨by decide +kernel⟩

private theorem sum26_90 : total 1000 101 (fermat 26) 90 = 5933 := by
  rw [total, sum26_89, chunk26_89.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_90 : PLift (blocks 1000 101 10 (window 1000 90 (fermat 26)) = 68) := ⟨by decide +kernel⟩

private theorem sum26_91 : total 1000 101 (fermat 26) 91 = 6001 := by
  rw [total, sum26_90, chunk26_90.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_91 : PLift (blocks 1000 101 10 (window 1000 91 (fermat 26)) = 62) := ⟨by decide +kernel⟩

private theorem sum26_92 : total 1000 101 (fermat 26) 92 = 6063 := by
  rw [total, sum26_91, chunk26_91.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_92 : PLift (blocks 1000 101 10 (window 1000 92 (fermat 26)) = 66) := ⟨by decide +kernel⟩

private theorem sum26_93 : total 1000 101 (fermat 26) 93 = 6129 := by
  rw [total, sum26_92, chunk26_92.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_93 : PLift (blocks 1000 101 10 (window 1000 93 (fermat 26)) = 70) := ⟨by decide +kernel⟩

private theorem sum26_94 : total 1000 101 (fermat 26) 94 = 6199 := by
  rw [total, sum26_93, chunk26_93.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_94 : PLift (blocks 1000 101 10 (window 1000 94 (fermat 26)) = 61) := ⟨by decide +kernel⟩

private theorem sum26_95 : total 1000 101 (fermat 26) 95 = 6260 := by
  rw [total, sum26_94, chunk26_94.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_95 : PLift (blocks 1000 101 10 (window 1000 95 (fermat 26)) = 64) := ⟨by decide +kernel⟩

private theorem sum26_96 : total 1000 101 (fermat 26) 96 = 6324 := by
  rw [total, sum26_95, chunk26_95.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_96 : PLift (blocks 1000 101 10 (window 1000 96 (fermat 26)) = 69) := ⟨by decide +kernel⟩

private theorem sum26_97 : total 1000 101 (fermat 26) 97 = 6393 := by
  rw [total, sum26_96, chunk26_96.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_97 : PLift (blocks 1000 101 10 (window 1000 97 (fermat 26)) = 57) := ⟨by decide +kernel⟩

private theorem sum26_98 : total 1000 101 (fermat 26) 98 = 6450 := by
  rw [total, sum26_97, chunk26_97.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_98 : PLift (blocks 1000 101 10 (window 1000 98 (fermat 26)) = 59) := ⟨by decide +kernel⟩

private theorem sum26_99 : total 1000 101 (fermat 26) 99 = 6509 := by
  rw [total, sum26_98, chunk26_98.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_99 : PLift (blocks 1000 101 10 (window 1000 99 (fermat 26)) = 77) := ⟨by decide +kernel⟩

private theorem sum26_100 : total 1000 101 (fermat 26) 100 = 6586 := by
  rw [total, sum26_99, chunk26_99.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_100 : PLift (blocks 1000 101 10 (window 1000 100 (fermat 26)) = 66) := ⟨by decide +kernel⟩

private theorem sum26_101 : total 1000 101 (fermat 26) 101 = 6652 := by
  rw [total, sum26_100, chunk26_100.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_101 : PLift (blocks 1000 101 10 (window 1000 101 (fermat 26)) = 53) := ⟨by decide +kernel⟩

private theorem sum26_102 : total 1000 101 (fermat 26) 102 = 6705 := by
  rw [total, sum26_101, chunk26_101.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_102 : PLift (blocks 1000 101 10 (window 1000 102 (fermat 26)) = 71) := ⟨by decide +kernel⟩

private theorem sum26_103 : total 1000 101 (fermat 26) 103 = 6776 := by
  rw [total, sum26_102, chunk26_102.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_103 : PLift (blocks 1000 101 10 (window 1000 103 (fermat 26)) = 50) := ⟨by decide +kernel⟩

private theorem sum26_104 : total 1000 101 (fermat 26) 104 = 6826 := by
  rw [total, sum26_103, chunk26_103.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_104 : PLift (blocks 1000 101 10 (window 1000 104 (fermat 26)) = 69) := ⟨by decide +kernel⟩

private theorem sum26_105 : total 1000 101 (fermat 26) 105 = 6895 := by
  rw [total, sum26_104, chunk26_104.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_105 : PLift (blocks 1000 101 10 (window 1000 105 (fermat 26)) = 62) := ⟨by decide +kernel⟩

private theorem sum26_106 : total 1000 101 (fermat 26) 106 = 6957 := by
  rw [total, sum26_105, chunk26_105.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_106 : PLift (blocks 1000 101 10 (window 1000 106 (fermat 26)) = 73) := ⟨by decide +kernel⟩

private theorem sum26_107 : total 1000 101 (fermat 26) 107 = 7030 := by
  rw [total, sum26_106, chunk26_106.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_107 : PLift (blocks 1000 101 10 (window 1000 107 (fermat 26)) = 71) := ⟨by decide +kernel⟩

private theorem sum26_108 : total 1000 101 (fermat 26) 108 = 7101 := by
  rw [total, sum26_107, chunk26_107.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_108 : PLift (blocks 1000 101 10 (window 1000 108 (fermat 26)) = 68) := ⟨by decide +kernel⟩

private theorem sum26_109 : total 1000 101 (fermat 26) 109 = 7169 := by
  rw [total, sum26_108, chunk26_108.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_109 : PLift (blocks 1000 101 10 (window 1000 109 (fermat 26)) = 58) := ⟨by decide +kernel⟩

private theorem sum26_110 : total 1000 101 (fermat 26) 110 = 7227 := by
  rw [total, sum26_109, chunk26_109.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_110 : PLift (blocks 1000 101 10 (window 1000 110 (fermat 26)) = 68) := ⟨by decide +kernel⟩

private theorem sum26_111 : total 1000 101 (fermat 26) 111 = 7295 := by
  rw [total, sum26_110, chunk26_110.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_111 : PLift (blocks 1000 101 10 (window 1000 111 (fermat 26)) = 53) := ⟨by decide +kernel⟩

private theorem sum26_112 : total 1000 101 (fermat 26) 112 = 7348 := by
  rw [total, sum26_111, chunk26_111.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_112 : PLift (blocks 1000 101 10 (window 1000 112 (fermat 26)) = 68) := ⟨by decide +kernel⟩

private theorem sum26_113 : total 1000 101 (fermat 26) 113 = 7416 := by
  rw [total, sum26_112, chunk26_112.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_113 : PLift (blocks 1000 101 10 (window 1000 113 (fermat 26)) = 51) := ⟨by decide +kernel⟩

private theorem sum26_114 : total 1000 101 (fermat 26) 114 = 7467 := by
  rw [total, sum26_113, chunk26_113.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_114 : PLift (blocks 1000 101 10 (window 1000 114 (fermat 26)) = 71) := ⟨by decide +kernel⟩

private theorem sum26_115 : total 1000 101 (fermat 26) 115 = 7538 := by
  rw [total, sum26_114, chunk26_114.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_115 : PLift (blocks 1000 101 10 (window 1000 115 (fermat 26)) = 62) := ⟨by decide +kernel⟩

private theorem sum26_116 : total 1000 101 (fermat 26) 116 = 7600 := by
  rw [total, sum26_115, chunk26_115.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_116 : PLift (blocks 1000 101 10 (window 1000 116 (fermat 26)) = 57) := ⟨by decide +kernel⟩

private theorem sum26_117 : total 1000 101 (fermat 26) 117 = 7657 := by
  rw [total, sum26_116, chunk26_116.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_117 : PLift (blocks 1000 101 10 (window 1000 117 (fermat 26)) = 70) := ⟨by decide +kernel⟩

private theorem sum26_118 : total 1000 101 (fermat 26) 118 = 7727 := by
  rw [total, sum26_117, chunk26_117.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_118 : PLift (blocks 1000 101 10 (window 1000 118 (fermat 26)) = 69) := ⟨by decide +kernel⟩

private theorem sum26_119 : total 1000 101 (fermat 26) 119 = 7796 := by
  rw [total, sum26_118, chunk26_118.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_119 : PLift (blocks 1000 101 10 (window 1000 119 (fermat 26)) = 79) := ⟨by decide +kernel⟩

private theorem sum26_120 : total 1000 101 (fermat 26) 120 = 7875 := by
  rw [total, sum26_119, chunk26_119.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_120 : PLift (blocks 1000 101 10 (window 1000 120 (fermat 26)) = 67) := ⟨by decide +kernel⟩

private theorem sum26_121 : total 1000 101 (fermat 26) 121 = 7942 := by
  rw [total, sum26_120, chunk26_120.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_121 : PLift (blocks 1000 101 10 (window 1000 121 (fermat 26)) = 71) := ⟨by decide +kernel⟩

private theorem sum26_122 : total 1000 101 (fermat 26) 122 = 8013 := by
  rw [total, sum26_121, chunk26_121.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_122 : PLift (blocks 1000 101 10 (window 1000 122 (fermat 26)) = 72) := ⟨by decide +kernel⟩

private theorem sum26_123 : total 1000 101 (fermat 26) 123 = 8085 := by
  rw [total, sum26_122, chunk26_122.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_123 : PLift (blocks 1000 101 10 (window 1000 123 (fermat 26)) = 80) := ⟨by decide +kernel⟩

private theorem sum26_124 : total 1000 101 (fermat 26) 124 = 8165 := by
  rw [total, sum26_123, chunk26_123.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_124 : PLift (blocks 1000 101 10 (window 1000 124 (fermat 26)) = 61) := ⟨by decide +kernel⟩

private theorem sum26_125 : total 1000 101 (fermat 26) 125 = 8226 := by
  rw [total, sum26_124, chunk26_124.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_125 : PLift (blocks 1000 101 10 (window 1000 125 (fermat 26)) = 53) := ⟨by decide +kernel⟩

private theorem sum26_126 : total 1000 101 (fermat 26) 126 = 8279 := by
  rw [total, sum26_125, chunk26_125.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_126 : PLift (blocks 1000 101 10 (window 1000 126 (fermat 26)) = 76) := ⟨by decide +kernel⟩

private theorem sum26_127 : total 1000 101 (fermat 26) 127 = 8355 := by
  rw [total, sum26_126, chunk26_126.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_127 : PLift (blocks 1000 101 10 (window 1000 127 (fermat 26)) = 59) := ⟨by decide +kernel⟩

private theorem sum26_128 : total 1000 101 (fermat 26) 128 = 8414 := by
  rw [total, sum26_127, chunk26_127.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_128 : PLift (blocks 1000 101 10 (window 1000 128 (fermat 26)) = 59) := ⟨by decide +kernel⟩

private theorem sum26_129 : total 1000 101 (fermat 26) 129 = 8473 := by
  rw [total, sum26_128, chunk26_128.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_129 : PLift (blocks 1000 101 10 (window 1000 129 (fermat 26)) = 67) := ⟨by decide +kernel⟩

private theorem sum26_130 : total 1000 101 (fermat 26) 130 = 8540 := by
  rw [total, sum26_129, chunk26_129.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_130 : PLift (blocks 1000 101 10 (window 1000 130 (fermat 26)) = 71) := ⟨by decide +kernel⟩

private theorem sum26_131 : total 1000 101 (fermat 26) 131 = 8611 := by
  rw [total, sum26_130, chunk26_130.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_131 : PLift (blocks 1000 101 10 (window 1000 131 (fermat 26)) = 73) := ⟨by decide +kernel⟩

private theorem sum26_132 : total 1000 101 (fermat 26) 132 = 8684 := by
  rw [total, sum26_131, chunk26_131.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_132 : PLift (blocks 1000 101 10 (window 1000 132 (fermat 26)) = 67) := ⟨by decide +kernel⟩

private theorem sum26_133 : total 1000 101 (fermat 26) 133 = 8751 := by
  rw [total, sum26_132, chunk26_132.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_133 : PLift (blocks 1000 101 10 (window 1000 133 (fermat 26)) = 73) := ⟨by decide +kernel⟩

private theorem sum26_134 : total 1000 101 (fermat 26) 134 = 8824 := by
  rw [total, sum26_133, chunk26_133.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_134 : PLift (blocks 1000 101 10 (window 1000 134 (fermat 26)) = 58) := ⟨by decide +kernel⟩

private theorem sum26_135 : total 1000 101 (fermat 26) 135 = 8882 := by
  rw [total, sum26_134, chunk26_134.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_135 : PLift (blocks 1000 101 10 (window 1000 135 (fermat 26)) = 75) := ⟨by decide +kernel⟩

private theorem sum26_136 : total 1000 101 (fermat 26) 136 = 8957 := by
  rw [total, sum26_135, chunk26_135.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_136 : PLift (blocks 1000 101 10 (window 1000 136 (fermat 26)) = 60) := ⟨by decide +kernel⟩

private theorem sum26_137 : total 1000 101 (fermat 26) 137 = 9017 := by
  rw [total, sum26_136, chunk26_136.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_137 : PLift (blocks 1000 101 10 (window 1000 137 (fermat 26)) = 56) := ⟨by decide +kernel⟩

private theorem sum26_138 : total 1000 101 (fermat 26) 138 = 9073 := by
  rw [total, sum26_137, chunk26_137.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_138 : PLift (blocks 1000 101 10 (window 1000 138 (fermat 26)) = 65) := ⟨by decide +kernel⟩

private theorem sum26_139 : total 1000 101 (fermat 26) 139 = 9138 := by
  rw [total, sum26_138, chunk26_138.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_139 : PLift (blocks 1000 101 10 (window 1000 139 (fermat 26)) = 66) := ⟨by decide +kernel⟩

private theorem sum26_140 : total 1000 101 (fermat 26) 140 = 9204 := by
  rw [total, sum26_139, chunk26_139.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_140 : PLift (blocks 1000 101 10 (window 1000 140 (fermat 26)) = 62) := ⟨by decide +kernel⟩

private theorem sum26_141 : total 1000 101 (fermat 26) 141 = 9266 := by
  rw [total, sum26_140, chunk26_140.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_141 : PLift (blocks 1000 101 10 (window 1000 141 (fermat 26)) = 79) := ⟨by decide +kernel⟩

private theorem sum26_142 : total 1000 101 (fermat 26) 142 = 9345 := by
  rw [total, sum26_141, chunk26_141.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_142 : PLift (blocks 1000 101 10 (window 1000 142 (fermat 26)) = 56) := ⟨by decide +kernel⟩

private theorem sum26_143 : total 1000 101 (fermat 26) 143 = 9401 := by
  rw [total, sum26_142, chunk26_142.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_143 : PLift (blocks 1000 101 10 (window 1000 143 (fermat 26)) = 86) := ⟨by decide +kernel⟩

private theorem sum26_144 : total 1000 101 (fermat 26) 144 = 9487 := by
  rw [total, sum26_143, chunk26_143.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_144 : PLift (blocks 1000 101 10 (window 1000 144 (fermat 26)) = 60) := ⟨by decide +kernel⟩

private theorem sum26_145 : total 1000 101 (fermat 26) 145 = 9547 := by
  rw [total, sum26_144, chunk26_144.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_145 : PLift (blocks 1000 101 10 (window 1000 145 (fermat 26)) = 81) := ⟨by decide +kernel⟩

private theorem sum26_146 : total 1000 101 (fermat 26) 146 = 9628 := by
  rw [total, sum26_145, chunk26_145.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_146 : PLift (blocks 1000 101 10 (window 1000 146 (fermat 26)) = 75) := ⟨by decide +kernel⟩

private theorem sum26_147 : total 1000 101 (fermat 26) 147 = 9703 := by
  rw [total, sum26_146, chunk26_146.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_147 : PLift (blocks 1000 101 10 (window 1000 147 (fermat 26)) = 52) := ⟨by decide +kernel⟩

private theorem sum26_148 : total 1000 101 (fermat 26) 148 = 9755 := by
  rw [total, sum26_147, chunk26_147.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_148 : PLift (blocks 1000 101 10 (window 1000 148 (fermat 26)) = 62) := ⟨by decide +kernel⟩

private theorem sum26_149 : total 1000 101 (fermat 26) 149 = 9817 := by
  rw [total, sum26_148, chunk26_148.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_149 : PLift (blocks 1000 101 10 (window 1000 149 (fermat 26)) = 51) := ⟨by decide +kernel⟩

private theorem sum26_150 : total 1000 101 (fermat 26) 150 = 9868 := by
  rw [total, sum26_149, chunk26_149.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_150 : PLift (blocks 1000 101 10 (window 1000 150 (fermat 26)) = 58) := ⟨by decide +kernel⟩

private theorem sum26_151 : total 1000 101 (fermat 26) 151 = 9926 := by
  rw [total, sum26_150, chunk26_150.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_151 : PLift (blocks 1000 101 10 (window 1000 151 (fermat 26)) = 83) := ⟨by decide +kernel⟩

private theorem sum26_152 : total 1000 101 (fermat 26) 152 = 10009 := by
  rw [total, sum26_151, chunk26_151.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_152 : PLift (blocks 1000 101 10 (window 1000 152 (fermat 26)) = 61) := ⟨by decide +kernel⟩

private theorem sum26_153 : total 1000 101 (fermat 26) 153 = 10070 := by
  rw [total, sum26_152, chunk26_152.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_153 : PLift (blocks 1000 101 10 (window 1000 153 (fermat 26)) = 62) := ⟨by decide +kernel⟩

private theorem sum26_154 : total 1000 101 (fermat 26) 154 = 10132 := by
  rw [total, sum26_153, chunk26_153.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_154 : PLift (blocks 1000 101 10 (window 1000 154 (fermat 26)) = 66) := ⟨by decide +kernel⟩

private theorem sum26_155 : total 1000 101 (fermat 26) 155 = 10198 := by
  rw [total, sum26_154, chunk26_154.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_155 : PLift (blocks 1000 101 10 (window 1000 155 (fermat 26)) = 74) := ⟨by decide +kernel⟩

private theorem sum26_156 : total 1000 101 (fermat 26) 156 = 10272 := by
  rw [total, sum26_155, chunk26_155.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_156 : PLift (blocks 1000 101 10 (window 1000 156 (fermat 26)) = 66) := ⟨by decide +kernel⟩

private theorem sum26_157 : total 1000 101 (fermat 26) 157 = 10338 := by
  rw [total, sum26_156, chunk26_156.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_157 : PLift (blocks 1000 101 10 (window 1000 157 (fermat 26)) = 55) := ⟨by decide +kernel⟩

private theorem sum26_158 : total 1000 101 (fermat 26) 158 = 10393 := by
  rw [total, sum26_157, chunk26_157.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_158 : PLift (blocks 1000 101 10 (window 1000 158 (fermat 26)) = 68) := ⟨by decide +kernel⟩

private theorem sum26_159 : total 1000 101 (fermat 26) 159 = 10461 := by
  rw [total, sum26_158, chunk26_158.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_159 : PLift (blocks 1000 101 10 (window 1000 159 (fermat 26)) = 80) := ⟨by decide +kernel⟩

private theorem sum26_160 : total 1000 101 (fermat 26) 160 = 10541 := by
  rw [total, sum26_159, chunk26_159.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_160 : PLift (blocks 1000 101 10 (window 1000 160 (fermat 26)) = 58) := ⟨by decide +kernel⟩

private theorem sum26_161 : total 1000 101 (fermat 26) 161 = 10599 := by
  rw [total, sum26_160, chunk26_160.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_161 : PLift (blocks 1000 101 10 (window 1000 161 (fermat 26)) = 64) := ⟨by decide +kernel⟩

private theorem sum26_162 : total 1000 101 (fermat 26) 162 = 10663 := by
  rw [total, sum26_161, chunk26_161.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_162 : PLift (blocks 1000 101 10 (window 1000 162 (fermat 26)) = 68) := ⟨by decide +kernel⟩

private theorem sum26_163 : total 1000 101 (fermat 26) 163 = 10731 := by
  rw [total, sum26_162, chunk26_162.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_163 : PLift (blocks 1000 101 10 (window 1000 163 (fermat 26)) = 60) := ⟨by decide +kernel⟩

private theorem sum26_164 : total 1000 101 (fermat 26) 164 = 10791 := by
  rw [total, sum26_163, chunk26_163.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_164 : PLift (blocks 1000 101 10 (window 1000 164 (fermat 26)) = 48) := ⟨by decide +kernel⟩

private theorem sum26_165 : total 1000 101 (fermat 26) 165 = 10839 := by
  rw [total, sum26_164, chunk26_164.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_165 : PLift (blocks 1000 101 10 (window 1000 165 (fermat 26)) = 66) := ⟨by decide +kernel⟩

private theorem sum26_166 : total 1000 101 (fermat 26) 166 = 10905 := by
  rw [total, sum26_165, chunk26_165.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_166 : PLift (blocks 1000 101 10 (window 1000 166 (fermat 26)) = 69) := ⟨by decide +kernel⟩

private theorem sum26_167 : total 1000 101 (fermat 26) 167 = 10974 := by
  rw [total, sum26_166, chunk26_166.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_167 : PLift (blocks 1000 101 10 (window 1000 167 (fermat 26)) = 61) := ⟨by decide +kernel⟩

private theorem sum26_168 : total 1000 101 (fermat 26) 168 = 11035 := by
  rw [total, sum26_167, chunk26_167.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_168 : PLift (blocks 1000 101 10 (window 1000 168 (fermat 26)) = 67) := ⟨by decide +kernel⟩

private theorem sum26_169 : total 1000 101 (fermat 26) 169 = 11102 := by
  rw [total, sum26_168, chunk26_168.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_169 : PLift (blocks 1000 101 10 (window 1000 169 (fermat 26)) = 54) := ⟨by decide +kernel⟩

private theorem sum26_170 : total 1000 101 (fermat 26) 170 = 11156 := by
  rw [total, sum26_169, chunk26_169.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_170 : PLift (blocks 1000 101 10 (window 1000 170 (fermat 26)) = 62) := ⟨by decide +kernel⟩

private theorem sum26_171 : total 1000 101 (fermat 26) 171 = 11218 := by
  rw [total, sum26_170, chunk26_170.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_171 : PLift (blocks 1000 101 10 (window 1000 171 (fermat 26)) = 63) := ⟨by decide +kernel⟩

private theorem sum26_172 : total 1000 101 (fermat 26) 172 = 11281 := by
  rw [total, sum26_171, chunk26_171.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_172 : PLift (blocks 1000 101 10 (window 1000 172 (fermat 26)) = 73) := ⟨by decide +kernel⟩

private theorem sum26_173 : total 1000 101 (fermat 26) 173 = 11354 := by
  rw [total, sum26_172, chunk26_172.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_173 : PLift (blocks 1000 101 10 (window 1000 173 (fermat 26)) = 71) := ⟨by decide +kernel⟩

private theorem sum26_174 : total 1000 101 (fermat 26) 174 = 11425 := by
  rw [total, sum26_173, chunk26_173.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_174 : PLift (blocks 1000 101 10 (window 1000 174 (fermat 26)) = 69) := ⟨by decide +kernel⟩

private theorem sum26_175 : total 1000 101 (fermat 26) 175 = 11494 := by
  rw [total, sum26_174, chunk26_174.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_175 : PLift (blocks 1000 101 10 (window 1000 175 (fermat 26)) = 67) := ⟨by decide +kernel⟩

private theorem sum26_176 : total 1000 101 (fermat 26) 176 = 11561 := by
  rw [total, sum26_175, chunk26_175.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_176 : PLift (blocks 1000 101 10 (window 1000 176 (fermat 26)) = 71) := ⟨by decide +kernel⟩

private theorem sum26_177 : total 1000 101 (fermat 26) 177 = 11632 := by
  rw [total, sum26_176, chunk26_176.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_177 : PLift (blocks 1000 101 10 (window 1000 177 (fermat 26)) = 75) := ⟨by decide +kernel⟩

private theorem sum26_178 : total 1000 101 (fermat 26) 178 = 11707 := by
  rw [total, sum26_177, chunk26_177.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_178 : PLift (blocks 1000 101 10 (window 1000 178 (fermat 26)) = 75) := ⟨by decide +kernel⟩

private theorem sum26_179 : total 1000 101 (fermat 26) 179 = 11782 := by
  rw [total, sum26_178, chunk26_178.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_179 : PLift (blocks 1000 101 10 (window 1000 179 (fermat 26)) = 68) := ⟨by decide +kernel⟩

private theorem sum26_180 : total 1000 101 (fermat 26) 180 = 11850 := by
  rw [total, sum26_179, chunk26_179.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_180 : PLift (blocks 1000 101 10 (window 1000 180 (fermat 26)) = 73) := ⟨by decide +kernel⟩

private theorem sum26_181 : total 1000 101 (fermat 26) 181 = 11923 := by
  rw [total, sum26_180, chunk26_180.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_181 : PLift (blocks 1000 101 10 (window 1000 181 (fermat 26)) = 63) := ⟨by decide +kernel⟩

private theorem sum26_182 : total 1000 101 (fermat 26) 182 = 11986 := by
  rw [total, sum26_181, chunk26_181.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_182 : PLift (blocks 1000 101 10 (window 1000 182 (fermat 26)) = 66) := ⟨by decide +kernel⟩

private theorem sum26_183 : total 1000 101 (fermat 26) 183 = 12052 := by
  rw [total, sum26_182, chunk26_182.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_183 : PLift (blocks 1000 101 10 (window 1000 183 (fermat 26)) = 70) := ⟨by decide +kernel⟩

private theorem sum26_184 : total 1000 101 (fermat 26) 184 = 12122 := by
  rw [total, sum26_183, chunk26_183.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_184 : PLift (blocks 1000 101 10 (window 1000 184 (fermat 26)) = 59) := ⟨by decide +kernel⟩

private theorem sum26_185 : total 1000 101 (fermat 26) 185 = 12181 := by
  rw [total, sum26_184, chunk26_184.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_185 : PLift (blocks 1000 101 10 (window 1000 185 (fermat 26)) = 57) := ⟨by decide +kernel⟩

private theorem sum26_186 : total 1000 101 (fermat 26) 186 = 12238 := by
  rw [total, sum26_185, chunk26_185.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_186 : PLift (blocks 1000 101 10 (window 1000 186 (fermat 26)) = 57) := ⟨by decide +kernel⟩

private theorem sum26_187 : total 1000 101 (fermat 26) 187 = 12295 := by
  rw [total, sum26_186, chunk26_186.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_187 : PLift (blocks 1000 101 10 (window 1000 187 (fermat 26)) = 73) := ⟨by decide +kernel⟩

private theorem sum26_188 : total 1000 101 (fermat 26) 188 = 12368 := by
  rw [total, sum26_187, chunk26_187.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_188 : PLift (blocks 1000 101 10 (window 1000 188 (fermat 26)) = 62) := ⟨by decide +kernel⟩

private theorem sum26_189 : total 1000 101 (fermat 26) 189 = 12430 := by
  rw [total, sum26_188, chunk26_188.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_189 : PLift (blocks 1000 101 10 (window 1000 189 (fermat 26)) = 66) := ⟨by decide +kernel⟩

private theorem sum26_190 : total 1000 101 (fermat 26) 190 = 12496 := by
  rw [total, sum26_189, chunk26_189.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_190 : PLift (blocks 1000 101 10 (window 1000 190 (fermat 26)) = 69) := ⟨by decide +kernel⟩

private theorem sum26_191 : total 1000 101 (fermat 26) 191 = 12565 := by
  rw [total, sum26_190, chunk26_190.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_191 : PLift (blocks 1000 101 10 (window 1000 191 (fermat 26)) = 77) := ⟨by decide +kernel⟩

private theorem sum26_192 : total 1000 101 (fermat 26) 192 = 12642 := by
  rw [total, sum26_191, chunk26_191.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_192 : PLift (blocks 1000 101 10 (window 1000 192 (fermat 26)) = 68) := ⟨by decide +kernel⟩

private theorem sum26_193 : total 1000 101 (fermat 26) 193 = 12710 := by
  rw [total, sum26_192, chunk26_192.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_193 : PLift (blocks 1000 101 10 (window 1000 193 (fermat 26)) = 79) := ⟨by decide +kernel⟩

private theorem sum26_194 : total 1000 101 (fermat 26) 194 = 12789 := by
  rw [total, sum26_193, chunk26_193.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_194 : PLift (blocks 1000 101 10 (window 1000 194 (fermat 26)) = 67) := ⟨by decide +kernel⟩

private theorem sum26_195 : total 1000 101 (fermat 26) 195 = 12856 := by
  rw [total, sum26_194, chunk26_194.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_195 : PLift (blocks 1000 101 10 (window 1000 195 (fermat 26)) = 53) := ⟨by decide +kernel⟩

private theorem sum26_196 : total 1000 101 (fermat 26) 196 = 12909 := by
  rw [total, sum26_195, chunk26_195.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_196 : PLift (blocks 1000 101 10 (window 1000 196 (fermat 26)) = 77) := ⟨by decide +kernel⟩

private theorem sum26_197 : total 1000 101 (fermat 26) 197 = 12986 := by
  rw [total, sum26_196, chunk26_196.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_197 : PLift (blocks 1000 101 10 (window 1000 197 (fermat 26)) = 64) := ⟨by decide +kernel⟩

private theorem sum26_198 : total 1000 101 (fermat 26) 198 = 13050 := by
  rw [total, sum26_197, chunk26_197.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_198 : PLift (blocks 1000 101 10 (window 1000 198 (fermat 26)) = 63) := ⟨by decide +kernel⟩

private theorem sum26_199 : total 1000 101 (fermat 26) 199 = 13113 := by
  rw [total, sum26_198, chunk26_198.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_199 : PLift (blocks 1000 101 10 (window 1000 199 (fermat 26)) = 82) := ⟨by decide +kernel⟩

private theorem sum26_200 : total 1000 101 (fermat 26) 200 = 13195 := by
  rw [total, sum26_199, chunk26_199.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_200 : PLift (blocks 1000 101 10 (window 1000 200 (fermat 26)) = 66) := ⟨by decide +kernel⟩

private theorem sum26_201 : total 1000 101 (fermat 26) 201 = 13261 := by
  rw [total, sum26_200, chunk26_200.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_201 : PLift (blocks 1000 101 10 (window 1000 201 (fermat 26)) = 71) := ⟨by decide +kernel⟩

private theorem sum26_202 : total 1000 101 (fermat 26) 202 = 13332 := by
  rw [total, sum26_201, chunk26_201.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_202 : PLift (blocks 1000 101 10 (window 1000 202 (fermat 26)) = 76) := ⟨by decide +kernel⟩

private theorem sum26_203 : total 1000 101 (fermat 26) 203 = 13408 := by
  rw [total, sum26_202, chunk26_202.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_203 : PLift (blocks 1000 101 10 (window 1000 203 (fermat 26)) = 70) := ⟨by decide +kernel⟩

private theorem sum26_204 : total 1000 101 (fermat 26) 204 = 13478 := by
  rw [total, sum26_203, chunk26_203.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_204 : PLift (blocks 1000 101 10 (window 1000 204 (fermat 26)) = 73) := ⟨by decide +kernel⟩

private theorem sum26_205 : total 1000 101 (fermat 26) 205 = 13551 := by
  rw [total, sum26_204, chunk26_204.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_205 : PLift (blocks 1000 101 10 (window 1000 205 (fermat 26)) = 65) := ⟨by decide +kernel⟩

private theorem sum26_206 : total 1000 101 (fermat 26) 206 = 13616 := by
  rw [total, sum26_205, chunk26_205.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_206 : PLift (blocks 1000 101 10 (window 1000 206 (fermat 26)) = 70) := ⟨by decide +kernel⟩

private theorem sum26_207 : total 1000 101 (fermat 26) 207 = 13686 := by
  rw [total, sum26_206, chunk26_206.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_207 : PLift (blocks 1000 101 10 (window 1000 207 (fermat 26)) = 76) := ⟨by decide +kernel⟩

private theorem sum26_208 : total 1000 101 (fermat 26) 208 = 13762 := by
  rw [total, sum26_207, chunk26_207.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_208 : PLift (blocks 1000 101 10 (window 1000 208 (fermat 26)) = 57) := ⟨by decide +kernel⟩

private theorem sum26_209 : total 1000 101 (fermat 26) 209 = 13819 := by
  rw [total, sum26_208, chunk26_208.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_209 : PLift (blocks 1000 101 10 (window 1000 209 (fermat 26)) = 73) := ⟨by decide +kernel⟩

private theorem sum26_210 : total 1000 101 (fermat 26) 210 = 13892 := by
  rw [total, sum26_209, chunk26_209.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_210 : PLift (blocks 1000 101 10 (window 1000 210 (fermat 26)) = 56) := ⟨by decide +kernel⟩

private theorem sum26_211 : total 1000 101 (fermat 26) 211 = 13948 := by
  rw [total, sum26_210, chunk26_210.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_211 : PLift (blocks 1000 101 10 (window 1000 211 (fermat 26)) = 69) := ⟨by decide +kernel⟩

private theorem sum26_212 : total 1000 101 (fermat 26) 212 = 14017 := by
  rw [total, sum26_211, chunk26_211.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_212 : PLift (blocks 1000 101 10 (window 1000 212 (fermat 26)) = 60) := ⟨by decide +kernel⟩

private theorem sum26_213 : total 1000 101 (fermat 26) 213 = 14077 := by
  rw [total, sum26_212, chunk26_212.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_213 : PLift (blocks 1000 101 10 (window 1000 213 (fermat 26)) = 65) := ⟨by decide +kernel⟩

private theorem sum26_214 : total 1000 101 (fermat 26) 214 = 14142 := by
  rw [total, sum26_213, chunk26_213.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_214 : PLift (blocks 1000 101 10 (window 1000 214 (fermat 26)) = 64) := ⟨by decide +kernel⟩

private theorem sum26_215 : total 1000 101 (fermat 26) 215 = 14206 := by
  rw [total, sum26_214, chunk26_214.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_215 : PLift (blocks 1000 101 10 (window 1000 215 (fermat 26)) = 70) := ⟨by decide +kernel⟩

private theorem sum26_216 : total 1000 101 (fermat 26) 216 = 14276 := by
  rw [total, sum26_215, chunk26_215.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_216 : PLift (blocks 1000 101 10 (window 1000 216 (fermat 26)) = 56) := ⟨by decide +kernel⟩

private theorem sum26_217 : total 1000 101 (fermat 26) 217 = 14332 := by
  rw [total, sum26_216, chunk26_216.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_217 : PLift (blocks 1000 101 10 (window 1000 217 (fermat 26)) = 69) := ⟨by decide +kernel⟩

private theorem sum26_218 : total 1000 101 (fermat 26) 218 = 14401 := by
  rw [total, sum26_217, chunk26_217.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_218 : PLift (blocks 1000 101 10 (window 1000 218 (fermat 26)) = 68) := ⟨by decide +kernel⟩

private theorem sum26_219 : total 1000 101 (fermat 26) 219 = 14469 := by
  rw [total, sum26_218, chunk26_218.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_219 : PLift (blocks 1000 101 10 (window 1000 219 (fermat 26)) = 63) := ⟨by decide +kernel⟩

private theorem sum26_220 : total 1000 101 (fermat 26) 220 = 14532 := by
  rw [total, sum26_219, chunk26_219.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_220 : PLift (blocks 1000 101 10 (window 1000 220 (fermat 26)) = 58) := ⟨by decide +kernel⟩

private theorem sum26_221 : total 1000 101 (fermat 26) 221 = 14590 := by
  rw [total, sum26_220, chunk26_220.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_221 : PLift (blocks 1000 101 10 (window 1000 221 (fermat 26)) = 58) := ⟨by decide +kernel⟩

private theorem sum26_222 : total 1000 101 (fermat 26) 222 = 14648 := by
  rw [total, sum26_221, chunk26_221.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_222 : PLift (blocks 1000 101 10 (window 1000 222 (fermat 26)) = 77) := ⟨by decide +kernel⟩

private theorem sum26_223 : total 1000 101 (fermat 26) 223 = 14725 := by
  rw [total, sum26_222, chunk26_222.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_223 : PLift (blocks 1000 101 10 (window 1000 223 (fermat 26)) = 65) := ⟨by decide +kernel⟩

private theorem sum26_224 : total 1000 101 (fermat 26) 224 = 14790 := by
  rw [total, sum26_223, chunk26_223.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_224 : PLift (blocks 1000 101 10 (window 1000 224 (fermat 26)) = 69) := ⟨by decide +kernel⟩

private theorem sum26_225 : total 1000 101 (fermat 26) 225 = 14859 := by
  rw [total, sum26_224, chunk26_224.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_225 : PLift (blocks 1000 101 10 (window 1000 225 (fermat 26)) = 69) := ⟨by decide +kernel⟩

private theorem sum26_226 : total 1000 101 (fermat 26) 226 = 14928 := by
  rw [total, sum26_225, chunk26_225.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_226 : PLift (blocks 1000 101 10 (window 1000 226 (fermat 26)) = 59) := ⟨by decide +kernel⟩

private theorem sum26_227 : total 1000 101 (fermat 26) 227 = 14987 := by
  rw [total, sum26_226, chunk26_226.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_227 : PLift (blocks 1000 101 10 (window 1000 227 (fermat 26)) = 69) := ⟨by decide +kernel⟩

private theorem sum26_228 : total 1000 101 (fermat 26) 228 = 15056 := by
  rw [total, sum26_227, chunk26_227.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_228 : PLift (blocks 1000 101 10 (window 1000 228 (fermat 26)) = 57) := ⟨by decide +kernel⟩

private theorem sum26_229 : total 1000 101 (fermat 26) 229 = 15113 := by
  rw [total, sum26_228, chunk26_228.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_229 : PLift (blocks 1000 101 10 (window 1000 229 (fermat 26)) = 79) := ⟨by decide +kernel⟩

private theorem sum26_230 : total 1000 101 (fermat 26) 230 = 15192 := by
  rw [total, sum26_229, chunk26_229.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_230 : PLift (blocks 1000 101 10 (window 1000 230 (fermat 26)) = 77) := ⟨by decide +kernel⟩

private theorem sum26_231 : total 1000 101 (fermat 26) 231 = 15269 := by
  rw [total, sum26_230, chunk26_230.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_231 : PLift (blocks 1000 101 10 (window 1000 231 (fermat 26)) = 66) := ⟨by decide +kernel⟩

private theorem sum26_232 : total 1000 101 (fermat 26) 232 = 15335 := by
  rw [total, sum26_231, chunk26_231.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_232 : PLift (blocks 1000 101 10 (window 1000 232 (fermat 26)) = 51) := ⟨by decide +kernel⟩

private theorem sum26_233 : total 1000 101 (fermat 26) 233 = 15386 := by
  rw [total, sum26_232, chunk26_232.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_233 : PLift (blocks 1000 101 10 (window 1000 233 (fermat 26)) = 55) := ⟨by decide +kernel⟩

private theorem sum26_234 : total 1000 101 (fermat 26) 234 = 15441 := by
  rw [total, sum26_233, chunk26_233.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_234 : PLift (blocks 1000 101 10 (window 1000 234 (fermat 26)) = 67) := ⟨by decide +kernel⟩

private theorem sum26_235 : total 1000 101 (fermat 26) 235 = 15508 := by
  rw [total, sum26_234, chunk26_234.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_235 : PLift (blocks 1000 101 10 (window 1000 235 (fermat 26)) = 60) := ⟨by decide +kernel⟩

private theorem sum26_236 : total 1000 101 (fermat 26) 236 = 15568 := by
  rw [total, sum26_235, chunk26_235.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_236 : PLift (blocks 1000 101 10 (window 1000 236 (fermat 26)) = 70) := ⟨by decide +kernel⟩

private theorem sum26_237 : total 1000 101 (fermat 26) 237 = 15638 := by
  rw [total, sum26_236, chunk26_236.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_237 : PLift (blocks 1000 101 10 (window 1000 237 (fermat 26)) = 65) := ⟨by decide +kernel⟩

private theorem sum26_238 : total 1000 101 (fermat 26) 238 = 15703 := by
  rw [total, sum26_237, chunk26_237.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_238 : PLift (blocks 1000 101 10 (window 1000 238 (fermat 26)) = 61) := ⟨by decide +kernel⟩

private theorem sum26_239 : total 1000 101 (fermat 26) 239 = 15764 := by
  rw [total, sum26_238, chunk26_238.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_239 : PLift (blocks 1000 101 10 (window 1000 239 (fermat 26)) = 59) := ⟨by decide +kernel⟩

private theorem sum26_240 : total 1000 101 (fermat 26) 240 = 15823 := by
  rw [total, sum26_239, chunk26_239.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_240 : PLift (blocks 1000 101 10 (window 1000 240 (fermat 26)) = 75) := ⟨by decide +kernel⟩

private theorem sum26_241 : total 1000 101 (fermat 26) 241 = 15898 := by
  rw [total, sum26_240, chunk26_240.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_241 : PLift (blocks 1000 101 10 (window 1000 241 (fermat 26)) = 58) := ⟨by decide +kernel⟩

private theorem sum26_242 : total 1000 101 (fermat 26) 242 = 15956 := by
  rw [total, sum26_241, chunk26_241.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_242 : PLift (blocks 1000 101 10 (window 1000 242 (fermat 26)) = 70) := ⟨by decide +kernel⟩

private theorem sum26_243 : total 1000 101 (fermat 26) 243 = 16026 := by
  rw [total, sum26_242, chunk26_242.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_243 : PLift (blocks 1000 101 10 (window 1000 243 (fermat 26)) = 70) := ⟨by decide +kernel⟩

private theorem sum26_244 : total 1000 101 (fermat 26) 244 = 16096 := by
  rw [total, sum26_243, chunk26_243.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_244 : PLift (blocks 1000 101 10 (window 1000 244 (fermat 26)) = 76) := ⟨by decide +kernel⟩

private theorem sum26_245 : total 1000 101 (fermat 26) 245 = 16172 := by
  rw [total, sum26_244, chunk26_244.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_245 : PLift (blocks 1000 101 10 (window 1000 245 (fermat 26)) = 74) := ⟨by decide +kernel⟩

private theorem sum26_246 : total 1000 101 (fermat 26) 246 = 16246 := by
  rw [total, sum26_245, chunk26_245.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_246 : PLift (blocks 1000 101 10 (window 1000 246 (fermat 26)) = 75) := ⟨by decide +kernel⟩

private theorem sum26_247 : total 1000 101 (fermat 26) 247 = 16321 := by
  rw [total, sum26_246, chunk26_246.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_247 : PLift (blocks 1000 101 10 (window 1000 247 (fermat 26)) = 68) := ⟨by decide +kernel⟩

private theorem sum26_248 : total 1000 101 (fermat 26) 248 = 16389 := by
  rw [total, sum26_247, chunk26_247.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_248 : PLift (blocks 1000 101 10 (window 1000 248 (fermat 26)) = 57) := ⟨by decide +kernel⟩

private theorem sum26_249 : total 1000 101 (fermat 26) 249 = 16446 := by
  rw [total, sum26_248, chunk26_248.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_249 : PLift (blocks 1000 101 10 (window 1000 249 (fermat 26)) = 76) := ⟨by decide +kernel⟩

private theorem sum26_250 : total 1000 101 (fermat 26) 250 = 16522 := by
  rw [total, sum26_249, chunk26_249.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_250 : PLift (blocks 1000 101 10 (window 1000 250 (fermat 26)) = 78) := ⟨by decide +kernel⟩

private theorem sum26_251 : total 1000 101 (fermat 26) 251 = 16600 := by
  rw [total, sum26_250, chunk26_250.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_251 : PLift (blocks 1000 101 10 (window 1000 251 (fermat 26)) = 69) := ⟨by decide +kernel⟩

private theorem sum26_252 : total 1000 101 (fermat 26) 252 = 16669 := by
  rw [total, sum26_251, chunk26_251.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_252 : PLift (blocks 1000 101 10 (window 1000 252 (fermat 26)) = 68) := ⟨by decide +kernel⟩

private theorem sum26_253 : total 1000 101 (fermat 26) 253 = 16737 := by
  rw [total, sum26_252, chunk26_252.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_253 : PLift (blocks 1000 101 10 (window 1000 253 (fermat 26)) = 57) := ⟨by decide +kernel⟩

private theorem sum26_254 : total 1000 101 (fermat 26) 254 = 16794 := by
  rw [total, sum26_253, chunk26_253.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_254 : PLift (blocks 1000 101 10 (window 1000 254 (fermat 26)) = 52) := ⟨by decide +kernel⟩

private theorem sum26_255 : total 1000 101 (fermat 26) 255 = 16846 := by
  rw [total, sum26_254, chunk26_254.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_255 : PLift (blocks 1000 101 10 (window 1000 255 (fermat 26)) = 79) := ⟨by decide +kernel⟩

private theorem sum26_256 : total 1000 101 (fermat 26) 256 = 16925 := by
  rw [total, sum26_255, chunk26_255.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_256 : PLift (blocks 1000 101 10 (window 1000 256 (fermat 26)) = 69) := ⟨by decide +kernel⟩

private theorem sum26_257 : total 1000 101 (fermat 26) 257 = 16994 := by
  rw [total, sum26_256, chunk26_256.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_257 : PLift (blocks 1000 101 10 (window 1000 257 (fermat 26)) = 56) := ⟨by decide +kernel⟩

private theorem sum26_258 : total 1000 101 (fermat 26) 258 = 17050 := by
  rw [total, sum26_257, chunk26_257.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_258 : PLift (blocks 1000 101 10 (window 1000 258 (fermat 26)) = 76) := ⟨by decide +kernel⟩

private theorem sum26_259 : total 1000 101 (fermat 26) 259 = 17126 := by
  rw [total, sum26_258, chunk26_258.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_259 : PLift (blocks 1000 101 10 (window 1000 259 (fermat 26)) = 56) := ⟨by decide +kernel⟩

private theorem sum26_260 : total 1000 101 (fermat 26) 260 = 17182 := by
  rw [total, sum26_259, chunk26_259.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_260 : PLift (blocks 1000 101 10 (window 1000 260 (fermat 26)) = 75) := ⟨by decide +kernel⟩

private theorem sum26_261 : total 1000 101 (fermat 26) 261 = 17257 := by
  rw [total, sum26_260, chunk26_260.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_261 : PLift (blocks 1000 101 10 (window 1000 261 (fermat 26)) = 79) := ⟨by decide +kernel⟩

private theorem sum26_262 : total 1000 101 (fermat 26) 262 = 17336 := by
  rw [total, sum26_261, chunk26_261.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_262 : PLift (blocks 1000 101 10 (window 1000 262 (fermat 26)) = 56) := ⟨by decide +kernel⟩

private theorem sum26_263 : total 1000 101 (fermat 26) 263 = 17392 := by
  rw [total, sum26_262, chunk26_262.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_263 : PLift (blocks 1000 101 10 (window 1000 263 (fermat 26)) = 77) := ⟨by decide +kernel⟩

private theorem sum26_264 : total 1000 101 (fermat 26) 264 = 17469 := by
  rw [total, sum26_263, chunk26_263.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_264 : PLift (blocks 1000 101 10 (window 1000 264 (fermat 26)) = 77) := ⟨by decide +kernel⟩

private theorem sum26_265 : total 1000 101 (fermat 26) 265 = 17546 := by
  rw [total, sum26_264, chunk26_264.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_265 : PLift (blocks 1000 101 10 (window 1000 265 (fermat 26)) = 65) := ⟨by decide +kernel⟩

private theorem sum26_266 : total 1000 101 (fermat 26) 266 = 17611 := by
  rw [total, sum26_265, chunk26_265.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_266 : PLift (blocks 1000 101 10 (window 1000 266 (fermat 26)) = 61) := ⟨by decide +kernel⟩

private theorem sum26_267 : total 1000 101 (fermat 26) 267 = 17672 := by
  rw [total, sum26_266, chunk26_266.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_267 : PLift (blocks 1000 101 10 (window 1000 267 (fermat 26)) = 56) := ⟨by decide +kernel⟩

private theorem sum26_268 : total 1000 101 (fermat 26) 268 = 17728 := by
  rw [total, sum26_267, chunk26_267.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_268 : PLift (blocks 1000 101 10 (window 1000 268 (fermat 26)) = 59) := ⟨by decide +kernel⟩

private theorem sum26_269 : total 1000 101 (fermat 26) 269 = 17787 := by
  rw [total, sum26_268, chunk26_268.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_269 : PLift (blocks 1000 101 10 (window 1000 269 (fermat 26)) = 53) := ⟨by decide +kernel⟩

private theorem sum26_270 : total 1000 101 (fermat 26) 270 = 17840 := by
  rw [total, sum26_269, chunk26_269.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_270 : PLift (blocks 1000 101 10 (window 1000 270 (fermat 26)) = 69) := ⟨by decide +kernel⟩

private theorem sum26_271 : total 1000 101 (fermat 26) 271 = 17909 := by
  rw [total, sum26_270, chunk26_270.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_271 : PLift (blocks 1000 101 10 (window 1000 271 (fermat 26)) = 58) := ⟨by decide +kernel⟩

private theorem sum26_272 : total 1000 101 (fermat 26) 272 = 17967 := by
  rw [total, sum26_271, chunk26_271.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_272 : PLift (blocks 1000 101 10 (window 1000 272 (fermat 26)) = 53) := ⟨by decide +kernel⟩

private theorem sum26_273 : total 1000 101 (fermat 26) 273 = 18020 := by
  rw [total, sum26_272, chunk26_272.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_273 : PLift (blocks 1000 101 10 (window 1000 273 (fermat 26)) = 71) := ⟨by decide +kernel⟩

private theorem sum26_274 : total 1000 101 (fermat 26) 274 = 18091 := by
  rw [total, sum26_273, chunk26_273.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_274 : PLift (blocks 1000 101 10 (window 1000 274 (fermat 26)) = 62) := ⟨by decide +kernel⟩

private theorem sum26_275 : total 1000 101 (fermat 26) 275 = 18153 := by
  rw [total, sum26_274, chunk26_274.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_275 : PLift (blocks 1000 101 10 (window 1000 275 (fermat 26)) = 70) := ⟨by decide +kernel⟩

private theorem sum26_276 : total 1000 101 (fermat 26) 276 = 18223 := by
  rw [total, sum26_275, chunk26_275.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_276 : PLift (blocks 1000 101 10 (window 1000 276 (fermat 26)) = 62) := ⟨by decide +kernel⟩

private theorem sum26_277 : total 1000 101 (fermat 26) 277 = 18285 := by
  rw [total, sum26_276, chunk26_276.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_277 : PLift (blocks 1000 101 10 (window 1000 277 (fermat 26)) = 60) := ⟨by decide +kernel⟩

private theorem sum26_278 : total 1000 101 (fermat 26) 278 = 18345 := by
  rw [total, sum26_277, chunk26_277.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_278 : PLift (blocks 1000 101 10 (window 1000 278 (fermat 26)) = 67) := ⟨by decide +kernel⟩

private theorem sum26_279 : total 1000 101 (fermat 26) 279 = 18412 := by
  rw [total, sum26_278, chunk26_278.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_279 : PLift (blocks 1000 101 10 (window 1000 279 (fermat 26)) = 70) := ⟨by decide +kernel⟩

private theorem sum26_280 : total 1000 101 (fermat 26) 280 = 18482 := by
  rw [total, sum26_279, chunk26_279.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_280 : PLift (blocks 1000 101 10 (window 1000 280 (fermat 26)) = 58) := ⟨by decide +kernel⟩

private theorem sum26_281 : total 1000 101 (fermat 26) 281 = 18540 := by
  rw [total, sum26_280, chunk26_280.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_281 : PLift (blocks 1000 101 10 (window 1000 281 (fermat 26)) = 71) := ⟨by decide +kernel⟩

private theorem sum26_282 : total 1000 101 (fermat 26) 282 = 18611 := by
  rw [total, sum26_281, chunk26_281.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_282 : PLift (blocks 1000 101 10 (window 1000 282 (fermat 26)) = 64) := ⟨by decide +kernel⟩

private theorem sum26_283 : total 1000 101 (fermat 26) 283 = 18675 := by
  rw [total, sum26_282, chunk26_282.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_283 : PLift (blocks 1000 101 10 (window 1000 283 (fermat 26)) = 60) := ⟨by decide +kernel⟩

private theorem sum26_284 : total 1000 101 (fermat 26) 284 = 18735 := by
  rw [total, sum26_283, chunk26_283.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_284 : PLift (blocks 1000 101 10 (window 1000 284 (fermat 26)) = 68) := ⟨by decide +kernel⟩

private theorem sum26_285 : total 1000 101 (fermat 26) 285 = 18803 := by
  rw [total, sum26_284, chunk26_284.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_285 : PLift (blocks 1000 101 10 (window 1000 285 (fermat 26)) = 80) := ⟨by decide +kernel⟩

private theorem sum26_286 : total 1000 101 (fermat 26) 286 = 18883 := by
  rw [total, sum26_285, chunk26_285.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_286 : PLift (blocks 1000 101 10 (window 1000 286 (fermat 26)) = 69) := ⟨by decide +kernel⟩

private theorem sum26_287 : total 1000 101 (fermat 26) 287 = 18952 := by
  rw [total, sum26_286, chunk26_286.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_287 : PLift (blocks 1000 101 10 (window 1000 287 (fermat 26)) = 69) := ⟨by decide +kernel⟩

private theorem sum26_288 : total 1000 101 (fermat 26) 288 = 19021 := by
  rw [total, sum26_287, chunk26_287.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_288 : PLift (blocks 1000 101 10 (window 1000 288 (fermat 26)) = 73) := ⟨by decide +kernel⟩

private theorem sum26_289 : total 1000 101 (fermat 26) 289 = 19094 := by
  rw [total, sum26_288, chunk26_288.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_289 : PLift (blocks 1000 101 10 (window 1000 289 (fermat 26)) = 62) := ⟨by decide +kernel⟩

private theorem sum26_290 : total 1000 101 (fermat 26) 290 = 19156 := by
  rw [total, sum26_289, chunk26_289.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_290 : PLift (blocks 1000 101 10 (window 1000 290 (fermat 26)) = 72) := ⟨by decide +kernel⟩

private theorem sum26_291 : total 1000 101 (fermat 26) 291 = 19228 := by
  rw [total, sum26_290, chunk26_290.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_291 : PLift (blocks 1000 101 10 (window 1000 291 (fermat 26)) = 72) := ⟨by decide +kernel⟩

private theorem sum26_292 : total 1000 101 (fermat 26) 292 = 19300 := by
  rw [total, sum26_291, chunk26_291.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_292 : PLift (blocks 1000 101 10 (window 1000 292 (fermat 26)) = 74) := ⟨by decide +kernel⟩

private theorem sum26_293 : total 1000 101 (fermat 26) 293 = 19374 := by
  rw [total, sum26_292, chunk26_292.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_293 : PLift (blocks 1000 101 10 (window 1000 293 (fermat 26)) = 68) := ⟨by decide +kernel⟩

private theorem sum26_294 : total 1000 101 (fermat 26) 294 = 19442 := by
  rw [total, sum26_293, chunk26_293.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_294 : PLift (blocks 1000 101 10 (window 1000 294 (fermat 26)) = 57) := ⟨by decide +kernel⟩

private theorem sum26_295 : total 1000 101 (fermat 26) 295 = 19499 := by
  rw [total, sum26_294, chunk26_294.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_295 : PLift (blocks 1000 101 10 (window 1000 295 (fermat 26)) = 66) := ⟨by decide +kernel⟩

private theorem sum26_296 : total 1000 101 (fermat 26) 296 = 19565 := by
  rw [total, sum26_295, chunk26_295.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_296 : PLift (blocks 1000 101 10 (window 1000 296 (fermat 26)) = 71) := ⟨by decide +kernel⟩

private theorem sum26_297 : total 1000 101 (fermat 26) 297 = 19636 := by
  rw [total, sum26_296, chunk26_296.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_297 : PLift (blocks 1000 101 10 (window 1000 297 (fermat 26)) = 66) := ⟨by decide +kernel⟩

private theorem sum26_298 : total 1000 101 (fermat 26) 298 = 19702 := by
  rw [total, sum26_297, chunk26_297.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_298 : PLift (blocks 1000 101 10 (window 1000 298 (fermat 26)) = 67) := ⟨by decide +kernel⟩

private theorem sum26_299 : total 1000 101 (fermat 26) 299 = 19769 := by
  rw [total, sum26_298, chunk26_298.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_299 : PLift (blocks 1000 101 10 (window 1000 299 (fermat 26)) = 70) := ⟨by decide +kernel⟩

private theorem sum26_300 : total 1000 101 (fermat 26) 300 = 19839 := by
  rw [total, sum26_299, chunk26_299.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_300 : PLift (blocks 1000 101 10 (window 1000 300 (fermat 26)) = 56) := ⟨by decide +kernel⟩

private theorem sum26_301 : total 1000 101 (fermat 26) 301 = 19895 := by
  rw [total, sum26_300, chunk26_300.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_301 : PLift (blocks 1000 101 10 (window 1000 301 (fermat 26)) = 56) := ⟨by decide +kernel⟩

private theorem sum26_302 : total 1000 101 (fermat 26) 302 = 19951 := by
  rw [total, sum26_301, chunk26_301.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_302 : PLift (blocks 1000 101 10 (window 1000 302 (fermat 26)) = 78) := ⟨by decide +kernel⟩

private theorem sum26_303 : total 1000 101 (fermat 26) 303 = 20029 := by
  rw [total, sum26_302, chunk26_302.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_303 : PLift (blocks 1000 101 10 (window 1000 303 (fermat 26)) = 72) := ⟨by decide +kernel⟩

private theorem sum26_304 : total 1000 101 (fermat 26) 304 = 20101 := by
  rw [total, sum26_303, chunk26_303.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_304 : PLift (blocks 1000 101 10 (window 1000 304 (fermat 26)) = 70) := ⟨by decide +kernel⟩

private theorem sum26_305 : total 1000 101 (fermat 26) 305 = 20171 := by
  rw [total, sum26_304, chunk26_304.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_305 : PLift (blocks 1000 101 10 (window 1000 305 (fermat 26)) = 65) := ⟨by decide +kernel⟩

private theorem sum26_306 : total 1000 101 (fermat 26) 306 = 20236 := by
  rw [total, sum26_305, chunk26_305.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_306 : PLift (blocks 1000 101 10 (window 1000 306 (fermat 26)) = 67) := ⟨by decide +kernel⟩

private theorem sum26_307 : total 1000 101 (fermat 26) 307 = 20303 := by
  rw [total, sum26_306, chunk26_306.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_307 : PLift (blocks 1000 101 10 (window 1000 307 (fermat 26)) = 64) := ⟨by decide +kernel⟩

private theorem sum26_308 : total 1000 101 (fermat 26) 308 = 20367 := by
  rw [total, sum26_307, chunk26_307.down]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def chunk26_308 : PLift (blocks 1000 101 10 (window 1000 308 (fermat 26)) = 15) := ⟨by decide +kernel⟩

private theorem sum26_309 : total 1000 101 (fermat 26) 309 = 20382 := by
  rw [total, sum26_308, chunk26_308.down]

private theorem positions_zero_input (m p width : ℕ) (hp : p ≠ 0) : positions m p width 0 = 0 := by
  induction width with
  | zero => rfl
  | succ k ih => simp [positions, Ne.symm hp, ih]

private theorem positions_standard_digits (p : List ℕ) (hp : ∀ x ∈ p, x < 10)
    (hpv : 10 ^ (p.length - 1) ≤ Nat.ofDigits 10 p) (w n : ℕ) (hn : n < 10 ^ w) :
    positions (10 ^ p.length) (Nat.ofDigits 10 p) w n =
      scan p (Nat.digits 10 n) := by
  let len := (Nat.digits 10 n).length
  have hn' := Nat.lt_base_pow_length_digits (m := n) (by decide : 1 < 10)
  have hlen : len ≤ w := (Nat.digits_length_le_iff (by decide) _).2 hn
  have hq : n / 10 ^ len = 0 := Nat.div_eq_of_lt hn'
  have hp0 : Nat.ofDigits 10 p ≠ 0 := ne_of_gt ((by positivity : 0 < 10 ^ (p.length - 1)).trans_le hpv)
  rw [← Nat.add_sub_of_le hlen, positions_append, hq, positions_zero_input _ _ _ hp0, Nat.add_zero,
    positions_eq_scan p hp hpv len n hn']
  simp [len, Nat.digitsAppend]

private theorem term_value (n q w : ℕ) (hq : Nat.nth Nat.Prime (n - 1) = q)
    (hpv : 10 ^ ((Nat.digits 10 q).length - 1) ≤ q) (hn : fermat n < 10 ^ w) :
    OMA.S_oeis_a078671.a n = positions (10 ^ (Nat.digits 10 q).length) q w (fermat n) := by
  unfold OMA.S_oeis_a078671.a
  rw [hq, ← fermat_eq]
  change hits (Nat.digits 10 q).reverse (Nat.digits 10 (fermat n)).reverse = _
  rw [hits_reverse, List.reverse_reverse, hits_eq_scan]
  have hv : 10 ^ ((Nat.digits 10 q).length - 1) ≤ Nat.ofDigits 10 (Nat.digits 10 q) := by
    simpa only [Nat.ofDigits_digits] using hpv
  have h := positions_standard_digits (Nat.digits 10 q)
    (fun d hd => Nat.digits_lt_base (by decide) hd) hv w (fermat n) hn
  simpa only [Nat.ofDigits_digits] using h.symm

set_option maxRecDepth 4096 in
private theorem index25 : Nat.nth Nat.Prime (25 - 1) = 97 := by
  have h : Nat.count Nat.Prime 97 = 24 := by decide +kernel
  have hp : Nat.Prime 97 := by norm_num
  simpa only [h] using Nat.nth_count hp

set_option maxRecDepth 4096 in
private theorem index26 : Nat.nth Nat.Prime (26 - 1) = 101 := by
  have h : Nat.count Nat.Prime 101 = 25 := by decide +kernel
  have hp : Nat.Prime 101 := by norm_num
  simpa only [h] using Nat.nth_count hp

private theorem threshold25 : fermat 25 < 10 ^ (65536 * 155) := by
  rw [fermat_eq]
  exact less_decimal _ _ 360801 (by norm_num) (by norm_num) (by norm_num)

private theorem threshold26 : fermat 26 < 10 ^ (65536 * 309) := by
  rw [fermat_eq]
  exact less_decimal _ _ 721601 (by norm_num) (by norm_num) (by norm_num)

private theorem from_counts
    (h25 : total 100 97 (fermat 25) 32 = 20857)
    (h26 : total 1000 101 (fermat 26) 309 = 20382) :
    OMA.S_oeis_a078671.a 26 < OMA.S_oeis_a078671.a 25 := by
  have hlow := term_value 25 97 _ index25 (by exact of_decide_eq_true rfl) threshold25
  have hupp := term_value 26 101 _ index26 (by exact of_decide_eq_true rfl) threshold26
  change OMA.S_oeis_a078671.a 25 = positions 100 97 (65536 * 155) (fermat 25) at hlow
  change OMA.S_oeis_a078671.a 26 = positions 1000 101 (65536 * 309) (fermat 26) at hupp
  rw [total_eq] at h25 h26
  rw [hupp, h26, hlow, show 65536 * 155 = 65536 * 32 + 65536 * 123 by rfl, positions_append, h25]
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a078671.main) := by
  intro h
  exact (not_le_of_gt (from_counts sum25_32 sum26_309)) (h.1 25 (by norm_num))