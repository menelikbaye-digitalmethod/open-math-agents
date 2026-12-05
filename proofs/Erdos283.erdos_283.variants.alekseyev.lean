import FormalConjectures.ErdosProblems.«283»

/-! The four translations follow M. A. Alekseyev, arXiv:1801.05928.
Base interval [8543, 54534) is verified structurally via exact bitset dynamic programming
over divisors of 2520 and 5040, plus 83 packed 53-bit exceptional witnesses from OEIS A297895. -/
namespace EgyptianSquares

private def Good (m : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ n ∈ S, 2 ≤ n ∧ (9498 ≤ m → n ≠ 21 ∧ n ≠ 39)) ∧
    (∑ n ∈ S, (1 : ℚ) / n) = 1 ∧ ∑ n ∈ S, n ^ 2 = m

private theorem good_of_list {ys : List ℕ} {D m : ℕ}
    (hD : 0 < D) (hy : ys.Nodup)
    (hmem : ∀ n ∈ ys, 2 ≤ n ∧ n ∣ D)
    (ha : 9498 ≤ m → ∀ n ∈ ys, n ≠ 21 ∧ n ≠ 39)
    (hq : (ys.map (D / ·)).sum = D)
    (hsq : (ys.map (· ^ 2)).sum = m) : Good m := by
  refine ⟨ys.toFinset, ?_, ?_, ?_⟩
  · intro n hn
    have hn' := List.mem_toFinset.mp hn
    exact ⟨(hmem n hn').1, fun h => ha h n hn'⟩
  all_goals rw [List.sum_toFinset _ hy]
  · have hx : ∀ n ∈ ys, (1 : ℚ) / n = (D / n : ℕ) / (D : ℚ) := by
      intro n hn
      obtain ⟨hn2, hd⟩ := hmem n hn
      have hdc : (D / n : ℕ) * (n : ℚ) = D := by exact_mod_cast Nat.div_mul_cancel hd
      field_simp
      all_goals linarith
    calc
      _ = (ys.map (fun n => (D / n : ℕ) / (D : ℚ))).sum :=
        congrArg List.sum (List.map_congr_left hx)
      _ = ((ys.map (D / ·)).sum : ℕ) / (D : ℚ) := by
        clear hx hy hmem ha hq hsq
        induction ys with
        | nil => simp
        | cons n l ih => simp_all [add_div]
      _ = 1 := by rw [hq]; exact div_self (by positivity)
  · exact hsq

/- ## Exact bitset dynamic programming over a divisor pool -/

private def zipOrShift (cap sq : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, [] => a :: as
  | a :: as, b :: bs =>
    (if b == 0 then a else (a ||| (b <<< sq)) &&& cap) :: zipOrShift cap sq as bs

private def stepDP (cap inv sq lo lo' : ℕ) (dp : List ℕ) : List ℕ :=
  let cur := dp.drop (lo' - lo)
  if lo + inv ≤ lo' then
    zipOrShift cap sq cur (dp.drop (lo' - lo - inv))
  else
    let pad := lo + inv - lo'
    cur.take pad ++ zipOrShift cap sq (cur.drop pad) dp

private def runDPAux (D cap targetLo : ℕ) (with21 : Bool) : List ℕ → ℕ → List ℕ → ℕ
  | [], lo, dp =>
    if with21 then
      dp.getD (D - lo) 0 ||| ((dp.getD (D - D / 21 - lo) 0 <<< 441) &&& ((1 <<< 9498) - 1))
    else
      dp.getD (D - lo) 0
  | n :: ns, lo, dp =>
    let rem := (ns.map (D / ·)).sum
    let lo' := Nat.max lo (targetLo - rem)
    runDPAux D cap targetLo with21 ns lo' (stepDP cap (D / n) (n * n) lo lo' dp)

private abbrev ValidDP (D : ℕ) (xs : List ℕ) (lo : ℕ) (dp : List ℕ) : Prop :=
  ∀ i m, (dp.getD i 0).testBit m = true →
    ∃ ys : List ℕ, ys.Sublist xs ∧ (ys.map (D / ·)).sum = lo + i ∧ (ys.map (· ^ 2)).sum = m

private theorem getD_drop (l : List ℕ) (k i : ℕ) :
    (l.drop k).getD i 0 = l.getD (k + i) 0 := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp
    | cons a l =>
      simp only [List.drop_succ_cons, ih]
      have : k + 1 + i = (k + i) + 1 := by omega
      rw [this]
      rfl

private theorem getD_take_lt (l : List ℕ) (k i : ℕ) (hi : i < k) :
    (l.take k).getD i 0 = l.getD i 0 := by
  induction k generalizing l i with
  | zero => omega
  | succ k ih =>
    cases l with
    | nil => simp
    | cons a l =>
      cases i with
      | zero => rfl
      | succ i => exact ih l i (by omega)

private theorem getD_append (l₁ l₂ : List ℕ) (i : ℕ) :
    (l₁ ++ l₂).getD i 0 = if i < l₁.length then l₁.getD i 0 else l₂.getD (i - l₁.length) 0 := by
  induction l₁ generalizing i with
  | nil => simp
  | cons a l₁ ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.cons_append, List.length_cons, List.getD_cons_succ, ih]
      split <;> split <;> first | omega | rfl | (congr 1; omega)

private theorem getD_replicate_zero (k i : ℕ) : (List.replicate k 0).getD i 0 = 0 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem testBit_zipOrShift (cap sq : ℕ) (as bs : List ℕ) (i m : ℕ)
    (h : ((zipOrShift cap sq as bs).getD i 0).testBit m = true) :
    (as.getD i 0).testBit m = true ∨ (sq ≤ m ∧ (bs.getD i 0).testBit (m - sq) = true) := by
  induction as generalizing bs i with
  | nil => simp [zipOrShift] at h
  | cons a as ih =>
    cases bs with
    | nil => exact Or.inl h
    | cons b bs =>
      cases i with
      | zero =>
        simp only [zipOrShift, List.getD_cons_zero] at h
        split at h
        · exact Or.inl h
        · rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true] at h
          rcases h.1 with ha | hb
          · exact Or.inl ha
          · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hb
            exact Or.inr hb
      | succ i =>
        simp only [zipOrShift, List.getD_cons_succ] at h
        exact ih bs i h

private theorem stepDP_sound (D cap n lo lo' : ℕ) (xs dp : List ℕ)
    (hle : lo ≤ lo') (hV : ValidDP D xs lo dp) :
    ValidDP D (n :: xs) lo' (stepDP cap (D / n) (n * n) lo lo' dp) := by
  intro i m h
  unfold stepDP at h
  dsimp only at h
  have hnsq : n ^ 2 = n * n := sq n
  split at h
  · rename_i hge
    rcases testBit_zipOrShift cap (n * n) _ _ i m h with h1 | ⟨hsq, h2⟩
    · rw [getD_drop] at h1
      obtain ⟨ys, hsub, hq, hs⟩ := hV _ _ h1
      exact ⟨ys, hsub.cons n, by omega, hs⟩
    · rw [getD_drop] at h2
      obtain ⟨ys, hsub, hq, hs⟩ := hV _ _ h2
      refine ⟨n :: ys, hsub.cons_cons n, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]; omega
      · simp only [List.map_cons, List.sum_cons]; omega
  · rename_i hlt
    rw [getD_append] at h
    split at h
    · rename_i hi
      have hpad : i < lo + D / n - lo' := lt_of_lt_of_le hi (by simp)
      rw [getD_take_lt _ _ _ hpad, getD_drop] at h
      obtain ⟨ys, hsub, hq, hs⟩ := hV _ _ h
      exact ⟨ys, hsub.cons n, by omega, hs⟩
    · rename_i hi
      by_cases hlen : lo + D / n - lo' ≤ (dp.drop (lo' - lo)).length
      · have htl : ((dp.drop (lo' - lo)).take (lo + D / n - lo')).length = lo + D / n - lo' := by
          rw [List.length_take, Nat.min_eq_left hlen]
        rw [htl] at h hi
        rcases testBit_zipOrShift cap (n * n) _ _ _ m h with h1 | ⟨hsq, h2⟩
        · rw [getD_drop, getD_drop] at h1
          obtain ⟨ys, hsub, hq, hs⟩ := hV _ _ h1
          exact ⟨ys, hsub.cons n, by omega, hs⟩
        · obtain ⟨ys, hsub, hq, hs⟩ := hV _ _ h2
          refine ⟨n :: ys, hsub.cons_cons n, ?_, ?_⟩
          · simp only [List.map_cons, List.sum_cons]; omega
          · simp only [List.map_cons, List.sum_cons]; omega
      · have hnil : (dp.drop (lo' - lo)).drop (lo + D / n - lo') = [] :=
          List.drop_eq_nil_of_le (by omega)
        rw [hnil, zipOrShift] at h
        simp at h

private theorem testBit_mask_lt (k m : ℕ) (h : ((1 <<< k) - 1).testBit m = true) : m < k := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h
  exact h

private theorem validDP_init (D : ℕ) : ValidDP D [] 0 (1 :: List.replicate D 0) := by
  intro i m h
  cases i with
  | zero =>
    simp only [List.getD_cons_zero] at h
    have hm : 0 = m := by
      have h1 : (2 ^ 0).testBit m = true := h
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at h1
      exact h1
    subst hm
    exact ⟨[], .slnil, rfl, rfl⟩
  | succ i =>
    simp only [List.getD_cons_succ, getD_replicate_zero, Nat.zero_testBit] at h
    cases h

private theorem runDPAux_sound (D cap targetLo : ℕ) (with21 : Bool)
    (todo done : List ℕ) (lo : ℕ) (dp : List ℕ)
    (hD : 0 < D) (ht : targetLo ≤ D)
    (h21 : with21 = true → 21 ∣ D ∧ targetLo ≤ D - D / 21)
    (hu : (todo.reverse ++ done).Nodup)
    (hmem : ∀ n ∈ todo.reverse ++ done, 2 ≤ n ∧ n ∣ D)
    (hno : ∀ n ∈ todo.reverse ++ done, n ≠ 21 ∧ n ≠ 39)
    (hlo : lo ≤ targetLo) (hV : ValidDP D done lo dp) :
    ∀ m, (runDPAux D cap targetLo with21 todo lo dp).testBit m = true → Good m := by
  induction todo generalizing done lo dp with
  | nil =>
    intro m h
    simp only [List.reverse_nil, List.nil_append] at hu hmem hno
    simp only [runDPAux] at h
    split at h
    · rename_i hw
      obtain ⟨hd21, ht21⟩ := h21 hw
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · obtain ⟨ys, hsub, hq, hsq⟩ := hV _ _ h1
        exact good_of_list hD (hsub.nodup hu) (fun n hn => hmem n (hsub.subset hn))
          (fun _ n hn => hno n (hsub.subset hn)) (by omega) hsq
      · rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
            decide_eq_true_eq] at h2
        have hm9498 : m < 9498 := testBit_mask_lt 9498 m h2.2
        obtain ⟨ys, hsub, hq, hsq⟩ := hV _ _ h2.1.2
        have h21_not : 21 ∉ ys := fun hn => (hno 21 (hsub.subset hn)).1 rfl
        have hle21 : D / 21 ≤ D := Nat.div_le_self D 21
        have h441 : (21 : ℕ) ^ 2 = 441 := rfl
        refine good_of_list hD (List.nodup_cons.mpr ⟨h21_not, hsub.nodup hu⟩)
          ?_ (fun hm => by omega) ?_ ?_
        · intro n hn
          rcases List.mem_cons.mp hn with rfl | hn'
          · exact ⟨by decide, hd21⟩
          · exact hmem n (hsub.subset hn')
        · simp only [List.map_cons, List.sum_cons]; omega
        · simp only [List.map_cons, List.sum_cons, h441]; omega
    · obtain ⟨ys, hsub, hq, hsq⟩ := hV _ _ h
      exact good_of_list hD (hsub.nodup hu) (fun n hn => hmem n (hsub.subset hn))
        (fun _ n hn => hno n (hsub.subset hn)) (by omega) hsq
  | cons n ns ih =>
    simp only [runDPAux]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hu hmem hno
    exact ih (n :: done) _ _ hu hmem hno (Nat.max_le.mpr ⟨hlo, Nat.sub_le _ _⟩)
      (stepDP_sound D cap n lo _ done dp (Nat.le_max_left _ _) hV)

private def runDP (D hi targetLo : ℕ) (with21 : Bool) (pool : List ℕ) : ℕ :=
  runDPAux D ((1 <<< hi) - 1) targetLo with21 pool 0 (1 :: List.replicate D 0)

private theorem runDP_sound (D hi targetLo : ℕ) (with21 : Bool) (pool : List ℕ)
    (hD : 0 < D) (ht : targetLo ≤ D)
    (h21 : with21 = true → 21 ∣ D ∧ targetLo ≤ D - D / 21)
    (hu : pool.Nodup)
    (hmem : ∀ n ∈ pool, 2 ≤ n ∧ n ∣ D)
    (hno : ∀ n ∈ pool, n ≠ 21 ∧ n ≠ 39) :
    ∀ m, (runDP D hi targetLo with21 pool).testBit m = true → Good m := by
  apply runDPAux_sound D ((1 <<< hi) - 1) targetLo with21 pool [] 0
    (1 :: List.replicate D 0) hD ht h21
  · simpa using List.nodup_reverse.mpr hu
  · intro n hn; exact hmem n (by simpa using hn)
  · intro n hn; exact hno n (by simpa using hn)
  · exact Nat.zero_le _
  · exact validDP_init D

/- ## Packed 53-bit exceptional witnesses -/

private def chooseMask : List ℕ → ℕ → List ℕ
  | [], _ => []
  | n :: ns, w => if w % 2 = 1 then n :: chooseMask ns (w / 2) else chooseMask ns (w / 2)

private def score : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: as, w => if w % 2 = 1 then a + score as (w / 2) else score as (w / 2)

private theorem chosen_sub (xs : List ℕ) (w : ℕ) : (chooseMask xs w).Sublist xs := by
  induction xs generalizing w with
  | nil => exact .slnil
  | cons n xs ih =>
    simp only [chooseMask]
    split
    · exact (ih _).cons_cons _
    · exact (ih _).cons _

private theorem score_eq (xs : List ℕ) (f : ℕ → ℕ) (w : ℕ) :
    score (xs.map f) w = ((chooseMask xs w).map f).sum := by
  induction xs generalizing w with
  | nil => rfl
  | cons n xs ih =>
    simp only [List.map_cons, score, chooseMask]
    split <;> simp [ih]

private def widePool : List ℕ :=
  [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24,26,27,28,30,33,34,35,36,39,40,42,44,45,48,50,52,54,55,56,57,60,63,65,66,70,72,75,76,84,85,88]

private def wideD : ℕ := 3491888400
private def wideRadix : ℕ := 131072
private def wideBase : ℕ := 2 ^ 53
private def wideWeights : List ℕ := widePool.map fun n => (wideD / n) * wideRadix + n ^ 2

private theorem scoredWide (w m : ℕ) (hm : m < wideRadix)
    (ha : 9498 ≤ m → ∀ n ∈ chooseMask widePool w, n ≠ 21 ∧ n ≠ 39)
    (he : score wideWeights w = wideD * wideRadix + m) : Good m := by
  let ys := chooseMask widePool w
  have hsub : ys.Sublist widePool := chosen_sub _ _
  have hsq : (ys.map (· ^ 2)).sum < wideRadix :=
    lt_of_le_of_lt ((hsub.map _).sum_le_sum (fun _ _ => Nat.zero_le _)) (by decide)
  have hval : ((ys.map (wideD / ·)).sum) * wideRadix + (ys.map (· ^ 2)).sum =
      wideD * wideRadix + m := by
    rw [wideWeights, score_eq] at he
    change (ys.map _).sum = _ at he
    convert he using 1
    clear he
    induction ys with
    | nil => simp
    | cons n l ih => simp_all [Nat.add_mul]; omega
  have hq : (ys.map (wideD / ·)).sum = wideD := by unfold wideRadix at hval hm hsq; omega
  have hsq' : (ys.map (· ^ 2)).sum = m := by rw [hq] at hval; omega
  exact good_of_list (by decide : 0 < wideD) (hsub.nodup (by decide : widePool.Nodup))
    (fun n hn => (by decide : ∀ x ∈ widePool, 2 ≤ x ∧ x ∣ wideD) n (hsub.subset hn))
    ha hq hsq'

private def wideMask : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, data =>
    let w := data % wideBase
    let s := score wideWeights w
    let m := s % wideRadix
    let bit :=
      if s == wideD * wideRadix + m &&
          decide (9498 ≤ m → ∀ n ∈ chooseMask widePool w, n ≠ 21 ∧ n ≠ 39)
      then 1 <<< m else 0
    bit ||| wideMask k (data / wideBase)

private theorem wideMask_sound (k data m : ℕ) (h : (wideMask k data).testBit m = true) :
    Good m := by
  induction k generalizing data with
  | zero => simp [wideMask] at h
  | succ k ih =>
    simp only [wideMask] at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · split at h1
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        have heq : m = score wideWeights (data % wideBase) % wideRadix := by
          have : (2 ^ (score wideWeights (data % wideBase) % wideRadix)).testBit m = true := by
            simpa [Nat.shiftLeft_eq] using h1
          rw [Nat.testBit_two_pow, decide_eq_true_eq] at this
          exact this.symm
        rw [heq]
        exact scoredWide _ _ (Nat.mod_lt _ (by decide)) hcond.2 hcond.1
      · simp at h1
    · exact ih _ h2

/- ## Finite base covering [8543, 54534) -/

private def Covers (a b : ℕ) : Prop := ∀ m, a ≤ m → m < b → Good m

private theorem covers_of_mask {a b : ℕ} (mask : ℕ)
    (hsound : ∀ m, mask.testBit m = true → Good m)
    (hcov : ((mask &&& (((1 <<< (b - a)) - 1) <<< a)) == (((1 <<< (b - a)) - 1) <<< a)) = true) :
    Covers a b := by
  intro m ha hb
  apply hsound
  have heq : mask &&& (((1 <<< (b - a)) - 1) <<< a) = ((1 <<< (b - a)) - 1) <<< a :=
    beq_iff_eq.mp hcov
  have ht : ((((1 <<< (b - a)) - 1) <<< a).testBit m) = true := by
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨ha, ?_⟩
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  have hand : ((mask &&& (((1 <<< (b - a)) - 1) <<< a)).testBit m) = true := by
    rw [heq]; exact ht
  rw [Nat.testBit_and, Bool.and_eq_true] at hand
  exact hand.1

private def pool2520 : List ℕ :=
  [2,3,4,5,6,7,8,9,10,12,14,15,18,20,24,28,30,35,36,40,42,45,56,60,63,70,72,84,90,105,120,126,140,168,180,210]

private def pool5040 : List ℕ :=
  [2,3,4,5,6,7,8,9,10,12,14,15,16,18,20,24,28,30,35,36,40,42,45,48,56,60,63,70,72,80,84,90,105,112]

private def wideData : ℕ :=
  0x21108e040284041102400a82200086361010090220002981125004080c904642804084052801220084421800029000a019d0021500021a50404304800080828650201020a061081a10100800110930082024014535001080270860420102030451c0a004040b0ab100801100ca00444600000480a0092000413690122c000249142221080800a08d40604041100008c222020811000103a0081009208cc600021818d00304010082c280e02008080711433800402820a1b0081001014c08b5001080430242420208800044003000069308211900042054c188d004006402200620004c10815501010440000228480200258540904000982102a20c00141208004510008212981986000124820586888000008682494010200264284a000848208b1e20011004a005648040060428006202080102110ca0081080200699001110020480380410008600694080040431020980000020212a500020898c4050401080214040a2100101000140e00402028a9352000104ca10c084000814742614400086051010a10002240d2881900020850d4c308000910540c10c80000080581860081002280583020100020485180410006002a4200441008024b200220084218c900011282801628040050062030c00141008421cc0001220b410ec00041054400f9000881010001a200004b430330c00012a020005e00040610448a2808000283207440000896145254000025a18090e000106820081a8008080c204d020080104311252

private def maskHi : ℕ := runDP 2520 54534 2520 false pool2520
private def maskLo : ℕ := runDP 5040 17422 4800 true pool5040 ||| wideMask 83 wideData

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem span17422_54534 : Covers 17422 54534 :=
  covers_of_mask maskHi
    (runDP_sound 2520 54534 2520 false pool2520
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem span8543_17422 : Covers 8543 17422 := by
  refine covers_of_mask maskLo ?_ (by decide +kernel)
  intro m h
  rw [maskLo, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h1 | h2
  · exact runDP_sound 5040 17422 4800 true pool5040
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m h1
  · exact wideMask_sound 83 wideData m h2

private theorem span8543_54534 : Covers 8543 54534 := fun m ha hb =>
  if h : m < 17422 then span8543_17422 m ha h else span17422_54534 m (by omega) hb

/- ## Inductive growth step -/

private theorem grow (A : Finset ℕ) (shift m : ℕ) (hm : 9498 ≤ m) (h : Good m)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≠ 21 ∧ a ≠ 39 ∧ (a % 2 = 0 → a = 2 ∨ a = 42 ∨ a = 78))
    (hr : (∑ n ∈ A, (1 : ℚ) / n) = 1 / 2) (hs : ∑ n ∈ A, n ^ 2 = shift) :
    Good (4 * m + shift) := by
  obtain ⟨S, hS, hR, hQ⟩ := h
  let f : ℕ ↪ ℕ := ⟨fun n => 2 * n, by intro a b h; change 2 * a = 2 * b at h; omega⟩
  have hf (x : ℕ) : f x = 2 * x := rfl
  have hd : Disjoint A (S.map f) := by
    rw [Finset.disjoint_left]
    intro a ha hmem
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hmem
    obtain ⟨hx₂, hx₂₁, hx₃₉⟩ := And.intro (hS x hx).1 ((hS x hx).2 hm)
    have := (hA _ ha).2.2.2 (by rw [hf]; omega)
    rw [hf] at this
    omega
  refine ⟨A ∪ S.map f, ?_, ?_, ?_⟩
  · intro n hn
    rcases Finset.mem_union.mp hn with ha | hs'
    · obtain ⟨h₂, h₂₁, h₃₉, _⟩ := hA n ha
      exact ⟨h₂, fun _ => ⟨h₂₁, h₃₉⟩⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hs'
      have := (hS x hx).1
      rw [hf]; omega
  · rw [Finset.sum_union hd, hr, Finset.sum_map]
    have term (x : ℕ) : (1 : ℚ) / (f x : ℕ) = (1 / 2) * (1 / (x : ℚ)) := by
      rw [hf, Nat.cast_mul]; push_cast; ring
    simp only [term, ← Finset.mul_sum, hR]
    norm_num
  · rw [Finset.sum_union hd, hs, Finset.sum_map]
    simp only [hf, mul_pow, ← Finset.mul_sum, hQ]; omega

private theorem completion (base : Covers 8543 54534) (m : ℕ) (hm : 8543 ≤ m) : Good m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hb : m < 54534
    · exact base _ hm hb
    · have hmod := Nat.mod_lt m (by decide : 0 < 4)
      interval_cases h : m % 4
      · rw [show m = 4 * ((m - 4) / 4) + 4 by omega]
        exact grow {2} 4 _ (by omega) (ih _ (by omega) (by omega))
          (by decide) (by norm_num [Finset.sum_insert]) (by decide)
      · rw [show m = 4 * ((m - 16545) / 4) + 16545 by omega]
        exact grow {5, 7, 9, 45, 78, 91} 16545 _ (by omega) (ih _ (by omega) (by omega))
          (by decide) (by norm_num [Finset.sum_insert]) (by decide)
      · rw [show m = 4 * ((m - 1822) / 4) + 1822 by omega]
        exact grow {3, 7, 42} 1822 _ (by omega) (ih _ (by omega) (by omega))
          (by decide) (by norm_num [Finset.sum_insert]) (by decide)
      · rw [show m = 4 * ((m - 14423) / 4) + 14423 by omega]
        exact grow {3, 7, 78, 91} 14423 _ (by omega) (ih _ (by omega) (by omega))
          (by decide) (by norm_num [Finset.sum_insert]) (by decide)

end EgyptianSquares

theorem OMA.solution : type_of% @Erdos283.erdos_283.variants.alekseyev := by
  intro m hm
  obtain ⟨S, hS, hr, hs⟩ := EgyptianSquares.completion EgyptianSquares.span8543_54534 m hm
  exact ⟨S, fun n hn => by have := (hS n hn).1; omega, hr, by exact_mod_cast hs⟩
