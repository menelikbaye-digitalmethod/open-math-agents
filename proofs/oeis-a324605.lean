import OMAStatements.S_oeis_a324605

open OMA.S_oeis_a324605

namespace TorusMax

abbrev Point := ℕ × ℕ

def good (n : ℕ) (seen : List Point) (p : Point) : List Bool → Bool
  | [] => decide (p = (0, 0))
  | b :: w => if p ∈ seen then false else good n (p :: seen) (step n 2 p b) w

/-- Number of words of length exactly m accepted by `good`. -/
def cnt (n : ℕ) : ℕ → List Point → Point → ℕ
  | 0, _, p => if p = (0, 0) then 1 else 0
  | m + 1, seen, p => if p ∈ seen then 0 else
      cnt n m (p :: seen) (step n 2 p true) + cnt n m (p :: seen) (step n 2 p false)

lemma count_branches (ws : List (List Bool)) (f : List Bool → Bool) :
    (ws.flatMap (fun w => [true :: w, false :: w])).countP f =
      ws.countP (fun w => f (true :: w)) + ws.countP (fun w => f (false :: w)) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.countP_append, List.countP_cons, List.countP_nil, ih]
    omega

lemma words_len : ∀ {L : ℕ} {w : List Bool}, w ∈ words L → w.length = L
  | 0, w, h => by simp [words] at h; simp [h]
  | L + 1, w, h => by
    simp only [words, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨v, hv, rfl | rfl⟩ := h <;> simp [words_len hv]

lemma cnt_count (n m : ℕ) (seen : List Point) (p : Point) :
    cnt n m seen p = (words m).countP (good n seen p) := by
  induction m generalizing seen p with
  | zero => simp [cnt, words, good]
  | succ m ih =>
    rw [show words (m + 1) = (words m).flatMap (fun w => [true :: w, false :: w]) from rfl,
      count_branches]
    by_cases hp : p ∈ seen
    · simp [cnt, good, hp]
    · simp [cnt, good, hp, ih]

lemma scan_ne_nil (n : ℕ) (p : Point) (w : List Bool) :
    w.scanl (step n 2) p ≠ [] := by
  cases w <;> simp

lemma good_spec (n : ℕ) (seen : List Point) (p : Point) (w : List Bool) :
    good n seen p w = true ↔
      (w.scanl (step n 2) p).getLast? = some (0, 0) ∧
      (w.scanl (step n 2) p).dropLast.Nodup ∧
      ∀ q ∈ (w.scanl (step n 2) p).dropLast, q ∉ seen := by
  induction w generalizing seen p with
  | nil => simp [good]
  | cons b w ih =>
    simp only [good, List.scanl_cons]
    rw [List.dropLast_cons_of_ne_nil (scan_ne_nil n _ w)]
    rw [List.getLast?_cons_of_ne_nil (scan_ne_nil n _ w)]
    by_cases hp : p ∈ seen
    · simp [hp]
    · rw [if_neg hp, ih]
      simp only [List.nodup_cons]
      constructor
      · rintro ⟨hL, hN, hD⟩
        refine ⟨hL, ⟨?_, hN⟩, ?_⟩
        · intro h; exact hD p h (by simp)
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hp
          · intro h; exact hD q hq (List.mem_cons_of_mem p h)
      · rintro ⟨hL, ⟨hpn, hN⟩, hD⟩
        refine ⟨hL, hN, ?_⟩
        intro q hq h
        rcases List.mem_cons.mp h with he | hs
        · subst q; exact hpn hq
        · exact hD q (List.mem_cons_of_mem p hq) hs

lemma good_start (n : ℕ) (w : List Bool) :
    good n [] (0, 0) w = true ↔ w = [] ∨ IsLoop n 2 w := by
  rw [good_spec]
  simp only [List.not_mem_nil]
  by_cases hw : w = []
  · subst w; simp
  · simp [hw, IsLoop, path]

lemma cnt_loops (n L : ℕ) (hL : 1 ≤ L) :
    cnt n L [] (0, 0) = (words L).countP (fun w => decide (IsLoop n 2 w)) := by
  rw [cnt_count]
  apply List.countP_congr
  intro w hw
  have hne : w ≠ [] := by
    intro h
    have := words_len hw
    subst h
    simp at this
    omega
  rw [good_start]
  simp [hne]

lemma cnt_origin (n m : ℕ) (seen : List Point) (h : (0, 0) ∈ seen) :
    cnt n m seen (0, 0) = if m = 0 then 1 else 0 := by
  cases m <;> simp [cnt, h]

lemma cnt_visited (n m : ℕ) (seen : List Point) (p : Point)
    (hp : p ∈ seen) (hz : p ≠ (0, 0)) : cnt n m seen p = 0 := by
  cases m <;> simp [cnt, hp, hz]

lemma cnt_zero_ne (n : ℕ) (seen : List Point) (p : Point) (hz : p ≠ (0, 0)) :
    cnt n 0 seen p = 0 := by
  simp [cnt, hz]

lemma cnt_fresh (n m : ℕ) (seen : List Point) (p : Point) (hp : p ∉ seen) :
    cnt n (m + 1) seen p =
      cnt n m (p :: seen) (step n 2 p true) + cnt n m (p :: seen) (step n 2 p false) := by
  simp only [cnt, hp, if_false]

def Covers (n : ℕ) (seen : List Point) : Prop :=
  ∀ x < n, (x, 0) ∈ seen ∨ (x, 1) ∈ seen

lemma covers_cons {n : ℕ} {seen : List Point} (h : Covers n seen) (p : Point) :
    Covers n (p :: seen) := by
  intro x hx
  rcases h x hx with h | h
  · exact Or.inl (List.mem_cons_of_mem _ h)
  · exact Or.inr (List.mem_cons_of_mem _ h)

lemma cnt_blocked (n m : ℕ) (seen : List Point) (x : ℕ)
    (hn : 0 < n) (hx : x < n) (hc : Covers n seen)
    (ho : (0, 1) ∈ seen) : cnt n m seen (x, 1) = 0 := by
  induction m generalizing seen x with
  | zero => simp [cnt]
  | succ m ih =>
    by_cases hp : (x, 1) ∈ seen
    · simp [cnt, hp]
    · have hz : x ≠ 0 := by intro h; subst x; exact hp ho
      have h0 : (x, 0) ∈ seen := (hc x hx).resolve_right hp
      have hR : step n 2 (x, 1) true = ((x + 1) % n, 1) := by simp [step]
      have hU : step n 2 (x, 1) false = (x, 0) := by simp [step]
      rw [cnt_fresh n m seen (x, 1) hp, hR, hU]
      rw [ih _ _ (Nat.mod_lt _ hn) (covers_cons hc _) (by simp [ho])]
      rw [cnt_visited n m _ (x, 0) (by simp [h0]) (by simp [hz])]

def Past (x : ℕ) (seen : List Point) : Prop :=
  (∀ p ∈ seen, p.1 < x) ∧
  ∀ j < x, (j, 0) ∈ seen ∨ (j, 1) ∈ seen

lemma past_not_mem {x y : ℕ} {seen : List Point} (h : Past x seen) :
    (x, y) ∉ seen := by
  intro hp
  have := h.1 (x, y) hp
  omega

lemma past_succ {x y : ℕ} {seen : List Point} (h : Past x seen) (hy : y < 2) :
    Past (x + 1) ((x, y) :: seen) := by
  constructor
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · simp
    · have := h.1 p hp; omega
  · intro j hj
    by_cases he : j = x
    · subst j
      rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl <;> simp
    · rcases h.2 j (by omega) with h0 | h1
      · exact Or.inl (by simp [h0])
      · exact Or.inr (by simp [h1])

lemma past_cons {x : ℕ} {seen : List Point} (h : Past x seen) (p : Point)
    (hp : p.1 < x) : Past x (p :: seen) := by
  constructor
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact h.1 q hq
  · intro j hj
    rcases h.2 j hj with h0 | h1
    · exact Or.inl (by simp [h0])
    · exact Or.inr (by simp [h1])

lemma step_up (n x y : ℕ) (hy : y < 2) :
    step n 2 (x, y) false = (x, 1 - y) := by
  rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl <;> simp [step]

lemma cnt_one (n x y : ℕ) (seen : List Point) (hx : 0 < x) (hy : y < 2)
    (hp : Past x seen) :
    cnt n 1 seen (x, y) = cnt n 0 ((x, y) :: seen) ((x + 1) % n, y) := by
  have hR : step n 2 (x, y) true = ((x + 1) % n, y) := by simp [step]
  rw [cnt_fresh n 0 seen (x, y) (past_not_mem hp), hR, step_up n x y hy,
    cnt_zero_ne n _ (x, 1 - y) (by simp [Nat.ne_of_gt hx])]
  simp

lemma cnt_expand (n m x y : ℕ) (seen : List Point)
    (hx : 0 < x) (hy : y < 2) (hp : Past x seen) :
    cnt n (m + 2) seen (x, y) =
      cnt n (m + 1) ((x, y) :: seen) ((x + 1) % n, y) +
      cnt n m ((x, 1 - y) :: (x, y) :: seen) ((x + 1) % n, 1 - y) := by
  have hf : 1 - y < 2 := by omega
  have hne : 1 - y ≠ y := by omega
  have hz : (x, y) ≠ (0, 0) := by simp [Nat.ne_of_gt hx]
  have hfresh : (x, 1 - y) ∉ (x, y) :: seen := by
    simp [hne, past_not_mem hp]
  rw [show m + 2 = (m + 1) + 1 by omega, cnt_fresh n (m + 1) seen (x, y) (past_not_mem hp)]
  have hR : step n 2 (x, y) true = ((x + 1) % n, y) := by simp [step]
  rw [hR, step_up n x y hy]
  rw [cnt_fresh n m _ (x, 1 - y) hfresh]
  have hRf : step n 2 (x, 1 - y) true = ((x + 1) % n, 1 - y) := by simp [step]
  rw [hRf, step_up n x (1 - y) hf]
  have hback : 1 - (1 - y) = y := by omega
  rw [hback, cnt_visited n m _ (x, y) (by simp) hz]
  simp

/-- `choose r (a - b)`, and 0 when a < b. -/
def ch (r a b : ℕ) : ℕ := if b ≤ a then r.choose (a - b) else 0

/-- Closed form of the number of loop completions with r columns left. -/
def G (r m y : ℕ) (s : Bool) : ℕ :=
  if (y + m + r) % 2 = 0 then ch r m r + (if s then 0 else ch r m (r + 1)) else 0

lemma ch_step1 (r t b : ℕ) : ch (r + 1) (t + 2) (b + 1) = ch r (t + 1) b + ch r t b := by
  unfold ch
  by_cases h1 : b ≤ t
  · rw [if_pos (by omega), if_pos (by omega), if_pos h1]
    obtain ⟨i, rfl⟩ : ∃ i, t = b + i := ⟨t - b, by omega⟩
    rw [show b + i + 2 - (b + 1) = i + 1 by omega, show b + i + 1 - b = i + 1 by omega,
      show b + i - b = i by omega, Nat.choose_succ_succ', Nat.add_comm]
  · by_cases h2 : b = t + 1
    · rw [if_pos (by omega), if_pos (by omega), if_neg h1,
        show t + 2 - (b + 1) = 0 by omega, show t + 1 - b = 0 by omega]
      simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg h1]

lemma ch_step0 (r b : ℕ) : ch (r + 1) 1 (b + 1) = ch r 0 b := by
  unfold ch
  by_cases h : b = 0
  · subst b; simp
  · rw [if_neg (by omega), if_neg (by omega)]

lemma G_zero (r y : ℕ) (s : Bool) : G (r + 1) 0 y s = 0 := by
  simp [G, ch]

lemma G_one (r y : ℕ) (s : Bool) : G (r + 1) 1 y s = G r 0 y s := by
  unfold G
  rw [ch_step0, ch_step0]
  by_cases h : (y + 1 + (r + 1)) % 2 = 0
  · rw [if_pos h, if_pos (show (y + 0 + r) % 2 = 0 by omega)]
  · rw [if_neg h, if_neg (show ¬ (y + 0 + r) % 2 = 0 by omega)]

lemma G_step (r t y : ℕ) (s : Bool) (hy : y < 2) :
    G (r + 1) (t + 2) y s = G r (t + 1) y s + G r t (1 - y) s := by
  unfold G
  rw [ch_step1, ch_step1]
  by_cases h : (y + (t + 2) + (r + 1)) % 2 = 0
  · rw [if_pos h, if_pos (show (y + (t + 1) + r) % 2 = 0 by omega),
      if_pos (show (1 - y + t + r) % 2 = 0 by omega)]
    cases s <;> simp; omega
  · rw [if_neg h, if_neg (show ¬ (y + (t + 1) + r) % 2 = 0 by omega),
      if_neg (show ¬ (1 - y + t + r) % 2 = 0 by omega)]

lemma cnt_column (r : ℕ) : ∀ (n x m y : ℕ) (seen : List Point),
    n = x + r → 0 < x → y < 2 → Past x seen → (0, 0) ∈ seen →
    cnt n m seen (x % n, y) = G r m y (decide ((0, 1) ∈ seen)) := by
  induction r with
  | zero =>
    intro n x m y seen hn hx hy hp ho
    have hxn : x % n = 0 := by rw [hn, Nat.add_zero, Nat.mod_self]
    have hnpos : 0 < n := by omega
    have hc : Covers n seen := by
      intro j hj; exact hp.2 j (by omega)
    rw [hxn]
    rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl
    · rw [cnt_origin n m seen ho]
      rcases m with _ | _ | m <;> simp [G, ch]
    · by_cases hv : (0, 1) ∈ seen
      · rw [cnt_visited n m seen (0, 1) hv (by decide)]
        rcases m with _ | _ | m <;> simp [G, ch, hv]
      · rcases m with _ | t
        · simp [cnt, G]
        · rw [cnt_fresh n t seen (0, 1) hv]
          have hR : step n 2 (0, 1) true = (1 % n, 1) := by simp [step]
          have hU : step n 2 (0, 1) false = (0, 0) := by simp [step]
          rw [hR, hU, cnt_blocked n t _ (1 % n) hnpos (Nat.mod_lt _ hnpos)
            (covers_cons hc _) (by simp), cnt_origin n t _ (by simp [ho])]
          rcases t with _ | _ | t <;> simp [G, ch, hv]
  | succ r ih =>
    intro n x m y seen hn hx hy hp ho
    have hxn : x < n := by omega
    rw [Nat.mod_eq_of_lt hxn]
    have hx0 : x ≠ 0 := by omega
    have hz : (x, y) ≠ (0, 0) := by simp [hx0]
    have hs1 : decide ((0, 1) ∈ (x, y) :: seen) = decide ((0, 1) ∈ seen) := by
      simp [Ne.symm hx0]
    have hs2 : decide ((0, 1) ∈ (x, 1 - y) :: (x, y) :: seen) =
        decide ((0, 1) ∈ seen) := by
      simp [Ne.symm hx0]
    match m with
    | 0 => rw [cnt_zero_ne n seen _ hz, G_zero]
    | 1 =>
      rw [cnt_one n x y seen hx hy hp, ih n (x + 1) 0 y _ (by omega) (by omega) hy
        (past_succ hp hy) (by simp [ho]), hs1, G_one r y _]
    | t + 2 =>
      rw [cnt_expand n t x y seen hx hy hp, ih n (x + 1) (t + 1) y _ (by omega) (by omega) hy
        (past_succ hp hy) (by simp [ho]), ih n (x + 1) t (1 - y) _ (by omega) (by omega)
        (by omega) (past_cons (past_succ hp hy) _ (by simp)) (by simp [ho]), hs1, hs2,
        G_step r t y _ hy]

lemma cnt_top (n t : ℕ) (hn : 2 ≤ n) :
    cnt n (t + 2) [] (0, 0) =
      G (n - 1) (t + 1) 0 false + (G (n - 1) t 1 true + if t = 0 then 1 else 0) := by
  rw [cnt_fresh n (t + 1) [] (0, 0) (by simp)]
  have hR : step n 2 (0, 0) true = (1 % n, 0) := by simp [step]
  have hU : step n 2 (0, 0) false = (0, 1) := by simp [step]
  rw [hR, hU, cnt_fresh n t [(0, 0)] (0, 1) (by simp)]
  have hR' : step n 2 (0, 1) true = (1 % n, 1) := by simp [step]
  have hU' : step n 2 (0, 1) false = (0, 0) := by simp [step]
  rw [hR', hU', cnt_origin n t _ (by simp)]
  have hp : Past 1 [(0, 0)] := by
    constructor
    · simp
    · intro j hj
      have : j = 0 := by omega
      subst j; simp
  have hp2 : Past 1 [(0, 1), (0, 0)] := past_cons hp (0, 1) (by simp)
  rw [cnt_column (n - 1) n 1 (t + 1) 0 [(0, 0)] (by omega) (by omega) (by omega) hp (by simp),
    cnt_column (n - 1) n 1 t 1 [(0, 1), (0, 0)] (by omega) (by omega) (by omega) hp2 (by simp)]
  simp

lemma G_A (r m : ℕ) (hm : m = 2 * r + 1) (hr : r % 2 = 1) : G r m 0 false = 1 := by
  subst hm
  unfold G ch
  rw [if_pos (show (0 + (2 * r + 1) + r) % 2 = 0 by omega),
    if_pos (show r ≤ 2 * r + 1 by omega), if_pos (show r + 1 ≤ 2 * r + 1 by omega),
    show 2 * r + 1 - r = r + 1 by omega, show 2 * r + 1 - (r + 1) = r by omega,
    Nat.choose_succ_self, Nat.choose_self]
  simp

lemma G_B (r m : ℕ) (hm : m = 2 * r) (hr : r % 2 = 1) : G r m 1 true = 1 := by
  subst hm
  unfold G ch
  rw [if_pos (show (1 + 2 * r + r) % 2 = 0 by omega), if_pos (show r ≤ 2 * r by omega),
    show 2 * r - r = r by omega, Nat.choose_self]
  simp

lemma G_C (r m : ℕ) (hm : m = 2 * r + 1) (hr : r % 2 = 0) : G r m 0 false = 0 := by
  subst hm
  unfold G
  rw [if_neg (by omega)]

lemma G_D (r m : ℕ) (hm : m = 2 * r) (hr : r % 2 = 0) : G r m 1 true = 0 := by
  subst hm
  unfold G
  rw [if_neg (by omega)]

lemma G_E (s m : ℕ) (hm : m = 2 * s + 2) (hr : s % 2 = 1) : G (s + 1) m 0 false = s + 2 := by
  subst hm
  unfold G ch
  rw [if_pos (show (0 + (2 * s + 2) + (s + 1)) % 2 = 0 by omega),
    if_pos (show s + 1 ≤ 2 * s + 2 by omega), if_pos (show s + 1 + 1 ≤ 2 * s + 2 by omega),
    show 2 * s + 2 - (s + 1) = s + 1 by omega, show 2 * s + 2 - (s + 1 + 1) = s by omega,
    Nat.choose_self, Nat.choose_succ_self_right]
  simp
  omega

lemma G_F (s m : ℕ) (hm : m = 2 * s + 1) (hr : s % 2 = 1) : G (s + 1) m 1 true = s + 1 := by
  subst hm
  unfold G ch
  rw [if_pos (show (1 + (2 * s + 1) + (s + 1)) % 2 = 0 by omega),
    if_pos (show s + 1 ≤ 2 * s + 1 by omega), show 2 * s + 1 - (s + 1) = s by omega,
    Nat.choose_succ_self_right]
  simp

lemma upto_len (N : ℕ) (w : List Bool) (hw : w ∈ (List.range (N + 1)).flatMap words) :
    w.length ≤ N := by
  rw [List.mem_flatMap] at hw
  obtain ⟨j, hj, hw⟩ := hw
  rw [words_len hw]
  have := List.mem_range.mp hj
  omega

lemma count_upto (q : List Bool → Bool) (N : ℕ) : ∀ L : ℕ, L ≤ N →
    ((List.range (N + 1)).flatMap words).countP (fun w => decide (w.length = L) && q w) =
      (words L).countP q := by
  induction N with
  | zero =>
    intro L hL
    have hL0 : L = 0 := by omega
    subst hL0
    simp [words]
  | succ N ih =>
    intro L hL
    rw [List.range_succ, List.flatMap_append, List.countP_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases h : L ≤ N
    · rw [ih L h]
      have h0 : (words (N + 1)).countP (fun w => decide (w.length = L) && q w) = 0 := by
        rw [List.countP_eq_zero]
        intro w hw
        have := words_len hw
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro h'
        omega
      omega
    · have hL' : L = N + 1 := by omega
      subst hL'
      have h0 : ((List.range (N + 1)).flatMap words).countP
          (fun w => decide (w.length = N + 1) && q w) = 0 := by
        rw [List.countP_eq_zero]
        intro w hw
        have := upto_len N w hw
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro h'
        omega
      rw [h0, zero_add]
      apply List.countP_congr
      intro w hw
      simp [words_len hw]

lemma countLen (n k L : ℕ) (hL : L ≤ n * k) :
    (loops n k).countP (fun w => decide (w.length = L)) =
      (words L).countP (fun w => decide (IsLoop n k w)) := by
  unfold loops
  rw [List.countP_filter]
  exact count_upto _ (n * k) L hL

lemma loops_len (n k : ℕ) (w : List Bool) (hw : w ∈ loops n k) : w.length ≤ n * k := by
  unfold loops at hw
  exact upto_len (n * k) w (List.mem_filter.mp hw).1

lemma foldr_max_le (l : List ℕ) (M : ℕ) (h : ∀ x ∈ l, x ≤ M) : l.foldr max 0 ≤ M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

lemma le_foldr_max (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

lemma T_eq (n k M : ℕ) (h1 : ∀ w ∈ loops n k, w.length ≤ M)
    (h2 : 0 < (loops n k).countP (fun w => decide (w.length = M))) :
    T n k = (loops n k).countP (fun w => decide (w.length = M)) := by
  have hM : maxLen n k = M := by
    obtain ⟨w, hw, hwl⟩ := List.countP_pos_iff.mp h2
    simp only [decide_eq_true_eq] at hwl
    apply le_antisymm
    · apply foldr_max_le
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      exact h1 v hv
    · rw [← hwl]
      exact le_foldr_max _ _ (List.mem_map_of_mem hw)
  unfold T
  rw [hM]

theorem result :
    (∀ n : ℕ, 1 ≤ n → T (2 * n) 2 = 2) ∧
    (∀ n : ℕ, 1 ≤ n → T (2 * n + 1) 2 = 4 * n + 1) := by
  constructor
  · intro n hn
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    have hc : (loops (2 * (d + 1)) 2).countP (fun w => decide (w.length = 4 * d + 4)) = 2 := by
      rw [countLen _ _ _ (by omega), ← cnt_loops _ _ (by omega),
        show 4 * d + 4 = (4 * d + 2) + 2 by omega, cnt_top _ _ (by omega),
        show 2 * (d + 1) - 1 = 2 * d + 1 by omega,
        G_A (2 * d + 1) (4 * d + 2 + 1) (by omega) (by omega),
        G_B (2 * d + 1) (4 * d + 2) (by omega) (by omega)]
      simp
    rw [T_eq _ _ (4 * d + 4) (fun w hw => by have := loops_len _ _ w hw; omega) (by omega), hc]
  · intro n hn
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    have hc0 : (loops (2 * (d + 1) + 1) 2).countP
        (fun w => decide (w.length = 4 * d + 6)) = 0 := by
      rw [countLen _ _ _ (by omega), ← cnt_loops _ _ (by omega),
        show 4 * d + 6 = (4 * d + 4) + 2 by omega, cnt_top _ _ (by omega),
        show 2 * (d + 1) + 1 - 1 = 2 * d + 2 by omega,
        G_C (2 * d + 2) (4 * d + 4 + 1) (by omega) (by omega),
        G_D (2 * d + 2) (4 * d + 4) (by omega) (by omega)]
      simp
    have hc : (loops (2 * (d + 1) + 1) 2).countP
        (fun w => decide (w.length = 4 * d + 5)) = 4 * (d + 1) + 1 := by
      rw [countLen _ _ _ (by omega), ← cnt_loops _ _ (by omega),
        show 4 * d + 5 = (4 * d + 3) + 2 by omega, cnt_top _ _ (by omega),
        show 2 * (d + 1) + 1 - 1 = (2 * d + 1) + 1 by omega,
        G_E (2 * d + 1) (4 * d + 3 + 1) (by omega) (by omega),
        G_F (2 * d + 1) (4 * d + 3) (by omega) (by omega)]
      simp
      omega
    have hle : ∀ w ∈ loops (2 * (d + 1) + 1) 2, w.length ≤ 4 * d + 5 := by
      intro w hw
      have h1 := loops_len _ _ w hw
      have h2 := (List.countP_eq_zero.mp hc0) w hw
      simp only [decide_eq_true_eq] at h2
      omega
    rw [T_eq _ _ (4 * d + 5) hle (by omega), hc]

end TorusMax

theorem OMA.solution : type_of% @OMA.S_oeis_a324605.main := by
  exact TorusMax.result
