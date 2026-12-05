import OMAStatements.S_oeis_a232640
import Mathlib

namespace OMA.P_oeis_a232640

open OMA.S_oeis_a232640

instance decP : DecidablePred NoAdjacentZeros := fun m => by
  unfold NoAdjacentZeros; infer_instance

/-! ### The recurrence of A135533 -/

theorem f_one : A135533 1 = 1 := by rw [A135533]

theorem f_unfold (n : ℕ) (h : 2 ≤ n) :
    A135533 n = if n % 2 = 0 then A135533 (n / 2) + 1 else 2 * A135533 (n / 2) + 1 := by
  match n, h with
  | n + 2, _ => rw [A135533]

theorem f_even (m : ℕ) (hm : 1 ≤ m) : A135533 (2 * m) = A135533 m + 1 := by
  rw [f_unfold (2 * m) (by omega)]
  have h1 : 2 * m % 2 = 0 := by omega
  have h2 : 2 * m / 2 = m := by omega
  rw [if_pos h1, h2]

theorem f_odd (m : ℕ) (hm : 1 ≤ m) : A135533 (2 * m + 1) = 2 * A135533 m + 1 := by
  rw [f_unfold (2 * m + 1) (by omega)]
  have h1 : ¬ (2 * m + 1) % 2 = 0 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [if_neg h1, h2]

theorem f_pos : ∀ m : ℕ, 1 ≤ m → 1 ≤ A135533 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.lt_or_ge m 2 with h | h
    · have : m = 1 := by omega
      subst this; rw [f_one]
    · rw [f_unfold m h]
      split <;> omega

theorem f_ge_two (m : ℕ) (h : 2 ≤ m) : 2 ≤ A135533 m := by
  have := f_pos (m / 2) (by omega)
  rw [f_unfold m h]
  split <;> omega

theorem f_odd_of_odd (m : ℕ) (h : m % 2 = 1) : A135533 m % 2 = 1 := by
  rcases Nat.lt_or_ge m 2 with h2 | h2
  · have : m = 1 := by omega
    subst this; rw [f_one]
  · rw [f_unfold m h2, if_neg (by omega)]; omega

/-! ### The predicate -/

theorem P_zero : NoAdjacentZeros 0 := by
  unfold NoAdjacentZeros; simp

theorem P_iff (x : ℕ) (hx : 1 ≤ x) :
    NoAdjacentZeros x ↔ (x % 4 ≠ 0 ∧ NoAdjacentZeros (x / 2)) := by
  unfold NoAdjacentZeros
  have key : ([0, 0] <+: (x % 2) :: Nat.digits 2 (x / 2)) ↔ x % 4 = 0 := by
    rw [List.cons_prefix_cons]
    rcases Nat.eq_zero_or_pos (x / 2) with h | h
    · rw [h]; simp; omega
    · rw [Nat.digits_def' (by norm_num) h, List.cons_prefix_cons]
      simp; omega
  rw [Nat.digits_def' (by norm_num) hx, List.infix_cons_iff, key]
  tauto

theorem P_odd (m : ℕ) : NoAdjacentZeros (2 * m + 1) ↔ NoAdjacentZeros m := by
  rw [P_iff (2 * m + 1) (by omega)]
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h2]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨by omega, h⟩

theorem P_even (m : ℕ) (hm : 1 ≤ m) :
    NoAdjacentZeros (2 * m) ↔ (NoAdjacentZeros m ∧ m % 2 = 1) := by
  rw [P_iff (2 * m) (by omega)]
  have h2 : 2 * m / 2 = m := by omega
  rw [h2]
  constructor
  · exact fun h => ⟨h.2, by omega⟩
  · exact fun h => ⟨by omega, h.1⟩

theorem P_one : NoAdjacentZeros 1 := (P_odd 0).2 P_zero

theorem P_ones : ∀ k : ℕ, NoAdjacentZeros (2 ^ k - 1)
  | 0 => by simpa using P_zero
  | k + 1 => by
    have h : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      have := Nat.one_le_two_pow (n := k)
      rw [pow_succ]; omega
    rw [h, P_odd]; exact P_ones k

/-! ### Parity and injectivity -/

theorem f_parity (x : ℕ) (hP : NoAdjacentZeros x) (hx : 2 ≤ x) : A135533 x % 2 = x % 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · have hx2 : x = 2 * (x / 2) := by omega
    rw [hx2] at hP
    rw [P_even _ (by omega)] at hP
    rcases Nat.lt_or_ge (x / 2) 2 with h1 | h1
    · have h3 : x = 2 * 1 := by omega
      rw [h3, f_even 1 le_rfl, f_one]
    · have := f_odd_of_odd (x / 2) hP.2
      rw [hx2, f_even _ (by omega)]; omega
  · rw [f_odd_of_odd x h, h]

theorem f_inj : ∀ x y : ℕ, NoAdjacentZeros x → NoAdjacentZeros y → 1 ≤ x → 1 ≤ y →
    A135533 x = A135533 y → x = y := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y hPx hPy hx hy hf
    rcases Nat.lt_or_ge x 2 with h | h
    · have hx1 : x = 1 := by omega
      subst hx1
      rcases Nat.lt_or_ge y 2 with h' | h'
      · omega
      · have := f_ge_two y h'
        rw [f_one] at hf; omega
    · rcases Nat.lt_or_ge y 2 with h' | h'
      · have hy1 : y = 1 := by omega
        subst hy1
        have := f_ge_two x h
        rw [f_one] at hf; omega
      · have px := f_parity x hPx h
        have py := f_parity y hPy h'
        rcases Nat.mod_two_eq_zero_or_one x with hx0 | hx1
        · have ex : x = 2 * (x / 2) := by omega
          have ey : y = 2 * (y / 2) := by omega
          rw [ex] at hPx hf
          rw [ey] at hPy hf
          rw [P_even _ (by omega)] at hPx hPy
          rw [f_even _ (by omega), f_even _ (by omega)] at hf
          have := ih (x / 2) (by omega) (y / 2) hPx.1 hPy.1 (by omega) (by omega) (by omega)
          omega
        · have ex : x = 2 * (x / 2) + 1 := by omega
          have ey : y = 2 * (y / 2) + 1 := by omega
          rw [ex] at hPx hf
          rw [ey] at hPy hf
          rw [P_odd] at hPx hPy
          rw [f_odd _ (by omega), f_odd _ (by omega)] at hf
          have := ih (x / 2) (by omega) (y / 2) hPx hPy (by omega) (by omega) (by omega)
          omega

/-! ### A value f j + 2 with j odd already occurs one level up at most -/

theorem plus_two : ∀ j : ℕ, j % 2 = 1 → NoAdjacentZeros j → ∀ k : ℕ, j < 2 ^ k →
    ∃ j', NoAdjacentZeros j' ∧ 1 ≤ j' ∧ j' < 2 ^ (k + 1) ∧ A135533 j' = A135533 j + 2 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hodd hP k hk
    rcases Nat.lt_or_ge j 2 with h | h
    · have hj : j = 1 := by omega
      subst hj
      refine ⟨2 * 1 + 1, (P_odd 1).2 P_one, by omega, ?_, ?_⟩
      · rcases k with _ | k
        · simp at hk
        · have := Nat.one_le_two_pow (n := k)
          rw [pow_succ, pow_succ]; omega
      · rw [f_odd 1 le_rfl, f_one]
    · have ej : j = 2 * (j / 2) + 1 := by omega
      have hi1 : 1 ≤ j / 2 := by omega
      have hPi : NoAdjacentZeros (j / 2) := by
        rw [ej] at hP; exact (P_odd _).1 hP
      have fj : A135533 j = 2 * A135533 (j / 2) + 1 := by
        conv_lhs => rw [ej]
        exact f_odd _ hi1
      rcases Nat.mod_two_eq_zero_or_one (j / 2) with hi | hi
      · -- j / 2 even
        have ei : j / 2 = 2 * (j / 2 / 2) := by omega
        have hh1 : 1 ≤ j / 2 / 2 := by omega
        have hPh : NoAdjacentZeros (j / 2 / 2) ∧ j / 2 / 2 % 2 = 1 := by
          rw [ei] at hPi; exact (P_even _ hh1).1 hPi
        have fi : A135533 (j / 2) = A135533 (j / 2 / 2) + 1 := by
          conv_lhs => rw [ei]
          exact f_even _ hh1
        rcases k with _ | _ | k
        · simp at hk; omega
        · simp at hk; omega
        · have hk4 : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by rw [pow_succ, pow_succ]; omega
          obtain ⟨h', hP', h1', hlt', hf'⟩ :=
            ih (j / 2 / 2) (by omega) hPh.2 hPh.1 k (by omega)
          refine ⟨2 * h' + 1, (P_odd _).2 hP', by omega, ?_, ?_⟩
          · have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; omega
            have e2 : 2 ^ (k + 1 + 1 + 1) = 8 * 2 ^ k := by rw [pow_succ, hk4]; omega
            omega
          · rw [f_odd _ h1', hf', fj, fi]; omega
      · -- j / 2 odd
        have hP2 : NoAdjacentZeros (2 * (j / 2)) := (P_even _ hi1).2 ⟨hPi, hi⟩
        refine ⟨2 * (2 * (j / 2)) + 1, (P_odd _).2 hP2, by omega, ?_, ?_⟩
        · have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; omega
          omega
        · rw [f_odd _ (by omega), f_even _ hi1, fj]; omega

/-! ### Lists -/

/-- The numbers of bit length k + 1 with no adjacent zeros, increasing. -/
def Lk (k : ℕ) : List ℕ := (List.range' (2 ^ k) (2 ^ k)).filter (fun m => decide (NoAdjacentZeros m))

/-- The positive numbers below 2 ^ k with no adjacent zeros, increasing. -/
def Tk (k : ℕ) : List ℕ := (List.range' 1 (2 ^ k - 1)).filter (fun m => decide (NoAdjacentZeros m))

theorem mem_Lk {k m : ℕ} : m ∈ Lk k ↔ (2 ^ k ≤ m ∧ m < 2 ^ (k + 1)) ∧ NoAdjacentZeros m := by
  unfold Lk
  rw [List.mem_filter, List.mem_range'_1, pow_succ]
  simp
  intro _ _; omega

theorem mem_Tk {k m : ℕ} : m ∈ Tk k ↔ (1 ≤ m ∧ m < 2 ^ k) ∧ NoAdjacentZeros m := by
  unfold Tk
  have := Nat.one_le_two_pow (n := k)
  rw [List.mem_filter, List.mem_range'_1]
  simp
  intro _ _; omega

theorem Tk_succ (k : ℕ) : Tk (k + 1) = Tk k ++ Lk k := by
  unfold Tk Lk
  have := Nat.one_le_two_pow (n := k)
  have e : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by rw [pow_succ]; omega
  have e2 : List.range' (2 ^ k) (2 ^ k) = List.range' (1 + (2 ^ k - 1)) (2 ^ k) := by
    congr 1; omega
  rw [e, ← List.filter_append, e2, List.range'_append_1]

theorem range_filter (k : ℕ) :
    (List.range (2 ^ k)).filter (fun m => decide (NoAdjacentZeros m)) = 0 :: Tk k := by
  unfold Tk
  have := Nat.one_le_two_pow (n := k)
  have e : 2 ^ k = (2 ^ k - 1) + 1 := by omega
  rw [List.range_eq_range']
  conv_lhs => rw [e, List.range'_succ]
  simp [P_zero]

theorem Lk_pos (k : ℕ) : 1 ≤ (Lk k).length := by
  have h : 2 ^ (k + 1) - 1 ∈ Lk k := by
    rw [mem_Lk]
    have := Nat.one_le_two_pow (n := k)
    refine ⟨?_, P_ones (k + 1)⟩
    rw [pow_succ]; omega
  exact List.length_pos_of_mem h

theorem range'_double : ∀ (n a : ℕ),
    List.range' (2 * a) (2 * n) = (List.range' a n).flatMap (fun m => [2 * m, 2 * m + 1])
  | 0, a => by simp
  | n + 1, a => by
    have e : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    rw [e, List.range'_succ, List.range'_succ, List.range'_succ, List.flatMap_cons]
    have e2 : 2 * a + 1 + 1 = 2 * (a + 1) := by omega
    rw [e2, range'_double n (a + 1)]
    rfl

theorem flatMap_filter_congr {α β : Type} (p : α → Bool) (q : β → Bool) (g h : α → List β) :
    ∀ (l : List α), (∀ m ∈ l, (if p m then (g m).filter q else []) = h m) →
      ((l.filter p).flatMap g).filter q = l.flatMap h
  | [], _ => by simp
  | x :: l, H => by
    have ih := flatMap_filter_congr p q g h l (fun m hm => H m (List.mem_cons_of_mem _ hm))
    have hx := H x List.mem_cons_self
    rw [List.flatMap_cons, ← ih, ← hx]
    by_cases hp : p x
    · simp [hp]
    · simp [hp]

/-- Filtering the children by not yet seen gives the next level. -/
theorem filter_children (k : ℕ) :
    (((Lk k).flatMap (fun m => [2 * m, 2 * m + 1])).filter
      (fun y => decide (A135533 y ∉ (Tk (k + 1)).map A135533))) = Lk (k + 1) := by
  have hL : Lk (k + 1) = (List.range' (2 ^ k) (2 ^ k)).flatMap
      (fun m => ([2 * m, 2 * m + 1]).filter (fun y => decide (NoAdjacentZeros y))) := by
    unfold Lk
    have e : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; omega
    rw [e, range'_double, List.filter_flatMap]
  rw [hL]
  unfold Lk
  apply flatMap_filter_congr
  intro m hm
  rw [List.mem_range'_1] at hm
  have hpow := Nat.one_le_two_pow (n := k)
  have hm1 : 1 ≤ m := by omega
  have e : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; omega
  by_cases hP : NoAdjacentZeros m
  · have hnew : ∀ y, NoAdjacentZeros y → 2 ^ (k + 1) ≤ y →
        A135533 y ∉ (Tk (k + 1)).map A135533 := by
      intro y hy hge hmem
      rw [List.mem_map] at hmem
      obtain ⟨t, ht, hft⟩ := hmem
      rw [mem_Tk] at ht
      have := f_inj t y ht.2 hy ht.1.1 (by omega) hft
      omega
    have hodd : NoAdjacentZeros (2 * m + 1) := (P_odd m).2 hP
    have h1 : A135533 (2 * m + 1) ∉ (Tk (k + 1)).map A135533 := hnew _ hodd (by omega)
    by_cases hmo : m % 2 = 1
    · have heven : NoAdjacentZeros (2 * m) := (P_even m hm1).2 ⟨hP, hmo⟩
      have h0 : A135533 (2 * m) ∉ (Tk (k + 1)).map A135533 := hnew _ heven (by omega)
      have h0' : ∀ x ∈ Tk (k + 1), ¬A135533 x = A135533 (2 * m) := by simpa using h0
      have h1' : ∀ x ∈ Tk (k + 1), ¬A135533 x = A135533 (2 * m + 1) := by simpa using h1
      simp only [List.filter_cons, List.filter_nil, List.mem_map, not_exists, not_and, hP, hodd,
        heven, decide_true, if_true]
      rw [decide_eq_true h0', decide_eq_true h1']
      simp
    · have heven : ¬ NoAdjacentZeros (2 * m) := fun hc => hmo ((P_even m hm1).1 hc).2
      have h0 : A135533 (2 * m) ∈ (Tk (k + 1)).map A135533 := by
        have em : m = 2 * (m / 2) := by omega
        have hj1 : 1 ≤ m / 2 := by omega
        have hPj : NoAdjacentZeros (m / 2) ∧ m / 2 % 2 = 1 := by
          rw [em] at hP; exact (P_even _ hj1).1 hP
        obtain ⟨j', hP', h1', hlt', hf'⟩ := plus_two (m / 2) hPj.2 hPj.1 k (by omega)
        rw [List.mem_map]
        refine ⟨j', mem_Tk.2 ⟨⟨h1', hlt'⟩, hP'⟩, ?_⟩
        rw [hf', f_even m hm1]
        conv_rhs => rw [em]
        rw [f_even _ hj1]
      have h0' : ¬ ∀ x ∈ Tk (k + 1), ¬A135533 x = A135533 (2 * m) := by
        intro hc
        rw [List.mem_map] at h0
        obtain ⟨t, ht, hft⟩ := h0
        exact hc t ht hft
      have h1' : ∀ x ∈ Tk (k + 1), ¬A135533 x = A135533 (2 * m + 1) := by simpa using h1
      simp only [List.filter_cons, List.filter_nil, List.mem_map, not_exists, not_and, hP, hodd,
        heven, decide_true, decide_false, if_true]
      rw [decide_eq_false h0', decide_eq_true h1']
      simp
  · have hodd : ¬ NoAdjacentZeros (2 * m + 1) := fun hc => hP ((P_odd m).1 hc)
    have heven : ¬ NoAdjacentZeros (2 * m) := fun hc => hP ((P_even m hm1).1 hc).1
    simp [hP, hodd, heven]

/-! ### Deleting duplicates as they occur -/

theorem foldl_addNew (seen : List ℕ) : ∀ (cs acc : List ℕ),
    (acc ++ cs.filter (fun c => decide (c ∉ seen))).Nodup →
    cs.foldl (addNew seen) acc = acc ++ cs.filter (fun c => decide (c ∉ seen))
  | [], acc, _ => by simp
  | c :: cs, acc, h => by
    rw [List.foldl_cons]
    by_cases hc : c ∈ seen
    · have e : addNew seen acc c = acc := by simp [addNew, hc]
      have hfil : (c :: cs).filter (fun c => decide (c ∉ seen))
          = cs.filter (fun c => decide (c ∉ seen)) := by simp [hc]
      rw [hfil] at h ⊢
      rw [e]; exact foldl_addNew seen cs acc h
    · have hfil : (c :: cs).filter (fun c => decide (c ∉ seen))
          = c :: cs.filter (fun c => decide (c ∉ seen)) := by simp [hc]
      rw [hfil] at h ⊢
      have hca : c ∉ acc := by
        have h2 := (List.nodup_cons.1 (List.nodup_middle.1 h)).1
        exact fun hx => h2 (List.mem_append_left _ hx)
      have e : addNew seen acc c = acc ++ [c] := by simp [addNew, hc, hca]
      rw [e, foldl_addNew seen cs (acc ++ [c]) (by simpa using h)]
      simp

theorem nextGen_eq (k : ℕ) :
    nextGen ((Tk k).map A135533 ++ (Lk k).map A135533) ((Lk k).map A135533)
      = (Lk (k + 1)).map A135533 := by
  unfold nextGen
  rw [← List.map_append, ← Tk_succ]
  have hc : ((Lk k).map A135533).flatMap (fun x => [x + 1, 2 * x + 1])
      = ((Lk k).flatMap (fun m => [2 * m, 2 * m + 1])).map A135533 := by
    rw [List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr
    intro m hm
    rw [mem_Lk] at hm
    have hpow := Nat.one_le_two_pow (n := k)
    have hm1 : 1 ≤ m := by omega
    simp [f_even m hm1, f_odd m hm1]
  have hfil : (((Lk k).flatMap (fun m => [2 * m, 2 * m + 1])).map A135533).filter
      (fun c => decide (c ∉ (Tk (k + 1)).map A135533)) = (Lk (k + 1)).map A135533 := by
    rw [List.filter_map, ← filter_children k]
    rfl
  rw [hc, foldl_addNew, hfil, List.nil_append]
  rw [hfil, List.nil_append]
  apply List.Nodup.map_on
  · intro x hx y hy hxy
    rw [mem_Lk] at hx hy
    have hpow := Nat.one_le_two_pow (n := k + 1)
    exact f_inj x y hx.2 hy.2 (by omega) (by omega) hxy
  · unfold Lk
    exact List.Nodup.filter _ List.nodup_range'

/-! ### Indexing -/

theorem nth_lemma : ∀ (N i x : ℕ),
    ((List.range N).filter (fun m => decide (NoAdjacentZeros m)))[i]? = some x →
    x = Nat.nth NoAdjacentZeros i
  | 0, i, x => by simp
  | N + 1, i, x => by
    intro h
    rw [List.range_succ, List.filter_append] at h
    rcases Nat.lt_or_ge i ((List.range N).filter (fun m => decide (NoAdjacentZeros m))).length
      with hi | hi
    · rw [List.getElem?_append_left hi] at h
      exact nth_lemma N i x h
    · rw [List.getElem?_append_right hi] at h
      have hcount : Nat.count NoAdjacentZeros N
          = ((List.range N).filter (fun m => decide (NoAdjacentZeros m))).length := by
        rw [Nat.count, List.countP_eq_length_filter]
      by_cases hP : NoAdjacentZeros N
      · have hf : [N].filter (fun m => decide (NoAdjacentZeros m)) = [N] := by
          simp [hP]
        rw [hf] at h
        have h0 : i - ((List.range N).filter (fun m => decide (NoAdjacentZeros m))).length = 0 := by
          by_contra hne
          rw [List.getElem?_eq_none (by simp; omega)] at h
          exact absurd h (by simp)
        rw [h0] at h
        have hx : x = N := by simpa using h.symm
        have hi' : i = Nat.count NoAdjacentZeros N := by omega
        rw [hx, hi', Nat.nth_count hP]
      · have hf : [N].filter (fun m => decide (NoAdjacentZeros m)) = [] := by
          simp [hP]
        rw [hf] at h
        simp at h

theorem term_eq : ∀ (F k i : ℕ), i < F →
    term F ((Tk k).map A135533) ((Lk k).map A135533) i
      = A135533 (Nat.nth NoAdjacentZeros ((Tk k).length + i + 1))
  | 0, k, i => by intro h; omega
  | F + 1, k, i => by
    intro h
    rw [term]
    by_cases hi : i < ((Lk k).map A135533).length
    · rw [if_pos hi]
      rw [List.length_map] at hi
      have hget : ((List.range (2 ^ (k + 1))).filter (fun m => decide (NoAdjacentZeros m)))[
          (Tk k).length + i + 1]? = some ((Lk k)[i]) := by
        rw [range_filter, Tk_succ, List.getElem?_cons_succ,
          List.getElem?_append_right (by omega)]
        have e : (Tk k).length + i - (Tk k).length = i := by omega
        rw [e]
        exact List.getElem?_eq_getElem hi
      rw [← nth_lemma _ _ _ hget]
      simp [List.getD_eq_getElem?_getD, hi]
    · rw [if_neg hi, nextGen_eq, ← List.map_append, ← Tk_succ]
      rw [List.length_map] at hi ⊢
      have hpos := Lk_pos k
      rw [term_eq F (k + 1) (i - (Lk k).length) (by omega)]
      have hl : (Tk (k + 1)).length = (Tk k).length + (Lk k).length := by
        rw [Tk_succ, List.length_append]
      rw [hl]
      congr 2
      omega

theorem main_proof : ∀ n : ℕ, 0 < n → a n = A135533 (A003754 (n + 1)) := by
  intro n hn
  have hT : Tk 0 = [] := by simp [Tk]
  have hL : Lk 0 = [1] := by
    unfold Lk
    simp [P_one]
  have h := term_eq n 0 (n - 1) (by omega)
  rw [hT, hL] at h
  simp only [List.map_nil, List.map_cons, f_one, List.length_nil] at h
  unfold a A003754
  rw [h]
  congr 2
  omega

end OMA.P_oeis_a232640

theorem OMA.solution : type_of% @OMA.S_oeis_a232640.main := OMA.P_oeis_a232640.main_proof
