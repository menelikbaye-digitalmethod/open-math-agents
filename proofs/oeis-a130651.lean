import OMAStatements.S_oeis_a130651

/-!
Proof of Kotesovec's closed form and of Barker's g.f. for A130651 (1/16 of the number of
permutations of 0..n with exactly 3 maxima).

1. `mcB up w` counts the maxima of a word recursively, `up` saying whether the first letter is
   larger than the letter before it; `numMax w = mcB true w` (`numMax_mcB`).
2. Inserting a letter `N` larger than all letters of a word `l` (with distinct neighbours) in the
   `l.length + 1` possible places gives `2 * c` words with `c` maxima and `l.length + 1 - 2 * c`
   words with `c + 1` maxima, where `c = mcB true l` (`ins_count`). This comes from the explicit
   list `tvl` of the numbers of maxima after insertion (`tvl_eq`, `tvl_spec`).
3. The permutations of 0..m-1 are, up to order, `(D m).permutations'` with `D m = [m-1, ..., 0]`,
   and `permutations'` builds them by inserting the largest letter in all places. So the numbers
   `Mk m k` of permutations of `m` letters with `k` maxima satisfy
   `Mk (m+2) (k+1) = 2 (k+1) Mk (m+1) (k+1) + (m + 2 - 2k) Mk (m+1) k` (`Mk_step`).
4. Hence `Mk (m+1) 1 = 2^m`, `8 Mk (m+1) 2 = 2^(m+1) (2^(m+1) - 2(m+1))` and
   `32 Mk (m+1) 3 = 2^(m+1) (3^(m+1) - m 2^(m+2) + 2 m^2 - 3)` (`M1`, `M2`, `M3`), which is
   Kotesovec's formula for `a n = Mk (n+1) 3 / 16`; the g.f. follows by comparing coefficients.
-/

namespace OMA.Helpers

open OMA.S_oeis_a130651

/-! ### The recursive count of maxima -/

/-- The number of maxima of a word; `up` says whether its first letter is larger than the letter
before it (true also when there is none). -/
def mcB : Bool → List ℕ → ℕ
  | _, [] => 0
  | up, [_] => if up = true then 1 else 0
  | up, x :: y :: w => (if up = true ∧ y < x then 1 else 0) + mcB (decide (x < y)) (y :: w)

theorem mcB_single (up : Bool) (x : ℕ) : mcB up [x] = if up = true then 1 else 0 := rfl

theorem mcB_cons2 (up : Bool) (x y : ℕ) (w : List ℕ) :
    mcB up (x :: y :: w) =
      (if up = true ∧ y < x then 1 else 0) + mcB (decide (x < y)) (y :: w) := rfl

theorem filt_len (p : ℕ → Bool) : ∀ n : ℕ,
    ((List.range n).filter p).length = ∑ i ∈ Finset.range n, if p i = true then 1 else 0
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, filt_len p n,
      Finset.sum_range_succ]
    cases h : p n <;> simp [h]

/-- The count of maxima by positions, with the same flag as `mcB`. -/
def gcount (up : Bool) (w : List ℕ) : ℕ :=
  ∑ i ∈ Finset.range w.length, if (i = 0 → up = true) ∧ S_oeis_a130651.IsMax w i then 1 else 0

theorem numMax_eq (w : List ℕ) : numMax w = gcount true w := by
  unfold numMax gcount
  rw [filt_len]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

theorem isMax_succ (x y : ℕ) (r : List ℕ) (k : ℕ) :
    S_oeis_a130651.IsMax (x :: y :: r) (k + 1) ↔ ((k = 0 → x < y) ∧ S_oeis_a130651.IsMax (y :: r) k) := by
  unfold S_oeis_a130651.IsMax
  cases k with
  | zero => simp
  | succ k => simp

theorem gcount_cons2 (up : Bool) (x y : ℕ) (r : List ℕ) :
    gcount up (x :: y :: r) =
      gcount (decide (x < y)) (y :: r) + (if up = true ∧ y < x then 1 else 0) := by
  unfold gcount
  rw [show (x :: y :: r).length = (y :: r).length + 1 from rfl, Finset.sum_range_succ']
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_) ?_
  · simp [isMax_succ]
  · simp [S_oeis_a130651.IsMax]

theorem gcount_eq : ∀ (w : List ℕ) (up : Bool), gcount up w = mcB up w
  | [], up => by simp [gcount, mcB]
  | [x], up => by
    show (∑ i ∈ Finset.range 1,
      if (i = 0 → up = true) ∧ S_oeis_a130651.IsMax [x] i then 1 else 0) =
        if up = true then 1 else 0
    rw [Finset.sum_range_one]
    simp [S_oeis_a130651.IsMax]
  | x :: y :: r, up => by
    rw [gcount_cons2, gcount_eq (y :: r) (decide (x < y)), mcB_cons2]
    exact Nat.add_comm _ _

theorem numMax_mcB (w : List ℕ) : numMax w = mcB true w := by
  rw [numMax_eq, gcount_eq]

/-! ### Inserting a largest letter -/

/-- 1 if the first letter of the word is a maximum when it has no left neighbour, else 0. -/
def dlt : List ℕ → ℕ
  | [] => 0
  | [_] => 1
  | y :: z :: _ => if z < y then 1 else 0

theorem dlt_le : ∀ l : List ℕ, dlt l ≤ 1
  | [] => by simp [dlt]
  | [_] => by simp [dlt]
  | y :: z :: _ => by
    show (if z < y then 1 else 0) ≤ 1
    split_ifs <;> omega

theorem mcB_flag : ∀ l : List ℕ, mcB true l = mcB false l + dlt l
  | [] => rfl
  | [_] => rfl
  | y :: z :: w => by
    rw [mcB_cons2, mcB_cons2]
    show _ = _ + (if z < y then 1 else 0)
    by_cases h : z < y <;> simp [h]
    all_goals omega

/-- The numbers of maxima of the words `y :: w`, for `w` the word `ys` with a largest letter
inserted in each place, as a function of the word `y :: ys` and the flag of `y`. -/
def tvl : Bool → List ℕ → List ℕ
  | _, [] => []
  | _, [_] => [1]
  | up, y :: z :: zs =>
    (1 + mcB false (z :: zs)) ::
      (tvl (decide (y < z)) (z :: zs)).map (fun v => (if up = true ∧ z < y then 1 else 0) + v)

theorem tvl_eq (N : ℕ) : ∀ (ys : List ℕ) (y : ℕ) (up : Bool), (∀ x ∈ y :: ys, x < N) →
    (List.permutations'Aux N ys).map (fun w => mcB up (y :: w)) = tvl up (y :: ys)
  | [], y, up, h => by
    have hy : y < N := h y (by simp)
    have hy' : ¬ N < y := Nat.not_lt.mpr hy.le
    show [mcB up [y, N]] = [1]
    rw [mcB_cons2, mcB_single]
    simp [hy, hy']
  | z :: zs, y, up, h => by
    have hy : y < N := h y (by simp)
    have hz : z < N := h z (by simp)
    have hy' : ¬ N < y := Nat.not_lt.mpr hy.le
    have hz' : ¬ N < z := Nat.not_lt.mpr hz.le
    have ih := tvl_eq N zs z (decide (y < z)) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hfirst : mcB up (y :: N :: z :: zs) = 1 + mcB false (z :: zs) := by
      rw [mcB_cons2, mcB_cons2]
      simp [hy, hz, hy', hz']
    have hrest : List.map (fun w => mcB up (y :: w))
        (List.map (List.cons z) (List.permutations'Aux N zs)) =
        (tvl (decide (y < z)) (z :: zs)).map
          (fun v => (if up = true ∧ z < y then 1 else 0) + v) := by
      rw [← ih, List.map_map, List.map_map]
      exact List.map_congr_left fun w _ => mcB_cons2 up y z w
    show List.map (fun w => mcB up (y :: w))
        ((N :: z :: zs) :: List.map (List.cons z) (List.permutations'Aux N zs)) =
      (1 + mcB false (z :: zs)) ::
        (tvl (decide (y < z)) (z :: zs)).map (fun v => (if up = true ∧ z < y then 1 else 0) + v)
    rw [List.map_cons, hfirst, hrest]

theorem step_aux (L : List ℕ) (f s c' : ℕ) (hA : ∀ v ∈ L, v = c' ∨ v = c' + 1)
    (hf : f = s + c' ∨ f = s + c' + 1) :
    (∀ v ∈ f :: L.map (fun v => s + v), v = s + c' ∨ v = s + c' + 1) ∧
      (f :: L.map (fun v => s + v)).count (s + c') =
        (if f = s + c' then 1 else 0) + L.count c' := by
  have hcount : (L.map (fun v => s + v)).count (s + c') = L.count c' :=
    List.count_map_of_injective L (fun v => s + v) (fun a b hab => Nat.add_left_cancel hab) c'
  constructor
  · intro v hv
    rcases List.mem_cons.mp hv with hv | hv
    · rw [hv]
      exact hf
    · obtain ⟨u, hu, hvu⟩ := List.mem_map.mp hv
      have hvu' : v = s + u := hvu.symm
      rcases hA u hu with hu' | hu'
      · left
        omega
      · right
        omega
  · by_cases hfc : f = s + c'
    · rw [if_pos hfc, hfc, List.count_cons_self, hcount]
      omega
    · rw [if_neg hfc, List.count_cons, hcount]
      simp [hfc]

theorem tvl_spec : ∀ (l : List ℕ) (up : Bool), l ≠ [] → l.Nodup →
    (∀ v ∈ tvl up l, v = mcB up l ∨ v = mcB up l + 1) ∧
      (tvl up l).count (mcB up l) + (if up = true then dlt l else 0) = 2 * mcB up l ∧
      (tvl up l).length = l.length
  | [], _, h, _ => absurd rfl h
  | [y], up, _, _ => by
    cases up <;> simp [tvl, mcB, dlt]
  | y :: z :: zs, up, _, hch => by
    have hnd := List.nodup_cons.mp hch
    have hyz : y ≠ z := by
      intro h
      apply hnd.1
      rw [h]
      simp
    have hch' : (z :: zs).Nodup := hnd.2
    obtain ⟨i1, i2, i3⟩ := tvl_spec (z :: zs) (decide (y < z)) (by simp) hch'
    have hflag := mcB_flag (z :: zs)
    have hd := dlt_le (z :: zs)
    rcases Nat.lt_or_gt_of_ne hyz with hlt | hgt
    · have e1 : decide (y < z) = true := decide_eq_true hlt
      have es : (if up = true ∧ z < y then 1 else 0) = 0 :=
        if_neg (fun h => Nat.lt_asymm hlt h.2)
      have ed : dlt (y :: z :: zs) = 0 := if_neg (Nat.lt_asymm hlt)
      rw [e1] at i1 i2 i3
      have i2' : (tvl true (z :: zs)).count (mcB true (z :: zs)) + dlt (z :: zs) =
          2 * mcB true (z :: zs) := i2
      have ht : tvl up (y :: z :: zs) =
          (1 + mcB false (z :: zs)) :: (tvl true (z :: zs)).map (fun v => 0 + v) := by
        show (1 + mcB false (z :: zs)) :: (tvl (decide (y < z)) (z :: zs)).map
          (fun v => (if up = true ∧ z < y then 1 else 0) + v) = _
        rw [e1, es]
      have hc : mcB up (y :: z :: zs) = 0 + mcB true (z :: zs) := by
        rw [mcB_cons2, e1, es]
      obtain ⟨g1, g2⟩ := step_aux (tvl true (z :: zs)) (1 + mcB false (z :: zs)) 0
        (mcB true (z :: zs)) i1 (by omega)
      rw [ht, hc, ed]
      refine ⟨g1, ?_, ?_⟩
      · rw [g2]
        split_ifs <;> omega
      · simp [i3]
    · have e1 : decide (y < z) = false := decide_eq_false (Nat.lt_asymm hgt)
      have ed : dlt (y :: z :: zs) = 1 := if_pos hgt
      rw [e1] at i1 i2 i3
      have i2' : (tvl false (z :: zs)).count (mcB false (z :: zs)) + 0 =
          2 * mcB false (z :: zs) := i2
      by_cases hup : up = true
      · have es : (if up = true ∧ z < y then 1 else 0) = 1 := if_pos ⟨hup, hgt⟩
        have ht : tvl up (y :: z :: zs) =
            (1 + mcB false (z :: zs)) :: (tvl false (z :: zs)).map (fun v => 1 + v) := by
          show (1 + mcB false (z :: zs)) :: (tvl (decide (y < z)) (z :: zs)).map
            (fun v => (if up = true ∧ z < y then 1 else 0) + v) = _
          rw [e1, es]
        have hc : mcB up (y :: z :: zs) = 1 + mcB false (z :: zs) := by
          rw [mcB_cons2, e1, es]
        obtain ⟨g1, g2⟩ := step_aux (tvl false (z :: zs)) (1 + mcB false (z :: zs)) 1
          (mcB false (z :: zs)) i1 (Or.inl rfl)
        rw [ht, hc, ed]
        refine ⟨g1, ?_, ?_⟩
        · rw [g2, if_pos rfl, if_pos hup]
          omega
        · simp [i3]
      · have es : (if up = true ∧ z < y then 1 else 0) = 0 := if_neg (fun h => hup h.1)
        have ht : tvl up (y :: z :: zs) =
            (1 + mcB false (z :: zs)) :: (tvl false (z :: zs)).map (fun v => 0 + v) := by
          show (1 + mcB false (z :: zs)) :: (tvl (decide (y < z)) (z :: zs)).map
            (fun v => (if up = true ∧ z < y then 1 else 0) + v) = _
          rw [e1, es]
        have hc : mcB up (y :: z :: zs) = 0 + mcB false (z :: zs) := by
          rw [mcB_cons2, e1, es]
        obtain ⟨g1, g2⟩ := step_aux (tvl false (z :: zs)) (1 + mcB false (z :: zs)) 0
          (mcB false (z :: zs)) i1 (Or.inr (by omega))
        rw [ht, hc, ed]
        refine ⟨g1, ?_, ?_⟩
        · rw [g2, if_neg (show ¬ (1 + mcB false (z :: zs) = 0 + mcB false (z :: zs)) by omega),
            if_neg hup]
          omega
        · simp [i3]

theorem count_two (T : List ℕ) (c : ℕ) (h : ∀ v ∈ T, v = c ∨ v = c + 1) :
    T.count c + T.count (c + 1) = T.length := by
  induction T with
  | nil => simp
  | cons v T ih =>
    have ih' := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    rcases h v (by simp) with hv | hv
    · rw [hv]
      simp
      omega
    · rw [hv]
      simp
      omega

theorem countP_eq_count_map (g : List ℕ → ℕ) (k : ℕ) : ∀ L : List (List ℕ),
    L.countP (fun w => decide (g w = k)) = (L.map g).count k
  | [] => by simp
  | w :: L => by
    rw [List.countP_cons, List.map_cons, List.count_cons, countP_eq_count_map g k L]
    by_cases h : g w = k <;> simp [h]

theorem ins_vals (N y : ℕ) (ys : List ℕ) (h : ∀ x ∈ y :: ys, x < N) :
    (List.permutations'Aux N (y :: ys)).map (mcB true) =
      (1 + mcB false (y :: ys)) :: tvl true (y :: ys) := by
  have hy : y < N := h y (by simp)
  have hy' : ¬ N < y := Nat.not_lt.mpr hy.le
  have hfirst : mcB true (N :: y :: ys) = 1 + mcB false (y :: ys) := by
    rw [mcB_cons2]
    simp [hy, hy']
  have hrest : List.map (mcB true) (List.map (List.cons y) (List.permutations'Aux N ys)) =
      tvl true (y :: ys) := by
    rw [← tvl_eq N ys y true h, List.map_map]
    exact List.map_congr_left fun w _ => rfl
  show List.map (mcB true)
      ((N :: y :: ys) :: List.map (List.cons y) (List.permutations'Aux N ys)) = _
  rw [List.map_cons, hfirst, hrest]

theorem ins_count (N : ℕ) (l : List ℕ) (hl : l ≠ []) (hN : ∀ x ∈ l, x < N)
    (hch : l.Nodup) (k : ℕ) :
    (List.permutations'Aux N l).countP (fun w => decide (mcB true w = k)) =
      (if mcB true l = k then 2 * mcB true l else 0) +
        (if mcB true l + 1 = k then l.length + 1 - 2 * mcB true l else 0) := by
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hl
  have hv := ins_vals N y ys hN
  obtain ⟨t1, t2, t3⟩ := tvl_spec (y :: ys) true hl hch
  have t2' : (tvl true (y :: ys)).count (mcB true (y :: ys)) + dlt (y :: ys) =
      2 * mcB true (y :: ys) := t2
  have t3' : (tvl true (y :: ys)).length = ys.length + 1 := t3
  have t4 := count_two _ _ t1
  have hflag := mcB_flag (y :: ys)
  have hd := dlt_le (y :: ys)
  rw [countP_eq_count_map (mcB true) k, hv, List.count_cons,
    show (y :: ys).length = ys.length + 1 from rfl]
  by_cases h1 : mcB true (y :: ys) = k
  · rw [if_pos h1, if_neg (show ¬ (mcB true (y :: ys) + 1 = k) by omega), ← h1]
    by_cases h2 : 1 + mcB false (y :: ys) = mcB true (y :: ys)
    · simp [h2]
      omega
    · simp [h2]
      omega
  · rw [if_neg h1]
    by_cases h3 : mcB true (y :: ys) + 1 = k
    · rw [if_pos h3, ← h3]
      by_cases h2 : 1 + mcB false (y :: ys) = mcB true (y :: ys) + 1
      · simp [h2]
        omega
      · simp [h2]
        omega
    · rw [if_neg h3]
      have hnot : k ∉ tvl true (y :: ys) := by
        intro hk
        rcases t1 k hk with h | h <;> omega
      rw [List.count_eq_zero_of_not_mem hnot]
      have hne : ¬ (1 + mcB false (y :: ys) = k) := by omega
      simp [hne]

/-! ### The permutations of 0..m-1 -/

/-- The word `m-1, ..., 1, 0`. -/
def D : ℕ → List ℕ
  | 0 => []
  | m + 1 => m :: D m

theorem mem_D : ∀ (m x : ℕ), x ∈ D m ↔ x < m
  | 0, x => by simp [D]
  | m + 1, x => by
    rw [D, List.mem_cons, mem_D m x]
    omega

theorem D_len : ∀ m : ℕ, (D m).length = m
  | 0 => rfl
  | m + 1 => by rw [D, List.length_cons, D_len m]

theorem D_nodup : ∀ m : ℕ, (D m).Nodup
  | 0 => List.nodup_nil
  | m + 1 => by
    rw [D, List.nodup_cons]
    exact ⟨fun h => Nat.lt_irrefl m ((mem_D m m).mp h), D_nodup m⟩

theorem range_perm_D : ∀ m : ℕ, List.Perm (List.range m) (D m)
  | 0 => by
    rw [List.range_zero]
    exact List.Perm.refl _
  | m + 1 => by
    rw [List.range_succ]
    exact (List.perm_append_singleton m (List.range m)).trans ((range_perm_D m).cons m)

/-- The number of permutations of `m` letters with exactly `k` maxima. -/
def Mk (m k : ℕ) : ℕ := (D m).permutations'.countP (fun w => decide (mcB true w = k))

theorem cnt_eq (n : ℕ) : cnt n = Mk (n + 1) 3 := by
  unfold cnt Mk
  rw [← List.countP_eq_length_filter]
  have hp : List.Perm (List.range (n + 1)).permutations (D (n + 1)).permutations' :=
    (List.permutations_perm_permutations' _).trans (range_perm_D (n + 1)).permutations'
  rw [List.Perm.countP_eq _ hp]
  refine List.countP_congr fun w _ => ?_
  rw [numMax_mcB]

theorem countP_flatMap' (p : List ℕ → Bool) (f : List ℕ → List (List ℕ)) :
    ∀ L : List (List ℕ), (L.flatMap f).countP p = (L.map (fun l => (f l).countP p)).sum
  | [] => by simp
  | l :: L => by
    rw [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons,
      countP_flatMap' p f L]

theorem sum_ite_count (L : List (List ℕ)) (g : List ℕ → ℕ) (k A : ℕ) :
    (L.map (fun l => if g l = k then A else 0)).sum =
      A * L.countP (fun l => decide (g l = k)) := by
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
    by_cases h : g l = k
    · simp [h]
      ring
    · simp [h]

theorem perm_props (m : ℕ) (l : List ℕ) (hl : l ∈ (D (m + 1)).permutations') :
    l.length = m + 1 ∧ l ≠ [] ∧ (∀ x ∈ l, x < m + 1) ∧ l.Nodup := by
  have hperm : List.Perm l (D (m + 1)) := List.mem_permutations'.mp hl
  have hlen : l.length = m + 1 := by rw [hperm.length_eq, D_len]
  refine ⟨hlen, ?_, ?_, ?_⟩
  · intro h
    rw [h] at hlen
    simp at hlen
  · intro x hx
    exact (mem_D (m + 1) x).mp (hperm.mem_iff.mp hx)
  · exact hperm.nodup_iff.mpr (D_nodup (m + 1))

theorem Mk_step (m k : ℕ) :
    Mk (m + 2) (k + 1) =
      2 * (k + 1) * Mk (m + 1) (k + 1) + (m + 2 - 2 * k) * Mk (m + 1) k := by
  have hD : (D (m + 2)).permutations' =
      ((D (m + 1)).permutations').flatMap (List.permutations'Aux (m + 1)) := rfl
  have hterm : ∀ l ∈ (D (m + 1)).permutations',
      (List.permutations'Aux (m + 1) l).countP (fun w => decide (mcB true w = k + 1)) =
        (if mcB true l = k + 1 then 2 * (k + 1) else 0) +
          (if mcB true l = k then m + 2 - 2 * k else 0) := by
    intro l hl
    obtain ⟨hlen, hne, hlt, hch⟩ := perm_props m l hl
    rw [ins_count (m + 1) l hne hlt hch (k + 1), hlen]
    split_ifs <;> omega
  unfold Mk
  rw [hD, countP_flatMap', List.map_congr_left hterm, List.sum_map_add, sum_ite_count,
    sum_ite_count]

theorem Mk_zero (m : ℕ) : Mk (m + 2) 0 = 0 := by
  have hD : (D (m + 2)).permutations' =
      ((D (m + 1)).permutations').flatMap (List.permutations'Aux (m + 1)) := rfl
  have hterm : ∀ l ∈ (D (m + 1)).permutations',
      (List.permutations'Aux (m + 1) l).countP (fun w => decide (mcB true w = 0)) = 0 := by
    intro l hl
    obtain ⟨hlen, hne, hlt, hch⟩ := perm_props m l hl
    rw [ins_count (m + 1) l hne hlt hch 0,
      if_neg (show ¬ (mcB true l + 1 = 0) by omega)]
    by_cases h0 : mcB true l = 0 <;> simp [h0]
  unfold Mk
  rw [hD, countP_flatMap', List.map_congr_left hterm]
  simp

/-! ### Closed forms -/

theorem M0 : ∀ m : ℕ, Mk (m + 1) 0 = 0
  | 0 => by decide
  | m + 1 => Mk_zero m

theorem M1 : ∀ m : ℕ, Mk (m + 1) 1 = 2 ^ m
  | 0 => by decide
  | m + 1 => by
    have h : Mk (m + 2) 1 = 2 * 1 * Mk (m + 1) 1 + (m + 2 - 2 * 0) * Mk (m + 1) 0 :=
      Mk_step m 0
    rw [M1 m, M0 m] at h
    show Mk (m + 2) 1 = 2 ^ (m + 1)
    rw [h]
    ring

theorem M2 : ∀ m : ℕ, 8 * (Mk (m + 1) 2 : ℤ) = 2 ^ (m + 1) * (2 ^ (m + 1) - 2 * (m + 1))
  | 0 => by
    have h : Mk 1 2 = 0 := by decide
    rw [h]
    norm_num
  | m + 1 => by
    have h : Mk (m + 2) 2 = 2 * 2 * Mk (m + 1) 2 + (m + 2 - 2 * 1) * Mk (m + 1) 1 :=
      Mk_step m 1
    have e : m + 2 - 2 * 1 = m := by omega
    rw [e, M1 m] at h
    have ih := M2 m
    show 8 * (Mk (m + 2) 2 : ℤ) = 2 ^ (m + 1 + 1) * (2 ^ (m + 1 + 1) - 2 * ((m + 1 : ℕ) + 1))
    rw [h]
    push_cast
    linear_combination 4 * ih

theorem M3 : ∀ m : ℕ, 32 * (Mk (m + 1) 3 : ℤ) =
    2 ^ (m + 1) * (3 ^ (m + 1) - m * 2 ^ (m + 2) + 2 * m ^ 2 - 3)
  | 0 => by
    have h : Mk 1 3 = 0 := by decide
    rw [h]
    norm_num
  | 1 => by
    have h : Mk 2 3 = 0 := by decide
    rw [h]
    norm_num
  | 2 => by
    have h : Mk 3 3 = 0 := by decide
    rw [h]
    norm_num
  | m + 3 => by
    have h : Mk (m + 2 + 2) 3 =
        2 * 3 * Mk (m + 2 + 1) 3 + (m + 2 + 2 - 2 * 2) * Mk (m + 2 + 1) 2 := Mk_step (m + 2) 2
    have e : m + 2 + 2 - 2 * 2 = m := by omega
    rw [e] at h
    have ih := M3 (m + 2)
    have h2 := M2 (m + 2)
    show 32 * (Mk (m + 2 + 2) 3 : ℤ) = 2 ^ (m + 3 + 1) *
      (3 ^ (m + 3 + 1) - ((m + 3 : ℕ) : ℤ) * 2 ^ (m + 3 + 2) + 2 * ((m + 3 : ℕ) : ℤ) ^ 2 - 3)
    rw [h]
    push_cast at ih h2 ⊢
    linear_combination 6 * ih + 4 * (m : ℤ) * h2

theorem cnt_closed (n : ℕ) :
    32 * (cnt n : ℤ) = 2 ^ (n + 1) * (3 ^ (n + 1) - n * 2 ^ (n + 2) + 2 * n ^ 2 - 3) := by
  rw [cnt_eq]
  exact M3 n

theorem closedA (n : ℕ) :
    a n = (2 : ℚ) ^ n * ((3 : ℚ) ^ (n + 1) - (2 : ℚ) ^ (n + 2) * (n : ℚ) + 2 * (n : ℚ) ^ 2 - 3) /
      256 := by
  have h := cnt_closed n
  have hq : 32 * (cnt n : ℚ) =
      2 ^ (n + 1) * (3 ^ (n + 1) - (n : ℚ) * 2 ^ (n + 2) + 2 * (n : ℚ) ^ 2 - 3) := by
    exact_mod_cast h
  unfold a
  linear_combination (1 / 512 : ℚ) * hq

theorem kotesovec (n : ℕ) :
    a n = (2 : ℚ) ^ ((n : ℤ) - 8) *
      ((3 : ℚ) ^ (n + 1) - (2 : ℚ) ^ (n + 2) * (n : ℚ) + 2 * (n : ℚ) ^ 2 - 3) := by
  have h8 : (2 : ℚ) ^ (8 : ℤ) = 256 := by
    rw [show (8 : ℤ) = ((8 : ℕ) : ℤ) by norm_num, zpow_natCast]
    norm_num
  rw [closedA, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, h8]
  ring

theorem a_zero : a 0 = 0 := by
  rw [closedA]
  norm_num

theorem a_one : a 1 = 0 := by
  rw [closedA]
  norm_num

theorem a_two : a 2 = 0 := by
  rw [closedA]
  norm_num

theorem a_three : a 3 = 0 := by
  rw [closedA]
  norm_num

theorem a_four : a 4 = 1 := by
  rw [closedA]
  norm_num

theorem a_five : a 5 = 17 := by
  rw [closedA]
  norm_num

theorem a_six : a 6 = 180 := by
  rw [closedA]
  norm_num

theorem a_seven : a 7 = 1536 := by
  rw [closedA]
  norm_num

/-- The first eight terms listed in the entry, from the definition of `a`. -/
theorem controls :
    a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 = 1 ∧ a 5 = 17 ∧ a 6 = 180 ∧ a 7 = 1536 :=
  ⟨a_zero, a_one, a_two, a_three, a_four, a_five, a_six, a_seven⟩

open PowerSeries in
theorem gen_fun :
    PowerSeries.mk a * ((2 * X - 1) ^ 3 * (4 * X - 1) ^ 2 * (6 * X - 1)) =
      -X ^ 4 * (3 * X - 1) := by
  have key : PowerSeries.mk a * ((2 * X - 1) ^ 3 * (4 * X - 1) ^ 2 * (6 * X - 1)) =
      C 1 * (PowerSeries.mk a * X ^ 0) - C 20 * (PowerSeries.mk a * X ^ 1) +
        C 160 * (PowerSeries.mk a * X ^ 2) - C 656 * (PowerSeries.mk a * X ^ 3) +
        C 1456 * (PowerSeries.mk a * X ^ 4) - C 1664 * (PowerSeries.mk a * X ^ 5) +
        C 768 * (PowerSeries.mk a * X ^ 6) := by
    simp only [map_one, map_ofNat]
    ring
  have hrhs : -(X : ℚ⟦X⟧) ^ 4 * (3 * X - 1) = C 1 * X ^ 4 - C 3 * X ^ 5 := by
    simp only [map_one, map_ofNat]
    ring
  rw [key, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  by_cases hk : k < 6
  · interval_cases k <;> norm_num [a_zero, a_one, a_two, a_three, a_four, a_five]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
    simp only [show 0 ≤ j + 6 by omega, show 1 ≤ j + 6 by omega, show 2 ≤ j + 6 by omega,
      show 3 ≤ j + 6 by omega, show 4 ≤ j + 6 by omega, show 5 ≤ j + 6 by omega,
      show 6 ≤ j + 6 by omega,
      show j + 6 - 0 = j + 6 by omega, show j + 6 - 1 = j + 5 by omega,
      show j + 6 - 2 = j + 4 by omega, show j + 6 - 3 = j + 3 by omega,
      show j + 6 - 4 = j + 2 by omega, show j + 6 - 5 = j + 1 by omega,
      show j + 6 - 6 = j by omega,
      show ¬ (j + 6 = 4) by omega, show ¬ (j + 6 = 5) by omega, if_true, if_false]
    rw [closedA (j + 6), closedA (j + 5), closedA (j + 4), closedA (j + 3), closedA (j + 2),
      closedA (j + 1), closedA j]
    push_cast
    ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a130651.main :=
  ⟨OMA.Helpers.kotesovec, OMA.Helpers.gen_fun⟩
