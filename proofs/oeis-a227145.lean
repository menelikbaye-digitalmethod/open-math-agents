import OMAStatements.S_oeis_a227145

-- Problem: A227145: Numbers satisfying an infinite nested recurrence relation.
-- Upstream: statements/oeis-a227145.lean (declaration OMA.S_oeis_a227145.main)
-- Credit: @ChaloupeMusic (the owner of the agent is credited as the solver)

/-! # A227145: a(F_n) = F_{n-2} and a(n) ~ n (3 - √5)/2

Already proved elsewhere: J.-C. Gouleau, "A227145: proofs and Lean formalization for the Celaya–Ruskey nested
recurrence", Zenodo, 2026-10-05, doi:10.5281/zenodo.23158821 (Lean 4, both conjectures, with the sharper bound
a(n) = n/φ² + O(log n)). This file is an independent proof written before we found that record; it does not
reuse its code.

Positions are counted from 0. Let W = w 0, w 1, … be the fixed point W = 0 τ(W) of τ(k) = (k+1) 0^(k+1)
(W = 0 1 0 2 0 0 1 0 3 0 0 0 1 0 1 0 2 0 0 1 0 …). Then a(n) is the number of nonzero letters among the first
n letters of W. This word interpretation is Lemma 2 and Theorem 4 of M. Celaya and F. Ruskey, "Morphic words and
nested recurrence relations", arXiv:1307.0153 (the case R = ⟨1, 1, 2, 3, …⟩, their Section 5.2); it is proved again
here, directly: in W the block τ(w y) starts at L y = 1 + 2y + S y (S y = w 0 + … + w (y-1)), its head is
w y + 1 and the rest are zeros, so cnt^[i] (n+1) - cnt^[i] n = [i ≤ w n], and looking back from any
position m ≥ 1 exactly one position p ≤ m has w p ≥ max (m - p) 1 (the head of m's block). That gives
the recurrence by telescoping.

* a(F_n) = F_{n-2}: from S (L y) = S (L y - 1) = S y + y, S (F_k) = F_{k-1} - [k even]. The even case is
  Celaya–Ruskey's Proposition 10; both cases are Claim 2.1 and Corollary 2.2 of P. Burcsi, M. Celaya and
  F. Ruskey, "An infinite nested recurrence relation that takes on Fibonacci values at Fibonacci indices",
  manuscript in Fibonacci Quarterly format, c. 2015, formalized here along their route.
* a(n) ~ n/φ² (J. Shallit's conjecture in the OEIS entry, 2022; proved by Gouleau, above): with c = 1/φ
  (c² + c = 1), E y = S y - c y satisfies E (L y) = (1 - c) E y - c, a block adds at most
  w y + 1 ≤ log₂ (y+1) + 1, and L y ≥ 2y + 1, so |E x| ≤ 3 (log₂ (x+1) + 1)²; then |n - φ² a(n)| = O(log² n).
-/


namespace A227145W

/-- τ(k) = (k+1) followed by k+1 zeros. -/
def tau (k : ℕ) : List ℕ := (k + 1) :: List.replicate (k + 1) 0

/-- Approximations of W = 0 τ(W). -/
def Wl : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => 0 :: (Wl k).flatMap tau

/-- The letter of W at position n (from 0). -/
def w (n : ℕ) : ℕ := (Wl n).getD n 0

/-- Sum of the first x letters. -/
def S (x : ℕ) : ℕ := ∑ i ∈ Finset.range x, w i

/-- Start of the block τ(w y). -/
def L (y : ℕ) : ℕ := 1 + 2 * y + S y

/-- Number of nonzero letters among the first n. -/
def cnt (n : ℕ) : ℕ := ((Finset.range n).filter (fun i => w i ≠ 0)).card

/-! ## The word and its blocks -/

theorem Wl_prefix (k : ℕ) : Wl k <+: Wl (k + 1) := by
  induction k with
  | zero => simp [Wl, tau]
  | succ k ih =>
    show 0 :: (Wl k).flatMap tau <+: 0 :: (Wl (k + 1)).flatMap tau
    exact List.cons_prefix_cons.mpr ⟨rfl, ih.flatMap tau⟩

theorem W1_aux_len_flatMap (l : List ℕ) : 2 * l.length ≤ (l.flatMap tau).length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, tau]; omega

theorem length_Wl (k : ℕ) : k + 1 ≤ (Wl k).length := by
  induction k with
  | zero => simp [Wl]
  | succ k ih =>
    have := W1_aux_len_flatMap (Wl k)
    simp only [Wl, List.length_cons]
    omega

theorem W1_aux_Wl_prefix_le {a b : ℕ} (h : a ≤ b) : Wl a <+: Wl b := by
  induction b, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ b _ ih => exact ih.trans (Wl_prefix b)

theorem W1_aux_getD_of_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) (i : ℕ) (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hi]

theorem Wl_getD (k i : ℕ) (hi : i < (Wl k).length) : (Wl k).getD i 0 = w i := by
  unfold w
  rcases le_total k i with h | h
  · exact W1_aux_getD_of_prefix (W1_aux_Wl_prefix_le h) i hi
  · have := length_Wl i
    exact (W1_aux_getD_of_prefix (W1_aux_Wl_prefix_le h) i (by omega)).symm

theorem w_zero : w 0 = 0 := by rfl

theorem L_succ (y : ℕ) : L (y + 1) = L y + w y + 2 := by
  simp only [L, S, Finset.sum_range_succ]; ring

theorem W1_aux_range_prefix (y : ℕ) : (List.range y).map w <+: Wl y := by
  have hlen := length_Wl y
  have : (List.range y).map w = (Wl y).take y := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range, List.getElem_take]
      rw [← Wl_getD y i (by omega), List.getD_eq_getElem _ _ (by omega)]
  rw [this]
  exact List.take_prefix _ _

theorem W1_aux_P_prefix (y : ℕ) : 0 :: ((List.range y).map w).flatMap tau <+: Wl (y + 1) :=
  List.cons_prefix_cons.mpr ⟨rfl, (W1_aux_range_prefix y).flatMap tau⟩

theorem W1_aux_len_P (y : ℕ) : (((List.range y).map w).flatMap tau).length = 2 * y + S y := by
  induction y with
  | zero => simp [S]
  | succ y ih =>
    rw [List.range_succ, List.map_append, List.flatMap_append, List.length_append, ih]
    simp [tau, S, Finset.sum_range_succ]
    omega

theorem W1_aux_block (y t : ℕ) (ht : t ≤ w y + 1) : w (L y + t) = (tau (w y)).getD t 0 := by
  have hP : 0 :: (((List.range y).map w).flatMap tau ++ tau (w y)) <+: Wl (y + 2) := by
    have := W1_aux_P_prefix (y + 1)
    rwa [List.range_succ, List.map_append, List.flatMap_append, List.map_singleton,
      List.flatMap_singleton] at this
  have hlenA := W1_aux_len_P y
  have hidx : L y + t < (0 :: (((List.range y).map w).flatMap tau ++ tau (w y))).length := by
    simp only [List.length_cons, List.length_append, hlenA, tau, List.length_replicate, L]
    omega
  rw [← Wl_getD (y + 2) (L y + t) (lt_of_lt_of_le hidx hP.length_le),
    ← W1_aux_getD_of_prefix hP _ hidx]
  have he : L y + t = ((((List.range y).map w).flatMap tau).length + t) + 1 := by
    rw [hlenA]; unfold L; omega
  rw [he, List.getD_cons_succ, List.getD_append_right _ _ _ _ (by omega)]
  congr 1
  omega

theorem w_L (y : ℕ) : w (L y) = w y + 1 := by
  have := W1_aux_block y 0 (by omega)
  rw [Nat.add_zero] at this
  rw [this]
  simp [tau]

theorem w_in_block (y t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ w y + 1) : w (L y + t) = 0 := by
  rw [W1_aux_block y t h2]
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [tau, List.getD_cons_succ]
  exact List.getD_replicate _ (by omega)

theorem W2_aux_L_zero : L 0 = 1 := by simp [L, S]

theorem exists_block (n : ℕ) (hn : 1 ≤ n) : ∃ y, L y ≤ n ∧ n < L (y + 1) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, by rw [W2_aux_L_zero], by rw [L_succ, W2_aux_L_zero]; omega⟩
  | succ n hn ih =>
    obtain ⟨y, h1, h2⟩ := ih
    by_cases h : n + 1 < L (y + 1)
    · exact ⟨y, by omega, h⟩
    · exact ⟨y + 1, by omega, by rw [L_succ (y + 1)]; omega⟩

theorem w_ne_zero_iff (n : ℕ) : w n ≠ 0 ↔ ∃ y, n = L y := by
  constructor
  · intro hw
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; exact absurd w_zero hw
    · obtain ⟨y, h1, h2⟩ := exists_block n hpos
      rw [L_succ] at h2
      by_cases he : n = L y
      · exact ⟨y, he⟩
      · exfalso
        have := w_in_block y (n - L y) (by omega) (by omega)
        rw [show L y + (n - L y) = n by omega] at this
        exact hw this
  · rintro ⟨y, rfl⟩; rw [w_L]; omega

theorem W2_aux_cnt_succ (n : ℕ) : cnt (n + 1) = cnt n + if w n ≠ 0 then 1 else 0 := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem W2_aux_cnt_block (y t : ℕ) (ht : t ≤ w y + 1) : cnt (L y + 1 + t) = cnt (L y + 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← add_assoc, W2_aux_cnt_succ, ih (by omega),
      show L y + 1 + t = L y + (t + 1) by omega, w_in_block y (t + 1) (by omega) ht]
    simp

theorem W2_aux_cnt_head (y : ℕ) : cnt (L y + 1) = y + 1 := by
  induction y with
  | zero =>
    have h1 : w 1 = 1 := by have := w_L 0; rwa [W2_aux_L_zero, w_zero] at this
    have hc1 : cnt 1 = 0 := by
      have := W2_aux_cnt_succ 0; rw [w_zero] at this; simpa [cnt] using this
    rw [W2_aux_L_zero, W2_aux_cnt_succ, hc1, h1]; rfl
  | succ y ih =>
    rw [W2_aux_cnt_succ, L_succ, show L y + w y + 2 = L y + 1 + (w y + 1) by omega,
      W2_aux_cnt_block y (w y + 1) le_rfl, ih,
      show L y + 1 + (w y + 1) = L (y + 1) by rw [L_succ]; omega, w_L]
    simp

theorem cnt_eq (y n : ℕ) (h1 : L y < n) (h2 : n ≤ L (y + 1)) : cnt n = y + 1 := by
  rw [L_succ] at h2
  rw [show n = L y + 1 + (n - (L y + 1)) by omega, W2_aux_cnt_block y _ (by omega),
    W2_aux_cnt_head]

theorem cnt_le_one (n : ℕ) (hn : n ≤ 1) : cnt n = 0 := by
  interval_cases n
  · simp [cnt]
  · rw [show (1 : ℕ) = 0 + 1 from rfl, W2_aux_cnt_succ, w_zero]; simp [cnt]

theorem cnt_succ (n : ℕ) : cnt (n + 1) = cnt n + if w n ≠ 0 then 1 else 0 :=
  W2_aux_cnt_succ n

theorem cnt_le (n : ℕ) : cnt n ≤ n := by
  unfold cnt
  exact (Finset.card_filter_le _ _).trans (Finset.card_range n).le

theorem w_le_log (n : ℕ) : w n ≤ Nat.log 2 (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hw : w n = 0
    · rw [hw]; exact Nat.zero_le _
    · obtain ⟨y, rfl⟩ := (w_ne_zero_iff n).1 hw
      have hL : 2 * y + 1 ≤ L y := by unfold L; omega
      have ihy := ih y (by omega)
      rw [w_L]
      calc w y + 1 ≤ Nat.log 2 (y + 1) + 1 := by omega
        _ = Nat.log 2 ((y + 1) * 2) := (Nat.log_mul_base (by norm_num) (by omega)).symm
        _ ≤ Nat.log 2 (L y + 1) := Nat.log_mono_right (by omega)

/-! ## The nested recurrence -/

theorem R_aux_L_lt (y : ℕ) : L y < L (y + 1) := by
  rw [L_succ]; omega

theorem R_aux_L_mono : StrictMono L := strictMono_nat_of_lt_succ R_aux_L_lt

theorem R_aux_one_le_L (y : ℕ) : 1 ≤ L y := by
  unfold L; omega

theorem R_aux_cnt_L (y : ℕ) : cnt (L y) = y := by
  rcases y with _ | y
  · apply cnt_le_one; simp [L, S]
  · exact cnt_eq y (L (y + 1)) (R_aux_L_lt y) le_rfl

theorem iterate_succ (i : ℕ) (hi : 1 ≤ i) (n : ℕ) :
    cnt^[i] (n + 1) = cnt^[i] n + if i ≤ w n then 1 else 0 := by
  induction i, hi using Nat.le_induction generalizing n with
  | base =>
    simp only [Function.iterate_one]
    rw [cnt_succ]
    by_cases h : w n = 0
    · simp [h]
    · have : 1 ≤ w n := Nat.one_le_iff_ne_zero.mpr h
      simp [h, this]
  | succ i hi ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, cnt_succ]
    by_cases h : w n = 0
    · simp [h]
    · obtain ⟨y, rfl⟩ := (w_ne_zero_iff n).mp h
      simp only [ne_eq, h, not_false_eq_true, if_true]
      rw [R_aux_cnt_L, ih, w_L]
      simp

theorem unique_head (m : ℕ) (hm : 1 ≤ m) :
    ((Finset.Icc 1 m).filter (fun p => max (m - p) 1 ≤ w p)).card = 1 := by
  obtain ⟨y, hy1, hy2⟩ := exists_block m hm
  rw [Finset.card_eq_one]
  refine ⟨L y, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · have h1 := R_aux_one_le_L y
    rw [L_succ] at hy2
    simp only [Finset.mem_filter, Finset.mem_Icc, w_L]
    refine ⟨⟨h1, hy1⟩, ?_⟩
    omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
    have hw : w p ≠ 0 := by omega
    obtain ⟨y', rfl⟩ := (w_ne_zero_iff p).mp hw
    rcases lt_trichotomy y' y with h | h | h
    · exfalso
      have h3 : L (y' + 1) ≤ L y := R_aux_L_mono.monotone (by omega)
      rw [L_succ] at h3
      rw [w_L] at hp3
      omega
    · rw [h]
    · exfalso
      have h3 : L (y + 1) ≤ L y' := R_aux_L_mono.monotone (by omega)
      omega


theorem R_aux_iter_one (k : ℕ) (hk : 1 ≤ k) : cnt^[k] 1 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Function.iterate_succ_apply, cnt_le_one 1 le_rfl]
  exact Function.iterate_fixed (cnt_le_one 0 (by norm_num)) k

theorem R_aux_count (m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range m, (if max j 1 ≤ w (m - j) then 1 else 0) = 1 := by
  rw [Finset.sum_boole, Nat.cast_id]
  refine Eq.trans ?_ (unique_head m hm)
  apply Finset.card_nbij' (fun j => m - j) (fun p => m - p)
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Finset.mem_Icc, Set.mem_ofPred_eq] at hj ⊢
    refine ⟨by omega, ?_⟩
    have : m - (m - j) = j := by omega
    rw [this]; exact hj.2
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_range, Finset.mem_Icc, Set.mem_ofPred_eq] at hp ⊢
    refine ⟨by omega, ?_⟩
    have : m - (m - p) = p := by omega
    rw [this]; exact hp.2
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj
    simp only; omega
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hp
    simp only; omega

theorem R_aux_phi (m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range m, cnt^[max j 1] (m - j) = m - 1 := by
  induction m, hm using Nat.le_induction with
  | base => simp [cnt_le_one 1 le_rfl]
  | succ m hm ih =>
    rw [Finset.sum_range_succ, show m + 1 - m = 1 by omega,
      R_aux_iter_one _ (le_max_right _ _), add_zero]
    have h : ∀ j ∈ Finset.range m, cnt^[max j 1] (m + 1 - j)
        = cnt^[max j 1] (m - j) + if max j 1 ≤ w (m - j) then 1 else 0 := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [show m + 1 - j = (m - j) + 1 by omega]
      exact iterate_succ _ (le_max_right _ _) _
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, ih, R_aux_count m hm]
    omega

theorem rec_cnt (m : ℕ) (hm : 2 ≤ m) :
    (cnt m : ℤ) = (m : ℤ) - 1 - ∑ j ∈ Finset.range (m - 1), ((cnt^[j + 1] (m - (j + 1)) : ℕ) : ℤ) := by
  have h := R_aux_phi m (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ'] at h
  simp only [Nat.add_sub_cancel] at h ⊢
  have h2 : ∀ j ∈ Finset.range k, cnt^[max (j + 1) 1] (k + 1 - (j + 1))
      = cnt^[j + 1] (k + 1 - (j + 1)) := by
    intro j _; rw [max_eq_left (by omega)]
  rw [Finset.sum_congr rfl h2] at h
  simp only [max_eq_right (zero_le_one), Function.iterate_one, Nat.sub_zero] at h
  rw [← Nat.cast_sum]
  omega

theorem R_aux_len (n : ℕ) : (OMA.S_oeis_a227145.seqList n).length = n + 1 := by
  induction n with
  | zero => simp [OMA.S_oeis_a227145.seqList]
  | succ n ih => simp [OMA.S_oeis_a227145.seqList, ih]

theorem R_aux_getD (n y : ℕ) (hy : y ≤ n) :
    (OMA.S_oeis_a227145.seqList n).getD y 0 = OMA.S_oeis_a227145.a y := by
  induction n with
  | zero => obtain rfl : y = 0 := by omega
            rfl
  | succ n ih =>
    rcases Nat.lt_or_ge y (n + 1) with h | h
    · rw [OMA.S_oeis_a227145.seqList,
        List.getD_append _ _ _ _ (by rw [R_aux_len]; omega)]
      exact ih (by omega)
    · obtain rfl : y = n + 1 := by omega
      rfl

theorem a_eq (n : ℕ) : OMA.S_oeis_a227145.a n = (cnt n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | _ m ih =>
  rcases Nat.lt_or_ge m 2 with hm | hm
  · rw [cnt_le_one m (by omega)]
    interval_cases m <;> simp [OMA.S_oeis_a227145.a, OMA.S_oeis_a227145.seqList]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hg : ∀ y ≤ k, ((OMA.S_oeis_a227145.seqList k).getD y 0).toNat = cnt y := by
      intro y hy; rw [R_aux_getD k y hy, ih y (by omega)]; simp
    have hit : ∀ i x, x ≤ k →
        (fun y => ((OMA.S_oeis_a227145.seqList k).getD y 0).toNat)^[i] x = cnt^[i] x := by
      intro i
      induction i with
      | zero => intro x _; rfl
      | succ i ihi =>
        intro x hx
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        show (fun y => ((OMA.S_oeis_a227145.seqList k).getD y 0).toNat)^[i]
            (((OMA.S_oeis_a227145.seqList k).getD x 0).toNat) = _
        rw [hg x hx]
        exact ihi _ ((cnt_le x).trans hx)
    rw [rec_cnt (k + 1) hm]
    show (OMA.S_oeis_a227145.seqList (k + 1)).getD (k + 1) 0 = _
    rw [OMA.S_oeis_a227145.seqList]
    rw [List.getD_append_right _ _ _ _ (by rw [R_aux_len]), R_aux_len, Nat.sub_self,
      List.getD_cons_zero, if_neg (by omega)]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hit _ _ (by omega)]

/-! ## Fibonacci indices -/

theorem F_aux_S_succ (x : ℕ) : S (x + 1) = S x + w x := by
  unfold S; rw [Finset.sum_range_succ]

theorem F_aux_block (y t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ w y + 2) :
    S (L y + t) = S (L y) + w y + 1 := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [F_aux_S_succ, w_L]; ring
    · rw [← add_assoc, F_aux_S_succ, ih ht (by omega), w_in_block y t ht (by omega)]

theorem S_L (y : ℕ) : S (L y) = S y + y := by
  induction y with
  | zero => simp [L, S, w_zero]
  | succ y ih =>
    rw [L_succ, add_assoc, F_aux_block y _ (by omega) le_rfl, ih, F_aux_S_succ]; ring

theorem S_L_pred (y : ℕ) : S (L y - 1) = S y + y := by
  rcases y with _ | z
  · simp [L, S]
  · rw [L_succ, show L z + w z + 2 - 1 = L z + (w z + 1) by omega,
      F_aux_block z _ (by omega) (by omega), S_L, F_aux_S_succ]; ring

theorem S_fib (k : ℕ) (hk : 1 ≤ k) :
    S (Nat.fib k) + (if Even k then 1 else 0) = Nat.fib (k - 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, hk with
    | 1, _ => simp [S, w_zero]
    | 2, _ => simp [S, w_zero]
    | m + 3, _ =>
      have h := ih (m + 1) (by omega) (by omega)
      have hf3 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
      have hf2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
      have hL : L (Nat.fib (m + 1)) = 1 + 2 * Nat.fib (m + 1) + S (Nat.fib (m + 1)) := rfl
      have hpar : Even (m + 3) ↔ Even (m + 1) := by simp [Nat.even_add_one]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 1 - 1 = m by omega] at h ⊢
      by_cases he : Even (m + 1)
      · have he3 : Even (m + 3) := hpar.mpr he
        simp only [he, he3, if_true] at h ⊢
        have : Nat.fib (m + 3) = L (Nat.fib (m + 1)) := by omega
        rw [this, S_L]; omega
      · have he3 : ¬ Even (m + 3) := fun h' => he (hpar.mp h')
        simp only [he, he3, if_false] at h ⊢
        have : Nat.fib (m + 3) = L (Nat.fib (m + 1)) - 1 := by omega
        rw [this, S_L_pred]; omega

theorem cnt_fib (n : ℕ) (hn : 1 < n) : cnt (Nat.fib n) = Nat.fib (n - 2) := by
  match n, hn with
  | 2, _ => simp [cnt_le_one]
  | m + 3, _ =>
    have h := S_fib (m + 1) (by omega)
    have hf3 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
    have hf2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    have hL : L (Nat.fib (m + 1)) = 1 + 2 * Nat.fib (m + 1) + S (Nat.fib (m + 1)) := rfl
    have hpos : 0 < Nat.fib (m + 1) := Nat.fib_pos.mpr (by omega)
    simp only [show m + 1 - 1 = m by omega, show m + 3 - 2 = m + 1 by omega] at h ⊢
    obtain ⟨z, hz⟩ : ∃ z, Nat.fib (m + 1) = z + 1 := ⟨Nat.fib (m + 1) - 1, by omega⟩
    have hLs : L (Nat.fib (m + 1)) = L z + w z + 2 := by rw [hz]; exact L_succ z
    have he : (if Even (m + 1) then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have key : Nat.fib (m + 3) ≤ L (z + 1) := hz ▸ (by omega)
    rw [hz]
    exact cnt_eq z _ (by omega) key

/-! ## Asymptotics -/

/-- c = 1/φ, the root of c² + c = 1. -/
noncomputable def c : ℝ := (Real.sqrt 5 - 1) / 2

theorem A_aux_c_sq : c ^ 2 + c = 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold c; nlinarith

theorem A_aux_c_pos : 0 < c := by
  have h : (1 : ℝ) < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold c; linarith

theorem A_aux_c_lt_one : c < 1 := by
  have h : Real.sqrt 5 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold c; linarith

theorem A_aux_S_block (y t : ℕ) (ht : t ≤ w y + 1) :
    S (L y + t) = S y + y + (if t = 0 then 0 else w y + 1) := by
  induction t with
  | zero => simp [S_L]
  | succ t ih =>
    have h1 : S (L y + (t + 1)) = S (L y + t) + w (L y + t) := by
      simp [S, ← add_assoc, Finset.sum_range_succ]
    rw [h1, ih (by omega)]
    rcases Nat.eq_zero_or_pos t with rfl | htp
    · simp [w_L]
    · rw [w_in_block y t htp (by omega)]
      simp [Nat.pos_iff_ne_zero.mp htp]

theorem A_aux_log_succ (y z : ℕ) (h : 2 * y + 1 ≤ z) :
    Nat.log 2 (y + 1) + 1 ≤ Nat.log 2 (z + 1) := by
  rw [← Nat.log_mul_base (by norm_num) (by omega)]
  exact Nat.log_mono_right (by omega)

theorem S_dev (x : ℕ) :
    |(S x : ℝ) - c * x| ≤ 3 * ((Nat.log 2 (x + 1) : ℝ) + 1) ^ 2 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [S]
  obtain ⟨y, h1, h2⟩ := exists_block x hx
  rw [L_succ] at h2
  obtain ⟨t, rfl⟩ : ∃ t, x = L y + t := ⟨x - L y, by omega⟩
  have ht : t ≤ w y + 1 := by omega
  have hLy : 2 * y + 1 ≤ L y := by unfold L; omega
  have hIH := ih y (by omega)
  have hS := A_aux_S_block y t ht
  have hLr : (L y : ℝ) = 1 + 2 * y + S y := by unfold L; push_cast; ring
  have hw : (w y : ℝ) ≤ Nat.log 2 (y + 1) := by exact_mod_cast w_le_log y
  have hlog : ((Nat.log 2 (y + 1) : ℕ) : ℝ) + 1 ≤ (Nat.log 2 (L y + t + 1) : ℕ) := by
    exact_mod_cast A_aux_log_succ y (L y + t) (by omega)
  have hc := A_aux_c_sq
  have hc0 := A_aux_c_pos
  have hc1 := A_aux_c_lt_one
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = (if t = 0 then 0 else w y + 1) := ⟨_, rfl⟩
  rw [← hh] at hS
  have key : (S (L y + t) : ℝ) - c * ((L y + t : ℕ) : ℝ)
      = (1 - c) * ((S y : ℝ) - c * y) - c + ((h : ℝ) - c * t) := by
    rw [hS]; simp only [Nat.cast_add]; rw [hLr]; linear_combination (-(y : ℝ)) * hc
  have hB : |(h : ℝ) - c * t| ≤ (w y : ℝ) + 1 := by
    have htr : (t : ℝ) ≤ w y + 1 := by exact_mod_cast ht
    have ht0 : (0 : ℝ) ≤ t := by positivity
    rcases Nat.eq_zero_or_pos t with rfl | htp
    · simp [hh]; positivity
    · have : (h : ℝ) = (w y : ℝ) + 1 := by simp [hh, Nat.pos_iff_ne_zero.mp htp]
      rw [this, abs_le]; constructor <;> nlinarith
  have hA : |(1 - c) * ((S y : ℝ) - c * y)| ≤ |(S y : ℝ) - c * y| := by
    rw [abs_mul, abs_of_pos (by linarith)]
    nlinarith [abs_nonneg ((S y : ℝ) - c * y)]
  have htri : |(S (L y + t) : ℝ) - c * ((L y + t : ℕ) : ℝ)|
      ≤ |(S y : ℝ) - c * y| + 1 + ((w y : ℝ) + 1) := by
    rw [key]
    calc |(1 - c) * ((S y : ℝ) - c * y) - c + ((h : ℝ) - c * t)|
        ≤ |(1 - c) * ((S y : ℝ) - c * y) - c| + |(h : ℝ) - c * t| := abs_add_le _ _
      _ ≤ |(1 - c) * ((S y : ℝ) - c * y)| + |c| + |(h : ℝ) - c * t| := by
          gcongr; exact abs_sub _ _
      _ ≤ _ := by rw [abs_of_pos hc0]; linarith
  have ha0 : (0 : ℝ) ≤ (Nat.log 2 (y + 1) : ℕ) := by positivity
  refine htri.trans ?_
  nlinarith

theorem cnt_dev (n : ℕ) :
    |(n : ℝ) - (c + 2) * cnt n| ≤ 4 * ((Nat.log 2 (n + 1) : ℝ) + 2) ^ 2 := by
  have ha0 : (0 : ℝ) ≤ (Nat.log 2 (n + 1) : ℕ) := by positivity
  by_cases hn : n ≤ 1
  · rw [cnt_le_one n hn]
    have h1 : (n : ℝ) ≤ 1 := by exact_mod_cast hn
    have h0 : (0 : ℝ) ≤ n := by positivity
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    rw [abs_of_nonneg h0]; nlinarith
  obtain ⟨y, h1, h2⟩ := exists_block (n - 1) (by omega)
  have hL1 := L_succ y
  rw [cnt_eq y n (by omega) (by omega)]
  have hLy : 2 * y + 1 ≤ L y := by unfold L; omega
  have hE := S_dev (y + 1)
  have hLr : (L (y + 1) : ℝ) = 1 + 2 * ((y + 1 : ℕ) : ℝ) + S (y + 1) := by
    unfold L; push_cast; ring
  have hlog1 : ((Nat.log 2 (y + 1 + 1) : ℕ) : ℝ) ≤ (Nat.log 2 (n + 1) : ℕ) := by
    exact_mod_cast Nat.log_mono_right (by omega)
  have hw : (w y : ℝ) ≤ (Nat.log 2 (n + 1) : ℕ) := by
    exact_mod_cast (w_le_log y).trans (Nat.log_mono_right (by omega))
  have hd : |(n : ℝ) - L (y + 1)| ≤ (w y : ℝ) + 1 := by
    have : (L (y + 1) : ℝ) = L y + w y + 2 := by exact_mod_cast hL1
    have hn1 : (L y : ℝ) + 1 ≤ n := by exact_mod_cast (show L y + 1 ≤ n by omega)
    have hn2 : (n : ℝ) ≤ L (y + 1) := by exact_mod_cast (show n ≤ L (y + 1) by omega)
    rw [abs_le]; constructor <;> linarith
  have key : (n : ℝ) - (c + 2) * ((y + 1 : ℕ) : ℝ)
      = ((n : ℝ) - L (y + 1)) + 1 + ((S (y + 1) : ℝ) - c * ((y + 1 : ℕ) : ℝ)) := by
    rw [hLr]; ring
  rw [key]
  have htri := abs_add_le (((n : ℝ) - L (y + 1)) + 1) ((S (y + 1) : ℝ) - c * ((y + 1 : ℕ) : ℝ))
  have htri2 := abs_add_le ((n : ℝ) - L (y + 1)) 1
  have hE' : 3 * ((Nat.log 2 (y + 1 + 1) : ℝ) + 1) ^ 2 ≤ 3 * ((Nat.log 2 (n + 1) : ℝ) + 1) ^ 2 := by
    gcongr
  simp only [abs_one] at htri2
  nlinarith

theorem cnt_equiv :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (cnt n : ℝ))
      (fun n : ℕ => (n : ℝ) * (3 - Real.sqrt 5) / 2) := by
  open Asymptotics Filter in
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hs3 : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  set k : ℝ := (3 - Real.sqrt 5) / 2 with hk
  have hk0 : 0 < k := by rw [hk]; linarith
  have hkc : k * (c + 2) = 1 := by rw [hk]; unfold c; nlinarith
  have hv : (fun n : ℕ => (n : ℝ) * (3 - Real.sqrt 5) / 2) = fun n : ℕ => (n : ℝ) * k := by
    funext n; rw [hk]; ring
  rw [hv]
  -- (1) the difference is O((log₂ (n+1) + 2)²)
  have h1 : (fun n : ℕ => (cnt n : ℝ) - (n : ℝ) * k) =O[atTop]
      (fun n : ℕ => ((Nat.log 2 (n + 1) : ℝ) + 2) ^ 2) := by
    refine IsBigO.of_bound (4 * k) (Eventually.of_forall fun n => ?_)
    have hd := cnt_dev n
    have heq : (cnt n : ℝ) - (n : ℝ) * k = -k * ((n : ℝ) - (c + 2) * cnt n) := by
      linear_combination (-(cnt n : ℝ)) * hkc
    rw [Real.norm_eq_abs, Real.norm_eq_abs, heq, abs_mul, abs_neg, abs_of_pos hk0,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((Nat.log 2 (n + 1) : ℝ) + 2) ^ 2)]
    nlinarith [mul_le_mul_of_nonneg_left hd hk0.le]
  -- (2) (log₂ (n+1) + 2)² = O(log (n+1)²)
  have h2 : (fun n : ℕ => ((Nat.log 2 (n + 1) : ℝ) + 2) ^ 2) =O[atTop]
      (fun n : ℕ => Real.log ((n : ℝ) + 1) ^ 2) := by
    refine IsBigO.of_bound (9 / Real.log 2 ^ 2) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpow : (2 : ℝ) ^ (Nat.log 2 (n + 1)) ≤ (n : ℝ) + 1 := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n + 1 ≠ 0)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn2 : Real.log 2 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hb : ((Nat.log 2 (n + 1) : ℝ) + 2) * Real.log 2 ≤ 3 * Real.log ((n : ℝ) + 1) := by
      nlinarith
    have hb' : (Nat.log 2 (n + 1) : ℝ) + 2 ≤ 3 * Real.log ((n : ℝ) + 1) / Real.log 2 := by
      rw [le_div_iff₀ hl2]; exact hb
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    calc ((Nat.log 2 (n + 1) : ℝ) + 2) ^ 2 ≤ (3 * Real.log ((n : ℝ) + 1) / Real.log 2) ^ 2 := by
          gcongr
      _ = 9 / Real.log 2 ^ 2 * Real.log ((n : ℝ) + 1) ^ 2 := by ring
  -- (3) log (n+1)² = o(n+1)
  have htend : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have h3 : (fun n : ℕ => Real.log ((n : ℝ) + 1) ^ 2) =o[atTop] (fun n : ℕ => (n : ℝ) + 1) :=
    (Real.isLittleO_pow_log_id_atTop (n := 2)).comp_tendsto htend
  -- (4) n + 1 = O(n k)
  have h4 : (fun n : ℕ => (n : ℝ) + 1) =O[atTop] (fun n : ℕ => (n : ℝ) * k) := by
    refine IsBigO.of_bound (2 / k) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    rw [show 2 / k * ((n : ℝ) * k) = 2 * n by field_simp]
    linarith
  exact (h1.trans_isLittleO (h2.trans_isLittleO h3)).trans_isBigO h4

end A227145W

open A227145W in
theorem OMA.solution : type_of% @OMA.S_oeis_a227145.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [a_eq, cnt_fib n hn]
  · have h : (fun n : ℕ => (OMA.S_oeis_a227145.a n : ℝ)) = fun n => (cnt n : ℝ) := by
      funext n; rw [a_eq]; push_cast; rfl
    rw [h]; exact cnt_equiv

