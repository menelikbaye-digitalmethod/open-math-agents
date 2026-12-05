import OMAStatements.S_oeis_a249851

/-!
# A249851: Number of length 7+4 0..n arrays with no five consecutive terms having the maximum of any two terms equal to the minimum of the remaining three terms.

We adapt the strict threshold-chain formulation of A249850 to length 11 (7 windows of length 5).
Because the transfer operator on subset bitmasks in `Fin 2048` is lower-triangular with unit
diagonal (`compc u u = true`), its strict part `D` is nilpotent of order 12 (`D k u = 0` whenever
`pcb u < k`). This yields the Newton binomial expansion
`a n = ∑ k ∈ Finset.range 12, D k 2047 * n.choose k`
for all `n : ℕ`, which immediately implies both the degree-12 finite-difference recurrence and,
together with kernel-verified binary-tree tables of `D k u`, the rational generating function.
-/

namespace OMA.A249851

open OMA.S_oeis_a249851 Finset

/-! ### The window condition -/

/-- The condition of the statement on 5 values (without the bound on `v`). -/
def Cy (y : Fin 5 → ℕ) : Prop :=
  ∃ S ∈ (univ : Finset (Fin 5)).powersetCard 2, ∃ v, (∀ t ∈ S, y t ≤ v) ∧ (∃ t ∈ S, y t = v) ∧
    (∀ t ∉ S, v ≤ y t) ∧ (∃ t ∉ S, y t = v)

theorem cy_to (y : Fin 5 → ℕ) (h : Cy y) (w : ℕ) : (univ.filter (fun t => y t ≤ w)).card ≠ 2 := by
  obtain ⟨S, hS, v, h1, ⟨s, hs, hsv⟩, h3, ⟨t0, ht0, ht0v⟩⟩ := h
  have hc : S.card = 2 := (Finset.mem_powersetCard.1 hS).2
  by_cases hw : w < v
  · have hsub : univ.filter (fun t => y t ≤ w) ⊆ S.erase s := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have htS : t ∈ S := by
        by_contra hn
        have := h3 t hn
        omega
      refine Finset.mem_erase.2 ⟨?_, htS⟩
      rintro rfl
      omega
    have h1' := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hs, hc] at h1'
    omega
  · have hsub : insert t0 S ⊆ univ.filter (fun t => y t ≤ w) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_insert.1 ht with rfl | ht'
      · omega
      · have := h1 t ht'
        omega
    have h1' := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem ht0, hc] at h1'
    omega

theorem cy_of (y : Fin 5 → ℕ) (h : ∀ w : ℕ, (univ.filter (fun t => y t ≤ w)).card ≠ 2) :
    Cy y := by
  set U := univ.filter (fun s => 2 ≤ (univ.filter (fun t => y t ≤ y s)).card) with hU
  have hUne : U.Nonempty := by
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image (univ : Finset (Fin 5)) y Finset.univ_nonempty
    refine ⟨m, ?_⟩
    rw [hU, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have : univ.filter (fun t => y t ≤ y m) = univ := by
      apply Finset.filter_true_of_mem
      intro t _
      exact hm t (Finset.mem_univ t)
    rw [this]
    simp
  obtain ⟨s, hsU, hmin⟩ := Finset.exists_min_image U y hUne
  have hs2 : 2 ≤ (univ.filter (fun t => y t ≤ y s)).card := by
    rw [hU, Finset.mem_filter] at hsU
    exact hsU.2
  have hs3 : 3 ≤ (univ.filter (fun t => y t ≤ y s)).card := by
    have := h (y s)
    omega
  set L := univ.filter (fun t => y t < y s) with hL
  set E := univ.filter (fun t => y t = y s) with hE
  have hLc : L.card ≤ 1 := by
    by_cases hLne : L.Nonempty
    · obtain ⟨l, hl, hlmax⟩ := Finset.exists_max_image L y hLne
      have hyl : y l < y s := by
        rw [hL, Finset.mem_filter] at hl
        exact hl.2
      have hlU : l ∉ U := by
        intro hlU
        have := hmin l hlU
        omega
      have hcl : (univ.filter (fun t => y t ≤ y l)).card ≤ 1 := by
        rw [hU, Finset.mem_filter] at hlU
        have : ¬ 2 ≤ (univ.filter (fun t => y t ≤ y l)).card :=
          fun h2 => hlU ⟨Finset.mem_univ _, h2⟩
        omega
      have hsub : L ⊆ univ.filter (fun t => y t ≤ y l) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hlmax t ht
      exact le_trans (Finset.card_le_card hsub) hcl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hLne]
      simp
  have hsplit : (univ.filter (fun t => y t ≤ y s)) ⊆ L ∪ E := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [Finset.mem_union, hL, hE, Finset.mem_filter, Finset.mem_filter]
    rcases Nat.lt_or_ge (y t) (y s) with h' | h'
    · exact Or.inl ⟨Finset.mem_univ _, h'⟩
    · exact Or.inr ⟨Finset.mem_univ _, by omega⟩
  have hcard := le_trans (Finset.card_le_card hsplit) (Finset.card_union_le L E)
  have hsE : s ∈ E := by
    rw [hE, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, rfl⟩
  rcases Nat.lt_or_ge 0 L.card with hpos | hzero
  · obtain ⟨l, hLl⟩ := Finset.card_eq_one.1 (by omega : L.card = 1)
    have hlL : l ∈ L := by rw [hLl]; exact Finset.mem_singleton_self l
    have hyl : y l < y s := by
      rw [hL, Finset.mem_filter] at hlL
      exact hlL.2
    have hE1 : 1 ≤ (E.erase s).card := by
      rw [Finset.card_erase_of_mem hsE]
      omega
    obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 0 < (E.erase s).card)
    have hes : e ≠ s := (Finset.mem_erase.1 he).1
    have hye : y e = y s := by
      have := (Finset.mem_erase.1 he).2
      rw [hE, Finset.mem_filter] at this
      exact this.2
    have hls : l ≠ s := by
      rintro rfl
      omega
    refine ⟨{l, s}, ?_, y s, ?_, ⟨s, by simp, rfl⟩, ?_, ⟨e, ?_, hye⟩⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hls⟩
    · intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht'
      · omega
      · rw [Finset.mem_singleton.1 ht']
    · intro t ht
      by_contra hlt
      rw [not_le] at hlt
      have htL : t ∈ L := by
        rw [hL, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hlt⟩
      rw [hLl, Finset.mem_singleton] at htL
      apply ht
      rw [htL]
      exact Finset.mem_insert_self l {s}
    · intro he'
      rcases Finset.mem_insert.1 he' with rfl | he''
      · omega
      · exact hes (Finset.mem_singleton.1 he'')
  · have hL0 : L.card = 0 := by omega
    have hE3 : 3 ≤ E.card := by omega
    have hE2 : 1 < (E.erase s).card := by
      rw [Finset.card_erase_of_mem hsE]
      omega
    obtain ⟨e1, he1, e2, he2, he12⟩ := Finset.one_lt_card.1 hE2
    have he1s : e1 ≠ s := (Finset.mem_erase.1 he1).1
    have he2s : e2 ≠ s := (Finset.mem_erase.1 he2).1
    have hye1 : y e1 = y s := by
      have := (Finset.mem_erase.1 he1).2
      rw [hE, Finset.mem_filter] at this
      exact this.2
    have hye2 : y e2 = y s := by
      have := (Finset.mem_erase.1 he2).2
      rw [hE, Finset.mem_filter] at this
      exact this.2
    have hLempty : L = ∅ := Finset.card_eq_zero.1 hL0
    refine ⟨{s, e1}, ?_, y s, ?_, ⟨s, by simp, rfl⟩, ?_, ⟨e2, ?_, hye2⟩⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair he1s.symm⟩
    · intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht'
      · exact le_rfl
      · rw [Finset.mem_singleton.1 ht', hye1]
    · intro t _
      by_contra hlt
      rw [not_le] at hlt
      have htL : t ∈ L := by
        rw [hL, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hlt⟩
      rw [hLempty] at htL
      exact Finset.notMem_empty t htL
    · intro he'
      rcases Finset.mem_insert.1 he' with h' | h'
      · exact he2s h'
      · exact he12 (Finset.mem_singleton.1 h').symm

theorem window_iff (y : Fin 5 → ℕ) :
    Cy y ↔ ∀ v : ℕ, (univ.filter (fun t => y t ≤ v)).card ≠ 2 :=
  ⟨cy_to y, cy_of y⟩

/-! ### Negated window condition as a condition on consecutive strict threshold counts -/

theorem not_cy_iff (y : Fin 5 → ℕ) :
    ¬ Cy y ↔ ∀ v : ℕ, ¬ ((univ.filter (fun t => y t < v)).card ≤ 1 ∧
      3 ≤ (univ.filter (fun t => y t < v + 1)).card) := by
  rw [window_iff, not_forall]
  simp only [ne_eq, not_not]
  constructor
  · rintro ⟨w, hw⟩ v ⟨h1, h3⟩
    rcases Nat.lt_or_ge w v with h | h
    · have hsub : univ.filter (fun t => y t ≤ w) ⊆ univ.filter (fun t => y t < v) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        omega
      have := Finset.card_le_card hsub
      omega
    · have hsub : univ.filter (fun t => y t < v + 1) ⊆ univ.filter (fun t => y t ≤ w) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        omega
      have := Finset.card_le_card hsub
      omega
  · intro h
    by_contra hne
    simp only [not_exists] at hne
    have key : ∀ v, (univ.filter (fun t => y t < v)).card ≤ 1 := by
      intro v
      induction v with
      | zero => simp
      | succ v ih =>
        have h1 := h v
        have h2 := hne v
        have e : univ.filter (fun t => y t < v + 1) = univ.filter (fun t => y t ≤ v) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rw [e] at h1 ⊢
        by_contra hc
        exact h1 ⟨ih, by omega⟩
    have hall : univ.filter (fun t => y t < univ.sup y + 1) = univ := by
      apply Finset.filter_true_of_mem
      intro t _
      have := Finset.le_sup (f := y) (Finset.mem_univ t)
      omega
    have := key (univ.sup y + 1)
    rw [hall] at this
    simp at this

/-! ### Strict threshold sets -/

/-- Entry `k` of a set of positions (`false` past the end). -/
def fget (f : Fin 11 → Bool) (k : ℕ) : Bool := if h : k < 11 then f ⟨k, h⟩ else false

/-- Number of positions of window `i` lying in the set `f`. -/
def cntW (f : Fin 11 → Bool) (i : ℕ) : ℕ :=
  (univ.filter (fun t : Fin 5 => fget f (i + t) = true)).card

/-- Two consecutive strict threshold sets: no window goes from at most one position to at least
three positions. -/
def Comp (S T : Fin 11 → Bool) : Prop := ∀ i < (7 : ℕ), ¬ (cntW S i ≤ 1 ∧ 3 ≤ cntW T i)

instance decComp (S T : Fin 11 → Bool) : Decidable (Comp S T) := by
  unfold Comp
  infer_instance

/-- The positions where `x` is below `v`. -/
def Lt {n : ℕ} (x : Fin 11 → Fin (n + 1)) (v : ℕ) : Fin 11 → Bool :=
  fun p => decide ((x p : ℕ) < v)

theorem get_le {n : ℕ} (x : Fin 11 → Fin (n + 1)) (k : ℕ) : OMA.S_oeis_a249851.get x k ≤ n := by
  unfold OMA.S_oeis_a249851.get
  split_ifs
  · have := (x ⟨k, by assumption⟩).isLt
    omega
  · omega

theorem cnt_univ : ∀ i < (7 : ℕ), cntW (fun _ => true) i = 5 := by
  decide

theorem good_iff {n : ℕ} (x : Fin 11 → Fin (n + 1)) :
    good x = true ↔ ∀ v ≤ n, Comp (Lt x v) (Lt x (v + 1)) := by
  have step1 : good x = true ↔
      ∀ i < (7 : ℕ), ¬ Cy (fun t : Fin 5 => OMA.S_oeis_a249851.get x (i + t)) := by
    unfold good
    rw [decide_eq_true_iff]
    refine forall_congr' fun i => imp_congr_right fun _ => not_congr ?_
    constructor
    · rintro ⟨S, hS, v, _, h1, h2, h3, h4⟩
      exact ⟨S, hS, v, h1, h2, h3, h4⟩
    · rintro ⟨S, hS, v, h1, ⟨t, ht, htv⟩, h3, h4⟩
      refine ⟨S, hS, v, ?_, h1, ⟨t, ht, htv⟩, h3, h4⟩
      rw [← htv]
      exact Nat.lt_succ_of_le (get_le x _)
  have step2 : ∀ i < (7 : ℕ), ∀ v : ℕ,
      (univ.filter (fun t : Fin 5 => OMA.S_oeis_a249851.get x (i + t) < v)).card = cntW (Lt x v) i := by
    intro i hi v
    unfold cntW
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have ht : i + (t : ℕ) < 11 := by have := t.isLt; omega
    unfold OMA.S_oeis_a249851.get fget Lt
    rw [dif_pos ht, dif_pos ht, decide_eq_true_iff]
  have hfull : ∀ w, n < w → Lt x w = fun _ => true := by
    intro w hw
    funext p
    unfold Lt
    have := (x p).isLt
    simp only [decide_eq_true_iff]
    omega
  rw [step1]
  constructor
  · intro h v _ i hi
    have := (not_cy_iff _).1 (h i hi) v
    simp only [step2 i hi v, step2 i hi (v + 1)] at this
    exact this
  · intro h i hi
    rw [not_cy_iff]
    intro v
    simp only [step2 i hi v, step2 i hi (v + 1)]
    by_cases hv : v ≤ n
    · exact h v hv i hi
    · rw [hfull v (by omega), cnt_univ i hi]
      omega

/-! ### Chains of strict threshold sets -/

/-- Arrays with entries in `0..n` whose consecutive strict threshold sets are compatible, with
`Lt x n ⊆ T` and `Lt x n` compatible with `T`. -/
noncomputable def M (n : ℕ) (T : Fin 11 → Bool) : ℕ := by
  classical
  exact ((univ : Finset (Fin 11 → Fin (n + 1))).filter
    (fun x => (∀ p, Lt x n p = true → T p = true) ∧ (∀ v < n, Comp (Lt x v) (Lt x (v + 1))) ∧
      Comp (Lt x n) T)).card

theorem Lt_zero {n : ℕ} (x : Fin 11 → Fin (n + 1)) : Lt x 0 = fun _ => false := by
  funext p
  unfold Lt
  simp

theorem M_zero (T : Fin 11 → Bool) : M 0 T = if Comp (fun _ => false) T then 1 else 0 := by
  classical
  unfold M
  split_ifs with h
  · rw [Finset.filter_true_of_mem]
    · simp
    · intro x _
      refine ⟨fun p hp => ?_, fun v hv => absurd hv (Nat.not_lt_zero _), ?_⟩
      · rw [Lt_zero] at hp
        exact absurd hp (by simp)
      · rw [Lt_zero]
        exact h
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    apply h
    rw [← Lt_zero x]
    exact hx.2.2

/-- Restriction of an array with entries in `0..n+1` to entries in `0..n`. -/
def lower {n : ℕ} (x : Fin 11 → Fin (n + 2)) : Fin 11 → Fin (n + 1) :=
  fun p => ⟨min (x p : ℕ) n, by omega⟩

/-- Extension of an array with entries in `0..n` by the top value `n + 1` outside `S`. -/
def raise {n : ℕ} (S : Fin 11 → Bool) (x : Fin 11 → Fin (n + 1)) : Fin 11 → Fin (n + 2) :=
  fun p => if S p = true then ⟨x p, by omega⟩ else ⟨n + 1, by omega⟩

theorem Lt_lower {n : ℕ} (x : Fin 11 → Fin (n + 2)) (v : ℕ) (hv : v ≤ n) :
    Lt (lower x) v = Lt x v := by
  funext p
  show decide (min (x p : ℕ) n < v) = decide ((x p : ℕ) < v)
  rw [decide_eq_decide]
  constructor <;> intro h <;> omega

theorem raise_val {n : ℕ} (S : Fin 11 → Bool) (x : Fin 11 → Fin (n + 1)) (p : Fin 11) :
    ((raise S x p : Fin (n + 2)) : ℕ) = if S p = true then (x p : ℕ) else n + 1 := by
  unfold raise
  split_ifs <;> rfl

theorem M_succ (n : ℕ) (T : Fin 11 → Bool) :
    M (n + 1) T = ∑ S : Fin 11 → Bool,
      if Comp S T ∧ (∀ p, S p = true → T p = true) then M n S else 0 := by
  classical
  unfold M
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => Lt x (n + 1)) (t := univ)
    (fun x _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.filter_filter]
  split_ifs with hS
  · apply Finset.card_bij' (fun x _ => lower x) (fun x _ => raise S x)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨⟨_, h2, _⟩, h3⟩ := hx
      refine ⟨fun p hp => ?_, fun v hv => ?_, ?_⟩
      · rw [Lt_lower x n le_rfl] at hp
        rw [← h3]
        have hp' : (x p : ℕ) < n := of_decide_eq_true hp
        exact decide_eq_true (by omega)
      · rw [Lt_lower x v (by omega), Lt_lower x (v + 1) (by omega)]
        exact h2 v (by omega)
      · rw [Lt_lower x n le_rfl, ← h3]
        exact h2 n (by omega)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨h1, h2, h3⟩ := hx
      have hTS : Lt (raise S x) (n + 1) = S := by
        funext p
        show decide (((raise S x p : Fin (n + 2)) : ℕ) < n + 1) = S p
        rw [raise_val]
        by_cases hp : S p = true
        · rw [if_pos hp, hp]
          have := (x p).isLt
          exact decide_eq_true (by omega)
        · rw [if_neg hp]
          simp only [Bool.not_eq_true] at hp
          rw [hp]
          exact decide_eq_false (by omega)
      have hlow : ∀ v ≤ n, Lt (raise S x) v = Lt x v := by
        intro v hv
        funext p
        show decide (((raise S x p : Fin (n + 2)) : ℕ) < v) = decide ((x p : ℕ) < v)
        rw [raise_val]
        split_ifs with hp
        · rfl
        · have hxp : ¬ (x p : ℕ) < n := fun h => hp (h1 p (decide_eq_true h))
          rw [decide_eq_decide]
          omega
      refine ⟨⟨?_, fun v hv => ?_, ?_⟩, hTS⟩
      · rw [hTS]
        exact hS.2
      · rcases Nat.lt_or_ge v n with hv' | hv'
        · rw [hlow v (by omega), hlow (v + 1) (by omega)]
          exact h2 v hv'
        · obtain rfl : v = n := by omega
          rw [hlow v le_rfl, hTS]
          exact h3
      · rw [hTS]
        exact hS.1
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨_, h3⟩ := hx
      funext p
      apply Fin.ext
      rw [raise_val]
      have hiff : S p = true ↔ (x p : ℕ) < n + 1 := by
        rw [← h3]
        exact decide_eq_true_iff
      split_ifs with hp
      · show min (x p : ℕ) n = x p
        have := hiff.1 hp
        omega
      · have : ¬ (x p : ℕ) < n + 1 := fun h => hp (hiff.2 h)
        have := (x p).isLt
        omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨h1, _⟩ := hx
      funext p
      apply Fin.ext
      show min ((raise S x p : Fin (n + 2)) : ℕ) n = x p
      rw [raise_val]
      split_ifs with hp
      · have := (x p).isLt
        omega
      · have hxp : ¬ (x p : ℕ) < n := fun h => hp (h1 p (decide_eq_true h))
        have := (x p).isLt
        omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    rintro ⟨⟨h1, _, h3⟩, h4⟩
    apply hS
    rw [← h4]
    exact ⟨h3, h1⟩

/-! ### Codes on `Fin 2048` -/

/-- The set of positions with code `u`: position `p` is in it iff bit `p` of `u` is set. -/
def row (u : Fin 2048) : Fin 11 → Bool := fun p => Nat.testBit u.val p.val

/-- The code of a set of positions. -/
def code (f : Fin 11 → Bool) : ℕ := ∑ p : Fin 11, if f p = true then 2 ^ p.val else 0

set_option maxHeartbeats 2000000 in
theorem code_row : ∀ u : Fin 2048, code (row u) = u.val := by
  decide +kernel

theorem row_injective : Function.Injective row := by
  intro a b h
  apply Fin.ext
  rw [← code_row a, ← code_row b, h]

theorem row_bijective : Function.Bijective row := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨row_injective, by simp⟩

/-- Number of set bits among the low 11 bits. -/
def pcb (m : ℕ) : ℕ :=
  m % 2 + m / 2 % 2 + m / 4 % 2 + m / 8 % 2 + m / 16 % 2 + m / 32 % 2 +
    m / 64 % 2 + m / 128 % 2 + m / 256 % 2 + m / 512 % 2 + m / 1024 % 2

/-- Number of set bits among the low 5 bits. -/
def pcb5 (m : ℕ) : ℕ :=
  m % 2 + m / 2 % 2 + m / 4 % 2 + m / 8 % 2 + m / 16 % 2

set_option maxHeartbeats 2000000 in
theorem cnt_row : ∀ u : Fin 2048, cntW (row u) 0 = pcb5 (u.val % 32) ∧
    cntW (row u) 1 = pcb5 ((u.val / 2) % 32) ∧
    cntW (row u) 2 = pcb5 ((u.val / 4) % 32) ∧
    cntW (row u) 3 = pcb5 ((u.val / 8) % 32) ∧
    cntW (row u) 4 = pcb5 ((u.val / 16) % 32) ∧
    cntW (row u) 5 = pcb5 ((u.val / 32) % 32) ∧
    cntW (row u) 6 = pcb5 ((u.val / 64) % 32) := by
  decide +kernel

/-- O(1) check whether a 5-bit number has at most 1 set bit. -/
def le1_5 (x : ℕ) : Bool := (x &&& (x - 1)) == 0

theorem le1_5_eq : ∀ x : Fin 32, le1_5 x.val = decide (pcb5 x.val ≤ 1) := by
  decide +kernel

theorem le1_5_mod32 (m : ℕ) : le1_5 (m % 32) = decide (pcb5 (m % 32) ≤ 1) :=
  le1_5_eq ⟨m % 32, Nat.mod_lt m (by norm_num)⟩

/-- Precomputed 7-window check using `le1_5`. -/
def okMask (w : ℕ) (b0 b1 b2 b3 b4 b5 b6 : Bool) : Bool :=
  (!b0 || !le1_5 (w % 32)) &&
  (!b1 || !le1_5 ((w / 2) % 32)) &&
  (!b2 || !le1_5 ((w / 4) % 32)) &&
  (!b3 || !le1_5 ((w / 8) % 32)) &&
  (!b4 || !le1_5 ((w / 16) % 32)) &&
  (!b5 || !le1_5 ((w / 32) % 32)) &&
  (!b6 || !le1_5 ((w / 64) % 32))

def compc (s t : ℕ) : Bool :=
  okMask s
    (decide (3 ≤ pcb5 (t % 32)))
    (decide (3 ≤ pcb5 ((t / 2) % 32)))
    (decide (3 ≤ pcb5 ((t / 4) % 32)))
    (decide (3 ≤ pcb5 ((t / 8) % 32)))
    (decide (3 ≤ pcb5 ((t / 16) % 32)))
    (decide (3 ≤ pcb5 ((t / 32) % 32)))
    (decide (3 ≤ pcb5 ((t / 64) % 32)))

theorem compc_eq_prop (s t : ℕ) : compc s t = true ↔
    ¬ (pcb5 (s % 32) ≤ 1 ∧ 3 ≤ pcb5 (t % 32)) ∧
    ¬ (pcb5 ((s / 2) % 32) ≤ 1 ∧ 3 ≤ pcb5 ((t / 2) % 32)) ∧
    ¬ (pcb5 ((s / 4) % 32) ≤ 1 ∧ 3 ≤ pcb5 ((t / 4) % 32)) ∧
    ¬ (pcb5 ((s / 8) % 32) ≤ 1 ∧ 3 ≤ pcb5 ((t / 8) % 32)) ∧
    ¬ (pcb5 ((s / 16) % 32) ≤ 1 ∧ 3 ≤ pcb5 ((t / 16) % 32)) ∧
    ¬ (pcb5 ((s / 32) % 32) ≤ 1 ∧ 3 ≤ pcb5 ((t / 32) % 32)) ∧
    ¬ (pcb5 ((s / 64) % 32) ≤ 1 ∧ 3 ≤ pcb5 ((t / 64) % 32)) := by
  simp only [compc, okMask, le1_5_mod32, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_and_or, or_comm, and_assoc]

theorem compc_self (u : ℕ) : compc u u = true := by
  rw [compc_eq_prop]
  omega

theorem forall_lt_7 (P : ℕ → Prop) :
    (∀ i < (7 : ℕ), P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 := by
  constructor
  · intro h
    exact ⟨h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num),
      h 4 (by norm_num), h 5 (by norm_num), h 6 (by norm_num)⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩ i hi
    interval_cases i <;> assumption

theorem compc_iff (s t : Fin 2048) : Comp (row s) (row t) ↔ compc s.val t.val = true := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := cnt_row s
  obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := cnt_row t
  unfold Comp
  rw [forall_lt_7, compc_eq_prop, a0, a1, a2, a3, a4, a5, a6, b0, b1, b2, b3, b4, b5, b6]

theorem sub_iff (w u : Fin 2048) : (∀ p, row w p = true → row u p = true) ↔
    (w.val &&& u.val == w.val) = true := by
  rw [beq_iff_eq]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land]
    by_cases hi : i < 11
    · have := h ⟨i, hi⟩
      unfold row at this
      cases hw : w.val.testBit i <;> simp_all
    · have hw : w.val.testBit i = false := by
        apply Nat.testBit_eq_false_of_lt
        have h1 : (2048 : ℕ) ≤ 2 ^ i := by
          calc (2048 : ℕ) = 2 ^ 11 := by norm_num
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        have := w.isLt
        omega
      simp [hw]
  · intro h p hp
    unfold row at hp ⊢
    rw [← h, Nat.testBit_land] at hp
    simp only [Bool.and_eq_true] at hp
    exact hp.2

/-- The codes of the subsets of the set with code `u`. -/
def subs (u : Fin 2048) : Finset (Fin 2048) :=
  univ.filter (fun w : Fin 2048 => (w.val &&& u.val == w.val) = true)

/-- The codes of the strict subsets of the set with code `u`. -/
def ssubs (u : Fin 2048) : Finset (Fin 2048) :=
  (subs u).erase u

theorem mem_subs_self (u : Fin 2048) : u ∈ subs u := by
  simp [subs]

/-- The chain recursion on codes. -/
def G : ℕ → Fin 2048 → ℕ
  | 0, u => if compc 0 u.val = true then 1 else 0
  | n + 1, u => ∑ w ∈ subs u, if compc w.val u.val = true then G n w else 0

theorem row_zero : row 0 = fun _ => false := by
  funext p
  simp [row]

theorem M_eq_G (n : ℕ) : ∀ u : Fin 2048, M n (row u) = G n u := by
  induction n with
  | zero =>
    intro u
    rw [M_zero, ← row_zero, G]
    exact if_congr (compc_iff 0 u) rfl rfl
  | succ n ih =>
    intro u
    rw [M_succ, ← row_bijective.sum_comp]
    simp only [G, subs]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ih w]
    by_cases h1 : (w.val &&& u.val == w.val) = true
    · rw [if_pos h1]
      exact if_congr ((and_iff_left ((sub_iff w u).2 h1)).trans (compc_iff w u)) rfl rfl
    · rw [if_neg h1, if_neg (fun h => h1 ((sub_iff w u).1 h.2))]

theorem row_full : ∀ p, row 2047 p = true := by
  decide

theorem a_eq_G (n : ℕ) : a n = (G n 2047 : ℤ) := by
  classical
  have h1 : (univ.filter (fun x : Fin 11 → Fin (n + 1) => good x)) =
      univ.filter (fun x => (∀ p, Lt x n p = true → row 2047 p = true) ∧
        (∀ v < n, Comp (Lt x v) (Lt x (v + 1))) ∧ Comp (Lt x n) (row 2047)) := by
    apply Finset.filter_congr
    intro x _
    rw [good_iff]
    have hr : row 2047 = fun _ => true := funext row_full
    have hn : Lt x (n + 1) = row 2047 := by
      rw [hr]
      funext p
      unfold Lt
      have := (x p).isLt
      simp only [decide_eq_true_iff]
      omega
    constructor
    · intro h
      refine ⟨fun p _ => row_full p, fun v hv => h v (by omega), ?_⟩
      rw [← hn]
      exact h n le_rfl
    · rintro ⟨_, h2, h3⟩ v hv
      rcases Nat.lt_or_ge v n with h | h
      · exact h2 v h
      · obtain rfl : v = n := by omega
        rw [hn]
        exact h3
  unfold a
  rw [h1, ← M_eq_G]
  unfold M
  congr 2

/-! ### Nilpotent strict part and Newton binomial expansion -/

theorem G_succ_split (n : ℕ) (u : Fin 2048) :
    G (n + 1) u = G n u + ∑ w ∈ ssubs u, if compc w.val u.val = true then G n w else 0 := by
  change (∑ w ∈ subs u, if compc w.val u.val = true then G n w else 0) = _
  rw [← Finset.add_sum_erase _ _ (mem_subs_self u), compc_self, if_pos rfl]
  rfl

/-- Iterated strict-subset transfer operator (forward differences of `G` at `n = 0`). -/
def D : ℕ → Fin 2048 → ℕ
  | 0, u => G 0 u
  | k + 1, u => ∑ w ∈ ssubs u, if compc w.val u.val = true then D k w else 0

set_option maxHeartbeats 2000000 in
theorem pcb_eq_sum : ∀ u : Fin 2048, pcb u.val = ∑ i : Fin 11, if row u i = true then 1 else 0 := by
  decide +kernel

theorem pcb_le_11 (u : Fin 2048) : pcb u.val ≤ 11 := by
  rw [pcb_eq_sum]
  calc (∑ i : Fin 11, if row u i = true then 1 else 0)
      ≤ ∑ _i : Fin 11, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> omega
    _ = 11 := by simp

theorem pcb_lt_of_mem_ssubs (u w : Fin 2048) (hw : w ∈ ssubs u) : pcb w.val < pcb u.val := by
  rw [pcb_eq_sum w, pcb_eq_sum u]
  have hne : w ≠ u := (Finset.mem_erase.1 hw).1
  have hsub : ∀ p : Fin 11, row w p = true → row u p = true :=
    (sub_iff w u).2 (Finset.mem_filter.1 (Finset.mem_erase.1 hw).2).2
  apply Finset.sum_lt_sum
  · intro i _
    by_cases hwi : row w i = true
    · rw [if_pos hwi, if_pos (hsub i hwi)]
    · rw [if_neg hwi]; split_ifs <;> omega
  · by_contra hall
    push Not at hall
    apply hne
    apply row_injective
    funext i
    have hi := hall i (Finset.mem_univ i)
    cases hwi : row w i <;> cases hui : row u i
    · rfl
    · simp [hwi, hui] at hi
    · exact absurd (hsub i hwi) (by simp [hui])
    · rfl

theorem D_eq_zero_of_pcb_lt (k : ℕ) : ∀ u : Fin 2048, pcb u.val < k → D k u = 0 := by
  induction k with
  | zero =>
    intro u hu
    omega
  | succ k ih =>
    intro u hu
    simp only [D]
    apply Finset.sum_eq_zero
    intro w hw
    split_ifs
    · exact ih w (by have := pcb_lt_of_mem_ssubs u w hw; omega)
    · rfl

theorem D_twelve_eq_zero (u : Fin 2048) : D 12 u = 0 :=
  D_eq_zero_of_pcb_lt 12 u (by have := pcb_le_11 u; omega)

theorem G_eq_sum_D (n : ℕ) : ∀ u : Fin 2048,
    G n u = ∑ k ∈ Finset.range 12, D k u * Nat.choose n k := by
  induction n with
  | zero =>
    intro u
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, mul_one, Nat.choose_zero_succ, mul_zero,
      Finset.sum_const_zero, zero_add]
    rfl
  | succ n ih =>
    intro u
    rw [G_succ_split, ih u]
    have h2 : (∑ w ∈ ssubs u, if compc w.val u.val = true then G n w else 0) =
        ∑ k ∈ Finset.range 12, D (k + 1) u * Nat.choose n k := by
      simp_rw [ih]
      have hite : ∀ w ∈ ssubs u,
          (if compc w.val u.val = true then ∑ k ∈ Finset.range 12, D k w * Nat.choose n k else 0) =
          ∑ k ∈ Finset.range 12, (if compc w.val u.val = true then D k w else 0) * Nat.choose n k := by
        intro w _
        split_ifs
        · rfl
        · simp
      rw [Finset.sum_congr rfl hite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul]
      rfl
    rw [h2]
    rw [Finset.sum_range_succ' (fun k => D k u * Nat.choose n k) 11]
    rw [Finset.sum_range_succ (fun k => D (k + 1) u * Nat.choose n k) 11]
    rw [D_twelve_eq_zero u, zero_mul, add_zero]
    rw [Finset.sum_range_succ' (fun k => D k u * Nat.choose (n + 1) k) 11]
    simp only [Nat.choose_zero_right, mul_one]
    have hcomb : (∑ k ∈ Finset.range 11, D (k + 1) u * Nat.choose n (k + 1)) +
        (∑ k ∈ Finset.range 11, D (k + 1) u * Nat.choose n k) =
        ∑ k ∈ Finset.range 11, D (k + 1) u * Nat.choose (n + 1) (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ, mul_add]
      ring
    linarith

/-! ### Binary-tree subset-sum evaluator for fast kernel certification of `D` -/

/-- Binary trie of depth 11 storing `D k w` with zero-subtree pruning. -/
inductive BTree
  | Z
  | L (v : ℕ)
  | N (l r : BTree)

open BTree in
def bget : ℕ → BTree → ℕ → ℕ
  | _, Z, _ => 0
  | 0, L v, _ => v
  | _ + 1, L _, _ => 0
  | 0, N _ _, _ => 0
  | b + 1, N l r, w =>
    if Nat.testBit w b then bget b r w else bget b l w

/-- Reference subset-sum over the low `b` bits of `u`. -/
def sumSubsAux (f : ℕ → ℕ) (u : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => f acc
  | b + 1, acc =>
    if Nat.testBit u b then
      sumSubsAux f u b acc + sumSubsAux f u b (acc + 2 ^ b)
    else
      sumSubsAux f u b acc

open BTree in
/-- Direct tree-walking subset-sum with precomputed window flags and zero-subtree pruning. -/
def sumSubsTreeAux (u : ℕ) (b0 b1 b2 b3 b4 b5 b6 : Bool) : ℕ → ℕ → BTree → ℕ
  | _, _, Z => 0
  | 0, w, L v => if okMask w b0 b1 b2 b3 b4 b5 b6 then v else 0
  | _ + 1, _, L _ => 0
  | 0, _, N _ _ => 0
  | b + 1, acc, N l r =>
    if Nat.testBit u b then
      sumSubsTreeAux u b0 b1 b2 b3 b4 b5 b6 b acc l +
        sumSubsTreeAux u b0 b1 b2 b3 b4 b5 b6 b (acc + 2 ^ b) r
    else
      sumSubsTreeAux u b0 b1 b2 b3 b4 b5 b6 b acc l

def sumSubsTree (u : ℕ) (t : BTree) : ℕ :=
  sumSubsTreeAux u
    (decide (3 ≤ pcb5 (u % 32)))
    (decide (3 ≤ pcb5 ((u / 2) % 32)))
    (decide (3 ≤ pcb5 ((u / 4) % 32)))
    (decide (3 ≤ pcb5 ((u / 8) % 32)))
    (decide (3 ≤ pcb5 ((u / 16) % 32)))
    (decide (3 ≤ pcb5 ((u / 32) % 32)))
    (decide (3 ≤ pcb5 ((u / 64) % 32)))
    11 0 t

theorem sumSubsAux_zero (u : ℕ) : ∀ b acc, sumSubsAux (fun _ => 0) u b acc = 0 := by
  intro b
  induction b with
  | zero => intro acc; rfl
  | succ b ih =>
    intro acc
    simp only [sumSubsAux]
    split_ifs <;> simp [ih]

theorem sumSubsAux_congr (f g : ℕ → ℕ) (u : ℕ) :
    ∀ b acc, (∀ w < 2 ^ b, f (acc + w) = g (acc + w)) →
      sumSubsAux f u b acc = sumSubsAux g u b acc := by
  intro b
  induction b with
  | zero =>
    intro acc h
    simpa [sumSubsAux] using h 0 (by norm_num)
  | succ b ih =>
    intro acc h
    have hlt : 2 ^ b < 2 ^ (b + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    simp only [sumSubsAux]
    split_ifs
    · congr 1
      · exact ih acc fun w hw => h w (by omega)
      · exact ih (acc + 2 ^ b) fun w hw => by
          have := h (2 ^ b + w) (by rw [pow_succ]; omega)
          simpa [add_assoc] using this
    · exact ih acc fun w hw => h w (by omega)

theorem testBit_add_two_pow_of_lt (acc b j : ℕ) (hj : j < b) :
    (acc + 2 ^ b).testBit j = acc.testBit j := by
  have hpow : 2 ^ b = 2 ^ j * (2 * 2 ^ (b - j - 1)) := by
    rw [← mul_assoc, ← pow_succ, ← pow_add]
    congr 1; omega
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hpow,
    Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ j)]
  simp

theorem testBit_add_lt (acc w b : ℕ) (hacc : ∀ j ≤ b, acc.testBit j = false) (hw : w < 2 ^ b) :
    (acc + w).testBit b = false := by
  have hdiv : acc % 2 ^ (b + 1) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow]
    by_cases hj : j < b + 1
    · simp [hj, hacc j (by omega)]
    · simp [hj]
  have hq : acc = 2 ^ (b + 1) * (acc / 2 ^ (b + 1)) := by
    have := Nat.div_add_mod acc (2 ^ (b + 1))
    omega
  rw [Nat.testBit, hq, show 2 ^ (b + 1) * (acc / 2 ^ (b + 1)) = 2 ^ b * (2 * (acc / 2 ^ (b + 1))) by ring]
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hw]
  simp

theorem testBit_add_pow_lt (acc w b : ℕ) (hacc : ∀ j ≤ b, acc.testBit j = false) (hw : w < 2 ^ b) :
    (acc + 2 ^ b + w).testBit b = true := by
  have hdiv : acc % 2 ^ (b + 1) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow]
    by_cases hj : j < b + 1
    · simp [hj, hacc j (by omega)]
    · simp [hj]
  have hq : acc = 2 ^ (b + 1) * (acc / 2 ^ (b + 1)) := by
    have := Nat.div_add_mod acc (2 ^ (b + 1))
    omega
  rw [Nat.testBit, hq,
    show 2 ^ (b + 1) * (acc / 2 ^ (b + 1)) + 2 ^ b + w =
      2 ^ b * (2 * (acc / 2 ^ (b + 1)) + 1) + w by ring]
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hw]
  simp

theorem sumSubsTreeAux_eq (u : ℕ) (b0 b1 b2 b3 b4 b5 b6 : Bool) :
    ∀ b t acc, (∀ j < b, acc.testBit j = false) →
      sumSubsTreeAux u b0 b1 b2 b3 b4 b5 b6 b acc t =
        sumSubsAux (fun w => if okMask w b0 b1 b2 b3 b4 b5 b6 = true then bget b t w else 0) u b acc := by
  intro b
  induction b with
  | zero =>
    intro t acc _
    cases t with
    | Z => simp [sumSubsTreeAux, sumSubsAux, bget]
    | L v => simp [sumSubsTreeAux, sumSubsAux, bget]
    | N l r => simp [sumSubsTreeAux, sumSubsAux, bget]
  | succ b ih =>
    intro t acc hacc
    cases t with
    | Z =>
      simp only [sumSubsTreeAux, bget, ite_self]
      exact (sumSubsAux_zero u (b + 1) acc).symm
    | L v =>
      simp only [sumSubsTreeAux, bget, ite_self]
      exact (sumSubsAux_zero u (b + 1) acc).symm
    | N l r =>
      have hacc_b : ∀ j < b, acc.testBit j = false := fun j hj => hacc j (by omega)
      have hacc_r : ∀ j < b, (acc + 2 ^ b).testBit j = false := by
        intro j hj
        rw [testBit_add_two_pow_of_lt acc b j hj]
        exact hacc j (by omega)
      have hl_congr : sumSubsAux (fun w => if okMask w b0 b1 b2 b3 b4 b5 b6 = true then bget b l w else 0) u b acc =
          sumSubsAux (fun w => if okMask w b0 b1 b2 b3 b4 b5 b6 = true then bget (b + 1) (BTree.N l r) w else 0) u b acc := by
        apply sumSubsAux_congr
        intro w hw
        have hb0 : (acc + w).testBit b = false := testBit_add_lt acc w b (fun j hj => hacc j (by omega)) hw
        simp [bget, hb0]
      have hr_congr : sumSubsAux (fun w => if okMask w b0 b1 b2 b3 b4 b5 b6 = true then bget b r w else 0) u b (acc + 2 ^ b) =
          sumSubsAux (fun w => if okMask w b0 b1 b2 b3 b4 b5 b6 = true then bget (b + 1) (BTree.N l r) w else 0) u b (acc + 2 ^ b) := by
        apply sumSubsAux_congr
        intro w hw
        have hb1 : (acc + 2 ^ b + w).testBit b = true := testBit_add_pow_lt acc w b (fun j hj => hacc j (by omega)) hw
        simp [bget, hb1]
      simp only [sumSubsTreeAux, sumSubsAux]
      split_ifs
      · rw [ih l acc hacc_b, ih r (acc + 2 ^ b) hacc_r, hl_congr, hr_congr]
      · rw [ih l acc hacc_b, hl_congr]

theorem land_add_pow_two_iff (w u b : ℕ) (hw : w < 2 ^ b) :
    ((w + 2 ^ b) &&& u == w + 2 ^ b) = true ↔
      u.testBit b = true ∧ (w &&& u == w) = true := by
  simp only [beq_iff_eq]
  have hbit : ∀ j, (w + 2 ^ b).testBit j = (w.testBit j || decide (j = b)) := by
    intro j
    by_cases hj : j = b
    · subst hj
      rw [add_comm, Nat.testBit_two_pow_add_eq]
      have hw0 : w.testBit j = false := Nat.testBit_eq_false_of_lt hw
      simp [hw0]
    · by_cases hlt : j < b
      · rw [testBit_add_two_pow_of_lt w b j hlt]
        simp [hj]
      · have hgt : b + 1 ≤ j := by omega
        have hlt1 : w + 2 ^ b < 2 ^ j := by
          calc w + 2 ^ b < 2 ^ b + 2 ^ b := by omega
            _ = 2 ^ (b + 1) := by ring
            _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hgt
        have hlt2 : w < 2 ^ j := by omega
        rw [Nat.testBit_eq_false_of_lt hlt1, Nat.testBit_eq_false_of_lt hlt2]
        simp [hj]
  constructor
  · intro h
    constructor
    · have := congrArg (fun x => x.testBit b) h
      rw [Nat.testBit_land, hbit b] at this
      simp at this
      exact this
    · apply Nat.eq_of_testBit_eq
      intro j
      have := congrArg (fun x => x.testBit j) h
      rw [Nat.testBit_land, hbit j] at this
      by_cases hj : j = b
      · subst hj
        have hw0 : w.testBit j = false := Nat.testBit_eq_false_of_lt hw
        rw [Nat.testBit_land, hw0]
        simp
      · simp only [hj, decide_false, Bool.or_false] at this
        rw [Nat.testBit_land]
        exact this
  · rintro ⟨hub, hwu⟩
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_land, hbit j]
    by_cases hj : j = b
    · subst hj
      simp [hub]
    · simp only [hj, decide_false, Bool.or_false]
      have := congrArg (fun x => x.testBit j) hwu
      rw [Nat.testBit_land] at this
      exact this

theorem sumSubsAux_eq_filter (f : ℕ → ℕ) (u : ℕ) :
    ∀ b acc, sumSubsAux f u b acc =
      ∑ w ∈ (Finset.range (2 ^ b)).filter (fun w => (w &&& u == w) = true), f (acc + w) := by
  intro b
  induction b with
  | zero =>
    intro acc
    simp [sumSubsAux, Finset.filter_singleton]
  | succ b ih =>
    intro acc
    have hpow : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by ring
    rw [hpow, Finset.range_add, Finset.filter_union, Finset.sum_union]
    · have hmap : ((Finset.range (2 ^ b)).map (addLeftEmbedding (2 ^ b))).filter
          (fun w => (w &&& u == w) = true) =
          if u.testBit b = true then
            ((Finset.range (2 ^ b)).filter (fun w => (w &&& u == w) = true)).map
              (addLeftEmbedding (2 ^ b))
          else ∅ := by
        split_ifs with hub
        · ext x
          simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_range,
            addLeftEmbedding_apply]
          constructor
          · rintro ⟨⟨w, hw, rfl⟩, hx⟩
            refine ⟨w, ⟨hw, ?_⟩, rfl⟩
            rw [add_comm] at hx
            exact ((land_add_pow_two_iff w u b hw).1 hx).2
          · rintro ⟨w, ⟨hw, hwu⟩, rfl⟩
            refine ⟨⟨w, hw, rfl⟩, ?_⟩
            rw [add_comm]
            exact (land_add_pow_two_iff w u b hw).2 ⟨hub, hwu⟩
        · rw [Finset.filter_eq_empty_iff]
          intro x hx
          simp only [Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply] at hx
          obtain ⟨w, hw, rfl⟩ := hx
          intro hx'
          rw [add_comm] at hx'
          exact hub ((land_add_pow_two_iff w u b hw).1 hx').1
      rw [hmap]
      simp only [sumSubsAux]
      split_ifs with hub
      · rw [Finset.sum_map, ih acc, ih (acc + 2 ^ b)]
        congr 1
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [addLeftEmbedding_apply]
        ring_nf
      · rw [Finset.sum_empty, add_zero, ih acc]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map,
        addLeftEmbedding_apply] at hx1 hx2
      obtain ⟨⟨w, _, rfl⟩, _⟩ := hx2
      omega

theorem sumSubsTree_eq_subs (t : BTree) (u : Fin 2048) :
    sumSubsTree u.val t = ∑ w ∈ subs u, if compc w.val u.val = true then bget 11 t w.val else 0 := by
  unfold sumSubsTree compc
  rw [sumSubsTreeAux_eq _ _ _ _ _ _ _ _ 11 t 0 (fun _ _ => by simp), sumSubsAux_eq_filter]
  refine Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_range.1 (Finset.mem_filter.1 hw).1)⟩)
    ?_ ?_ ?_ ?_
  · intro w hw
    simp only [subs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.mem_filter.1 hw).2
  · intro w1 _ w2 _ h
    exact congrArg Fin.val h
  · intro w hw
    refine ⟨w.val, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨w.isLt, (Finset.mem_filter.1 hw).2⟩
  · intro w _
    simp

/-! ### Binary-tree tables for `D k u`, `k = 0..10` -/

section Tables
open BTree

def tabT0 : BTree := N (N (N (N (N (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (Z)))) (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (N (N (L 1) (Z)) (Z)))) (N (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (N (N (L 1) (Z)) (Z))) (N (N (N (L 1) (Z)) (Z)) (Z)))) (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (Z))) (N (N (N (L 1) (L 1)) (Z)) (Z))) (N (N (N (N (L 1) (L 1)) (Z)) (Z)) (Z)))) (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (Z)))) (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (Z))) (N (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (Z)) (Z))) (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (Z)) (Z)) (Z)))) (N (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (Z)))) (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (N (N (L 1) (Z)) (Z)))) (N (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (N (N (L 1) (Z)) (Z))) (Z))) (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (Z))) (Z)) (Z))) (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (Z)))) (Z)) (Z)) (Z)))) (N (N (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (Z)))) (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (N (N (L 1) (Z)) (Z)))) (N (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (N (N (L 1) (Z)) (Z))) (N (N (N (L 1) (Z)) (Z)) (Z)))) (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (Z))) (N (N (N (L 1) (L 1)) (Z)) (Z))) (Z))) (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (Z)))) (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (Z))) (Z)) (Z))) (N (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (Z)))) (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (N (N (L 1) (Z)) (Z)))) (Z)) (Z)) (Z)))) (N (N (N (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (Z)))) (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (N (N (L 1) (Z)) (Z)))) (N (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (N (N (L 1) (Z)) (Z))) (N (N (N (L 1) (Z)) (Z)) (Z)))) (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (Z))) (N (N (N (L 1) (L 1)) (Z)) (Z))) (N (N (N (N (L 1) (L 1)) (Z)) (Z)) (Z)))) (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (Z)))) (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (Z))) (N (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (Z)) (Z))) (Z))) (N (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (Z)))) (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (N (N (L 1) (Z)) (Z)))) (N (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (N (N (L 1) (Z)) (Z))) (Z))) (Z)) (Z))) (N (N (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (Z)))) (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (N (N (L 1) (Z)) (Z)))) (N (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (N (N (L 1) (Z)) (Z))) (N (N (N (L 1) (Z)) (Z)) (Z)))) (Z)) (Z)) (Z)))) (N (N (N (N (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (Z)))) (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (N (N (L 1) (Z)) (Z)))) (N (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (N (N (L 1) (Z)) (Z))) (N (N (N (L 1) (Z)) (Z)) (Z)))) (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (Z))) (N (N (N (L 1) (L 1)) (Z)) (Z))) (N (N (N (N (L 1) (L 1)) (Z)) (Z)) (Z)))) (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (Z)))) (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (Z))) (N (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (Z)) (Z))) (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (Z)) (Z)) (Z)))) (N (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (Z)))) (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (N (N (L 1) (Z)) (Z)))) (N (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (N (N (L 1) (Z)) (Z))) (Z))) (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (Z))) (Z)) (Z))) (Z))) (N (N (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (Z)))) (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (N (N (L 1) (Z)) (Z)))) (N (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (N (N (L 1) (Z)) (Z))) (N (N (N (L 1) (Z)) (Z)) (Z)))) (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (Z))) (N (N (N (L 1) (L 1)) (Z)) (Z))) (Z))) (Z)) (Z))) (N (N (N (N (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (Z)))) (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (N (N (L 1) (Z)) (Z)))) (N (N (N (N (L 1) (L 1)) (N (L 1) (Z))) (N (N (L 1) (Z)) (Z))) (N (N (N (L 1) (Z)) (Z)) (Z)))) (N (N (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (Z))) (N (N (N (L 1) (L 1)) (Z)) (Z))) (N (N (N (N (L 1) (L 1)) (Z)) (Z)) (Z)))) (Z)) (Z)) (Z)))

def tabT1 : BTree := N (N (N (N (N (N (N (N (N (N (N (Z) (L 1)) (N (L 1) (L 3))) (N (N (L 1) (L 3)) (N (L 3) (L 3)))) (N (N (N (L 1) (L 3)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 3) (L 3))))) (N (N (N (N (L 1) (L 3)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 3) (L 3)))) (N (N (N (L 3) (L 3)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 3) (L 3)))))) (N (N (N (N (N (L 1) (L 3)) (N (L 3) (L 7))) (N (N (L 3) (L 7)) (N (L 3) (L 3)))) (N (N (N (L 3) (L 7)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 1) (L 3))))) (N (N (N (N (L 3) (L 7)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 1) (L 3)))) (N (N (N (L 3) (L 3)) (N (L 1) (L 3))) (N (N (L 1) (L 3)) (N (L 1) (L 3))))))) (N (N (N (N (N (N (L 1) (L 3)) (N (L 3) (L 7))) (N (N (L 3) (L 7)) (N (L 7) (L 6)))) (N (N (N (L 3) (L 7)) (N (L 7) (L 6))) (N (N (L 3) (L 3)) (N (L 3) (L 3))))) (N (N (N (N (L 3) (L 7)) (N (L 7) (L 6))) (N (N (L 3) (L 3)) (N (L 3) (L 3)))) (N (N (N (L 3) (L 3)) (N (L 3) (L 3))) (N (N (L 1) (L 1)) (N (L 3) (L 3)))))) (N (N (N (N (N (L 3) (L 7)) (N (L 7) (L 15))) (N (N (L 3) (L 6)) (N (L 3) (L 3)))) (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 1) (L 1)) (N (L 1) (L 3))))) (N (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 1) (L 1)) (N (L 1) (L 3)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 3))) (N (N (Z) (L 1)) (N (L 1) (L 3)))))))) (N (N (N (N (N (N (N (L 1) (L 3)) (N (L 3) (L 7))) (N (N (L 3) (L 7)) (N (L 7) (L 6)))) (N (N (N (L 3) (L 7)) (N (L 7) (L 6))) (N (N (L 7) (L 6)) (N (L 6) (L 6))))) (N (N (N (N (L 3) (L 7)) (N (L 7) (L 6))) (N (N (L 7) (L 6)) (N (L 6) (L 6)))) (N (N (N (L 3) (L 3)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 3) (L 3)))))) (N (N (N (N (N (L 3) (L 7)) (N (L 7) (L 15))) (N (N (L 7) (L 15)) (N (L 6) (L 6)))) (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 1) (L 3))))) (N (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 1) (L 3)))) (N (N (N (L 1) (L 1)) (N (Z) (L 1))) (N (N (L 1) (L 3)) (N (L 1) (L 3))))))) (N (N (N (N (N (N (L 3) (L 7)) (N (L 7) (L 15))) (N (N (L 7) (L 15)) (N (L 15) (L 12)))) (N (N (N (L 3) (L 6)) (N (L 6) (L 5))) (N (N (L 3) (L 3)) (N (L 3) (L 3))))) (N (N (N (N (L 3) (L 6)) (N (L 6) (L 5))) (N (N (L 3) (L 3)) (N (L 3) (L 3)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 3) (L 3)))))) (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 3) (L 6)) (N (L 3) (L 3)))) (N (N (N (L 1) (L 2)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 3))))) (N (N (N (N (L 1) (L 2)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 3)))) (N (N (Z) (N (Z) (L 1))) (N (N (Z) (L 1)) (N (L 1) (L 3))))))))) (N (N (N (N (N (N (N (N (L 1) (L 3)) (N (L 3) (L 7))) (N (N (L 3) (L 7)) (N (L 7) (L 6)))) (N (N (N (L 3) (L 7)) (N (L 7) (L 6))) (N (N (L 7) (L 6)) (N (L 6) (L 6))))) (N (N (N (N (L 3) (L 7)) (N (L 7) (L 6))) (N (N (L 7) (L 6)) (N (L 6) (L 6)))) (N (N (N (L 7) (L 6)) (N (L 6) (L 6))) (N (N (L 6) (L 6)) (N (L 6) (L 6)))))) (N (N (N (N (N (L 3) (L 7)) (N (L 7) (L 15))) (N (N (L 7) (L 15)) (N (L 6) (L 6)))) (N (N (N (L 7) (L 15)) (N (L 6) (L 6))) (N (N (L 6) (L 6)) (N (L 2) (L 6))))) (N (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 1) (L 3)))) (N (N (N (L 3) (L 3)) (N (L 1) (L 3))) (N (N (L 1) (L 3)) (N (L 1) (L 3))))))) (N (N (N (N (N (N (L 3) (L 7)) (N (L 7) (L 15))) (N (N (L 7) (L 15)) (N (L 15) (L 12)))) (N (N (N (L 7) (L 15)) (N (L 15) (L 12))) (N (N (L 6) (L 6)) (N (L 6) (L 6))))) (N (N (N (N (L 3) (L 6)) (N (L 6) (L 5))) (N (N (L 3) (L 3)) (N (L 3) (L 3)))) (N (N (N (L 3) (L 3)) (N (L 3) (L 3))) (N (N (L 1) (L 1)) (N (L 3) (L 3)))))) (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 3) (L 6)) (N (L 3) (L 3)))) (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 1) (L 1)) (N (L 1) (L 3))))) (N (N (N (N (L 1) (L 2)) (N (L 1) (L 1))) (N (Z) (N (Z) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 3))) (N (N (Z) (L 1)) (N (L 1) (L 3)))))))) (N (N (N (N (N (N (N (L 3) (L 7)) (N (L 7) (L 15))) (N (N (L 7) (L 15)) (N (L 15) (L 12)))) (N (N (N (L 7) (L 15)) (N (L 15) (L 12))) (N (N (L 15) (L 12)) (N (L 12) (L 12))))) (N (N (N (N (L 3) (L 6)) (N (L 6) (L 5))) (N (N (L 6) (L 5)) (N (L 5) (L 5)))) (N (N (N (L 3) (L 3)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 3) (L 3)))))) (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 6) (L 12)) (N (L 5) (L 5)))) (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 1) (L 3))))) (N (N (N (N (L 1) (L 2)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (Z) (L 1)))) (N (N (N (L 1) (L 1)) (N (Z) (L 1))) (N (N (L 1) (L 3)) (N (L 1) (L 3))))))) (N (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 6) (L 12)) (N (L 12) (L 9)))) (N (N (N (L 3) (L 6)) (N (L 6) (L 5))) (N (N (L 3) (L 3)) (N (L 3) (L 3))))) (N (N (N (N (L 1) (L 2)) (N (L 2) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 3) (L 3)))))) (N (N (N (N (N (L 1) (L 2)) (N (L 2) (L 4))) (N (N (L 1) (L 2)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 2)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 3) (L 3))))) (N (N (Z) (N (Z) (N (L 1) (L 1)))) (N (N (Z) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 3) (L 3)))))))))) (N (N (N (N (N (N (N (N (N (L 1) (L 3)) (N (L 3) (L 7))) (N (N (L 3) (L 7)) (N (L 7) (L 6)))) (N (N (N (L 3) (L 7)) (N (L 7) (L 6))) (N (N (L 7) (L 6)) (N (L 6) (L 6))))) (N (N (N (N (L 3) (L 7)) (N (L 7) (L 6))) (N (N (L 7) (L 6)) (N (L 6) (L 6)))) (N (N (N (L 7) (L 6)) (N (L 6) (L 6))) (N (N (L 6) (L 6)) (N (L 6) (L 6)))))) (N (N (N (N (N (L 3) (L 7)) (N (L 7) (L 15))) (N (N (L 7) (L 15)) (N (L 6) (L 6)))) (N (N (N (L 7) (L 15)) (N (L 6) (L 6))) (N (N (L 6) (L 6)) (N (L 2) (L 6))))) (N (N (N (N (L 7) (L 15)) (N (L 6) (L 6))) (N (N (L 6) (L 6)) (N (L 2) (L 6)))) (N (N (N (L 6) (L 6)) (N (L 2) (L 6))) (N (N (L 2) (L 6)) (N (L 2) (L 6))))))) (N (N (N (N (N (N (L 3) (L 7)) (N (L 7) (L 15))) (N (N (L 7) (L 15)) (N (L 15) (L 12)))) (N (N (N (L 7) (L 15)) (N (L 15) (L 12))) (N (N (L 6) (L 6)) (N (L 6) (L 6))))) (N (N (N (N (L 7) (L 15)) (N (L 15) (L 12))) (N (N (L 6) (L 6)) (N (L 6) (L 6)))) (N (N (N (L 6) (L 6)) (N (L 6) (L 6))) (N (N (L 2) (L 2)) (N (L 6) (L 6)))))) (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 3) (L 6)) (N (L 3) (L 3)))) (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 1) (L 1)) (N (L 1) (L 3))))) (N (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 1) (L 1)) (N (L 1) (L 3)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 3))) (N (N (Z) (L 1)) (N (L 1) (L 3)))))))) (N (N (N (N (N (N (N (L 3) (L 7)) (N (L 7) (L 15))) (N (N (L 7) (L 15)) (N (L 15) (L 12)))) (N (N (N (L 7) (L 15)) (N (L 15) (L 12))) (N (N (L 15) (L 12)) (N (L 12) (L 12))))) (N (N (N (N (L 7) (L 15)) (N (L 15) (L 12))) (N (N (L 15) (L 12)) (N (L 12) (L 12)))) (N (N (N (L 6) (L 6)) (N (L 6) (L 6))) (N (N (L 6) (L 6)) (N (L 6) (L 6)))))) (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 6) (L 12)) (N (L 5) (L 5)))) (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 1) (L 3))))) (N (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 1) (L 3)))) (N (N (N (L 1) (L 1)) (N (Z) (L 1))) (N (N (L 1) (L 3)) (N (L 1) (L 3))))))) (N (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 6) (L 12)) (N (L 12) (L 9)))) (N (N (N (L 3) (L 6)) (N (L 6) (L 5))) (N (N (L 3) (L 3)) (N (L 3) (L 3))))) (N (N (N (N (L 3) (L 6)) (N (L 6) (L 5))) (N (N (L 3) (L 3)) (N (L 3) (L 3)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 3) (L 3)))))) (N (N (N (N (N (L 1) (L 2)) (N (L 2) (L 4))) (N (N (L 1) (L 2)) (N (L 1) (L 1)))) (N (Z) (N (Z) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 2)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 3) (L 3)))) (N (N (Z) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 3) (L 3))))))))) (N (N (N (N (N (N (N (N (L 3) (L 7)) (N (L 7) (L 15))) (N (N (L 7) (L 15)) (N (L 15) (L 12)))) (N (N (N (L 7) (L 15)) (N (L 15) (L 12))) (N (N (L 15) (L 12)) (N (L 12) (L 12))))) (N (N (N (N (L 7) (L 15)) (N (L 15) (L 12))) (N (N (L 15) (L 12)) (N (L 12) (L 12)))) (N (N (N (L 15) (L 12)) (N (L 12) (L 12))) (N (N (L 12) (L 12)) (N (L 12) (L 12)))))) (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 6) (L 12)) (N (L 5) (L 5)))) (N (N (N (L 6) (L 12)) (N (L 5) (L 5))) (N (N (L 5) (L 5)) (N (L 1) (L 5))))) (N (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 1) (L 3)))) (N (N (N (L 3) (L 3)) (N (L 1) (L 3))) (N (N (L 1) (L 3)) (N (L 1) (L 3))))))) (N (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 6) (L 12)) (N (L 12) (L 9)))) (N (N (N (L 6) (L 12)) (N (L 12) (L 9))) (N (N (L 5) (L 5)) (N (L 5) (L 5))))) (N (N (N (N (L 3) (L 6)) (N (L 6) (L 5))) (N (N (L 3) (L 3)) (N (L 3) (L 3)))) (N (N (N (L 3) (L 3)) (N (L 3) (L 3))) (N (N (L 1) (L 1)) (N (L 3) (L 3)))))) (N (N (N (N (N (L 1) (L 2)) (N (L 2) (L 4))) (N (N (L 1) (L 2)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 2)) (N (L 1) (L 1))) (N (Z) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 2)) (N (L 1) (L 1))) (N (Z) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 3) (L 3))) (N (N (L 1) (L 1)) (N (L 3) (L 3)))))))) (N (N (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 6) (L 12)) (N (L 12) (L 9)))) (N (N (N (L 6) (L 12)) (N (L 12) (L 9))) (N (N (L 12) (L 9)) (N (L 9) (L 9))))) (N (N (N (N (L 3) (L 6)) (N (L 6) (L 5))) (N (N (L 6) (L 5)) (N (L 5) (L 5)))) (N (N (N (L 3) (L 3)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 3) (L 3)))))) (N (N (N (N (N (L 1) (L 2)) (N (L 2) (L 4))) (N (N (L 2) (L 4)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 2)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1))))) (N (N (N (N (L 1) (L 2)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 3) (L 3)) (N (L 3) (L 3))))))) (N (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 6) (L 12)) (N (L 12) (L 9)))) (N (N (N (L 3) (L 6)) (N (L 6) (L 5))) (N (N (L 3) (L 3)) (N (L 3) (L 3))))) (N (N (N (N (L 3) (L 6)) (N (L 6) (L 5))) (N (N (L 3) (L 3)) (N (L 3) (L 3)))) (N (N (N (L 3) (L 3)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 6) (L 6)))))) (N (N (N (N (N (L 1) (L 2)) (N (L 2) (L 4))) (N (N (L 1) (L 2)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 2)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 3) (L 3))))) (N (N (N (N (L 1) (L 2)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 3) (L 3)))) (N (N (N (L 1) (L 1)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 6) (L 6))))))))))) (N (N (N (N (N (N (N (N (N (N (L 1) (L 3)) (N (L 3) (L 7))) (N (N (L 3) (L 7)) (N (L 7) (L 6)))) (N (N (N (L 3) (L 7)) (N (L 7) (L 6))) (N (N (L 7) (L 6)) (N (L 6) (L 6))))) (N (N (N (N (L 3) (L 7)) (N (L 7) (L 6))) (N (N (L 7) (L 6)) (N (L 6) (L 6)))) (N (N (N (L 7) (L 6)) (N (L 6) (L 6))) (N (N (L 6) (L 6)) (N (L 6) (L 6)))))) (N (N (N (N (N (L 3) (L 7)) (N (L 7) (L 15))) (N (N (L 7) (L 15)) (N (L 6) (L 6)))) (N (N (N (L 7) (L 15)) (N (L 6) (L 6))) (N (N (L 6) (L 6)) (N (L 2) (L 6))))) (N (N (N (N (L 7) (L 15)) (N (L 6) (L 6))) (N (N (L 6) (L 6)) (N (L 2) (L 6)))) (N (N (N (L 6) (L 6)) (N (L 2) (L 6))) (N (N (L 2) (L 6)) (N (L 2) (L 6))))))) (N (N (N (N (N (N (L 3) (L 7)) (N (L 7) (L 15))) (N (N (L 7) (L 15)) (N (L 15) (L 12)))) (N (N (N (L 7) (L 15)) (N (L 15) (L 12))) (N (N (L 6) (L 6)) (N (L 6) (L 6))))) (N (N (N (N (L 7) (L 15)) (N (L 15) (L 12))) (N (N (L 6) (L 6)) (N (L 6) (L 6)))) (N (N (N (L 6) (L 6)) (N (L 6) (L 6))) (N (N (L 2) (L 2)) (N (L 6) (L 6)))))) (N (N (N (N (N (L 7) (L 15)) (N (L 15) (L 31))) (N (N (L 6) (L 12)) (N (L 6) (L 6)))) (N (N (N (L 6) (L 12)) (N (L 6) (L 6))) (N (N (L 2) (L 2)) (N (L 2) (L 6))))) (N (N (N (N (L 6) (L 12)) (N (L 6) (L 6))) (N (N (L 2) (L 2)) (N (L 2) (L 6)))) (N (N (N (L 2) (L 2)) (N (L 2) (L 6))) (N (N (Z) (L 2)) (N (L 2) (L 6)))))))) (N (N (N (N (N (N (N (L 3) (L 7)) (N (L 7) (L 15))) (N (N (L 7) (L 15)) (N (L 15) (L 12)))) (N (N (N (L 7) (L 15)) (N (L 15) (L 12))) (N (N (L 15) (L 12)) (N (L 12) (L 12))))) (N (N (N (N (L 7) (L 15)) (N (L 15) (L 12))) (N (N (L 15) (L 12)) (N (L 12) (L 12)))) (N (N (N (L 6) (L 6)) (N (L 6) (L 6))) (N (N (L 6) (L 6)) (N (L 6) (L 6)))))) (N (N (N (N (N (L 7) (L 15)) (N (L 15) (L 31))) (N (N (L 15) (L 31)) (N (L 12) (L 12)))) (N (N (N (L 6) (L 12)) (N (L 6) (L 6))) (N (N (L 6) (L 6)) (N (L 2) (L 6))))) (N (N (N (N (L 6) (L 12)) (N (L 6) (L 6))) (N (N (L 6) (L 6)) (N (L 2) (L 6)))) (N (N (N (L 2) (L 2)) (N (Z) (L 2))) (N (N (L 2) (L 6)) (N (L 2) (L 6))))))) (N (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 6) (L 12)) (N (L 12) (L 9)))) (N (N (N (L 3) (L 6)) (N (L 6) (L 5))) (N (N (L 3) (L 3)) (N (L 3) (L 3))))) (N (N (N (N (L 3) (L 6)) (N (L 6) (L 5))) (N (N (L 3) (L 3)) (N (L 3) (L 3)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 3) (L 3)))))) (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 3) (L 6)) (N (L 3) (L 3)))) (N (N (N (L 1) (L 2)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 3))))) (N (N (N (N (L 1) (L 2)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 3)))) (N (N (Z) (N (Z) (L 1))) (N (N (Z) (L 1)) (N (L 1) (L 3))))))))) (N (N (N (N (N (N (N (N (L 3) (L 7)) (N (L 7) (L 15))) (N (N (L 7) (L 15)) (N (L 15) (L 12)))) (N (N (N (L 7) (L 15)) (N (L 15) (L 12))) (N (N (L 15) (L 12)) (N (L 12) (L 12))))) (N (N (N (N (L 7) (L 15)) (N (L 15) (L 12))) (N (N (L 15) (L 12)) (N (L 12) (L 12)))) (N (N (N (L 15) (L 12)) (N (L 12) (L 12))) (N (N (L 12) (L 12)) (N (L 12) (L 12)))))) (N (N (N (N (N (L 7) (L 15)) (N (L 15) (L 31))) (N (N (L 15) (L 31)) (N (L 12) (L 12)))) (N (N (N (L 15) (L 31)) (N (L 12) (L 12))) (N (N (L 12) (L 12)) (N (L 4) (L 12))))) (N (N (N (N (L 6) (L 12)) (N (L 6) (L 6))) (N (N (L 6) (L 6)) (N (L 2) (L 6)))) (N (N (N (L 6) (L 6)) (N (L 2) (L 6))) (N (N (L 2) (L 6)) (N (L 2) (L 6))))))) (N (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 6) (L 12)) (N (L 12) (L 9)))) (N (N (N (L 6) (L 12)) (N (L 12) (L 9))) (N (N (L 5) (L 5)) (N (L 5) (L 5))))) (N (N (N (N (L 3) (L 6)) (N (L 6) (L 5))) (N (N (L 3) (L 3)) (N (L 3) (L 3)))) (N (N (N (L 3) (L 3)) (N (L 3) (L 3))) (N (N (L 1) (L 1)) (N (L 3) (L 3)))))) (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 3) (L 6)) (N (L 3) (L 3)))) (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 1) (L 1)) (N (L 1) (L 3))))) (N (N (N (N (L 1) (L 2)) (N (L 1) (L 1))) (N (Z) (N (Z) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 3))) (N (N (Z) (L 1)) (N (L 1) (L 3)))))))) (N (N (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 6) (L 12)) (N (L 12) (L 9)))) (N (N (N (L 6) (L 12)) (N (L 12) (L 9))) (N (N (L 12) (L 9)) (N (L 9) (L 9))))) (N (N (N (N (L 3) (L 6)) (N (L 6) (L 5))) (N (N (L 6) (L 5)) (N (L 5) (L 5)))) (N (N (N (L 3) (L 3)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 3) (L 3)))))) (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 6) (L 12)) (N (L 5) (L 5)))) (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 1) (L 3))))) (N (N (N (N (L 1) (L 2)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (Z) (L 1)))) (N (N (N (L 1) (L 1)) (N (Z) (L 1))) (N (N (L 1) (L 3)) (N (L 1) (L 3))))))) (N (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 6) (L 12)) (N (L 12) (L 9)))) (N (N (N (L 3) (L 6)) (N (L 6) (L 5))) (N (N (L 3) (L 3)) (N (L 3) (L 3))))) (N (N (N (N (L 1) (L 2)) (N (L 2) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 1)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 3) (L 3)))))) (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 3) (L 6)) (N (L 3) (L 3)))) (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 3) (L 6))))) (N (N (N (N (L 1) (L 2)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 3)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 3))) (N (N (L 1) (L 3)) (N (L 3) (L 6)))))))))) (N (N (N (N (N (N (N (N (N (L 3) (L 7)) (N (L 7) (L 15))) (N (N (L 7) (L 15)) (N (L 15) (L 12)))) (N (N (N (L 7) (L 15)) (N (L 15) (L 12))) (N (N (L 15) (L 12)) (N (L 12) (L 12))))) (N (N (N (N (L 7) (L 15)) (N (L 15) (L 12))) (N (N (L 15) (L 12)) (N (L 12) (L 12)))) (N (N (N (L 15) (L 12)) (N (L 12) (L 12))) (N (N (L 12) (L 12)) (N (L 12) (L 12)))))) (N (N (N (N (N (L 7) (L 15)) (N (L 15) (L 31))) (N (N (L 15) (L 31)) (N (L 12) (L 12)))) (N (N (N (L 15) (L 31)) (N (L 12) (L 12))) (N (N (L 12) (L 12)) (N (L 4) (L 12))))) (N (N (N (N (L 15) (L 31)) (N (L 12) (L 12))) (N (N (L 12) (L 12)) (N (L 4) (L 12)))) (N (N (N (L 12) (L 12)) (N (L 4) (L 12))) (N (N (L 4) (L 12)) (N (L 4) (L 12))))))) (N (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 6) (L 12)) (N (L 12) (L 9)))) (N (N (N (L 6) (L 12)) (N (L 12) (L 9))) (N (N (L 5) (L 5)) (N (L 5) (L 5))))) (N (N (N (N (L 6) (L 12)) (N (L 12) (L 9))) (N (N (L 5) (L 5)) (N (L 5) (L 5)))) (N (N (N (L 5) (L 5)) (N (L 5) (L 5))) (N (N (L 1) (L 1)) (N (L 5) (L 5)))))) (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 3) (L 6)) (N (L 3) (L 3)))) (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 1) (L 1)) (N (L 1) (L 3))))) (N (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 1) (L 1)) (N (L 1) (L 3)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 3))) (N (N (Z) (L 1)) (N (L 1) (L 3)))))))) (N (N (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 6) (L 12)) (N (L 12) (L 9)))) (N (N (N (L 6) (L 12)) (N (L 12) (L 9))) (N (N (L 12) (L 9)) (N (L 9) (L 9))))) (N (N (N (N (L 6) (L 12)) (N (L 12) (L 9))) (N (N (L 12) (L 9)) (N (L 9) (L 9)))) (N (N (N (L 5) (L 5)) (N (L 5) (L 5))) (N (N (L 5) (L 5)) (N (L 5) (L 5)))))) (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 6) (L 12)) (N (L 5) (L 5)))) (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 1) (L 3))))) (N (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 1) (L 3)))) (N (N (N (L 1) (L 1)) (N (Z) (L 1))) (N (N (L 1) (L 3)) (N (L 1) (L 3))))))) (N (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 6) (L 12)) (N (L 12) (L 9)))) (N (N (N (L 3) (L 6)) (N (L 6) (L 5))) (N (N (L 3) (L 3)) (N (L 3) (L 3))))) (N (N (N (N (L 3) (L 6)) (N (L 6) (L 5))) (N (N (L 3) (L 3)) (N (L 3) (L 3)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 3) (L 3)))))) (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 3) (L 6)) (N (L 3) (L 3)))) (N (N (N (L 1) (L 2)) (N (L 1) (L 1))) (N (N (L 1) (L 1)) (N (L 1) (L 3))))) (N (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 3) (L 6)))) (N (N (N (L 1) (L 1)) (N (L 1) (L 3))) (N (N (L 1) (L 3)) (N (L 3) (L 6))))))))) (N (N (N (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 6) (L 12)) (N (L 12) (L 9)))) (N (N (N (L 6) (L 12)) (N (L 12) (L 9))) (N (N (L 12) (L 9)) (N (L 9) (L 9))))) (N (N (N (N (L 6) (L 12)) (N (L 12) (L 9))) (N (N (L 12) (L 9)) (N (L 9) (L 9)))) (N (N (N (L 12) (L 9)) (N (L 9) (L 9))) (N (N (L 9) (L 9)) (N (L 9) (L 9)))))) (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 6) (L 12)) (N (L 5) (L 5)))) (N (N (N (L 6) (L 12)) (N (L 5) (L 5))) (N (N (L 5) (L 5)) (N (L 1) (L 5))))) (N (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 1) (L 3)))) (N (N (N (L 3) (L 3)) (N (L 1) (L 3))) (N (N (L 1) (L 3)) (N (L 1) (L 3))))))) (N (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 6) (L 12)) (N (L 12) (L 9)))) (N (N (N (L 6) (L 12)) (N (L 12) (L 9))) (N (N (L 5) (L 5)) (N (L 5) (L 5))))) (N (N (N (N (L 3) (L 6)) (N (L 6) (L 5))) (N (N (L 3) (L 3)) (N (L 3) (L 3)))) (N (N (N (L 3) (L 3)) (N (L 3) (L 3))) (N (N (L 1) (L 1)) (N (L 3) (L 3)))))) (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 3) (L 6)) (N (L 3) (L 3)))) (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 1) (L 1)) (N (L 1) (L 3))))) (N (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 1) (L 1)) (N (L 1) (L 3)))) (N (N (N (L 3) (L 3)) (N (L 3) (L 6))) (N (N (L 1) (L 3)) (N (L 3) (L 6)))))))) (N (N (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 6) (L 12)) (N (L 12) (L 9)))) (N (N (N (L 6) (L 12)) (N (L 12) (L 9))) (N (N (L 12) (L 9)) (N (L 9) (L 9))))) (N (N (N (N (L 3) (L 6)) (N (L 6) (L 5))) (N (N (L 6) (L 5)) (N (L 5) (L 5)))) (N (N (N (L 3) (L 3)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 3) (L 3)))))) (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 6) (L 12)) (N (L 5) (L 5)))) (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 1) (L 3))))) (N (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 1) (L 3)))) (N (N (N (L 3) (L 3)) (N (L 1) (L 3))) (N (N (L 3) (L 6)) (N (L 3) (L 6))))))) (N (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 6) (L 12)) (N (L 12) (L 9)))) (N (N (N (L 3) (L 6)) (N (L 6) (L 5))) (N (N (L 3) (L 3)) (N (L 3) (L 3))))) (N (N (N (N (L 3) (L 6)) (N (L 6) (L 5))) (N (N (L 3) (L 3)) (N (L 3) (L 3)))) (N (N (N (L 3) (L 3)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 6) (L 6)))))) (N (N (N (N (N (L 3) (L 6)) (N (L 6) (L 12))) (N (N (L 3) (L 6)) (N (L 3) (L 3)))) (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 3) (L 6))))) (N (N (N (N (L 3) (L 6)) (N (L 3) (L 3))) (N (N (L 3) (L 3)) (N (L 3) (L 6)))) (N (N (N (L 3) (L 3)) (N (L 3) (L 6))) (N (N (L 3) (L 6)) (N (L 6) (L 10)))))))))))

def tabT2 : BTree := N (N (N (N (N (N (N (N (N (N (Z) (N (Z) (L 2))) (N (N (Z) (L 2)) (N (L 2) (L 9)))) (N (N (N (Z) (L 2)) (N (L 2) (L 9))) (N (N (L 2) (L 9)) (N (L 9) (L 21))))) (N (N (N (N (Z) (L 2)) (N (L 2) (L 9))) (N (N (L 2) (L 9)) (N (L 9) (L 21)))) (N (N (N (L 2) (L 9)) (N (L 9) (L 21))) (N (N (L 9) (L 21)) (N (L 21) (L 45)))))) (N (N (N (N (N (Z) (L 2)) (N (L 2) (L 12))) (N (N (L 2) (L 12)) (N (L 9) (L 23)))) (N (N (N (L 2) (L 12)) (N (L 9) (L 23))) (N (N (L 9) (L 23)) (N (L 15) (L 45))))) (N (N (N (N (L 2) (L 12)) (N (L 9) (L 23))) (N (N (L 9) (L 23)) (N (L 15) (L 45)))) (N (N (N (L 9) (L 23)) (N (L 15) (L 45))) (N (N (L 15) (L 45)) (N (L 31) (L 85))))))) (N (N (N (N (N (N (Z) (L 2)) (N (L 2) (L 12))) (N (N (L 2) (L 12)) (N (L 12) (L 33)))) (N (N (N (L 2) (L 12)) (N (L 12) (L 33))) (N (N (L 9) (L 23)) (N (L 23) (L 47))))) (N (N (N (N (L 2) (L 12)) (N (L 12) (L 33))) (N (N (L 9) (L 23)) (N (L 23) (L 47)))) (N (N (N (L 9) (L 23)) (N (L 23) (L 47))) (N (N (L 15) (L 31)) (N (L 45) (L 91)))))) (N (N (N (N (N (L 2) (L 12)) (N (L 12) (L 50))) (N (N (L 9) (L 33)) (N (L 23) (L 50)))) (N (N (N (L 9) (L 33)) (N (L 23) (L 50))) (N (N (L 15) (L 32)) (N (L 27) (L 90))))) (N (N (N (N (L 9) (L 33)) (N (L 23) (L 50))) (N (N (L 15) (L 32)) (N (L 27) (L 90)))) (N (N (N (L 15) (L 32)) (N (L 27) (L 90))) (N (N (L 17) (L 61)) (N (L 51) (L 157)))))))) (N (N (N (N (N (N (N (Z) (L 2)) (N (L 2) (L 12))) (N (N (L 2) (L 12)) (N (L 12) (L 33)))) (N (N (N (L 2) (L 12)) (N (L 12) (L 33))) (N (N (L 12) (L 33)) (N (L 33) (L 69))))) (N (N (N (N (L 2) (L 12)) (N (L 12) (L 33))) (N (N (L 12) (L 33)) (N (L 33) (L 69)))) (N (N (N (L 9) (L 23)) (N (L 23) (L 47))) (N (N (L 23) (L 47)) (N (L 47) (L 95)))))) (N (N (N (N (N (L 2) (L 12)) (N (L 12) (L 50))) (N (N (L 12) (L 50)) (N (L 33) (L 75)))) (N (N (N (L 9) (L 33)) (N (L 23) (L 50))) (N (N (L 23) (L 50)) (N (L 32) (L 94))))) (N (N (N (N (L 9) (L 33)) (N (L 23) (L 50))) (N (N (L 23) (L 50)) (N (L 32) (L 94)))) (N (N (N (L 15) (L 32)) (N (L 20) (L 61))) (N (N (L 27) (L 90)) (N (L 60) (L 169))))))) (N (N (N (N (N (N (L 2) (L 12)) (N (L 12) (L 50))) (N (N (L 12) (L 50)) (N (L 50) (L 111)))) (N (N (N (L 9) (L 33)) (N (L 33) (L 67))) (N (N (L 23) (L 50)) (N (L 50) (L 97))))) (N (N (N (N (L 9) (L 33)) (N (L 33) (L 67))) (N (N (L 23) (L 50)) (N (L 50) (L 97)))) (N (N (N (L 15) (L 32)) (N (L 32) (L 62))) (N (N (L 27) (L 54)) (N (L 90) (L 176)))))) (N (N (N (N (N (L 9) (L 33)) (N (L 33) (L 111))) (N (N (L 23) (L 75)) (N (L 50) (L 102)))) (N (N (N (L 15) (L 47)) (N (L 32) (L 65))) (N (N (L 27) (L 56)) (N (L 53) (L 175))))) (N (N (N (N (L 15) (L 47)) (N (L 32) (L 65))) (N (N (L 27) (L 56)) (N (L 53) (L 175)))) (N (N (N (L 17) (L 34)) (N (L 31) (L 118))) (N (N (L 21) (L 100)) (N (L 93) (L 288))))))))) (N (N (N (N (N (N (N (N (Z) (L 2)) (N (L 2) (L 12))) (N (N (L 2) (L 12)) (N (L 12) (L 33)))) (N (N (N (L 2) (L 12)) (N (L 12) (L 33))) (N (N (L 12) (L 33)) (N (L 33) (L 69))))) (N (N (N (N (L 2) (L 12)) (N (L 12) (L 33))) (N (N (L 12) (L 33)) (N (L 33) (L 69)))) (N (N (N (L 12) (L 33)) (N (L 33) (L 69))) (N (N (L 33) (L 69)) (N (L 69) (L 141)))))) (N (N (N (N (N (L 2) (L 12)) (N (L 12) (L 50))) (N (N (L 12) (L 50)) (N (L 33) (L 75)))) (N (N (N (L 12) (L 50)) (N (L 33) (L 75))) (N (N (L 33) (L 75)) (N (L 47) (L 141))))) (N (N (N (N (L 9) (L 33)) (N (L 23) (L 50))) (N (N (L 23) (L 50)) (N (L 32) (L 94)))) (N (N (N (L 23) (L 50)) (N (L 32) (L 94))) (N (N (L 32) (L 94)) (N (L 64) (L 174))))))) (N (N (N (N (N (N (L 2) (L 12)) (N (L 12) (L 50))) (N (N (L 12) (L 50)) (N (L 50) (L 111)))) (N (N (N (L 12) (L 50)) (N (L 50) (L 111))) (N (N (L 33) (L 75)) (N (L 75) (L 147))))) (N (N (N (N (L 9) (L 33)) (N (L 33) (L 67))) (N (N (L 23) (L 50)) (N (L 50) (L 97)))) (N (N (N (L 23) (L 50)) (N (L 50) (L 97))) (N (N (L 32) (L 64)) (N (L 94) (L 185)))))) (N (N (N (N (N (L 9) (L 33)) (N (L 33) (L 111))) (N (N (L 23) (L 75)) (N (L 50) (L 102)))) (N (N (N (L 23) (L 75)) (N (L 50) (L 102))) (N (N (L 32) (L 66)) (N (L 56) (L 182))))) (N (N (N (N (L 15) (L 47)) (N (L 32) (L 65))) (N (N (L 20) (L 40)) (N (L 31) (L 118)))) (N (N (N (L 27) (L 56)) (N (L 53) (L 175))) (N (N (L 31) (L 118)) (N (L 103) (L 310)))))))) (N (N (N (N (N (N (N (L 2) (L 12)) (N (L 12) (L 50))) (N (N (L 12) (L 50)) (N (L 50) (L 111)))) (N (N (N (L 12) (L 50)) (N (L 50) (L 111))) (N (N (L 50) (L 111)) (N (L 111) (L 219))))) (N (N (N (N (L 9) (L 33)) (N (L 33) (L 67))) (N (N (L 33) (L 67)) (N (L 67) (L 130)))) (N (N (N (L 23) (L 50)) (N (L 50) (L 97))) (N (N (L 50) (L 97)) (N (L 97) (L 191)))))) (N (N (N (N (N (L 9) (L 33)) (N (L 33) (L 111))) (N (N (L 33) (L 111)) (N (L 67) (L 140)))) (N (N (N (L 23) (L 75)) (N (L 50) (L 102))) (N (N (L 50) (L 102)) (N (L 65) (L 188))))) (N (N (N (N (L 15) (L 47)) (N (L 32) (L 65))) (N (N (L 32) (L 65)) (N (L 38) (L 120)))) (N (N (N (L 27) (L 56)) (N (L 31) (L 106))) (N (N (L 53) (L 175)) (N (L 116) (L 324))))))) (N (N (N (N (N (N (L 9) (L 33)) (N (L 33) (L 111))) (N (N (L 33) (L 111)) (N (L 111) (L 207)))) (N (N (N (L 23) (L 75)) (N (L 75) (L 140))) (N (N (L 50) (L 102)) (N (L 102) (L 193))))) (N (N (N (N (L 15) (L 47)) (N (L 47) (L 82))) (N (N (L 32) (L 65)) (N (L 65) (L 121)))) (N (N (N (L 27) (L 56)) (N (L 56) (L 105))) (N (N (L 53) (L 103)) (N (L 175) (L 335)))))) (N (N (N (N (N (L 15) (L 47)) (N (L 47) (L 145))) (N (N (L 32) (L 98)) (N (L 65) (L 125)))) (N (N (N (L 27) (L 83)) (N (L 56) (L 108))) (N (N (L 53) (L 104)) (N (L 134) (L 333))))) (N (N (N (N (L 17) (L 51)) (N (L 34) (L 65))) (N (N (L 31) (L 61)) (N (L 84) (L 223)))) (N (N (N (L 21) (L 42)) (N (L 71) (L 189))) (N (N (L 65) (L 179)) (N (L 226) (L 537)))))))))) (N (N (N (N (N (N (N (N (N (Z) (L 2)) (N (L 2) (L 12))) (N (N (L 2) (L 12)) (N (L 12) (L 33)))) (N (N (N (L 2) (L 12)) (N (L 12) (L 33))) (N (N (L 12) (L 33)) (N (L 33) (L 69))))) (N (N (N (N (L 2) (L 12)) (N (L 12) (L 33))) (N (N (L 12) (L 33)) (N (L 33) (L 69)))) (N (N (N (L 12) (L 33)) (N (L 33) (L 69))) (N (N (L 33) (L 69)) (N (L 69) (L 141)))))) (N (N (N (N (N (L 2) (L 12)) (N (L 12) (L 50))) (N (N (L 12) (L 50)) (N (L 33) (L 75)))) (N (N (N (L 12) (L 50)) (N (L 33) (L 75))) (N (N (L 33) (L 75)) (N (L 47) (L 141))))) (N (N (N (N (L 12) (L 50)) (N (L 33) (L 75))) (N (N (L 33) (L 75)) (N (L 47) (L 141)))) (N (N (N (L 33) (L 75)) (N (L 47) (L 141))) (N (N (L 47) (L 141)) (N (L 95) (L 261))))))) (N (N (N (N (N (N (L 2) (L 12)) (N (L 12) (L 50))) (N (N (L 12) (L 50)) (N (L 50) (L 111)))) (N (N (N (L 12) (L 50)) (N (L 50) (L 111))) (N (N (L 33) (L 75)) (N (L 75) (L 147))))) (N (N (N (N (L 12) (L 50)) (N (L 50) (L 111))) (N (N (L 33) (L 75)) (N (L 75) (L 147)))) (N (N (N (L 33) (L 75)) (N (L 75) (L 147))) (N (N (L 47) (L 95)) (N (L 141) (L 279)))))) (N (N (N (N (N (L 9) (L 33)) (N (L 33) (L 111))) (N (N (L 23) (L 75)) (N (L 50) (L 102)))) (N (N (N (L 23) (L 75)) (N (L 50) (L 102))) (N (N (L 32) (L 66)) (N (L 56) (L 182))))) (N (N (N (N (L 23) (L 75)) (N (L 50) (L 102))) (N (N (L 32) (L 66)) (N (L 56) (L 182)))) (N (N (N (L 32) (L 66)) (N (L 56) (L 182))) (N (N (L 34) (L 124)) (N (L 104) (L 316)))))))) (N (N (N (N (N (N (N (L 2) (L 12)) (N (L 12) (L 50))) (N (N (L 12) (L 50)) (N (L 50) (L 111)))) (N (N (N (L 12) (L 50)) (N (L 50) (L 111))) (N (N (L 50) (L 111)) (N (L 111) (L 219))))) (N (N (N (N (L 12) (L 50)) (N (L 50) (L 111))) (N (N (L 50) (L 111)) (N (L 111) (L 219)))) (N (N (N (L 33) (L 75)) (N (L 75) (L 147))) (N (N (L 75) (L 147)) (N (L 147) (L 291)))))) (N (N (N (N (N (L 9) (L 33)) (N (L 33) (L 111))) (N (N (L 33) (L 111)) (N (L 67) (L 140)))) (N (N (N (L 23) (L 75)) (N (L 50) (L 102))) (N (N (L 50) (L 102)) (N (L 65) (L 188))))) (N (N (N (N (L 23) (L 75)) (N (L 50) (L 102))) (N (N (L 50) (L 102)) (N (L 65) (L 188)))) (N (N (N (L 32) (L 66)) (N (L 40) (L 124))) (N (N (L 56) (L 182)) (N (L 121) (L 338))))))) (N (N (N (N (N (N (L 9) (L 33)) (N (L 33) (L 111))) (N (N (L 33) (L 111)) (N (L 111) (L 207)))) (N (N (N (L 23) (L 75)) (N (L 75) (L 140))) (N (N (L 50) (L 102)) (N (L 102) (L 193))))) (N (N (N (N (L 23) (L 75)) (N (L 75) (L 140))) (N (N (L 50) (L 102)) (N (L 102) (L 193)))) (N (N (N (L 32) (L 66)) (N (L 66) (L 126))) (N (N (L 56) (L 110)) (N (L 182) (L 351)))))) (N (N (N (N (N (L 15) (L 47)) (N (L 47) (L 145))) (N (N (L 32) (L 98)) (N (L 65) (L 125)))) (N (N (N (L 20) (L 60)) (N (L 40) (L 78))) (N (N (L 31) (L 62)) (N (L 78) (L 223))))) (N (N (N (N (L 27) (L 83)) (N (L 56) (L 108))) (N (N (L 53) (L 104)) (N (L 134) (L 333)))) (N (N (N (L 31) (L 62)) (N (L 85) (L 226))) (N (N (L 71) (L 200)) (N (L 242) (L 581))))))))) (N (N (N (N (N (N (N (N (L 2) (L 12)) (N (L 12) (L 50))) (N (N (L 12) (L 50)) (N (L 50) (L 111)))) (N (N (N (L 12) (L 50)) (N (L 50) (L 111))) (N (N (L 50) (L 111)) (N (L 111) (L 219))))) (N (N (N (N (L 12) (L 50)) (N (L 50) (L 111))) (N (N (L 50) (L 111)) (N (L 111) (L 219)))) (N (N (N (L 50) (L 111)) (N (L 111) (L 219))) (N (N (L 111) (L 219)) (N (L 219) (L 435)))))) (N (N (N (N (N (L 9) (L 33)) (N (L 33) (L 111))) (N (N (L 33) (L 111)) (N (L 67) (L 140)))) (N (N (N (L 33) (L 111)) (N (L 67) (L 140))) (N (N (L 67) (L 140)) (N (L 82) (L 254))))) (N (N (N (N (L 23) (L 75)) (N (L 50) (L 102))) (N (N (L 50) (L 102)) (N (L 65) (L 188)))) (N (N (N (L 50) (L 102)) (N (L 65) (L 188))) (N (N (L 65) (L 188)) (N (L 127) (L 344))))))) (N (N (N (N (N (N (L 9) (L 33)) (N (L 33) (L 111))) (N (N (L 33) (L 111)) (N (L 111) (L 207)))) (N (N (N (L 33) (L 111)) (N (L 111) (L 207))) (N (N (L 67) (L 140)) (N (L 140) (L 264))))) (N (N (N (N (L 23) (L 75)) (N (L 75) (L 140))) (N (N (L 50) (L 102)) (N (L 102) (L 193)))) (N (N (N (L 50) (L 102)) (N (L 102) (L 193))) (N (N (L 65) (L 128)) (N (L 188) (L 365)))))) (N (N (N (N (N (L 15) (L 47)) (N (L 47) (L 145))) (N (N (L 32) (L 98)) (N (L 65) (L 125)))) (N (N (N (L 32) (L 98)) (N (L 65) (L 125))) (N (N (L 38) (L 76)) (N (L 78) (L 227))))) (N (N (N (N (L 27) (L 83)) (N (L 56) (L 108))) (N (N (L 31) (L 62)) (N (L 72) (L 203)))) (N (N (N (L 53) (L 104)) (N (L 134) (L 333))) (N (N (L 84) (L 226)) (N (L 253) (L 608)))))))) (N (N (N (N (N (N (N (L 9) (L 33)) (N (L 33) (L 111))) (N (N (L 33) (L 111)) (N (L 111) (L 207)))) (N (N (N (L 33) (L 111)) (N (L 111) (L 207))) (N (N (L 111) (L 207)) (N (L 207) (L 387))))) (N (N (N (N (L 23) (L 75)) (N (L 75) (L 140))) (N (N (L 75) (L 140)) (N (L 140) (L 263)))) (N (N (N (L 50) (L 102)) (N (L 102) (L 193))) (N (N (L 102) (L 193)) (N (L 193) (L 375)))))) (N (N (N (N (N (L 15) (L 47)) (N (L 47) (L 145))) (N (N (L 47) (L 145)) (N (L 82) (L 159)))) (N (N (N (L 32) (L 98)) (N (L 65) (L 125))) (N (N (L 65) (L 125)) (N (L 86) (L 229))))) (N (N (N (N (L 27) (L 83)) (N (L 56) (L 108))) (N (N (L 56) (L 108)) (N (L 78) (L 201)))) (N (N (N (L 53) (L 104)) (N (L 78) (L 200))) (N (N (L 134) (L 333)) (N (L 271) (L 630))))))) (N (N (N (N (N (N (L 21) (L 69)) (N (L 69) (L 219))) (N (N (L 69) (L 219)) (N (L 219) (L 387)))) (N (N (N (L 47) (L 147)) (N (L 147) (L 264))) (N (N (L 97) (L 193)) (N (L 193) (L 361))))) (N (N (N (N (L 45) (L 141)) (N (L 141) (L 254))) (N (N (L 94) (L 188)) (N (L 188) (L 353)))) (N (N (N (L 90) (L 182)) (N (L 182) (L 345))) (N (N (L 175) (L 339)) (N (L 502) (L 965)))))) (N (N (N (N (N (L 31) (L 95)) (N (L 95) (L 289))) (N (N (L 64) (L 194)) (N (L 127) (L 243)))) (N (N (N (L 60) (L 182)) (N (L 121) (L 233))) (N (N (L 116) (L 227)) (N (L 271) (L 683))))) (N (N (N (N (L 51) (L 155)) (N (L 104) (L 200))) (N (N (L 103) (L 202)) (N (L 253) (L 631)))) (N (N (N (L 93) (L 184)) (N (L 242) (L 604))) (N (N (L 226) (L 582)) (N (L 679) (L 1557))))))))))) (N (N (N (N (N (N (N (N (N (N (Z) (L 2)) (N (L 2) (L 12))) (N (N (L 2) (L 12)) (N (L 12) (L 33)))) (N (N (N (L 2) (L 12)) (N (L 12) (L 33))) (N (N (L 12) (L 33)) (N (L 33) (L 69))))) (N (N (N (N (L 2) (L 12)) (N (L 12) (L 33))) (N (N (L 12) (L 33)) (N (L 33) (L 69)))) (N (N (N (L 12) (L 33)) (N (L 33) (L 69))) (N (N (L 33) (L 69)) (N (L 69) (L 141)))))) (N (N (N (N (N (L 2) (L 12)) (N (L 12) (L 50))) (N (N (L 12) (L 50)) (N (L 33) (L 75)))) (N (N (N (L 12) (L 50)) (N (L 33) (L 75))) (N (N (L 33) (L 75)) (N (L 47) (L 141))))) (N (N (N (N (L 12) (L 50)) (N (L 33) (L 75))) (N (N (L 33) (L 75)) (N (L 47) (L 141)))) (N (N (N (L 33) (L 75)) (N (L 47) (L 141))) (N (N (L 47) (L 141)) (N (L 95) (L 261))))))) (N (N (N (N (N (N (L 2) (L 12)) (N (L 12) (L 50))) (N (N (L 12) (L 50)) (N (L 50) (L 111)))) (N (N (N (L 12) (L 50)) (N (L 50) (L 111))) (N (N (L 33) (L 75)) (N (L 75) (L 147))))) (N (N (N (N (L 12) (L 50)) (N (L 50) (L 111))) (N (N (L 33) (L 75)) (N (L 75) (L 147)))) (N (N (N (L 33) (L 75)) (N (L 75) (L 147))) (N (N (L 47) (L 95)) (N (L 141) (L 279)))))) (N (N (N (N (N (L 12) (L 50)) (N (L 50) (L 180))) (N (N (L 33) (L 111)) (N (L 75) (L 156)))) (N (N (N (L 33) (L 111)) (N (L 75) (L 156))) (N (N (L 47) (L 98)) (N (L 83) (L 276))))) (N (N (N (N (L 33) (L 111)) (N (L 75) (L 156))) (N (N (L 47) (L 98)) (N (L 83) (L 276)))) (N (N (N (L 47) (L 98)) (N (L 83) (L 276))) (N (N (L 51) (L 185)) (N (L 155) (L 477)))))))) (N (N (N (N (N (N (N (L 2) (L 12)) (N (L 12) (L 50))) (N (N (L 12) (L 50)) (N (L 50) (L 111)))) (N (N (N (L 12) (L 50)) (N (L 50) (L 111))) (N (N (L 50) (L 111)) (N (L 111) (L 219))))) (N (N (N (N (L 12) (L 50)) (N (L 50) (L 111))) (N (N (L 50) (L 111)) (N (L 111) (L 219)))) (N (N (N (L 33) (L 75)) (N (L 75) (L 147))) (N (N (L 75) (L 147)) (N (L 147) (L 291)))))) (N (N (N (N (N (L 12) (L 50)) (N (L 50) (L 180))) (N (N (L 50) (L 180)) (N (L 111) (L 237)))) (N (N (N (L 33) (L 111)) (N (L 75) (L 156))) (N (N (L 75) (L 156)) (N (L 98) (L 288))))) (N (N (N (N (L 33) (L 111)) (N (L 75) (L 156))) (N (N (L 75) (L 156)) (N (L 98) (L 288)))) (N (N (N (L 47) (L 98)) (N (L 60) (L 185))) (N (N (L 83) (L 276)) (N (L 182) (L 513))))))) (N (N (N (N (N (N (L 9) (L 33)) (N (L 33) (L 111))) (N (N (L 33) (L 111)) (N (L 111) (L 207)))) (N (N (N (L 23) (L 75)) (N (L 75) (L 140))) (N (N (L 50) (L 102)) (N (L 102) (L 193))))) (N (N (N (N (L 23) (L 75)) (N (L 75) (L 140))) (N (N (L 50) (L 102)) (N (L 102) (L 193)))) (N (N (N (L 32) (L 66)) (N (L 66) (L 126))) (N (N (L 56) (L 110)) (N (L 182) (L 351)))))) (N (N (N (N (N (L 23) (L 75)) (N (L 75) (L 237))) (N (N (L 50) (L 156)) (N (L 102) (L 203)))) (N (N (N (L 32) (L 98)) (N (L 66) (L 132))) (N (N (L 56) (L 114)) (N (L 104) (L 349))))) (N (N (N (N (L 32) (L 98)) (N (L 66) (L 132))) (N (N (L 56) (L 114)) (N (L 104) (L 349)))) (N (N (N (L 34) (L 68)) (N (L 62) (L 238))) (N (N (L 42) (L 202)) (N (L 184) (L 575))))))))) (N (N (N (N (N (N (N (N (L 2) (L 12)) (N (L 12) (L 50))) (N (N (L 12) (L 50)) (N (L 50) (L 111)))) (N (N (N (L 12) (L 50)) (N (L 50) (L 111))) (N (N (L 50) (L 111)) (N (L 111) (L 219))))) (N (N (N (N (L 12) (L 50)) (N (L 50) (L 111))) (N (N (L 50) (L 111)) (N (L 111) (L 219)))) (N (N (N (L 50) (L 111)) (N (L 111) (L 219))) (N (N (L 111) (L 219)) (N (L 219) (L 435)))))) (N (N (N (N (N (L 12) (L 50)) (N (L 50) (L 180))) (N (N (L 50) (L 180)) (N (L 111) (L 237)))) (N (N (N (L 50) (L 180)) (N (L 111) (L 237))) (N (N (L 111) (L 237)) (N (L 145) (L 435))))) (N (N (N (N (L 33) (L 111)) (N (L 75) (L 156))) (N (N (L 75) (L 156)) (N (L 98) (L 288)))) (N (N (N (L 75) (L 156)) (N (L 98) (L 288))) (N (N (L 98) (L 288)) (N (L 194) (L 528))))))) (N (N (N (N (N (N (L 9) (L 33)) (N (L 33) (L 111))) (N (N (L 33) (L 111)) (N (L 111) (L 207)))) (N (N (N (L 33) (L 111)) (N (L 111) (L 207))) (N (N (L 67) (L 140)) (N (L 140) (L 264))))) (N (N (N (N (L 23) (L 75)) (N (L 75) (L 140))) (N (N (L 50) (L 102)) (N (L 102) (L 193)))) (N (N (N (L 50) (L 102)) (N (L 102) (L 193))) (N (N (L 65) (L 128)) (N (L 188) (L 365)))))) (N (N (N (N (N (L 23) (L 75)) (N (L 75) (L 237))) (N (N (L 50) (L 156)) (N (L 102) (L 203)))) (N (N (N (L 50) (L 156)) (N (L 102) (L 203))) (N (N (L 65) (L 132)) (N (L 108) (L 359))))) (N (N (N (N (L 32) (L 98)) (N (L 66) (L 132))) (N (N (L 40) (L 80)) (N (L 62) (L 238)))) (N (N (N (L 56) (L 114)) (N (L 104) (L 349))) (N (N (L 61) (L 236)) (N (L 202) (L 615)))))))) (N (N (N (N (N (N (N (L 9) (L 33)) (N (L 33) (L 111))) (N (N (L 33) (L 111)) (N (L 111) (L 207)))) (N (N (N (L 33) (L 111)) (N (L 111) (L 207))) (N (N (L 111) (L 207)) (N (L 207) (L 387))))) (N (N (N (N (L 23) (L 75)) (N (L 75) (L 140))) (N (N (L 75) (L 140)) (N (L 140) (L 263)))) (N (N (N (L 50) (L 102)) (N (L 102) (L 193))) (N (N (L 102) (L 193)) (N (L 193) (L 375)))))) (N (N (N (N (N (L 23) (L 75)) (N (L 75) (L 237))) (N (N (L 75) (L 237)) (N (L 140) (L 283)))) (N (N (N (L 50) (L 156)) (N (L 102) (L 203))) (N (N (L 102) (L 203)) (N (L 125) (L 369))))) (N (N (N (N (L 32) (L 98)) (N (L 66) (L 132))) (N (N (L 66) (L 132)) (N (L 76) (L 242)))) (N (N (N (L 56) (L 114)) (N (L 62) (L 214))) (N (N (L 104) (L 349)) (N (L 227) (L 641))))))) (N (N (N (N (N (N (L 21) (L 69)) (N (L 69) (L 219))) (N (N (L 69) (L 219)) (N (L 219) (L 387)))) (N (N (N (L 47) (L 147)) (N (L 147) (L 264))) (N (N (L 97) (L 193)) (N (L 193) (L 361))))) (N (N (N (N (L 31) (L 95)) (N (L 95) (L 162))) (N (N (L 64) (L 128)) (N (L 128) (L 237)))) (N (N (N (L 54) (L 110)) (N (L 110) (L 205))) (N (N (L 103) (L 199)) (N (L 339) (L 645)))))) (N (N (N (N (N (L 45) (L 141)) (N (L 141) (L 435))) (N (N (L 94) (L 288)) (N (L 188) (L 369)))) (N (N (N (L 90) (L 276)) (N (L 182) (L 359))) (N (N (L 175) (L 349)) (N (L 333) (L 954))))) (N (N (N (N (L 61) (L 185)) (N (L 124) (L 244))) (N (N (L 118) (L 236)) (N (L 226) (L 697)))) (N (N (N (L 100) (L 202)) (N (L 200) (L 639))) (N (N (L 179) (L 609)) (N (L 582) (L 1583)))))))))) (N (N (N (N (N (N (N (N (N (L 2) (L 12)) (N (L 12) (L 50))) (N (N (L 12) (L 50)) (N (L 50) (L 111)))) (N (N (N (L 12) (L 50)) (N (L 50) (L 111))) (N (N (L 50) (L 111)) (N (L 111) (L 219))))) (N (N (N (N (L 12) (L 50)) (N (L 50) (L 111))) (N (N (L 50) (L 111)) (N (L 111) (L 219)))) (N (N (N (L 50) (L 111)) (N (L 111) (L 219))) (N (N (L 111) (L 219)) (N (L 219) (L 435)))))) (N (N (N (N (N (L 12) (L 50)) (N (L 50) (L 180))) (N (N (L 50) (L 180)) (N (L 111) (L 237)))) (N (N (N (L 50) (L 180)) (N (L 111) (L 237))) (N (N (L 111) (L 237)) (N (L 145) (L 435))))) (N (N (N (N (L 50) (L 180)) (N (L 111) (L 237))) (N (N (L 111) (L 237)) (N (L 145) (L 435)))) (N (N (N (L 111) (L 237)) (N (L 145) (L 435))) (N (N (L 145) (L 435)) (N (L 289) (L 795))))))) (N (N (N (N (N (N (L 9) (L 33)) (N (L 33) (L 111))) (N (N (L 33) (L 111)) (N (L 111) (L 207)))) (N (N (N (L 33) (L 111)) (N (L 111) (L 207))) (N (N (L 67) (L 140)) (N (L 140) (L 264))))) (N (N (N (N (L 33) (L 111)) (N (L 111) (L 207))) (N (N (L 67) (L 140)) (N (L 140) (L 264)))) (N (N (N (L 67) (L 140)) (N (L 140) (L 264))) (N (N (L 82) (L 162)) (N (L 254) (L 492)))))) (N (N (N (N (N (L 23) (L 75)) (N (L 75) (L 237))) (N (N (L 50) (L 156)) (N (L 102) (L 203)))) (N (N (N (L 50) (L 156)) (N (L 102) (L 203))) (N (N (L 65) (L 132)) (N (L 108) (L 359))))) (N (N (N (N (L 50) (L 156)) (N (L 102) (L 203))) (N (N (L 65) (L 132)) (N (L 108) (L 359)))) (N (N (N (L 65) (L 132)) (N (L 108) (L 359))) (N (N (L 65) (L 244)) (N (L 200) (L 619)))))))) (N (N (N (N (N (N (N (L 9) (L 33)) (N (L 33) (L 111))) (N (N (L 33) (L 111)) (N (L 111) (L 207)))) (N (N (N (L 33) (L 111)) (N (L 111) (L 207))) (N (N (L 111) (L 207)) (N (L 207) (L 387))))) (N (N (N (N (L 33) (L 111)) (N (L 111) (L 207))) (N (N (L 111) (L 207)) (N (L 207) (L 387)))) (N (N (N (L 67) (L 140)) (N (L 140) (L 264))) (N (N (L 140) (L 264)) (N (L 264) (L 512)))))) (N (N (N (N (N (L 23) (L 75)) (N (L 75) (L 237))) (N (N (L 75) (L 237)) (N (L 140) (L 283)))) (N (N (N (L 50) (L 156)) (N (L 102) (L 203))) (N (N (L 102) (L 203)) (N (L 125) (L 369))))) (N (N (N (N (L 50) (L 156)) (N (L 102) (L 203))) (N (N (L 102) (L 203)) (N (L 125) (L 369)))) (N (N (N (L 65) (L 132)) (N (L 78) (L 246))) (N (N (L 108) (L 359)) (N (L 233) (L 661))))))) (N (N (N (N (N (N (L 21) (L 69)) (N (L 69) (L 219))) (N (N (L 69) (L 219)) (N (L 219) (L 387)))) (N (N (N (L 47) (L 147)) (N (L 147) (L 264))) (N (N (L 97) (L 193)) (N (L 193) (L 361))))) (N (N (N (N (L 47) (L 147)) (N (L 147) (L 264))) (N (N (L 97) (L 193)) (N (L 193) (L 361)))) (N (N (N (L 62) (L 126)) (N (L 126) (L 239))) (N (N (L 105) (L 205)) (N (L 345) (L 661)))))) (N (N (N (N (N (L 45) (L 141)) (N (L 141) (L 435))) (N (N (L 94) (L 288)) (N (L 188) (L 369)))) (N (N (N (L 61) (L 185)) (N (L 124) (L 246))) (N (N (L 106) (L 214)) (N (L 200) (L 653))))) (N (N (N (N (L 90) (L 276)) (N (L 182) (L 359))) (N (N (L 175) (L 349)) (N (L 333) (L 954)))) (N (N (N (L 118) (L 238)) (N (L 226) (L 701))) (N (N (L 189) (L 639)) (N (L 604) (L 1647))))))))) (N (N (N (N (N (N (N (N (L 9) (L 33)) (N (L 33) (L 111))) (N (N (L 33) (L 111)) (N (L 111) (L 207)))) (N (N (N (L 33) (L 111)) (N (L 111) (L 207))) (N (N (L 111) (L 207)) (N (L 207) (L 387))))) (N (N (N (N (L 33) (L 111)) (N (L 111) (L 207))) (N (N (L 111) (L 207)) (N (L 207) (L 387)))) (N (N (N (L 111) (L 207)) (N (L 207) (L 387))) (N (N (L 207) (L 387)) (N (L 387) (L 747)))))) (N (N (N (N (N (L 23) (L 75)) (N (L 75) (L 237))) (N (N (L 75) (L 237)) (N (L 140) (L 283)))) (N (N (N (L 75) (L 237)) (N (L 140) (L 283))) (N (N (L 140) (L 283)) (N (L 159) (L 505))))) (N (N (N (N (L 50) (L 156)) (N (L 102) (L 203))) (N (N (L 102) (L 203)) (N (L 125) (L 369)))) (N (N (N (L 102) (L 203)) (N (L 125) (L 369))) (N (N (L 125) (L 369)) (N (L 243) (L 669))))))) (N (N (N (N (N (N (L 21) (L 69)) (N (L 69) (L 219))) (N (N (L 69) (L 219)) (N (L 219) (L 387)))) (N (N (N (L 69) (L 219)) (N (L 219) (L 387))) (N (N (L 130) (L 263)) (N (L 263) (L 489))))) (N (N (N (N (L 47) (L 147)) (N (L 147) (L 264))) (N (N (L 97) (L 193)) (N (L 193) (L 361)))) (N (N (N (L 97) (L 193)) (N (L 193) (L 361))) (N (N (L 121) (L 237)) (N (L 353) (L 681)))))) (N (N (N (N (N (L 45) (L 141)) (N (L 141) (L 435))) (N (N (L 94) (L 288)) (N (L 188) (L 369)))) (N (N (N (L 94) (L 288)) (N (L 188) (L 369))) (N (N (L 120) (L 242)) (N (L 201) (L 657))))) (N (N (N (N (L 90) (L 276)) (N (L 182) (L 359))) (N (N (L 118) (L 238)) (N (L 203) (L 653)))) (N (N (N (L 175) (L 349)) (N (L 333) (L 954))) (N (N (L 223) (L 697)) (N (L 631) (L 1707)))))))) (N (N (N (N (N (N (N (L 21) (L 69)) (N (L 69) (L 219))) (N (N (L 69) (L 219)) (N (L 219) (L 387)))) (N (N (N (L 69) (L 219)) (N (L 219) (L 387))) (N (N (L 219) (L 387)) (N (L 387) (L 711))))) (N (N (N (N (L 47) (L 147)) (N (L 147) (L 264))) (N (N (L 147) (L 264)) (N (L 264) (L 489)))) (N (N (N (L 97) (L 193)) (N (L 193) (L 361))) (N (N (L 193) (L 361)) (N (L 361) (L 697)))))) (N (N (N (N (N (L 45) (L 141)) (N (L 141) (L 435))) (N (N (L 141) (L 435)) (N (L 254) (L 505)))) (N (N (N (L 94) (L 288)) (N (L 188) (L 369))) (N (N (L 188) (L 369)) (N (L 229) (L 669))))) (N (N (N (N (L 90) (L 276)) (N (L 182) (L 359))) (N (N (L 182) (L 359)) (N (L 227) (L 657)))) (N (N (N (L 175) (L 349)) (N (L 223) (L 653))) (N (N (L 333) (L 954)) (N (L 683) (L 1767))))))) (N (N (N (N (N (N (L 45) (L 141)) (N (L 141) (L 435))) (N (N (L 141) (L 435)) (N (L 435) (L 747)))) (N (N (N (L 95) (L 291)) (N (L 291) (L 512))) (N (N (L 191) (L 375)) (N (L 375) (L 697))))) (N (N (N (N (L 91) (L 279)) (N (L 279) (L 492))) (N (N (L 185) (L 365)) (N (L 365) (L 681)))) (N (N (N (L 176) (L 351)) (N (L 351) (L 661))) (N (N (L 335) (L 645)) (N (L 965) (L 1846)))))) (N (N (N (N (N (L 85) (L 261)) (N (L 261) (L 795))) (N (N (L 174) (L 528)) (N (L 344) (L 669)))) (N (N (N (L 169) (L 513)) (N (L 338) (L 661))) (N (N (L 324) (L 641)) (N (L 630) (L 1767))))) (N (N (N (N (L 157) (L 477)) (N (L 316) (L 619))) (N (N (L 310) (L 615)) (N (L 608) (L 1707)))) (N (N (N (L 288) (L 575)) (N (L 581) (L 1647))) (N (N (L 537) (L 1583)) (N (L 1557) (L 3946)))))))))))

def tabT3 : BTree := N (N (N (N (N (N (N (N (N (Z) (N (Z) (N (Z) (L 6)))) (N (N (Z) (N (Z) (L 6))) (N (N (Z) (L 6)) (N (L 6) (L 42))))) (N (N (N (Z) (N (Z) (L 6))) (N (N (Z) (L 6)) (N (L 6) (L 42)))) (N (N (N (Z) (L 6)) (N (L 6) (L 42))) (N (N (L 6) (L 42)) (N (L 42) (L 174)))))) (N (N (N (N (Z) (N (Z) (L 6))) (N (N (Z) (L 6)) (N (L 6) (L 44)))) (N (N (N (Z) (L 6)) (N (L 6) (L 44))) (N (N (L 6) (L 44)) (N (L 38) (L 176))))) (N (N (N (N (Z) (L 6)) (N (L 6) (L 44))) (N (N (L 6) (L 44)) (N (L 38) (L 176)))) (N (N (N (L 6) (L 44)) (N (L 38) (L 176))) (N (N (L 38) (L 176)) (N (L 146) (L 592))))))) (N (N (N (N (N (Z) (N (Z) (L 6))) (N (N (Z) (L 6)) (N (L 6) (L 51)))) (N (N (N (Z) (L 6)) (N (L 6) (L 51))) (N (N (L 6) (L 44)) (N (L 44) (L 186))))) (N (N (N (N (Z) (L 6)) (N (L 6) (L 51))) (N (N (L 6) (L 44)) (N (L 44) (L 186)))) (N (N (N (L 6) (L 44)) (N (L 44) (L 186))) (N (N (L 38) (L 152)) (N (L 176) (L 624)))))) (N (N (N (N (N (Z) (L 6)) (N (L 6) (L 60))) (N (N (L 6) (L 51)) (N (L 44) (L 195)))) (N (N (N (L 6) (L 51)) (N (L 44) (L 195))) (N (N (L 38) (L 157)) (N (L 138) (L 619))))) (N (N (N (N (L 6) (L 51)) (N (L 44) (L 195))) (N (N (L 38) (L 157)) (N (L 138) (L 619)))) (N (N (N (L 38) (L 157)) (N (L 138) (L 619))) (N (N (L 111) (L 503)) (N (L 451) (L 1824)))))))) (N (N (N (N (N (N (Z) (N (Z) (L 6))) (N (N (Z) (L 6)) (N (L 6) (L 51)))) (N (N (N (Z) (L 6)) (N (L 6) (L 51))) (N (N (L 6) (L 51)) (N (L 51) (L 231))))) (N (N (N (N (Z) (L 6)) (N (L 6) (L 51))) (N (N (L 6) (L 51)) (N (L 51) (L 231)))) (N (N (N (L 6) (L 44)) (N (L 44) (L 186))) (N (N (L 44) (L 186)) (N (L 186) (L 650)))))) (N (N (N (N (N (Z) (L 6)) (N (L 6) (L 60))) (N (N (L 6) (L 60)) (N (L 51) (L 245)))) (N (N (N (L 6) (L 51)) (N (L 44) (L 195))) (N (N (L 44) (L 195)) (N (L 157) (L 652))))) (N (N (N (N (L 6) (L 51)) (N (L 44) (L 195))) (N (N (L 44) (L 195)) (N (L 157) (L 652)))) (N (N (N (L 38) (L 157)) (N (L 126) (L 517))) (N (N (L 138) (L 619)) (N (L 501) (L 1938))))))) (N (N (N (N (N (N (Z) (L 6)) (N (L 6) (L 60))) (N (N (L 6) (L 60)) (N (L 60) (L 303)))) (N (N (N (L 6) (L 51)) (N (L 51) (L 230))) (N (N (L 44) (L 195)) (N (L 195) (L 678))))) (N (N (N (N (L 6) (L 51)) (N (L 51) (L 230))) (N (N (L 44) (L 195)) (N (L 195) (L 678)))) (N (N (N (L 38) (L 157)) (N (L 157) (L 528))) (N (N (L 138) (L 477)) (N (L 619) (L 2005)))))) (N (N (N (N (N (L 6) (L 51)) (N (L 51) (L 303))) (N (N (L 44) (L 245)) (N (L 195) (L 711)))) (N (N (N (L 38) (L 197)) (N (L 157) (L 552))) (N (N (L 138) (L 491)) (N (L 464) (L 1988))))) (N (N (N (N (L 38) (L 197)) (N (L 157) (L 552))) (N (N (L 138) (L 491)) (N (L 464) (L 1988)))) (N (N (N (L 111) (L 384)) (N (L 363) (L 1588))) (N (N (L 309) (L 1425)) (N (L 1343) (L 5339))))))))) (N (N (N (N (N (N (N (Z) (N (Z) (L 6))) (N (N (Z) (L 6)) (N (L 6) (L 51)))) (N (N (N (Z) (L 6)) (N (L 6) (L 51))) (N (N (L 6) (L 51)) (N (L 51) (L 231))))) (N (N (N (N (Z) (L 6)) (N (L 6) (L 51))) (N (N (L 6) (L 51)) (N (L 51) (L 231)))) (N (N (N (L 6) (L 51)) (N (L 51) (L 231))) (N (N (L 51) (L 231)) (N (L 231) (L 831)))))) (N (N (N (N (N (Z) (L 6)) (N (L 6) (L 60))) (N (N (L 6) (L 60)) (N (L 51) (L 245)))) (N (N (N (L 6) (L 60)) (N (L 51) (L 245))) (N (N (L 51) (L 245)) (N (L 197) (L 839))))) (N (N (N (N (L 6) (L 51)) (N (L 44) (L 195))) (N (N (L 44) (L 195)) (N (L 157) (L 652)))) (N (N (N (L 44) (L 195)) (N (L 157) (L 652))) (N (N (L 157) (L 652)) (N (L 528) (L 2011))))))) (N (N (N (N (N (N (Z) (L 6)) (N (L 6) (L 60))) (N (N (L 6) (L 60)) (N (L 60) (L 303)))) (N (N (N (L 6) (L 60)) (N (L 60) (L 303))) (N (N (L 51) (L 245)) (N (L 245) (L 885))))) (N (N (N (N (L 6) (L 51)) (N (L 51) (L 230))) (N (N (L 44) (L 195)) (N (L 195) (L 678)))) (N (N (N (L 44) (L 195)) (N (L 195) (L 678))) (N (N (L 157) (L 543)) (N (L 652) (L 2111)))))) (N (N (N (N (N (L 6) (L 51)) (N (L 51) (L 303))) (N (N (L 44) (L 245)) (N (L 195) (L 711)))) (N (N (N (L 44) (L 245)) (N (L 195) (L 711))) (N (N (L 157) (L 561)) (N (L 491) (L 2090))))) (N (N (N (N (L 38) (L 197)) (N (L 157) (L 552))) (N (N (L 126) (L 434)) (N (L 374) (L 1624)))) (N (N (N (L 138) (L 491)) (N (L 464) (L 1988))) (N (N (L 363) (L 1600)) (N (L 1450) (L 5691)))))))) (N (N (N (N (N (N (N (Z) (L 6)) (N (L 6) (L 60))) (N (N (L 6) (L 60)) (N (L 60) (L 303)))) (N (N (N (L 6) (L 60)) (N (L 60) (L 303))) (N (N (L 60) (L 303)) (N (L 303) (L 1131))))) (N (N (N (N (L 6) (L 51)) (N (L 51) (L 230))) (N (N (L 51) (L 230)) (N (L 230) (L 812)))) (N (N (N (L 44) (L 195)) (N (L 195) (L 678))) (N (N (L 195) (L 678)) (N (L 678) (L 2172)))))) (N (N (N (N (N (L 6) (L 51)) (N (L 51) (L 303))) (N (N (L 51) (L 303)) (N (L 230) (L 866)))) (N (N (N (L 44) (L 245)) (N (L 195) (L 711))) (N (N (L 195) (L 711)) (N (L 552) (L 2170))))) (N (N (N (N (L 38) (L 197)) (N (L 157) (L 552))) (N (N (L 157) (L 552)) (N (L 420) (L 1662)))) (N (N (N (L 138) (L 491)) (N (L 374) (L 1508))) (N (N (L 464) (L 1988)) (N (L 1579) (L 5920))))))) (N (N (N (N (N (N (L 6) (L 51)) (N (L 51) (L 303))) (N (N (L 51) (L 303)) (N (L 303) (L 1116)))) (N (N (N (L 44) (L 245)) (N (L 245) (L 866))) (N (N (L 195) (L 711)) (N (L 711) (L 2250))))) (N (N (N (N (L 38) (L 197)) (N (L 197) (L 654))) (N (N (L 157) (L 552)) (N (L 552) (L 1707)))) (N (N (N (L 138) (L 491)) (N (L 491) (L 1525))) (N (N (L 464) (L 1490)) (N (L 1988) (L 6105)))))) (N (N (N (N (N (L 38) (L 197)) (N (L 197) (L 929))) (N (N (L 157) (L 724)) (N (L 552) (L 1781)))) (N (N (N (L 138) (L 633)) (N (L 491) (L 1580))) (N (N (L 464) (L 1519)) (N (L 1569) (L 6058))))) (N (N (N (N (L 111) (L 495)) (N (L 384) (L 1213))) (N (N (L 363) (L 1165)) (N (L 1211) (L 4788)))) (N (N (N (L 309) (L 986)) (N (L 1072) (L 4289))) (N (N (L 986) (L 4089)) (N (L 4259) (L 15400)))))))))) (N (N (N (N (N (N (N (N (Z) (N (Z) (L 6))) (N (N (Z) (L 6)) (N (L 6) (L 51)))) (N (N (N (Z) (L 6)) (N (L 6) (L 51))) (N (N (L 6) (L 51)) (N (L 51) (L 231))))) (N (N (N (N (Z) (L 6)) (N (L 6) (L 51))) (N (N (L 6) (L 51)) (N (L 51) (L 231)))) (N (N (N (L 6) (L 51)) (N (L 51) (L 231))) (N (N (L 51) (L 231)) (N (L 231) (L 831)))))) (N (N (N (N (N (Z) (L 6)) (N (L 6) (L 60))) (N (N (L 6) (L 60)) (N (L 51) (L 245)))) (N (N (N (L 6) (L 60)) (N (L 51) (L 245))) (N (N (L 51) (L 245)) (N (L 197) (L 839))))) (N (N (N (N (L 6) (L 60)) (N (L 51) (L 245))) (N (N (L 51) (L 245)) (N (L 197) (L 839)))) (N (N (N (L 51) (L 245)) (N (L 197) (L 839))) (N (N (L 197) (L 839)) (N (L 677) (L 2623))))))) (N (N (N (N (N (N (Z) (L 6)) (N (L 6) (L 60))) (N (N (L 6) (L 60)) (N (L 60) (L 303)))) (N (N (N (L 6) (L 60)) (N (L 60) (L 303))) (N (N (L 51) (L 245)) (N (L 245) (L 885))))) (N (N (N (N (L 6) (L 60)) (N (L 60) (L 303))) (N (N (L 51) (L 245)) (N (L 245) (L 885)))) (N (N (N (L 51) (L 245)) (N (L 245) (L 885))) (N (N (L 197) (L 701)) (N (L 839) (L 2769)))))) (N (N (N (N (N (L 6) (L 51)) (N (L 51) (L 303))) (N (N (L 44) (L 245)) (N (L 195) (L 711)))) (N (N (N (L 44) (L 245)) (N (L 195) (L 711))) (N (N (L 157) (L 561)) (N (L 491) (L 2090))))) (N (N (N (N (L 44) (L 245)) (N (L 195) (L 711))) (N (N (L 157) (L 561)) (N (L 491) (L 2090)))) (N (N (N (L 157) (L 561)) (N (L 491) (L 2090))) (N (N (L 384) (L 1683)) (N (L 1500) (L 5885)))))))) (N (N (N (N (N (N (N (Z) (L 6)) (N (L 6) (L 60))) (N (N (L 6) (L 60)) (N (L 60) (L 303)))) (N (N (N (L 6) (L 60)) (N (L 60) (L 303))) (N (N (L 60) (L 303)) (N (L 303) (L 1131))))) (N (N (N (N (L 6) (L 60)) (N (L 60) (L 303))) (N (N (L 60) (L 303)) (N (L 303) (L 1131)))) (N (N (N (L 51) (L 245)) (N (L 245) (L 885))) (N (N (L 245) (L 885)) (N (L 885) (L 2885)))))) (N (N (N (N (N (L 6) (L 51)) (N (L 51) (L 303))) (N (N (L 51) (L 303)) (N (L 230) (L 866)))) (N (N (N (L 44) (L 245)) (N (L 195) (L 711))) (N (N (L 195) (L 711)) (N (L 552) (L 2170))))) (N (N (N (N (L 44) (L 245)) (N (L 195) (L 711))) (N (N (L 195) (L 711)) (N (L 552) (L 2170)))) (N (N (N (L 157) (L 561)) (N (L 434) (L 1716))) (N (N (L 491) (L 2090)) (N (L 1662) (L 6220))))))) (N (N (N (N (N (N (L 6) (L 51)) (N (L 51) (L 303))) (N (N (L 51) (L 303)) (N (L 303) (L 1116)))) (N (N (N (L 44) (L 245)) (N (L 245) (L 866))) (N (N (L 195) (L 711)) (N (L 711) (L 2250))))) (N (N (N (N (L 44) (L 245)) (N (L 245) (L 866))) (N (N (L 195) (L 711)) (N (L 711) (L 2250)))) (N (N (N (L 157) (L 561)) (N (L 561) (L 1756))) (N (N (L 491) (L 1581)) (N (L 2090) (L 6433)))))) (N (N (N (N (N (L 38) (L 197)) (N (L 197) (L 929))) (N (N (L 157) (L 724)) (N (L 552) (L 1781)))) (N (N (N (L 126) (L 564)) (N (L 434) (L 1380))) (N (N (L 374) (L 1205)) (N (L 1212) (L 4887))))) (N (N (N (N (L 138) (L 633)) (N (L 491) (L 1580))) (N (N (L 464) (L 1519)) (N (L 1569) (L 6058)))) (N (N (N (L 363) (L 1176)) (N (L 1226) (L 4846))) (N (N (L 1072) (L 4431)) (N (L 4550) (L 16446))))))))) (N (N (N (N (N (N (N (N (Z) (L 6)) (N (L 6) (L 60))) (N (N (L 6) (L 60)) (N (L 60) (L 303)))) (N (N (N (L 6) (L 60)) (N (L 60) (L 303))) (N (N (L 60) (L 303)) (N (L 303) (L 1131))))) (N (N (N (N (L 6) (L 60)) (N (L 60) (L 303))) (N (N (L 60) (L 303)) (N (L 303) (L 1131)))) (N (N (N (L 60) (L 303)) (N (L 303) (L 1131))) (N (N (L 303) (L 1131)) (N (L 1131) (L 3747)))))) (N (N (N (N (N (L 6) (L 51)) (N (L 51) (L 303))) (N (N (L 51) (L 303)) (N (L 230) (L 866)))) (N (N (N (L 51) (L 303)) (N (L 230) (L 866))) (N (N (L 230) (L 866)) (N (L 654) (L 2640))))) (N (N (N (N (L 44) (L 245)) (N (L 195) (L 711))) (N (N (L 195) (L 711)) (N (L 552) (L 2170)))) (N (N (N (L 195) (L 711)) (N (L 552) (L 2170))) (N (N (L 552) (L 2170)) (N (L 1729) (L 6369))))))) (N (N (N (N (N (N (L 6) (L 51)) (N (L 51) (L 303))) (N (N (L 51) (L 303)) (N (L 303) (L 1116)))) (N (N (N (L 51) (L 303)) (N (L 303) (L 1116))) (N (N (L 230) (L 866)) (N (L 866) (L 2778))))) (N (N (N (N (L 44) (L 245)) (N (L 245) (L 866))) (N (N (L 195) (L 711)) (N (L 711) (L 2250)))) (N (N (N (L 195) (L 711)) (N (L 711) (L 2250))) (N (N (L 552) (L 1775)) (N (L 2170) (L 6683)))))) (N (N (N (N (N (L 38) (L 197)) (N (L 197) (L 929))) (N (N (L 157) (L 724)) (N (L 552) (L 1781)))) (N (N (N (L 157) (L 724)) (N (L 552) (L 1781))) (N (N (L 420) (L 1363)) (N (L 1236) (L 4996))))) (N (N (N (N (L 138) (L 633)) (N (L 491) (L 1580))) (N (N (L 374) (L 1202)) (N (L 1129) (L 4542)))) (N (N (N (L 464) (L 1519)) (N (L 1569) (L 6058))) (N (N (L 1211) (L 4844)) (N (L 4759) (L 17117)))))))) (N (N (N (N (N (N (N (L 6) (L 51)) (N (L 51) (L 303))) (N (N (L 51) (L 303)) (N (L 303) (L 1116)))) (N (N (N (L 51) (L 303)) (N (L 303) (L 1116))) (N (N (L 303) (L 1116)) (N (L 1116) (L 3600))))) (N (N (N (N (L 44) (L 245)) (N (L 245) (L 866))) (N (N (L 245) (L 866)) (N (L 866) (L 2750)))) (N (N (N (L 195) (L 711)) (N (L 711) (L 2250))) (N (N (L 711) (L 2250)) (N (L 2250) (L 6864)))))) (N (N (N (N (N (L 38) (L 197)) (N (L 197) (L 929))) (N (N (L 197) (L 929)) (N (L 654) (L 2138)))) (N (N (N (L 157) (L 724)) (N (L 552) (L 1781))) (N (N (L 552) (L 1781)) (N (L 1371) (L 5114))))) (N (N (N (N (L 138) (L 633)) (N (L 491) (L 1580))) (N (N (L 491) (L 1580)) (N (L 1236) (L 4580)))) (N (N (N (L 464) (L 1519)) (N (L 1212) (L 4515))) (N (N (L 1569) (L 6058)) (N (L 5091) (L 17681))))))) (N (N (N (N (N (N (L 42) (L 231)) (N (L 231) (L 1131))) (N (N (L 231) (L 1131)) (N (L 1131) (L 3600)))) (N (N (N (L 186) (L 885)) (N (L 885) (L 2778))) (N (N (L 678) (L 2250)) (N (L 2250) (L 6764))))) (N (N (N (N (L 176) (L 839)) (N (L 839) (L 2640))) (N (N (L 652) (L 2170)) (N (L 2170) (L 6541)))) (N (N (N (L 619) (L 2090)) (N (L 2090) (L 6349))) (N (N (L 1988) (L 6204)) (N (L 7956) (L 23928)))))) (N (N (N (N (N (L 146) (L 677)) (N (L 677) (L 2993))) (N (N (L 528) (L 2304)) (N (L 1729) (L 5348)))) (N (N (N (L 501) (L 2184)) (N (L 1662) (L 5151))) (N (N (L 1579) (L 4980)) (N (L 5091) (L 19112))))) (N (N (N (N (L 451) (L 1957)) (N (L 1500) (L 4635))) (N (N (L 1450) (L 4565)) (N (L 4759) (L 17858)))) (N (N (N (L 1343) (L 4255)) (N (L 4550) (L 17160))) (N (N (L 4259) (L 16540)) (N (L 17161) (L 59471))))))))))) (N (N (N (N (N (N (N (N (N (Z) (N (Z) (L 6))) (N (N (Z) (L 6)) (N (L 6) (L 51)))) (N (N (N (Z) (L 6)) (N (L 6) (L 51))) (N (N (L 6) (L 51)) (N (L 51) (L 231))))) (N (N (N (N (Z) (L 6)) (N (L 6) (L 51))) (N (N (L 6) (L 51)) (N (L 51) (L 231)))) (N (N (N (L 6) (L 51)) (N (L 51) (L 231))) (N (N (L 51) (L 231)) (N (L 231) (L 831)))))) (N (N (N (N (N (Z) (L 6)) (N (L 6) (L 60))) (N (N (L 6) (L 60)) (N (L 51) (L 245)))) (N (N (N (L 6) (L 60)) (N (L 51) (L 245))) (N (N (L 51) (L 245)) (N (L 197) (L 839))))) (N (N (N (N (L 6) (L 60)) (N (L 51) (L 245))) (N (N (L 51) (L 245)) (N (L 197) (L 839)))) (N (N (N (L 51) (L 245)) (N (L 197) (L 839))) (N (N (L 197) (L 839)) (N (L 677) (L 2623))))))) (N (N (N (N (N (N (Z) (L 6)) (N (L 6) (L 60))) (N (N (L 6) (L 60)) (N (L 60) (L 303)))) (N (N (N (L 6) (L 60)) (N (L 60) (L 303))) (N (N (L 51) (L 245)) (N (L 245) (L 885))))) (N (N (N (N (L 6) (L 60)) (N (L 60) (L 303))) (N (N (L 51) (L 245)) (N (L 245) (L 885)))) (N (N (N (L 51) (L 245)) (N (L 245) (L 885))) (N (N (L 197) (L 701)) (N (L 839) (L 2769)))))) (N (N (N (N (N (L 6) (L 60)) (N (L 60) (L 390))) (N (N (L 51) (L 303)) (N (L 245) (L 930)))) (N (N (N (L 51) (L 303)) (N (L 245) (L 930))) (N (N (L 197) (L 724)) (N (L 633) (L 2746))))) (N (N (N (N (L 51) (L 303)) (N (L 245) (L 930))) (N (N (L 197) (L 724)) (N (L 633) (L 2746)))) (N (N (N (L 197) (L 724)) (N (L 633) (L 2746))) (N (N (L 495) (L 2195)) (N (L 1957) (L 7767)))))))) (N (N (N (N (N (N (N (Z) (L 6)) (N (L 6) (L 60))) (N (N (L 6) (L 60)) (N (L 60) (L 303)))) (N (N (N (L 6) (L 60)) (N (L 60) (L 303))) (N (N (L 60) (L 303)) (N (L 303) (L 1131))))) (N (N (N (N (L 6) (L 60)) (N (L 60) (L 303))) (N (N (L 60) (L 303)) (N (L 303) (L 1131)))) (N (N (N (L 51) (L 245)) (N (L 245) (L 885))) (N (N (L 245) (L 885)) (N (L 885) (L 2885)))))) (N (N (N (N (N (L 6) (L 60)) (N (L 60) (L 390))) (N (N (L 60) (L 390)) (N (L 303) (L 1205)))) (N (N (N (L 51) (L 303)) (N (L 245) (L 930))) (N (N (L 245) (L 930)) (N (L 724) (L 2890))))) (N (N (N (N (L 51) (L 303)) (N (L 245) (L 930))) (N (N (L 245) (L 930)) (N (L 724) (L 2890)))) (N (N (N (L 197) (L 724)) (N (L 564) (L 2251))) (N (N (L 633) (L 2746)) (N (L 2184) (L 8259))))))) (N (N (N (N (N (N (L 6) (L 51)) (N (L 51) (L 303))) (N (N (L 51) (L 303)) (N (L 303) (L 1116)))) (N (N (N (L 44) (L 245)) (N (L 245) (L 866))) (N (N (L 195) (L 711)) (N (L 711) (L 2250))))) (N (N (N (N (L 44) (L 245)) (N (L 245) (L 866))) (N (N (L 195) (L 711)) (N (L 711) (L 2250)))) (N (N (N (L 157) (L 561)) (N (L 561) (L 1756))) (N (N (L 491) (L 1581)) (N (L 2090) (L 6433)))))) (N (N (N (N (N (L 44) (L 245)) (N (L 245) (L 1205))) (N (N (L 195) (L 930)) (N (L 711) (L 2362)))) (N (N (N (L 157) (L 724)) (N (L 561) (L 1835))) (N (N (L 491) (L 1629)) (N (L 1519) (L 6377))))) (N (N (N (N (L 157) (L 724)) (N (L 561) (L 1835))) (N (N (L 491) (L 1629)) (N (L 1519) (L 6377)))) (N (N (N (L 384) (L 1254)) (N (L 1176) (L 5095))) (N (N (L 986) (L 4557)) (N (L 4255) (L 16712))))))))) (N (N (N (N (N (N (N (N (Z) (L 6)) (N (L 6) (L 60))) (N (N (L 6) (L 60)) (N (L 60) (L 303)))) (N (N (N (L 6) (L 60)) (N (L 60) (L 303))) (N (N (L 60) (L 303)) (N (L 303) (L 1131))))) (N (N (N (N (L 6) (L 60)) (N (L 60) (L 303))) (N (N (L 60) (L 303)) (N (L 303) (L 1131)))) (N (N (N (L 60) (L 303)) (N (L 303) (L 1131))) (N (N (L 303) (L 1131)) (N (L 1131) (L 3747)))))) (N (N (N (N (N (L 6) (L 60)) (N (L 60) (L 390))) (N (N (L 60) (L 390)) (N (L 303) (L 1205)))) (N (N (N (L 60) (L 390)) (N (L 303) (L 1205))) (N (N (L 303) (L 1205)) (N (L 929) (L 3779))))) (N (N (N (N (L 51) (L 303)) (N (L 245) (L 930))) (N (N (L 245) (L 930)) (N (L 724) (L 2890)))) (N (N (N (L 245) (L 930)) (N (L 724) (L 2890))) (N (N (L 724) (L 2890)) (N (L 2304) (L 8566))))))) (N (N (N (N (N (N (L 6) (L 51)) (N (L 51) (L 303))) (N (N (L 51) (L 303)) (N (L 303) (L 1116)))) (N (N (N (L 51) (L 303)) (N (L 303) (L 1116))) (N (N (L 230) (L 866)) (N (L 866) (L 2778))))) (N (N (N (N (L 44) (L 245)) (N (L 245) (L 866))) (N (N (L 195) (L 711)) (N (L 711) (L 2250)))) (N (N (N (L 195) (L 711)) (N (L 711) (L 2250))) (N (N (L 552) (L 1775)) (N (L 2170) (L 6683)))))) (N (N (N (N (N (L 44) (L 245)) (N (L 245) (L 1205))) (N (N (L 195) (L 930)) (N (L 711) (L 2362)))) (N (N (N (L 195) (L 930)) (N (L 711) (L 2362))) (N (N (L 552) (L 1835)) (N (L 1580) (L 6609))))) (N (N (N (N (L 157) (L 724)) (N (L 561) (L 1835))) (N (N (L 434) (L 1410)) (N (L 1202) (L 5176)))) (N (N (N (L 491) (L 1629)) (N (L 1519) (L 6377))) (N (N (L 1165) (L 5090)) (N (L 4565) (L 17704)))))))) (N (N (N (N (N (N (N (L 6) (L 51)) (N (L 51) (L 303))) (N (N (L 51) (L 303)) (N (L 303) (L 1116)))) (N (N (N (L 51) (L 303)) (N (L 303) (L 1116))) (N (N (L 303) (L 1116)) (N (L 1116) (L 3600))))) (N (N (N (N (L 44) (L 245)) (N (L 245) (L 866))) (N (N (L 245) (L 866)) (N (L 866) (L 2750)))) (N (N (N (L 195) (L 711)) (N (L 711) (L 2250))) (N (N (L 711) (L 2250)) (N (L 2250) (L 6864)))))) (N (N (N (N (N (L 44) (L 245)) (N (L 245) (L 1205))) (N (N (L 245) (L 1205)) (N (L 866) (L 2938)))) (N (N (N (L 195) (L 930)) (N (L 711) (L 2362))) (N (N (L 711) (L 2362)) (N (L 1781) (L 6847))))) (N (N (N (N (L 157) (L 724)) (N (L 561) (L 1835))) (N (N (L 561) (L 1835)) (N (L 1363) (L 5308)))) (N (N (N (L 491) (L 1629)) (N (L 1205) (L 4808))) (N (N (L 1519) (L 6377)) (N (L 4980) (L 18408))))))) (N (N (N (N (N (N (L 42) (L 231)) (N (L 231) (L 1131))) (N (N (L 231) (L 1131)) (N (L 1131) (L 3600)))) (N (N (N (L 186) (L 885)) (N (L 885) (L 2778))) (N (N (L 678) (L 2250)) (N (L 2250) (L 6764))))) (N (N (N (N (L 152) (L 701)) (N (L 701) (L 2126))) (N (N (L 543) (L 1775)) (N (L 1775) (L 5271)))) (N (N (N (L 477) (L 1581)) (N (L 1581) (L 4719))) (N (N (L 1490) (L 4594)) (N (L 6204) (L 18490)))))) (N (N (N (N (N (L 176) (L 839)) (N (L 839) (L 3779))) (N (N (L 652) (L 2890)) (N (L 2170) (L 6847)))) (N (N (N (L 619) (L 2746)) (N (L 2090) (L 6609))) (N (N (L 1988) (L 6377)) (N (L 6058) (L 23698))))) (N (N (N (N (L 503) (L 2195)) (N (L 1683) (L 5277))) (N (N (L 1600) (L 5090)) (N (L 4844) (L 19421)))) (N (N (N (L 1425) (L 4557)) (N (L 4431) (L 18059))) (N (N (L 4089) (L 17284)) (N (L 16540) (L 61213)))))))))) (N (N (N (N (N (N (N (N (N (Z) (L 6)) (N (L 6) (L 60))) (N (N (L 6) (L 60)) (N (L 60) (L 303)))) (N (N (N (L 6) (L 60)) (N (L 60) (L 303))) (N (N (L 60) (L 303)) (N (L 303) (L 1131))))) (N (N (N (N (L 6) (L 60)) (N (L 60) (L 303))) (N (N (L 60) (L 303)) (N (L 303) (L 1131)))) (N (N (N (L 60) (L 303)) (N (L 303) (L 1131))) (N (N (L 303) (L 1131)) (N (L 1131) (L 3747)))))) (N (N (N (N (N (L 6) (L 60)) (N (L 60) (L 390))) (N (N (L 60) (L 390)) (N (L 303) (L 1205)))) (N (N (N (L 60) (L 390)) (N (L 303) (L 1205))) (N (N (L 303) (L 1205)) (N (L 929) (L 3779))))) (N (N (N (N (L 60) (L 390)) (N (L 303) (L 1205))) (N (N (L 303) (L 1205)) (N (L 929) (L 3779)))) (N (N (N (L 303) (L 1205)) (N (L 929) (L 3779))) (N (N (L 929) (L 3779)) (N (L 2993) (L 11275))))))) (N (N (N (N (N (N (L 6) (L 51)) (N (L 51) (L 303))) (N (N (L 51) (L 303)) (N (L 303) (L 1116)))) (N (N (N (L 51) (L 303)) (N (L 303) (L 1116))) (N (N (L 230) (L 866)) (N (L 866) (L 2778))))) (N (N (N (N (L 51) (L 303)) (N (L 303) (L 1116))) (N (N (L 230) (L 866)) (N (L 866) (L 2778)))) (N (N (N (L 230) (L 866)) (N (L 866) (L 2778))) (N (N (L 654) (L 2126)) (N (L 2640) (L 8190)))))) (N (N (N (N (N (L 44) (L 245)) (N (L 245) (L 1205))) (N (N (L 195) (L 930)) (N (L 711) (L 2362)))) (N (N (N (L 195) (L 930)) (N (L 711) (L 2362))) (N (N (L 552) (L 1835)) (N (L 1580) (L 6609))))) (N (N (N (N (L 195) (L 930)) (N (L 711) (L 2362))) (N (N (L 552) (L 1835)) (N (L 1580) (L 6609)))) (N (N (N (L 552) (L 1835)) (N (L 1580) (L 6609))) (N (N (L 1213) (L 5277)) (N (L 4635) (L 18046)))))))) (N (N (N (N (N (N (N (L 6) (L 51)) (N (L 51) (L 303))) (N (N (L 51) (L 303)) (N (L 303) (L 1116)))) (N (N (N (L 51) (L 303)) (N (L 303) (L 1116))) (N (N (L 303) (L 1116)) (N (L 1116) (L 3600))))) (N (N (N (N (L 51) (L 303)) (N (L 303) (L 1116))) (N (N (L 303) (L 1116)) (N (L 1116) (L 3600)))) (N (N (N (L 230) (L 866)) (N (L 866) (L 2778))) (N (N (L 866) (L 2778)) (N (L 2778) (L 8522)))))) (N (N (N (N (N (L 44) (L 245)) (N (L 245) (L 1205))) (N (N (L 245) (L 1205)) (N (L 866) (L 2938)))) (N (N (N (L 195) (L 930)) (N (L 711) (L 2362))) (N (N (L 711) (L 2362)) (N (L 1781) (L 6847))))) (N (N (N (N (L 195) (L 930)) (N (L 711) (L 2362))) (N (N (L 711) (L 2362)) (N (L 1781) (L 6847)))) (N (N (N (L 552) (L 1835)) (N (L 1380) (L 5384))) (N (N (L 1580) (L 6609)) (N (L 5151) (L 19064))))))) (N (N (N (N (N (N (L 42) (L 231)) (N (L 231) (L 1131))) (N (N (L 231) (L 1131)) (N (L 1131) (L 3600)))) (N (N (N (L 186) (L 885)) (N (L 885) (L 2778))) (N (N (L 678) (L 2250)) (N (L 2250) (L 6764))))) (N (N (N (N (L 186) (L 885)) (N (L 885) (L 2778))) (N (N (L 678) (L 2250)) (N (L 2250) (L 6764)))) (N (N (N (L 528) (L 1756)) (N (L 1756) (L 5278))) (N (N (L 1525) (L 4719)) (N (L 6349) (L 18972)))))) (N (N (N (N (N (L 176) (L 839)) (N (L 839) (L 3779))) (N (N (L 652) (L 2890)) (N (L 2170) (L 6847)))) (N (N (N (L 517) (L 2251)) (N (L 1716) (L 5384))) (N (N (L 1508) (L 4808)) (N (L 4515) (L 18521))))) (N (N (N (N (L 619) (L 2746)) (N (L 2090) (L 6609))) (N (N (L 1988) (L 6377)) (N (L 6058) (L 23698)))) (N (N (N (L 1588) (L 5095)) (N (L 4846) (L 19491))) (N (N (L 4289) (L 18059)) (N (L 17160) (L 63494))))))))) (N (N (N (N (N (N (N (N (L 6) (L 51)) (N (L 51) (L 303))) (N (N (L 51) (L 303)) (N (L 303) (L 1116)))) (N (N (N (L 51) (L 303)) (N (L 303) (L 1116))) (N (N (L 303) (L 1116)) (N (L 1116) (L 3600))))) (N (N (N (N (L 51) (L 303)) (N (L 303) (L 1116))) (N (N (L 303) (L 1116)) (N (L 1116) (L 3600)))) (N (N (N (L 303) (L 1116)) (N (L 1116) (L 3600))) (N (N (L 1116) (L 3600)) (N (L 3600) (L 11088)))))) (N (N (N (N (N (L 44) (L 245)) (N (L 245) (L 1205))) (N (N (L 245) (L 1205)) (N (L 866) (L 2938)))) (N (N (N (L 245) (L 1205)) (N (L 866) (L 2938))) (N (N (L 866) (L 2938)) (N (L 2138) (L 8452))))) (N (N (N (N (L 195) (L 930)) (N (L 711) (L 2362))) (N (N (L 711) (L 2362)) (N (L 1781) (L 6847)))) (N (N (N (L 711) (L 2362)) (N (L 1781) (L 6847))) (N (N (L 1781) (L 6847)) (N (L 5348) (L 19468))))))) (N (N (N (N (N (N (L 42) (L 231)) (N (L 231) (L 1131))) (N (N (L 231) (L 1131)) (N (L 1131) (L 3600)))) (N (N (N (L 231) (L 1131)) (N (L 1131) (L 3600))) (N (N (L 812) (L 2750)) (N (L 2750) (L 8316))))) (N (N (N (N (L 186) (L 885)) (N (L 885) (L 2778))) (N (N (L 678) (L 2250)) (N (L 2250) (L 6764)))) (N (N (N (L 678) (L 2250)) (N (L 2250) (L 6764))) (N (N (L 1707) (L 5271)) (N (L 6541) (L 19563)))))) (N (N (N (N (N (L 176) (L 839)) (N (L 839) (L 3779))) (N (N (L 652) (L 2890)) (N (L 2170) (L 6847)))) (N (N (N (L 652) (L 2890)) (N (L 2170) (L 6847))) (N (N (L 1662) (L 5308)) (N (L 4580) (L 18808))))) (N (N (N (N (L 619) (L 2746)) (N (L 2090) (L 6609))) (N (N (L 1624) (L 5176)) (N (L 4542) (L 18527)))) (N (N (N (L 1988) (L 6377)) (N (L 6058) (L 23698))) (N (N (L 4788) (L 19421)) (N (L 17858) (L 65659)))))))) (N (N (N (N (N (N (N (L 42) (L 231)) (N (L 231) (L 1131))) (N (N (L 231) (L 1131)) (N (L 1131) (L 3600)))) (N (N (N (L 231) (L 1131)) (N (L 1131) (L 3600))) (N (N (L 1131) (L 3600)) (N (L 3600) (L 10836))))) (N (N (N (N (L 186) (L 885)) (N (L 885) (L 2778))) (N (N (L 885) (L 2778)) (N (L 2778) (L 8316)))) (N (N (N (L 678) (L 2250)) (N (L 2250) (L 6764))) (N (N (L 2250) (L 6764)) (N (L 6764) (L 20049)))))) (N (N (N (N (N (L 176) (L 839)) (N (L 839) (L 3779))) (N (N (L 839) (L 3779)) (N (L 2640) (L 8452)))) (N (N (N (L 652) (L 2890)) (N (L 2170) (L 6847))) (N (N (L 2170) (L 6847)) (N (L 5114) (L 19314))))) (N (N (N (N (L 619) (L 2746)) (N (L 2090) (L 6609))) (N (N (L 2090) (L 6609)) (N (L 4996) (L 18808)))) (N (N (N (L 1988) (L 6377)) (N (L 4887) (L 18521))) (N (N (L 6058) (L 23698)) (N (L 19112) (L 67775))))))) (N (N (N (N (N (N (L 174) (L 831)) (N (L 831) (L 3747))) (N (N (L 831) (L 3747)) (N (L 3747) (L 11088)))) (N (N (N (L 650) (L 2885)) (N (L 2885) (L 8522))) (N (N (L 2172) (L 6864)) (N (L 6864) (L 20049))))) (N (N (N (N (L 624) (L 2769)) (N (L 2769) (L 8190))) (N (N (L 2111) (L 6683)) (N (L 6683) (L 19563)))) (N (N (N (L 2005) (L 6433)) (N (L 6433) (L 18972))) (N (N (L 6105) (L 18490)) (N (L 23928) (L 70486)))))) (N (N (N (N (N (L 592) (L 2623)) (N (L 2623) (L 11275))) (N (N (L 2011) (L 8566)) (N (L 6369) (L 19468)))) (N (N (N (L 1938) (L 8259)) (N (L 6220) (L 19064))) (N (N (L 5920) (L 18408)) (N (L 17681) (L 67775))))) (N (N (N (N (L 1824) (L 7767)) (N (L 5885) (L 18046))) (N (N (L 5691) (L 17704)) (N (L 17117) (L 65659)))) (N (N (N (L 5339) (L 16712)) (N (L 16446) (L 63494))) (N (N (L 15400) (L 61213)) (N (L 59471) (L 211637)))))))))))

def tabT4 : BTree := N (N (N (N (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 24))))) (N (N (Z) (N (Z) (N (Z) (L 24)))) (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 252)))))) (N (N (N (Z) (N (Z) (N (Z) (L 24)))) (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 254))))) (N (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 254)))) (N (N (N (Z) (L 24)) (N (L 24) (L 254))) (N (N (L 24) (L 254)) (N (L 236) (L 1582))))))) (N (N (N (N (Z) (N (Z) (N (Z) (L 24)))) (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 262))))) (N (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 262)))) (N (N (N (Z) (L 24)) (N (L 24) (L 262))) (N (N (L 24) (L 242)) (N (L 254) (L 1638)))))) (N (N (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 268)))) (N (N (N (Z) (L 24)) (N (L 24) (L 268))) (N (N (L 24) (L 246)) (N (L 232) (L 1630))))) (N (N (N (N (Z) (L 24)) (N (L 24) (L 268))) (N (N (L 24) (L 246)) (N (L 232) (L 1630)))) (N (N (N (L 24) (L 246)) (N (L 232) (L 1630))) (N (N (L 214) (L 1459)) (N (L 1369) (L 7994)))))))) (N (N (N (N (N (Z) (N (Z) (N (Z) (L 24)))) (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 288))))) (N (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 288)))) (N (N (N (Z) (L 24)) (N (L 24) (L 262))) (N (N (L 24) (L 262)) (N (L 262) (L 1692)))))) (N (N (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 296)))) (N (N (N (Z) (L 24)) (N (L 24) (L 268))) (N (N (L 24) (L 268)) (N (L 246) (L 1701))))) (N (N (N (N (Z) (L 24)) (N (L 24) (L 268))) (N (N (L 24) (L 268)) (N (L 246) (L 1701)))) (N (N (N (L 24) (L 246)) (N (L 226) (L 1501))) (N (N (L 232) (L 1630)) (N (L 1458) (L 8349))))))) (N (N (N (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 324)))) (N (N (N (Z) (L 24)) (N (L 24) (L 288))) (N (N (L 24) (L 268)) (N (L 268) (L 1754))))) (N (N (N (N (Z) (L 24)) (N (L 24) (L 288))) (N (N (L 24) (L 268)) (N (L 268) (L 1754)))) (N (N (N (L 24) (L 246)) (N (L 246) (L 1531))) (N (N (L 232) (L 1438)) (N (L 1630) (L 8555)))))) (N (N (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 296)) (N (L 268) (L 1812)))) (N (N (N (L 24) (L 272)) (N (L 246) (L 1578))) (N (N (L 232) (L 1466)) (N (L 1400) (L 8495))))) (N (N (N (N (L 24) (L 272)) (N (L 246) (L 1578))) (N (N (L 232) (L 1466)) (N (L 1400) (L 8495)))) (N (N (N (L 214) (L 1294)) (N (L 1238) (L 7425))) (N (N (L 1140) (L 6933)) (N (L 6654) (L 35960))))))))) (N (N (N (N (N (N (Z) (N (Z) (N (Z) (L 24)))) (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 288))))) (N (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 288)))) (N (N (N (Z) (L 24)) (N (L 24) (L 288))) (N (N (L 24) (L 288)) (N (L 288) (L 1956)))))) (N (N (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 296)))) (N (N (N (Z) (L 24)) (N (L 24) (L 296))) (N (N (L 24) (L 296)) (N (L 272) (L 1974))))) (N (N (N (N (Z) (L 24)) (N (L 24) (L 268))) (N (N (L 24) (L 268)) (N (L 246) (L 1701)))) (N (N (N (L 24) (L 268)) (N (L 246) (L 1701))) (N (N (L 246) (L 1701)) (N (L 1519) (L 8630))))))) (N (N (N (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 324)))) (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 296)) (N (L 296) (L 2054))))) (N (N (N (N (Z) (L 24)) (N (L 24) (L 288))) (N (N (L 24) (L 268)) (N (L 268) (L 1754)))) (N (N (N (L 24) (L 268)) (N (L 268) (L 1754))) (N (N (L 246) (L 1560)) (N (L 1701) (L 8936)))))) (N (N (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 296)) (N (L 268) (L 1812)))) (N (N (N (L 24) (L 296)) (N (L 268) (L 1812))) (N (N (L 246) (L 1596)) (N (L 1466) (L 8883))))) (N (N (N (N (L 24) (L 272)) (N (L 246) (L 1578))) (N (N (L 226) (L 1394)) (N (L 1277) (L 7617)))) (N (N (N (L 232) (L 1466)) (N (L 1400) (L 8495))) (N (N (L 1238) (L 7477)) (N (L 7006) (L 37716)))))))) (N (N (N (N (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 324)))) (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 324)) (N (L 324) (L 2364))))) (N (N (N (N (Z) (L 24)) (N (L 24) (L 288))) (N (N (L 24) (L 288)) (N (L 288) (L 1947)))) (N (N (N (L 24) (L 268)) (N (L 268) (L 1754))) (N (N (L 268) (L 1754)) (N (L 1754) (L 9151)))))) (N (N (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 324)) (N (L 288) (L 2031)))) (N (N (N (L 24) (L 296)) (N (L 268) (L 1812))) (N (N (L 268) (L 1812)) (N (L 1578) (L 9187))))) (N (N (N (N (L 24) (L 272)) (N (L 246) (L 1578))) (N (N (L 246) (L 1578)) (N (L 1366) (L 7789)))) (N (N (N (L 232) (L 1466)) (N (L 1277) (L 7284))) (N (N (L 1400) (L 8495)) (N (L 7412) (L 38860))))))) (N (N (N (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 324)) (N (L 324) (L 2358)))) (N (N (N (L 24) (L 296)) (N (L 296) (L 2031))) (N (N (L 268) (L 1812)) (N (L 1812) (L 9489))))) (N (N (N (N (L 24) (L 272)) (N (L 272) (L 1753))) (N (N (L 246) (L 1578)) (N (L 1578) (L 8003)))) (N (N (N (L 232) (L 1466)) (N (L 1466) (L 7392))) (N (N (L 1400) (L 7226)) (N (L 8495) (L 39783)))))) (N (N (N (N (N (L 24) (L 272)) (N (L 272) (L 2148))) (N (N (L 246) (L 1858)) (N (L 1578) (L 8294)))) (N (N (N (L 232) (L 1712)) (N (L 1466) (L 7622))) (N (N (L 1400) (L 7358)) (N (L 7194) (L 39504))))) (N (N (N (N (L 214) (L 1514)) (N (L 1294) (L 6545))) (N (N (L 1238) (L 6332)) (N (L 6199) (L 33982)))) (N (N (N (L 1140) (L 5770)) (N (L 5747) (L 31579))) (N (N (L 5434) (L 30484)) (N (L 30294) (L 151977)))))))))) (N (N (N (N (N (N (N (Z) (N (Z) (N (Z) (L 24)))) (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 288))))) (N (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 288)))) (N (N (N (Z) (L 24)) (N (L 24) (L 288))) (N (N (L 24) (L 288)) (N (L 288) (L 1956)))))) (N (N (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 296)))) (N (N (N (Z) (L 24)) (N (L 24) (L 296))) (N (N (L 24) (L 296)) (N (L 272) (L 1974))))) (N (N (N (N (Z) (L 24)) (N (L 24) (L 296))) (N (N (L 24) (L 296)) (N (L 272) (L 1974)))) (N (N (N (L 24) (L 296)) (N (L 272) (L 1974))) (N (N (L 272) (L 1974)) (N (L 1764) (L 10278))))))) (N (N (N (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 324)))) (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 296)) (N (L 296) (L 2054))))) (N (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 296)) (N (L 296) (L 2054)))) (N (N (N (L 24) (L 296)) (N (L 296) (L 2054))) (N (N (L 272) (L 1818)) (N (L 1974) (L 10686)))))) (N (N (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 296)) (N (L 268) (L 1812)))) (N (N (N (L 24) (L 296)) (N (L 268) (L 1812))) (N (N (L 246) (L 1596)) (N (L 1466) (L 8883))))) (N (N (N (N (L 24) (L 296)) (N (L 268) (L 1812))) (N (N (L 246) (L 1596)) (N (L 1466) (L 8883)))) (N (N (N (L 246) (L 1596)) (N (L 1466) (L 8883))) (N (N (L 1294) (L 7803)) (N (L 7244) (L 38972)))))))) (N (N (N (N (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 324)))) (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 324)) (N (L 324) (L 2364))))) (N (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 324)) (N (L 324) (L 2364)))) (N (N (N (L 24) (L 296)) (N (L 296) (L 2054))) (N (N (L 296) (L 2054)) (N (L 2054) (L 11060)))))) (N (N (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 324)) (N (L 288) (L 2031)))) (N (N (N (L 24) (L 296)) (N (L 268) (L 1812))) (N (N (L 268) (L 1812)) (N (L 1578) (L 9187))))) (N (N (N (N (L 24) (L 296)) (N (L 268) (L 1812))) (N (N (L 268) (L 1812)) (N (L 1578) (L 9187)))) (N (N (N (L 246) (L 1596)) (N (L 1394) (L 7986))) (N (N (L 1466) (L 8883)) (N (L 7750) (L 40613))))))) (N (N (N (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 324)) (N (L 324) (L 2358)))) (N (N (N (L 24) (L 296)) (N (L 296) (L 2031))) (N (N (L 268) (L 1812)) (N (L 1812) (L 9489))))) (N (N (N (N (L 24) (L 296)) (N (L 296) (L 2031))) (N (N (L 268) (L 1812)) (N (L 1812) (L 9489)))) (N (N (N (L 246) (L 1596)) (N (L 1596) (L 8158))) (N (N (L 1466) (L 7588)) (N (L 8883) (L 41684)))))) (N (N (N (N (N (L 24) (L 272)) (N (L 272) (L 2148))) (N (N (L 246) (L 1858)) (N (L 1578) (L 8294)))) (N (N (N (L 226) (L 1634)) (N (L 1394) (L 7133))) (N (N (L 1277) (L 6540)) (N (L 6328) (L 34831))))) (N (N (N (N (L 232) (L 1712)) (N (L 1466) (L 7622))) (N (N (L 1400) (L 7358)) (N (L 7194) (L 39504)))) (N (N (N (L 1238) (L 6370)) (N (L 6252) (L 34325))) (N (N (L 5747) (L 32249)) (N (L 31840) (L 159820))))))))) (N (N (N (N (N (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 324)))) (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 324)) (N (L 324) (L 2364))))) (N (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 324)) (N (L 324) (L 2364)))) (N (N (N (L 24) (L 324)) (N (L 324) (L 2364))) (N (N (L 324) (L 2364)) (N (L 2364) (L 13104)))))) (N (N (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 324)) (N (L 288) (L 2031)))) (N (N (N (L 24) (L 324)) (N (L 288) (L 2031))) (N (N (L 288) (L 2031)) (N (L 1753) (L 10433))))) (N (N (N (N (L 24) (L 296)) (N (L 268) (L 1812))) (N (N (L 268) (L 1812)) (N (L 1578) (L 9187)))) (N (N (N (L 268) (L 1812)) (N (L 1578) (L 9187))) (N (N (L 1578) (L 9187)) (N (L 8003) (L 41534))))))) (N (N (N (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 324)) (N (L 324) (L 2358)))) (N (N (N (L 24) (L 324)) (N (L 324) (L 2358))) (N (N (L 288) (L 2031)) (N (L 2031) (L 10901))))) (N (N (N (N (L 24) (L 296)) (N (L 296) (L 2031))) (N (N (L 268) (L 1812)) (N (L 1812) (L 9489)))) (N (N (N (L 268) (L 1812)) (N (L 1812) (L 9489))) (N (N (L 1578) (L 8221)) (N (L 9187) (L 43088)))))) (N (N (N (N (N (L 24) (L 272)) (N (L 272) (L 2148))) (N (N (L 246) (L 1858)) (N (L 1578) (L 8294)))) (N (N (N (L 246) (L 1858)) (N (L 1578) (L 8294))) (N (N (L 1366) (L 7075)) (N (L 6469) (L 35607))))) (N (N (N (N (L 232) (L 1712)) (N (L 1466) (L 7622))) (N (N (L 1277) (L 6533)) (N (L 6046) (L 33156)))) (N (N (N (L 1400) (L 7358)) (N (L 7194) (L 39504))) (N (N (L 6199) (L 34321)) (N (L 32962) (L 164878)))))))) (N (N (N (N (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 324)) (N (L 324) (L 2358)))) (N (N (N (L 24) (L 324)) (N (L 324) (L 2358))) (N (N (L 324) (L 2358)) (N (L 2358) (L 12942))))) (N (N (N (N (L 24) (L 296)) (N (L 296) (L 2031))) (N (N (L 296) (L 2031)) (N (L 2031) (L 10794)))) (N (N (N (L 268) (L 1812)) (N (L 1812) (L 9489))) (N (N (L 1812) (L 9489)) (N (L 9489) (L 44127)))))) (N (N (N (N (N (L 24) (L 272)) (N (L 272) (L 2148))) (N (N (L 272) (L 2148)) (N (L 1753) (L 9400)))) (N (N (N (L 246) (L 1858)) (N (L 1578) (L 8294))) (N (N (L 1578) (L 8294)) (N (L 6998) (L 36559))))) (N (N (N (N (L 232) (L 1712)) (N (L 1466) (L 7622))) (N (N (L 1466) (L 7622)) (N (L 6469) (L 33632)))) (N (N (N (L 1400) (L 7358)) (N (L 6328) (L 33074))) (N (N (L 7194) (L 39504)) (N (L 34734) (L 169247))))))) (N (N (N (N (N (N (L 24) (L 288)) (N (L 288) (L 2364))) (N (N (L 288) (L 2364)) (N (L 2364) (L 12942)))) (N (N (N (L 262) (L 2054)) (N (L 2054) (L 10901))) (N (N (L 1754) (L 9489)) (N (L 9489) (L 44002))))) (N (N (N (N (L 254) (L 1974)) (N (L 1974) (L 10433))) (N (N (L 1701) (L 9187)) (N (L 9187) (L 42600)))) (N (N (N (L 1630) (L 8883)) (N (L 8883) (L 41391))) (N (N (L 8495) (L 40473)) (N (L 47538) (L 210478)))))) (N (N (N (N (N (L 236) (L 1764)) (N (L 1764) (L 11528))) (N (N (L 1519) (L 9707)) (N (L 8003) (L 37797)))) (N (N (N (L 1458) (L 9294)) (N (L 7750) (L 36588))) (N (N (L 7412) (L 35438)) (N (L 34734) (L 180177))))) (N (N (N (N (L 1369) (L 8649)) (N (L 7244) (L 33998))) (N (N (L 7006) (L 33331)) (N (L 32962) (L 170851)))) (N (N (N (L 6654) (L 31720)) (N (L 31840) (L 165566))) (N (N (L 30294) (L 160751)) (N (L 160588) (L 769741))))))))))) (N (N (N (N (N (N (N (N (Z) (N (Z) (N (Z) (L 24)))) (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 288))))) (N (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 288)))) (N (N (N (Z) (L 24)) (N (L 24) (L 288))) (N (N (L 24) (L 288)) (N (L 288) (L 1956)))))) (N (N (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 296)))) (N (N (N (Z) (L 24)) (N (L 24) (L 296))) (N (N (L 24) (L 296)) (N (L 272) (L 1974))))) (N (N (N (N (Z) (L 24)) (N (L 24) (L 296))) (N (N (L 24) (L 296)) (N (L 272) (L 1974)))) (N (N (N (L 24) (L 296)) (N (L 272) (L 1974))) (N (N (L 272) (L 1974)) (N (L 1764) (L 10278))))))) (N (N (N (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 324)))) (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 296)) (N (L 296) (L 2054))))) (N (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 296)) (N (L 296) (L 2054)))) (N (N (N (L 24) (L 296)) (N (L 296) (L 2054))) (N (N (L 272) (L 1818)) (N (L 1974) (L 10686)))))) (N (N (N (N (N (Z) (L 24)) (N (L 24) (L 360))) (N (N (L 24) (L 324)) (N (L 296) (L 2120)))) (N (N (N (L 24) (L 324)) (N (L 296) (L 2120))) (N (N (L 272) (L 1858)) (N (L 1712) (L 10626))))) (N (N (N (N (L 24) (L 324)) (N (L 296) (L 2120))) (N (N (L 272) (L 1858)) (N (L 1712) (L 10626)))) (N (N (N (L 272) (L 1858)) (N (L 1712) (L 10626))) (N (N (L 1514) (L 9307)) (N (L 8649) (L 47266)))))))) (N (N (N (N (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 324)))) (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 324)) (N (L 324) (L 2364))))) (N (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 324)) (N (L 324) (L 2364)))) (N (N (N (L 24) (L 296)) (N (L 296) (L 2054))) (N (N (L 296) (L 2054)) (N (L 2054) (L 11060)))))) (N (N (N (N (N (Z) (L 24)) (N (L 24) (L 360))) (N (N (L 24) (L 360)) (N (L 324) (L 2460)))) (N (N (N (L 24) (L 324)) (N (L 296) (L 2120))) (N (N (L 296) (L 2120)) (N (L 1858) (L 11113))))) (N (N (N (N (L 24) (L 324)) (N (L 296) (L 2120))) (N (N (L 296) (L 2120)) (N (L 1858) (L 11113)))) (N (N (N (L 272) (L 1858)) (N (L 1634) (L 9573))) (N (N (L 1712) (L 10626)) (N (L 9294) (L 49497))))))) (N (N (N (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 324)) (N (L 324) (L 2358)))) (N (N (N (L 24) (L 296)) (N (L 296) (L 2031))) (N (N (L 268) (L 1812)) (N (L 1812) (L 9489))))) (N (N (N (N (L 24) (L 296)) (N (L 296) (L 2031))) (N (N (L 268) (L 1812)) (N (L 1812) (L 9489)))) (N (N (N (L 246) (L 1596)) (N (L 1596) (L 8158))) (N (N (L 1466) (L 7588)) (N (L 8883) (L 41684)))))) (N (N (N (N (N (L 24) (L 296)) (N (L 296) (L 2460))) (N (N (L 268) (L 2120)) (N (L 1812) (L 9848)))) (N (N (N (L 246) (L 1858)) (N (L 1596) (L 8437))) (N (N (L 1466) (L 7756)) (N (L 7358) (L 41372))))) (N (N (N (N (L 246) (L 1858)) (N (L 1596) (L 8437))) (N (N (L 1466) (L 7756)) (N (L 7358) (L 41372)))) (N (N (N (L 1294) (L 6688)) (N (L 6370) (L 35857))) (N (N (L 5770) (L 33266)) (N (L 31720) (L 163878))))))))) (N (N (N (N (N (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 324)))) (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 324)) (N (L 324) (L 2364))))) (N (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 324)) (N (L 324) (L 2364)))) (N (N (N (L 24) (L 324)) (N (L 324) (L 2364))) (N (N (L 324) (L 2364)) (N (L 2364) (L 13104)))))) (N (N (N (N (N (Z) (L 24)) (N (L 24) (L 360))) (N (N (L 24) (L 360)) (N (L 324) (L 2460)))) (N (N (N (L 24) (L 360)) (N (L 324) (L 2460))) (N (N (L 324) (L 2460)) (N (L 2148) (L 13226))))) (N (N (N (N (L 24) (L 324)) (N (L 296) (L 2120))) (N (N (L 296) (L 2120)) (N (L 1858) (L 11113)))) (N (N (N (L 296) (L 2120)) (N (L 1858) (L 11113))) (N (N (L 1858) (L 11113)) (N (L 9707) (L 51194))))))) (N (N (N (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 324)) (N (L 324) (L 2358)))) (N (N (N (L 24) (L 324)) (N (L 324) (L 2358))) (N (N (L 288) (L 2031)) (N (L 2031) (L 10901))))) (N (N (N (N (L 24) (L 296)) (N (L 296) (L 2031))) (N (N (L 268) (L 1812)) (N (L 1812) (L 9489)))) (N (N (N (L 268) (L 1812)) (N (L 1812) (L 9489))) (N (N (L 1578) (L 8221)) (N (L 9187) (L 43088)))))) (N (N (N (N (N (L 24) (L 296)) (N (L 296) (L 2460))) (N (N (L 268) (L 2120)) (N (L 1812) (L 9848)))) (N (N (N (L 268) (L 2120)) (N (L 1812) (L 9848))) (N (N (L 1578) (L 8437)) (N (L 7622) (L 42790))))) (N (N (N (N (L 246) (L 1858)) (N (L 1596) (L 8437))) (N (N (L 1394) (L 7240)) (N (L 6533) (L 36576)))) (N (N (N (L 1466) (L 7756)) (N (L 7358) (L 41372))) (N (N (L 6332) (L 35893)) (N (L 33331) (L 171251)))))))) (N (N (N (N (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 324)) (N (L 324) (L 2358)))) (N (N (N (L 24) (L 324)) (N (L 324) (L 2358))) (N (N (L 324) (L 2358)) (N (L 2358) (L 12942))))) (N (N (N (N (L 24) (L 296)) (N (L 296) (L 2031))) (N (N (L 296) (L 2031)) (N (L 2031) (L 10794)))) (N (N (N (L 268) (L 1812)) (N (L 1812) (L 9489))) (N (N (L 1812) (L 9489)) (N (L 9489) (L 44127)))))) (N (N (N (N (N (L 24) (L 296)) (N (L 296) (L 2460))) (N (N (L 296) (L 2460)) (N (L 2031) (L 11336)))) (N (N (N (L 268) (L 2120)) (N (L 1812) (L 9848))) (N (N (L 1812) (L 9848)) (N (L 8294) (L 44255))))) (N (N (N (N (L 246) (L 1858)) (N (L 1596) (L 8437))) (N (N (L 1596) (L 8437)) (N (L 7075) (L 37466)))) (N (N (N (L 1466) (L 7756)) (N (L 6540) (L 34852))) (N (N (L 7358) (L 41372)) (N (L 35438) (L 176649))))))) (N (N (N (N (N (N (L 24) (L 288)) (N (L 288) (L 2364))) (N (N (L 288) (L 2364)) (N (L 2364) (L 12942)))) (N (N (N (L 262) (L 2054)) (N (L 2054) (L 10901))) (N (N (L 1754) (L 9489)) (N (L 9489) (L 44002))))) (N (N (N (N (L 242) (L 1818)) (N (L 1818) (L 9311))) (N (N (L 1560) (L 8221)) (N (L 8221) (L 37463)))) (N (N (N (L 1438) (L 7588)) (N (L 7588) (L 34567))) (N (N (L 7226) (L 33744)) (N (L 40473) (L 177054)))))) (N (N (N (N (N (L 254) (L 1974)) (N (L 1974) (L 13226))) (N (N (L 1701) (L 11113)) (N (L 9187) (L 44255)))) (N (N (N (L 1630) (L 10626)) (N (L 8883) (L 42790))) (N (N (L 8495) (L 41372)) (N (L 39504) (L 208912))))) (N (N (N (N (L 1459) (L 9307)) (N (L 7803) (L 37058))) (N (N (L 7477) (L 35893)) (N (L 34321) (L 182337)))) (N (N (N (L 6933) (L 33266)) (N (L 32249) (L 172486))) (N (N (L 30484) (L 166658)) (N (L 160751) (L 792447)))))))))) (N (N (N (N (N (N (N (N (Z) (N (Z) (L 24))) (N (N (Z) (L 24)) (N (L 24) (L 324)))) (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 324)) (N (L 324) (L 2364))))) (N (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 324)) (N (L 324) (L 2364)))) (N (N (N (L 24) (L 324)) (N (L 324) (L 2364))) (N (N (L 324) (L 2364)) (N (L 2364) (L 13104)))))) (N (N (N (N (N (Z) (L 24)) (N (L 24) (L 360))) (N (N (L 24) (L 360)) (N (L 324) (L 2460)))) (N (N (N (L 24) (L 360)) (N (L 324) (L 2460))) (N (N (L 324) (L 2460)) (N (L 2148) (L 13226))))) (N (N (N (N (L 24) (L 360)) (N (L 324) (L 2460))) (N (N (L 324) (L 2460)) (N (L 2148) (L 13226)))) (N (N (N (L 324) (L 2460)) (N (L 2148) (L 13226))) (N (N (L 2148) (L 13226)) (N (L 11528) (L 61882))))))) (N (N (N (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 324)) (N (L 324) (L 2358)))) (N (N (N (L 24) (L 324)) (N (L 324) (L 2358))) (N (N (L 288) (L 2031)) (N (L 2031) (L 10901))))) (N (N (N (N (L 24) (L 324)) (N (L 324) (L 2358))) (N (N (L 288) (L 2031)) (N (L 2031) (L 10901)))) (N (N (N (L 288) (L 2031)) (N (L 2031) (L 10901))) (N (N (L 1753) (L 9311)) (N (L 10433) (L 49607)))))) (N (N (N (N (N (L 24) (L 296)) (N (L 296) (L 2460))) (N (N (L 268) (L 2120)) (N (L 1812) (L 9848)))) (N (N (N (L 268) (L 2120)) (N (L 1812) (L 9848))) (N (N (L 1578) (L 8437)) (N (L 7622) (L 42790))))) (N (N (N (N (L 268) (L 2120)) (N (L 1812) (L 9848))) (N (N (L 1578) (L 8437)) (N (L 7622) (L 42790)))) (N (N (N (L 1578) (L 8437)) (N (L 7622) (L 42790))) (N (N (L 6545) (L 37058)) (N (L 33998) (L 174846)))))))) (N (N (N (N (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 324)) (N (L 324) (L 2358)))) (N (N (N (L 24) (L 324)) (N (L 324) (L 2358))) (N (N (L 324) (L 2358)) (N (L 2358) (L 12942))))) (N (N (N (N (L 24) (L 324)) (N (L 324) (L 2358))) (N (N (L 324) (L 2358)) (N (L 2358) (L 12942)))) (N (N (N (L 288) (L 2031)) (N (L 2031) (L 10901))) (N (N (L 2031) (L 10901)) (N (L 10901) (L 51381)))))) (N (N (N (N (N (L 24) (L 296)) (N (L 296) (L 2460))) (N (N (L 296) (L 2460)) (N (L 2031) (L 11336)))) (N (N (N (L 268) (L 2120)) (N (L 1812) (L 9848))) (N (N (L 1812) (L 9848)) (N (L 8294) (L 44255))))) (N (N (N (N (L 268) (L 2120)) (N (L 1812) (L 9848))) (N (N (L 1812) (L 9848)) (N (L 8294) (L 44255)))) (N (N (N (L 1578) (L 8437)) (N (L 7133) (L 37915))) (N (N (L 7622) (L 42790)) (N (L 36588) (L 182434))))))) (N (N (N (N (N (N (L 24) (L 288)) (N (L 288) (L 2364))) (N (N (L 288) (L 2364)) (N (L 2364) (L 12942)))) (N (N (N (L 262) (L 2054)) (N (L 2054) (L 10901))) (N (N (L 1754) (L 9489)) (N (L 9489) (L 44002))))) (N (N (N (N (L 262) (L 2054)) (N (L 2054) (L 10901))) (N (N (L 1754) (L 9489)) (N (L 9489) (L 44002)))) (N (N (N (L 1531) (L 8158)) (N (L 8158) (L 37436))) (N (N (L 7392) (L 34567)) (N (L 41391) (L 181302)))))) (N (N (N (N (N (L 254) (L 1974)) (N (L 1974) (L 13226))) (N (N (L 1701) (L 11113)) (N (L 9187) (L 44255)))) (N (N (N (L 1501) (L 9573)) (N (L 7986) (L 37915))) (N (N (L 7284) (L 34852)) (N (L 33074) (L 176974))))) (N (N (N (N (L 1630) (L 10626)) (N (L 8883) (L 42790))) (N (N (L 8495) (L 41372)) (N (L 39504) (L 208912)))) (N (N (N (L 7425) (L 35857)) (N (L 34325) (L 182825))) (N (N (L 31579) (L 172486)) (N (L 165566) (L 816324))))))))) (N (N (N (N (N (N (N (N (Z) (L 24)) (N (L 24) (L 324))) (N (N (L 24) (L 324)) (N (L 324) (L 2358)))) (N (N (N (L 24) (L 324)) (N (L 324) (L 2358))) (N (N (L 324) (L 2358)) (N (L 2358) (L 12942))))) (N (N (N (N (L 24) (L 324)) (N (L 324) (L 2358))) (N (N (L 324) (L 2358)) (N (L 2358) (L 12942)))) (N (N (N (L 324) (L 2358)) (N (L 2358) (L 12942))) (N (N (L 2358) (L 12942)) (N (L 12942) (L 61830)))))) (N (N (N (N (N (L 24) (L 296)) (N (L 296) (L 2460))) (N (N (L 296) (L 2460)) (N (L 2031) (L 11336)))) (N (N (N (L 296) (L 2460)) (N (L 2031) (L 11336))) (N (N (L 2031) (L 11336)) (N (L 9400) (L 51104))))) (N (N (N (N (L 268) (L 2120)) (N (L 1812) (L 9848))) (N (N (L 1812) (L 9848)) (N (L 8294) (L 44255)))) (N (N (N (L 1812) (L 9848)) (N (L 8294) (L 44255))) (N (N (L 8294) (L 44255)) (N (L 37797) (L 186408))))))) (N (N (N (N (N (N (L 24) (L 288)) (N (L 288) (L 2364))) (N (N (L 288) (L 2364)) (N (L 2364) (L 12942)))) (N (N (N (L 288) (L 2364)) (N (L 2364) (L 12942))) (N (N (L 1947) (L 10794)) (N (L 10794) (L 50744))))) (N (N (N (N (L 262) (L 2054)) (N (L 2054) (L 10901))) (N (N (L 1754) (L 9489)) (N (L 9489) (L 44002)))) (N (N (N (L 1754) (L 9489)) (N (L 9489) (L 44002))) (N (N (L 8003) (L 37463)) (N (L 42600) (L 186428)))))) (N (N (N (N (N (L 254) (L 1974)) (N (L 1974) (L 13226))) (N (N (L 1701) (L 11113)) (N (L 9187) (L 44255)))) (N (N (N (L 1701) (L 11113)) (N (L 9187) (L 44255))) (N (N (L 7789) (L 37466)) (N (L 33632) (L 180001))))) (N (N (N (N (L 1630) (L 10626)) (N (L 8883) (L 42790))) (N (N (L 7617) (L 36576)) (N (L 33156) (L 176981)))) (N (N (N (L 8495) (L 41372)) (N (L 39504) (L 208912))) (N (N (L 33982) (L 182337)) (N (L 170851) (L 838800)))))))) (N (N (N (N (N (N (N (L 24) (L 288)) (N (L 288) (L 2364))) (N (N (L 288) (L 2364)) (N (L 2364) (L 12942)))) (N (N (N (L 288) (L 2364)) (N (L 2364) (L 12942))) (N (N (L 2364) (L 12942)) (N (L 12942) (L 61254))))) (N (N (N (N (L 262) (L 2054)) (N (L 2054) (L 10901))) (N (N (L 2054) (L 10901)) (N (L 10901) (L 50744)))) (N (N (N (L 1754) (L 9489)) (N (L 9489) (L 44002))) (N (N (L 9489) (L 44002)) (N (L 44002) (L 190797)))))) (N (N (N (N (N (L 254) (L 1974)) (N (L 1974) (L 13226))) (N (N (L 1974) (L 13226)) (N (L 10433) (L 51104)))) (N (N (N (L 1701) (L 11113)) (N (L 9187) (L 44255))) (N (N (L 9187) (L 44255)) (N (L 36559) (L 184992))))) (N (N (N (N (L 1630) (L 10626)) (N (L 8883) (L 42790))) (N (N (L 8883) (L 42790)) (N (L 35607) (L 180001)))) (N (N (N (L 8495) (L 41372)) (N (L 34831) (L 176974))) (N (N (L 39504) (L 208912)) (N (L 180177) (L 861086))))))) (N (N (N (N (N (N (L 252) (L 1956)) (N (L 1956) (L 13104))) (N (N (L 1956) (L 13104)) (N (L 13104) (L 61830)))) (N (N (N (L 1692) (L 11060)) (N (L 11060) (L 51381))) (N (N (L 9151) (L 44127)) (N (L 44127) (L 190797))))) (N (N (N (N (L 1638) (L 10686)) (N (L 10686) (L 49607))) (N (N (L 8936) (L 43088)) (N (L 43088) (L 186428)))) (N (N (N (L 8555) (L 41684)) (N (L 41684) (L 181302))) (N (N (L 39783) (L 177054)) (N (L 210478) (L 888990)))))) (N (N (N (N (N (L 1582) (L 10278)) (N (L 10278) (L 61882))) (N (N (L 8630) (L 51194)) (N (L 41534) (L 186408)))) (N (N (N (L 8349) (L 49497)) (N (L 40613) (L 182434))) (N (N (L 38860) (L 176649)) (N (L 169247) (L 861086))))) (N (N (N (N (L 7994) (L 47266)) (N (L 38972) (L 174846))) (N (N (L 37716) (L 171251)) (N (L 164878) (L 838800)))) (N (N (N (L 35960) (L 163878)) (N (L 159820) (L 816324))) (N (N (L 151977) (L 792447)) (N (L 769741) (L 3657177)))))))))))

def tabT5 : BTree := N (N (N (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 120)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 120))))) (N (N (Z) (N (Z) (N (Z) (L 120)))) (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 1792))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 120))))) (N (N (Z) (N (Z) (N (Z) (L 120)))) (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 1822)))))) (N (N (N (Z) (N (Z) (N (Z) (L 120)))) (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 1818))))) (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 1818)))) (N (N (N (Z) (L 120)) (N (L 120) (L 1818))) (N (N (L 120) (L 1736)) (N (L 1688) (L 15936)))))))) (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 120))))) (N (N (Z) (N (Z) (N (Z) (L 120)))) (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 1854)))))) (N (N (N (Z) (N (Z) (N (Z) (L 120)))) (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 1860))))) (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 1860)))) (N (N (N (Z) (L 120)) (N (L 120) (L 1764))) (N (N (L 120) (L 1818)) (N (L 1736) (L 16381))))))) (N (N (N (N (Z) (N (Z) (N (Z) (L 120)))) (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 1890))))) (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 1890)))) (N (N (N (Z) (L 120)) (N (L 120) (L 1784))) (N (N (L 120) (L 1734)) (N (L 1818) (L 16635)))))) (N (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 1920)))) (N (N (N (Z) (L 120)) (N (L 120) (L 1810))) (N (N (L 120) (L 1750)) (N (L 1708) (L 16555))))) (N (N (N (N (Z) (L 120)) (N (L 120) (L 1810))) (N (N (L 120) (L 1750)) (N (L 1708) (L 16555)))) (N (N (N (L 120) (L 1664)) (N (L 1626) (L 15350))) (N (N (L 1572) (L 14751)) (N (L 14379) (L 112002))))))))) (N (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 120))))) (N (N (Z) (N (Z) (N (Z) (L 120)))) (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 1980)))))) (N (N (N (Z) (N (Z) (N (Z) (L 120)))) (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 1990))))) (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 1860)))) (N (N (N (Z) (L 120)) (N (L 120) (L 1860))) (N (N (L 120) (L 1860)) (N (L 1774) (L 16786))))))) (N (N (N (N (Z) (N (Z) (N (Z) (L 120)))) (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2030))))) (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 1890)))) (N (N (N (Z) (L 120)) (N (L 120) (L 1890))) (N (N (L 120) (L 1800)) (N (L 1860) (L 17159)))))) (N (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 1920)))) (N (N (N (Z) (L 120)) (N (L 120) (L 1920))) (N (N (L 120) (L 1820)) (N (L 1750) (L 17100))))) (N (N (N (N (Z) (L 120)) (N (L 120) (L 1810))) (N (N (L 120) (L 1720)) (N (L 1654) (L 15662)))) (N (N (N (L 120) (L 1750)) (N (L 1708) (L 16555))) (N (N (L 1626) (L 15426)) (N (L 14838) (L 115796)))))))) (N (N (N (N (N (Z) (N (Z) (N (Z) (L 120)))) (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2160))))) (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 1980)))) (N (N (N (Z) (L 120)) (N (L 120) (L 1890))) (N (N (L 120) (L 1890)) (N (L 1890) (L 17451)))))) (N (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2020)))) (N (N (N (Z) (L 120)) (N (L 120) (L 1920))) (N (N (L 120) (L 1920)) (N (L 1810) (L 17522))))) (N (N (N (N (Z) (L 120)) (N (L 120) (L 1810))) (N (N (L 120) (L 1810)) (N (L 1704) (L 15930)))) (N (N (N (L 120) (L 1750)) (N (L 1654) (L 15289))) (N (N (L 1708) (L 16555)) (N (L 15344) (L 118249))))))) (N (N (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2160)))) (N (N (N (Z) (L 120)) (N (L 120) (L 2020))) (N (N (L 120) (L 1920)) (N (L 1920) (L 17929))))) (N (N (N (N (Z) (L 120)) (N (L 120) (L 1900))) (N (N (L 120) (L 1810)) (N (L 1810) (L 16256)))) (N (N (N (L 120) (L 1750)) (N (L 1750) (L 15475))) (N (N (L 1708) (L 15210)) (N (L 16555) (L 120224)))))) (N (N (N (N (N (Z) (L 120)) (N (L 120) (L 2080))) (N (N (L 120) (L 1950)) (N (L 1810) (L 16657)))) (N (N (N (L 120) (L 1880)) (N (L 1750) (L 15809))) (N (N (L 1708) (L 15410)) (N (L 14972) (L 119568))))) (N (N (N (N (L 120) (L 1790)) (N (L 1664) (L 14541))) (N (N (L 1626) (L 14204)) (N (L 13807) (L 108676)))) (N (N (N (L 1572) (L 13502)) (N (L 13229) (L 103632))) (N (N (L 12792) (L 101137)) (N (L 99464) (L 690901)))))))))) (N (N (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 120))))) (N (N (Z) (N (Z) (N (Z) (L 120)))) (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 1980)))))) (N (N (N (Z) (N (Z) (N (Z) (L 120)))) (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 1990))))) (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 1990)))) (N (N (N (Z) (L 120)) (N (L 120) (L 1990))) (N (N (L 120) (L 1990)) (N (L 1900) (L 18662))))))) (N (N (N (N (Z) (N (Z) (N (Z) (L 120)))) (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2030))))) (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2030)))) (N (N (N (Z) (L 120)) (N (L 120) (L 2030))) (N (N (L 120) (L 1930)) (N (L 1990) (L 19122)))))) (N (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 1920)))) (N (N (N (Z) (L 120)) (N (L 120) (L 1920))) (N (N (L 120) (L 1820)) (N (L 1750) (L 17100))))) (N (N (N (N (Z) (L 120)) (N (L 120) (L 1920))) (N (N (L 120) (L 1820)) (N (L 1750) (L 17100)))) (N (N (N (L 120) (L 1820)) (N (L 1750) (L 17100))) (N (N (L 1664) (L 15903)) (N (L 15219) (L 118972)))))))) (N (N (N (N (N (Z) (N (Z) (N (Z) (L 120)))) (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2160))))) (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2160)))) (N (N (N (Z) (L 120)) (N (L 120) (L 2030))) (N (N (L 120) (L 2030)) (N (L 2030) (L 19584)))))) (N (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2020)))) (N (N (N (Z) (L 120)) (N (L 120) (L 1920))) (N (N (L 120) (L 1920)) (N (L 1810) (L 17522))))) (N (N (N (N (Z) (L 120)) (N (L 120) (L 1920))) (N (N (L 120) (L 1920)) (N (L 1810) (L 17522)))) (N (N (N (L 120) (L 1820)) (N (L 1720) (L 16197))) (N (N (L 1750) (L 17100)) (N (L 15844) (L 122460))))))) (N (N (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2160)))) (N (N (N (Z) (L 120)) (N (L 120) (L 2020))) (N (N (L 120) (L 1920)) (N (L 1920) (L 17929))))) (N (N (N (N (Z) (L 120)) (N (L 120) (L 2020))) (N (N (L 120) (L 1920)) (N (L 1920) (L 17929)))) (N (N (N (L 120) (L 1820)) (N (L 1820) (L 16451))) (N (N (L 1750) (L 15740)) (N (L 17100) (L 124741)))))) (N (N (N (N (N (Z) (L 120)) (N (L 120) (L 2080))) (N (N (L 120) (L 1950)) (N (L 1810) (L 16657)))) (N (N (N (L 120) (L 1850)) (N (L 1720) (L 15311))) (N (N (L 1654) (L 14541)) (N (L 14085) (L 111068))))) (N (N (N (N (L 120) (L 1880)) (N (L 1750) (L 15809))) (N (N (L 1708) (L 15410)) (N (L 14972) (L 119568)))) (N (N (N (L 1626) (L 14256)) (N (L 13882) (L 109506))) (N (N (L 13229) (L 105057)) (N (L 102977) (L 717010))))))))) (N (N (N (N (N (N (Z) (N (Z) (N (Z) (L 120)))) (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2160))))) (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2160)))) (N (N (N (Z) (L 120)) (N (L 120) (L 2160))) (N (N (L 120) (L 2160)) (N (L 2160) (L 21660)))))) (N (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2020)))) (N (N (N (Z) (L 120)) (N (L 120) (L 2020))) (N (N (L 120) (L 2020)) (N (L 1900) (L 18902))))) (N (N (N (N (Z) (L 120)) (N (L 120) (L 1920))) (N (N (L 120) (L 1920)) (N (L 1810) (L 17522)))) (N (N (N (L 120) (L 1920)) (N (L 1810) (L 17522))) (N (N (L 1810) (L 17522)) (N (L 16204) (L 124738))))))) (N (N (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2160)))) (N (N (N (Z) (L 120)) (N (L 120) (L 2160))) (N (N (L 120) (L 2020)) (N (L 2020) (L 19482))))) (N (N (N (N (Z) (L 120)) (N (L 120) (L 2020))) (N (N (L 120) (L 1920)) (N (L 1920) (L 17929)))) (N (N (N (L 120) (L 1920)) (N (L 1920) (L 17929))) (N (N (L 1810) (L 16533)) (N (L 17522) (L 128039)))))) (N (N (N (N (N (Z) (L 120)) (N (L 120) (L 2080))) (N (N (L 120) (L 1950)) (N (L 1810) (L 16657)))) (N (N (N (L 120) (L 1950)) (N (L 1810) (L 16657))) (N (N (L 1704) (L 15232)) (N (L 14334) (L 113151))))) (N (N (N (N (L 120) (L 1880)) (N (L 1750) (L 15809))) (N (N (L 1654) (L 14537)) (N (L 13736) (L 107684)))) (N (N (N (L 1708) (L 15410)) (N (L 14972) (L 119568))) (N (N (L 13807) (L 109504)) (N (L 105503) (L 733763)))))))) (N (N (N (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2160)))) (N (N (N (Z) (L 120)) (N (L 120) (L 2160))) (N (N (L 120) (L 2160)) (N (L 2160) (L 21600))))) (N (N (N (N (Z) (L 120)) (N (L 120) (L 2020))) (N (N (L 120) (L 2020)) (N (L 2020) (L 19342)))) (N (N (N (L 120) (L 1920)) (N (L 1920) (L 17929))) (N (N (L 1920) (L 17929)) (N (L 17929) (L 130491)))))) (N (N (N (N (N (Z) (L 120)) (N (L 120) (L 2080))) (N (N (L 120) (L 2080)) (N (L 1900) (L 17980)))) (N (N (N (L 120) (L 1950)) (N (L 1810) (L 16657))) (N (N (L 1810) (L 16657)) (N (L 15072) (L 115795))))) (N (N (N (N (L 120) (L 1880)) (N (L 1750) (L 15809))) (N (N (L 1750) (L 15809)) (N (L 14334) (L 109196)))) (N (N (N (L 1708) (L 15410)) (N (L 14085) (L 107586))) (N (N (L 14972) (L 119568)) (N (L 109471) (L 748559))))))) (N (N (N (N (N (N (Z) (L 120)) (N (L 120) (L 2160))) (N (N (L 120) (L 2160)) (N (L 2160) (L 21600)))) (N (N (N (L 120) (L 2030)) (N (L 2030) (L 19482))) (N (N (L 1890) (L 17929)) (N (L 17929) (L 130716))))) (N (N (N (N (L 120) (L 1990)) (N (L 1990) (L 18902))) (N (N (L 1860) (L 17522)) (N (L 17522) (L 127351)))) (N (N (N (L 1818) (L 17100)) (N (L 17100) (L 124370))) (N (N (L 16555) (L 122083)) (N (L 135066) (L 874020)))))) (N (N (N (N (N (L 120) (L 1900)) (N (L 1900) (L 20220))) (N (N (L 1774) (L 18239)) (N (L 16204) (L 118577)))) (N (N (N (L 1736) (L 17706)) (N (L 15844) (L 115603))) (N (N (L 15344) (L 112626)) (N (L 109471) (L 784502))))) (N (N (N (N (L 1688) (L 16973)) (N (L 15219) (L 110064))) (N (N (L 14838) (L 108107)) (N (L 105503) (L 754041)))) (N (N (N (L 14379) (L 104550)) (N (L 102977) (L 736593))) (N (N (L 99464) (L 720362)) (N (L 711144) (L 4617277))))))))))) (N (N (N (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 120))))) (N (N (Z) (N (Z) (N (Z) (L 120)))) (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 1980)))))) (N (N (N (Z) (N (Z) (N (Z) (L 120)))) (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 1990))))) (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 1990)))) (N (N (N (Z) (L 120)) (N (L 120) (L 1990))) (N (N (L 120) (L 1990)) (N (L 1900) (L 18662))))))) (N (N (N (N (Z) (N (Z) (N (Z) (L 120)))) (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2030))))) (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2030)))) (N (N (N (Z) (L 120)) (N (L 120) (L 2030))) (N (N (L 120) (L 1930)) (N (L 1990) (L 19122)))))) (N (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2060)))) (N (N (N (Z) (L 120)) (N (L 120) (L 2060))) (N (N (L 120) (L 1950)) (N (L 1880) (L 19058))))) (N (N (N (N (Z) (L 120)) (N (L 120) (L 2060))) (N (N (L 120) (L 1950)) (N (L 1880) (L 19058)))) (N (N (N (L 120) (L 1950)) (N (L 1880) (L 19058))) (N (N (L 1790) (L 17711)) (N (L 16973) (L 135586)))))))) (N (N (N (N (N (Z) (N (Z) (N (Z) (L 120)))) (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2160))))) (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2160)))) (N (N (N (Z) (L 120)) (N (L 120) (L 2030))) (N (N (L 120) (L 2030)) (N (L 2030) (L 19584)))))) (N (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2200)))) (N (N (N (Z) (L 120)) (N (L 120) (L 2060))) (N (N (L 120) (L 2060)) (N (L 1950) (L 19665))))) (N (N (N (N (Z) (L 120)) (N (L 120) (L 2060))) (N (N (L 120) (L 2060)) (N (L 1950) (L 19665)))) (N (N (N (L 120) (L 1950)) (N (L 1850) (L 18089))) (N (N (L 1880) (L 19058)) (N (L 17706) (L 140031))))))) (N (N (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2160)))) (N (N (N (Z) (L 120)) (N (L 120) (L 2020))) (N (N (L 120) (L 1920)) (N (L 1920) (L 17929))))) (N (N (N (N (Z) (L 120)) (N (L 120) (L 2020))) (N (N (L 120) (L 1920)) (N (L 1920) (L 17929)))) (N (N (N (L 120) (L 1820)) (N (L 1820) (L 16451))) (N (N (L 1750) (L 15740)) (N (L 17100) (L 124741)))))) (N (N (N (N (N (Z) (L 120)) (N (L 120) (L 2200))) (N (N (L 120) (L 2060)) (N (L 1920) (L 18366)))) (N (N (N (L 120) (L 1950)) (N (L 1820) (L 16813))) (N (N (L 1750) (L 15960)) (N (L 15410) (L 124043))))) (N (N (N (N (L 120) (L 1950)) (N (L 1820) (L 16813))) (N (N (L 1750) (L 15960)) (N (L 15410) (L 124043)))) (N (N (N (L 1664) (L 14730)) (N (L 14256) (L 113327))) (N (N (L 13502) (L 107920)) (N (L 104550) (L 735228))))))))) (N (N (N (N (N (N (Z) (N (Z) (N (Z) (L 120)))) (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2160))))) (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2160)))) (N (N (N (Z) (L 120)) (N (L 120) (L 2160))) (N (N (L 120) (L 2160)) (N (L 2160) (L 21660)))))) (N (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2200)))) (N (N (N (Z) (L 120)) (N (L 120) (L 2200))) (N (N (L 120) (L 2200)) (N (L 2080) (L 21810))))) (N (N (N (N (Z) (L 120)) (N (L 120) (L 2060))) (N (N (L 120) (L 2060)) (N (L 1950) (L 19665)))) (N (N (N (L 120) (L 2060)) (N (L 1950) (L 19665))) (N (N (L 1950) (L 19665)) (N (L 18239) (L 143866))))))) (N (N (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2160)))) (N (N (N (Z) (L 120)) (N (L 120) (L 2160))) (N (N (L 120) (L 2020)) (N (L 2020) (L 19482))))) (N (N (N (N (Z) (L 120)) (N (L 120) (L 2020))) (N (N (L 120) (L 1920)) (N (L 1920) (L 17929)))) (N (N (N (L 120) (L 1920)) (N (L 1920) (L 17929))) (N (N (L 1810) (L 16533)) (N (L 17522) (L 128039)))))) (N (N (N (N (N (Z) (L 120)) (N (L 120) (L 2200))) (N (N (L 120) (L 2060)) (N (L 1920) (L 18366)))) (N (N (N (L 120) (L 2060)) (N (L 1920) (L 18366))) (N (N (L 1810) (L 16813)) (N (L 15809) (L 127485))))) (N (N (N (N (L 120) (L 1950)) (N (L 1820) (L 16813))) (N (N (L 1720) (L 15450)) (N (L 14537) (L 115377)))) (N (N (N (L 1750) (L 15960)) (N (L 15410) (L 124043))) (N (N (L 14204) (L 113482)) (N (L 108107) (L 759401)))))))) (N (N (N (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2160)))) (N (N (N (Z) (L 120)) (N (L 120) (L 2160))) (N (N (L 120) (L 2160)) (N (L 2160) (L 21600))))) (N (N (N (N (Z) (L 120)) (N (L 120) (L 2020))) (N (N (L 120) (L 2020)) (N (L 2020) (L 19342)))) (N (N (N (L 120) (L 1920)) (N (L 1920) (L 17929))) (N (N (L 1920) (L 17929)) (N (L 17929) (L 130491)))))) (N (N (N (N (N (Z) (L 120)) (N (L 120) (L 2200))) (N (N (L 120) (L 2200)) (N (L 2020) (L 19956)))) (N (N (N (L 120) (L 2060)) (N (L 1920) (L 18366))) (N (N (L 1920) (L 18366)) (N (L 16657) (L 131016))))) (N (N (N (N (L 120) (L 1950)) (N (L 1820) (L 16813))) (N (N (L 1820) (L 16813)) (N (L 15232) (L 117641)))) (N (N (N (L 1750) (L 15960)) (N (L 14541) (L 111947))) (N (N (L 15410) (L 124043)) (N (L 112626) (L 777236))))))) (N (N (N (N (N (N (Z) (L 120)) (N (L 120) (L 2160))) (N (N (L 120) (L 2160)) (N (L 2160) (L 21600)))) (N (N (N (L 120) (L 2030)) (N (L 2030) (L 19482))) (N (N (L 1890) (L 17929)) (N (L 17929) (L 130716))))) (N (N (N (N (L 120) (L 1930)) (N (L 1930) (L 17846))) (N (N (L 1800) (L 16533)) (N (L 16533) (L 117946)))) (N (N (N (L 1734) (L 15740)) (N (L 15740) (L 111586))) (N (N (L 15210) (L 109436)) (N (L 122083) (L 778063)))))) (N (N (N (N (N (L 120) (L 1990)) (N (L 1990) (L 21810))) (N (N (L 1860) (L 19665)) (N (L 17522) (L 131016)))) (N (N (N (L 1818) (L 19058)) (N (L 17100) (L 127485))) (N (N (L 16555) (L 124043)) (N (L 119568) (L 869050))))) (N (N (N (N (L 1736) (L 17711)) (N (L 15903) (L 116378))) (N (N (L 15426) (L 113482)) (N (L 109504) (L 791403)))) (N (N (N (L 14751) (L 107920)) (N (L 105057) (L 759853))) (N (N (L 101137) (L 740668)) (N (L 720362) (L 4735967)))))))))) (N (N (N (N (N (N (N (Z) (N (Z) (N (Z) (L 120)))) (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2160))))) (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2160)))) (N (N (N (Z) (L 120)) (N (L 120) (L 2160))) (N (N (L 120) (L 2160)) (N (L 2160) (L 21660)))))) (N (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2200)))) (N (N (N (Z) (L 120)) (N (L 120) (L 2200))) (N (N (L 120) (L 2200)) (N (L 2080) (L 21810))))) (N (N (N (N (Z) (L 120)) (N (L 120) (L 2200))) (N (N (L 120) (L 2200)) (N (L 2080) (L 21810)))) (N (N (N (L 120) (L 2200)) (N (L 2080) (L 21810))) (N (N (L 2080) (L 21810)) (N (L 20220) (L 163362))))))) (N (N (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2160)))) (N (N (N (Z) (L 120)) (N (L 120) (L 2160))) (N (N (L 120) (L 2020)) (N (L 2020) (L 19482))))) (N (N (N (N (Z) (L 120)) (N (L 120) (L 2160))) (N (N (L 120) (L 2020)) (N (L 2020) (L 19482)))) (N (N (N (L 120) (L 2020)) (N (L 2020) (L 19482))) (N (N (L 1900) (L 17846)) (N (L 18902) (L 140718)))))) (N (N (N (N (N (Z) (L 120)) (N (L 120) (L 2200))) (N (N (L 120) (L 2060)) (N (L 1920) (L 18366)))) (N (N (N (L 120) (L 2060)) (N (L 1920) (L 18366))) (N (N (L 1810) (L 16813)) (N (L 15809) (L 127485))))) (N (N (N (N (L 120) (L 2060)) (N (L 1920) (L 18366))) (N (N (L 1810) (L 16813)) (N (L 15809) (L 127485)))) (N (N (N (L 1810) (L 16813)) (N (L 15809) (L 127485))) (N (N (L 14541) (L 116378)) (N (L 110064) (L 773710)))))))) (N (N (N (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2160)))) (N (N (N (Z) (L 120)) (N (L 120) (L 2160))) (N (N (L 120) (L 2160)) (N (L 2160) (L 21600))))) (N (N (N (N (Z) (L 120)) (N (L 120) (L 2160))) (N (N (L 120) (L 2160)) (N (L 2160) (L 21600)))) (N (N (N (L 120) (L 2020)) (N (L 2020) (L 19482))) (N (N (L 2020) (L 19482)) (N (L 19482) (L 144652)))))) (N (N (N (N (N (Z) (L 120)) (N (L 120) (L 2200))) (N (N (L 120) (L 2200)) (N (L 2020) (L 19956)))) (N (N (N (L 120) (L 2060)) (N (L 1920) (L 18366))) (N (N (L 1920) (L 18366)) (N (L 16657) (L 131016))))) (N (N (N (N (L 120) (L 2060)) (N (L 1920) (L 18366))) (N (N (L 1920) (L 18366)) (N (L 16657) (L 131016)))) (N (N (N (L 1810) (L 16813)) (N (L 15311) (L 118722))) (N (N (L 15809) (L 127485)) (N (L 115603) (L 798612))))))) (N (N (N (N (N (N (Z) (L 120)) (N (L 120) (L 2160))) (N (N (L 120) (L 2160)) (N (L 2160) (L 21600)))) (N (N (N (L 120) (L 2030)) (N (L 2030) (L 19482))) (N (N (L 1890) (L 17929)) (N (L 17929) (L 130716))))) (N (N (N (N (L 120) (L 2030)) (N (L 2030) (L 19482))) (N (N (L 1890) (L 17929)) (N (L 17929) (L 130716)))) (N (N (N (L 1784) (L 16451)) (N (L 16451) (L 117800))) (N (N (L 15475) (L 111586)) (N (L 124370) (L 793792)))))) (N (N (N (N (N (L 120) (L 1990)) (N (L 1990) (L 21810))) (N (N (L 1860) (L 19665)) (N (L 17522) (L 131016)))) (N (N (N (L 1764) (L 18089)) (N (L 16197) (L 118722))) (N (N (L 15289) (L 111947)) (N (L 107586) (L 777674))))) (N (N (N (N (L 1818) (L 19058)) (N (L 17100) (L 127485))) (N (N (L 16555) (L 124043)) (N (L 119568) (L 869050)))) (N (N (N (L 15350) (L 113327)) (N (L 109506) (L 793012))) (N (N (L 103632) (L 759853)) (N (L 736593) (L 4847010))))))))) (N (N (N (N (N (N (N (Z) (N (Z) (L 120))) (N (N (Z) (L 120)) (N (L 120) (L 2160)))) (N (N (N (Z) (L 120)) (N (L 120) (L 2160))) (N (N (L 120) (L 2160)) (N (L 2160) (L 21600))))) (N (N (N (N (Z) (L 120)) (N (L 120) (L 2160))) (N (N (L 120) (L 2160)) (N (L 2160) (L 21600)))) (N (N (N (L 120) (L 2160)) (N (L 2160) (L 21600))) (N (N (L 2160) (L 21600)) (N (L 21600) (L 163980)))))) (N (N (N (N (N (Z) (L 120)) (N (L 120) (L 2200))) (N (N (L 120) (L 2200)) (N (L 2020) (L 19956)))) (N (N (N (L 120) (L 2200)) (N (L 2020) (L 19956))) (N (N (L 2020) (L 19956)) (N (L 17980) (L 144122))))) (N (N (N (N (L 120) (L 2060)) (N (L 1920) (L 18366))) (N (N (L 1920) (L 18366)) (N (L 16657) (L 131016)))) (N (N (N (L 1920) (L 18366)) (N (L 16657) (L 131016))) (N (N (L 16657) (L 131016)) (N (L 118577) (L 813936))))))) (N (N (N (N (N (N (Z) (L 120)) (N (L 120) (L 2160))) (N (N (L 120) (L 2160)) (N (L 2160) (L 21600)))) (N (N (N (L 120) (L 2160)) (N (L 2160) (L 21600))) (N (N (L 1980) (L 19342)) (N (L 19342) (L 143742))))) (N (N (N (N (L 120) (L 2030)) (N (L 2030) (L 19482))) (N (N (L 1890) (L 17929)) (N (L 17929) (L 130716)))) (N (N (N (L 1890) (L 17929)) (N (L 17929) (L 130716))) (N (N (L 16256) (L 117946)) (N (L 127351) (L 812639)))))) (N (N (N (N (N (L 120) (L 1990)) (N (L 1990) (L 21810))) (N (N (L 1860) (L 19665)) (N (L 17522) (L 131016)))) (N (N (N (L 1860) (L 19665)) (N (L 17522) (L 131016))) (N (N (L 15930) (L 117641)) (N (L 109196) (L 789701))))) (N (N (N (N (L 1818) (L 19058)) (N (L 17100) (L 127485))) (N (N (L 15662) (L 115377)) (N (L 107684) (L 777646)))) (N (N (N (L 16555) (L 124043)) (N (L 119568) (L 869050))) (N (N (L 108676) (L 791403)) (N (L 754041) (L 4950557)))))))) (N (N (N (N (N (N (N (Z) (L 120)) (N (L 120) (L 2160))) (N (N (L 120) (L 2160)) (N (L 2160) (L 21600)))) (N (N (N (L 120) (L 2160)) (N (L 2160) (L 21600))) (N (N (L 2160) (L 21600)) (N (L 21600) (L 163440))))) (N (N (N (N (L 120) (L 2030)) (N (L 2030) (L 19482))) (N (N (L 2030) (L 19482)) (N (L 19482) (L 143742)))) (N (N (N (L 1890) (L 17929)) (N (L 17929) (L 130716))) (N (N (L 17929) (L 130716)) (N (L 130716) (L 828880)))))) (N (N (N (N (N (L 120) (L 1990)) (N (L 1990) (L 21810))) (N (N (L 1990) (L 21810)) (N (L 18902) (L 144122)))) (N (N (N (L 1860) (L 19665)) (N (L 17522) (L 131016))) (N (N (L 17522) (L 131016)) (N (L 115795) (L 809060))))) (N (N (N (N (L 1818) (L 19058)) (N (L 17100) (L 127485))) (N (N (L 17100) (L 127485)) (N (L 113151) (L 789701)))) (N (N (N (L 16555) (L 124043)) (N (L 111068) (L 777674))) (N (N (L 119568) (L 869050)) (N (L 784502) (L 5054481))))))) (N (N (N (N (N (N (L 120) (L 1980)) (N (L 1980) (L 21660))) (N (N (L 1980) (L 21660)) (N (L 21660) (L 163980)))) (N (N (N (L 1854) (L 19584)) (N (L 19584) (L 144652))) (N (N (L 17451) (L 130491)) (N (L 130491) (L 828880))))) (N (N (N (N (L 1822) (L 19122)) (N (L 19122) (L 140718))) (N (N (L 17159) (L 128039)) (N (L 128039) (L 812639)))) (N (N (N (L 16635) (L 124741)) (N (L 124741) (L 793792))) (N (N (L 120224) (L 778063)) (N (L 874020) (L 5182594)))))) (N (N (N (N (N (L 1792) (L 18662)) (N (L 18662) (L 163362))) (N (N (L 16786) (L 143866)) (N (L 124738) (L 813936)))) (N (N (N (L 16381) (L 140031)) (N (L 122460) (L 798612))) (N (N (L 118249) (L 777236)) (N (L 748559) (L 5054481))))) (N (N (N (N (L 15936) (L 135586)) (N (L 118972) (L 773710))) (N (N (L 115796) (L 759401)) (N (L 733763) (L 4950557)))) (N (N (N (L 112002) (L 735228)) (N (L 717010) (L 4847010))) (N (N (L 690901) (L 4735967)) (N (L 4617277) (L 28828290)))))))))))

def tabT6 : BTree := N (N (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 720))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 720)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 720))))) (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 14652)))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 720)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 720))))) (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 14844))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 720))))) (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 14952)))))) (N (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 14916))))) (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 14916)))) (N (N (N (Z) (L 720)) (N (L 720) (L 14436))) (N (N (L 720) (L 14184)) (N (L 14016) (L 175692))))))))) (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 720)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 720))))) (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15036))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 720))))) (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15192)))))) (N (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15168))))) (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 14592)))) (N (N (N (Z) (L 720)) (N (L 720) (L 14916))) (N (N (L 720) (L 14472)) (N (L 14220) (L 179392)))))))) (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 720))))) (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15324)))))) (N (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15360))))) (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 14724)))) (N (N (N (Z) (L 720)) (N (L 720) (L 14448))) (N (N (L 720) (L 14916)) (N (L 14436) (L 181756))))))) (N (N (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15540))))) (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 14880)))) (N (N (N (Z) (L 720)) (N (L 720) (L 14544))) (N (N (L 720) (L 14412)) (N (L 14916) (L 183654)))))) (N (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15060)))) (N (N (N (Z) (L 720)) (N (L 720) (L 14700))) (N (N (L 720) (L 14508)) (N (L 14256) (L 182980))))) (N (N (N (N (Z) (L 720)) (N (L 720) (L 14184))) (N (N (L 720) (L 14016)) (N (L 13776) (L 173088)))) (N (N (N (L 720) (L 13716)) (N (L 13524) (L 168302))) (N (N (L 13320) (L 165788)) (N (L 163350) (L 1639548)))))))))) (N (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 720)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 720))))) (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15792))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 720))))) (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15972)))))) (N (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15168))))) (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15168)))) (N (N (N (Z) (L 720)) (N (L 720) (L 15168))) (N (N (L 720) (L 14700)) (N (L 14412) (L 182844)))))))) (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 720))))) (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16164)))))) (N (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15360))))) (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15360)))) (N (N (N (Z) (L 720)) (N (L 720) (L 14844))) (N (N (L 720) (L 15168)) (N (L 14676) (L 186180))))))) (N (N (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15540))))) (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15540)))) (N (N (N (Z) (L 720)) (N (L 720) (L 14964))) (N (N (L 720) (L 14664)) (N (L 15168) (L 188346)))))) (N (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15060)))) (N (N (N (Z) (L 720)) (N (L 720) (L 14520))) (N (N (L 720) (L 14184)) (N (L 13932) (L 175822))))) (N (N (N (N (Z) (L 720)) (N (L 720) (L 14700))) (N (N (L 720) (L 14508)) (N (L 14256) (L 182980)))) (N (N (N (L 720) (L 14040)) (N (L 13812) (L 173966))) (N (N (L 13524) (L 169692)) (N (L 166924) (L 1682616))))))))) (N (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 720))))) (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16920)))))) (N (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15900))))) (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15360)))) (N (N (N (Z) (L 720)) (N (L 720) (L 15360))) (N (N (L 720) (L 15360)) (N (L 14844) (L 188604))))))) (N (N (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16140))))) (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15540)))) (N (N (N (Z) (L 720)) (N (L 720) (L 15540))) (N (N (L 720) (L 15000)) (N (L 15360) (L 191736)))))) (N (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15060)))) (N (N (N (Z) (L 720)) (N (L 720) (L 15060))) (N (N (L 720) (L 14484)) (N (L 14064) (L 178158))))) (N (N (N (N (Z) (L 720)) (N (L 720) (L 14700))) (N (N (L 720) (L 14184)) (N (L 13788) (L 172780)))) (N (N (N (L 720) (L 14508)) (N (L 14256) (L 182980))) (N (N (L 13776) (L 173966)) (N (L 169450) (L 1709995)))))))) (N (N (N (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16920))))) (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16080)))) (N (N (N (Z) (L 720)) (N (L 720) (L 15540))) (N (N (L 720) (L 15540)) (N (L 15540) (L 194244)))))) (N (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15600)))) (N (N (N (Z) (L 720)) (N (L 720) (L 15060))) (N (N (L 720) (L 15060)) (N (L 14400) (L 181142))))) (N (N (N (N (Z) (L 720)) (N (L 720) (L 14700))) (N (N (L 720) (L 14700)) (N (L 14064) (L 174612)))) (N (N (N (L 720) (L 14508)) (N (L 13932) (L 172740))) (N (N (L 14256) (L 182980)) (N (L 173388) (L 1734564))))))) (N (N (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16920)))) (N (N (N (Z) (L 720)) (N (L 720) (L 16140))) (N (N (L 720) (L 15540)) (N (L 15540) (L 194760))))) (N (N (N (N (Z) (L 720)) (N (L 720) (L 15900))) (N (N (L 720) (L 15360)) (N (L 15360) (L 191322)))) (N (N (N (L 720) (L 15168)) (N (L 15168) (L 188190))) (N (N (L 14916) (L 185758)) (N (L 196796) (L 1926933)))))) (N (N (N (N (N (Z) (L 720)) (N (L 720) (L 16440))) (N (N (L 720) (L 15684)) (N (L 14844) (L 183914)))) (N (N (N (L 720) (L 15456)) (N (L 14676) (L 180786))) (N (N (L 14436) (L 177534)) (N (L 173388) (L 1792385))))) (N (N (N (N (L 720) (L 15168)) (N (L 14412) (L 175506))) (N (N (L 14220) (L 173220)) (N (L 169450) (L 1743428)))) (N (N (N (L 14016) (L 169722)) (N (L 166924) (L 1715118))) (N (N (L 163350) (L 1688230)) (N (L 1663952) (L 14837101))))))))))) (N (N (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 720)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 720))))) (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15792))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 720))))) (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15972)))))) (N (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15948))))) (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15948)))) (N (N (N (Z) (L 720)) (N (L 720) (L 15948))) (N (N (L 720) (L 15456)) (N (L 15168) (L 198180)))))))) (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 720))))) (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16164)))))) (N (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16200))))) (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16200)))) (N (N (N (Z) (L 720)) (N (L 720) (L 15624))) (N (N (L 720) (L 15948)) (N (L 15456) (L 202194))))))) (N (N (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15540))))) (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15540)))) (N (N (N (Z) (L 720)) (N (L 720) (L 14964))) (N (N (L 720) (L 14664)) (N (L 15168) (L 188346)))))) (N (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15720)))) (N (N (N (Z) (L 720)) (N (L 720) (L 15120))) (N (N (L 720) (L 14760)) (N (L 14508) (L 187654))))) (N (N (N (N (Z) (L 720)) (N (L 720) (L 15120))) (N (N (L 720) (L 14760)) (N (L 14508) (L 187654)))) (N (N (N (L 720) (L 14268)) (N (L 14040) (L 178088))) (N (N (L 13716) (L 173006)) (N (L 169722) (L 1718346))))))))) (N (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 720))))) (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16920)))))) (N (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16980))))) (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16200)))) (N (N (N (Z) (L 720)) (N (L 720) (L 16200))) (N (N (L 720) (L 16200)) (N (L 15684) (L 205968))))))) (N (N (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16140))))) (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15540)))) (N (N (N (Z) (L 720)) (N (L 720) (L 15540))) (N (N (L 720) (L 15000)) (N (L 15360) (L 191736)))))) (N (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15720)))) (N (N (N (Z) (L 720)) (N (L 720) (L 15720))) (N (N (L 720) (L 15120)) (N (L 14700) (L 191244))))) (N (N (N (N (Z) (L 720)) (N (L 720) (L 15120))) (N (N (L 720) (L 14580)) (N (L 14184) (L 180424)))) (N (N (N (L 720) (L 14760)) (N (L 14508) (L 187654))) (N (N (L 14016) (L 178288)) (N (L 173220) (L 1757504)))))))) (N (N (N (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16920))))) (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16080)))) (N (N (N (Z) (L 720)) (N (L 720) (L 15540))) (N (N (L 720) (L 15540)) (N (L 15540) (L 194244)))))) (N (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16320)))) (N (N (N (Z) (L 720)) (N (L 720) (L 15720))) (N (N (L 720) (L 15720)) (N (L 15060) (L 194882))))) (N (N (N (N (Z) (L 720)) (N (L 720) (L 15120))) (N (N (L 720) (L 15120)) (N (L 14484) (L 182850)))) (N (N (N (L 720) (L 14760)) (N (L 14184) (L 177366))) (N (N (L 14508) (L 187654)) (N (L 177534) (L 1786297))))))) (N (N (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16920)))) (N (N (N (Z) (L 720)) (N (L 720) (L 16140))) (N (N (L 720) (L 15540)) (N (L 15540) (L 194760))))) (N (N (N (N (Z) (L 720)) (N (L 720) (L 15540))) (N (N (L 720) (L 15000)) (N (L 15000) (L 183378)))) (N (N (N (L 720) (L 14664)) (N (L 14664) (L 177210))) (N (N (L 14412) (L 174840)) (N (L 185758) (L 1787055)))))) (N (N (N (N (N (Z) (L 720)) (N (L 720) (L 16980))) (N (N (L 720) (L 16200)) (N (L 15360) (L 194882)))) (N (N (N (L 720) (L 15948)) (N (L 15168) (L 191244))) (N (N (L 14916) (L 187654)) (N (L 182980) (L 1918872))))) (N (N (N (N (L 720) (L 15456)) (N (L 14700) (L 181374))) (N (N (L 14472) (L 178288)) (N (L 173966) (L 1803497)))) (N (N (N (L 14184) (L 173006)) (N (L 169692) (L 1753518))) (N (N (L 165788) (L 1722408)) (N (L 1688230) (L 15143925)))))))))) (N (N (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 720))))) (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16920)))))) (N (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16980))))) (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16980)))) (N (N (N (Z) (L 720)) (N (L 720) (L 16980))) (N (N (L 720) (L 16980)) (N (L 16440) (L 222516))))))) (N (N (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16140))))) (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16140)))) (N (N (N (Z) (L 720)) (N (L 720) (L 16140))) (N (N (L 720) (L 15540)) (N (L 15900) (L 203058)))))) (N (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 15720)))) (N (N (N (Z) (L 720)) (N (L 720) (L 15720))) (N (N (L 720) (L 15120)) (N (L 14700) (L 191244))))) (N (N (N (N (Z) (L 720)) (N (L 720) (L 15720))) (N (N (L 720) (L 15120)) (N (L 14700) (L 191244)))) (N (N (N (L 720) (L 15120)) (N (L 14700) (L 191244))) (N (N (L 14184) (L 181374)) (N (L 175506) (L 1783888)))))))) (N (N (N (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16920))))) (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16920)))) (N (N (N (Z) (L 720)) (N (L 720) (L 16140))) (N (N (L 720) (L 16140)) (N (L 16140) (L 206874)))))) (N (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16320)))) (N (N (N (Z) (L 720)) (N (L 720) (L 15720))) (N (N (L 720) (L 15720)) (N (L 15060) (L 194882))))) (N (N (N (N (Z) (L 720)) (N (L 720) (L 15720))) (N (N (L 720) (L 15720)) (N (L 15060) (L 194882)))) (N (N (N (L 720) (L 15120)) (N (L 14520) (L 183974))) (N (N (L 14700) (L 191244)) (N (L 180786) (L 1824072))))))) (N (N (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16920)))) (N (N (N (Z) (L 720)) (N (L 720) (L 16140))) (N (N (L 720) (L 15540)) (N (L 15540) (L 194760))))) (N (N (N (N (Z) (L 720)) (N (L 720) (L 16140))) (N (N (L 720) (L 15540)) (N (L 15540) (L 194760)))) (N (N (N (L 720) (L 14964)) (N (L 14964) (L 183180))) (N (N (L 14544) (L 177210)) (N (L 188190) (L 1814844)))))) (N (N (N (N (N (Z) (L 720)) (N (L 720) (L 16980))) (N (N (L 720) (L 16200)) (N (L 15360) (L 194882)))) (N (N (N (L 720) (L 15624)) (N (L 14844) (L 183974))) (N (N (L 14448) (L 177366)) (N (L 172740) (L 1786623))))) (N (N (N (N (L 720) (L 15948)) (N (L 15168) (L 191244))) (N (N (L 14916) (L 187654)) (N (L 182980) (L 1918872)))) (N (N (N (L 14436) (L 178088)) (N (L 173966) (L 1806168))) (N (N (L 168302) (L 1753518)) (N (L 1715118) (L 15410422))))))))) (N (N (N (N (N (N (Z) (N (Z) (N (Z) (L 720)))) (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16920))))) (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16920)))) (N (N (N (Z) (L 720)) (N (L 720) (L 16920))) (N (N (L 720) (L 16920)) (N (L 16920) (L 223380)))))) (N (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16320)))) (N (N (N (Z) (L 720)) (N (L 720) (L 16320))) (N (N (L 720) (L 16320)) (N (L 15600) (L 206390))))) (N (N (N (N (Z) (L 720)) (N (L 720) (L 15720))) (N (N (L 720) (L 15720)) (N (L 15060) (L 194882)))) (N (N (N (L 720) (L 15720)) (N (L 15060) (L 194882))) (N (N (L 15060) (L 194882)) (N (L 183914) (L 1851620))))))) (N (N (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16920)))) (N (N (N (Z) (L 720)) (N (L 720) (L 16920))) (N (N (L 720) (L 16080)) (N (L 16080) (L 206250))))) (N (N (N (N (Z) (L 720)) (N (L 720) (L 16140))) (N (N (L 720) (L 15540)) (N (L 15540) (L 194760)))) (N (N (N (L 720) (L 15540)) (N (L 15540) (L 194760))) (N (N (L 14880) (L 183378)) (N (L 191322) (L 1847988)))))) (N (N (N (N (N (Z) (L 720)) (N (L 720) (L 16980))) (N (N (L 720) (L 16200)) (N (L 15360) (L 194882)))) (N (N (N (L 720) (L 16200)) (N (L 15360) (L 194882))) (N (N (L 14724) (L 182850)) (N (L 174612) (L 1808630))))) (N (N (N (N (L 720) (L 15948)) (N (L 15168) (L 191244))) (N (N (L 14592) (L 180424)) (N (L 172780) (L 1786570)))) (N (N (N (L 14916) (L 187654)) (N (L 182980) (L 1918872))) (N (N (L 173088) (L 1803497)) (N (L 1743428) (L 15656557)))))))) (N (N (N (N (N (N (Z) (N (Z) (L 720))) (N (N (Z) (L 720)) (N (L 720) (L 16920)))) (N (N (N (Z) (L 720)) (N (L 720) (L 16920))) (N (N (L 720) (L 16920)) (N (L 16920) (L 223200))))) (N (N (N (N (Z) (L 720)) (N (L 720) (L 16140))) (N (N (L 720) (L 16140)) (N (L 16140) (L 206250)))) (N (N (N (L 720) (L 15540)) (N (L 15540) (L 194760))) (N (N (L 15540) (L 194760)) (N (L 194760) (L 1876494)))))) (N (N (N (N (N (Z) (L 720)) (N (L 720) (L 16980))) (N (N (L 720) (L 16980)) (N (L 15900) (L 206390)))) (N (N (N (L 720) (L 16200)) (N (L 15360) (L 194882))) (N (N (L 15360) (L 194882)) (N (L 181142) (L 1843548))))) (N (N (N (N (L 720) (L 15948)) (N (L 15168) (L 191244))) (N (N (L 15168) (L 191244)) (N (L 178158) (L 1808630)))) (N (N (N (L 14916) (L 187654)) (N (L 175822) (L 1786623))) (N (N (L 182980) (L 1918872)) (N (L 1792385) (L 15905376))))))) (N (N (N (N (N (N (Z) (L 720)) (N (L 720) (L 16920))) (N (N (L 720) (L 16920)) (N (L 16920) (L 223380)))) (N (N (N (L 720) (L 16164)) (N (L 16164) (L 206874))) (N (N (L 15324) (L 194244)) (N (L 194244) (L 1876494))))) (N (N (N (N (L 720) (L 15972)) (N (L 15972) (L 203058))) (N (N (L 15192) (L 191736)) (N (L 191736) (L 1847988)))) (N (N (N (L 14952) (L 188346)) (N (L 188346) (L 1814844))) (N (N (L 183654) (L 1787055)) (N (L 1926933) (L 16209402)))))) (N (N (N (N (N (L 720) (L 15792)) (N (L 15792) (L 222516))) (N (N (L 15036) (L 205968)) (N (L 188604) (L 1851620)))) (N (N (N (L 14844) (L 202194)) (N (L 186180) (L 1824072))) (N (N (L 181756) (L 1786297)) (N (L 1734564) (L 15905376))))) (N (N (N (N (L 14652) (L 198180)) (N (L 182844) (L 1783888))) (N (N (L 179392) (L 1757504)) (N (L 1709995) (L 15656557)))) (N (N (N (L 175692) (L 1718346)) (N (L 1682616) (L 15410422))) (N (N (L 1639548) (L 15143925)) (N (L 14837101) (L 122401702)))))))))))

def tabT7 : BTree := N (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 5040)))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 5040))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 5040)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 5040))))) (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 134916))))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 5040))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 5040)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 5040))))) (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 136248)))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 5040)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 5040))))) (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 137088))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 5040))))) (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 137760)))))) (N (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 137508))))) (N (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 134148)))) (N (N (N (Z) (L 5040)) (N (L 5040) (L 132468))) (N (N (L 5040) (L 131544)) (N (L 130464) (L 2101342)))))))))) (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 5040))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 5040)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 5040))))) (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 137592)))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 5040)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 5040))))) (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 138768))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 5040))))) (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 139524)))))) (N (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 135240))))) (N (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 137508)))) (N (N (N (Z) (L 5040)) (N (L 5040) (L 134484))) (N (N (L 5040) (L 132972)) (N (L 131796) (L 2135798))))))))) (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 5040)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 5040))))) (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 139692))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 5040))))) (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 140784)))))) (N (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 136164))))) (N (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 134232)))) (N (N (N (Z) (L 5040)) (N (L 5040) (L 137508))) (N (N (L 5040) (L 134484)) (N (L 132720) (L 2157462)))))))) (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 5040))))) (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 141708)))))) (N (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 137340))))) (N (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 134988)))) (N (N (N (Z) (L 5040)) (N (L 5040) (L 134232))) (N (N (L 5040) (L 137508)) (N (L 134148) (L 2177110))))))) (N (N (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 141960))))) (N (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 140700)))) (N (N (N (Z) (L 5040)) (N (L 5040) (L 139524))) (N (N (L 5040) (L 138600)) (N (L 142128) (L 2321670)))))) (N (N (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 138348)))) (N (N (N (Z) (L 5040)) (N (L 5040) (L 137172))) (N (N (L 5040) (L 135912)) (N (L 134148) (L 2221980))))) (N (N (N (N (Z) (L 5040)) (N (L 5040) (L 135324))) (N (N (L 5040) (L 134400)) (N (L 132720) (L 2183936)))) (N (N (N (L 5040) (L 133140)) (N (L 131796) (L 2161740))) (N (N (L 130464) (L 2140242)) (N (L 2115852) (L 27172025))))))))))) (N (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 5040))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 5040)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 5040))))) (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 142884)))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 5040)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 5040))))) (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 144228))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 5040))))) (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 139524)))))) (N (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 139272))))) (N (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 139272)))) (N (N (N (Z) (L 5040)) (N (L 5040) (L 136080))) (N (N (L 5040) (L 134316)) (N (L 133140) (L 2167848))))))))) (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 5040)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 5040))))) (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 145572))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 5040))))) (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 140784)))))) (N (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 140616))))) (N (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 137004)))) (N (N (N (Z) (L 5040)) (N (L 5040) (L 139272))) (N (N (L 5040) (L 136164)) (N (L 134400) (L 2198566)))))))) (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 5040))))) (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 141708)))))) (N (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 141960))))) (N (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 137928)))) (N (N (N (Z) (L 5040)) (N (L 5040) (L 135996))) (N (N (L 5040) (L 139272)) (N (L 135912) (L 2220964))))))) (N (N (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 141960))))) (N (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 138180)))) (N (N (N (Z) (L 5040)) (N (L 5040) (L 135996))) (N (N (L 5040) (L 135072)) (N (L 138600) (L 2221222)))))) (N (N (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 141960)))) (N (N (N (Z) (L 5040)) (N (L 5040) (L 140616))) (N (N (L 5040) (L 139272)) (N (L 137508) (L 2315216))))) (N (N (N (N (Z) (L 5040)) (N (L 5040) (L 137340))) (N (N (L 5040) (L 136164)) (N (L 134484) (L 2230744)))) (N (N (N (L 5040) (L 134316)) (N (L 132972) (L 2192344))) (N (N (L 131544) (L 2167944)) (N (L 2140242) (L 27589129)))))))))) (N (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 5040)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 5040))))) (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 150864))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 5040))))) (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 144564)))))) (N (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 140616))))) (N (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 140616)))) (N (N (N (Z) (L 5040)) (N (L 5040) (L 140616))) (N (N (L 5040) (L 137340)) (N (L 135324) (L 2221290)))))))) (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 5040))))) (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 145908)))))) (N (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 141960))))) (N (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 141960)))) (N (N (N (Z) (L 5040)) (N (L 5040) (L 138348))) (N (N (L 5040) (L 140616)) (N (L 137172) (L 2252592))))))) (N (N (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 141960))))) (N (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 141960)))) (N (N (N (Z) (L 5040)) (N (L 5040) (L 138096))) (N (N (L 5040) (L 135996)) (N (L 139524) (L 2244456)))))) (N (N (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 141960)))) (N (N (N (Z) (L 5040)) (N (L 5040) (L 138348))) (N (N (L 5040) (L 135996)) (N (L 134232) (L 2221076))))) (N (N (N (N (Z) (L 5040)) (N (L 5040) (L 140616))) (N (N (L 5040) (L 139272)) (N (L 137508) (L 2315216)))) (N (N (N (L 5040) (L 136080)) (N (L 134484) (L 2232900))) (N (N (L 132468) (L 2192344)) (N (L 2161740) (L 27932823))))))))) (N (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 5040))))) (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 151200)))))) (N (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 145740))))) (N (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 141960)))) (N (N (N (Z) (L 5040)) (N (L 5040) (L 141960))) (N (N (L 5040) (L 141960)) (N (L 138348) (L 2275786))))))) (N (N (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 145740))))) (N (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 141960)))) (N (N (N (Z) (L 5040)) (N (L 5040) (L 141960))) (N (N (L 5040) (L 138180)) (N (L 140700) (L 2272044)))))) (N (N (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 141960)))) (N (N (N (Z) (L 5040)) (N (L 5040) (L 141960))) (N (N (L 5040) (L 137928)) (N (L 134988) (L 2239848))))) (N (N (N (N (Z) (L 5040)) (N (L 5040) (L 140616))) (N (N (L 5040) (L 137004)) (N (L 134232) (L 2221052)))) (N (N (N (L 5040) (L 139272)) (N (L 137508) (L 2315216))) (N (N (L 134148) (L 2230744)) (N (L 2183936) (L 28247242)))))))) (N (N (N (N (N (Z) (N (Z) (N (Z) (L 5040)))) (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 151200))))) (N (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 145740)))) (N (N (N (Z) (L 5040)) (N (L 5040) (L 141960))) (N (N (L 5040) (L 141960)) (N (L 141960) (L 2295600)))))) (N (N (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 145740)))) (N (N (N (Z) (L 5040)) (N (L 5040) (L 141960))) (N (N (L 5040) (L 141960)) (N (L 137340) (L 2269312))))) (N (N (N (N (Z) (L 5040)) (N (L 5040) (L 140616))) (N (N (L 5040) (L 140616)) (N (L 136164) (L 2239848)))) (N (N (N (L 5040) (L 139272)) (N (L 135240) (L 2221076))) (N (N (L 137508) (L 2315216)) (N (L 2221980) (L 28566251))))))) (N (N (N (N (N (Z) (N (Z) (L 5040))) (N (N (Z) (L 5040)) (N (L 5040) (L 151200)))) (N (N (N (Z) (L 5040)) (N (L 5040) (L 145908))) (N (N (L 5040) (L 141708)) (N (L 141708) (L 2295600))))) (N (N (N (N (Z) (L 5040)) (N (L 5040) (L 144564))) (N (N (L 5040) (L 140784)) (N (L 140784) (L 2272044)))) (N (N (N (L 5040) (L 139524)) (N (L 139524) (L 2244456))) (N (N (L 137760) (L 2221222)) (N (L 2321670) (L 28954672)))))) (N (N (N (N (N (Z) (L 5040)) (N (L 5040) (L 150864))) (N (N (L 5040) (L 145572)) (N (L 139692) (L 2275786)))) (N (N (N (L 5040) (L 144228)) (N (L 138768) (L 2252592))) (N (N (L 137088) (L 2220964)) (N (L 2177110) (L 28566251))))) (N (N (N (N (L 5040) (L 142884)) (N (L 137592) (L 2221290))) (N (N (L 136248) (L 2198566)) (N (L 2157462) (L 28247242)))) (N (N (N (L 134916) (L 2167848)) (N (L 2135798) (L 27932823))) (N (N (L 2101342) (L 27589129)) (N (L 27172025) (L 303809016)))))))))))

def tabT8 : BTree := N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 40320))))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 40320)))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 40320))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 40320)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 40320))))) (N (N (Z) (N (Z) (N (Z) (L 40320)))) (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1378464)))))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 40320)))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 40320))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 40320)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 40320))))) (N (N (Z) (N (Z) (N (Z) (L 40320)))) (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1389120))))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 40320))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 40320)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 40320))))) (N (N (Z) (N (Z) (N (Z) (L 40320)))) (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1395744)))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 40320)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 40320))))) (N (N (Z) (N (Z) (N (Z) (L 40320)))) (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1401792))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 40320))))) (N (N (Z) (N (Z) (N (Z) (L 40320)))) (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1444128)))))) (N (N (N (Z) (N (Z) (N (Z) (L 40320)))) (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1415232))))) (N (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1403808)))) (N (N (N (Z) (L 40320)) (N (L 40320) (L 1397088))) (N (N (L 40320) (L 1390464)) (N (L 1381824) (L 28423644))))))))))) (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 40320)))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 40320))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 40320)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 40320))))) (N (N (Z) (N (Z) (N (Z) (L 40320)))) (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1399872))))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 40320))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 40320)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 40320))))) (N (N (Z) (N (Z) (N (Z) (L 40320)))) (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1409184)))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 40320)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 40320))))) (N (N (Z) (N (Z) (N (Z) (L 40320)))) (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1415904))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 40320))))) (N (N (Z) (N (Z) (N (Z) (L 40320)))) (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1415904)))))) (N (N (N (Z) (N (Z) (N (Z) (L 40320)))) (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1442112))))) (N (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1417920)))) (N (N (N (Z) (L 40320)) (N (L 40320) (L 1406496))) (N (N (L 40320) (L 1399104)) (N (L 1390464) (L 28709384)))))))))) (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 40320))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 40320)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 40320))))) (N (N (Z) (N (Z) (N (Z) (L 40320)))) (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1416576)))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 40320)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 40320))))) (N (N (Z) (N (Z) (N (Z) (L 40320)))) (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1425984))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 40320))))) (N (N (Z) (N (Z) (N (Z) (L 40320)))) (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1423296)))))) (N (N (N (Z) (N (Z) (N (Z) (L 40320)))) (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1415904))))) (N (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1442112)))) (N (N (N (Z) (L 40320)) (N (L 40320) (L 1418592))) (N (N (L 40320) (L 1406496)) (N (L 1397088) (L 28935580))))))))) (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 40320)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 40320))))) (N (N (Z) (N (Z) (N (Z) (L 40320)))) (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1433376))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 40320))))) (N (N (Z) (N (Z) (N (Z) (L 40320)))) (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1432032)))))) (N (N (N (Z) (N (Z) (N (Z) (L 40320)))) (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1421952))))) (N (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1415904)))) (N (N (N (Z) (L 40320)) (N (L 40320) (L 1442112))) (N (N (L 40320) (L 1417920)) (N (L 1403808) (L 29140608)))))))) (N (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 40320))))) (N (N (Z) (N (Z) (N (Z) (L 40320)))) (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1439424)))))) (N (N (N (Z) (N (Z) (N (Z) (L 40320)))) (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1431360))))) (N (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1421952)))) (N (N (N (Z) (L 40320)) (N (L 40320) (L 1415904))) (N (N (L 40320) (L 1442112)) (N (L 1415232) (L 29348924))))))) (N (N (N (N (Z) (N (Z) (N (Z) (L 40320)))) (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1439424))))) (N (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1432032)))) (N (N (N (Z) (L 40320)) (N (L 40320) (L 1423296))) (N (N (L 40320) (L 1415904)) (N (L 1444128) (L 29602688)))))) (N (N (N (N (Z) (N (Z) (L 40320))) (N (N (Z) (L 40320)) (N (L 40320) (L 1433376)))) (N (N (N (Z) (L 40320)) (N (L 40320) (L 1425984))) (N (N (L 40320) (L 1415904)) (N (L 1401792) (L 29348924))))) (N (N (N (N (Z) (L 40320)) (N (L 40320) (L 1416576))) (N (N (L 40320) (L 1409184)) (N (L 1395744) (L 29140608)))) (N (N (N (L 40320) (L 1399872)) (N (L 1389120) (L 28935580))) (N (N (L 1378464) (L 28709384)) (N (L 28423644) (L 454363336)))))))))))

def tabT9 : BTree := N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 362880)))))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 362880))))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 362880)))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 362880))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 362880)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 362880))))) (N (N (Z) (N (Z) (N (Z) (L 362880)))) (N (N (Z) (N (Z) (L 362880))) (N (N (Z) (L 362880)) (N (L 362880) (L 15812064))))))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 362880))))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 362880)))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 362880))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 362880)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 362880))))) (N (N (Z) (N (Z) (N (Z) (L 362880)))) (N (N (Z) (N (Z) (L 362880))) (N (N (Z) (L 362880)) (N (L 362880) (L 15889824)))))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 362880)))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 362880))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 362880)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 362880))))) (N (N (Z) (N (Z) (N (Z) (L 362880)))) (N (N (Z) (N (Z) (L 362880))) (N (N (Z) (L 362880)) (N (L 362880) (L 15949440))))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 362880))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 362880)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 362880))))) (N (N (Z) (N (Z) (N (Z) (L 362880)))) (N (N (Z) (N (Z) (L 362880))) (N (N (Z) (L 362880)) (N (L 362880) (L 16003008)))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 362880)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 362880))))) (N (N (Z) (N (Z) (N (Z) (L 362880)))) (N (N (Z) (N (Z) (L 362880))) (N (N (Z) (L 362880)) (N (L 362880) (L 16057440))))))) (N (N (N (Z) (N (Z) (N (Z) (N (Z) (L 362880))))) (N (N (Z) (N (Z) (N (Z) (L 362880)))) (N (N (Z) (N (Z) (L 362880))) (N (N (Z) (L 362880)) (N (L 362880) (L 16123968)))))) (N (N (N (Z) (N (Z) (N (Z) (L 362880)))) (N (N (Z) (N (Z) (L 362880))) (N (N (Z) (L 362880)) (N (L 362880) (L 16057440))))) (N (N (N (Z) (N (Z) (L 362880))) (N (N (Z) (L 362880)) (N (L 362880) (L 16003008)))) (N (N (N (Z) (L 362880)) (N (L 362880) (L 15949440))) (N (N (L 362880) (L 15889824)) (N (L 15812064) (L 403166328)))))))))))

def tabT10 : BTree := N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 3628800))))))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 3628800)))))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 3628800))))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 3628800)))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 3628800))))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (N (Z) (L 3628800)))))) (N (N (Z) (N (Z) (N (Z) (N (Z) (L 3628800))))) (N (N (Z) (N (Z) (N (Z) (L 3628800)))) (N (N (Z) (N (Z) (L 3628800))) (N (N (Z) (L 3628800)) (N (L 3628800) (L 195505920)))))))))))

def tabT : ℕ → BTree
  | 0 => tabT0
  | 1 => tabT1
  | 2 => tabT2
  | 3 => tabT3
  | 4 => tabT4
  | 5 => tabT5
  | 6 => tabT6
  | 7 => tabT7
  | 8 => tabT8
  | 9 => tabT9
  | 10 => tabT10
  | _ => Z

end Tables

def checkBase : ℕ → Bool
  | 0 => true
  | u + 1 => ((if compc 0 u then 1 else 0) == bget 11 tabT0 u) && checkBase u

theorem checkBase_ok : checkBase 2048 = true := by
  decide +kernel

theorem D_zero_eq_tabT : ∀ u : Fin 2048, D 0 u = bget 11 (tabT 0) u.val := by
  have h : ∀ m, checkBase m = true → ∀ u < m, (if compc 0 u = true then 1 else 0) = bget 11 tabT0 u := by
    intro m
    induction m with
    | zero => intro _ u hu; omega
    | succ m ih =>
      intro hm u hu
      simp only [checkBase, Bool.and_eq_true, beq_iff_eq] at hm
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hu) with hlt | rfl
      · exact ih hm.2 u hlt
      · exact hm.1
  intro u
  exact h 2048 checkBase_ok u.val u.isLt

def checkStep (k : ℕ) (tk tk1 : BTree) : ℕ → Bool
  | 0 => true
  | u + 1 =>
    let ok :=
      if pcb u < k + 1 then bget 11 tk1 u == 0
      else sumSubsTree u tk == bget 11 tk u + bget 11 tk1 u
    ok && checkStep k tk tk1 u

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checkStep_0 : checkStep 0 tabT0 tabT1 2048 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checkStep_1 : checkStep 1 tabT1 tabT2 2048 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checkStep_2 : checkStep 2 tabT2 tabT3 2048 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checkStep_3 : checkStep 3 tabT3 tabT4 2048 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checkStep_4 : checkStep 4 tabT4 tabT5 2048 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checkStep_5 : checkStep 5 tabT5 tabT6 2048 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checkStep_6 : checkStep 6 tabT6 tabT7 2048 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checkStep_7 : checkStep 7 tabT7 tabT8 2048 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checkStep_8 : checkStep 8 tabT8 tabT9 2048 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checkStep_9 : checkStep 9 tabT9 tabT10 2048 = true := by decide +kernel

theorem checkStep_all (k : ℕ) (hk : k < 10) : checkStep k (tabT k) (tabT (k + 1)) 2048 = true := by
  interval_cases k
  · exact checkStep_0
  · exact checkStep_1
  · exact checkStep_2
  · exact checkStep_3
  · exact checkStep_4
  · exact checkStep_5
  · exact checkStep_6
  · exact checkStep_7
  · exact checkStep_8
  · exact checkStep_9

theorem checkStep_sound (k : ℕ) (tk tk1 : BTree) : ∀ m, checkStep k tk tk1 m = true → ∀ u < m,
    (pcb u < k + 1 → bget 11 tk1 u = 0) ∧
    (¬ pcb u < k + 1 → sumSubsTree u tk = bget 11 tk u + bget 11 tk1 u) := by
  intro m
  induction m with
  | zero => intro _ u hu; omega
  | succ m ih =>
    intro hm u hu
    simp only [checkStep, Bool.and_eq_true] at hm
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hu) with hlt | rfl
    · exact ih hm.2 u hlt
    · have h1 := hm.1
      constructor
      · intro hp
        rw [if_pos hp, beq_iff_eq] at h1
        exact h1
      · intro hp
        rw [if_neg hp, beq_iff_eq] at h1
        exact h1

theorem D_succ_add_D (k : ℕ) (u : Fin 2048) :
    D k u + D (k + 1) u = ∑ w ∈ subs u, if compc w.val u.val = true then D k w else 0 := by
  rw [← Finset.add_sum_erase _ _ (mem_subs_self u), compc_self, if_pos rfl]
  rfl

theorem D_eq_tabT (k : ℕ) (hk : k ≤ 10) : ∀ u : Fin 2048, D k u = bget 11 (tabT k) u.val := by
  induction k with
  | zero => exact D_zero_eq_tabT
  | succ k ih =>
    intro u
    have ih' := ih (by omega)
    have hcs := checkStep_sound k (tabT k) (tabT (k + 1)) 2048 (checkStep_all k (by omega)) u.val u.isLt
    by_cases hp : pcb u.val < k + 1
    · rw [D_eq_zero_of_pcb_lt (k + 1) u hp, hcs.1 hp]
    · have hsum : sumSubsTree u.val (tabT k) = D k u + D (k + 1) u := by
        rw [sumSubsTree_eq_subs, D_succ_add_D]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [ih' w]
      have h2 := hcs.2 hp
      rw [hsum, ih' u] at h2
      omega

theorem stepSum_10_top :
    sumSubsTree (2047 : Fin 2048).val (tabT 10) = bget 11 (tabT 10) (2047 : Fin 2048).val + 39916800 := by
  decide +kernel

theorem D_succ_of_sumSubsTree (k : ℕ) (t : BTree) (ht : ∀ w : Fin 2048, D k w = bget 11 t w.val)
    (u : Fin 2048) (v : ℕ) (hv : sumSubsTree u.val t = bget 11 t u.val + v) :
    D (k + 1) u = v := by
  have hsum : sumSubsTree u.val t = D k u + D (k + 1) u := by
    rw [sumSubsTree_eq_subs, D_succ_add_D]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ht w]
  have hu : D k u = bget 11 t u.val := ht u
  omega

theorem D_top_11 : D 11 2047 = 39916800 :=
  D_succ_of_sumSubsTree 10 (tabT 10) (D_eq_tabT 10 le_rfl) 2047 39916800 stepSum_10_top

theorem D_top_vals :
    D 0 2047 = 0 ∧ D 1 2047 = 10 ∧ D 2 2047 = 3946 ∧ D 3 2047 = 211637 ∧
    D 4 2047 = 3657177 ∧ D 5 2047 = 28828290 ∧ D 6 2047 = 122401702 ∧
    D 7 2047 = 303809016 ∧ D 8 2047 = 454363336 ∧ D 9 2047 = 403166328 ∧
    D 10 2047 = 195505920 ∧ D 11 2047 = 39916800 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, D_top_11⟩
  · rw [D_eq_tabT 0 (by omega)]; decide +kernel
  · rw [D_eq_tabT 1 (by omega)]; decide +kernel
  · rw [D_eq_tabT 2 (by omega)]; decide +kernel
  · rw [D_eq_tabT 3 (by omega)]; decide +kernel
  · rw [D_eq_tabT 4 (by omega)]; decide +kernel
  · rw [D_eq_tabT 5 (by omega)]; decide +kernel
  · rw [D_eq_tabT 6 (by omega)]; decide +kernel
  · rw [D_eq_tabT 7 (by omega)]; decide +kernel
  · rw [D_eq_tabT 8 (by omega)]; decide +kernel
  · rw [D_eq_tabT 9 (by omega)]; decide +kernel
  · rw [D_eq_tabT 10 (by omega)]; decide +kernel

theorem a_formula (n : ℕ) :
    (a n : ℚ) = ∑ k ∈ Finset.range 12, (D k 2047 : ℚ) * (Nat.choose n k : ℚ) := by
  rw [a_eq_G, G_eq_sum_D]
  push_cast
  rfl

/-! ### Forward differences, recurrence, and generating function -/

def fdiff : ℕ → (ℕ → ℚ) → ℕ → ℚ
  | 0, f, n => f n
  | d + 1, f, n => fdiff d f (n + 1) - fdiff d f n

theorem fdiff_succ_eq (d : ℕ) (f : ℕ → ℚ) :
    ∀ n, fdiff (d + 1) f n = fdiff d (fun m => f (m + 1) - f m) n := by
  induction d with
  | zero => intro n; rfl
  | succ d ih =>
    intro n
    change fdiff (d + 1) f (n + 1) - fdiff (d + 1) f n = _
    rw [ih (n + 1), ih n]
    rfl

theorem fdiff_sum {ι : Type*} (s : Finset ι) (d : ℕ) (g : ι → ℕ → ℚ) :
    ∀ n, fdiff d (fun m => ∑ i ∈ s, g i m) n = ∑ i ∈ s, fdiff d (g i) n := by
  induction d with
  | zero => intro n; rfl
  | succ d ih =>
    intro n
    simp only [fdiff, ih, Finset.sum_sub_distrib]

theorem fdiff_const_mul (d : ℕ) (c : ℚ) (f : ℕ → ℚ) :
    ∀ n, fdiff d (fun m => c * f m) n = c * fdiff d f n := by
  induction d with
  | zero => intro n; rfl
  | succ d ih =>
    intro n
    simp only [fdiff, ih]
    ring

theorem fdiff_zero_fun (d n : ℕ) : fdiff d (fun _ => (0 : ℚ)) n = 0 := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih => simp [fdiff, ih]

theorem fdiff_choose_eq_zero : ∀ k d : ℕ, k < d →
    ∀ n, fdiff d (fun m => (Nat.choose m k : ℚ)) n = 0 := by
  intro k
  induction k with
  | zero =>
    intro d hd n
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [fdiff_succ_eq]
    have h0 : (fun m => (Nat.choose (m + 1) 0 : ℚ) - (Nat.choose m 0 : ℚ)) = fun _ => 0 := by
      funext m; simp
    rw [h0]
    exact fdiff_zero_fun d' n
  | succ k ih =>
    intro d hd n
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [fdiff_succ_eq]
    have h1 : (fun m => (Nat.choose (m + 1) (k + 1) : ℚ) - (Nat.choose m (k + 1) : ℚ)) =
        fun m => (Nat.choose m k : ℚ) := by
      funext m
      rw [Nat.choose_succ_succ]
      push_cast
      ring
    rw [h1]
    exact ih d' (by omega) n

theorem fdiff_12_a (m : ℕ) : fdiff 12 (fun n => (a n : ℚ)) m = 0 := by
  have hf : (fun n => (a n : ℚ)) =
      fun n => ∑ k ∈ Finset.range 12, (D k 2047 : ℚ) * (Nat.choose n k : ℚ) :=
    funext a_formula
  rw [hf, fdiff_sum]
  apply Finset.sum_eq_zero
  intro k hk
  rw [fdiff_const_mul, fdiff_choose_eq_zero k 12 (Finset.mem_range.1 hk) m, mul_zero]

theorem fdiff_12_expand (f : ℕ → ℚ) (m : ℕ) :
    fdiff 12 f m =
      f (m + 12) - 12 * f (m + 11) + 66 * f (m + 10) - 220 * f (m + 9) +
      495 * f (m + 8) - 792 * f (m + 7) + 924 * f (m + 6) - 792 * f (m + 5) +
      495 * f (m + 4) - 220 * f (m + 3) + 66 * f (m + 2) - 12 * f (m + 1) + f m := by
  simp only [fdiff]
  ring

theorem recurrence (n : ℕ) (hn : 13 ≤ n) :
    (a n : ℚ) = 12 * a (n - 1) - 66 * a (n - 2) + 220 * a (n - 3) - 495 * a (n - 4) +
      792 * a (n - 5) - 924 * a (n - 6) + 792 * a (n - 7) - 495 * a (n - 8) +
      220 * a (n - 9) - 66 * a (n - 10) + 12 * a (n - 11) - a (n - 12) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
  have h := fdiff_12_a m
  rw [fdiff_12_expand] at h
  simp only [show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega,
    show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega,
    show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega,
    show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega,
    show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega,
    show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
  linarith

theorem a_vals :
    (a 1 : ℚ) = 10 ∧ (a 2 : ℚ) = 3966 ∧ (a 3 : ℚ) = 223505 ∧ (a 4 : ℚ) = 4527441 ∧
    (a 5 : ℚ) = 49270055 ∧ (a 6 : ℚ) = 354521087 ∧ (a 7 : ℚ) = 1901506446 ∧
    (a 8 : ℚ) = 8194431990 ∧ (a 9 : ℚ) = 29822392392 ∧ (a 10 : ℚ) = 94893269020 ∧
    (a 11 : ℚ) = 270701817639 ∧ (a 12 : ℚ) = 705393878111 := by
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11⟩ := D_top_vals
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [a_formula]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11]; norm_num [Nat.choose])

open PowerSeries in
theorem gen_fun :
    PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 12 : PowerSeries ℚ) =
      X * (10 + 3846 * X + 176573 * X ^ 2 + 2104937 * X ^ 3 + 8824523 * X ^ 4 +
        14875683 * X ^ 5 + 10543155 * X ^ 6 + 3058279 * X ^ 7 + 321259 * X ^ 8 + 8535 * X ^ 9) := by
  set F : ℕ → ℚ := fun n => if n < 1 then 0 else (a n : ℚ) with hF
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12⟩ := a_vals
  have key : PowerSeries.mk F * (1 - X) ^ 12 =
      C 1 * (PowerSeries.mk F * X ^ 0) - C 12 * (PowerSeries.mk F * X ^ 1) +
      C 66 * (PowerSeries.mk F * X ^ 2) - C 220 * (PowerSeries.mk F * X ^ 3) +
      C 495 * (PowerSeries.mk F * X ^ 4) - C 792 * (PowerSeries.mk F * X ^ 5) +
      C 924 * (PowerSeries.mk F * X ^ 6) - C 792 * (PowerSeries.mk F * X ^ 7) +
      C 495 * (PowerSeries.mk F * X ^ 8) - C 220 * (PowerSeries.mk F * X ^ 9) +
      C 66 * (PowerSeries.mk F * X ^ 10) - C 12 * (PowerSeries.mk F * X ^ 11) +
      C 1 * (PowerSeries.mk F * X ^ 12) := by
    simp only [map_one, map_ofNat]
    ring
  have hrhs : (X * (10 + 3846 * X + 176573 * X ^ 2 + 2104937 * X ^ 3 + 8824523 * X ^ 4 +
        14875683 * X ^ 5 + 10543155 * X ^ 6 + 3058279 * X ^ 7 + 321259 * X ^ 8 + 8535 * X ^ 9) : ℚ⟦X⟧) =
      C 10 * X ^ 1 + C 3846 * X ^ 2 + C 176573 * X ^ 3 + C 2104937 * X ^ 4 +
      C 8824523 * X ^ 5 + C 14875683 * X ^ 6 + C 10543155 * X ^ 7 + C 3058279 * X ^ 8 +
      C 321259 * X ^ 9 + C 8535 * X ^ 10 := by
    simp only [map_ofNat]
    ring
  rw [key, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  by_cases hk : k < 13
  · interval_cases k <;> norm_num [hF, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 13 := ⟨k - 13, by omega⟩
    have hr := recurrence (j + 13) (by omega)
    simp only [show j + 13 - 1 = j + 12 by omega, show j + 13 - 2 = j + 11 by omega,
      show j + 13 - 3 = j + 10 by omega, show j + 13 - 4 = j + 9 by omega,
      show j + 13 - 5 = j + 8 by omega, show j + 13 - 6 = j + 7 by omega,
      show j + 13 - 7 = j + 6 by omega, show j + 13 - 8 = j + 5 by omega,
      show j + 13 - 9 = j + 4 by omega, show j + 13 - 10 = j + 3 by omega,
      show j + 13 - 11 = j + 2 by omega, show j + 13 - 12 = j + 1 by omega] at hr
    simp only [show 0 ≤ j + 13 by omega, show 1 ≤ j + 13 by omega, show 2 ≤ j + 13 by omega,
      show 3 ≤ j + 13 by omega, show 4 ≤ j + 13 by omega, show 5 ≤ j + 13 by omega,
      show 6 ≤ j + 13 by omega, show 7 ≤ j + 13 by omega, show 8 ≤ j + 13 by omega,
      show 9 ≤ j + 13 by omega, show 10 ≤ j + 13 by omega, show 11 ≤ j + 13 by omega,
      show 12 ≤ j + 13 by omega,
      show j + 13 - 0 = j + 13 by omega, show j + 13 - 1 = j + 12 by omega,
      show j + 13 - 2 = j + 11 by omega, show j + 13 - 3 = j + 10 by omega,
      show j + 13 - 4 = j + 9 by omega, show j + 13 - 5 = j + 8 by omega,
      show j + 13 - 6 = j + 7 by omega, show j + 13 - 7 = j + 6 by omega,
      show j + 13 - 8 = j + 5 by omega, show j + 13 - 9 = j + 4 by omega,
      show j + 13 - 10 = j + 3 by omega, show j + 13 - 11 = j + 2 by omega,
      show j + 13 - 12 = j + 1 by omega,
      show ¬ (j + 13 = 1) by omega, show ¬ (j + 13 = 2) by omega, show ¬ (j + 13 = 3) by omega,
      show ¬ (j + 13 = 4) by omega, show ¬ (j + 13 = 5) by omega, show ¬ (j + 13 = 6) by omega,
      show ¬ (j + 13 = 7) by omega, show ¬ (j + 13 = 8) by omega, show ¬ (j + 13 = 9) by omega,
      show ¬ (j + 13 = 10) by omega,
      show ¬ (j + 13 < 1) by omega, show ¬ (j + 12 < 1) by omega, show ¬ (j + 11 < 1) by omega,
      show ¬ (j + 10 < 1) by omega, show ¬ (j + 9 < 1) by omega, show ¬ (j + 8 < 1) by omega,
      show ¬ (j + 7 < 1) by omega, show ¬ (j + 6 < 1) by omega, show ¬ (j + 5 < 1) by omega,
      show ¬ (j + 4 < 1) by omega, show ¬ (j + 3 < 1) by omega, show ¬ (j + 2 < 1) by omega,
      show ¬ (j + 1 < 1) by omega,
      if_true, if_false, hF]
    linarith

end OMA.A249851

theorem OMA.solution : type_of% @OMA.S_oeis_a249851.main :=
  ⟨OMA.A249851.gen_fun, OMA.A249851.recurrence⟩
