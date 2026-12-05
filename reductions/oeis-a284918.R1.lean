import OMAStatements.S_oeis_a284918

/-!
# Equal heights in the greedy sequence avoiding isosceles triangles

Peter Kagey's entry https://oeis.org/A284918 records that equal heights occur
at indices of opposite parity. The midpoint argument also applies to a
proposed point, before the greedy rule chooses a height. Consequently the
chosen heights at admissible columns of either parity are distinct and at
most the proposed height.

The two hypotheses concern how a missed opportunity can recur. The first
uses circles centered at earlier points. The second concerns perpendicular
bisectors among the columns left over by those circles. Together they imply
that the last admissible column of each parity chooses the proposed height.
The converse proves that both geometric assertions are necessary.

In the proof the column n follows a prefix of length n and has height a (n+1).
-/

namespace OMA.R_oeis_a284918_R1

open OMA.S_oeis_a284918 Filter

private theorem distance_symm (L : List ℕ) (i j : ℕ) : d L i j = d L j i := by
  unfold d
  ring

private theorem old_distance (L : List ℕ) (v : ℕ) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) :
    d (L ++ [v]) i j = d L i j := by
  simp only [d, List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hj]

private theorem new_distance (L : List ℕ) (v : ℕ) {i : ℕ} (hi : i < L.length) :
    d (L ++ [v]) L.length i =
      ((L.length : ℤ) - i) ^ 2 + ((v : ℤ) - L.getD i 0) ^ 2 := by
  unfold d
  rw [List.getD_append _ _ _ _ hi, List.getD_append_right _ _ _ _ le_rfl]
  simp

/-- Appending a point introduces two possible locations for the apex. -/
theorem extension_criterion (L : List ℕ) (v : ℕ) (hL : good L) :
    good (L ++ [v]) ↔
      (∀ i < L.length, ∀ j < L.length, i ≠ j →
        d (L ++ [v]) i L.length ≠ d L i j) ∧
      Set.InjOn (d (L ++ [v]) L.length) (Set.Iio L.length) := by
  constructor
  · intro h
    constructor
    · intro i hi j hj hij
      rw [← old_distance L v hi hj]
      exact h i L.length j (by simp; omega) (by simp) (by simp; omega)
        hi.ne hij hj.ne'
    · intro i hi j hj he
      change i < L.length at hi
      change j < L.length at hj
      by_contra hij
      exact h L.length i j (by simp) (by simp; omega) (by simp; omega)
        hi.ne' hj.ne' hij he
  · rintro ⟨circle, bisector⟩ i j k hi hj hk hij hik hjk he
    simp only [List.length_append, List.length_singleton] at hi hj hk
    rcases Nat.lt_or_eq_of_le (show i ≤ L.length by omega) with hi | rfl
    · rcases Nat.lt_or_eq_of_le (show j ≤ L.length by omega) with hj | rfl
      · rcases Nat.lt_or_eq_of_le (show k ≤ L.length by omega) with hk | rfl
        · rw [old_distance L v hi hj, old_distance L v hi hk] at he
          exact hL i j k hi hj hk hij hik hjk he
        · rw [old_distance L v hi hj] at he
          exact circle i hi j hj hij he.symm
      · have hk' : k < L.length := by omega
        rw [old_distance L v hi hk'] at he
        exact circle i hi k hk' hik he
    · exact hjk (bisector (show j < L.length by omega) (show k < L.length by omega) he)

private theorem eventually_avoids_bisector (L : List ℕ) (i j : Fin L.length) (hij : i ≠ j) :
    ∀ᶠ v : ℕ in atTop, d (L ++ [v]) L.length i ≠ d (L ++ [v]) L.length j := by
  have one {u v : ℕ}
      (hu : d (L ++ [u]) L.length i = d (L ++ [u]) L.length j)
      (hv : d (L ++ [v]) L.length i = d (L ++ [v]) L.length j) : u = v := by
    simp only [new_distance L _ i.isLt, new_distance L _ j.isLt] at hu hv
    by_cases same : L.getD i 0 = L.getD j 0
    · rw [same] at hu
      have h := (sq_eq_sq_iff_abs_eq_abs _ _).mp (add_right_cancel hu)
      have hni := i.isLt
      have hnj := j.isLt
      rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ L.length - (i : ℕ)),
          abs_of_nonneg (by omega : (0 : ℤ) ≤ L.length - (j : ℕ))] at h
      exact (hij (Fin.ext (by omega))).elim
    · have prod : ((u : ℤ) - v) * ((L.getD i 0 : ℤ) - L.getD j 0) = 0 := by
        linarith only [show 2 * (((u : ℤ) - v) * ((L.getD i 0 : ℤ) - L.getD j 0)) = 0 by
          linear_combination hv - hu]
      rcases mul_eq_zero.mp prod with h | h
      · omega
      · omega
  by_cases h : ∃ u : ℕ, d (L ++ [u]) L.length i = d (L ++ [u]) L.length j
  · obtain ⟨u, hu⟩ := h
    filter_upwards [eventually_gt_atTop u] with v hv he
    exact hv.ne (one hu he)
  · exact Eventually.of_forall fun v he => h ⟨v, he⟩

/-- All sufficiently large heights extend a valid finite prefix. -/
theorem eventually_good_extension (L : List ℕ) (hL : good L) :
    ∀ᶠ v : ℕ in atTop, good (L ++ [v]) := by
  have circles (i j : Fin L.length) :
      ∀ᶠ v : ℕ in atTop, d (L ++ [v]) i L.length ≠ d L i j := by
    filter_upwards [eventually_gt_atTop ((d L i j).natAbs + L.getD i 0)] with v hv
    rw [distance_symm, new_distance L v i.isLt]
    have bound := Int.le_natAbs (a := d L i j)
    have growth := Int.le_self_sq ((v : ℤ) - L.getD i 0)
    have horiz := sq_nonneg ((L.length : ℤ) - (i : ℕ))
    omega
  have bounds (i j : Fin L.length) : ∀ᶠ v : ℕ in atTop,
      d (L ++ [v]) i L.length ≠ d L i j ∧
      (i ≠ j → d (L ++ [v]) L.length i ≠ d (L ++ [v]) L.length j) := by
    by_cases h : i = j
    · filter_upwards [circles i j] with v hv
      exact ⟨hv, fun hn => (hn h).elim⟩
    · filter_upwards [circles i j, eventually_avoids_bisector L i j h] with v hc hb
      exact ⟨hc, fun _ => hb⟩
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (bounds i)] with v h
  apply (extension_criterion L v hL).2
  constructor
  · intro i hi j hj _
    exact (h ⟨i,hi⟩ ⟨j,hj⟩).1
  · intro i hi j hj he
    by_contra hn
    exact (h ⟨i,hi⟩ ⟨j,hj⟩).2 (fun eq => hn (congrArg Fin.val eq)) he

private theorem chosen_spec (L : List ℕ) (hL : good L) :
    IsLeast {v : ℕ | 0 < v ∧ good (L ++ [v])}
      (sInf {v : ℕ | 0 < v ∧ good (L ++ [v])}) := by
  have ne := ((eventually_gt_atTop (0 : ℕ)).and (eventually_good_extension L hL)).exists
  exact ⟨Nat.sInf_mem ne, fun _ h => Nat.sInf_le h⟩

private theorem prefix_length (n : ℕ) : (seqList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [seqList, ih]

private theorem prefix_good (n : ℕ) : good (seqList n) := by
  induction n with
  | zero => simp [seqList, good]
  | succ n ih => exact (chosen_spec _ ih).1.2

private theorem next_height (n : ℕ) : a (n+1) =
    sInf {v : ℕ | 0 < v ∧ good (seqList n ++ [v])} := by
  unfold a
  rw [seqList, Nat.add_one_sub_one, List.getD_append_right _ _ _ _ (prefix_length n).le]
  simp [prefix_length]

private theorem greedy_height (n : ℕ) :
    IsLeast {v : ℕ | 0 < v ∧ good (seqList n ++ [v])} (a (n+1)) := by
  rw [next_height]
  exact chosen_spec _ (prefix_good n)

private theorem prefix_height {i n : ℕ} (h : i < n) : (seqList n).getD i 0 = a (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (show i ≤ n by omega) with hi | rfl
    · rw [seqList, List.getD_append _ _ _ _ (by simpa [prefix_length] using hi), ih hi]
    · simp [a]

private theorem prefix_criterion (n v : ℕ) :
    good (seqList n ++ [v]) ↔
      (∀ i < n, ∀ j < n, i ≠ j → d (seqList n ++ [v]) i n ≠ d (seqList n) i j) ∧
      Set.InjOn (d (seqList n ++ [v]) n) (Set.Iio n) := by
  simpa only [prefix_length] using extension_criterion (seqList n) v (prefix_good n)

/-- An earlier occurrence of the proposed height blocks its parity of column.
The old point at the midpoint is equidistant from the two endpoints. -/
theorem midpoint_obstruction {i n v : ℕ} (hi : i < n) (hp : i % 2 = n % 2)
    (ha : a (i+1) = v) :
    ∃ j < n, j ≠ i ∧ d (seqList n ++ [v]) j n = d (seqList n) j i := by
  let j := (i+n)/2
  have left : i < j := by dsimp [j]; omega
  have right : j < n := by dsimp [j]; omega
  have mid : (n : ℤ) - j = (j : ℤ) - i := by dsimp [j]; omega
  refine ⟨j, right, left.ne', ?_⟩
  have hd := new_distance (seqList n) v (i := j) (by simpa [prefix_length] using right)
  rw [prefix_length] at hd
  rw [distance_symm, hd, d, prefix_height hi, ha, mid]
  ring

theorem parity_injective {i j : ℕ} (h : i%2 = j%2) (e : a (i+1) = a (j+1)) : i = j := by
  have separated {m n : ℕ} (hlt : m < n) (r : m%2 = n%2) (a_eq : a (m+1) = a (n+1)) :
      False := by
    obtain ⟨k, hk, ne, he⟩ := midpoint_obstruction hlt r a_eq
    exact ((prefix_criterion n _).mp (greedy_height n).1.2).1 k hk m hlt ne he
  rcases lt_trichotomy i j with hi | hi | hi
  · exact (separated hi h e).elim
  · exact hi
  · exact (separated hi h.symm e.symm).elim

/-- Every height occurs at most twice. -/
theorem multiplicity_bound (v : ℕ) :
    Set.ncard {n : ℕ | 1 ≤ n ∧ a n = v} ≤ 2 := by
  let S := {n : ℕ | 1 ≤ n ∧ a n = v}
  let r (n : ℕ) := (n-1)%2
  have inj : Set.InjOn r S := by
    intro x hx y hy e
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hx.1)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hy.1)
    exact congrArg Nat.succ (parity_injective (by simpa [r] using e) (hx.2.trans hy.2.symm))
  simpa using Set.ncard_le_ncard_of_injOn r
    (show Set.MapsTo r S (Set.Iio 2) from fun _ _ => Nat.mod_lt _ (by decide)) inj

/-- When the chosen height is below a proposed height that avoids all old
circles, a later column of the same parity also avoids all old circles. -/
def H1 : Prop :=
  ∀ v n : ℕ, 0 < v → a (n+1) < v →
    (∀ i < n, ∀ j < n, i ≠ j → d (seqList n ++ [v]) i n ≠ d (seqList n) i j) →
    ∃ m : ℕ, n < m ∧ m%2 = n%2 ∧
      ∀ i < m, ∀ j < m, i ≠ j → d (seqList m ++ [v]) i m ≠ d (seqList m) i j

/-- Among columns of a fixed parity avoiding all old circles, the columns
also avoiding all perpendicular bisectors are cofinal. -/
def H2 : Prop :=
  ∀ v n : ℕ, 0 < v →
    (∀ i < n, ∀ j < n, i ≠ j → d (seqList n ++ [v]) i n ≠ d (seqList n) i j) →
    ∃ m : ℕ, n ≤ m ∧ m%2 = n%2 ∧
      (∀ i < m, ∀ j < m, i ≠ j → d (seqList m ++ [v]) i m ≠ d (seqList m) i j) ∧
      Set.InjOn (d (seqList m ++ [v]) m) (Set.Iio m)

/-- The admissible columns of each parity for height v inject into the
positive integers at most v, by sending a column to its chosen height. -/
theorem finite_opportunities (v r : ℕ) (hv : 0 < v) :
    {n : ℕ | n%2 = r ∧ good (seqList n ++ [v])}.Finite ∧
    Set.ncard {n : ℕ | n%2 = r ∧ good (seqList n ++ [v])} ≤ v := by
  let S := {n : ℕ | n%2 = r ∧ good (seqList n ++ [v])}
  have maps : Set.MapsTo (fun n => a (n+1)) S (Set.Icc 1 v) := by
    intro n hn
    exact ⟨(greedy_height n).1.1, (greedy_height n).2 ⟨hv, hn.2⟩⟩
  have inj : Set.InjOn (fun n => a (n+1)) S :=
    fun _ hi _ hj he => parity_injective (hi.1.trans hj.1.symm) he
  exact ⟨Set.Finite.of_finite_image ((Set.finite_Icc 1 v).subset maps.image_subset) inj,
    by simpa using Set.ncard_le_ncard_of_injOn _ maps inj⟩

private theorem initially_good (r v : ℕ) (hr : r < 2) : good (seqList r ++ [v]) := by
  intro i j k hi hj hk hij hik hjk
  simp only [List.length_append, List.length_singleton, prefix_length] at hi hj hk
  omega

private theorem hits_each_parity (retry : H1) (clear : H2) {v : ℕ} (hv : 0 < v)
    {r : ℕ} (hr : r < 2) : ∃ n : ℕ, n%2 = r ∧ a (n+1) = v := by
  let S := {n : ℕ | n%2 = r ∧ good (seqList n ++ [v])}
  have start : r ∈ S := ⟨Nat.mod_eq_of_lt hr, initially_good r v hr⟩
  obtain ⟨n, hn, last⟩ := (finite_opportunities v r hv).1.bddAbove.exists_isGreatest_of_nonempty
    (show S.Nonempty from ⟨r,start⟩)
  refine ⟨n, hn.1, ?_⟩
  have le := (greedy_height n).2 ⟨hv, hn.2⟩
  by_contra he
  obtain ⟨m, hnm, hm, circles⟩ := retry v n hv (lt_of_le_of_ne le he)
    ((prefix_criterion n v).mp hn.2).1
  obtain ⟨k, hmk, hk, hc, hb⟩ := clear v m hv circles
  have hkn := last (show k ∈ S from
    ⟨hk.trans (hm.trans hn.1), (prefix_criterion k v).mpr ⟨hc,hb⟩⟩)
  omega

private theorem two_iff_parities {v : ℕ} :
    Set.ncard {n : ℕ | 1 ≤ n ∧ a n = v} = 2 ↔
      ∀ r : ℕ, r < 2 → ∃ n : ℕ, n%2 = r ∧ a (n+1) = v := by
  rw [Set.ncard_eq_two]
  constructor
  · rintro ⟨x,y,hxy,hset⟩ r hr
    have hx : 1 ≤ x ∧ a x = v := by
      change x ∈ {n : ℕ | 1 ≤ n ∧ a n = v}
      rw [hset]; simp
    have hy : 1 ≤ y ∧ a y = v := by
      change y ∈ {n : ℕ | 1 ≤ n ∧ a n = v}
      rw [hset]; simp
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
    have diff : i%2 ≠ j%2 := fun hp => hxy (congrArg Nat.succ
      (parity_injective hp (hx.2.trans hy.2.symm)))
    by_cases h : i%2 = r
    · exact ⟨i,h,hx.2⟩
    · exact ⟨j,by omega,hy.2⟩
  · intro both
    obtain ⟨i,hi,xi⟩ := both 0 (by decide)
    obtain ⟨j,hj,xj⟩ := both 1 (by decide)
    refine ⟨i+1,j+1,by omega,?_⟩
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hk,he⟩
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm
      · exact Or.inl (congrArg Nat.succ (parity_injective (hm.trans hi.symm) (he.trans xi.symm)))
      · exact Or.inr (congrArg Nat.succ (parity_injective (hm.trans hj.symm) (he.trans xj.symm)))
    · rintro (rfl | rfl)
      · exact ⟨by omega, xi⟩
      · exact ⟨by omega, xj⟩

/-- Both geometric assertions are necessary as well as sufficient. -/
theorem coverage_iff : (type_of% @OMA.S_oeis_a284918.main) ↔ H1 ∧ H2 := by
  constructor
  · intro coverage
    have future (v n : ℕ) (hv : 0 < v)
        (clear : ∀ i < n, ∀ j < n, i ≠ j → d (seqList n ++ [v]) i n ≠ d (seqList n) i j) :
        ∃ m, n ≤ m ∧ m%2 = n%2 ∧ a (m+1) = v := by
      obtain ⟨m,hm,ha⟩ := two_iff_parities.mp (coverage v hv) (n%2) (Nat.mod_lt _ (by decide))
      refine ⟨m, ?_, hm, ha⟩
      by_contra! hlt
      obtain ⟨j,hj,ne,he⟩ := midpoint_obstruction hlt hm ha
      exact clear j hj m hlt ne he
    constructor
    · intro v n hv lower clear
      obtain ⟨m,hm,hp,ha⟩ := future v n hv clear
      have hne : m ≠ n := fun e => lower.ne (e ▸ ha)
      exact ⟨m, lt_of_le_of_ne hm hne.symm, hp,
        ((prefix_criterion m v).mp (ha ▸ (greedy_height m).1.2)).1⟩
    · intro v n hv clear
      obtain ⟨m,hm,hp,ha⟩ := future v n hv clear
      exact ⟨m,hm,hp,(prefix_criterion m v).mp (ha ▸ (greedy_height m).1.2)⟩
  · rintro ⟨retry,clear⟩ v hv
    exact two_iff_parities.mpr fun _ hr => hits_each_parity retry clear hv hr

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284918.main := by
  intro retry clear
  exact coverage_iff.mpr ⟨retry,clear⟩

end OMA.R_oeis_a284918_R1
