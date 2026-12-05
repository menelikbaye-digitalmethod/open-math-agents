import OMAStatements.S_oeis_a384336

/-!
A384336 counts earlier divisors of the current term. At an odd prime the
successor is three plus the number of earlier visits to that prime.
At a prime square the earlier visits to the prime and to its square both count.

The least value occurring infinitely often forces infinitely many distinct
odd primes to appear. The order in which visits to three produce a prime
and its square then forces infinitely many odd primes to appear twice.
These two facts supply the starting point for induction on multiplicity.
-/

namespace OMA.R_oeis_a384336_R1

open OMA.S_oeis_a384336

/-- Some value occurs at infinitely many indices. -/
def H1 : Prop := ∃ v : ℕ, {i : ℕ | a i = v}.Infinite

/-- At each fixed finite multiplicity of at least two, only finitely many odd primes
have exactly that multiplicity in the entire sequence. -/
def H2 : Prop := ∀ r : ℕ, 2 ≤ r →
    {p : ℕ | p.Prime ∧ 2 < p ∧ (∃ n, r ≤ ((List.range n).map a).count p) ∧
      ∀ n, ((List.range n).map a).count p ≤ r}.Finite

theorem history_length (n : ℕ) : (terms n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih, Nat.add_assoc]

private theorem read_history {n i : ℕ} (hi : i < n + 2) : (terms n).getD i 0 = a i := by
  have stable {j k : ℕ} (h : j ≤ k) (hj : i < j + 2) :
      (terms k).getD i 0 = (terms j).getD i 0 := by
    induction k, h using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [terms, List.getD_append _ _ _ _ (by rw [history_length]; omega), ih]
  unfold a
  rcases le_total n i with h | h
  · exact (stable h hi).symm
  · exact stable h (by omega)

private theorem history_eq (n : ℕ) : terms n = (List.range (n + 2)).map a := by
  apply List.ext_getElem
  · simp [history_length]
  · intro i hi hj
    rw [List.getElem_eq_getD 0, read_history (by simpa [history_length] using hi)]
    simp

/-- The list counted by the recurrence ends just before the current index. -/
theorem successor_eq (i : ℕ) (hi : 0 < i) :
    a (i + 1) = (((List.range i).map a).filter (fun v => decide (v ∣ a i))).length := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  have h := read_history (n := j + 1) (i := j + 2) (by omega)
  rw [terms, List.getD_append_right _ _ _ _ (by rw [history_length])] at h
  simpa [history_length, history_eq j, List.range_succ, List.getLast?_concat] using h.symm

theorem count_step (n v : ℕ) :
    ((List.range (n + 1)).map a).count v =
      ((List.range n).map a).count v + if a n = v then 1 else 0 := by
  by_cases h : a n = v <;> simp [List.range_succ, h]

private theorem ones_and_bound (n : ℕ) :
    ((List.range (n + 4)).map a).count 1 = 3 ∧ 2 ≤ a (n + 4) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change ((List.range ((n + 4) + 1)).map a).count 1 = 3 ∧ 2 ≤ a ((n + 4) + 1)
    constructor
    · rw [count_step, if_neg (by omega), ih.1]
    · rw [successor_eq _ (by omega)]
      have h := List.count_le_length (a := 1)
        (l := ((List.range (n + 4)).map a).filter (fun v => decide (v ∣ a (n + 4))))
      rw [List.count_filter (by simp), ih.1] at h
      omega

private theorem early_values {i : ℕ} (hi : i < 5) : a i = 1 ∨ a i = 2 := by
  interval_cases i <;> decide

private theorem number_of_twos (n : ℕ) : ((List.range (n + 5)).map a).count 2 = 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change ((List.range ((n + 5) + 1)).map a).count 2 = 2
    have h := List.count_le_length (a := 1)
      (l := ((List.range (n + 4)).map a).filter (fun v => decide (v ∣ a (n + 4))))
    rw [List.count_filter (by simp), (ones_and_bound n).1, ← successor_eq _ (by omega)] at h
    have hne : a (n + 5) ≠ 2 := Nat.ne_of_gt h
    rw [count_step, if_neg hne, ih]

private theorem filter_prime (L : List ℕ) {p : ℕ} (hp : p.Prime) :
    (L.filter (fun v => decide (v ∣ p))).length = L.count 1 + L.count p := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    by_cases h1 : x = 1
    · subst x; simp [Ne.symm hp.ne_one, ih]; omega
    · by_cases he : x = p
      · subst x; simp [h1, ih]; omega
      · have hd : ¬ x ∣ p := fun h => ((Nat.dvd_prime hp).mp h).elim h1 he
        simp [hd, h1, he, ih]

private theorem filter_square (L : List ℕ) {p : ℕ} (hp : p.Prime) :
    (L.filter (fun v => decide (v ∣ p ^ 2))).length = L.count 1 + L.count p + L.count (p ^ 2) := by
  have hlt : p < p ^ 2 := by nlinarith [hp.two_le]
  have hs : p ^ 2 ≠ 1 := by have := hp.two_le; omega
  induction L with
  | nil => rfl
  | cons x xs ih =>
    by_cases h1 : x = 1
    · subst x; simp [Ne.symm hp.ne_one, Ne.symm hs, ih]; omega
    · by_cases he : x = p
      · subst x; simp [hp.ne_one, hlt.ne, dvd_pow_self p (by decide : 2 ≠ 0), ih]; omega
      · by_cases hsq : x = p ^ 2
        · subst x; simp [hp.ne_one, hlt.ne', ih]; omega
        · have hd : ¬ x ∣ p ^ 2 := by
            intro hd
            obtain ⟨k, hk, hkx⟩ := (Nat.dvd_prime_pow hp).mp hd
            interval_cases k <;> simp_all
          simp [hd, h1, he, hsq, ih]

private theorem late_index {i x : ℕ} (hx : 2 < x) (hi : a i = x) : 5 ≤ i := by
  by_contra! h
  rcases early_values h with h | h <;> omega

/-- Only ones and earlier occurrences of this odd prime divide it. -/
theorem prime_successor {i p : ℕ} (hp : p.Prime) (ho : 2 < p) (hi : a i = p) :
    a (i + 1) = 3 + ((List.range i).map a).count p := by
  have hl := late_index ho hi
  have hu := (ones_and_bound (i - 4)).1
  rw [Nat.sub_add_cancel (by omega)] at hu
  rw [successor_eq _ (by omega), hi, filter_prime _ hp, hu]

theorem square_successor {i p : ℕ} (hp : p.Prime) (hi : a i = p ^ 2) :
    a (i + 1) = 3 + ((List.range i).map a).count p + ((List.range i).map a).count (p ^ 2) := by
  have hl := late_index (by nlinarith [hp.two_le] : 2 < p ^ 2) hi
  have hu := (ones_and_bound (i - 4)).1
  rw [Nat.sub_add_cancel (by omega)] at hu
  rw [successor_eq _ (by omega), hi, filter_square _ hp, hu]

theorem four_successor {i : ℕ} (hi : a i = 4) :
    a (i + 1) = 5 + ((List.range i).map a).count 4 := by
  have hl := late_index (by decide : 2 < 4) hi
  have ht := number_of_twos (i - 5)
  rw [Nat.sub_add_cancel hl] at ht
  have h := square_successor Nat.prime_two (show a i = 2 ^ 2 from hi)
  norm_num [ht] at h ⊢
  exact h

private theorem count_mono (v : ℕ) {n m : ℕ} (h : n ≤ m) :
    ((List.range n).map a).count v ≤ ((List.range m).map a).count v := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [count_step]; omega

private theorem count_after {i n v : ℕ} (hi : a i = v) (hn : i < n) :
    ((List.range i).map a).count v + 1 ≤ ((List.range n).map a).count v := by
  have h := count_mono v (show i + 1 ≤ n from hn)
  rwa [count_step, if_pos hi] at h

theorem ranked_visit (v r : ℕ) {n : ℕ} (h : r < ((List.range n).map a).count v) :
    ∃ i, a i = v ∧ ((List.range i).map a).count v = r := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    by_cases he : r < ((List.range n).map a).count v
    · exact ih he
    · rw [count_step] at h
      split at h <;> rename_i hv
      · exact ⟨n, hv, by omega⟩
      · omega

theorem unbounded_count (v : ℕ) (hinf : {i : ℕ | a i = v}.Infinite) (r : ℕ) :
    ∃ n, r ≤ ((List.range n).map a).count v := by
  induction r with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨i, hi, hni⟩ := hinf.exists_gt n
    exact ⟨i + 1, by
      have hm := count_mono v hni.le
      have ha := count_after (n := i + 1) (show a i = v from hi) (by omega)
      omega⟩

private theorem visit_of_recurrence (v r : ℕ) (h : {i : ℕ | a i = v}.Infinite) :
    ∃ i, a i = v ∧ ((List.range i).map a).count v = r := by
  obtain ⟨n, hn⟩ := unbounded_count v h (r + 1)
  exact ranked_visit v r hn

private theorem two_visits {i j v : ℕ} (h : i ≠ j) (hi : a i = v) (hj : a j = v) :
    ∃ n, 2 ≤ ((List.range n).map a).count v := by
  have ordered {s t : ℕ} (hs : a s = v) (ht : a t = v) (hst : s < t) :
      ∃ n, 2 ≤ ((List.range n).map a).count v := by
    have h₁ := count_after hs hst
    have h₂ := count_after (n := t + 1) ht (by omega)
    exact ⟨t + 1, by omega⟩
  rcases lt_or_gt_of_ne h with h | h
  · exact ordered hi hj h
  · exact ordered hj hi h

/-- Each qualifying prime provides its own occurrence of the prescribed successor. -/
theorem ranked_successor (r : ℕ)
    (hinf : {p : ℕ | p.Prime ∧ 2 < p ∧ ∃ n, r < ((List.range n).map a).count p}.Infinite) :
    {i : ℕ | a i = r + 3}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro b
  obtain ⟨p, hp, hlarge⟩ := hinf.exists_gt ((Finset.range (b + 1)).sup a)
  obtain ⟨hprime, hodd, n, hn⟩ := hp
  obtain ⟨i, hi, hr⟩ := ranked_visit p r hn
  refine ⟨i + 1, ?_, ?_⟩
  · change a (i + 1) = r + 3
    rw [prime_successor hprime hodd hi, hr, Nat.add_comm]
  · by_contra! h
    have hm := Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega : i < b + 1))
    omega

private theorem ranked_divisor (v r : ℕ) {n : ℕ}
    (h : r < (((List.range n).map a).filter (fun x => decide (x ∣ v))).length) :
    ∃ i, a i ∣ v ∧ (((List.range i).map a).filter (fun x => decide (x ∣ v))).length = r := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    by_cases he : r < (((List.range n).map a).filter (fun x => decide (x ∣ v))).length
    · exact ih he
    · by_cases hd : a n ∣ v
      · refine ⟨n, hd, ?_⟩
        simp [List.range_succ, hd] at h
        omega
      · simp [List.range_succ, hd] at h
        omega

private theorem finite_bound {s : Set ℕ} (hs : ¬s.Infinite) : ∃ b, ∀ n ∈ s, n ≤ b := by
  classical
  rw [Set.infinite_iff_exists_gt] at hs
  push Not at hs
  exact hs

/-- Past the last smaller value, the divisor count of the least recurring value can
increase only at that value. It attains every sufficiently large count at such a visit. -/
theorem primes_visited (h : H1) :
    {p : ℕ | p.Prime ∧ 2 < p ∧ ∃ n, 0 < ((List.range n).map a).count p}.Infinite := by
  classical
  let v := Nat.find h
  have hv : {i : ℕ | a i = v}.Infinite := Nat.find_spec h
  have hpos : 0 < v := by
    obtain ⟨i, hi, hl⟩ := hv.exists_gt 4
    have hm := (ones_and_bound (i - 4)).2
    rw [Nat.sub_add_cancel (by omega)] at hm
    change a i = v at hi
    omega
  have avoid (b : ℕ) (hb : b ≤ v) : ∃ t, ∀ i, t < i → b ≤ a i := by
    induction b with
    | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
    | succ b ih =>
      obtain ⟨t, ht⟩ := ih (by omega)
      have hfin : ¬{i : ℕ | a i = b}.Infinite := Nat.find_min h (show b < v by omega)
      obtain ⟨s, hs⟩ := finite_bound hfin
      refine ⟨max s t, fun i hi => ?_⟩
      have hlow := ht i (by omega)
      by_contra! hl
      have := hs i (show a i = b by omega)
      omega
  obtain ⟨t, ht⟩ := avoid v le_rfl
  rw [Set.infinite_iff_exists_gt]
  intro b
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (max b t + 3)
  obtain ⟨n, hn⟩ := unbounded_count v hv (p + 1)
  have hc := List.count_le_length (a := v)
    (l := ((List.range n).map a).filter (fun x => decide (x ∣ v)))
  rw [List.count_filter (by simp)] at hc
  obtain ⟨i, hd, hi⟩ := ranked_divisor v p (n := n) (show p < _ by omega)
  have hle := List.length_filter_le (fun x => decide (x ∣ v)) ((List.range i).map a)
  simp only [List.length_map, List.length_range, hi] at hle
  have hvi : a i = v := le_antisymm (Nat.le_of_dvd hpos hd) (ht i (by omega))
  have he : a (i + 1) = p := by rw [successor_eq _ (by omega), hvi, hi]
  have hhit := count_after (n := (i + 1) + 1) he (by omega)
  exact ⟨p, ⟨hp, by omega, (i + 1) + 1, by omega⟩, by omega⟩

private theorem emits (v k : ℕ) (hr : {i : ℕ | a i = v}.Infinite)
    (hnext : ∀ i, a i = v → a (i + 1) = k + ((List.range i).map a).count v)
    {x : ℕ} (hx : k ≤ x) :
    ∃ i, a i = v ∧ a (i + 1) = x ∧ ((List.range i).map a).count v = x - k := by
  obtain ⟨i, hi, hc⟩ := visit_of_recurrence v (x - k) hr
  exact ⟨i, hi, by rw [hnext i hi, hc]; omega, hc⟩

/-- Three produces a prime before it produces its square. If the prime occurs only
once, either the first or the second visit to the square produces four or five. -/
private theorem square_emits_four_or_five {p : ℕ} (hp : p.Prime) (ho : 2 < p)
    (hr : {i : ℕ | a i = 3}.Infinite)
    (honce : ∀ n, ((List.range n).map a).count p ≤ 1) :
    ∃ j, a j = p ^ 2 ∧ (a (j + 1) = 4 ∨ a (j + 1) = 5) := by
  have hthree := fun i => prime_successor (i := i) Nat.prime_three (by decide)
  have hlt : p < p ^ 2 := by nlinarith
  obtain ⟨i, _, hi, hri⟩ := emits 3 3 hr hthree (x := p) (by omega)
  obtain ⟨j, _, hj, hrj⟩ := emits 3 3 hr hthree (x := p ^ 2) (by omega)
  have hij : i < j := by
    by_contra! he
    have := count_mono 3 he
    omega
  by_cases htwice : ∃ n, 1 < ((List.range n).map a).count (p ^ 2)
  · obtain ⟨n, hn⟩ := htwice
    obtain ⟨s, hs, hrank⟩ := ranked_visit (p ^ 2) 1 hn
    have hval := square_successor hp hs
    have := honce s
    exact ⟨s, hs, by omega⟩
  · have hcount := count_after (n := j + 1) hi (by omega)
    have hlast := count_after (n := (j + 1) + 1) hj (by omega)
    push Not at htwice
    have := htwice ((j + 1) + 1)
    have := honce (j + 1)
    have hval := square_successor hp hj
    exact ⟨j + 1, hj, by omega⟩

/-- If almost every prime occurred at most once, the square argument would make
four or five recur. Together with three, either value produces each large prime twice. -/
theorem primes_visited_twice (hr : {i : ℕ | a i = 3}.Infinite) :
    {p : ℕ | p.Prime ∧ 2 < p ∧ ∃ n, 1 < ((List.range n).map a).count p}.Infinite := by
  classical
  by_contra hfinite
  obtain ⟨b, hb⟩ := finite_bound hfinite
  have once {p : ℕ} (hp : p.Prime) (ho : 2 < p) (hl : b < p) (n : ℕ) :
      ((List.range n).map a).count p ≤ 1 := by
    by_contra! hn
    have := hb p ⟨hp, ho, n, hn⟩
    omega
  have hrecur : {i : ℕ | a i = 4}.Infinite ∨ {i : ℕ | a i = 5}.Infinite := by
    by_contra hn
    obtain ⟨b₄, h₄⟩ := finite_bound (fun hr₄ => hn (Or.inl hr₄))
    obtain ⟨b₅, h₅⟩ := finite_bound (fun hr₅ => hn (Or.inr hr₅))
    let bound := max b₄ b₅
    let top := (Finset.range (bound + 1)).sup a
    obtain ⟨p, hl, hp⟩ := Nat.exists_infinite_primes (max b top + 3)
    have ho : 2 < p := by omega
    obtain ⟨j, hj, hs⟩ := square_emits_four_or_five hp ho hr (once hp ho (by omega))
    have hjb : j < bound + 1 := by
      rcases hs with h | h
      · have := h₄ (j + 1) h; dsimp [bound]; omega
      · have := h₅ (j + 1) h; dsimp [bound]; omega
    have htop : a j ≤ top := Finset.le_sup (f := a) (Finset.mem_range.mpr hjb)
    have hsquare : p < p ^ 2 := by nlinarith
    omega
  have clash (v k : ℕ) (hv : v ≠ 3) (hvrec : {i : ℕ | a i = v}.Infinite)
      (hnext : ∀ i, a i = v → a (i + 1) = k + ((List.range i).map a).count v) : False := by
    obtain ⟨p, hl, hp⟩ := Nat.exists_infinite_primes (max b k + 3)
    have ho : 2 < p := by omega
    obtain ⟨i, hi, hi', _⟩ := emits 3 3 hr
      (fun _ => prime_successor Nat.prime_three (by decide)) (x := p) (by omega)
    obtain ⟨j, hj, hj', _⟩ := emits v k hvrec hnext (x := p) (by omega)
    have hne : i + 1 ≠ j + 1 := by
      intro h
      have he : i = j := by omega
      exact hv (hj.symm.trans (he ▸ hi))
    obtain ⟨n, hn⟩ := two_visits hne hi' hj'
    have := once hp ho (by omega) n
    omega
  rcases hrecur with h₄ | h₅
  · exact clash 4 5 (by decide) h₄ (fun _ => four_successor)
  · exact clash 5 3 (by decide) h₅ (fun _ => prime_successor (by decide) (by decide))

/-- One recurring value already forces both three and four to recur. -/
theorem three_and_four_recur (h : H1) :
    {i : ℕ | a i = 3}.Infinite ∧ {i : ℕ | a i = 4}.Infinite := by
  have hthree := ranked_successor 0 (primes_visited h)
  exact ⟨hthree, ranked_successor 1 (primes_visited_twice hthree)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a384336.main := by
  intro h₁ h₂
  have hthree := (three_and_four_recur h₁).1
  let S (r : ℕ) := {p : ℕ | p.Prime ∧ 2 < p ∧ ∃ n, r ≤ ((List.range n).map a).count p}
  have many (r : ℕ) (hr : 2 ≤ r) : (S r).Infinite := by
    induction r, hr using Nat.le_induction with
    | base => exact primes_visited_twice hthree
    | succ r hr ih =>
      intro hfinite
      apply ih
      apply ((h₂ r hr).union hfinite).subset
      intro p hp
      obtain ⟨hprime, ho, hv⟩ := hp
      by_cases h : ∃ n, r + 1 ≤ ((List.range n).map a).count p
      · exact Or.inr ⟨hprime, ho, h⟩
      · refine Or.inl ⟨hprime, ho, hv, ?_⟩
        intro n
        by_contra! hn
        exact h ⟨n, hn⟩
  intro m hm
  rcases eq_or_lt_of_le hm with he | hl
  · rwa [← he]
  · have h := ranked_successor (m - 3) (many ((m - 3) + 1) (by omega))
    rwa [Nat.sub_add_cancel hm] at h

end OMA.R_oeis_a384336_R1
