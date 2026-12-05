import OMAStatements.S_oeis_a026219

open OMA.S_oeis_a026219 Finset PowerSeries

private def left (n : ℕ) := n - n / 2
private def right (n : ℕ) := n + n / 2

private def loc (n : ℕ) (f : ℕ → ℕ) :=
  if n % 2 = 1 ∨ f (left n) ≠ 0 then right n else left n

private theorem stage_step (t : ℕ) :
    stage (t + 1) = Function.update (stage t) (loc (t + 2) (stage t)) (t + 2) := by
  rw [stage, place]
  simp only [loc, left, right]
  split <;> simp_all

private theorem loc_le (n : ℕ) (f : ℕ → ℕ) : loc n f ≤ right n := by
  unfold loc
  split
  · rfl
  · dsimp [left, right]
    omega

private theorem within {t p : ℕ} (h : stage t p ≠ 0) : p ≤ right (t + 1) := by
  induction t with
  | zero =>
    have : p = 1 := by
      by_contra hp
      exact h (by simp [stage, start, hp])
    subst p
    decide
  | succ t ih =>
    rw [stage_step] at h
    by_cases hp : p = loc (t + 2) (stage t)
    · rw [hp]
      exact loc_le _ _
    · have hh := ih (by simpa [Function.update_of_ne hp] using h)
      dsimp [right] at hh ⊢
      omega

private theorem value_bound (t p : ℕ) : stage t p ≤ t + 1 := by
  induction t with
  | zero => simp [stage, start]; split <;> decide
  | succ t ih =>
    rw [stage_step]
    by_cases hp : p = loc (t + 2) (stage t)
    · simp [hp]
    · rw [Function.update_of_ne hp]
      omega

private theorem unchanged {t p : ℕ} (h : stage t p ≠ 0) :
    stage (t + 1) p = stage t p := by
  rw [stage_step]
  apply Function.update_of_ne
  unfold loc
  split
  · intro he
    have hh := within h
    rw [he] at hh
    dsimp [right] at hh
    omega
  · rename_i hc
    simp only [not_or, not_not] at hc
    exact fun e => h (e ▸ hc.2)

private theorem remains {t u p : ℕ} (htu : t ≤ u) (h : stage t p ≠ 0) :
    stage u p = stage t p := by
  induction u, htu using Nat.le_induction with
  | base => rfl
  | succ u htu ih => rw [unchanged (by rwa [ih]), ih]

private theorem unique_at (t p q : ℕ) (h : stage t p ≠ 0)
    (e : stage t p = stage t q) : p = q := by
  induction t with
  | zero =>
    have hq : stage 0 q ≠ 0 := by rwa [← e]
    simp only [stage, start, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at h hq
    omega
  | succ t ih =>
    rw [stage_step] at h e
    by_cases hp : p = loc (t + 2) (stage t)
    · by_cases hq : q = loc (t + 2) (stage t)
      · exact hp.trans hq.symm
      · rw [Function.update_of_ne hq, hp, Function.update_self] at e
        have := value_bound t q
        omega
    · rw [Function.update_of_ne hp] at h e
      by_cases hq : q = loc (t + 2) (stage t)
      · rw [hq, Function.update_self] at e
        have := value_bound t p
        omega
      · rw [Function.update_of_ne hq] at e
        exact ih h e

private theorem final_unique {p q : ℕ} (h : A026177 p ≠ 0)
    (e : A026177 p = A026177 q) : p = q := by
  let t := max (2 * p) (2 * q)
  have hp := remains (le_max_left (2 * p) (2 * q)) h
  have hq := remains (le_max_right (2 * p) (2 * q)) (show A026177 q ≠ 0 by rwa [← e])
  exact unique_at t p q (by rwa [hp]) (by rw [hp, hq]; exact e)

private theorem empty_multiple (r : ℕ) (hr : 0 < r) (t : ℕ) (ht : t + 1 < 6 * r - 2) :
    stage t (3 * r - 1) = 0 := by
  induction t with
  | zero =>
    simp [stage, start, show 3 * r - 1 ≠ 1 by omega]
  | succ t ih =>
    rw [stage_step]
    have hn : 3 * r - 1 ≠ loc (t + 2) (stage t) := by
      unfold loc
      split
      · dsimp [right]; omega
      · rename_i hc
        simp only [not_or, not_not] at hc
        dsimp [left]
        omega
    rw [Function.update_of_ne hn, ih (by omega)]

private theorem at_multiple (r : ℕ) (hr : 0 < r) :
    A026177 (3 * r - 1) = 6 * r - 2 := by
  let t := 6 * r - 4
  have hz := empty_multiple r hr t (by dsimp [t]; omega)
  have hv : stage (t + 1) (3 * r - 1) = 6 * r - 2 := by
    have hl : left (t + 2) = 3 * r - 1 := by dsimp [left, t]; omega
    have hpar : (t + 2) % 2 ≠ 1 := by dsimp [t]; omega
    have hf : ¬ ((t + 2) % 2 = 1 ∨ stage t (3 * r - 1) ≠ 0) :=
      fun h => h.elim hpar (fun h' => h' hz)
    rw [stage_step, loc, hl, if_neg hf, Function.update_self]
    dsimp [t]
    omega
  change stage (2 * (3 * r - 1)) (3 * r - 1) = _
  rw [remains (t := t + 1) (by dsimp [t]; omega) (by rw [hv]; omega), hv]

private theorem at_one_mod (r : ℕ) : A026177 (9 * r + 1) = 6 * r + 1 := by
  by_cases hr : r = 0
  · subst r
    decide +kernel
  let t := 6 * r - 1
  have hw : stage (t + 1) (9 * r + 1) = 6 * r + 1 := by
    have hpar : (t + 2) % 2 = 1 := by dsimp [t]; omega
    have hR : right (t + 2) = 9 * r + 1 := by dsimp [right, t]; omega
    rw [stage_step, loc, if_pos (Or.inl hpar), hR, Function.update_self]
    dsimp [t]
    omega
  change stage (2 * (9 * r + 1)) (9 * r + 1) = _
  rw [remains (t := t + 1) (by dsimp [t]; omega) (by rw [hw]; omega), hw]

private def allowed (p : ℕ) : Prop := 1 ≤ p ∧ A026177 p % 3 = 1

private theorem allowed_iff (p : ℕ) :
    allowed p ↔ (∃ r : ℕ, 0 < r ∧ p = 3 * r - 1) ∨ ∃ r : ℕ, p = 9 * r + 1 := by
  constructor
  · rintro ⟨_, h⟩
    let q := A026177 p / 3
    have hq : A026177 p = 3 * q + 1 := by dsimp [q]; omega
    have hp : A026177 p ≠ 0 := by omega
    by_cases hpar : q % 2 = 0
    · right
      use q / 2
      apply final_unique hp
      rw [at_one_mod]
      omega
    · left
      have hr : 0 < (q + 1) / 2 := by omega
      refine ⟨(q + 1) / 2, hr, final_unique hp ?_⟩
      rw [at_multiple _ hr]
      omega
  · rintro (⟨r, hr, rfl⟩ | ⟨r, rfl⟩)
    · unfold allowed
      rw [at_multiple r hr]
      omega
    · unfold allowed
      rw [at_one_mod r]
      omega

private def pos (i : ℕ) : ℕ :=
  9 * (i / 4) + (if i % 4 = 0 then 1 else if i % 4 = 1 then 2 else if i % 4 = 2 then 5 else 8)

private theorem pos_strict : StrictMono pos := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hc : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rcases hc with h | h | h | h
  · have h' : (j + 1) % 4 = 1 := by omega
    simp [pos, h, h'] <;> omega
  · have h' : (j + 1) % 4 = 2 := by omega
    simp [pos, h, h'] <;> omega
  · have h' : (j + 1) % 4 = 3 := by omega
    simp [pos, h, h'] <;> omega
  · have h' : (j + 1) % 4 = 0 := by omega
    simp [pos, h, h'] <;> omega

private theorem pos_image (p : ℕ) : allowed p ↔ ∃ i : ℕ, pos i = p := by
  rw [allowed_iff]
  constructor
  · rintro (⟨r, hr, rfl⟩ | ⟨r, rfl⟩)
    · refine ⟨4 * ((r - 1) / 3) + (r - 1) % 3 + 1, ?_⟩
      unfold pos
      split <;> (try split) <;> (try split) <;> omega
    · exact ⟨4 * r, by simp [pos]⟩
  · rintro ⟨i, rfl⟩
    unfold pos
    split
    · exact Or.inr ⟨i / 4, rfl⟩
    · left
      split
      · exact ⟨3 * (i / 4) + 1, by omega, by omega⟩
      · split
        · exact ⟨3 * (i / 4) + 2, by omega, by omega⟩
        · exact ⟨3 * (i / 4) + 3, by omega, by omega⟩

private theorem allowed_infinite : (Set.ofPred allowed).Infinite := by
  have h : Set.ofPred allowed = Set.range pos := by
    ext p
    exact pos_image p
  rw [h]
  exact Set.infinite_range_of_injective pos_strict.injective

private theorem nth_allowed (j : ℕ) : Nat.nth allowed j = pos j := by
  classical
  have hns := Nat.nth_strictMono allowed_infinite
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases lt_trichotomy (Nat.nth allowed j) (pos j) with h | h | h
    · have hm : allowed (Nat.nth allowed j) :=
        Nat.nth_mem _ (fun hfinite => (allowed_infinite hfinite).elim)
      obtain ⟨i, hi⟩ := (pos_image _).mp hm
      have hil : i < j := pos_strict.lt_iff_lt.mp (by rwa [hi])
      have he := ih i hil
      exact False.elim ((ne_of_lt (hns hil)) (he.trans hi))
    · exact h
    · have hp : allowed (pos j) := (pos_image _).mpr ⟨j, rfl⟩
      let i := Nat.count allowed (pos j)
      have hi : Nat.nth allowed i = pos j := Nat.nth_count hp
      have hil : i < j := hns.lt_iff_lt.mp (by rwa [hi])
      have he := ih i hil
      exact False.elim ((ne_of_lt (pos_strict hil)) (he.symm.trans hi))

private theorem A026218_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (h : A026218 i = A026218 j) : i = j := by
  let p := Nat.nth allowed (i - 1)
  let q := Nat.nth allowed (j - 1)
  have hp : allowed p := Nat.nth_mem _ (fun hfinite => (allowed_infinite hfinite).elim)
  have hq : allowed q := Nat.nth_mem _ (fun hfinite => (allowed_infinite hfinite).elim)
  change (A026177 p + 2) / 3 = (A026177 q + 2) / 3 at h
  have hp' := hp.2
  have hq' := hq.2
  have hval : A026177 p = A026177 q := by omega
  have he : p = q := final_unique (by omega) hval
  have hidx := (Nat.nth_strictMono allowed_infinite).injective he
  omega

private theorem rank_eq {i n : ℕ} (hi : 1 ≤ i) (h : A026218 i = n) : a n = i := by
  unfold a
  have he : {j : ℕ | 1 ≤ j ∧ A026218 j = n} = {i} := by
    ext j
    constructor
    · rintro ⟨hj, hjv⟩
      exact Set.mem_singleton_iff.mpr (A026218_inj hj hi (hjv.trans h.symm))
    · intro hj
      have hji := Set.mem_singleton_iff.mp hj
      subst j
      exact ⟨hi, h⟩
  rw [he]
  simp

private theorem even_rank (r : ℕ) (hr : 0 < r) : a (2 * r) = r + (r + 2) / 3 := by
  let j := 4 * ((r - 1) / 3) + (r - 1) % 3 + 1
  have hp : pos j = 3 * r - 1 := by
    dsimp [pos, j]
    split <;> (try split) <;> (try split) <;> omega
  have hj : j + 1 = r + (r + 2) / 3 := by dsimp [j]; omega
  rw [← hj]
  apply rank_eq (by omega)
  unfold A026218
  rw [show j + 1 - 1 = j by omega]
  change (A026177 (Nat.nth allowed j) + 2) / 3 = 2 * r
  rw [nth_allowed, hp, at_multiple r hr]
  omega

private theorem odd_rank (r : ℕ) : a (2 * r + 1) = 4 * r + 1 := by
  apply rank_eq (by omega)
  unfold A026218
  rw [show 4 * r + 1 - 1 = 4 * r by omega]
  change (A026177 (Nat.nth allowed (4 * r)) + 2) / 3 = 2 * r + 1
  rw [nth_allowed, show pos (4 * r) = 9 * r + 1 by simp [pos], at_one_mod]
  omega

private theorem recurs (n : ℕ) (hn : 8 < n) :
    (a n : ℤ) = a (n - 2) + a (n - 6) - a (n - 8) := by
  by_cases hpar : n % 2 = 0
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = 2 * r := ⟨n / 2, by omega⟩
    rw [show 2 * r - 2 = 2 * (r - 1) by omega,
      show 2 * r - 6 = 2 * (r - 3) by omega,
      show 2 * r - 8 = 2 * (r - 4) by omega,
      even_rank r (by omega), even_rank (r - 1) (by omega),
      even_rank (r - 3) (by omega), even_rank (r - 4) (by omega)]
    omega
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = 2 * r + 1 := ⟨n / 2, by omega⟩
    rw [show 2 * r + 1 - 2 = 2 * (r - 1) + 1 by omega,
      show 2 * r + 1 - 6 = 2 * (r - 3) + 1 by omega,
      show 2 * r + 1 - 8 = 2 * (r - 4) + 1 by omega,
      odd_rank r, odd_rank (r - 1), odd_rank (r - 3), odd_rank (r - 4)]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a026219.main := by
  refine ⟨?_, recurs⟩
  let F : PowerSeries ℤ := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ))
  change F * ((1 - X) ^ 2 * (1 + X) ^ 2 * (1 - X + X ^ 2) * (1 + X + X ^ 2)) =
    X * (1 + 2 * X + 4 * X ^ 2 + X ^ 3 + 4 * X ^ 4 + X ^ 5 + 3 * X ^ 6)
  have hmul : F * ((1 - X) ^ 2 * (1 + X) ^ 2 * (1 - X + X ^ 2) * (1 + X + X ^ 2)) =
      F - F * X ^ 2 - F * X ^ 6 + F * X ^ 8 := by ring
  have hnum : (X : PowerSeries ℤ) * (1 + 2 * X + 4 * X ^ 2 + X ^ 3 + 4 * X ^ 4 + X ^ 5 + 3 * X ^ 6) =
      X ^ 1 + (2 : ℤ) • X ^ 2 + (4 : ℤ) • X ^ 3 + X ^ 4 +
        (4 : ℤ) • X ^ 5 + X ^ 6 + (3 : ℤ) • X ^ 7 := by
    simp only [zsmul_eq_mul]
    push_cast
    ring
  rw [hmul, hnum]
  ext n
  simp only [map_add, map_sub, map_zsmul, coeff_mul_X_pow', coeff_X_pow, F, coeff_mk]
  by_cases hn : 8 < n
  · have h := recurs n hn
    simp only [show 2 ≤ n by omega, show 6 ≤ n by omega, show 8 ≤ n by omega,
      show n ≠ 0 by omega, show n - 2 ≠ 0 by omega, show n - 6 ≠ 0 by omega,
      show n - 8 ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega,
      show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega,
      show n ≠ 6 by omega, show n ≠ 7 by omega, if_true, if_false]
    simp
    omega
  · have h1 : a 1 = 1 := by simpa using odd_rank 0
    have h2 : a 2 = 2 := by simpa using even_rank 1 (by decide)
    have h3 : a 3 = 5 := by simpa using odd_rank 1
    have h4 : a 4 = 3 := by simpa using even_rank 2 (by decide)
    have h5 : a 5 = 9 := by simpa using odd_rank 2
    have h6 : a 6 = 4 := by simpa using even_rank 3 (by decide)
    have h7 : a 7 = 13 := by simpa using odd_rank 3
    have h8 : a 8 = 6 := by simpa using even_rank 4 (by decide)
    interval_cases n <;> norm_num [h1, h2, h3, h4, h5, h6, h7, h8]