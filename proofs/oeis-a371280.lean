import OMAStatements.S_oeis_a371280

namespace OMA.S_oeis_a371280

private theorem eraseDups_loop_nodup (xs acc : List ℚ) (h : acc.Nodup) :
    (List.eraseDupsBy.loop (· == ·) xs acc).Nodup := by
  induction xs generalizing acc with
  | nil =>
    change acc.reverse.Nodup
    exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    rw [List.eraseDupsBy.loop]
    split
    · exact ih acc h
    · rename_i hnew
      apply ih
      refine List.nodup_cons.mpr ⟨fun hx => ?_, h⟩
      have hs : acc.any (fun y => x == y) = true :=
        List.any_eq_true.mpr ⟨x, hx, by simp⟩
      simp [hs] at hnew

private theorem eraseDups_of_nodup (xs : List ℚ) (h : xs.Nodup) :
    xs.eraseDups = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    have hf : (xs.filter fun y => !(y == x)) = xs := by
      apply List.filter_eq_self.mpr
      intro y hy
      have hne : y ≠ x := fun e => hx (e ▸ hy)
      simp [hne]
    rw [List.eraseDups_cons, hf, ih hxs]

private theorem cumulative_nodup (n : ℕ) : (cumulative n).Nodup := by
  cases n with
  | zero => simp [cumulative]
  | succ n =>
    cases n with
    | zero => simp [cumulative]
    | succ n =>
      rw [cumulative]
      exact eraseDups_loop_nodup _ [] List.nodup_nil

private theorem cumulative_prefix_succ (n : ℕ) :
    cumulative n <+: cumulative (n + 1) := by
  cases n with
  | zero => exact List.nil_prefix
  | succ n =>
    rw [cumulative, List.eraseDups_append, eraseDups_of_nodup _ (cumulative_nodup _)]
    exact List.prefix_append _ _

private theorem cumulative_prefix {n m : ℕ} (h : n ≤ m) :
    cumulative n <+: cumulative m := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (cumulative_prefix_succ _)

private theorem generated_one : ∃ n : ℕ, (1 : ℚ) ∈ cumulative n :=
  ⟨1, by simp [cumulative]⟩

private theorem generated_div {x y : ℚ} (hx : ∃ n : ℕ, x ∈ cumulative n)
    (hy : ∃ n : ℕ, y ∈ cumulative n) :
    ∃ n : ℕ, x / (1 + y) ∈ cumulative n := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  have hx' : x ∈ cumulative (max i j + 1) :=
    (cumulative_prefix (Nat.le_succ_of_le (le_max_left i j))).subset hi
  have hy' : y ∈ cumulative (max i j + 1) :=
    (cumulative_prefix (Nat.le_succ_of_le (le_max_right i j))).subset hj
  refine ⟨max i j + 2, ?_⟩
  rw [cumulative, List.mem_eraseDups, List.mem_append]
  exact Or.inr (List.mem_flatMap.mpr ⟨x, hx', List.mem_map.mpr ⟨y, hy', rfl⟩⟩)

private theorem generated_fraction (b a : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ n : ℕ, (a : ℚ) / (b : ℚ) ∈ cumulative n := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt ha)
      simpa only [div_self haQ] using generated_one
    have haQ : (0 : ℚ) < a := by exact_mod_cast ha
    have hbQ : (0 : ℚ) < b := by exact_mod_cast (ha.trans hlt)
    have hdQ : (0 : ℚ) < (b : ℚ) - a := sub_pos.mpr (by exact_mod_cast hlt)
    by_cases hsmall : a ≤ b - a
    · have ht := ih (b - a) (by omega) a ha hsmall
      have heq :
          ((a : ℚ) / ((b - a : ℕ) : ℚ)) / (1 + (a : ℚ) / ((b - a : ℕ) : ℚ)) =
            (a : ℚ) / (b : ℚ) := by
        rw [Nat.cast_sub hab]
        field_simp [ne_of_gt hbQ, ne_of_gt hdQ]
        ring
      rw [← heq]
      exact generated_div ht ht
    · have ht := ih a hlt (b - a) (by omega) (by omega)
      have heq : (1 : ℚ) / (1 + ((b - a : ℕ) : ℚ) / a) = (a : ℚ) / (b : ℚ) := by
        rw [Nat.cast_sub hab]
        field_simp [ne_of_gt haQ, ne_of_gt hbQ]
        ring
      rw [← heq]
      exact generated_div generated_one ht

private theorem generated_rat (q : ℚ) (hq : 0 < q) (hq1 : q ≤ 1) :
    ∃ n : ℕ, q ∈ cumulative n := by
  let a := q.num.natAbs
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  have ha : 0 < a := Int.natAbs_pos.mpr (ne_of_gt hnum)
  have hcast : (a : ℤ) = q.num := Int.natAbs_of_nonneg hnum.le
  have heq : (a : ℚ) / (q.den : ℚ) = q := by
    rw [← Int.cast_natCast, hcast, Rat.num_div_den]
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hle : (a : ℚ) ≤ (q.den : ℚ) := by
    have h := (div_le_iff₀ hd).mp (heq.symm ▸ hq1)
    simpa only [one_mul] using h
  rw [← heq]
  exact generated_fraction q.den a ha (by exact_mod_cast hle)

private theorem getElem?_of_prefix {xs ys : List ℚ} (hp : xs <+: ys)
    {i : ℕ} {q : ℚ} (h : xs[i]? = some q) : ys[i]? = some q := by
  obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.prefix_iff_getElem?.mp hp i hi, heq]

private theorem occursAt_unique {q : ℚ} {i j : ℕ}
    (hi : occursAt q i) (hj : occursAt q j) : i = j := by
  obtain ⟨hi1, n, hn⟩ := hi
  obtain ⟨hj1, m, hm⟩ := hj
  have hn' := getElem?_of_prefix (cumulative_prefix (le_max_left n m)) hn
  have hm' := getElem?_of_prefix (cumulative_prefix (le_max_right n m)) hm
  have hi' := (List.getElem?_eq_some_iff.mp hn').choose
  have heq : i - 1 = j - 1 :=
    (List.getElem?_inj hi' (cumulative_nodup (max n m))).mp (hn'.trans hm'.symm)
  omega

end OMA.S_oeis_a371280

open OMA.S_oeis_a371280 in
theorem OMA.solution : type_of% @OMA.S_oeis_a371280.main := by
  intro q hq hq1
  obtain ⟨n, hn⟩ := generated_rat q hq hq1
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hn
  have hocc : occursAt q (i + 1) := ⟨by omega, n, by simpa using hi⟩
  exact ⟨i + 1, hocc, fun _ hk => occursAt_unique hk hocc⟩
