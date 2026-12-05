import OMAStatements.S_oeis_a359114
/-! The prefix sums `s` grow in unit steps and are unbounded, so every value is hit; hence each `m` is eventually the forced greedy choice. -/
open OMA.S_oeis_a359114

def B (n : ℕ) := (List.range' 1 n).flatMap bin

lemma B1 (n : ℕ) : B (n + 1) = B n ++ bin (n + 1) := by
  simp [B, List.range'_concat, Nat.add_comm]

lemma L (n : ℕ) : n ≤ (B n).length ∧ n ≤ (B n).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 n.add_one_ne_zero)).trans_le
      (List.le_sum_of_mem (List.mem_reverse.2 (List.getLast_mem _)))
    have := List.length_pos_of_sum_pos _ h
    rw [B1, bin, List.length_append, List.sum_append]
    omega

lemma S (n : ℕ) : s n ≤ s (n + 1) ∧ s (n + 1) ≤ s n + 1 := by
  have hn : n < (B (n + 1)).length := (L (n + 1)).1
  obtain ⟨k, _, hk⟩ := List.mem_flatMap.1 (List.getElem_mem hn)
  have := Nat.digits_lt_base' (List.mem_reverse.1 hk)
  have hs := List.sum_take_succ _ _ hn
  rw [show (B (n + 1)).take n = (B n).take n from B1 n ▸ List.take_append_of_le_length (L n).1] at hs
  change s (n + 1) = s n + _ at hs
  omega

lemma Z (n : ℕ) : s n ≤ n ∧ 1 < s (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have := S n
    have := S (n + 2)
    show _ ∧ 1 < s (n + 2 + 1)
    omega

lemma X {n j} (h : n ≤ j) : B n <+: B j :=
  Nat.le_induction List.prefix_rfl (fun j _ h => h.trans (B1 j ▸ List.prefix_append ..)) j h

lemma U (t : ℕ) : t ≤ s (B t).length := by
  obtain ⟨l, hl⟩ := X (L t).1
  rw [s, ← B, ← hl, List.take_left]
  exact (L t).2

lemma H (j : ℕ) {t} (h : t ≤ s j) : ∃ n, s n = t := by
  induction j with
  | zero => exact ⟨0, (Nat.le_zero.1 h).symm⟩
  | succ j ih => exact (le_or_gt t (s j)).elim ih fun _ => ⟨j + 1, by have := S j; omega⟩

lemma T (k : ℕ) : 0 < a (k + 2) ∧ a (k + 2) ∉ terms k := by
  have z := (Z k).2
  obtain ⟨h, g, -⟩ := Nat.sInf_mem (s := {m | 0 < m ∧ m ∉ terms k ∧ 1 < m.gcd (s (k + 2))})
    ⟨((terms k).sum + 1) * s (k + 2), by simp; omega,
      fun h => by have := List.le_sum_of_mem h; nlinarith [(terms k).sum.zero_le], by simpa⟩
  exact ⟨h, g⟩

lemma W {i j x} (h : i ≤ j) (hx : x ∈ terms i) : x ∈ terms j :=
  Nat.le_induction hx (fun _ _ ih => List.mem_cons_of_mem _ ih) j h

lemma E (k : ℕ) : a (k + 1) ∈ terms k := by
  cases k <;> simp [a, terms]

lemma Q {i j} (hi : 1 ≤ i) (h : i < j) : a i ≠ a j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ j by omega)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact fun e => (T k).2 (e ▸ W (by omega) (E i))

lemma R {x k} (hx : x ∈ terms k) : ∃ i, 1 ≤ i ∧ a i = x := by
  induction k with
  | zero => exact ⟨1, le_rfl, by simp_all [terms, a]⟩
  | succ k ih => exact (List.mem_cons.1 hx).elim (fun h => ⟨k + 2, by omega, h.symm⟩) ih

lemma A (m : ℕ) : ∃ k, ∀ x, 0 < x → x ≤ m + 1 → x ∈ terms k := by
  induction m with
  | zero => exact ⟨0, fun x _ _ => by simp [terms]; omega⟩
  | succ m ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨n, hn⟩ := H _ (U ((m + 2) * (j + 2)))
    have := (Z n).1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by nlinarith)
    have hk : j ≤ k := by nlinarith
    have hs := T k
    refine ⟨k + 1, fun x h0 hx => ?_⟩
    obtain hx | rfl := hx.lt_or_eq
    · exact W (by omega) (hj x h0 (by omega))
    by_contra h
    have h2 : a (k + 2) ≤ m + 2 :=
      Nat.sInf_le ⟨h0, fun h' => h (List.mem_cons_of_mem _ h'), by simp [hn]⟩
    have h3 : m + 1 < a (k + 2) := by
      by_contra h4
      exact hs.2 (W hk (hj _ hs.1 (by omega)))
    exact h ((show a (k + 2) = m + 1 + 1 by omega) ▸ List.mem_cons_self)

theorem OMA.solution : type_of% @OMA.S_oeis_a359114.main := by
  refine ⟨fun n hn => ?_, fun i hi j hj e =>
    le_antisymm (not_lt.1 (Q hj · e.symm)) (not_lt.1 (Q hi · e)), fun m hm => ?_⟩
  · rcases n with _ | _ | k
    exacts [absurd hn (by decide), by decide, (T k).1]
  · obtain ⟨k, hk⟩ := A m
    exact R (hk m hm m.le_succ)
