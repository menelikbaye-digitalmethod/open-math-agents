import OMAReductions.R_Erdos472_erdos_472_R1

/-!
# Erdős 472, step `R1.H1`: a never-stalling greedy list gives an Ulam prime extension

Let `s k` be the list after `k` greedy steps. Since the process never stalls, every step appends
`last + p - 1` with `p` the `find?` result, so `|s k| = |L| + k` and the lists are prefixes of
each other. Put `m = |L|` and `q j = (s j)[j]`; then `(s k)[j] = q j` for all `j < m + k`.
* `q` is prime (seed, or the `find?` test) and strictly increasing (seed sortedness, or
  `p ≥ 2`), so every `s k` is strictly increasing.
* For `t ≥ m`, `q t = q (t - 1) + p - 1` with `p = q i`, `i < t`; and in a strictly increasing
  list `find?` returns the least element passing the test (`find_min`), so `q t` is the least
  eligible prime.
-/

-- Adapted from the merged E472R1H1 greedy-list proof.
namespace OMA.E472R1H1

/-- One greedy step of the list process. -/
def step (prev : List ℕ) : List ℕ :=
  match prev.find? (fun p => decide (Nat.Prime (prev.getLastD 0 + p - 1))) with
  | some p => prev ++ [prev.getLastD 0 + p - 1]
  | none => prev

/-- `k` greedy steps from the seed `L`. -/
def seq (L : List ℕ) (k : ℕ) : List ℕ := Nat.rec L (fun _ prev => step prev) k


/-- In a strictly increasing list, `find?` returns the least element satisfying the test. -/
theorem find_min {P : ℕ → Bool} : ∀ {l : List ℕ} {p : ℕ}, l.Pairwise (· < ·) →
    l.find? P = some p → ∀ y ∈ l, P y = true → p ≤ y
  | [], _, _, h, _, _, _ => by simp at h
  | a :: l, p, hl, h, y, hy, hPy => by
    rw [List.pairwise_cons] at hl
    by_cases ha : P a = true
    · rw [List.find?_cons_of_pos ha] at h
      cases h
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_rfl
      · exact (hl.1 y hy).le
    · rw [List.find?_cons_of_neg ha] at h
      rcases List.mem_cons.mp hy with rfl | hy
      · exact absurd hPy ha
      · exact find_min hl.2 h y hy hPy

theorem getElem?_of_prefix {xs ys : List ℕ} (h : xs <+: ys) {i : ℕ} (hi : i < xs.length) :
    ys[i]? = xs[i]? := by
  obtain ⟨t, rfl⟩ := h
  exact List.getElem?_append_left hi

end OMA.E472R1H1

open OMA.E472R1H1 in
theorem OMA.solution : OMA.R_Erdos472_erdos_472_R1.H1 := by
  rintro ⟨L, hne, hLp, hLs, hall⟩
  set m := L.length with hm
  have hm1 : 0 < m := List.length_pos_iff.mpr hne
  let s := seq L
  -- each step really appends `last + p - 1`, with `p` the `find?` result
  have hstep : ∀ k, ∃ p, (s k).find? (fun p => decide (Nat.Prime ((s k).getLastD 0 + p - 1)))
      = some p ∧ s (k + 1) = s k ++ [(s k).getLastD 0 + p - 1] := by
    intro k
    obtain ⟨p0, hp0, hpr⟩ := hall k
    cases hf : (s k).find? (fun p => decide (Nat.Prime ((s k).getLastD 0 + p - 1))) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (decide_eq_true hpr) (hf p0 hp0)
    | some p =>
      refine ⟨p, rfl, ?_⟩
      change step (s k) = _
      unfold step
      rw [hf]
  have hlen : ∀ k, (s k).length = m + k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨p, -, hk⟩ := hstep k
      rw [hk, List.length_append, ih]; simp; omega
  have hpre : ∀ k k', k ≤ k' → s k <+: s k' := by
    intro k k' hkk
    induction k', hkk using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ k' _ ih =>
      obtain ⟨p, -, hk⟩ := hstep k'
      rw [hk]; exact ih.trans (List.prefix_append _ _)
  set q : ℕ → ℕ := fun j => ((s j)[j]?).getD 0 with hq
  have hget : ∀ k j, j < m + k → (s k)[j]? = some (q j) := by
    intro k j hj
    have hj' : j < (s j).length := by rw [hlen]; omega
    have hjk : j < (s k).length := by rw [hlen]; omega
    have e1 := getElem?_of_prefix (hpre j (max j k) (le_max_left _ _)) hj'
    have e2 := getElem?_of_prefix (hpre k (max j k) (le_max_right _ _)) hjk
    rw [← e2, e1, hq]
    simp only
    rw [List.getElem?_eq_getElem hj']
    rfl
  have hlast : ∀ k, (s k).getLastD 0 = q (m + k - 1) := by
    intro k
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hlen, hget k _ (by omega)]
    rfl
  -- the new term
  have hnew : ∀ k, ∃ p ∈ s k, (q (m + k)).Prime ∧ q (m + k) = q (m + k - 1) + p - 1 ∧
      ∀ y ∈ s k, (q (m + k - 1) + y - 1).Prime → (s k).Pairwise (· < ·) → p ≤ y := by
    intro k
    obtain ⟨p, hf, hk⟩ := hstep k
    have hval : q (m + k) = (s k).getLastD 0 + p - 1 := by
      have h1 := hget (k + 1) (m + k) (by omega)
      rw [hk, ← hlen k, List.getElem?_concat_length] at h1
      have h2 := (Option.some.inj h1).symm
      rwa [hlen k] at h2
    refine ⟨p, List.mem_of_find?_eq_some hf, ?_, ?_, ?_⟩
    · rw [hval]; simpa using List.find?_some hf
    · rw [hval, hlast]
    · intro y hy hyP hsorted
      refine find_min hsorted hf y hy ?_
      rw [hlast]; exact decide_eq_true hyP
  have hmem (k y) (hy : y ∈ s k) : ∃ i, i < m+k ∧ y=q i := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hy
    have hi' : i < m + k := by
      have := (List.getElem?_eq_some_iff.mp hi).1; rw [hlen] at this; exact this
    rw [hget k i hi'] at hi
    exact ⟨i, hi', (Option.some.inj hi).symm⟩
  -- the seed
  have hseed : ∀ i (hi : i < m), q i = L[i] := by
    intro i hi
    have := hget 0 i (by omega)
    rw [show s 0 = L from rfl, List.getElem?_eq_getElem hi] at this
    exact (Option.some.inj this).symm
  -- all terms are prime
  have hprime : ∀ j, (q j).Prime := by
    intro j
    rcases Nat.lt_or_ge j m with hj | hj
    · rw [hseed j hj]; exact hLp _ (List.getElem_mem _)
    · obtain ⟨p, -, hp, -⟩ := hnew (j - m)
      rwa [show m + (j - m) = j by omega] at hp
  -- strictly increasing
  have hmono : StrictMono q := by
    apply strictMono_nat_of_lt_succ
    intro j
    rcases Nat.lt_or_ge (j + 1) m with hj | hj
    · rw [hseed j (by omega), hseed (j + 1) hj]
      exact List.pairwise_iff_getElem.mp hLs j (j + 1) (by omega) hj (by omega)
    · obtain ⟨p, hp, -, hval, -⟩ := hnew (j + 1 - m)
      obtain ⟨i, -, rfl⟩ := hmem _ p hp
      have h2 := (hprime i).two_le
      rw [show m + (j + 1 - m) = j + 1 by omega, show j + 1 - 1 = j by omega] at hval
      omega
  have hsorted (k) : (s k).Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have val (a) (ha : a < (s k).length) : (s k)[a] = q a := by
      exact Option.some.inj ((List.getElem?_eq_getElem ha).symm.trans (hget k a (by rwa [← hlen])))
    simpa only [val i hi, val j hj] using hmono hij
  refine ⟨m, q, ⟨by omega, fun i _ => hprime i, fun i j hij _ => hmono hij⟩, ?_⟩
  intro t ht
  obtain ⟨p, hp, hpr, hval, hmin⟩ := hnew (t - m)
  rw [show m + (t - m) = t by omega] at hpr hval hmin
  obtain ⟨i, hi, rfl⟩ := hmem _ p hp
  rw [show m + (t - m) = t by omega] at hi
  constructor
  · exact ⟨hpr, hmono (by omega), i, hi, hval⟩
  · rintro r ⟨hr, -, j, hj, rfl⟩
    have hqj := List.mem_iff_getElem?.mpr ⟨j, hget (t-m) j (by omega : j < m+(t-m))⟩
    have := hmin (q j) hqj hr (hsorted _)
    rw [hval]; omega
