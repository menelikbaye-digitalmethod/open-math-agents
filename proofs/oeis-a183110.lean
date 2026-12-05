import OMAStatements.S_oeis_a183110

namespace OMA.S_oeis_a183110

private def entry (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

private theorem bump (z : ℕ) (l : List ℕ) (i : ℕ) :
    entry ((l.take z).map (· + 1) ++ l.drop z ++ List.replicate (z - l.length) 1) i =
      entry l i + if i < z then 1 else 0 := by
  induction z generalizing l i with
  | zero => simp [entry]
  | succ z ih =>
    cases l with
    | nil =>
      simp only [List.take_nil, List.map_nil, List.drop_nil, List.nil_append,
        List.length_nil, Nat.sub_zero, entry, List.getD_eq_getElem?_getD,
        List.getElem?_nil, Option.getD_none, Nat.zero_add, List.getElem?_replicate]
      split <;> rfl
    | cons x l =>
      cases i with
      | zero => simp [entry]
      | succ i => simpa [entry, List.take_succ_cons, List.drop_succ_cons,
          Nat.succ_sub_succ_eq_sub, Nat.succ_lt_succ_iff] using ih l i

private theorem entry_step (l : List ℕ) (i : ℕ) :
    entry (step l) i = entry l (i+1) + if i < entry l 0 then 1 else 0 := by
  cases l with
  | nil => simp [entry, step]
  | cons z l => simpa [entry, step] using bump z l i

private theorem orbit_succ (n j : ℕ) : orbit n (j+1) = step (orbit n j) := by
  rw [orbit, Function.iterate_succ_apply', orbit]

private theorem entry_orbit_succ (n j i : ℕ) :
    entry (orbit n (j+1)) i = entry (orbit n j) (i+1) +
      if i < entry (orbit n j) 0 then 1 else 0 := by rw [orbit_succ, entry_step]

private theorem tri_succ (m : ℕ) : tri (m+1) = tri m + (m+1) := by
  unfold tri
  rw [show (m+1)*(m+1+1) = m*(m+1)+2*(m+1) by ring]
  omega

-- While the leading entry stays at m, each step shifts the entries and increments
-- the first m. The minimum counts how many increments reach a given entry.
private theorem block (n j m : ℕ) (hm : 0 < m)
    (h : ∀ i, entry (orbit n j) i =
      if i < m-1 then m-i else if i < n - tri (m-1) then 1 else 0)
    (hn : tri (m-1) + m ≤ n) :
    ∀ s ≤ m, ∀ i, entry (orbit n (j+s)) i =
      entry (orbit n j) (i+s) + min s (m-i) := by
  intro s hs
  induction s with
  | zero => simp
  | succ s ih =>
    have ih' := ih (by omega)
    have head : entry (orbit n (j+s)) 0 = m := by
      rw [ih', h]
      split_ifs <;> omega
    intro i
    rw [← Nat.add_assoc, entry_orbit_succ, head, ih']
    rw [show i + 1 + s = i + (s+1) by omega]
    split_ifs <;> omega

private theorem staircase (n m : ℕ) (hm : 0 < m) (hn : tri m ≤ n) :
    ∀ i, entry (orbit n (tri (m-1))) i =
      if i < m-1 then m-i else if i < n - tri (m-1) then 1 else 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hz : m = 0
    · subst m
      intro i
      change entry (orbit n 0) i = (if i < n then 1 else 0)
      simp only [orbit, Function.iterate_zero_apply, entry, List.getD_eq_getElem?_getD,
        List.getElem?_replicate]
      split <;> rfl
    have hm' : 0 < m := by omega
    have ht : tri (m-1) + m = tri m := by
      simpa [show m-1+1 = m by omega] using (tri_succ (m-1)).symm
    rw [tri_succ] at hn
    have hn' : tri m ≤ n := by omega
    have h := ih hm' hn'
    intro i
    rw [Nat.add_sub_cancel, ← ht, block n _ m hm' h (by omega) m le_rfl, h]
    rw [ht]
    split_ifs <;> omega


private theorem positive_orbit (n j : ℕ) : ∀ x ∈ orbit n j, 0 < x := by
  induction j with
  | zero =>
    simp only [orbit, Function.iterate_zero_apply]
    intro x hx
    have := List.eq_of_mem_replicate hx
    omega
  | succ j ih =>
    rw [orbit_succ]
    cases he : orbit n j with
    | nil => simp [step]
    | cons z l =>
      intro x hx
      simp only [step, List.mem_append, List.mem_map] at hx
      rcases hx with (⟨y, _, rfl⟩ | hd) | hr
      · omega
      · apply ih x
        rw [he]
        exact List.mem_cons_of_mem _ (List.mem_of_mem_drop hd)
      · have := List.eq_of_mem_replicate hr
        omega

private theorem entry_ext (l l' : List ℕ)
    (h : ∀ i, entry l i = entry l' i)
    (hl : ∀ x ∈ l, 0 < x) (hl' : ∀ x ∈ l', 0 < x) : l = l' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons y ys =>
      have := h 0
      have := hl' y (by simp)
      simp [entry] at *; omega
  | cons x xs ih =>
    cases l' with
    | nil =>
      have := h 0
      have := hl x (by simp)
      simp [entry] at *; omega
    | cons y ys =>
      have hxy : x = y := by simpa [entry] using h 0
      subst y
      congr 1
      apply ih
      · intro i
        simpa [entry] using h (i+1)
      · exact fun x hx => hl x (List.mem_cons_of_mem _ hx)
      · exact fun x hx => hl' x (List.mem_cons_of_mem _ hx)

private theorem orbit_ext (n j j' : ℕ)
    (h : ∀ i, entry (orbit n j) i = entry (orbit n j') i) : orbit n j = orbit n j' :=
  entry_ext _ _ h (positive_orbit n j) (positive_orbit n j')

-- After the initial blocks, the entries consist of a staircase with a rotating
-- block of r ones added to it. Zero entries represent positions past the list.
private def bit (m r j i : ℕ) : ℕ :=
  if m+1-r ≤ (i+j) % (m+1) then 1 else 0

private def encoding (m r j i : ℕ) : ℕ :=
  if i ≤ m then m-i + bit m r j i else 0

private theorem encoding_step (m r j i : ℕ) :
    encoding m r (j+1) i = encoding m r j (i+1) +
      if i < encoding m r j 0 then 1 else 0 := by
  have shift : bit m r (j+1) i = bit m r j (i+1) := by
    unfold bit
    rw [show i+(j+1) = i+1+j by omega]
  have head : encoding m r j 0 = m + bit m r j 0 := by simp [encoding]
  rw [head]
  rcases lt_trichotomy i m with h | h | h
  · simp only [encoding, if_pos (by omega : i ≤ m), if_pos (by omega : i+1 ≤ m),
      if_pos (by omega : i < m + bit m r j 0), shift]
    omega
  · subst i
    rw [encoding, if_pos le_rfl, Nat.sub_self, Nat.zero_add, shift,
      encoding, if_neg (by omega : ¬m+1 ≤ m), Nat.zero_add]
    have wrap : bit m r j (m+1) = bit m r j 0 := by simp [bit, Nat.add_mod_left]
    rw [wrap]
    unfold bit
    split <;> simp
  · have hb : bit m r j 0 ≤ 1 := by unfold bit; split <;> omega
    simp [encoding, show ¬i ≤ m by omega, show ¬i+1 ≤ m by omega,
      show ¬i < m + bit m r j 0 by omega]

private theorem cycle (n m r : ℕ) (hm : 0 < m) (hr : 0 < r) (hr' : r ≤ m+1)
    (hn : n = tri m + r) :
    ∀ j i, entry (orbit n (tri (m-1) + (r-1) + j)) i = encoding m r j i := by
  have ht : tri (m-1) + m = tri m := by
    simpa [show m-1+1 = m by omega] using (tri_succ (m-1)).symm
  intro j
  induction j with
  | zero =>
    intro i
    rw [Nat.add_zero, block n _ m hm (staircase n m hm (by omega)) (by omega) _ (by omega),
      staircase n m hm (by omega)]
    by_cases hi : i ≤ m
    · simp only [encoding, if_pos hi, bit, Nat.add_zero, Nat.mod_eq_of_lt (by omega : i < m+1)]
      split_ifs <;> omega
    · simp only [encoding, if_neg hi]
      split_ifs <;> omega
  | succ j ih =>
    intro i
    rw [← Nat.add_assoc, entry_orbit_succ, ih, ih, encoding_step]

private theorem least_period (n p : ℕ) (hp : IsEventualPeriod n p)
    (hmin : ∀ q, IsEventualPeriod n q → p ≤ q) : a n = p := by
  exact (show IsLeast {q : ℕ | IsEventualPeriod n q} p from ⟨hp, hmin⟩).csInf_eq

private theorem cycle_period (n m r : ℕ) (hm : 0 < m) (hr : 0 < r) (hr' : r ≤ m+1)
    (hn : n = tri m + r) :
    a n = if r = m+1 then 1 else m+1 := by
  let b := tri (m-1) + (r-1)
  have hc : ∀ j i, entry (orbit n (b+j)) i = encoding m r j i := cycle n m r hm hr hr' hn
  by_cases hfull : r = m+1
  · rw [if_pos hfull]
    apply least_period
    · refine ⟨by omega, b, ?_⟩
      intro j hj
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
      apply orbit_ext
      intro i
      rw [Nat.add_assoc, hc, hc]
      simp [encoding, bit, hfull]
    · exact fun q hq => hq.1
  · rw [if_neg hfull]
    apply least_period
    · refine ⟨by omega, b, ?_⟩
      intro j hj
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
      apply orbit_ext
      intro i
      rw [Nat.add_assoc, hc, hc]
      simp only [encoding, bit, show i + (d + (m+1)) = (i+d) + (m+1) by omega,
        Nat.add_mod_right]
    · intro q hq
      by_contra! hq'
      obtain ⟨hq, N, hN⟩ := hq
      let d := N*(m+1)
      have hd : N ≤ b+d := by
        have : N ≤ N*(m+1) := Nat.le_mul_of_pos_right N (by omega)
        omega
      have he : ∀ i, encoding m r (d+q) i = encoding m r d i := by
        intro i
        rw [← hc, ← hc, ← Nat.add_assoc, hN _ hd]
      have reduce (i j : ℕ) : bit m r (d+j) i = bit m r j i := by
        simp only [bit, d]
        rw [show i+(N*(m+1)+j) = (i+j)+N*(m+1) by omega]
        simp
      have reduce' (i : ℕ) : bit m r d i = bit m r 0 i := by simpa using reduce i 0
      have hb (i : ℕ) (hi : i ≤ m) : bit m r q i = bit m r 0 i := by
        have e := he i
        simp only [encoding, if_pos hi, reduce, reduce', Nat.add_left_cancel_iff] at e
        exact e
      -- A shorter shift would place a 1 immediately before a 0 in the
      -- unshifted block, whose bits are nondecreasing on these indices.
      have h1 := hb (m-q) (by omega)
      have h2 := hb (m-q+1) (by omega)
      unfold bit at h1 h2
      simp only [Nat.add_zero] at h1 h2
      simp only [show m-q+q = m by omega, Nat.mod_eq_of_lt (by omega : m < m+1),
        Nat.mod_eq_of_lt (by omega : m-q < m+1)] at h1
      simp only [show m-q+1+q = m+1 by omega, Nat.mod_self,
        Nat.mod_eq_of_lt (by omega : m-q+1 < m+1)] at h2
      split_ifs at h1 h2 <;> omega

end OMA.S_oeis_a183110

open OMA.S_oeis_a183110 in
theorem OMA.solution : type_of% @OMA.S_oeis_a183110.main := by
  intro k n hk hlo hhi
  obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
  rw [Nat.add_sub_cancel] at hlo
  rw [tri_succ] at hhi ⊢
  by_cases hm : m = 0
  · subst m
    have hn : n = 1 := by
      have : tri 0 = 0 := rfl
      omega
    subst n
    rw [if_pos (by decide : 1 = tri 0 + (0+1))]
    apply least_period
    · have h (j : ℕ) : orbit 1 j = [1] := by
        induction j with
        | zero => rfl
        | succ j ih => rw [orbit_succ, ih]; rfl
      exact ⟨by omega, 0, fun j _ => (h _).trans (h j).symm⟩
    · exact fun q hq => hq.1
  · let r := n - tri m
    have hn : n = tri m + r := by dsimp [r]; omega
    have hr : 0 < r := by omega
    have hr' : r ≤ m+1 := by omega
    rw [cycle_period n m r (by omega) hr hr' hn]
    by_cases h : r = m+1
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
