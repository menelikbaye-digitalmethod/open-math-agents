import OMAStatements.S_oeis_a069197

-- Reduction oeis-a069197.R1 of A069197 (a(1)=1, a(2)=4, Collatz-Fibonacci recurrence)
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A069197: divergence is equivalent to "not eventually periodic"

The sequence is `a 0 = 0`, `a 1 = 1`, `a 2 = 4` and
`a (n+2) = step (a (n+1) + a n)` where `step s = s/3` if `3 | s`, `s/2` if `2 | s` and `s` otherwise.

The conjecture is `Tendsto a atTop atTop`.  The content of this reduction is a structural theorem:

* `step s = m` forces `s ≤ 3*m` (the step only ever divides by `1`, `2` or `3`);
* hence if a value `m` is taken infinitely often and all sufficiently late terms are `≥ m`, the
  pair `(a (n-2), a (n-1))` before such a term lies in the finite set
  `{(x,y) | m ≤ x ∧ m ≤ y ∧ x + y ≤ 3*m}`; two occurrences share a pair, and the deterministic
  recurrence then makes the sequence eventually periodic;
* if the sequence does not tend to infinity, some bound `B` is met infinitely often, and the least
  value `m` with infinitely many terms `≤ m` gives exactly the situation above;
* an eventually periodic sequence is bounded.

Hence: divergence fails  ⟺  the orbit is eventually periodic.  This is proved in `main` (the
`step_le` / `future_eq` lemmas are the two ingredients); what remains are the two cycle shapes:

* `H1`: there is no eventually constant tail (no fixed point of the pair map is reached);
* `H2`: there is no eventually periodic tail with period at least two (no genuine cycle).

These are the two halves of "the orbit is not eventually periodic", and neither alone implies
divergence, so the reduction is a genuine case split of the remaining Collatz-type difficulty.

Reference: https://oeis.org/A069197
-/

namespace OMA.R_oeis_a069197_R1

open OMA.S_oeis_a069197

/-- There is no eventually constant tail: every value is eventually left behind. -/
def H1 : Prop := ∀ N c : ℕ, ∃ n ≥ N, a n ≠ c

/-- There is no eventually periodic tail of period at least two. -/
def H2 : Prop := ∀ N T : ℕ, 2 ≤ T → ∃ n ≥ N, a (n + T) ≠ a n

/-- The defining recurrence, at index `n + 3`. -/
lemma a_rec (n : ℕ) : a (n + 3) = step (a (n + 2) + a (n + 1)) := rfl

/-- `step s = m` forces `s ≤ 3 * m`: the step only ever divides by `1`, `2` or `3`. -/
lemma step_le {s m : ℕ} (h : step s = m) : s ≤ 3 * m := by
  unfold step at h
  split_ifs at h with h3 h2
  · have hmul : 3 * (s / 3) = s := Nat.mul_div_cancel' h3
    omega
  · have hmul : 2 * (s / 2) = s := Nat.mul_div_cancel' h2
    omega
  · omega

/-- Equal consecutive pairs give equal futures. -/
lemma future_eq {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h0 : a p = a q) (h1 : a (p + 1) = a (q + 1)) :
    ∀ k : ℕ, a (p + k) = a (q + k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k
      · simpa using h0
      · simpa using h1
    · have e1 : a (p + k) = step (a (p + k - 1) + a (p + k - 2)) := by
        have h := a_rec (p + k - 3)
        rwa [show p + k - 3 + 3 = p + k by omega,
             show p + k - 3 + 2 = p + k - 1 by omega,
             show p + k - 3 + 1 = p + k - 2 by omega] at h
      have e2 : a (q + k) = step (a (q + k - 1) + a (q + k - 2)) := by
        have h := a_rec (q + k - 3)
        rwa [show q + k - 3 + 3 = q + k by omega,
             show q + k - 3 + 2 = q + k - 1 by omega,
             show q + k - 3 + 1 = q + k - 2 by omega] at h
      have i1 : a (p + k - 1) = a (q + k - 1) := by
        have h := ih (k - 1) (by omega)
        rwa [show p + (k - 1) = p + k - 1 by omega,
             show q + (k - 1) = q + k - 1 by omega] at h
      have i2 : a (p + k - 2) = a (q + k - 2) := by
        have h := ih (k - 2) (by omega)
        rwa [show p + (k - 2) = p + k - 2 by omega,
             show q + (k - 2) = q + k - 2 by omega] at h
      rw [e1, e2, i1, i2]

/-- Two equal pairs `(a (p-2), a (p-1)) = (a (q-2), a (q-1))` give an eventual period `q - p`
starting at `p - 2`. -/
lemma periodic_of_pair {p q : ℕ} (hp : 3 ≤ p) (hpq : p < q)
    (h0 : a (p - 2) = a (q - 2)) (h1 : a (p - 1) = a (q - 1)) :
    ∀ n, p - 2 ≤ n → a (n + (q - p)) = a n := by
  have hp' : 1 ≤ p - 2 := by omega
  have hq' : 1 ≤ q - 2 := by omega
  have h0' : a (p - 2) = a (q - 2) := h0
  have h1' : a (p - 2 + 1) = a (q - 2 + 1) := by
    rwa [show p - 2 + 1 = p - 1 by omega, show q - 2 + 1 = q - 1 by omega]
  have hfut : ∀ k : ℕ, a (p - 2 + k) = a (q - 2 + k) := future_eq hp' hq' h0' h1'
  intro n hn
  have h := hfut (n - (p - 2))
  rw [show p - 2 + (n - (p - 2)) = n by omega,
      show q - 2 + (n - (p - 2)) = n + (q - p) by omega] at h
  exact h.symm

/-- An eventually periodic tail contradicts `H1` and `H2`. -/
lemma contradiction_of_periodic (h1 : H1) (h2 : H2) {N T : ℕ} (hT : 0 < T)
    (hper : ∀ n, N ≤ n → a (n + T) = a n) : False := by
  rcases Nat.lt_or_ge 1 T with hT1 | hT2
  · obtain ⟨n, hn, hne⟩ := h2 N T (by omega)
    exact hne (hper n hn)
  · have hTeq : T = 1 := by omega
    obtain ⟨n, hn, hne⟩ := h1 N (a N)
    have hconst : ∀ k : ℕ, a (N + k) = a N := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hs := hper (N + k) (by omega)
        rw [hTeq] at hs
        rw [show N + (k + 1) = N + k + 1 by omega]
        exact hs.trans ih
    have han : a n = a N := by
      have h := hconst (n - N)
      rwa [show N + (n - N) = n by omega] at h
    exact hne han

/-- If the sequence does not tend to infinity, its orbit is eventually periodic. -/
lemma eventually_periodic_of_not_tendsto
    (h : ¬ Filter.Tendsto a Filter.atTop Filter.atTop) :
    ∃ N T : ℕ, 0 < T ∧ ∀ n, N ≤ n → a (n + T) = a n := by
  classical
  rw [Filter.tendsto_atTop_atTop] at h
  push_neg at h
  obtain ⟨B, hB⟩ := h
  have hin : Set.Infinite {n : ℕ | a n < B} := by
    apply Set.infinite_of_forall_exists_gt
    intro i
    obtain ⟨n, hn, hlt⟩ := hB (i + 1)
    exact ⟨n, hlt, by omega⟩
  have hBpos : 0 < B := by
    obtain ⟨n, -, hlt⟩ := hB 0
    omega
  have hne : ∃ m : ℕ, Set.Infinite {n : ℕ | a n ≤ m} := by
    refine ⟨B - 1, ?_⟩
    convert hin using 1
    ext n
    simp only [Set.mem_setOf_eq]
    omega
  set m : ℕ := Nat.find hne with hm
  have hmS : Set.Infinite {n : ℕ | a n ≤ m} := by
    rw [hm]
    exact Nat.find_spec hne
  have hmin : ∀ k : ℕ, k < m → ¬ Set.Infinite {n : ℕ | a n ≤ k} := by
    intro k hk
    rw [hm] at hk
    exact Nat.find_min hne hk
  have hfinSmall : Set.Finite {n : ℕ | a n < m} := by
    have hsub : {n : ℕ | a n < m} ⊆ ⋃ k ∈ (Finset.range m : Set ℕ), {n : ℕ | a n ≤ k} := by
      intro n hn
      simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_range, Set.mem_setOf_eq]
      exact ⟨a n, hn, le_rfl⟩
    refine Set.Finite.subset ?_ hsub
    refine Set.Finite.biUnion (Finset.finite_toSet (Finset.range m)) ?_
    intro k hk
    exact by_contra fun hin => hmin k (by simpa using hk) hin
  obtain ⟨b, hb⟩ := hfinSmall.bddAbove
  have hN0 : ∀ n : ℕ, b < n → m ≤ a n := by
    intro n hn
    by_contra hlt
    push_neg at hlt
    have hle : n ≤ b := hb (show a n < m from hlt)
    omega
  have hI : Set.Infinite ({n : ℕ | a n ≤ m} \ {n : ℕ | n < b + 3}) :=
    hmS.sdiff (Set.finite_Iio (b + 3))
  have hTfin : Set.Finite {p : ℕ × ℕ | m ≤ p.1 ∧ m ≤ p.2 ∧ p.1 + p.2 ≤ 3 * m} := by
    refine Set.Finite.subset
      (Finset.finite_toSet (Finset.range (3 * m + 1) ×ˢ Finset.range (3 * m + 1))) ?_
    rintro ⟨x, y⟩ ⟨hx, hy, hsum⟩
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    omega
  have hmaps : Set.MapsTo (fun n : ℕ => (a (n - 2), a (n - 1)))
      ({n : ℕ | a n ≤ m} \ {n : ℕ | n < b + 3})
      {p : ℕ × ℕ | m ≤ p.1 ∧ m ≤ p.2 ∧ p.1 + p.2 ≤ 3 * m} := by
    rintro n ⟨hnle, hnlt⟩
    simp only [Set.mem_setOf_eq, Set.mem_diff] at hnle hnlt
    have hge : m ≤ a n := hN0 n (by omega)
    have heq : a n = m := by omega
    have hrec : a n = step (a (n - 1) + a (n - 2)) := by
      have h := a_rec (n - 3)
      rwa [show n - 3 + 3 = n by omega,
           show n - 3 + 2 = n - 1 by omega,
           show n - 3 + 1 = n - 2 by omega] at h
    have hsum : a (n - 1) + a (n - 2) ≤ 3 * m := by
      have hstep : step (a (n - 1) + a (n - 2)) = m := by rw [← hrec]; exact heq
      exact step_le hstep
    change m ≤ a (n - 2) ∧ m ≤ a (n - 1) ∧ a (n - 2) + a (n - 1) ≤ 3 * m
    exact ⟨hN0 (n - 2) (by omega), hN0 (n - 1) (by omega), by omega⟩
  obtain ⟨x, hx, y, hy, hxy, hfeq⟩ :=
    Set.Infinite.exists_ne_map_eq_of_mapsTo
      (f := fun n : ℕ => (a (n - 2), a (n - 1))) hI hmaps hTfin
  have hx3 : 3 ≤ x := by
    simp only [Set.mem_diff, Set.mem_setOf_eq] at hx
    omega
  have hy3 : 3 ≤ y := by
    simp only [Set.mem_diff, Set.mem_setOf_eq] at hy
    omega
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · refine ⟨x - 2, y - x, by omega, ?_⟩
    have h0 : a (x - 2) = a (y - 2) := by simpa using congrArg Prod.fst hfeq
    have h1 : a (x - 1) = a (y - 1) := by simpa using congrArg Prod.snd hfeq
    exact periodic_of_pair hx3 hlt h0 h1
  · refine ⟨y - 2, x - y, by omega, ?_⟩
    have h0 : a (y - 2) = a (x - 2) := by simpa using (congrArg Prod.fst hfeq).symm
    have h1 : a (y - 1) = a (x - 1) := by simpa using (congrArg Prod.snd hfeq).symm
    exact periodic_of_pair hy3 hlt h0 h1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069197.main := by
  intro h1 h2
  by_contra h
  obtain ⟨N, T, hT, hper⟩ := eventually_periodic_of_not_tendsto h
  exact contradiction_of_periodic h1 h2 hT hper

end OMA.R_oeis_a069197_R1
