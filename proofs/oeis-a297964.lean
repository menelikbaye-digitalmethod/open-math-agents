import OMAStatements.S_oeis_a297964
import Mathlib

/-!
# A297964: every integer occurs infinitely often, and consecutive terms differ by at most 1

Write `a(n) = b(n-1) + 2 b(n-2)` with `b` the increasing complement of `a`.

* Gaps. Consecutive terms of `b` differ by 1 or 2 and two gaps of 2 never follow each other, since
  consecutive terms of `a` differ by at least 3. Hence `a(n) - a(n-1)` is 3, 4 or 5, which is the
  second claim.
* Self-similarity. The first term of `b` after `a(j)` has index `a(j) - j - 1`. Reading the
  recurrence at the indices `a(j) - j` and `a(j) - j + 1` gives `a(a(j) - j) = 3 a(j) - 1` and
  `a(a(j) - j + 1) = 3 a(j) + 4`, that is `d(a(j) - j) = -1 - d(j)` and `d(a(j) - j + 1) = -d(j)`
  for `d(n) = a(n) - 4n`.
* So from a value `v` of `d` one reaches `-1 - v` and then `v + 1`: `d` is unbounded in both
  directions. As `|d(n)| <= n + 2`, large values occur at large indices, and a sequence moving by
  steps of at most 1 passes through every integer between a high and a later low value.
-/

namespace OMA.P_oeis_a297964

open OMA.S_oeis_a297964

/-- The hypotheses of `IsSol` in a convenient form. -/
structure Sol (a b : ℕ → ℕ) : Prop where
  ha : StrictMono a
  hb : StrictMono b
  hdisj : ∀ z, z ∈ Set.range a → z ∉ Set.range b
  hmem : ∀ z, 1 ≤ z → z ∈ Set.range a ∨ z ∈ Set.range b
  a0 : a 0 = 1
  a1 : a 1 = 2
  b0 : b 0 = 3
  hrec : ∀ m, a (m + 2) = b (m + 1) + 2 * b m

variable {a b : ℕ → ℕ}

theorem sol_of_isSol (h : IsSol a b) : Sol a b := by
  obtain ⟨ha, hb, hdisj, hunion, a0, a1, b0, hrec⟩ := h
  refine ⟨ha, hb, fun z hz => Set.disjoint_left.mp hdisj hz, ?_, a0, a1, b0, ?_⟩
  · intro z hz
    have hz' : z ∈ Set.range a ∪ Set.range b := by rw [hunion]; exact hz
    exact hz'
  · intro m
    have h := hrec (m + 2) (by omega)
    have e1 : m + 2 - 1 = m + 1 := by omega
    have e2 : m + 2 - 2 = m := by omega
    rw [e1, e2, a0, a1, one_mul] at h
    exact h

/-- The successor of `b k` in the range of `b`. -/
theorem next_b (hb : StrictMono b) {k x y : ℕ} (hx : b k = x) (hy : y ∈ Set.range b)
    (hxy : x < y) (hgap : ∀ z, x < z → z < y → z ∉ Set.range b) : b (k + 1) = y := by
  obtain ⟨j, rfl⟩ := hy
  have hkj : k < j := hb.lt_iff_lt.mp (by rw [hx]; exact hxy)
  have h1 : b (k + 1) ≤ b j := hb.monotone (by omega)
  have h2 : x < b (k + 1) := by rw [← hx]; exact hb (by omega)
  by_contra hne
  exact hgap (b (k + 1)) h2 (lt_of_le_of_ne h1 hne) ⟨k + 1, rfl⟩

theorem not_range_between {f : ℕ → ℕ} (hf : StrictMono f) {i z : ℕ} (h1 : f i < z)
    (h2 : z < f (i + 1)) : z ∉ Set.range f := by
  rintro ⟨j, rfl⟩
  have := hf.lt_iff_lt.mp h1
  have := hf.lt_iff_lt.mp h2
  omega

/-- Consecutive terms of `a` (from index 1 on) differ by at least 3. -/
theorem a_gap (s : Sol a b) : ∀ n, 1 ≤ n → a n + 3 ≤ a (n + 1) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases m with _ | m
  · have h : a 2 = b 1 + 2 * b 0 := s.hrec 0
    have hb1 : b 0 < b 1 := s.hb (by norm_num)
    have h1 := s.a1
    have h0 := s.b0
    show a 1 + 3 ≤ a 2
    omega
  · have h1 : a (m + 3) = b (m + 2) + 2 * b (m + 1) := s.hrec (m + 1)
    have h2 : a (m + 2) = b (m + 1) + 2 * b m := s.hrec m
    have hb1 : b m < b (m + 1) := s.hb (by omega)
    have hb2 : b (m + 1) < b (m + 2) := s.hb (by omega)
    show a (m + 2) + 3 ≤ a (m + 3)
    omega

/-- Between `a i` and `a (i+1)` the sequence `b` runs through consecutive integers. -/
theorem inner (s : Sol a b) {i m : ℕ} (hm : b m = a i + 1) :
    ∀ t, a i + 1 + t < a (i + 1) → b (m + t) = a i + 1 + t := by
  intro t
  induction t with
  | zero => intro _; exact hm
  | succ t ih =>
    intro ht
    have h := ih (by omega)
    have hy : a i + 1 + t + 1 ∈ Set.range b := by
      rcases s.hmem (a i + 1 + t + 1) (by omega) with h' | h'
      · exact absurd h' (not_range_between s.ha (i := i) (by omega) (by omega))
      · exact h'
    exact next_b s.hb h hy (by omega) (fun z hz1 hz2 => absurd hz2 (by omega))

theorem step (s : Sol a b) {i m0 : ℕ} (hi : 1 ≤ i) (h0 : m0 + i + 1 = a i)
    (hb0 : b m0 = a i + 1) :
    ∃ m, m + (i + 1) + 2 = a (i + 1) ∧ b m + 1 = a (i + 1) ∧ b (m + 1) = a (i + 1) + 1 ∧
      b (m + 2) = a (i + 1) + 2 := by
  have hg := a_gap s i hi
  have hg2 := a_gap s (i + 1) (by omega)
  obtain ⟨T, hT⟩ : ∃ T, a i + 2 + T = a (i + 1) := ⟨a (i + 1) - a i - 2, by omega⟩
  have h1 := inner s hb0 T (by omega)
  have h2 : b (m0 + T + 1) = a (i + 1) + 1 := by
    have hy : a (i + 1) + 1 ∈ Set.range b := by
      rcases s.hmem (a (i + 1) + 1) (by omega) with h' | h'
      · exact absurd h' (not_range_between s.ha (i := i + 1) (by omega) (by omega))
      · exact h'
    refine next_b s.hb h1 hy (by omega) (fun z hz1 hz2 => ?_)
    have hz : z = a (i + 1) := by omega
    rw [hz]
    exact s.hdisj _ ⟨i + 1, rfl⟩
  have h3 : b (m0 + T + 1 + 1) = a (i + 1) + 2 := by
    have hy : a (i + 1) + 2 ∈ Set.range b := by
      rcases s.hmem (a (i + 1) + 2) (by omega) with h' | h'
      · exact absurd h' (not_range_between s.ha (i := i + 1) (by omega) (by omega))
      · exact h'
    exact next_b s.hb h2 hy (by omega) (fun z hz1 hz2 => absurd hz2 (by omega))
  exact ⟨m0 + T, by omega, by omega, h2, h3⟩

theorem B (s : Sol a b) : ∀ i, 1 ≤ i → ∃ m0, m0 + i + 1 = a i ∧ b m0 = a i + 1 := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact ⟨0, by rw [s.a1], by rw [s.b0, s.a1]⟩
  | succ i hi ih =>
    obtain ⟨m0, h0, hb0⟩ := ih
    obtain ⟨m, hm, _, hm1, _⟩ := step s hi h0 hb0
    exact ⟨m + 1, by omega, hm1⟩

/-- The self-similarity: `a (a j - j) = 3 a j - 1` and `a (a j - j + 1) = 3 a j + 4`. -/
theorem R (s : Sol a b) : ∀ j, 2 ≤ j →
    ∃ n, 2 ≤ n ∧ n + j = a j ∧ a n + 1 = 3 * a j ∧ a (n + 1) = 3 * a j + 4 := by
  intro j hj
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨m0, h0, hb0⟩ := B s i (by omega)
  obtain ⟨m, hm, hm0, hm1, hm2⟩ := step s (by omega) h0 hb0
  have r1 : a (m + 2) = b (m + 1) + 2 * b m := s.hrec m
  have r2 : a (m + 2 + 1) = b (m + 2) + 2 * b (m + 1) := s.hrec (m + 1)
  exact ⟨m + 2, by omega, by omega, by omega, by omega⟩

theorem dR (s : Sol a b) : ∀ j, 2 ≤ j →
    ∃ n, 2 ≤ n ∧ d a n = -1 - d a j ∧ d a (n + 1) = - d a j := by
  intro j hj
  obtain ⟨n, hn, h1, h2, h3⟩ := R s j hj
  refine ⟨n, hn, ?_, ?_⟩
  · unfold d; omega
  · unfold d; push_cast; omega

theorem b_ge (s : Sol a b) (k : ℕ) : 3 ≤ b k := by
  have h := s.hb.monotone (Nat.zero_le k)
  rw [s.b0] at h
  exact h

theorem a_close (s : Sol a b) {p q : ℕ} (hp : p ∈ Set.range a) (hq : q ∈ Set.range a)
    (h3 : 3 ≤ p) (hpq : p < q) (hq3 : q < p + 3) : False := by
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨j, rfl⟩ := hq
  have hij : i < j := s.ha.lt_iff_lt.mp hpq
  have hi : 1 ≤ i := by
    by_contra h
    have h0 : i = 0 := by omega
    rw [h0, s.a0] at h3
    omega
  have h1 := a_gap s i hi
  have h2 := s.ha.monotone (show i + 1 ≤ j by omega)
  omega

theorem b_gap_le (s : Sol a b) (k : ℕ) : b (k + 1) ≤ b k + 2 := by
  by_contra h
  have h3 := b_ge s k
  have n1 : b k + 1 ∉ Set.range b := not_range_between s.hb (i := k) (by omega) (by omega)
  have n2 : b k + 2 ∉ Set.range b := not_range_between s.hb (i := k) (by omega) (by omega)
  have m1 := (s.hmem (b k + 1) (by omega)).resolve_right n1
  have m2 := (s.hmem (b k + 2) (by omega)).resolve_right n2
  exact a_close s m1 m2 (by omega) (by omega) (by omega)

theorem b_no_two (s : Sol a b) (k : ℕ) (h1 : b (k + 1) = b k + 2)
    (h2 : b (k + 1 + 1) = b (k + 1) + 2) : False := by
  have h3 := b_ge s k
  have n1 : b k + 1 ∉ Set.range b := not_range_between s.hb (i := k) (by omega) (by omega)
  have n2 : b k + 3 ∉ Set.range b := not_range_between s.hb (i := k + 1) (by omega) (by omega)
  have m1 := (s.hmem (b k + 1) (by omega)).resolve_right n1
  have m2 := (s.hmem (b k + 3) (by omega)).resolve_right n2
  exact a_close s m1 m2 (by omega) (by omega) (by omega)

/-- Consecutive differences of `d` lie in `{-1, 0, 1}` from index 3 on. -/
theorem diff (s : Sol a b) (k : ℕ) :
    -1 ≤ d a (k + 3) - d a (k + 2) ∧ d a (k + 3) - d a (k + 2) ≤ 1 := by
  have r1 : a (k + 2) = b (k + 1) + 2 * b k := s.hrec k
  have r2 : a (k + 3) = b (k + 1 + 1) + 2 * b (k + 1) := s.hrec (k + 1)
  have g1 := b_gap_le s k
  have g2 := b_gap_le s (k + 1)
  have l1 : b k < b (k + 1) := s.hb (by omega)
  have l2 : b (k + 1) < b (k + 1 + 1) := s.hb (by omega)
  have key : a (k + 2) + 3 ≤ a (k + 3) ∧ a (k + 3) ≤ a (k + 2) + 5 := by
    constructor
    · omega
    · by_contra hc
      exact b_no_two s k (by omega) (by omega)
  unfold d
  push_cast
  omega

theorem bound2 (s : Sol a b) : ∀ k : ℕ,
    -(k : ℤ) - 4 ≤ d a (k + 2) ∧ d a (k + 2) ≤ (k : ℤ) + 4 := by
  intro k
  induction k with
  | zero =>
    have r : a 2 = b 1 + 2 * b 0 := s.hrec 0
    have g : b 1 ≤ b 0 + 2 := b_gap_le s 0
    have l : b 0 < b 1 := s.hb (by norm_num)
    have h0 := s.b0
    unfold d
    push_cast
    omega
  | succ k ih =>
    have h := diff s k
    show -((k + 1 : ℕ) : ℤ) - 4 ≤ d a (k + 3) ∧ d a (k + 3) ≤ ((k + 1 : ℕ) : ℤ) + 4
    push_cast
    constructor <;> linarith [h.1, h.2, ih.1, ih.2]

theorem reach (s : Sol a b) : ∀ k : ℕ, ∃ j, 2 ≤ j ∧ d a j = d a 2 + k := by
  intro k
  induction k with
  | zero => exact ⟨2, le_refl _, by simp⟩
  | succ k ih =>
    obtain ⟨j, hj, hd⟩ := ih
    obtain ⟨n, hn, hn1, _⟩ := dR s j hj
    obtain ⟨n', hn', _, hn2⟩ := dR s n hn
    exact ⟨n' + 1, by omega, by rw [hn2, hn1, hd]; push_cast; ring⟩

theorem reach_neg (s : Sol a b) : ∀ k : ℕ, ∃ j, 2 ≤ j ∧ d a j = -1 - (d a 2 + k) := by
  intro k
  obtain ⟨j, hj, hd⟩ := reach s k
  obtain ⟨n, hn, hn1, _⟩ := dR s j hj
  exact ⟨n, hn, by rw [hn1, hd]⟩

/-- A discrete intermediate value statement for sequences that drop by at most 1. -/
theorem ivt (f : ℕ → ℤ) (z : ℤ) (p : ℕ) (hstep : ∀ n, p ≤ n → f n - 1 ≤ f (n + 1))
    (hp : z ≤ f p) : ∀ q, p ≤ q → f q ≤ z → ∃ n, p ≤ n ∧ f n = z := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => intro h; exact ⟨p, le_refl _, le_antisymm h hp⟩
  | succ q hq ih =>
    intro h
    by_cases hc : f q ≤ z
    · exact ih hc
    · have h1 := hstep q hq
      exact ⟨q + 1, by omega, by omega⟩

theorem main_proof : ∀ a b : ℕ → ℕ, IsSol a b →
    (∀ z : ℤ, Set.Infinite {n : ℕ | d a n = z}) ∧
    (∀ n : ℕ, 2 < n → -2 < d a n - d a (n - 1) ∧ d a n - d a (n - 1) < 2) := by
  intro a b h
  have s := sol_of_isSol h
  constructor
  · intro z
    apply Set.infinite_of_forall_exists_gt
    intro N
    have hz0 := abs_nonneg z
    have hz1 := le_abs_self z
    have hz2 := neg_abs_le z
    obtain ⟨j1, hj1, hd1⟩ := reach s (|z| + N + 7 - d a 2).toNat
    obtain ⟨k1, rfl⟩ : ∃ k1, j1 = k1 + 2 := ⟨j1 - 2, by omega⟩
    have hb1 := bound2 s k1
    have t1 := Int.self_le_toNat (|z| + N + 7 - d a 2)
    have h1 : |z| + N + 7 ≤ d a (k1 + 2) := by rw [hd1]; linarith
    obtain ⟨j2, hj2, hd2⟩ := reach_neg s (|z| + (k1 + 2 : ℕ) + 7 - d a 2).toNat
    obtain ⟨k2, rfl⟩ : ∃ k2, j2 = k2 + 2 := ⟨j2 - 2, by omega⟩
    have hb2 := bound2 s k2
    have t2 := Int.self_le_toNat (|z| + (k1 + 2 : ℕ) + 7 - d a 2)
    have h2 : d a (k2 + 2) ≤ -1 - (|z| + (k1 + 2 : ℕ) + 7) := by rw [hd2]; linarith
    have hlt : k1 + 2 ≤ k2 + 2 := by
      have : (k1 : ℤ) + 2 ≤ (k2 : ℤ) + 2 := by push_cast at h2; linarith [hb2.1]
      omega
    obtain ⟨n, hn, hnz⟩ := ivt (d a) z (k1 + 2) (fun n hn => by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
        have h := (diff s k).1
        show d a (k + 2) - 1 ≤ d a (k + 3)
        linarith) (by linarith) (k2 + 2) hlt (by push_cast at h2; linarith)
    refine ⟨n, hnz, ?_⟩
    have : (N : ℤ) < (k1 : ℤ) + 2 := by linarith [hb1.2]
    omega
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have h := diff s k
    have e : k + 3 - 1 = k + 2 := rfl
    rw [e]
    constructor <;> linarith [h.1, h.2]

end OMA.P_oeis_a297964

theorem OMA.solution : type_of% @OMA.S_oeis_a297964.main :=
  OMA.P_oeis_a297964.main_proof
