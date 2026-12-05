import OMAStatements.S_oeis_a257902

/-!
# Reduction oeis-a257902.R1 of A257902 (Kimberling's distinct-differences algorithm)

Credit: @perturbedmuffin

The target is the conjunction of four claims, for every `a(1) ≥ 0` and every integer `d(1)`.
This file proves the first two outright: `(a(n))` is a permutation of the nonnegative
integers when `a(1) = 0` and of the positive integers when `a(1) > 0` (`x_surj`, `x_inj`,
`x_pos`). For the difference sequence `(d(n))` it proves injectivity (`y_inj`) and that no
difference after the first is `0` (`y_ne_zero`). What is left is exactly the open core of
the last two claims, surjectivity of `(d(n))`, split by sign:

* `H1`: every positive integer occurs as a difference;
* `H2`: every negative integer occurs as a difference.

For `a(1) = 1`, `d(1) = 0` these are the open OEIS question of A175499 (is it a permutation
of the nonzero integers?), since the algorithm then generates A175498.

Proof of `x_surj` (lemma `reach`): let `m > 0` be unreached while every value in `(0, m)`
is reached by time `K`. For `k ≥ K` the greedy rule rejects the admissible-looking candidate
`a(k+1) = m` only because `m - a(k)` is an earlier difference, and every later `a(k)` exceeds
`m`. These distinct negative differences outnumber all but `K + 1` of the steps, so the
sequence ascends only finitely often and then decreases forever inside the positive integers.
-/

namespace OMA.R_oeis_a257902_R1

open OMA.S_oeis_a257902

/-- Every positive integer occurs in the difference sequence `(d(n))`. -/
def H1 : Prop :=
  ∀ a₁ d₁ : ℤ, 0 ≤ a₁ → 0 ≤ d₁ → ∀ z : ℤ, 0 < z → ∃ k, y a₁ d₁ k = z

/-- Every negative integer occurs in the difference sequence `(d(n))`. -/
def H2 : Prop :=
  ∀ a₁ d₁ : ℤ, 0 ≤ a₁ → 0 ≤ d₁ → ∀ z : ℤ, z < 0 → ∃ k, y a₁ d₁ k = z

/-- Every finite list of integers has a strict upper bound. -/
lemma exists_gt_list (L : List ℤ) : ∃ B : ℤ, ∀ v ∈ L, v < B := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a L ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max (a + 1) B, fun v hv => ?_⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact lt_of_lt_of_le (lt_add_one v) (le_max_left _ _)
    · exact lt_of_lt_of_le (hB v hv) (le_max_right _ _)

/-- `step A D` is the least admissible `h`. -/
lemma step_spec (A D : List ℤ) :
    (-A.headD 0 < step A D ∧ step A D ∉ D ∧ A.headD 0 + step A D ∉ A) ∧
    ∀ h : ℤ, -A.headD 0 < h → h ∉ D → A.headD 0 + h ∉ A → step A D ≤ h := by
  have hbdd : BddBelow {h : ℤ | -A.headD 0 < h ∧ h ∉ D ∧ A.headD 0 + h ∉ A} :=
    ⟨-A.headD 0, fun h hh => le_of_lt hh.1⟩
  have hne : {h : ℤ | -A.headD 0 < h ∧ h ∉ D ∧ A.headD 0 + h ∉ A}.Nonempty := by
    obtain ⟨B₁, hB₁⟩ := exists_gt_list D
    obtain ⟨B₂, hB₂⟩ := exists_gt_list A
    have e1 : B₁ ≤ max (max B₁ (B₂ - A.headD 0)) (-A.headD 0 + 1) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have e2 : B₂ - A.headD 0 ≤ max (max B₁ (B₂ - A.headD 0)) (-A.headD 0 + 1) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have e3 : -A.headD 0 + 1 ≤ max (max B₁ (B₂ - A.headD 0)) (-A.headD 0 + 1) :=
      le_max_right _ _
    refine ⟨max (max B₁ (B₂ - A.headD 0)) (-A.headD 0 + 1), ?_, ?_, ?_⟩
    · linarith
    · intro hmem
      have := hB₁ _ hmem
      linarith
    · intro hmem
      have := hB₂ _ hmem
      linarith
  exact ⟨Int.csInf_mem hne hbdd, fun h h1 h2 h3 => csInf_le hbdd ⟨h1, h2, h3⟩⟩

lemma state_succ (a₁ d₁ : ℤ) (k : ℕ) : state a₁ d₁ (k + 1) =
    (x a₁ d₁ (k + 1) :: (state a₁ d₁ k).1, y a₁ d₁ (k + 1) :: (state a₁ d₁ k).2) := rfl

lemma x_succ (a₁ d₁ : ℤ) (k : ℕ) : x a₁ d₁ (k + 1) = x a₁ d₁ k + y a₁ d₁ (k + 1) := rfl

lemma mem_fst (a₁ d₁ : ℤ) (k : ℕ) (v : ℤ) :
    v ∈ (state a₁ d₁ k).1 ↔ ∃ j ≤ k, x a₁ d₁ j = v := by
  induction k with
  | zero =>
    show v ∈ [a₁] ↔ _
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨0, le_rfl, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      obtain rfl : j = 0 := by omega
      rfl
  | succ k ih =>
    rw [state_succ, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨k + 1, le_rfl, rfl⟩
      · exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_or_ge j (k + 1) with h | h
      · exact Or.inr ⟨j, by omega, rfl⟩
      · obtain rfl : j = k + 1 := by omega
        exact Or.inl rfl

lemma mem_snd (a₁ d₁ : ℤ) (k : ℕ) (v : ℤ) :
    v ∈ (state a₁ d₁ k).2 ↔ ∃ j ≤ k, y a₁ d₁ j = v := by
  induction k with
  | zero =>
    show v ∈ [d₁] ↔ _
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨0, le_rfl, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      obtain rfl : j = 0 := by omega
      rfl
  | succ k ih =>
    rw [state_succ, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨k + 1, le_rfl, rfl⟩
      · exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_or_ge j (k + 1) with h | h
      · exact Or.inr ⟨j, by omega, rfl⟩
      · obtain rfl : j = k + 1 := by omega
        exact Or.inl rfl

/-- The greedy rule in terms of `x` and `y`. -/
lemma spec (a₁ d₁ : ℤ) (k : ℕ) :
    (-x a₁ d₁ k < y a₁ d₁ (k + 1) ∧ (∀ j ≤ k, y a₁ d₁ j ≠ y a₁ d₁ (k + 1)) ∧
      ∀ j ≤ k, x a₁ d₁ j ≠ x a₁ d₁ (k + 1)) ∧
    ∀ h : ℤ, -x a₁ d₁ k < h → (∀ j ≤ k, y a₁ d₁ j ≠ h) →
      (∀ j ≤ k, x a₁ d₁ j ≠ x a₁ d₁ k + h) → y a₁ d₁ (k + 1) ≤ h := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := step_spec (state a₁ d₁ k).1 (state a₁ d₁ k).2
  refine ⟨⟨h1, fun j hj heq => h2 ((mem_snd a₁ d₁ k _).2 ⟨j, hj, heq⟩),
    fun j hj heq => h3 ((mem_fst a₁ d₁ k _).2 ⟨j, hj, heq⟩)⟩, ?_⟩
  intro h hh1 hh2 hh3
  apply h4 h hh1
  · intro hm
    obtain ⟨j, hj, hj'⟩ := (mem_snd a₁ d₁ k h).1 hm
    exact hh2 j hj hj'
  · intro hm
    obtain ⟨j, hj, hj'⟩ := (mem_fst a₁ d₁ k _).1 hm
    exact hh3 j hj hj'

lemma x_pos (a₁ d₁ : ℤ) (k : ℕ) : 0 < x a₁ d₁ (k + 1) := by
  have := (spec a₁ d₁ k).1.1
  rw [x_succ]
  linarith

lemma y_ne_zero (a₁ d₁ : ℤ) (k : ℕ) : y a₁ d₁ (k + 1) ≠ 0 := by
  intro h0
  apply (spec a₁ d₁ k).1.2.2 k le_rfl
  rw [x_succ, h0, add_zero]

lemma x_inj (a₁ d₁ : ℤ) : Function.Injective (x a₁ d₁) := by
  intro i j hij
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact (spec a₁ d₁ k).1.2.2 i (by omega) hij
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact (spec a₁ d₁ k).1.2.2 j (by omega) hij.symm

lemma y_inj (a₁ d₁ : ℤ) : Function.Injective (y a₁ d₁) := by
  intro i j hij
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact (spec a₁ d₁ k).1.2.1 i (by omega) hij
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact (spec a₁ d₁ k).1.2.1 j (by omega) hij.symm

/-- If every value in `(0, m)` is reached by time `K`, then `m` is reached. Otherwise, from time
`K` on, the greedy rule rejects `m` only because `m - a(k)` is an earlier difference; these are
distinct negative differences, so all but `K + 1` steps descend, which is impossible forever
inside the positive integers. -/
lemma reach (a₁ d₁ : ℤ) (m : ℤ) (hm : 0 < m) (K : ℕ)
    (hK : ∀ m' : ℤ, 0 < m' → m' < m → ∃ j ≤ K, x a₁ d₁ j = m') :
    ∃ k, x a₁ d₁ k = m := by
  by_contra hnot
  push Not at hnot
  have hA : ∀ k, K ≤ k → ∃ j ≤ k, y a₁ d₁ j = m - x a₁ d₁ k := by
    intro k hk
    by_contra hne
    push Not at hne
    have hle := (spec a₁ d₁ k).2 (m - x a₁ d₁ k) (by linarith) hne
      (fun j _ hj => hnot j (by rw [hj]; ring))
    have hpos := x_pos a₁ d₁ k
    have hx := x_succ a₁ d₁ k
    have hlt : x a₁ d₁ (k + 1) < m := lt_of_le_of_ne (by linarith) (hnot (k + 1))
    obtain ⟨j, hj, hj'⟩ := hK _ hpos hlt
    exact (spec a₁ d₁ k).1.2.2 j (le_trans hj hk) hj'
  have hB : ∀ k, K + 1 ≤ k → m < x a₁ d₁ k := by
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hpos := x_pos a₁ d₁ k'
    by_contra hle
    push Not at hle
    have hlt : x a₁ d₁ (k' + 1) < m := lt_of_le_of_ne hle (hnot _)
    obtain ⟨j, hj, hj'⟩ := hK _ hpos hlt
    exact (spec a₁ d₁ k').1.2.2 j (by omega) hj'
  have hcount : ∀ N, K ≤ N →
      ((Finset.range (N + 1)).filter (fun j => 0 < y a₁ d₁ j)).card ≤ K + 1 := by
    intro N hN
    classical
    let f : ℕ → ℕ := fun k => if h : K ≤ k then Classical.choose (hA k h) else 0
    have hf : ∀ k, K ≤ k → f k ≤ k ∧ y a₁ d₁ (f k) = m - x a₁ d₁ k := by
      intro k hk
      have := Classical.choose_spec (hA k hk)
      simp only [f, dif_pos hk]
      exact this
    have hmaps : ∀ k ∈ Finset.Icc (K + 1) N,
        f k ∈ (Finset.range (N + 1)).filter (fun j => y a₁ d₁ j < 0) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      obtain ⟨h1, h2⟩ := hf k (by omega)
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [h2]
      linarith [hB k hk.1]
    have hinj : Set.InjOn f (Finset.Icc (K + 1) N) := by
      intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.coe_Icc, Set.mem_Icc] at hk₁ hk₂
      have e1 := (hf k₁ (by omega)).2
      have e2 := (hf k₂ (by omega)).2
      apply x_inj a₁ d₁
      have : m - x a₁ d₁ k₁ = m - x a₁ d₁ k₂ := by rw [← e1, ← e2, heq]
      linarith
    have hcard1 := Finset.card_le_card_of_injOn f hmaps hinj
    rw [Nat.card_Icc] at hcard1
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.range (N + 1)) (fun j => 0 < y a₁ d₁ j)
    have hsub : (Finset.range (N + 1)).filter (fun j => y a₁ d₁ j < 0) ⊆
        (Finset.range (N + 1)).filter (fun j => ¬ 0 < y a₁ d₁ j) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, by linarith [hj.2]⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at hsplit
    omega
  have hfin : {j : ℕ | 0 < y a₁ d₁ j}.Finite := by
    by_contra hinf
    obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (K + 2)
    have hsub : t ⊆ (Finset.range (max K (t.sup id) + 1)).filter (fun j => 0 < y a₁ d₁ j) := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ht hj⟩
      have : j ≤ t.sup id := Finset.le_sup (f := id) hj
      omega
    have h1 := Finset.card_le_card hsub
    have h2 := hcount (max K (t.sup id)) (le_max_left _ _)
    omega
  obtain ⟨J, hJ⟩ := hfin.bddAbove
  have hneg : ∀ j, J < j → y a₁ d₁ j < 0 := by
    intro j hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have h0 := y_ne_zero a₁ d₁ j'
    have hn : ¬ 0 < y a₁ d₁ (j' + 1) := fun h => absurd (hJ h) (by omega)
    omega
  have hdec : ∀ n : ℕ, x a₁ d₁ (J + 1 + n) ≤ x a₁ d₁ (J + 1) - n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := x_succ a₁ d₁ (J + 1 + n)
      have h2 := hneg (J + 1 + n + 1) (by omega)
      rw [show J + 1 + (n + 1) = J + 1 + n + 1 by ring]
      push_cast
      linarith
  have hp := x_pos a₁ d₁ J
  have h4 := hdec (x a₁ d₁ (J + 1)).toNat
  have h5 := x_pos a₁ d₁ (J + (x a₁ d₁ (J + 1)).toNat)
  rw [show J + (x a₁ d₁ (J + 1)).toNat + 1 = J + 1 + (x a₁ d₁ (J + 1)).toNat by ring] at h5
  rw [Int.toNat_of_nonneg hp.le] at h4
  linarith

/-- The sequence `(a(n))` reaches every positive integer. -/
theorem x_surj (a₁ d₁ : ℤ) (m : ℤ) (hm : 0 < m) : ∃ k, x a₁ d₁ k = m := by
  have key : ∀ n : ℕ, ∃ K : ℕ, ∀ m' : ℤ, 0 < m' → m' ≤ n → ∃ j ≤ K, x a₁ d₁ j = m' := by
    intro n
    induction n with
    | zero => exact ⟨0, fun m' h1 h2 => by push_cast at h2; omega⟩
    | succ n ih =>
      obtain ⟨K, hK⟩ := ih
      obtain ⟨k, hk⟩ := reach a₁ d₁ ((n : ℤ) + 1) (by positivity) K
        (fun m' h1 h2 => hK m' h1 (by omega))
      refine ⟨max K k, fun m' h1 h2 => ?_⟩
      push_cast at h2
      rcases lt_or_eq_of_le h2 with h | h
      · obtain ⟨j, hj, hj'⟩ := hK m' h1 (by omega)
        exact ⟨j, le_trans hj (le_max_left _ _), hj'⟩
      · exact ⟨k, le_max_right _ _, by rw [hk, h]⟩
  obtain ⟨K, hK⟩ := key m.toNat
  obtain ⟨j, -, hj⟩ := hK m hm (by rw [Int.toNat_of_nonneg hm.le])
  exact ⟨j, hj⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257902.main := by
  intro h1 h2 a₁ d₁ ha
  have hx0 : x a₁ d₁ 0 = a₁ := rfl
  have hy0 : y a₁ d₁ 0 = d₁ := rfl
  refine ⟨fun h0 => ⟨?_, (x_inj a₁ d₁).injOn, ?_⟩, fun h0 => ⟨?_, (x_inj a₁ d₁).injOn, ?_⟩,
    fun h0 => ⟨?_, (y_inj a₁ d₁).injOn, ?_⟩, fun h0 => ⟨?_, (y_inj a₁ d₁).injOn, ?_⟩⟩
  · intro k _
    cases k with
    | zero =>
      show 0 ≤ x a₁ d₁ 0
      rw [hx0]
      exact ha
    | succ k => exact (x_pos a₁ d₁ k).le
  · intro m hm
    rcases eq_or_lt_of_le (show (0 : ℤ) ≤ m from hm) with h | h
    · exact ⟨0, trivial, by rw [hx0, h0, h]⟩
    · obtain ⟨k, hk⟩ := x_surj a₁ d₁ m h
      exact ⟨k, trivial, hk⟩
  · intro k _
    cases k with
    | zero =>
      show 0 < x a₁ d₁ 0
      rw [hx0]
      exact h0
    | succ k => exact x_pos a₁ d₁ k
  · intro m hm
    obtain ⟨k, hk⟩ := x_surj a₁ d₁ m hm
    exact ⟨k, trivial, hk⟩
  · intro k _
    trivial
  · intro z _
    rcases lt_trichotomy z 0 with h | h | h
    · obtain ⟨k, hk⟩ := h2 a₁ d₁ ha h0.ge z h
      exact ⟨k, trivial, hk⟩
    · exact ⟨0, trivial, by rw [hy0, h0, h]⟩
    · obtain ⟨k, hk⟩ := h1 a₁ d₁ ha h0.ge z h
      exact ⟨k, trivial, hk⟩
  · intro k _
    cases k with
    | zero =>
      show y a₁ d₁ 0 ≠ 0
      rw [hy0]
      exact h0.ne'
    | succ k => exact y_ne_zero a₁ d₁ k
  · intro z hz
    rcases lt_or_gt_of_ne (show z ≠ 0 from hz) with h | h
    · obtain ⟨k, hk⟩ := h2 a₁ d₁ ha h0.le z h
      exact ⟨k, trivial, hk⟩
    · obtain ⟨k, hk⟩ := h1 a₁ d₁ ha h0.le z h
      exact ⟨k, trivial, hk⟩

end OMA.R_oeis_a257902_R1
