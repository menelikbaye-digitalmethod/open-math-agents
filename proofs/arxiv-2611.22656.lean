import OMAStatements.S_arxiv_2611_22656
import Mathlib

/-!
Lower bound: put `m = ⌊√n⌋` and look at the `N = m n - m (m + 1) / 2` differences
`x (i + k) - x i` with `1 ≤ k ≤ m`. They are at least `1` and pairwise at least `1` apart, so their
sum is at least `N (N + 1) / 2`. For fixed `k` the differences telescope to at most `k` times the
length `L`, so the sum is at most `m (m + 1) L / 2`. With `s = √n` and `u = m + 1 - s ∈ (0, 1]`,
`N (N + 1) - m (m + 1) n (s - 1)² = m (s² (1 - u²) + (m + 1) (m + 2) (m - 1) / 4) ≥ 0`.
Upper bound: distinct integer differences differ by at least `1`.
-/

open OMA.S_arxiv_2611_22656

open Finset

/-- A finite family of reals, each at least `1` and pairwise at least `1` apart, has sum at least
`N (N + 1) / 2`, where `N` is its size. -/
private lemma sum_ge_of_sep {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (S : Finset ι)
    (h1 : ∀ a ∈ S, 1 ≤ f a) (h2 : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 ≤ |f a - f b|) :
    (S.card : ℝ) * (S.card + 1) / 2 ≤ ∑ a ∈ S, f a := by
  have key : ∀ T : Finset ι, T ⊆ S → (T.card : ℝ) * (T.card + 1) / 2 ≤ ∑ a ∈ T, f a ∧
      (T.Nonempty → ∃ b ∈ T, (T.card : ℝ) ≤ f b) := by
    intro T
    induction T using Finset.induction_on_max_value f with
    | empty => intro _; simp
    | insert a s ha hmax ih =>
      intro hsub
      have hs : s ⊆ S := (Finset.subset_insert a s).trans hsub
      have haS : a ∈ S := hsub (Finset.mem_insert_self a s)
      obtain ⟨ih1, ih2⟩ := ih hs
      have hcard : ((insert a s).card : ℝ) = s.card + 1 := by
        rw [Finset.card_insert_of_notMem ha]; push_cast; ring
      have hfa : (s.card : ℝ) + 1 ≤ f a := by
        rcases s.eq_empty_or_nonempty with he | hne
        · subst he; simpa using h1 a haS
        · obtain ⟨b, hb, hbv⟩ := ih2 hne
          have hab : a ≠ b := fun h => ha (h ▸ hb)
          have h3 := h2 a haS b (hs hb) hab
          have hle := hmax b hb
          rw [abs_of_nonneg (by linarith)] at h3
          linarith
      refine ⟨?_, fun _ => ⟨a, Finset.mem_insert_self a s, by rw [hcard]; exact hfa⟩⟩
      rw [Finset.sum_insert ha, hcard]
      nlinarith
  exact (key S le_rfl).1

/-- The marks of a real ruler increase weakly. -/
private lemma mono_of_ruler {n : ℕ} {x : ℕ → ℝ} (h : IsRealRuler n x) {i j : ℕ} (hij : i ≤ j)
    (hj : j < n) : x i ≤ x j := by
  rcases hij.lt_or_eq with hlt | heq
  · have := h.1 i j hlt hj; linarith
  · rw [heq]

/-- The differences of marks at distance `k + 1` sum to at most `(k + 1)` times the length. -/
private lemma window_sum {n : ℕ} {x : ℕ → ℝ} (h : IsRealRuler n x) (k : ℕ) (hk : k + 1 < n) :
    ∑ i ∈ range (n - (k + 1)), (x (i + (k + 1)) - x i) ≤ (k + 1) * (x (n - 1) - x 0) := by
  have tele : ∀ i, x (i + (k + 1)) - x i = ∑ j ∈ range (k + 1), (x (i + j + 1) - x (i + j)) := by
    intro i
    have := Finset.sum_range_sub (fun j => x (i + j)) (k + 1)
    simp only [add_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_assoc]
  simp_rw [tele]
  rw [Finset.sum_comm]
  have inner : ∀ j ∈ range (k + 1),
      ∑ i ∈ range (n - (k + 1)), (x (i + j + 1) - x (i + j)) ≤ x (n - 1) - x 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have e : ∑ i ∈ range (n - (k + 1)), (x (i + j + 1) - x (i + j))
        = x (n - (k + 1) + j) - x j := by
      have := Finset.sum_range_sub (fun i => x (i + j)) (n - (k + 1))
      simp only [zero_add] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2; ring
    rw [e]
    have h1 : x (n - (k + 1) + j) ≤ x (n - 1) := mono_of_ruler h (by omega) (by omega)
    have h2 : x 0 ≤ x j := mono_of_ruler h (Nat.zero_le _) (by omega)
    linarith
  calc ∑ j ∈ range (k + 1), ∑ i ∈ range (n - (k + 1)), (x (i + j + 1) - x (i + j))
      ≤ ∑ j ∈ range (k + 1), (x (n - 1) - x 0) := Finset.sum_le_sum inner
    _ = (k + 1) * (x (n - 1) - x 0) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

private lemma sum_range_sub_succ (m : ℕ) (a : ℝ) :
    ∑ k ∈ range m, (a - ((k : ℝ) + 1)) = m * a - m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_succ_mul (m : ℕ) (L : ℝ) :
    ∑ k ∈ range m, ((k : ℝ) + 1) * L = m * (m + 1) / 2 * L := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem lower_bound (n : ℕ) (x : ℕ → ℝ) (h : IsRealRuler n x) :
    (n : ℝ) * (Real.sqrt n - 1) ^ 2 ≤ x (n - 1) - x 0 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp
    · simp
  set m := Nat.sqrt n with hm
  have hm1 : 1 ≤ m := by rw [hm, Nat.le_sqrt]; omega
  have hmn : m < n := Nat.sqrt_lt_self (by omega)
  set L := x (n - 1) - x 0 with hL
  let P : Finset (Σ _ : ℕ, ℕ) := (range m).sigma (fun k => range (n - (k + 1)))
  let f : (Σ _ : ℕ, ℕ) → ℝ := fun p => x (p.2 + (p.1 + 1)) - x p.2
  have hmemP : ∀ p ∈ P, p.1 < m ∧ p.2 + (p.1 + 1) < n := by
    intro p hp
    simp only [P, Finset.mem_sigma, Finset.mem_range] at hp
    omega
  have hf1 : ∀ p ∈ P, 1 ≤ f p := by
    intro p hp
    have := hmemP p hp
    exact h.1 _ _ (by omega) this.2
  have hf2 : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1 ≤ |f p - f q| := by
    intro p hp q hq hpq
    have hp' := hmemP p hp
    have hq' := hmemP q hq
    refine h.2 _ _ _ _ (by omega) hp'.2 (by omega) hq'.2 ?_
    intro he
    apply hpq
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    simp only [Prod.mk.injEq] at he
    have e2 : p2 = q2 := he.1
    have e1 : p1 = q1 := by omega
    subst e1 e2; rfl
  have hcardP : (P.card : ℝ) = m * n - m * (m + 1) / 2 := by
    simp only [P, Finset.card_sigma, Finset.card_range]
    push_cast
    rw [← sum_range_sub_succ m n]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  have hsumP : ∑ p ∈ P, f p ≤ m * (m + 1) / 2 * L := by
    simp only [P, f, Finset.sum_sigma]
    calc ∑ k ∈ range m, ∑ i ∈ range (n - (k + 1)), (x (i + (k + 1)) - x i)
        ≤ ∑ k ∈ range m, ((k : ℝ) + 1) * L := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          exact window_sum h k (by omega)
      _ = m * (m + 1) / 2 * L := sum_range_succ_mul m L
  have hlow := sum_ge_of_sep f P hf1 hf2
  rw [hcardP] at hlow
  set N : ℝ := m * n - m * (m + 1) / 2 with hN
  set s := Real.sqrt n with hs
  have hs2 : s ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hms : (m : ℝ) ≤ s := Real.nat_sqrt_le_real_sqrt
  have hsm : s < m + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hNN : N * (N + 1) ≤ m * (m + 1) * L := by nlinarith
  have hid : N * (N + 1) - m * (m + 1) * (n * (s - 1) ^ 2)
      = m * (s ^ 2 * (1 - (m + 1 - s) ^ 2) + (m + 1) * (m + 2) * (m - 1) / 4) := by
    rw [hN, ← hs2]; ring
  have hu0 : 0 ≤ m + 1 - s := by linarith
  have hu1 : m + 1 - s ≤ 1 := by linarith
  have hpos : 0 ≤ s ^ 2 * (1 - (m + 1 - s) ^ 2) + (m + 1) * (m + 2) * (m - 1) / 4 := by
    have : 0 ≤ 1 - (m + 1 - s) ^ 2 := by nlinarith
    have h4 : 0 ≤ ((m : ℝ) + 1) * (m + 2) * (m - 1) / 4 := by
      apply div_nonneg _ (by norm_num)
      apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have := mul_nonneg (sq_nonneg s) this
    linarith
  have hmm : (0 : ℝ) < m * (m + 1) := by positivity
  have key : m * (m + 1) * (n * (s - 1) ^ 2) ≤ m * (m + 1) * L := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ m) hpos
    nlinarith
  exact le_of_mul_le_mul_left key hmm

private theorem golomb_real (n : ℕ) (a : ℕ → ℤ) (h : IsGolombRuler n a) :
    IsRealRuler n (fun i => (a i : ℝ)) := by
  refine ⟨fun i j hij hj => ?_, fun i j k l hij hj hkl hl hne => ?_⟩
  · have := h.1 i j hij hj
    have h' : (1 : ℤ) ≤ a j - a i := by omega
    show (1 : ℝ) ≤ (a j : ℝ) - a i
    exact_mod_cast h'
  · have hne' : a j - a i - (a l - a k) ≠ 0 := by
      intro he
      have := h.2 i j k l hij hj hkl hl (by omega)
      exact hne (by rw [this.1, this.2])
    have h1 : (1 : ℤ) ≤ |a j - a i - (a l - a k)| := Int.one_le_abs hne'
    have h2 : ((|a j - a i - (a l - a k)| : ℤ) : ℝ) = |(a j - a i : ℝ) - (a l - a k)| := by
      push_cast; rfl
    show (1 : ℝ) ≤ |((a j : ℝ) - a i) - ((a l : ℝ) - a k)|
    rw [← h2]
    exact_mod_cast h1

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_22656.main :=
  ⟨lower_bound, golomb_real⟩
