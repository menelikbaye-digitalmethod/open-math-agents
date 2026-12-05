import OMAReductions.R_mo_209029_R1
import Mathlib

/-!
# MathOverflow 209029, step H3: every positive integer occurs among the values

`a 0 = d 0 = 0`, and `d (k + 1)` is the least integer `h > -a k` that is not an earlier difference
and for which `a k + h` is not an earlier value; `a (k + 1) = a k + d (k + 1)`.

Let `n` be the least positive integer that is not a value, and let `K` bound the indices at which
the smaller positive integers occur. For `k > K` the value `a k` exceeds `n`. The difference
`n - a k` leads to the unused value `n`, so if it were unused the rule would give
`a (k + 1) ≤ n`, which is impossible. Hence `n - a k` is a difference with index at most `k`.
These differences are negative and pairwise distinct, so among the indices `0, ..., N` at least
`N - K` carry a negative difference and at most `K` a positive one. But positive differences occur
at arbitrarily large indices, because a sequence of nonnegative integers cannot decrease forever.
-/

namespace MO209029Aux

/-- The greedy rule. -/
def Rule (a d : ℕ → ℤ) : Prop :=
  ∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1)

variable {a d : ℕ → ℤ}

lemma step_mem (hr : Rule a d) (k : ℕ) :
    -a k < d (k + 1) ∧ (∀ i ≤ k, d i ≠ d (k + 1)) ∧ ∀ i ≤ k, a i ≠ a (k + 1) := by
  obtain ⟨h1, h2, h3⟩ := (hr k).1.1
  refine ⟨h1, h2, fun i hi => ?_⟩
  rw [(hr k).2]
  exact h3 i hi

lemma step_min (hr : Rule a d) (k : ℕ) (h : ℤ) (h1 : -a k < h) (h2 : ∀ i ≤ k, d i ≠ h)
    (h3 : ∀ i ≤ k, a i ≠ a k + h) : d (k + 1) ≤ h :=
  (hr k).1.2 ⟨h1, h2, h3⟩

lemma pos_succ (hr : Rule a d) (k : ℕ) : 0 < a (k + 1) := by
  have h := (step_mem hr k).1
  rw [(hr k).2]
  linarith

lemma nonneg (h0 : a 0 = 0) (hr : Rule a d) (k : ℕ) : 0 ≤ a k := by
  cases k with
  | zero => rw [h0]
  | succ k => exact (pos_succ hr k).le

lemma a_ne (hr : Rule a d) {i j : ℕ} (hij : i < j) : a i ≠ a j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact (step_mem hr k).2.2 i (by omega)

lemma a_inj (hr : Rule a d) : Function.Injective a := by
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (a_ne hr h)
  · exact h
  · exact absurd hij.symm (a_ne hr h)

lemma d_ne_zero (hd0 : d 0 = 0) (hr : Rule a d) (k : ℕ) : d (k + 1) ≠ 0 := by
  have h := (step_mem hr k).2.1 0 (Nat.zero_le k)
  rw [hd0] at h
  exact fun e => h e.symm

/-- Positive differences occur at arbitrarily large indices. -/
lemma exists_pos_after (h0 : a 0 = 0) (hd0 : d 0 = 0) (hr : Rule a d) (L : ℕ) :
    ∃ i, L < i ∧ 0 < d i := by
  by_contra hcon
  have hneg : ∀ i, L < i → d i ≤ -1 := by
    intro i hi
    have h1 : ¬ 0 < d i := fun h => hcon ⟨i, hi, h⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have h2 := d_ne_zero hd0 hr j
    omega
  have hdec : ∀ j : ℕ, a (L + j) ≤ a L - j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : a (L + j + 1) = a (L + j) + d (L + j + 1) := (hr (L + j)).2
      have h2 := hneg (L + j + 1) (by omega)
      have e : L + (j + 1) = L + j + 1 := rfl
      rw [e, h1]
      push_cast
      linarith
  have h1 := hdec ((a L).toNat + 1)
  have h2 := nonneg h0 hr (L + ((a L).toNat + 1))
  have h3 : ((a L).toNat : ℤ) = a L := Int.toNat_of_nonneg (nonneg h0 hr L)
  push_cast at h1
  linarith

/-- Every positive integer is a value. -/
theorem values (h0 : a 0 = 0) (hd0 : d 0 = 0) (hr : Rule a d) :
    ∀ n : ℕ, 0 < n → ∃ k, a k = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  by_contra hcon
  have hnot : ∀ k, a k ≠ (n : ℤ) := fun k hk => hcon ⟨k, hk⟩
  -- the smaller positive integers occur before some index `K`
  have hbound : ∀ b, b ≤ n → ∃ K, ∀ m : ℕ, m < b → 0 < m → ∃ i, i < K ∧ a i = (m : ℤ) := by
    intro b
    induction b with
    | zero => intro _; exact ⟨0, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
    | succ b ihb =>
      intro hb
      obtain ⟨K, hK⟩ := ihb (by omega)
      by_cases hb0 : 0 < b
      · obtain ⟨i, hi⟩ := ih b (by omega) hb0
        refine ⟨max K (i + 1), fun m hm hm0 => ?_⟩
        by_cases hmb : m = b
        · exact ⟨i, lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right K (i + 1)), by rw [hi, hmb]⟩
        · obtain ⟨i', hi', hai'⟩ := hK m (by omega) hm0
          exact ⟨i', lt_of_lt_of_le hi' (le_max_left K (i + 1)), hai'⟩
      · exact ⟨K, fun m hm hm0 => by omega⟩
  obtain ⟨K, hK⟩ := hbound n le_rfl
  -- from index `K + 1` on, every value exceeds `n`
  have hlarge : ∀ k, K + 1 ≤ k → (n : ℤ) < a k := by
    intro k hk
    by_contra hle
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hpos := pos_succ hr j
    have hne := hnot (j + 1)
    have hlt : a (j + 1) < (n : ℤ) := by omega
    have hm : ((a (j + 1)).toNat : ℤ) = a (j + 1) := Int.toNat_of_nonneg hpos.le
    obtain ⟨i, hi, hai⟩ := hK (a (j + 1)).toNat (by omega) (by omega)
    rw [hm] at hai
    exact a_ne hr (show i < j + 1 by omega) hai
  -- so `n - a k` is a difference that has been used
  have hblock : ∀ k, K + 1 ≤ k → ∃ i, i ≤ k ∧ d i = (n : ℤ) - a k := by
    intro k hk
    by_contra hno
    have hfresh : ∀ i ≤ k, d i ≠ (n : ℤ) - a k := fun i hi h => hno ⟨i, hi, h⟩
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    have hmin := step_min hr k ((n : ℤ) - a k) (by linarith) hfresh
      (fun i _ h => hnot i (by rw [h]; ring))
    have h1 : a (k + 1) = a k + d (k + 1) := (hr k).2
    have h2 := hlarge (k + 1) (by omega)
    linarith
  choose! g hg using hblock
  -- many negative differences
  have hnegcard : ∀ N, K + 1 ≤ N →
      N + 1 - (K + 1) ≤ ((Finset.range (N + 1)).filter (fun i => d i < 0)).card := by
    intro N hN
    have hmaps : ∀ k ∈ Finset.Icc (K + 1) N,
        g k ∈ (Finset.range (N + 1)).filter (fun i => d i < 0) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      obtain ⟨h1, h2⟩ := hg k hk.1
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [h2]
      have := hlarge k hk.1
      linarith
    have hinj : Set.InjOn g (Finset.Icc (K + 1) N : Set ℕ) := by
      intro k hk k' hk' hgg
      rw [Finset.mem_coe, Finset.mem_Icc] at hk hk'
      have e1 := (hg k hk.1).2
      have e2 := (hg k' hk'.1).2
      rw [hgg] at e1
      have e3 : a k = a k' := by linarith
      exact a_inj hr e3
    have hcard := Finset.card_le_card_of_injOn g
      (fun k hk => hmaps k (Finset.mem_coe.1 hk)) hinj
    rw [Nat.card_Icc] at hcard
    exact hcard
  -- negative and positive differences share the indices `1, ..., N`
  have hsum : ∀ N, ((Finset.range (N + 1)).filter (fun i => d i < 0)).card +
      ((Finset.range (N + 1)).filter (fun i => 0 < d i)).card ≤ N := by
    intro N
    have hdisj : Disjoint ((Finset.range (N + 1)).filter (fun i => d i < 0))
        ((Finset.range (N + 1)).filter (fun i => 0 < d i)) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      linarith
    rw [← Finset.card_union_of_disjoint hdisj]
    have hsub : (Finset.range (N + 1)).filter (fun i => d i < 0) ∪
        (Finset.range (N + 1)).filter (fun i => 0 < d i) ⊆ Finset.Icc 1 N := by
      intro i hi
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      have hi0 : i ≠ 0 := by
        rintro rfl
        rw [hd0] at hi
        rcases hi with ⟨_, h⟩ | ⟨_, h⟩ <;> exact lt_irrefl _ h
      rcases hi with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    omega
  -- but there are arbitrarily many positive differences
  have hposcard : ∀ m, ∃ N, m ≤ ((Finset.range (N + 1)).filter (fun i => 0 < d i)).card := by
    intro m
    induction m with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ m ihm =>
      obtain ⟨N, hN⟩ := ihm
      obtain ⟨i, hi, hdi⟩ := exists_pos_after h0 hd0 hr N
      refine ⟨i, ?_⟩
      have hsub : insert i ((Finset.range (N + 1)).filter (fun i => 0 < d i)) ⊆
          (Finset.range (i + 1)).filter (fun i => 0 < d i) := by
        intro j hj
        rw [Finset.mem_insert] at hj
        rw [Finset.mem_filter, Finset.mem_range]
        rcases hj with rfl | hj
        · exact ⟨by omega, hdi⟩
        · rw [Finset.mem_filter, Finset.mem_range] at hj
          exact ⟨by omega, hj.2⟩
      have hnotin : i ∉ (Finset.range (N + 1)).filter (fun i => 0 < d i) := by
        intro h
        rw [Finset.mem_filter, Finset.mem_range] at h
        omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnotin] at hcard
      omega
  obtain ⟨N₀, hN₀⟩ := hposcard (K + 1)
  have hmono : ((Finset.range (N₀ + 1)).filter (fun i => 0 < d i)).card ≤
      ((Finset.range (max N₀ (K + 1) + 1)).filter (fun i => 0 < d i)).card := by
    apply Finset.card_le_card
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
    have := le_max_left N₀ (K + 1)
    exact ⟨by omega, hj.2⟩
  have h1 := hnegcard (max N₀ (K + 1)) (le_max_right _ _)
  have h2 := hsum (max N₀ (K + 1))
  have h3 := le_max_right N₀ (K + 1)
  omega

end MO209029Aux

theorem OMA.solution : OMA.R_mo_209029_R1.H3 := by
  intro a d h0 hd0 hr z hz
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz.le
  exact MO209029Aux.values h0 hd0 hr n (by exact_mod_cast hz)
