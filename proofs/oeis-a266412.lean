import OMAStatements.S_oeis_a266412
import Mathlib

/-!
Proof of van Tol's conjecture on A266412: a(2^(k-1)+1) = 2^k.
Hofstadter-Conway facts proved from the recurrence: 1 <= g n <= n, n <= 2 g n,
unit steps, g m <= 2^k for m <= 2^(k+1), g(2^(k+1)) = 2^k, 2 g n = n only at powers of two.
Then by induction on j: used(2^(j+1)-1) = [1, 2^(j+1)] minus {2^j+1}.
-/

namespace OMA.P_oeis_a266412

open OMA.S_oeis_a266412

theorem g_succ3 (n : ℕ) : g (n + 3) = g (min (g (n + 2)) (n + 2)) + g (n + 3 - max (g (n + 2)) 1) := by
  rw [g]

theorem g_bd : ∀ n, 1 ≤ n → 1 ≤ g n ∧ g n ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    match n, hn with
    | 1, _ => simp [g]
    | 2, _ => simp [g]
    | m + 3, _ =>
      rw [g_succ3]
      obtain ⟨h1, h2⟩ := ih (m + 2) (by omega) (by omega)
      have e1 : min (g (m + 2)) (m + 2) = g (m + 2) := by omega
      have e2 : max (g (m + 2)) 1 = g (m + 2) := by omega
      rw [e1, e2]
      have := ih (g (m + 2)) (by omega) h1
      have := ih (m + 3 - g (m + 2)) (by omega) (by omega)
      omega

theorem g_rec (n : ℕ) : g (n + 3) = g (g (n + 2)) + g (n + 3 - g (n + 2)) := by
  rw [g_succ3]
  obtain ⟨h1, h2⟩ := g_bd (n + 2) (by omega)
  have e1 : min (g (n + 2)) (n + 2) = g (n + 2) := by omega
  have e2 : max (g (n + 2)) 1 = g (n + 2) := by omega
  rw [e1, e2]

theorem g_lower : ∀ n, n ≤ 2 * g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [g]
    | 1 => simp [g]
    | 2 => simp [g]
    | m + 3 =>
      rw [g_rec]
      obtain ⟨h1, h2⟩ := g_bd (m + 2) (by omega)
      have := ih (g (m + 2)) (by omega)
      have := ih (m + 3 - g (m + 2)) (by omega)
      omega

theorem g_mono : ∀ n, 1 ≤ n → g n ≤ g (n + 1) ∧ g (n + 1) ≤ g n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    match n, hn with
    | 1, _ => simp [g]
    | 2, _ => rw [g_rec]; simp [g]
    | m + 3, _ =>
      have hr : g (m + 4) = g (g (m + 3)) + g (m + 4 - g (m + 3)) := g_rec (m + 1)
      have hr' : g (m + 3) = g (g (m + 2)) + g (m + 3 - g (m + 2)) := g_rec m
      obtain ⟨h1, h2⟩ := g_bd (m + 2) (by omega)
      obtain ⟨h3, h4⟩ := ih (m + 2) (by omega) (by omega)
      have e : m + 2 + 1 = m + 3 := rfl
      rw [e] at h3 h4
      show g (m + 3) ≤ g (m + 4) ∧ g (m + 4) ≤ g (m + 3) + 1
      rcases (show g (m + 3) = g (m + 2) ∨ g (m + 3) = g (m + 2) + 1 by omega) with h | h
      · rw [h] at hr
        have := ih (m + 3 - g (m + 2)) (by omega) (by omega)
        have e3 : m + 4 - g (m + 2) = m + 3 - g (m + 2) + 1 := by omega
        rw [e3] at hr
        omega
      · rw [h] at hr
        have := ih (g (m + 2)) (by omega) h1
        have e3 : m + 4 - (g (m + 2) + 1) = m + 3 - g (m + 2) := by omega
        rw [e3] at hr
        omega

theorem g_upper : ∀ k, ∀ m, m ≤ 2 ^ (k + 1) → g m ≤ 2 ^ k := by
  intro k
  induction k with
  | zero =>
    intro m hm
    match m, hm with
    | 0, _ => simp [g]
    | 1, _ => simp [g]
    | 2, _ => simp [g]
  | succ k ihk =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have hP : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
      have hQ : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      by_cases hs : n ≤ 2 ^ (k + 1)
      · have := ihk n hs; omega
      · have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
        rw [g_rec]
        obtain ⟨h1, h2⟩ := g_bd (m + 2) (by omega)
        have hs1 := ih (m + 2) (by omega) (by omega)
        have hl := g_lower (m + 2)
        have := ihk (g (m + 2)) (by omega)
        have := ihk (m + 3 - g (m + 2)) (by omega)
        omega

theorem g_pow (k : ℕ) : g (2 ^ (k + 1)) = 2 ^ k := by
  have := g_upper k (2 ^ (k + 1)) le_rfl
  have := g_lower (2 ^ (k + 1))
  have hQ : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  omega

theorem g_tight : ∀ n, 1 ≤ n → 2 * g n = n → ∃ i, n = 2 ^ (i + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn he
    match n, hn with
    | 1, _ => simp [g] at he
    | 2, _ => exact ⟨0, rfl⟩
    | m + 3, _ =>
      rw [g_rec] at he
      obtain ⟨h1, h2⟩ := g_bd (m + 2) (by omega)
      have l1 := g_lower (g (m + 2))
      have l2 := g_lower (m + 3 - g (m + 2))
      obtain ⟨i, hi⟩ := ih (g (m + 2)) (by omega) h1 (by omega)
      obtain ⟨j, hj⟩ := ih (m + 3 - g (m + 2)) (by omega) (by omega) (by omega)
      have hl := g_lower (m + 2)
      have hmo : g (m + 2) ≤ g (m + 3) := (g_mono (m + 2) (by omega)).1
      have hg3 : 2 * g (m + 3) = m + 3 := by rw [g_rec]; omega
      have hij : i ≤ j := by
        have : 2 ^ (i + 1) ≤ 2 ^ (j + 1) := by omega
        have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 this
        omega
      have hji : j ≤ i := by
        by_contra hc
        have : 2 ^ (i + 2) ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ (i + 2) = 2 * 2 ^ (i + 1) := by ring
        have : 2 ≤ 2 ^ (i + 1) := by
          have := Nat.one_le_two_pow (n := i); rw [pow_succ]; omega
        omega
      refine ⟨i + 1, ?_⟩
      have : 2 ^ (i + 1 + 1) = 2 * 2 ^ (i + 1) := by ring
      have hij' : j = i := le_antisymm hji hij
      subst hij'
      omega

theorem g_strict (k n : ℕ) (h1 : 2 ^ k < n) (h2 : n < 2 ^ (k + 1)) : n < 2 * g n := by
  have := g_lower n
  rcases Nat.lt_or_ge n (2 * g n) with h | h
  · exact h
  · exfalso
    obtain ⟨i, hi⟩ := g_tight n (by have := Nat.one_le_two_pow (n := k); omega) (by omega)
    subst hi
    have a1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h1
    have a2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h2
    omega

theorem P_inf (U : Finset ℕ) : (Set.ofPred (fun m => 0 < m ∧ m ∉ U)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  refine ⟨a + U.sup id + 1, ?_, by omega⟩
  refine ⟨by omega, fun h => ?_⟩
  have h' : id (a + U.sup id + 1) ≤ U.sup id := Finset.le_sup (f := id) h
  simp only [id] at h'
  omega

theorem count_top (U : Finset ℕ) (M : ℕ) (hU : U ⊆ Finset.Icc 1 M) :
    Nat.count (fun m => 0 < m ∧ m ∉ U) (M + 1) = M - U.card := by
  rw [Nat.count_eq_card_filter_range]
  have : (Finset.range (M + 1)).filter (fun m => 0 < m ∧ m ∉ U) = Finset.Icc 1 M \ U := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff, Finset.mem_Icc]
    by_cases hx : x ∈ U
    · simp [hx]
    · simp only [hx, not_false_eq_true, and_true]
      have := hU
      constructor
      · intro h; omega
      · intro h; omega
  rw [this, Finset.card_sdiff_of_subset hU, Nat.card_Icc]
  omega

theorem count_low (U : Finset ℕ) (K : ℕ) (h1 : Finset.Icc 1 K ⊆ U) (h2 : K + 1 ∉ U) :
    Nat.count (fun m => 0 < m ∧ m ∉ U) (K + 2) = 1 := by
  rw [Nat.count_eq_card_filter_range, Finset.card_eq_one]
  refine ⟨K + 1, ?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hx0, hxU⟩
    by_contra hne
    exact hxU (h1 (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
  · rintro rfl
    exact ⟨by omega, by omega, h2⟩

theorem used_mono {n m : ℕ} (h : n ≤ m) : used n ⊆ used m := by
  induction m with
  | zero => obtain rfl : n = 0 := by omega
            exact le_rfl
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with h' | h'
    · exact (ih (by omega)).trans (Finset.subset_insert _ _)
    · obtain rfl : n = m + 1 := by omega
      exact le_rfl

theorem A_mem (n : ℕ) (h : 1 ≤ n) : A266411 n ∈ used n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [A266411, used]

theorem block (j : ℕ) (h : used (2 ^ (j + 1)) = Finset.Icc 1 (2 ^ (j + 1))) :
    ∀ t, t ≤ 2 ^ (j + 1) - 1 →
      used (2 ^ (j + 1) + t) ⊆ Finset.Icc 1 (2 * 2 ^ (j + 1)) ∧ 2 ^ (j + 1) + 1 ∉ used (2 ^ (j + 1) + t) ∧
      Finset.Icc 1 (2 ^ (j + 1)) ⊆ used (2 ^ (j + 1) + t) ∧ (used (2 ^ (j + 1) + t)).card = 2 ^ (j + 1) + t := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [Nat.add_zero, h]
    refine ⟨Finset.Icc_subset_Icc le_rfl (by omega), by simp, le_rfl, by simp⟩
  | succ t ih =>
    intro ht
    obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
    set K := 2 ^ (j + 1) with hK
    set U := used (K + t) with hU
    have hK1 : 2 ≤ K := by
      have := Nat.one_le_two_pow (n := j); rw [hK, pow_succ]; omega
    have hK2 : 2 ^ (j + 1 + 1) = 2 * K := by rw [hK]; ring
    have e : used (K + (t + 1)) = insert (pick (K + t + 1) U) U := rfl
    have hp : pick (K + t + 1) U = Nat.nth (fun m => 0 < m ∧ m ∉ U) (c (K + t + 1)) := by
      rw [pick, if_neg (by omega)]
    have hs := g_strict (j + 1) (K + t + 1) (by omega) (by omega)
    have hu := g_upper (j + 1) (K + t + 1) (by omega)
    have hc1 : 1 ≤ c (K + t + 1) := by unfold c; omega
    have hc2 : c (K + t + 1) < Nat.count (fun m => 0 < m ∧ m ∉ U) (2 * K + 1) := by
      rw [count_top U (2 * K) i1, i4]; unfold c; omega
    have x1 := Nat.nth_lt_of_lt_count hc2
    have hcl := count_low U K i3 i2
    have x2 := (Nat.count_le_iff_le_nth (P_inf U) (a := K + 2) (b := c (K + t + 1))).1 (by rw [hcl]; exact hc1)
    have x3 := Nat.nth_mem_of_infinite (P_inf U) (c (K + t + 1))
    rw [e, hp]
    set x := Nat.nth (fun m => 0 < m ∧ m ∉ U) (c (K + t + 1))
    refine ⟨?_, ?_, i3.trans (Finset.subset_insert _ _), ?_⟩
    · exact Finset.insert_subset (Finset.mem_Icc.2 ⟨by omega, by omega⟩) i1
    · rw [Finset.mem_insert]; rintro (h' | h')
      · omega
      · exact i2 h'
    · rw [Finset.card_insert_of_notMem x3.2, i4]
      omega

theorem atpow (j : ℕ) (hE : used (2 ^ (j + 1) - 1) = Finset.Icc 1 (2 ^ (j + 1)) \ {2 ^ j + 1}) :
    A266411 (2 ^ (j + 1)) = 2 ^ j + 1 ∧ used (2 ^ (j + 1)) = Finset.Icc 1 (2 ^ (j + 1)) := by
  have hK : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  set U := used (2 ^ (j + 1) - 1) with hU
  have hc : c (2 ^ (j + 1)) = 0 := by unfold c; rw [g_pow]; omega
  have hp : (fun m => 0 < m ∧ m ∉ U) (2 ^ j + 1) := by
    refine ⟨by omega, ?_⟩
    rw [hE]; simp
  have hcount : Nat.count (fun m => 0 < m ∧ m ∉ U) (2 ^ j + 1) = 0 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    rw [Finset.mem_range] at hx
    rintro ⟨hx0, hxU⟩
    apply hxU
    rw [hE, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
    omega
  have hA : A266411 (2 ^ (j + 1)) = 2 ^ j + 1 := by
    rw [A266411, if_neg (by omega), pick, if_neg (by omega), hc, ← hU]
    have hn := Nat.nth_count (p := fun m => 0 < m ∧ m ∉ U) hp
    rw [hcount] at hn
    exact hn
  refine ⟨hA, ?_⟩
  have e : used (2 ^ (j + 1)) = insert (A266411 (2 ^ (j + 1))) U := by
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ (j + 1) = m + 1 := ⟨2 ^ (j + 1) - 1, by omega⟩
    rw [hU, hm, A266411, if_neg (by omega)]
    rfl
  rw [e, hA, hE]
  ext x
  simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
  omega

theorem inv (j : ℕ) : used (2 ^ (j + 1) - 1) = Finset.Icc 1 (2 ^ (j + 1)) \ {2 ^ j + 1} := by
  induction j with
  | zero =>
    have : used 1 = {1} := by simp [used, pick]
    simp only [zero_add, pow_one, pow_zero, Nat.reduceSub, this]
    ext x
    simp only [Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_Icc]
    omega
  | succ j ih =>
    have hb := block j (atpow j ih).2 (2 ^ (j + 1) - 1) le_rfl
    have hK : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by ring
    have h1 : 2 ≤ 2 ^ (j + 1) := by
      have := Nat.one_le_two_pow (n := j); rw [pow_succ]; omega
    have e : 2 ^ (j + 1 + 1) - 1 = 2 ^ (j + 1) + (2 ^ (j + 1) - 1) := by omega
    rw [e]
    obtain ⟨b1, b2, -, b4⟩ := hb
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      refine ⟨?_, fun h => b2 (h ▸ hx)⟩
      have := b1 hx
      rw [hK]; exact this
    · rw [b4, Finset.card_sdiff_of_subset (by rw [Finset.singleton_subset_iff, Finset.mem_Icc]; omega), Nat.card_Icc, Finset.card_singleton]
      omega

theorem solution_aux : ∀ k : ℕ, 0 < k → a (2 ^ (k - 1) + 1) = 2 ^ k := by
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hA := (atpow j (inv j)).1
  have hmem : 2 ^ (j + 1) ∈ {n : ℕ | 0 < n ∧ A266411 n = 2 ^ j + 1} := ⟨by positivity, hA⟩
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  rintro n ⟨hn, hAn⟩
  by_contra hlt
  have h1 := used_mono (show n ≤ 2 ^ (j + 1) - 1 by omega) (A_mem n hn)
  rw [inv j, hAn] at h1
  simp at h1

end OMA.P_oeis_a266412

theorem OMA.solution : type_of% @OMA.S_oeis_a266412.main := OMA.P_oeis_a266412.solution_aux
