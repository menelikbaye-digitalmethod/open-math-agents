import OMAStatements.S_oeis_a173817
import Mathlib
open OMA.S_oeis_a173817

private theorem primeOdd (i : ℕ) (hi : 0 < i) : Nat.nth Nat.Prime i % 2 = 1 := by
  have hg : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime i := Nat.nth_strictMono Nat.infinite_setOfPred_prime hi
  have h2 : Nat.nth Nat.Prime 0 = 2 := by simp
  obtain ⟨k, hk⟩ := (Nat.prime_nth_prime i).odd_of_ne_two (by exact ne_of_gt (h2 ▸ hg))
  omega

private theorem dist_mod (a b : ℕ) : (Nat.dist a b) % 2 = (a + b) % 2 := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    omega
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h]
    omega

private theorem parity : ∀ n, difference (n + 1) 0 % 2 = 1 ∧
    ∀ i, 0 < i → difference (n + 1) i % 2 = 0 := by
  intro n
  induction n with
  | zero =>
    constructor
    · change (Nat.dist (Nat.nth Nat.Prime 0) (Nat.nth Nat.Prime 1)) % 2 = 1
      rw [dist_mod]
      simp
    · intro i hi
      simp only [difference, dist_mod]
      have := primeOdd i hi
      have := primeOdd (i + 1) (by omega)
      omega
  | succ n ih =>
    constructor
    · change (Nat.dist (difference (n + 1) 0) (difference (n + 1) 1)) % 2 = 1
      rw [dist_mod]
      have := ih.1
      have := ih.2 1 (by omega)
      omega
    · intro i hi
      change (Nat.dist (difference (n + 1) i) (difference (n + 1) (i + 1))) % 2 = 0
      rw [dist_mod]
      have := ih.2 i hi
      have := ih.2 (i + 1) (by omega)
      omega

private theorem sum_even (f : ℕ → ℕ) (m : ℕ) (h : ∀ i < m, f i % 2 = 0) :
    (∑ i ∈ Finset.range m, f i) = 2 * (∑ i ∈ Finset.range m, f i / 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih (fun i hi => h i (by omega))]
    have := h m (by omega)
    omega

private theorem decompose (n : ℕ) : rowSum (n + 1) =
    2 * (Nat.nth Nat.Prime (n + 1) / 2 + difference (n + 1) 0 / 2 + 1 +
      ∑ k ∈ Finset.range n, difference (k + 1) (n - k) / 2) := by
  unfold rowSum
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [triangle, Nat.sub_zero, Nat.sub_self, Nat.add_sub_add_right]
  rw [sum_even (fun k => difference (k + 1) (n - k)) n
    (fun k hk => (parity k).2 _ (by omega))]
  change 2 * (∑ k ∈ Finset.range n, difference (k + 1) (n - k) / 2) + Nat.nth Nat.Prime (n+1) + difference (n+1) 0 = _
  have := primeOdd (n + 1) (by omega)
  have := (parity n).1
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a173817.main := by
  have hzero : rowSum 0 = 2 := by
    simp [rowSum, triangle, difference]
  have hf (n : ℕ) : a173817 (n + 1) =
      Nat.nth Nat.Prime (n + 1) / 2 + difference (n + 1) 0 / 2 + 1 +
        ∑ k ∈ Finset.range n, difference (k + 1) (n - k) / 2 := by
    unfold a173817
    rw [decompose]
    omega
  refine ⟨by simp [a173817, hzero], ?_, hf, parity, ?_⟩
  · intro n
    cases n with
    | zero => simp [a173817, hzero]
    | succ n => rw [hf, decompose]
  · intro d m
    have h : ∀ m, (∑ i ∈ Finset.range (m + 1), difference (d + 1) i) % 2 = 1 := by
      intro m
      induction m with
      | zero => simpa using (parity d).1
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have := (parity d).2 (m + 1) (by omega)
        omega
    dsimp only
    set s := ∑ i ∈ Finset.range (m + 1), difference (d + 1) i
    have hs : s = 2 * (s / 2) + 1 := by
      have := h m
      omega
    have hc : (s : ℚ) = 2 * ((s / 2 : ℕ) : ℚ) + 1 := by
      exact_mod_cast hs
    linarith
