import OMAStatements.S_oeis_a358628
import Mathlib
open Finset Nat

namespace OMA.P_oeis_a358628
open Finset

/-- Vandermonde in the form sum_k C(n,k) C(L,k) = C(n+L,n). -/
theorem V0 (n L : ℕ) : ∑ k ∈ range (n + 1), n.choose k * L.choose k = (n + L).choose n := by
  rw [add_comm n L, add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
  rw [choose_symm hk', mul_comm]

theorem V1 (N n k : ℕ) (hk : k ≤ n) :
    (N + n - k).choose (2 * n) = ∑ l ∈ range (n + 1), N.choose (n + l) * (n - k).choose (n - l) := by
  have e : N + n - k = N + (n - k) := by omega
  rw [e, add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [show (2 * n).succ = n + (n + 1) by omega, sum_range_add]
  have z : ∑ x ∈ range n, N.choose x * (n - k).choose (2 * n - x) = 0 := by
    apply sum_eq_zero
    intro x hx
    have hx' : x < n := by simpa using hx
    rw [choose_eq_zero_of_lt (by omega : n - k < 2 * n - x), mul_zero]
  simp only []
  rw [z, zero_add]
  apply sum_congr rfl
  intro l hl
  congr 2
  omega

theorem V2 (n l : ℕ) (hl : l ≤ n) :
    ∑ k ∈ range (n + 1), n.choose k ^ 2 * (n - k).choose (n - l) = n.choose l * (n + l).choose l := by
  have h : ∀ k ∈ range (n + 1), n.choose k ^ 2 * (n - k).choose (n - l)
      = n.choose l * (n.choose k * l.choose k) := by
    intro k hk
    have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    by_cases hkl : k ≤ l
    · have h1 := choose_mul (n := n) (k := l) (s := k) hkl
      have h2 : (n - k).choose (n - l) = (n - k).choose (l - k) := by
        apply choose_symm_of_eq_add; omega
      rw [h2, pow_two, mul_assoc, ← h1]; ring
    · rw [choose_eq_zero_of_lt (by omega : n - k < n - l),
        choose_eq_zero_of_lt (by omega : l < k)]; simp
  rw [sum_congr rfl h, ← mul_sum, V0, choose_symm_add]

/-- Li Shanlan's identity. -/
theorem LS (N n : ℕ) :
    N.choose n ^ 2 = ∑ k ∈ range (n + 1), n.choose k ^ 2 * (N + n - k).choose (2 * n) := by
  by_cases hN : N < n
  · rw [choose_eq_zero_of_lt hN]
    symm
    apply sum_eq_zero
    intro k hk
    have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    rw [choose_eq_zero_of_lt (by omega : N + n - k < 2 * n), mul_zero]
  · have hN' : n ≤ N := by omega
    have h : ∀ k ∈ range (n + 1), n.choose k ^ 2 * (N + n - k).choose (2 * n)
        = ∑ l ∈ range (n + 1), N.choose (n + l) * (n.choose k ^ 2 * (n - k).choose (n - l)) := by
      intro k hk
      have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
      rw [V1 N n k hk', mul_sum]
      apply sum_congr rfl; intros; ring
    rw [sum_congr rfl h, sum_comm]
    have h3 : ∀ l ∈ range (n + 1),
        ∑ k ∈ range (n + 1), N.choose (n + l) * (n.choose k ^ 2 * (n - k).choose (n - l))
          = N.choose n * (n.choose l * (N - n).choose l) := by
      intro l hl
      have hl' : l ≤ n := by simpa [Nat.lt_succ_iff] using hl
      rw [← mul_sum, V2 n l hl']
      by_cases hc : n + l ≤ N
      · have h1 := choose_mul (n := N) (k := n + l) (s := n) (by omega)
        rw [Nat.add_sub_cancel_left] at h1
        rw [← choose_symm_add (a := n) (b := l)]
        calc N.choose (n + l) * (n.choose l * (n + l).choose n)
            = n.choose l * (N.choose (n + l) * (n + l).choose n) := by ring
          _ = _ := by rw [h1]; ring
      · rw [choose_eq_zero_of_lt (by omega : N < n + l),
          choose_eq_zero_of_lt (by omega : N - n < l)]; simp
    rw [Finset.sum_congr rfl h3, ← Finset.mul_sum, V0, Nat.add_sub_cancel' hN', pow_two]

/-- Alternating binomial sums and differences. -/
theorem D_succ (j : ℕ) (h : ℕ → ℤ) :
    ∑ m ∈ range (j + 2), (-1 : ℤ) ^ m * ((j + 1).choose m : ℤ) * h m
      = ∑ m ∈ range (j + 1), (-1 : ℤ) ^ m * (j.choose m : ℤ) * (h m - h (m + 1)) := by
  have key : ∑ m ∈ range (j + 1), (-1 : ℤ) ^ (m + 1) * (j.choose (m + 1) : ℤ) * h (m + 1) + h 0
      = ∑ m ∈ range (j + 1), (-1 : ℤ) ^ m * (j.choose m : ℤ) * h m := by
    rw [sum_range_succ' (fun m => (-1 : ℤ) ^ m * (j.choose m : ℤ) * h m) j,
      sum_range_succ (fun m => (-1 : ℤ) ^ (m + 1) * (j.choose (m + 1) : ℤ) * h (m + 1)) j]
    simp [choose_succ_self]
  rw [sum_range_succ']
  have e1 : ∀ m ∈ range (j + 1), (-1 : ℤ) ^ (m + 1) * ((j + 1).choose (m + 1) : ℤ) * h (m + 1)
      = -((-1 : ℤ) ^ m * (j.choose m : ℤ) * h (m + 1))
        + (-1 : ℤ) ^ (m + 1) * (j.choose (m + 1) : ℤ) * h (m + 1) := by
    intro m _
    rw [choose_succ_succ]; push_cast; ring
  have e2 : ∑ m ∈ range (j + 1), (-1 : ℤ) ^ m * (j.choose m : ℤ) * (h m - h (m + 1))
      = ∑ m ∈ range (j + 1), (-1 : ℤ) ^ m * (j.choose m : ℤ) * h m
        + ∑ m ∈ range (j + 1), -((-1 : ℤ) ^ m * (j.choose m : ℤ) * h (m + 1)) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intros; ring
  rw [sum_congr rfl e1, sum_add_distrib, e2, ← key]
  simp
  ring

theorem Dchoose (j M K : ℕ) :
    ∑ m ∈ range (j + 1), (-1 : ℤ) ^ m * (j.choose m : ℤ) * ((M + j - m).choose (K + j) : ℤ)
      = (M.choose K : ℤ) := by
  induction j generalizing M K with
  | zero => simp
  | succ j ih =>
    rw [D_succ j (fun m => (((M + (j + 1) - m).choose (K + (j + 1)) : ℕ) : ℤ))]
    rw [← ih M K]
    apply sum_congr rfl
    intro m hm
    have hm' : m ≤ j := by simpa [Nat.lt_succ_iff] using hm
    have a1 : M + (j + 1) - m = (M + j - m) + 1 := by omega
    have a2 : M + (j + 1) - (m + 1) = M + j - m := by omega
    simp only [a1, a2]
    rw [show K + (j + 1) = (K + j) + 1 by ring, choose_succ_succ]
    push_cast; ring

theorem P2 (n k : ℕ) : (n + 1).choose (k + 2) = n.choose (k + 1) + n.choose (k + 2) :=
  choose_succ_succ n (k + 1)

/-- Hockey stick sums. -/
theorem H0 (x N K : ℕ) (h : N ≤ K) :
    ∑ a ∈ range (x + 1), (a + N).choose K = (x + N + 1).choose (K + 1) := by
  induction x with
  | zero =>
    simp only [zero_add, sum_range_one]
    rw [choose_succ_succ, choose_eq_zero_of_lt (by omega : N < K + 1), add_zero]
  | succ x ih =>
    rw [sum_range_succ, ih, show x + 1 + N + 1 = (x + N + 1) + 1 by ring,
      choose_succ_succ (x + N + 1) K, show x + 1 + N = x + N + 1 by ring]; ring

theorem H0r (x N K : ℕ) (h : N ≤ K) :
    ∑ a ∈ range (x + 1), (x - a + N).choose K = (x + N + 1).choose (K + 1) := by
  rw [← H0 x N K h, ← sum_range_reflect]
  apply sum_congr rfl
  intro a ha
  have : a ≤ x := by simpa [Nat.lt_succ_iff] using ha
  congr 1
  omega

theorem H1 (x N K : ℕ) (h : N ≤ K) :
    ∑ a ∈ range (x + 1), (a + 1) * (x - a + N).choose K = (x + N + 2).choose (K + 2) := by
  induction x with
  | zero =>
    simp only [zero_add, sum_range_one, sub_zero, one_mul]
    rw [P2, choose_succ_succ, choose_eq_zero_of_lt (by omega : N < K + 1),
      choose_eq_zero_of_lt (by omega : N + 1 < K + 2)]
    simp
  | succ x ih =>
    rw [sum_range_succ']
    have e : ∀ a ∈ range (x + 1), (a + 1 + 1) * (x + 1 - (a + 1) + N).choose K
        = (a + 1) * (x - a + N).choose K + (x - a + N).choose K := by
      intro a _
      rw [Nat.add_sub_add_right]; ring
    rw [sum_congr rfl e, sum_add_distrib, ih, H0r x N K h]
    simp only [Nat.sub_zero, zero_add, one_mul]
    rw [show x + 1 + N + 2 = (x + N + 2) + 1 by ring, P2 (x + N + 2),
      show x + N + 2 = (x + N + 1) + 1 by ring, P2 (x + N + 1) K,
      Nat.choose_succ_succ (x + N + 1) K, show x + 1 + N = x + N + 1 by ring]
    ring

theorem H2 (x N K : ℕ) (h : N ≤ K) :
    ∑ a ∈ range (x + 1), a * (x - a + N).choose K = (x + N + 1).choose (K + 2) := by
  have h1 := H1 x N K h
  have h0 := H0r x N K h
  have e : ∑ a ∈ range (x + 1), (a + 1) * (x - a + N).choose K
      = ∑ a ∈ range (x + 1), a * (x - a + N).choose K + ∑ a ∈ range (x + 1), (x - a + N).choose K := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intros; ring
  rw [e, h0, show x + N + 2 = (x + N + 1) + 1 by ring, P2] at h1
  omega


open OMA.S_oeis_a358628 in
theorem mem_idx {i j : ℕ} {X : Fin j → ℕ} : X ∈ idx i j ↔ ∑ k, X k ≤ i := by
  unfold idx
  simp only [mem_filter, Fintype.mem_piFinset, mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun k => ?_, h⟩
    have := single_le_sum (f := X) (fun _ _ => zero_le _) (mem_univ k)
    omega

open OMA.S_oeis_a358628 in
theorem dec {M : Type} [AddCommMonoid M] (x j : ℕ) (f : (Fin (j + 1) → ℕ) → M) :
    ∑ X ∈ idx x (j + 1), f X = ∑ a ∈ range (x + 1), ∑ X ∈ idx (x - a) j, f (Fin.cons a X) := by
  rw [sum_sigma']
  refine sum_bij' (fun X _ => ⟨X 0, Fin.tail X⟩) (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro X hX
    rw [mem_idx, Fin.sum_univ_succ] at hX
    simp only [mem_sigma, mem_range, mem_idx]
    refine ⟨by omega, ?_⟩
    simp only [Fin.tail]
    omega
  · intro p hp
    simp only [mem_sigma, mem_range, mem_idx] at hp
    rw [mem_idx, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega
  · intro X _
    simp
  · intro p _
    simp
  · intro X _
    simp

open OMA.S_oeis_a358628 in
/-- The two-bound version of the array. -/
def B (x y j : ℕ) : ℕ := ∑ X ∈ idx x j, ∑ Y ∈ idx y j, ∏ k, (1 + X k + Y k)

open OMA.S_oeis_a358628 in
theorem B_zero (x y : ℕ) : B x y 0 = 1 := by
  have h : ∀ z : ℕ, idx z 0 = univ := by
    intro z; rw [eq_univ_iff_forall]; intro X; rw [mem_idx]; simp
  unfold B
  rw [h, h]
  simp

theorem B_succ (x y j : ℕ) : B x y (j + 1)
    = ∑ a ∈ range (x + 1), ∑ b ∈ range (y + 1), (1 + a + b) * B (x - a) (y - b) j := by
  unfold B
  rw [dec]
  apply sum_congr rfl
  intro a _
  simp_rw [dec y j, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [mul_sum]
  apply sum_congr rfl
  intro X _
  rw [mul_sum]

theorem step (x y N K : ℕ) (h : N ≤ K) :
    ∑ a ∈ range (x + 1), ∑ b ∈ range (y + 1),
        ((1 : ℤ) + a + b) * (((x - a + N).choose K : ℤ) * ((y - b + N).choose K : ℤ))
      = ((x + N + 2).choose (K + 2) : ℤ) * ((y + N + 2).choose (K + 2) : ℤ)
        - ((x + N + 1).choose (K + 2) : ℤ) * ((y + N + 1).choose (K + 2) : ℤ) := by
  have e : ∀ a ∈ range (x + 1), ∀ b ∈ range (y + 1),
      ((1 : ℤ) + a + b) * (((x - a + N).choose K : ℤ) * ((y - b + N).choose K : ℤ))
        = (((a + 1) * (x - a + N).choose K : ℕ) : ℤ) * (((b + 1) * (y - b + N).choose K : ℕ) : ℤ)
          - ((a * (x - a + N).choose K : ℕ) : ℤ) * ((b * (y - b + N).choose K : ℕ) : ℤ) := by
    intro a _ b _; push_cast; ring
  rw [sum_congr rfl (fun a ha => sum_congr rfl (e a ha))]
  simp only [sum_sub_distrib]
  rw [← sum_mul_sum, ← sum_mul_sum, ← cast_sum, ← cast_sum, ← cast_sum,
    ← cast_sum, H1 x N K h, H1 y N K h, H2 x N K h, H2 y N K h]

theorem closed (j : ℕ) : ∀ x y : ℕ, (B x y j : ℤ)
    = ∑ m ∈ range (j + 1), (-1 : ℤ) ^ m * (j.choose m : ℤ)
        * (((x + 2 * j - m).choose (2 * j) : ℤ) * ((y + 2 * j - m).choose (2 * j) : ℤ)) := by
  induction j with
  | zero => intro x y; simp [B_zero]
  | succ j ih =>
    intro x y
    rw [B_succ]
    push_cast
    simp_rw [ih]
    rw [D_succ j (fun m => ((x + 2 * (j + 1) - m).choose (2 * (j + 1)) : ℤ)
      * ((y + 2 * (j + 1) - m).choose (2 * (j + 1)) : ℤ))]
    simp_rw [mul_sum]
    rw [sum_congr rfl (fun a _ => sum_comm), sum_comm]
    apply sum_congr rfl
    intro m hm
    have hm' : m ≤ j := by simpa [Nat.lt_succ_iff] using hm
    have s := step x y (2 * j - m) (2 * j) (by omega)
    have r1 : ∀ z : ℕ, z + 2 * j - m = z + (2 * j - m) := by intro z; omega
    have r2 : ∀ z : ℕ, z + (2 * j + 2) - m = z + (2 * j - m) + 2 := by intro z; omega
    have r3 : ∀ z : ℕ, z + (2 * j + 2) - (m + 1) = z + (2 * j - m) + 1 := by intro z; omega
    simp only [show 2 * (j + 1) = 2 * j + 2 by ring]
    simp only [r1, r2, r3]
    rw [← s, mul_sum]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    ring

open OMA.S_oeis_a358628 in
theorem coeffId (i j : ℕ) : (A i j : ℤ)
    = ∑ k ∈ range (2 * j + 1), (((2 * j).choose k : ℤ) ^ 2 * ((i + 3 * j - k).choose (3 * j) : ℤ)) := by
  have hA : A i j = B i i j := rfl
  rw [hA, closed]
  have e : ∀ m ∈ range (j + 1), (-1 : ℤ) ^ m * (j.choose m : ℤ)
        * (((i + 2 * j - m).choose (2 * j) : ℤ) * ((i + 2 * j - m).choose (2 * j) : ℤ))
      = ∑ k ∈ range (2 * j + 1), ((2 * j).choose k : ℤ) ^ 2 * ((-1 : ℤ) ^ m * (j.choose m : ℤ)
          * ((i + 2 * j - m + 2 * j - k).choose (2 * (2 * j)) : ℤ)) := by
    intro m _
    have l := LS (i + 2 * j - m) (2 * j)
    have l' : ((i + 2 * j - m).choose (2 * j) : ℤ) * ((i + 2 * j - m).choose (2 * j) : ℤ)
        = ∑ k ∈ range (2 * j + 1), ((2 * j).choose k : ℤ) ^ 2
            * ((i + 2 * j - m + 2 * j - k).choose (2 * (2 * j)) : ℤ) := by
      rw [← pow_two]; exact_mod_cast l
    rw [l', mul_sum]
    apply sum_congr rfl
    intros; ring
  rw [sum_congr rfl e, sum_comm]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ 2 * j := by simpa [Nat.lt_succ_iff] using hk
  rw [← mul_sum, ← Dchoose j (i + 3 * j - k) (3 * j)]
  congr 1
  apply sum_congr rfl
  intro m hm
  have hm' : m ≤ j := by simpa [Nat.lt_succ_iff] using hm
  rw [show i + 2 * j - m + 2 * j - k = i + 3 * j - k + j - m by omega,
    show 2 * (2 * j) = 3 * j + j by ring]

end OMA.P_oeis_a358628

open OMA.S_oeis_a358628 OMA.P_oeis_a358628 in
theorem OMA.solution : type_of% @OMA.S_oeis_a358628.main := by
  intro j
  have key : PowerSeries.mk (fun i => (A i j : ℚ))
      = (∑ k ∈ range (2 * j + 1), ((2 * j).choose k : PowerSeries ℚ) ^ 2 * PowerSeries.X ^ k)
        * (PowerSeries.mk 1 : PowerSeries ℚ) ^ (3 * j + 1) := by
    rw [PowerSeries.mk_one_pow_eq_mk_choose_add]
    ext i
    rw [PowerSeries.coeff_mk, sum_mul, map_sum]
    have c := coeffId i j
    have c' : (A i j : ℚ) = ∑ k ∈ range (2 * j + 1),
        (((2 * j).choose k : ℚ) ^ 2 * ((i + 3 * j - k).choose (3 * j) : ℚ)) := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℚ) c
    rw [c']
    apply sum_congr rfl
    intro k hk
    have hk' : k ≤ 2 * j := by simpa [Nat.lt_succ_iff] using hk
    have e : ((2 * j).choose k : PowerSeries ℚ) ^ 2 = PowerSeries.C (((2 * j).choose k : ℚ) ^ 2) := by
      simp
    rw [e, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    by_cases h : k ≤ i
    · rw [if_pos h, PowerSeries.coeff_mk, show 3 * j + (i - k) = i + 3 * j - k by omega]
    · rw [if_neg h, choose_eq_zero_of_lt (by omega : i + 3 * j - k < 3 * j)]
      simp
  rw [key, mul_assoc, ← mul_pow, PowerSeries.mk_one_mul_one_sub_eq_one, one_pow, mul_one]
