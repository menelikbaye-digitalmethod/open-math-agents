import OMAStatements.S_oeis_a386642
import Mathlib
open Finset

/-!
Proof of the conjectured formula for OEIS A386642.

Let `T y` be the rolls of n dice with values in `1..y`, and `N y k` the number of rolls in
`T y` with at least k ones. The generating polynomial of the number of ones over `T y` is
`(X + (y - 1))^n` (y >= 1), so `N y k = Sum_{j=k..n} C(n,j) (y-1)^(n-j)`, which by the binomial
theorem equals `y^n - Sum_{j<k} C(n,j) (y-1)^(n-j)`.

Splitting the rolls by their maximum m = n + 1 - k, the rolls with maximum exactly m are
`T m \ T (m-1)`, so a(n) = Sum_{k=1..n} (N (n-k+1) k - N (n-k) k). In the conjectured
formula the k-th summand is this difference, except for k = n where the subtracted expression
at y = 0 evaluates to 1 instead of N 0 n = 0; the final `+ 1` compensates.
-/

namespace OMA.A386642Proof

open OMA.S_oeis_a386642 Finset Polynomial

/-- Rolls of n dice with values in 1..y. -/
def T (n y : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun _ => Icc 1 y

theorem inner_sum (y : ℕ) (hy : 1 ≤ y) :
    ∑ v ∈ Icc 1 y, (if v = 1 then (X : ℤ[X]) else 1) = X + C ((y : ℤ) - 1) := by
  have h1 : (1 : ℕ) ∈ Icc 1 y := by simp [hy]
  rw [← add_sum_erase _ _ h1, if_pos rfl]
  rw [sum_congr rfl (g := fun _ => (1 : ℤ[X])) (fun v hv => by
    rw [mem_erase] at hv; rw [if_neg hv.1])]
  rw [sum_const, card_erase_of_mem h1, Nat.card_Icc]
  simp only [nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
  rw [C_sub, C_1, map_natCast]
  push_cast [Nat.cast_sub hy]
  ring

theorem genfun (n y : ℕ) (hy : 1 ≤ y) :
    ∑ f ∈ T n y, (X : ℤ[X]) ^ ones f = (X + C ((y : ℤ) - 1)) ^ n := by
  have : ∀ f : Fin n → ℕ, (X : ℤ[X]) ^ ones f = ∏ i, (if f i = 1 then X else 1) := by
    intro f
    rw [← prod_filter, prod_const]
    rfl
  simp_rw [this, T]
  rw [← prod_univ_sum (fun _ => Icc 1 y) (fun _ v => if v = 1 then (X : ℤ[X]) else 1)]
  rw [prod_congr rfl (fun i _ => inner_sum y hy), prod_const, card_univ,
    Fintype.card_fin]

theorem count_eq (n y : ℕ) (hy : 1 ≤ y) (j : ℕ) :
    ((#{f ∈ T n y | ones f = j} : ℕ) : ℤ) = (n.choose j : ℤ) * ((y : ℤ) - 1) ^ (n - j) := by
  have h := congrArg (fun p => Polynomial.coeff p j) (genfun n y hy)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, coeff_X_add_C_pow] at h
  rw [mul_comm, ← h, sum_boole]
  congr 2
  ext f
  simp [eq_comm]

theorem ones_le {n : ℕ} (f : Fin n → ℕ) : ones f ≤ n := by
  unfold ones
  calc _ ≤ (univ : Finset (Fin n)).card := card_filter_le _ _
    _ = n := by simp

theorem count_ge (n y : ℕ) (hy : 1 ≤ y) (k : ℕ) :
    ((#{f ∈ T n y | k ≤ ones f} : ℕ) : ℤ) =
      ∑ j ∈ Ico k (n + 1), (n.choose j : ℤ) * ((y : ℤ) - 1) ^ (n - j) := by
  rw [card_eq_sum_card_fiberwise (f := ones) (t := Ico k (n + 1))]
  · push_cast
    refine sum_congr rfl (fun j hj => ?_)
    rw [← count_eq n y hy j, filter_filter]
    congr 2
    apply filter_congr
    intro f _
    rw [mem_Ico] at hj
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by omega, h⟩
  · intro f hf
    simp only [coe_filter, Set.mem_setOf_eq] at hf
    simp only [coe_Ico, Set.mem_Ico]
    exact ⟨hf.2, Nat.lt_succ_of_le (ones_le f)⟩

/-- Binomial theorem, split at k. -/
theorem binom_split (n k : ℕ) (hk : k ≤ n + 1) (w : ℤ) :
    (w + 1) ^ n - ∑ j ∈ range k, (n.choose j : ℤ) * w ^ (n - j) =
      ∑ j ∈ Ico k (n + 1), (n.choose j : ℤ) * w ^ (n - j) := by
  have h := add_pow (1 : ℤ) w n
  rw [sub_eq_iff_eq_add, add_comm (∑ j ∈ Ico k (n + 1), _), sum_range_add_sum_Ico _ hk,
    add_comm w 1, h]
  refine sum_congr rfl (fun j _ => ?_)
  ring

theorem T_zero (n : ℕ) (hn : 1 ≤ n) : T n 0 = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro f hf
  have := Fintype.mem_piFinset.1 hf ⟨0, hn⟩
  simp at this

theorem sup_le_iff' {n : ℕ} (f : Fin n → ℕ) (y : ℕ) : maxRoll f ≤ y ↔ ∀ i, f i ≤ y := by
  unfold maxRoll
  simp [sup_le_iff]

/-- The rolls of `T n n` with maximum n + 1 - k satisfying the condition. -/
theorem fiber (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : k ∈ Icc 1 n) :
    {f ∈ rolls n | n - maxRoll f + 1 ≤ ones f ∧ n + 1 - maxRoll f = k} =
      {f ∈ T n (n + 1 - k) | k ≤ ones f} \ {f ∈ T n (n - k) | k ≤ ones f} := by
  rw [mem_Icc] at hk
  ext f
  simp only [rolls, T, mem_filter, mem_sdiff, Fintype.mem_piFinset,
    mem_Icc, forall_and]
  have hA := sup_le_iff' f n
  have hB := sup_le_iff' f (n + 1 - k)
  have hC := sup_le_iff' f (n - k)
  have hD : ∀ i, f i ≤ maxRoll f := fun i => le_sup (f := f) (mem_univ i)
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨⟨h1, hB.1 (by omega)⟩, by omega⟩, ?_⟩
    rintro ⟨⟨_, h5⟩, _⟩
    have := hC.2 h5
    omega
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have hm1 : 1 ≤ maxRoll f := le_trans (h1 ⟨0, hn⟩) (hD ⟨0, hn⟩)
    have hle : maxRoll f ≤ n + 1 - k := hB.2 h2
    have hgt : ¬ maxRoll f ≤ n - k := by
      intro h; exact h4 ⟨⟨h1, hC.1 h⟩, h3⟩
    refine ⟨⟨h1, hA.1 (by omega)⟩, by omega, by omega⟩

theorem T_mono (n y z : ℕ) (h : y ≤ z) (k : ℕ) :
    {f ∈ T n y | k ≤ ones f} ⊆ {f ∈ T n z | k ≤ ones f} := by
  intro f hf
  simp only [T, mem_filter, Fintype.mem_piFinset, mem_Icc] at hf ⊢
  exact ⟨fun i => ⟨(hf.1 i).1, le_trans (hf.1 i).2 h⟩, hf.2⟩

theorem a_split (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℤ) = ∑ k ∈ Icc 1 n,
      (((#{f ∈ T n (n + 1 - k) | k ≤ ones f} : ℕ) : ℤ) - ((#{f ∈ T n (n - k) | k ≤ ones f} : ℕ) : ℤ)) := by
  unfold a
  rw [card_eq_sum_card_fiberwise (f := fun f => n + 1 - maxRoll f) (t := Icc 1 n)]
  · push_cast
    refine sum_congr rfl (fun k hk => ?_)
    rw [filter_filter, fiber n hn k hk, card_sdiff_of_subset (T_mono n _ _ (by omega) k)]
    rw [Nat.cast_sub (card_le_card (T_mono n _ _ (by omega) k))]
  · intro f hf
    simp only [coe_filter, Set.mem_setOf_eq, rolls, Fintype.mem_piFinset,
      mem_Icc] at hf
    simp only [coe_Icc, Set.mem_Icc]
    have hD : ∀ i, f i ≤ maxRoll f := fun i => le_sup (f := f) (mem_univ i)
    have hm1 : 1 ≤ maxRoll f := le_trans (hf.1 ⟨0, hn⟩).1 (hD ⟨0, hn⟩)
    have hmn : maxRoll f ≤ n := (sup_le_iff' f n).2 (fun i => (hf.1 i).2)
    omega

end OMA.A386642Proof

open OMA.A386642Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a386642.main := by
  intro n hn
  rw [a_split n hn]
  have key : ∀ k ∈ Icc 1 n,
      (((n : ℤ) - k + 1) ^ n
        - ∑ j ∈ range k, (n.choose j : ℤ) * ((n : ℤ) - k) ^ (n - j)
        - ((n : ℤ) - k) ^ n
        + ∑ j ∈ range k, (n.choose j : ℤ) * ((n : ℤ) - k - 1) ^ (n - j)) =
      (((filter (fun f => k ≤ OMA.S_oeis_a386642.ones f) (T n (n + 1 - k))).card : ℤ)
        - ((filter (fun f => k ≤ OMA.S_oeis_a386642.ones f) (T n (n - k))).card : ℤ))
        - (if k = n then 1 else 0) := by
    intro k hk
    rw [mem_Icc] at hk
    have e1 := binom_split n k (by omega) ((n : ℤ) - k)
    have e2 := binom_split n k (by omega) ((n : ℤ) - k - 1)
    have c1 := count_ge n (n + 1 - k) (by omega) k
    have h1 : ((n + 1 - k : ℕ) : ℤ) - 1 = (n : ℤ) - k := by
      push_cast [Nat.cast_sub (show k ≤ n + 1 by omega)]; ring
    rw [h1] at c1
    rcases Nat.lt_or_ge k n with hlt | hge
    · have c2 := count_ge n (n - k) (by omega) k
      have h2 : ((n - k : ℕ) : ℤ) - 1 = (n : ℤ) - k - 1 := by
        push_cast [Nat.cast_sub hlt.le]; ring
      rw [h2] at c2
      rw [if_neg (by omega), c1, c2]
      linear_combination e1 - e2
    · have hkn : k = n := by omega
      have h0 : n - k = 0 := by omega
      rw [if_pos hkn, c1, h0, T_zero n hn, filter_empty, card_empty]
      have h3 : ∑ j ∈ Ico k (n + 1), (n.choose j : ℤ) * ((n : ℤ) - k - 1) ^ (n - j) = 1 := by
        rw [hkn, Nat.Ico_succ_singleton]; simp
      linear_combination e1 - e2 - h3
  rw [sum_congr rfl key]
  simp only [sum_sub_distrib, sum_ite_eq', mem_Icc, hn, le_refl, and_self,
    if_true]
  ring
