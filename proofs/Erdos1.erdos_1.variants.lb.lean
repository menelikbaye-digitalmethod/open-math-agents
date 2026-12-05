import FormalConjectures.ErdosProblems.«1»
import Mathlib.Algebra.BigOperators.Fin

open Finset

theorem OMA.solution : type_of% @Erdos1.erdos_1.variants.lb := by
  refine ⟨fun _ => (0 : ℝ), by simp, fun N A ⟨hs, hj⟩ => ?_⟩
  classical
  set n := A.card
  by_cases hn : n = 0
  · simp [hn]
  let m := 2 ^ (n - 1)
  have h2 : 2 * m = 2 ^ n := by rw [← pow_succ']; congr 1; omega
  have hr : (2 : ℝ) ^ n = 2 * m := by exact_mod_cast h2.symm
  let T := A.powerset.image (·.sum id)
  have hi : Set.InjOn (·.sum id) (A.powerset : Set (Finset ℕ)) :=
    fun S hS U hU h => congrArg Subtype.val (@hj ⟨S, mem_coe.1 hS⟩ ⟨U, mem_coe.1 hU⟩ h)
  have hT : T.card = m + m := by rw [card_image_of_injOn hi, card_powerset, ← h2, two_mul]
  let e := T.orderIsoOfFin hT
  have hsp : ∀ k (i : Fin (m + m)) (h : k + i.1 < m + m), (e i : ℕ) + k ≤ e ⟨k + i.1, h⟩ := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      intro i h
      have h1 := ih i (by omega)
      have h2 : (e ⟨k + i.1, by omega⟩ : ℕ) < e ⟨k + 1 + i.1, h⟩ :=
        e.strictMono (Fin.mk_lt_mk.2 (by omega))
      omega
  let ce := ∑ a ∈ A, (a : ℝ)
  have hp : 2 * (m : ℝ) ^ 3 ≤ ∑ i : Fin (m + m), (2 * (e i : ℝ) - ce) ^ 2 := by
    rw [Fin.sum_univ_add, ← sum_add_distrib]
    have pc (i : Fin m) : 2 * (m : ℝ) ^ 2 ≤
        (2 * (e (Fin.castAdd m i) : ℝ) - ce) ^ 2 + (2 * (e (Fin.natAdd m i) : ℝ) - ce) ^ 2 := by
      have hg : (e (Fin.castAdd m i) : ℝ) + m ≤ e (Fin.natAdd m i) := by
        exact_mod_cast hsp m (Fin.castAdd m i) (by simp)
      nlinarith [sq_nonneg ((e (Fin.castAdd m i) : ℝ) + e (Fin.natAdd m i) - ce),
        sq_nonneg ((e (Fin.natAdd m i) : ℝ) - e (Fin.castAdd m i) - m)]
    exact (le_of_eq (by simp; ring)).trans (sum_le_sum fun i _ => pc i)
  have hvi : ∀ B : Finset ℕ, ∑ S ∈ B.powerset, (2 * (∑ a ∈ S, (a : ℝ)) - ∑ a ∈ B, (a : ℝ)) ^ 2 =
      (2 : ℝ) ^ B.card * ∑ a ∈ B, (a : ℝ) ^ 2 := by
    intro B; induction B using Finset.induction_on with
    | empty => simp
    | @insert x B hx ih =>
      rw [sum_powerset_insert hx, ← sum_add_distrib]
      trans ∑ S ∈ B.powerset, (2 * (2 * ∑ a ∈ S, (a : ℝ) - ∑ a ∈ B, (a : ℝ)) ^ 2 + 2 * (x : ℝ) ^ 2)
      · refine sum_congr rfl fun S hS => ?_
        simp only [sum_insert hx, sum_insert fun h => hx (mem_powerset.1 hS h)]; ring
      · rw [sum_add_distrib, ← mul_sum, sum_const, card_powerset, nsmul_eq_mul, ih,
          card_insert_of_notMem hx, sum_insert hx]; push_cast; ring
  have hm : 2 * (m : ℝ) ^ 3 ≤ (2 : ℝ) ^ n * ∑ a ∈ A, (a : ℝ) ^ 2 := by
    refine hp.trans_eq ?_
    rw [show ∑ i, (2 * ((e i : ℕ) : ℝ) - ce) ^ 2 = ∑ x ∈ T, (2 * (x : ℝ) - ce) ^ 2 from by
      rw [← sum_coe_sort T]; exact Fintype.sum_equiv e.toEquiv _ _ fun _ => rfl,
      sum_image hi, ← hvi A]
    exact sum_congr rfl fun S _ => by dsimp [ce]; simp [Nat.cast_sum]
  have hu : ∑ a ∈ A, (a : ℝ) ^ 2 ≤ n * (N : ℝ) ^ 2 :=
    (sum_le_card_nsmul A _ ((N : ℝ) ^ 2) fun a ha => (sq_le_sq₀ (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)).2 (by exact_mod_cast (mem_Icc.1 (hs ha)).2)).trans (by simp [n])
  have hq : (m : ℝ) ^ 2 ≤ n * (N : ℝ) ^ 2 :=
    (le_of_mul_le_mul_left (by rw [hr] at hm; linarith only [hm])
      (by dsimp [m]; positivity : (0 : ℝ) < 2 * m)).trans hu
  simp only [sub_zero]
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn))]
  have hmN : (m : ℝ) ≤ N * Real.sqrt n := (sq_le_sq₀ (by positivity) (by positivity)).1 <| by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith [hq]
  linarith [hr, show (0 : ℝ) ≤ m by positivity]
