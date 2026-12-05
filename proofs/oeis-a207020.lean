import OMAStatements.S_oeis_a207020
import Mathlib

namespace A207020Repair
open OMA.S_oeis_a207020
section generic
variable {S : Type} [Fintype S] [DecidableEq S] (R : S → S → Prop) [DecidableRel R]

def Chain (n : ℕ) := {y : Fin (n + 1) → S // ∀ i : Fin n, R (y i.castSucc) (y i.succ)}

instance (n : ℕ) : Fintype (Chain R n) := by unfold Chain; infer_instance

def V : ℕ → S → ℕ
  | 0, _ => 1
  | n + 1, s => ∑ t, if R s t then V n t else 0

theorem cardStart (n : ℕ) (s : S) :
    Fintype.card {y : Chain R n // y.1 0 = s} = V R n s := by
  induction n generalizing s with
  | zero =>
    simp only [V]
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨⟨fun _ => s, fun i => i.elim0⟩, rfl⟩, ?_⟩
    rintro ⟨⟨y, hy⟩, h0⟩
    apply Subtype.ext; apply Subtype.ext
    funext j
    have : j = 0 := Fin.ext (by have := j.2; omega)
    subst this; exact h0
  | succ n ih =>
    have e : {y : Chain R (n + 1) // y.1 0 = s} ≃
        Σ t : S, {z : Chain R n // z.1 0 = t ∧ R s t} :=
      { toFun := fun y => ⟨y.1.1 1, ⟨⟨fun j => y.1.1 j.succ, fun i => y.1.2 i.succ⟩, rfl, by
          have h := y.1.2 0
          have h0 : y.1.1 (Fin.castSucc 0) = s := y.2
          rw [h0] at h
          exact h⟩⟩
        invFun := fun p => ⟨⟨Fin.cons s p.2.1.1, by
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · have h2 := p.2.2.2
            rw [← p.2.2.1] at h2
            simpa using h2
          · simpa using p.2.1.2 j⟩, rfl⟩
        left_inv := by
          rintro ⟨⟨y, hy⟩, h0⟩
          apply Subtype.ext; apply Subtype.ext
          funext j
          refine Fin.cases ?_ (fun k => ?_) j
          · simpa using h0.symm
          · simp
        right_inv := by
          rintro ⟨t, ⟨⟨z, hz⟩, h1, h2⟩⟩
          simp only [Fin.cons_succ]
          have : (Fin.cons s z : Fin (n + 2) → S) 1 = t := by
            have : (1 : Fin (n + 2)) = Fin.succ 0 := rfl
            rw [this, Fin.cons_succ]; exact h1
          subst this
          rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp only [V]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : R s t
    · simp only [h, if_true, and_true]
      exact ih t
    · simp only [h, if_false, and_false]
      simp

theorem cardChain (n : ℕ) : Fintype.card (Chain R n) = ∑ s, V R n s := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (fun y : Chain R n => y.1 0)), Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro s _
  exact cardStart R n s

omit [DecidableEq S] in
theorem rec_gen (m : ℕ) (c : ℕ → ℤ)
    (h0 : ∀ s, ∑ j ∈ Finset.range (m + 1), c j * (V R j s : ℤ) = 0) :
    ∀ n s, ∑ j ∈ Finset.range (m + 1), c j * (V R (n + j) s : ℤ) = 0 := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    intro s
    have : ∀ j, (V R (n + 1 + j) s : ℤ) = ∑ t, if R s t then (V R (n + j) t : ℤ) else 0 := by
      intro j
      rw [show n + 1 + j = (n + j) + 1 by omega]
      simp [V]
    simp only [this, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro t _
    by_cases h : R s t
    · have := ih t
      simp only [h, if_true]
      simpa [← Finset.mul_sum] using this
    · simp [h]

theorem rec_total (m : ℕ) (c : ℕ → ℤ)
    (h0 : ∀ s, ∑ j ∈ Finset.range (m + 1), c j * (V R j s : ℤ) = 0) (n : ℕ) :
    ∑ j ∈ Finset.range (m + 1), c j * (∑ s, (V R (n + j) s : ℤ)) = 0 := by
  have h := Finset.sum_eq_zero (s := (Finset.univ : Finset S)) (fun s _ => rec_gen R m c h0 n s)
  rw [Finset.sum_comm] at h
  simpa [Finset.mul_sum] using h
end generic
private abbrev BitRow := Fin 4 → Fin 2
private instance (r : BitRow) : Decidable (LineOK r) := by
  unfold LineOK
  infer_instance

private abbrev Legal := {r : BitRow // LineOK r}

private def down (r s : Legal) : Prop :=
  ∀ j : Fin 4, r.val j = 0 → s.val j = 0

private instance : DecidableRel down := fun _ _ => by unfold down; infer_instance

private theorem tri_iff (u v w : BitRow) :
    TriOK u v w ↔ ∀ j : Fin 4, v j = 0 → w j = 0 := by
  unfold TriOK
  apply forall_congr'
  intro j
  generalize u j = a, v j = b, w j = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private theorem legal_count : Fintype.card Legal = 9 := by decide +kernel

private def toChain (n : ℕ) (x : {x : Fin (n + 2) → BitRow // Good x}) :
    Legal × Chain down n :=
  ⟨⟨x.val 0, x.property.1 0⟩, ⟨fun i => ⟨x.val i.succ, x.property.1 i.succ⟩,
    fun i => (tri_iff _ _ _).mp (x.property.2 i.castSucc.castSucc i.castSucc.succ i.succ.succ
      (by simp) (by simp))⟩⟩

private def ofChain (n : ℕ) (x : Legal × Chain down n) :
    {x : Fin (n + 2) → BitRow // Good x} := by
  refine ⟨Fin.cons x.1.val (fun i => (x.2.val i).val), ?_⟩
  constructor
  · intro i
    exact Fin.cases (by simpa using x.1.property) (fun j => by simpa using (x.2.val j).property) i
  · intro i j l hj hl
    have hi : i.val < n := by omega
    let k : Fin n := ⟨i.val, hi⟩
    have ej : j = k.castSucc.succ := Fin.ext (by simpa [k] using hj)
    have el : l = k.succ.succ := Fin.ext (by simp [k]; omega)
    rw [ej, el]
    exact (tri_iff _ _ _).mpr (by simpa [down] using x.2.property k)

private theorem count_succ2 (n : ℕ) :
    a (n+2) = 9 * ∑ s : Legal, V down n s := by
  let E : {x : Fin (n + 2) → BitRow // Good x} ≃ Legal × Chain down n :=
    ⟨toChain n, ofChain n, by
      intro x; apply Subtype.ext; funext i; refine Fin.cases ?_ (fun j => ?_) i
      · simp [ofChain, toChain]
      · simp [ofChain, toChain], by
      rintro ⟨u, y⟩; apply Prod.ext
      · apply Subtype.ext; simp [ofChain, toChain]
      · apply Subtype.ext; funext i; apply Subtype.ext; simp [ofChain, toChain]⟩
  rw [a, Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_prod, legal_count, cardChain]

private theorem count_one : a 1 = 9 := by
  let E : {x : Fin 1 → BitRow // Good x} ≃ Legal :=
    ⟨fun x => ⟨x.val 0, x.property.1 0⟩, fun y =>
        ⟨fun _ => y.val, ⟨fun _ => y.property, by
          intro i j l hj hl
          omega⟩⟩,
      by intro x; apply Subtype.ext; funext i; have hi : i = 0 := Subsingleton.elim _ _; simp [hi],
      by intro y; rfl⟩
  rw [a, Nat.card_congr E, Nat.card_eq_fintype_card, legal_count]

private def coeffR (j : ℕ) : ℤ := [1, -4, 6, -4, 1].getD j 0

private theorem rec_start : ∀ s : Legal, ∑ j ∈ Finset.range 5, coeffR j * (V down j s : ℤ) = 0 := by
  decide +kernel

private theorem rec_count (n : ℕ) (hn : 5 ≤ n) :
    (a n : ℤ) = 4 * (a (n-1) : ℤ) - 6 * (a (n-2) : ℤ) +
      4 * (a (n-3) : ℤ) - (a (n-4) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n-5, by omega⟩
  cases m with
  | zero =>
    norm_num [count_one, count_succ2]
    decide +kernel
  | succ m =>
    have h := rec_total down 4 coeffR rec_start m
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num [coeffR] at h
    have e0 : m + 1 + 5 = m + 4 + 2 := by omega
    have e1 : m + 1 + 5 - 1 = m + 3 + 2 := by omega
    have e2 : m + 1 + 5 - 2 = m + 2 + 2 := by omega
    have e3 : m + 1 + 5 - 3 = m + 1 + 2 := by omega
    have e4 : m + 1 + 5 - 4 = m + 2 := by omega
    rw [e1, e2, e3, e4, e0]
    simp only [count_succ2]
    push_cast
    linarith

private theorem rec_rat (n : ℕ) (hn : 5 ≤ n) :
    (a n : ℚ) = 4 * (a (n-1) : ℚ) - 6 * (a (n-2) : ℚ) +
      4 * (a (n-3) : ℚ) - (a (n-4) : ℚ) := by
  have hh := congrArg (fun x : ℤ => (x : ℚ)) (rec_count n hn)
  push_cast at hh
  exact hh

private theorem closed_count (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = 6 * (n : ℚ)^3 + (27 / 2) * (n : ℚ)^2 - (21 / 2) * (n : ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h5 : 5 ≤ n
    · rw [rec_rat n h5, ih (n-1) (by omega) (by omega),
        ih (n-2) (by omega) (by omega), ih (n-3) (by omega) (by omega),
        ih (n-4) (by omega) (by omega)]
      push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
        Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 4 ≤ n by omega)]
      ring
    · interval_cases n <;> norm_num [count_one, count_succ2] <;> decide +kernel

open PowerSeries in
private theorem series_count : mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  have hden : constantCoeff ((1 - X) ^ 4 : PowerSeries ℚ) ≠ 0 := by simp
  unfold G
  rw [eq_mul_inv_iff_mul_eq hden]
  let B := mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
  change B * (1 - X)^4 = 9 * X * (1 + 5 * X - 2 * X^2)
  have hQ : ((1-X)^4 : PowerSeries ℚ) = 1 - C 4 * X + C 6 * X^2 - C 4 * X^3 + X^4 := by
    simp only [map_ofNat]; ring
  have hN : (9 * X * (1 + 5 * X - 2 * X^2) : PowerSeries ℚ) =
      C 9 * X + C 45 * X^2 - C 18 * X^3 := by simp only [map_ofNat]; ring
  rw [hQ, hN]
  have hB : B * (1 - C 4 * X + C 6 * X^2 - C 4 * X^3 + X^4) =
      B - C 4 * (X^1 * B) + C 6 * (X^2 * B) - C 4 * (X^3 * B) + X^4 * B := by ring
  rw [hB]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_X, B, coeff_mk]
  by_cases h5 : 5 ≤ n
  · have hrec := rec_rat n h5
    simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
      show n - 1 ≠ 0 by omega, show n - 2 ≠ 0 by omega, show n - 3 ≠ 0 by omega,
      show n - 4 ≠ 0 by omega, show 1 ≤ n by omega, show 2 ≤ n by omega,
      show 3 ≤ n by omega, show 4 ≤ n by omega]
    linarith
  · interval_cases n <;> norm_num [count_one, count_succ2] <;> decide +kernel

end A207020Repair

theorem OMA.solution : type_of% @OMA.S_oeis_a207020.main :=
  ⟨A207020Repair.rec_count, A207020Repair.series_count, A207020Repair.closed_count⟩