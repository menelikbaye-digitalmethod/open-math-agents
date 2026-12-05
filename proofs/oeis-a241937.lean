import OMAStatements.S_oeis_a241937
import Mathlib

open Finset OMA OMA.S_oeis_a241937 PowerSeries

abbrev T (t : ℕ) := {x : Fin 6 → ℕ // ∑ i, x i = t}

instance (t : ℕ) : Finite (T t) := .of_equiv _ (Sym.equivNatSumOfFintype _ _)

theorem cT (t : ℕ) : (Nat.card (T t) : ℚ) = (t+1)*(t+2)*(t+3)*(t+4)*(t+5)/120 := by
  simp [← Nat.card_congr (Sym.equivNatSumOfFintype _ _), Sym.card_sym_eq_choose, add_comm 5 t,
    Nat.cast_choose ℚ (by omega : t ≤ t+5), Nat.factorial]
  field_simp
  ring

def B (n : ℕ) : {x : Fin 5 → Fin (n+1) // good x} ≃
    {y : T (2*n) // ∀ i : Fin 5, y.1 i.succ ≤ n} where
  toFun x := ⟨⟨Fin.cons (2*n - ∑ i, (x.1 i : ℕ)) (fun i => x.1 i), by
    have := x.2; simp [good, S_oeis_a241937.get, sum_range_succ, Fin.sum_univ_succ] at *; omega⟩,
    fun i => (x.1 i).is_le⟩
  invFun y := ⟨fun i => ⟨_, Nat.lt_succ_of_le (y.2 i)⟩, by
    have := y.1.2; simp [good, S_oeis_a241937.get, sum_range_succ, Fin.sum_univ_succ] at *; omega⟩
  left_inv _ := rfl
  right_inv y := by
    ext i; refine Fin.cases ?_ (fun _ => rfl) i; have := y.1.2; simp [Fin.sum_univ_succ] at *; omega

theorem L (k : ℕ) : Nat.card (Fin 5 × T k) =
    Nat.card {y : T (2*(k+1)) // ∃ i : Fin 5, k+1 < y.1 i.succ} := by
  refine Nat.card_eq_of_bijective (fun z => ⟨⟨z.2.1 + Pi.single z.1.succ (k+2), by
    simp [sum_add_distrib, z.2.2]; omega⟩, z.1, by simp; omega⟩) ⟨?_, ?_⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    simp [funext_iff] at h
    obtain rfl : i = j := by
      by_contra ne
      have := h i.succ
      have := (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i.succ)).trans y.2.le
      simp [ne] at *
      omega
    simp [Subtype.ext (funext fun k => Nat.add_right_cancel (h k))]
  · rintro ⟨z, i, hi⟩
    have hr : z.1 - Pi.single i.succ (k+2) + Pi.single i.succ (k+2) = z.1 := by
      funext k; by_cases h : k = i.succ <;> simp [h]; omega
    refine ⟨⟨i, _, ?_⟩, Subtype.ext (Subtype.ext hr)⟩
    have := hr ▸ z.2
    simp [sum_add_distrib] at this ⊢
    omega

theorem V (k : ℕ) : (a (k+1) : ℚ) = Nat.card (T (2*(k+1))) - 5 * Nat.card (T k) := by
  simp [a, ← Nat.card_congr (Equiv.sumCompl fun y : T (2*(k+1)) => ∀ i : Fin 5, y.1 i.succ ≤ k+1),
    Nat.card_sum, ← Nat.card_congr (B _), ← L k, Fintype.card_subtype]

theorem OMA.solution : type_of% @OMA.S_oeis_a241937.main := by
  refine ⟨?_, fun n hn => ?_⟩
  · ext n
    rcases n with _|_|_|_|_|_|_|n <;> simp [pow_succ, mul_sub, mul_add, ← mul_assoc, ← map_ofNat C, coeff_X] <;> simp [V, cT] <;> ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [V, cT]
    ring
