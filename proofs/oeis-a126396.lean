import OMAStatements.S_oeis_a126396
import Mathlib

/-!
Proof. The condition on consecutive entries says that `List.ofFn x` is a chain for `close` (`ai`). `cnt n v` counts the chains of length n that may follow the digit v. Then
a (n+1) = sum over v of cnt n v (`as`) and cnt (n+1) v = sum over the neighbours w of v of
cnt n w (`cs`). The order 5 recurrence holds for `cnt` at n = 0 for every v (finite check) and is
preserved by the linear step `cs`, hence it holds for a; the generating function identity is the
recurrence together with the first values a 0 = 1, a 1 = 9, a 2 = 39, a 3 = 175, a 4 = 793, a 5 = 3611.
-/

open OMA.S_oeis_a126396 PowerSeries

def cnt (n : ℕ) (v : Fin 9) : ℕ :=
  (Finset.univ.filter fun g : Fin n → Fin 9 => (v :: List.ofFn g).IsChain close).card

theorem ai {n : ℕ} (x : Fin n → Fin 9) :
    (∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → close (x i) (x j)) ↔ (List.ofFn x).IsChain close := by
  simp only [List.isChain_iff_getElem, List.length_ofFn, List.getElem_ofFn]
  exact ⟨fun h i hi => h ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl, fun h i j e => by
    have := h i (e ▸ j.2)
    rwa [show (⟨i + 1, e ▸ j.2⟩ : Fin n) = j from Fin.ext e.symm] at this⟩

theorem sc (n : ℕ) (F : (Fin (n + 1) → Fin 9) → ℕ) :
    ∑ f, F f = ∑ x, ∑ g : Fin n → Fin 9, F (Fin.cons x g) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 9)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem as (n : ℕ) : a (n + 1) = ∑ v, cnt n v := by
  simp only [a, cnt, ai, Finset.card_filter, sc n, List.ofFn_cons]

theorem cs (n : ℕ) (v : Fin 9) :
    cnt (n + 1) v = ∑ w ∈ Finset.univ.filter (close v), cnt n w := by
  simp only [cnt, Finset.card_filter, sc n, Finset.sum_filter, List.ofFn_cons,
    List.isChain_cons_cons]
  exact Finset.sum_congr rfl fun w _ => by by_cases h : close v w <;> simp [h]

theorem c0 (v : Fin 9) : cnt 0 v = 1 := by simp [cnt]

theorem cr (n : ℕ) : ∀ v, (cnt (n + 5) v : ℤ) =
    6 * cnt (n + 4) v - 5 * cnt (n + 3) v - 8 * cnt (n + 2) v + 4 * cnt (n + 1) v + 2 * cnt n v := by
  induction n with
  | zero => simp only [cs, c0]; decide +kernel
  | succ n ih =>
    intro v
    simp only [cs _ v, Nat.cast_sum, ih, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]

theorem OMA.solution : type_of% @OMA.S_oeis_a126396.main := by
  have z : a 0 = 1 := by simp [a]
  have v : a 1 = 9 ∧ a 2 = 39 ∧ a 3 = 175 ∧ a 4 = 793 ∧ a 5 = 3611 := by
    simp only [as, cs, c0]; decide +kernel
  have r (n : ℕ) : (a (n + 6) : ℤ) = 6 * a (n + 5) - 5 * a (n + 4) - 8 * a (n + 3) + 4 * a (n + 2) + 2 * a (n + 1) := by
    simp only [as, Nat.cast_sum, cr n, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  have q (n : ℕ) : (a (n + 6) : ℚ) = 6 * a (n + 5) - 5 * a (n + 4) - 8 * a (n + 3) + 4 * a (n + 2) + 2 * a (n + 1) := by
    exact_mod_cast r n
  refine ⟨?_, ?_⟩
  · ext (_ | _ | _ | _ | _ | _ | k) <;>
      simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_mul_C, coeff_X,
        coeff_one, ← map_ofNat (C : ℚ →+* _), z, v, q] <;> ring
  · rintro (_ | _ | _ | _ | _ | _ | n) h
    any_goals omega
    exact r n
