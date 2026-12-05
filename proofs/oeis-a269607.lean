import OMAStatements.S_oeis_a269607
import Mathlib

/-!
Same inclusion–exclusion as the previous proof, re-golfed. A word
w : Fin 4 → Fin (n+1) is invalid iff w0=w1=w2, or w1=w2=w3, or
(w0=w1, w2=w3, |w0-w2| = 1): the two triples overlap in the constant words
and the near-miss class is disjoint from both, so
valid = (n+1)^4 - 2(n+1)^2 + (n+1) - 2n = n^4 + 4n^3 + 4n^2 - n for every n,
including n = 0, which removes the case split from the downstream algebra.
Each bad class is counted by one generic injection-counting lemma.
-/

namespace P

open OMA.S_oeis_a269607

open scoped Classical

variable {n : ℕ}

abbrev W (n : ℕ) := Fin 4 → Fin (n + 1)

noncomputable def I (p : Prop) : ℤ := if p then 1 else 0

theorem vi (w : W n) : valid w ↔
    ¬(w 0 = w 1 ∧ w 1 = w 2) ∧ ¬(w 1 = w 2 ∧ w 2 = w 3) ∧
      (w 0 = w 1 → w 2 = w 3 → ¬w 1 = w 2 →
        (w 0).val + 2 ≤ (w 2).val ∨ (w 2).val + 2 ≤ (w 0).val) := by
  constructor
  · intro h
    refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_, fun a b c =>
      h 0 2 (by decide) a b fun k h1 h2 => by
        fin_cases k <;>
          first
          | exact absurd h1 (by decide)
          | exact absurd h2 (by decide)
          | exact c⟩
    · have d : (w 0).val + 2 ≤ (w 1).val ∨ (w 1).val + 2 ≤ (w 0).val :=
        h 0 1 (by decide) a b fun k h1 h2 => by
          fin_cases k <;> first | exact absurd h1 (by decide) | exact absurd h2 (by decide)
      rw [a] at d; omega
    · have d : (w 1).val + 2 ≤ (w 2).val ∨ (w 2).val + 2 ≤ (w 1).val :=
        h 1 2 (by decide) a b fun k h1 h2 => by
          fin_cases k <;> first | exact absurd h1 (by decide) | exact absurd h2 (by decide)
      rw [a] at d; omega
  · rintro ⟨h1, h2, h3⟩ i j hij a b hk
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | exact (h1 ⟨a, b⟩).elim
      | exact (h2 ⟨a, b⟩).elim
      | exact h3 a b (hk 1 (by decide) (by decide))

set_option maxHeartbeats 2000000 in
theorem J (w : W n) : I (valid w) =
    1 - I (w 0 = w 1 ∧ w 1 = w 2) - I (w 1 = w 2 ∧ w 2 = w 3)
      + I (w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3)
      - I (w 0 = w 1 ∧ w 2 = w 3 ∧ (w 0).val + 1 = (w 2).val)
      - I (w 0 = w 1 ∧ w 2 = w 3 ∧ (w 2).val + 1 = (w 0).val) := by
  simp only [I, vi, Fin.ext_iff]
  split_ifs <;> omega

theorem sum_ind {ι : Type*} [Fintype ι] (p : ι → Prop) :
    (∑ x, I (p x)) = (Nat.card {x // p x} : ℤ) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Finset.sum_boole p _

theorem Cnt {β α : Type*} [Fintype α] {p : β → Prop} (f : α → β)
    (hi : Function.Injective f) (he : ∀ w, p w ↔ ∃ a, f a = w) :
    Nat.card {w // p w} = Fintype.card α := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight he)]
  exact (Nat.card_congr (Equiv.ofInjective f hi).symm).trans Nat.card_eq_fintype_card

theorem A (n : ℕ) : a n = (n : ℤ) ^ 4 + 4 * (n : ℤ) ^ 3 + 4 * (n : ℤ) ^ 2 - n := by
  have c0 : Nat.card {w : W n // w 0 = w 1 ∧ w 1 = w 2}
      = Fintype.card (Fin (n + 1) × Fin (n + 1)) :=
    Cnt (fun a : Fin (n + 1) × Fin (n + 1) => ![a.1, a.1, a.1, a.2])
      (fun a b h => Prod.ext (congrFun h 0) (congrFun h 3)) fun w =>
      ⟨fun ⟨h1, h2⟩ => ⟨(w 0, w 3), funext fun j => by
        fin_cases j; exacts [rfl, h1, h1.trans h2, rfl]⟩,
       by rintro ⟨a, rfl⟩; exact ⟨rfl, rfl⟩⟩
  have c1 : Nat.card {w : W n // w 1 = w 2 ∧ w 2 = w 3}
      = Fintype.card (Fin (n + 1) × Fin (n + 1)) :=
    Cnt (fun a : Fin (n + 1) × Fin (n + 1) => ![a.2, a.1, a.1, a.1])
      (fun a b h => Prod.ext (congrFun h 1) (congrFun h 0)) fun w =>
      ⟨fun ⟨h1, h2⟩ => ⟨(w 1, w 0), funext fun j => by
        fin_cases j; exacts [rfl, rfl, h1, h1.trans h2]⟩,
       by rintro ⟨a, rfl⟩; exact ⟨rfl, rfl⟩⟩
  have cs : Nat.card {w : W n // w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3}
      = Fintype.card (Fin (n + 1)) :=
    Cnt (fun u : Fin (n + 1) => ![u, u, u, u]) (fun a b h => congrFun h 0) fun w =>
      ⟨fun ⟨h1, h2, h3⟩ => ⟨w 0, funext fun j => by
        fin_cases j; exacts [rfl, h1, h1.trans h2, (h1.trans h2).trans h3]⟩,
       by rintro ⟨u, rfl⟩; exact ⟨rfl, rfl, rfl⟩⟩
  have cu : Nat.card {w : W n // w 0 = w 1 ∧ w 2 = w 3 ∧ (w 0).val + 1 = (w 2).val}
      = Fintype.card (Fin n) :=
    Cnt (fun u : Fin n => ![u.castSucc, u.castSucc, u.succ, u.succ])
      (fun a b h => Fin.castSucc_injective _ (congrFun h 0)) fun w =>
      ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨(w 0).val, by have := (w 2).isLt; omega⟩, funext fun j => by
        fin_cases j; exacts [rfl, h1, Fin.ext h3, (Fin.ext h3).trans h2]⟩,
       by rintro ⟨u, rfl⟩; exact ⟨rfl, rfl, rfl⟩⟩
  have cd : Nat.card {w : W n // w 0 = w 1 ∧ w 2 = w 3 ∧ (w 2).val + 1 = (w 0).val}
      = Fintype.card (Fin n) :=
    Cnt (fun u : Fin n => ![u.succ, u.succ, u.castSucc, u.castSucc])
      (fun a b h => Fin.succ_injective _ (congrFun h 0)) fun w =>
      ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨(w 2).val, by have := (w 0).isLt; omega⟩, funext fun j => by
        fin_cases j; exacts [Fin.ext h3, (Fin.ext h3).trans h1, rfl, h2]⟩,
       by rintro ⟨u, rfl⟩; exact ⟨rfl, rfl, rfl⟩⟩
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (W n))) rfl fun w _ => J w
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_ind, c0, c1, cs, cu, cd,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_prod] at h
  rw [a]
  split_ifs with hn
  · subst hn; norm_num
  · rw [h]; push_cast; ring

theorem R (n : ℕ) (hn : 5 < n) :
    a n = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
  simp only [A, Int.natCast_sub (show 1 ≤ n by omega), Int.natCast_sub (show 2 ≤ n by omega),
    Int.natCast_sub (show 3 ≤ n by omega), Int.natCast_sub (show 4 ≤ n by omega),
    Int.natCast_sub (show 5 ≤ n by omega)]
  push_cast
  ring

open PowerSeries in
theorem G : (1 - X) ^ 5 * mk a = 2 * X * (4 + 11 * X - 4 * X ^ 2 + X ^ 3) := by
  have hd : ((1 - X) : PowerSeries ℤ) ^ 5 =
      1 - C 5 * X ^ 1 + C 10 * X ^ 2 - C 10 * X ^ 3 + C 5 * X ^ 4 - X ^ 5 := by
    norm_num
    ring
  have hq : (2 * X * (4 + 11 * X - 4 * X ^ 2 + X ^ 3) : PowerSeries ℤ) =
      C 8 * X ^ 1 + C 22 * X ^ 2 - C 8 * X ^ 3 + C 2 * X ^ 4 := by
    norm_num
    ring
  rw [hd, hq]
  ext m
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul,
    coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  by_cases hm : m < 6
  · interval_cases m <;> norm_num [A]
  · simp only [if_pos (show 1 ≤ m by omega), if_pos (show 2 ≤ m by omega),
      if_pos (show 3 ≤ m by omega), if_pos (show 4 ≤ m by omega),
      if_pos (show 5 ≤ m by omega), if_neg (show m ≠ 1 by omega),
      if_neg (show m ≠ 2 by omega), if_neg (show m ≠ 3 by omega),
      if_neg (show m ≠ 4 by omega), mul_zero, add_zero, sub_zero]
    have hr := R m (by omega)
    omega

end P

theorem OMA.solution : type_of% @OMA.S_oeis_a269607.main := ⟨P.G, P.R⟩
