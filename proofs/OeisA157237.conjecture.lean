import FormalConjectures.OEIS.«157237»

private def D :=
  55132003097926188030936636010265417476348464347819405256015276477799966482558994420165931273594900527019847982516609104786164423897158407790560375565903948762889669001668945804525950256837278490724623989830716402701595152374601425869818690453251374457981271701695789578173349584688591360319138349912177152819260405

private lemma c : ∀ x : Fin 50, ∀ y : Fin 46,
    let m := 667623212539751 - (2 ^ x.1 + 11 * 2 ^ y.1)
    0 < x.1 → 0 < y.1 → m % 6 = 1 → 1 < D.gcd m ∧ D.gcd m < m := by decide +kernel

open Finset in
theorem OMA.disproof : ¬ (type_of% @OeisA157237.conjecture) := by
  intro h
  have hz : OeisA157237.a 333811606269876 = 0 := by
    unfold OeisA157237.a; rw [if_neg (by decide)]
    refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => if_neg fun ⟨l, p, m⟩ => ?_
    have a : x < 50 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (lt_of_lt_of_le (Nat.lt_of_add_right_lt l) (by decide))
    have b : y < 46 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (Nat.lt_of_mul_lt_mul_left (a := 11) (lt_of_lt_of_le (Nat.lt_of_add_left_lt l) (by decide)))
    have ⟨u, v⟩ := c ⟨x, a⟩ ⟨y, b⟩ (mem_Icc.1 hx).1 (mem_Icc.1 hy).1 m
    exact Nat.not_prime_of_dvd_of_lt (Nat.gcd_dvd_right _ _) u v p
  have := (h _ (by decide)).1 hz; omega
