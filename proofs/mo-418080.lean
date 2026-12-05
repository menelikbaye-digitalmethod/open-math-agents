import OMAStatements.S_mo_418080
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_418080.main := by
  constructor
  · let K := AlgebraicClosure ℚ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y h
      exact congrArg (fun z : Matrix (Fin 2) (Fin 2) K => z 0 1) h
    · intro x y
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
    · refine ⟨1, fun h => ?_⟩
      have hh := congrArg (fun z : Matrix (Fin 2) (Fin 2) K => z 0 1) h
      exact one_ne_zero hh
    · intro p hp x hx
      obtain ⟨n, hn, hxn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
      rw [nsmul_eq_mul] at hxn
      have hz := (mul_eq_zero.mp hxn).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
      subst x
      exact ⟨0, by simp, by simp⟩
  · intro T C _ _ _ f hf h
    letI := Fintype.ofFinite C
    have hs (n : ℕ) (hn : 0 < n) : Function.Surjective (fun t : T => t ^ n) := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases e : n = 1
        · subst n; intro t; exact ⟨t, pow_one t⟩
        · obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd (n := n) e
          have hk0 : 0 < k := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hk; omega
          have hkn : k < n := by rw [hk]; nlinarith [hp.two_le]
          intro t
          obtain ⟨a, ha⟩ := ih k hkn hk0 t
          obtain ⟨b, hb⟩ := h p hp a
          exact ⟨b, calc b ^ n = (b ^ p) ^ k := by rw [hk, pow_mul]
                         _ = a ^ k := congrArg (fun z => z ^ k) hb
                         _ = t := ha⟩
    have hc (c : C) : c = 1 := by
      obtain ⟨t, rfl⟩ := hf c
      obtain ⟨a, rfl⟩ := hs (Fintype.card C) Fintype.card_pos t
      rw [map_pow, pow_card_eq_one]
    exact ⟨fun x y => (hc x).trans (hc y).symm⟩
