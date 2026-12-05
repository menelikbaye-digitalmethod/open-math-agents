import OMAStatements.S_oeis_a178319
import Mathlib

open OMA.S_oeis_a178319

theorem K (q n : ℕ) (hq : 1 < q) : a q n ≡ 1 [ZMOD (q * (q - 1) : ℕ)] := by
  have key (e : ℕ) (he : 0 < e) : (q : ℤ) ^ e ≡ q [ZMOD (q * (q - 1) : ℕ)] := by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt he
    push_cast [Nat.cast_sub hq.le]
    simpa [pow_succ'] using ((Int.modEq_sub (q : ℤ) 1).pow e).mul_left' (c := q)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [a, Int.ModEq]
    | succ n =>
      rw [a]
      simpa using (ih n (by omega)).add (Int.modEq_zero_iff_dvd.2 (Finset.dvd_sum fun (k : Fin n) _ =>
        dvd_mul_of_dvd_right (Int.modEq_zero_iff_dvd.1 ((((ih k (by omega)).mul
          (key _ (Nat.div_pos (by nlinarith [Nat.sub_pos_of_lt k.2]) two_pos))).sub ((ih (k + 1) (by omega)).mul
          (key _ (Nat.div_pos (by nlinarith [Nat.sub_pos_of_lt k.2]) two_pos)))).trans (by simp))) _))

theorem OMA.solution : type_of% @OMA.S_oeis_a178319.main :=
  ⟨fun n => K 3 n (by omega), fun q n => K q n⟩
