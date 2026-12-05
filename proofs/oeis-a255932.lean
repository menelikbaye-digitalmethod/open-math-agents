import OMAStatements.S_oeis_a255932

-- q = mkRat ((2n-1)!!^2) (2n * 2^(2n)); den (mkRat a b) is at most b, and 2n <= 2^n.
open Nat
theorem OMA.solution : type_of% @OMA.S_oeis_a255932.main := fun n hn => ⟨mkRat ((2*n-1)‼^2) (2*n*2^(2*n)), by
    rw [Rat.mkRat_eq_div, OMA.S_oeis_a255932.value, Real.Gamma_nat_add_half]
    simp [div_pow, mul_pow, Real.pi_pos.le]
    field_simp
    ring, by
    rw [Rat.den_mkRat, if_neg (by positivity)]
    exact (Nat.div_le_self _ _).trans ((Nat.mul_le_mul_right _ (mul_le_pow (by omega) n)).trans (Eq.le (by ring)))⟩
