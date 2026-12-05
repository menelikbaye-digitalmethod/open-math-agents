import OMAReductions.R_oeis_a085044_R1_H3_R1

-- Step oeis-a085044.R1.H3.R1.H2: hypothesis H2 of reduction oeis-a085044.R1.H3.R1
-- Credit: @brunopjacob
-- H2 := ∀ d c m : ℕ, Nat.Coprime d m → Nat.Coprime c m → Nat.Coprime (d + c) m →     d.divisors.card + c.divisors.card = (d + c).divisors.card →     (d * m).divisors.card + (c * m).divisors.card = (d * m + c * m).divisors.card

theorem OMA.solution : OMA.R_oeis_a085044_R1_H3_R1.H2 := by
  intro d c m hd hc hdc h
  rw [← add_mul, Nat.Coprime.card_divisors_mul hd, Nat.Coprime.card_divisors_mul hc,
    Nat.Coprime.card_divisors_mul hdc, ← add_mul, h]
