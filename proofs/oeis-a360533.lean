import OMAStatements.S_oeis_a360533

open OMA.S_oeis_a360533

-- Diagonal 1 consists of 2r², so its only prime is 2.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a360533.main) := by
  intro h
  apply h 1 (by decide)
  apply (Set.finite_singleton 2).subset
  rintro p ⟨hp, r, c, hr, _, hdiag, rfl⟩
  have hc : c = r+1 := by omega
  subst c
  have hw : entry r (r+1) = 2 * r^2 := by
    unfold entry
    rw [show r+(r+1)-1 = r*2 by omega, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    have hsub : r+(r+1)-2+1 = 2*r := by omega
    nlinarith [congrArg (· * r) hsub]
  rw [hw] at hp ⊢
  have hd : 2 ∣ 2*r^2 := dvd_mul_right _ _
  rcases (Nat.dvd_prime hp).mp hd with hbad | heq
  · omega
  · exact heq.symm
