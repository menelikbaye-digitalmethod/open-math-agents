import OMAStatements.S_oeis_a388711

namespace OMA.P_oeis_a388711

open OMA.S_oeis_a388711

lemma choosable_iff {k : ℕ} (y : Fin k → ℕ) (hy : Monotone y) : Choosable y ↔ Superdiagonal y := by
  constructor
  · rintro ⟨c, hc, hb⟩ i
    have h := Finset.card_le_card_of_injOn c (s := Finset.Iic i) (t := Finset.Icc 1 (y i))
      (by
        intro j hj
        have hj' : j ≤ i := Finset.mem_Iic.mp hj
        simp only [Finset.coe_Icc, Set.mem_Icc]
        exact ⟨(hb j).1, (hb j).2.trans (hy hj')⟩)
      (fun a _ b _ hab => hc hab)
    rw [Fin.card_Iic, Nat.card_Icc] at h
    omega
  · intro h
    refine ⟨fun i => (i : ℕ) + 1, fun a b hab => Fin.ext (by simpa using hab), fun i => ⟨Nat.le_add_left 1 (i : ℕ), h i⟩⟩

theorem main_proof (n k : ℕ) : T n k = S n k := by
  unfold T S
  exact Nat.card_congr (Equiv.subtypeEquivRight fun y => and_congr_right fun hp => choosable_iff y hp.1)

end OMA.P_oeis_a388711

theorem OMA.solution : type_of% @OMA.S_oeis_a388711.main :=
  OMA.P_oeis_a388711.main_proof
