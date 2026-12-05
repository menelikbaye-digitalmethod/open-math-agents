import OMAReductions.R_Kourovka_20_51_kourovka_20_51_R2
import Mathlib.Tactic

/-! Split the cyclic-kernel construction into arithmetic existence and the lifting of roots. -/

-- Credit: @AlAntonov
namespace OMA.R_Kourovka_20_51_kourovka_20_51_R2_H1_R1

/-- Find a complement order for which every residue field admits the required roots. -/
def H1 : Prop :=
  ∀ t : ℕ, t.Prime → 3 < t →
    ∃ d : ℕ, 1 < d ∧ Odd d ∧ d < t ∧
      ∀ r : ℕ, r.Prime → r ∣ d * (t - d) + 1 → d ∣ r - 1

/-- Lift the residue-field criterion to a free scalar action on a cyclic kernel. -/
def H2 : Prop :=
  ∀ d N : ℕ, 1 < d → 1 < N →
    (∀ r : ℕ, r.Prime → r ∣ N → d ∣ r - 1) →
    ∃ u : ZMod N, u ^ d = 1 ∧ ∀ i : ℕ, 0 < i → i < d → IsUnit (1 - u ^ i)

theorem main : H1 → H2 → OMA.R_Kourovka_20_51_kourovka_20_51_R2.H1 := by
  intro chooseOrder liftRoots t ht hlarge
  obtain ⟨d, hd, hodd, hdt, hres⟩ := chooseOrder t ht hlarge
  have hdpos : 0 < d := by omega
  have hdiff : 0 < t - d := by omega
  have hN : 1 < d * (t - d) + 1 := by
    have := Nat.mul_pos hdpos hdiff
    omega
  obtain ⟨u, hu, hfree⟩ := liftRoots d _ hd hN hres
  refine ⟨d, d * (t - d) + 1, u, hd, hodd, hN, ?_, hu, hfree, ?_⟩
  · have htodd : Odd t := ht.odd_of_ne_two (by omega)
    rw [Nat.odd_iff] at htodd hodd ⊢
    have heven : (t - d) % 2 = 0 := by omega
    simp [Nat.add_mod, Nat.mul_mod, heven]
  · simp [hdpos, Nat.add_sub_of_le hdt.le]

end OMA.R_Kourovka_20_51_kourovka_20_51_R2_H1_R1
