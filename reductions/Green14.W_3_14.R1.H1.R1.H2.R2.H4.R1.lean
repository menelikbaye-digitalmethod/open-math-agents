import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H2_R2

/-!
# Shorter intervals for the last two first-red positions

The two anchor configurations each force a progression on 180 sites.
The first certificate uses sites one through 180 of the original board.
The second uses sites zero through 179. Both bounds lift to the 181-site target.
-/

namespace OMA.R_Green14_W_3_14_R1_H1_R1_H2_R2_H4_R1

def H1 : Prop :=
  ∀ c : Nat → Bool, c 87 = true → c 95 = true →
    (∀ q : Nat, 87 < q → q < 95 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 180 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

def H2 : Prop :=
  ∀ c : Nat → Bool, c 88 = true → c 97 = true →
    (∀ q : Nat, 88 < q → q < 97 → c q = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 180 ∧
      ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

theorem main : H1 → H2 → OMA.R_Green14_W_3_14_R1_H1_R1_H2_R2.H4 := by
  intro first second c p choices anchor red gap
  rcases choices with rfl | rfl
  · obtain ⟨b,a,d,hd,hbound,hcolors⟩ :=
      first (fun i => c (1+i)) anchor red
        (fun q hlo hhi => gap (1+q) (by omega) (by omega))
    refine ⟨b,1+a,d,hd,?_,?_⟩
    · omega
    · intro t ht
      simpa only [Nat.add_assoc] using hcolors t ht
  · obtain ⟨b,a,d,hd,hbound,hcolors⟩ := second c anchor red gap
    exact ⟨b,a,d,hd,Nat.lt_trans hbound (by decide),hcolors⟩

end OMA.R_Green14_W_3_14_R1_H1_R1_H2_R2_H4_R1
