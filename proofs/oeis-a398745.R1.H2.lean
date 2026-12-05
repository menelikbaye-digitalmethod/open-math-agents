import OMAReductions.R_oeis_a398745_R1

namespace PellH2

def residues (x y : ℕ) : Prop :=
  (x % 24 = 1 ∧ y % 24 = 1) ∨ (x % 24 = 7 ∧ y % 24 = 5) ∨
  (x % 24 = 17 ∧ y % 24 = 5) ∨ (x % 24 = 23 ∧ y % 24 = 1)

lemma step {x y : ℕ} (h : residues x y) : residues (3*x + 4*y) (2*x + 3*y) := by
  unfold residues at *
  rw [Nat.add_mod (3*x) (4*y), Nat.add_mod (2*x) (3*y),
      Nat.mul_mod 3 x, Nat.mul_mod 4 y, Nat.mul_mod 2 x, Nat.mul_mod 3 y]
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    rw [hx, hy] <;> decide

lemma of_equation (x y : ℕ) (hy : 0 < y) (he : x^2 + 1 = 2*y^2) : residues x y := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    by_cases hy1 : y = 1
    · subst y
      have hs : x^2 = 1 := by omega
      have hx : x = 1 := by simpa using hs
      subst x
      exact Or.inl ⟨rfl, rfl⟩
    have hyx : y < x := by
      by_contra! h
      nlinarith only [he, Nat.pow_le_pow_left h 2,
        Nat.pow_le_pow_left (show 2 ≤ y by omega) 2]
    have hxy : 2*x < 3*y := by
      by_contra! h
      nlinarith only [he, Nat.pow_le_pow_left h 2, Nat.zero_le (y^2)]
    have hle : 4*y ≤ 3*x := by
      by_contra! h
      nlinarith only [he, Nat.pow_le_pow_left h.le 2,
        Nat.pow_le_pow_left (show 3 ≤ y by omega) 2]
    let a := 3*x - 4*y
    let b := 3*y - 2*x
    have ha : a + 4*y = 3*x := Nat.sub_add_cancel hle
    have hb : b + 2*x = 3*y := Nat.sub_add_cancel hxy.le
    have hab : a^2 + 1 = 2*b^2 := by
      dsimp [a, b]
      zify [hle, hxy.le] at he ⊢
      nlinarith only [he]
    have hsmall := ih b (by omega) a (by omega) hab
    have rx : 3*a + 4*b = x := by omega
    have ry : 2*a + 3*b = y := by omega
    simpa only [rx, ry] using step hsmall

end PellH2

theorem OMA.solution : OMA.R_oeis_a398745_R1.H2 := by
  intro n p _ hp he h3 h8 _
  have h := PellH2.of_equation (2*n+1) p hp.pos (by nlinarith only [he])
  rw [← Nat.mod_mod_of_dvd p (by decide : 3 ∣ 24)] at h3
  rw [← Nat.mod_mod_of_dvd p (by decide : 8 ∣ 24)] at h8
  rcases h with ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ <;>
    rw [hy] at h3 h8 <;> omega
