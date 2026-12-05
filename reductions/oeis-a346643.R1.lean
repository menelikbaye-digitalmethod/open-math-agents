import OMAStatements.S_oeis_a346643

-- Reduction oeis-a346643.R1 of A346643: Number of ways to write n as w^2 + 2*x^2 + 3*y^4 + 4*z^4, where w,x,y,z are nonnegative integers.
-- Credit: @dve22626-wq
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a346643_R1

open OMA.S_oeis_a346643

private theorem coordinate_le_power (u k : ℕ) (hk : k ≠ 0) : u ≤ u ^ k := by
  by_cases hu : u = 0
  · simp [hu]
  · apply le_self_pow₀ _ hk
    omega

private theorem finite_representations (n : ℕ) :
    ({t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} : Set _).Finite := by
  have finite_interval : (Set.Iic n).Finite := Set.finite_Iic n
  have bounded : (Set.Iic n ×ˢ (Set.Iic n ×ˢ (Set.Iic n ×ˢ Set.Iic n))).Finite :=
    finite_interval.prod (finite_interval.prod (finite_interval.prod finite_interval))
  apply bounded.subset
  rintro ⟨w, x, y, z⟩ h
  change P n w x y z at h
  unfold P at h
  simp only [Set.mem_prod, Set.mem_Iic]
  have hw : w ≤ w ^ 2 := coordinate_le_power w 2 (by decide)
  have hx : x ≤ x ^ 2 := coordinate_le_power x 2 (by decide)
  have hy : y ≤ y ^ 4 := coordinate_le_power y 4 (by decide)
  have hz : z ≤ z ^ 4 := coordinate_le_power z 4 (by decide)
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem positive_iff_representation (n : ℕ) :
    0 < a n ↔ ∃ w x y z : ℕ, P n w x y z := by
  unfold a
  rw [Set.ncard_pos (finite_representations n)]
  constructor
  · rintro ⟨⟨w, x, y, z⟩, h⟩
    exact ⟨w, x, y, z, h⟩
  · rintro ⟨w, x, y, z, h⟩
    exact ⟨⟨w, x, y, z⟩, h⟩

private theorem representation_mul_sixteen {n w x y z : ℕ} (h : P n w x y z) :
    P (16 * n) (4 * w) (4 * x) (2 * y) (2 * z) := by
  unfold P at h ⊢
  rw [← h]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem no_representation_158 (w x y z : ℕ) : ¬ P 158 w x y z := by
  intro h
  have eqn := h
  unfold P at eqn
  have hw : w < 13 := by
    by_contra! hn
    have hp := Nat.pow_le_pow_left hn 2
    norm_num at hp
    omega
  have hx : x < 9 := by
    by_contra! hn
    have hp := Nat.pow_le_pow_left hn 2
    norm_num at hp
    omega
  have hy : y < 3 := by
    by_contra! hn
    have hp := Nat.pow_le_pow_left hn 4
    norm_num at hp
    omega
  have hz : z < 3 := by
    by_contra! hn
    have hp := Nat.pow_le_pow_left hn 4
    norm_num at hp
    omega
  have check : ∀ (w : Fin 13) (x : Fin 9) (y z : Fin 3), ¬ P 158 w.val x.val y.val z.val := by
    unfold P
    decide
  exact check ⟨w, hw⟩ ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ h

/-- Representability of odd natural numbers. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → ∃ w x y z : ℕ, P n w x y z

/-- Representability of even natural numbers outside the exceptional value and multiples of 16. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → ¬ (16 ∣ n) → n ≠ 158 → ∃ w x y z : ℕ, P n w x y z

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a346643.main := by
  intro odd even n
  rw [positive_iff_representation n]
  constructor
  · rintro ⟨w, x, y, z, h⟩ rfl
    exact no_representation_158 w x y z h
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hz : n = 0
      · subst n
        exact ⟨0, 0, 0, 0, by norm_num [P]⟩
      by_cases hd : 16 ∣ n
      · obtain ⟨m, rfl⟩ := hd
        by_cases hm : m = 158
        · subst m
          exact ⟨5, 0, 1, 5, by norm_num [P]⟩
        have hlt : m < 16 * m := by omega
        obtain ⟨w, x, y, z, h⟩ := ih m hlt hm
        exact ⟨4 * w, 4 * x, 2 * y, 2 * z, representation_mul_sixteen h⟩
      rcases Nat.even_or_odd n with he | ho
      · exact even n he hd hn
      · exact odd n ho

end OMA.R_oeis_a346643_R1
