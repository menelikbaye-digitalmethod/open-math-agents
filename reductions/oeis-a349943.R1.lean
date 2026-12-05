import OMAStatements.S_oeis_a349943

/-!
# Descent for Sun's quartic representation count

Scaling the four coordinates by 2, 2, 4 and 4 gives a bijection between
representations of n and of 16n. The inverse is forced by the residues of
squares and fourth powers modulo 16. Consequently it is enough to analyze
positive indices outside the multiples of 16.
-/

namespace OMA.R_oeis_a349943_R1
open OMA.S_oeis_a349943

def H1 : Prop := ∀ n : ℕ, ¬ 16 ∣ n → 0 < a n

def H2 : Prop := ∀ n : ℕ, ¬ 16 ∣ n → a n = 1 →
  n ∈ ({7, 8, 31, 39, 47, 79, 519} : Finset ℕ)

lemma representation {n u v w z : ℕ} :
    P n u v w z ↔ w ≤ z ∧ 9 * u^4 + v^4 + w^2 + z^2 = 9*n := by
  unfold P
  constructor
  · rintro ⟨hw, hd, he⟩
    have := Nat.div_mul_cancel hd
    exact ⟨hw, by omega⟩
  · rintro ⟨hw, he⟩
    have hv : v^4 + w^2 + z^2 = 9 * (n - u^4) := by omega
    refine ⟨hw, ⟨n - u^4, hv⟩, ?_⟩
    rw [hv]
    omega

lemma fourth_residue (x : ℕ) : x^4 % 16 = x % 2 := by
  have ht : ∀ i : Fin 16, i.val ^ 4 % 16 = i.val % 2 := by decide
  have h := ht ⟨x % 16, Nat.mod_lt _ (by decide)⟩
  change (x % 16)^4 % 16 = x % 16 % 2 at h
  have e : (x % 16)^4 % 16 = x^4 % 16 := (Nat.mod_modEq x 16).pow 4
  omega

lemma square_residue (x : ℕ) :
    (x^2 % 16 = 0 ∧ 4 ∣ x) ∨ x^2 % 16 = 1 ∨ x^2 % 16 = 4 ∨ x^2 % 16 = 9 := by
  have ht : ∀ i : Fin 16, (i.val^2 % 16 = 0 ∧ 4 ∣ i.val) ∨
    i.val^2 % 16 = 1 ∨ i.val^2 % 16 = 4 ∨ i.val^2 % 16 = 9 := by decide
  have e : (x % 16)^2 % 16 = x^2 % 16 := (Nat.mod_modEq x 16).pow 2
  have h := ht ⟨x % 16, Nat.mod_lt _ (by decide)⟩
  change ((x % 16)^2 % 16 = 0 ∧ 4 ∣ x % 16) ∨ _ at h
  simp only at h
  omega

lemma scale_iff (n u v w z : ℕ) :
    P (16*n) (2*u) (2*v) (4*w) (4*z) ↔ P n u v w z := by
  rw [representation, representation]
  constructor <;> rintro ⟨hw, he⟩ <;> exact ⟨by omega, by linarith only [he]⟩

lemma scaled_count (n : ℕ) : a n = a (16*n) := by
  unfold a
  apply Set.ncard_congr (fun t _ => (2*t.1, 2*t.2.1, 4*t.2.2.1, 4*t.2.2.2))
  · rintro ⟨u,v,w,z⟩ h
    exact (scale_iff ..).2 h
  · rintro ⟨u,v,w,z⟩ ⟨i,j,k,l⟩ _ _ eq
    simpa only [Prod.mk.injEq, Nat.mul_right_inj (by decide : (2 : ℕ) ≠ 0),
      Nat.mul_right_inj (by decide : (4 : ℕ) ≠ 0)] using eq
  · rintro ⟨u,v,w,z⟩ ht
    change P (16*n) u v w z at ht
    have he := (representation.mp ht).2
    have hu := fourth_residue u
    have hv := fourth_residue v
    have factors : 2 ∣ u ∧ 2 ∣ v ∧ 4 ∣ w ∧ 4 ∣ z := by
      have eu : u % 2 = 0 ∨ u % 2 = 1 := by omega
      have ev : v % 2 = 0 ∨ v % 2 = 1 := by omega
      rcases eu with eu | eu <;> rcases ev with ev | ev <;>
        rcases square_residue w with h | h | h | h <;>
        rcases square_residue z with g | g | g | g <;> omega
    obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩,⟨l,rfl⟩⟩ := factors
    exact ⟨⟨i,j,k,l⟩, (scale_iff ..).1 ht, rfl⟩

lemma count_zero : a 0 = 1 := by
  apply Set.ncard_eq_one.mpr
  refine ⟨(0,0,0,0), ?_⟩
  ext ⟨u,v,w,z⟩
  change P 0 u v w z ↔ _
  simp [representation, Prod.mk.injEq, and_assoc, and_comm]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a349943.main := by
  intro h₁ h₂ n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨by rw [count_zero]; decide, fun _ => Or.inl rfl⟩
    by_cases hd : 16 ∣ n
    · obtain ⟨q, rfl⟩ := hd
      obtain ⟨hp, hu⟩ := ih q (by omega)
      rw [← scaled_count]
      refine ⟨hp, fun h => ?_⟩
      rcases hu h with hz | ⟨k,m,hm,he⟩
      · omega
      · exact Or.inr ⟨k+1,m,hm,by rw [he, pow_succ]; ring⟩
    · exact ⟨h₁ n hd, fun h => Or.inr ⟨0,n,h₂ n hd h,by simp⟩⟩

end OMA.R_oeis_a349943_R1
