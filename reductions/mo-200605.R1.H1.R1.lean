import OMAReductions.R_mo_200605_R1

/-!
# Primitive pairs and fifth-power classes

After dividing each pair of coordinates by its own gcd, scaling the two pairs
back up changes their valuations by multiples of five. The remaining question
therefore involves two coprime pairs and prime valuations modulo five.
-/
namespace OMA.R_mo_200605_R1_H1_R1

private theorem primitive_pair (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ A B s : ℕ, 0 < A ∧ 0 < B ∧ 0 < s ∧ A.Coprime B ∧ a = s * A ∧ b = s * B := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have da := Nat.gcd_dvd_left a b
  have db := Nat.gcd_dvd_right a b
  exact ⟨_, _, _, Nat.div_pos (Nat.le_of_dvd ha da) hg, Nat.div_pos (Nat.le_of_dvd hb db) hg,
    hg, Nat.coprime_div_gcd_div_gcd hg, (Nat.mul_div_cancel' da).symm, (Nat.mul_div_cancel' db).symm⟩

private theorem scale_pairs (u s t a b c d : ℕ) :
    u * ((t * c) ^ 5 + (t * d) ^ 5) = 1 * ((s * a) ^ 5 + (s * b) ^ 5) ↔
      s ^ 5 * (a ^ 5 + b ^ 5) = t ^ 5 * (u * (c ^ 5 + d ^ 5)) := by
  simp only [mul_pow, one_mul, ← Nat.mul_add]
  rw [Nat.mul_left_comm u (t ^ 5)]
  exact eq_comm

/-- A ratio of two positive integers is a rational fifth power precisely when
all its prime valuations vanish modulo five. -/
def H1 : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y →
    ((∀ p : ℕ, p.Prime → x.factorization p ≡ y.factorization p [MOD 5]) ↔
      ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ s ^ 5 * x = t ^ 5 * y)

/-- The remaining search only involves primitive shapes. -/
def H2 : Prop :=
  ∀ u : ℕ, 0 < u → (∀ k : ℕ, 2 ≤ k → ¬ k ^ 5 ∣ u) →
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a.Coprime b ∧ c.Coprime d ∧
      ∀ p : ℕ, p.Prime → (a ^ 5 + b ^ 5).factorization p ≡
        u.factorization p + (c ^ 5 + d ^ 5).factorization p [MOD 5]

theorem main : H1 → H2 → OMA.R_mo_200605_R1.H1 := by
  intro lift shapes u hu free
  obtain ⟨a, b, c, d, ha, hb, hc, hd, _, _, vals⟩ := shapes u hu free
  have hden : 0 < c ^ 5 + d ^ 5 := by positivity
  obtain ⟨s, t, hs, ht, eq⟩ := (lift (a ^ 5 + b ^ 5) (u * (c ^ 5 + d ^ 5))
    (by positivity) (by positivity)).mp (fun p hp => by
      simpa only [Nat.factorization_mul hu.ne' hden.ne', Finsupp.add_apply] using vals p hp)
  refine ⟨s * a, s * b, t * c, t * d, Nat.mul_pos hs ha, Nat.mul_pos hs hb,
    Nat.mul_pos ht hc, Nat.mul_pos ht hd, ?_⟩
  exact (scale_pairs u s t a b c d).mpr eq

/-- Normalizing each pair separately also gives the necessary direction. -/
theorem primitive_shapes_of_witnesses (lift : H1) (witnesses : OMA.R_mo_200605_R1.H1) : H2 := by
  intro u hu free
  obtain ⟨a, b, c, d, ha, hb, hc, hd, raw⟩ := witnesses u hu free
  obtain ⟨A, B, s, hA, hB, hs, ab, rfl, rfl⟩ := primitive_pair a b ha hb
  obtain ⟨C, D, t, hC, hD, ht, cd, rfl, rfl⟩ := primitive_pair c d hc hd
  have den : 0 < C ^ 5 + D ^ 5 := by positivity
  have scale := (scale_pairs u s t A B C D).mp raw
  obtain vals := (lift (A ^ 5 + B ^ 5) (u * (C ^ 5 + D ^ 5)) (by positivity) (by positivity)).mpr
    ⟨s, t, hs, ht, scale⟩
  refine ⟨A, B, C, D, hA, hB, hC, hD, ab, cd, fun p hp => ?_⟩
  simpa only [Nat.factorization_mul hu.ne' den.ne', Finsupp.add_apply] using vals p hp

end OMA.R_mo_200605_R1_H1_R1
