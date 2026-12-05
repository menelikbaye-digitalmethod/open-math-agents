import OMAReductions.R_oeis_a056828_R1

/-!
For all six exceptional multipliers, write m = d²e³ + s² + 3t² with both s and t
units modulo 3. If p = a² + 3b² with a and b units modulo 3, multiply
s + t√(-3) by (a ± b√(-3))². One sign makes the imaginary coordinate divisible
by 3, turning its contribution into 27 times a square.
-/

-- Credit: @eltociear
namespace OMA.R_oeis_a056828_R1_H2_R1

open OMA.S_oeis_a056828

private lemma term (u v : ℕ) : u^2*v^3 = 0 ∨ IsPowerful (u^2*v^3) := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  refine Or.inr ⟨Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero hu) _) (pow_pos (Nat.pos_of_ne_zero hv) _), ?_⟩
  intro q hq h
  rcases hq.dvd_mul.mp h with h | h
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow h) 2) _
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow h) 2).trans
      (pow_dvd_pow v (by decide : 2 ≤ 3))) _

private lemma seed {m : ℕ} (hm : m ∈ ({7, 15, 23, 87, 111, 119} : Finset ℕ)) :
    ∃ d e : ℕ, ∃ s t : ℤ, (m : ℤ) = (d : ℤ)^2 * (e : ℤ)^3 + s^2 + 3*t^2 ∧
      ¬ (3 : ℤ) ∣ s ∧ ¬ (3 : ℤ) ∣ t := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 1, 2, 1, by decide⟩
  · exact ⟨1, 2, 2, 1, by decide⟩
  · exact ⟨4, 1, 2, 1, by decide⟩
  · exact ⟨1, 2, 2, 5, by decide⟩
  · exact ⟨1, 2, 10, 1, by decide⟩
  · exact ⟨4, 1, 10, 1, by decide⟩

private lemma orient (a b s t : ℤ) (ha : ¬ (3 : ℤ) ∣ a) (hb : ¬ (3 : ℤ) ∣ b)
    (hs : ¬ (3 : ℤ) ∣ s) (ht : ¬ (3 : ℤ) ∣ t) :
    ∃ v : ℤ, v^2 = b^2 ∧ (3 : ℤ) ∣ t*(a^2-3*v^2)+2*s*a*v := by
  have tab : ∀ A B S T : ZMod 3, A ≠ 0 → B ≠ 0 → S ≠ 0 → T ≠ 0 →
      T*A^2+2*S*A*B = 0 ∨ T*A^2-2*S*A*B = 0 := by decide
  have nz (x : ℤ) (h : ¬ (3 : ℤ) ∣ x) : (x : ZMod 3) ≠ 0 := by
    exact fun hx => h ((ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp hx)
  have zero : (3 : ZMod 3) = 0 := by decide
  rcases tab _ _ _ _ (nz a ha) (nz b hb) (nz s hs) (nz t ht) with h | h
  · refine ⟨b, rfl, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp ?_⟩
    push_cast
    simpa [zero] using h
  · refine ⟨-b, by ring, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp ?_⟩
    push_cast
    simpa [zero, sub_eq_add_neg] using h

private lemma norm_family {m p : ℕ} (hm : m ∈ ({7, 15, 23, 87, 111, 119} : Finset ℕ))
    {a b : ℤ} (hp : (p : ℤ) = a^2+3*b^2) (ha : ¬ (3 : ℤ) ∣ a) (hb : ¬ (3 : ℤ) ∣ b) :
    ∃ x y z : ℕ, (x = 0 ∨ IsPowerful x) ∧ (y = 0 ∨ IsPowerful y) ∧
    (z = 0 ∨ IsPowerful z) ∧ x + y + z = p^2*m := by
  obtain ⟨d,e,s,t,hseed,hs,ht⟩ := seed hm
  obtain ⟨v,hv,k,hk⟩ := orient a b s t ha hb hs ht
  let X := s*(a^2-3*v^2)-6*t*a*v
  refine ⟨(p*d)^2*e^3, X.natAbs^2, k.natAbs^2*3^3, term _ _, ?_, term _ _, ?_⟩
  · simpa using term X.natAbs 1
  · apply Int.ofNat_inj.mp
    push_cast
    simp only [sq_abs]
    have identity : X^2 + 3*(t*(a^2-3*v^2)+2*s*a*v)^2 = (a^2+3*v^2)^2*(s^2+3*t^2) := by
      dsimp [X]; ring
    rw [hk, hv, ← hp] at identity
    rw [hseed]
    linear_combination identity

/-- The inert primes. -/
def H1 : Prop := ∀ m ∈ ({7, 15, 23, 87, 111, 119} : Finset ℕ),
  ∀ p : ℕ, p.Prime → 31 < p → p % 3 = 2 → ∃ x y z : ℕ, (x = 0 ∨ IsPowerful x) ∧ (y = 0 ∨ IsPowerful y) ∧
    (z = 0 ∨ IsPowerful z) ∧ x + y + z = p ^ 2 * m

/-- The remaining split primes, after excluding the primitive norm family. -/
def H2 : Prop := ∀ m ∈ ({7, 15, 23, 87, 111, 119} : Finset ℕ),
  ∀ p : ℕ, p.Prime → 31 < p → p % 3 = 1 →
    (¬ ∃ a b : ℤ, (p : ℤ) = a ^ 2 + 3 * b ^ 2 ∧ ¬ (3 : ℤ) ∣ a ∧ ¬ (3 : ℤ) ∣ b) →
    ∃ x y z : ℕ, (x = 0 ∨ IsPowerful x) ∧ (y = 0 ∨ IsPowerful y) ∧
    (z = 0 ∨ IsPowerful z) ∧ x + y + z = p ^ 2 * m

theorem main : H1 → H2 → OMA.R_oeis_a056828_R1.H2 := by
  intro h₁ h₂ m hm p hp hlarge
  by_cases h : ∃ a b : ℤ, (p : ℤ) = a ^ 2 + 3 * b ^ 2 ∧ ¬ (3 : ℤ) ∣ a ∧ ¬ (3 : ℤ) ∣ b
  · obtain ⟨a,b,he,ha,hb⟩ := h
    exact norm_family hm he ha hb
  by_cases hmod : p % 3 = 2
  · exact h₁ m hm p hp hlarge hmod
  have hn : ¬ 3 ∣ p := fun hd => by
    have := (Nat.dvd_prime hp).mp hd
    omega
  exact h₂ m hm p hp hlarge (by omega) h

end OMA.R_oeis_a056828_R1_H2_R1
