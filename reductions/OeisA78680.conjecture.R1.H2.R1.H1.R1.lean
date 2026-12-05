import OMAReductions.R_OeisA78680_conjecture_R1_H2_R1

-- Reduction OeisA78680.conjecture.R1.H2.R1.H1.R1 of step OeisA78680.conjecture.R1.H2.R1.H1
-- Credit: @Alewawa

/-! Restrict the four prime searches to the exponent progressions left by a finite sieve. -/

namespace OMA.R_OeisA78680_conjecture_R1_H2_R1_H1_R1

def H1 : Prop := ∃ t : ℕ, (21181 * 2 ^ (20 + 24 * t) + 1).Prime

def H2 : Prop := ∃ t : ℕ, (22699 * 2 ^ (46 + 72 * t) + 1).Prime

def H3 : Prop := ∃ t : ℕ, (24737 * 2 ^ (7 + 24 * t) + 1).Prime

def H4 : Prop := ∃ t : ℕ, (55459 * 2 ^ (10 + 12 * t) + 1).Prime

/-- The finite sieve certifies an exact restriction of the exponent search. -/
private theorem progression_iff {d m r : ℕ} (hm : 0 < m)
    (hbase : 65536 ≤ d * 2 ^ r)
    (hcover : ∀ i : Fin m, i.val ≠ r →
      ([3, 5, 7, 13, 17, 19, 73] : List ℕ).any (fun p =>
        decide (1 < p ∧ p < 65537 ∧ (2 ^ m : ℕ) % p = 1 ∧
          (d * 2 ^ i.val + 1) % p = 0)) = true) :
    (∃ e : ℕ, 65536 ≤ d * 2 ^ e ∧ (d * 2 ^ e + 1).Prime) ↔
      ∃ t : ℕ, (d * 2 ^ (r + m * t) + 1).Prime := by
  constructor
  · rintro ⟨e, hbound, hprime⟩
    have hresidue : e % m = r := by
      by_contra hne
      obtain ⟨p, _, hp⟩ := List.any_eq_true.mp (hcover ⟨e % m, Nat.mod_lt e hm⟩ hne)
      obtain ⟨hp1, hp2, hperiod, hzero⟩ := of_decide_eq_true hp
      have hmod : (2 ^ m : ℕ) ≡ 1 [MOD p] := by
        change (2 ^ m : ℕ) % p = 1 % p
        rwa [Nat.mod_eq_of_lt hp1]
      have hpow : (2 ^ e : ℕ) ≡ 2 ^ (e % m) [MOD p] := calc
        2 ^ e = 2 ^ (e % m) * (2 ^ m) ^ (e / m) := by
          conv_lhs => rw [← Nat.mod_add_div e m]
          rw [pow_add, pow_mul]
        _ ≡ 2 ^ (e % m) * 1 ^ (e / m) [MOD p] :=
          (Nat.ModEq.refl _).mul (hmod.pow _)
        _ = 2 ^ (e % m) := by simp
      have hterm := ((Nat.ModEq.refl d).mul hpow).add (Nat.ModEq.refl 1)
      change (d * 2 ^ e + 1) % p = (d * 2 ^ (e % m) + 1) % p at hterm
      have hdiv := Nat.dvd_of_mod_eq_zero (hterm.trans hzero)
      rcases (Nat.dvd_prime hprime).mp hdiv with heq | heq <;> omega
    refine ⟨e / m, ?_⟩
    rw [← hresidue, Nat.mod_add_div]
    exact hprime
  · rintro ⟨t, hprime⟩
    have hpow : (2 : ℕ) ^ r ≤ 2 ^ (r + m * t) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_add_right r _)
    exact ⟨r + m * t, hbase.trans (Nat.mul_le_mul_left d hpow), hprime⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA78680_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  change ∀ d ∈ [21181, 22699, 24737, 55459],
    ∃ e : ℕ, 65536 ≤ d * 2 ^ e ∧ (d * 2 ^ e + 1).Prime
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact (progression_iff (d := 21181) (m := 24) (r := 20)
      (by decide) (by decide) (by decide +kernel)).mpr h1
  · exact (progression_iff (d := 22699) (m := 72) (r := 46)
      (by decide) (by decide) (by decide +kernel)).mpr h2
  · exact (progression_iff (d := 24737) (m := 24) (r := 7)
      (by decide) (by decide) (by decide +kernel)).mpr h3
  · exact (progression_iff (d := 55459) (m := 12) (r := 10)
      (by decide) (by decide) (by decide +kernel)).mpr h4

end OMA.R_OeisA78680_conjecture_R1_H2_R1_H1_R1
