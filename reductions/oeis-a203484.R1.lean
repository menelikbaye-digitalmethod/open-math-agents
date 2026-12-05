import OMAStatements.S_oeis_a203484

/-! Cubic generalized factorials of Shevelev and Moses. The three steps
identify the binary denominator, prove integer divisibility under addition
of indices, and locate the first occurrence of each odd prime away from 3. -/
namespace OMA.R_oeis_a203484_R1
open OMA.S_oeis_a203484

/-- The leading coefficient accounts for the full power of two in the coefficient denominator. -/
def H1 : Prop := ∀ (Q : ℕ → Polynomial ℚ), IsQ 3 Q → ∀ n,
  padicValNat 2 (gfact Q n) = padicValNat 2 (4^n * n.factorial)

/-- The denominator sequence gives integral generalized binomial coefficients. -/
def H2 : Prop := ∀ (Q : ℕ → Polynomial ℚ), IsQ 3 Q → ∀ a b,
  gfact Q a * gfact Q b ∣ gfact Q (a+b)

/-- The first denominator containing p is indexed by the first positive d for which
3d+1 equals p or 2p. The prime 2 has no interior entries in its asserted row. -/
def H3 : Prop := ∀ (Q : ℕ → Polynomial ℚ), IsQ 3 Q → ∀ p d : ℕ,
  p.Prime → 5 ≤ p → (3*d+1=p ∨ 3*d+1=2*p) →
    p ∣ gfact Q d ∧ ∀ k < d, ¬p ∣ gfact Q k

lemma g_ne (Q : ℕ → Polynomial ℚ) (n : ℕ) : gfact Q n ≠ 0 :=
  Finset.lcm_ne_zero_iff.mpr (fun _ _ => Rat.den_nz _)

private lemma interior {Q : ℕ → Polynomial ℚ} (hQ : IsQ 3 Q)
    (h2 : H2) (h3 : H3) {p d m : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hd : 3*d+1=p ∨ 3*d+1=2*p) (hm : 0 < m) (hmd : m < d) :
    ∃ z : ℤ, C Q d m = (p : ℚ)*z := by
  obtain ⟨hpd,hprev⟩ := h3 Q hQ p d hp hp5 hd
  obtain ⟨t,ht⟩ := h2 Q hQ m (d-m)
  rw [Nat.add_sub_of_le hmd.le] at ht
  have hpt : p ∣ t := by
    rw [ht] at hpd
    rcases hp.dvd_mul.mp hpd with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · exact (hprev _ hmd h).elim
      · exact (hprev _ (by omega) h).elim
    · exact h
  obtain ⟨z,hz⟩ := hpt
  refine ⟨z, ?_⟩
  rw [C, ht, hz, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  have hm0 : (gfact Q m : ℚ) ≠ 0 := by exact_mod_cast g_ne Q m
  have hd0 : (gfact Q (d-m) : ℚ) ≠ 0 := by exact_mod_cast g_ne Q (d-m)
  push_cast; field_simp

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a203484.main := by
  intro h1 h2 h3 Q hQ
  refine ⟨?_, ?_, ?_⟩
  · intro p k hp he m hm hmk
    exact interior hQ h2 h3 hp (by omega) (Or.inl (by omega)) hm hmk
  · intro p k hp he m hm hmk
    exact interior hQ h2 h3 hp (by omega) (Or.inr (by omega)) hm hmk
  · intro n m hm
    let D := fun k : ℕ => 4^k * k.factorial
    have hD (k : ℕ) : D k ≠ 0 := by dsimp [D]; positivity
    have hg (k : ℕ) : (gfact Q k : ℚ) ≠ 0 := by exact_mod_cast g_ne Q k
    have he : D n = n.choose m * D m * D (n-m) := by
      have hexp : (4 : ℕ)^n = 4^m * 4^(n-m) := by rw [← pow_add, Nat.add_sub_of_le hm]
      dsimp [D]
      rw [hexp, ← Nat.choose_mul_factorial_mul_factorial hm]; ring
    have hc := (Nat.choose_pos hm).ne'
    have hval := congrArg (padicValNat 2) he
    rw [padicValNat.mul (Nat.mul_ne_zero hc (hD m)) (hD _), padicValNat.mul hc (hD m)] at hval
    rw [C, padicValRat.div (hg n) (mul_ne_zero (hg m) (hg _)), padicValRat.mul (hg m) (hg _)]
    simp only [padicValRat.of_nat, h1 Q hQ]
    change (padicValNat 2 (D n) : ℤ) - ((padicValNat 2 (D m) : ℤ) +
      (padicValNat 2 (D (n-m)) : ℤ)) = (padicValNat 2 (n.choose m) : ℤ)
    omega
end OMA.R_oeis_a203484_R1
