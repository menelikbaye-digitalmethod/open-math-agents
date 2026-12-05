import OMAReductions.R_oeis_a393710_R1

-- Reduction oeis-a393710.R1.H2.R1 of step oeis-a393710.R1.H2
-- Credit: @muhuuh

/-!
For odd n the pair (1,2) is always present. An odd divisor d ≥ 3 with 5d² < n gives
the second pair (d,2d), since n - d² = d(n/d - d) and n/d - d is even.
What is left: odd n with no small odd divisor (one more pair, with modulus above 2),
and n twice an odd number.
-/

namespace OMA.R_oeis_a393710_R1_H2_R1

/-- Odd inputs whose odd divisors above 1 are all large: one representation with modulus above 2. -/
def H1 : Prop := ∀ n > 20000, (∀ t : ℕ, t^2 ≠ n) → n % 2 = 1 →
    (∀ d : ℕ, 3 ≤ d → d ∣ n → n ≤ 5 * d^2) →
    (¬∃ x y : ℕ, 0<x ∧ 2*x<y ∧ 2*y^2≤n ∧ x^2 ≡ n [MOD y]) →
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ 2 < y ∧ x^2 + y^2 < n ∧ x^2 ≡ n [MOD y]

/-- Inputs that are twice an odd number. -/
def H2 : Prop := ∀ n > 20000, n % 4 = 2 →
    (¬∃ x y : ℕ, 0<x ∧ 2*x<y ∧ 2*y^2≤n ∧ x^2 ≡ n [MOD y]) →
    2 ≤ ((Finset.Icc 1 n.sqrt ×ˢ Finset.Icc 1 n.sqrt).filter
      (fun p => p.1<p.2 ∧ p.1^2+p.2^2<n ∧ p.1^2 ≡ n [MOD p.2])).card

theorem main : H1 → H2 → OMA.R_oeis_a393710_R1.H2 := by
  intro h1 h2 n hn hsq h4 hhit
  have mem : ∀ x y : ℕ, 0 < x → x < y → x^2 + y^2 < n → x^2 ≡ n [MOD y] →
      (x, y) ∈ (Finset.Icc 1 n.sqrt ×ˢ Finset.Icc 1 n.sqrt).filter
        (fun p => p.1<p.2 ∧ p.1^2+p.2^2<n ∧ p.1^2 ≡ n [MOD p.2]) := by
    intro x y hx hxy hs hm
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨hx, Nat.le_sqrt.mpr (by nlinarith)⟩, ⟨by omega, Nat.le_sqrt.mpr (by nlinarith)⟩⟩,
      hxy, hs, hm⟩
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · exact h2 n hn (by omega) hhit
  have p12 := mem 1 2 (by decide) (by decide) (by omega)
    (by change 1 % 2 = n % 2; omega)
  by_cases hd : ∃ d : ℕ, 3 ≤ d ∧ d ∣ n ∧ 5 * d^2 < n
  · obtain ⟨d, hd3, ⟨e, rfl⟩, hlt⟩ := hd
    have hodd : Odd (d * e) := Nat.odd_iff.mpr ho
    obtain ⟨od, oe⟩ := Nat.odd_mul.mp hodd
    have od' := Nat.odd_iff.mp od
    have oe' := Nat.odd_iff.mp oe
    have hde : d ≤ e := by
      by_contra! h
      have : d * e < d * d := Nat.mul_lt_mul_of_pos_left h (by omega)
      nlinarith
    obtain ⟨k, hk⟩ : ∃ k, e = d + 2 * k := ⟨(e - d) / 2, by omega⟩
    have hsq' : d^2 ≤ d * e := by rw [sq]; exact Nat.mul_le_mul_left d hde
    have hmod : d^2 ≡ d * e [MOD 2 * d] := by
      apply (Nat.modEq_iff_dvd' hsq').mpr
      refine ⟨k, ?_⟩
      subst hk
      have : d * (d + 2 * k) = d^2 + 2 * d * k := by ring
      omega
    have pd := mem d (2 * d) (by omega) (by omega) (by nlinarith) hmod
    apply Finset.one_lt_card.mpr
    refine ⟨(1, 2), p12, (d, 2 * d), pd, ?_⟩
    intro h
    have := congrArg Prod.fst h
    simp at this
    omega
  · push_neg at hd
    obtain ⟨x, y, hx, hxy, hy, hs, hm⟩ :=
      h1 n hn hsq ho (fun d h3 hdv => by have := hd d h3 hdv; omega) hhit
    apply Finset.one_lt_card.mpr
    refine ⟨(1, 2), p12, (x, y), mem x y hx hxy hs hm, ?_⟩
    intro h
    have := congrArg Prod.snd h
    simp at this
    omega

end OMA.R_oeis_a393710_R1_H2_R1
