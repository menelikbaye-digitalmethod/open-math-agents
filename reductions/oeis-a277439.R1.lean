import OMAStatements.S_oeis_a277439

/-!
# A277439: split the converse at the square-root prime-factor threshold

Source: https://oeis.org/A277439. Conjecture by Mats Granvik.
The parent statement was formalized by Sudharsan Rajendiran.

For n > 2 every nonprime neighbor is composite. A composite neighbor
with a prime factor p satisfying n+1 ≤ p² gives the first case. The
second case asks for a witness when all prime factors of the composite
neighbors lie below that threshold. The reverse implication follows
directly from the canonical rational products.
-/

namespace OMA.R_oeis_a277439_R1

open OMA.S_oeis_a277439

private theorem c_one : c 1 = 1 := by
  rw [c]
  norm_num

private theorem prime_product (n m : ℕ) (hm : m.Prime) :
    (∏ i ∈ Finset.Icc 1 (n - 1),
      if h : m / (i + 1) < n then (if (i + 1) ∣ m then c (m / (i + 1)) else 1)
      else 1) = 1 := by
  apply Finset.prod_eq_one
  intro i hi
  by_cases h : m / (i + 1) < n
  · rw [dif_pos h]
    by_cases hd : (i + 1) ∣ m
    · rw [if_pos hd]
      obtain ⟨hi₀, _⟩ := Finset.mem_Icc.mp hi
      have heq : i + 1 = m := ((Nat.dvd_prime hm).mp hd).resolve_left (by omega)
      rw [heq, Nat.div_self hm.pos, c_one]
    · simp [hd]
  · simp [h]

private theorem twin_implies_equal (n : ℕ) (h : (n - 1).Prime ∧ (n + 1).Prime) :
    c n = (n : ℚ) := by
  rw [c, prime_product n _ h.2, prime_product n _ h.1]
  simp

/-- A prime factor at or above the square-root threshold excludes equality. -/
def H1 : Prop :=
  ∀ n m p : ℕ, 2 < n → (m = n - 1 ∨ m = n + 1) → ¬ m.Prime →
    p.Prime → p ∣ m → n + 1 ≤ p ^ 2 → c n ≠ (n : ℚ)

/-- The remaining case has a composite neighbor, but all its prime factors
    and those of any other composite neighbor are below the threshold. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → (¬ (n - 1).Prime ∨ ¬ (n + 1).Prime) →
    (∀ m p : ℕ, (m = n - 1 ∨ m = n + 1) → ¬ m.Prime →
      p.Prime → p ∣ m → p ^ 2 < n + 1) →
    c n ≠ (n : ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a277439.main := by
  intro large small n hn
  constructor
  · intro heq
    classical
    by_contra h
    have hcomposite : ¬ (n - 1).Prime ∨ ¬ (n + 1).Prime := by
      by_cases hleft : (n - 1).Prime
      · exact Or.inr (fun hright => h ⟨hleft, hright⟩)
      · exact Or.inl hleft
    by_cases hw : ∃ m p : ℕ, (m = n - 1 ∨ m = n + 1) ∧
        ¬ m.Prime ∧ p.Prime ∧ p ∣ m ∧ n + 1 ≤ p ^ 2
    · obtain ⟨m, p, hm, hnp, hp, hd, hlarge⟩ := hw
      exact large n m p hn hm hnp hp hd hlarge heq
    · apply small n hn hcomposite _ heq
      intro m p hm hnp hp hd
      exact lt_of_not_ge (fun hlarge => hw ⟨m, p, hm, hnp, hp, hd, hlarge⟩)
  · exact twin_implies_equal n

end OMA.R_oeis_a277439_R1
