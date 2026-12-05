import OMAStatements.S_oeis_a110128

/-!
A finite interpolation reduction of Manuel Kauers's order-24 conjecture.
At order at most 33 and coefficient degree at most ten, 374 equations on
Rintaro Matsuo's independently counted values have rank 373 out of 374.
Thus any nonzero relation at this order and degree must be the same one up
to a scalar. H2 concerns this finite interpolation and polynomial linear
algebra on arbitrary windows. H3 concerns the first 33 positive indices.
Credit: @Mapika
-/
namespace OMA.R_oeis_a110128_R1

open OMA.S_oeis_a110128

/-- Existence of any nonzero relation in this finite-dimensional polynomial space. -/
def H1 : Prop :=
  ∃ q : Fin 34 → Fin 11 → ℚ, (∃ j d, q j d ≠ 0) ∧
    ∀ n : ℕ, 1 ≤ n →
      (∑ j : Fin 34, (∑ d : Fin 11, q j d * (n : ℚ) ^ (d : ℕ)) * (a (n + j) : ℚ)) = 0

/-- A relation fitting 374 windows propagates the original polynomial equations
on arbitrary integer data. Only the finite fitting conditions refer to permutations. -/
def H2 : Prop :=
  ∀ q : Fin 34 → Fin 11 → ℚ, (∃ j d, q j d ≠ 0) →
    (∀ n : ℕ, 1 ≤ n → n ≤ 374 →
      (∑ j : Fin 34, (∑ d : Fin 11, q j d * (n : ℚ) ^ (d : ℕ)) * (a (n + j) : ℚ)) = 0) →
    ∀ (n : ℕ) (x : ℕ → ℤ), 1 ≤ n →
      (∀ i : ℕ, i < 9 →
        (∑ j ∈ Finset.range 25, coefficient j (n + i) * x (n + i + j)) = 0) →
      (∑ j : Fin 34, (∑ d : Fin 11, q j d * (n : ℚ) ^ (d : ℕ)) * (x (n + j) : ℚ)) = 0 →
      (∑ j ∈ Finset.range 25, coefficient j (n + 9) * x (n + 9 + j)) = 0

def H3 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 9 →
  (∑ j ∈ Finset.range 25, coefficient j n * (a (n + j) : ℤ)) = 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a110128.main := by
  rintro ⟨q, hq, low⟩ certify initial n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases small : n ≤ 9
    · exact initial n hn small
    · let b := n - 9
      have hb : 1 ≤ b := by dsimp [b]; omega
      have heq : b + 9 = n := by dsimp [b]; omega
      have h := certify q hq (fun k hk _ => low k hk) b (fun t => (a t : ℤ)) hb
        (fun i hi => ih (b + i) (by dsimp [b]; omega) (by omega))
        (by simpa using low b hb)
      simpa only [heq] using h

end OMA.R_oeis_a110128_R1
