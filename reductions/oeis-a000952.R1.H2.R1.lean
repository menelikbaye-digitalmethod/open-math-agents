import OMAReductions.R_oeis_a000952_R1

/-!
# Reduction R1 of the step oeis-a000952.R1.H2 (conference matrices, k - 1 not prime)

The step asks for a conference matrix of every order `k ≡ 2 (mod 4)` such that `k - 1` is a
sum of two squares but not a prime. This file proves the step for every `k` with `k - 1` a prime
power (Paley's construction over the finite field `GF(p^e)`, done here in full; it uses the
character sum `H1`) and for `k = 2`, and splits off Mathon's family as `H3`.

* `H1` (proved separately): for a finite field `F` of odd characteristic and `d ≠ 0`, the
  quadratic character `χ` satisfies `∑ x, χ x * χ (x + d) = -1`.
* `H2` (the entry's conjecture on a smaller class): the remaining orders, where `k - 1` has at
  least two distinct prime factors and is not of Mathon's form (`k = 46` is Mathon's). The first
  ones are `k = 66, 86, 118, 146`. The entry lists 66 as a term and marks 86, 118 and 146 with
  question marks; a 2026 preprint (arXiv:2610.08893) claims a symmetric conference matrix of
  order 86. So `H2` contains orders that are already known but not formalized (66, and 86 if
  the preprint holds) as well as orders that are still open (118, 146, ...). The entry gives no
  status beyond 146.
* `H3` (published): R. Mathon, Symmetric conference matrices of order `pq^2 + 1`, Canad. J. Math.
  30 (1978) 321-331: if `q ≡ 3 (mod 4)` and `q + 2` are prime powers, there is a (symmetric)
  conference matrix of order `q^2 (q + 2) + 1`.

Paley's matrix, indexed by `Option F`: `0` at `(none, none)`, `1` on the rest of the border, and
`χ (x - y)` at `(some x, some y)`. Its rows are orthogonal with squared norm `|F|` because
`∑ χ = 0`, `χ x ^ 2 = 1` for `x ≠ 0`, and `H1`. No condition `|F| ≡ 1 (mod 4)` is needed for the
defining identity `A Aᵀ = (k - 1) I`.
-/

namespace OMA.R_oeis_a000952_R1_H2_R1

open OMA.S_oeis_a000952

/-- Quadratic character sum over a finite field of odd characteristic. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 →
    ∀ d : F, d ≠ 0 → ∑ x : F, quadraticChar F x * quadraticChar F (x + d) = -1

/-- The orders not covered by Paley (prime powers) or Mathon. -/
def H2 : Prop :=
  ∀ k : ℕ, k % 4 = 2 → (∃ a b : ℕ, k - 1 = a ^ 2 + b ^ 2) →
    (∀ p e : ℕ, p.Prime → k - 1 ≠ p ^ e) →
    (∀ q : ℕ, IsPrimePow q → q % 4 = 3 → IsPrimePow (q + 2) → k - 1 ≠ q ^ 2 * (q + 2)) →
    ∃ A : Matrix (Fin k) (Fin k) ℤ, IsConferenceMatrix k A

/-- Mathon (1978): conference matrices of order `q^2 (q + 2) + 1`. -/
def H3 : Prop :=
  ∀ q : ℕ, IsPrimePow q → q % 4 = 3 → IsPrimePow (q + 2) →
    ∃ A : Matrix (Fin (q ^ 2 * (q + 2) + 1)) (Fin (q ^ 2 * (q + 2) + 1)) ℤ,
      IsConferenceMatrix (q ^ 2 * (q + 2) + 1) A

-- Paley's construction over an arbitrary finite field of odd characteristic.

theorem paley_conference (h1 : H1) (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (k : ℕ) (hk : k = Fintype.card F + 1) :
    ∃ A : Matrix (Fin k) (Fin k) ℤ, IsConferenceMatrix k A := by
  classical
  have hsum0 : ∑ x : F, quadraticChar F x = 0 := quadraticChar_sum_zero hF
  have hsq : ∀ x : F, x ≠ 0 → quadraticChar F x * quadraticChar F x = 1 := fun x hx => by
    rw [← sq]; exact quadraticChar_sq_one hx
  have hval : ∀ x : F,
      quadraticChar F x = -1 ∨ quadraticChar F x = 0 ∨ quadraticChar F x = 1 := by
    intro x
    by_cases hx : x = 0
    · subst hx; right; left; exact quadraticChar_zero
    · rcases quadraticChar_dichotomy hx with h | h
      · right; right; exact h
      · left; exact h
  let M : Matrix (Option F) (Option F) ℤ := fun i j =>
    match i, j with
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some x, some y => quadraticChar F (x - y)
  let e : Fin k ≃ Option F :=
    (finCongr hk).trans ((finSuccEquiv (Fintype.card F)).trans
      (Equiv.optionCongr (Fintype.equivFin F).symm))
  have hrow : ∀ y : F, ∑ x : F, quadraticChar F (y - x) = 0 := by
    intro y
    rw [← hsum0]
    exact Fintype.sum_equiv (Equiv.subLeft y) _ _ (fun _ => rfl)
  have hMM : M * M.transpose =
      (Fintype.card F : ℤ) • (1 : Matrix (Option F) (Option F) ℤ) := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    rcases i with _ | x <;> rcases j with _ | y
    · show (0 : ℤ) * 0 + ∑ x : F, (1 : ℤ) * 1 = _
      simp
    · show (0 : ℤ) * 1 + ∑ x : F, (1 : ℤ) * quadraticChar F (y - x) = _
      rw [Matrix.one_apply_ne (by simp), mul_zero, zero_mul, zero_add]
      simp only [one_mul]
      exact hrow y
    · show (1 : ℤ) * 0 + ∑ z : F, quadraticChar F (x - z) * 1 = _
      rw [Matrix.one_apply_ne (by simp), mul_zero, mul_zero, zero_add]
      simp only [mul_one]
      exact hrow x
    · show (1 : ℤ) * 1 + ∑ z : F, quadraticChar F (x - z) * quadraticChar F (y - z) = _
      by_cases hxy : x = y
      · subst hxy
        rw [Matrix.one_apply_eq, mul_one]
        have hshift : ∑ z : F, quadraticChar F (x - z) * quadraticChar F (x - z) =
            ∑ u : F, quadraticChar F u * quadraticChar F u :=
          Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun _ => rfl)
        rw [hshift, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
        have hones : ∑ u ∈ (Finset.univ : Finset F).erase 0,
            quadraticChar F u * quadraticChar F u =
              (((Finset.univ : Finset F).erase 0).card : ℤ) := by
          rw [Finset.sum_congr rfl fun u hu => hsq u (Finset.mem_erase.mp hu).1]
          simp
        rw [hones, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          quadraticChar_zero, zero_mul, zero_add]
        have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
        push_cast [hpos]
        ring
      · rw [Matrix.one_apply_ne (by simpa using hxy), mul_zero]
        have hd : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
        have hshift : ∑ z : F, quadraticChar F (x - z) * quadraticChar F (y - z) =
            ∑ u : F, quadraticChar F u * quadraticChar F (u + (y - x)) := by
          refine Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun z => ?_)
          simp only [Equiv.subLeft_apply]
          congr 2
          ring
        rw [hshift, h1 F hF (y - x) hd]
        ring
  refine ⟨M.submatrix e e, ?_, ?_⟩
  · intro i j
    simp only [Matrix.submatrix_apply]
    rcases e i with _ | x <;> rcases e j with _ | y
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inr rfl)
    · exact hval (x - y)
  · rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hMM]
    have hk1 : ((k : ℤ) - 1) = (Fintype.card F : ℤ) := by subst hk; push_cast; ring
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, e.apply_eq_iff_eq,
      smul_eq_mul, hk1]

/-- Order `2`: the matrix `[[0, 1], [1, 0]]`. -/
theorem conference_two : ∃ A : Matrix (Fin 2) (Fin 2) ℤ, IsConferenceMatrix 2 A := by
  refine ⟨!![0, 1; 1, 0], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Prime powers: Paley's matrix over `GF(p^e)`. -/
theorem conference_prime_pow (h1 : H1) (k p e : ℕ) (hk : k % 4 = 2) (hp : p.Prime)
    (he : 0 < e) (hpe : k - 1 = p ^ e) :
    ∃ A : Matrix (Fin k) (Fin k) ℤ, IsConferenceMatrix k A := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ k - 1 := by
      rw [hpe]
      exact dvd_pow_self 2 (by omega)
    omega
  let _ : Fintype (GaloisField p e) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p e) = p ^ e := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p e (by omega)
  have hchar : ringChar (GaloisField p e) = p := ringChar.eq (GaloisField p e) p
  exact paley_conference h1 (GaloisField p e) (by rw [hchar]; exact hp2) k (by omega)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000952_R1.H2 := by
  intro h1 h2 h3 k hk _ hs
  by_cases hpp : ∃ p e : ℕ, p.Prime ∧ k - 1 = p ^ e
  · obtain ⟨p, e, hp, hpe⟩ := hpp
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he
      have hk2 : k = 2 := by
        rw [pow_zero] at hpe
        omega
      subst hk2
      exact conference_two
    · exact conference_prime_pow h1 k p e hk hp he hpe
  · have hpp' : ∀ p e : ℕ, p.Prime → k - 1 ≠ p ^ e := fun p e hp h => hpp ⟨p, e, hp, h⟩
    by_cases hm : ∃ q : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ IsPrimePow (q + 2) ∧
        k - 1 = q ^ 2 * (q + 2)
    · obtain ⟨q, hq, hq4, hq2, hkq⟩ := hm
      have hk' : k = q ^ 2 * (q + 2) + 1 := by omega
      subst hk'
      exact h3 q hq hq4 hq2
    · exact h2 k hk hs hpp'
        (fun q hq hq4 hq2 h => hm ⟨q, hq, hq4, hq2, h⟩)

end OMA.R_oeis_a000952_R1_H2_R1
