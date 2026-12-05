import OMAStatements.S_opg_complexity_of_square_root_sum

-- Reduction opg-complexity-of-square-root-sum.R1 of Complexity of square-root sum
-- Credit: @RSMT98
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is a sufficient polynomial separation conjecture, not a necessary consequence of P.
-- H2 asks for one explicit finite integer-arithmetic program, not a radical-comparison oracle.

namespace OMA.R_opg_complexity_of_square_root_sum_R1

open OMA.S_opg_complexity_of_square_root_sum

lemma dyadic_root_sandwich (a q : ℕ) :
    (Nat.sqrt (a * 2 ^ (2 * q)) : ℝ) ≤
        (2 : ℝ) ^ q * Real.sqrt (a : ℝ) ∧
      (2 : ℝ) ^ q * Real.sqrt (a : ℝ) ≤
        (Nat.sqrt (a * 2 ^ (2 * q)) : ℝ) + 1 := by
  have hlower : (Nat.sqrt (a * 2 ^ (2 * q)) : ℝ) ^ 2 ≤
      ((a * 2 ^ (2 * q) : ℕ) : ℝ) := by
    exact_mod_cast Nat.sqrt_le' (a * 2 ^ (2 * q))
  have hupper : ((a * 2 ^ (2 * q) : ℕ) : ℝ) <
      ((Nat.sqrt (a * 2 ^ (2 * q)) : ℝ) + 1) ^ 2 := by
    exact_mod_cast Nat.lt_succ_sqrt' (a * 2 ^ (2 * q))
  have hpow : (2 : ℝ) ^ (2 * q) = ((2 : ℝ) ^ q) ^ 2 := by
    rw [Nat.mul_comm 2 q, pow_mul]
  have hsquare : ((2 : ℝ) ^ q * Real.sqrt (a : ℝ)) ^ 2 =
      ((a * 2 ^ (2 * q) : ℕ) : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg a)]
    push_cast
    rw [hpow]
    ring
  have hnonneg : 0 ≤ (2 : ℝ) ^ q * Real.sqrt (a : ℝ) :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hfloor : 0 ≤ (Nat.sqrt (a * 2 ^ (2 * q)) : ℝ) := Nat.cast_nonneg _
  constructor <;> nlinarith

lemma dyadic_sum_sandwich (A : List ℕ) (q : ℕ) :
    ((A.map (fun a => Nat.sqrt (a * 2 ^ (2 * q)))).sum : ℝ) ≤
        (2 : ℝ) ^ q * (A.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum ∧
      (2 : ℝ) ^ q * (A.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum ≤
        ((A.map (fun a => Nat.sqrt (a * 2 ^ (2 * q)))).sum : ℝ) + A.length := by
  induction A with
  | nil => simp
  | cons a A ih =>
      have ha := dyadic_root_sandwich a q
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one]
      constructor <;> nlinarith [ih.1, ih.2, ha.1, ha.2]

lemma dyadic_comparison_correct
    (A : List ℕ) (K E : ℕ)
    (hsep : (A.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum ≠ (K : ℝ) →
      1 ≤ |(K : ℝ) - (A.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum| * (2 : ℝ) ^ E) :
    let q := E + Nat.size A.length
    let T := (A.map (fun a => Nat.sqrt (a * 2 ^ (2 * q)))).sum
    T ≤ K * 2 ^ q ↔ (A.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum ≤ (K : ℝ) := by
  let q := E + Nat.size A.length
  let T := (A.map (fun a => Nat.sqrt (a * 2 ^ (2 * q)))).sum
  let S := (A.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum
  change T ≤ K * 2 ^ q ↔ S ≤ (K : ℝ)
  have henclosure := dyadic_sum_sandwich A q
  change (T : ℝ) ≤ (2 : ℝ) ^ q * S ∧
    (2 : ℝ) ^ q * S ≤ (T : ℝ) + A.length at henclosure
  have hscale : 0 < (2 : ℝ) ^ q := by positivity
  constructor
  · intro hT
    by_contra hnot
    have hgt : (K : ℝ) < S := lt_of_not_ge hnot
    have hgap : 1 ≤ (S - (K : ℝ)) * (2 : ℝ) ^ E := by
      have h := hsep (ne_of_gt hgt)
      change 1 ≤ |(K : ℝ) - S| * (2 : ℝ) ^ E at h
      simpa only [abs_of_neg (sub_neg.mpr hgt), neg_sub] using h
    have hcount : (A.length : ℝ) < (2 : ℝ) ^ Nat.size A.length := by
      exact_mod_cast Nat.lt_size_self A.length
    have hgap_scaled : (A.length : ℝ) < (S - (K : ℝ)) * (2 : ℝ) ^ q := by
      calc
        (A.length : ℝ) < (2 : ℝ) ^ Nat.size A.length := hcount
        _ ≤ ((S - (K : ℝ)) * (2 : ℝ) ^ E) *
            (2 : ℝ) ^ Nat.size A.length := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hgap
              (show 0 ≤ (2 : ℝ) ^ Nat.size A.length by positivity)
        _ = (S - (K : ℝ)) * (2 : ℝ) ^ q := by
          dsimp [q]
          rw [pow_add]
          ring
    have hTR : (T : ℝ) ≤ (K : ℝ) * (2 : ℝ) ^ q := by
      exact_mod_cast hT
    nlinarith [henclosure.2]
  · intro hS
    have hTR : (T : ℝ) ≤ (K : ℝ) * (2 : ℝ) ^ q := by
      calc
        (T : ℝ) ≤ (2 : ℝ) ^ q * S := henclosure.1
        _ ≤ (2 : ℝ) ^ q * (K : ℝ) :=
          mul_le_mul_of_nonneg_left hS hscale.le
        _ = (K : ℝ) * (2 : ℝ) ^ q := mul_comm _ _
    exact_mod_cast hTR

/-- A fixed polynomial controls every nonzero gap in total binary input length. -/
def H1 : Prop :=
  ∃ p : Polynomial ℕ, ∀ input : ℕ × List ℕ,
    (input.2.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum ≠ (input.1 : ℝ) →
      1 ≤ |(input.1 : ℝ) - (input.2.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum| *
        (2 : ℝ) ^ (p.eval (encodeInstance input).length)

/-- Polynomial-time implementation of the explicit finite-precision comparator. -/
def H2 : Prop :=
  ∀ p : Polynomial ℕ,
    Nonempty
      (Turing.TM2ComputableInPolyTime encodeInstance (fun b : Bool => [b])
        (fun input =>
          let q := p.eval (encodeInstance input).length + Nat.size input.2.length
          decide ((input.2.map (fun a : ℕ => Nat.sqrt (a * 2 ^ (2 * q)))).sum ≤
            input.1 * 2 ^ q)))

theorem main : H1 → H2 → type_of% @OMA.S_opg_complexity_of_square_root_sum.main := by
  rintro ⟨p, hp⟩ hcompute
  let answer : ℕ × List ℕ → Bool := fun input =>
    let q := p.eval (encodeInstance input).length + Nat.size input.2.length
    decide ((input.2.map (fun a : ℕ => Nat.sqrt (a * 2 ^ (2 * q)))).sum ≤
      input.1 * 2 ^ q)
  refine ⟨answer, ?_, hcompute p⟩
  intro input
  have h := dyadic_comparison_correct input.2 input.1
    (p.eval (encodeInstance input).length) (hp input)
  simpa [answer, BelowThreshold, ← List.map_eq_flatMap, List.map_map,
    Function.comp_def] using h

end OMA.R_opg_complexity_of_square_root_sum_R1
