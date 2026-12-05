import OMAStatements.S_oeis_a322300

namespace OMA.S_oeis_a322300

/-- An obstruction would force a root at each of 0, 1 and −1.
In odd characteristic a nonconstant affine form has at most one root;
the Bézout identity rules out an identically zero form. In characteristic
two, the even slope makes the first form a nonzero constant. -/
private theorem admissible_pair {A B : ℕ} {c d : ℤ} (hEven : 2 ∣ B)
    (hBezout : (B : ℤ) * d = (A : ℤ) * c + 1) (p : ℕ) (hp : p.Prime) :
    ∃ t : ℤ, (¬ (p : ℤ) ∣ (B : ℤ) * t + c) ∧ (¬ (p : ℤ) ∣ (A : ℤ) * t + d) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have det := congrArg (fun z : ℤ => (z : ZMod p)) hBezout
  obtain ⟨u,rfl⟩ := hEven
  push_cast at det
  by_contra! obstructed
  simp_rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at obstructed
  push_cast at obstructed
  have zero := obstructed 0
  have plus := obstructed 1
  have minus := obstructed (-1)
  push_cast at zero plus minus
  simp only [mul_zero, zero_add, mul_one, mul_neg] at zero plus minus
  rcases or_iff_not_imp_left.mpr zero with h0 | h0 <;>
    rcases or_iff_not_imp_left.mpr plus with h1 | h1 <;>
    rcases or_iff_not_imp_left.mpr minus with hm | hm <;> grind

private theorem has_candidate (hDickson : Dickson) (n : ℕ) : ∃ k, qualifies n k := by
  cases n with
  | zero =>
    exact ⟨1, by simp [qualifies, ArithmeticFunction.cardFactors_apply_prime Nat.prime_two]⟩
  | succ m =>
    let A : ℕ := 3 ^ m
    let B : ℕ := 2 ^ (m + 1)
    have hA : 0 < A := by dsimp [A]; positivity
    have hB : 0 < B := by dsimp [B]; positivity
    have hEven : 2 ∣ B := by
      change 2 ∣ 2 ^ (m + 1)
      exact ⟨2 ^ m, by rw [pow_succ, mul_comm]⟩
    have hCoprime : A.Coprime B := (show Nat.Coprime 3 2 by decide).pow m (m + 1)
    let c : ℤ := -A.gcdA B
    let d : ℤ := A.gcdB B
    have hBezout : (B : ℤ) * d = (A : ℤ) * c + 1 := by
      have h := Nat.gcd_eq_gcd_ab A B
      rw [hCoprime.gcd_eq_one, Nat.cast_one] at h
      dsimp [c, d]
      linear_combination -h
    let slope : Fin 2 → ℤ := ![(B : ℤ), (A : ℤ)]
    let intercept : Fin 2 → ℤ := ![c, d]
    have hSlope : ∀ i, 0 < slope i := by
      intro i
      fin_cases i
      · change 0 < (B : ℤ)
        exact_mod_cast hB
      · change 0 < (A : ℤ)
        exact_mod_cast hA
    have hLocal (p : ℕ) (hp : p.Prime) :
        ∃ t : ℤ, ∀ i, ¬ (p : ℤ) ∣ slope i * t + intercept i := by
      obtain ⟨t, hf, hg⟩ := admissible_pair hEven hBezout p hp
      refine ⟨t, fun i => ?_⟩
      fin_cases i
      · exact hf
      · exact hg
    obtain ⟨t, _, hPrime⟩ := hDickson 2 (by decide) slope intercept hSlope hLocal 0
    let P : ℕ := ((B : ℤ) * (t : ℤ) + c).toNat
    let Q : ℕ := ((A : ℤ) * (t : ℤ) + d).toNat
    have hP : P.Prime := hPrime 0
    have hQ : Q.Prime := hPrime 1
    have prime_cast (x : ℤ) (hx : x.toNat.Prime) : (x.toNat : ℤ) = x := by
      have := hx.two_le
      exact Int.toNat_of_nonneg (by omega)
    have hStepInt : (B : ℤ) * (Q : ℤ) = (A : ℤ) * (P : ℤ) + 1 := by
      rw [prime_cast _ hQ, prime_cast _ hP]
      linear_combination hBezout
    have hStep : B * Q = A * P + 1 := by exact_mod_cast hStepInt
    refine ⟨A * P, Nat.mul_pos hA hP.pos, ?_, ?_⟩
    · rw [ArithmeticFunction.cardFactors_mul hA.ne' hP.ne_zero]
      simp [A, Nat.prime_three, hP]
    · rw [← hStep, ArithmeticFunction.cardFactors_mul hB.ne' hQ.ne_zero]
      simp [B, Nat.prime_two, hQ]

end OMA.S_oeis_a322300

theorem OMA.solution : type_of% @OMA.S_oeis_a322300.main := by
  intro hDickson n
  have h := OMA.S_oeis_a322300.has_candidate hDickson n
  unfold OMA.S_oeis_a322300.a
  rw [dif_pos h]
  exact ⟨_, rfl⟩
