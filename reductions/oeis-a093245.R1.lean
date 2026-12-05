import OMAStatements.S_oeis_a093245

namespace OMA.R_oeis_a093245_R1
open OMA.S_oeis_a093245 Polynomial

/-- The twin-pair / quartic-pair instance of the simultaneous prime-values conjecture. -/
def H1 : Prop := ∀ F : ℕ[X], F.natDegree = 4 →
    Irreducible (F.map (Nat.castRingHom ℤ)) →
    Irreducible (F.map (Nat.castRingHom ℤ) + C 2) →
    (∀ q : ℕ, q.Prime → ∃ x : ZMod q,
      let y := (F.map (Nat.castRingHom (ZMod q))).eval x
      x*(x+2)*y*(y+2) ≠ 0) →
    ∃ p : ℕ, p.Prime ∧ (p+2).Prime ∧ (F.eval p).Prime ∧ (F.eval p+2).Prime

/-- The algebraic step for the two quartics. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → ¬ 3 ∣ n → ∀ c ∈ ([n,n+2] : List ℕ),
    Irreducible (((X : ℤ[X])^2 + C (n : ℤ))^2 + C (c : ℤ))

lemma large_prime (q : ℕ) (hq : q.Prime) (big : 10 < q) (r : ZMod q) :
    ∃ x : ZMod q, let y := (x^2+r)^2+r; x*(x+2)*y*(y+2) ≠ 0 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let F : (ZMod q)[X] := (X^2+C r)^2+C r
  let P : (ZMod q)[X] := X*(X+C 2)*F*(F+C 2)
  have hf : F.natDegree = 4 := by simp [F, natDegree_pow]
  have hf' : (F+C 2).natDegree = 4 := by simpa only [natDegree_add_C] using hf
  have z : F ≠ 0 := by intro h; simp [h] at hf
  have z' : F+C 2 ≠ 0 := by intro h; simp [h] at hf'
  have first : (X : (ZMod q)[X])*(X+C 2) ≠ 0 := mul_ne_zero X_ne_zero (X_add_C_ne_zero _)
  have hp : P ≠ 0 := mul_ne_zero (mul_ne_zero first z) z'
  have deg : P.natDegree = 10 := by
    rw [show P=X*(X+C 2)*F*(F+C 2) by rfl,
      natDegree_mul (mul_ne_zero first z) z', natDegree_mul first z,
      natDegree_mul X_ne_zero (X_add_C_ne_zero _), natDegree_X, natDegree_X_add_C, hf, hf']
  obtain ⟨x,hx⟩ := P.exists_eval_ne_zero_of_natDegree_lt_card hp (by
    simpa [deg, Cardinal.mk_fintype, ZMod.card] using big)
  exact ⟨x,by simpa [P,F] using hx⟩

lemma admissible (n : ℕ) (hn : ¬ 3 ∣ n) (q : ℕ) (hq : q.Prime) :
    ∃ x : ZMod q, let r := (n : ZMod q); let y := (x^2+r)^2+r
                  x*(x+2)*y*(y+2) ≠ 0 := by
  by_cases big : 10 < q
  · exact large_prime q hq big _
  have cases : q=2 ∨ q=3 ∨ q=5 ∨ q=7 := by
    have h : q ≤ 10 := by omega
    interval_cases q <;> norm_num at *
  rcases cases with rfl | rfl | rfl | rfl
  · exact (by decide : ∀ r : ZMod 2, ∃ x : ZMod 2,
      let y := (x^2+r)^2+r; x*(x+2)*y*(y+2) ≠ 0) n
  · exact (by decide : ∀ r : ZMod 3, r ≠ 0 → ∃ x : ZMod 3,
      let y := (x^2+r)^2+r; x*(x+2)*y*(y+2) ≠ 0) n
      (fun e => hn ((ZMod.natCast_eq_zero_iff n 3).mp e))
  · exact (by decide : ∀ r : ZMod 5, ∃ x : ZMod 5,
      let y := (x^2+r)^2+r; x*(x+2)*y*(y+2) ≠ 0) n
  · exact (by decide : ∀ r : ZMod 7, ∃ x : ZMod 7,
      let y := (x^2+r)^2+r; x*(x+2)*y*(y+2) ≠ 0) n

lemma local_test (n : ℕ) :
    (∀ q : ℕ, q.Prime → ∃ x : ZMod q, let r := (n : ZMod q)
      let y := (x^2+r)^2+r; x*(x+2)*y*(y+2) ≠ 0) ↔ ¬ 3 ∣ n := by
  constructor
  · intro all hd
    obtain ⟨x,hx⟩ := all 3 (by decide)
    have e := (ZMod.natCast_eq_zero_iff n 3).mpr hd
    have vanish : ∀ x : ZMod 3, x*(x+2)*(x^2)^2*((x^2)^2+2) = 0 := by decide
    exact hx (by simpa [e] using vanish x)
  · exact admissible n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a093245.main := by
  classical
  intro primeValues irreducibleQuartics n hn zero
  by_contra missing
  let F : ℕ[X] := (X^2+C n)^2+C n
  obtain ⟨p,hp,hp',hy,hy'⟩ := primeValues F (by simp only [F,natDegree_add_C,natDegree_pow,natDegree_X])
    (by simpa [F] using irreducibleQuartics n hn missing n (by simp))
    (by simpa [F,add_assoc] using irreducibleQuartics n hn missing (n+2) (by simp))
    (by intro q hq; simpa [F] using (local_test n).mpr missing q hq)
  have ok : ∃ p, Qualifies n p := ⟨p,⟨hp,hp'⟩,by simpa [F] using hy,by simpa [F] using hy'⟩
  have positive : (Nat.find ok).Prime := (Nat.find_spec ok).1.1
  simp [a,ok,positive.ne_zero] at zero

end OMA.R_oeis_a093245_R1
