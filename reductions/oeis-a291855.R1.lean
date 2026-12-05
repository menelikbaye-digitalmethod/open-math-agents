import OMAStatements.S_oeis_a291855

-- Reduction oeis-a291855.R1 of A291855: Numbers k such that gpf(2^k - 1) - 1 is not divisible by k.
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a291855_R1

open OMA.S_oeis_a291855 Polynomial Finset

private theorem proper_factor_bound {q b : ℕ} (hq : q.Prime) (hb : 0 < b)
    (h : q ∣ b) (hc : ¬ b.Prime) : 2*q ≤ b := by
  obtain ⟨r, rfl⟩ := h
  have h1 : r ≠ 1 := by rintro rfl; exact hc (by simpa using hq)
  have h0 : r ≠ 0 := by rintro rfl; simp at hb
  nlinarith [Nat.mul_le_mul_left q (show 2 ≤ r by omega)]

private theorem three_dvd (k : ℕ) : 3 ∣ 2^(2*k+1)+1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨4*w-1, ?_⟩
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add]
    have := Nat.one_le_two_pow (n := 2*k+1)
    omega

/-- The largest prime divisor of 2^(4n)-1 for any odd Mersenne-prime exponent n≥7. -/
theorem mersenne_four_dichotomy {k : ℕ} (hk : 3 ≤ k) (hM : (2^(2*k+1)-1).Prime) :
    let n := 2*k+1
    let big := 2^n + 2^(k+1) + 1
    (2^(4*n)-1).primeFactors.sup id = if big.Prime then big else 2^n-1 := by
  let t := 2^k
  let P := 2*t^2-1
  let Q := 2*t^2+1
  let L := 2*t^2-2*t+1
  let U := 2*t^2+2*t+1
  have ht : 8 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hx : 2^(2*k+1) = 2*t^2 := by rw [pow_succ, mul_comm 2 k, pow_mul]; ring
  have hp : P.Prime := by simpa [hx, P] using hM
  have hp1 : P+1=2*t^2 := by
    have ht0 : 0 < t := by omega
    have hpos : 0 < 2*t^2 := by positivity
    dsimp [P]; omega
  have hl1 : L + 2*t = 2*t^2+1 := by
    have : 2*t ≤ 2*t^2 := by nlinarith [Nat.mul_le_mul_left t (show 1 ≤ t by omega)]
    dsimp [L]; omega
  have hfac : 2^(4*(2*k+1))-1 = P*Q*L*U := by
    rw [mul_comm 4, pow_mul, hx]
    apply Nat.sub_eq_of_eq_add
    zify at hp1 hl1 ⊢
    rw [show (P : ℤ) = 2*(t:ℤ)^2-1 by linarith,
        show (L : ℤ) = 2*(t:ℤ)^2-2*t+1 by linarith]
    dsimp [Q,U]
    ring
  have hQ : ¬ Q.Prime := by
    have hd : 3 ∣ Q := by simpa [hx,Q] using three_dvd k
    intro h
    rcases (Nat.dvd_prime h).1 hd with h'|h'
    · omega
    · dsimp [Q] at h'; nlinarith
  have hLp : L ≤ P := by omega
  have hPU : P ≤ U := by dsimp [P,U]; omega
  have hUp : U < 2*(P+1) := by
    dsimp [U]; rw [hp1]; nlinarith [sq_nonneg ((t : ℤ)-2)]
  have hQp : 0 < Q ∧ Q ≤ U := by dsimp [Q,U]; omega
  have hLpos : 0 < L := by dsimp [L]; omega
  have hpos : P*Q*L*U ≠ 0 := by have := hp.pos; positivity
  have hPmem : P ∈ (P*Q*L*U).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, by exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right P Q) L) U, hpos⟩
  dsimp only
  rw [show 2^(k+1) = 2*t by rw [pow_succ]; exact Nat.mul_comm .., hx, hfac]
  change _ = if U.Prime then U else P
  split_ifs with hu
  · apply le_antisymm
    · apply Finset.sup_le
      intro q hq
      obtain ⟨hq, hd, _⟩ := Nat.mem_primeFactors.mp hq
      rcases hq.dvd_mul.mp hd with h|h
      · rcases hq.dvd_mul.mp h with h|h
        · rcases hq.dvd_mul.mp h with h|h
          · exact (Nat.le_of_dvd hp.pos h).trans hPU
          · exact (Nat.le_of_dvd hQp.1 h).trans hQp.2
        · exact (Nat.le_of_dvd hLpos h).trans (hLp.trans hPU)
      · exact Nat.le_of_dvd hu.pos h
    · exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hu, dvd_mul_left .., hpos⟩)
  · apply le_antisymm
    · apply Finset.sup_le
      intro q hq
      obtain ⟨hq, hd, _⟩ := Nat.mem_primeFactors.mp hq
      rcases hq.dvd_mul.mp hd with h|h
      · rcases hq.dvd_mul.mp h with h|h
        · rcases hq.dvd_mul.mp h with h|h
          · exact Nat.le_of_dvd hp.pos h
          · have := proper_factor_bound hq hQp.1 h hQ; change q ≤ P; omega
        · exact (Nat.le_of_dvd hLpos h).trans hLp
      · have := proper_factor_bound hq (hQp.1.trans_le hQp.2) h hu; change q ≤ P; omega
    · exact Finset.le_sup (f := id) hPmem

private theorem upper_multiple_five {k : ℕ} (h : k % 4 = 0 ∨ k % 4 = 3) :
    5 ∣ 2^(2*k+1) + 2^(k+1) + 1 := by
  have h4 (r q : ℕ) : 2^(4*q+r) % 5 = 2^r % 5 := by
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  apply Nat.dvd_of_mod_eq_zero
  obtain h|h := h
  · rw [show 2*k+1 = 4*(2*(k/4))+1 by omega,
        show k+1 = 4*(k/4)+1 by omega]
    rw [Nat.add_mod (_+_) 1, Nat.add_mod (2^_) (2^_), h4, h4]
    decide
  · rw [show 2*k+1 = 4*(2*(k/4)+1)+3 by omega,
        show k+1 = 4*(k/4+1)+0 by omega]
    rw [Nat.add_mod (_+_) 1, Nat.add_mod (2^_) (2^_), h4, h4]
    decide

/-- The exceptional case in Swan's trinomial parity criterion, after taking reciprocals. -/
def H1 : Prop := ∀ n : ℕ, 7 ≤ n → IsA001153 n → n % 8 = 1 ∨ n % 8 = 7 ∨
  (n % 3 = 2 ∧ Irreducible (X^n + X^2 + 1 : Polynomial (ZMod 2)))

/-- The only possibly dominant Aurifeuillean factor for exceptional trinomial degrees. -/
def H2 : Prop := ∀ n : ℕ, 7 ≤ n → n % 3 = 2 → (n % 8 = 3 ∨ n % 8 = 5) →
  (2^n-1).Prime → Irreducible (X^n + X^2 + 1 : Polynomial (ZMod 2)) →
  ¬ (2^n + 2^((n+1)/2) + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a291855.main := by
  intro swan exc n hn hn7
  have hM := hn.1
  have hprime : n.Prime := Nat.Prime.of_mersenne hM
  obtain ⟨k, hk⟩ := hprime.odd_of_ne_two (by omega)
  have he : n = 2*k+1 := by omega
  have hk3 : 3 ≤ k := by omega
  have hcase := swan n hn7 hn
  have hnon : ¬ (2^n + 2^(k+1) + 1).Prime := by
    by_cases standard : n % 8 = 1 ∨ n % 8 = 7
    · have hd := upper_multiple_five (k := k) (by omega)
      rw [← he] at hd
      intro hp
      have hbig : 5 < 2^n := lt_of_lt_of_le (by decide : 5 < 2^7)
        (Nat.pow_le_pow_right (by decide : 0 < 2) hn7)
      rcases (Nat.dvd_prime hp).1 hd with h|h
      · omega
      · have : 2^n ≤ 2^n + 2^(k+1) + 1 := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
        omega
    · obtain ⟨h3, hirr⟩ : n % 3 = 2 ∧ Irreducible (X^n + X^2 + 1 : Polynomial (ZMod 2)) :=
        hcase.resolve_left (by omega) |>.resolve_left (by omega)
      simpa [show (n+1)/2 = k+1 by omega] using exc n hn7 h3 (by omega) hM hirr
  have hgreat := mersenne_four_dichotomy hk3 (he ▸ hM)
  dsimp only at hgreat
  rw [← he, if_neg hnon] at hgreat
  refine ⟨by omega, ?_⟩
  intro hd
  change 4*n ∣ (2^(4*n)-1).primeFactors.sup id - 1 at hd
  rw [hgreat] at hd
  have hfour := dvd_trans (dvd_mul_right 4 n) hd
  have hx : 4 ∣ 2^n := by
    refine ⟨2^(n-2), ?_⟩
    calc
      2^n = 2^(2+(n-2)) := congrArg (fun i : ℕ => 2^i) (by omega)
      _ = 4*2^(n-2) := by rw [pow_add]; rfl
  have ht : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ n by omega)
  omega

end OMA.R_oeis_a291855_R1
