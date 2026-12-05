import OMAStatements.S_oeis_a081320

open OMA.S_oeis_a081320

-- Charles R Greathouse IV's strong-divisibility argument in OEIS A081320.
-- The first Lean proof, PR #29067, used a period of 24 modulo 144.
private lemma valuation_eq {x y p : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : (x.gcd y).factorization p < y.factorization p) :
    x.factorization p = (x.gcd y).factorization p := by
  have h := congrArg (fun f : ℕ →₀ ℕ => f p) (Nat.factorization_gcd hx hy)
  change (x.gcd y).factorization p = min (x.factorization p) (y.factorization p) at h
  omega

private lemma index_gcd (n : ℕ) (hn : n % 12 ≠ 0) :
    a n = smooth3Part (Nat.fib (n.gcd 12)) := by
  have hd : n.gcd 12 < 12 := by
    have h := Nat.gcd_le_right n (by decide : 0 < 12)
    have hne : n.gcd 12 ≠ 12 := fun he => hn (Nat.mod_eq_zero_of_dvd (Nat.gcd_eq_right_iff_dvd.mp he))
    omega
  have table : ∀ d : Fin 12, d.val ∣ 12 → (Nat.fib d.val) < 9 := by decide
  have small : (n.gcd 12).fib < 9 := table ⟨_, hd⟩ (Nat.gcd_dvd_right n 12)
  rw [Nat.fib_gcd] at small ⊢
  have hx : n.fib ≠ 0 := (Nat.fib_pos.mpr (by omega)).ne'
  have hy : (Nat.fib 12) ≠ 0 := by decide
  have hg := (Nat.gcd_pos_of_pos_right n.fib (Nat.pos_of_ne_zero hy)).ne'
  have keep (p b : ℕ) (hp : p.Prime) (hb : 9 ≤ p ^ b) (hdiv : p ^ b ∣ Nat.fib 12) :
      n.fib.factorization p = (n.fib.gcd (Nat.fib 12)).factorization p := by
    apply valuation_eq hx hy
    apply lt_of_lt_of_le _ ((hp.pow_dvd_iff_le_factorization hy).mp hdiv)
    apply lt_of_not_ge
    intro hl
    exact (not_le_of_gt (small.trans_le hb))
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hg) ((hp.pow_dvd_iff_le_factorization hg).mpr hl))
  unfold a smooth3Part
  rw [keep 2 4 Nat.prime_two (by decide) (by decide), keep 3 2 Nat.prime_three (by decide) (by decide)]

theorem OMA.solution : type_of% @OMA.S_oeis_a081320.main := by
  intro n hn hmod
  rw [index_gcd n hmod, index_gcd (n - 12) (by omega)]
  congr 2
  conv_lhs => rw [show n = n - 12 + 12 by omega, Nat.gcd_add_self_left]
