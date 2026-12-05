import OMAStatements.S_oeis_a237017

open OMA.S_oeis_a237017

private def chainSlope (i : Fin 4 × Bool) : ℤ := 2 ^ (i.1 : ℕ)

private def chainIntercept (i : Fin 4 × Bool) : ℤ :=
  chainSlope i + if i.2 then 7 else -1

private theorem chainSlope_pos (i : Fin 4 × Bool) : 0 < chainSlope i :=
  pow_pos (by norm_num) _

private theorem admissibleChainForms (q : ℕ) (hq : q.Prime) :
    ∃ n : ℕ, ∀ i : Fin 4 × Bool, ¬ (q : ℤ) ∣ chainSlope i * (n : ℤ) + chainIntercept i := by
  by_cases hq7 : q = 7
  · subst q
    refine ⟨2, ?_⟩
    decide
  · have hq1 : 1 ≤ q := hq.pos
    have hcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
      omega
    refine ⟨q - 1, fun i h => ?_⟩
    have heval : chainSlope i * ((q : ℤ) - 1) + chainIntercept i =
        (q : ℤ) * chainSlope i + (if i.2 then 7 else -1) := by
      unfold chainIntercept
      ring
    rw [hcast, heval] at h
    have hr : (q : ℤ) ∣ (if i.2 then 7 else -1) :=
      (Int.dvd_add_right (Int.dvd_mul_right (q : ℤ) (chainSlope i))).mp h
    cases hi : i.2
    · have hdiv : q ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa [hi] using hr)
      exact hq.ne_one (Nat.dvd_one.mp hdiv)
    · have hdiv : q ∣ 7 := Int.natCast_dvd_natCast.mp (by simpa [hi] using hr)
      have h7 : Nat.Prime 7 := by decide
      exact hq7 ((h7.dvd_iff_eq hq.ne_one).mp hdiv).symm

private theorem chainTerm_cast (p j : ℕ) :
    (chainTerm p j : ℤ) = (2 : ℤ) ^ j * (p + 1) - 1 := by
  induction j with
  | zero => simp [chainTerm]
  | succ j ih =>
    push_cast [chainTerm]
    rw [ih, pow_succ]
    ring

private theorem eval_chainForm (p : ℕ) (j : Fin 4) (shifted : Bool) :
    chainSlope (j, shifted) * (p : ℤ) + chainIntercept (j, shifted) =
      ((chainTerm p j + (if shifted then 8 else 0) : ℕ) : ℤ) := by
  push_cast
  rw [chainTerm_cast]
  cases shifted <;> simp [chainSlope, chainIntercept] <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a237017.main := by
  intro hd
  apply (hd (Fin 4 × Bool) chainSlope chainIntercept chainSlope_pos admissibleChainForms).mono
  intro p hp j
  change ∀ i : Fin 4 × Bool, (chainSlope i * (p : ℤ) + chainIntercept i).toNat.Prime at hp
  have primeAt (shifted : Bool) : (chainTerm p j + (if shifted then 8 else 0)).Prime := by
    have h := hp (j, shifted)
    rwa [eval_chainForm, Int.toNat_natCast] at h
  exact ⟨by simpa using primeAt false, by simpa using primeAt true⟩
