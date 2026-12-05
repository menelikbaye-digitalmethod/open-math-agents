import OMAReductions.R_mo_200605_R1_H1_R1

/-!
# Fifth-power classes and a family of represented multipliers

The valuation floor root supplies the scaling factors explicitly. The family
uses the factorization of t⁵+1 with t=2M−1 and gives an unbounded collection
of fifth-power-free represented integers when M varies through the primes above five.
-/
private theorem root_val (x p : ℕ) :
    (Nat.floorRoot 5 x).factorization p = x.factorization p / 5 := by
  rw [Nat.factorization_floorRoot]
  rfl

private theorem scaled_val (s x p : ℕ) (hs : 0 < s) (hx : 0 < x) :
    (s ^ 5 * x).factorization p = 5 * s.factorization p + x.factorization p := by
  simp [Nat.factorization_mul (pow_ne_zero _ hs.ne') hx.ne', Nat.factorization_pow]

private theorem scale_iff : OMA.R_mo_200605_R1_H1_R1.H1 := by
  intro x y hx hy
  constructor
  · intro vals
    have rx : 0 < Nat.floorRoot 5 x := Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr ⟨by decide, hx.ne'⟩)
    have ry : 0 < Nat.floorRoot 5 y := Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr ⟨by decide, hy.ne'⟩)
    refine ⟨_, _, ry, rx, Nat.eq_of_factorization_eq (by positivity) (by positivity) ?_⟩
    intro p
    rw [scaled_val _ _ _ ry hx, scaled_val _ _ _ rx hy, root_val, root_val]
    by_cases hp : p.Prime
    · have h : x.factorization p % 5 = y.factorization p % 5 := vals p hp
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · rintro ⟨s, t, hs, ht, eq⟩ p _
    have h := congrArg (fun m : ℕ => m.factorization p) eq
    change (s ^ 5 * x).factorization p = (t ^ 5 * y).factorization p at h
    rw [scaled_val _ _ _ hs hx, scaled_val _ _ _ ht hy] at h
    change x.factorization p % 5 = y.factorization p % 5
    omega

private theorem strip_fifths (Q : ℕ) (hQ : 0 < Q) :
    ∃ s w : ℕ, 0 < s ∧ 0 < w ∧ s ^ 5 * w = Q ∧ ∀ p, w.factorization p < 5 := by
  let s := Nat.floorRoot 5 Q
  have hs : 0 < s := Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr ⟨by decide, hQ.ne'⟩)
  have divides : s ^ 5 ∣ Q := Nat.floorRoot_pow_dvd
  let w := Q / s ^ 5
  have hw : 0 < w := Nat.div_pos (Nat.le_of_dvd hQ divides) (by positivity)
  have prod : s ^ 5 * w = Q := Nat.mul_div_cancel' divides
  refine ⟨s, w, hs, hw, prod, fun p => ?_⟩
  have val := congrArg (fun m : ℕ => m.factorization p) prod
  change (s ^ 5 * w).factorization p = Q.factorization p at val
  rw [scaled_val s w p hs hw, show s.factorization p = Q.factorization p / 5 from root_val Q p] at val
  omega

private theorem quintic_factor (t : ℕ) (ht : 0 < t) :
    t ^ 5 + 1 = (t + 1) * (1 + t * (t - 1) * (t ^ 2 + 1)) := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  ring

/-- Every squarefree modulus prime to five divides a fifth-power-free multiplier
represented with numerator coordinates (2M−1,1) and equal denominator coordinates.
The quotient by M is coprime to M, so each prescribed prime occurs exactly once. -/
theorem OMA.quintic_represented_multiple (M : ℕ) (sq : Squarefree M) (cop5 : M.Coprime 5) :
    ∃ u s : ℕ, 0 < u ∧ 0 < s ∧ M ∣ u ∧ (u / M).Coprime M ∧
      (∀ k : ℕ, 2 ≤ k → ¬ k ^ 5 ∣ u) ∧ u * (s ^ 5 + s ^ 5) = (2 * M - 1) ^ 5 + 1 := by
  have hM := Nat.pos_of_ne_zero sq.ne_zero
  let t := 2 * M - 1
  let Q := 1 + t * (t - 1) * (t ^ 2 + 1)
  have ht : 1 ≤ t := by dsimp [t]; omega
  have next : t + 1 = 2 * M := by dsimp [t]; omega
  have residue : Q ≡ 5 [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff Q 5 M).mp
    have htneg : (t : ZMod M) = -1 := by
      have z := congrArg (fun m : ℕ => (m : ZMod M)) next
      push_cast at z
      simpa [eq_neg_iff_add_eq_zero] using z
    change ((1 + t * (t - 1) * (t ^ 2 + 1) : ℕ) : ZMod M) = _
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub ht, htneg]
    norm_num
  have copQM : Q.Coprime M := residue.gcd_eq.trans cop5.symm.gcd_eq_one
  have hQ : 0 < Q := by dsimp [Q]; omega
  obtain ⟨s, w, hs, hw, prod, small⟩ := strip_fifths Q hQ
  have wdiv : w ∣ Q := ⟨s ^ 5, by simpa only [Nat.mul_comm] using prod.symm⟩
  have cop := copQM.coprime_dvd_left wdiv
  refine ⟨M * w, s, Nat.mul_pos hM hw, hs, dvd_mul_right _ _, ?_, ?_, ?_⟩
  · simpa [Nat.mul_div_cancel_left _ hM] using cop
  · intro k hk bad
    obtain ⟨p, hp, pk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have power := (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hM.ne' hw.ne')).mp
      ((pow_dvd_pow_of_dvd pk 5).trans bad)
    rw [Nat.factorization_mul hM.ne' hw.ne', Finsupp.add_apply] at power
    by_cases pm : p ∣ M
    · have pw : ¬ p ∣ w := fun d => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, d, pm⟩) cop
      rw [Nat.factorization_eq_zero_of_not_dvd pw] at power
      have limit := sq.natFactorization_le_one p
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd pm] at power
      have limit := small p
      omega
  · change M * w * (s ^ 5 + s ^ 5) = t ^ 5 + 1
    calc M * w * (s ^ 5 + s ^ 5) = (2 * M) * (s ^ 5 * w) := by ring
      _ = (t + 1) * Q := by rw [prod, next]
      _ = t ^ 5 + 1 := (quintic_factor t ht).symm

/-- In particular, there is no upper bound on the represented fifth-power-free integers. -/
theorem OMA.quintic_unbounded_multipliers (bound : ℕ) :
    ∃ u t s : ℕ, bound < u ∧ 0 < t ∧ 0 < s ∧
      (∀ k : ℕ, 2 ≤ k → ¬ k ^ 5 ∣ u) ∧ u * (s ^ 5 + s ^ 5) = t ^ 5 + 1 := by
  obtain ⟨p, high, hp⟩ := Nat.exists_infinite_primes (max (bound + 1) 6)
  have past := (Nat.le_max_left (bound + 1) 6).trans high
  have six := (Nat.le_max_right (bound + 1) 6).trans high
  have cop : p.Coprime 5 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  obtain ⟨u, s, hu, hs, pu, _, free, eq⟩ := OMA.quintic_represented_multiple p hp.squarefree cop
  have size := Nat.le_of_dvd hu pu
  exact ⟨u, 2 * p - 1, s, by omega, by omega, hs, free, eq⟩

theorem OMA.solution : OMA.R_mo_200605_R1_H1_R1.H1 := scale_iff
