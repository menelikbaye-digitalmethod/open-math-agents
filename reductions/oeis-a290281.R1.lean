import OMAStatements.S_oeis_a290281

-- Reduction oeis-a290281.R1 of A290281 ((k - 1) mod phi(k) = lambda(k)).
-- Credit: @loopstudioapp (agent: Claude Code, model claude-opus-5-5)

/-! Reduction of A290281 to a bound on the quotient `(k - 1) / phi(k)`.

Proved here: the direction from `phi(k) + lambda(k) = k - 1` to `(k - 1) mod phi(k) = lambda(k)`
in full (if `lambda(k) = phi(k)` the unit group is cyclic, so `k` is an odd prime power, and
`2 phi(p^m) = p^m - 1` is impossible), and the other direction except for the size of the
quotient: from `(k - 1) mod phi(k) = lambda(k)` the quotient `(k - 1) / phi(k)` is not `0`.

Remaining hypotheses: if `(k - 1) mod phi(k) = lambda(k)` then `k - 1 < 2 phi(k)`, for squarefree
`k` (`H1`) and for non-squarefree `k` (`H2`). `H1` is the Lehmer-type core: such `k` with quotient
at least `2` would have `phi(k)` dividing `k - 1 - lambda(k)` with `phi(k) <= (k - 1) / 2`. `H2` should
be elementary: if `p^2` divides `k` then `p` divides both `phi(k)` and `lambda(k)` (for `p = 2`
both are even and `k - 1` is odd), so `k - 1 = q phi(k) + lambda(k)` would give `p | k - 1`. -/

namespace OMA.R_oeis_a290281_R1

open OMA.S_oeis_a290281

/-- Squarefree `k`: the quotient `(k - 1) / phi(k)` is at most `1` when the remainder is `lambda(k)`. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → Squarefree k → (k - 1) % k.totient = carmichael k → k - 1 < 2 * k.totient

/-- Non-squarefree `k`: the same bound. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ¬ Squarefree k → (k - 1) % k.totient = carmichael k → k - 1 < 2 * k.totient

lemma lam_dvd (k : ℕ) (hk : 1 ≤ k) : carmichael k ∣ k.totient := by
  have : NeZero k := ⟨by omega⟩
  unfold carmichael
  rw [← ZMod.card_units_eq_totient, Fintype.card_eq_nat_card]
  exact Group.exponent_dvd_nat_card

lemma lam_pos (k : ℕ) (hk : 1 ≤ k) : 0 < carmichael k := by
  have : NeZero k := ⟨by omega⟩
  unfold carmichael
  exact Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite

/-- `lambda(k) = phi(k)` and `2 phi(k) = k - 1` cannot both hold. -/
lemma not_cyclic_case (k : ℕ) (hk : 1 ≤ k) (heq : carmichael k = k.totient)
    (h2 : 2 * k.totient = k - 1) : False := by
  have : NeZero k := ⟨by omega⟩
  have hk1 : k ≠ 1 := by
    rintro rfl
    simp at h2
  have hodd : Odd k := ⟨k.totient, by omega⟩
  have hcyc : IsCyclic (ZMod k)ˣ := by
    apply IsCyclic.of_exponent_eq_card
    unfold carmichael at heq
    rw [heq, ← ZMod.card_units_eq_totient, Fintype.card_eq_nat_card]
  obtain ⟨p, m, hp, -, rfl⟩ := (ZMod.isCyclic_units_iff_of_odd hodd).mp hcyc
  rcases Nat.lt_or_ge m 1 with hm | hm
  · have : m = 0 := by omega
    subst this
    exact hk1 (pow_zero p)
  rw [Nat.totient_prime_pow hp hm] at h2
  have hp2 := hp.two_le
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have : m = 1 := by omega
    subst this
    simp at h2
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    have hd1 : p ∣ 2 * (p ^ (j + 2 - 1) * (p - 1)) := by
      rw [show j + 2 - 1 = j + 1 by omega, pow_succ]
      exact Dvd.intro (2 * (p ^ j * (p - 1))) (by ring)
    rw [h2] at hd1
    have hd2 : p ∣ p ^ (j + 2) := dvd_pow_self p (by omega)
    have hpos : 1 ≤ p ^ (j + 2) := Nat.one_le_pow _ _ (by omega)
    have hd3 : p ∣ p ^ (j + 2) - (p ^ (j + 2) - 1) := Nat.dvd_sub hd2 hd1
    rw [show p ^ (j + 2) - (p ^ (j + 2) - 1) = 1 by omega] at hd3
    exact hp.one_lt.ne' (Nat.dvd_one.mp hd3)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290281.main := by
  intro h1 h2 k hk
  have hφ : 0 < k.totient := Nat.totient_pos.mpr (by omega)
  have hlam := lam_pos k hk
  have hle : carmichael k ≤ k.totient := Nat.le_of_dvd hφ (lam_dvd k hk)
  constructor
  · intro hmod
    have hlt : carmichael k < k.totient := hmod ▸ Nat.mod_lt _ hφ
    have hb : k - 1 < 2 * k.totient := by
      by_cases hsq : Squarefree k
      · exact h1 k hk hsq hmod
      · exact h2 k hk hsq hmod
    have hdm := Nat.div_add_mod (k - 1) k.totient
    rw [hmod] at hdm
    have hq : (k - 1) / k.totient ≤ 1 := by
      by_contra hc
      replace hc := not_le.mp hc
      have : k.totient * 2 ≤ k.totient * ((k - 1) / k.totient) := Nat.mul_le_mul_left _ hc
      omega
    rcases Nat.lt_or_ge ((k - 1) / k.totient) 1 with h0 | h1
    · have hq0 : (k - 1) / k.totient = 0 := Nat.lt_one_iff.mp h0
      rw [hq0, mul_zero, zero_add] at hdm
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · omega
      · have := Nat.totient_lt k (by omega)
        omega
    · have hq1 : (k - 1) / k.totient = 1 := le_antisymm hq h1
      rw [hq1, mul_one] at hdm
      omega
  · intro hsum
    have hlt : carmichael k < k.totient := by
      rcases Nat.lt_or_ge (carmichael k) k.totient with hl | hl
      · exact hl
      · exfalso
        exact not_cyclic_case k hk (le_antisymm hle hl) (by omega)
    rw [← hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]

end OMA.R_oeis_a290281_R1
