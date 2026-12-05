import OMAReductions.R_oeis_a083382_R1_H2_R1

-- Reduction oeis-a083382.R1.H2.R1.H2.R1 of step oeis-a083382.R1.H2.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a083382_R1_H2_R1_H2_R1

/-- The Oppermann interval immediately below a square. -/
def H1 : Prop :=
  ∀ m : ℕ, 60 < m →
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m

/-- The Oppermann interval immediately above a square. -/
def H2 : Prop :=
  ∀ m : ℕ, 60 ≤ m →
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * (m + 1)

/-- For a gap between consecutive primes, test the least width of an
interior row of index `r` whose left endpoint is at least `p`. -/
def H3 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime →
    (∀ t : ℕ, p < t → t < q → ¬ t.Prime) →
    ∀ r : ℕ, 2 ≤ r → p + max 61 (r + 3) < q →
      q ≤ (r + 1) * max (max 61 (r + 3)) ((p + (r - 1)) / r)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a083382_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ n hn r hr hrow
  by_cases hlast : r + 1 = n
  · subst n
    obtain ⟨p, hp, hlo, hhi⟩ := h₁ (r + 1) hn
    exact ⟨p, hp, by simpa using hlo, hhi.le⟩
  by_cases hpenultimate : r + 2 = n
  · subst n
    obtain ⟨p, hp, hlo, hhi⟩ := h₂ (r + 1) (by omega)
    have hleft : r * (r + 2) < (r + 1) * (r + 1) := by nlinarith
    have hright : p < (r + 1) * (r + 2) := by
      simpa only [Nat.add_assoc] using hhi
    exact ⟨p, hp, hleft.trans hlo, hright.le⟩
  have hw : max 61 (r + 3) ≤ n := max_le (by omega) (by omega)
  let x := r * n
  have hx : 2 ≤ x := by dsimp [x]; nlinarith
  let p := Nat.findGreatest Nat.Prime x
  have hp : p.Prime := Nat.findGreatest_spec hx Nat.prime_two
  have hpx : p ≤ x := Nat.findGreatest_le _
  obtain ⟨a, ha, hap⟩ := Nat.exists_infinite_primes (x + 1)
  have hex : ∃ q : ℕ, x < q ∧ q.Prime := ⟨a, ha, hap⟩
  let q := Nat.find hex
  have ⟨hxq, hq⟩ : x < q ∧ q.Prime := Nat.find_spec hex
  refine ⟨q, hq, hxq, ?_⟩
  by_contra! hqend
  have hgap : p + max 61 (r + 3) < q := by
    rw [Nat.add_mul, Nat.one_mul] at hqend
    change x + n < q at hqend
    omega
  have hconsecutive : ∀ t : ℕ, p < t → t < q → ¬ t.Prime := by
    intro t hpt htq ht
    by_cases htx : t ≤ x
    · exact Nat.findGreatest_is_greatest hpt htx ht
    · exact Nat.find_min hex htq ⟨lt_of_not_ge htx, ht⟩
  have hceil : (p + (r - 1)) / r ≤ n :=
    (Nat.div_le_iff_le_mul_add_pred (by omega)).2 (Nat.add_le_add_right hpx (r - 1))
  have hbound := h₃ p q hp hq hconsecutive r hr hgap
  have hqrow := hbound.trans (Nat.mul_le_mul_left (r + 1) (max_le hw hceil))
  exact (not_lt_of_ge hqrow) hqend

end OMA.R_oeis_a083382_R1_H2_R1_H2_R1
