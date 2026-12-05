import OMAStatements.S_oeis_a224418

namespace OMA.R_oeis_a224418_R2

open OMA.S_oeis_a224418 Polynomial

/-- The finite range covered by the published table of prime witnesses. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 400 → ∃ q : ℕ, q.Prime ∧ q < n ^ 2 ∧
    Irreducible (∑ k ∈ Finset.range (n + 1), C (p k : ZMod q) * X ^ (n - k))

/-- Beyond the table, seek a prime with a Rabin irreducibility certificate. -/
def H2 : Prop :=
  ∀ n : ℕ, 400 < n → ∃ q : ℕ, q.Prime ∧ q < n ^ 2 ∧
    let f : (ZMod q)[X] := ∑ k ∈ Finset.range (n + 1), C (p k : ZMod q) * X ^ (n - k)
    f.Monic ∧ f.natDegree = n ∧ f ∣ X ^ (q ^ n) - X ∧
      ∀ r : ℕ, r.Prime → r ∣ n → IsCoprime f (X ^ (q ^ (n / r)) - X)

/-- Each irreducible factor has degree dividing n. A proper factor has degree
dividing n / r for a prime divisor r of n, which the certificate excludes. -/
theorem irreducible_of_frobenius_tests {q n : ℕ} (hq : q.Prime) {f : (ZMod q)[X]}
    (hf : f.Monic) (hdeg : f.natDegree = n) (hpos : 0 < n)
    (hfull : f ∣ X ^ (q ^ n) - X)
    (htest : ∀ r : ℕ, r.Prime → r ∣ n →
      IsCoprime f (X ^ (q ^ (n / r)) - X)) : Irreducible f := by
  subst n
  let : Fact q.Prime := ⟨hq⟩
  rcases irreducible_or_factor (not_isUnit_of_natDegree_pos f hpos) with
    hirr | ⟨a, b, ha, hb, hab⟩
  · exact hirr
  · exfalso
    have ha0 : a ≠ 0 := by
      intro he
      exact hf.ne_zero (by simp [hab, he])
    have hb0 : b ≠ 0 := by
      intro he
      exact hf.ne_zero (by simp [hab, he])
    have hba : b ∣ f := ⟨a, by rw [hab, mul_comm]⟩
    have hbpos := natDegree_pos_of_not_isUnit_of_dvd_monic hf hb hba
    obtain ⟨g, hg, hga⟩ := WfDvdMonoid.exists_irreducible_factor ha ha0
    have hgf : g ∣ f := hga.trans ⟨b, hab⟩
    have hlt : g.natDegree < f.natDegree := by
      have hle := natDegree_le_of_dvd hga ha0
      rw [hab, natDegree_mul ha0 hb0]
      omega
    have hd := hg.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X
      (by simpa [Nat.card_zmod] using hgf.trans hfull)
    obtain ⟨m, hm⟩ := hd
    have hm1 : m ≠ 1 := by
      rintro rfl
      simp at hm
      omega
    obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd hm1
    have hrd : r ∣ f.natDegree := by
      rw [hm, mul_comm]
      exact hrm.mul_right _
    have hgdiv : g.natDegree ∣ f.natDegree / r := by
      apply (Nat.dvd_div_iff_mul_dvd hrd).2
      rw [hm, mul_comm r]
      exact Nat.mul_dvd_mul_left _ hrm
    have hsmall := (hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X).1 hgdiv
    exact hg.not_isUnit ((htest r hr hrd).isUnit_of_dvd' hgf
      (by simpa [Nat.card_zmod] using hsmall))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a224418.main := by
  intro hfinite hcert n hn
  by_cases hsmall : n ≤ 400
  · exact hfinite n hn hsmall
  · obtain ⟨q, hq, hbound, hf, hdeg, hfull, htest⟩ := hcert n (by omega)
    exact ⟨q, hq, hbound, irreducible_of_frobenius_tests hq hf hdeg (by omega) hfull htest⟩

end OMA.R_oeis_a224418_R2
