import OMAReductions.R_mo_46445_R1

-- Reduction mo-46445.R1.H1.R1 of step mo-46445.R1.H1
-- Credit: @Alewawa

namespace OMA.R_mo_46445_R1_H1_R1

open Classical

private noncomputable def sifted (B r : ℕ) : Finset ℕ :=
  (Finset.Icc (B + 2) (r ^ 5)).filter
    (fun n => (n - 2).Prime ∧ r ^ 2 < n.minFac)

private noncomputable def distinctProducts (r : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (r ^ 5)).filter
    (fun n => (n - 2).Prime ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ r ^ 2 < p ∧ p < q ∧ n = p * q)

/-- A lower bound for primes whose shift by two survives the least-factor sieve. -/
def H1 : Prop :=
  ∀ B R : ℕ, ∃ r ≥ R,
    2 * r ^ 5 < (r ^ 5).log2 ^ 2 * (sifted B r).card

/-- An upper bound for shifted primes arising from two distinct large prime factors. -/
def H2 : Prop :=
  ∃ R : ℕ, ∀ r ≥ R,
    (r ^ 5).log2 ^ 2 * (distinctProducts r).card ≤ 2 * r ^ 5

private theorem sifted_factorization {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n)
    (hcap : n ≤ r ^ 5) (hrough : r ^ 2 < n.minFac) :
    n.Prime ∨ (∃ p : ℕ, p.Prime ∧ n = p ^ 2) ∨
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ r ^ 2 < p ∧ p < q ∧ n = p * q) := by
  by_cases hprime : n.Prime
  · exact Or.inl hprime
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  obtain ⟨q, hprod⟩ := (show p ∣ n from Nat.minFac_dvd n)
  have hqpos : 0 < q := by
    by_contra! h
    have hzero : q = 0 := by omega
    simp [hzero] at hprod
    omega
  have hqne : q ≠ 1 := by
    intro h
    have heq : n = p := by simpa [h] using hprod
    exact hprime (heq.symm ▸ hp)
  have hq : q.Prime := by
    by_contra hq
    have hdiv : q.minFac ∣ n := by
      rw [hprod]
      exact (Nat.minFac_dvd q).trans (dvd_mul_left q p)
    have hle : p ≤ q.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime hqne).two_le hdiv
    have hsq : p ^ 2 ≤ q :=
      (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self hqpos hq)
    have hcube : p ^ 3 ≤ n := by
      rw [hprod, pow_succ, mul_comm p q]
      exact Nat.mul_le_mul_right p hsq
    have hscale : r ^ 5 ≤ (r ^ 2) ^ 3 := by
      rw [← pow_mul]
      change r ^ 5 ≤ r ^ 6
      rw [show r ^ 6 = r ^ 5 * r from pow_succ r 5]
      simpa only [mul_one] using Nat.mul_le_mul_left (r ^ 5) hr
    have hlt : (r ^ 2) ^ 3 < p ^ 3 := Nat.pow_lt_pow_left hrough (by decide)
    exact (hscale.trans_lt hlt).not_ge (hcube.trans hcap)
  have hpq : p ≤ q := by
    apply Nat.minFac_le_of_dvd hq.two_le
    rw [hprod]
    exact dvd_mul_left q p
  rcases hpq.lt_or_eq with hlt | heq
  · exact Or.inr (Or.inr ⟨p, q, hp, hq, hrough, hlt, hprod⟩)
  · exact Or.inr (Or.inl ⟨p, hp, by simpa [← heq, pow_two] using hprod⟩)

theorem main : H1 → H2 → OMA.R_mo_46445_R1.H1 := by
  intro hlower hupper B
  obtain ⟨R, hR⟩ := hupper
  obtain ⟨r, hr, hcount⟩ := hlower B (max 1 R)
  have hr1 : 1 ≤ r := (le_max_left 1 R).trans hr
  have hrR : R ≤ r := (le_max_right 1 R).trans hr
  by_contra hnone
  have hsub : sifted B r ⊆ distinctProducts r := by
    intro n hn
    have ⟨hinterval, hprime, hrough⟩ := Finset.mem_filter.mp hn
    have ⟨hB, hcap⟩ := Finset.mem_Icc.mp hinterval
    have hn2 : 2 ≤ n := by omega
    have hshift : n - 2 + 2 = n := by omega
    have hB' : B ≤ n - 2 := by omega
    rcases sifted_factorization hr1 hn2 hcap hrough with hnp | hsquare | hprod
    · exact (hnone ⟨n - 2, hB', hprime, Or.inl (hshift.symm ▸ hnp)⟩).elim
    · exact (hnone ⟨n - 2, hB', hprime, Or.inr (hshift.symm ▸ hsquare)⟩).elim
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn2, hcap⟩, hprime, hprod⟩
  have hcards := Nat.mul_le_mul_left ((r ^ 5).log2 ^ 2) (Finset.card_le_card hsub)
  exact hcount.not_ge (hcards.trans (hR r hrR))

end OMA.R_mo_46445_R1_H1_R1
