import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2

-- Reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1 of step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2
-- Credit: @ChristFollower873461

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1

/-- Above the cube root there are at most two digits to inspect. -/
def H1 : Prop := ∀ n p : ℕ, 9 ≤ n → p.Prime → 17 < p → 2*n < p^3 →
  (p ∣ n.descFactorial 9 → p^2 ≤ 2*(n % p^2)) →
  (n.descFactorial 9).factorization p ≤ n.centralBinom.factorization p

/-- Positive upper density for the explicit modular sieve alone. -/
def H2 : Prop := by
  classical
  exact ∃ C : ℕ, ∀ L : ℕ, ∃ N ≥ L, N < C * ((Finset.range N).filter
    (fun m => 9 ≤ m ∧ ∀ n ∈ ({m, m+9} : Finset ℕ), ∀ p : ℕ, p.Prime → 17 < p → 2*n < p^3 →
          p ∣ n.descFactorial 9 → p^2 ≤ 2*(n % p^2))).card

/-- Beyond a threshold a fixed fraction of modular survivors also pass the
lower-prime tests; no absolute density of the survivors is assumed. -/
def H3 : Prop := by
  classical
  exact ∃ D L : ℕ, ∀ N ≥ L,
    let S := (Finset.range N).filter (fun m => 9 ≤ m ∧ ∀ n ∈ ({m, m+9} : Finset ℕ), ∀ p : ℕ, p.Prime → 17 < p → 2*n < p^3 →
          p ∣ n.descFactorial 9 → p^2 ≤ 2*(n % p^2))
    S.card ≤ D * (S.filter (fun m => ∀ n ∈ ({m, m+9} : Finset ℕ), ∀ p : ℕ, p.Prime → 17 < p → p^3 ≤ 2*n →
          (n.descFactorial 9).factorization p ≤ n.centralBinom.factorization p)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2.H2 := by
  classical
  intro hlarge ⟨C,hC⟩ ⟨D,L,hD⟩
  refine ⟨C*D,fun M => ?_⟩
  obtain ⟨N,hN,hcount⟩ := hC (max M L)
  refine ⟨N,(le_max_left M L).trans hN,?_⟩
  have hb := hD N ((le_max_right M L).trans hN)
  dsimp only at hb
  apply lt_of_lt_of_le hcount
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply hb.trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hb,hl⟩ := Finset.mem_filter.mp hm
  obtain ⟨hr,hm9,hh⟩ := Finset.mem_filter.mp hb
  refine Finset.mem_filter.mpr ⟨hr,hm9,?_⟩
  intro p hp h17
  have pass (n : ℕ) (hn : n ∈ ({m,m+9} : Finset ℕ)) (h9 : 9 ≤ n) :
      (n.descFactorial 9).factorization p ≤ n.centralBinom.factorization p := by
    by_cases hc : p^3 ≤ 2*n
    · exact hl n hn p hp h17 hc
    · exact hlarge n p h9 hp h17 (by omega) (hh n hn p hp h17 (by omega))
  exact ⟨pass m (by simp) hm9,pass (m+9) (by simp) (by omega)⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1
