import OMAReductions.R_Erdos848_erdos_848_R3
/-! Split the Section 10 medium range [986747, 160000000] of Erdos #848 into four
balanced sub-intervals aligned with compressed Bonferroni/local-root certificates
(adapted from MacchaCat/erdos848, commit 99b8d9bf40fdd090a2a117328c5707ca21ec748e, Apache-2.0)
so that each sub-range fits cleanly within the 512 KiB file cap and 60-minute kernel budget. -/
namespace OMA.R_Erdos848_erdos_848_R3_H2_R1

def H1 : Prop := ∀ N : ℕ, 986747 ≤ N → N ≤ 1792580 → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
  (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a*b+1)) → A.card ≤ (N+18)/25

def H2 : Prop := ∀ N : ℕ, 1792580 ≤ N → N ≤ 6156319 → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
  (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a*b+1)) → A.card ≤ (N+18)/25

def H3 : Prop := ∀ N : ℕ, 6156319 ≤ N → N ≤ 29549107 → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
  (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a*b+1)) → A.card ≤ (N+18)/25

def H4 : Prop := ∀ N : ℕ, 29549107 ≤ N → N ≤ 160000000 → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
  (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a*b+1)) → A.card ≤ (N+18)/25

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos848_erdos_848_R3.H2 := by
  intro h1 h2 h3 h4 N hlo hhi
  by_cases c1 : N ≤ 1792580
  · exact h1 N hlo c1
  by_cases c2 : N ≤ 6156319
  · exact h2 N (by omega) c2
  by_cases c3 : N ≤ 29549107
  · exact h3 N (by omega) c3
  · exact h4 N (by omega) hhi

end OMA.R_Erdos848_erdos_848_R3_H2_R1
