import OMAStatements.S_oeis_a382871
/- Conjecture: Seiichi Manyama, OEIS A382871 (CC BY-SA 4.0). Formal statement: @JeremyDevs. Proof: Hermes for @my-other-github-account. Uses Mathlib Chebyshev.pi_ge. -/

namespace A382871
private def Covers (s : Finset ℕ) (l u : ℕ) := ∀ n, l ≤ n → n ≤ u → ∃ t ⊆ s, ∑ i ∈ t, i = n
private theorem extend {s : Finset ℕ} {l u p : ℕ} (h : Covers s l u) (hp : p ∉ s) (hw : p+l ≤ u+1) : Covers (insert p s) l (u+p) := by
  intro n hn hu
  by_cases hnu : n ≤ u
  · obtain ⟨t, ht, e⟩ := h n hn hnu
    exact ⟨t, ht.trans (Finset.subset_insert _ _), e⟩
  · obtain ⟨t, ht, e⟩ := h (n-p) (by omega) (by omega)
    refine ⟨insert p t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun hh => hp (ht hh)), e]; omega
private def seed0 : Finset ℕ := {2,5,11,17,23,31,41,47,59}
private theorem seed0OK : Covers seed0 69 167 := by
  intro n hn hu
  interval_cases n
  · exact ⟨{11,17,41}, by decide, by decide⟩
  · exact ⟨{5,11,23,31}, by decide, by decide⟩
  · exact ⟨{2,11,17,41}, by decide, by decide⟩
  · exact ⟨{2,5,11,23,31}, by decide, by decide⟩
  · exact ⟨{2,17,23,31}, by decide, by decide⟩
  · exact ⟨{5,11,17,41}, by decide, by decide⟩
  · exact ⟨{11,23,41}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,41}, by decide, by decide⟩
  · exact ⟨{2,11,23,41}, by decide, by decide⟩
  · exact ⟨{2,5,17,23,31}, by decide, by decide⟩
  · exact ⟨{2,5,31,41}, by decide, by decide⟩
  · exact ⟨{5,11,23,41}, by decide, by decide⟩
  · exact ⟨{17,23,41}, by decide, by decide⟩
  · exact ⟨{2,5,11,23,41}, by decide, by decide⟩
  · exact ⟨{2,17,23,41}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,31}, by decide, by decide⟩
  · exact ⟨{2,11,31,41}, by decide, by decide⟩
  · exact ⟨{5,17,23,41}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,31}, by decide, by decide⟩
  · exact ⟨{2,5,17,23,41}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,31}, by decide, by decide⟩
  · exact ⟨{2,5,11,31,41}, by decide, by decide⟩
  · exact ⟨{2,17,31,41}, by decide, by decide⟩
  · exact ⟨{11,17,23,41}, by decide, by decide⟩
  · exact ⟨{11,23,59}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,41}, by decide, by decide⟩
  · exact ⟨{2,11,23,59}, by decide, by decide⟩
  · exact ⟨{2,5,17,31,41}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,41}, by decide, by decide⟩
  · exact ⟨{11,17,23,47}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,41}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,47}, by decide, by decide⟩
  · exact ⟨{2,17,23,59}, by decide, by decide⟩
  · exact ⟨{2,11,17,31,41}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,47}, by decide, by decide⟩
  · exact ⟨{5,17,23,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,47}, by decide, by decide⟩
  · exact ⟨{2,5,17,23,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,31,41}, by decide, by decide⟩
  · exact ⟨{2,11,23,31,41}, by decide, by decide⟩
  · exact ⟨{2,17,31,59}, by decide, by decide⟩
  · exact ⟨{11,17,23,59}, by decide, by decide⟩
  · exact ⟨{5,11,23,31,41}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,23,31,41}, by decide, by decide⟩
  · exact ⟨{2,17,23,31,41}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,59}, by decide, by decide⟩
  · exact ⟨{11,17,41,47}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,59}, by decide, by decide⟩
  · exact ⟨{2,11,17,41,47}, by decide, by decide⟩
  · exact ⟨{2,5,17,23,31,41}, by decide, by decide⟩
  · exact ⟨{2,17,23,31,47}, by decide, by decide⟩
  · exact ⟨{5,11,17,41,47}, by decide, by decide⟩
  · exact ⟨{11,23,41,47}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,41,47}, by decide, by decide⟩
  · exact ⟨{2,11,23,41,47}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,31,41}, by decide, by decide⟩
  · exact ⟨{2,11,23,31,59}, by decide, by decide⟩
  · exact ⟨{5,11,23,41,47}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,31,41}, by decide, by decide⟩
  · exact ⟨{2,5,11,23,41,47}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,31,41}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,31,47}, by decide, by decide⟩
  · exact ⟨{2,17,23,31,59}, by decide, by decide⟩
  · exact ⟨{5,17,23,41,47}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,31,47}, by decide, by decide⟩
  · exact ⟨{2,5,17,23,41,47}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,31,47}, by decide, by decide⟩
  · exact ⟨{2,5,17,23,31,59}, by decide, by decide⟩
  · exact ⟨{2,17,31,41,47}, by decide, by decide⟩
  · exact ⟨{11,17,23,41,47}, by decide, by decide⟩
  · exact ⟨{17,23,41,59}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,41,47}, by decide, by decide⟩
  · exact ⟨{2,17,23,41,59}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,31,59}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,41,47}, by decide, by decide⟩
  · exact ⟨{5,17,23,41,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,41,47}, by decide, by decide⟩
  · exact ⟨{2,5,17,23,41,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,31,59}, by decide, by decide⟩
  · exact ⟨{2,11,17,31,41,47}, by decide, by decide⟩
  · exact ⟨{2,17,31,41,59}, by decide, by decide⟩
  · exact ⟨{11,17,23,41,59}, by decide, by decide⟩
  · exact ⟨{5,11,17,31,41,47}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,41,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,31,41,47}, by decide, by decide⟩
  · exact ⟨{2,11,23,31,41,47}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,41,59}, by decide, by decide⟩
  · exact ⟨{11,17,23,47,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,41,59}, by decide, by decide⟩
  · exact ⟨{2,11,17,23,47,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,23,31,41,47}, by decide, by decide⟩
  · exact ⟨{2,17,23,31,41,47}, by decide, by decide⟩
  · exact ⟨{5,11,17,23,47,59}, by decide, by decide⟩
  · exact ⟨{5,11,41,47,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,17,23,47,59}, by decide, by decide⟩
  · exact ⟨{2,5,11,41,47,59}, by decide, by decide⟩
  · exact ⟨{2,5,17,23,31,41,47}, by decide, by decide⟩
  · exact ⟨{2,11,23,31,41,59}, by decide, by decide⟩
private def seed1 : Finset ℕ := {3,7,13,19,29,37,43,53,61}
private theorem seed1OK : Covers seed1 71 194 := by
  intro n hn hu
  interval_cases n
  · exact ⟨{3,7,13,19,29}, by decide, by decide⟩
  · exact ⟨{3,13,19,37}, by decide, by decide⟩
  · exact ⟨{7,29,37}, by decide, by decide⟩
  · exact ⟨{13,61}, by decide, by decide⟩
  · exact ⟨{13,19,43}, by decide, by decide⟩
  · exact ⟨{7,13,19,37}, by decide, by decide⟩
  · exact ⟨{3,13,61}, by decide, by decide⟩
  · exact ⟨{3,13,19,43}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,37}, by decide, by decide⟩
  · exact ⟨{37,43}, by decide, by decide⟩
  · exact ⟨{7,13,61}, by decide, by decide⟩
  · exact ⟨{7,13,19,43}, by decide, by decide⟩
  · exact ⟨{3,37,43}, by decide, by decide⟩
  · exact ⟨{3,7,13,61}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,43}, by decide, by decide⟩
  · exact ⟨{7,13,29,37}, by decide, by decide⟩
  · exact ⟨{7,37,43}, by decide, by decide⟩
  · exact ⟨{3,19,29,37}, by decide, by decide⟩
  · exact ⟨{3,7,13,29,37}, by decide, by decide⟩
  · exact ⟨{3,7,37,43}, by decide, by decide⟩
  · exact ⟨{19,29,43}, by decide, by decide⟩
  · exact ⟨{7,19,29,37}, by decide, by decide⟩
  · exact ⟨{13,37,43}, by decide, by decide⟩
  · exact ⟨{3,19,29,43}, by decide, by decide⟩
  · exact ⟨{3,7,19,29,37}, by decide, by decide⟩
  · exact ⟨{3,13,37,43}, by decide, by decide⟩
  · exact ⟨{7,37,53}, by decide, by decide⟩
  · exact ⟨{13,19,29,37}, by decide, by decide⟩
  · exact ⟨{19,37,43}, by decide, by decide⟩
  · exact ⟨{7,13,37,43}, by decide, by decide⟩
  · exact ⟨{3,13,19,29,37}, by decide, by decide⟩
  · exact ⟨{7,13,29,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,37,43}, by decide, by decide⟩
  · exact ⟨{13,19,29,43}, by decide, by decide⟩
  · exact ⟨{7,13,19,29,37}, by decide, by decide⟩
  · exact ⟨{7,19,37,43}, by decide, by decide⟩
  · exact ⟨{3,13,19,29,43}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,29,37}, by decide, by decide⟩
  · exact ⟨{3,7,19,37,43}, by decide, by decide⟩
  · exact ⟨{7,13,37,53}, by decide, by decide⟩
  · exact ⟨{7,13,19,29,43}, by decide, by decide⟩
  · exact ⟨{13,19,37,43}, by decide, by decide⟩
  · exact ⟨{3,7,13,37,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,29,43}, by decide, by decide⟩
  · exact ⟨{3,13,19,37,43}, by decide, by decide⟩
  · exact ⟨{7,29,37,43}, by decide, by decide⟩
  · exact ⟨{3,13,19,29,53}, by decide, by decide⟩
  · exact ⟨{7,13,37,61}, by decide, by decide⟩
  · exact ⟨{7,13,19,37,43}, by decide, by decide⟩
  · exact ⟨{3,19,37,61}, by decide, by decide⟩
  · exact ⟨{7,13,19,29,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,37,43}, by decide, by decide⟩
  · exact ⟨{19,43,61}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,29,53}, by decide, by decide⟩
  · exact ⟨{3,13,29,37,43}, by decide, by decide⟩
  · exact ⟨{7,29,37,53}, by decide, by decide⟩
  · exact ⟨{3,7,19,37,61}, by decide, by decide⟩
  · exact ⟨{19,29,37,43}, by decide, by decide⟩
  · exact ⟨{7,13,29,37,43}, by decide, by decide⟩
  · exact ⟨{13,19,37,61}, by decide, by decide⟩
  · exact ⟨{3,19,29,37,43}, by decide, by decide⟩
  · exact ⟨{3,7,13,29,37,43}, by decide, by decide⟩
  · exact ⟨{3,13,19,37,61}, by decide, by decide⟩
  · exact ⟨{7,29,37,61}, by decide, by decide⟩
  · exact ⟨{7,19,29,37,43}, by decide, by decide⟩
  · exact ⟨{13,19,43,61}, by decide, by decide⟩
  · exact ⟨{7,13,19,37,61}, by decide, by decide⟩
  · exact ⟨{3,7,19,29,37,43}, by decide, by decide⟩
  · exact ⟨{7,13,29,37,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,37,61}, by decide, by decide⟩
  · exact ⟨{13,19,29,37,43}, by decide, by decide⟩
  · exact ⟨{3,7,13,29,37,53}, by decide, by decide⟩
  · exact ⟨{7,13,19,43,61}, by decide, by decide⟩
  · exact ⟨{3,13,19,29,37,43}, by decide, by decide⟩
  · exact ⟨{7,19,29,37,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,43,61}, by decide, by decide⟩
  · exact ⟨{7,13,29,37,61}, by decide, by decide⟩
  · exact ⟨{7,13,19,29,37,43}, by decide, by decide⟩
  · exact ⟨{3,19,29,37,61}, by decide, by decide⟩
  · exact ⟨{3,7,13,29,37,61}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,29,37,43}, by decide, by decide⟩
  · exact ⟨{19,37,43,53}, by decide, by decide⟩
  · exact ⟨{7,19,29,37,61}, by decide, by decide⟩
  · exact ⟨{3,13,19,29,37,53}, by decide, by decide⟩
  · exact ⟨{3,19,37,43,53}, by decide, by decide⟩
  · exact ⟨{3,7,19,29,37,61}, by decide, by decide⟩
  · exact ⟨{13,19,29,43,53}, by decide, by decide⟩
  · exact ⟨{7,13,19,29,37,53}, by decide, by decide⟩
  · exact ⟨{13,19,29,37,61}, by decide, by decide⟩
  · exact ⟨{3,13,19,29,43,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,29,37,53}, by decide, by decide⟩
  · exact ⟨{3,13,19,29,37,61}, by decide, by decide⟩
  · exact ⟨{7,13,29,53,61}, by decide, by decide⟩
  · exact ⟨{7,13,19,29,43,53}, by decide, by decide⟩
  · exact ⟨{13,19,37,43,53}, by decide, by decide⟩
  · exact ⟨{7,13,19,29,37,61}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,29,43,53}, by decide, by decide⟩
  · exact ⟨{3,13,19,37,43,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,29,37,61}, by decide, by decide⟩
  · exact ⟨{3,7,19,37,43,61}, by decide, by decide⟩
  · exact ⟨{7,13,37,53,61}, by decide, by decide⟩
  · exact ⟨{7,13,19,37,43,53}, by decide, by decide⟩
  · exact ⟨{13,19,37,43,61}, by decide, by decide⟩
  · exact ⟨{3,7,13,37,53,61}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,37,43,53}, by decide, by decide⟩
  · exact ⟨{3,13,19,37,43,61}, by decide, by decide⟩
  · exact ⟨{7,29,37,43,61}, by decide, by decide⟩
  · exact ⟨{3,13,29,37,43,53}, by decide, by decide⟩
  · exact ⟨{3,19,43,53,61}, by decide, by decide⟩
  · exact ⟨{7,13,19,37,43,61}, by decide, by decide⟩
  · exact ⟨{19,29,37,43,53}, by decide, by decide⟩
  · exact ⟨{7,13,29,37,43,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,19,37,43,61}, by decide, by decide⟩
  · exact ⟨{3,19,29,37,43,53}, by decide, by decide⟩
  · exact ⟨{3,7,13,29,37,43,53}, by decide, by decide⟩
  · exact ⟨{3,13,29,37,43,61}, by decide, by decide⟩
  · exact ⟨{7,29,37,53,61}, by decide, by decide⟩
  · exact ⟨{7,19,29,37,43,53}, by decide, by decide⟩
  · exact ⟨{19,29,37,43,61}, by decide, by decide⟩
  · exact ⟨{7,13,29,37,43,61}, by decide, by decide⟩
  · exact ⟨{3,7,19,29,37,43,53}, by decide, by decide⟩
  · exact ⟨{3,19,29,37,43,61}, by decide, by decide⟩
  · exact ⟨{3,7,13,29,37,43,61}, by decide, by decide⟩
  · exact ⟨{13,19,29,37,43,53}, by decide, by decide⟩
private theorem small (n : ℕ) (hl : 28 ≤ n) (hu : n ≤ 70) : ∃ S T : Finset ℕ, Disjoint S T ∧ (∀ p ∈ S, p.Prime) ∧ (∀ p ∈ T, p.Prime) ∧ ∑ p ∈ S, p = n ∧ ∑ p ∈ T, p = n := by
  interval_cases n
  · exact ⟨{3,5,7,13}, {11,17}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,7,17}, {5,11,13}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,7,13}, {11,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{3,11,17}, {5,7,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,11,19}, {3,5,7,17}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,19}, {3,13,17}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,7,17}, {11,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,11,19}, {5,13,17}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,7,11,13}, {17,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,11,19}, {7,13,17}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,13,23}, {3,7,11,17}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,7,13,17}, {5,11,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,11,19}, {17,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,17,19}, {7,11,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,11,17}, {19,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,13,23}, {7,17,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,19,23}, {3,11,13,17}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,11,13,19}, {5,17,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,13,19}, {17,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,13,29}, {11,17,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,11,13,17}, {19,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{3,5,7,11,23}, {13,17,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,17,23}, {7,11,13,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,7,13,29}, {11,17,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{3,7,13,29}, {5,11,17,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,7,17,19}, {11,13,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{3,5,17,29}, {7,11,13,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,11,13,17}, {3,23,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,13,29}, {3,11,19,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{3,5,7,19,23}, {11,17,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,19,29}, {7,11,17,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,7,13,29}, {17,19,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{3,5,23,29}, {11,13,17,19}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,11,17,23}, {13,19,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,11,17,29}, {7,13,19,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,13,17,19}, {11,23,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,19,31}, {11,13,17,23}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,5,11,13,31}, {17,19,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,11,19,31}, {7,13,17,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,11,13,29}, {17,19,31}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,3,11,23,29}, {7,13,17,31}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,7,11,13,31}, {17,23,29}, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2,5,11,23,29}, {7,13,19,31}, by decide, by decide, by decide, by decide, by decide⟩

private theorem countEst (x : ℕ) (hx : 65536 ≤ x) : x ≤ (x.log2+1)*(x.primeCounting+1) := by
  have hp := Chebyshev.pi_ge x
  have xpos : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have h := (div_le_iff₀ (Real.log_pos xpos)).mp hp
  have hr : (x:ℝ)+1 ≤ 2^(x.log2+1) := by exact_mod_cast (Nat.lt_log2_self (n:=x))
  have hL := Real.log_le_log (by positivity : 0 < (x:ℝ)+1) hr
  rw [Real.log_pow] at hL
  have hM := Real.log_le_log (by linarith : 0 < (x:ℝ)) (by linarith : (x:ℝ) ≤ x+1)
  have hh := mul_le_mul_of_nonneg_left (hM.trans hL) (Nat.cast_nonneg (α:=ℝ) x.primeCounting)
  have hh' : (x:ℝ)*Real.log 2 ≤ ((x.log2+1:ℕ):ℝ)*((x.primeCounting+1:ℕ):ℝ)*Real.log 2 := by push_cast at *; nlinarith only [h, hL, hh]
  exact_mod_cast (le_of_mul_le_mul_right hh' (Real.log_pos (by norm_num)))
private theorem dyadic (t : ℕ) (ht : 16 ≤ t) : 216*(t+1)^2 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ 2]; nlinarith [Nat.mul_self_le_mul_self ht]
private theorem sumBound (s : Finset ℕ) (k : ℕ) : k*s.card ≤ (∑ i ∈ s, i)+k*k := by
  let a := s.filter (fun i => i < k)
  let b := s.filter (fun i => ¬ i < k)
  have h1 : a ⊆ Finset.range k := by intro i h; exact Finset.mem_range.mpr (Finset.mem_filter.mp h).2
  have h2 := Finset.card_le_card h1
  simp only [Finset.card_range] at h2
  have h3 : k*b.card ≤ ∑ i ∈ b, i := by
    simpa [Nat.mul_comm] using (Finset.sum_le_sum (s:=b) (f:=fun _ => k) (g:=id) (fun i hi => Nat.le_of_not_gt (Finset.mem_filter.mp hi).2))
  have h4 : (∑ i ∈ b, i) ≤ ∑ i ∈ s, i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hh : a.card+b.card = s.card := Finset.card_filter_add_card_filter_not _
  nlinarith only [Nat.mul_le_mul_left k h2, h3, h4, congrArg (k* ·) hh]
private theorem largeWidth (x : ℕ) (hx : 65536 ≤ x) (s : Finset ℕ) (hc : x.primeCounting ≤ 2*s.card+1602) : x+144 ≤ ∑ i ∈ s, i := by
  let d := x.log2+1
  have ht : 16 ≤ x.log2 := (Nat.le_log2 (by omega)).2 hx
  have h0 : 216*d^2 ≤ x := (dyadic _ ht).trans (Nat.log2_self_le (by omega))
  have h1 : x ≤ d*(2*s.card+1603) := (countEst x hx).trans (Nat.mul_le_mul_left _ (by omega))
  have hd : 17 ≤ d := by dsimp [d]; omega
  have h2 := sumBound s (8*d)
  nlinarith only [h0,h1,h2,Nat.mul_self_le_mul_self hd,Nat.mul_le_mul_left d hd]
private def color (p : ℕ) : Bool := Nat.testBit 339304155059786802408301394363859275383345617286552367534298070691818387701503482410247042850569199469072498394783609945081617161069427979371047283979907499741796503689921774984846320110449278249894948505071288840073088192946346304871272318661777859145669233457405708006034277129428819601979254574621469077197150907550197770041984057117226087459276948856479283701282572709908302435450442255273842195690329530942917207509831737353312955101714487063323258920654646101558405111944 p
private def Pack (c : Bool) (m u : ℕ) := ∃ s : Finset ℕ, (∀ p ∈ s, color p = c ∧ p ≤ m ∧ p.Prime) ∧ (∑ i ∈ s, i) = u ∧ Covers s 71 (u-71)
private theorem push {c : Bool} {m u p : ℕ} (h : Pack c m u) (hp : p.Prime := by norm_num) (hm : m < p := by decide) (hc : color p = c := by decide) (hw : p+71 ≤ u-71+1 := by decide) (hl : 71 ≤ u := by decide) : Pack c p (u+p) := by
  obtain ⟨s,hs,he,hv⟩ := h
  have hn : p ∉ s := fun h => by have := (hs _ h).2.1; omega
  refine ⟨insert p s,?_,?_,?_⟩
  · intro i hi; rcases Finset.mem_insert.mp hi with rfl|hi
    · exact ⟨hc,le_rfl,hp⟩
    · exact ⟨(hs _ hi).1,(hs _ hi).2.1.trans hm.le,(hs _ hi).2.2⟩
  · rw [Finset.sum_insert hn,he]; omega
  · have H := extend hv hn hw; convert H using 1; omega
private theorem seedPack0 : Pack false 59 236 := by
  refine ⟨seed0,by decide,by decide,?_⟩
  intro n hl hu; exact seed0OK n (by omega) (by omega)
private theorem pkg0_0 : Pack false 67 303 := push seedPack0
private theorem pkg0_1 : Pack false 73 376 := push pkg0_0
private theorem pkg0_2 : Pack false 83 459 := push pkg0_1
private theorem pkg0_3 : Pack false 97 556 := push pkg0_2
private theorem pkg0_4 : Pack false 103 659 := push pkg0_3
private theorem pkg0_5 : Pack false 109 768 := push pkg0_4
private theorem pkg0_6 : Pack false 127 895 := push pkg0_5
private theorem pkg0_7 : Pack false 137 1032 := push pkg0_6
private theorem pkg0_8 : Pack false 149 1181 := push pkg0_7
private theorem pkg0_9 : Pack false 157 1338 := push pkg0_8
private theorem pkg0_10 : Pack false 167 1505 := push pkg0_9
private theorem pkg0_11 : Pack false 179 1684 := push pkg0_10
private theorem pkg0_12 : Pack false 191 1875 := push pkg0_11
private theorem pkg0_13 : Pack false 197 2072 := push pkg0_12
private theorem pkg0_14 : Pack false 211 2283 := push pkg0_13
private theorem pkg0_15 : Pack false 227 2510 := push pkg0_14
private theorem pkg0_16 : Pack false 233 2743 := push pkg0_15
private theorem pkg0_17 : Pack false 241 2984 := push pkg0_16
private theorem pkg0_18 : Pack false 257 3241 := push pkg0_17
private theorem pkg0_19 : Pack false 269 3510 := push pkg0_18
private theorem pkg0_20 : Pack false 277 3787 := push pkg0_19
private theorem pkg0_21 : Pack false 283 4070 := push pkg0_20
private theorem pkg0_22 : Pack false 307 4377 := push pkg0_21
private theorem pkg0_23 : Pack false 313 4690 := push pkg0_22
private theorem pkg0_24 : Pack false 331 5021 := push pkg0_23
private theorem pkg0_25 : Pack false 347 5368 := push pkg0_24
private theorem pkg0_26 : Pack false 353 5721 := push pkg0_25
private theorem pkg0_27 : Pack false 367 6088 := push pkg0_26
private theorem pkg0_28 : Pack false 379 6467 := push pkg0_27
private theorem pkg0_29 : Pack false 389 6856 := push pkg0_28
private theorem pkg0_30 : Pack false 401 7257 := push pkg0_29
private theorem pkg0_31 : Pack false 419 7676 := push pkg0_30
private theorem pkg0_32 : Pack false 431 8107 := push pkg0_31
private theorem pkg0_33 : Pack false 439 8546 := push pkg0_32
private theorem pkg0_34 : Pack false 449 8995 := push pkg0_33
private theorem pkg0_35 : Pack false 461 9456 := push pkg0_34
private theorem pkg0_36 : Pack false 467 9923 := push pkg0_35
private theorem pkg0_37 : Pack false 487 10410 := push pkg0_36
private theorem pkg0_38 : Pack false 499 10909 := push pkg0_37
private theorem pkg0_39 : Pack false 509 11418 := push pkg0_38
private theorem pkg0_40 : Pack false 523 11941 := push pkg0_39
private theorem pkg0_41 : Pack false 547 12488 := push pkg0_40
private theorem pkg0_42 : Pack false 563 13051 := push pkg0_41
private theorem pkg0_43 : Pack false 571 13622 := push pkg0_42
private theorem pkg0_44 : Pack false 587 14209 := push pkg0_43
private theorem pkg0_45 : Pack false 599 14808 := push pkg0_44
private theorem pkg0_46 : Pack false 607 15415 := push pkg0_45
private theorem pkg0_47 : Pack false 617 16032 := push pkg0_46
private theorem pkg0_48 : Pack false 631 16663 := push pkg0_47
private theorem pkg0_49 : Pack false 643 17306 := push pkg0_48
private theorem pkg0_50 : Pack false 653 17959 := push pkg0_49
private theorem pkg0_51 : Pack false 661 18620 := push pkg0_50
private theorem pkg0_52 : Pack false 677 19297 := push pkg0_51
private theorem pkg0_53 : Pack false 691 19988 := push pkg0_52
private theorem pkg0_54 : Pack false 709 20697 := push pkg0_53
private theorem pkg0_55 : Pack false 727 21424 := push pkg0_54
private theorem pkg0_56 : Pack false 739 22163 := push pkg0_55
private theorem pkg0_57 : Pack false 751 22914 := push pkg0_56
private theorem pkg0_58 : Pack false 761 23675 := push pkg0_57
private theorem pkg0_59 : Pack false 773 24448 := push pkg0_58
private theorem pkg0_60 : Pack false 797 25245 := push pkg0_59
private theorem pkg0_61 : Pack false 811 26056 := push pkg0_60
private theorem pkg0_62 : Pack false 823 26879 := push pkg0_61
private theorem pkg0_63 : Pack false 829 27708 := push pkg0_62
private theorem pkg0_64 : Pack false 853 28561 := push pkg0_63
private theorem pkg0_65 : Pack false 859 29420 := push pkg0_64
private theorem pkg0_66 : Pack false 877 30297 := push pkg0_65
private theorem pkg0_67 : Pack false 883 31180 := push pkg0_66
private theorem pkg0_68 : Pack false 907 32087 := push pkg0_67
private theorem pkg0_69 : Pack false 919 33006 := push pkg0_68
private theorem pkg0_70 : Pack false 937 33943 := push pkg0_69
private theorem pkg0_71 : Pack false 947 34890 := push pkg0_70
private theorem pkg0_72 : Pack false 967 35857 := push pkg0_71
private theorem pkg0_73 : Pack false 977 36834 := push pkg0_72
private theorem pkg0_74 : Pack false 991 37825 := push pkg0_73
private theorem pkg0_75 : Pack false 1009 38834 := push pkg0_74
private theorem pkg0_76 : Pack false 1019 39853 := push pkg0_75
private theorem pkg0_77 : Pack false 1031 40884 := push pkg0_76
private theorem pkg0_78 : Pack false 1039 41923 := push pkg0_77
private theorem pkg0_79 : Pack false 1051 42974 := push pkg0_78
private theorem pkg0_80 : Pack false 1063 44037 := push pkg0_79
private theorem pkg0_81 : Pack false 1087 45124 := push pkg0_80
private theorem pkg0_82 : Pack false 1093 46217 := push pkg0_81
private theorem pkg0_83 : Pack false 1103 47320 := push pkg0_82
private theorem pkg0_84 : Pack false 1117 48437 := push pkg0_83
private theorem pkg0_85 : Pack false 1129 49566 := push pkg0_84
private theorem pkg0_86 : Pack false 1153 50719 := push pkg0_85
private theorem pkg0_87 : Pack false 1171 51890 := push pkg0_86
private theorem pkg0_88 : Pack false 1187 53077 := push pkg0_87
private theorem pkg0_89 : Pack false 1201 54278 := push pkg0_88
private theorem pkg0_90 : Pack false 1217 55495 := push pkg0_89
private theorem pkg0_91 : Pack false 1229 56724 := push pkg0_90
private theorem pkg0_92 : Pack false 1237 57961 := push pkg0_91
private theorem pkg0_93 : Pack false 1259 59220 := push pkg0_92
private theorem pkg0_94 : Pack false 1279 60499 := push pkg0_93
private theorem pkg0_95 : Pack false 1289 61788 := push pkg0_94
private theorem pkg0_96 : Pack false 1297 63085 := push pkg0_95
private theorem pkg0_97 : Pack false 1303 64388 := push pkg0_96
private theorem pkg0_98 : Pack false 1319 65707 := push pkg0_97
private theorem pkg0_99 : Pack false 1327 67034 := push pkg0_98
private theorem pkg0_100 : Pack false 1367 68401 := push pkg0_99
private theorem pkg0_101 : Pack false 1381 69782 := push pkg0_100
private theorem pkg0_102 : Pack false 1409 71191 := push pkg0_101
private theorem pkg0_103 : Pack false 1427 72618 := push pkg0_102
private theorem pkg0_104 : Pack false 1433 74051 := push pkg0_103
private theorem pkg0_105 : Pack false 1447 75498 := push pkg0_104
private theorem pkg0_106 : Pack false 1453 76951 := push pkg0_105
private theorem pkg0_107 : Pack false 1471 78422 := push pkg0_106
private theorem pkg0_108 : Pack false 1483 79905 := push pkg0_107
private theorem pkg0_109 : Pack false 1489 81394 := push pkg0_108
private theorem pkg0_110 : Pack false 1499 82893 := push pkg0_109
private theorem pkg0_111 : Pack false 1523 84416 := push pkg0_110
private theorem pkg0_112 : Pack false 1543 85959 := push pkg0_111
private theorem pkg0_113 : Pack false 1553 87512 := push pkg0_112
private theorem pkg0_114 : Pack false 1567 89079 := push pkg0_113
private theorem pkg0_115 : Pack false 1579 90658 := push pkg0_114
private theorem pkg0_116 : Pack false 1597 92255 := push pkg0_115
private theorem final0 : Pack false 1597 92255 := pkg0_116
private theorem seedPack1 : Pack true 61 265 := by
  refine ⟨seed1,by decide,by decide,?_⟩
  intro n hl hu; exact seed1OK n (by omega) (by omega)
private theorem pkg1_0 : Pack true 71 336 := push seedPack1
private theorem pkg1_1 : Pack true 79 415 := push pkg1_0
private theorem pkg1_2 : Pack true 89 504 := push pkg1_1
private theorem pkg1_3 : Pack true 101 605 := push pkg1_2
private theorem pkg1_4 : Pack true 107 712 := push pkg1_3
private theorem pkg1_5 : Pack true 113 825 := push pkg1_4
private theorem pkg1_6 : Pack true 131 956 := push pkg1_5
private theorem pkg1_7 : Pack true 139 1095 := push pkg1_6
private theorem pkg1_8 : Pack true 151 1246 := push pkg1_7
private theorem pkg1_9 : Pack true 163 1409 := push pkg1_8
private theorem pkg1_10 : Pack true 173 1582 := push pkg1_9
private theorem pkg1_11 : Pack true 181 1763 := push pkg1_10
private theorem pkg1_12 : Pack true 193 1956 := push pkg1_11
private theorem pkg1_13 : Pack true 199 2155 := push pkg1_12
private theorem pkg1_14 : Pack true 223 2378 := push pkg1_13
private theorem pkg1_15 : Pack true 229 2607 := push pkg1_14
private theorem pkg1_16 : Pack true 239 2846 := push pkg1_15
private theorem pkg1_17 : Pack true 251 3097 := push pkg1_16
private theorem pkg1_18 : Pack true 263 3360 := push pkg1_17
private theorem pkg1_19 : Pack true 271 3631 := push pkg1_18
private theorem pkg1_20 : Pack true 281 3912 := push pkg1_19
private theorem pkg1_21 : Pack true 293 4205 := push pkg1_20
private theorem pkg1_22 : Pack true 311 4516 := push pkg1_21
private theorem pkg1_23 : Pack true 317 4833 := push pkg1_22
private theorem pkg1_24 : Pack true 337 5170 := push pkg1_23
private theorem pkg1_25 : Pack true 349 5519 := push pkg1_24
private theorem pkg1_26 : Pack true 359 5878 := push pkg1_25
private theorem pkg1_27 : Pack true 373 6251 := push pkg1_26
private theorem pkg1_28 : Pack true 383 6634 := push pkg1_27
private theorem pkg1_29 : Pack true 397 7031 := push pkg1_28
private theorem pkg1_30 : Pack true 409 7440 := push pkg1_29
private theorem pkg1_31 : Pack true 421 7861 := push pkg1_30
private theorem pkg1_32 : Pack true 433 8294 := push pkg1_31
private theorem pkg1_33 : Pack true 443 8737 := push pkg1_32
private theorem pkg1_34 : Pack true 457 9194 := push pkg1_33
private theorem pkg1_35 : Pack true 463 9657 := push pkg1_34
private theorem pkg1_36 : Pack true 479 10136 := push pkg1_35
private theorem pkg1_37 : Pack true 491 10627 := push pkg1_36
private theorem pkg1_38 : Pack true 503 11130 := push pkg1_37
private theorem pkg1_39 : Pack true 521 11651 := push pkg1_38
private theorem pkg1_40 : Pack true 541 12192 := push pkg1_39
private theorem pkg1_41 : Pack true 557 12749 := push pkg1_40
private theorem pkg1_42 : Pack true 569 13318 := push pkg1_41
private theorem pkg1_43 : Pack true 577 13895 := push pkg1_42
private theorem pkg1_44 : Pack true 593 14488 := push pkg1_43
private theorem pkg1_45 : Pack true 601 15089 := push pkg1_44
private theorem pkg1_46 : Pack true 613 15702 := push pkg1_45
private theorem pkg1_47 : Pack true 619 16321 := push pkg1_46
private theorem pkg1_48 : Pack true 641 16962 := push pkg1_47
private theorem pkg1_49 : Pack true 647 17609 := push pkg1_48
private theorem pkg1_50 : Pack true 659 18268 := push pkg1_49
private theorem pkg1_51 : Pack true 673 18941 := push pkg1_50
private theorem pkg1_52 : Pack true 683 19624 := push pkg1_51
private theorem pkg1_53 : Pack true 701 20325 := push pkg1_52
private theorem pkg1_54 : Pack true 719 21044 := push pkg1_53
private theorem pkg1_55 : Pack true 733 21777 := push pkg1_54
private theorem pkg1_56 : Pack true 743 22520 := push pkg1_55
private theorem pkg1_57 : Pack true 757 23277 := push pkg1_56
private theorem pkg1_58 : Pack true 769 24046 := push pkg1_57
private theorem pkg1_59 : Pack true 787 24833 := push pkg1_58
private theorem pkg1_60 : Pack true 809 25642 := push pkg1_59
private theorem pkg1_61 : Pack true 821 26463 := push pkg1_60
private theorem pkg1_62 : Pack true 827 27290 := push pkg1_61
private theorem pkg1_63 : Pack true 839 28129 := push pkg1_62
private theorem pkg1_64 : Pack true 857 28986 := push pkg1_63
private theorem pkg1_65 : Pack true 863 29849 := push pkg1_64
private theorem pkg1_66 : Pack true 881 30730 := push pkg1_65
private theorem pkg1_67 : Pack true 887 31617 := push pkg1_66
private theorem pkg1_68 : Pack true 911 32528 := push pkg1_67
private theorem pkg1_69 : Pack true 929 33457 := push pkg1_68
private theorem pkg1_70 : Pack true 941 34398 := push pkg1_69
private theorem pkg1_71 : Pack true 953 35351 := push pkg1_70
private theorem pkg1_72 : Pack true 971 36322 := push pkg1_71
private theorem pkg1_73 : Pack true 983 37305 := push pkg1_72
private theorem pkg1_74 : Pack true 997 38302 := push pkg1_73
private theorem pkg1_75 : Pack true 1013 39315 := push pkg1_74
private theorem pkg1_76 : Pack true 1021 40336 := push pkg1_75
private theorem pkg1_77 : Pack true 1033 41369 := push pkg1_76
private theorem pkg1_78 : Pack true 1049 42418 := push pkg1_77
private theorem pkg1_79 : Pack true 1061 43479 := push pkg1_78
private theorem pkg1_80 : Pack true 1069 44548 := push pkg1_79
private theorem pkg1_81 : Pack true 1091 45639 := push pkg1_80
private theorem pkg1_82 : Pack true 1097 46736 := push pkg1_81
private theorem pkg1_83 : Pack true 1109 47845 := push pkg1_82
private theorem pkg1_84 : Pack true 1123 48968 := push pkg1_83
private theorem pkg1_85 : Pack true 1151 50119 := push pkg1_84
private theorem pkg1_86 : Pack true 1163 51282 := push pkg1_85
private theorem pkg1_87 : Pack true 1181 52463 := push pkg1_86
private theorem pkg1_88 : Pack true 1193 53656 := push pkg1_87
private theorem pkg1_89 : Pack true 1213 54869 := push pkg1_88
private theorem pkg1_90 : Pack true 1223 56092 := push pkg1_89
private theorem pkg1_91 : Pack true 1231 57323 := push pkg1_90
private theorem pkg1_92 : Pack true 1249 58572 := push pkg1_91
private theorem pkg1_93 : Pack true 1277 59849 := push pkg1_92
private theorem pkg1_94 : Pack true 1283 61132 := push pkg1_93
private theorem pkg1_95 : Pack true 1291 62423 := push pkg1_94
private theorem pkg1_96 : Pack true 1301 63724 := push pkg1_95
private theorem pkg1_97 : Pack true 1307 65031 := push pkg1_96
private theorem pkg1_98 : Pack true 1321 66352 := push pkg1_97
private theorem pkg1_99 : Pack true 1361 67713 := push pkg1_98
private theorem pkg1_100 : Pack true 1373 69086 := push pkg1_99
private theorem pkg1_101 : Pack true 1399 70485 := push pkg1_100
private theorem pkg1_102 : Pack true 1423 71908 := push pkg1_101
private theorem pkg1_103 : Pack true 1429 73337 := push pkg1_102
private theorem pkg1_104 : Pack true 1439 74776 := push pkg1_103
private theorem pkg1_105 : Pack true 1451 76227 := push pkg1_104
private theorem pkg1_106 : Pack true 1459 77686 := push pkg1_105
private theorem pkg1_107 : Pack true 1481 79167 := push pkg1_106
private theorem pkg1_108 : Pack true 1487 80654 := push pkg1_107
private theorem pkg1_109 : Pack true 1493 82147 := push pkg1_108
private theorem pkg1_110 : Pack true 1511 83658 := push pkg1_109
private theorem pkg1_111 : Pack true 1531 85189 := push pkg1_110
private theorem pkg1_112 : Pack true 1549 86738 := push pkg1_111
private theorem pkg1_113 : Pack true 1559 88297 := push pkg1_112
private theorem pkg1_114 : Pack true 1571 89868 := push pkg1_113
private theorem pkg1_115 : Pack true 1583 91451 := push pkg1_114
private theorem final1 : Pack true 1583 91451 := pkg1_115
private def Good (x : ℕ) (s : Finset ℕ) :=
  (∀ p ∈ s, p ≤ x ∧ p.Prime) ∧ x.primeCounting ≤ 2*s.card+1602 ∧ 65700 ≤ ∑ i ∈ s, i ∧ Covers s 71 ((∑ i ∈ s, i)-71)
private theorem baseOK : ∃ s t, Good 1600 s ∧ Good 1600 t ∧ Disjoint s t ∧ (1600:ℕ).primeCounting ≤ s.card+t.card+1601 := by
  obtain ⟨s,hs,es,vs⟩ := final0
  obtain ⟨t,ht,et,vt⟩ := final1
  have cnt : (1600:ℕ).primeCounting ≤ 1601 := Nat.count_le _
  refine ⟨s,t,⟨?_,by omega,by omega,?_⟩,⟨?_,by omega,by omega,?_⟩,?_,by omega⟩
  · intro p h; have := hs p h; exact ⟨by omega,this.2.2⟩
  · rwa [es]
  · intro p h; have := ht p h; exact ⟨by omega,this.2.2⟩
  · rwa [et]
  · refine Finset.disjoint_left.mpr (fun {p} hp hq => ?_); have := (hs p hp).1; have := (ht p hq).1; grind
private def Inv (x : ℕ) := ∃ s t, Good x s ∧ Good x t ∧ Disjoint s t ∧ x.primeCounting ≤ s.card+t.card+1601
private theorem addSide {x : ℕ} {s t : Finset ℕ} (hs : Good x s) (ht : Good x t) (hd : Disjoint s t) (hb : x.primeCounting ≤ s.card+t.card+1601) (hle : s.card ≤ t.card) (hp : (x+1).Prime) (he : (x+1).primeCounting = x.primeCounting+1) : Inv (x+1) := by
  obtain ⟨hs1,hs2,hs3,hs4⟩ := hs
  obtain ⟨ht1,ht2,ht3,ht4⟩ := ht
  have hn : x+1 ∉ s := fun h => by have := (hs1 _ h).1; omega
  have hm : x+1 ∉ t := fun h => by have := (ht1 _ h).1; omega
  have hw : x+142 ≤ ∑ i ∈ s, i := by
    by_cases hx : x < 65536
    · omega
    · have := largeWidth x (by omega) s hs2; omega
  have hcov := extend hs4 hn (show x+1+71 ≤ ((∑ i ∈ s, i)-71)+1 by omega)
  refine ⟨insert (x+1) s,t,⟨?_,?_,?_,?_⟩,⟨?_,?_,ht3,ht4⟩,?_,?_⟩
  · intro p h; rcases Finset.mem_insert.mp h with rfl|hh
    · exact ⟨le_rfl,hp⟩
    · exact ⟨(hs1 _ hh).1.trans (by omega),(hs1 _ hh).2⟩
  · rw [Finset.card_insert_of_notMem hn,he]; omega
  · rw [Finset.sum_insert hn]; omega
  · rw [Finset.sum_insert hn]; convert hcov using 1 <;> omega
  · intro p h; exact ⟨(ht1 _ h).1.trans (by omega),(ht1 _ h).2⟩
  · omega
  · exact Finset.disjoint_insert_left.mpr ⟨hm,hd⟩
  · rw [Finset.card_insert_of_notMem hn,he]; omega
private theorem succInv {x : ℕ} (h : Inv x) : Inv (x+1) := by
  obtain ⟨s,t,hs,ht,hd,hb⟩ := h
  have eqn := Nat.primesLE_succ x
  by_cases hp : (x+1).Prime
  · simp only [if_pos hp] at eqn
    have he := congrArg Finset.card eqn
    rw [Nat.primesLE_card_eq_primeCounting,Finset.card_insert_of_notMem (Nat.notMem_primesLE x),Nat.primesLE_card_eq_primeCounting] at he
    rcases le_total s.card t.card with h|h
    · exact addSide hs ht hd hb h hp he
    · exact addSide ht hs hd.symm (by omega) h hp he
  · simp only [if_neg hp] at eqn
    have he := congrArg Finset.card eqn
    simp only [Nat.primesLE_card_eq_primeCounting] at he
    have carry : ∀ a, Good x a → Good (x+1) a := by
      rintro a ⟨ha,hb,hc,hd⟩
      exact ⟨fun p h => ⟨(ha _ h).1.trans (by omega),(ha _ h).2⟩, by omega,hc,hd⟩
    exact ⟨s,t,carry _ hs,carry _ ht,hd,by omega⟩
private theorem solve (h0 : Inv 1600) (n : ℕ) (hn : 27 < n) : ∃ S T : Finset ℕ, Disjoint S T ∧ (∀ p ∈ S, p.Prime) ∧ (∀ p ∈ T, p.Prime) ∧ ∑ p ∈ S, p = n ∧ ∑ p ∈ T, p = n := by
  by_cases hl : n ≤ 70
  · exact small n hn hl
  let x := n+65536
  have hx : 1600 ≤ x := by dsimp [x]; omega
  have hh : Inv x := Nat.le_induction h0 (fun _ _ ih => succInv ih) x hx
  obtain ⟨s,t,hs,ht,hd,_⟩ := hh
  have pick : ∀ a, Good x a → ∃ u ⊆ a, ∑ i ∈ u, i = n := by
    rintro a ⟨_,hc,_,hv⟩
    have hw := largeWidth x (by dsimp [x]; omega) a hc
    apply hv n (by omega); dsimp [x] at hw; omega
  obtain ⟨u,hu,eu⟩ := pick _ hs
  obtain ⟨v,hv,ev⟩ := pick _ ht
  exact ⟨u,v,hd.mono hu hv,fun _ h => (hs.1 _ (hu h)).2,fun _ h => (ht.1 _ (hv h)).2,eu,ev⟩
end A382871

theorem OMA.solution : type_of% @OMA.S_oeis_a382871.main := A382871.solve A382871.baseOK
