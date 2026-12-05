import OMAStatements.S_arxiv_2508_04396

open OMA.S_arxiv_2508_04396

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_04396.main := by
  intro n r ⟨⟨m, hm_le, hinc, hdec⟩, hsym⟩ i j hij hjn
  constructor
  · intro hsum
    by_cases hjm : j ≤ m
    · exact hinc i j hij hjm
    · have h1 : r i ≤ r (n - 1 - i) := (hsym i (by omega)).1
      have h2 : r (n - 1 - i) ≤ r j := hdec j (n - 1 - i) (by omega) (by omega) (by omega)
      exact le_trans h1 h2
  · intro hsum
    by_cases hmi : m ≤ i
    · exact hdec i j hmi hij hjn
    · set k := n - j
      have hk1 : r (n - k) ≤ r (k + 1) := (hsym k (by omega)).2
      have hnk : n - k = j := by omega
      rw [hnk] at hk1
      have hk2 : r (k + 1) ≤ r i := hinc (k + 1) i (by omega) (by omega)
      exact le_trans hk1 hk2
