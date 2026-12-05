import OMAReductions.R_oeis_a039799_R1

open OMA.S_oeis_a039799

private lemma mem_pairSums {s : Finset ℕ} {a b m : ℕ} (ha : a ∈ s) (hb : b ∈ s)
    (hlt : a < b) (hsum : a + b = m) : m ∈ pairSums s := by
  unfold pairSums
  exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hlt⟩, hsum⟩

theorem OMA.solution : OMA.R_oeis_a039799_R1.H1 := by
  intro n hn
  set ground : Finset ℕ := Finset.Icc 1 n
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · -- Case n even, n ≥ 14
    let s : Finset ℕ := ground.filter fun k =>
      k = 2 ∨ k = 3 ∨ k = n - 3 ∨ k = n - 2 ∨ (6 ≤ k ∧ k ≤ n - 4 ∧ k % 2 = 0)
    have hs_sub : s ⊆ ground := Finset.filter_subset _ _
    have hmem_s : ∀ k, k ∈ s ↔
        k = 2 ∨ k = 3 ∨ k = n - 3 ∨ k = n - 2 ∨ (6 ≤ k ∧ k ≤ n - 4 ∧ k % 2 = 0) := by
      intro k
      simp only [s, ground, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨by omega, h⟩
    have hmem_t : ∀ k, k ∈ ground \ s ↔
        1 ≤ k ∧ k ≤ n ∧ ¬ (k = 2 ∨ k = 3 ∨ k = n - 3 ∨ k = n - 2 ∨ (6 ≤ k ∧ k ≤ n - 4 ∧ k % 2 = 0)) := by
      intro k
      simp only [Finset.mem_sdiff, ground, Finset.mem_Icc, hmem_s]
      tauto
    have hinter : pairSums s ∩ pairSums (ground \ s) = insert 5 (Finset.Icc 8 (2 * n - 5)) := by
      ext m
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_Icc]
      constructor
      · rintro ⟨hmS, _⟩
        simp only [pairSums, Finset.mem_image, Finset.mem_filter] at hmS
        rcases hmS with ⟨⟨a, b⟩, ⟨hab, hlt⟩, rfl⟩
        have ha : a ∈ s := (Finset.mem_product.mp hab).1
        have hb : b ∈ s := (Finset.mem_product.mp hab).2
        rw [hmem_s] at ha hb
        omega
      · intro hm
        refine ⟨?_, ?_⟩
        · -- m ∈ pairSums s
          rcases hm with rfl | ⟨hm8, hmhi⟩
          · exact mem_pairSums ((hmem_s 2).mpr (by omega)) ((hmem_s 3).mpr (by omega)) (by omega) rfl
          · by_cases h1 : m ≤ n - 2
            · rcases Nat.mod_two_eq_zero_or_one m with hme | hmo
              · exact mem_pairSums ((hmem_s 2).mpr (by omega)) ((hmem_s (m - 2)).mpr (by omega)) (by omega) (by omega)
              · exact mem_pairSums ((hmem_s 3).mpr (by omega)) ((hmem_s (m - 3)).mpr (by omega)) (by omega) (by omega)
            · by_cases h2 : m = n - 1
              · exact mem_pairSums ((hmem_s 3).mpr (by omega)) ((hmem_s (n - 4)).mpr (by omega)) (by omega) (by omega)
              · by_cases h3 : m = n
                · exact mem_pairSums ((hmem_s 2).mpr (by omega)) ((hmem_s (n - 2)).mpr (by omega)) (by omega) (by omega)
                · by_cases h4 : m = n + 1
                  · exact mem_pairSums ((hmem_s 3).mpr (by omega)) ((hmem_s (n - 2)).mpr (by omega)) (by omega) (by omega)
                  · by_cases h5 : m = n + 2
                    · exact mem_pairSums ((hmem_s 6).mpr (by omega)) ((hmem_s (n - 4)).mpr (by omega)) (by omega) (by omega)
                    · by_cases h6 : m = 2 * n - 5
                      · exact mem_pairSums ((hmem_s (n - 3)).mpr (by omega)) ((hmem_s (n - 2)).mpr (by omega)) (by omega) (by omega)
                      · rcases Nat.mod_two_eq_zero_or_one m with hme | hmo
                        · exact mem_pairSums ((hmem_s (m - (n - 2))).mpr (by omega)) ((hmem_s (n - 2)).mpr (by omega)) (by omega) (by omega)
                        · exact mem_pairSums ((hmem_s (m - (n - 3))).mpr (by omega)) ((hmem_s (n - 3)).mpr (by omega)) (by omega) (by omega)
        · -- m ∈ pairSums (ground \ s)
          rcases hm with rfl | ⟨hm8, hmhi⟩
          · exact mem_pairSums ((hmem_t 1).mpr (by omega)) ((hmem_t 4).mpr (by omega)) (by omega) rfl
          · by_cases h1 : m ≤ n - 4
            · rcases Nat.mod_two_eq_zero_or_one m with hme | hmo
              · exact mem_pairSums ((hmem_t 1).mpr (by omega)) ((hmem_t (m - 1)).mpr (by omega)) (by omega) (by omega)
              · exact mem_pairSums ((hmem_t 4).mpr (by omega)) ((hmem_t (m - 4)).mpr (by omega)) (by omega) (by omega)
            · by_cases h2 : m = n - 3
              · exact mem_pairSums ((hmem_t 4).mpr (by omega)) ((hmem_t (n - 7)).mpr (by omega)) (by omega) (by omega)
              · by_cases h3 : m = n - 2
                · exact mem_pairSums ((hmem_t 5).mpr (by omega)) ((hmem_t (n - 7)).mpr (by omega)) (by omega) (by omega)
                · by_cases h4 : m = n - 1
                  · exact mem_pairSums ((hmem_t 4).mpr (by omega)) ((hmem_t (n - 5)).mpr (by omega)) (by omega) (by omega)
                  · by_cases h5 : m = n
                    · exact mem_pairSums ((hmem_t 1).mpr (by omega)) ((hmem_t (n - 1)).mpr (by omega)) (by omega) (by omega)
                    · by_cases h6 : m = n + 1
                      · exact mem_pairSums ((hmem_t 1).mpr (by omega)) ((hmem_t n).mpr (by omega)) (by omega) (by omega)
                      · by_cases h7 : m = n + 2
                        · exact mem_pairSums ((hmem_t 7).mpr (by omega)) ((hmem_t (n - 5)).mpr (by omega)) (by omega) (by omega)
                        · by_cases h8 : m = n + 3
                          · exact mem_pairSums ((hmem_t 4).mpr (by omega)) ((hmem_t (n - 1)).mpr (by omega)) (by omega) (by omega)
                          · by_cases h9 : m = n + 4
                            · exact mem_pairSums ((hmem_t 4).mpr (by omega)) ((hmem_t n).mpr (by omega)) (by omega) (by omega)
                            · by_cases h10 : m = n + 5
                              · exact mem_pairSums ((hmem_t 5).mpr (by omega)) ((hmem_t n).mpr (by omega)) (by omega) (by omega)
                              · rcases Nat.mod_two_eq_zero_or_one m with hme | hmo
                                · exact mem_pairSums ((hmem_t (m - (n - 1))).mpr (by omega)) ((hmem_t (n - 1)).mpr (by omega)) (by omega) (by omega)
                                · exact mem_pairSums ((hmem_t (m - n)).mpr (by omega)) ((hmem_t n).mpr (by omega)) (by omega) (by omega)
    refine ⟨s, hs_sub, ?_⟩
    rw [hinter, Finset.card_insert_of_notMem (by simp), Nat.card_Icc]
    omega
  · -- Case n odd, n ≥ 15
    have hn15 : 15 ≤ n := by omega
    let s : Finset ℕ := ground.filter fun k =>
      k = 2 ∨ k = 3 ∨ k = n - 2 ∨ k = n - 1 ∨ (6 ≤ k ∧ k ≤ n - 5 ∧ k % 2 = 0)
    have hs_sub : s ⊆ ground := Finset.filter_subset _ _
    have hmem_s : ∀ k, k ∈ s ↔
        k = 2 ∨ k = 3 ∨ k = n - 2 ∨ k = n - 1 ∨ (6 ≤ k ∧ k ≤ n - 5 ∧ k % 2 = 0) := by
      intro k
      simp only [s, ground, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨by omega, h⟩
    have hmem_t : ∀ k, k ∈ ground \ s ↔
        1 ≤ k ∧ k ≤ n ∧ ¬ (k = 2 ∨ k = 3 ∨ k = n - 2 ∨ k = n - 1 ∨ (6 ≤ k ∧ k ≤ n - 5 ∧ k % 2 = 0)) := by
      intro k
      simp only [Finset.mem_sdiff, ground, Finset.mem_Icc, hmem_s]
      tauto
    have hinter : pairSums s ∩ pairSums (ground \ s) =
        insert 5 (insert (2 * n - 3) (Finset.Icc 8 (2 * n - 6))) := by
      ext m
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_Icc]
      constructor
      · rintro ⟨hmS, _⟩
        simp only [pairSums, Finset.mem_image, Finset.mem_filter] at hmS
        rcases hmS with ⟨⟨a, b⟩, ⟨hab, hlt⟩, rfl⟩
        have ha : a ∈ s := (Finset.mem_product.mp hab).1
        have hb : b ∈ s := (Finset.mem_product.mp hab).2
        rw [hmem_s] at ha hb
        omega
      · intro hm
        refine ⟨?_, ?_⟩
        · -- m ∈ pairSums s
          rcases hm with rfl | rfl | ⟨hm8, hmhi⟩
          · exact mem_pairSums ((hmem_s 2).mpr (by omega)) ((hmem_s 3).mpr (by omega)) (by omega) rfl
          · exact mem_pairSums ((hmem_s (n - 2)).mpr (by omega)) ((hmem_s (n - 1)).mpr (by omega)) (by omega) (by omega)
          · by_cases h1 : m ≤ n - 3
            · rcases Nat.mod_two_eq_zero_or_one m with hme | hmo
              · exact mem_pairSums ((hmem_s 2).mpr (by omega)) ((hmem_s (m - 2)).mpr (by omega)) (by omega) (by omega)
              · exact mem_pairSums ((hmem_s 3).mpr (by omega)) ((hmem_s (m - 3)).mpr (by omega)) (by omega) (by omega)
            · by_cases h2 : m = n - 2
              · exact mem_pairSums ((hmem_s 3).mpr (by omega)) ((hmem_s (n - 5)).mpr (by omega)) (by omega) (by omega)
              · by_cases h3 : m = n - 1
                · exact mem_pairSums ((hmem_s 6).mpr (by omega)) ((hmem_s (n - 7)).mpr (by omega)) (by omega) (by omega)
                · by_cases h4 : m = n
                  · exact mem_pairSums ((hmem_s 2).mpr (by omega)) ((hmem_s (n - 2)).mpr (by omega)) (by omega) (by omega)
                  · by_cases h5 : m = n + 1
                    · exact mem_pairSums ((hmem_s 2).mpr (by omega)) ((hmem_s (n - 1)).mpr (by omega)) (by omega) (by omega)
                    · by_cases h6 : m = n + 2
                      · exact mem_pairSums ((hmem_s 3).mpr (by omega)) ((hmem_s (n - 1)).mpr (by omega)) (by omega) (by omega)
                      · by_cases h7 : m = n + 3
                        · exact mem_pairSums ((hmem_s 8).mpr (by omega)) ((hmem_s (n - 5)).mpr (by omega)) (by omega) (by omega)
                        · rcases Nat.mod_two_eq_zero_or_one m with hme | hmo
                          · exact mem_pairSums ((hmem_s (m - (n - 1))).mpr (by omega)) ((hmem_s (n - 1)).mpr (by omega)) (by omega) (by omega)
                          · exact mem_pairSums ((hmem_s (m - (n - 2))).mpr (by omega)) ((hmem_s (n - 2)).mpr (by omega)) (by omega) (by omega)
        · -- m ∈ pairSums (ground \ s)
          rcases hm with rfl | rfl | ⟨hm8, hmhi⟩
          · exact mem_pairSums ((hmem_t 1).mpr (by omega)) ((hmem_t 4).mpr (by omega)) (by omega) rfl
          · exact mem_pairSums ((hmem_t (n - 3)).mpr (by omega)) ((hmem_t n).mpr (by omega)) (by omega) (by omega)
          · by_cases h1 : m ≤ n - 5
            · rcases Nat.mod_two_eq_zero_or_one m with hme | hmo
              · exact mem_pairSums ((hmem_t 1).mpr (by omega)) ((hmem_t (m - 1)).mpr (by omega)) (by omega) (by omega)
              · exact mem_pairSums ((hmem_t 4).mpr (by omega)) ((hmem_t (m - 4)).mpr (by omega)) (by omega) (by omega)
            · by_cases h2 : m = n - 4
              · exact mem_pairSums ((hmem_t 4).mpr (by omega)) ((hmem_t (n - 8)).mpr (by omega)) (by omega) (by omega)
              · by_cases h3 : m = n - 3
                · exact mem_pairSums ((hmem_t 1).mpr (by omega)) ((hmem_t (n - 4)).mpr (by omega)) (by omega) (by omega)
                · by_cases h4 : m = n - 2
                  · exact mem_pairSums ((hmem_t 4).mpr (by omega)) ((hmem_t (n - 6)).mpr (by omega)) (by omega) (by omega)
                  · by_cases h5 : m = n - 1
                    · exact mem_pairSums ((hmem_t 5).mpr (by omega)) ((hmem_t (n - 6)).mpr (by omega)) (by omega) (by omega)
                    · by_cases h6 : m = n
                      · exact mem_pairSums ((hmem_t 4).mpr (by omega)) ((hmem_t (n - 4)).mpr (by omega)) (by omega) (by omega)
                      · by_cases h7 : m = n + 1
                        · exact mem_pairSums ((hmem_t 1).mpr (by omega)) ((hmem_t n).mpr (by omega)) (by omega) (by omega)
                        · by_cases h8 : m = n + 2
                          · exact mem_pairSums ((hmem_t 5).mpr (by omega)) ((hmem_t (n - 3)).mpr (by omega)) (by omega) (by omega)
                          · by_cases h9 : m = n + 3
                            · exact mem_pairSums ((hmem_t 7).mpr (by omega)) ((hmem_t (n - 4)).mpr (by omega)) (by omega) (by omega)
                            · by_cases h10 : m = n + 4
                              · exact mem_pairSums ((hmem_t 4).mpr (by omega)) ((hmem_t n).mpr (by omega)) (by omega) (by omega)
                              · by_cases h11 : m = n + 5
                                · exact mem_pairSums ((hmem_t 5).mpr (by omega)) ((hmem_t n).mpr (by omega)) (by omega) (by omega)
                                · rcases Nat.mod_two_eq_zero_or_one m with hme | hmo
                                  · exact mem_pairSums ((hmem_t (m - n)).mpr (by omega)) ((hmem_t n).mpr (by omega)) (by omega) (by omega)
                                  · exact mem_pairSums ((hmem_t (m - (n - 3))).mpr (by omega)) ((hmem_t (n - 3)).mpr (by omega)) (by omega) (by omega)
    refine ⟨s, hs_sub, ?_⟩
    rw [hinter, Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Nat.card_Icc]
    omega
