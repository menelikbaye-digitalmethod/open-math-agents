import OMAStatements.S_oeis_a086140

open OMA.S_oeis_a086140

private theorem residues {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    p % 2 = 1 ∧ p % 3 ≠ 0 := by
  refine ⟨hp.eq_two_or_odd.resolve_left (by omega), ?_⟩
  intro hzero
  have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hzero)
  omega

private theorem three {p a b c : ℕ} (ha : p < a) (hab : a < b) (hbc : b < c)
    (hc : c < p + 12)
    (hall : ∀ q, p < q → q < p + 12 → q.Prime → q = a ∨ q = b ∨ q = c) :
    ((Finset.Ioo p (p + 12)).filter Nat.Prime).card = 3 ↔ a.Prime ∧ b.Prime ∧ c.Prime := by
  let s := (Finset.Ioo p (p + 12)).filter Nat.Prime
  let t : Finset ℕ := {a, b, c}
  have sub : s ⊆ t := by
    intro q hq
    obtain ⟨⟨h1, h2⟩, h3⟩ := (by simpa [s] using hq : (p < q ∧ q < p + 12) ∧ q.Prime)
    simpa [t] using hall q h1 h2 h3
  have ht : t.card = 3 := by simp [t, ne_of_lt hab, ne_of_lt hbc, ne_of_lt (hab.trans hbc)]
  change s.card = 3 ↔ _
  rw [← ht]
  constructor
  · intro h
    have e := Finset.eq_of_subset_of_card_le sub h.ge
    have mem (x : ℕ) (hx : x ∈ t) : x.Prime := (Finset.mem_filter.mp (e ▸ hx : x ∈ s)).2
    exact ⟨mem _ (by simp [t]), mem _ (by simp [t]), mem _ (by simp [t])⟩
  · rintro ⟨h1, h2, h3⟩
    congr 1
    apply Finset.Subset.antisymm sub
    intro x hx
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [s, *, Finset.mem_Ioo] <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a086140.main := by
  ext p
  simp only [a086140, a022006, a022007, Set.mem_union, Set.mem_setOf_eq]
  by_cases small : p ≤ 3
  · interval_cases p <;> decide
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _ ∧ _ ∧ _)
  by_cases hp : p.Prime
  · have ⟨hodd, hmod⟩ := residues hp (by omega)
    by_cases hr : p % 3 = 1
    · have hall (q : ℕ) (h1 : p < q) (h2 : q < p + 12) (hq : q.Prime) :
          q = p + 4 ∨ q = p + 6 ∨ q = p + 10 := by
        have ⟨hq1, hq2⟩ := residues hq (by omega)
        omega
      have h := three (by omega) (by omega) (by omega) (by omega) hall
      have hn : ¬ (p + 2).Prime := by
        intro hpr
        have := (residues hpr (by omega)).2
        omega
      tauto
    · have hall (q : ℕ) (h1 : p < q) (h2 : q < p + 12) (hq : q.Prime) :
          q = p + 2 ∨ q = p + 6 ∨ q = p + 8 := by
        have ⟨hq1, hq2⟩ := residues hq (by omega)
        omega
      have h := three (by omega) (by omega) (by omega) (by omega) hall
      have hn : ¬ (p + 4).Prime := by
        intro hpr
        have := (residues hpr (by omega)).2
        omega
      tauto
  · tauto
