import OMAStatements.S_mo_345135
import Mathlib

namespace OMA.S_mo_345135

private theorem w_main :
    (∀ k ∈ S, ∃ a b c : ℕ, k = (a + 2 * b, a + 2 * c, a + b + c)) ∧
      ∀ k ∈ S, (Irreducible' k ↔ k ∈ ({(1, 1, 1), (2, 0, 1), (0, 2, 1)} : Set (ℕ × ℕ × ℕ))) := by
  have hgen : ∀ k ∈ S, ∃ a b c : ℕ, k = (a + 2 * b, a + 2 * c, a + b + c) := by
    rintro ⟨x, y, z⟩ hxyz
    change x + y = 2 * z at hxyz
    by_cases hxy : x ≤ y
    · refine ⟨x, 0, (y - x) / 2, ?_⟩
      ext <;> dsimp <;> omega
    · refine ⟨y, (x - y) / 2, 0, ?_⟩
      ext <;> dsimp <;> omega
  refine ⟨hgen, fun k hk => ⟨fun hirr => ?_, fun hmem => ?_⟩⟩
  · obtain ⟨a, b, c, rfl⟩ := hgen k hk
    have hne : a + b + c ≠ 0 := by
      intro h0
      apply hirr.1
      ext <;> dsimp <;> omega
    have hle1 : a + b + c ≤ 1 := by
      by_contra hgt
      push Not at hgt
      by_cases ha : 1 ≤ a
      · have hsplit := hirr.2 (1, 1, 1) (by change 1 + 1 = 2 * 1; rfl)
          (a - 1 + 2 * b, a - 1 + 2 * c, a - 1 + b + c)
          (by change (a - 1 + 2 * b) + (a - 1 + 2 * c) = 2 * (a - 1 + b + c); omega)
          (by ext <;> dsimp <;> omega)
        rcases hsplit with h1 | h2
        · exact absurd (congrArg Prod.fst h1) (by decide)
        · have h2z := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) h2
          dsimp at h2z
          omega
      · by_cases hb : 1 ≤ b
        · have hsplit := hirr.2 (2, 0, 1) (by change 2 + 0 = 2 * 1; rfl)
            (a + 2 * (b - 1), a + 2 * c, a + (b - 1) + c)
            (by change (a + 2 * (b - 1)) + (a + 2 * c) = 2 * (a + (b - 1) + c); omega)
            (by ext <;> dsimp <;> omega)
          rcases hsplit with h1 | h2
          · exact absurd (congrArg Prod.fst h1) (by decide)
          · have h2z := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) h2
            dsimp at h2z
            omega
        · have hc : 2 ≤ c := by omega
          have hsplit := hirr.2 (0, 2, 1) (by change 0 + 2 = 2 * 1; rfl)
            (a + 2 * b, a + 2 * (c - 1), a + b + (c - 1))
            (by change (a + 2 * b) + (a + 2 * (c - 1)) = 2 * (a + b + (c - 1)); omega)
            (by ext <;> dsimp <;> omega)
          rcases hsplit with h1 | h2
          · exact absurd (congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) h1) (by decide)
          · have h2z := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) h2
            dsimp at h2z
            omega
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases ha : a = 1
    · left; ext <;> dsimp <;> omega
    · by_cases hb : b = 1
      · right; left; ext <;> dsimp <;> omega
      · right; right; ext <;> dsimp <;> omega
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl
    all_goals
      refine ⟨by intro h; exact absurd (congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) h) (by decide), ?_⟩
      rintro ⟨x1, x2, x3⟩ hx ⟨y1, y2, y3⟩ hy hsum
      change x1 + x2 = 2 * x3 at hx
      change y1 + y2 = 2 * y3 at hy
      have hz := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hsum
      dsimp at hz
      by_cases hx3 : x3 = 0
      · left; ext <;> dsimp <;> omega
      · right; ext <;> dsimp <;> omega

end OMA.S_mo_345135

theorem OMA.solution : type_of% @OMA.S_mo_345135.main := OMA.S_mo_345135.w_main
