import OMAStatements.S_oeis_a308416

-- Reduction of the four A308416 formulas to prime existence in two residue classes.
-- Credit: @i-kacba

namespace OMA.R_oeis_a308416_R1

open OMA.S_oeis_a308416

private def Q (m : ℕ) : Prop := m % 4 = 0 ∨ m % 4 = 1

private instance (m : ℕ) : Decidable (Q m) := by
  unfold Q
  infer_instance

private theorem sq_residue (x : ℕ) : Q (x ^ 2) := by
  have h : x % 4 < 4 := Nat.mod_lt _ (by decide)
  unfold Q
  rw [Nat.pow_mod]
  interval_cases (x % 4) <;> decide

private theorem term_iff
    (h₂ : ∀ m : ℕ, m % 4 = 2 → ∃ p : ℕ, p.Prime ∧ IsSquare (2 * p + m))
    (h₃ : ∀ m : ℕ, m % 4 = 3 → ∃ p : ℕ, p.Prime ∧ IsSquare (2 * p + m))
    (m : ℕ) : P m ↔ Q m ∧ ¬ IsSquare (m + 4) := by
  constructor
  · intro ⟨_, hm⟩
    refine ⟨?_, fun hs ↦ hm 2 Nat.prime_two (by simpa [Nat.add_comm] using hs)⟩
    unfold Q
    by_contra! h
    have hr : m % 4 < 4 := Nat.mod_lt _ (by decide)
    have hex := (show m % 4 = 2 ∨ m % 4 = 3 by omega).elim (h₂ m) (h₃ m)
    obtain ⟨p, hp, hs⟩ := hex
    exact hm p hp hs
  · rintro ⟨hq, hs⟩
    refine ⟨?_, ?_⟩
    · by_contra! hm
      exact hs ⟨2, by omega⟩
    · intro p hp hsp
      by_cases heq : p = 2
      · subst p
        exact hs (by simpa [Nat.add_comm] using hsp)
      · have hp' := (hp.mod_two_eq_one_iff_ne_two).2 heq
        obtain ⟨x, hx⟩ := hsp
        have hr := sq_residue x
        rw [pow_two, ← hx] at hr
        unfold Q at hq hr
        omega

private theorem count_residues (m : ℕ) :
    Nat.count Q m = 2 * (m / 4) + min (m % 4) 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.count_succ, ih]
      have hr : m % 4 < 4 := Nat.mod_lt _ (by decide)
      by_cases h : Q m
      · rw [if_pos h]
        unfold Q at h
        omega
      · rw [if_neg h]
        unfold Q at h
        omega

private theorem sq_lt_sq {x y : ℕ} (h : x < y) : x ^ 2 < y ^ 2 := by
  gcongr

private theorem count_squares (m t : ℕ) (ht : 2 ≤ t)
    (hlo : t ^ 2 < m + 4) (hhi : m + 4 < (t + 1) ^ 2) :
    (Finset.filter (fun r ↦ IsSquare (r + 4)) (Finset.range m)).card = t - 1 := by
  classical
  rw [← Finset.card_range (t - 1)]
  symm
  apply Finset.card_nbij (fun r : ℕ ↦ (r + 2) ^ 2 - 4)
  · intro r hr
    have hr' : r < t - 1 := Finset.mem_range.mp hr
    have h₂ : (r + 2) ^ 2 ≤ t ^ 2 := by gcongr; omega
    have h₄ : 4 ≤ (r + 2) ^ 2 := by
      simpa using (show 2 ^ 2 ≤ (r + 2) ^ 2 by gcongr; omega)
    change (r + 2) ^ 2 - 4 ∈ Finset.filter (fun r ↦ IsSquare (r + 4)) (Finset.range m)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      ⟨r + 2, by rw [← pow_two]; omega⟩⟩
  · intro x _ y _ hxy
    change (x + 2) ^ 2 - 4 = (y + 2) ^ 2 - 4 at hxy
    have hx : 4 ≤ (x + 2) ^ 2 := by
      simpa using (show 2 ^ 2 ≤ (x + 2) ^ 2 by gcongr; omega)
    have hy : 4 ≤ (y + 2) ^ 2 := by
      simpa using (show 2 ^ 2 ≤ (y + 2) ^ 2 by gcongr; omega)
    rcases lt_trichotomy x y with h | h | h
    · have hh : (x + 2) ^ 2 < (y + 2) ^ 2 := sq_lt_sq (by omega)
      omega
    · exact h
    · have hh : (y + 2) ^ 2 < (x + 2) ^ 2 := sq_lt_sq (by omega)
      omega
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
    obtain ⟨hrm, x, hx⟩ := hr
    rw [← pow_two] at hx
    have hxmin : 2 ≤ x := by
      by_contra! h
      interval_cases x <;> simp at hx
    have hxmax : x ≤ t := by
      by_contra! h
      have hpow : (t + 1) ^ 2 ≤ x ^ 2 := by gcongr; omega
      omega
    refine ⟨x - 2, Finset.mem_range.mpr (by omega), ?_⟩
    change (x - 2 + 2) ^ 2 - 4 = r
    rw [Nat.sub_add_cancel hxmin, ← hx]
    omega

private theorem a_in_gap (hP : ∀ m, P m ↔ Q m ∧ ¬ IsSquare (m + 4))
    (m t : ℕ) (hm : Q m) (ht : 2 ≤ t)
    (hlo : t ^ 2 < m + 4) (hhi : m + 4 < (t + 1) ^ 2) :
    a (2 * (m / 4) + min (m % 4) 2 - (t - 1) + 1) = m := by
  classical
  have hns : ¬ IsSquare (m + 4) := by
    rintro ⟨x, hx⟩
    rw [← pow_two] at hx
    by_cases hxt : x ≤ t
    · have hpow : x ^ 2 ≤ t ^ 2 := by gcongr
      omega
    · have hpow : (t + 1) ^ 2 ≤ x ^ 2 := by gcongr; omega
      omega
  have hcard :
      Nat.count P m + (t - 1) = Nat.count Q m := by
    rw [← count_squares m t ht hlo hhi, Nat.count_eq_card_filter_range,
      Nat.count_eq_card_filter_range]
    have hs : ∀ r : ℕ, IsSquare (r + 4) → Q r := by
      rintro r ⟨x, hx⟩
      have hh := sq_residue x
      rw [pow_two, ← hx] at hh
      unfold Q at hh ⊢
      omega
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext r
      simp only [Finset.mem_union, Finset.mem_filter, hP]
      constructor
      · rintro (⟨hr, hq, _⟩ | ⟨hr, hsq⟩)
        · exact ⟨hr, hq⟩
        · exact ⟨hr, hs r hsq⟩
      · rintro ⟨hr, hq⟩
        by_cases hsq : IsSquare (r + 4)
        · exact Or.inr ⟨hr, hsq⟩
        · exact Or.inl ⟨hr, hq, hsq⟩
    · apply Finset.disjoint_left.mpr
      simp only [Finset.mem_filter, hP]
      exact fun _ h hs ↦ h.2.2 hs.2
  have hc : Nat.count P m = 2 * (m / 4) + min (m % 4) 2 - (t - 1) := by
    rw [count_residues] at hcard
    omega
  unfold a
  rw [Nat.add_sub_cancel, ← hc]
  exact Nat.nth_count ((hP m).2 ⟨hm, hns⟩)

/-- For residue 2 modulo 4 there is a prime giving a square. -/
def H1 : Prop := ∀ m : ℕ, m % 4 = 2 → ∃ p : ℕ, p.Prime ∧ IsSquare (2 * p + m)

/-- For residue 3 modulo 4 there is a prime giving a square. -/
def H2 : Prop := ∀ m : ℕ, m % 4 = 3 → ∃ p : ℕ, p.Prime ∧ IsSquare (2 * p + m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a308416.main := by
  intro h₁ h₂ k j hk hj hjk
  have hP := term_iff h₁ h₂
  have hkk : k ≤ k ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_left k hk
  let b := k ^ 2 + k - j
  let c := k ^ 2 + 2 * k - j
  have hb : b = k ^ 2 + k - j := rfl
  have hc : c = k ^ 2 + 2 * k - j := rfl
  have hb_pos : 1 ≤ b := by omega
  have e₀ : 4 * k ^ 2 + 4 * k - (4 * j + 3) = 4 * (b - 1) + 1 := by omega
  have e₁ : 4 * k ^ 2 + 4 * k - 4 * j = 4 * b := by omega
  have e₂ : 4 * k ^ 2 + 8 * k - 4 * j = 4 * c := by omega
  rw [e₀, e₁, e₂]
  have count_at (m t i : ℕ) (hm : Q m) (ht : 2 ≤ t)
      (hlo : t ^ 2 < m + 4) (hhi : m + 4 < (t + 1) ^ 2)
      (hi : i = 2 * (m / 4) + min (m % 4) 2 - (t - 1) + 1) : a i = m := by
    rw [hi]
    exact a_in_gap hP m t hm ht hlo hhi
  have hb' : b + j = k ^ 2 + k := by omega
  have hc' : c + j = k ^ 2 + 2 * k := by omega
  have he : 4 * (b - 1) + 1 + 4 = 4 * b + 1 := by omega
  refine ⟨count_at _ (2*k) _ ?_ (by omega) ?_ ?_ ?_,
    count_at _ (2*k) _ ?_ (by omega) ?_ ?_ ?_,
    count_at _ (2*k+1) _ ?_ (by omega) ?_ ?_ ?_,
    count_at _ (2*k+1) _ ?_ (by omega) ?_ ?_ ?_⟩
  all_goals first
    | solve | unfold Q; omega
    | solve | rw [he]; nlinarith only [hb', hc', hj, hjk, hk]
    | solve | nlinarith only [hb', hc', hj, hjk, hk]
    | solve | omega

end OMA.R_oeis_a308416_R1
