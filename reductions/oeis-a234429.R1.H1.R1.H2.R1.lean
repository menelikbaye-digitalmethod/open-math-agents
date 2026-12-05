import OMAReductions.R_oeis_a234429_R1_H1_R1

-- Reduction oeis-a234429.R1.H1.R1.H2.R1 of step oeis-a234429.R1.H1.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a234429_R1_H1_R1_H2_R1

open OMA.S_oeis_a234429 (IsTerm)

/-- In some interval, the count of attained indices exceeds half its length
by an arbitrarily large margin. -/
def H1 : Prop :=
  ∀ r : ℕ, ∃ b N : ℕ, ∃ s : Finset ℕ,
    13 ≤ b ∧ s ⊆ Finset.range N ∧ N + r < 2 * s.card ∧
      ∀ i ∈ s, IsTerm (9 * (b + i) + 1)

/-- Attained indices at least 13 are closed under differences at least 13. -/
def H2 : Prop :=
  ∀ a b : ℕ, 13 ≤ a → 13 ≤ b - a →
    IsTerm (9 * a + 1) → IsTerm (9 * b + 1) → IsTerm (9 * (b - a) + 1)

theorem main : H1 → H2 → OMA.R_oeis_a234429_R1_H1_R1.H2 := by
  intro hdense hdiff m _ hmod hm
  let k := m / 9
  have hk : 13 ≤ k := by dsimp [k]; omega
  obtain ⟨b, N, s, hb, hs, hcard, hterm⟩ := hdense k
  let t := s.image (fun i => i + k)
  have hs' : s ⊆ Finset.range (N + k) := by
    intro i hi
    have hiN := Finset.mem_range.mp (hs hi)
    exact Finset.mem_range.mpr (by omega)
  have ht : t ⊆ Finset.range (N + k) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have hiN := Finset.mem_range.mp (hs hi)
    exact Finset.mem_range.mpr (by omega)
  have htcard : t.card = s.card :=
    Finset.card_image_of_injective s (fun _ _ h => Nat.add_right_cancel h)
  have hcards : (Finset.range (N + k)).card < s.card + t.card := by
    rw [Finset.card_range, htcard]
    omega
  obtain ⟨j, hj⟩ := Finset.inter_nonempty_of_card_lt_card_add_card hs' ht hcards
  obtain ⟨hjs, hjt⟩ := Finset.mem_inter.mp hj
  obtain ⟨i, his, hij⟩ := Finset.mem_image.mp hjt
  have heq : (b + j) - (b + i) = k := by omega
  have hgap : 13 ≤ (b + j) - (b + i) := by simpa only [heq] using hk
  have hresult := hdiff (b + i) (b + j) (by omega) hgap (hterm i his) (hterm j hjs)
  have hm' : 9 * k + 1 = m := by
    dsimp [k]
    omega
  rwa [heq, hm'] at hresult

end OMA.R_oeis_a234429_R1_H1_R1_H2_R1
