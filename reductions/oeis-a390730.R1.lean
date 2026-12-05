import OMAStatements.S_oeis_a390730

/-!
Finite-range reduction at 200. Scale a representation by 2 or 3
whenever the corresponding quotient is also in scope.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a390730_R1

open OMA.S_oeis_a390730

/-- Use scaled divisors for the quotient, and the divisor 1 or 2 for the remainder. -/
private lemma practical_scale {n k : ℕ} (hn : IsPractical n) (heven : 2 ∣ n)
    (hk : k = 2 ∨ k = 3) : IsPractical (k * n) := by
  have hkpos : 0 < k := by omega
  have hnpos : 0 < k * n := Nat.mul_pos hkpos hn.1
  refine ⟨hnpos, ?_⟩
  intro m hm
  have hquot : m / k ≤ n := Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hm)
  obtain ⟨s, hs, hsum⟩ := hn.2 (m / k) hquot
  let scaled := s.image (fun d => k * d)
  have hscaled : scaled ⊆ (k * n).divisors := by
    intro d hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨b, hb⟩ := (Nat.mem_divisors.mp (hs ha)).1
    exact Nat.mem_divisors.mpr ⟨⟨b, by rw [hb, Nat.mul_assoc]⟩, hnpos.ne'⟩
  have hscaledSum : ∑ d ∈ scaled, d = k * (m / k) := by
    unfold scaled
    rw [Finset.sum_image, ← Finset.mul_sum, hsum]
    intro a _ b _ hab
    exact mul_left_cancel₀ hkpos.ne' hab
  have hdigit (r : ℕ) (hr : r < k) :
      ∃ t : Finset ℕ, (∀ d ∈ t, 0 < d ∧ d < k) ∧
        t ⊆ (k * n).divisors ∧ ∑ d ∈ t, d = r := by
    have hrCases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hrCases with rfl | rfl | rfl
    · exact ⟨∅, by simp, by simp, by simp⟩
    · refine ⟨{1}, ?_, ?_, by simp⟩
      · intro d hd
        simp only [Finset.mem_singleton] at hd
        omega
      · exact Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨one_dvd _, hnpos.ne'⟩)
    · refine ⟨{2}, ?_, ?_, by simp⟩
      · intro d hd
        simp only [Finset.mem_singleton] at hd
        omega
      · obtain ⟨a, ha⟩ := heven
        exact Finset.singleton_subset_iff.mpr
          (Nat.mem_divisors.mpr ⟨⟨k * a, by rw [ha]; ac_rfl⟩, hnpos.ne'⟩)
  obtain ⟨t, htRange, ht, htSum⟩ := hdigit (m % k) (Nat.mod_lt _ hkpos)
  have hdisjoint : Disjoint t scaled := by
    rw [Finset.disjoint_left]
    intro d hd hds
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hds
    obtain ⟨hpos, hlt⟩ := htRange _ hd
    have ha : 1 ≤ a := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
    exact (not_lt_of_ge (by simpa using Nat.mul_le_mul_left k ha)) hlt
  refine ⟨t ∪ scaled, Finset.union_subset ht hscaled, ?_⟩
  rw [Finset.sum_union hdisjoint, htSum, hscaledSum, Nat.mod_add_div]

private lemma mem_scale {m k : ℕ} (hk : k = 2 ∨ k = 3) (hm : m ∈ S) : k * m ∈ S := by
  change 2 * m = 0 ∨ IsPractical (2 * m) at hm
  change 2 * (k * m) = 0 ∨ IsPractical (2 * (k * m))
  rcases hm with hzero | hp
  · left
    have : m = 0 := by omega
    simp [this]
  · right
    rw [Nat.mul_left_comm]
    exact practical_scale hp ⟨m, rfl⟩ hk

private lemma scale_representation {n m k : ℕ} (hk : k = 2 ∨ k = 3) (hn : n = k ^ 2 * m)
    (hm : ∃ w ∈ S, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, m = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) :
    ∃ w ∈ S, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 := by
  obtain ⟨w, hw, x, hx, y, hy, z, hz, heq⟩ := hm
  refine ⟨k * w, mem_scale hk hw, k * x, mem_scale hk hx,
    k * y, mem_scale hk hy, k * z, mem_scale hk hz, ?_⟩
  rw [hn, heq]
  ring

def H1 : Prop := ∀ n : ℕ, n ≤ 200 → (n % 4 = 0 ∨ n % 4 = 1 ∨ n % 6 = 2 ∨ n % 6 = 4) →
    ∃ w ∈ S, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2

def H2 : Prop := ∀ n : ℕ, 200 < n → n % 9 ≠ 0 →
    (n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 5 ∨ n % 12 = 9 ∨ n % 12 = 10) →
    ∃ w ∈ S, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2

def H3 : Prop := ∀ n : ℕ, 200 < n → n % 9 ≠ 0 →
    (n % 48 = 12 ∨ n % 48 = 24 ∨ n % 48 = 28 ∨ n % 48 = 44) →
    ∃ w ∈ S, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a390730.main := by
  intro h1 h2 h3 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n ≤ 200
    · exact h1 n hsmall hn
    by_cases h9 : n % 9 = 0
    · have hq_lt : n / 9 < n := by omega
      have hq_ok : n / 9 % 4 = 0 ∨ n / 9 % 4 = 1 := by omega
      exact scale_representation (k := 3) (Or.inr rfl) (by norm_num; omega)
        (ih (n / 9) hq_lt (hq_ok.imp_right Or.inl))
    by_cases h4 : n % 4 = 0
    · by_cases hq_ok : n / 4 % 4 = 0 ∨ n / 4 % 4 = 1 ∨ n / 4 % 6 = 2 ∨ n / 4 % 6 = 4
      · exact scale_representation (k := 2) (Or.inl rfl) (by norm_num; omega)
          (ih (n / 4) (by omega) hq_ok)
      · exact h3 n (by omega) h9 (by omega)
    · exact h2 n (by omega) h9 (by omega)

end OMA.R_oeis_a390730_R1
