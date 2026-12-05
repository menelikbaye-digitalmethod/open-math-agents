import OMAReductions.R_oeis_a373613_R1
-- Step oeis-a373613.R1.H1: hypothesis H1 of reduction oeis-a373613.R1
-- Credit: @ehsanmok

namespace A373613H1

open OMA.S_oeis_a373613

def srch (x : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, d, s =>
    let s' := s + (if x % d = 0 then d else 0)
    if s' < d ∧ d < x then true else srch x f (d + 1) s'

theorem srch_sound (x : ℕ) : ∀ f d s, srch x f d s = true →
    s = (∑ i ∈ Finset.range d, if i ∣ x then i else 0) →
    ∃ m, m < x ∧ (∑ i ∈ Finset.range (m + 1), if i ∣ x then i else 0) < m := by
  intro f
  induction f with
  | zero => intro d s h; simp [srch] at h
  | succ f ih =>
    intro d s h hs
    have key : (s + (if x % d = 0 then d else 0)) =
        ∑ i ∈ Finset.range (d + 1), if i ∣ x then i else 0 := by
      rw [Finset.sum_range_succ, hs]
      congr 1
      by_cases hd : d ∣ x
      · rw [if_pos hd, if_pos ((Nat.dvd_iff_mod_eq_zero).1 hd)]
      · rw [if_neg hd, if_neg (fun h' => hd ((Nat.dvd_iff_mod_eq_zero).2 h'))]
    simp only [srch] at h
    generalize (s + if x % d = 0 then d else 0) = t at h key
    by_cases hc : t < d ∧ d < x
    · exact ⟨d, hc.2, key ▸ hc.1⟩
    · rw [if_neg hc] at h
      exact ih (d + 1) _ h key

theorem np (x m : ℕ) (hm : m < x)
    (hs : (∑ i ∈ Finset.range (m + 1), if i ∣ x then i else 0) < m) : ¬ IsPractical x := by
  rintro ⟨_, h⟩
  obtain ⟨s, hsub, hsum⟩ := h m hm
  have hsub' : s ⊆ (Finset.range (m + 1)).filter (· ∣ x) := by
    intro d hd
    have hdx : d ∣ x := (Nat.mem_divisors.1 (hsub hd)).1
    have hle : d ≤ m := hsum ▸ Finset.single_le_sum (fun i _ => Nat.zero_le i) hd
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hdx⟩
  have := Finset.sum_le_sum_of_subset (f := fun i => i) hsub'
  rw [Finset.sum_filter] at this
  omega

def tbl : Bool :=
  (List.range 1846).all fun k => srch (13613213 - k * (4 * k - 3)) 5000 1 0

theorem tbl_true : tbl = true := by decide +kernel

theorem h1_proof : OMA.R_oeis_a373613_R1.H1 := by
  show 0 < 13613213 ∧ ¬ ∃ p k : ℕ, IsPractical p ∧ 13613213 = p + k * (4 * k - 3)
  refine ⟨by norm_num, ?_⟩
  rintro ⟨p, k, hp, hn⟩
  have hk : k < 1846 := by
    by_contra hk
    have h1 : 7381 ≤ 4 * k - 3 := by omega
    have h2 : 1846 * 7381 ≤ k * (4 * k - 3) := Nat.mul_le_mul (by omega) h1
    omega
  have hpe : p = 13613213 - k * (4 * k - 3) := by omega
  have ht := tbl_true
  unfold tbl at ht
  rw [List.all_eq_true] at ht
  have hk' := ht k (List.mem_range.2 hk)
  obtain ⟨m, hm, hsm⟩ := srch_sound _ 5000 1 0 hk' (by simp)
  exact np _ m hm hsm (hpe ▸ hp)

end A373613H1

theorem OMA.solution : OMA.R_oeis_a373613_R1.H1 := A373613H1.h1_proof
