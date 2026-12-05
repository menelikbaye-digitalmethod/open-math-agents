import OMAReductions.R_oeis_a380483_R1

/-! The count at 6p consists of all 3-smooth numbers through 6p, and
five extra numbers divisible by p. This turns the tail into prime existence
in the intervals between successive 3-smooth numbers scaled by 6. -/

-- Credit: @parton69 (Codex, gpt-6).
-- Uses the statement and first reduction of A380483 and the interval approach
-- discussed by @Pirat91 in desk note #985633. The extra multiples include 4p.

namespace OMA.R_oeis_a380483_R1_H2_R1

open OMA.S_oeis_a380483

private theorem factor_count (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    A010846 (6 * p) =
      Nat.count (fun x : ℕ => 0 < x ∧ x.primeFactors ⊆ (6 : ℕ).primeFactors) (6 * p + 1) + 5 := by
  let S := (Finset.range (6 * p + 1)).filter
    (fun x : ℕ => 0 < x ∧ x.primeFactors ⊆ (6 : ℕ).primeFactors)
  let C : Finset ℕ := {1, 2, 3, 4, 6}
  let T := C.image (fun c => p * c)
  have hc : ∀ c ∈ C, 1 ≤ c ∧ c ≤ 6 ∧ c.primeFactors ⊆ (6 : ℕ).primeFactors := by
    intro c h
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have ht : T.card = 5 := by
    rw [Finset.card_image_of_injective _ (mul_right_injective₀ hp.ne_zero)]
    decide
  have hnot : p ∉ (6 : ℕ).primeFactors := by
    intro hm
    have := Nat.le_of_dvd (by decide : 0 < 6) (Nat.dvd_of_mem_primeFactors hm)
    omega
  have hd : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hS hT
    obtain ⟨c, hc', rfl⟩ := Finset.mem_image.mp hT
    apply hnot
    apply (Finset.mem_filter.mp hS).2.2
    exact (Nat.mem_primeFactors).2 ⟨hp, dvd_mul_right p c, Nat.mul_ne_zero hp.ne_zero (by have := (hc c hc').1; omega)⟩
  have hf : (6 * p).primeFactors = insert p (6 : ℕ).primeFactors := by
    rw [Nat.primeFactors_mul (by decide) hp.ne_zero, hp.primeFactors]
    ext q
    simp
  have hS (x : ℕ) : x ∈ S ↔ 0 < x ∧ x ≤ 6 * p ∧ x.primeFactors ⊆ (6 : ℕ).primeFactors := by
    simp only [S, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    tauto
  have he : (Finset.Icc 1 (6 * p)).filter
      (fun x : ℕ => x.primeFactors ⊆ (6 * p).primeFactors) = S ∪ T := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, hf]
    constructor
    · rintro ⟨⟨hx, hxmax⟩, hsub⟩
      by_cases hpx : p ∣ x
      · obtain ⟨c, rfl⟩ := hpx
        have h1 : 1 ≤ c := by
          by_contra! h
          have : c = 0 := by omega
          simp_all
        have h6 : c ≤ 6 := by nlinarith [Nat.mul_pos hp.pos (show 0 < c by omega)]
        have h5 : c ≠ 5 := by
          rintro rfl
          have hmem : 5 ∈ (p * 5).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨by decide, dvd_mul_left 5 p, by positivity⟩
          rcases Finset.mem_insert.mp (hsub hmem) with heq | hm
          · omega
          · exact (by decide +kernel : 5 ∉ (6 : ℕ).primeFactors) hm
        have hC : c ∈ C := by
          interval_cases c <;> first | decide | contradiction
        exact Or.inr (Finset.mem_image_of_mem _ hC)
      · apply Or.inl
        refine (hS x).2 ⟨by omega, hxmax, fun q hq => ?_⟩
        rcases Finset.mem_insert.mp (hsub hq) with rfl | hs
        · exact (hpx (Nat.dvd_of_mem_primeFactors hq)).elim
        · exact hs
    · rintro (hs | hs)
      · obtain ⟨hx, hxmax, hsub⟩ := (hS x).1 hs
        exact ⟨⟨by omega, hxmax⟩, hsub.trans (Finset.subset_insert _ _)⟩
      · obtain ⟨c, hc', rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨h1, h6, hsub⟩ := hc c hc'
        refine ⟨⟨Nat.mul_pos hp.pos h1, by nlinarith⟩, ?_⟩
        rw [Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors]
        intro q hq
        rcases Finset.mem_union.mp hq with hq | hq
        · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hq))
        · exact Finset.mem_insert_of_mem (hsub hq)
  rw [A010846, he, Finset.card_union_of_disjoint hd, ht, Nat.count_eq_card_filter_range]

private theorem infinite_smooth :
    (Set.ofPred (fun x : ℕ => 0 < x ∧ x.primeFactors ⊆ (6 : ℕ).primeFactors)).Infinite := by
  refine (Set.infinite_range_of_injective
    (pow_right_injective₀ (by decide : 0 < (2 : ℕ)) (by decide))).mono ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨by positivity, ?_⟩
  by_cases hk : k = 0
  · simp [hk]
  · rw [Nat.primeFactors_pow _ hk]
    exact Nat.primeFactors_mono (by decide : 2 ∣ 6) (by decide)

/-- Bounded coverage extending the original published table through 280. -/
def H1 : Prop := ∀ n : ℕ, 30 < n → n ≤ 512 → a n ≠ -1

/-- Every remaining scaled interval between successive 3-smooth numbers contains a prime. -/
def H2 : Prop :=
  let s := Nat.nth (fun x : ℕ => 0 < x ∧ x.primeFactors ⊆ (6 : ℕ).primeFactors)
  ∀ k : ℕ, 507 ≤ k → ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ s k ≤ 6 * p ∧ 6 * p < s (k + 1)

private theorem value_of_interval (k p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hlo : Nat.nth (fun x : ℕ => 0 < x ∧ x.primeFactors ⊆ (6 : ℕ).primeFactors) k ≤ 6 * p)
    (hhi : 6 * p < Nat.nth (fun x : ℕ => 0 < x ∧ x.primeFactors ⊆ (6 : ℕ).primeFactors) (k + 1)) :
    a (k + 6) ≠ -1 := by
  let smooth := fun x : ℕ => 0 < x ∧ x.primeFactors ⊆ (6 : ℕ).primeFactors
  change Nat.nth smooth k ≤ 6 * p at hlo
  change 6 * p < Nat.nth smooth (k + 1) at hhi
  have hl : k + 1 ≤ Nat.count smooth (6 * p + 1) := by
    rw [← Nat.count_nth_succ_of_infinite infinite_smooth k]
    exact Nat.count_monotone smooth (Nat.succ_le_succ hlo)
  have hu : Nat.count smooth (6 * p + 1) ≤ k + 1 := by
    rw [← Nat.count_nth_of_infinite infinite_smooth (k + 1)]
    exact Nat.count_monotone smooth (Nat.succ_le_of_lt hhi)
  have hcount : A010846 (6 * p) = k + 6 := by
    rw [factor_count p hp hp7]
    change Nat.count smooth (6 * p + 1) + 5 = k + 6
    omega
  have hz : ∃ j : ℕ, 1 ≤ j ∧ A010846 (6 * prime j) = k + 6 := by
    refine ⟨Nat.count Nat.Prime p + 1, by omega, ?_⟩
    simpa [prime, Nat.nth_count hp] using hcount
  rw [a, dif_pos hz]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a380483_R1.H2 := by
  intro finite tail n hn
  by_cases small : n ≤ 512
  · exact finite n hn small
  obtain ⟨p, hp, hp7, hlo, hhi⟩ := tail (n - 6) (by omega)
  simpa only [Nat.sub_add_cancel (show 6 ≤ n by omega)] using
    value_of_interval (n - 6) p hp hp7 hlo hhi

end OMA.R_oeis_a380483_R1_H2_R1
