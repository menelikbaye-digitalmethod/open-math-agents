import FormalConjectures.ErdosProblems.«829»

namespace OMA829

open Finset

theorem double_step (x y : ℕ) (hy : 0 < y) (hxy : 4 * y ≤ x) :
    ∃ x' y' z' : ℕ, 0 < y' ∧ 0 < z' ∧ x' ^ 3 + y' ^ 3 = (x ^ 3 + y ^ 3) * z' ^ 3 ∧
      x' * y < x * y' ∧ x * y' ≤ 8 * (x' * y) := by
  obtain ⟨u, hu⟩ : ∃ u, u = x * (x ^ 3 + 2 * y ^ 3) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = y * (2 * x ^ 3 + y ^ 3) := ⟨_, rfl⟩
  have h1 : y ^ 3 < x ^ 3 := by gcongr; omega
  have h2 : 2 * v ≤ u := by
    subst hu hv; nlinarith [Nat.mul_le_mul_left (x ^ 3) hxy, Nat.mul_le_mul_left (y ^ 3) (show y ≤ x by omega)]
  have h3 : 8 * v ^ 3 ≤ u ^ 3 := by nlinarith [Nat.pow_le_pow_left h2 3]
  have hv0 : 0 < v := by subst hv; positivity
  have hv3 := pow_pos hv0 3
  have h4 : u * y < x * v := by subst hu hv; nlinarith [Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos (by omega : 0 < x) hy)]
  have h5 : x * v ≤ 2 * (u * y) := by subst hu hv; nlinarith [Nat.zero_le (x * y ^ 4)]
  refine ⟨u * (u ^ 3 - 2 * v ^ 3), v * (2 * u ^ 3 - v ^ 3), (x ^ 3 - y ^ 3) * (u ^ 3 + v ^ 3),
    Nat.mul_pos hv0 (by omega), Nat.mul_pos (by omega) (by omega), ?_, ?_, ?_⟩
  · have e : (u : ℤ) ^ 3 - v ^ 3 = (x ^ 3 + y ^ 3) * (x ^ 3 - y ^ 3) ^ 3 := by subst hu hv; push_cast; ring
    zify [h1.le, (by omega : 2 * v ^ 3 ≤ u ^ 3), (by omega : v ^ 3 ≤ 2 * u ^ 3)]
    linear_combination ((u : ℤ) ^ 3 + v ^ 3) ^ 3 * e
  · calc _ = (u ^ 3 - 2 * v ^ 3) * (u * y) := by ring
      _ < (2 * u ^ 3 - v ^ 3) * (x * v) := Nat.mul_lt_mul'' (by omega) h4
      _ = _ := by ring
  · calc _ = (x * v) * (2 * u ^ 3 - v ^ 3) := by ring
      _ ≤ (2 * (u * y)) * (4 * (u ^ 3 - 2 * v ^ 3)) := Nat.mul_le_mul h5 (by omega)
      _ = _ := by ring

theorem many (K : ℕ) : ∀ m, ∃ n, ∃ s : Finset (ℕ × ℕ), #s = K + 1 ∧ (∀ p ∈ s, p.1 ^ 3 + p.2 ^ 3 = n) ∧
    ∃ a b, (a, b) ∈ s ∧ 0 < b ∧ 4 * 8 ^ m * b ≤ a ∧ ∀ p ∈ s, p ≠ (a, b) → a * p.2 < p.1 * b := by
  induction K with
  | zero => exact fun m => ⟨(4 * 8 ^ m) ^ 3 + 1, {(4 * 8 ^ m, 1)}, rfl, by simp, 4 * 8 ^ m, 1, mem_singleton_self _, one_pos, by simp, by simp⟩
  | succ K ih =>
    intro m
    obtain ⟨n, s, hc, hs, a, b, hab, hb, hr, hm⟩ := ih (m + 1)
    rw [pow_succ] at hr
    obtain ⟨x, y, z, hy, hz, he, hlt, hle⟩ := double_step a b hb (by nlinarith [Nat.mul_le_mul_right b (Nat.one_le_pow m 8 (by norm_num))])
    have hall p (hp : p ∈ s) : x * p.2 < p.1 * y := by
      by_cases h : p = (a, b)
      · exact h ▸ hlt
      · nlinarith [Nat.mul_le_mul_right p.2 hlt.le, Nat.mul_lt_mul_of_pos_right (hm p hp h) hy]
    refine ⟨n * z ^ 3, insert (x, y) (s.image fun p => (z * p.1, z * p.2)), ?_, ?_, x, y, mem_insert_self .., hy,
      by nlinarith [Nat.mul_le_mul_right y hr], ?_⟩
    · rw [card_insert_of_notMem, card_image_of_injective _ fun p q h => by simpa [Prod.ext_iff, hz.ne'] using h, hc]
      intro h
      obtain ⟨p, hp, e⟩ := mem_image.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      linarith [hall p hp]
    · simp only [mem_insert, mem_image]
      rintro _ (rfl | ⟨p, hp, rfl⟩)
      · rw [he, hs _ hab]
      · rw [← hs p hp]; ring
    · simp only [mem_insert, mem_image]
      rintro _ (rfl | ⟨p, hp, rfl⟩) h
      · exact absurd rfl h
      · nlinarith [Nat.mul_lt_mul_of_pos_left (hall p hp) hz]

end OMA829

open Filter Finset in
theorem OMA.solution : type_of% @Erdos829.variants.mordell :=
  ENat.eq_top_iff_forall_ge.2 fun K => le_limsup_of_frequently_le' <| frequently_atTop.2 fun M => by
    classical
    obtain ⟨n, s, hc, hs, a, b, hab, hb, hr, -⟩ := OMA829.many K M
    refine ⟨n, ?_, ?_⟩
    · have : a ^ 3 + b ^ 3 = n := hs _ hab
      have := Nat.lt_pow_self (by norm_num : 1 < 8) (n := M)
      have := Nat.le_self_pow (by norm_num : 3 ≠ 0) a
      have := Nat.mul_le_mul_left (4 * 8 ^ M) hb
      omega
    · rw [AdditiveCombinatorics.sumRep_def]
      norm_cast
      refine (by omega : K ≤ #s).trans (card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1 ^ 3, p.2 ^ 3))
        (fun p hp => ?_) fun p _ q _ h => ?_)
      · exact mem_filter.2 ⟨mem_antidiagonal.2 (hs p hp), ⟨p.1, rfl⟩, ⟨p.2, rfl⟩⟩
      · exact Prod.ext (Nat.pow_left_injective (by norm_num) (Prod.ext_iff.1 h).1)
          (Nat.pow_left_injective (by norm_num) (Prod.ext_iff.1 h).2)
