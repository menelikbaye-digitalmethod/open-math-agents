import FormalConjectures.ErdosProblems.«288»

-- Reduction Erdos288.erdos_288.variants.i2_card_eq_1.R2
-- Credit: @sntntHb

namespace OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R2

open Finset

def H1 : Prop :=
  Set.Finite { p : ℕ+ × ℕ+ | p.1 < p.2 ∧ (p.2 : ℕ) < 2 * (p.1 : ℕ) ∧
    ∃ n₂ : ℕ+, ∑ n₁ ∈ Set.Icc p.1 p.2, (n₁⁻¹ : ℚ) + (n₂⁻¹ : ℚ) = 1 }

def H2 : Prop :=
  Set.Finite { p : ℕ+ × ℕ+ | 2 * (p.1 : ℕ) ≤ (p.2 : ℕ) ∧
    ∃ n₂ n : ℕ+, ∑ n₁ ∈ Set.Icc p.1 p.2, (n₁⁻¹ : ℚ) + (n₂⁻¹ : ℚ) = n }

lemma unit_den {r : ℚ} {d : ℕ+} {z : ℤ} (hz : r + (d⁻¹ : ℚ) = z) : r.den = (d : ℕ) := by
  have hr : r = (z * d - 1 : ℤ) / (d : ℤ) := by
    rw [eq_div_iff (by positivity)]; push_cast; field_simp at hz; linarith
  have hc : (z * d - 1 : ℤ).natAbs.Coprime (d : ℤ).natAbs := by
    simpa [Int.gcd_eq_natAbs] using Int.isCoprime_iff_gcd_eq_one.1
      (show IsCoprime (z * d - 1 : ℤ) d from ⟨-1, z, by ring⟩)
  have h1 := Rat.den_div_eq_of_coprime (by exact_mod_cast d.pos) hc
  rw [← hr] at h1
  exact_mod_cast h1

lemma short_interval_sum_lt_one {a b : ℕ+} (hab : a < b) (h2 : (b : ℕ) < 2 * (a : ℕ)) :
    (∑ x ∈ Set.Icc a b, (x⁻¹ : ℚ)) < 1 := by
  classical
  let S : Finset ℕ+ := (Set.Icc a b).toFinset
  change (∑ x ∈ S, ((x : ℕ)⁻¹ : ℚ)) < 1
  have hbS : b ∈ S := Set.mem_toFinset.2 ⟨hab.le, le_rfl⟩
  have hle : ∀ x ∈ S.erase b, ((x : ℕ)⁻¹ : ℚ) ≤ ((a : ℕ)⁻¹ : ℚ) := by
    intro x hx
    have hxa : (a : ℕ) ≤ (x : ℕ) := (Set.mem_toFinset.1 (mem_of_mem_erase hx)).1
    exact inv_anti₀ (by exact_mod_cast a.pos) (by exact_mod_cast hxa)
  have hlt_b : ((b : ℕ)⁻¹ : ℚ) < ((a : ℕ)⁻¹ : ℚ) :=
    inv_strictAnti₀ (by exact_mod_cast a.pos) (by exact_mod_cast hab)
  have hcard_le : S.card ≤ (a : ℕ) := by
    have hinj : ∀ x ∈ S, (x : ℕ) ∈ Icc (a : ℕ) (b : ℕ) := fun x hx => by
      have h := Set.mem_toFinset.1 hx
      exact mem_Icc.2 ⟨h.1, h.2⟩
    have hc : S.card ≤ (Icc (a : ℕ) (b : ℕ)).card :=
      card_le_card_of_injOn (fun x : ℕ+ => (x : ℕ)) hinj fun _ _ _ _ e => Subtype.ext e
    rw [Nat.card_Icc] at hc
    omega
  rw [← add_sum_erase _ _ hbS]
  have hsum_er : ∑ x ∈ S.erase b, ((x : ℕ)⁻¹ : ℚ) ≤ ((S.erase b).card : ℚ) * ((a : ℕ)⁻¹ : ℚ) := by
    simpa using sum_le_card_nsmul (S.erase b) (fun x : ℕ+ => ((x : ℕ)⁻¹ : ℚ)) ((a : ℕ)⁻¹ : ℚ) hle
  have hcard_er : ((S.erase b).card : ℚ) + 1 = (S.card : ℚ) := by
    exact_mod_cast card_erase_add_one hbS
  have htot : ((b : ℕ)⁻¹ : ℚ) + ∑ x ∈ S.erase b, ((x : ℕ)⁻¹ : ℚ) < (S.card : ℚ) * ((a : ℕ)⁻¹ : ℚ) := by
    have : ((S.erase b).card : ℚ) * ((a : ℕ)⁻¹ : ℚ) + ((a : ℕ)⁻¹ : ℚ) =
        (S.card : ℚ) * ((a : ℕ)⁻¹ : ℚ) := by rw [← hcard_er]; ring
    linarith
  have h1 : (S.card : ℚ) * ((a : ℕ)⁻¹ : ℚ) ≤ 1 := by
    have ha0 : (0 : ℚ) < (a : ℕ) := by exact_mod_cast a.pos
    rw [← div_eq_mul_inv, div_le_one ha0]
    exact_mod_cast hcard_le
  linarith

theorem main : H1 → H2 → type_of% @Erdos288.erdos_288.variants.i2_card_eq_1 := by
  intro h1 h2
  let r (I : ℕ+ × ℕ+) : ℚ := ∑ n₁ ∈ Set.Icc I.1 I.2, (n₁⁻¹ : ℚ)
  let lift (I : ℕ+ × ℕ+) : (ℕ+ × ℕ+) × ℕ+ := (I, ⟨(r I).den, (r I).den_pos⟩)
  let D : Set (ℕ+ × ℕ+) := {(1, 1), (2, 2)}
  have hD : D.Finite := Set.toFinite D
  refine ((hD.union (h1.union h2)).image lift).subset ?_
  rintro ⟨⟨a, b⟩, d⟩ ⟨hab, n, hn⟩
  dsimp only at hab hn
  have hd : (r (a, b)).den = (d : ℕ) := unit_den (z := (n : ℕ)) (by simpa [r] using hn)
  refine ⟨(a, b), ?_, Prod.ext rfl (Subtype.ext hd)⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · left
    have hsum : ((a : ℕ)⁻¹ : ℚ) + ((d : ℕ)⁻¹ : ℚ) = (n : ℕ) := by
      have hsingle : (Set.Icc a a).toFinset = {a} := by ext x; simp
      simpa [Set.Finite.toFinset] using hn
    have ha2 : (a : ℕ) ≤ 2 := by
      by_contra ha3
      have hd1 : (d : ℕ) = 1 := by
        by_contra hd2
        have h1 : ((a : ℕ)⁻¹ : ℚ) ≤ 1 / 3 := by
          rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 3 ≤ (a : ℕ) by omega))
        have h2' : ((d : ℕ)⁻¹ : ℚ) ≤ 1 / 2 := by
          rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 2 ≤ (d : ℕ) from by have := d.pos; omega))
        have hn1 : (1 : ℚ) ≤ (n : ℕ) := by exact_mod_cast n.pos
        linarith
      have hdiv : (a : ℕ) = 1 := by
        have hd_eq := unit_den (r := ((a : ℕ)⁻¹ : ℚ)) (d := d) (z := (n : ℕ)) (by simpa using hsum)
        rw [Rat.inv_natCast_den_of_pos a.pos, hd1] at hd_eq
        exact hd_eq
      omega
    have ha_cases : a = 1 ∨ a = 2 := by
      have := a.pos
      rcases (show (a : ℕ) = 1 ∨ (a : ℕ) = 2 by omega) with h | h
      · left; exact Subtype.ext h
      · right; exact Subtype.ext h
    simpa [D] using ha_cases
  · right
    by_cases h2ab : (b : ℕ) < 2 * (a : ℕ)
    · left
      refine ⟨hlt, h2ab, d, ?_⟩
      have hlt1 : r (a, b) < 1 := short_interval_sum_lt_one hlt h2ab
      have hd_le : ((d : ℕ)⁻¹ : ℚ) ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast d.pos)
      have hn_lt2 : ((n : ℕ) : ℚ) < 2 := by
        have : r (a, b) + (d⁻¹ : ℚ) = (n : ℕ) := hn
        linarith
      have hn1 : (n : ℕ) = 1 := by
        have : (n : ℕ) < 2 := by exact_mod_cast hn_lt2
        have := n.pos; omega
      simpa [hn1] using hn
    · right
      exact ⟨show 2 * (a : ℕ) ≤ (b : ℕ) by omega, d, n, hn⟩

end OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R2
