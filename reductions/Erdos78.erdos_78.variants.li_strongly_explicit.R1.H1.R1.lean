import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1

/-!
Li's two-source extractor on a product of flat sources (arXiv:2303.06802v2,
Theorem 7.6 with error 1/4) gives a positive fraction of each colour on
binary cubes. The second step is the polynomial-time binary padding
wrapper. The proof below makes the restriction to arbitrary vertex
counts and the change of size threshold.
-/

namespace OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1

open Filter Finset Real ComplexityTheory

/-- Use a single evaluator for all widths, with the width supplied as
the bit length minus one of the binary dimension parameter `2 ^ w`.
On a product of two uniform sources each output bit has mass at least 1/4. -/
def H1 : Prop :=
  ∃ D : ℕ, ∃ f : ℕ × ℕ × ℕ → Bool, IsPolyTime f ∧
    ∀ᶠ w : ℕ in atTop, ∀ A B : Finset ℕ,
      (∀ a ∈ A, a < 2 ^ w) → (∀ b ∈ B, b < 2 ^ w) →
      w ^ D ≤ A.card → w ^ D ≤ B.card →
      ∀ c : Bool, A.card * B.card ≤
        4 * ((A ×ˢ B).filter (fun z => f (2 ^ w, z.1, z.2) = c)).card

/-- Replace the first input block by the next power of two, retaining
the two vertex labels, then run the given evaluator. -/
def H2 : Prop :=
  ∀ f : ℕ × ℕ × ℕ → Bool, IsPolyTime f →
    IsPolyTime (fun p : ℕ × ℕ × ℕ => f (2 ^ Nat.size p.1, p.2))

private theorem width_le_log_sq :
    ∀ᶠ n : ℕ in atTop, (Nat.size n : ℝ) ≤ (log (n : ℝ)) ^ 2 := by
  let K : ℝ := 1 / log 2
  have tend : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tend.eventually_ge_atTop (max 1 (K + 1))] with n hn
  let L := log (n : ℝ)
  have h1 : 1 ≤ L := (le_max_left _ _).trans hn
  have hK : K + 1 ≤ L := (le_max_right _ _).trans hn
  have hlog : (Nat.log 2 n : ℝ) ≤ L * K := by
    simpa [L, K, Real.logb, div_eq_mul_inv] using Real.natLog_le_logb n 2
  have hsize : Nat.size n ≤ Nat.log 2 n + 1 :=
    Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
  have hsize' : (Nat.size n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hsize
  exact hsize'.trans (by
    nlinarith only [hlog, h1, mul_nonneg (show 0 ≤ L by linarith) (sub_nonneg.mpr hK)])

/-- The ordered rectangle condition is nonvacuous at every fixed
exponent: two consecutive blocks of the stated size fit eventually. -/
theorem ordered_rectangles_exist (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ A B : Finset (Fin n),
      A.card = ⌈(log (n : ℝ)) ^ C⌉₊ ∧ B.card = ⌈(log (n : ℝ)) ^ C⌉₊ ∧
      ∀ x ∈ A, ∀ y ∈ B, x < y := by
  have small : ∀ᶠ n : ℕ in atTop,
      ‖(log (n : ℝ)) ^ C‖ ≤ (1 / 4 : ℝ) * ‖(n : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually
      ((Real.isLittleO_pow_log_id_atTop (n := C)).bound (by norm_num : 0 < (1 / 4 : ℝ)))
  filter_upwards [small, eventually_ge_atTop (4 : ℕ)] with n hn h4
  have h4' : (4 : ℝ) ≤ n := by exact_mod_cast h4
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hp : 0 ≤ (log (n : ℝ)) ^ C :=
    pow_nonneg ((Real.log_pos (by linarith)).le) _
  rw [Real.norm_of_nonneg hp, Real.norm_of_nonneg hn0] at hn
  let r := ⌈(log (n : ℝ)) ^ C⌉₊
  have hceil : (r : ℝ) < (log (n : ℝ)) ^ C + 1 :=
    Nat.ceil_lt_add_one hp
  have hr : r + r ≤ n := by
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    linarith
  let lo : Fin r ↪ Fin n := Fin.castLEEmb (by omega)
  let hi : Fin r ↪ Fin n := (Fin.natAddEmb r).trans (Fin.castLEEmb hr)
  refine ⟨univ.map lo, univ.map hi, by simp [r], by simp [r], ?_⟩
  intro x hx y hy
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  obtain ⟨j, _, rfl⟩ := mem_map.mp hy
  change i.val < r + j.val
  exact i.isLt.trans_le (Nat.le_add_right _ _)

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1.H1 := by
  rintro ⟨D, f, hf, balanced⟩ pad
  let g (p : ℕ × ℕ × ℕ) := f (2 ^ Nat.size p.1, p.2)
  refine ⟨2 * D, g, pad f hf, ?_⟩
  obtain ⟨w₀, hbalanced⟩ := eventually_atTop.mp balanced
  filter_upwards [eventually_ge_atTop (2 ^ w₀), width_le_log_sq] with n hn hwidth
  intro A B hA hB _ c
  let w := Nat.size n
  have hw₀ : w₀ < w := Nat.lt_size.mpr hn
  have hw : 0 < w := Nat.zero_lt_of_lt hw₀
  have hcut : w ^ D ≤ ⌈(log (n : ℝ)) ^ (2 * D)⌉₊ := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow, pow_mul]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg w) hwidth D).trans (Nat.le_ceil _)
  let e : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have bounds (S : Finset (Fin n)) : ∀ a ∈ S.map e, a < 2 ^ w := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := mem_map.mp ha
    exact x.isLt.trans (Nat.lt_size_self n)
  have hAm : w ^ D ≤ (A.map e).card := by simpa [hA] using hcut
  have hBm : w ^ D ≤ (B.map e).card := by simpa [hB] using hcut
  have h := hbalanced w hw₀.le (A.map e) (B.map e) (bounds A) (bounds B) hAm hBm c
  let T := (A.map e ×ˢ B.map e).filter (fun z => f (2 ^ w, z.1, z.2) = c)
  change (A.map e).card * (B.map e).card ≤ 4 * T.card at h
  have hprod : 0 < (A.map e).card * (B.map e).card :=
    Nat.mul_pos ((pow_pos hw D).trans_le hAm) ((pow_pos hw D).trans_le hBm)
  obtain ⟨⟨a, b⟩, hab⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨hab, hout⟩ := mem_filter.mp hab
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
  exact ⟨x, hx, y, hy, hout⟩

end OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1
