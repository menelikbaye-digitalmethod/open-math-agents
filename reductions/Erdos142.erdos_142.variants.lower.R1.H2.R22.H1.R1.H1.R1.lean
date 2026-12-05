import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R1
import Mathlib

/-!
# Prime-cyclic fifth-logarithmic-power reduction for polylogarithmic van der Waerden colorings

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R1.H1` (existence of monochromatic
`k`-term arithmetic progressions in `[1, L]` for every `r`-coloring with `r <= (log L) ^ 4` and
all `k >= 4`) to prime-cyclic `k`-AP-free density bounds at the `C * p / (log p) ^ 5` threshold
in `ZMod p`, separating the quadratic Fourier / Gowers `U^3` regime `k = 4` (`H1`) from the
higher-order Gowers `U^(k-1)` / nilsequence regime `k >= 5` (`H2`), via:
1. Fiberwise pigeonhole extraction of a monochromatic subset `S ⊆ [1, L]` satisfying
   `L <= r * |S|` (with empty-palette elimination at `r = 0`).
2. Bertrand prime selection `2 * L < p <= 4 * L` and wraparound-free Freiman embedding of `S`
   into `ZMod p` preserving `k`-AP-freeness in both forward and reversed directions.
3. Asymptotic comparison between `(log L) ^ 4` colors and the `(log p) ^ 5` cyclic saving once
   `4 * C < log L`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R1_H1_R1

open Filter Real

/-- Prime-cyclic 4-AP-free bound at the `(log p) ^ 5` threshold. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in Filter.atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 5

/-- Prime-cyclic k-AP-free bound at the `(log p) ^ 5` threshold for all `k >= 5`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in Filter.atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 5

lemma exists_large_color_class (L : ℕ) {r : ℕ} (hr : 0 < r) (χ : ℕ → Fin r) :
    ∃ (c : Fin r) (S : Finset ℕ),
      S ⊆ Finset.Icc 1 L ∧
      (∀ x ∈ S, χ x = c) ∧
      L ≤ r * S.card := by
  classical
  let fiber : Fin r → Finset ℕ := fun c => (Finset.Icc 1 L).filter (fun x => χ x = c)
  have huniv : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  obtain ⟨c, -, hcmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin r)) (fun d => (fiber d).card) huniv
  have hsum : (Finset.Icc 1 L).card = ∑ d : Fin r, (fiber d).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (χ x))
  have hcardL : (Finset.Icc 1 L).card = L := by simp
  have hle : ∑ d : Fin r, (fiber d).card ≤ ∑ _d : Fin r, (fiber c).card :=
    Finset.sum_le_sum fun d hd => hcmax d hd
  refine ⟨c, fiber c, Finset.filter_subset _ _, fun x hx => (Finset.mem_filter.mp hx).2, ?_⟩
  calc
    L = (Finset.Icc 1 L).card := hcardL.symm
    _ = ∑ d : Fin r, (fiber d).card := hsum
    _ ≤ ∑ _d : Fin r, (fiber c).card := hle
    _ = r * (fiber c).card := by simp

lemma cyclic_embed_no_wrap {k N p : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hpN : 2 * N < p) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    ∃ E : Finset (ZMod p), E.card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let E : Finset (ZMod p) := S.image (fun x : ℕ => (x : ZMod p))
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod p)) (S : Set ℕ) := by
    intro x hx y hy hxy
    have hxN := (Finset.mem_Icc.mp (hS hx)).2
    have hyN := (Finset.mem_Icc.mp (hS hy)).2
    have hval := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  refine ⟨E, Finset.card_image_of_injOn hinj, ?_⟩
  rintro ⟨a, d, hd, hmem⟩
  have hmem_nat : ∀ i < k, ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := fun i hi =>
    Finset.mem_image.mp (hmem i hi)
  choose xs hxsS hxseq using hmem_nat
  have hxs_bd : ∀ i (hi : i < k), 1 ≤ xs i hi ∧ xs i hi ≤ N := fun i hi =>
    Finset.mem_Icc.mp (hS (hxsS i hi))
  have hx01_ne : xs 0 (by omega) ≠ xs 1 (by omega) := by
    intro h
    have h0 := hxseq 0 (by omega)
    have h1 := hxseq 1 (by omega)
    rw [h] at h0
    have hd0 : d = 0 := by
      have : a + 0 = a + d := by simpa using h0.symm.trans h1
      exact (add_left_cancel this).symm
    exact hd hd0
  rcases lt_or_gt_of_ne hx01_ne with hlt | hgt
  · set δ : ℕ := xs 1 (by omega) - xs 0 (by omega)
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < N := by
      have h0 := hxs_bd 0 (by omega)
      have h1 := hxs_bd 1 (by omega)
      omega
    have hd_eq : (δ : ZMod p) = d := by
      have hsum : (xs 0 (by omega) : ZMod p) + (δ : ZMod p) = (xs 1 (by omega) : ZMod p) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hlt.le]
      have h0 : (xs 0 (by omega) : ZMod p) = a := by simpa using hxseq 0 (by omega)
      have h1 : (xs 1 (by omega) : ZMod p) = a + d := by simpa using hxseq 1 (by omega)
      calc (δ : ZMod p) = ((xs 0 (by omega) : ZMod p) + (δ : ZMod p)) - (xs 0 (by omega) : ZMod p) := by ring
        _ = (xs 1 (by omega) : ZMod p) - (xs 0 (by omega) : ZMod p) := by rw [hsum]
        _ = (a + d) - a := by rw [h0, h1]
        _ = d := by ring
    have hstep : ∀ i (hi : i + 1 < k), xs (i + 1) hi = xs i (by omega) + δ := by
      intro i hi
      have hcast : ((xs (i + 1) hi : ℕ) : ZMod p) = ((xs i (by omega) + δ : ℕ) : ZMod p) := by
        rw [Nat.cast_add, hd_eq, hxseq (i + 1) hi, hxseq i (by omega), Nat.cast_add, Nat.cast_one]
        ring
      have hbi := hxs_bd i (by omega)
      have hbi1 := hxs_bd (i + 1) hi
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    have hformula : ∀ i (hi : i < k), xs i hi = xs 0 (by omega) + i * δ := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih => intro hi; rw [hstep i hi, ih (by omega)]; ring
    refine hfree ⟨xs 0 (by omega), δ, hδ_pos, fun i hi => ?_⟩
    rw [← hformula i hi]
    exact hxsS i hi
  · set δ : ℕ := xs 0 (by omega) - xs 1 (by omega)
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < N := by
      have h0 := hxs_bd 0 (by omega)
      have h1 := hxs_bd 1 (by omega)
      omega
    have hd_eq : (δ : ZMod p) = -d := by
      have hsum : (xs 1 (by omega) : ZMod p) + (δ : ZMod p) = (xs 0 (by omega) : ZMod p) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hgt.le]
      have h0 : (xs 0 (by omega) : ZMod p) = a := by simpa using hxseq 0 (by omega)
      have h1 : (xs 1 (by omega) : ZMod p) = a + d := by simpa using hxseq 1 (by omega)
      calc (δ : ZMod p) = ((xs 1 (by omega) : ZMod p) + (δ : ZMod p)) - (xs 1 (by omega) : ZMod p) := by ring
        _ = (xs 0 (by omega) : ZMod p) - (xs 1 (by omega) : ZMod p) := by rw [hsum]
        _ = a - (a + d) := by rw [h0, h1]
        _ = -d := by ring
    have hstep : ∀ i (hi : i + 1 < k), xs (i + 1) hi + δ = xs i (by omega) := by
      intro i hi
      have hcast : ((xs (i + 1) hi + δ : ℕ) : ZMod p) = ((xs i (by omega) : ℕ) : ZMod p) := by
        rw [Nat.cast_add, hd_eq, hxseq (i + 1) hi, hxseq i (by omega), Nat.cast_add, Nat.cast_one]
        ring
      have hbi := hxs_bd i (by omega)
      have hbi1 := hxs_bd (i + 1) hi
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    have hrev : ∀ i (hi : i < k), xs (k - 1 - i) (by omega) = xs (k - 1) (by omega) + i * δ := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have hs := hstep (k - 1 - (i + 1)) (by omega)
        have hprev := ih (by omega)
        have hEq : xs (k - 1 - (i + 1) + 1) (by omega) = xs (k - 1 - i) (by omega) := by
          congr 1; omega
        rw [hEq] at hs
        have : xs (k - 1 - (i + 1)) (by omega) = xs (k - 1 - i) (by omega) + δ := by omega
        rw [this, hprev]
        ring
    refine hfree ⟨xs (k - 1) (by omega), δ, hδ_pos, fun i hi => ?_⟩
    rw [← hrev i hi]
    exact hxsS (k - 1 - i) (by omega)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R1.H1 := by
  classical
  intro h4 h5 k hk
  have hcyc : ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in Filter.atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 5 := by
    rcases eq_or_lt_of_le hk with rfl | hk5
    · exact h4
    · exact h5 k hk5
  obtain ⟨C, hC, hP⟩ := hcyc
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hP
  have hLog : Tendsto (fun L : ℕ => Real.log (L : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (max P₀ 2), hLog.eventually_gt_atTop (4 * C)]
    with L hLP₀ hlogC
  intro r hr χ
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · exact Fin.elim0 (χ 0)
  obtain ⟨c, S, hS_sub, hS_col, hS_card⟩ := exists_large_color_class L hrpos χ
  by_contra hno
  have hS_free : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
    rintro ⟨a, d, hd, hmem⟩
    exact hno ⟨a, d, c, hd, fun i hi => ⟨hS_sub (hmem i hi), hS_col _ (hmem i hi)⟩⟩
  have hP₀_le : P₀ ≤ L := (le_max_left _ _).trans hLP₀
  have hL2 : 2 ≤ L := (le_max_right _ _).trans hLP₀
  obtain ⟨p, hp, hp2L, hp4L⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * L) (by omega)
  obtain ⟨E, hEcard, hEfree⟩ :=
    cyclic_embed_no_wrap (by omega : 2 ≤ k) hp hp2L hS_sub hS_free
  have hEb := hP₀ p (by omega : P₀ ≤ p) hp E hEfree
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hlL : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hp_ge : (L : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show L ≤ p by omega)
  have hp_le : (p : ℝ) ≤ 4 * (L : ℝ) := by exact_mod_cast (show p ≤ 4 * L by omega)
  have hlog_le : Real.log (L : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log hLpos hp_ge
  have hlp : 0 < Real.log (p : ℝ) := lt_of_lt_of_le hlL hlog_le
  have hpow5 : Real.log (L : ℝ) ^ 5 ≤ Real.log (p : ℝ) ^ 5 :=
    pow_le_pow_left₀ hlL.le hlog_le 5
  have hScard_eq : (E.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hEcard
  rw [hScard_eq] at hEb
  have hupper : Real.log (L : ℝ) ^ 5 * (S.card : ℝ) ≤ 4 * C * (L : ℝ) := by
    have h1 : Real.log (p : ℝ) ^ 5 * (S.card : ℝ) ≤ C * (p : ℝ) := by
      have hdiv := (le_div_iff₀ (pow_pos hlp 5)).mp hEb
      linarith
    calc
      Real.log (L : ℝ) ^ 5 * (S.card : ℝ)
          ≤ Real.log (p : ℝ) ^ 5 * (S.card : ℝ) :=
            mul_le_mul_of_nonneg_right hpow5 (Nat.cast_nonneg _)
      _ ≤ C * (p : ℝ) := h1
      _ ≤ C * (4 * (L : ℝ)) := mul_le_mul_of_nonneg_left hp_le hC.le
      _ = 4 * C * (L : ℝ) := by ring
  have hlower : Real.log (L : ℝ) * (L : ℝ) ≤ Real.log (L : ℝ) ^ 5 * (S.card : ℝ) := by
    have hcardR : (L : ℝ) ≤ (r : ℝ) * (S.card : ℝ) := by exact_mod_cast hS_card
    have hcard_log : (L : ℝ) ≤ Real.log (L : ℝ) ^ 4 * (S.card : ℝ) :=
      hcardR.trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))
    calc
      Real.log (L : ℝ) * (L : ℝ)
          ≤ Real.log (L : ℝ) * (Real.log (L : ℝ) ^ 4 * (S.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hcard_log hlL.le
      _ = Real.log (L : ℝ) ^ 5 * (S.card : ℝ) := by ring
  have hstrict : 4 * C * (L : ℝ) < Real.log (L : ℝ) * (L : ℝ) :=
    mul_lt_mul_of_pos_right hlogC hLpos
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R1_H1_R1
