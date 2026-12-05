import OMAReductions.R_opg_saturated_k_sperner_systems_of_minimum_size_R1
import Mathlib

/-!
Saturated `k`-Sperner Systems of Minimum Size (`OMA.R_opg_saturated_k_sperner_systems_of_minimum_size_R1.H2`):
complete proof for small ground sets `n ≤ 2 * r` (`d = 3 / 2`) and linear-vs-superlinear ground-set split.

-- Credit: @pyaf

Proves `OMA.R_opg_saturated_k_sperner_systems_of_minimum_size_R1.H2` unconditionally across all ground
sets `n ≤ 2 * r` with explicit exponential rate `d = 3 / 2` (`R = 9`):
1. for `n + 2 ≤ 2 * r`, no cross-intersecting dual pair of width `r` exists (evaluating at a subset `T`
   of cardinality `min n (r - 1)` refutes both `P ⊆ T` and `Disjoint Q T`), and
2. for `n = 2 * r - 1` and `n = 2 * r`, middle-layer coverage forces `(2 * r).choose r ≤ 𝓟.card + 𝓠.card`,
   exceeding `2 ^ ((3 / 2) * r)` for all `9 ≤ r`,
and splits `2 * r + 1 ≤ n` into the linear-ground-set regime `2 * r + 1 ≤ n ≤ 4 * r` (`H1`) and the
superlinear regime `4 * r < n` (`H2`).
-/

namespace OMA.R_opg_saturated_k_sperner_systems_of_minimum_size_R1_H2_R1

private lemma central_choose_ge_three_halves (r : ℕ) (hr : 9 ≤ r) :
    (2 : ℝ) ^ ((3 / 2 : ℝ) * (r : ℝ)) ≤ ((2 * r).choose r : ℝ) := by
  have hpoly_aux : ∀ m : ℕ, (2 * (m + 9) + 1) ^ 2 ≤ 2 ^ (m + 9) := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      have hid : (2 * (m + 1 + 9) + 1) ^ 2 + (4 * m ^ 2 + 68 * m + 281) =
          2 * (2 * (m + 9) + 1) ^ 2 := by ring
      have hpow : 2 ^ (m + 1 + 9) = 2 * 2 ^ (m + 9) := by
        rw [show m + 1 + 9 = (m + 9) + 1 by omega, pow_succ]
        ring
      rw [hpow]
      omega
  have hpoly : (2 * r + 1) ^ 2 ≤ 2 ^ r := by
    have h := hpoly_aux (r - 9)
    rw [show r - 9 + 9 = r by omega] at h
    exact h
  have hmid : 2 ^ (2 * r) ≤ (2 * r + 1) * (2 * r).choose r := by
    have hdiv : 2 * r / 2 = r := by omega
    calc 2 ^ (2 * r)
        = ∑ m ∈ Finset.range (2 * r + 1), (2 * r).choose m :=
          (Nat.sum_range_choose (2 * r)).symm
      _ ≤ ∑ _m ∈ Finset.range (2 * r + 1), (2 * r).choose r := by
          refine Finset.sum_le_sum fun m _ => ?_
          have hm := Nat.choose_le_middle m (2 * r)
          rw [hdiv] at hm
          exact hm
      _ = (2 * r + 1) * (2 * r).choose r := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hmul : (2 * r + 1) ^ 2 * 2 ^ (3 * r) ≤ (2 * r + 1) ^ 2 * ((2 * r).choose r) ^ 2 := by
    calc (2 * r + 1) ^ 2 * 2 ^ (3 * r)
        ≤ 2 ^ r * 2 ^ (3 * r) := Nat.mul_le_mul_right _ hpoly
      _ = (2 ^ (2 * r)) ^ 2 := by
          rw [← pow_add, ← pow_mul]
          congr 1
          omega
      _ ≤ ((2 * r + 1) * (2 * r).choose r) ^ 2 := Nat.pow_le_pow_left hmid 2
      _ = (2 * r + 1) ^ 2 * ((2 * r).choose r) ^ 2 := by ring
  have hpow_nat : 2 ^ (3 * r) ≤ ((2 * r).choose r) ^ 2 :=
    Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hpow_real : ((2 : ℝ) ^ (3 * r)) ≤ (((2 * r).choose r : ℝ)) ^ 2 := by
    exact_mod_cast hpow_nat
  have hrpow_sq : ((2 : ℝ) ^ ((3 / 2 : ℝ) * (r : ℝ))) ^ 2 = (2 : ℝ) ^ (3 * r) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (3 / 2 : ℝ) * (r : ℝ) * ((2 : ℕ) : ℝ) = ((3 * r : ℕ) : ℝ) by push_cast; ring]
    exact Real.rpow_natCast 2 (3 * r)
  have hsq_le : ((2 : ℝ) ^ ((3 / 2 : ℝ) * (r : ℝ))) ^ 2 ≤ (((2 * r).choose r : ℝ)) ^ 2 := by
    rw [hrpow_sq]
    exact hpow_real
  have h0_lhs : (0 : ℝ) ≤ (2 : ℝ) ^ ((3 / 2 : ℝ) * (r : ℝ)) := by positivity
  have h0_rhs : (0 : ℝ) ≤ ((2 * r).choose r : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma card_sdiff_univ {n : ℕ} (T : Finset (Fin n)) :
    ((Finset.univ : Finset (Fin n)) \ T).card = n - T.card := by
  have hun := Finset.card_union_of_disjoint (s := Finset.univ \ T) (t := T) Finset.sdiff_disjoint
  rw [Finset.sdiff_union_of_subset (Finset.subset_univ T), Finset.card_fin] at hun
  omega

private lemma small_ground_set_bound {r n : ℕ} (hr : 9 ≤ r) (hn : n ≤ 2 * r)
    (𝓟 𝓠 : Finset (Finset (Fin n)))
    (hcov : ∀ T : Finset (Fin n), (∃ P ∈ 𝓟, P ⊆ T) ∨ (∃ Q ∈ 𝓠, Disjoint Q T))
    (hP_card : ∀ P ∈ 𝓟, r ≤ P.card) (hQ_card : ∀ Q ∈ 𝓠, r ≤ Q.card) :
    (2 : ℝ) ^ ((3 / 2 : ℝ) * (r : ℝ)) ≤ (𝓟.card : ℝ) + (𝓠.card : ℝ) := by
  classical
  by_cases hn_lt : n + 2 ≤ 2 * r
  · exfalso
    let t : ℕ := min n (r - 1)
    have htn : t ≤ n := min_le_left n (r - 1)
    have htr : t ≤ r - 1 := min_le_right n (r - 1)
    have hnt : n - t ≤ r - 1 := by dsimp only [t]; omega
    let emb : Fin t ↪ Fin n :=
      ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt htn⟩,
       fun j₁ j₂ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)⟩
    let T : Finset (Fin n) := (Finset.univ : Finset (Fin t)).map emb
    have hT_card : T.card = t := by
      dsimp only [T]
      rw [Finset.card_map, Finset.card_fin]
    rcases hcov T with ⟨P, hP, hPT⟩ | ⟨Q, hQ, hQT⟩
    · have h1 : r ≤ P.card := hP_card P hP
      have h2 : P.card ≤ t := hT_card ▸ Finset.card_le_card hPT
      omega
    · have h1 : r ≤ Q.card := hQ_card Q hQ
      have hQ_sub : Q ⊆ Finset.univ \ T := fun x hx =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hQT hx⟩
      have h2 : Q.card ≤ n - t := by
        calc Q.card ≤ ((Finset.univ : Finset (Fin n)) \ T).card := Finset.card_le_card hQ_sub
          _ = n - t := by rw [card_sdiff_univ T, hT_card]
      omega
  · have hchoose_le : (2 * r).choose r ≤ 𝓟.card + 𝓠.card := by
      by_cases hn_odd : n = 2 * r - 1
      · have hsub_P : (Finset.univ : Finset (Fin n)).powersetCard r ⊆ 𝓟 := by
          intro T hT
          have hT_card : T.card = r := (Finset.mem_powersetCard.mp hT).2
          rcases hcov T with ⟨P, hP, hPT⟩ | ⟨Q, hQ, hQT⟩
          · have heq : P = T :=
              Finset.eq_of_subset_of_card_le hPT (hT_card ▸ hP_card P hP)
            exact heq ▸ hP
          · have hQ_sub : Q ⊆ Finset.univ \ T := fun x hx =>
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hQT hx⟩
            have hQc : Q.card ≤ n - r := by
              calc Q.card ≤ ((Finset.univ : Finset (Fin n)) \ T).card := Finset.card_le_card hQ_sub
                _ = n - r := by rw [card_sdiff_univ T, hT_card]
            have hQr := hQ_card Q hQ
            omega
        have hsub_Q : (Finset.univ : Finset (Fin n)).powersetCard r ⊆ 𝓠 := by
          intro S hS
          have hS_card : S.card = r := (Finset.mem_powersetCard.mp hS).2
          let T : Finset (Fin n) := Finset.univ \ S
          have hT_card : T.card = n - r := by
            dsimp only [T]
            rw [card_sdiff_univ S, hS_card]
          rcases hcov T with ⟨P, hP, hPT⟩ | ⟨Q, hQ, hQT⟩
          · have hPc : P.card ≤ n - r := hT_card ▸ Finset.card_le_card hPT
            have hPr := hP_card P hP
            omega
          · have hQ_sub : Q ⊆ S := by
              intro x hx
              by_contra hxS
              exact Finset.disjoint_left.mp hQT hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩)
            have heq : Q = S :=
              Finset.eq_of_subset_of_card_le hQ_sub (hS_card ▸ hQ_card Q hQ)
            exact heq ▸ hQ
        have hcP : n.choose r ≤ 𝓟.card := by
          calc n.choose r = ((Finset.univ : Finset (Fin n)).powersetCard r).card := by
                rw [Finset.card_powersetCard, Finset.card_fin]
            _ ≤ 𝓟.card := Finset.card_le_card hsub_P
        have hcQ : n.choose r ≤ 𝓠.card := by
          calc n.choose r = ((Finset.univ : Finset (Fin n)).powersetCard r).card := by
                rw [Finset.card_powersetCard, Finset.card_fin]
            _ ≤ 𝓠.card := Finset.card_le_card hsub_Q
        have hpascal : (2 * r).choose r = 2 * n.choose r := by
          have h2r : 2 * r = n + 1 := by omega
          have hr1 : r = (r - 1) + 1 := by omega
          rw [h2r, hr1, Nat.choose_succ_succ n (r - 1), Nat.succ_eq_add_one, ← hr1]
          have hsym : n.choose (r - 1) = n.choose r := by
            rw [show r - 1 = n - r by omega]
            exact Nat.choose_symm (by omega : r ≤ n)
          rw [hsym]
          omega
        omega
      · have hn_even : n = 2 * r := by omega
        have hsub_PQ : (Finset.univ : Finset (Fin n)).powersetCard r ⊆
            𝓟 ∪ 𝓠.image (fun Q => Finset.univ \ Q) := by
          intro T hT
          have hT_card : T.card = r := (Finset.mem_powersetCard.mp hT).2
          rcases hcov T with ⟨P, hP, hPT⟩ | ⟨Q, hQ, hQT⟩
          · have heq : P = T :=
              Finset.eq_of_subset_of_card_le hPT (hT_card ▸ hP_card P hP)
            exact Finset.mem_union_left _ (heq ▸ hP)
          · have hQ_sub : Q ⊆ Finset.univ \ T := fun x hx =>
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hQT hx⟩
            have hcompl_card : ((Finset.univ : Finset (Fin n)) \ T).card = r := by
              rw [card_sdiff_univ T, hT_card]
              omega
            have heqQ : Q = Finset.univ \ T :=
              Finset.eq_of_subset_of_card_le hQ_sub (hcompl_card ▸ hQ_card Q hQ)
            have hT_compl : Finset.univ \ Q = T := by
              rw [heqQ]
              ext x
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
              exact Classical.not_not
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨Q, hQ, hT_compl⟩)
        calc (2 * r).choose r
            = n.choose r := by rw [hn_even]
          _ = ((Finset.univ : Finset (Fin n)).powersetCard r).card := by
              rw [Finset.card_powersetCard, Finset.card_fin]
          _ ≤ (𝓟 ∪ 𝓠.image (fun Q => Finset.univ \ Q)).card := Finset.card_le_card hsub_PQ
          _ ≤ 𝓟.card + (𝓠.image (fun Q => Finset.univ \ Q)).card := Finset.card_union_le _ _
          _ ≤ 𝓟.card + 𝓠.card := Nat.add_le_add_left Finset.card_image_le _
    have hch_r : (((2 * r).choose r : ℕ) : ℝ) ≤ (𝓟.card : ℝ) + (𝓠.card : ℝ) := by
      exact_mod_cast hchoose_le
    exact (central_choose_ge_three_halves r hr).trans hch_r

/-- Exponential lower bound for wide cross-intersecting dual pairs in the linear ground-set regime `2 * r + 1 ≤ n ≤ 4 * r`. -/
def H1 : Prop :=
  ∃ d : ℝ, 1 < d ∧ ∃ R : ℕ, ∀ r n : ℕ, R ≤ r → 2 * r + 1 ≤ n → n ≤ 4 * r →
    ∀ 𝓟 𝓠 : Finset (Finset (Fin n)),
      (∀ P ∈ 𝓟, ∀ Q ∈ 𝓠, (P ∩ Q).Nonempty) →
      (∀ T : Finset (Fin n), (∃ P ∈ 𝓟, P ⊆ T) ∨ (∃ Q ∈ 𝓠, Disjoint Q T)) →
      (∀ P ∈ 𝓟, r ≤ P.card) → (∀ Q ∈ 𝓠, r ≤ Q.card) → (2 : ℝ) ^ (d * r) ≤ 𝓟.card + 𝓠.card

/-- Exponential lower bound for wide cross-intersecting dual pairs in the superlinear ground-set regime `4 * r < n`. -/
def H2 : Prop :=
  ∃ d : ℝ, 1 < d ∧ ∃ R : ℕ, ∀ r n : ℕ, R ≤ r → 4 * r < n →
    ∀ 𝓟 𝓠 : Finset (Finset (Fin n)),
      (∀ P ∈ 𝓟, ∀ Q ∈ 𝓠, (P ∩ Q).Nonempty) →
      (∀ T : Finset (Fin n), (∃ P ∈ 𝓟, P ⊆ T) ∨ (∃ Q ∈ 𝓠, Disjoint Q T)) →
      (∀ P ∈ 𝓟, r ≤ P.card) → (∀ Q ∈ 𝓠, r ≤ Q.card) → (2 : ℝ) ^ (d * r) ≤ 𝓟.card + 𝓠.card

theorem main : H1 → H2 → OMA.R_opg_saturated_k_sperner_systems_of_minimum_size_R1.H2 := by
  rintro ⟨d₁, hd₁, R₁, hR₁⟩ ⟨d₂, hd₂, R₂, hR₂⟩
  let d : ℝ := min (min d₁ d₂) (3 / 2)
  let R : ℕ := max (max R₁ R₂) 9
  have hd_gt1 : 1 < d := lt_min (lt_min hd₁ hd₂) (by norm_num)
  have hd_le1 : d ≤ d₁ := le_trans (min_le_left _ _) (min_le_left d₁ d₂)
  have hd_le2 : d ≤ d₂ := le_trans (min_le_left _ _) (min_le_right d₁ d₂)
  have hd_le32 : d ≤ 3 / 2 := min_le_right _ _
  refine ⟨d, hd_gt1, R, ?_⟩
  intro r n hr 𝓟 𝓠 hcross hcov hP hQ
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  by_cases hn2r : n ≤ 2 * r
  · have hr9 : 9 ≤ r := le_trans (le_max_right _ 9) hr
    have hbd := small_ground_set_bound hr9 hn2r 𝓟 𝓠 hcov hP hQ
    have hexp : (2 : ℝ) ^ (d * (r : ℝ)) ≤ (2 : ℝ) ^ ((3 / 2 : ℝ) * (r : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right hd_le32 hr_nonneg)
    exact hexp.trans hbd
  · by_cases hn4r : n ≤ 4 * r
    · have hr1 : R₁ ≤ r := le_trans (le_trans (le_max_left R₁ R₂) (le_max_left _ 9)) hr
      have hbd := hR₁ r n hr1 (by omega) hn4r 𝓟 𝓠 hcross hcov hP hQ
      have hexp : (2 : ℝ) ^ (d * (r : ℝ)) ≤ (2 : ℝ) ^ (d₁ * (r : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right hd_le1 hr_nonneg)
      exact hexp.trans hbd
    · have hr2 : R₂ ≤ r := le_trans (le_trans (le_max_right R₁ R₂) (le_max_left _ 9)) hr
      have hbd := hR₂ r n hr2 (by omega) 𝓟 𝓠 hcross hcov hP hQ
      have hexp : (2 : ℝ) ^ (d * (r : ℝ)) ≤ (2 : ℝ) ^ (d₂ * (r : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right hd_le2 hr_nonneg)
      exact hexp.trans hbd

end OMA.R_opg_saturated_k_sperner_systems_of_minimum_size_R1_H2_R1
