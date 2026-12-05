import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3

-- Problem: Erdos101.erdos_101.R1.H1.R1.H1.R3.H1
-- Credit: @mijuny

namespace Erdos101R1H1R1H1R3H1Aux

open EuclideanGeometry
open scoped BigOperators Classical

lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1
  ext x
  by_cases h : p x <;> simp [h]

lemma pow_one_sub_le_inv {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (m : ℕ) :
    (1 - y) ^ m ≤ (1 + (m : ℝ) * y)⁻¹ := by
  have h1y : 0 < 1 + y := by linarith
  have hstep : 1 - y ≤ (1 + y)⁻¹ := by
    rw [← one_div, le_div_iff₀ h1y]
    nlinarith
  have hpow : (1 - y) ^ m ≤ ((1 + y) ^ m)⁻¹ := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by linarith) hstep m
  have hbern : 1 + (m : ℝ) * y ≤ (1 + y) ^ m := one_add_mul_le_pow (by linarith) m
  have hmy : 0 < 1 + (m : ℝ) * y := by positivity
  exact hpow.trans (inv_anti₀ hmy hbern)

lemma card_avoid_subset (U : Finset ℝ²) (T : Finset U) (m : ℕ) :
    ((Finset.univ : Finset (Fin m → U)).filter (fun f => ∀ k : Fin m, f k ∉ T)).card =
      (U.card - T.card) ^ m := by
  let e : {f : Fin m → U // ∀ k : Fin m, f k ∉ T} ≃ (Fin m → {x : U // x ∉ T}) :=
    { toFun := fun f k => ⟨f.1 k, f.2 k⟩
      invFun := fun g => ⟨fun k => (g k).1, fun k => (g k).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun,
    Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, Fintype.card_fin]

lemma card_hit_one (U : Finset ℝ²) (hU1 : 1 ≤ U.card) (m : ℕ) (x : U) :
    (((Finset.univ : Finset (Fin m → U)).filter (fun f => ∃ k : Fin m, f k = x)).card : ℝ) =
      (1 - (((U.card : ℝ) - 1) / (U.card : ℝ)) ^ m) * (U.card : ℝ) ^ m := by
  have hu : (U.card : ℝ) ≠ 0 := by exact_mod_cast (show U.card ≠ 0 by omega)
  have hcompl :
      ((Finset.univ : Finset (Fin m → U)).filter (fun f => ∃ k : Fin m, f k = x)).card +
      ((Finset.univ : Finset (Fin m → U)).filter (fun f => ¬ ∃ k : Fin m, f k = x)).card =
        U.card ^ m := by
    simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using
      card_filter_add_not (Finset.univ : Finset (Fin m → U)) (fun f => ∃ k : Fin m, f k = x)
  have havoid :
      ((Finset.univ : Finset (Fin m → U)).filter (fun f => ¬ ∃ k : Fin m, f k = x)).card =
        (U.card - 1) ^ m := by
    have heq :
        (Finset.univ : Finset (Fin m → U)).filter (fun f => ¬ ∃ k : Fin m, f k = x) =
        (Finset.univ : Finset (Fin m → U)).filter (fun f => ∀ k : Fin m, f k ∉ ({x} : Finset U)) := by
      ext f; simp
    rw [heq, card_avoid_subset, Finset.card_singleton]
  have hnat : ((Finset.univ : Finset (Fin m → U)).filter (fun f => ∃ k : Fin m, f k = x)).card +
      (U.card - 1) ^ m = U.card ^ m := by
    rw [← havoid]; exact hcompl
  have hreal : (((Finset.univ : Finset (Fin m → U)).filter (fun f => ∃ k : Fin m, f k = x)).card : ℝ) +
      ((U.card : ℝ) - 1) ^ m = (U.card : ℝ) ^ m := by
    have hcast : ((U.card - 1 : ℕ) : ℝ) = (U.card : ℝ) - 1 := by simpa using Nat.cast_sub hU1
    have h1 : (((Finset.univ : Finset (Fin m → U)).filter (fun f => ∃ k : Fin m, f k = x)).card : ℝ) +
        (((U.card - 1 : ℕ) : ℝ) ^ m) = (U.card : ℝ) ^ m := by exact_mod_cast hnat
    rwa [hcast] at h1
  rw [sub_mul, one_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero m hu)]
  linarith

lemma card_hit_two_le (U : Finset ℝ²) (hU2 : 2 ≤ U.card) (m : ℕ)
    {x y : U} (hxy : x ≠ y) :
    (((Finset.univ : Finset (Fin m → U)).filter
      (fun f => (∃ k : Fin m, f k = x) ∧ (∃ k : Fin m, f k = y))).card : ℝ) ≤
      (1 - (((U.card : ℝ) - 1) / (U.card : ℝ)) ^ m) ^ 2 * (U.card : ℝ) ^ m := by
  have hu_pos : (0 : ℝ) < U.card := by exact_mod_cast (show 0 < U.card by omega)
  have hu : (U.card : ℝ) ≠ 0 := ne_of_gt hu_pos
  let Sx := (Finset.univ : Finset (Fin m → U)).filter (fun f => ∃ k : Fin m, f k = x)
  let Sy := (Finset.univ : Finset (Fin m → U)).filter (fun f => ∃ k : Fin m, f k = y)
  have hinter_eq :
      (Finset.univ : Finset (Fin m → U)).filter
        (fun f => (∃ k : Fin m, f k = x) ∧ (∃ k : Fin m, f k = y)) = Sx ∩ Sy := by
    ext f; simp [Sx, Sy]
  have hunion_eq :
      (Finset.univ : Finset (Fin m → U)).filter
        (fun f => (∃ k : Fin m, f k = x) ∨ (∃ k : Fin m, f k = y)) = Sx ∪ Sy := by
    ext f; simp [Sx, Sy]
  have havoid2 :
      ((Finset.univ : Finset (Fin m → U)).filter
        (fun f => ¬ ((∃ k : Fin m, f k = x) ∨ (∃ k : Fin m, f k = y)))).card =
        (U.card - 2) ^ m := by
    have heq :
        (Finset.univ : Finset (Fin m → U)).filter
          (fun f => ¬ ((∃ k : Fin m, f k = x) ∨ (∃ k : Fin m, f k = y))) =
        (Finset.univ : Finset (Fin m → U)).filter
          (fun f => ∀ k : Fin m, f k ∉ ({x, y} : Finset U)) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or, not_exists]
      exact ⟨fun h k => ⟨h.1 k, h.2 k⟩, fun h => ⟨fun k => (h k).1, fun k => (h k).2⟩⟩
    rw [heq, card_avoid_subset, Finset.card_pair hxy]
  have hunion_add : (Sx ∪ Sy).card + (U.card - 2) ^ m = U.card ^ m := by
    rw [← hunion_eq, ← havoid2]
    simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using
      card_filter_add_not (Finset.univ : Finset (Fin m → U))
        (fun f => (∃ k : Fin m, f k = x) ∨ (∃ k : Fin m, f k = y))
  have hinc : (Sx ∪ Sy).card + (Sx ∩ Sy).card = Sx.card + Sy.card :=
    Finset.card_union_add_card_inter Sx Sy
  have hSx : (Sx.card : ℝ) = (1 - (((U.card : ℝ) - 1) / (U.card : ℝ)) ^ m) * (U.card : ℝ) ^ m :=
    card_hit_one U (by omega) m x
  have hSy : (Sy.card : ℝ) = (1 - (((U.card : ℝ) - 1) / (U.card : ℝ)) ^ m) * (U.card : ℝ) ^ m :=
    card_hit_one U (by omega) m y
  have hunion_r : ((Sx ∪ Sy).card : ℝ) + ((U.card : ℝ) - 2) ^ m = (U.card : ℝ) ^ m := by
    have hcast : ((U.card - 2 : ℕ) : ℝ) = (U.card : ℝ) - 2 := Nat.cast_sub hU2
    have h1 : ((Sx ∪ Sy).card : ℝ) + (((U.card - 2 : ℕ) : ℝ) ^ m) = (U.card : ℝ) ^ m := by
      exact_mod_cast hunion_add
    rwa [hcast] at h1
  have hinc_r : ((Sx ∪ Sy).card : ℝ) + ((Sx ∩ Sy).card : ℝ) = (Sx.card : ℝ) + (Sy.card : ℝ) := by
    exact_mod_cast hinc
  have hsq_le : ((U.card : ℝ) - 2) / (U.card : ℝ) ≤ (((U.card : ℝ) - 1) / (U.card : ℝ)) ^ 2 := by
    have hdiff : (((U.card : ℝ) - 1) / (U.card : ℝ)) ^ 2 - ((U.card : ℝ) - 2) / (U.card : ℝ) =
        1 / (U.card : ℝ) ^ 2 := by
      field_simp
      ring
    have hpos : (0 : ℝ) ≤ 1 / (U.card : ℝ) ^ 2 := by positivity
    linarith
  have hpow_le : (((U.card : ℝ) - 2) / (U.card : ℝ)) ^ m ≤
      ((((U.card : ℝ) - 1) / (U.card : ℝ)) ^ m) ^ 2 := by
    have h0 : (0 : ℝ) ≤ ((U.card : ℝ) - 2) / (U.card : ℝ) := by
      have : (2 : ℝ) ≤ U.card := by exact_mod_cast hU2
      exact div_nonneg (by linarith) (le_of_lt hu_pos)
    calc (((U.card : ℝ) - 2) / (U.card : ℝ)) ^ m
        ≤ ((((U.card : ℝ) - 1) / (U.card : ℝ)) ^ 2) ^ m := pow_le_pow_left₀ h0 hsq_le m
      _ = ((((U.card : ℝ) - 1) / (U.card : ℝ)) ^ m) ^ 2 := by rw [← pow_mul, mul_comm 2 m, pow_mul]
  have hpow_mul : ((U.card : ℝ) - 2) ^ m ≤
      ((((U.card : ℝ) - 1) / (U.card : ℝ)) ^ m) ^ 2 * (U.card : ℝ) ^ m := by
    have h1 := mul_le_mul_of_nonneg_right hpow_le (pow_nonneg (le_of_lt hu_pos) m)
    rwa [div_pow, div_mul_cancel₀ _ (pow_ne_zero m hu)] at h1
  rw [hinter_eq]
  nlinarith

lemma stage1_bad_bound (U : Finset ℝ²) (hU2 : 2 ≤ U.card)
    (m : ℕ) (hm_pos : 0 < m) (hmu : m ≤ U.card)
    (d : ℕ) (hd_pos : 0 < d) (a : Fin d → U) (ha : Function.Injective a) :
    (((Finset.univ : Finset (Fin m → U)).filter
      (fun f => (((Finset.univ.image a).filter (fun x => ∃ k : Fin m, f k = x)).card : ℝ) <
        (d : ℝ) * (m : ℝ) / (4 * (U.card : ℝ)))).card : ℝ) ≤
      (8 * (U.card : ℝ) / ((d : ℝ) * (m : ℝ))) * (U.card : ℝ) ^ m := by
  let u : ℝ := (U.card : ℝ)
  have hu_pos : 0 < u := by dsimp only [u]; exact_mod_cast (show 0 < U.card by omega)
  have hm_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hd_r : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have hmu_r : (m : ℝ) ≤ u := by dsimp only [u]; exact_mod_cast hmu
  let Aset : Finset U := Finset.univ.image a
  have hAset_card : Aset.card = d := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
  let Z : (Fin m → U) → ℕ := fun f => (Aset.filter (fun x => ∃ k : Fin m, f k = x)).card
  let p₁ : ℝ := 1 - ((u - 1) / u) ^ m
  have hp₁_lb : (m : ℝ) / (2 * u) ≤ p₁ := by
    have hy0 : (0 : ℝ) ≤ 1 / u := by positivity
    have hy1 : (1 : ℝ) / u ≤ 1 := by
      rw [div_le_one hu_pos]
      dsimp only [u]
      exact_mod_cast (show 1 ≤ U.card by omega)
    have heq : (u - 1) / u = 1 - 1 / u := by field_simp
    have hpow : ((u - 1) / u) ^ m ≤ (1 + (m : ℝ) * (1 / u))⁻¹ := by
      rw [heq]; exact pow_one_sub_le_inv hy0 hy1 m
    let t : ℝ := (m : ℝ) * (1 / u)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by
      change (m : ℝ) * (1 / u) ≤ 1
      rw [mul_one_div, div_le_one hu_pos]
      exact hmu_r
    have hinv : (1 + t)⁻¹ ≤ 1 - t / 2 := by
      have h1t : 0 < 1 + t := by linarith
      rw [← one_div, div_le_iff₀ h1t]
      nlinarith
    have htm : t / 2 = (m : ℝ) / (2 * u) := by
      change (m : ℝ) * (1 / u) / 2 = (m : ℝ) / (2 * u)
      ring
    change (m : ℝ) / (2 * u) ≤ 1 - ((u - 1) / u) ^ m
    linarith
  let μ : ℝ := (d : ℝ) * p₁
  have hμ_lb : (d : ℝ) * (m : ℝ) / (2 * u) ≤ μ := by
    change (d : ℝ) * (m : ℝ) / (2 * u) ≤ (d : ℝ) * p₁
    simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hp₁_lb (le_of_lt hd_r)
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hμ_lb
  have hsumZ : (∑ f : Fin m → U, (Z f : ℝ)) = μ * u ^ m := by
    have hswap : (∑ f : Fin m → U, Z f) =
        ∑ x ∈ Aset, ((Finset.univ : Finset (Fin m → U)).filter (fun f => ∃ k : Fin m, f k = x)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := (Finset.univ : Finset (Fin m → U))) (t := Aset)
        (r := fun (f : Fin m → U) (x : U) => ∃ k : Fin m, f k = x)
    have hcast : (∑ f : Fin m → U, (Z f : ℝ)) =
        ∑ x ∈ Aset, (((Finset.univ : Finset (Fin m → U)).filter
          (fun f => ∃ k : Fin m, f k = x)).card : ℝ) := by
      exact_mod_cast hswap
    rw [hcast]
    have hterm : ∀ x ∈ Aset,
        (((Finset.univ : Finset (Fin m → U)).filter (fun f => ∃ k : Fin m, f k = x)).card : ℝ) =
          p₁ * u ^ m := fun x _ => card_hit_one U (by omega) m x
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hAset_card, nsmul_eq_mul]
    ring
  have hsumZ2 : (∑ f : Fin m → U, (Z f : ℝ) ^ 2) ≤ (μ + μ ^ 2) * u ^ m := by
    have hsq_each : ∀ f : Fin m → U, (Z f : ℝ) ^ 2 =
        ∑ x ∈ Aset, ∑ y ∈ Aset,
          if (∃ k : Fin m, f k = x) ∧ (∃ k : Fin m, f k = y) then (1 : ℝ) else 0 := by
      intro f
      have hZf : (Z f : ℝ) = ∑ x ∈ Aset, if ∃ k : Fin m, f k = x then (1 : ℝ) else 0 := by
        simp [Z, Finset.sum_boole]
      rw [sq, hZf, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp_all
    calc (∑ f : Fin m → U, (Z f : ℝ) ^ 2)
        = ∑ f : Fin m → U, ∑ x ∈ Aset, ∑ y ∈ Aset,
            if (∃ k : Fin m, f k = x) ∧ (∃ k : Fin m, f k = y) then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun f _ => hsq_each f
      _ = ∑ x ∈ Aset, ∑ y ∈ Aset, ∑ f : Fin m → U,
            if (∃ k : Fin m, f k = x) ∧ (∃ k : Fin m, f k = y) then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ ≤ ∑ x ∈ Aset, ∑ y ∈ Aset, ((if x = y then p₁ else 0) + p₁ ^ 2) * u ^ m := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          rw [Finset.sum_boole]
          by_cases hxy : x = y
          · subst hxy
            have heq : (Finset.univ : Finset (Fin m → U)).filter
                (fun f => (∃ k : Fin m, f k = x) ∧ (∃ k : Fin m, f k = x)) =
                (Finset.univ : Finset (Fin m → U)).filter (fun f => ∃ k : Fin m, f k = x) := by
              ext f; simp
            rw [heq, card_hit_one U (by omega) m x, if_pos rfl]
            nlinarith [pow_nonneg (le_of_lt hu_pos) m, sq_nonneg p₁]
          · rw [if_neg hxy, zero_add]
            exact card_hit_two_le U hU2 m hxy
      _ = (μ + μ ^ 2) * u ^ m := by
          simp only [add_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          have hdiag : (∑ x ∈ Aset, ∑ y ∈ Aset, (if x = y then p₁ else 0) * u ^ m) =
              (d : ℝ) * p₁ * u ^ m := by
            have hinner : ∀ x ∈ Aset, (∑ y ∈ Aset, (if x = y then p₁ else 0) * u ^ m) = p₁ * u ^ m := by
              intro x hx
              rw [← Finset.sum_mul, Finset.sum_ite_eq Aset x (fun _ => p₁), if_pos hx]
            rw [Finset.sum_congr rfl hinner, Finset.sum_const, hAset_card, nsmul_eq_mul]
            ring
          rw [hdiag, hAset_card]
          dsimp only [μ]
          ring
  have hvar : (∑ f : Fin m → U, ((Z f : ℝ) - μ) ^ 2) ≤ μ * u ^ m := by
    have hexp : (∑ f : Fin m → U, ((Z f : ℝ) - μ) ^ 2) =
        (∑ f : Fin m → U, (Z f : ℝ) ^ 2) - 2 * μ * (∑ f : Fin m → U, (Z f : ℝ)) +
          μ ^ 2 * u ^ m := by
      have hcard : ((Finset.univ : Finset (Fin m → U)).card : ℝ) = u ^ m := by
        simp [u, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      calc (∑ f : Fin m → U, ((Z f : ℝ) - μ) ^ 2)
          = ∑ f : Fin m → U, ((Z f : ℝ) ^ 2 - 2 * μ * (Z f : ℝ) + μ ^ 2) :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ = (∑ f : Fin m → U, (Z f : ℝ) ^ 2) - ∑ f : Fin m → U, 2 * μ * (Z f : ℝ) +
              ∑ _f : Fin m → U, μ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ f : Fin m → U, (Z f : ℝ) ^ 2) - 2 * μ * (∑ f : Fin m → U, (Z f : ℝ)) +
              μ ^ 2 * u ^ m := by
            rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard, mul_comm (u ^ m)]
    rw [hexp, hsumZ]
    linarith
  let Bad₁ : Finset (Fin m → U) := Finset.univ.filter (fun f => (Z f : ℝ) < μ / 2)
  have hBad₁_le : (Bad₁.card : ℝ) ≤ (8 * u / ((d : ℝ) * (m : ℝ))) * u ^ m := by
    have hcheb : (Bad₁.card : ℝ) * (μ / 2) ^ 2 ≤ μ * u ^ m := by
      calc (Bad₁.card : ℝ) * (μ / 2) ^ 2
          = ∑ _f ∈ Bad₁, (μ / 2) ^ 2 := by simp
        _ ≤ ∑ f ∈ Bad₁, ((Z f : ℝ) - μ) ^ 2 := by
            refine Finset.sum_le_sum fun f hf => ?_
            have hlt : (Z f : ℝ) < μ / 2 := (Finset.mem_filter.mp hf).2
            nlinarith
        _ ≤ ∑ f : Fin m → U, ((Z f : ℝ) - μ) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        _ ≤ μ * u ^ m := hvar
    have h4 : (Bad₁.card : ℝ) ≤ (4 / μ) * u ^ m := by
      have h1 : (Bad₁.card : ℝ) * μ ^ 2 ≤ 4 * μ * u ^ m := by linarith
      have h2 : (Bad₁.card : ℝ) * μ ≤ 4 * u ^ m := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ_pos]
      exact h2
    have h4_le : 4 / μ ≤ 8 * u / ((d : ℝ) * (m : ℝ)) := by
      rw [div_le_div_iff₀ hμ_pos (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hμ_lb (show (0 : ℝ) ≤ 8 * u by positivity)
      have h2 : 8 * u * ((d : ℝ) * (m : ℝ) / (2 * u)) = 4 * ((d : ℝ) * (m : ℝ)) := by
        field_simp
        ring
      linarith
    exact h4.trans (mul_le_mul_of_nonneg_right h4_le (pow_nonneg (le_of_lt hu_pos) m))
  have hsub_bad :
      (Finset.univ : Finset (Fin m → U)).filter
        (fun f => (Z f : ℝ) < (d : ℝ) * (m : ℝ) / (4 * u)) ⊆ Bad₁ := by
    intro f hf
    have hlt := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hhalf : (d : ℝ) * (m : ℝ) / (4 * u) = ((d : ℝ) * (m : ℝ) / (2 * u)) / 2 := by ring
    linarith
  have hsub_r : (((Finset.univ : Finset (Fin m → U)).filter
      (fun f => (Z f : ℝ) < (d : ℝ) * (m : ℝ) / (4 * u))).card : ℝ) ≤ (Bad₁.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_bad
  exact hsub_r.trans hBad₁_le

lemma hit_one_pair_prob (U : Finset ℝ²) (hU2 : 2 ≤ U.card)
    (m : ℕ) (hm_pos : 0 < m) (hmu : m ≤ U.card)
    (d : ℕ) (hd_pos : 0 < d) (a b : Fin d → U)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    (((Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
      (fun fg => ∀ i : Fin d, ¬((∃ k, fg.1 k = a i) ∧ (∃ k, fg.2 k = b i)))).card : ℝ) ≤
      (8 * (U.card : ℝ) / ((d : ℝ) * (m : ℝ)) +
        4 * (U.card : ℝ) ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)) *
        ((U.card : ℝ) ^ m) ^ 2 := by
  let u : ℝ := (U.card : ℝ)
  have hu_pos : 0 < u := by dsimp only [u]; exact_mod_cast (show 0 < U.card by omega)
  have hm_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hd_r : (0 : ℝ) < d := by exact_mod_cast hd_pos
  let Aset : Finset U := Finset.univ.image a
  let Z : (Fin m → U) → ℕ := fun f => (Aset.filter (fun x => ∃ k : Fin m, f k = x)).card
  let Bad₁ : Finset (Fin m → U) :=
    Finset.univ.filter (fun f => (Z f : ℝ) < (d : ℝ) * (m : ℝ) / (4 * u))
  have hBad₁_le : (Bad₁.card : ℝ) ≤ (8 * u / ((d : ℝ) * (m : ℝ))) * u ^ m :=
    stage1_bad_bound U hU2 m hm_pos hmu d hd_pos a ha
  have hMiss_sum :
      (((Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
        (fun fg => ∀ i : Fin d, ¬((∃ k, fg.1 k = a i) ∧ (∃ k, fg.2 k = b i)))).card : ℝ) =
      ∑ f₁ : Fin m → U,
        (((Finset.univ : Finset (Fin m → U)).filter
          (fun f₂ => ∀ i : Fin d, ¬((∃ k, f₁ k = a i) ∧ (∃ k, f₂ k = b i)))).card : ℝ) := by
    have hnat :
        ((Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
          (fun fg => ∀ i : Fin d, ¬((∃ k, fg.1 k = a i) ∧ (∃ k, fg.2 k = b i)))).card =
        ∑ f₁ : Fin m → U,
          ((Finset.univ : Finset (Fin m → U)).filter
            (fun f₂ => ∀ i : Fin d, ¬((∃ k, f₁ k = a i) ∧ (∃ k, f₂ k = b i)))).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun f₁ _ => ?_
      rw [Finset.card_filter]
    exact_mod_cast hnat
  have hgood_bound : ∀ f₁ : Fin m → U, f₁ ∉ Bad₁ →
      (((Finset.univ : Finset (Fin m → U)).filter
        (fun f₂ => ∀ i : Fin d, ¬((∃ k, f₁ k = a i) ∧ (∃ k, f₂ k = b i)))).card : ℝ) ≤
        (4 * u ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)) * u ^ m := by
    intro f₁ hf₁
    have hZ_ge : (d : ℝ) * (m : ℝ) / (4 * u) ≤ (Z f₁ : ℝ) := by
      simp only [Bad₁, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hf₁
      exact hf₁
    let I₁ : Finset (Fin d) := Finset.univ.filter (fun i => ∃ k : Fin m, f₁ k = a i)
    let Q : Finset U := I₁.image b
    have hQ_card : Q.card = Z f₁ := by
      have him_eq : Aset.filter (fun x => ∃ k : Fin m, f₁ k = x) = I₁.image a := by
        ext x
        simp only [Aset, I₁, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨i, rfl⟩, hx⟩; exact ⟨i, hx, rfl⟩
        · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, hi⟩
      rw [Finset.card_image_of_injective _ hb]
      change I₁.card = (Aset.filter (fun x => ∃ k : Fin m, f₁ k = x)).card
      rw [him_eq, Finset.card_image_of_injective _ ha]
    have hsub : (Finset.univ : Finset (Fin m → U)).filter
        (fun f₂ => ∀ i : Fin d, ¬((∃ k, f₁ k = a i) ∧ (∃ k, f₂ k = b i))) ⊆
        (Finset.univ : Finset (Fin m → U)).filter (fun f₂ => ∀ k : Fin m, f₂ k ∉ Q) := by
      intro f₂ hf₂
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => ?_⟩
      obtain ⟨i, hi, hbi⟩ := Finset.mem_image.mp hk
      exact (Finset.mem_filter.mp hf₂).2 i ⟨(Finset.mem_filter.mp hi).2, ⟨k, hbi.symm⟩⟩
    have hcard_le : (((Finset.univ : Finset (Fin m → U)).filter
        (fun f₂ => ∀ i : Fin d, ¬((∃ k, f₁ k = a i) ∧ (∃ k, f₂ k = b i)))).card : ℝ) ≤
        ((U.card - Q.card : ℕ) : ℝ) ^ m := by
      have h1 := (Finset.card_le_card hsub).trans_eq (card_avoid_subset U Q m)
      exact_mod_cast h1
    have hQ_le_U : Q.card ≤ U.card := by
      simpa [Fintype.card_coe] using Finset.card_le_univ Q
    have hsub_cast : ((U.card - Q.card : ℕ) : ℝ) = (1 - (Q.card : ℝ) / u) * u := by
      rw [Nat.cast_sub hQ_le_U]
      dsimp only [u]
      field_simp
    have hq0 : (0 : ℝ) ≤ (Q.card : ℝ) / u := by positivity
    have hq1 : (Q.card : ℝ) / u ≤ 1 := by
      rw [div_le_one hu_pos]
      dsimp only [u]
      exact_mod_cast hQ_le_U
    have hpow : (1 - (Q.card : ℝ) / u) ^ m ≤ (1 + (m : ℝ) * ((Q.card : ℝ) / u))⁻¹ :=
      pow_one_sub_le_inv hq0 hq1 m
    have hQ_lb : (d : ℝ) * (m : ℝ) / (4 * u) ≤ (Q.card : ℝ) := by
      rw [hQ_card]
      exact hZ_ge
    have hden_lb : (d : ℝ) * (m : ℝ) ^ 2 / (4 * u ^ 2) ≤ 1 + (m : ℝ) * ((Q.card : ℝ) / u) := by
      have h1 : (m : ℝ) * ((d : ℝ) * (m : ℝ) / (4 * u) / u) ≤ (m : ℝ) * ((Q.card : ℝ) / u) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hQ_lb (le_of_lt hu_pos)) (le_of_lt hm_r)
      have h2 : (m : ℝ) * ((d : ℝ) * (m : ℝ) / (4 * u) / u) = (d : ℝ) * (m : ℝ) ^ 2 / (4 * u ^ 2) := by
        ring
      linarith
    have hinv_le : (1 + (m : ℝ) * ((Q.card : ℝ) / u))⁻¹ ≤ 4 * u ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2) := by
      calc (1 + (m : ℝ) * ((Q.card : ℝ) / u))⁻¹
          ≤ ((d : ℝ) * (m : ℝ) ^ 2 / (4 * u ^ 2))⁻¹ := inv_anti₀ (by positivity) hden_lb
        _ = 4 * u ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2) := by rw [inv_div]
    calc (((Finset.univ : Finset (Fin m → U)).filter
          (fun f₂ => ∀ i : Fin d, ¬((∃ k, f₁ k = a i) ∧ (∃ k, f₂ k = b i)))).card : ℝ)
        ≤ ((U.card - Q.card : ℕ) : ℝ) ^ m := hcard_le
      _ = (1 - (Q.card : ℝ) / u) ^ m * u ^ m := by rw [hsub_cast, mul_pow]
      _ ≤ (1 + (m : ℝ) * ((Q.card : ℝ) / u))⁻¹ * u ^ m :=
          mul_le_mul_of_nonneg_right hpow (pow_nonneg (le_of_lt hu_pos) m)
      _ ≤ (4 * u ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)) * u ^ m :=
          mul_le_mul_of_nonneg_right hinv_le (pow_nonneg (le_of_lt hu_pos) m)
  rw [hMiss_sum]
  have hsplit : (∑ f₁ : Fin m → U,
      (((Finset.univ : Finset (Fin m → U)).filter
        (fun f₂ => ∀ i : Fin d, ¬((∃ k, f₁ k = a i) ∧ (∃ k, f₂ k = b i)))).card : ℝ)) ≤
      ∑ f₁ : Fin m → U,
        (if f₁ ∈ Bad₁ then u ^ m else (4 * u ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)) * u ^ m) := by
    refine Finset.sum_le_sum fun f₁ _ => ?_
    by_cases hf₁ : f₁ ∈ Bad₁
    · rw [if_pos hf₁]
      have hle : ((Finset.univ : Finset (Fin m → U)).filter
          (fun f₂ => ∀ i : Fin d, ¬((∃ k, f₁ k = a i) ∧ (∃ k, f₂ k = b i)))).card ≤ U.card ^ m := by
        simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using
          Finset.card_filter_le (Finset.univ : Finset (Fin m → U)) _
      dsimp only [u]
      exact_mod_cast hle
    · rw [if_neg hf₁]
      exact hgood_bound f₁ hf₁
  have hcard_univ : ((Finset.univ : Finset (Fin m → U)).card : ℝ) = u ^ m := by
    simp [u, Fintype.card_fin, Fintype.card_coe]
  have hsum_ite : (∑ f₁ : Fin m → U,
      (if f₁ ∈ Bad₁ then u ^ m else (4 * u ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)) * u ^ m)) ≤
      (Bad₁.card : ℝ) * u ^ m + ((4 * u ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)) * u ^ m) * u ^ m := by
    have h1 : ∀ f₁ : Fin m → U,
        (if f₁ ∈ Bad₁ then u ^ m else (4 * u ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)) * u ^ m) ≤
        (if f₁ ∈ Bad₁ then u ^ m else 0) + (4 * u ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)) * u ^ m := by
      intro f₁
      have ha_nn : 0 ≤ u ^ m := by positivity
      have hb_nn : 0 ≤ (4 * u ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)) * u ^ m := by positivity
      split_ifs <;> linarith
    calc (∑ f₁ : Fin m → U,
          (if f₁ ∈ Bad₁ then u ^ m else (4 * u ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)) * u ^ m))
        ≤ ∑ f₁ : Fin m → U,
          ((if f₁ ∈ Bad₁ then u ^ m else 0) + (4 * u ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)) * u ^ m) :=
          Finset.sum_le_sum fun f₁ _ => h1 f₁
      _ = (∑ f₁ : Fin m → U, if f₁ ∈ Bad₁ then u ^ m else 0) +
          ∑ _f₁ : Fin m → U, (4 * u ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)) * u ^ m :=
          Finset.sum_add_distrib
      _ = (Bad₁.card : ℝ) * u ^ m + ((4 * u ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)) * u ^ m) * u ^ m := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
            Finset.sum_const, nsmul_eq_mul, hcard_univ]
          ring
  have hbad_mul : (Bad₁.card : ℝ) * u ^ m ≤ (8 * u / ((d : ℝ) * (m : ℝ))) * (u ^ m) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hBad₁_le (pow_nonneg (le_of_lt hu_pos) m)
    linarith
  calc (∑ f₁ : Fin m → U,
        (((Finset.univ : Finset (Fin m → U)).filter
          (fun f₂ => ∀ i : Fin d, ¬((∃ k, f₁ k = a i) ∧ (∃ k, f₂ k = b i)))).card : ℝ))
      ≤ (Bad₁.card : ℝ) * u ^ m + ((4 * u ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)) * u ^ m) * u ^ m :=
        hsplit.trans hsum_ite
    _ ≤ (8 * u / ((d : ℝ) * (m : ℝ)) + 4 * u ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)) * (u ^ m) ^ 2 := by
        linarith

lemma line_eq_of_span {L : AffineSubspace ℝ ℝ²}
    (hL : ∃ a b : ℝ², L = line[ℝ, a, b]) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨a, b, rfl⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma pencil_three_bound {U : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, (∃ a b : ℝ², L = line[ℝ, a, b]) ∧ 3 ≤ (U.filter (fun q => q ∈ L)).card)
    {p : ℝ²} (hp : p ∈ U) :
    2 * (A.filter (fun L => p ∈ L)).card ≤ U.card - 1 := by
  let pencil := A.filter (fun L => p ∈ L)
  let others := fun L : AffineSubspace ℝ ℝ² => (U.filter (fun q => q ∈ L)).erase p
  have hdisj : (pencil : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM hne
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMA, hpM⟩ := Finset.mem_filter.mp hM
    apply Finset.disjoint_left.mpr
    intro q hqL hqM
    obtain ⟨hqp, hqL'⟩ := Finset.mem_erase.mp hqL
    have hqM' := (Finset.mem_erase.mp hqM).2
    exact hne ((line_eq_of_span (hA L hLA).1 hpL (Finset.mem_filter.mp hqL').2 hqp.symm).symm.trans
      (line_eq_of_span (hA M hMA).1 hpM (Finset.mem_filter.mp hqM').2 hqp.symm))
  have hcard (L) (hL : L ∈ pencil) : 2 ≤ (others L).card := by
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    have h3 : 3 ≤ (U.filter (fun q => q ∈ L)).card := (hA L hLA).2
    have hmem : p ∈ U.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hp, hpL⟩
    change 2 ≤ ((U.filter (fun q => q ∈ L)).erase p).card
    rw [Finset.card_erase_of_mem hmem]
    omega
  have hsub : pencil.biUnion others ⊆ U.erase p := by
    intro q hq
    obtain ⟨L, _, hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hmem).1⟩
  calc
    2 * pencil.card = ∑ _L ∈ pencil, 2 := by simp [mul_comm]
    _ ≤ ∑ L ∈ pencil, (others L).card := Finset.sum_le_sum hcard
    _ = (pencil.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (U.erase p).card := Finset.card_le_card hsub
    _ = U.card - 1 := Finset.card_erase_of_mem hp

lemma six_mul_card_le {U : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, (∃ a b : ℝ², L = line[ℝ, a, b]) ∧ 3 ≤ (U.filter (fun p => p ∈ L)).card) :
    6 * A.card ≤ U.card * (U.card - 1) := by
  have hcount : (∑ L ∈ A, (U.filter (fun p => p ∈ L)).card) =
      ∑ p ∈ U, (A.filter (fun L => p ∈ L)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
  have hs : 3 * A.card ≤ ∑ L ∈ A, (U.filter (fun p => p ∈ L)).card := by
    calc 3 * A.card = ∑ _L ∈ A, 3 := by simp [mul_comm]
      _ ≤ ∑ L ∈ A, (U.filter (fun p => p ∈ L)).card := Finset.sum_le_sum fun L hL => (hA L hL).2
  calc
    6 * A.card = 2 * (3 * A.card) := by ring
    _ ≤ 2 * ∑ p ∈ U, (A.filter (fun L => p ∈ L)).card := by rw [← hcount]; exact Nat.mul_le_mul_left 2 hs
    _ = ∑ p ∈ U, 2 * (A.filter (fun L => p ∈ L)).card := Finset.mul_sum ..
    _ ≤ ∑ _p ∈ U, (U.card - 1) := Finset.sum_le_sum fun p hp => pencil_three_bound hA hp
    _ = U.card * (U.card - 1) := by simp

def GeneratedBy (B : Finset ℝ²) (p : ℝ²) : Prop :=
  ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
    a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
    p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]

lemma pencil_extract_pairs {U : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, (∃ a b : ℝ², L = line[ℝ, a, b]) ∧ 3 ≤ (U.filter (fun q => q ∈ L)).card)
    {p : ℝ²} {d : ℕ} (L : Fin d → AffineSubspace ℝ ℝ²)
    (hLA : ∀ i, L i ∈ A) (hpL : ∀ i, p ∈ L i) (hLinj : Function.Injective L) :
    ∃ a b : Fin d → U, Function.Injective a ∧ Function.Injective b ∧
      ∀ i, (a i : ℝ²) ≠ (b i : ℝ²) ∧ line[ℝ, (a i : ℝ²), (b i : ℝ²)] = L i := by
  have hex : ∀ i : Fin d, ∃ xy : U × U,
      (xy.1 : ℝ²) ≠ (xy.2 : ℝ²) ∧ (xy.1 : ℝ²) ≠ p ∧ (xy.2 : ℝ²) ≠ p ∧
      (xy.1 : ℝ²) ∈ L i ∧ (xy.2 : ℝ²) ∈ L i := by
    intro i
    have h3 := (hA (L i) (hLA i)).2
    have h2 : 1 < ((U.filter (fun q => q ∈ L i)).erase p).card := by
      by_cases hp : p ∈ U.filter (fun q => q ∈ L i)
      · rw [Finset.card_erase_of_mem hp]; omega
      · rw [Finset.erase_eq_of_notMem hp]; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
    obtain ⟨hxp, hxF⟩ := Finset.mem_erase.mp hx
    obtain ⟨hyp, hyF⟩ := Finset.mem_erase.mp hy
    obtain ⟨hxU, hxL⟩ := Finset.mem_filter.mp hxF
    obtain ⟨hyU, hyL⟩ := Finset.mem_filter.mp hyF
    exact ⟨(⟨x, hxU⟩, ⟨y, hyU⟩), hxy, hxp, hyp, hxL, hyL⟩
  refine ⟨fun i => (Classical.choose (hex i)).1, fun i => (Classical.choose (hex i)).2, ?_, ?_, ?_⟩
  · intro i j h
    have hi := Classical.choose_spec (hex i)
    have hj := Classical.choose_spec (hex j)
    have hLi := line_eq_of_span (hA _ (hLA i)).1 hi.2.2.2.1 (hpL i) hi.2.1
    have hLj := line_eq_of_span (hA _ (hLA j)).1 hj.2.2.2.1 (hpL j) hj.2.1
    exact hLinj (by rw [← hLi, ← hLj, congrArg Subtype.val h])
  · intro i j h
    have hi := Classical.choose_spec (hex i)
    have hj := Classical.choose_spec (hex j)
    have hLi := line_eq_of_span (hA _ (hLA i)).1 hi.2.2.2.2 (hpL i) hi.2.2.1
    have hLj := line_eq_of_span (hA _ (hLA j)).1 hj.2.2.2.2 (hpL j) hj.2.2.1
    exact hLinj (by rw [← hLi, ← hLj, congrArg Subtype.val h])
  · intro i
    have hi := Classical.choose_spec (hex i)
    exact ⟨hi.1, line_eq_of_span (hA _ (hLA i)).1 hi.2.2.2.1 hi.2.2.2.2 hi.1⟩

lemma split_pencil_halves {A : Finset (AffineSubspace ℝ ℝ²)} {p : ℝ²} {d : ℕ}
    (hdeg : 2 * d ≤ (A.filter (fun L => p ∈ L)).card) :
    ∃ L1 L2 : Fin d → AffineSubspace ℝ ℝ²,
      (∀ i, L1 i ∈ A ∧ p ∈ L1 i) ∧ (∀ i, L2 i ∈ A ∧ p ∈ L2 i) ∧
      Function.Injective L1 ∧ Function.Injective L2 ∧
      ∀ i j, L1 i ≠ L2 j := by
  obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hdeg
  let eP : P ≃ Fin (2 * d) := P.equivFinOfCardEq hPcard
  refine ⟨fun i => (eP.symm ⟨i.1, by omega⟩).1, fun i => (eP.symm ⟨i.1 + d, by omega⟩).1,
    fun i => Finset.mem_filter.mp (hPsub (eP.symm ⟨i.1, by omega⟩).2),
    fun i => Finset.mem_filter.mp (hPsub (eP.symm ⟨i.1 + d, by omega⟩).2), ?_, ?_, ?_⟩
  · intro i j h
    exact Fin.ext (congrArg (fun x : Fin (2 * d) => x.1) (eP.symm.injective (Subtype.ext h)))
  · intro i j h
    have hval : i.1 + d = j.1 + d :=
      congrArg (fun x : Fin (2 * d) => x.1) (eP.symm.injective (Subtype.ext h))
    exact Fin.ext (by omega)
  · intro i j h
    have hval : i.1 = j.1 + d :=
      congrArg (fun x : Fin (2 * d) => x.1) (eP.symm.injective (Subtype.ext h))
    omega

lemma point_miss_prob {U : Finset ℝ²} (hU2 : 2 ≤ U.card)
    {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, (∃ a b : ℝ², L = line[ℝ, a, b]) ∧ 3 ≤ (U.filter (fun q => q ∈ L)).card)
    (m : ℕ) (hm_pos : 0 < m) (hmu : m ≤ U.card)
    (d : ℕ) (hd_pos : 0 < d)
    {p : ℝ²} (hdeg : 2 * d ≤ (A.filter (fun L => p ∈ L)).card) :
    (((Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
      (fun fg => ¬ GeneratedBy
        (Finset.univ.image (fun k => (fg.1 k).1) ∪ Finset.univ.image (fun k => (fg.2 k).1)) p)).card : ℝ) ≤
      2 * (8 * (U.card : ℝ) / ((d : ℝ) * (m : ℝ)) +
        4 * (U.card : ℝ) ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)) *
        ((U.card : ℝ) ^ m) ^ 2 := by
  obtain ⟨L1, L2, hL1, hL2, hL1_inj, hL2_inj, hL12_ne⟩ := split_pencil_halves hdeg
  obtain ⟨a1, b1, ha1_inj, hb1_inj, hab1⟩ := pencil_extract_pairs hA L1
    (fun i => (hL1 i).1) (fun i => (hL1 i).2) hL1_inj
  obtain ⟨a2, b2, ha2_inj, hb2_inj, hab2⟩ := pencil_extract_pairs hA L2
    (fun i => (hL2 i).1) (fun i => (hL2 i).2) hL2_inj
  have hle_nat :
      ((Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
        (fun fg => ¬ GeneratedBy
          (Finset.univ.image (fun k => (fg.1 k).1) ∪ Finset.univ.image (fun k => (fg.2 k).1)) p)).card ≤
      ((Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
        (fun fg => ∀ i : Fin d, ¬((∃ k, fg.1 k = a1 i) ∧ (∃ k, fg.2 k = b1 i)))).card +
      ((Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
        (fun fg => ∀ i : Fin d, ¬((∃ k, fg.1 k = a2 i) ∧ (∃ k, fg.2 k = b2 i)))).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun fg _ => ?_
    by_cases h1 : ∀ i : Fin d, ¬((∃ k, fg.1 k = a1 i) ∧ (∃ k, fg.2 k = b1 i))
    · rw [if_pos h1]; split_ifs <;> omega
    · by_cases h2 : ∀ i : Fin d, ¬((∃ k, fg.1 k = a2 i) ∧ (∃ k, fg.2 k = b2 i))
      · rw [if_pos h2]; split_ifs <;> omega
      · have hgen : GeneratedBy
            (Finset.univ.image (fun k => (fg.1 k).1) ∪ Finset.univ.image (fun k => (fg.2 k).1)) p := by
          push Not at h1 h2
          obtain ⟨i, ⟨k1, hk1⟩, ⟨l1, hl1⟩⟩ := h1
          obtain ⟨j, ⟨k2, hk2⟩, ⟨l2, hl2⟩⟩ := h2
          let B := Finset.univ.image (fun k => (fg.1 k).1) ∪ Finset.univ.image (fun k => (fg.2 k).1)
          have ha1B : (a1 i : ℝ²) ∈ B :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k1, Finset.mem_univ _, congrArg Subtype.val hk1⟩)
          have hb1B : (b1 i : ℝ²) ∈ B :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l1, Finset.mem_univ _, congrArg Subtype.val hl1⟩)
          have ha2B : (a2 j : ℝ²) ∈ B :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k2, Finset.mem_univ _, congrArg Subtype.val hk2⟩)
          have hb2B : (b2 j : ℝ²) ∈ B :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l2, Finset.mem_univ _, congrArg Subtype.val hl2⟩)
          refine ⟨(a1 i : ℝ²), ha1B, (b1 i : ℝ²), hb1B, (a2 j : ℝ²), ha2B, (b2 j : ℝ²), hb2B,
            (hab1 i).1, (hab2 j).1, ?_, ?_, ?_⟩
          · rw [(hab1 i).2, (hab2 j).2]; exact hL12_ne i j
          · rw [(hab1 i).2]; exact (hL1 i).2
          · rw [(hab2 j).2]; exact (hL2 j).2
        simp [hgen]
  have hle_r : (((Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
      (fun fg => ¬ GeneratedBy
        (Finset.univ.image (fun k => (fg.1 k).1) ∪ Finset.univ.image (fun k => (fg.2 k).1)) p)).card : ℝ) ≤
      (((Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
        (fun fg => ∀ i : Fin d, ¬((∃ k, fg.1 k = a1 i) ∧ (∃ k, fg.2 k = b1 i)))).card : ℝ) +
      (((Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
        (fun fg => ∀ i : Fin d, ¬((∃ k, fg.1 k = a2 i) ∧ (∃ k, fg.2 k = b2 i)))).card : ℝ) := by
    exact_mod_cast hle_nat
  have hM1 := hit_one_pair_prob U hU2 m hm_pos hmu d hd_pos a1 b1 ha1_inj hb1_inj
  have hM2 := hit_one_pair_prob U hU2 m hm_pos hmu d hd_pos a2 b2 ha2_inj hb2_inj
  calc (((Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
        (fun fg => ¬ GeneratedBy
          (Finset.univ.image (fun k => (fg.1 k).1) ∪ Finset.univ.image (fun k => (fg.2 k).1)) p)).card : ℝ)
      ≤ (((Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
          (fun fg => ∀ i : Fin d, ¬((∃ k, fg.1 k = a1 i) ∧ (∃ k, fg.2 k = b1 i)))).card : ℝ) +
        (((Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
          (fun fg => ∀ i : Fin d, ¬((∃ k, fg.1 k = a2 i) ∧ (∃ k, fg.2 k = b2 i)))).card : ℝ) := hle_r
    _ ≤ (8 * (U.card : ℝ) / ((d : ℝ) * (m : ℝ)) +
          4 * (U.card : ℝ) ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)) * ((U.card : ℝ) ^ m) ^ 2 +
        (8 * (U.card : ℝ) / ((d : ℝ) * (m : ℝ)) +
          4 * (U.card : ℝ) ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)) * ((U.card : ℝ) ^ m) ^ 2 :=
        add_le_add hM1 hM2
    _ = 2 * (8 * (U.card : ℝ) / ((d : ℝ) * (m : ℝ)) +
          4 * (U.card : ℝ) ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)) * ((U.card : ℝ) ^ m) ^ 2 := by ring

lemma exists_good_anchors {S U : Finset ℝ²} (hU2 : 2 ≤ U.card)
    {A A₁ : Finset (AffineSubspace ℝ ℝ²)} (hA₁A : A₁ ⊆ A)
    (hA3 : ∀ L ∈ A, (∃ a b : ℝ², L = line[ℝ, a, b]) ∧ 3 ≤ (U.filter (fun p => p ∈ L)).card)
    (hA4 : ∀ L ∈ A₁, (S.filter (fun p => p ∈ L)).card ≤ 4)
    (m d : ℕ) (hm_pos : 0 < m) (hmu : m ≤ U.card) (hd_pos : 0 < d)
    (hA₁_deg : ∀ L ∈ A₁, ∀ p ∈ S, p ∈ L → 2 * d ≤ (A.filter (fun M => p ∈ M)).card)
    (hrate : 8 * (8 * (U.card : ℝ) / ((d : ℝ) * (m : ℝ)) +
      4 * (U.card : ℝ) ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)) ≤ 1 / 2) :
    ∃ B : Finset ℝ², B ⊆ U ∧ B.card ≤ 2 * m ∧
      ∃ F ⊆ A₁, (A₁.card : ℝ) / 2 ≤ (F.card : ℝ) ∧
        ∀ L ∈ F, ∀ p ∈ S, p ∈ L → GeneratedBy B p := by
  let Bfn : (Fin m → U) × (Fin m → U) → Finset ℝ² :=
    fun fg => Finset.univ.image (fun k => (fg.1 k).1) ∪ Finset.univ.image (fun k => (fg.2 k).1)
  have hline_miss : ∀ L ∈ A₁,
      (((Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
        (fun fg => ¬ (∀ p ∈ S, p ∈ L → GeneratedBy (Bfn fg) p))).card : ℝ) ≤
        (1 / 2) * ((U.card : ℝ) ^ m) ^ 2 := by
    intro L hL
    have hsub : (Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
        (fun fg => ¬ (∀ p ∈ S, p ∈ L → GeneratedBy (Bfn fg) p)) ⊆
        (S.filter (fun p => p ∈ L)).biUnion (fun p =>
          (Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
            (fun fg => ¬ GeneratedBy (Bfn fg) p)) := by
      intro fg hfg
      have hnot := (Finset.mem_filter.mp hfg).2
      push Not at hnot
      obtain ⟨p, hpS, hpL, hnp⟩ := hnot
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, hpL⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnp⟩⟩
    have hcard_union :
        (((Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
          (fun fg => ¬ (∀ p ∈ S, p ∈ L → GeneratedBy (Bfn fg) p))).card : ℝ) ≤
        ∑ p ∈ S.filter (fun p => p ∈ L),
          (((Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
            (fun fg => ¬ GeneratedBy (Bfn fg) p)).card : ℝ) := by
      have hnat := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    set r : ℝ := 8 * (U.card : ℝ) / ((d : ℝ) * (m : ℝ)) +
      4 * (U.card : ℝ) ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)
    have hr_nn : 0 ≤ r := by positivity
    have hterm : ∀ p ∈ S.filter (fun p => p ∈ L),
        (((Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
          (fun fg => ¬ GeneratedBy (Bfn fg) p)).card : ℝ) ≤
        2 * r * ((U.card : ℝ) ^ m) ^ 2 := by
      intro p hp
      obtain ⟨hpS, hpL⟩ := Finset.mem_filter.mp hp
      exact point_miss_prob hU2 hA3 m hm_pos hmu d hd_pos (hA₁_deg L hL p hpS hpL)
    have hle4 : ((S.filter (fun p => p ∈ L)).card : ℝ) ≤ 4 := by exact_mod_cast hA4 L hL
    have hsum_le : (∑ p ∈ S.filter (fun p => p ∈ L),
        (((Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
          (fun fg => ¬ GeneratedBy (Bfn fg) p)).card : ℝ)) ≤
        (1 / 2) * ((U.card : ℝ) ^ m) ^ 2 := by
      calc _ ≤ ∑ _p ∈ S.filter (fun p => p ∈ L), 2 * r * ((U.card : ℝ) ^ m) ^ 2 :=
            Finset.sum_le_sum hterm
        _ = ((S.filter (fun p => p ∈ L)).card : ℝ) * (2 * r * ((U.card : ℝ) ^ m) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * (2 * r * ((U.card : ℝ) ^ m) ^ 2) :=
            mul_le_mul_of_nonneg_right hle4 (by positivity)
        _ = (8 * r) * ((U.card : ℝ) ^ m) ^ 2 := by ring
        _ ≤ (1 / 2) * ((U.card : ℝ) ^ m) ^ 2 :=
            mul_le_mul_of_nonneg_right hrate (by positivity)
    exact hcard_union.trans hsum_le
  have hline_hit : ∀ L ∈ A₁,
      (1 / 2) * ((U.card : ℝ) ^ m) ^ 2 ≤
      (((Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
        (fun fg => ∀ p ∈ S, p ∈ L → GeneratedBy (Bfn fg) p)).card : ℝ) := by
    intro L hL
    have htot :
        ((Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
          (fun fg => ∀ p ∈ S, p ∈ L → GeneratedBy (Bfn fg) p)).card +
        ((Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
          (fun fg => ¬ (∀ p ∈ S, p ∈ L → GeneratedBy (Bfn fg) p))).card =
        (U.card ^ m) ^ 2 := by
      simpa [sq, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using
        card_filter_add_not (Finset.univ : Finset ((Fin m → U) × (Fin m → U)))
          (fun fg => ∀ p ∈ S, p ∈ L → GeneratedBy (Bfn fg) p)
    have htot_r :
        (((Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
          (fun fg => ∀ p ∈ S, p ∈ L → GeneratedBy (Bfn fg) p)).card : ℝ) +
        (((Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
          (fun fg => ¬ (∀ p ∈ S, p ∈ L → GeneratedBy (Bfn fg) p))).card : ℝ) =
        ((U.card : ℝ) ^ m) ^ 2 := by exact_mod_cast htot
    linarith [hline_miss L hL]
  have hswap :
      (∑ fg : (Fin m → U) × (Fin m → U),
        (A₁.filter (fun L => ∀ p ∈ S, p ∈ L → GeneratedBy (Bfn fg) p)).card) =
      ∑ L ∈ A₁,
        ((Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
          (fun fg => ∀ p ∈ S, p ∈ L → GeneratedBy (Bfn fg) p)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (Finset.univ : Finset ((Fin m → U) × (Fin m → U)))) (t := A₁)
      (r := fun fg L => ∀ p ∈ S, p ∈ L → GeneratedBy (Bfn fg) p)
  haveI : Nonempty U := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp (by omega))
  obtain ⟨fg₀, _, hfg₀⟩ := Finset.exists_max_image
    (Finset.univ : Finset ((Fin m → U) × (Fin m → U)))
    (fun fg => (A₁.filter (fun L => ∀ p ∈ S, p ∈ L → GeneratedBy (Bfn fg) p)).card)
    Finset.univ_nonempty
  let B := Bfn fg₀
  let F := A₁.filter (fun L => ∀ p ∈ S, p ∈ L → GeneratedBy B p)
  have hF_half : (A₁.card : ℝ) / 2 ≤ (F.card : ℝ) := by
    have hsum_ge : (A₁.card : ℝ) * ((1 / 2) * ((U.card : ℝ) ^ m) ^ 2) ≤
        ∑ fg : (Fin m → U) × (Fin m → U),
          ((A₁.filter (fun L => ∀ p ∈ S, p ∈ L → GeneratedBy (Bfn fg) p)).card : ℝ) := by
      have hcast : (∑ fg : (Fin m → U) × (Fin m → U),
          ((A₁.filter (fun L => ∀ p ∈ S, p ∈ L → GeneratedBy (Bfn fg) p)).card : ℝ)) =
        ∑ L ∈ A₁,
          (((Finset.univ : Finset ((Fin m → U) × (Fin m → U))).filter
            (fun fg => ∀ p ∈ S, p ∈ L → GeneratedBy (Bfn fg) p)).card : ℝ) := by
        exact_mod_cast hswap
      rw [hcast]
      calc (A₁.card : ℝ) * ((1 / 2) * ((U.card : ℝ) ^ m) ^ 2)
          = ∑ _L ∈ A₁, (1 / 2) * ((U.card : ℝ) ^ m) ^ 2 := by simp
        _ ≤ _ := Finset.sum_le_sum hline_hit
    have hsum_le : (∑ fg : (Fin m → U) × (Fin m → U),
        ((A₁.filter (fun L => ∀ p ∈ S, p ∈ L → GeneratedBy (Bfn fg) p)).card : ℝ)) ≤
        ((U.card : ℝ) ^ m) ^ 2 * (F.card : ℝ) := by
      have hnat : (∑ fg : (Fin m → U) × (Fin m → U),
          (A₁.filter (fun L => ∀ p ∈ S, p ∈ L → GeneratedBy (Bfn fg) p)).card) ≤
          (U.card ^ m) ^ 2 * F.card := by
        calc _ ≤ ∑ _fg : (Fin m → U) × (Fin m → U), F.card :=
              Finset.sum_le_sum fun fg _ => hfg₀ fg (Finset.mem_univ fg)
          _ = (U.card ^ m) ^ 2 * F.card := by
              simp [sq, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      exact_mod_cast hnat
    have hpos : (0 : ℝ) < ((U.card : ℝ) ^ m) ^ 2 := by
      have : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (show 0 < U.card by omega)
      positivity
    nlinarith
  have hB_sub : B ⊆ U := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp1; exact (fg₀.1 k).2
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp2; exact (fg₀.2 k).2
  have hB_card : B.card ≤ 2 * m := by
    calc B.card
        ≤ (Finset.univ.image (fun k => (fg₀.1 k).1)).card +
          (Finset.univ.image (fun k => (fg₀.2 k).1)).card := Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin m)).card + (Finset.univ : Finset (Fin m)).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * m := by simp; omega
  exact ⟨B, hB_sub, hB_card, F, Finset.filter_subset _ _, hF_half,
    fun L hL => (Finset.mem_filter.mp hL).2⟩

lemma rate_bound {δ : ℝ} (hδ : 0 < δ) {u n d m K : ℕ}
    (hd_pos : 0 < d) (hm_pos : 0 < m) (hUn : u ≤ n)
    (hK_sq : 4096 / δ ≤ (K : ℝ) ^ 2)
    (hd_ge : (δ / 8) * (n : ℝ) ≤ (d : ℝ))
    (hm_ge : 2048 / δ ≤ (m : ℝ))
    (h4m : K ^ 2 * n ≤ 4 * m ^ 2) :
    8 * (8 * (u : ℝ) / ((d : ℝ) * (m : ℝ)) +
      4 * (u : ℝ) ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)) ≤ 1 / 2 := by
  have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hUn_r : (u : ℝ) ≤ (n : ℝ) := by exact_mod_cast hUn
  have h4m_r : (K : ℝ) ^ 2 * (n : ℝ) ≤ 4 * (m : ℝ) ^ 2 := by exact_mod_cast h4m
  have ht1 : 64 * (u : ℝ) / ((d : ℝ) * (m : ℝ)) ≤ 1 / 4 := by
    rw [div_le_iff₀ (mul_pos hd_r hm_r)]
    have hdm : 256 * (n : ℝ) ≤ (d : ℝ) * (m : ℝ) := by
      calc 256 * (n : ℝ) = ((δ / 8) * (n : ℝ)) * (2048 / δ) := by field_simp; ring
        _ ≤ (d : ℝ) * (m : ℝ) :=
            mul_le_mul hd_ge hm_ge (div_nonneg (by norm_num) hδ.le) hd_r.le
    linarith
  have ht2 : 32 * (u : ℝ) ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2) ≤ 1 / 4 := by
    rw [div_le_iff₀ (mul_pos hd_r (pow_pos hm_r 2))]
    have hdm2 : 128 * (n : ℝ) ^ 2 ≤ (d : ℝ) * (m : ℝ) ^ 2 := by
      have h1 : (K : ℝ) ^ 2 * (n : ℝ) / 4 ≤ (m : ℝ) ^ 2 := by linarith
      have h2 : 1024 / δ * (n : ℝ) ≤ (m : ℝ) ^ 2 := by
        have hK4 : 1024 / δ ≤ (K : ℝ) ^ 2 / 4 := by
          have heq : 1024 / δ = (4096 / δ) / 4 := by ring
          linarith
        have := mul_le_mul_of_nonneg_right hK4 (Nat.cast_nonneg n)
        linarith
      calc 128 * (n : ℝ) ^ 2 = ((δ / 8) * (n : ℝ)) * (1024 / δ * (n : ℝ)) := by
            field_simp; ring
        _ ≤ (d : ℝ) * (m : ℝ) ^ 2 :=
            mul_le_mul hd_ge h2 (mul_nonneg (div_nonneg (by norm_num) hδ.le) (Nat.cast_nonneg n)) hd_r.le
    have hUsq_le : (u : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg u) hUn_r 2
    linarith
  have hexp : 8 * (8 * (u : ℝ) / ((d : ℝ) * (m : ℝ)) + 4 * (u : ℝ) ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)) =
      64 * (u : ℝ) / ((d : ℝ) * (m : ℝ)) + 32 * (u : ℝ) ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2) := by ring
  linarith

lemma anchor_sampling_core (δ : ℝ) (hδ : 0 < δ) :
    ∃ C N : ℕ, ∀ S U : Finset ℝ², N ≤ S.card → U ⊆ S →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), δ * (S.card : ℝ) ^ 2 ≤ A.card →
        (∀ L ∈ A, (∃ a b : ℝ², L = line[ℝ, a, b]) ∧
          (S.filter (fun p => p ∈ L)).card ≤ 4 ∧
          3 ≤ (U.filter (fun p => p ∈ L)).card) →
        ∃ B : Finset ℝ², B ⊆ U ∧ B.card ^ 2 ≤ C * S.card ∧
          ∃ F ⊆ A, (δ / 4) * (S.card : ℝ) ^ 2 ≤ F.card ∧
            ∀ L ∈ F, ∀ p ∈ S, p ∈ L → GeneratedBy B p := by
  let K : ℕ := Nat.ceil (4096 / δ) + 2
  have hK2 : 2 ≤ K := by omega
  have hK_ge : 4096 / δ ≤ (K : ℝ) := by
    have := Nat.le_ceil (4096 / δ)
    have hK_r : (K : ℝ) = (Nat.ceil (4096 / δ) : ℝ) + 2 := by push_cast [K]; ring
    linarith
  have hK_sq : 4096 / δ ≤ (K : ℝ) ^ 2 := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
    nlinarith
  let N : ℕ := max (max 4 (Nat.ceil (8 / δ) + 1))
    (max (Nat.ceil ((K : ℝ) ^ 2 / (6 * δ)) + 1) ((Nat.ceil (2048 / δ) + 1) ^ 2))
  refine ⟨4 * K ^ 2, N, ?_⟩
  intro S U hSN hUS A hAdense hA
  have hA3 : ∀ L ∈ A, (∃ a b : ℝ², L = line[ℝ, a, b]) ∧ 3 ≤ (U.filter (fun p => p ∈ L)).card :=
    fun L hL => ⟨(hA L hL).1, (hA L hL).2.2⟩
  set n : ℕ := S.card
  have hn4 : 4 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hSN
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hδn8 : 8 ≤ δ * (n : ℝ) := by
    have h1 : Nat.ceil (8 / δ) + 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hSN
    have h2 : 8 / δ ≤ (n : ℝ) := by
      have := Nat.le_ceil (8 / δ)
      have h1r : (Nat.ceil (8 / δ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    linarith [(div_le_iff₀ hδ).mp h2]
  have hsqrt_ge2 : 2 ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt]; omega
  have hsqrt_sq_le : (Nat.sqrt n) ^ 2 ≤ n := by
    simpa [sq] using Nat.sqrt_le n
  have hn_le_4sqrt : n ≤ 4 * (Nat.sqrt n) ^ 2 := by
    have hlt : n < (Nat.sqrt n + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
    have hstep : Nat.sqrt n + 1 ≤ 2 * Nat.sqrt n := by omega
    have hsq : (Nat.sqrt n + 1) ^ 2 ≤ (2 * Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left hstep 2
    nlinarith
  set m : ℕ := K * Nat.sqrt n
  have hm_pos : 0 < m := by positivity
  have hm_sq_le : m ^ 2 ≤ K ^ 2 * n := by
    calc m ^ 2 = K ^ 2 * (Nat.sqrt n) ^ 2 := by ring
      _ ≤ K ^ 2 * n := Nat.mul_le_mul_left _ hsqrt_sq_le
  have h4m_sq_ge : K ^ 2 * n ≤ 4 * m ^ 2 := by
    calc K ^ 2 * n ≤ K ^ 2 * (4 * (Nat.sqrt n) ^ 2) := Nat.mul_le_mul_left _ hn_le_4sqrt
      _ = 4 * m ^ 2 := by ring
  have hU_sq : 6 * δ * (n : ℝ) ^ 2 ≤ (U.card : ℝ) ^ 2 := by
    have h6 := six_mul_card_le hA3
    have h1 : 6 * A.card ≤ U.card * U.card := h6.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h2 : (6 : ℝ) * (A.card : ℝ) ≤ (U.card : ℝ) ^ 2 := by
      simpa [sq] using (show ((6 * A.card : ℕ) : ℝ) ≤ ((U.card * U.card : ℕ) : ℝ) by exact_mod_cast h1)
    linarith
  have hKn_le : (K : ℝ) ^ 2 ≤ 6 * δ * (n : ℝ) := by
    have h1 : Nat.ceil ((K : ℝ) ^ 2 / (6 * δ)) + 1 ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hSN
    have h2 : (K : ℝ) ^ 2 / (6 * δ) ≤ (n : ℝ) := by
      have := Nat.le_ceil ((K : ℝ) ^ 2 / (6 * δ))
      have h1r : (Nat.ceil ((K : ℝ) ^ 2 / (6 * δ)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    linarith [(div_le_iff₀ (show (0 : ℝ) < 6 * δ by positivity)).mp h2]
  have hmu : m ≤ U.card := by
    have hmsq_r : (m : ℝ) ^ 2 ≤ (U.card : ℝ) ^ 2 := by
      have h1 : (m : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 * (n : ℝ) := by exact_mod_cast hm_sq_le
      nlinarith
    have h1 : m ^ 2 ≤ U.card ^ 2 := by exact_mod_cast hmsq_r
    nlinarith
  have hU2 : 2 ≤ U.card := by
    have : 4 ≤ m := by
      calc 4 = 2 * 2 := by norm_num
        _ ≤ K * Nat.sqrt n := Nat.mul_le_mul hK2 hsqrt_ge2
    omega
  have hUn : U.card ≤ n := Finset.card_le_card hUS
  have hm_ge_2048 : 2048 / δ ≤ (m : ℝ) := by
    have h1 : (Nat.ceil (2048 / δ) + 1) ^ 2 ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hSN
    have h2 : Nat.ceil (2048 / δ) + 1 ≤ Nat.sqrt n := by
      rw [Nat.le_sqrt]; simpa [sq] using h1
    have h3 : 2048 / δ ≤ (Nat.sqrt n : ℝ) := by
      have := Nat.le_ceil (2048 / δ)
      have h2r : (Nat.ceil (2048 / δ) : ℝ) + 1 ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast h2
      linarith
    have h4 : (Nat.sqrt n : ℝ) ≤ (m : ℝ) := by
      have : Nat.sqrt n ≤ m := Nat.le_mul_of_pos_left _ (by omega)
      exact_mod_cast this
    linarith
  set d₀ : ℕ := Nat.floor ((δ / 2) * (n : ℝ))
  have hd₀_le : (d₀ : ℝ) ≤ (δ / 2) * (n : ℝ) := Nat.floor_le (by positivity)
  have hd₀_ge : (δ / 2) * (n : ℝ) - 1 ≤ (d₀ : ℝ) := by
    have := Nat.lt_floor_add_one ((δ / 2) * (n : ℝ))
    linarith
  set d : ℕ := d₀ / 2
  have h2d_le : 2 * d ≤ d₀ := Nat.mul_div_le d₀ 2
  have hd_ge : (δ / 8) * (n : ℝ) ≤ (d : ℝ) := by
    have h1 : d₀ ≤ 2 * d + 1 := by omega
    have h1r : (d₀ : ℝ) ≤ 2 * (d : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hd_pos : 0 < d := by
    have : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le (by positivity) hd_ge
    exact_mod_cast this
  let A₁ := A.filter (fun L => ∀ p ∈ S, p ∈ L → d₀ ≤ (A.filter (fun M => p ∈ M)).card)
  have hA₁_card : (δ / 2) * (n : ℝ) ^ 2 ≤ (A₁.card : ℝ) := by
    let BadL := A.filter (fun L => ¬ (∀ p ∈ S, p ∈ L → d₀ ≤ (A.filter (fun M => p ∈ M)).card))
    have hsub : BadL ⊆ (S.filter (fun p => (A.filter (fun M => p ∈ M)).card < d₀)).biUnion
        (fun p => A.filter (fun L => p ∈ L)) := by
      intro L hL
      obtain ⟨hLA, hnot⟩ := Finset.mem_filter.mp hL
      push Not at hnot
      obtain ⟨p, hpS, hpL, hlt⟩ := hnot
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, hlt⟩,
        Finset.mem_filter.mpr ⟨hLA, hpL⟩⟩
    have hBadL_le : BadL.card ≤ n * d₀ := by
      calc BadL.card
          ≤ ((S.filter (fun p => (A.filter (fun M => p ∈ M)).card < d₀)).biUnion
              (fun p => A.filter (fun L => p ∈ L))).card := Finset.card_le_card hsub
        _ ≤ ∑ p ∈ S.filter (fun p => (A.filter (fun M => p ∈ M)).card < d₀),
              (A.filter (fun L => p ∈ L)).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ S.filter (fun p => (A.filter (fun M => p ∈ M)).card < d₀), d₀ :=
            Finset.sum_le_sum fun p hp => le_of_lt (Finset.mem_filter.mp hp).2
        _ = (S.filter (fun p => (A.filter (fun M => p ∈ M)).card < d₀)).card * d₀ := by simp
        _ ≤ n * d₀ := Nat.mul_le_mul_right d₀ (Finset.card_filter_le S _)
    have hpart : A₁.card + BadL.card = A.card := card_filter_add_not A _
    have hpart_r : (A₁.card : ℝ) + (BadL.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hpart
    have hBadL_r : (BadL.card : ℝ) ≤ (n : ℝ) * (d₀ : ℝ) := by exact_mod_cast hBadL_le
    nlinarith
  have hrate : 8 * (8 * (U.card : ℝ) / ((d : ℝ) * (m : ℝ)) +
      4 * (U.card : ℝ) ^ 2 / ((d : ℝ) * (m : ℝ) ^ 2)) ≤ 1 / 2 :=
    rate_bound hδ hd_pos hm_pos hUn hK_sq hd_ge hm_ge_2048 h4m_sq_ge
  obtain ⟨B, hBU, hBcard, F, hFA₁, hFhalf, hFgen⟩ :=
    exists_good_anchors (A₁ := A₁) hU2 (Finset.filter_subset _ _) hA3
      (fun L hL => (hA L (Finset.mem_filter.mp hL).1).2.1)
      m d hm_pos hmu hd_pos
      (fun L hL p hpS hpL => h2d_le.trans ((Finset.mem_filter.mp hL).2 p hpS hpL)) hrate
  have hB_sq : B.card ^ 2 ≤ 4 * K ^ 2 * n := by
    calc B.card ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left hBcard 2
      _ = 4 * m ^ 2 := by ring
      _ ≤ 4 * (K ^ 2 * n) := Nat.mul_le_mul_left 4 hm_sq_le
      _ = 4 * K ^ 2 * n := by ring
  exact ⟨B, hBU, hB_sq, F, hFA₁.trans (Finset.filter_subset _ _), by linarith, hFgen⟩

lemma filter_eq_inter (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
  ext p
  exact ⟨fun h => ⟨(Finset.mem_filter.mp h).2, (Finset.mem_filter.mp h).1⟩,
    fun h => Finset.mem_filter.mpr ⟨h.2, h.1⟩⟩


lemma cap_secant_card (U : Finset ℝ²) (hcap : NonCollinearFor 5 (U : Set ℝ²))
    (a b : ℝ²) : (U.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! h
  obtain ⟨Q, hQ, hsize⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (U.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
  apply hcap (Q : Set ℝ²) (Finset.coe_subset.mpr (hQ.trans (Finset.filter_subset ..)))
    Q.finite_toSet (by simpa using hsize)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  have hl : p ∈ line[ℝ, a, b] := (Finset.mem_filter.mp (hQ hp)).2
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hl
  exact ⟨t, by rw [← ht, AffineMap.lineMap_apply]⟩

end Erdos101R1H1R1H1R3H1Aux

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3.H1 := by
  classical
  intro δ hδ
  obtain ⟨C₀, N₀, hcore⟩ := Erdos101R1H1R1H1R3H1Aux.anchor_sampling_core δ hδ
  let C : ℕ := Nat.ceil ((C₀ : ℝ) / (3 * δ / 2)) + 1
  refine ⟨3 * δ / 2, δ / 4, by positivity, by positivity, C, max N₀ 1, ?_⟩
  intro U hUN hcap A hAdense hA
  have hUpos : (0 : ℝ) < (U.card : ℝ) := by
    have : 1 ≤ U.card := le_trans (le_max_right _ _) hUN
    exact_mod_cast (show 0 < U.card by omega)
  have hA' : ∀ L ∈ A, (∃ a b : ℝ², L = line[ℝ, a, b]) ∧
      (U.filter (fun p => p ∈ L)).card ≤ 4 ∧
      3 ≤ (U.filter (fun p => p ∈ L)).card := by
    intro L hL
    obtain ⟨⟨a, _, b, _, _, rfl⟩, hU3⟩ := hA L hL
    exact ⟨⟨a, b, rfl⟩, Erdos101R1H1R1H1R3H1Aux.cap_secant_card U hcap a b, hU3⟩
  obtain ⟨B, hBU, hBsq, F, hFA, hFdense, hFgen⟩ :=
    hcore U U (le_trans (le_max_left _ _) hUN) Finset.Subset.rfl A hAdense hA'
  let W : Finset ℝ² := U.filter (fun p => p ∈ B ∨ Erdos101R1H1R1H1R3H1Aux.GeneratedBy B p)
  have hWU : W ⊆ U := Finset.filter_subset _ _
  have hBW : B ⊆ W := fun p hp => Finset.mem_filter.mpr ⟨hBU hp, Or.inl hp⟩
  have hF_W3 : ∀ L ∈ F, (∃ a b : ℝ², L = line[ℝ, a, b]) ∧ 3 ≤ (W.filter (fun p => p ∈ L)).card := by
    intro L hLF
    have hfilter_eq : W.filter (fun p => p ∈ L) = U.filter (fun p => p ∈ L) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hpW, hpL⟩; exact ⟨hWU hpW, hpL⟩
      · rintro ⟨hpU, hpL⟩
        exact ⟨Finset.mem_filter.mpr ⟨hpU, Or.inr (hFgen L hLF p hpU hpL)⟩, hpL⟩
    rw [hfilter_eq]
    exact ⟨(hA' L (hFA hLF)).1, (hA' L (hFA hLF)).2.2⟩
  have hW_lb : (3 * δ / 2) * (U.card : ℝ) ≤ (W.card : ℝ) := by
    have h6 := Erdos101R1H1R1H1R3H1Aux.six_mul_card_le hF_W3
    have hWU_card : W.card ≤ U.card := Finset.card_le_card hWU
    have h6_le : 6 * F.card ≤ W.card * U.card := by
      calc 6 * F.card ≤ W.card * (W.card - 1) := h6
        _ ≤ W.card * W.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ ≤ W.card * U.card := Nat.mul_le_mul_left _ hWU_card
    have h6r : (6 : ℝ) * (F.card : ℝ) ≤ (W.card : ℝ) * (U.card : ℝ) := by exact_mod_cast h6_le
    nlinarith
  have hB_W : (B.card : ℝ) ^ 2 ≤ (C : ℝ) * (W.card : ℝ) := by
    have hB_r : (B.card : ℝ) ^ 2 ≤ (C₀ : ℝ) * (U.card : ℝ) := by exact_mod_cast hBsq
    have hC_ge : (C₀ : ℝ) / (3 * δ / 2) ≤ (C : ℝ) := by
      have h1 := Nat.le_ceil ((C₀ : ℝ) / (3 * δ / 2))
      have h2 : (C : ℝ) = (Nat.ceil ((C₀ : ℝ) / (3 * δ / 2)) : ℝ) + 1 := by
        dsimp only [C]; push_cast; rfl
      linarith
    have hC0_le : (C₀ : ℝ) ≤ (C : ℝ) * (3 * δ / 2) :=
      (div_le_iff₀ (show (0 : ℝ) < 3 * δ / 2 by positivity)).mp hC_ge
    have h1 : (C₀ : ℝ) * (U.card : ℝ) ≤ ((C : ℝ) * (3 * δ / 2)) * (U.card : ℝ) :=
      mul_le_mul_of_nonneg_right hC0_le hUpos.le
    have h2 : ((C : ℝ) * (3 * δ / 2)) * (U.card : ℝ) = (C : ℝ) * ((3 * δ / 2) * (U.card : ℝ)) := by
      ring
    have h3 : (C : ℝ) * ((3 * δ / 2) * (U.card : ℝ)) ≤ (C : ℝ) * (W.card : ℝ) :=
      mul_le_mul_of_nonneg_left hW_lb (Nat.cast_nonneg C)
    linarith
  have hF_Wdense : (δ / 4) * (W.card : ℝ) ^ 2 ≤ (F.card : ℝ) := by
    have hWU_r : (W.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast Finset.card_le_card hWU
    have hsq : (W.card : ℝ) ^ 2 ≤ (U.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg W.card) hWU_r 2
    nlinarith
  refine ⟨W, B, hWU, hBW, hW_lb, hB_W, F, hFA, hF_Wdense,
    fun L hLF => (hF_W3 L hLF).2, fun p hp => (Finset.mem_filter.mp hp).2⟩
