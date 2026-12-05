import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1_H1_R1

/-!
# Bounded Denominators for Fixed-Length Multiplicative Egyptian Products

Proves `OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1_H1_R1.H2` by induction on the number of factors
in a multiset product `∏ (1 + 1 / d) = r` over positive integers.
-/

-- Step Erdos1052.erdos_1052.R2.H2.R8.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R8.H1.R1.H1.R1
-- Credit: @steph4n-gh

private lemma one_add_inv_pow_le (k d : ℕ) (hd : 0 < d) :
    (1 + ((d : ℚ))⁻¹) ^ k ≤ 1 + (((2 ^ k : ℕ) : ℚ) - 1) / (d : ℚ) := by
  have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hd_ge : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  induction k with
  | zero => simp
  | succ k ih =>
    have hnonneg : (0 : ℚ) ≤ 1 + ((d : ℚ))⁻¹ := by positivity
    have h2 : (1 : ℚ) ≤ ((2 ^ k : ℕ) : ℚ) := by
      exact_mod_cast Nat.one_le_pow k 2 (by decide)
    have hstep :
        (1 + (((2 ^ k : ℕ) : ℚ) - 1) / (d : ℚ)) * (1 + ((d : ℚ))⁻¹) ≤
          1 + (((2 ^ (k + 1) : ℕ) : ℚ) - 1) / (d : ℚ) := by
      have hsq : (((2 ^ k : ℕ) : ℚ) - 1) / ((d : ℚ) ^ 2) ≤
          (((2 ^ k : ℕ) : ℚ) - 1) / (d : ℚ) := by
        apply div_le_div_of_nonneg_left (by linarith) hd_pos
        nlinarith
      have hpow : ((2 ^ (k + 1) : ℕ) : ℚ) = 2 * ((2 ^ k : ℕ) : ℚ) := by
        rw [pow_succ]; push_cast; ring
      rw [hpow]
      have hexp :
          (1 + (((2 ^ k : ℕ) : ℚ) - 1) / (d : ℚ)) * (1 + ((d : ℚ))⁻¹) =
            1 + ((2 ^ k : ℕ) : ℚ) / (d : ℚ) + (((2 ^ k : ℕ) : ℚ) - 1) / ((d : ℚ) ^ 2) := by
        field_simp
        ring
      have hrhs :
          1 + (2 * ((2 ^ k : ℕ) : ℚ) - 1) / (d : ℚ) =
            1 + ((2 ^ k : ℕ) : ℚ) / (d : ℚ) + (((2 ^ k : ℕ) : ℚ) - 1) / (d : ℚ) := by
        field_simp
        ring
      linarith
    calc
      (1 + ((d : ℚ))⁻¹) ^ (k + 1)
          = (1 + ((d : ℚ))⁻¹) ^ k * (1 + ((d : ℚ))⁻¹) := pow_succ _ k
      _ ≤ (1 + (((2 ^ k : ℕ) : ℚ) - 1) / (d : ℚ)) * (1 + ((d : ℚ))⁻¹) :=
          mul_le_mul_of_nonneg_right ih hnonneg
      _ ≤ 1 + (((2 ^ (k + 1) : ℕ) : ℚ) - 1) / (d : ℚ) := hstep

private lemma multiset_one_add_inv_prod_ge_one (L : Multiset ℕ) (hL : ∀ d ∈ L, 0 < d) :
    (1 : ℚ) ≤ (L.map (fun d : ℕ => (1 : ℚ) + ((d : ℚ))⁻¹)).prod := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    have ha : (1 : ℚ) ≤ 1 + ((a : ℚ))⁻¹ := by
      have : (0 : ℚ) ≤ ((a : ℚ))⁻¹ := by positivity
      linarith
    have hs : (1 : ℚ) ≤ (s.map (fun d : ℕ => (1 : ℚ) + ((d : ℚ))⁻¹)).prod :=
      ih (fun d hd => hL d (Multiset.mem_cons_of_mem hd))
    nlinarith

private lemma multiset_one_add_inv_prod_gt_one (L : Multiset ℕ) (hne : L ≠ 0)
    (hL : ∀ d ∈ L, 0 < d) :
    (1 : ℚ) < (L.map (fun d : ℕ => (1 : ℚ) + ((d : ℚ))⁻¹)).prod := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  have hcons := Multiset.cons_erase ha
  rw [← hcons, Multiset.map_cons, Multiset.prod_cons]
  have ha_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast hL a ha
  have ha_gt : (1 : ℚ) < 1 + ((a : ℚ))⁻¹ := by
    have : (0 : ℚ) < ((a : ℚ))⁻¹ := inv_pos.mpr ha_pos
    linarith
  have hs_ge : (1 : ℚ) ≤ ((L.erase a).map (fun d : ℕ => (1 : ℚ) + ((d : ℚ))⁻¹)).prod :=
    multiset_one_add_inv_prod_ge_one (L.erase a) (fun d hd => hL d (Multiset.mem_of_mem_erase hd))
  nlinarith

private lemma multiset_one_add_inv_prod_le_pow (L : Multiset ℕ) (c : ℕ)
    (hc : 0 < c) (hmin : ∀ d ∈ L, c ≤ d) :
    (L.map (fun d : ℕ => (1 : ℚ) + ((d : ℚ))⁻¹)).prod ≤ (1 + ((c : ℚ))⁻¹) ^ L.card := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    have hca : c ≤ a := hmin a (Multiset.mem_cons_self a s)
    have hc_pos : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
    have hca_q : (c : ℚ) ≤ (a : ℚ) := by exact_mod_cast hca
    have hfa : (1 : ℚ) + ((a : ℚ))⁻¹ ≤ 1 + ((c : ℚ))⁻¹ := by
      have : ((a : ℚ))⁻¹ ≤ ((c : ℚ))⁻¹ := inv_anti₀ hc_pos hca_q
      linarith
    have hfa_nonneg : (0 : ℚ) ≤ 1 + ((a : ℚ))⁻¹ := by positivity
    have hfc_nonneg : (0 : ℚ) ≤ 1 + ((c : ℚ))⁻¹ := by positivity
    have hs := ih (fun d hd => hmin d (Multiset.mem_cons_of_mem hd))
    have hs_nonneg : (0 : ℚ) ≤ (s.map (fun d : ℕ => (1 : ℚ) + ((d : ℚ))⁻¹)).prod :=
      le_trans zero_le_one (multiset_one_add_inv_prod_ge_one s (fun d hd =>
        lt_of_lt_of_le hc (hmin d (Multiset.mem_cons_of_mem hd))))
    exact mul_le_mul hfa hs hs_nonneg hfc_nonneg

private lemma exists_bound_multiset (k : ℕ) :
    ∀ r : ℚ, ∃ M : ℕ, ∀ L : Multiset ℕ,
      L.card = k → (∀ d ∈ L, 0 < d) →
      (L.map (fun d : ℕ => (1 : ℚ) + ((d : ℚ))⁻¹)).prod = r →
      ∀ d ∈ L, d ≤ M := by
  classical
  induction k with
  | zero =>
    intro r
    refine ⟨0, fun L hcard _ _ d hd => ?_⟩
    rw [Multiset.card_eq_zero.mp hcard] at hd
    simp at hd
  | succ k ih =>
    intro r
    by_cases hr : r ≤ 1
    · refine ⟨0, fun L hcard hpos hprod d _ => ?_⟩
      have hne : L ≠ 0 := by
        intro h0
        rw [h0] at hcard
        simp at hcard
      have hgt := multiset_one_add_inv_prod_gt_one L hne hpos
      linarith
    · have hr : 1 < r := lt_of_not_ge hr
      let D : ℕ := Nat.ceil ((((2 ^ (k + 1) : ℕ) : ℚ) - 1) / (r - 1))
      let Msub : ℕ → ℕ := fun c => Classical.choose (ih (r / (1 + ((c : ℚ))⁻¹)))
      let M : ℕ := max D ((Finset.Icc 1 D).sup Msub)
      refine ⟨M, fun L hcard hpos hprod d hd => ?_⟩
      have hne : L ≠ 0 := by
        intro h0
        rw [h0] at hcard
        simp at hcard
      have hfin_ne : L.toFinset.Nonempty := by
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
        exact ⟨a, Multiset.mem_toFinset.mpr ha⟩
      let c : ℕ := L.toFinset.min' hfin_ne
      have hc_mem : c ∈ L := Multiset.mem_toFinset.mp (Finset.min'_mem L.toFinset hfin_ne)
      have hc_pos : 0 < c := hpos c hc_mem
      have hc_min : ∀ x ∈ L, c ≤ x := fun x hx =>
        Finset.min'_le L.toFinset x (Multiset.mem_toFinset.mpr hx)
      have hc_le_D : c ≤ D := by
        have hle1 := multiset_one_add_inv_prod_le_pow L c hc_pos hc_min
        rw [hprod, hcard] at hle1
        have hle2 := one_add_inv_pow_le (k + 1) c hc_pos
        have hle3 : r ≤ 1 + (((2 ^ (k + 1) : ℕ) : ℚ) - 1) / (c : ℚ) := le_trans hle1 hle2
        have hc_qpos : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc_pos
        have hr_pos : (0 : ℚ) < r - 1 := by linarith
        have hmul : (r - 1) * (c : ℚ) ≤ ((2 ^ (k + 1) : ℕ) : ℚ) - 1 := by
          have : r - 1 ≤ (((2 ^ (k + 1) : ℕ) : ℚ) - 1) / (c : ℚ) := by linarith
          exact (le_div_iff₀ hc_qpos).mp this
        have hc_le_q : (c : ℚ) ≤ (((2 ^ (k + 1) : ℕ) : ℚ) - 1) / (r - 1) := by
          rw [le_div_iff₀ hr_pos]
          linarith
        exact Nat.cast_le.mp (le_trans hc_le_q (Nat.le_ceil _))
      have hc_icc : c ∈ Finset.Icc 1 D := Finset.mem_Icc.mpr ⟨hc_pos, hc_le_D⟩
      have hcons := Multiset.cons_erase hc_mem
      have hd_cases : d = c ∨ d ∈ L.erase c := by
        rw [← hcons] at hd
        exact Multiset.mem_cons.mp hd
      rcases hd_cases with rfl | hd'
      · exact le_trans hc_le_D (le_max_left _ _)
      · have hcard' : (L.erase c).card = k := by
          have := congrArg Multiset.card hcons
          rw [Multiset.card_cons, hcard] at this
          omega
        have hpos' : ∀ x ∈ L.erase c, 0 < x := fun x hx =>
          hpos x (Multiset.mem_of_mem_erase hx)
        have hprod' :
            ((L.erase c).map (fun x : ℕ => (1 : ℚ) + ((x : ℚ))⁻¹)).prod =
              r / (1 + ((c : ℚ))⁻¹) := by
          have h1 := hprod
          rw [← hcons, Multiset.map_cons, Multiset.prod_cons] at h1
          have hfac_ne : (1 : ℚ) + ((c : ℚ))⁻¹ ≠ 0 := by positivity
          exact (eq_div_iff hfac_ne).mpr (by linarith)
        have hd_le_Mc : d ≤ Msub c :=
          Classical.choose_spec (ih (r / (1 + ((c : ℚ))⁻¹))) (L.erase c) hcard' hpos' hprod' d hd'
        have hMc_le : Msub c ≤ (Finset.Icc 1 D).sup Msub := Finset.le_sup hc_icc
        exact le_trans hd_le_Mc (le_trans hMc_le (le_max_right _ _))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1_H1_R1.H2 := by
  classical
  intro A B m hA hB
  let r : ℚ := (B : ℚ) / (A : ℚ)
  let M : ℕ → ℕ := fun k => Classical.choose (exists_bound_multiset (k + 1) r)
  refine ⟨(Finset.range (m + 1)).sup M, ?_⟩
  intro x S hx hS hcard heq
  let L : Multiset ℕ := x ::ₘ S.val
  have hLcard : L.card = S.card + 1 := by
    simp [L]
  have hLpos : ∀ d ∈ L, 0 < d := by
    intro d hd
    rcases Multiset.mem_cons.mp hd with rfl | hdS
    · exact hx
    · exact hS d hdS
  have hSprod_ne : (∏ p ∈ S, (p : ℚ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact_mod_cast (hS p hp).ne'
  have hSfactor :
      ∏ p ∈ S, ((1 : ℚ) + ((p : ℚ))⁻¹) =
        (∏ p ∈ S, ((1 : ℚ) + (p : ℚ))) / (∏ p ∈ S, (p : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast (hS p hp).ne'
    field_simp
    ring
  have hLprod : (L.map (fun d : ℕ => (1 : ℚ) + ((d : ℚ))⁻¹)).prod = r := by
    have hmap :
        (L.map (fun d : ℕ => (1 : ℚ) + ((d : ℚ))⁻¹)).prod =
          ((1 : ℚ) + ((x : ℚ))⁻¹) * (∏ p ∈ S, ((1 : ℚ) + ((p : ℚ))⁻¹)) := by
      rw [Multiset.map_cons, Multiset.prod_cons]
      rfl
    rw [hmap, hSfactor]
    have hx_ne : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
    have hA_ne : (A : ℚ) ≠ 0 := by exact_mod_cast hA.ne'
    have heq_q :
        ((x : ℚ) + 1) * (A : ℚ) * (∏ p ∈ S, ((1 : ℚ) + (p : ℚ))) =
          (x : ℚ) * (B : ℚ) * (∏ p ∈ S, (p : ℚ)) := by
      have hcast := congrArg (fun n : ℕ => (n : ℚ)) heq
      push_cast at hcast
      exact hcast
    dsimp only [r]
    field_simp
    linarith
  have hx_le : x ≤ M S.card :=
    Classical.choose_spec (exists_bound_multiset (S.card + 1) r) L hLcard hLpos hLprod x
      (Multiset.mem_cons_self x S.val)
  exact le_trans hx_le (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hcard)))
