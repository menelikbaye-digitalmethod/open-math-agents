import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R3

/-! Proof of Erdos1052.erdos_1052.R6.H3.R4.H2.R3.H3. -/

namespace OMA.P_Erdos1052_erdos_1052_R6_H3_R4_H2_R3_H3

open Finset
open scoped BigOperators

private lemma prod_one_add_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  have hsum_all : ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d = 2 * n := by
    have hself : n ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)) := by
      simp only [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨dvd_rfl, hpos.ne'⟩, ?_⟩
      rw [Nat.div_self hpos]
      exact Nat.coprime_one_right n
    have herase : Erdos1052.properUnitaryDivisors n =
        (n.divisors.filter (fun d => Nat.Coprime d (n / d))).erase n := by
      ext d
      simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico,
        Finset.mem_erase, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, h2⟩, hd, hc⟩
        exact ⟨h2.ne, ⟨hd, hpos.ne'⟩, hc⟩
      · rintro ⟨hne, ⟨hd, _⟩, hc⟩
        have hd0 : d ≠ 0 := by rintro rfl; exact hpos.ne' (zero_dvd_iff.mp hd)
        exact ⟨⟨Nat.pos_of_ne_zero hd0, lt_of_le_of_ne (Nat.le_of_dvd hpos hd) hne⟩, hd, hc⟩
    rw [← Finset.sum_erase_add _ _ hself, ← herase, hs]
    ring
  rw [← hsum_all, Finset.prod_one_add]
  refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p ^ n.factorization p) ?_ ?_ ?_ ?_
  · intro s hs
    have hs_sub : s ⊆ n.primeFactors := Finset.mem_powerset.mp hs
    have hprod_eq : (∏ p ∈ s, p ^ n.factorization p) *
        (∏ p ∈ n.primeFactors \ s, p ^ n.factorization p) = n := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hs_sub]
      exact (Nat.prod_primeFactors_pow_factorization hpos.ne').symm
    have hd_pos : 0 < ∏ p ∈ s, p ^ n.factorization p :=
      Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hs_sub hp)).pos _
    have hdvd : (∏ p ∈ s, p ^ n.factorization p) ∣ n := ⟨_, hprod_eq.symm⟩
    have hdiv_eq : n / (∏ p ∈ s, p ^ n.factorization p) =
        ∏ p ∈ n.primeFactors \ s, p ^ n.factorization p :=
      Nat.div_eq_of_eq_mul_right hd_pos hprod_eq.symm
    rw [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨hdvd, hpos.ne'⟩, ?_⟩
    rw [hdiv_eq]
    refine Nat.coprime_prod_left_iff.mpr fun p hp => Nat.coprime_prod_right_iff.mpr fun q hq => ?_
    have hp_prime := Nat.prime_of_mem_primeFactors (hs_sub hp)
    have hq_prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
    have hpq : p ≠ q := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hp)
    exact ((hp_prime.coprime_iff_not_dvd.mpr fun hd =>
      hpq ((Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hd)).pow_left _).pow_right _
  · intro s₁ hs₁ s₂ hs₂ heq
    have hs₁_sub : s₁ ⊆ n.primeFactors := Finset.mem_powerset.mp hs₁
    have hs₂_sub : s₂ ⊆ n.primeFactors := Finset.mem_powerset.mp hs₂
    ext p
    constructor <;> intro hp
    · have hp_prime := Nat.prime_of_mem_primeFactors (hs₁_sub hp)
      have hfac_pos : 1 ≤ n.factorization p :=
        (hp_prime.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors (hs₁_sub hp))
      have hdvd : p ∣ ∏ q ∈ s₂, q ^ n.factorization q := by
        rw [← heq]
        exact dvd_trans (dvd_pow_self p (by omega)) (Finset.dvd_prod_of_mem _ hp)
      obtain ⟨q, hq, hpq⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hdvd
      have hq_prime := Nat.prime_of_mem_primeFactors (hs₂_sub hq)
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp (hp_prime.dvd_of_dvd_pow hpq)
      exact hpeq ▸ hq
    · have hp_prime := Nat.prime_of_mem_primeFactors (hs₂_sub hp)
      have hfac_pos : 1 ≤ n.factorization p :=
        (hp_prime.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors (hs₂_sub hp))
      have hdvd : p ∣ ∏ q ∈ s₁, q ^ n.factorization q := by
        rw [heq]
        exact dvd_trans (dvd_pow_self p (by omega)) (Finset.dvd_prod_of_mem _ hp)
      obtain ⟨q, hq, hpq⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hdvd
      have hq_prime := Nat.prime_of_mem_primeFactors (hs₁_sub hq)
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp (hp_prime.dvd_of_dvd_pow hpq)
      exact hpeq ▸ hq
  · intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdvd, _⟩, hcop⟩ := hd
    have hd0 : d ≠ 0 := by rintro rfl; exact hpos.ne' (zero_dvd_iff.mp hdvd)
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hpos.ne'), ?_⟩
    have hfac_eq : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hpn : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hp_ndvd : ¬ p ∣ n / d := fun hnd =>
        hp_prime.not_dvd_one (hcop ▸ Nat.dvd_gcd hpn hnd)
      have hnd0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hd0, Nat.le_of_dvd hpos hdvd⟩
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      rw [← hmul, Nat.factorization_mul hd0 hnd0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hp_ndvd, add_zero]
    rw [Finset.prod_congr rfl (fun p hp => by rw [hfac_eq p hp])]
    exact (Nat.prod_primeFactors_pow_factorization hd0).symm
  · intro _ _; rfl

private lemma one_add_inv_pow_le (m : ℕ) (hm : 1 ≤ m) :
    ∀ r : ℕ, (1 + 1 / (m : ℚ)) ^ r ≤ 1 + ((2 ^ r - 1 : ℕ) : ℚ) / (m : ℚ) := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
    have hm_ge : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    have h1r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
    have hpow_nat : 2 ^ (r + 1) - 1 = 2 * (2 ^ r - 1) + 1 := by omega
    have ha_nn : (0 : ℚ) ≤ ((2 ^ r - 1 : ℕ) : ℚ) := Nat.cast_nonneg _
    calc (1 + 1 / (m : ℚ)) ^ (r + 1)
        = (1 + 1 / (m : ℚ)) ^ r * (1 + 1 / (m : ℚ)) := pow_succ _ r
      _ ≤ (1 + ((2 ^ r - 1 : ℕ) : ℚ) / (m : ℚ)) * (1 + 1 / (m : ℚ)) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = 1 + (((2 ^ r - 1 : ℕ) : ℚ) + 1) / (m : ℚ) +
            ((2 ^ r - 1 : ℕ) : ℚ) / ((m : ℚ) * (m : ℚ)) := by field_simp; ring
      _ ≤ 1 + (((2 ^ r - 1 : ℕ) : ℚ) + 1) / (m : ℚ) +
            ((2 ^ r - 1 : ℕ) : ℚ) / (m : ℚ) := by
          have hdiv : ((2 ^ r - 1 : ℕ) : ℚ) / ((m : ℚ) * (m : ℚ)) ≤
              ((2 ^ r - 1 : ℕ) : ℚ) / (m : ℚ) :=
            div_le_div_of_nonneg_left ha_nn hm_pos (by nlinarith)
          linarith
      _ = 1 + ((2 ^ (r + 1) - 1 : ℕ) : ℚ) / (m : ℚ) := by
          rw [hpow_nat]; push_cast; field_simp; ring

private lemma egyptian_prod_finite :
    ∀ (k : ℕ) (q : ℚ), 1 < q →
      {S : Finset ℕ | S.card = k ∧ (∀ x ∈ S, 2 ≤ x) ∧
        ∏ x ∈ S, (1 + 1 / (x : ℚ)) = q}.Finite := by
  intro k
  induction k with
  | zero =>
    intro q hq
    refine Set.Finite.subset Set.finite_empty ?_
    rintro S ⟨hcard, _, hprod⟩
    rw [Finset.card_eq_zero.mp hcard, Finset.prod_empty] at hprod
    linarith
  | succ k ih =>
    intro q hq
    set M : ℕ := Nat.ceil (((2 ^ (k + 1) : ℕ) : ℚ) / (q - 1)) + 2
    have hq1 : (0 : ℚ) < q - 1 := by linarith
    let fiber : ℕ → Set (Finset ℕ) := fun m =>
      if h1 : 1 < q / (1 + 1 / (m : ℚ)) then
        (insert m) '' {T : Finset ℕ | T.card = k ∧ (∀ x ∈ T, 2 ≤ x) ∧
          ∏ x ∈ T, (1 + 1 / (x : ℚ)) = q / (1 + 1 / (m : ℚ))}
      else if q / (1 + 1 / (m : ℚ)) = 1 then {{m}} else ∅
    have hfin_fiber : ∀ m ∈ (Finset.Icc 2 M : Set ℕ), (fiber m).Finite := by
      intro m _; dsimp only [fiber]
      split_ifs with h1 _
      · exact (ih _ h1).image _
      · exact Set.finite_singleton _
      · exact Set.finite_empty
    refine ((Finset.Icc 2 M).finite_toSet.biUnion hfin_fiber).subset ?_
    rintro S ⟨hcard, hge2, hprod⟩
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set m := S.min' hne
    have hm_mem : m ∈ S := Finset.min'_mem S hne
    have hm_ge2 : 2 ≤ m := hge2 m hm_mem
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
    have hq_le : q ≤ (1 + 1 / (m : ℚ)) ^ (k + 1) := by
      rw [← hprod]
      calc ∏ x ∈ S, (1 + 1 / (x : ℚ))
          ≤ ∏ _x ∈ S, (1 + 1 / (m : ℚ)) := by
            refine Finset.prod_le_prod (fun x _ => by positivity) fun x hx => ?_
            have hmx : (m : ℚ) ≤ (x : ℚ) := by exact_mod_cast Finset.min'_le S x hx
            linarith [one_div_le_one_div_of_le hm_pos hmx]
        _ = (1 + 1 / (m : ℚ)) ^ S.card := by rw [Finset.prod_const]
        _ = (1 + 1 / (m : ℚ)) ^ (k + 1) := by rw [hcard]
    have hm_le_M : m ≤ M := by
      have h1 := one_add_inv_pow_le m (by omega) (k + 1)
      have h2 : ((2 ^ (k + 1) - 1 : ℕ) : ℚ) ≤ ((2 ^ (k + 1) : ℕ) : ℚ) := by
        exact_mod_cast Nat.sub_le _ 1
      have h3 : ((2 ^ (k + 1) - 1 : ℕ) : ℚ) / (m : ℚ) ≤ ((2 ^ (k + 1) : ℕ) : ℚ) / (m : ℚ) :=
        div_le_div_of_nonneg_right h2 hm_pos.le
      have h4 : (q - 1) * (m : ℚ) ≤ ((2 ^ (k + 1) : ℕ) : ℚ) := by
        have := (le_div_iff₀ hm_pos).mp (show q - 1 ≤ ((2 ^ (k + 1) : ℕ) : ℚ) / (m : ℚ) by linarith)
        linarith
      have h5 : (m : ℚ) ≤ ((2 ^ (k + 1) : ℕ) : ℚ) / (q - 1) := (le_div_iff₀ hq1).mpr (by linarith)
      have h6 : m ≤ Nat.ceil (((2 ^ (k + 1) : ℕ) : ℚ) / (q - 1)) := by
        exact_mod_cast h5.trans (Nat.le_ceil _)
      omega
    refine Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hm_ge2, hm_le_M⟩)) ?_
    set T := S.erase m
    have hT_card : T.card = k := by rw [Finset.card_erase_of_mem hm_mem, hcard]; omega
    have hT_ge2 : ∀ x ∈ T, 2 ≤ x := fun x hx => hge2 x (Finset.mem_of_mem_erase hx)
    have hfac_pos : (0 : ℚ) < 1 + 1 / (m : ℚ) := by positivity
    have hT_prod : ∏ x ∈ T, (1 + 1 / (x : ℚ)) = q / (1 + 1 / (m : ℚ)) := by
      have hmul : (1 + 1 / (m : ℚ)) * ∏ x ∈ T, (1 + 1 / (x : ℚ)) = q := by
        dsimp only [T]
        rw [Finset.mul_prod_erase S (fun x => (1 : ℚ) + 1 / (x : ℚ)) hm_mem, hprod]
      exact eq_div_of_mul_eq hfac_pos.ne' (by linarith)
    have hT_prod_ge1 : 1 ≤ ∏ x ∈ T, (1 + 1 / (x : ℚ)) := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a U ha ihU =>
        rw [Finset.prod_insert ha]
        have : (1 : ℚ) ≤ 1 + 1 / (a : ℚ) := by
          have : (0 : ℚ) ≤ 1 / (a : ℚ) := by positivity
          linarith
        nlinarith
    have hS_ins : insert m T = S := Finset.insert_erase hm_mem
    dsimp only [fiber]
    by_cases hgt : 1 < q / (1 + 1 / (m : ℚ))
    · rw [dif_pos hgt]
      exact ⟨T, ⟨hT_card, hT_ge2, hT_prod⟩, hS_ins⟩
    · rw [dif_neg hgt]
      have heq1 : q / (1 + 1 / (m : ℚ)) = 1 := le_antisymm (not_lt.mp hgt) (hT_prod ▸ hT_prod_ge1)
      rw [if_pos heq1]
      have hT_empty : T = ∅ := by
        by_contra hTne
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hTne
        have hx_gt1 : (1 : ℚ) < 1 + 1 / (x : ℚ) := by
          have hxpos : (0 : ℚ) < (x : ℚ) := by exact_mod_cast (show 0 < x by have := hT_ge2 x hx; omega)
          linarith [one_div_pos.mpr hxpos]
        have hrest_ge1 : (1 : ℚ) ≤ ∏ y ∈ T.erase x, (1 + 1 / (y : ℚ)) := by
          induction (T.erase x) using Finset.induction_on with
          | empty => simp
          | @insert a U ha ihU =>
            rw [Finset.prod_insert ha]
            have : (1 : ℚ) ≤ 1 + 1 / (a : ℚ) := by
              have : (0 : ℚ) ≤ 1 / (a : ℚ) := by positivity
              linarith
            nlinarith
        have hgt1 : (1 : ℚ) < ∏ y ∈ T, (1 + 1 / (y : ℚ)) := by
          rw [← Finset.mul_prod_erase T (fun y => (1 : ℚ) + 1 / (y : ℚ)) hx]
          nlinarith
        linarith [hT_prod, heq1]
      rw [Set.mem_singleton_iff, ← hS_ins, hT_empty]
      rfl

private lemma finite_unitary_perfect_card_le (K : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ K}.Finite := by
  have hfin : (⋃ k ∈ (Finset.range (K + 1) : Set ℕ),
      (fun S : Finset ℕ => ∏ x ∈ S, x) ''
        {S : Finset ℕ | S.card = k ∧ (∀ x ∈ S, 2 ≤ x) ∧
          ∏ x ∈ S, (1 + 1 / (x : ℚ)) = 2}).Finite :=
    (Finset.range (K + 1)).finite_toSet.biUnion fun k _ =>
      (egyptian_prod_finite k 2 (by norm_num)).image _
  refine hfin.subset ?_
  rintro n ⟨hup, hcard⟩
  obtain ⟨hpos, hprod⟩ := prod_one_add_eq_two_mul hup
  let f : ℕ → ℕ := fun p => p ^ n.factorization p
  have hinj : Set.InjOn f (n.primeFactors : Set ℕ) := by
    intro p hp q hq heq
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hp)
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hq)
    have hpe : 1 ≤ n.factorization p :=
      (hpp.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors (Finset.mem_coe.mp hp))
    have hpdvd : p ∣ q ^ n.factorization q := by
      dsimp only [f] at heq; rw [← heq]; exact dvd_pow_self p (by omega)
    exact (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hpdvd)
  set S := n.primeFactors.image f
  refine Set.mem_biUnion (x := n.primeFactors.card) (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) ?_
  refine ⟨S, ⟨Finset.card_image_of_injOn hinj, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpe : 1 ≤ n.factorization p :=
      (hpp.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors hp)
    exact le_trans hpp.two_le (Nat.le_self_pow (by omega) p)
  · rw [Finset.prod_image (fun p hp q hq heq => hinj hp hq heq)]
    have hprod_n : ∏ p ∈ n.primeFactors, f p = n := (Nat.prod_primeFactors_pow_factorization hpos.ne').symm
    have hq_eq : ∏ p ∈ n.primeFactors, (1 + 1 / ((f p : ℕ) : ℚ)) =
        ((∏ p ∈ n.primeFactors, (1 + f p) : ℕ) : ℚ) / ((∏ p ∈ n.primeFactors, f p : ℕ) : ℚ) := by
      push_cast; rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hfp : ((f p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (pow_pos hpp.pos (n.factorization p)).ne'
      field_simp; ring
    rw [hq_eq, hprod, hprod_n]
    have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    push_cast; field_simp
  · dsimp only [S]
    rw [Finset.prod_image (fun p hp q hq heq => hinj hp hq heq)]
    exact (Nat.prod_primeFactors_pow_factorization hpos.ne').symm

theorem h3_93722 :
    ∀ k : ℕ, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ (n.primeFactors.erase 2).card = k}.Finite := by
  intro k
  refine (finite_unitary_perfect_card_le (k + 1)).subset ?_
  rintro n ⟨hup, hk⟩
  refine ⟨hup, ?_⟩
  by_cases h2 : 2 ∈ n.primeFactors
  · have := Finset.card_erase_of_mem h2
    have hpos : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr ⟨2, h2⟩
    omega
  · rw [Finset.erase_eq_of_notMem h2] at hk
    omega

end OMA.P_Erdos1052_erdos_1052_R6_H3_R4_H2_R3_H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R3.H3 :=
  OMA.P_Erdos1052_erdos_1052_R6_H3_R4_H2_R3_H3.h3_93722
