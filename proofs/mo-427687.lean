import OMAStatements.S_mo_427687

open scoped BigOperators

namespace OMA.P_mo_427687

open OMA.S_mo_427687

private lemma weylTerm_nonneg (N : ℕ) (x : ℝ) : 0 ≤ weylTerm N x := by
  unfold weylTerm
  split_ifs
  · exact Nat.cast_nonneg N
  · exact le_min (Nat.cast_nonneg N) (div_nonneg zero_le_one (abs_nonneg _))

private lemma weylTerm_le (N : ℕ) (x : ℝ) : weylTerm N x ≤ N := by
  unfold weylTerm
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private lemma weylTerm_le_inv (N : ℕ) {x : ℝ} (hx : 0 < distNearestInt x) :
    weylTerm N x ≤ 1 / distNearestInt x := by
  unfold weylTerm
  rw [if_neg hx.ne']
  exact min_le_right _ _

private lemma distNearestInt_intCast_add (k : ℤ) (x : ℝ) :
    distNearestInt ((k : ℝ) + x) = distNearestInt x := by
  unfold distNearestInt
  rw [round_intCast_add, Int.cast_add]
  ring_nf

private lemma distNearestInt_ge_min_of_mem_Icc {x a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hax : a ≤ x) (hxb : x ≤ 1 - b) :
    min a b ≤ distNearestInt x := by
  have hx0 : 0 ≤ x := le_trans ha.le hax
  have hx1 : x ≤ 1 := le_trans hxb (sub_le_self 1 hb.le)
  have hround := abs_sub_round x
  rw [abs_le] at hround
  have hge0 : (0 : ℤ) ≤ round x := by
    by_contra hlt
    push Not at hlt
    have hle : (round x : ℝ) ≤ -1 := by
      have h1 : round x ≤ -1 := Int.le_sub_one_of_lt hlt
      exact_mod_cast h1
    linarith
  have hle1 : round x ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hge : (2 : ℤ) ≤ round x := hgt
    have hgeR : (2 : ℝ) ≤ (round x : ℝ) := by exact_mod_cast hge
    linarith
  have hcases : round x = 0 ∨ round x = 1 := by omega
  unfold distNearestInt
  rcases hcases with h0 | h1
  · rw [h0, Int.cast_zero, sub_zero, abs_of_nonneg hx0]
    exact le_trans (min_le_left _ _) hax
  · rw [h1, Int.cast_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx1)]
    exact le_trans (min_le_right _ _) (by linarith)

private lemma half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have h4 : Real.exp 1 < (4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog : (1 : ℝ) < Real.log 4 := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h4
  have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4eq, Real.log_pow] at hlog
  norm_num at hlog
  linarith

private lemma sum_min_inv_le (q N : ℕ) (hq : 1 ≤ q) (hN : 2 ≤ N) :
    ∑ r ∈ Finset.Icc 1 q, min (N : ℝ) (2 * (q : ℝ) / (r : ℝ)) ≤
      10 * (q : ℝ) * Real.log (N : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog2 : (1 : ℝ) / 2 < Real.log (N : ℝ) :=
    lt_of_lt_of_le half_lt_log_two (Real.log_le_log (by norm_num) hNR)
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  set R : ℕ := 2 * q / N
  have hunion : Finset.Icc 1 q = Finset.Icc 1 (min q R) ∪ Finset.Icc (R + 1) q := by
    ext r
    simp only [Finset.mem_union, Finset.mem_Icc]
    constructor
    · intro ⟨hr1, hr2⟩
      by_cases hle : r ≤ R
      · left; exact ⟨hr1, le_min hr2 hle⟩
      · right; exact ⟨Nat.succ_le_of_lt (lt_of_not_ge hle), hr2⟩
    · rintro (⟨hr1, hr2⟩ | ⟨hr1, hr2⟩)
      · exact ⟨hr1, le_trans hr2 (min_le_left _ _)⟩
      · exact ⟨le_trans (Nat.le_add_left 1 R) hr1, hr2⟩
  have hdisj : Disjoint (Finset.Icc 1 (min q R)) (Finset.Icc (R + 1) q) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    rw [Finset.mem_Icc] at hr1 hr2
    have h1 : r ≤ R := le_trans hr1.2 (min_le_right _ _)
    exact absurd hr2.1 (Nat.not_le_of_lt (Nat.lt_succ_of_le h1))
  have hsum_eq : ∑ r ∈ Finset.Icc 1 q, min (N : ℝ) (2 * (q : ℝ) / (r : ℝ)) =
      (∑ r ∈ Finset.Icc 1 (min q R), min (N : ℝ) (2 * (q : ℝ) / (r : ℝ))) +
      (∑ r ∈ Finset.Icc (R + 1) q, min (N : ℝ) (2 * (q : ℝ) / (r : ℝ))) := by
    rw [hunion, Finset.sum_union hdisj]
  have hpart1 : ∑ r ∈ Finset.Icc 1 (min q R), min (N : ℝ) (2 * (q : ℝ) / (r : ℝ)) ≤
      4 * (q : ℝ) * Real.log (N : ℝ) := by
    have hcard : (Finset.Icc 1 (min q R)).card ≤ R := by
      simp only [Nat.card_Icc, Nat.add_sub_cancel]
      exact min_le_right q R
    calc ∑ r ∈ Finset.Icc 1 (min q R), min (N : ℝ) (2 * (q : ℝ) / (r : ℝ))
      _ ≤ ∑ _r ∈ Finset.Icc 1 (min q R), (N : ℝ) := by
        gcongr; exact min_le_left _ _
      _ = ((Finset.Icc 1 (min q R)).card : ℝ) * (N : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R : ℝ) * (N : ℝ) := by
        gcongr
      _ ≤ (2 * (q : ℝ) / (N : ℝ)) * (N : ℝ) := by
        gcongr
        have hmul : R * N ≤ 2 * q := Nat.div_mul_le_self (2 * q) N
        have hmulR : (R : ℝ) * (N : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hmul
        exact (le_div_iff₀ hNpos).mpr hmulR
      _ = 2 * (q : ℝ) := by field_simp
      _ ≤ 4 * (q : ℝ) * Real.log (N : ℝ) := by nlinarith
  have hpart2 : ∑ r ∈ Finset.Icc (R + 1) q, min (N : ℝ) (2 * (q : ℝ) / (r : ℝ)) ≤
      6 * (q : ℝ) * Real.log (N : ℝ) := by
    by_cases hRq : q < R + 1
    · have hempty : Finset.Icc (R + 1) q = ∅ := Finset.Icc_eq_empty (not_le.mpr hRq)
      rw [hempty, Finset.sum_empty]
      positivity
    push Not at hRq
    have hsum_inv : ∑ r ∈ Finset.Icc (R + 1) q, (r : ℝ)⁻¹ =
        ((harmonic q : ℚ) : ℝ) - ((harmonic R : ℚ) : ℝ) := by
      rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc]
      push_cast
      have hsub : Finset.Icc 1 R ⊆ Finset.Icc 1 q :=
        Finset.Icc_subset_Icc_right (Nat.le_of_succ_le hRq)
      have hadd := Finset.sum_sdiff hsub (f := fun r : ℕ => (r : ℝ)⁻¹)
      have hsdiff : Finset.Icc 1 q \ Finset.Icc 1 R = Finset.Icc (R + 1) q := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_Icc]
        constructor
        · intro ⟨⟨hx1, hx2⟩, hnot⟩
          exact ⟨Nat.succ_le_of_lt (lt_of_not_ge fun h => hnot ⟨hx1, h⟩), hx2⟩
        · intro ⟨hx1, hx2⟩
          exact ⟨⟨le_trans (Nat.le_add_left 1 R) hx1, hx2⟩, fun ⟨_, h⟩ => Nat.not_le_of_lt hx1 h⟩
      rw [hsdiff] at hadd
      linarith
    have hhar : ((harmonic q : ℚ) : ℝ) - ((harmonic R : ℚ) : ℝ) ≤
        1 + Real.log (q : ℝ) - Real.log ((R + 1 : ℕ) : ℝ) := by
      have h1 := harmonic_le_one_add_log q
      have h2 := log_add_one_le_harmonic R
      linarith
    have hR1pos : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) := by positivity
    have hlog_bound : 1 + Real.log (q : ℝ) - Real.log ((R + 1 : ℕ) : ℝ) ≤
        3 * Real.log (N : ℝ) := by
      rw [add_sub_assoc, ← Real.log_div hqR.ne' hR1pos.ne']
      have hdiv : (q : ℝ) / ((R + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
        have hlt : 2 * q < (R + 1) * N := by
          have h0 : 0 < N := by omega
          simpa [R, Nat.add_comm, Nat.mul_comm] using Nat.lt_mul_div_succ (2 * q) h0
        have hltR : 2 * (q : ℝ) < ((R + 1 : ℕ) : ℝ) * (N : ℝ) := by exact_mod_cast hlt
        rw [div_le_iff₀ hR1pos]
        nlinarith
      have hdiv_pos : 0 < (q : ℝ) / ((R + 1 : ℕ) : ℝ) := div_pos hqR hR1pos
      have hlog_div : Real.log ((q : ℝ) / ((R + 1 : ℕ) : ℝ)) ≤ Real.log (N : ℝ) :=
        Real.log_le_log hdiv_pos hdiv
      linarith
    calc ∑ r ∈ Finset.Icc (R + 1) q, min (N : ℝ) (2 * (q : ℝ) / (r : ℝ))
      _ ≤ ∑ r ∈ Finset.Icc (R + 1) q, 2 * (q : ℝ) / (r : ℝ) := by
        gcongr; exact min_le_right _ _
      _ = 2 * (q : ℝ) * ∑ r ∈ Finset.Icc (R + 1) q, (r : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
      _ ≤ 2 * (q : ℝ) * (3 * Real.log (N : ℝ)) := by
        gcongr
        exact hsum_inv ▸ hhar.trans hlog_bound
      _ = 6 * (q : ℝ) * Real.log (N : ℝ) := by ring
  linarith

private lemma block_pointwise (α : ℝ) (l : ℤ) (q : ℕ) (hq : 8 ≤ q)
    (happrox : |α - (l : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2))
    (B N j : ℕ) (hj : j < q)
    (u : ℤ) (r : ℕ) (hr_eq : (r : ℤ) = (u + (j : ℤ) * l) % (q : ℤ))
    (hr_ge : 3 ≤ r) (hr_le : r ≤ q - 3)
    (hu : |(q : ℝ) * ((B : ℝ) * α) - (u : ℝ)| ≤ 1 / 2) :
    weylTerm N (((B + j : ℕ) : ℝ) * α) ≤
      min (N : ℝ) (2 * (q : ℝ) / (r : ℝ)) + min (N : ℝ) (2 * (q : ℝ) / ((q - r : ℕ) : ℝ)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  set β : ℝ := (B : ℝ) * α
  set k' : ℤ := (u + (j : ℤ) * l) / (q : ℤ)
  have hdiv_add : (q : ℤ) * k' + (r : ℤ) = u + (j : ℤ) * l := by
    rw [hr_eq]
    exact Int.mul_ediv_add_emod (u + (j : ℤ) * l) (q : ℤ)
  set eps : ℝ := ((q : ℝ) * β - (u : ℝ)) + (j : ℝ) * ((q : ℝ) * (α - (l : ℝ) / (q : ℝ)))
  have heps_j : |(j : ℝ) * ((q : ℝ) * (α - (l : ℝ) / (q : ℝ)))| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j), abs_mul, abs_of_nonneg hqR.le]
    have hjq : (j : ℝ) ≤ q := by exact_mod_cast hj.le
    calc (j : ℝ) * ((q : ℝ) * |α - (l : ℝ) / (q : ℝ)|)
      _ ≤ (q : ℝ) * ((q : ℝ) * (1 / ((q : ℝ) ^ 2))) := by gcongr
      _ = 1 := by field_simp
  have heps : |eps| ≤ 3 / 2 := by
    have htri := abs_add_le ((q : ℝ) * β - (u : ℝ)) ((j : ℝ) * ((q : ℝ) * (α - (l : ℝ) / (q : ℝ))))
    linarith
  rw [abs_le] at heps
  have hdecomp : ((B + j : ℕ) : ℝ) * α = (k' : ℝ) + ((r : ℝ) + eps) / (q : ℝ) := by
    push_cast
    have hdiv_addR : (q : ℝ) * (k' : ℝ) + (r : ℝ) = (u : ℝ) + (j : ℝ) * (l : ℝ) := by
      exact_mod_cast hdiv_add
    dsimp [eps, β]
    field_simp
    nlinarith
  have hdist_eq : distNearestInt (((B + j : ℕ) : ℝ) * α) =
      distNearestInt (((r : ℝ) + eps) / (q : ℝ)) := by
    rw [hdecomp, distNearestInt_intCast_add]
  have ha_pos : (0 : ℝ) < (r : ℝ) / (2 * (q : ℝ)) := by
    have : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    positivity
  have hb_pos : (0 : ℝ) < ((q - r : ℕ) : ℝ) / (2 * (q : ℝ)) := by
    have : (0 : ℝ) < (q - r : ℕ) := by exact_mod_cast (by omega : 0 < q - r)
    positivity
  have hax : (r : ℝ) / (2 * (q : ℝ)) ≤ ((r : ℝ) + eps) / (q : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hqR]
    have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr_ge
    nlinarith
  have hxb : ((r : ℝ) + eps) / (q : ℝ) ≤ 1 - ((q - r : ℕ) : ℝ) / (2 * (q : ℝ)) := by
    have hqrR : ((q - r : ℕ) : ℝ) = (q : ℝ) - (r : ℝ) := by exact_mod_cast Nat.cast_sub (by omega)
    have hqr3 : (3 : ℝ) ≤ ((q - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ q - r)
    rw [hqrR]
    rw [le_sub_iff_add_le, div_add_div _ _ hqR.ne' (by positivity), div_le_one (by positivity)]
    nlinarith
  have hmin_le : min ((r : ℝ) / (2 * (q : ℝ))) (((q - r : ℕ) : ℝ) / (2 * (q : ℝ))) ≤
      distNearestInt (((B + j : ℕ) : ℝ) * α) := by
    rw [hdist_eq]
    exact distNearestInt_ge_min_of_mem_Icc ha_pos hb_pos hax hxb
  have hdist_pos : 0 < distNearestInt (((B + j : ℕ) : ℝ) * α) :=
    lt_of_lt_of_le (lt_min ha_pos hb_pos) hmin_le
  have hinv := weylTerm_le_inv N hdist_pos
  have hleN := weylTerm_le N (((B + j : ℕ) : ℝ) * α)
  rcases le_total ((r : ℝ) / (2 * (q : ℝ))) (((q - r : ℕ) : ℝ) / (2 * (q : ℝ))) with hlr | hrl
  · rw [min_eq_left hlr] at hmin_le
    have hinv1 : 1 / distNearestInt (((B + j : ℕ) : ℝ) * α) ≤ 2 * (q : ℝ) / (r : ℝ) := by
      calc 1 / distNearestInt (((B + j : ℕ) : ℝ) * α)
        _ ≤ 1 / ((r : ℝ) / (2 * (q : ℝ))) := one_div_le_one_div_of_le ha_pos hmin_le
        _ = 2 * (q : ℝ) / (r : ℝ) := by rw [one_div_div]
    have hle1 : weylTerm N (((B + j : ℕ) : ℝ) * α) ≤ min (N : ℝ) (2 * (q : ℝ) / (r : ℝ)) :=
      le_min hleN (le_trans hinv hinv1)
    have hnn2 : 0 ≤ min (N : ℝ) (2 * (q : ℝ) / ((q - r : ℕ) : ℝ)) :=
      le_min (Nat.cast_nonneg N) (by positivity)
    linarith
  · rw [min_eq_right hrl] at hmin_le
    have hinv2 : 1 / distNearestInt (((B + j : ℕ) : ℝ) * α) ≤
        2 * (q : ℝ) / ((q - r : ℕ) : ℝ) := by
      calc 1 / distNearestInt (((B + j : ℕ) : ℝ) * α)
        _ ≤ 1 / (((q - r : ℕ) : ℝ) / (2 * (q : ℝ))) := one_div_le_one_div_of_le hb_pos hmin_le
        _ = 2 * (q : ℝ) / ((q - r : ℕ) : ℝ) := by rw [one_div_div]
    have hle2 : weylTerm N (((B + j : ℕ) : ℝ) * α) ≤
        min (N : ℝ) (2 * (q : ℝ) / ((q - r : ℕ) : ℝ)) :=
      le_min hleN (le_trans hinv hinv2)
    have hnn1 : 0 ≤ min (N : ℝ) (2 * (q : ℝ) / (r : ℝ)) :=
      le_min (Nat.cast_nonneg N) (by positivity)
    linarith

private lemma block_sum_le (α : ℝ) (l : ℤ) (q : ℕ) (hq : 0 < q)
    (hlq : Nat.Coprime l.natAbs q)
    (happrox : |α - (l : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2))
    (B N : ℕ) (hN : 2 ≤ N) :
    ∑ j ∈ Finset.range q, weylTerm N (((B + j : ℕ) : ℝ) * α) ≤
      20 * ((N : ℝ) + (q : ℝ) * Real.log (N : ℝ)) := by
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hlog_pos : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  by_cases hq8 : q < 8
  · calc ∑ j ∈ Finset.range q, weylTerm N (((B + j : ℕ) : ℝ) * α)
      _ ≤ ∑ _j ∈ Finset.range q, (N : ℝ) := by
        gcongr; exact weylTerm_le N _
      _ = (q : ℝ) * (N : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 7 * (N : ℝ) := by
        gcongr
        have : q ≤ 7 := by omega
        exact_mod_cast this
      _ ≤ 20 * ((N : ℝ) + (q : ℝ) * Real.log (N : ℝ)) := by nlinarith [mul_nonneg hqR.le hlog_pos]
  push Not at hq8
  set u : ℤ := round ((q : ℝ) * ((B : ℝ) * α))
  have hu : |(q : ℝ) * ((B : ℝ) * α) - (u : ℝ)| ≤ 1 / 2 := abs_sub_round _
  let phi : ℕ → ℕ := fun j => ((u + (j : ℤ) * l) % (q : ℤ)).toNat
  have hphi_mem : ∀ j ∈ Finset.range q, phi j ∈ Finset.range q := by
    intro j _
    rw [Finset.mem_range]
    have hmod_nonneg : 0 ≤ (u + (j : ℤ) * l) % (q : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast hq.ne')
    have hmod_lt : (u + (j : ℤ) * l) % (q : ℤ) < (q : ℤ) :=
      Int.emod_lt_of_pos _ (by exact_mod_cast hq)
    exact (Int.toNat_lt hmod_nonneg).mpr hmod_lt
  have hphi_inj : Set.InjOn phi (Finset.range q) := by
    intro j1 hj1 j2 hj2 heq
    rw [Finset.mem_coe, Finset.mem_range] at hj1 hj2
    have hm1 : 0 ≤ (u + (j1 : ℤ) * l) % (q : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast hq.ne')
    have hm2 : 0 ≤ (u + (j2 : ℤ) * l) % (q : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast hq.ne')
    have hmod_eq : (u + (j1 : ℤ) * l) % (q : ℤ) = (u + (j2 : ℤ) * l) % (q : ℤ) := by
      dsimp [phi] at heq
      omega
    have hdvd : (q : ℤ) ∣ ((j1 : ℤ) - (j2 : ℤ)) * l := by
      have hsub : (u + (j1 : ℤ) * l) - (u + (j2 : ℤ) * l) = ((j1 : ℤ) - (j2 : ℤ)) * l := by ring
      rw [← hsub, Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod_eq, sub_self, Int.zero_emod]
    have hdvd_nat : q ∣ ((j1 : ℤ) - (j2 : ℤ)).natAbs * l.natAbs := by
      have := Int.natCast_dvd.mp hdvd
      simpa [Int.natAbs_mul] using this
    have hdvd_diff : q ∣ ((j1 : ℤ) - (j2 : ℤ)).natAbs :=
      hlq.symm.dvd_of_dvd_mul_right hdvd_nat
    have hlt_diff : ((j1 : ℤ) - (j2 : ℤ)).natAbs < q := by omega
    have hzero : ((j1 : ℤ) - (j2 : ℤ)).natAbs = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvd_diff hlt_diff
    omega
  have hphi_image : (Finset.range q).image phi = Finset.range q := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
      exact hphi_mem j hj
    · rw [Finset.card_image_of_injOn hphi_inj]
  let termR : ℕ → ℝ := fun r =>
    if r ≤ 2 ∨ q - 2 ≤ r then (N : ℝ)
    else min (N : ℝ) (2 * (q : ℝ) / (r : ℝ)) + min (N : ℝ) (2 * (q : ℝ) / ((q - r : ℕ) : ℝ))
  have hpoint : ∀ j ∈ Finset.range q,
      weylTerm N (((B + j : ℕ) : ℝ) * α) ≤ termR (phi j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    dsimp only [termR]
    split_ifs with hbad
    · exact weylTerm_le N _
    · push Not at hbad
      have hr_ge : 3 ≤ phi j := by omega
      have hr_le : phi j ≤ q - 3 := by omega
      have hr_eq : (phi j : ℤ) = (u + (j : ℤ) * l) % (q : ℤ) := by
        dsimp [phi]
        exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq.ne'))
      exact block_pointwise α l q hq8 happrox B N j hj u (phi j) hr_eq hr_ge hr_le hu
  have hsum_reidx : ∑ j ∈ Finset.range q, weylTerm N (((B + j : ℕ) : ℝ) * α) ≤
      ∑ r ∈ Finset.range q, termR r := by
    calc ∑ j ∈ Finset.range q, weylTerm N (((B + j : ℕ) : ℝ) * α)
      _ ≤ ∑ j ∈ Finset.range q, termR (phi j) := Finset.sum_le_sum hpoint
      _ = ∑ r ∈ (Finset.range q).image phi, termR r := by
        rw [Finset.sum_image (fun a ha b hb hab => hphi_inj ha hb hab)]
      _ = ∑ r ∈ Finset.range q, termR r := by rw [hphi_image]
  have hbad_subset : (Finset.range q).filter (fun r => r ≤ 2 ∨ q - 2 ≤ r) ⊆
      {0, 1, 2, q - 2, q - 1} := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hbad_card : ((Finset.range q).filter (fun r => r ≤ 2 ∨ q - 2 ≤ r)).card ≤ 5 := by
    have h5 : ({0, 1, 2, q - 2, q - 1} : Finset ℕ).card ≤ 5 := by
      have h1 : ({q - 1} : Finset ℕ).card ≤ 1 := by simp
      have h2 : ({q - 2, q - 1} : Finset ℕ).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by omega)
      have h3 : ({2, q - 2, q - 1} : Finset ℕ).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (by omega)
      have h4 : ({1, 2, q - 2, q - 1} : Finset ℕ).card ≤ 4 :=
        (Finset.card_insert_le _ _).trans (by omega)
      exact (Finset.card_insert_le _ _).trans (by omega)
    exact (Finset.card_le_card hbad_subset).trans h5
  have hsplit_termR : ∑ r ∈ Finset.range q, termR r =
      (∑ _r ∈ (Finset.range q).filter (fun r => r ≤ 2 ∨ q - 2 ≤ r), (N : ℝ)) +
      (∑ r ∈ (Finset.range q).filter (fun r => ¬(r ≤ 2 ∨ q - 2 ≤ r)),
        (min (N : ℝ) (2 * (q : ℝ) / (r : ℝ)) + min (N : ℝ) (2 * (q : ℝ) / ((q - r : ℕ) : ℝ)))) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range q) (fun r => r ≤ 2 ∨ q - 2 ≤ r)]
    congr 1
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_filter] at hr
      dsimp only [termR]
      rw [if_pos hr.2]
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_filter] at hr
      dsimp only [termR]
      rw [if_neg hr.2]
  have hbad_sum : ∑ _r ∈ (Finset.range q).filter (fun r => r ≤ 2 ∨ q - 2 ≤ r), (N : ℝ) ≤
      5 * (N : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcardR : (((Finset.range q).filter (fun r => r ≤ 2 ∨ q - 2 ≤ r)).card : ℝ) ≤ 5 := by
      exact_mod_cast hbad_card
    gcongr
  have hgood_sub : (Finset.range q).filter (fun r => ¬(r ≤ 2 ∨ q - 2 ≤ r)) ⊆ Finset.Icc 1 q := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    rw [Finset.mem_Icc]
    omega
  have hgood_inv_sub :
      ((Finset.range q).filter (fun r => ¬(r ≤ 2 ∨ q - 2 ≤ r))).image (fun r => q - r) ⊆
        Finset.Icc 1 q := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range] at hr
    rw [Finset.mem_Icc]
    omega
  have hgood_sum1 :
      ∑ r ∈ (Finset.range q).filter (fun r => ¬(r ≤ 2 ∨ q - 2 ≤ r)),
        min (N : ℝ) (2 * (q : ℝ) / (r : ℝ)) ≤ 10 * (q : ℝ) * Real.log (N : ℝ) := by
    calc ∑ r ∈ (Finset.range q).filter (fun r => ¬(r ≤ 2 ∨ q - 2 ≤ r)),
          min (N : ℝ) (2 * (q : ℝ) / (r : ℝ))
      _ ≤ ∑ r ∈ Finset.Icc 1 q, min (N : ℝ) (2 * (q : ℝ) / (r : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hgood_sub
          (fun r _ _ => le_min hNpos.le (by positivity))
      _ ≤ 10 * (q : ℝ) * Real.log (N : ℝ) := sum_min_inv_le q N hq hN
  have hgood_sum2 :
      ∑ r ∈ (Finset.range q).filter (fun r => ¬(r ≤ 2 ∨ q - 2 ≤ r)),
        min (N : ℝ) (2 * (q : ℝ) / ((q - r : ℕ) : ℝ)) ≤ 10 * (q : ℝ) * Real.log (N : ℝ) := by
    have hinj : Set.InjOn (fun r => q - r)
        ((Finset.range q).filter (fun r => ¬(r ≤ 2 ∨ q - 2 ≤ r))) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
      dsimp only at hab
      omega
    calc ∑ r ∈ (Finset.range q).filter (fun r => ¬(r ≤ 2 ∨ q - 2 ≤ r)),
          min (N : ℝ) (2 * (q : ℝ) / ((q - r : ℕ) : ℝ))
      _ = ∑ s ∈ ((Finset.range q).filter (fun r => ¬(r ≤ 2 ∨ q - 2 ≤ r))).image (fun r => q - r),
          min (N : ℝ) (2 * (q : ℝ) / (s : ℝ)) := by
        rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
      _ ≤ ∑ s ∈ Finset.Icc 1 q, min (N : ℝ) (2 * (q : ℝ) / (s : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hgood_inv_sub
          (fun s _ _ => le_min hNpos.le (by positivity))
      _ ≤ 10 * (q : ℝ) * Real.log (N : ℝ) := sum_min_inv_le q N hq hN
  have hgood_sum :
      ∑ r ∈ (Finset.range q).filter (fun r => ¬(r ≤ 2 ∨ q - 2 ≤ r)),
        (min (N : ℝ) (2 * (q : ℝ) / (r : ℝ)) + min (N : ℝ) (2 * (q : ℝ) / ((q - r : ℕ) : ℝ))) ≤
      20 * (q : ℝ) * Real.log (N : ℝ) := by
    rw [Finset.sum_add_distrib]
    linarith
  linarith

private lemma sum_biUnion_le_sum_sum_nonneg {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert his]
    have hdisj_union : t i ∪ s.biUnion t = t i ∪ (s.biUnion t \ t i) := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    have hdisj : Disjoint (t i) (s.biUnion t \ t i) := disjoint_sdiff_self_right
    calc ∑ x ∈ t i ∪ s.biUnion t, f x
      _ = ∑ x ∈ t i, f x + ∑ x ∈ s.biUnion t \ t i, f x := by
        rw [hdisj_union, Finset.sum_union hdisj]
      _ ≤ ∑ x ∈ t i, f x + ∑ x ∈ s.biUnion t, f x :=
        add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ => hf x))
      _ ≤ ∑ x ∈ t i, f x + ∑ j ∈ s, ∑ x ∈ t j, f x := add_le_add le_rfl ih

end OMA.P_mo_427687

open OMA.S_mo_427687 OMA.P_mo_427687

theorem OMA.solution : type_of% @OMA.S_mo_427687.main := by
  refine ⟨20, by norm_num, ?_⟩
  intro α l q hq hlq happrox M N P a _hM hN _hP _hPM
  have hsub : (Finset.Icc 1 M).filter (fun m => m ≡ a [MOD P]) ⊆ Finset.Icc 1 M :=
    Finset.filter_subset _ _
  have hle_full :
      ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m ≡ a [MOD P]), weylTerm N ((m : ℝ) * α) ≤
        ∑ m ∈ Finset.Icc 1 M, weylTerm N ((m : ℝ) * α) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => weylTerm_nonneg N ((m : ℝ) * α))
  let blocks : Finset ℕ := Finset.range (M / q + 1)
  have hcover : Finset.Icc 1 M ⊆
      blocks.biUnion (fun k => (Finset.range q).image (fun j => k * q + 1 + j)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_biUnion]
    refine ⟨(m - 1) / q, ?_, ?_⟩
    · rw [Finset.mem_range]
      have hdiv : (m - 1) / q ≤ M / q := Nat.div_le_div_right (by omega)
      omega
    · rw [Finset.mem_image]
      refine ⟨(m - 1) % q, ?_, ?_⟩
      · rw [Finset.mem_range]
        exact Nat.mod_lt (m - 1) hq
      · have hqm := Nat.div_add_mod (m - 1) q
        rw [Nat.mul_comm] at hqm
        omega
  have hsum_blocks :
      ∑ m ∈ Finset.Icc 1 M, weylTerm N ((m : ℝ) * α) ≤
        ∑ k ∈ blocks, ∑ j ∈ Finset.range q, weylTerm N (((k * q + 1 + j : ℕ) : ℝ) * α) := by
    calc ∑ m ∈ Finset.Icc 1 M, weylTerm N ((m : ℝ) * α)
      _ ≤ ∑ m ∈ blocks.biUnion (fun k => (Finset.range q).image (fun j => k * q + 1 + j)),
          weylTerm N ((m : ℝ) * α) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun m _ _ => weylTerm_nonneg N ((m : ℝ) * α))
      _ ≤ ∑ k ∈ blocks, ∑ m ∈ (Finset.range q).image (fun j => k * q + 1 + j),
          weylTerm N ((m : ℝ) * α) :=
        sum_biUnion_le_sum_sum_nonneg blocks _ _ (fun m => weylTerm_nonneg N ((m : ℝ) * α))
      _ = ∑ k ∈ blocks, ∑ j ∈ Finset.range q, weylTerm N (((k * q + 1 + j : ℕ) : ℝ) * α) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_image]
        intro j1 _ j2 _ heq
        dsimp only at heq
        omega
  have hper_block : ∀ k ∈ blocks,
      ∑ j ∈ Finset.range q, weylTerm N (((k * q + 1 + j : ℕ) : ℝ) * α) ≤
        20 * ((N : ℝ) + (q : ℝ) * Real.log (N : ℝ)) := by
    intro k _
    exact block_sum_le α l q hq hlq happrox (k * q + 1) N hN
  have hblocks_sum :
      ∑ k ∈ blocks, ∑ j ∈ Finset.range q, weylTerm N (((k * q + 1 + j : ℕ) : ℝ) * α) ≤
        ((M / q + 1 : ℕ) : ℝ) * (20 * ((N : ℝ) + (q : ℝ) * Real.log (N : ℝ))) := by
    calc ∑ k ∈ blocks, ∑ j ∈ Finset.range q, weylTerm N (((k * q + 1 + j : ℕ) : ℝ) * α)
      _ ≤ ∑ _k ∈ blocks, (20 * ((N : ℝ) + (q : ℝ) * Real.log (N : ℝ))) :=
        Finset.sum_le_sum hper_block
      _ = ((M / q + 1 : ℕ) : ℝ) * (20 * ((N : ℝ) + (q : ℝ) * Real.log (N : ℝ))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hcard_le : ((M / q + 1 : ℕ) : ℝ) ≤ 1 + (M : ℝ) / (q : ℝ) := by
    have hmul : (M / q : ℕ) * q ≤ M := Nat.div_mul_le_self M q
    have hmulR : ((M / q : ℕ) : ℝ) * (q : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmul
    have hdivR : ((M / q : ℕ) : ℝ) ≤ (M : ℝ) / (q : ℝ) := (le_div_iff₀ hqR).mpr hmulR
    push_cast
    linarith
  have hnonneg_rhs : 0 ≤ 20 * ((N : ℝ) + (q : ℝ) * Real.log (N : ℝ)) := by
    have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
    positivity
  calc ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m ≡ a [MOD P]), weylTerm N ((m : ℝ) * α)
    _ ≤ ∑ m ∈ Finset.Icc 1 M, weylTerm N ((m : ℝ) * α) := hle_full
    _ ≤ ∑ k ∈ blocks, ∑ j ∈ Finset.range q, weylTerm N (((k * q + 1 + j : ℕ) : ℝ) * α) :=
      hsum_blocks
    _ ≤ ((M / q + 1 : ℕ) : ℝ) * (20 * ((N : ℝ) + (q : ℝ) * Real.log (N : ℝ))) := hblocks_sum
    _ ≤ (1 + (M : ℝ) / (q : ℝ)) * (20 * ((N : ℝ) + (q : ℝ) * Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_right hcard_le hnonneg_rhs
    _ = 20 * (1 + (M : ℝ) / (q : ℝ)) * ((N : ℝ) + (q : ℝ) * Real.log (N : ℝ)) := by ring
