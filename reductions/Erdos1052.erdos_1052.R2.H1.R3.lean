import OMAReductions.R_Erdos1052_erdos_1052_R2

/-!
The repeated odd core is assembled in order of increasing prime-power size.
For each fixed retained product c, a positive relative deficit in the unitary
divisor sum of the retained components bounds the next missing prime power.
The quantitative estimate uses all omitted odd prime powers, with no assumed
bound on their number. A separate bound on the number of repeated bases then
bounds the depth of this finite branching construction.
-/
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3

-- Count the repeated bases without bounding their sizes or exponents.
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card ≤ K

-- For a fixed retained odd core c, deficient prefix products stay a
-- positive relative distance below 2. The power of 2 and all simple odd
-- components are retained in w, with no bound on these components.
def H2 : Prop :=
  ∀ c : ℕ, ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      let w := ∏ p ∈ n.primeFactors \ (R \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)
      w < 2 → w * (1 + 1 / ((D : ℚ) + 1)) ≤ 2

theorem small_factor_product {N : ℚ} (hN : 0 < N) (k : ℕ) (hk : (k : ℚ) < N) :
    (1 + 1 / N) ^ k ≤ N / (N - k) := by
  induction k with
  | zero => simp [hN.ne']
  | succ k ih =>
    have hk' : (k : ℚ) + 1 < N := by exact_mod_cast hk
    have h0 : 0 < N - k := by linarith
    have h1 : 0 < N - ((k : ℚ) + 1) := by linarith
    rw [pow_succ, Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_right (ih (by linarith)) (by positivity)).trans ?_
    rw [show 1 + 1 / N = (N+1)/N by rw [add_div, div_self hN.ne'],
        div_mul_div_comm, div_le_div_iff₀ (mul_pos h0 hN) h1]
    nlinarith [mul_nonneg hN.le (Nat.cast_nonneg k)]

-- Small bases are counted with the full component cutoff Y^2. Large bases
-- admit the square tail from the parent, independently of their exponents.
theorem omitted_product {T : Finset ℕ} {e : ℕ → ℕ} {Y : ℕ} (hY : 3 ≤ Y)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ 2 ≤ e p ∧ Y^2 ≤ p^(e p)) :
    ∏ p ∈ T, (1 + 1 / (p : ℚ) ^ (e p)) ≤
      1 + 3 / (2 * (Y : ℚ) - 3) := by
  classical
  let L := T.filter (fun p => p < Y)
  let H := T.filter (fun p => ¬ p < Y)
  have hy : (3 : ℚ) ≤ Y := by exact_mod_cast hY
  have hy0 : (0 : ℚ) < Y := by linarith
  have hsq : (0 : ℚ) < (Y : ℚ)^2 := sq_pos_of_pos hy0
  have hcard : L.card ≤ Y := by
    have hsub : L ⊆ Finset.range Y := fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card hsub
  have low : ∏ p ∈ L, (1 + 1 / (p : ℚ)^(e p)) ≤ (Y : ℚ) / (Y-1) := by
    calc ∏ p ∈ L, (1 + 1 / (p : ℚ)^(e p))
        ≤ ∏ _p ∈ L, (1 + 1 / (Y : ℚ)^2) := by
          apply Finset.prod_le_prod (fun p _ => by positivity)
          intro p hp
          have h := (hT p (Finset.mem_filter.mp hp).1).2.2.2
          have h' : (Y : ℚ)^2 ≤ (p : ℚ)^(e p) := by exact_mod_cast h
          linarith [one_div_le_one_div_of_le hsq h']
      _ ≤ (1 + 1 / (Y : ℚ)^2)^Y := by
          rw [Finset.prod_const]
          exact pow_le_pow_right₀ (by linarith [one_div_pos.mpr hsq]) hcard
      _ ≤ (Y : ℚ)^2 / ((Y : ℚ)^2-Y) := small_factor_product hsq Y (by nlinarith)
      _ = _ := by
          have h1 : (Y : ℚ)-1 ≠ 0 := by linarith
          have h2 : (Y : ℚ)^2-Y ≠ 0 := by nlinarith
          field_simp
  have high : ∏ p ∈ H, (1 + 1 / (p : ℚ)^(e p)) ≤ 1 + (2*(Y : ℚ)-3)⁻¹ := by
    refine le_trans (Finset.prod_le_prod (g := fun p : ℕ => 1+((p : ℚ)^2)⁻¹)
      (fun p _ => by positivity) (fun p hp => ?_)) ?_
    · obtain ⟨h, h2, he, _⟩ := hT p (Finset.mem_filter.mp hp).1
      have hp0 : (0 : ℚ) < p := by exact_mod_cast h.pos
      have hpow := pow_le_pow_right₀ (by exact_mod_cast h.one_lt.le : (1:ℚ) ≤ p) he
      have hh := one_div_le_one_div_of_le (sq_pos_of_pos hp0) hpow
      simpa only [one_div] using add_le_add_right hh 1
    · apply OMA.R_Erdos1052_erdos_1052_R2.odd_square_tail H Y hY
      intro p hp
      obtain ⟨ht, hg⟩ := Finset.mem_filter.mp hp
      exact ⟨by omega, (hT p ht).1.odd_of_ne_two (hT p ht).2.1⟩
  rw [← Finset.prod_filter_mul_prod_filter_not T (fun p => p < Y)]
  refine (mul_le_mul low high (Finset.prod_nonneg fun p _ => by positivity)
    (div_nonneg hy0.le (by linarith))).trans ?_
  have h1 : (Y : ℚ)-1 ≠ 0 := by linarith
  have h2 : 2*(Y : ℚ)-3 ≠ 0 := by linarith
  apply le_of_eq
  let z : ℚ := 2*(Y : ℚ)-3
  change (Y : ℚ) / (Y-1) * (1+z⁻¹) = 1+3/z
  have hz : z ≠ 0 := h2
  rw [show 1+z⁻¹ = (z+1)/z by rw [add_div, div_self hz, one_div],
    show 1+3/z = (z+3)/z by rw [add_div, div_self hz],
    div_mul_div_comm, div_eq_div_iff (mul_ne_zero h1 hz) hz]
  dsimp [z]
  ring

-- A relative deficit of 1/(D+1) forces an omitted component no larger
-- than (2D+5)^2, even if there are arbitrarily many omitted components.
theorem next_power {T : Finset ℕ} {e : ℕ → ℕ} {D : ℕ}
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ 2 ≤ e p)
    (hgap : 1 + 1 / ((D : ℚ) + 1) ≤ ∏ p ∈ T, (1 + 1 / (p : ℚ) ^ (e p))) :
    ∃ p ∈ T, p^(e p) ≤ (2*D+5)^2 := by
  by_contra! h
  have hh := omitted_product (Y := 2*D+5) (e := e) (T := T) (by omega) (fun p hp =>
    ⟨(hT p hp).1, (hT p hp).2.1, (hT p hp).2.2, (h p hp).le⟩)
  push_cast at hh
  have bad : 1 / ((D : ℚ)+1) ≤ 3 / (2*(2*D+5)-3) := by linarith
  have hd : (0:ℚ) ≤ D := Nat.cast_nonneg _
  rw [div_le_div_iff₀ (by linarith) (by linarith)] at bad
  linarith

-- At each stage the next component may depend on the entire fixed prefix
-- product. Only finitely many such products occur at each bounded depth.
theorem bounded_extensions (F : ℕ → ℕ) (k : ℕ) :
    ∀ C : ℕ, ∃ B : ℕ, ∀ (R : Finset ℕ) (f : ℕ → ℕ) (U : Finset ℕ),
      U ⊆ R → (∏ p ∈ U, f p) ≤ C → (R \ U).card ≤ k →
      (∀ i ∈ U, ∀ j ∈ R \ U, f i ≤ f j) →
      (∀ V : Finset ℕ, V ⊆ R → (∀ i ∈ V, ∀ j ∈ R \ V, f i ≤ f j) →
        (R \ V).Nonempty → ∃ j ∈ R \ V, f j ≤ F (∏ p ∈ V, f p)) →
      ∏ p ∈ R, f p ≤ B := by
  classical
  induction k with
  | zero =>
    intro C
    refine ⟨C, ?_⟩
    intro R f U hU hc hk _ _
    have he := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
    have hRU := Finset.sdiff_eq_empty_iff_subset.mp he
    simpa [Finset.Subset.antisymm hU hRU] using hc
  | succ k ih =>
    intro C
    let M := (Finset.range (C+1)).sup F
    obtain ⟨B, hB⟩ := ih (M*C)
    refine ⟨max C B, ?_⟩
    intro R f U hU hc hk hprefix hnext
    by_cases hn : (R \ U).Nonempty
    · obtain ⟨j, hj, hjF⟩ := hnext U hU hprefix hn
      obtain ⟨p, hp, hmin⟩ := (R \ U).exists_min_image f hn
      have hM : F (∏ r ∈ U, f r) ≤ M := Finset.le_sup (Finset.mem_range.mpr (by omega))
      have hpM := (hmin j hj).trans (hjF.trans hM)
      have hpRU := Finset.mem_sdiff.mp hp
      have he : R \ insert p U = (R \ U).erase p := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        tauto
      apply (hB R f (insert p U) (Finset.insert_subset hpRU.1 hU) ?_ ?_ ?_ hnext).trans
        (le_max_right _ _)
      · rw [Finset.prod_insert hpRU.2]
        exact Nat.mul_le_mul hpM hc
      · rw [he, Finset.card_erase_of_mem hp]
        omega
      · intro i hi j hj'
        have hjRU := Finset.mem_of_mem_erase (he ▸ hj')
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hmin j hjRU
        · exact hprefix i hi j hjRU
    · have hRU := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hn)
      exact (show ∏ p ∈ R, f p ≤ C by simpa [Finset.Subset.antisymm hU hRU] using hc).trans
        (le_max_left _ _)

theorem balance_weight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p) = 2 := by
  obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hs
  have hN : (∏ p ∈ n.primeFactors, (p : ℚ)^n.factorization p) = n := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hpos.ne'
  have hSigma : (∏ p ∈ n.primeFactors, (1 + (p : ℚ)^n.factorization p)) = 2*n := by
    exact_mod_cast hs
  calc ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ)^n.factorization p)
      = ∏ p ∈ n.primeFactors, ((1 + (p : ℚ)^n.factorization p) / (p : ℚ)^n.factorization p) := by
          apply Finset.prod_congr rfl
          intro p hp
          have hq : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
          rw [add_div, div_self (pow_pos hq _).ne', add_comm]
    _ = 2 := by
          rw [Finset.prod_div_distrib, hSigma, hN]
          have : (0 : ℚ) < n := by exact_mod_cast hpos
          field_simp

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2.H1 := by
  classical
  rintro ⟨K, hK⟩ hgap
  choose D hD using hgap
  let F (c : ℕ) := (2 * D c + 5)^2
  obtain ⟨B, hB⟩ := bounded_extensions F K 1
  refine ⟨B, ?_⟩
  intro n hn hs
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let f (p : ℕ) := p ^ n.factorization p
  let w (p : ℕ) := 1 + 1 / (p : ℚ)^n.factorization p
  have hR (p : ℕ) (hp : p ∈ R) : p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p := by
    obtain ⟨hh, h2, he⟩ := Finset.mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hh
    have := hpp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hh)
    exact ⟨hpp, h2, by omega⟩
  apply hB R f ∅ (Finset.empty_subset _) (by simp) (by simpa [R] using hK n hn hs) (by simp)
  intro U hU hpre hne
  let T := R \ U
  have hsub : T ⊆ n.primeFactors := (Finset.sdiff_subset).trans (Finset.filter_subset _ _)
  have split : (∏ p ∈ n.primeFactors \ T, w p) * (∏ p ∈ T, w p) = 2 := by
    rw [Finset.prod_sdiff hsub]
    exact balance_weight hn
  have pos : 0 < ∏ p ∈ n.primeFactors \ T, w p := Finset.prod_pos fun p _ => by dsimp [w]; positivity
  obtain ⟨t, ht⟩ := hne
  have tail : 1 < ∏ p ∈ T, w p := by
    have htp := (hR t (Finset.mem_sdiff.mp ht).1).1
    have hq : (0 : ℚ) < t := by exact_mod_cast htp.pos
    have h1 : 1 < w t := by dsimp [w]; linarith [one_div_pos.mpr (pow_pos hq (n.factorization t))]
    have hrest : 1 ≤ ∏ p ∈ T.erase t, w p := Finset.one_le_prod fun p _ => by
      dsimp [w]
      have : (0 : ℚ) ≤ 1 / (p : ℚ)^n.factorization p := by positivity
      linarith
    rw [← Finset.mul_prod_erase T w ht]
    exact h1.trans_le (le_mul_of_one_le_right (by linarith) hrest)
  have below : (∏ p ∈ n.primeFactors \ T, w p) < 2 := by
    rw [← split]
    exact lt_mul_of_one_lt_right pos tail
  have gap := hD (∏ p ∈ U, f p) n hn hs U hU rfl hpre below
  have htail : 1 + 1 / ((D (∏ p ∈ U, f p) : ℚ) + 1) ≤ ∏ p ∈ T, w p :=
    (le_of_mul_le_mul_left (gap.trans_eq split.symm) pos)
  exact next_power (fun p hp => hR p (Finset.mem_sdiff.mp hp).1) htail

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3
