import OMAReductions.R_Erdos418_erdos_418_variants_density_R1

/-!
# Proof of `OMA.R_Erdos418_erdos_418_variants_density_R1.H1`

Proves the quadratic preimage bound `n - n.totient = k ≥ 2 → n ≤ k * k` by
counting multiples of `p = n.minFac` below `n` (yielding `n / p ≤ n - n.totient`),
then lifts the pure-`ℕ` lower bound `N ≤ c * count(N)` to
`0 < { (n - n.totient : ℕ) | n }ᶜ.lowerDensity`.
-/

private lemma cototient_preimage_le_sq {n k : ℕ} (hk : 2 ≤ k) (heq : n - n.totient = k) :
    n ≤ k * k := by
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n ≤ 1 := by omega
    interval_cases n <;> simp at heq <;> omega
  have hnot_prime : ¬ n.Prime := by
    intro hp
    rw [Nat.totient_prime hp] at heq
    have := hp.two_le
    omega
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ n := Nat.minFac_dvd n
  have hpsq : p * p ≤ n := by
    have := Nat.minFac_sq_le_self (by omega : 0 < n) hnot_prime
    simpa [sq, p] using this
  let m := n / p
  have hpm : p * m = n := Nat.mul_div_cancel' hpdvd
  have hp_le_m : p ≤ m := by
    have : p * p ≤ p * m := hpm.symm ▸ hpsq
    exact Nat.le_of_mul_le_mul_left this hp.pos
  have hmult_sub : (Finset.range m).image (fun j => p * j) ⊆ Finset.range n := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hj ⊢
    calc
      p * j < p * m := Nat.mul_lt_mul_of_pos_left hj hp.pos
      _ = n := hpm
  have hdisj : Disjoint ((Finset.range n).filter n.Coprime)
      ((Finset.range m).image (fun j => p * j)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hcop : n.Coprime x := (Finset.mem_filter.mp hx1).2
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx2
    have hpgcd : p ∣ Nat.gcd n (p * j) := Nat.dvd_gcd hpdvd (dvd_mul_right p j)
    rw [hcop.gcd_eq_one] at hpgcd
    exact hp.not_dvd_one hpgcd
  have hcard_union : ((Finset.range n).filter n.Coprime).card +
      ((Finset.range m).image (fun j => p * j)).card ≤ (Finset.range n).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) hmult_sub)
  have hcard_mult : ((Finset.range m).image (fun j => p * j)).card = m := by
    rw [Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_left hp.pos hab),
      Finset.card_range]
  have htot_def : n.totient = ((Finset.range n).filter n.Coprime).card := by
    rw [Nat.totient_eq_card_coprime]
  rw [← htot_def, hcard_mult, Finset.card_range] at hcard_union
  have hm_le_k : m ≤ k := by omega
  calc
    n = p * m := hpm.symm
    _ ≤ m * m := Nat.mul_le_mul_right m hp_le_m
    _ ≤ k * k := Nat.mul_le_mul hm_le_k hm_le_k

theorem OMA.solution : OMA.R_Erdos418_erdos_418_variants_density_R1.H1 := by
  rintro ⟨c, N₀, hc1, hN₀⟩
  let S : Set ℕ := { (n - n.totient : ℕ) | n }ᶜ
  change 0 < S.lowerDensity
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun N : ℕ => S.partialDensity Set.univ N) :=
    ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun N : ℕ =>
      Set.partialDensity_le_one S Set.univ N)⟩
  have hle : (1 : ℝ) / (c : ℝ) ≤ S.lowerDensity := by
    unfold Set.lowerDensity
    refine Filter.le_liminf_of_le hbdd.isCoboundedUnder_ge ?_
    rw [Filter.eventually_atTop]
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hNN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
    have hIio : (Set.Iio N).ncard = N := by
      rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
    rw [hIio]
    set F : Finset ℕ := (Finset.Ico 2 N).filter (fun k => ∀ n ≤ k * k, n - n.totient ≠ k)
    have hsub : (F : Set ℕ) ⊆ S ∩ Set.Iio N := by
      intro k hk
      obtain ⟨hk_ico, hno⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hk)
      rw [Finset.mem_Ico] at hk_ico
      refine ⟨?_, hk_ico.2⟩
      rintro ⟨n, hn⟩
      exact hno n (cototient_preimage_le_sq hk_ico.1 hn) hn
    have hcard_le : F.card ≤ (S ∩ Set.Iio N).ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub ((Set.finite_Iio N).subset Set.inter_subset_right)
    have hnat : N ≤ c * (S ∩ Set.Iio N).ncard :=
      (hN₀ N hNN₀).trans (Nat.mul_le_mul_left c hcard_le)
    have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [div_le_div_iff₀ hcpos hNpos, one_mul, mul_comm]
    exact_mod_cast hnat
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  exact lt_of_lt_of_le (div_pos one_pos hcpos) hle
