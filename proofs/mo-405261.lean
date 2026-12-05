import OMAStatements.S_mo_405261

-- Credit: @Oceanswave
/-! Direct proof of `mo-405261`: for every `n ≥ 2`, pairing `k` with `n - k` on coprime residues
in `[1, n]` shows `2 * ∑ k = n * φ(n)`, so the average equals `1 / 2 = ∫_0^1 x dx` eventually. -/

theorem OMA.solution : type_of% @OMA.S_mo_405261.main := by
  have hint : (∫ x in (0 : ℝ)..1, (fun x : ℝ => x) x) = 1 / 2 := by
    rw [integral_id]
    norm_num
  rw [hint]
  refine (tendsto_const_nhds (x := (1 / 2 : ℝ))).congr' (Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩)
  set S : Finset ℕ := (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n)
  have hmem : ∀ k ∈ S, 1 ≤ k ∧ k < n ∧ k.Coprime n := fun k hk => by
    dsimp only [S] at hk
    obtain ⟨hIcc, hcop⟩ := Finset.mem_filter.mp hk
    obtain ⟨h1, hle⟩ := Finset.mem_Icc.mp hIcc
    have hne : k ≠ n := by rintro rfl; rw [Nat.Coprime, Nat.gcd_self] at hcop; omega
    exact ⟨h1, by omega, hcop⟩
  have hcard : S.card = n.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext k
    simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    refine ⟨fun ⟨⟨_, hle⟩, hc⟩ => ⟨?_, hc.symm⟩, fun ⟨hlt, hc⟩ => ⟨⟨?_, by omega⟩, hc.symm⟩⟩
    · have : k ≠ n := by rintro rfl; rw [Nat.Coprime, Nat.gcd_self] at hc; omega
      omega
    · have : k ≠ 0 := by rintro rfl; rw [Nat.Coprime, Nat.gcd_zero_right] at hc; omega
      omega
  have hsub : ∀ k ∈ S, n - k ∈ S := fun k hk => by
    obtain ⟨h1, hlt, hcop⟩ := hmem k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      (Nat.coprime_self_sub_left hlt.le).mpr hcop⟩
  have hbij : ∑ k ∈ S, k = ∑ k ∈ S, (n - k) :=
    Finset.sum_nbij' (fun k => n - k) (fun k => n - k) hsub hsub
      (fun k hk => by have := hmem k hk; omega) (fun k hk => by have := hmem k hk; omega)
      (fun k hk => by have := hmem k hk; omega)
  have h2sum : 2 * ∑ k ∈ S, k = n * n.totient := by
    calc 2 * ∑ k ∈ S, k = (∑ k ∈ S, k) + ∑ k ∈ S, (n - k) := by rw [two_mul, hbij]
      _ = ∑ k ∈ S, (k + (n - k)) := Finset.sum_add_distrib.symm
      _ = ∑ _k ∈ S, n := Finset.sum_congr rfl fun k hk => by have := hmem k hk; omega
      _ = n * n.totient := by rw [Finset.sum_const, smul_eq_mul, hcard, mul_comm]
  have h2sumR : 2 * ∑ k ∈ S, (k : ℝ) = (n : ℝ) * (n.totient : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast h2sum
  have hphi_ne : (n.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hsum_eq : ∑ k ∈ S, ((k : ℝ) / (n : ℝ)) = (n.totient : ℝ) / 2 := by
    have hpull : ∑ k ∈ S, ((k : ℝ) / (n : ℝ)) = (∑ k ∈ S, (k : ℝ)) / (n : ℝ) := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
    rw [hpull, div_eq_div_iff hn_ne (by norm_num : (2 : ℝ) ≠ 0)]
    linarith
  dsimp only
  rw [hsum_eq, div_mul_div_comm, one_mul, ← div_div, div_self hphi_ne]
