import OMAStatements.S_arxiv_2502_04051
-- Credit: @Oceanswave

/-! Exponentials of pairwise commuting locally nilpotent rational endomorphisms compose. -/

open OMA.S_arxiv_2502_04051 (LocallyNilpotent localExp)

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_04051.main := by
  intro V _ _ maps hpw hln
  have hpow0 : ∀ {f : Module.End ℚ V} {x : V} {N i : ℕ},
      (f ^ N) x = 0 → N ≤ i → (f ^ i) x = 0 := fun hN hi => by
    rw [← Nat.sub_add_cancel hi, pow_add, Module.End.mul_apply, hN, map_zero]
  have hexp_sum : ∀ {f : Module.End ℚ V} {x : V} {N : ℕ}, (f ^ N) x = 0 →
      localExp f x = ∑ j ∈ Finset.range N, (↑j.factorial : ℚ)⁻¹ • (f ^ j) x := fun hN =>
    finsum_eq_sum_of_support_subset _ fun j hj => Finset.mem_coe.2 (Finset.mem_range.2 (by
      by_contra h; push Not at h; exact hj (by dsimp only; rw [hpow0 hN h, smul_zero])))
  have hadd : ∀ {f g : Module.End ℚ V}, Commute f g → LocallyNilpotent f → LocallyNilpotent g →
      LocallyNilpotent (f + g) ∧ ∀ x, localExp (f + g) x = localExp f (localExp g x) :=
    fun {f g} hcomm hf hg => by
    have hpt : ∀ x : V, (∃ K : ℕ, ((f + g) ^ K) x = 0) ∧
        localExp (f + g) x = localExp f (localExp g x) := fun x => by
      obtain ⟨N, hN⟩ := hf x; obtain ⟨M, hM⟩ := hg x
      have hzero_ij : ∀ i j, N ≤ i ∨ M ≤ j → (f ^ i * g ^ j) x = 0 := fun i j hij => by
        rcases hij with hi | hj
        · rw [(hcomm.pow_pow i j).eq, Module.End.mul_apply, hpow0 hN hi, map_zero]
        · rw [Module.End.mul_apply, hpow0 hM hj, map_zero]
      have hNM : ((f + g) ^ (N + M)) x = 0 := by
        rw [hcomm.add_pow', LinearMap.sum_apply]; refine Finset.sum_eq_zero fun p hp => ?_
        have hsum : p.1 + p.2 = N + M := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        rw [LinearMap.smul_apply, hzero_ij p.1 p.2 (by omega), smul_zero]
      have hN_exp : (f ^ N) (localExp g x) = 0 := by
        rw [hexp_sum hM, map_sum]; refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_smul]; have h0 := hzero_ij N j (Or.inl le_rfl)
        rw [Module.End.mul_apply] at h0; rw [h0, smul_zero]
      let F : ℕ × ℕ → V := fun p =>
        (↑p.1.factorial : ℚ)⁻¹ • (↑p.2.factorial : ℚ)⁻¹ • (f ^ p.1 * g ^ p.2) x
      have hbinom : ∀ n : ℕ,
          (↑n.factorial : ℚ)⁻¹ • ((f + g) ^ n) x = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, F p := fun n => by
        rw [hcomm.add_pow', LinearMap.sum_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpn : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
        dsimp only [F]; rw [smul_smul]; congr 1
        have hfac : n.choose p.1 * p.1.factorial * p.2.factorial = n.factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (show p.1 ≤ n by omega)
          rwa [show n - p.1 = p.2 by omega] at this
        have hq : (n.choose p.1 : ℚ) * p.1.factorial * p.2.factorial = n.factorial := by
          exact_mod_cast hfac
        field_simp; linear_combination hq
      refine ⟨⟨N + M, hNM⟩, ?_⟩
      calc localExp (f + g) x
          = ∑ n ∈ Finset.range (N + M), (↑n.factorial : ℚ)⁻¹ • ((f + g) ^ n) x := hexp_sum hNM
        _ = ∑ n ∈ Finset.range (N + M), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, F p :=
            Finset.sum_congr rfl fun n _ => hbinom n
        _ = ∑ n ∈ Finset.range (N + M),
              ∑ p ∈ (Finset.range N ×ˢ Finset.range M).filter (fun p => p.1 + p.2 = n), F p :=
            Finset.sum_congr rfl fun n _ => (Finset.sum_subset
              (fun p hp => Finset.HasAntidiagonal.mem_antidiagonal.2 (Finset.mem_filter.1 hp).2)
              (fun p hp hp' => by
                have hnot : N ≤ p.1 ∨ M ≤ p.2 := by
                  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
                    Finset.HasAntidiagonal.mem_antidiagonal.1 hp, and_true] at hp'; omega
                simp only [F, hzero_ij p.1 p.2 hnot, smul_zero])).symm
        _ = ∑ p ∈ Finset.range N ×ˢ Finset.range M, F p :=
            Finset.sum_fiberwise_of_maps_to (fun p hp => by
              simp only [Finset.mem_product, Finset.mem_range] at hp ⊢; omega) F
        _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M, F (i, j) := Finset.sum_product ..
        _ = ∑ i ∈ Finset.range N, (↑i.factorial : ℚ)⁻¹ • (f ^ i) (localExp g x) :=
            Finset.sum_congr rfl fun i _ => by
              rw [hexp_sum hM, map_sum, Finset.smul_sum]
              exact Finset.sum_congr rfl fun j _ => by simp only [F, Module.End.mul_apply, map_smul]
        _ = localExp f (localExp g x) := (hexp_sum hN_exp).symm
    exact ⟨fun x => (hpt x).1, fun x => (hpt x).2⟩
  have hcomm_sum : ∀ (f : Module.End ℚ V) (fs : List (Module.End ℚ V)),
      (∀ g ∈ fs, Commute f g) → Commute f fs.sum := by
    intro f fs
    induction fs with
    | nil => intro _; exact Commute.zero_right f
    | cons g gs ih =>
      intro h
      rw [List.sum_cons]
      exact (h g (List.mem_cons.2 (Or.inl rfl))).add_right
        (ih fun k hk => h k (List.mem_cons.2 (Or.inr hk)))
  induction maps with
  | nil =>
    refine ⟨fun x => ⟨1, by simp⟩, fun x => ?_⟩
    rw [List.sum_nil, List.foldr_nil, hexp_sum (N := 1) (by simp)]; simp
  | cons f fs ih =>
    obtain ⟨hcf, hpw'⟩ := List.pairwise_cons.1 hpw
    obtain ⟨hln_fs, hexp_fs⟩ := ih hpw' fun g hg => hln g (List.mem_cons.2 (Or.inr hg))
    obtain ⟨hln_sum, hexp_sum'⟩ := hadd (hcomm_sum f fs hcf)
      (hln f (List.mem_cons.2 (Or.inl rfl))) hln_fs
    refine ⟨by rw [List.sum_cons]; exact hln_sum, fun x => ?_⟩
    rw [List.sum_cons, List.foldr_cons, hexp_sum', hexp_fs]
