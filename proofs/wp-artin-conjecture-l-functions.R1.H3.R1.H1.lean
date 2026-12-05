import OMAReductions.R_wp_artin_conjecture_l_functions_R1_H3_R1

/-!
# Proof of `wp-artin-conjecture-l-functions.R1.H3.R1.H1`

Proves that every finite Galois extension `M / K` carrying an irreducible `d`-dimensional (`d ≥ 3`)
complex representation `ρ : Representation ℂ (M ≃ₐ[K] M) (Fin d → ℂ)` has a non-abelian Galois
group with `6 ≤ Nat.card (M ≃ₐ[K] M)` and `d + 1 ≤ Nat.card (M ≃ₐ[K] M)`.
-/

private lemma abelian_of_orderOf_eq_card {G : Type*} [Group G] [Finite G] (x : G)
    (hx : orderOf x = Nat.card G) : ∀ g h : G, g * h = h * g := by
  let f : Fin (orderOf x) → G := fun k => x ^ k.1
  have hinj : Function.Injective f := by
    intro a b hab
    have hpow : x ^ a.1 = x ^ b.1 := hab
    rcases le_total a.1 b.1 with hle | hle
    · by_cases hlt : a.1 < b.1
      · exfalso
        have hdiff : x ^ (b.1 - a.1) = 1 := by
          apply mul_right_cancel (b := x ^ a.1)
          rw [← pow_add, Nat.sub_add_cancel hle, one_mul, hpow]
        have hord := orderOf_le_of_pow_eq_one (by omega) hdiff
        have hb : b.1 < orderOf x := b.2
        omega
      · exact Fin.ext (by omega)
    · by_cases hlt : b.1 < a.1
      · exfalso
        have hdiff : x ^ (a.1 - b.1) = 1 := by
          apply mul_right_cancel (b := x ^ b.1)
          rw [← pow_add, Nat.sub_add_cancel hle, one_mul, hpow]
        have hord := orderOf_le_of_pow_eq_one (by omega) hdiff
        have ha : a.1 < orderOf x := a.2
        omega
      · exact Fin.ext (by omega)
  have hbij : Function.Bijective f :=
    (@Fintype.bijective_iff_injective_and_card (Fin (orderOf x)) G inferInstance
      (Fintype.ofFinite G) f).mpr
      ⟨hinj, by rw [Fintype.card_fin, ← @Nat.card_eq_fintype_card G (Fintype.ofFinite G)]; exact hx⟩
  intro g h
  obtain ⟨i, rfl⟩ := hbij.2 g
  obtain ⟨j, rfl⟩ := hbij.2 h
  dsimp only [f]
  rw [← pow_add, ← pow_add, Nat.add_comm]

private lemma exists_ne_one_of_one_lt_card {G : Type*} [Group G] [Finite G]
    (hgt : 1 < Nat.card G) : ∃ x : G, x ≠ 1 := by
  by_contra hno
  have h1 : Nat.card G = 1 := Nat.card_eq_one_iff_exists.mpr
    ⟨1, fun x => by by_contra hx; exact hno ⟨x, hx⟩⟩
  omega

private lemma abelian_of_card_le_five {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G ≤ 5) : ∀ g h : G, g * h = h * g := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Nat.card G = n := ⟨Nat.card G, rfl⟩
  have h1 : 1 ≤ n := by omega
  have h5 : n ≤ 5 := by omega
  interval_cases n
  · exact abelian_of_orderOf_eq_card (1 : G) (by rw [orderOf_one, hn])
  · obtain ⟨x, hx⟩ := exists_ne_one_of_one_lt_card (G := G) (by omega)
    have hdvd : orderOf x ∣ 2 := hn ▸ orderOf_dvd_natCard x
    rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hdvd with h | h
    · exact (hx (orderOf_eq_one_iff.mp h)).elim
    · exact abelian_of_orderOf_eq_card x (by rw [hn]; exact h)
  · obtain ⟨x, hx⟩ := exists_ne_one_of_one_lt_card (G := G) (by omega)
    have hdvd : orderOf x ∣ 3 := hn ▸ orderOf_dvd_natCard x
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h | h
    · exact (hx (orderOf_eq_one_iff.mp h)).elim
    · exact abelian_of_orderOf_eq_card x (by rw [hn]; exact h)
  · by_cases hex : ∃ x : G, orderOf x = 4
    · obtain ⟨x, hx⟩ := hex
      exact abelian_of_orderOf_eq_card x (by rw [hn]; exact hx)
    · have hsq : ∀ x : G, x * x = 1 := by
        intro x
        have hdvd : orderOf x ∣ 4 := hn ▸ orderOf_dvd_natCard x
        have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd
        have hpos' : 0 < orderOf x := Nat.pos_of_dvd_of_pos hdvd (by decide)
        have hne4 : orderOf x ≠ 4 := fun h => hex ⟨x, h⟩
        obtain ⟨m, hm⟩ : ∃ m : ℕ, orderOf x = m := ⟨orderOf x, rfl⟩
        have hm1 : 1 ≤ m := by omega
        have hm3 : m ≤ 3 := by omega
        interval_cases m
        · have hx1 : x = 1 := orderOf_eq_one_iff.mp hm
          rw [hx1, mul_one]
        · have hp := pow_orderOf_eq_one x
          rw [hm, sq] at hp
          exact hp
        · rw [hm] at hdvd
          exact absurd hdvd (by decide)
      have hinv : ∀ x : G, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_right (hsq x)
      intro g h
      rw [← hinv (g * h), mul_inv_rev, hinv g, hinv h]
  · obtain ⟨x, hx⟩ := exists_ne_one_of_one_lt_card (G := G) (by omega)
    have hdvd : orderOf x ∣ 5 := hn ▸ orderOf_dvd_natCard x
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd with h | h
    · exact (hx (orderOf_eq_one_iff.mp h)).elim
    · exact abelian_of_orderOf_eq_card x (by rw [hn]; exact h)

private lemma schur_nonabelian {G : Type*} [Group G] {d : ℕ} [Nontrivial (Fin d → ℂ)]
    (hd : 2 ≤ d) (ρ : Representation ℂ G (Fin d → ℂ))
    (hirr : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ g h : G, g * h ≠ h * g := by
  by_contra hcomm
  have hab : ∀ g h : G, g * h = h * g := fun g h => by
    by_contra hne
    exact hcomm ⟨g, h, hne⟩
  have hscal : ∀ g : G, ∃ c : ℂ, ∀ v : Fin d → ℂ, ρ g v = c • v := by
    intro g
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (ρ g)
    let W : Submodule ℂ (Fin d → ℂ) := Module.End.eigenspace (ρ g) c
    have hW_ne : W ≠ ⊥ := Module.End.hasEigenvalue_iff.mp hc
    have hW_stab : ∀ h : G, ∀ v ∈ W, ρ h v ∈ W := by
      intro h v hv
      dsimp only [W] at hv ⊢
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      calc (ρ g) ((ρ h) v) = (ρ g * ρ h) v := rfl
        _ = (ρ (g * h)) v := by rw [map_mul]
        _ = (ρ (h * g)) v := by rw [hab g h]
        _ = (ρ h * ρ g) v := by rw [map_mul]
        _ = (ρ h) ((ρ g) v) := rfl
        _ = (ρ h) (c • v) := by rw [hv]
        _ = c • (ρ h) v := map_smul (ρ h) c v
    have hW_top : W = ⊤ := by
      rcases hirr W hW_stab with hbot | htop
      · exact (hW_ne hbot).elim
      · exact htop
    refine ⟨c, fun v => Module.End.mem_eigenspace_iff.mp ?_⟩
    change v ∈ W
    rw [hW_top]
    exact Submodule.mem_top
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi10 : i1 ≠ i0 := fun h => by
    have hv := congrArg Fin.val h
    dsimp only [i0, i1] at hv
    omega
  let e₀ : Fin d → ℂ := Pi.single i0 (1 : ℂ)
  let e₁ : Fin d → ℂ := Pi.single i1 (1 : ℂ)
  let L₀ : Submodule ℂ (Fin d → ℂ) := Submodule.span ℂ {e₀}
  have hL_stab : ∀ g : G, ∀ v ∈ L₀, ρ g v ∈ L₀ := by
    intro g v hv
    obtain ⟨c, hc⟩ := hscal g
    rw [hc v]
    exact L₀.smul_mem c hv
  have hL_ne_bot : L₀ ≠ ⊥ := by
    intro hbot
    have hmem : e₀ ∈ L₀ := Submodule.subset_span (Set.mem_singleton e₀)
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congrFun hmem i0
    simp only [e₀, Pi.single_eq_same, Pi.zero_apply] at h0
    exact one_ne_zero h0
  have hL_ne_top : L₀ ≠ ⊤ := by
    intro htop
    have hmem : e₁ ∈ L₀ := by
      rw [htop]
      exact Submodule.mem_top
    dsimp only [L₀] at hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨a, ha⟩ := hmem
    have h1 := congrFun ha i1
    simp only [e₀, e₁, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne hi10, mul_zero] at h1
    exact zero_ne_one h1
  rcases hirr L₀ hL_stab with hbot | htop
  · exact hL_ne_bot hbot
  · exact hL_ne_top htop

private lemma reynolds_dim_bound {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (hd : 2 ≤ d) (ρ : Representation ℂ G (Fin d → ℂ))
    (hirr : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤) :
    d + 1 ≤ Fintype.card G := by
  classical
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi10 : i1 ≠ i0 := fun h => by
    have hv := congrArg Fin.val h
    dsimp only [i0, i1] at hv
    omega
  let v0 : Fin d → ℂ := Pi.single i0 (1 : ℂ)
  let v1 : Fin d → ℂ := Pi.single i1 (1 : ℂ)
  have hv0_ne : v0 ≠ 0 := by
    intro h0
    have hval := congrFun h0 i0
    simp only [v0, Pi.single_eq_same, Pi.zero_apply] at hval
    exact one_ne_zero hval
  let O : Submodule ℂ (Fin d → ℂ) :=
    Submodule.span ℂ ((Finset.univ.image (fun g : G => ρ g v0) : Finset (Fin d → ℂ)) : Set (Fin d → ℂ))
  have hO_stab : ∀ h : G, ∀ v ∈ O, ρ h v ∈ O := by
    intro h
    change O ≤ O.comap (ρ h)
    dsimp only [O]
    rw [Submodule.span_le]
    intro v hv
    rw [Finset.mem_coe, Finset.mem_image] at hv
    obtain ⟨g, _, rfl⟩ := hv
    change ρ h (ρ g v0) ∈ O
    have hhg : ρ h (ρ g v0) = ρ (h * g) v0 := by
      change (ρ h * ρ g) v0 = ρ (h * g) v0
      rw [← map_mul]
    rw [hhg]
    exact Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨h * g, Finset.mem_univ _, rfl⟩))
  have hO_ne_bot : O ≠ ⊥ := by
    intro hbot
    have hmem : v0 ∈ O := by
      have h1 : ρ 1 v0 = v0 := by rw [map_one]; rfl
      rw [← h1]
      exact Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩))
    rw [hbot, Submodule.mem_bot] at hmem
    exact hv0_ne hmem
  have hO_top : O = ⊤ := by
    rcases hirr O hO_stab with hbot | htop
    · exact (hO_ne_bot hbot).elim
    · exact htop
  let u : Fin d → ℂ := ∑ g : G, ρ g v0
  have hu_inv : ∀ h : G, ρ h u = u := by
    intro h
    dsimp only [u]
    rw [map_sum]
    have hmul : ∀ g : G, ρ h (ρ g v0) = ρ (h * g) v0 := fun g => by
      change (ρ h * ρ g) v0 = ρ (h * g) v0
      rw [← map_mul]
    simp_rw [hmul]
    exact Equiv.sum_comp (Equiv.mulLeft h) (fun g : G => ρ g v0)
  let U : Submodule ℂ (Fin d → ℂ) := Submodule.span ℂ {u}
  have hU_stab : ∀ h : G, ∀ v ∈ U, ρ h v ∈ U := by
    intro h v hv
    dsimp only [U] at hv ⊢
    rw [Submodule.mem_span_singleton] at hv ⊢
    obtain ⟨c, rfl⟩ := hv
    refine ⟨c, ?_⟩
    rw [map_smul, hu_inv h]
  have hU_ne_top : U ≠ ⊤ := by
    intro htop
    have hm0 : v0 ∈ U := by rw [htop]; exact Submodule.mem_top
    have hm1 : v1 ∈ U := by rw [htop]; exact Submodule.mem_top
    dsimp only [U] at hm0 hm1
    rw [Submodule.mem_span_singleton] at hm0 hm1
    obtain ⟨a, ha⟩ := hm0
    obtain ⟨b, hb⟩ := hm1
    have ha0 := congrFun ha i0
    have ha1 := congrFun ha i1
    have hb1 := congrFun hb i1
    simp only [v0, v1, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne hi10] at ha0 ha1 hb1
    have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at ha0
      exact zero_ne_one ha0
    have hu1 : u i1 = 0 := (mul_eq_zero.mp ha1).resolve_left ha_ne
    rw [hu1, mul_zero] at hb1
    exact zero_ne_one hb1
  have hu0 : u = 0 := by
    rcases hirr U hU_stab with hbot | htop
    · have hmem : u ∈ U := Submodule.subset_span (Set.mem_singleton u)
      rw [hbot, Submodule.mem_bot] at hmem
      exact hmem
    · exact (hU_ne_top htop).elim
  let S : Finset (Fin d → ℂ) := (Finset.univ.erase (1 : G)).image (fun g : G => ρ g v0)
  let W : Submodule ℂ (Fin d → ℂ) := Submodule.span ℂ (S : Set (Fin d → ℂ))
  have hv0_mem : v0 ∈ W := by
    have hsplit : ρ 1 v0 + ∑ g ∈ Finset.univ.erase (1 : G), ρ g v0 = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun g : G => ρ g v0) (Finset.mem_univ (1 : G))]
      exact hu0
    have h1 : ρ 1 v0 = v0 := by rw [map_one]; rfl
    rw [h1] at hsplit
    have hv0_eq : v0 = -(∑ g ∈ Finset.univ.erase (1 : G), ρ g v0) := eq_neg_of_add_eq_zero_left hsplit
    rw [hv0_eq]
    refine Submodule.neg_mem W (Submodule.sum_mem W (fun g hg => ?_))
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨g, hg, rfl⟩))
  have hW_top : W = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← hO_top]
    dsimp only [O]
    rw [Submodule.span_le]
    intro v hv
    rw [Finset.mem_coe, Finset.mem_image] at hv
    obtain ⟨g, _, rfl⟩ := hv
    by_cases hg : g = 1
    · subst hg
      have h1 : ρ 1 v0 = v0 := by rw [map_one]; rfl
      rw [h1]
      exact hv0_mem
    · exact Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨g, Finset.mem_erase.mpr ⟨hg, Finset.mem_univ g⟩, rfl⟩))
  have hfin : Module.finrank ℂ W ≤ S.card := finrank_span_finset_le_card (R := ℂ) S
  rw [hW_top, finrank_top, Module.finrank_fin_fun] at hfin
  have hcardS : S.card ≤ (Finset.univ.erase (1 : G)).card := Finset.card_image_le
  have herase : (Finset.univ.erase (1 : G)).card = Fintype.card G - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (1 : G)), Finset.card_univ]
  have hpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
  omega

theorem OMA.solution : OMA.R_wp_artin_conjecture_l_functions_R1_H3_R1.H1 := by
  intro K M _ _ _ _ _ _ _ d hd ρ hirr
  have hnonab : ∃ g h : M ≃ₐ[K] M, g * h ≠ h * g :=
    @schur_nonabelian (M ≃ₐ[K] M) _ d hirr.1 (by omega) ρ hirr.2
  have hfin : Finite (M ≃ₐ[K] M) := Nat.finite_of_card_ne_zero (by
    rw [IsGalois.card_aut_eq_finrank K M]
    exact (Module.finrank_pos (R := K) (M := M)).ne')
  have hcard6 : 6 ≤ Nat.card (M ≃ₐ[K] M) := by
    by_contra hlt
    have hle : Nat.card (M ≃ₐ[K] M) ≤ 5 := by omega
    obtain ⟨g, h, hne⟩ := hnonab
    exact hne (@abelian_of_card_le_five (M ≃ₐ[K] M) _ hfin hle g h)
  have hcardd : d + 1 ≤ Nat.card (M ≃ₐ[K] M) := by
    rw [@Nat.card_eq_fintype_card (M ≃ₐ[K] M) (Fintype.ofFinite (M ≃ₐ[K] M))]
    exact @reynolds_dim_bound (M ≃ₐ[K] M) _ (Fintype.ofFinite (M ≃ₐ[K] M)) d (by omega) ρ hirr.2
  exact ⟨hnonab, hcard6, hcardd⟩
