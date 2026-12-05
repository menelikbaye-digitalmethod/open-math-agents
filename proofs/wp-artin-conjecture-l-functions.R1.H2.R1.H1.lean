import OMAReductions.R_wp_artin_conjecture_l_functions_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `wp-artin-conjecture-l-functions.R1.H2.R1.H1`

We prove that every finite Galois extension `M / K` of number fields carrying an irreducible
2-dimensional complex representation `ρ : Representation ℂ (M ≃ₐ[K] M) (Fin 2 → ℂ)` has a
non-abelian Galois group of cardinality at least `6`:
1. **Schur's lemma over `ℂ`**: if `M ≃ₐ[K] M` were abelian, then for each `g`, `ρ g` has a
   complex eigenvalue `c` (`Module.End.exists_eigenvalue`), whose eigenspace is a nonzero
   `G`-invariant subspace and therefore equals `⊤` by irreducibility. Thus every `ρ g` acts as
   scalar multiplication, making the 1-dimensional subspace `ℂ ∙ Pi.single 0 1` invariant,
   contradicting irreducibility.
2. **Classification of groups of order `≤ 5`**: every finite group `G` with `Nat.card G ≤ 5` is
   abelian (orders `1, 2, 3, 5` contain an element of order `Nat.card G`; order `4` either has
   an element of order `4` or satisfies `x * x = 1` for all `x`). Since `Nat.card (M ≃ₐ[K] M) =
   Module.finrank K M > 0`, `M ≃ₐ[K] M` is finite, so non-abelianity forces `6 ≤ Nat.card (M ≃ₐ[K] M)`.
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

theorem OMA.solution : OMA.R_wp_artin_conjecture_l_functions_R1_H2_R1.H1 := by
  intro K M _ _ _ _ _ _ _ ρ hirr
  have hnonab : ∃ g h : M ≃ₐ[K] M, g * h ≠ h * g := by
    by_contra hcomm
    have hab : ∀ g h : M ≃ₐ[K] M, g * h = h * g := fun g h => by
      by_contra hne
      exact hcomm ⟨g, h, hne⟩
    have hscal : ∀ g : M ≃ₐ[K] M, ∃ c : ℂ, ∀ v : Fin 2 → ℂ, ρ g v = c • v := by
      intro g
      obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (ρ g)
      let W : Submodule ℂ (Fin 2 → ℂ) := Module.End.eigenspace (ρ g) c
      have hW_ne : W ≠ ⊥ := Module.End.hasEigenvalue_iff.mp hc
      have hW_stab : ∀ h : M ≃ₐ[K] M, ∀ v ∈ W, ρ h v ∈ W := by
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
        rcases hirr.2 W hW_stab with hbot | htop
        · exact (hW_ne hbot).elim
        · exact htop
      refine ⟨c, fun v => Module.End.mem_eigenspace_iff.mp ?_⟩
      change v ∈ W
      rw [hW_top]
      exact Submodule.mem_top
    let e₀ : Fin 2 → ℂ := Pi.single (0 : Fin 2) (1 : ℂ)
    let e₁ : Fin 2 → ℂ := Pi.single (1 : Fin 2) (1 : ℂ)
    let L₀ : Submodule ℂ (Fin 2 → ℂ) := Submodule.span ℂ {e₀}
    have hL_stab : ∀ g : M ≃ₐ[K] M, ∀ v ∈ L₀, ρ g v ∈ L₀ := by
      intro g v hv
      obtain ⟨c, hc⟩ := hscal g
      rw [hc v]
      exact L₀.smul_mem c hv
    have hL_ne_bot : L₀ ≠ ⊥ := by
      intro hbot
      have hmem : e₀ ∈ L₀ := Submodule.subset_span (Set.mem_singleton e₀)
      rw [hbot, Submodule.mem_bot] at hmem
      have h0 := congrFun hmem 0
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
      have h1 := congrFun ha 1
      simp only [e₀, e₁, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero] at h1
      exact zero_ne_one h1
    rcases hirr.2 L₀ hL_stab with hbot | htop
    · exact hL_ne_bot hbot
    · exact hL_ne_top htop
  refine ⟨hnonab, ?_⟩
  have hfin : Finite (M ≃ₐ[K] M) := Nat.finite_of_card_ne_zero (by
    rw [IsGalois.card_aut_eq_finrank K M]
    exact (Module.finrank_pos (R := K) (M := M)).ne')
  by_contra hlt
  have hle : Nat.card (M ≃ₐ[K] M) ≤ 5 := by omega
  obtain ⟨g, h, hne⟩ := hnonab
  exact hne (@abelian_of_card_le_five (M ≃ₐ[K] M) _ hfin hle g h)
