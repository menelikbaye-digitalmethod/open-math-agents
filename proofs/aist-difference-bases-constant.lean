import OMAStatements.S_aist_difference_bases_constant

namespace OMA.P_aist_difference_bases_constant

open Filter Topology Set Finset
open scoped Pointwise BigOperators

open OMA.S_aist_difference_bases_constant

/-! ### Section 1: Basic properties of Δ and C -/

private lemma exists_basis (n : ℕ) :
    ∃ B : Finset ℤ, Finset.Icc (1 : ℤ) n ⊆ B - B := by
  refine ⟨Finset.Icc (0 : ℤ) n, ?_⟩
  intro d hd
  rw [Finset.mem_Icc] at hd
  rw [Finset.mem_sub]
  refine ⟨d, ?_, 0, ?_, by ring⟩
  · exact Finset.mem_Icc.mpr ⟨by omega, hd.2⟩
  · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩

private lemma delta_set_nonempty (n : ℕ) :
    {k : ℕ | ∃ B : Finset ℤ, B.card = k ∧ Finset.Icc (1 : ℤ) n ⊆ B - B}.Nonempty := by
  rcases exists_basis n with ⟨B, hB⟩
  exact ⟨B.card, B, rfl, hB⟩

private lemma delta_le_of_basis {n : ℕ} {B : Finset ℤ}
    (hB : Finset.Icc (1 : ℤ) n ⊆ B - B) : Δ n ≤ B.card :=
  Nat.sInf_le ⟨B, rfl, hB⟩

private lemma exists_opt_basis (n : ℕ) :
    ∃ B : Finset ℤ, B.card = Δ n ∧ Finset.Icc (1 : ℤ) n ⊆ B - B :=
  Nat.sInf_mem (delta_set_nonempty n)

private lemma delta_mono : Monotone Δ := by
  intro m n hmn
  rcases exists_opt_basis n with ⟨B, hcard, hcov⟩
  rw [← hcard]
  refine delta_le_of_basis (Finset.Subset.trans ?_ hcov)
  intro d hd
  rw [Finset.mem_Icc] at hd ⊢
  exact ⟨hd.1, le_trans hd.2 (by exact_mod_cast hmn)⟩

private lemma C_bddBelow :
    BddBelow (Set.range fun n : {n : ℕ // 1 ≤ n} => (Δ n.1 : ℝ) ^ 2 / (n.1 : ℝ)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  positivity

private lemma C_le (n : ℕ) (hn : 1 ≤ n) : C ≤ (Δ n : ℝ) ^ 2 / (n : ℝ) :=
  ciInf_le C_bddBelow ⟨n, hn⟩

private lemma C_nonneg : 0 ≤ C := by
  refine le_ciInf ?_
  intro n
  positivity

/-! ### Section 2: General Singer difference set from a degree-3 finite field extension -/

private lemma singer_from_field
    (F K : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [DecidableEq K] [Algebra F K]
    (q : ℕ) (hq : Fintype.card F = q) (hdim : Module.finrank F K = 3)
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g)
    (φ : K →ₗ[F] F) (hφ : φ ≠ 0) :
    let M := q ^ 2 + q + 1
    let S : Finset ℕ := (Finset.range M).filter (fun i => φ ((g ^ i : Kˣ) : K) = 0)
    S.card = q + 1 ∧
    ∀ d : ℕ, 0 < d → d < M → ∃ i ∈ S, ∃ j ∈ S, (i : ℤ) - (j : ℤ) ≡ (d : ℤ) [ZMOD (M : ℤ)] := by
  intro M S
  classical
  have hq2 : 2 ≤ q := by
    rw [← hq]
    exact Fintype.one_lt_card
  have hMpos : 0 < M := by positivity
  have hcardK : Fintype.card K = q ^ 3 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := K), hq, hdim]
  have hcardKu : Fintype.card Kˣ = q ^ 3 - 1 := by
    rw [Fintype.card_units, hcardK]
  have hcardFu : Fintype.card Fˣ = q - 1 := by
    rw [Fintype.card_units, hq]
  have hq3_ge1 : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q (by omega)
  have hprod : (q - 1) * M = q ^ 3 - 1 := by
    have h1 : (q - 1) * M + 1 = q ^ 3 := by
      have h1z : (((q - 1) * M + 1 : ℕ) : ℤ) = ((q ^ 3 : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (show 1 ≤ q by omega), M]
        ring
      exact_mod_cast h1z
    omega
  have hordg : orderOf g = (q - 1) * M := by
    have htop : Subgroup.zpowers g = ⊤ := by
      ext x; simp [hg x]
    have h1 : Nat.card (Subgroup.zpowers g) = Fintype.card Kˣ := by
      rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
    rw [Nat.card_zpowers] at h1
    rw [h1, hcardKu, hprod]
  let fEmbed : Fˣ →* Kˣ := Units.map (algebraMap F K).toMonoidHom
  have hfEmbed_inj : Function.Injective fEmbed := by
    intro a b hab
    apply Units.ext
    have h1 : (algebraMap F K) (a : F) = (algebraMap F K) (b : F) :=
      congrArg Units.val hab
    exact (algebraMap F K).injective h1
  have hmem_Fstar_iff : ∀ k : ℤ, (g ^ k : Kˣ) ∈ fEmbed.range ↔ (M : ℤ) ∣ k := by
    have hcard_range : Nat.card fEmbed.range = q - 1 := by
      have heq : (fEmbed.range : Set Kˣ) = Set.range fEmbed := rfl
      have eR : Fˣ ≃ fEmbed.range := Equiv.ofInjective fEmbed hfEmbed_inj
      rw [Nat.card_congr eR.symm, Nat.card_eq_fintype_card, hcardFu]
    have hsub : fEmbed.range ≤ Subgroup.zpowers (g ^ M) := by
      intro x hx
      rcases hx with ⟨u, rfl⟩
      have hu : u ^ (q - 1) = 1 := by
        rw [← hcardFu]
        exact pow_card_eq_one
      have hxu : (fEmbed u) ^ (q - 1) = 1 := by
        rw [← map_pow, hu, map_one]
      rcases hg (fEmbed u) with ⟨k, hk⟩
      have hgk : g ^ k = fEmbed u := hk
      have hgk_pow : g ^ (k * ((q - 1 : ℕ) : ℤ)) = 1 := by
        rw [zpow_mul, zpow_natCast, hgk, hxu]
      have hdvd : (orderOf g : ℤ) ∣ k * ((q - 1 : ℕ) : ℤ) :=
        orderOf_dvd_iff_zpow_eq_one.mpr hgk_pow
      rw [hordg] at hdvd
      have hq1ne : ((q - 1 : ℕ) : ℤ) ≠ 0 := by omega
      have hMdvd : (M : ℤ) ∣ k := by
        rcases hdvd with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        have hc' : ((q - 1 : ℕ) : ℤ) * k = ((q - 1 : ℕ) : ℤ) * ((M : ℤ) * c) := by
          push_cast at hc
          linarith
        exact mul_left_cancel₀ hq1ne hc'
      rcases hMdvd with ⟨t, rfl⟩
      refine ⟨t, ?_⟩
      change (g ^ M) ^ t = fEmbed u
      rw [← zpow_natCast, ← zpow_mul, hgk]
    have hordgM : orderOf (g ^ M) = q - 1 := by
      rw [orderOf_pow, hordg]
      have hgcd : Nat.gcd ((q - 1) * M) M = M := Nat.gcd_eq_right (dvd_mul_left M (q - 1))
      rw [hgcd, Nat.mul_div_cancel _ hMpos]
    have hcard_zpow : Nat.card (Subgroup.zpowers (g ^ M)) = q - 1 := by
      rw [Nat.card_zpowers, hordgM]
    have heq_sub : fEmbed.range = Subgroup.zpowers (g ^ M) := by
      apply Subgroup.eq_of_le_of_card_ge hsub
      rw [hcard_range, hcard_zpow]
    intro k
    rw [heq_sub]
    constructor
    · rintro ⟨t, ht⟩
      have ht' : (g ^ M) ^ t = g ^ k := ht
      have h1 : g ^ ((M : ℤ) * t - k) = 1 := by
        rw [zpow_sub, zpow_mul, zpow_natCast, ht', mul_inv_cancel]
      have h2 : (orderOf g : ℤ) ∣ (M : ℤ) * t - k :=
        orderOf_dvd_iff_zpow_eq_one.mpr h1
      rw [hordg] at h2
      have h3 : (M : ℤ) ∣ (M : ℤ) * t - k :=
        dvd_trans (by exact_mod_cast dvd_mul_left M (q - 1)) h2
      have h4 : (M : ℤ) ∣ (M : ℤ) * t - ((M : ℤ) * t - k) :=
        dvd_sub (dvd_mul_right _ _) h3
      simpa using h4
    · rintro ⟨t, rfl⟩
      refine ⟨t, ?_⟩
      change (g ^ M) ^ t = g ^ ((M : ℤ) * t)
      rw [← zpow_natCast, ← zpow_mul]
  let e : Fin M × Fˣ → Kˣ := fun p => g ^ (p.1 : ℕ) * fEmbed p.2
  have he_inj : Function.Injective e := by
    rintro ⟨⟨i, hi⟩, u⟩ ⟨⟨j, hj⟩, v⟩ heq
    dsimp only [e] at heq
    have h1 : g ^ ((i : ℤ) - (j : ℤ)) = fEmbed (v * u⁻¹) := by
      rw [map_mul, map_inv, zpow_sub, zpow_natCast, zpow_natCast]
      have h2 : g ^ i * fEmbed u = g ^ j * fEmbed v := heq
      calc g ^ i * (g ^ j)⁻¹
          = (g ^ i * fEmbed u) * (fEmbed u)⁻¹ * (g ^ j)⁻¹ := by
              simp [mul_assoc]
        _ = (g ^ j * fEmbed v) * (fEmbed u)⁻¹ * (g ^ j)⁻¹ := by rw [h2]
        _ = (g ^ j * (g ^ j)⁻¹) * (fEmbed v * (fEmbed u)⁻¹) := by ac_rfl
        _ = fEmbed v * (fEmbed u)⁻¹ := by simp
    have hMdvd : (M : ℤ) ∣ (i : ℤ) - (j : ℤ) :=
      (hmem_Fstar_iff _).mp ⟨v * u⁻¹, h1.symm⟩
    have hij : i = j := by
      rcases hMdvd with ⟨t, ht⟩
      have hi' : (i : ℤ) < (M : ℤ) := by exact_mod_cast hi
      have hj' : (j : ℤ) < (M : ℤ) := by exact_mod_cast hj
      have ht0 : t = 0 := by nlinarith
      rw [ht0, mul_zero] at ht
      omega
    subst hij
    have huv : fEmbed u = fEmbed v := mul_left_cancel heq
    exact Prod.ext rfl (hfEmbed_inj huv)
  have he_bij : Function.Bijective e := by
    refine (Fintype.bijective_iff_injective_and_card e).mpr ⟨he_inj, ?_⟩
    rw [Fintype.card_prod, Fintype.card_fin, hcardFu, hcardKu, mul_comm, hprod]
  have hker_dim : Module.finrank F (LinearMap.ker φ) = 2 := by
    have hrange : LinearMap.range φ = ⊤ := by
      have hne : LinearMap.range φ ≠ ⊥ := mt LinearMap.range_eq_bot.mp hφ
      have h1 : Module.finrank F (LinearMap.range φ) ≤ 1 := by
        calc Module.finrank F (LinearMap.range φ) ≤ Module.finrank F F := Submodule.finrank_le _
          _ = 1 := Module.finrank_self F
      have hpos : 0 < Module.finrank F (LinearMap.range φ) := by
        rw [Module.finrank_pos_iff]
        exact Submodule.nontrivial_iff_ne_bot.mpr hne
      have heq1 : Module.finrank F (LinearMap.range φ) = 1 := by omega
      exact Submodule.eq_top_of_finrank_eq (heq1.trans (Module.finrank_self F).symm)
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self, hdim] at hrn
    omega
  constructor
  · haveI : Fintype (LinearMap.ker φ) := Fintype.ofFinite _
    have hker_card : Fintype.card (LinearMap.ker φ) = q ^ 2 := by
      rw [Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker φ), hq, hker_dim]
    have hker_u_card : (Finset.univ.filter fun x : Kˣ => φ (x : K) = 0).card = q ^ 2 - 1 := by
      have hbij :
          (Finset.univ.filter fun x : Kˣ => φ (x : K) = 0).card + 1 =
          Fintype.card (LinearMap.ker φ) := by
        have h1 : (Finset.univ.filter fun x : K => φ x = 0).card =
            Fintype.card (LinearMap.ker φ) := by
          rw [Fintype.card_subtype]
          congr 1; ext x; simp
        rw [← h1]
        have hzero : (0 : K) ∈ Finset.univ.filter fun x : K => φ x = 0 := by simp
        rw [← Finset.card_erase_add_one hzero]
        congr 1
        refine Finset.card_bij (fun (x : Kˣ) _ => (x : K)) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact Finset.mem_erase.mpr ⟨x.ne_zero, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
        · intro a _ b _ hab
          exact Units.ext hab
        · intro y hy
          rw [Finset.mem_erase, Finset.mem_filter] at hy
          exact ⟨Units.mk0 y hy.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2.2⟩, rfl⟩
      omega
    have hprod_card :
        (Finset.univ.filter fun x : Kˣ => φ (x : K) = 0).card = S.card * (q - 1) := by
      have heq_fin :
          (Finset.univ.filter fun x : Kˣ => φ (x : K) = 0).card =
          (Finset.univ.filter fun p : Fin M × Fˣ => φ ((e p : Kˣ) : K) = 0).card := by
        symm
        refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
        · intro a _ b _ h; exact he_inj h
        · intro y hy
          rcases he_bij.2 y with ⟨p, rfl⟩
          exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩
      rw [heq_fin]
      have hpred : ∀ p : Fin M × Fˣ,
          (φ ((e p : Kˣ) : K) = 0) ↔ φ ((g ^ (p.1 : ℕ) : Kˣ) : K) = 0 := by
        intro ⟨i, u⟩
        have hval : ((e (i, u) : Kˣ) : K) = (u : F) • ((g ^ (i : ℕ) : Kˣ) : K) := by
          dsimp only [e, fEmbed]
          simp [Algebra.smul_def, mul_comm]
        rw [hval, map_smul, smul_eq_mul, mul_eq_zero]
        simp [u.ne_zero]
      have hfilt :
          (Finset.univ.filter fun p : Fin M × Fˣ => φ ((e p : Kˣ) : K) = 0) =
          (Finset.univ.filter fun i : Fin M => φ ((g ^ (i : ℕ) : Kˣ) : K) = 0) ×ˢ
            (Finset.univ : Finset Fˣ) := by
        ext ⟨i, u⟩
        simp [hpred]
      rw [hfilt, Finset.card_product, Finset.card_univ, hcardFu]
      congr 1
      refine Finset.card_bij (fun (i : Fin M) _ => (i : ℕ)) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, hi⟩
      · intro a _ b _ hab; exact Fin.ext hab
      · intro n hn
        simp only [S, Finset.mem_filter, Finset.mem_range] at hn
        exact ⟨⟨n, hn.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn.2⟩, rfl⟩
    have hmul : S.card * (q - 1) = (q + 1) * (q - 1) := by
      rw [← hprod_card, hker_u_card]
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
      ring
    exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
  · intro d _hd0 _hdM
    let W₁ : Submodule F K := LinearMap.ker φ
    let mulGd : K →ₗ[F] K := LinearMap.mulLeft F ((g ^ d : Kˣ) : K)
    let W₂ : Submodule F K := W₁.map mulGd
    have hmul_inj : Function.Injective mulGd := by
      intro x y hxy
      exact mul_left_cancel₀ (g ^ d).ne_zero hxy
    have hW₂_dim : Module.finrank F W₂ = 2 := by
      rw [(Submodule.equivMapOfInjective mulGd hmul_inj W₁).symm.finrank_eq, hker_dim]
    have hinf_pos : 0 < Module.finrank F (W₁ ⊓ W₂ : Submodule F K) := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
      have h2 : Module.finrank F (W₁ ⊔ W₂ : Submodule F K) ≤ 3 := by
        rw [← hdim]; exact Submodule.finrank_le _
      rw [hker_dim, hW₂_dim] at h1
      omega
    have hinf_ne : (W₁ ⊓ W₂ : Submodule F K) ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hinf_pos
      omega
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne with ⟨x, hxmem, hxne⟩
    rcases hxmem with ⟨hx1, hx2⟩
    rcases hx2 with ⟨y, hy1, hxy⟩
    have hyne : y ≠ 0 := by
      intro hy0; rw [hy0, map_zero] at hxy; exact hxne hxy.symm
    let ux : Kˣ := Units.mk0 x hxne
    let uy : Kˣ := Units.mk0 y hyne
    rcases he_bij.2 ux with ⟨⟨⟨i, hi⟩, u₁⟩, hux⟩
    rcases he_bij.2 uy with ⟨⟨⟨j, hj⟩, u₂⟩, huy⟩
    have hiS : i ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩
      have h0 : φ (ux : K) = 0 := hx1
      rw [← hux] at h0
      have hval : ((e (⟨i, hi⟩, u₁) : Kˣ) : K) = (u₁ : F) • ((g ^ i : Kˣ) : K) := by
        dsimp only [e, fEmbed]; simp [Algebra.smul_def, mul_comm]
      rw [hval, map_smul, smul_eq_mul, mul_eq_zero] at h0
      exact h0.resolve_left u₁.ne_zero
    have hjS : j ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, ?_⟩
      have h0 : φ (uy : K) = 0 := hy1
      rw [← huy] at h0
      have hval : ((e (⟨j, hj⟩, u₂) : Kˣ) : K) = (u₂ : F) • ((g ^ j : Kˣ) : K) := by
        dsimp only [e, fEmbed]; simp [Algebra.smul_def, mul_comm]
      rw [hval, map_smul, smul_eq_mul, mul_eq_zero] at h0
      exact h0.resolve_left u₂.ne_zero
    have hu_eq : ux = g ^ d * uy := Units.ext hxy.symm
    rw [← hux, ← huy] at hu_eq
    dsimp only [e] at hu_eq
    have hpow : g ^ ((i : ℤ) - (j : ℤ) - (d : ℤ)) = fEmbed (u₂ * u₁⁻¹) := by
      rw [map_mul, map_inv, zpow_sub, zpow_sub, zpow_natCast, zpow_natCast, zpow_natCast]
      have h2 : g ^ i * fEmbed u₁ = g ^ d * (g ^ j * fEmbed u₂) := hu_eq
      calc g ^ i * (g ^ j)⁻¹ * (g ^ d)⁻¹
          = (g ^ i * fEmbed u₁) * (fEmbed u₁)⁻¹ * (g ^ j)⁻¹ * (g ^ d)⁻¹ := by
              simp [mul_assoc]
        _ = (g ^ d * (g ^ j * fEmbed u₂)) * (fEmbed u₁)⁻¹ * (g ^ j)⁻¹ * (g ^ d)⁻¹ := by rw [h2]
        _ = (g ^ j * (g ^ j)⁻¹) * (g ^ d * (g ^ d)⁻¹) * (fEmbed u₂ * (fEmbed u₁)⁻¹) := by ac_rfl
        _ = fEmbed u₂ * (fEmbed u₁)⁻¹ := by simp
    have hMdvd : (M : ℤ) ∣ (i : ℤ) - (j : ℤ) - (d : ℤ) :=
      (hmem_Fstar_iff _).mp ⟨u₂ * u₁⁻¹, hpow.symm⟩
    refine ⟨i, hiS, j, hjS, ?_⟩
    rcases hMdvd with ⟨k, hk⟩
    exact Int.modEq_iff_dvd.mpr ⟨-k, by linarith⟩

private lemma exists_singer_prime_pow (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e) :
    let q := p ^ e
    let M := q ^ 2 + q + 1
    ∃ S : Finset ℕ, S.card = q + 1 ∧ (∀ s ∈ S, s < M) ∧
      ∀ d : ℕ, 0 < d → d < M → ∃ i ∈ S, ∃ j ∈ S, (i : ℤ) - (j : ℤ) ≡ (d : ℤ) [ZMOD (M : ℤ)] := by
  intro q M
  let F := GaloisField p e
  have : NeZero e := ⟨by omega⟩
  have : NeZero (3 : ℕ) := ⟨by decide⟩
  let K := FiniteField.Extension F p 3
  haveI : Fintype F := Fintype.ofFinite F
  haveI : Fintype K := Fintype.ofFinite K
  classical
  have hq : Fintype.card F = q := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card p e (by omega)
  have hdim : Module.finrank F K = 3 := FiniteField.finrank_extension F p 3
  rcases IsCyclic.exists_generator (α := Kˣ) with ⟨g, hg⟩
  let b := Module.finBasisOfFinrankEq F K hdim
  let φ : K →ₗ[F] F := b.coord 0
  have hφ : φ ≠ 0 := by
    intro h0
    have := LinearMap.congr_fun h0 (b 0)
    simp [φ] at this
  rcases singer_from_field F K q hq hdim g hg φ hφ with ⟨hcard, hdiff⟩
  refine ⟨(Finset.range M).filter (fun i => φ ((g ^ i : Kˣ) : K) = 0), hcard, ?_, hdiff⟩
  intro s hs
  exact Finset.mem_range.mp (Finset.mem_filter.mp hs).1

/-! ### Section 3: Product construction and Rédei–Rényi convergence -/

private lemma delta_mul_le_of_cyclic {m M k : ℕ} (hm : 1 ≤ m) (hM : 2 ≤ M)
    (S : Finset ℕ) (hScard : S.card ≤ k) (hSlt : ∀ s ∈ S, s < M)
    (hSdiff : ∀ d : ℕ, 0 < d → d < M →
      ∃ i ∈ S, ∃ j ∈ S, (i : ℤ) - (j : ℤ) ≡ (d : ℤ) [ZMOD (M : ℤ)]) :
    Δ (m * M) ≤ Δ m * k := by
  rcases exists_opt_basis m with ⟨B, hBcard, hBcov⟩
  have hBne : B.Nonempty := by
    have h1 : (1 : ℤ) ∈ B - B := hBcov (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rcases Finset.mem_sub.mp h1 with ⟨a, ha, _, _, _⟩
    exact ⟨a, ha⟩
  have hSne : S.Nonempty := by
    rcases hSdiff 1 (by omega) (by omega) with ⟨i, hi, _⟩
    exact ⟨i, hi⟩
  let L : Finset ℤ := (B ×ˢ S).image (fun p => p.1 * (M : ℤ) + (p.2 : ℤ))
  have hLcard : L.card ≤ Δ m * k := by
    calc L.card ≤ (B ×ˢ S).card := Finset.card_image_le
      _ = B.card * S.card := Finset.card_product B S
      _ ≤ Δ m * k := by rw [hBcard]; exact Nat.mul_le_mul_left _ hScard
  refine le_trans (delta_le_of_basis ?_) hLcard
  intro x hx
  rw [Finset.mem_Icc] at hx
  have hMpos : (0 : ℤ) < (M : ℤ) := by omega
  let q := x / (M : ℤ)
  let r := x % (M : ℤ)
  have hqr : q * (M : ℤ) + r = x := by
    dsimp only [q, r]
    linarith [Int.mul_ediv_add_emod x (M : ℤ)]
  have hr0 : 0 ≤ r := Int.emod_nonneg x (by omega)
  have hrM : r < (M : ℤ) := Int.emod_lt_of_pos x hMpos
  have hq0 : 0 ≤ q := Int.ediv_nonneg (by omega) (by omega)
  have hqm : q ≤ (m : ℤ) := by
    have h1 : x ≤ (m : ℤ) * (M : ℤ) := by exact_mod_cast hx.2
    exact Int.ediv_le_of_le_mul hMpos (by linarith)
  have hBcov0 : ∀ t : ℤ, 0 ≤ t → t ≤ (m : ℤ) → ∃ a ∈ B, ∃ b ∈ B, a - b = t := by
    intro t ht0 htm
    by_cases ht : t = 0
    · rcases hBne with ⟨a, ha⟩
      exact ⟨a, ha, a, ha, by omega⟩
    · have htmem : t ∈ B - B := hBcov (Finset.mem_Icc.mpr ⟨by omega, htm⟩)
      rcases Finset.mem_sub.mp htmem with ⟨a, ha, b, hb, hab⟩
      exact ⟨a, ha, b, hb, hab⟩
  by_cases hr : r = 0
  · rcases hBcov0 q hq0 hqm with ⟨a, ha, b, hb, hab⟩
    rcases hSne with ⟨s, hs⟩
    rw [Finset.mem_sub]
    refine ⟨a * (M : ℤ) + (s : ℤ),
            Finset.mem_image.mpr ⟨(a, s), Finset.mem_product.mpr ⟨ha, hs⟩, rfl⟩,
            b * (M : ℤ) + (s : ℤ),
            Finset.mem_image.mpr ⟨(b, s), Finset.mem_product.mpr ⟨hb, hs⟩, rfl⟩, ?_⟩
    calc (a * (M : ℤ) + (s : ℤ)) - (b * (M : ℤ) + (s : ℤ))
        = (a - b) * (M : ℤ) := by ring
      _ = q * (M : ℤ) := by rw [hab]
      _ = x := by linarith
  · have hrpos : 0 < r := by omega
    have hqlt : q < (m : ℤ) := by
      have h1 : x ≤ (m : ℤ) * (M : ℤ) := by exact_mod_cast hx.2
      nlinarith
    rcases hSdiff r.toNat (by omega) (by omega) with ⟨i, hi, j, hj, hij⟩
    have hrnat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
    rw [hrnat] at hij
    have hiM : (i : ℤ) < (M : ℤ) := by exact_mod_cast hSlt i hi
    have hjM : (j : ℤ) < (M : ℤ) := by exact_mod_cast hSlt j hj
    have hdvd : (M : ℤ) ∣ ((i : ℤ) - (j : ℤ) - r) :=
      Int.modEq_iff_dvd.mp hij.symm
    rcases hdvd with ⟨c, hc⟩
    have hc_cases : c = 0 ∨ c = -1 := by
      have hlo : -2 * (M : ℤ) < (i : ℤ) - (j : ℤ) - r := by omega
      have hhi : (i : ℤ) - (j : ℤ) - r < (M : ℤ) := by omega
      have hc1 : -2 < c := by nlinarith
      have hc2 : c < 1 := by nlinarith
      omega
    rcases hc_cases with rfl | rfl
    · rcases hBcov0 q hq0 (by omega) with ⟨a, ha, b, hb, hab⟩
      rw [Finset.mem_sub]
      refine ⟨a * (M : ℤ) + (i : ℤ),
              Finset.mem_image.mpr ⟨(a, i), Finset.mem_product.mpr ⟨ha, hi⟩, rfl⟩,
              b * (M : ℤ) + (j : ℤ),
              Finset.mem_image.mpr ⟨(b, j), Finset.mem_product.mpr ⟨hb, hj⟩, rfl⟩, ?_⟩
      have : (i : ℤ) - (j : ℤ) = r := by linarith
      calc (a * (M : ℤ) + (i : ℤ)) - (b * (M : ℤ) + (j : ℤ))
          = (a - b) * (M : ℤ) + ((i : ℤ) - (j : ℤ)) := by ring
        _ = q * (M : ℤ) + r := by rw [hab, this]
        _ = x := hqr
    · rcases hBcov0 (q + 1) (by omega) (by omega) with ⟨a, ha, b, hb, hab⟩
      rw [Finset.mem_sub]
      refine ⟨a * (M : ℤ) + (i : ℤ),
              Finset.mem_image.mpr ⟨(a, i), Finset.mem_product.mpr ⟨ha, hi⟩, rfl⟩,
              b * (M : ℤ) + (j : ℤ),
              Finset.mem_image.mpr ⟨(b, j), Finset.mem_product.mpr ⟨hb, hj⟩, rfl⟩, ?_⟩
      have : (i : ℤ) - (j : ℤ) = r - (M : ℤ) := by linarith
      calc (a * (M : ℤ) + (i : ℤ)) - (b * (M : ℤ) + (j : ℤ))
          = (a - b) * (M : ℤ) + ((i : ℤ) - (j : ℤ)) := by ring
        _ = (q + 1) * (M : ℤ) + (r - (M : ℤ)) := by rw [hab, this]
        _ = q * (M : ℤ) + r := by ring
        _ = x := hqr

private lemma delta_mul_singer (m p e : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (he : 1 ≤ e) :
    Δ (m * ((p ^ e) ^ 2 + p ^ e + 1)) ≤ Δ m * (p ^ e + 1) := by
  rcases exists_singer_prime_pow p e he with ⟨S, hcard, hlt, hdiff⟩
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ p ^ e := le_trans hp2 (Nat.le_self_pow (by omega) p)
  exact delta_mul_le_of_cyclic hm (by nlinarith) S (le_of_eq hcard) hlt hdiff

private lemma log3_div_log2_ne_nat (u v : ℕ) (hu : 1 ≤ u) :
    (u : ℝ) * (Real.log 3 / Real.log 2) ≠ (v : ℝ) := by
  intro h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (u : ℝ) * Real.log 3 = (v : ℝ) * Real.log 2 := by
    field_simp [hlog2.ne'] at h
    linarith
  have h2 : Real.log ((3 : ℝ) ^ u) = Real.log ((2 : ℝ) ^ v) := by
    rw [Real.log_pow, Real.log_pow, h1]
  have h3 : ((3 : ℝ) ^ u) = ((2 : ℝ) ^ v) :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) h2
  have h4 : 3 ^ u = 2 ^ v := by exact_mod_cast h3
  have hdvd : 3 ∣ 2 ^ v := by
    rw [← h4]
    exact dvd_pow_self 3 (by omega)
  have h32 : 3 ∣ 2 := (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) hdvd)
  omega

private lemma dense_pow2_pow3 (A₀ B₀ : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∃ a b : ℕ, A₀ ≤ a ∧ B₀ ≤ b ∧
        X ≤ (2 : ℝ) ^ a * (3 : ℝ) ^ b ∧ (2 : ℝ) ^ a * (3 : ℝ) ^ b ≤ (1 + η) * X := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  let α : ℝ := Real.log 3 / Real.log 2
  have hα1 : 1 < α := (one_lt_div hlog2).mpr hlog3
  have hlog1η : 0 < Real.log (1 + η) := Real.log_pos (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log 2 / Real.log (1 + η))
  have hNpos : 1 ≤ N := by
    have hN0 : (0 : ℝ) < (N : ℝ) := lt_trans (div_pos hlog2 hlog1η) hN
    have hNnat : 0 < N := by exact_mod_cast hN0
    omega
  have hN_bound : Real.log 2 / (N : ℝ) < Real.log (1 + η) := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < N)]
    have := (div_lt_iff₀ hlog1η).mp hN
    linarith
  let bucket : Fin (N + 1) → Fin N := fun k =>
    ⟨⌊(N : ℝ) * Int.fract ((k.1 : ℝ) * α)⌋₊, by
      have hfr := Int.fract_lt_one ((k.1 : ℝ) * α)
      have hfr0 := Int.fract_nonneg ((k.1 : ℝ) * α)
      have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hmul : (N : ℝ) * Int.fract ((k.1 : ℝ) * α) < (N : ℝ) := by
        nlinarith
      exact (Nat.floor_lt (by positivity)).mpr hmul⟩
  have hcard_lt : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
  rcases Fintype.exists_ne_map_eq_of_card_lt bucket hcard_lt with ⟨k₁, k₂, hne, hbeq⟩
  have hpair : ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ |(u : ℝ) * α - (v : ℝ)| < 1 / (N : ℝ) := by
    have hcases : k₁.1 < k₂.1 ∨ k₂.1 < k₁.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
    have hstep : ∀ (a b : Fin (N + 1)), a.1 < b.1 → bucket a = bucket b →
        ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ |(u : ℝ) * α - (v : ℝ)| < 1 / (N : ℝ) := by
      intro a b hab hba
      have hfl : ⌊(N : ℝ) * Int.fract ((a.1 : ℝ) * α)⌋₊ =
          ⌊(N : ℝ) * Int.fract ((b.1 : ℝ) * α)⌋₊ := congrArg Fin.val hba
      have ha0 : 0 ≤ (N : ℝ) * Int.fract ((a.1 : ℝ) * α) :=
        mul_nonneg (by positivity) (Int.fract_nonneg _)
      have hb0 : 0 ≤ (N : ℝ) * Int.fract ((b.1 : ℝ) * α) :=
        mul_nonneg (by positivity) (Int.fract_nonneg _)
      have ha1 := Nat.floor_le ha0
      have ha2 := Nat.lt_floor_add_one ((N : ℝ) * Int.fract ((a.1 : ℝ) * α))
      have hb1 := Nat.floor_le hb0
      have hb2 := Nat.lt_floor_add_one ((N : ℝ) * Int.fract ((b.1 : ℝ) * α))
      rw [hfl] at ha1 ha2
      have hdiffN : |(N : ℝ) * Int.fract ((b.1 : ℝ) * α) -
          (N : ℝ) * Int.fract ((a.1 : ℝ) * α)| < 1 := by
        rw [abs_lt]; constructor <;> linarith
      have hdiff : |Int.fract ((b.1 : ℝ) * α) - Int.fract ((a.1 : ℝ) * α)| < 1 / (N : ℝ) := by
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < N)]
        have : |(N : ℝ) * (Int.fract ((b.1 : ℝ) * α) - Int.fract ((a.1 : ℝ) * α))| =
            |Int.fract ((b.1 : ℝ) * α) - Int.fract ((a.1 : ℝ) * α)| * (N : ℝ) := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < N), mul_comm]
        rw [← this, mul_sub]
        exact hdiffN
      let u : ℕ := b.1 - a.1
      have hu : 1 ≤ u := by omega
      let vi : ℤ := ⌊(b.1 : ℝ) * α⌋ - ⌊(a.1 : ℝ) * α⌋
      have heq : (u : ℝ) * α - (vi : ℝ) =
          Int.fract ((b.1 : ℝ) * α) - Int.fract ((a.1 : ℝ) * α) := by
        have hu_cast : (u : ℝ) = (b.1 : ℝ) - (a.1 : ℝ) := by
          exact Nat.cast_sub (le_of_lt hab)
        simp only [vi, Int.cast_sub, Int.fract]
        rw [hu_cast]
        ring
      have hvi_pos : 1 ≤ vi := by
        have hlt1 : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hNpos) (by positivity)
        have hualpha : 1 < (u : ℝ) * α := by
          have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
          nlinarith
        have hbound : |(u : ℝ) * α - (vi : ℝ)| < 1 := by
          rw [heq]; exact lt_of_lt_of_le hdiff hlt1
        have : (0 : ℝ) < (vi : ℝ) := by
          rw [abs_lt] at hbound; linarith
        exact_mod_cast (show (0 : ℤ) < vi by exact_mod_cast this)
      refine ⟨u, vi.toNat, hu, by omega, ?_⟩
      have hcast : ((vi.toNat : ℕ) : ℝ) = (vi : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [hcast, heq]
      exact hdiff
    rcases hcases with h12 | h21
    · exact hstep k₁ k₂ h12 hbeq
    · exact hstep k₂ k₁ h21 hbeq.symm
  rcases hpair with ⟨u, v, hu, hv, huv_lt⟩
  let δ : ℝ := |(u : ℝ) * α - (v : ℝ)|
  have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr (log3_div_log2_ne_nat u v hu))
  have hδ_lt : δ < 1 / (N : ℝ) := huv_lt
  let K : ℕ := ⌈1 / δ⌉₊ + 1
  have hstep_exp : ∀ (a b : ℕ) (X Y : ℝ), 0 < X → Y = Real.log X / Real.log 2 →
      Y ≤ (a : ℝ) + (b : ℝ) * α → (a : ℝ) + (b : ℝ) * α ≤ Y + δ →
      X ≤ (2 : ℝ) ^ a * (3 : ℝ) ^ b ∧ (2 : ℝ) ^ a * (3 : ℝ) ^ b ≤ (1 + η) * X := by
    intro a b X Y hX hY hlo hhi
    have hlog_eq : Real.log ((2 : ℝ) ^ a * (3 : ℝ) ^ b) =
        ((a : ℝ) + (b : ℝ) * α) * Real.log 2 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      dsimp only [α]
      field_simp [hlog2.ne']
    have hYlog : Y * Real.log 2 = Real.log X := by
      rw [hY, div_mul_cancel₀ _ hlog2.ne']
    constructor
    · rw [← Real.exp_log hX, ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ a * (3 : ℝ) ^ b)]
      apply Real.exp_le_exp.mpr
      rw [hlog_eq, ← hYlog]
      nlinarith
    · rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ a * (3 : ℝ) ^ b),
          ← Real.exp_log (by positivity : (0 : ℝ) < (1 + η) * X)]
      apply Real.exp_le_exp.mpr
      rw [hlog_eq, Real.log_mul (by positivity) hX.ne']
      have hδlog : δ * Real.log 2 < Real.log (1 + η) := by
        calc δ * Real.log 2 < (1 / (N : ℝ)) * Real.log 2 := by
              exact mul_lt_mul_of_pos_right hδ_lt hlog2
          _ = Real.log 2 / (N : ℝ) := by ring
          _ < Real.log (1 + η) := hN_bound
      nlinarith
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr (log3_div_log2_ne_nat u v hu)) with hneg | hpos
  · have hδeq : δ = (v : ℝ) - (u : ℝ) * α := by
      dsimp only [δ]; rw [abs_of_neg hneg]; ring
    let a₀ : ℕ := A₀
    let b₀ : ℕ := B₀ + K * u
    let Y₀ : ℝ := (a₀ : ℝ) + (b₀ : ℝ) * α + 1
    refine ⟨Real.exp (Y₀ * Real.log 2), ?_⟩
    intro X hX
    have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
    let Y : ℝ := Real.log X / Real.log 2
    have hYge : Y₀ ≤ Y := by
      rw [le_div_iff₀ hlog2]
      have := Real.log_le_log (Real.exp_pos _) hX
      rwa [Real.log_exp] at this
    let s : ℕ := ⌊Y - (a₀ : ℝ) - (b₀ : ℝ) * α⌋₊
    have hs_nonneg : 0 ≤ Y - (a₀ : ℝ) - (b₀ : ℝ) * α := by dsimp only [Y₀] at hYge; linarith
    let r : ℝ := Y - (s : ℝ) - (a₀ : ℝ) - (b₀ : ℝ) * α
    have hr0 : 0 ≤ r := by
      have := Nat.floor_le hs_nonneg
      dsimp only [r, s]; linarith
    have hr1 : r < 1 := by
      have := Nat.lt_floor_add_one (Y - (a₀ : ℝ) - (b₀ : ℝ) * α)
      dsimp only [r, s]; linarith
    let j : ℕ := ⌈r / δ⌉₊
    have hj_le : j ≤ K := by
      have h1 : r / δ < 1 / δ := div_lt_div_of_pos_right hr1 hδ_pos
      have h2 : ⌈r / δ⌉₊ ≤ ⌈1 / δ⌉₊ := Nat.ceil_mono (le_of_lt h1)
      dsimp only [j, K]; omega
    have hj_lo : r ≤ (j : ℝ) * δ := (div_le_iff₀ hδ_pos).mp (Nat.le_ceil _)
    have hj_hi : (j : ℝ) * δ ≤ r + δ := by
      by_cases hr_zero : r = 0
      · simp [j, hr_zero]; exact hδ_pos.le
      · have hlt := Nat.ceil_lt_add_one (div_nonneg hr0 hδ_pos.le)
        have hmul : (j : ℝ) * δ < (r / δ + 1) * δ :=
          mul_lt_mul_of_pos_right hlt hδ_pos
        rw [add_mul, div_mul_cancel₀ _ hδ_pos.ne', one_mul] at hmul
        exact le_of_lt hmul
    let a : ℕ := s + a₀ + j * v
    let b : ℕ := b₀ - j * u
    have hb_ge : B₀ ≤ b := by
      have : j * u ≤ K * u := Nat.mul_le_mul_right u hj_le
      dsimp only [b, b₀]; omega
    have ha_ge : A₀ ≤ a := by dsimp only [a, a₀]; omega
    have hlin : (a : ℝ) + (b : ℝ) * α = Y - r + (j : ℝ) * δ := by
      have hju_le : j * u ≤ b₀ := by
        have : j * u ≤ K * u := Nat.mul_le_mul_right u hj_le
        dsimp only [b₀]; omega
      have hb_cast : (b : ℝ) = (b₀ : ℝ) - (j : ℝ) * (u : ℝ) := by
        dsimp only [b]; rw [Nat.cast_sub hju_le, Nat.cast_mul]
      have ha_cast : (a : ℝ) = (s : ℝ) + (a₀ : ℝ) + (j : ℝ) * (v : ℝ) := by
        dsimp only [a]; push_cast; ring
      rw [ha_cast, hb_cast, hδeq]
      dsimp only [r]
      ring
    exact ⟨a, b, ha_ge, hb_ge, hstep_exp a b X Y hXpos rfl (by linarith) (by linarith)⟩
  · have hδeq : δ = (u : ℝ) * α - (v : ℝ) := by
      dsimp only [δ]; exact abs_of_pos hpos
    let a₀ : ℕ := A₀ + K * v
    let b₀ : ℕ := B₀
    let Y₀ : ℝ := (a₀ : ℝ) + (b₀ : ℝ) * α + 1
    refine ⟨Real.exp (Y₀ * Real.log 2), ?_⟩
    intro X hX
    have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
    let Y : ℝ := Real.log X / Real.log 2
    have hYge : Y₀ ≤ Y := by
      rw [le_div_iff₀ hlog2]
      have := Real.log_le_log (Real.exp_pos _) hX
      rwa [Real.log_exp] at this
    let s : ℕ := ⌊Y - (a₀ : ℝ) - (b₀ : ℝ) * α⌋₊
    have hs_nonneg : 0 ≤ Y - (a₀ : ℝ) - (b₀ : ℝ) * α := by dsimp only [Y₀] at hYge; linarith
    let r : ℝ := Y - (s : ℝ) - (a₀ : ℝ) - (b₀ : ℝ) * α
    have hr0 : 0 ≤ r := by
      have := Nat.floor_le hs_nonneg
      dsimp only [r, s]; linarith
    have hr1 : r < 1 := by
      have := Nat.lt_floor_add_one (Y - (a₀ : ℝ) - (b₀ : ℝ) * α)
      dsimp only [r, s]; linarith
    let j : ℕ := ⌈r / δ⌉₊
    have hj_le : j ≤ K := by
      have h1 : r / δ < 1 / δ := div_lt_div_of_pos_right hr1 hδ_pos
      have h2 : ⌈r / δ⌉₊ ≤ ⌈1 / δ⌉₊ := Nat.ceil_mono (le_of_lt h1)
      dsimp only [j, K]; omega
    have hj_lo : r ≤ (j : ℝ) * δ := (div_le_iff₀ hδ_pos).mp (Nat.le_ceil _)
    have hj_hi : (j : ℝ) * δ ≤ r + δ := by
      by_cases hr_zero : r = 0
      · simp [j, hr_zero]; exact hδ_pos.le
      · have hlt := Nat.ceil_lt_add_one (div_nonneg hr0 hδ_pos.le)
        have hmul : (j : ℝ) * δ < (r / δ + 1) * δ :=
          mul_lt_mul_of_pos_right hlt hδ_pos
        rw [add_mul, div_mul_cancel₀ _ hδ_pos.ne', one_mul] at hmul
        exact le_of_lt hmul
    let a : ℕ := s + a₀ - j * v
    let b : ℕ := b₀ + j * u
    have ha_ge : A₀ ≤ a := by
      have : j * v ≤ K * v := Nat.mul_le_mul_right v hj_le
      dsimp only [a, a₀]; omega
    have hb_ge : B₀ ≤ b := by dsimp only [b, b₀]; omega
    have hlin : (a : ℝ) + (b : ℝ) * α = Y - r + (j : ℝ) * δ := by
      have hjv_le : j * v ≤ s + a₀ := by
        have : j * v ≤ K * v := Nat.mul_le_mul_right v hj_le
        dsimp only [a₀]; omega
      have ha_cast : (a : ℝ) = (s : ℝ) + (a₀ : ℝ) - (j : ℝ) * (v : ℝ) := by
        dsimp only [a]; rw [Nat.cast_sub hjv_le, Nat.cast_add, Nat.cast_mul]
      have hb_cast : (b : ℝ) = (b₀ : ℝ) + (j : ℝ) * (u : ℝ) := by
        dsimp only [b]; push_cast; ring
      rw [ha_cast, hb_cast, hδeq]
      dsimp only [r]
      ring
    exact ⟨a, b, ha_ge, hb_ge, hstep_exp a b X Y hXpos rfl (by linarith) (by linarith)⟩

private lemma tendsto_delta_sq_div :
    Tendsto (fun n : ℕ => (Δ n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 C) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hex : ∃ m : {n : ℕ // 1 ≤ n}, (Δ m.1 : ℝ) ^ 2 / (m.1 : ℝ) < C + ε / 2 := by
    by_contra hall
    push Not at hall
    have hle : C + ε / 2 ≤ C := le_ciInf hall
    linarith
  rcases hex with ⟨⟨m, hm⟩, hm_lt⟩
  let Q : ℝ := (Δ m : ℝ) ^ 2 / (m : ℝ)
  have hQ_nonneg : 0 ≤ Q := by positivity
  let δ : ℝ := min 1 ((ε / 2) / (64 * (Q + 1)))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hQ_mul : Q * (1 + δ) ^ 6 < C + ε := by
    have hpow : (1 + δ) ^ 6 ≤ 1 + 63 * δ := by
      have h1 : (1 + δ) ^ 6 - (1 + 63 * δ) =
          δ * (6 * 1 - 63 + 15 * δ + 20 * δ ^ 2 + 15 * δ ^ 3 + 6 * δ ^ 4 + δ ^ 5) := by ring
      have h2 : 6 * 1 - 63 + 15 * δ + 20 * δ ^ 2 + 15 * δ ^ 3 + 6 * δ ^ 4 + δ ^ 5 ≤ 0 := by
        have hδ2 : δ ^ 2 ≤ δ := by nlinarith
        have hδ3 : δ ^ 3 ≤ δ := by nlinarith
        have hδ4 : δ ^ 4 ≤ δ := by nlinarith
        have hδ5 : δ ^ 5 ≤ δ := by nlinarith
        nlinarith
      nlinarith
    have hQδ : Q * (63 * δ) < ε / 2 := by
      have hδb : δ ≤ (ε / 2) / (64 * (Q + 1)) := min_le_right _ _
      have h1 : 64 * (Q + 1) * δ ≤ ε / 2 := (le_div_iff₀ (by positivity)).mp hδb |> fun h => by linarith
      nlinarith
    calc Q * (1 + δ) ^ 6 ≤ Q * (1 + 63 * δ) := mul_le_mul_of_nonneg_left hpow hQ_nonneg
      _ = Q + Q * (63 * δ) := by ring
      _ < (C + ε / 2) + ε / 2 := by linarith
      _ = C + ε := by ring
  obtain ⟨A₀, hA₀⟩ := exists_nat_gt (1 / δ)
  have hA₀_ge1 : 1 ≤ A₀ := by
    have h0 : (0 : ℝ) < (A₀ : ℝ) := lt_trans (div_pos one_pos hδ_pos) hA₀
    have hnat : 0 < A₀ := by exact_mod_cast h0
    omega
  have h2A₀ : ∀ a : ℕ, A₀ ≤ a → ((2 ^ a + 1 : ℕ) : ℝ) ≤ (1 + δ) * (2 : ℝ) ^ a := by
    intro a ha
    have h1 : 1 / δ < (2 : ℝ) ^ a :=
      lt_of_lt_of_le (lt_trans hA₀ (by exact_mod_cast Nat.lt_of_le_of_lt ha Nat.lt_two_pow_self)) le_rfl
    have h2 : 1 ≤ δ * (2 : ℝ) ^ a := le_of_lt ((div_lt_iff₀ hδ_pos).mp h1 |> fun h => by linarith)
    push_cast
    linarith
  have h3A₀ : ∀ b : ℕ, A₀ ≤ b → ((3 ^ b + 1 : ℕ) : ℝ) ≤ (1 + δ) * (3 : ℝ) ^ b := by
    intro b hb
    have h23 : (2 : ℝ) ^ b ≤ (3 : ℝ) ^ b := by gcongr; norm_num
    have h2 := h2A₀ b hb
    push_cast at h2 ⊢
    nlinarith
  rcases dense_pow2_pow3 A₀ A₀ δ hδ_pos with ⟨X₀, hX₀⟩
  let N₀ : ℕ := max 1 (⌈(m : ℝ) * (max X₀ 1) ^ 2⌉₊ + 1)
  refine ⟨N₀, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (C_le n hn1))]
  have hXge : X₀ ≤ Real.sqrt ((n : ℝ) / (m : ℝ)) := by
    have hn_ge : (m : ℝ) * (max X₀ 1) ^ 2 ≤ (n : ℝ) := by
      have h1 : (⌈(m : ℝ) * (max X₀ 1) ^ 2⌉₊ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
      exact le_trans (Nat.le_ceil _) h1
    have hdiv : (max X₀ 1) ^ 2 ≤ (n : ℝ) / (m : ℝ) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < m)).mpr (by linarith)
    calc X₀ ≤ max X₀ 1 := le_max_left _ _
      _ = Real.sqrt ((max X₀ 1) ^ 2) := (Real.sqrt_sq (le_trans zero_le_one (le_max_right _ _))).symm
      _ ≤ Real.sqrt ((n : ℝ) / (m : ℝ)) := Real.sqrt_le_sqrt hdiv
  rcases hX₀ (Real.sqrt ((n : ℝ) / (m : ℝ))) hXge with ⟨a, b, ha, hb, hlo, hhi⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have ha1 : 1 ≤ a := le_trans hA₀_ge1 ha
  have hb1 : 1 ≤ b := le_trans hA₀_ge1 hb
  let M₁ : ℕ := (2 ^ a) ^ 2 + 2 ^ a + 1
  let M₂ : ℕ := (3 ^ b) ^ 2 + 3 ^ b + 1
  have hn_le_prod : n ≤ m * M₁ * M₂ := by
    have hsq : ((n : ℝ) / (m : ℝ)) ≤ ((2 : ℝ) ^ a * (3 : ℝ) ^ b) ^ 2 := by
      calc (n : ℝ) / (m : ℝ) = (Real.sqrt ((n : ℝ) / (m : ℝ))) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ ≤ ((2 : ℝ) ^ a * (3 : ℝ) ^ b) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hlo 2
    have h1 : (n : ℝ) ≤ (m : ℝ) * ((2 : ℝ) ^ a) ^ 2 * ((3 : ℝ) ^ b) ^ 2 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < m)).mp hsq
      linarith
    have h2 : (n : ℝ) ≤ ((m * M₁ * M₂ : ℕ) : ℝ) := by
      push_cast [M₁, M₂]
      have hM1 : ((2 : ℝ) ^ a) ^ 2 ≤ ((2 : ℝ) ^ a) ^ 2 + (2 : ℝ) ^ a + 1 := by
        have : (0 : ℝ) ≤ (2 : ℝ) ^ a + 1 := by positivity
        linarith
      have hM2 : ((3 : ℝ) ^ b) ^ 2 ≤ ((3 : ℝ) ^ b) ^ 2 + (3 : ℝ) ^ b + 1 := by
        have : (0 : ℝ) ≤ (3 : ℝ) ^ b + 1 := by positivity
        linarith
      calc (n : ℝ) ≤ (m : ℝ) * ((2 : ℝ) ^ a) ^ 2 * ((3 : ℝ) ^ b) ^ 2 := h1
        _ ≤ (m : ℝ) * (((2 : ℝ) ^ a) ^ 2 + (2 : ℝ) ^ a + 1) *
            (((3 : ℝ) ^ b) ^ 2 + (3 : ℝ) ^ b + 1) := by gcongr
    exact_mod_cast h2
  have hΔ_le : Δ n ≤ Δ m * (2 ^ a + 1) * (3 ^ b + 1) := by
    have hM1_pos : 1 ≤ m * M₁ := Nat.mul_pos hm (by dsimp only [M₁]; positivity)
    calc Δ n ≤ Δ (m * M₁ * M₂) := delta_mono hn_le_prod
      _ ≤ Δ (m * M₁) * (3 ^ b + 1) := delta_mul_singer (m * M₁) 3 b hM1_pos hb1
      _ ≤ (Δ m * (2 ^ a + 1)) * (3 ^ b + 1) :=
          Nat.mul_le_mul_right _ (delta_mul_singer m 2 a hm ha1)
  have hΔ_real : (Δ n : ℝ) ≤ (Δ m : ℝ) * ((1 + δ) * (2 : ℝ) ^ a) * ((1 + δ) * (3 : ℝ) ^ b) := by
    have h1 : (Δ n : ℝ) ≤ (Δ m : ℝ) * ((2 ^ a + 1 : ℕ) : ℝ) * ((3 ^ b + 1 : ℕ) : ℝ) := by
      exact_mod_cast hΔ_le
    calc (Δ n : ℝ) ≤ (Δ m : ℝ) * ((2 ^ a + 1 : ℕ) : ℝ) * ((3 ^ b + 1 : ℕ) : ℝ) := h1
      _ ≤ (Δ m : ℝ) * ((1 + δ) * (2 : ℝ) ^ a) * ((1 + δ) * (3 : ℝ) ^ b) := by
          gcongr
          · exact h2A₀ a ha
          · exact h3A₀ b hb
  have hΔ_bound : (Δ n : ℝ) ≤ (Δ m : ℝ) * (1 + δ) ^ 3 * Real.sqrt ((n : ℝ) / (m : ℝ)) := by
    calc (Δ n : ℝ) ≤ (Δ m : ℝ) * (1 + δ) ^ 2 * ((2 : ℝ) ^ a * (3 : ℝ) ^ b) := by
          linarith [show (Δ m : ℝ) * ((1 + δ) * (2 : ℝ) ^ a) * ((1 + δ) * (3 : ℝ) ^ b) =
            (Δ m : ℝ) * (1 + δ) ^ 2 * ((2 : ℝ) ^ a * (3 : ℝ) ^ b) by ring]
      _ ≤ (Δ m : ℝ) * (1 + δ) ^ 2 * ((1 + δ) * Real.sqrt ((n : ℝ) / (m : ℝ))) := by
          gcongr
      _ = (Δ m : ℝ) * (1 + δ) ^ 3 * Real.sqrt ((n : ℝ) / (m : ℝ)) := by ring
  have hsq_bound : (Δ n : ℝ) ^ 2 / (n : ℝ) ≤ Q * (1 + δ) ^ 6 := by
    have hsq : (Δ n : ℝ) ^ 2 ≤ ((Δ m : ℝ) * (1 + δ) ^ 3 * Real.sqrt ((n : ℝ) / (m : ℝ))) ^ 2 := by
      gcongr
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
    calc (Δ n : ℝ) ^ 2 ≤ (Δ m : ℝ) ^ 2 * ((1 + δ) ^ 3) ^ 2 * ((n : ℝ) / (m : ℝ)) := hsq
      _ = ((Δ m : ℝ) ^ 2 / (m : ℝ)) * (1 + δ) ^ 6 * (n : ℝ) := by ring
  linarith

/-! ### Section 4: Leech's lower bound `leechBound ≤ C` -/

private lemma cos_sum_lower_bound (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) :
    0 ≤ (Δ n : ℝ) ^ 2 - 2 * (n : ℝ) +
      2 * ∑ d ∈ Finset.Icc 1 n, Real.cos ((d : ℝ) * θ) := by
  rcases exists_opt_basis n with ⟨B, hBcard, hBcov⟩
  have hchoose : ∀ d : ℕ, d ∈ Finset.Icc 1 n → ∃ p : ℤ × ℤ, p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 - p.2 = (d : ℤ) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hmem : (d : ℤ) ∈ B - B := hBcov (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rcases Finset.mem_sub.mp hmem with ⟨a, ha, b, hb, hab⟩
    exact ⟨(a, b), ha, hb, hab⟩
  classical
  let pick : ℕ → ℤ × ℤ := fun d =>
    if h : d ∈ Finset.Icc 1 n then (hchoose d h).choose else (0, 0)
  have hpick_spec : ∀ d ∈ Finset.Icc 1 n,
      (pick d).1 ∈ B ∧ (pick d).2 ∈ B ∧ (pick d).1 - (pick d).2 = (d : ℤ) := by
    intro d hd
    simp only [pick, dif_pos hd]
    exact (hchoose d hd).choose_spec
  let D : Finset (ℤ × ℤ) := B.image (fun x => (x, x))
  let W₁ : Finset (ℤ × ℤ) := (Finset.Icc 1 n).image pick
  let W₂ : Finset (ℤ × ℤ) := (Finset.Icc 1 n).image (fun d => ((pick d).2, (pick d).1))
  have hD_sub : D ⊆ B ×ˢ B := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
    exact Finset.mem_product.mpr ⟨hx, hx⟩
  have hW₁_sub : W₁ ⊆ B ×ˢ B := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨d, hd, rfl⟩
    exact Finset.mem_product.mpr ⟨(hpick_spec d hd).1, (hpick_spec d hd).2.1⟩
  have hW₂_sub : W₂ ⊆ B ×ˢ B := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨d, hd, rfl⟩
    exact Finset.mem_product.mpr ⟨(hpick_spec d hd).2.1, (hpick_spec d hd).1⟩
  have hD_card : D.card = B.card :=
    Finset.card_image_of_injective B (fun x y h => (Prod.mk.inj h).1)
  have hpick_inj : Set.InjOn pick (Finset.Icc 1 n : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ heq
    have h1 := (hpick_spec d₁ hd₁).2.2
    have h2 := (hpick_spec d₂ hd₂).2.2
    rw [heq] at h1
    omega
  have hpick_swap_inj : Set.InjOn (fun d => ((pick d).2, (pick d).1)) (Finset.Icc 1 n : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ heq
    have h1 := (hpick_spec d₁ hd₁).2.2
    have h2 := (hpick_spec d₂ hd₂).2.2
    have hp1 : (pick d₁).2 = (pick d₂).2 := (Prod.mk.inj heq).1
    have hp2 : (pick d₁).1 = (pick d₂).1 := (Prod.mk.inj heq).2
    omega
  have hW₁_card : W₁.card = n := by
    rw [Finset.card_image_of_injOn hpick_inj, Nat.card_Icc]; omega
  have hW₂_card : W₂.card = n := by
    rw [Finset.card_image_of_injOn hpick_swap_inj, Nat.card_Icc]; omega
  have hdisj_DW₁ : Disjoint D W₁ := by
    rw [Finset.disjoint_left]
    intro p hpD hpW
    rcases Finset.mem_image.mp hpD with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hpW with ⟨d, hd, hpd⟩
    have h1 := (hpick_spec d hd).2.2
    rw [hpd] at h1
    rw [Finset.mem_Icc] at hd
    omega
  have hdisj_DW₂ : Disjoint D W₂ := by
    rw [Finset.disjoint_left]
    intro p hpD hpW
    rcases Finset.mem_image.mp hpD with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hpW with ⟨d, hd, hpd⟩
    have h1 := (hpick_spec d hd).2.2
    have h2 : (pick d).2 = x := (Prod.mk.inj hpd).1
    have h3 : (pick d).1 = x := (Prod.mk.inj hpd).2
    rw [Finset.mem_Icc] at hd
    omega
  have hdisj_W₁W₂ : Disjoint W₁ W₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨d₁, hd₁, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨d₂, hd₂, hpd⟩
    have h1 := (hpick_spec d₁ hd₁).2.2
    have h2 := (hpick_spec d₂ hd₂).2.2
    have ha : (pick d₂).2 = (pick d₁).1 := (Prod.mk.inj hpd).1
    have hb : (pick d₂).1 = (pick d₁).2 := (Prod.mk.inj hpd).2
    rw [Finset.mem_Icc] at hd₁ hd₂
    omega
  have hF_nonneg : 0 ≤ ∑ p ∈ B ×ˢ B, Real.cos (((p.1 - p.2 : ℤ) : ℝ) * θ) := by
    have hsq : 0 ≤ (∑ a ∈ B, Real.cos ((a : ℝ) * θ)) ^ 2 +
        (∑ a ∈ B, Real.sin ((a : ℝ) * θ)) ^ 2 := by positivity
    have heq : (∑ a ∈ B, Real.cos ((a : ℝ) * θ)) ^ 2 +
        (∑ a ∈ B, Real.sin ((a : ℝ) * θ)) ^ 2 =
        ∑ p ∈ B ×ˢ B, Real.cos (((p.1 - p.2 : ℤ) : ℝ) * θ) := by
      rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast
      rw [sub_mul, Real.cos_sub]
    linarith
  let U : Finset (ℤ × ℤ) := D ∪ W₁ ∪ W₂
  have hU_sub : U ⊆ B ×ˢ B :=
    Finset.union_subset (Finset.union_subset hD_sub hW₁_sub) hW₂_sub
  have hU_card : U.card = B.card + n + n := by
    have h1 : Disjoint (D ∪ W₁) W₂ := Finset.disjoint_union_left.mpr ⟨hdisj_DW₂, hdisj_W₁W₂⟩
    rw [Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint hdisj_DW₁,
        hD_card, hW₁_card, hW₂_card]
  have hsum_split :
      ∑ p ∈ B ×ˢ B, Real.cos (((p.1 - p.2 : ℤ) : ℝ) * θ) =
      ∑ p ∈ U, Real.cos (((p.1 - p.2 : ℤ) : ℝ) * θ) +
      ∑ p ∈ (B ×ˢ B) \ U, Real.cos (((p.1 - p.2 : ℤ) : ℝ) * θ) := by
    rw [← Finset.sum_sdiff hU_sub]
    ring
  have hsum_rem :
      ∑ p ∈ (B ×ˢ B) \ U, Real.cos (((p.1 - p.2 : ℤ) : ℝ) * θ) ≤
      (((B ×ˢ B) \ U).card : ℝ) := by
    calc ∑ p ∈ (B ×ˢ B) \ U, Real.cos (((p.1 - p.2 : ℤ) : ℝ) * θ)
        ≤ ∑ _p ∈ (B ×ˢ B) \ U, (1 : ℝ) := Finset.sum_le_sum fun _ _ => Real.cos_le_one _
      _ = (((B ×ˢ B) \ U).card : ℝ) := by simp
  have hrem_card : (((B ×ˢ B) \ U).card : ℝ) = (B.card : ℝ) ^ 2 - (B.card : ℝ) - 2 * (n : ℝ) := by
    have h1 : ((B ×ˢ B) \ U).card + U.card = (B ×ˢ B).card :=
      Finset.card_sdiff_add_card_eq_card hU_sub
    rw [Finset.card_product, hU_card] at h1
    have h2 : (((B ×ˢ B) \ U).card : ℝ) + ((B.card + n + n : ℕ) : ℝ) = ((B.card * B.card : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2
    linarith
  have hsum_D : ∑ p ∈ D, Real.cos (((p.1 - p.2 : ℤ) : ℝ) * θ) = (B.card : ℝ) := by
    rw [Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).1)]
    simp
  have hsum_W₁ : ∑ p ∈ W₁, Real.cos (((p.1 - p.2 : ℤ) : ℝ) * θ) =
      ∑ d ∈ Finset.Icc 1 n, Real.cos ((d : ℝ) * θ) := by
    rw [Finset.sum_image hpick_inj]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [(hpick_spec d hd).2.2]
    push_cast; rfl
  have hsum_W₂ : ∑ p ∈ W₂, Real.cos (((p.1 - p.2 : ℤ) : ℝ) * θ) =
      ∑ d ∈ Finset.Icc 1 n, Real.cos ((d : ℝ) * θ) := by
    rw [Finset.sum_image hpick_swap_inj]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hsub : (pick d).2 - (pick d).1 = -((d : ℤ)) := by
      have := (hpick_spec d hd).2.2; omega
    rw [hsub]
    push_cast
    rw [neg_mul, Real.cos_neg]
  have hsum_U : ∑ p ∈ U, Real.cos (((p.1 - p.2 : ℤ) : ℝ) * θ) =
      (B.card : ℝ) + 2 * ∑ d ∈ Finset.Icc 1 n, Real.cos ((d : ℝ) * θ) := by
    have h1 : Disjoint (D ∪ W₁) W₂ := Finset.disjoint_union_left.mpr ⟨hdisj_DW₂, hdisj_W₁W₂⟩
    rw [Finset.sum_union h1, Finset.sum_union hdisj_DW₁, hsum_D, hsum_W₁, hsum_W₂]
    ring
  rw [← hBcard]
  linarith

private lemma dirichlet_cos_sum (n : ℕ) (θ : ℝ) :
    2 * Real.sin (θ / 2) * ∑ d ∈ Finset.Icc 1 n, Real.cos ((d : ℝ) * θ) =
      Real.sin (((n : ℝ) + 1 / 2) * θ) - Real.sin (θ / 2) := by
  induction n with
  | zero =>
    simp only [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty, mul_zero,
      Nat.cast_zero, zero_add, one_div]
    rw [show (2 : ℝ)⁻¹ * θ = θ / 2 by ring, sub_self]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
    have htrig : 2 * Real.sin (θ / 2) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) =
        Real.sin ((((k + 1 : ℕ) : ℝ) + 1 / 2) * θ) - Real.sin (((k : ℝ) + 1 / 2) * θ) := by
      have ha : (((k + 1 : ℕ) : ℝ) + 1 / 2) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ / 2 := by ring
      have hb : ((k : ℝ) + 1 / 2) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ / 2 := by push_cast; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    linarith

private lemma leech_point_le (φ : ℝ) (hφ : φ ∈ Ioo 0 Real.pi) :
    2 + 2 * Real.sin φ / (φ + Real.pi) ≤ C := by
  have hφ0 : 0 < φ := hφ.1
  have hφpi : φ < Real.pi := hφ.2
  have hα_pos : 0 < φ + Real.pi := by linarith [Real.pi_pos]
  let α : ℝ := φ + Real.pi
  let rhs : ℕ → ℝ := fun n =>
    2 - (Real.sin (α + α / (2 * (n : ℝ))) - Real.sin (α / (2 * (n : ℝ)))) /
      ((n : ℝ) * Real.sin (α / (2 * (n : ℝ))))
  have hle_ev : ∀ᶠ n : ℕ in atTop, rhs n ≤ (Δ n : ℝ) ^ 2 / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    let θ : ℝ := α / (n : ℝ)
    have hθ2_pos : 0 < θ / 2 := by dsimp only [θ]; positivity
    have hθ2_lt : θ / 2 < Real.pi := by
      dsimp only [θ, α]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [div_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) * 2)]
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi hθ2_pos hθ2_lt
    have hlow := cos_sum_lower_bound n (by omega) θ
    have hdir := dirichlet_cos_sum n θ
    have hsum_eq : 2 * ∑ d ∈ Finset.Icc 1 n, Real.cos ((d : ℝ) * θ) =
        (Real.sin (((n : ℝ) + 1 / 2) * θ) - Real.sin (θ / 2)) / Real.sin (θ / 2) := by
      rw [eq_div_iff hsin_pos.ne']
      linarith
    have harg1 : ((n : ℝ) + 1 / 2) * θ = α + α / (2 * (n : ℝ)) := by
      dsimp only [θ]; field_simp [hn_pos.ne']
    have harg2 : θ / 2 = α / (2 * (n : ℝ)) := by dsimp only [θ]; ring
    rw [hsum_eq, harg1, harg2] at hlow
    dsimp only [rhs]
    rw [le_div_iff₀ hn_pos]
    have hdiv_eq : (Real.sin (α + α / (2 * (n : ℝ))) - Real.sin (α / (2 * (n : ℝ)))) /
        ((n : ℝ) * Real.sin (α / (2 * (n : ℝ)))) * (n : ℝ) =
        (Real.sin (α + α / (2 * (n : ℝ))) - Real.sin (α / (2 * (n : ℝ)))) /
          Real.sin (α / (2 * (n : ℝ))) := by
      field_simp [hn_pos.ne', hsin_pos.ne']
    have hsub_mul : (2 - (Real.sin (α + α / (2 * (n : ℝ))) - Real.sin (α / (2 * (n : ℝ)))) /
        ((n : ℝ) * Real.sin (α / (2 * (n : ℝ))))) * (n : ℝ) =
        2 * (n : ℝ) - (Real.sin (α + α / (2 * (n : ℝ))) - Real.sin (α / (2 * (n : ℝ)))) /
          Real.sin (α / (2 * (n : ℝ))) := by
      rw [sub_mul, hdiv_eq]
    linarith
  have htend_zero : Tendsto (fun n : ℕ => α / (2 * (n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) h1
    exact tendsto_const_nhds.div_atTop h2
  have htend_num :
      Tendsto (fun n : ℕ => Real.sin (α + α / (2 * (n : ℝ))) - Real.sin (α / (2 * (n : ℝ))))
        atTop (𝓝 (-Real.sin φ)) := by
    have h1 : Tendsto (fun n : ℕ => Real.sin (α + α / (2 * (n : ℝ)))) atTop (𝓝 (Real.sin (α + 0))) :=
      (Real.continuous_sin.tendsto _).comp (tendsto_const_nhds.add htend_zero)
    have h2 : Tendsto (fun n : ℕ => Real.sin (α / (2 * (n : ℝ)))) atTop (𝓝 (Real.sin 0)) :=
      (Real.continuous_sin.tendsto _).comp htend_zero
    have h3 := h1.sub h2
    simp only [add_zero, Real.sin_zero, sub_zero, α, Real.sin_add_pi] at h3
    exact h3
  have htend_den :
      Tendsto (fun n : ℕ => (n : ℝ) * Real.sin (α / (2 * (n : ℝ)))) atTop (𝓝 (α / 2)) := by
    have hderiv : HasDerivAt Real.sin 1 0 := by
      simpa using Real.hasDerivAt_sin 0
    have hslope := hderiv.tendsto_slope_zero
    have hnz : ∀ᶠ n : ℕ in atTop, α / (2 * (n : ℝ)) ≠ 0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (0 : ℝ) < (n : ℝ) := by positivity
      positivity
    have hcomp : Tendsto (fun n : ℕ => (α / (2 * (n : ℝ)))⁻¹ * Real.sin (α / (2 * (n : ℝ))))
        atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => α / (2 * (n : ℝ))) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨htend_zero, hnz⟩
      have h1 := hslope.comp h0
      simpa [Function.comp_def, smul_eq_mul, Real.sin_zero] using h1
    have hmul := hcomp.const_mul (α / 2)
    simp only [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hα_ne : α ≠ 0 := hα_pos.ne'
    have hmul_eq : α / 2 * (α / (2 * (n : ℝ)))⁻¹ = (n : ℝ) := by
      rw [inv_div]
      field_simp [hα_ne, hn_pos.ne']
    rw [← mul_assoc, hmul_eq]
  have htend_rhs : Tendsto rhs atTop (𝓝 (2 + 2 * Real.sin φ / α)) := by
    have hα2ne : α / 2 ≠ 0 := by positivity
    have hdiv := htend_num.div htend_den hα2ne
    have hsub := (tendsto_const_nhds (x := (2 : ℝ))).sub hdiv
    have hlim : (2 : ℝ) - (-Real.sin φ) / (α / 2) = 2 + 2 * Real.sin φ / α := by
      field_simp [hα_pos.ne']; ring
    rwa [hlim] at hsub
  exact le_of_tendsto_of_tendsto htend_rhs tendsto_delta_sq_div hle_ev

private lemma leechBound_le_C : leechBound ≤ C := by
  unfold leechBound
  have hne : ((fun φ : ℝ => 2 * Real.sin φ / (φ + Real.pi)) '' Ioo 0 Real.pi).Nonempty := by
    refine ⟨2 * Real.sin (Real.pi / 2) / (Real.pi / 2 + Real.pi), Real.pi / 2, ?_, rfl⟩
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsup : sSup ((fun φ : ℝ => 2 * Real.sin φ / (φ + Real.pi)) '' Ioo 0 Real.pi) ≤ C - 2 := by
    refine csSup_le hne ?_
    rintro _ ⟨φ, hφ, rfl⟩
    have := leech_point_le φ hφ
    linarith
  linarith

/-! ### Section 5: Explicit upper bound `C ≤ 360^2 / 49109` via Singer set for `q = 89` -/

private def step89 (v : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  ((70 * v.2.2) % 89, (v.1 + 88 * v.2.2) % 89, v.2.1)

private def mul89 (a b : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let c0 := a.1 * b.1
  let c1 := a.1 * b.2.1 + a.2.1 * b.1
  let c2 := a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1
  let c3 := a.2.1 * b.2.2 + a.2.2 * b.2.1
  let c4 := a.2.2 * b.2.2
  ((c0 + 70 * c3) % 89, (c1 + 88 * c3 + 70 * c4) % 89, (c2 + 88 * c4) % 89)

private def pow89Aux : ℕ → (ℕ × ℕ × ℕ) → ℕ → ℕ × ℕ × ℕ
  | 0, _, _ => (1, 0, 0)
  | fuel + 1, b, n =>
    if n == 0 then (1, 0, 0)
    else
      let h := pow89Aux fuel b (n / 2)
      let hh := mul89 h h
      if n % 2 == 0 then hh else mul89 b hh

private def checkGapBin : ℕ → ℕ → (ℕ × ℕ × ℕ) → Bool × (ℕ × ℕ × ℕ)
  | 0, i, v =>
    let ok := if i < 8011 && v.2.2 == 0 then (2008 * i + 3935) % 8011 ≤ 6967 else true
    (ok, step89 v)
  | d + 1, i, v =>
    let (ok1, v1) := checkGapBin d i v
    if ok1 then checkGapBin d (i + 2 ^ d) v1 else (false, v1)

private lemma checkGapBin_spec (d i : ℕ) (v : ℕ × ℕ × ℕ) :
    (checkGapBin d i v).1 = true →
    (checkGapBin d i v).2 = step89^[2 ^ d] v ∧
    ∀ k < 2 ^ d, i + k < 8011 → (step89^[k] v).2.2 = 0 →
      (2008 * (i + k) + 3935) % 8011 ≤ 6967 := by
  induction d generalizing i v with
  | zero =>
    intro h
    simp only [checkGapBin, pow_zero, Function.iterate_one] at h ⊢
    refine ⟨trivial, ?_⟩
    intro k hk hi hv
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [Nat.add_zero, Function.iterate_zero, id_eq] at hi hv ⊢
    simp [hi, hv] at h
    exact h
  | succ d ih =>
    intro h
    simp only [checkGapBin] at h ⊢
    cases h1 : (checkGapBin d i v).1
    · simp [h1] at h
    · simp only [h1, ↓reduceIte] at h ⊢
      rcases ih i v h1 with ⟨hv1, hall1⟩
      rcases ih (i + 2 ^ d) (checkGapBin d i v).2 h with ⟨hv2, hall2⟩
      refine ⟨?_, ?_⟩
      · rw [hv2, hv1, ← Function.iterate_add_apply, show 2 ^ d + 2 ^ d = 2 ^ (d + 1) by ring]
      · intro k hk hik hzk
        by_cases hkd : k < 2 ^ d
        · exact hall1 k hkd hik hzk
        · let k' := k - 2 ^ d
          have hk' : k' < 2 ^ d := by
            have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
            omega
          have hik' : i + 2 ^ d + k' = i + k := by omega
          have hzk' : (step89^[k'] (checkGapBin d i v).2).2.2 = 0 := by
            rw [hv1, ← Function.iterate_add_apply, show k' + 2 ^ d = k by omega]
            exact hzk
          have := hall2 k' hk' (by omega) hzk'
          rwa [hik'] at this

private lemma gap_check_8011 :
    ∀ i < 8011, (step89^[i] (1, 0, 0)).2.2 = 0 → (2008 * i + 3935) % 8011 ≤ 6967 := by
  have hdec : (checkGapBin 13 0 (1, 0, 0)).1 = true := by decide
  have hspec := (checkGapBin_spec 13 0 (1, 0, 0) hdec).2
  intro i hi hz
  have hi2 : i < 2 ^ 13 := by omega
  simpa using hspec i hi2 (by omega) hz

private lemma pow89_full : pow89Aux 25 (0, 1, 0) 704968 = (1, 0, 0) := by decide
private lemma pow89_d2 : pow89Aux 25 (0, 1, 0) (704968 / 2) ≠ (1, 0, 0) := by decide
private lemma pow89_d11 : pow89Aux 25 (0, 1, 0) (704968 / 11) ≠ (1, 0, 0) := by decide
private lemma pow89_d8011 : pow89Aux 25 (0, 1, 0) (704968 / 8011) ≠ (1, 0, 0) := by decide
private lemma prime_89 : Nat.Prime 89 := by norm_num
private lemma prime_8011 : Nat.Prime 8011 := by norm_num
private lemma prime_11 : Nat.Prime 11 := by norm_num
private lemma coprime_3052_8011 : Nat.Coprime 3052 8011 := by decide
private lemma inv_2008_8011 : (2008 : ℤ) * 3052 ≡ 1 [ZMOD 8011] := by decide

private lemma step89_lt (v : ℕ × ℕ × ℕ) (hv : v.1 < 89 ∧ v.2.1 < 89 ∧ v.2.2 < 89) :
    (step89 v).1 < 89 ∧ (step89 v).2.1 < 89 ∧ (step89 v).2.2 < 89 := by
  dsimp only [step89]
  exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), hv.2.1⟩

private lemma step89_iter_lt (i : ℕ) :
    (step89^[i] (1, 0, 0)).1 < 89 ∧
    (step89^[i] (1, 0, 0)).2.1 < 89 ∧
    (step89^[i] (1, 0, 0)).2.2 < 89 := by
  induction i with
  | zero => decide
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step89_lt _ ih

private lemma pow89Aux_lt (fuel : ℕ) (b : ℕ × ℕ × ℕ) (n : ℕ) :
    (pow89Aux fuel b n).1 < 89 ∧ (pow89Aux fuel b n).2.1 < 89 ∧ (pow89Aux fuel b n).2.2 < 89 := by
  cases fuel with
  | zero => simp [pow89Aux]
  | succ f =>
    simp only [pow89Aux]
    split_ifs
    · simp
    · exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
    · exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

private noncomputable def f89 : Polynomial (ZMod 89) :=
  Polynomial.X ^ 3 + Polynomial.X + Polynomial.C 19

private lemma f89_natDegree : f89.natDegree = 3 := by
  unfold f89
  compute_degree!

private lemma f89_monic : f89.Monic := by
  unfold f89
  monicity!

private lemma f89_no_root : ∀ x : ZMod 89, ¬ f89.IsRoot x := by
  have h : ∀ x : ZMod 89, x ^ 3 + x + 19 ≠ 0 := by decide
  intro x hx
  rw [Polynomial.IsRoot.def] at hx
  unfold f89 at hx
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hx
  exact h x hx

private lemma f89_irred : Irreducible f89 := by
  haveI : Fact (Nat.Prime 89) := ⟨prime_89⟩
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [f89_natDegree] at this
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := by rintro rfl; simp [f89_monic.ne_zero] at hab
    have hb0 : b ≠ 0 := by rintro rfl; simp [f89_monic.ne_zero] at hab
    have hdeg : a.natDegree + b.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, f89_natDegree]
    have hlin_absurd : ∀ p : Polynomial (ZMod 89), p.natDegree = 1 → p ∣ f89 → False := by
      intro p hp1 hdvd
      have hp0 : p ≠ 0 := by intro h0; simp [h0] at hp1
      have hc1 : p.coeff 1 ≠ 0 := by
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr hp0
        rwa [Polynomial.leadingCoeff, hp1] at hlc
      have hr : p.IsRoot (-(p.coeff 0 / p.coeff 1)) := by
        have hp_eq := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hp1)
        have hev := congrArg (Polynomial.eval (-(p.coeff 0 / p.coeff 1))) hp_eq
        rw [Polynomial.IsRoot.def, hev]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        field_simp [hc1]
        ring
      rcases hdvd with ⟨q, hq⟩
      apply f89_no_root (-(p.coeff 0 / p.coeff 1))
      rw [Polynomial.IsRoot.def, hq, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hr, zero_mul]
    by_cases ha : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ?_)
      intro hc
      apply ha0
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha, hc, map_zero]
    · by_cases hb : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
        refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ?_)
        intro hc
        apply hb0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb, hc, map_zero]
      · exfalso
        have h1 : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
        rcases h1 with ha1 | hb1
        · exact hlin_absurd a ha1 ⟨b, hab⟩
        · exact hlin_absurd b hb1 ⟨a, by rw [mul_comm]; exact hab⟩

private lemma exists_singer_89_gap :
    ∃ S : Finset ℕ, S.card = 90 ∧ (∀ i ∈ S, (2008 * i + 3935) % 8011 ≤ 6967) ∧
      ∀ d : ℕ, 0 < d → d < 8011 →
        ∃ i ∈ S, ∃ j ∈ S, (i : ℤ) - (j : ℤ) ≡ (d : ℤ) [ZMOD 8011] := by
  haveI : Fact (Nat.Prime 89) := ⟨prime_89⟩
  haveI : Fact (Irreducible f89) := ⟨f89_irred⟩
  let K := AdjoinRoot f89
  let pb := AdjoinRoot.powerBasis f89_monic.ne_zero
  have hpb_dim : pb.dim = 3 := by
    rw [AdjoinRoot.powerBasis_dim, f89_natDegree]
  have hdim : Module.finrank (ZMod 89) K = 3 := by
    rw [pb.finrank, hpb_dim]
  haveI : FiniteDimensional (ZMod 89) K := Module.finite_of_finrank_eq_succ hdim
  haveI : Finite K := Module.finite_of_finite (ZMod 89)
  haveI : Fintype K := Fintype.ofFinite K
  classical
  let r : K := AdjoinRoot.root f89
  have h89K : (89 : K) = 0 := by
    have h1 := congrArg (algebraMap (ZMod 89) K) (ZMod.natCast_self 89)
    rw [map_natCast, map_zero] at h1
    exact_mod_cast h1
  have hr_cube : r ^ 3 = (70 : K) + (88 : K) * r := by
    have h0 : Polynomial.aeval r f89 = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    have h1 : r ^ 3 + r + (19 : K) = 0 := by
      simpa [f89, map_ofNat] using h0
    linear_combination h1 - (1 + r) * h89K
  let ofT : ℕ × ℕ × ℕ → K := fun v =>
    (v.1 : K) + (v.2.1 : K) * r + (v.2.2 : K) * r ^ 2
  have hmodK : ∀ n : ℕ, ((n % 89 : ℕ) : K) = (n : K) := by
    intro n
    have hdiv := Nat.div_add_mod n 89
    have hcast : ((89 * (n / 89) + n % 89 : ℕ) : K) = (n : K) := by rw [hdiv]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h89K, zero_mul, zero_add] at hcast
    exact hcast
  have hcast_add : ∀ x y : ℕ, ((x + y : ℕ) : K) = (x : K) + (y : K) := fun x y => Nat.cast_add x y
  have hcast_mul : ∀ x y : ℕ, ((x * y : ℕ) : K) = (x : K) * (y : K) := fun x y => Nat.cast_mul x y
  have hcast_70 : ((70 : ℕ) : K) = (70 : K) := Nat.cast_ofNat
  have hcast_88 : ((88 : ℕ) : K) = (88 : K) := Nat.cast_ofNat
  have hofT_step : ∀ v : ℕ × ℕ × ℕ, ofT (step89 v) = r * ofT v := by
    intro ⟨a, b, c⟩
    dsimp only [ofT, step89]
    rw [hmodK, hmodK]
    simp only [hcast_add, hcast_mul, hcast_70, hcast_88]
    linear_combination -(c : K) * hr_cube
  have hofT_mul : ∀ u v : ℕ × ℕ × ℕ, ofT (mul89 u v) = ofT u * ofT v := by
    intro ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩
    dsimp only [ofT, mul89]
    rw [hmodK, hmodK, hmodK]
    simp only [hcast_add, hcast_mul, hcast_70, hcast_88]
    have hr4 : r ^ 4 = (70 : K) * r + (88 : K) * r ^ 2 := by
      calc r ^ 4 = r * r ^ 3 := by ring
        _ = r * ((70 : K) + (88 : K) * r) := by rw [hr_cube]
        _ = (70 : K) * r + (88 : K) * r ^ 2 := by ring
    linear_combination
      -((a1 : K) * (b2 : K) + (a2 : K) * (b1 : K)) * hr_cube -
      ((a2 : K) * (b2 : K)) * hr4
  have hofT_iter : ∀ i : ℕ, ofT (step89^[i] (1, 0, 0)) = r ^ i := by
    intro i
    induction i with
    | zero => simp [ofT]
    | succ k ih =>
      rw [Function.iterate_succ_apply', hofT_step, ih, pow_succ']
  have hofT_powAux : ∀ fuel b n, n < 2 ^ fuel → ofT (pow89Aux fuel b n) = (ofT b) ^ n := by
    intro fuel
    induction fuel with
    | zero =>
      intro b n hn
      have hn0 : n = 0 := by omega
      subst hn0; simp [pow89Aux, ofT]
    | succ f ih =>
      intro b n hn
      simp only [pow89Aux]
      split_ifs with h0 hev
      · have hn0 : n = 0 := by simpa using h0
        subst hn0; simp [ofT]
      · have hhalf : n / 2 < 2 ^ f := by
          have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
          omega
        rw [hofT_mul, ih b (n / 2) hhalf, ← pow_add]
        have h2 : n / 2 + n / 2 = n := by
          have : n % 2 = 0 := by simpa using hev
          omega
        rw [h2]
      · have hhalf : n / 2 < 2 ^ f := by
          have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
          omega
        rw [hofT_mul, hofT_mul, ih b (n / 2) hhalf, ← pow_add, ← pow_succ']
        have h2 : n / 2 + n / 2 + 1 = n := by
          have : n % 2 ≠ 0 := by simpa using hev
          omega
        rw [h2]
  let idx0 : Fin pb.dim := ⟨0, by rw [hpb_dim]; decide⟩
  let idx1 : Fin pb.dim := ⟨1, by rw [hpb_dim]; decide⟩
  let idx2 : Fin pb.dim := ⟨2, by rw [hpb_dim]; decide⟩
  have hpb0 : pb.basis idx0 = 1 := by simp [pb, idx0]
  have hpb1 : pb.basis idx1 = r := by simp [pb, r, idx1]
  have hpb2 : pb.basis idx2 = r ^ 2 := by simp [pb, r, idx2]
  have hofT_lin : ∀ w : ℕ × ℕ × ℕ, ofT w =
      (w.1 : ZMod 89) • pb.basis idx0 +
      (w.2.1 : ZMod 89) • pb.basis idx1 +
      (w.2.2 : ZMod 89) • pb.basis idx2 := by
    intro ⟨w0, w1, w2⟩
    rw [hpb0, hpb1, hpb2, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, mul_one]
    simp [ofT]
  have hrepr_ofT : ∀ w : ℕ × ℕ × ℕ,
      pb.basis.repr (ofT w) idx0 = (w.1 : ZMod 89) ∧
      pb.basis.repr (ofT w) idx1 = (w.2.1 : ZMod 89) ∧
      pb.basis.repr (ofT w) idx2 = (w.2.2 : ZMod 89) := by
    intro w
    rw [hofT_lin w, map_add, map_add, map_smul, map_smul, map_smul,
        pb.basis.repr_self, pb.basis.repr_self, pb.basis.repr_self]
    have h01 : idx0 ≠ idx1 := by intro h; simp [idx0, idx1] at h
    have h02 : idx0 ≠ idx2 := by intro h; simp [idx0, idx2] at h
    have h12 : idx1 ≠ idx2 := by intro h; simp [idx1, idx2] at h
    refine ⟨?_, ?_, ?_⟩
    · simp [Finsupp.single_apply, h01, h02, h01.symm, h02.symm]
    · simp [Finsupp.single_apply, h01, h12, h01.symm, h12.symm]
    · simp [Finsupp.single_apply, h02, h12, h02.symm, h12.symm]
  have hofT_inj : ∀ u v : ℕ × ℕ × ℕ,
      u.1 < 89 → u.2.1 < 89 → u.2.2 < 89 →
      v.1 < 89 → v.2.1 < 89 → v.2.2 < 89 →
      ofT u = ofT v → u = v := by
    intro ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩ ha0 ha1 ha2 hb0 hb1 hb2 heq
    have hu := hrepr_ofT (a0, a1, a2)
    have hv := hrepr_ofT (b0, b1, b2)
    have h0 : (a0 : ZMod 89) = (b0 : ZMod 89) := by rw [← hu.1, heq, hv.1]
    have h1 : (a1 : ZMod 89) = (b1 : ZMod 89) := by rw [← hu.2.1, heq, hv.2.1]
    have h2 : (a2 : ZMod 89) = (b2 : ZMod 89) := by rw [← hu.2.2, heq, hv.2.2]
    have hval : ∀ x y : ℕ, x < 89 → y < 89 → (x : ZMod 89) = (y : ZMod 89) → x = y := by
      intro x y hx hy hxy
      have := congrArg ZMod.val hxy
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using this
    exact Prod.ext (hval a0 b0 ha0 hb0 h0) (Prod.ext (hval a1 b1 ha1 hb1 h1) (hval a2 b2 ha2 hb2 h2))
  have hr_ne : r ≠ 0 := by
    intro h0
    have h1 : ofT (0, 1, 0) = ofT (0, 0, 0) := by simp [ofT, h0]
    have h2 := hofT_inj (0, 1, 0) (0, 0, 0) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h1
    simp at h2
  let g : Kˣ := Units.mk0 r hr_ne
  have hg_pow : ∀ n < 2 ^ 25, ((g ^ n : Kˣ) : K) = ofT (pow89Aux 25 (0, 1, 0) n) := by
    intro n hn
    rw [hofT_powAux 25 (0, 1, 0) n hn]
    simp [g, ofT]
  have hg_full : g ^ 704968 = 1 := by
    apply Units.ext
    rw [hg_pow 704968 (by omega), pow89_full]
    simp [ofT]
  have hg_ne_of : ∀ n < 2 ^ 25, pow89Aux 25 (0, 1, 0) n ≠ (1, 0, 0) → g ^ n ≠ 1 := by
    intro n hn hne h1
    have hval : ofT (pow89Aux 25 (0, 1, 0) n) = ofT (1, 0, 0) := by
      rw [← hg_pow n hn, h1]; simp [ofT]
    have hlt := pow89Aux_lt 25 (0, 1, 0) n
    exact hne (hofT_inj _ _ hlt.1 hlt.2.1 hlt.2.2 (by decide) (by decide) (by decide) hval)
  have hord : orderOf g = 704968 := by
    have hdvd : orderOf g ∣ 704968 := orderOf_dvd_of_pow_eq_one hg_full
    have hpos : 0 < orderOf g := orderOf_pos g
    by_contra hne
    have hlt : orderOf g < 704968 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne
    rcases hdvd with ⟨k, hk⟩
    have hk1 : 1 < k := by nlinarith
    obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hp704 : p ∣ 704968 := dvd_trans hpk ⟨orderOf g, by linarith⟩
    have hp_cases : p = 2 ∨ p = 11 ∨ p = 8011 := by
      have hfac : 704968 = 2 ^ 3 * 11 * 8011 := by norm_num
      rw [hfac] at hp704
      rcases hp.dvd_mul.mp hp704 with h1 | h8011
      · rcases hp.dvd_mul.mp h1 with h2 | h11
        · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
        · right; left; exact (Nat.prime_dvd_prime_iff_eq hp prime_11).mp h11
      · right; right; exact (Nat.prime_dvd_prime_iff_eq hp prime_8011).mp h8011
    have hdvd_div : orderOf g ∣ 704968 / p := by
      rcases hpk with ⟨m, rfl⟩
      refine ⟨m, ?_⟩
      have : 704968 = p * (orderOf g * m) := by linarith
      rw [this, Nat.mul_div_cancel_left _ hp.pos]
    have hpow_one : g ^ (704968 / p) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_div
    rcases hp_cases with rfl | rfl | rfl
    · exact hg_ne_of _ (by omega) pow89_d2 hpow_one
    · exact hg_ne_of _ (by omega) pow89_d11 hpow_one
    · exact hg_ne_of _ (by omega) pow89_d8011 hpow_one
  have hg_gen : ∀ x : Kˣ, x ∈ Subgroup.zpowers g := by
    have hcardKu : Fintype.card Kˣ = 704968 := by
      rw [Fintype.card_units, Module.card_eq_pow_finrank (K := ZMod 89) (V := K),
          ZMod.card, hdim]
      norm_num
    have htop : Subgroup.zpowers g = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hord, Nat.card_eq_fintype_card, hcardKu]
    intro x; rw [htop]; trivial
  let φ : K →ₗ[ZMod 89] ZMod 89 := pb.basis.coord idx2
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have h1 : φ (pb.basis idx2) = 0 := by rw [h0]; rfl
    have h2 : φ (pb.basis idx2) = 1 := by
      dsimp only [φ]
      rw [Module.Basis.coord_apply, pb.basis.repr_self, Finsupp.single_eq_same]
    rw [h2] at h1
    exact one_ne_zero h1
  have hφ_ofT : ∀ v : ℕ × ℕ × ℕ, φ (ofT v) = (v.2.2 : ZMod 89) := by
    intro v
    dsimp only [φ]
    rw [Module.Basis.coord_apply]
    exact (hrepr_ofT v).2.2
  have hq89 : Fintype.card (ZMod 89) = 89 := ZMod.card 89
  rcases singer_from_field (ZMod 89) K 89 hq89 hdim g hg_gen φ hφ_ne with ⟨hScard, hSdiff⟩
  let S : Finset ℕ := (Finset.range 8011).filter (fun i => φ ((g ^ i : Kˣ) : K) = 0)
  refine ⟨S, hScard, ?_, hSdiff⟩
  intro i hi
  simp only [S, Finset.mem_filter, Finset.mem_range] at hi
  have hgi : ((g ^ i : Kˣ) : K) = ofT (step89^[i] (1, 0, 0)) := by
    rw [hofT_iter]; simp [g]
  rw [hgi, hφ_ofT] at hi
  have hlt := (step89_iter_lt i).2.2
  have hval0 : (step89^[i] (1, 0, 0)).2.2 = 0 := by
    have := congrArg ZMod.val hi.2
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] using this
  exact gap_check_8011 i hi.1 hval0

private lemma C_le_upper_bound : C ≤ (360 : ℝ) ^ 2 / 49109 := by
  rcases exists_singer_89_gap with ⟨S, hScard', hS_gap, hSdiff⟩
  let B : Finset ℤ := S.image (fun i => (((2008 * i + 3935) % 8011 : ℕ) : ℤ))
  have hBcard : B.card ≤ 90 := le_trans Finset.card_image_le (le_of_eq hScard')
  have hBbounds : ∀ b ∈ B, 0 ≤ b ∧ b ≤ 6967 := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨i, hi, rfl⟩
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast hS_gap i hi⟩
  have hBdiff : ∀ d : ℕ, 0 < d → d < 8011 →
      ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ - b₂ ≡ (d : ℤ) [ZMOD 8011] := by
    intro d hd0 hdM
    let d' : ℕ := (3052 * d) % 8011
    have hd'_pos : 0 < d' := by
      by_contra h0
      have hdvd : 8011 ∣ 3052 * d := Nat.dvd_of_mod_eq_zero (by omega)
      have : 8011 ∣ d := coprime_3052_8011.symm.dvd_of_dvd_mul_left hdvd
      have := Nat.le_of_dvd hd0 this
      omega
    have hd'_lt : d' < 8011 := Nat.mod_lt _ (by omega)
    rcases hSdiff d' hd'_pos hd'_lt with ⟨i, hi, j, hj, hij⟩
    refine ⟨(((2008 * i + 3935) % 8011 : ℕ) : ℤ), Finset.mem_image.mpr ⟨i, hi, rfl⟩,
            (((2008 * j + 3935) % 8011 : ℕ) : ℤ), Finset.mem_image.mpr ⟨j, hj, rfl⟩, ?_⟩
    rw [Int.modEq_iff_dvd] at hij ⊢
    rcases hij with ⟨k, hk⟩
    refine ⟨(((2008 * i + 3935) / 8011 : ℕ) : ℤ) - (((2008 * j + 3935) / 8011 : ℕ) : ℤ) +
      2008 * k + 2008 * (((3052 * d) / 8011 : ℕ) : ℤ) - 765 * (d : ℤ), ?_⟩
    have hdi := Nat.div_add_mod (2008 * i + 3935) 8011
    have hdj := Nat.div_add_mod (2008 * j + 3935) 8011
    have hdd := Nat.div_add_mod (3052 * d) 8011
    omega
  let A4 : Finset ℤ := {0, 1, 4, 6}
  let L : Finset ℤ := (A4 ×ˢ B).image (fun p => p.1 * 8011 + p.2)
  have hA4card : A4.card ≤ 4 := by decide
  have hLcard : L.card ≤ 360 := by
    calc L.card ≤ (A4 ×ˢ B).card := Finset.card_image_le
      _ = A4.card * B.card := Finset.card_product A4 B
      _ ≤ 4 * 90 := Nat.mul_le_mul hA4card hBcard
      _ = 360 := by norm_num
  have hA4_cov : ∀ t : ℤ, 0 ≤ t → t ≤ 6 → ∃ a₁ ∈ A4, ∃ a₂ ∈ A4, a₁ - a₂ = t := by
    intro t ht0 ht6
    interval_cases t
    · exact ⟨0, by simp [A4], 0, by simp [A4], by norm_num⟩
    · exact ⟨1, by simp [A4], 0, by simp [A4], by norm_num⟩
    · exact ⟨6, by simp [A4], 4, by simp [A4], by norm_num⟩
    · exact ⟨4, by simp [A4], 1, by simp [A4], by norm_num⟩
    · exact ⟨4, by simp [A4], 0, by simp [A4], by norm_num⟩
    · exact ⟨6, by simp [A4], 1, by simp [A4], by norm_num⟩
    · exact ⟨6, by simp [A4], 0, by simp [A4], by norm_num⟩
  have hBne : B.Nonempty := by
    rcases hBdiff 1 (by omega) (by omega) with ⟨b, hb, _⟩
    exact ⟨b, hb⟩
  have hLcov : Finset.Icc (1 : ℤ) 49109 ⊆ L - L := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    let q := x / 8011
    let r := x % 8011
    have hqr : q * 8011 + r = x := by
      dsimp only [q, r]
      linarith [Int.mul_ediv_add_emod x 8011]
    have hr0 : 0 ≤ r := Int.emod_nonneg x (by omega)
    have hrM : r < 8011 := Int.emod_lt_of_pos x (by omega)
    have hq0 : 0 ≤ q := Int.ediv_nonneg (by omega) (by omega)
    have hq6 : q ≤ 6 := by omega
    by_cases hr : r = 0
    · rcases hA4_cov q hq0 hq6 with ⟨a₁, ha₁, a₂, ha₂, ha⟩
      rcases hBne with ⟨b, hb⟩
      rw [Finset.mem_sub]
      refine ⟨a₁ * 8011 + b, Finset.mem_image.mpr ⟨(a₁, b), Finset.mem_product.mpr ⟨ha₁, hb⟩, rfl⟩,
              a₂ * 8011 + b, Finset.mem_image.mpr ⟨(a₂, b), Finset.mem_product.mpr ⟨ha₂, hb⟩, rfl⟩, ?_⟩
      linarith
    · rcases hBdiff r.toNat (by omega) (by omega) with ⟨b₁, hb₁, b₂, hb₂, hmod⟩
      have hrnat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
      rw [hrnat] at hmod
      have hb1_b := hBbounds b₁ hb₁
      have hb2_b := hBbounds b₂ hb₂
      have hdvd : (8011 : ℤ) ∣ (b₁ - b₂ - r) := Int.modEq_iff_dvd.mp hmod.symm
      rcases hdvd with ⟨c, hc⟩
      have hc_cases : c = 0 ∨ c = -1 := by
        have h1 : -2 < c := by nlinarith
        have h2 : c < 1 := by nlinarith
        omega
      rcases hc_cases with rfl | rfl
      · rcases hA4_cov q hq0 hq6 with ⟨a₁, ha₁, a₂, ha₂, ha⟩
        rw [Finset.mem_sub]
        refine ⟨a₁ * 8011 + b₁, Finset.mem_image.mpr ⟨(a₁, b₁), Finset.mem_product.mpr ⟨ha₁, hb₁⟩, rfl⟩,
                a₂ * 8011 + b₂, Finset.mem_image.mpr ⟨(a₂, b₂), Finset.mem_product.mpr ⟨ha₂, hb₂⟩, rfl⟩, ?_⟩
        linarith
      · have hr_big : 1044 ≤ r := by omega
        have hq5 : q + 1 ≤ 6 := by omega
        rcases hA4_cov (q + 1) (by omega) hq5 with ⟨a₁, ha₁, a₂, ha₂, ha⟩
        rw [Finset.mem_sub]
        refine ⟨a₁ * 8011 + b₁, Finset.mem_image.mpr ⟨(a₁, b₁), Finset.mem_product.mpr ⟨ha₁, hb₁⟩, rfl⟩,
                a₂ * 8011 + b₂, Finset.mem_image.mpr ⟨(a₂, b₂), Finset.mem_product.mpr ⟨ha₂, hb₂⟩, rfl⟩, ?_⟩
        linarith
  have hΔ49109 : Δ 49109 ≤ 360 := le_trans (delta_le_of_basis hLcov) hLcard
  calc C ≤ (Δ 49109 : ℝ) ^ 2 / (49109 : ℝ) := C_le 49109 (by omega)
    _ ≤ (360 : ℝ) ^ 2 / 49109 := by
        gcongr
        exact_mod_cast hΔ49109

end OMA.P_aist_difference_bases_constant

theorem OMA.solution : type_of% @OMA.S_aist_difference_bases_constant.main :=
  ⟨OMA.P_aist_difference_bases_constant.tendsto_delta_sq_div,
   OMA.P_aist_difference_bases_constant.leechBound_le_C,
   OMA.P_aist_difference_bases_constant.C_le_upper_bound⟩
