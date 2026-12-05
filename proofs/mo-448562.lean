import OMAStatements.S_mo_448562
import Mathlib

open Polynomial NumberField

noncomputable abbrev OMA.f3 : ℤ[X] := X ^ 2 + C 3

theorem OMA.f3_map : OMA.f3.map (Int.castRingHom ℚ) = X ^ 2 + 3 := by
  simp [OMA.f3]

theorem OMA.aeval_f3 {L : Type} [Field L] {_i : Algebra ℚ L} (x : L) :
    aeval x (OMA.f3.map (Int.castRingHom ℚ)) = x ^ 2 + 3 := by
  rw [OMA.f3_map, map_add, map_pow, aeval_X, map_ofNat]

theorem OMA.exists_root : ∃ β : OMA.S_mo_448562.SF OMA.f3, β ^ 2 + 3 = 0 := by
  have hs := SplittingField.splits (OMA.f3.map (Int.castRingHom ℚ))
  obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero (by
    rw [Polynomial.degree_map, OMA.f3_map]
    have : (X ^ 2 + 3 : ℚ[X]).degree = 2 := by compute_degree!
    rw [this]; decide)
  refine ⟨x, ?_⟩
  rw [eval_map_algebraMap, OMA.aeval_f3] at hx
  exact hx

theorem OMA.omega_int {K : Type} [Field K] [CharZero K] (β : K) (hβ : β ^ 2 + 3 = 0) :
    IsIntegral ℤ ((β - 1) / 2) := by
  refine ⟨X ^ 2 + X + 1, by monicity!, ?_⟩
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one]
  field_simp
  linear_combination hβ

theorem OMA.span_top (β : OMA.S_mo_448562.SF OMA.f3) (hβ : β ^ 2 + 3 = 0) :
    Submodule.span ℚ ({1, β} : Set (OMA.S_mo_448562.SF OMA.f3)) = ⊤ := by
  let V : Submodule ℚ (OMA.S_mo_448562.SF OMA.f3) := Submodule.span ℚ {1, β}
  have hmul : ∀ x y : OMA.S_mo_448562.SF OMA.f3, x ∈ V → y ∈ V → x * y ∈ V := by
    intro x y hx hy
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hy
    refine Submodule.mem_span_pair.mpr ⟨a * c - 3 * b * d, a * d + b * c, ?_⟩
    simp only [Algebra.smul_def, mul_one, map_sub, map_mul, map_add, map_ofNat]
    linear_combination (-(algebraMap ℚ (OMA.S_mo_448562.SF OMA.f3) b *
      algebraMap ℚ (OMA.S_mo_448562.SF OMA.f3) d)) * hβ
  have h1V : (1 : OMA.S_mo_448562.SF OMA.f3) ∈ V := Submodule.subset_span (by simp)
  have hβV : β ∈ V := Submodule.subset_span (by simp)
  have htop : ∀ y : OMA.S_mo_448562.SF OMA.f3, y ∈ V := by
    intro y
    have h := SplittingField.adjoin_rootSet (OMA.f3.map (Int.castRingHom ℚ))
    have hy := (congrArg (fun S => y ∈ S) h).mpr trivial
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
        rw [mem_rootSet'] at hx
        have hx2 : x ^ 2 + 3 = 0 := by
          have := hx.2
          rw [OMA.aeval_f3] at this
          exact this
        have hprod : (x - β) * (x + β) = 0 := by linear_combination hx2 - hβ
        rcases mul_eq_zero.mp hprod with h | h
        · have hxb : x = β := by linear_combination h
          rw [hxb]; exact hβV
        · have hxb : x = (-1 : ℚ) • β := by rw [neg_one_smul]; linear_combination h
          rw [hxb]; exact V.smul_mem _ hβV
    | algebraMap r =>
        rw [eq_ratCast, ← Rat.smul_one_eq_cast]
        exact V.smul_mem r h1V
    | add x y _ _ hx hy => exact V.add_mem hx hy
    | mul x y _ _ hx hy => exact hmul x y hx hy
  exact eq_top_iff.mpr (fun y _ => htop y)

theorem OMA.finrank_le (β : OMA.S_mo_448562.SF OMA.f3) (hβ : β ^ 2 + 3 = 0) :
    Module.finrank ℚ (OMA.S_mo_448562.SF OMA.f3) ≤ 2 := by
  classical
  have h1 := finrank_span_finset_le_card (R := ℚ) ({1, β} : Finset (OMA.S_mo_448562.SF OMA.f3))
  rw [Set.finrank] at h1
  have : Submodule.span ℚ (({1, β} : Finset (OMA.S_mo_448562.SF OMA.f3)) :
        Set (OMA.S_mo_448562.SF OMA.f3)) = ⊤ := by
    rw [← OMA.span_top β hβ]; simp
  rw [this, finrank_top] at h1
  exact h1.trans Finset.card_le_two

noncomputable def OMA.om {K : Type} [Field K] [CharZero K] (β : K) (hβ : β ^ 2 + 3 = 0) : 𝓞 K :=
  ⟨(β - 1) / 2, OMA.omega_int β hβ⟩

theorem OMA.om_coe {K : Type} [Field K] [CharZero K] (β : K) (hβ : β ^ 2 + 3 = 0) :
    ((OMA.om β hβ : 𝓞 K) : K) = (β - 1) / 2 := rfl

theorem OMA.om_rel {K : Type} [Field K] [CharZero K] (β : K) (hβ : β ^ 2 + 3 = 0) :
    OMA.om β hβ ^ 2 + OMA.om β hβ + 1 = 0 := by
  apply RingOfIntegers.ext
  have e : (((OMA.om β hβ ^ 2 + OMA.om β hβ + 1 : 𝓞 K)) : K) =
      ((OMA.om β hβ : 𝓞 K) : K) ^ 2 + ((OMA.om β hβ : 𝓞 K) : K) + 1 := by
    simp only [RingOfIntegers.coe_eq_algebraMap, map_add, map_pow, map_one]
  rw [e, OMA.om_coe]
  simp only [RingOfIntegers.coe_eq_algebraMap, map_zero]
  field_simp
  linear_combination hβ

theorem OMA.aeval_f3z {L : Type} [Field L] {_i : Algebra ℤ L} (x : L) : aeval x OMA.f3 = x ^ 2 + 3 := by
  unfold OMA.f3
  rw [map_add, map_pow, aeval_X, aeval_C, map_ofNat]

theorem OMA.unram {K : Type} [Field K] [NumberField K] (hK : Module.finrank ℚ K ≤ 2)
    (β : K) (hβ : β ^ 2 + 3 = 0) : OMA.S_mo_448562.Unramified K 2 := by
  intro P hP h2P h2P2
  have h2P' : (2 : 𝓞 K) ∈ P := by exact_mod_cast h2P
  have h2P2' : (2 : 𝓞 K) ∈ P ^ 2 := by exact_mod_cast h2P2
  have hω := OMA.om_rel β hβ
  have hPbot : P ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at h2P'
    exact two_ne_zero h2P'
  have h3 : 3 ≤ Ideal.absNorm P := by
    classical
    have hne0 : Ideal.absNorm P ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hPbot
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hne0 ⊢
    haveI : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero hne0
    haveI := Fintype.ofFinite (𝓞 K ⧸ P)
    haveI := hP
    rw [Nat.card_eq_fintype_card]
    have hw : (Ideal.Quotient.mk P (OMA.om β hβ)) ^ 2 + Ideal.Quotient.mk P (OMA.om β hβ) + 1
        = 0 := by
      have := congrArg (Ideal.Quotient.mk P) hω
      simpa using this
    have h2q : (2 : 𝓞 K ⧸ P) = 0 := by
      have := Ideal.Quotient.eq_zero_iff_mem.mpr h2P'
      rw [map_ofNat] at this
      exact this
    have hA : (0 : 𝓞 K ⧸ P) ≠ 1 := zero_ne_one
    have hB : (0 : 𝓞 K ⧸ P) ≠ Ideal.Quotient.mk P (OMA.om β hβ) := by
      intro h; rw [← h] at hw
      simp at hw
    have hC : (1 : 𝓞 K ⧸ P) ≠ Ideal.Quotient.mk P (OMA.om β hβ) := by
      intro h; rw [← h] at hw
      exact one_ne_zero (by linear_combination hw - h2q)
    have hcard : ({0, 1, Ideal.Quotient.mk P (OMA.om β hβ)} : Finset (𝓞 K ⧸ P)).card = 3 :=
      Finset.card_eq_three.mpr ⟨_, _, _, hA, hB, hC, rfl⟩
    rw [← hcard]; exact Finset.card_le_univ _
  have hle : Ideal.span {(2 : 𝓞 K)} ≤ P ^ 2 := by
    rw [Ideal.span_singleton_le_iff_mem]; exact h2P2'
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [map_pow, Ideal.absNorm_span_singleton] at hdvd
  have h2alg : (2 : 𝓞 K) = algebraMap ℤ (𝓞 K) 2 := by simp
  rw [h2alg, Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow] at hdvd
  have hpow : 2 ^ Module.finrank ℚ K ≤ 4 := by
    calc 2 ^ Module.finrank ℚ K ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hK
      _ = 4 := by norm_num
  have hle2 := Nat.le_of_dvd (by positivity) hdvd
  have h22 : (2 : ℤ).natAbs = 2 := rfl
  rw [h22] at hle2
  nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448562.main) := by
  intro h
  obtain ⟨β0, hβ0⟩ := OMA.exists_root
  haveI : NumberField (OMA.S_mo_448562.SF OMA.f3) := ⟨⟩
  have hunr := OMA.unram (OMA.finrank_le β0 hβ0) β0 hβ0
  have hmon : OMA.f3.Monic := by unfold OMA.f3; monicity!
  have hdeg : OMA.f3.natDegree = 2 := by unfold OMA.f3; compute_degree!
  have hirr : Irreducible OMA.f3 := by
    rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
    rw [mem_roots hmon.ne_zero, IsRoot.def] at hx
    simp [OMA.f3] at hx
    nlinarith [sq_nonneg x]
  have key := (h OMA.f3 hmon hirr (by omega) 2 Nat.prime_two hunr).mp
    ⟨1, by simp [OMA.f3]; decide⟩
  obtain ⟨P, σ, ⟨hP, h2P, hfrob⟩, β, hβ, hσβ⟩ := key
  have hβ2 : β ^ 2 + 3 = 0 := by
    rw [OMA.aeval_f3z] at hβ
    exact hβ
  obtain ⟨y, hy, hyP⟩ := hfrob (OMA.om β hβ2)
  have hσω : σ ((OMA.om β hβ2 : 𝓞 (OMA.S_mo_448562.SF OMA.f3)) : OMA.S_mo_448562.SF OMA.f3) =
      ((OMA.om β hβ2 : 𝓞 (OMA.S_mo_448562.SF OMA.f3)) : OMA.S_mo_448562.SF OMA.f3) := by
    rw [OMA.om_coe, map_div₀, map_sub, map_one, map_ofNat, hσβ]
  have hyω : y = OMA.om β hβ2 := RingOfIntegers.ext (hy.trans hσω)
  rw [hyω] at hyP
  have hω := OMA.om_rel β hβ2
  have h2P' : (2 : 𝓞 (OMA.S_mo_448562.SF OMA.f3)) ∈ P := by exact_mod_cast h2P
  have h1 : (1 : 𝓞 (OMA.S_mo_448562.SF OMA.f3)) ∈ P := by
    have e : (1 : 𝓞 (OMA.S_mo_448562.SF OMA.f3)) = (OMA.om β hβ2 - OMA.om β hβ2 ^ 2)
        - 2 * OMA.om β hβ2 + (OMA.om β hβ2 ^ 2 + OMA.om β hβ2 + 1) := by ring
    rw [e, hω, add_zero]
    exact P.sub_mem hyP (P.mul_mem_right (OMA.om β hβ2) h2P')
  exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
