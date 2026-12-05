import OMAReductions.R_PartitionParity_bellaiche_green_soundararajan_odd_R1
import Mathlib.Tactic

/-!
Reduction R1 of PartitionParity.bellaiche_green_soundararajan.odd.R1.H1 (Zheng's √X lower bound
for odd values of the partition function, Appendix A of Ono-Swaminathan, arXiv:2509.09553):
1. Proves unconditionally Gauss's first-moment bound over discriminants D = 24k + 23 (k ∈ [K, 2K)):
   any reduced binary quadratic form [a, b, c] of discriminant -(24k + 23) satisfies 1 ≤ a ≤ √Y,
   |b| ≤ a, and a ≤ c ≤ Y / (3a) for Y = 48K + 23, and since b^2 - 4ac = -D uniquely determines k,
   pairwise disjointness in the bounding box bounds ∑_{k ∈ [K, 2K)} h_form(24k + 23) by Y * √Y.
2. Applies Markov's pigeonhole inequality on the ≥ K/2 squarefree indices k ∈ [K, 2K) (H3) to
   extract ≥ K/4 squarefree discriminants D = 24k + 23 with h(-D) ≤ 2556 * (√K + 1).
3. Proves exact divisibility 24 ∣ D * m^2 + 1 for m coprime to 6 and proves squarefree radical
   uniqueness (D₁ * m₁^2 = D₂ * m₂^2 → D₁ = D₂), injecting those ≥ K/4 discriminants via H1 and H2
   into distinct integers n ≤ X with Odd (partitionNumber n) at scale K = ⌊√X / 100000⌋.
-/

namespace OMA.R_PartitionParity_bellaiche_green_soundararajan_odd_R1_H1_R1

open Filter Asymptotics Polynomial
open scoped Classical BigOperators

/-- Ono-Swaminathan Theorem 1 (effective odd partition witness in quadratic progressions). -/
def H1 : Prop :=
  ∀ D : ℕ, 1 < D → Squarefree D → D % 24 = 23 →
    ∀ _ : Fact (Irreducible ((Polynomial.X : ℚ[X]) ^ 2 + Polynomial.C (D : ℚ))),
      ∃ m : ℕ, m.Coprime 6 ∧
        m ≤ 12 * NumberField.classNumber (AdjoinRoot ((Polynomial.X : ℚ[X]) ^ 2 + Polynomial.C (D : ℚ))) + 2 ∧
        Odd (Nat.partitionNumber ((D * m ^ 2 + 1) / 24))

/-- Gauss's theorem [Cox, Theorem 2.8] identifying `h(-D)` for squarefree `D ≡ 3 (mod 4)` with
the number of reduced positive-definite binary quadratic forms of discriminant `-D`. -/
def H2 : Prop :=
  ∀ D : ℕ, Squarefree D → D % 4 = 3 →
    ∀ _ : Fact (Irreducible ((Polynomial.X : ℚ[X]) ^ 2 + Polynomial.C (D : ℚ))),
      NumberField.classNumber (AdjoinRoot ((Polynomial.X : ℚ[X]) ^ 2 + Polynomial.C (D : ℚ))) =
        {q : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D q.1 q.2.1 q.2.2}.ncard

/-- Elementary squarefree sieve density along the progression `24k + 23` (where `2, 3` never
divide `24k + 23`, so asymptotic density is `∏_{p ≥ 5} (1 - 1/p^2) = 9/π^2 > 1/2`). -/
def H3 : Prop :=
  ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
    K ≤ 2 * ((Finset.Ico K (2 * K)).filter (fun k => Squarefree (24 * k + 23))).card

section Helpers

private def formBox (Y : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc 1 (Nat.sqrt Y)).biUnion fun a =>
    ((Finset.Icc (-(a : ℤ)) (a : ℤ)) ×ˢ
      (Finset.Icc (a : ℤ) ((Y / (3 * a) : ℕ) : ℤ))).image fun bc => ((a : ℤ), bc.1, bc.2)

private lemma mem_formBox_of_isReduced {Y D : ℕ} (hDpos : 1 ≤ D) (hDY : D ≤ Y)
    {q : ℤ × ℤ × ℤ} (hq : PartitionParity.IsReducedForm D q.1 q.2.1 q.2.2) :
    q ∈ formBox Y := by
  rcases q with ⟨a, b, c⟩
  change PartitionParity.IsReducedForm D a b c at hq
  rcases hq with ⟨hdisc, hba, hac, _, _⟩
  have hb_bounds : -a ≤ b ∧ b ≤ a := abs_le.mp hba
  have ha1 : 1 ≤ a := by
    by_contra hle
    have ha0 : a = 0 ∧ b = 0 := by omega
    rcases ha0 with ⟨rfl, rfl⟩
    omega
  have hb2 : b ^ 2 ≤ a ^ 2 := by
    rw [sq_le_sq, abs_of_pos (by omega : (0 : ℤ) < a)]
    exact hba
  have hac_mul : a ^ 2 ≤ a * c := by nlinarith
  have h3ac : 3 * a * c ≤ (D : ℤ) := by nlinarith
  have h3a2 : 3 * a ^ 2 ≤ (Y : ℤ) := by nlinarith
  let an : ℕ := a.toNat
  have han_eq : (an : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have han1 : 1 ≤ an := by omega
  have han_sq : an ^ 2 ≤ Y := by
    have : (an ^ 2 : ℤ) ≤ (Y : ℤ) := by nlinarith
    exact_mod_cast this
  have han_sqrt : an ≤ Nat.sqrt Y := Nat.le_sqrt.mpr (by simpa [sq] using han_sq)
  have hc_bound : c ≤ ((Y / (3 * an) : ℕ) : ℤ) := by
    have hcn_nonneg : 0 ≤ c := by omega
    let cn : ℕ := c.toNat
    have hcn_eq : (cn : ℤ) = c := Int.toNat_of_nonneg hcn_nonneg
    have hmul_nat : (3 * an) * cn ≤ Y := by
      have : ((3 * an * cn : ℕ) : ℤ) ≤ (Y : ℤ) := by
        push_cast
        nlinarith
      exact_mod_cast this
    have hdiv : cn ≤ Y / (3 * an) := Nat.le_div_iff_mul_le (by omega) |>.mpr (by linarith)
    have hdiv_z : (cn : ℤ) ≤ ((Y / (3 * an) : ℕ) : ℤ) := by exact_mod_cast hdiv
    linarith
  unfold formBox
  rw [Finset.mem_biUnion]
  refine ⟨an, Finset.mem_Icc.mpr ⟨han1, han_sqrt⟩, ?_⟩
  rw [Finset.mem_image]
  refine ⟨(b, c), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩, ?_⟩
  · rw [han_eq]; exact hb_bounds
  · rw [han_eq]; exact ⟨hac, hc_bound⟩
  · simp [han_eq]

private lemma card_formBox_le (Y : ℕ) : (formBox Y).card ≤ Nat.sqrt Y * Y := by
  unfold formBox
  refine le_trans Finset.card_biUnion_le ?_
  have hterm : ∀ a ∈ Finset.Icc 1 (Nat.sqrt Y),
      (((Finset.Icc (-(a : ℤ)) (a : ℤ)) ×ˢ
        (Finset.Icc (a : ℤ) ((Y / (3 * a) : ℕ) : ℤ))).image
          fun bc : ℤ × ℤ => ((a : ℤ), bc.1, bc.2)).card ≤ Y := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    refine le_trans Finset.card_image_le ?_
    rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
    have hb_card : ((a : ℤ) + 1 - -(a : ℤ)).toNat ≤ 3 * a := Int.toNat_le.mpr (by omega)
    have hc_card : (((Y / (3 * a) : ℕ) : ℤ) + 1 - (a : ℤ)).toNat ≤ Y / (3 * a) :=
      Int.toNat_le.mpr (by omega)
    exact le_trans (Nat.mul_le_mul hb_card hc_card) (Nat.mul_div_le Y (3 * a))
  refine le_trans (Finset.sum_le_sum hterm) ?_
  simp [Nat.card_Icc]

private lemma sum_reducedForms_le (K : ℕ) (_hK : 1 ≤ K) :
    ∑ k ∈ Finset.Ico K (2 * K),
      {q : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm (24 * k + 23) q.1 q.2.1 q.2.2}.ncard ≤
        Nat.sqrt (71 * K) * (71 * K) := by
  let Y := 71 * K
  let F (k : ℕ) : Finset (ℤ × ℤ × ℤ) :=
    (formBox Y).filter fun q => PartitionParity.IsReducedForm (24 * k + 23) q.1 q.2.1 q.2.2
  have hncard : ∀ k ∈ Finset.Ico K (2 * K),
      {q : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm (24 * k + 23) q.1 q.2.1 q.2.2}.ncard =
        (F k).card := by
    intro k hk
    have hk_hi : k < 2 * K := (Finset.mem_Ico.mp hk).2
    have hset : {q : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm (24 * k + 23) q.1 q.2.1 q.2.2} =
        ((F k : Finset (ℤ × ℤ × ℤ)) : Set (ℤ × ℤ × ℤ)) := by
      ext q
      simp only [F, Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun h => ⟨mem_formBox_of_isReduced (by omega) (by omega) h, h⟩, fun h => h.2⟩
    rw [hset, Set.ncard_coe_finset]
  rw [Finset.sum_congr rfl hncard]
  have hdisj : Set.PairwiseDisjoint (Finset.Ico K (2 * K) : Set ℕ) F := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq1 hq2
    have hd1 := (Finset.mem_filter.mp hq1).2.1
    have hd2 := (Finset.mem_filter.mp hq2).2.1
    have hneg : -((24 * k₁ + 23 : ℕ) : ℤ) = -((24 * k₂ + 23 : ℕ) : ℤ) := hd1.symm.trans hd2
    have hnat : 24 * k₁ + 23 = 24 * k₂ + 23 := by exact_mod_cast neg_inj.mp hneg
    exact hne (by omega)
  rw [← Finset.card_biUnion hdisj]
  have hsub : (Finset.Ico K (2 * K)).biUnion F ⊆ formBox Y := by
    intro q hq
    obtain ⟨k, _, hqk⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp hqk).1
  exact le_trans (Finset.card_le_card hsub) (card_formBox_le Y)

private lemma coprime_six_dvd_24 {D m : ℕ} (hD : D % 24 = 23) (hm : m.Coprime 6) :
    0 < m ∧ 24 ∣ D * m ^ 2 + 1 := by
  have hm0 : 0 < m := by
    by_contra h0
    have hm_zero : m = 0 := by omega
    subst hm_zero
    simp at hm
  have hm2 : ¬ (2 ∣ m) := by
    intro h2
    have hg : 2 ∣ Nat.gcd m 6 := Nat.dvd_gcd h2 (by decide)
    rw [hm] at hg
    omega
  have hm3 : ¬ (3 ∣ m) := by
    intro h3
    have hg : 3 ∣ Nat.gcd m 6 := Nat.dvd_gcd h3 (by decide)
    rw [hm] at hg
    omega
  have hmod24 : m ^ 2 % 24 = 1 := by
    have hr : m % 24 = 1 ∨ m % 24 = 5 ∨ m % 24 = 7 ∨ m % 24 = 11 ∨
              m % 24 = 13 ∨ m % 24 = 17 ∨ m % 24 = 19 ∨ m % 24 = 23 := by omega
    rcases hr with h | h | h | h | h | h | h | h <;> simp [Nat.pow_mod, h]
  refine ⟨hm0, Nat.dvd_of_mod_eq_zero ?_⟩
  rw [Nat.add_mod, Nat.mul_mod, hD, hmod24]

private lemma sqfree_quad_inj {D₁ D₂ m₁ m₂ : ℕ}
    (hsq1 : Squarefree D₁) (hsq2 : Squarefree D₂)
    (hD1 : D₁ % 24 = 23) (hD2 : D₂ % 24 = 23)
    (hm1 : m₁.Coprime 6) (hm2 : m₂.Coprime 6)
    (heq : (D₁ * m₁ ^ 2 + 1) / 24 = (D₂ * m₂ ^ 2 + 1) / 24) : D₁ = D₂ := by
  obtain ⟨hm1_pos, hdvd1⟩ := coprime_six_dvd_24 hD1 hm1
  obtain ⟨hm2_pos, hdvd2⟩ := coprime_six_dvd_24 hD2 hm2
  have hmul1 : 24 * ((D₁ * m₁ ^ 2 + 1) / 24) = D₁ * m₁ ^ 2 + 1 := Nat.mul_div_cancel' hdvd1
  have hmul2 : 24 * ((D₂ * m₂ ^ 2 + 1) / 24) = D₂ * m₂ ^ 2 + 1 := Nat.mul_div_cancel' hdvd2
  have hprod : D₁ * m₁ ^ 2 = D₂ * m₂ ^ 2 := by omega
  have hD1_ne : D₁ ≠ 0 := by omega
  have hD2_ne : D₂ ≠ 0 := by omega
  have hm1_ne : m₁ ^ 2 ≠ 0 := by positivity
  have hm2_ne : m₂ ^ 2 ≠ 0 := by positivity
  apply (Nat.factorization_inj hD1_ne hD2_ne)
  ext p
  have hf := congrArg (fun x : ℕ => x.factorization p) hprod
  rw [Nat.factorization_mul hD1_ne hm1_ne, Nat.factorization_mul hD2_ne hm2_ne,
      Nat.factorization_pow, Nat.factorization_pow] at hf
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hf
  have hle1 : D₁.factorization p ≤ 1 := hsq1.natFactorization_le_one p
  have hle2 : D₂.factorization p ≤ 1 := hsq2.natFactorization_le_one p
  omega

private lemma sqrt_71_mul_le (K : ℕ) : Nat.sqrt (71 * K) ≤ 9 * (Nat.sqrt K + 1) := by
  by_contra hlt
  have hge : 9 * (Nat.sqrt K + 1) + 1 ≤ Nat.sqrt (71 * K) := by omega
  have hsq : (9 * (Nat.sqrt K + 1) + 1) * (9 * (Nat.sqrt K + 1) + 1) ≤ 71 * K :=
    Nat.le_sqrt.mp hge
  have hk : K < (Nat.sqrt K + 1) ^ 2 := Nat.lt_succ_sqrt' K
  nlinarith

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_PartitionParity_bellaiche_green_soundararajan_odd_R1.H1 := by
  intro hono hgauss hdens
  obtain ⟨K₀, hK₀⟩ := hdens
  let B : ℕ := 200000
  let X₀ : ℝ := ((max K₀ 2 + 1) * B : ℕ) ^ 2
  apply IsBigO.of_bound (8 * B : ℝ)
  filter_upwards [eventually_ge_atTop X₀] with X hX
  have hX_nonneg : 0 ≤ X := le_trans (by positivity) hX
  let K : ℕ := ⌊Real.sqrt X / (B : ℝ)⌋₊
  have hle_sqrt : (((max K₀ 2 + 1) * B : ℕ) : ℝ) ≤ Real.sqrt X := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt hX
  have hK_ge_max : max K₀ 2 + 1 ≤ K := by
    refine Nat.le_floor ?_
    have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
    rw [le_div_iff₀ hBpos, ← Nat.cast_mul]
    exact hle_sqrt
  have hK₀_le : K₀ ≤ K := by omega
  have hK1 : 1 ≤ K := by omega
  let S := (Finset.Ico K (2 * K)).filter (fun k => Squarefree (24 * k + 23))
  have hS_card : K ≤ 2 * S.card := hK₀ K hK₀_le
  let hform (k : ℕ) : ℕ :=
    {q : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm (24 * k + 23) q.1 q.2.1 q.2.2}.ncard
  let Mcap : ℕ := 2556 * (Nat.sqrt K + 1)
  let Sgood := S.filter (fun k => hform k ≤ Mcap)
  let Sbad := S.filter (fun k => ¬ hform k ≤ Mcap)
  have hsplit : Sgood.card + Sbad.card = S.card := by
    have hunion : Sgood ∪ Sbad = S := by
      ext k; simp only [Sgood, Sbad, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint Sgood Sbad := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact (Finset.mem_filter.mp hk2).2 (Finset.mem_filter.mp hk1).2
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hbad_sum : Sbad.card * (Mcap + 1) ≤ ∑ k ∈ Finset.Ico K (2 * K), hform k := by
    have h1 : ∑ _k ∈ Sbad, (Mcap + 1) ≤ ∑ k ∈ Sbad, hform k := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_gt := (Finset.mem_filter.mp hk).2
      omega
    rw [Finset.sum_const, smul_eq_mul] at h1
    have hsub : Sbad ⊆ Finset.Ico K (2 * K) :=
      Finset.Subset.trans (Finset.filter_subset _ S) (Finset.filter_subset _ _)
    exact le_trans h1 (Finset.sum_le_sum_of_subset hsub)
  have hsum_top : ∑ k ∈ Finset.Ico K (2 * K), hform k ≤ 639 * (Nat.sqrt K + 1) * K := by
    have hs := sum_reducedForms_le K hK1
    have hsq := sqrt_71_mul_le K
    have : Nat.sqrt (71 * K) * (71 * K) ≤ 9 * (Nat.sqrt K + 1) * (71 * K) :=
      Nat.mul_le_mul_right (71 * K) hsq
    linarith
  have hbad_lt : 4 * Sbad.card < K := by
    have hcomb : Sbad.card * (2556 * (Nat.sqrt K + 1) + 1) ≤ 639 * (Nat.sqrt K + 1) * K :=
      le_trans hbad_sum hsum_top
    nlinarith
  have hgood_card : K ≤ 4 * Sgood.card := by omega
  have hwit : ∀ k ∈ Sgood, ∃ m : ℕ, m.Coprime 6 ∧ m ≤ 12 * Mcap + 2 ∧
      Odd (Nat.partitionNumber (((24 * k + 23) * m ^ 2 + 1) / 24)) := by
    intro k hk
    obtain ⟨hkS, hleM⟩ := Finset.mem_filter.mp hk
    have hsq : Squarefree (24 * k + 23) := (Finset.mem_filter.mp hkS).2
    have hfact : Fact (Irreducible ((Polynomial.X : ℚ[X]) ^ 2 + Polynomial.C ((24 * k + 23 : ℕ) : ℚ))) :=
      ⟨irreducible_X_sq_add_C_of_pos (by positivity)⟩
    obtain ⟨m, hcop, hm_le, hodd⟩ := hono (24 * k + 23) (by omega) hsq (by omega) hfact
    have hcls := hgauss (24 * k + 23) hsq (by omega) hfact
    have hm_le' : m ≤ 12 * Mcap + 2 := by
      calc m ≤ 12 * NumberField.classNumber
              (AdjoinRoot ((Polynomial.X : ℚ[X]) ^ 2 + Polynomial.C ((24 * k + 23 : ℕ) : ℚ))) + 2 := hm_le
        _ = 12 * hform k + 2 := by rw [hcls]
        _ ≤ 12 * Mcap + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 12 hleM) 2
    exact ⟨m, hcop, hm_le', hodd⟩
  choose mfn hm_cop hm_le hm_odd using hwit
  let nfn (k : ℕ) : ℕ := if hk : k ∈ Sgood then ((24 * k + 23) * (mfn k hk) ^ 2 + 1) / 24 else 0
  have hinj : Set.InjOn nfn (Sgood : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hk1' : k₁ ∈ Sgood := hk₁
    have hk2' : k₂ ∈ Sgood := hk₂
    simp only [nfn, dif_pos hk1', dif_pos hk2'] at heq
    have hsq1 : Squarefree (24 * k₁ + 23) := (Finset.mem_filter.mp (Finset.mem_filter.mp hk1').1).2
    have hsq2 : Squarefree (24 * k₂ + 23) := (Finset.mem_filter.mp (Finset.mem_filter.mp hk2').1).2
    have hDeq := sqfree_quad_inj hsq1 hsq2 (by omega) (by omega) (hm_cop k₁ hk1') (hm_cop k₂ hk2') heq
    omega
  let Img := Sgood.image nfn
  have hImg_card : Img.card = Sgood.card := Finset.card_image_of_injOn hinj
  have hImg_sub : (Img : Set ℕ) ⊆ {n : ℕ | (n : ℝ) ≤ X ∧ Odd (Nat.partitionNumber n)} := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    simp only [nfn, dif_pos hk]
    refine ⟨?_, hm_odd k hk⟩
    have hk_hi : k < 2 * K := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1).2
    have hm_b : mfn k hk ≤ 12 * (2556 * (Nat.sqrt K + 1)) + 2 := hm_le k hk
    generalize mfn k hk = mk at hm_b ⊢
    have hm_lin : mk ≤ 31000 * (Nat.sqrt K + 1) := by linarith
    have hD_lin : 24 * k + 23 ≤ 71 * K := by omega
    have hsq_K : (Nat.sqrt K + 1) ^ 2 ≤ 4 * K := by
      have hs1 : Nat.sqrt K * Nat.sqrt K ≤ K := Nat.sqrt_le K
      have hs2 : Nat.sqrt K ≤ K := Nat.sqrt_le_self K
      nlinarith
    have hnum_le : ((24 * k + 23) * mk ^ 2 + 1) / 24 ≤ (B * K) ^ 2 := by
      have hsq_m : mk ^ 2 ≤ 3844000000 * K := by
        have h1 : mk ^ 2 ≤ (31000 * (Nat.sqrt K + 1)) ^ 2 := Nat.pow_le_pow_left hm_lin 2
        nlinarith
      have hprod_le : (24 * k + 23) * mk ^ 2 ≤ (71 * K) * (3844000000 * K) :=
        Nat.mul_le_mul hD_lin hsq_m
      have hprod_le2 : (24 * k + 23) * mk ^ 2 + 1 ≤ 24 * (12000000000 * K ^ 2) := by
        nlinarith
      have hdiv_le : ((24 * k + 23) * mk ^ 2 + 1) / 24 ≤ 12000000000 * K ^ 2 :=
        Nat.div_le_of_le_mul hprod_le2
      have hBK : 12000000000 * K ^ 2 ≤ (B * K) ^ 2 := by
        dsimp [B]
        nlinarith
      exact le_trans hdiv_le hBK
    have hBK_real : (((B * K) ^ 2 : ℕ) : ℝ) ≤ X := by
      have hBK_sqrt : ((B * K : ℕ) : ℝ) ≤ Real.sqrt X := by
        have hfloor : (K : ℝ) ≤ Real.sqrt X / (B : ℝ) := Nat.floor_le (by positivity)
        have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
        have hmul := (le_div_iff₀ hBpos).mp hfloor
        push_cast
        linarith
      have hsq_r : ((B * K : ℕ) : ℝ) ^ 2 ≤ (Real.sqrt X) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hBK_sqrt 2
      rw [Real.sq_sqrt hX_nonneg] at hsq_r
      exact_mod_cast hsq_r
    exact le_trans (by exact_mod_cast hnum_le) hBK_real
  have hfin_set : {n : ℕ | (n : ℝ) ≤ X ∧ Odd (Nat.partitionNumber n)}.Finite := by
    refine (Set.finite_le_nat ⌊X⌋₊).subset fun n hn => ?_
    exact Nat.le_floor hn.1
  have hncard_ge : Sgood.card ≤ {n : ℕ | (n : ℝ) ≤ X ∧ Odd (Nat.partitionNumber n)}.ncard := by
    rw [← hImg_card, ← Set.ncard_coe_finset Img]
    exact Set.ncard_le_ncard hImg_sub hfin_set
  have hsqrt_lt_K : Real.sqrt X ≤ (B : ℝ) * ((K : ℝ) + 1) := by
    have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
    have hlt : Real.sqrt X / (B : ℝ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith [(div_lt_iff₀ hBpos).mp hlt]
  have hKP1 : (K : ℝ) + 1 ≤ 2 * (K : ℝ) := by
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    linarith
  have hK_good_r : (K : ℝ) ≤ 4 * (Sgood.card : ℝ) := by exact_mod_cast hgood_card
  have hgood_ncard_r : (Sgood.card : ℝ) ≤
      ({n : ℕ | (n : ℝ) ≤ X ∧ Odd (Nat.partitionNumber n)}.ncard : ℝ) := by
    exact_mod_cast hncard_ge
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg X), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  nlinarith

end OMA.R_PartitionParity_bellaiche_green_soundararajan_odd_R1_H1_R1
