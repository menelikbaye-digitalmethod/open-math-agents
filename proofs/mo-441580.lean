import OMAStatements.S_mo_441580

/-!
# Counterexample to MathOverflow #441580

We disprove `OMA.S_mo_441580.main` using `p = 3` and the Sylow pro-`3` subgroup
`G = π⁻¹(⟨A mod 3⟩) ≤ SL(2, ℤ_[3])`, where `A = !![0, -1; 1, -1]` has order `3`.
-/

namespace OMA.P_mo_441580

open Matrix Topology Metric Filter
open scoped Manifold ContDiff MatrixGroups

noncomputable section

abbrev SL2Z3 := SL(2, ℤ_[3])

lemma det_matA : det (!![(0 : ℤ_[3]), -1; 1, -1]) = 1 := by
  rw [Matrix.det_fin_two_of]
  norm_num

def matA : SL2Z3 := ⟨!![0, -1; 1, -1], det_matA⟩

lemma matA_pow_three : matA ^ 3 = 1 := by
  rw [pow_succ, pow_succ, pow_one]
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [matA, Matrix.mul_apply, Fin.sum_univ_two]

lemma matA_ne_one : matA ≠ 1 := by
  intro h
  have h00 := congr_arg (fun m : SL2Z3 => (m : Matrix (Fin 2) (Fin 2) ℤ_[3]) 0 0) h
  simp [matA] at h00

lemma continuous_toZModPow (k : ℕ) : Continuous (PadicInt.toZModPow k : ℤ_[3] → ZMod (3 ^ k)) := by
  rw [continuous_discrete_rng]
  intro y
  change IsOpen {x : ℤ_[3] | PadicInt.toZModPow k x = y}
  rw [Metric.isOpen_iff]
  intro x hx
  refine ⟨(3 : ℝ) ^ (-(k : ℤ)), by positivity, fun z hz => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hmem : z - x ∈ Ideal.span {((3 : ℕ) : ℤ_[3]) ^ k} :=
    (PadicInt.norm_le_pow_iff_mem_span_pow (z - x) k).mp hz.le
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at hmem
  exact hmem.trans hx

def redPow (k : ℕ) : SL2Z3 →* SL(2, ZMod (3 ^ k)) :=
  Matrix.SpecialLinearGroup.map (PadicInt.toZModPow k)

lemma continuous_redPow (k : ℕ) : Continuous (redPow k) :=
  (continuous_toZModPow k).specialLinearGroup_map

def C3 : Subgroup SL(2, ZMod (3 ^ 1)) :=
  Subgroup.zpowers (redPow 1 matA)

def S : Subgroup SL2Z3 :=
  C3.comap (redPow 1)

abbrev G : Type := S

lemma mem_S_matA : matA ∈ S := by
  change redPow 1 matA ∈ C3
  exact Subgroup.mem_zpowers _

lemma isOpen_S : IsOpen (S : Set SL2Z3) :=
  (isOpen_discrete (C3 : Set SL(2, ZMod (3 ^ 1)))).preimage (continuous_redPow 1)

lemma isClosed_S : IsClosed (S : Set SL2Z3) :=
  (isClosed_discrete (C3 : Set SL(2, ZMod (3 ^ 1)))).preimage (continuous_redPow 1)

def Gamma (k : ℕ) : Subgroup SL2Z3 :=
  (redPow k).ker

def GammaS (k : ℕ) : Subgroup G :=
  (Gamma k).comap S.subtype

lemma mem_Gamma_iff (k : ℕ) (g : SL2Z3) :
    g ∈ Gamma k ↔
      ∀ i j, (3 : ℤ_[3]) ^ k ∣
        (g : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j - (1 : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j := by
  dsimp only [Gamma, MonoidHom.mem_ker, redPow]
  have h1 : ∀ i j, (1 : Matrix (Fin 2) (Fin 2) (ZMod (3 ^ k))) i j =
      PadicInt.toZModPow k ((1 : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j) := by
    intro i j
    simp only [Matrix.one_apply]
    split_ifs <;> simp [map_one, map_zero]
  constructor
  · intro h i j
    have hij := congr_arg (fun m : SL(2, ZMod (3 ^ k)) =>
      (m : Matrix (Fin 2) (Fin 2) (ZMod (3 ^ k))) i j) h
    change (PadicInt.toZModPow k) ((g : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j) =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod (3 ^ k))) i j at hij
    rw [h1 i j, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      Ideal.mem_span_singleton] at hij
    exact hij
  · intro h
    ext i j
    have hij : (g : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j -
        (1 : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j ∈ Ideal.span {((3 : ℕ) : ℤ_[3]) ^ k} := by
      rw [Ideal.mem_span_singleton]
      exact h i j
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at hij
    change (PadicInt.toZModPow k) ((g : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j) =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod (3 ^ k))) i j
    rw [hij, h1 i j]

lemma mem_Gamma_iff_norm (k : ℕ) (g : SL2Z3) :
    g ∈ Gamma k ↔
      ∀ i j, ‖(g : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j - (1 : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j‖ ≤
        (3 : ℝ) ^ (-(k : ℤ)) := by
  rw [mem_Gamma_iff]
  refine forall₂_congr fun i j => ?_
  rw [← Ideal.mem_span_singleton]
  exact (PadicInt.norm_le_pow_iff_mem_span_pow
    ((g : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j - (1 : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j) k).symm

lemma Gamma_le_Gamma_of_le {m n : ℕ} (h : m ≤ n) : Gamma n ≤ Gamma m := by
  intro g hg
  rw [mem_Gamma_iff] at hg ⊢
  intro i j
  exact (pow_dvd_pow (3 : ℤ_[3]) h).trans (hg i j)

lemma Gamma_one_le_S : Gamma 1 ≤ S := by
  intro g hg
  change redPow 1 g ∈ C3
  have : redPow 1 g = 1 := hg
  rw [this]
  exact C3.one_mem

lemma Gamma_le_S {k : ℕ} (hk : 1 ≤ k) : Gamma k ≤ S :=
  (Gamma_le_Gamma_of_le hk).trans Gamma_one_le_S

lemma isOpen_GammaS (k : ℕ) : IsOpen (GammaS k : Set G) := by
  have h1 : IsOpen (Gamma k : Set SL2Z3) :=
    (isOpen_discrete {(1 : SL(2, ZMod (3 ^ k)))}).preimage (continuous_redPow k)
  exact h1.preimage continuous_subtype_val

lemma isClosed_GammaS (k : ℕ) : IsClosed (GammaS k : Set G) := by
  have h1 : IsClosed (Gamma k : Set SL2Z3) :=
    (isClosed_discrete {(1 : SL(2, ZMod (3 ^ k)))}).preimage (continuous_redPow k)
  exact h1.preimage continuous_subtype_val

lemma GammaS_normal (k : ℕ) : (GammaS k).Normal := by
  have h1 : (Gamma k).Normal := MonoidHom.normal_ker _
  exact Subgroup.Normal.comap h1 S.subtype

lemma GammaS_antitone {m n : ℕ} (h : m ≤ n) : GammaS n ≤ GammaS m :=
  fun _ hg => Gamma_le_Gamma_of_le h hg

/-! ### Part 1: `G` is a pro-`3` group -/

lemma mat_pow_three_pow_eq_one {k : ℕ} (M : Matrix (Fin 2) (Fin 2) (ZMod (3 ^ k)))
    (hM : ∃ B : Matrix (Fin 2) (Fin 2) (ZMod (3 ^ k)), M = 1 + (3 : ℕ) • B) :
    M ^ (3 ^ k) = 1 := by
  have step : ∀ r : ℕ, 1 ≤ r →
      ∀ B : Matrix (Fin 2) (Fin 2) (ZMod (3 ^ k)),
        ∃ B' : Matrix (Fin 2) (Fin 2) (ZMod (3 ^ k)),
          (1 + (3 ^ r : ℕ) • B) ^ 3 = 1 + (3 ^ (r + 1) : ℕ) • B' := by
    intro r hr B
    refine ⟨B + (3 ^ r : ℕ) • (B ^ 2) + (3 ^ (2 * r - 1) : ℕ) • (B ^ 3), ?_⟩
    have hpow : (1 + (3 ^ r : ℕ) • B) ^ 3 =
        1 + (3 * 3 ^ r : ℕ) • B + (3 * (3 ^ r) ^ 2 : ℕ) • B ^ 2 + ((3 ^ r) ^ 3 : ℕ) • B ^ 3 := by
      have h3n (c : ℕ) (M : Matrix (Fin 2) (Fin 2) (ZMod (3 ^ k))) :
          (3 * c) • M = c • M + c • M + c • M := by
        have h3c : 3 * c = c + c + c := by omega
        rw [h3c, add_smul, add_smul]
      rw [pow_three]
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
        smul_add, smul_smul, pow_two, pow_three]
      simp only [h3n]
      simp only [mul_assoc]
      abel
    rw [hpow]
    have h1 : 3 * 3 ^ r = 3 ^ (r + 1) := by ring
    have h2 : 3 * (3 ^ r) ^ 2 = 3 ^ (r + 1) * 3 ^ r := by ring
    have h3 : (3 ^ r) ^ 3 = 3 ^ (r + 1) * 3 ^ (2 * r - 1) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [h1, h2, h3]
    simp only [smul_add, smul_smul, add_assoc]
  have main_ind : ∀ m : ℕ, ∃ B' : Matrix (Fin 2) (Fin 2) (ZMod (3 ^ k)),
      M ^ (3 ^ m) = 1 + (3 ^ (m + 1) : ℕ) • B' := by
    intro m
    induction m with
    | zero => simpa using hM
    | succ m ih =>
      obtain ⟨Bm, hBm⟩ := ih
      obtain ⟨Bm1, hBm1⟩ := step (m + 1) (by omega) Bm
      refine ⟨Bm1, ?_⟩
      rw [pow_succ, pow_mul, hBm, hBm1]
  obtain ⟨B', hB'⟩ := main_ind k
  rw [hB']
  have hzero : (3 ^ (k + 1) : ℕ) • B' = 0 := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.zero_apply, nsmul_eq_mul]
    have hdvd : (3 ^ k : ℕ) ∣ (3 ^ (k + 1) : ℕ) := pow_dvd_pow 3 (Nat.le_succ k)
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]
  rw [hzero, add_zero]

lemma GammaS_index_pow_three (k : ℕ) : ∃ m : ℕ, (GammaS k).index = 3 ^ m := by
  let f : G →* SL(2, ZMod (3 ^ k)) := (redPow k).comp S.subtype
  have hker : f.ker = GammaS k := rfl
  let Q := f.range
  letI : Fintype Q := Fintype.ofFinite Q
  have hQ_pow : ∀ q : Q, q ^ (3 ^ (k + 1)) = 1 := by
    rintro ⟨q, g, rfl⟩
    ext1
    change (redPow k (g : SL2Z3)) ^ (3 ^ (k + 1)) = 1
    have hgS : (g : SL2Z3) ∈ S := g.2
    have hred1 : redPow 1 (g : SL2Z3) ∈ C3 := hgS
    have h3_1 : (redPow 1 (g : SL2Z3)) ^ 3 = 1 := by
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hred1
      rw [← hn, ← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
        ← map_pow, matA_pow_three, map_one, _root_.one_zpow]
    have hg3 : (g : SL2Z3) ^ 3 ∈ Gamma 1 := by
      change redPow 1 ((g : SL2Z3) ^ 3) = 1
      rw [map_pow, h3_1]
    rw [pow_succ', pow_mul, ← map_pow]
    have hmat : ∃ B : Matrix (Fin 2) (Fin 2) (ZMod (3 ^ k)),
        ((redPow k ((g : SL2Z3) ^ 3) : SL(2, ZMod (3 ^ k))) :
          Matrix (Fin 2) (Fin 2) (ZMod (3 ^ k))) = 1 + (3 : ℕ) • B := by
      have hdiv := (mem_Gamma_iff 1 ((g : SL2Z3) ^ 3)).mp hg3
      choose B_int hB_int using hdiv
      refine ⟨Matrix.of (fun i j => PadicInt.toZModPow k (B_int i j)), ?_⟩
      ext i j
      have hij := hB_int i j
      have h1 : (((g : SL2Z3) ^ 3 : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j =
          (1 : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j + (3 : ℤ_[3]) * B_int i j := by
        rw [pow_one, sub_eq_iff_eq_add, add_comm] at hij
        exact hij
      simp only [redPow, SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
        Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply]
      rw [h1, map_add, map_mul, map_ofNat, nsmul_eq_mul]
      simp only [Matrix.one_apply]
      split_ifs <;> simp [map_one, map_zero]
    have hMpow := mat_pow_three_pow_eq_one _ hmat
    ext i j
    exact congr_fun (congr_fun hMpow i) j
  have hPGroup : IsPGroup 3 Q := by
    rw [IsPGroup.iff_card]
    have h_all_primes : ∀ r : ℕ, r.Prime → r ∣ Fintype.card Q → r = 3 := by
      intro r hr hd
      haveI : Fact r.Prime := ⟨hr⟩
      obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card r hd
      have hdvd : r ∣ 3 ^ (k + 1) := hq ▸ orderOf_dvd_of_pow_eq_one (hQ_pow q)
      exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow hdvd)
    by_contra hnot
    have hne : Fintype.card Q ≠ 0 := Fintype.card_ne_zero
    have hfactors : ∃ r ∈ (Fintype.card Q).primeFactors, r ≠ 3 := by
      by_contra hall
      push Not at hall
      apply hnot
      refine ⟨(Fintype.card Q).factorization 3, ?_⟩
      rw [Nat.card_eq_fintype_card]
      nth_rw 1 [Nat.prod_primeFactors_pow_factorization hne]
      rw [Finset.prod_eq_single 3]
      · intro p hp hp3
        exact absurd (hall p hp) hp3
      · intro h3
        rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at h3
        rw [h3, pow_zero]
    obtain ⟨r, hr_mem, hr3⟩ := hfactors
    exact hr3 (h_all_primes r (Nat.prime_of_mem_primeFactors hr_mem) (Nat.dvd_of_mem_primeFactors hr_mem))
  rw [IsPGroup.iff_card] at hPGroup
  obtain ⟨m, hm⟩ := hPGroup
  refine ⟨m, ?_⟩
  rw [← hker, Subgroup.index_eq_card,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, hm]

lemma exists_GammaS_le_of_isOpen (N : Subgroup G) (hN : IsOpen (N : Set G)) :
    ∃ k : ℕ, 1 ≤ k ∧ GammaS k ≤ N := by
  have h1_nhds : (N : Set G) ∈ 𝓝 (1 : G) := hN.mem_nhds N.one_mem
  have h_ind : Topology.IsInducing (fun g : G => ((g : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3])) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.comp .subtypeVal
  rw [h_ind.nhds_eq_comap, Filter.mem_comap] at h1_nhds
  obtain ⟨U, hU_nhds, hUN⟩ := h1_nhds
  let U_pi : Set (Fin 2 → Fin 2 → ℤ_[3]) := U
  let I_pi : Fin 2 → Fin 2 → ℤ_[3] := (1 : Matrix (Fin 2) (Fin 2) ℤ_[3])
  have hU_pi : U_pi ∈ 𝓝 I_pi := hU_nhds
  rw [nhds_pi, Filter.mem_pi] at hU_pi
  obtain ⟨_, _, t, ht, htU⟩ := hU_pi
  have hrow : ∀ i : Fin 2, ∃ ε > 0,
      ∀ y : Fin 2 → ℤ_[3],
        (∀ j : Fin 2, ‖y j - I_pi i j‖ < ε) → y ∈ t i := by
    intro i
    have hti := ht i
    rw [nhds_pi, Filter.mem_pi] at hti
    obtain ⟨_, _, s, hs, hs_sub⟩ := hti
    choose ε hε hball using fun j => Metric.mem_nhds_iff.mp (hs j)
    refine ⟨min (ε 0) (ε 1), lt_min (hε 0) (hε 1), fun y hy => hs_sub fun j _ => ?_⟩
    apply hball j
    rw [Metric.mem_ball, dist_eq_norm]
    fin_cases j
    · exact (hy 0).trans_le (min_le_left _ _)
    · exact (hy 1).trans_le (min_le_right _ _)
  choose ε hε hrow_ball using hrow
  let ε0 := min (ε 0) (ε 1)
  have hε0 : 0 < ε0 := lt_min (hε 0) (hε 1)
  obtain ⟨k0, hk0⟩ := PadicInt.exists_pow_neg_lt 3 hε0
  let k := max k0 1
  have hk1 : 1 ≤ k := le_max_right _ _
  have hk_lt : (3 : ℝ) ^ (-(k : ℤ)) < ε0 := by
    have hk0_le : k0 ≤ k := le_max_left _ _
    calc (3 : ℝ) ^ (-(k : ℤ)) ≤ (3 : ℝ) ^ (-(k0 : ℤ)) := by
          gcongr
          norm_num
      _ < ε0 := hk0
  refine ⟨k, hk1, fun g hg => hUN <| htU fun i _ => hrow_ball i _ fun j => ?_⟩
  have hnorm := (mem_Gamma_iff_norm k (g : SL2Z3)).mp hg i j
  refine hnorm.trans_lt (hk_lt.trans_le ?_)
  fin_cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

lemma isProPGroup_G : OMA.S_mo_441580.IsProPGroup 3 G := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : CompactSpace (Matrix (Fin 2) (Fin 2) ℤ_[3]) :=
      inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → ℤ_[3]))
    have : CompactSpace SL2Z3 := by
      rw [← isCompact_univ_iff]
      refine Matrix.SpecialLinearGroup.isClosedEmbedding_val.isCompact_iff.mpr ?_
      have hrange : IsCompact (Set.range (Subtype.val : SL2Z3 → Matrix (Fin 2) (Fin 2) ℤ_[3])) :=
        isCompact_univ.of_isClosed_subset
          Matrix.SpecialLinearGroup.isClosedEmbedding_val.isClosed_range (Set.subset_univ _)
      rw [← Set.image_univ] at hrange
      exact hrange
    exact isCompact_iff_compactSpace.mp isClosed_S.isCompact
  · infer_instance
  · have : TotallyDisconnectedSpace (Matrix (Fin 2) (Fin 2) ℤ_[3]) :=
      inferInstanceAs (TotallyDisconnectedSpace (Fin 2 → Fin 2 → ℤ_[3]))
    have : TotallyDisconnectedSpace SL2Z3 := Subtype.totallyDisconnectedSpace
    exact Subtype.totallyDisconnectedSpace
  · intro N hN_open _
    obtain ⟨k, _, hk_le⟩ := exists_GammaS_le_of_isOpen N hN_open
    obtain ⟨m, hm⟩ := GammaS_index_pow_three k
    have h_dvd : N.index ∣ 3 ^ m := hm ▸ Subgroup.index_dvd_of_le hk_le
    obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp h_dvd
    exact ⟨r, hr⟩

/-! ### Part 2: `G` is just-infinite and insoluble -/

def unipPlus (z : ℤ_[3]) : SL2Z3 :=
  ⟨!![1, z; 0, 1], by rw [Matrix.det_fin_two_of]; ring⟩

def unipMinus (z : ℤ_[3]) : SL2Z3 :=
  ⟨!![1, 0; z, 1], by rw [Matrix.det_fin_two_of]; ring⟩

lemma unipPlus_mem_Gamma (k : ℕ) (z : ℤ_[3]) (hz : (3 : ℤ_[3]) ^ k ∣ z) :
    unipPlus z ∈ Gamma k := by
  rw [mem_Gamma_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [unipPlus, hz]

lemma unipMinus_mem_Gamma (k : ℕ) (z : ℤ_[3]) (hz : (3 : ℤ_[3]) ^ k ∣ z) :
    unipMinus z ∈ Gamma k := by
  rw [mem_Gamma_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [unipMinus, hz]

def ePlusS : G := ⟨unipPlus 3, Gamma_one_le_S (unipPlus_mem_Gamma 1 3 dvd_rfl)⟩
def eMinusS : G := ⟨unipMinus 3, Gamma_one_le_S (unipMinus_mem_Gamma 1 3 dvd_rfl)⟩

lemma ePlusS_mem_GammaS : ePlusS ∈ GammaS 1 := unipPlus_mem_Gamma 1 3 dvd_rfl
lemma eMinusS_mem_GammaS : eMinusS ∈ GammaS 1 := unipMinus_mem_Gamma 1 3 dvd_rfl

lemma infinite_G : Infinite G := by
  refine Infinite.of_injective (fun n : ℕ =>
    (⟨unipPlus (3 * (n : ℤ_[3])),
      Gamma_one_le_S (unipPlus_mem_Gamma 1 _ (dvd_mul_right _ _))⟩ : G)) ?_
  intro a b h
  have h01 := congr_arg (fun g : G => ((g : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) 0 1) h
  simp only [unipPlus, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  have h3 : (3 : ℤ_[3]) ≠ 0 := by norm_num
  exact Nat.cast_injective (mul_left_cancel₀ h3 h01)

lemma inf_GammaS_ne_bot (N : Subgroup G) (hN_norm : N.Normal) (hN_ne : N ≠ ⊥) :
    N ⊓ GammaS 1 ≠ ⊥ := by
  intro hbot
  have ⟨g, hgN, hg1⟩ : ∃ g : G, g ∈ N ∧ g ≠ 1 := by
    by_contra! h
    exact hN_ne (eq_bot_iff.mpr fun x hx => h x hx)
  have hcomm : ∀ h ∈ GammaS 1, g * h = h * g := by
    intro h hh
    have h1 : g * h * g⁻¹ * h⁻¹ ∈ N := by
      have : g * (h * g⁻¹ * h⁻¹) ∈ N := N.mul_mem hgN (hN_norm.conj_mem _ (N.inv_mem hgN) h)
      simpa [mul_assoc] using this
    have h2 : g * h * g⁻¹ * h⁻¹ ∈ GammaS 1 :=
      (GammaS 1).mul_mem ((GammaS_normal 1).conj_mem _ hh g) ((GammaS 1).inv_mem hh)
    have hmem : g * h * g⁻¹ * h⁻¹ ∈ N ⊓ GammaS 1 := ⟨h1, h2⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    calc g * h = (g * h * g⁻¹ * h⁻¹) * (h * g) := by group
      _ = h * g := by rw [hmem, one_mul]
  have hE1 := congr_arg (fun x : G => ((x : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]))
    (hcomm ePlusS ePlusS_mem_GammaS)
  have hE2 := congr_arg (fun x : G => ((x : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]))
    (hcomm eMinusS eMinusS_mem_GammaS)
  let M : Matrix (Fin 2) (Fin 2) ℤ_[3] := (g : SL2Z3)
  have h3 : (3 : ℤ_[3]) ≠ 0 := by norm_num
  have hc0 : M 1 0 = 0 := by
    have h00 := congr_fun (congr_fun hE1 0) 0
    simp only [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at h00
    change (M * ((ePlusS : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3])) 0 0 =
      (((ePlusS : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) * M) 0 0 at h00
    simp [ePlusS, unipPlus, Matrix.mul_apply, Fin.sum_univ_two] at h00
    exact h00
  have ha_eq_d : M 0 0 = M 1 1 := by
    have h01 := congr_fun (congr_fun hE1 0) 1
    simp only [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at h01
    change (M * ((ePlusS : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3])) 0 1 =
      (((ePlusS : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) * M) 0 1 at h01
    simp [ePlusS, unipPlus, Matrix.mul_apply, Fin.sum_univ_two] at h01
    have : 3 * (M 0 0 - M 1 1) = 0 := by linear_combination h01
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h3)
  have hb0 : M 0 1 = 0 := by
    have h00 := congr_fun (congr_fun hE2 0) 0
    simp only [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at h00
    change (M * ((eMinusS : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3])) 0 0 =
      (((eMinusS : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) * M) 0 0 at h00
    simp [eMinusS, unipMinus, Matrix.mul_apply, Fin.sum_univ_two] at h00
    exact h00
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    rw [← Matrix.det_fin_two M]
    exact (g : SL2Z3).2
  rw [hc0, hb0, ← ha_eq_d] at hdet
  have hsq : M 0 0 ^ 2 = 1 := by linear_combination hdet
  rcases sq_eq_one_iff.mp hsq with ha1 | ha_neg1
  · apply hg1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, ha1, ← ha_eq_d, hb0, hc0]
  · let negI : SL2Z3 := ⟨!![-1, 0; 0, -1], by rw [Matrix.det_fin_two_of]; norm_num⟩
    have hg_neg : (g : SL2Z3) = negI := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M, negI, ha_neg1, ← ha_eq_d, hb0, hc0]
    have hgS : (g : SL2Z3) ∈ S := g.2
    have hred1 : redPow 1 (g : SL2Z3) ∈ C3 := hgS
    have h3_1 : (redPow 1 (g : SL2Z3)) ^ 3 = 1 := by
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hred1
      rw [← hn, ← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
        ← map_pow, matA_pow_three, map_one, _root_.one_zpow]
    have hnegI3 : negI ^ 3 = negI := by
      rw [pow_succ, pow_succ, pow_one]
      ext i j
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
      fin_cases i <;> fin_cases j <;>
        simp [negI, Matrix.mul_apply, Fin.sum_univ_two]
    have hg3 : (g : SL2Z3) ^ 3 = (g : SL2Z3) := by rw [hg_neg, hnegI3]
    have hg_mem_G1 : (g : SL2Z3) ∈ Gamma 1 := by
      change redPow 1 (g : SL2Z3) = 1
      rw [← hg3, map_pow, h3_1]
    have h00 := (mem_Gamma_iff 1 (g : SL2Z3)).mp hg_mem_G1 0 0
    rw [hg_neg] at h00
    simp only [negI, Matrix.of_apply, Matrix.cons_val_zero, Matrix.one_apply, ite_true] at h00
    have hm : (-2 : ℤ_[3]) ∈ Ideal.span {((3 : ℕ) : ℤ_[3]) ^ 1} := by
      rw [Ideal.mem_span_singleton]
      simpa [show (-1 : ℤ_[3]) - 1 = -2 by norm_num] using h00
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_neg, map_ofNat] at hm
    revert hm; decide

def Y1 : Matrix (Fin 2) (Fin 2) ℤ_[3] := !![0, 1; 0, 0]
def Y2 : Matrix (Fin 2) (Fin 2) ℤ_[3] := !![0, 0; 1, 0]
def Y3 : Matrix (Fin 2) (Fin 2) ℤ_[3] := !![1, 0; 0, -1]

def IsApprox (m : ℕ) (g : G) (Y : Matrix (Fin 2) (Fin 2) ℤ_[3]) : Prop :=
  ∃ W : Matrix (Fin 2) (Fin 2) ℤ_[3],
    ((g : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) =
      1 + (3 : ℤ_[3]) ^ m • Y + (3 : ℤ_[3]) ^ (m + 1) • W

lemma isApprox_mem_GammaS {m : ℕ} {g : G} {Y : Matrix (Fin 2) (Fin 2) ℤ_[3]}
    (h : IsApprox m g Y) : g ∈ GammaS m := by
  obtain ⟨W, hW⟩ := h
  rw [GammaS, Subgroup.mem_comap, mem_Gamma_iff]
  intro i j
  change (3 : ℤ_[3]) ^ m ∣ ((g : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j -
    (1 : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j
  rw [hW]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [add_assoc, add_sub_cancel_left]
  exact dvd_add (dvd_mul_right _ _)
    (dvd_trans (pow_dvd_pow (3 : ℤ_[3]) (Nat.le_succ m)) (dvd_mul_right _ _))

lemma isApprox_congr {m : ℕ} {g : G} {X Y : Matrix (Fin 2) (Fin 2) ℤ_[3]}
    (h : IsApprox m g X) (hdiv : ∀ i j, (3 : ℤ_[3]) ∣ X i j - Y i j) :
    IsApprox m g Y := by
  obtain ⟨W, hW⟩ := h
  choose Q hQ using hdiv
  refine ⟨W + Matrix.of Q, ?_⟩
  rw [hW]
  ext i j
  have hij := hQ i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  rw [pow_succ (3 : ℤ_[3]) m]
  linear_combination (3 : ℤ_[3]) ^ m * hij

lemma isApprox_ePlusS : IsApprox 1 ePlusS Y1 := by
  refine ⟨0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ePlusS, unipPlus, Y1]

lemma isApprox_eMinusS : IsApprox 1 eMinusS Y2 := by
  refine ⟨0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eMinusS, unipMinus, Y2]

lemma isApprox_mul {m : ℕ} (hm : 1 ≤ m) {u v : G} {X Y : Matrix (Fin 2) (Fin 2) ℤ_[3]}
    (hu : IsApprox m u X) (hv : IsApprox m v Y) :
    IsApprox m (u * v) (X + Y) := by
  obtain ⟨Wu, hWu⟩ := hu
  obtain ⟨Wv, hWv⟩ := hv
  let A := X + (3 : ℤ_[3]) • Wu
  let B := Y + (3 : ℤ_[3]) • Wv
  refine ⟨Wu + Wv + (3 : ℤ_[3]) ^ (m - 1) • (A * B), ?_⟩
  have hU : ((u : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) = 1 + (3 : ℤ_[3]) ^ m • A := by
    rw [hWu]; simp only [A, smul_add, smul_smul, ← pow_succ]; abel
  have hV : ((v : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) = 1 + (3 : ℤ_[3]) ^ m • B := by
    rw [hWv]; simp only [B, smul_add, smul_smul, ← pow_succ]; abel
  have hmul : ((u * v : G) : Matrix (Fin 2) (Fin 2) ℤ_[3]) =
      (1 + (3 : ℤ_[3]) ^ m • A) * (1 + (3 : ℤ_[3]) ^ m • B) := by
    rw [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hU, hV]
  have hmm : (3 : ℤ_[3]) ^ m * (3 : ℤ_[3]) ^ m = (3 : ℤ_[3]) ^ (m + 1) * (3 : ℤ_[3]) ^ (m - 1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hexp : (1 + (3 : ℤ_[3]) ^ m • A) * (1 + (3 : ℤ_[3]) ^ m • B) =
      1 + (3 : ℤ_[3]) ^ m • A + (3 : ℤ_[3]) ^ m • B +
        ((3 : ℤ_[3]) ^ (m + 1) * (3 : ℤ_[3]) ^ (m - 1)) • (A * B) := by
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_smul, hmm]
    abel
  have hA : (3 : ℤ_[3]) ^ m • A = (3 : ℤ_[3]) ^ m • X + (3 : ℤ_[3]) ^ (m + 1) • Wu := by
    simp only [A, smul_add, smul_smul, ← pow_succ]
  have hB : (3 : ℤ_[3]) ^ m • B = (3 : ℤ_[3]) ^ m • Y + (3 : ℤ_[3]) ^ (m + 1) • Wv := by
    simp only [B, smul_add, smul_smul, ← pow_succ]
  rw [hmul, hexp, hA, hB]
  simp only [smul_add, smul_smul]
  abel

lemma isApprox_pow {m : ℕ} (hm : 1 ≤ m) {u : G} {X : Matrix (Fin 2) (Fin 2) ℤ_[3]}
    (hu : IsApprox m u X) (c : ℕ) :
    IsApprox m (u ^ c) ((c : ℤ_[3]) • X) := by
  induction c with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ c ih =>
    rw [pow_succ]
    have hadd : ((c + 1 : ℕ) : ℤ_[3]) • X = (c : ℤ_[3]) • X + X := by
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    rw [hadd]
    exact isApprox_mul hm ih hu

lemma isApprox_pow_three {m : ℕ} (hm : 1 ≤ m) {u : G} {Y : Matrix (Fin 2) (Fin 2) ℤ_[3]}
    (hu : IsApprox m u Y) :
    IsApprox (m + 1) (u ^ 3) Y := by
  obtain ⟨W, hW⟩ := hu
  let Z : Matrix (Fin 2) (Fin 2) ℤ_[3] := Y + (3 : ℤ_[3]) • W
  have hZ : ((u : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) = 1 + (3 : ℤ_[3]) ^ m • Z := by
    rw [hW]; simp only [Z, smul_add, smul_smul, ← pow_succ]; abel
  have hpow : ((u ^ 3 : G) : Matrix (Fin 2) (Fin 2) ℤ_[3]) = (1 + (3 : ℤ_[3]) ^ m • Z) ^ 3 := by
    have : ((u ^ 3 : G) : Matrix (Fin 2) (Fin 2) ℤ_[3]) =
        ((u : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) ^ 3 := by
      simp [pow_three]
    rw [this, hZ]
  refine ⟨W + (3 : ℤ_[3]) ^ (m - 1) • Z ^ 2 + (3 : ℤ_[3]) ^ (2 * m - 2) • Z ^ 3, ?_⟩
  rw [hpow, pow_three]
  have h2 : (3 : ℤ_[3]) ^ m * (3 : ℤ_[3]) ^ m * 3 =
      (3 : ℤ_[3]) ^ (m + 2) * (3 : ℤ_[3]) ^ (m - 1) := by
    rw [← pow_add, ← pow_succ, ← pow_add]; congr 1; omega
  have h3 : (3 : ℤ_[3]) ^ m * ((3 : ℤ_[3]) ^ m * (3 : ℤ_[3]) ^ m) =
      (3 : ℤ_[3]) ^ (m + 2) * (3 : ℤ_[3]) ^ (2 * m - 2) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have h3s (M : Matrix (Fin 2) (Fin 2) ℤ_[3]) : (3 : ℤ_[3]) • M = M + M + M := by
    rw [show (3 : ℤ_[3]) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  have h3sm (c : ℤ_[3]) (M : Matrix (Fin 2) (Fin 2) ℤ_[3]) :
      ((3 : ℤ_[3]) * c) • M = c • M + c • M + c • M := by
    rw [← smul_smul, h3s]
  have hid : (1 + (3 : ℤ_[3]) ^ m • Z) * ((1 + (3 : ℤ_[3]) ^ m • Z) * (1 + (3 : ℤ_[3]) ^ m • Z)) =
      1 + (3 : ℤ_[3]) • ((3 : ℤ_[3]) ^ m • Z) +
        (3 : ℤ_[3]) • (((3 : ℤ_[3]) ^ m * (3 : ℤ_[3]) ^ m) • (Z * Z)) +
        ((3 : ℤ_[3]) ^ m * ((3 : ℤ_[3]) ^ m * (3 : ℤ_[3]) ^ m)) • (Z * (Z * Z)) := by
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_smul, h3sm]
    rw [mul_assoc ((3 : ℤ_[3]) ^ m) ((3 : ℤ_[3]) ^ m) ((3 : ℤ_[3]) ^ m)]
    abel
  have hmul2 : (3 : ℤ_[3]) * ((3 : ℤ_[3]) ^ m * (3 : ℤ_[3]) ^ m) =
      (3 : ℤ_[3]) ^ (m + 2) * (3 : ℤ_[3]) ^ (m - 1) := by
    rw [mul_comm]; exact h2
  have hZ' : (3 : ℤ_[3]) ^ (m + 1) • Z =
      (3 : ℤ_[3]) ^ (m + 1) • Y + (3 : ℤ_[3]) ^ (m + 2) • W := by
    simp only [Z, smul_add, smul_smul, ← pow_succ]
  rw [hid]
  simp only [smul_smul, hmul2, h3, pow_two, pow_three, smul_add]
  rw [mul_comm (3 : ℤ_[3]) ((3 : ℤ_[3]) ^ m), ← pow_succ, hZ']
  abel

lemma isApprox_pow_three_pow {m : ℕ} (hm : 1 ≤ m) {u : G} {Y : Matrix (Fin 2) (Fin 2) ℤ_[3]}
    (hu : IsApprox m u Y) (d : ℕ) :
    IsApprox (m + d) (u ^ (3 ^ d)) Y := by
  induction d with
  | zero => simpa using hu
  | succ d ih =>
    rw [pow_succ, pow_mul, ← add_assoc]
    exact isApprox_pow_three (by omega) ih

lemma isApprox_comm {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) {u v : G}
    {X Y : Matrix (Fin 2) (Fin 2) ℤ_[3]}
    (hu : IsApprox k u X) (hv : IsApprox r v Y) :
    IsApprox (k + r) (u * v * u⁻¹ * v⁻¹) (X * Y - Y * X) := by
  obtain ⟨Xu, hXu⟩ := hu
  obtain ⟨Yv, hYv⟩ := hv
  have hu_mem : u ∈ GammaS k := isApprox_mem_GammaS ⟨Xu, hXu⟩
  have hv_mem : v ∈ GammaS r := isApprox_mem_GammaS ⟨Yv, hYv⟩
  have hu_inv : u⁻¹ ∈ GammaS 1 := GammaS_antitone hk ((GammaS k).inv_mem hu_mem)
  have hv_inv : v⁻¹ ∈ GammaS 1 := GammaS_antitone hr ((GammaS r).inv_mem hv_mem)
  have huv_inv : u⁻¹ * v⁻¹ ∈ GammaS 1 := (GammaS 1).mul_mem hu_inv hv_inv
  have huv_inv_div := (mem_Gamma_iff 1 (u⁻¹ * v⁻¹ : G)).mp huv_inv
  choose W0 hW0 using huv_inv_div
  have hUV : ((u⁻¹ * v⁻¹ : G) : Matrix (Fin 2) (Fin 2) ℤ_[3]) =
      1 + (3 : ℤ_[3]) • Matrix.of W0 := by
    ext i j
    have hij := hW0 i j
    rw [pow_one, sub_eq_iff_eq_add, add_comm] at hij
    simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using hij
  let U : Matrix (Fin 2) (Fin 2) ℤ_[3] := (u : SL2Z3)
  let V : Matrix (Fin 2) (Fin 2) ℤ_[3] := (v : SL2Z3)
  let UVinv : Matrix (Fin 2) (Fin 2) ℤ_[3] := ((u⁻¹ * v⁻¹ : G) : SL2Z3)
  have hdiff : U * V - V * U =
      (3 : ℤ_[3]) ^ (k + r) • (X * Y - Y * X) +
        (3 : ℤ_[3]) ^ (k + r + 1) • (X * Yv - Yv * X + Xu * Y - Y * Xu + (3 : ℤ_[3]) • (Xu * Yv - Yv * Xu)) := by
    have hkr : (3 : ℤ_[3]) ^ k * (3 : ℤ_[3]) ^ r = (3 : ℤ_[3]) ^ (k + r) := by rw [pow_add]
    have hkr' : (3 : ℤ_[3]) ^ r * (3 : ℤ_[3]) ^ k = (3 : ℤ_[3]) ^ (k + r) := by
      rw [mul_comm, pow_add]
    have hkr1 : (3 : ℤ_[3]) ^ k * (3 : ℤ_[3]) ^ (r + 1) = (3 : ℤ_[3]) ^ (k + r + 1) := by
      rw [← pow_add, add_assoc]
    have hkr1' : (3 : ℤ_[3]) ^ (r + 1) * (3 : ℤ_[3]) ^ k = (3 : ℤ_[3]) ^ (k + r + 1) := by
      rw [← pow_add, show r + 1 + k = k + r + 1 by omega]
    have hk1r : (3 : ℤ_[3]) ^ (k + 1) * (3 : ℤ_[3]) ^ r = (3 : ℤ_[3]) ^ (k + r + 1) := by
      rw [← pow_add, show k + 1 + r = k + r + 1 by omega]
    have hk1r' : (3 : ℤ_[3]) ^ r * (3 : ℤ_[3]) ^ (k + 1) = (3 : ℤ_[3]) ^ (k + r + 1) := by
      rw [← pow_add, show r + (k + 1) = k + r + 1 by omega]
    have hk1r1 : (3 : ℤ_[3]) ^ (k + 1) * (3 : ℤ_[3]) ^ (r + 1) = (3 : ℤ_[3]) ^ (k + r + 1) * 3 := by
      rw [← pow_add, ← pow_succ, show k + 1 + (r + 1) = k + r + 1 + 1 by omega]
    have hk1r1' : (3 : ℤ_[3]) ^ (r + 1) * (3 : ℤ_[3]) ^ (k + 1) = (3 : ℤ_[3]) ^ (k + r + 1) * 3 := by
      rw [← pow_add, ← pow_succ, show r + 1 + (k + 1) = k + r + 1 + 1 by omega]
    simp only [U, V, hXu, hYv]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_sub, smul_smul]
    simp only [hkr, hkr', hkr1, hkr1', hk1r, hk1r', hk1r1, hk1r1']
    abel
  have hid : ((u * v * u⁻¹ * v⁻¹ : G) : Matrix (Fin 2) (Fin 2) ℤ_[3]) =
      1 + (U * V - V * U) * UVinv := by
    have hprod : V * U * UVinv = 1 := by
      have hG : (v * u * (u⁻¹ * v⁻¹) : G) = 1 := by group
      have heq : V * U * UVinv =
          (((v * u * (u⁻¹ * v⁻¹) : G) : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) := by
        simp only [V, U, UVinv, Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.mul_assoc]
      rw [heq, hG]
      rfl
    have hlhs : ((u * v * u⁻¹ * v⁻¹ : G) : Matrix (Fin 2) (Fin 2) ℤ_[3]) = U * V * UVinv := by
      have : (u * v * u⁻¹ * v⁻¹ : G) = (u * v) * (u⁻¹ * v⁻¹) := by group
      rw [this]
      simp only [U, V, UVinv, Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    rw [hlhs, sub_mul, ← hprod]
    abel
  set D1 := X * Y - Y * X
  set D2 := X * Yv - Yv * X + Xu * Y - Y * Xu + (3 : ℤ_[3]) • (Xu * Yv - Yv * Xu)
  refine ⟨D1 * Matrix.of W0 + D2 * (1 + (3 : ℤ_[3]) • Matrix.of W0), ?_⟩
  rw [hid, hdiff]
  dsimp only [UVinv]
  rw [hUV]
  change 1 + ((3 : ℤ_[3]) ^ (k + r) • D1 + (3 : ℤ_[3]) ^ (k + r + 1) • D2) *
      (1 + (3 : ℤ_[3]) • Matrix.of W0) =
    1 + (3 : ℤ_[3]) ^ (k + r) • D1 +
      (3 : ℤ_[3]) ^ (k + r + 1) • (D1 * Matrix.of W0 + D2 * (1 + (3 : ℤ_[3]) • Matrix.of W0))
  simp only [add_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
    add_assoc]
  rw [mul_comm (3 : ℤ_[3]) ((3 : ℤ_[3]) ^ (k + r)), ← pow_succ (3 : ℤ_[3]) (k + r),
    add_assoc k r 1, mul_comm (3 : ℤ_[3]) ((3 : ℤ_[3]) ^ (k + (r + 1)))]
  abel

lemma exists_not_mem_GammaS {g : G} (hg : g ≠ 1) : ∃ k : ℕ, g ∉ GammaS (k + 1) := by
  by_contra hall
  push Not at hall
  apply hg
  ext i j
  have hnorm : ‖((g : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j -
      (1 : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    by_contra hpos
    push Not at hpos
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt 3 hpos
    have hmem := (mem_Gamma_iff_norm (k + 1) (g : SL2Z3)).mp (hall k) i j
    have hle : (3 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ (3 : ℝ) ^ (-(k : ℤ)) := by
      gcongr; norm_num; omega
    have hk' : (3 : ℝ) ^ (-(k : ℤ)) < ‖((g : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j -
        (1 : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j‖ := by
      simpa using hk
    exact (hmem.trans hle).not_gt hk'
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

lemma padicInt_dvd_add_mul_unit (x : ℤ_[3]) (hx : ¬ (3 : ℤ_[3]) ∣ x) :
    (3 : ℤ_[3]) ∣ x - 1 ∨ (3 : ℤ_[3]) ∣ x + 1 := by
  have hnz : PadicInt.toZModPow 1 x ≠ 0 := by
    intro h0
    apply hx
    rw [← Ideal.mem_span_singleton, show (3 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) ^ 1 by norm_num,
      ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    exact h0
  have h12 : PadicInt.toZModPow 1 x = 1 ∨ PadicInt.toZModPow 1 x = 2 := by
    revert hnz; generalize PadicInt.toZModPow 1 x = z; decide +revert
  rcases h12 with h1 | h2
  · left
    rw [← Ideal.mem_span_singleton, show (3 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) ^ 1 by norm_num,
      ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, h1, sub_self]
  · right
    rw [← Ideal.mem_span_singleton, show (3 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) ^ 1 by norm_num,
      ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_add, map_one, h2]
    decide

lemma exists_sl2_triple_in_normal (N : Subgroup G) (hN_norm : N.Normal) (hN_ne : N ≠ ⊥) :
    ∃ (m : ℕ) (u1 u2 u3 : G), 1 ≤ m ∧
      u1 ∈ N ∧ u2 ∈ N ∧ u3 ∈ N ∧
      IsApprox m u1 Y1 ∧ IsApprox m u2 Y2 ∧ IsApprox m u3 Y3 := by
  have hN0_ne := inf_GammaS_ne_bot N hN_norm hN_ne
  have hex0 : ∃ g0 : G, g0 ∈ N ⊓ GammaS 1 ∧ g0 ≠ 1 := by
    by_contra h
    push Not at h
    exact hN0_ne (eq_bot_iff.mpr fun x hx => h x hx)
  obtain ⟨g0, ⟨hg0_N, hg0_G1⟩, hg0_ne1⟩ := hex0
  classical
  have hex : ∃ k : ℕ, g0 ∉ GammaS (k + 1) := exists_not_mem_GammaS hg0_ne1
  let k := Nat.find hex
  have hk_not : g0 ∉ GammaS (k + 1) := Nat.find_spec hex
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    rw [this] at hk_not
    exact hk_not hg0_G1
  have hk_mem : g0 ∈ GammaS k := by
    have hk_pred : k - 1 < k := by omega
    have := Nat.find_min hex hk_pred
    push Not at this
    rwa [show k - 1 + 1 = k by omega] at this
  have hdiv := (mem_Gamma_iff k (g0 : SL2Z3)).mp hk_mem
  choose X_fn hX_fn using hdiv
  let X : Matrix (Fin 2) (Fin 2) ℤ_[3] := Matrix.of X_fn
  have hg0_eq : ((g0 : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) = 1 + (3 : ℤ_[3]) ^ k • X := by
    ext i j
    have hij := hX_fn i j
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    change _ = (1 : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j + (3 : ℤ_[3]) ^ k * X_fn i j
    rw [← hij]
    ring
  have hg0_approx : IsApprox k g0 X := ⟨0, by rw [hg0_eq]; simp⟩
  have hX_not_dvd : ∃ i j, ¬ (3 : ℤ_[3]) ∣ X i j := by
    by_contra hall
    push Not at hall
    apply hk_not
    rw [GammaS, Subgroup.mem_comap, mem_Gamma_iff]
    intro i j
    obtain ⟨q, hq⟩ := hall i j
    change (3 : ℤ_[3]) ^ (k + 1) ∣ ((g0 : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j -
      (1 : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j
    rw [hg0_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_sub_cancel_left]
    rw [hq, pow_succ]
    exact ⟨q, by ring⟩
  have htr_dvd : (3 : ℤ_[3]) ∣ X 0 0 + X 1 1 := by
    have hdet : det ((g0 : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) = 1 := (g0 : SL2Z3).2
    rw [hg0_eq, Matrix.det_fin_two] at hdet
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul] at hdet
    have hzero : (3 : ℤ_[3]) ^ k * (X 0 0 + X 1 1 + (3 : ℤ_[3]) ^ k * (X 0 0 * X 1 1 - X 0 1 * X 1 0)) = 0 := by
      simp only [Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at hdet
      linear_combination hdet
    have h3k : (3 : ℤ_[3]) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have htr := (mul_eq_zero.mp hzero).resolve_left h3k
    have hdvd1 : (3 : ℤ_[3]) ^ k ∣ -(X 0 0 + X 1 1) :=
      ⟨X 0 0 * X 1 1 - X 0 1 * X 1 0, by linear_combination -htr⟩
    exact dvd_neg.mp ((pow_dvd_pow (3 : ℤ_[3]) hk1).trans (by simpa using hdvd1))
  have from_Y1 : ∀ {m : ℕ} (hm : 1 ≤ m) {u1 : G} (hu1N : u1 ∈ N) (hu1 : IsApprox m u1 Y1),
      ∃ (M : ℕ) (v1 v2 v3 : G), 1 ≤ M ∧ v1 ∈ N ∧ v2 ∈ N ∧ v3 ∈ N ∧
        IsApprox M v1 Y1 ∧ IsApprox M v2 Y2 ∧ IsApprox M v3 Y3 := by
    intro m hm u1 hu1N hu1
    let u3 := u1 * eMinusS * u1⁻¹ * eMinusS⁻¹
    have hu3N : u3 ∈ N := by
      have : u1 * (eMinusS * u1⁻¹ * eMinusS⁻¹) ∈ N :=
        N.mul_mem hu1N (hN_norm.conj_mem _ (N.inv_mem hu1N) eMinusS)
      simpa [u3, mul_assoc] using this
    have hu3_comm : IsApprox (m + 1) u3 (Y1 * Y2 - Y2 * Y1) :=
      isApprox_comm hm le_rfl hu1 isApprox_eMinusS
    have hY12 : Y1 * Y2 - Y2 * Y1 = Y3 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Y1, Y2, Y3]
    rw [hY12] at hu3_comm
    let u2 := u3 * eMinusS * u3⁻¹ * eMinusS⁻¹
    have hu2N : u2 ∈ N := by
      have : u3 * (eMinusS * u3⁻¹ * eMinusS⁻¹) ∈ N :=
        N.mul_mem hu3N (hN_norm.conj_mem _ (N.inv_mem hu3N) eMinusS)
      simpa [u2, mul_assoc] using this
    have hu2_comm : IsApprox (m + 1 + 1) u2 (Y3 * Y2 - Y2 * Y3) :=
      isApprox_comm (by omega) le_rfl hu3_comm isApprox_eMinusS
    have hu2_Y2 : IsApprox (m + 2) u2 Y2 := by
      refine isApprox_congr hu2_comm fun i j => ?_
      fin_cases i <;> fin_cases j <;>
        (simp [Y2, Y3]; try exact ⟨-1, by ring⟩)
    refine ⟨m + 2, u1 ^ (3 ^ 2), u2, u3 ^ (3 ^ 1), by omega,
      N.pow_mem hu1N _, hu2N, N.pow_mem hu3N _,
      isApprox_pow_three_pow hm hu1 2, hu2_Y2, isApprox_pow_three_pow (by omega) hu3_comm 1⟩
  have scale_Y1 : ∀ {m : ℕ} (hm : 1 ≤ m) {u : G} (huN : u ∈ N) (c : ℤ_[3]) (hc : ¬ (3 : ℤ_[3]) ∣ c)
      (hu : IsApprox m u (c • Y1)),
      ∃ (v1 : G), v1 ∈ N ∧ IsApprox m v1 Y1 := by
    intro m hm u huN c hc hu
    rcases padicInt_dvd_add_mul_unit c hc with hc1 | hc2
    · refine ⟨u, huN, isApprox_congr hu fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [Y1, hc1]
    · refine ⟨u ^ 2, N.pow_mem huN 2, isApprox_congr (isApprox_pow hm hu 2) fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [Y1]
      obtain ⟨q, hq⟩ := hc2
      exact ⟨2 * q - 1, by linear_combination 2 * hq⟩
  by_cases hc : ¬ (3 : ℤ_[3]) ∣ X 1 0
  · let w1 := g0 * ePlusS * g0⁻¹ * ePlusS⁻¹
    have hw1N : w1 ∈ N := by
      have : g0 * (ePlusS * g0⁻¹ * ePlusS⁻¹) ∈ N :=
        N.mul_mem hg0_N (hN_norm.conj_mem _ (N.inv_mem hg0_N) ePlusS)
      simpa [w1, mul_assoc] using this
    have hw1 : IsApprox (k + 1) w1 (X * Y1 - Y1 * X) :=
      isApprox_comm hk1 le_rfl hg0_approx isApprox_ePlusS
    let w2 := w1 * ePlusS * w1⁻¹ * ePlusS⁻¹
    have hw2N : w2 ∈ N := by
      have : w1 * (ePlusS * w1⁻¹ * ePlusS⁻¹) ∈ N :=
        N.mul_mem hw1N (hN_norm.conj_mem _ (N.inv_mem hw1N) ePlusS)
      simpa [w2, mul_assoc] using this
    have hw2 : IsApprox (k + 1 + 1) w2 ((X * Y1 - Y1 * X) * Y1 - Y1 * (X * Y1 - Y1 * X)) :=
      isApprox_comm (by omega) le_rfl hw1 isApprox_ePlusS
    have hw2' : IsApprox (k + 2) w2 ((-2 * X 1 0) • Y1) := by
      refine isApprox_congr hw2 fun i j => ?_
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> (simp [Y1]; try (ring_nf; exact dvd_zero _))
    have h2c : ¬ (3 : ℤ_[3]) ∣ -2 * X 1 0 := by
      intro hdvd
      apply hc
      convert dvd_add hdvd (dvd_mul_right (3 : ℤ_[3]) (X 1 0)) using 1
      ring
    obtain ⟨u1, hu1N, hu1⟩ := scale_Y1 (by omega) hw2N (-2 * X 1 0) h2c hw2'
    exact from_Y1 (by omega) hu1N hu1
  · push Not at hc
    by_cases hb : ¬ (3 : ℤ_[3]) ∣ X 0 1
    · let w1 := g0 * eMinusS * g0⁻¹ * eMinusS⁻¹
      have hw1N : w1 ∈ N := by
        have : g0 * (eMinusS * g0⁻¹ * eMinusS⁻¹) ∈ N :=
          N.mul_mem hg0_N (hN_norm.conj_mem _ (N.inv_mem hg0_N) eMinusS)
        simpa [w1, mul_assoc] using this
      have hw1 : IsApprox (k + 1) w1 (X * Y2 - Y2 * X) :=
        isApprox_comm hk1 le_rfl hg0_approx isApprox_eMinusS
      let w2 := w1 * eMinusS * w1⁻¹ * eMinusS⁻¹
      have hw2N : w2 ∈ N := by
        have : w1 * (eMinusS * w1⁻¹ * eMinusS⁻¹) ∈ N :=
          N.mul_mem hw1N (hN_norm.conj_mem _ (N.inv_mem hw1N) eMinusS)
        simpa [w2, mul_assoc] using this
      have hw2 : IsApprox (k + 1 + 1) w2 ((X * Y2 - Y2 * X) * Y2 - Y2 * (X * Y2 - Y2 * X)) :=
        isApprox_comm (by omega) le_rfl hw1 isApprox_eMinusS
      have hw2' : IsApprox (k + 2) w2 ((-2 * X 0 1) • Y2) := by
        refine isApprox_congr hw2 fun i j => ?_
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
          Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> (simp [Y2]; try (ring_nf; exact dvd_zero _))
      have h2b : ¬ (3 : ℤ_[3]) ∣ -2 * X 0 1 := by
        intro hdvd
        apply hb
        convert dvd_add hdvd (dvd_mul_right (3 : ℤ_[3]) (X 0 1)) using 1
        ring
      have ⟨u2, hu2N, hu2⟩ : ∃ u2 ∈ N, IsApprox (k + 2) u2 Y2 := by
        rcases padicInt_dvd_add_mul_unit (-2 * X 0 1) h2b with h1 | h2
        · refine ⟨w2, hw2N, isApprox_congr hw2' fun i j => ?_⟩
          fin_cases i <;> fin_cases j <;> simp [Y2]
          simpa [neg_mul] using h1
        · refine ⟨w2 ^ 2, N.pow_mem hw2N 2, isApprox_congr (isApprox_pow (by omega) hw2' 2) fun i j => ?_⟩
          fin_cases i <;> fin_cases j <;> simp [Y2]
          obtain ⟨q, hq⟩ := h2
          exact ⟨2 * q - 1, by linear_combination 2 * hq⟩
      let w3 := ePlusS * u2 * ePlusS⁻¹ * u2⁻¹
      have hw3N : w3 ∈ N := by
        have : (ePlusS * u2 * ePlusS⁻¹) * u2⁻¹ ∈ N :=
          N.mul_mem (hN_norm.conj_mem _ hu2N ePlusS) (N.inv_mem hu2N)
        simpa [w3] using this
      have hw3 : IsApprox (k + 3) w3 (Y1 * Y2 - Y2 * Y1) := by
        simpa [Nat.add_comm 1 (k + 2)] using isApprox_comm le_rfl (by omega) isApprox_ePlusS hu2
      let w4 := w3 * ePlusS * w3⁻¹ * ePlusS⁻¹
      have hw4N : w4 ∈ N := by
        have : w3 * (ePlusS * w3⁻¹ * ePlusS⁻¹) ∈ N :=
          N.mul_mem hw3N (hN_norm.conj_mem _ (N.inv_mem hw3N) ePlusS)
        simpa [w4, mul_assoc] using this
      have hw4 : IsApprox (k + 4) w4 ((Y1 * Y2 - Y2 * Y1) * Y1 - Y1 * (Y1 * Y2 - Y2 * Y1)) :=
        isApprox_comm (by omega) le_rfl hw3 isApprox_ePlusS
      have hw4' : IsApprox (k + 4) w4 ((2 : ℤ_[3]) • Y1) := by
        refine isApprox_congr hw4 fun i j => ?_
        fin_cases i <;> fin_cases j <;> (simp [Y1, Y2]; try norm_num)
      have h2ne : ¬ (3 : ℤ_[3]) ∣ (2 : ℤ_[3]) := by
        intro h
        have hm : (2 : ℤ_[3]) ∈ Ideal.span {((3 : ℕ) : ℤ_[3]) ^ 1} := by
          rw [Ideal.mem_span_singleton]; simpa using h
        rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_ofNat] at hm
        revert hm; decide
      obtain ⟨u1, hu1N, hu1⟩ := scale_Y1 (by omega) hw4N 2 h2ne hw4'
      exact from_Y1 (by omega) hu1N hu1
    · push Not at hb
      have ha : ¬ (3 : ℤ_[3]) ∣ X 0 0 := by
        intro ha_dvd
        obtain ⟨i, j, hij⟩ := hX_not_dvd
        fin_cases i <;> fin_cases j
        · exact hij ha_dvd
        · exact hij hb
        · exact hij hc
        · apply hij
          change (3 : ℤ_[3]) ∣ X 1 1
          have : X 1 1 = (X 0 0 + X 1 1) - X 0 0 := by ring
          rw [this]
          exact dvd_sub htr_dvd ha_dvd
      let w1 := g0 * ePlusS * g0⁻¹ * ePlusS⁻¹
      have hw1N : w1 ∈ N := by
        have : g0 * (ePlusS * g0⁻¹ * ePlusS⁻¹) ∈ N :=
          N.mul_mem hg0_N (hN_norm.conj_mem _ (N.inv_mem hg0_N) ePlusS)
        simpa [w1, mul_assoc] using this
      have hw1 : IsApprox (k + 1) w1 (X * Y1 - Y1 * X) :=
        isApprox_comm hk1 le_rfl hg0_approx isApprox_ePlusS
      have hw1' : IsApprox (k + 1) w1 ((2 * X 0 0) • Y1) := by
        refine isApprox_congr hw1 fun i j => ?_
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
          Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [Y1]
        · exact hc
        · obtain ⟨q1, hq1⟩ := htr_dvd
          exact ⟨-q1, by linear_combination -hq1⟩
        · exact hc
      have h2a : ¬ (3 : ℤ_[3]) ∣ 2 * X 0 0 := by
        intro hdvd
        apply ha
        have : (3 : ℤ_[3]) ∣ 3 * X 0 0 - 2 * X 0 0 := dvd_sub (dvd_mul_right _ _) hdvd
        simpa [show (3 : ℤ_[3]) * X 0 0 - 2 * X 0 0 = X 0 0 by ring] using this
      obtain ⟨u1, hu1N, hu1⟩ := scale_Y1 (by omega) hw1N (2 * X 0 0) h2a hw1'
      exact from_Y1 (by omega) hu1N hu1

lemma GammaS_le_of_closed_normal (N : Subgroup G) (hN_closed : IsClosed (N : Set G))
    (hN_norm : N.Normal) (hN_ne : N ≠ ⊥) :
    ∃ m : ℕ, 1 ≤ m ∧ GammaS m ≤ N := by
  obtain ⟨m, u1, u2, u3, hm1, hu1N, hu2N, hu3N, hu1, hu2, hu3⟩ :=
    exists_sl2_triple_in_normal N hN_norm hN_ne
  refine ⟨m, hm1, fun h hh => ?_⟩
  have step : ∀ (n : ℕ) (w : G), w ∈ N → w⁻¹ * h ∈ GammaS (m + n) →
      ∃ w' : G, w' ∈ N ∧ w'⁻¹ * h ∈ GammaS (m + (n + 1)) := by
    intro n w hwN hw_mem
    have hdiv := (mem_Gamma_iff (m + n) ((w⁻¹ * h : G) : SL2Z3)).mp hw_mem
    choose Z_fn hZ_fn using hdiv
    let Z : Matrix (Fin 2) (Fin 2) ℤ_[3] := Matrix.of Z_fn
    have hwh_eq : ((w⁻¹ * h : G) : Matrix (Fin 2) (Fin 2) ℤ_[3]) =
        1 + (3 : ℤ_[3]) ^ (m + n) • Z := by
      ext i j
      have hij := hZ_fn i j
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      change _ = (1 : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j + (3 : ℤ_[3]) ^ (m + n) * Z_fn i j
      rw [← hij]
      ring
    have hZ_tr : (3 : ℤ_[3]) ∣ Z 0 0 + Z 1 1 := by
      have hdet : det ((w⁻¹ * h : G) : Matrix (Fin 2) (Fin 2) ℤ_[3]) = 1 := (w⁻¹ * h : SL2Z3).2
      rw [hwh_eq, Matrix.det_fin_two] at hdet
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at hdet
      have hzero : (3 : ℤ_[3]) ^ (m + n) *
          (Z 0 0 + Z 1 1 + (3 : ℤ_[3]) ^ (m + n) * (Z 0 0 * Z 1 1 - Z 0 1 * Z 1 0)) = 0 := by
        linear_combination hdet
      have hne0 : (3 : ℤ_[3]) ^ (m + n) ≠ 0 := pow_ne_zero _ (by norm_num)
      have htr := (mul_eq_zero.mp hzero).resolve_left hne0
      have hdvd1 : (3 : ℤ_[3]) ^ (m + n) ∣ -(Z 0 0 + Z 1 1) :=
        ⟨Z 0 0 * Z 1 1 - Z 0 1 * Z 1 0, by linear_combination -htr⟩
      exact dvd_neg.mp ((pow_dvd_pow (3 : ℤ_[3]) (by omega : 1 ≤ m + n)).trans hdvd1)
    let c1 := (PadicInt.toZModPow 1 (Z 0 1)).val
    let c2 := (PadicInt.toZModPow 1 (Z 1 0)).val
    let c3 := (PadicInt.toZModPow 1 (Z 0 0)).val
    let v1 := (u1 ^ (3 ^ n)) ^ c1
    let v2 := (u2 ^ (3 ^ n)) ^ c2
    let v3 := (u3 ^ (3 ^ n)) ^ c3
    let stepElem := v1 * v2 * v3
    have hstepN : stepElem ∈ N :=
      N.mul_mem (N.mul_mem (N.pow_mem (N.pow_mem hu1N _) _) (N.pow_mem (N.pow_mem hu2N _) _))
        (N.pow_mem (N.pow_mem hu3N _) _)
    have hv1 : IsApprox (m + n) v1 ((c1 : ℤ_[3]) • Y1) :=
      isApprox_pow (by omega) (isApprox_pow_three_pow hm1 hu1 n) c1
    have hv2 : IsApprox (m + n) v2 ((c2 : ℤ_[3]) • Y2) :=
      isApprox_pow (by omega) (isApprox_pow_three_pow hm1 hu2 n) c2
    have hv3 : IsApprox (m + n) v3 ((c3 : ℤ_[3]) • Y3) :=
      isApprox_pow (by omega) (isApprox_pow_three_pow hm1 hu3 n) c3
    have hstep_approx : IsApprox (m + n) stepElem
        ((c1 : ℤ_[3]) • Y1 + (c2 : ℤ_[3]) • Y2 + (c3 : ℤ_[3]) • Y3) :=
      isApprox_mul (by omega) (isApprox_mul (by omega) hv1 hv2) hv3
    have hstep_Z : IsApprox (m + n) stepElem Z := by
      refine isApprox_congr hstep_approx fun i j => ?_
      have hdvd_cast : ∀ z : ℤ_[3], (3 : ℤ_[3]) ∣ ((PadicInt.toZModPow 1 z).val : ℤ_[3]) - z := by
        intro z
        rw [← Ideal.mem_span_singleton,
          show (3 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) ^ 1 by norm_num,
          ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast,
          ZMod.natCast_zmod_val, sub_self]
      fin_cases i <;> fin_cases j
      · simpa [Y1, Y2, Y3, c3] using hdvd_cast (Z 0 0)
      · simpa [Y1, Y2, Y3, c1] using hdvd_cast (Z 0 1)
      · simpa [Y1, Y2, Y3, c2] using hdvd_cast (Z 1 0)
      · have h0 := hdvd_cast (Z 0 0)
        have hdiff : -(c3 : ℤ_[3]) - Z 1 1 = -(Z 0 0 + Z 1 1) - ((c3 : ℤ_[3]) - Z 0 0) := by ring
        simpa [Y1, Y2, Y3, c3] using hdiff ▸ dvd_sub (dvd_neg.mpr hZ_tr) h0
    obtain ⟨Ws, hWs⟩ := hstep_Z
    refine ⟨w * stepElem, N.mul_mem hwN hstepN, ?_⟩
    rw [GammaS, Subgroup.mem_comap, mem_Gamma_iff]
    intro i j
    change (3 : ℤ_[3]) ^ (m + (n + 1)) ∣
      (((w * stepElem)⁻¹ * h : G) : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j -
        (1 : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j
    have hprod_eq : ((w * stepElem)⁻¹ * h : G) = stepElem⁻¹ * (w⁻¹ * h) := by group
    rw [hprod_eq]
    have hmat_mul : ((stepElem⁻¹ * (w⁻¹ * h) : G) : Matrix (Fin 2) (Fin 2) ℤ_[3]) - 1 =
        ((stepElem⁻¹ : G) : Matrix (Fin 2) (Fin 2) ℤ_[3]) *
          (((w⁻¹ * h : G) : Matrix (Fin 2) (Fin 2) ℤ_[3]) -
            ((stepElem : G) : Matrix (Fin 2) (Fin 2) ℤ_[3])) := by
      have h1 : ((stepElem⁻¹ : G) : Matrix (Fin 2) (Fin 2) ℤ_[3]) *
          ((stepElem : G) : Matrix (Fin 2) (Fin 2) ℤ_[3]) = 1 := by
        change ((stepElem : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]).adjugate *
          ((stepElem : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) = 1
        rw [Matrix.adjugate_mul, (stepElem : SL2Z3).2, one_smul]
      have hprod_mat : ((stepElem⁻¹ * (w⁻¹ * h) : G) : Matrix (Fin 2) (Fin 2) ℤ_[3]) =
          ((stepElem⁻¹ : G) : Matrix (Fin 2) (Fin 2) ℤ_[3]) *
            ((w⁻¹ * h : G) : Matrix (Fin 2) (Fin 2) ℤ_[3]) := by
        simp
      rw [hprod_mat, mul_sub, h1]
    have h_entry : (((stepElem⁻¹ * (w⁻¹ * h) : G) : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j -
        (1 : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j) =
        ∑ l : Fin 2, ((stepElem⁻¹ : G) : Matrix (Fin 2) (Fin 2) ℤ_[3]) i l *
          (((w⁻¹ * h : G) : Matrix (Fin 2) (Fin 2) ℤ_[3]) l j -
            ((stepElem : G) : Matrix (Fin 2) (Fin 2) ℤ_[3]) l j) := by
      have := congr_fun (congr_fun hmat_mul i) j
      simpa [Matrix.sub_apply, Matrix.mul_apply] using this
    rw [h_entry]
    refine Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right ?_ _
    rw [hwh_eq, hWs]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have : (1 : Matrix (Fin 2) (Fin 2) ℤ_[3]) l j + (3 : ℤ_[3]) ^ (m + n) * Z l j -
        ((1 : Matrix (Fin 2) (Fin 2) ℤ_[3]) l j + (3 : ℤ_[3]) ^ (m + n) * Z l j +
          (3 : ℤ_[3]) ^ (m + n + 1) * Ws l j) =
        -(3 : ℤ_[3]) ^ (m + (n + 1)) * Ws l j := by
      rw [show m + (n + 1) = m + n + 1 by omega]; ring
    rw [this]
    exact ⟨-Ws l j, by ring⟩
  have hex_seq : ∀ n : ℕ, ∃ w : G, w ∈ N ∧ w⁻¹ * h ∈ GammaS (m + n) := by
    intro n
    induction n with
    | zero => exact ⟨1, N.one_mem, by simpa using hh⟩
    | succ n ih =>
      obtain ⟨w, hwN, hw_mem⟩ := ih
      exact step n w hwN hw_mem
  choose w hwN hw_mem using hex_seq
  have h_tendsto : Tendsto w atTop (𝓝 h) := by
    have h_ind : Topology.IsInducing (fun (g : G) (i j : Fin 2) =>
        ((g : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j) :=
      Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.comp .subtypeVal
    refine h_ind.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_)
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n0, hn0⟩ := PadicInt.exists_pow_neg_lt 3 hε
    rw [Filter.eventually_atTop]
    refine ⟨n0, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hdiff : ((w n : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) -
        ((h : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) =
        ((w n : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) *
          (1 - (((w n)⁻¹ * h : G) : Matrix (Fin 2) (Fin 2) ℤ_[3])) := by
      have hmul : ((w n : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) *
          (((w n)⁻¹ * h : G) : Matrix (Fin 2) (Fin 2) ℤ_[3]) =
          ((h : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) := by
        change ((w n * ((w n)⁻¹ * h) : G) : Matrix (Fin 2) (Fin 2) ℤ_[3]) = _
        simp
      rw [mul_sub, mul_one, hmul]
    have hnorm_le : ‖((w n : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j -
        ((h : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j‖ ≤ ((3 : ℕ) : ℝ) ^ (-((m + n : ℕ) : ℤ)) := by
      have hdiv := (mem_Gamma_iff (m + n) (((w n)⁻¹ * h : G) : SL2Z3)).mp (hw_mem n)
      have hdvd : ((3 : ℕ) : ℤ_[3]) ^ (m + n) ∣
          ((w n : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j -
            ((h : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j := by
        have := congr_fun (congr_fun hdiff i) j
        simp only [Matrix.sub_apply, Matrix.mul_apply] at this
        rw [this]
        refine Finset.dvd_sum fun l _ => ?_
        apply dvd_mul_of_dvd_right
        rw [show (1 : Matrix (Fin 2) (Fin 2) ℤ_[3]) l j -
            (((w n)⁻¹ * h : G) : Matrix (Fin 2) (Fin 2) ℤ_[3]) l j =
            -((((w n)⁻¹ * h : G) : Matrix (Fin 2) (Fin 2) ℤ_[3]) l j -
              (1 : Matrix (Fin 2) (Fin 2) ℤ_[3]) l j) by ring]
        exact dvd_neg.mpr (hdiv l j)
      rw [← Ideal.mem_span_singleton] at hdvd
      exact (PadicInt.norm_le_pow_iff_mem_span_pow _ (m + n)).mpr hdvd
    have hle : ((3 : ℕ) : ℝ) ^ (-((m + n : ℕ) : ℤ)) ≤ ((3 : ℕ) : ℝ) ^ (-(n0 : ℤ)) := by
      gcongr; norm_num; omega
    exact hnorm_le.trans_lt (hle.trans_lt hn0)
  exact hN_closed.mem_of_tendsto h_tendsto (Eventually.of_forall hwN)

lemma isJustInfinite_G : OMA.S_mo_441580.IsJustInfinite G := by
  refine ⟨infinite_G, fun N hN_closed hN_norm hN_ne => ?_⟩
  obtain ⟨m, _, hm_le⟩ := GammaS_le_of_closed_normal N hN_closed hN_norm hN_ne
  obtain ⟨r, hr⟩ := GammaS_index_pow_three m
  have h_dvd : N.index ∣ 3 ^ r := hr ▸ Subgroup.index_dvd_of_le hm_le
  have hne0 : N.index ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at h_dvd
    exact (pow_ne_zero r (by norm_num)) h_dvd
  exact Nat.finite_of_card_ne_zero (by rwa [← Subgroup.index_eq_card])

lemma not_isSolvable_G : ¬ Group.IsSolvable G := by
  intro hsolv
  classical
  have hex : ∃ n : ℕ, derivedSeries G n = ⊥ := by
    obtain ⟨n, hn⟩ := hsolv
    exact ⟨n, hn⟩
  let n := Nat.find hex
  have hn_bot : derivedSeries G n = ⊥ := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra hn0
    have : n = 0 := by omega
    rw [this, derivedSeries_zero] at hn_bot
    have : ePlusS ∈ (⊥ : Subgroup G) := hn_bot ▸ Subgroup.mem_top ePlusS
    rw [Subgroup.mem_bot] at this
    have h01 := congr_arg (fun g : G => ((g : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) 0 1) this
    simp [ePlusS, unipPlus] at h01
  let H := derivedSeries G (n - 1)
  have hH_ne : H ≠ ⊥ := Nat.find_min hex (by omega)
  have hH_comm : ∀ x y : H, x * y = y * x := by
    intro x y
    have hcomm_mem : (x : G) * (y : G) * (x : G)⁻¹ * (y : G)⁻¹ ∈ derivedSeries G n := by
      rw [show n = (n - 1) + 1 by omega, derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator x.2 y.2
    rw [hn_bot, Subgroup.mem_bot] at hcomm_mem
    ext1
    calc (x : G) * (y : G) = ((x : G) * (y : G) * (x : G)⁻¹ * (y : G)⁻¹) * ((y : G) * (x : G)) := by group
      _ = (y : G) * (x : G) := by rw [hcomm_mem, one_mul]
  let K := H.topologicalClosure
  have hK_closed : IsClosed (K : Set G) := H.isClosed_topologicalClosure
  have hK_norm : K.Normal := by
    haveI : H.Normal := derivedSeries_normal G (n - 1)
    exact Subgroup.is_normal_topologicalClosure (N := H)
  have hK_ne : K ≠ ⊥ := by
    intro hbot
    apply hH_ne
    exact le_bot_iff.mp (H.le_topologicalClosure.trans hbot.le)
  letI : CommGroup K := Subgroup.commGroupTopologicalClosure H hH_comm
  obtain ⟨m, hm1, hm_le⟩ := GammaS_le_of_closed_normal K hK_closed hK_norm hK_ne
  let x : G := ⟨unipPlus ((3 : ℤ_[3]) ^ m), Gamma_le_S hm1 (unipPlus_mem_Gamma m _ dvd_rfl)⟩
  let y : G := ⟨unipMinus ((3 : ℤ_[3]) ^ m), Gamma_le_S hm1 (unipMinus_mem_Gamma m _ dvd_rfl)⟩
  have hxK : x ∈ K := hm_le (unipPlus_mem_Gamma m _ dvd_rfl)
  have hyK : y ∈ K := hm_le (unipMinus_mem_Gamma m _ dvd_rfl)
  have hxy : x * y = y * x :=
    congr_arg Subtype.val (mul_comm (⟨x, hxK⟩ : K) ⟨y, hyK⟩)
  have h00 := congr_arg (fun g : G => ((g : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) 0 0) hxy
  simp only [x, y, unipPlus, unipMinus] at h00
  change (!![(1 : ℤ_[3]), (3 : ℤ_[3]) ^ m; 0, 1] * !![1, 0; (3 : ℤ_[3]) ^ m, 1]) 0 0 =
    (!![1, 0; (3 : ℤ_[3]) ^ m, 1] * !![1, (3 : ℤ_[3]) ^ m; 0, 1]) 0 0 at h00
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_zero, add_zero] at h00
  have hsq : ((3 : ℤ_[3]) ^ m) * ((3 : ℤ_[3]) ^ m) = 0 := by linear_combination h00
  have h30 : (3 : ℤ_[3]) ^ m = 0 := mul_self_eq_zero.mp hsq
  exact pow_ne_zero m (by norm_num) h30

/-! ### Part 3: `G` is `3`-adic analytic -/

abbrev E3 := Fin 3 → ℚ_[3]

def ball01 : Set E3 := Metric.ball (0 : E3) 1

lemma norm_one_add_eq_one {x : ℚ_[3]} (hx : ‖x‖ < 1) : ‖1 + x‖ = 1 := by
  let x' : ℤ_[3] := ⟨x, hx.le⟩
  have hne : ‖(1 : ℤ_[3])‖ ≠ ‖x'‖ := by simp [x', hx.ne']
  change ‖((1 : ℤ_[3]) + x' : ℤ_[3])‖ = 1
  rw [PadicInt.norm_add_eq_max_of_ne hne]
  simp [x', hx.le]

lemma one_add_ne_zero {x : ℚ_[3]} (hx : ‖x‖ < 1) : 1 + x ≠ 0 := by
  intro h
  have := norm_one_add_eq_one hx
  rw [h, norm_zero] at this
  norm_num at this

def psiMat (v : E3) : Matrix (Fin 2) (Fin 2) ℚ_[3] :=
  !![1 + v 0, v 1; v 2, (1 + v 1 * v 2) / (1 + v 0)]

def psiMatInv (v : E3) : Matrix (Fin 2) (Fin 2) ℚ_[3] :=
  !![(1 + v 1 * v 2) / (1 + v 0), -v 1; -v 2, 1 + v 0]

lemma psiMat_mem_ball {v : E3} (hv : v ∈ ball01) :
    ∀ i j, ‖psiMat v i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[3]) i j‖ < 1 := by
  have hv_lt : ∀ i : Fin 3, ‖v i‖ < 1 := fun i => by
    have := mem_ball_zero_iff.mp hv
    exact (norm_le_pi_norm v i).trans_lt this
  have h10 : ‖1 + v 0‖ = 1 := norm_one_add_eq_one (hv_lt 0)
  have h10_ne : 1 + v 0 ≠ 0 := one_add_ne_zero (hv_lt 0)
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [psiMat] using hv_lt 0
  · simpa [psiMat] using hv_lt 1
  · simpa [psiMat] using hv_lt 2
  · have hsub : (1 + v 1 * v 2) / (1 + v 0) - 1 = (v 1 * v 2 - v 0) / (1 + v 0) := by
      field_simp; ring
    change ‖(1 + v 1 * v 2) / (1 + v 0) - 1‖ < 1
    rw [hsub, norm_div, h10, div_one]
    have hprod : ‖v 1 * v 2‖ < 1 := by
      rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hv_lt 1) (hv_lt 2).le
    have hsub_lt : ‖v 1 * v 2 - v 0‖ ≤ max ‖v 1 * v 2‖ ‖v 0‖ := by
      simpa [sub_eq_add_neg, norm_neg] using Padic.nonarchimedean (v 1 * v 2) (-v 0)
    exact hsub_lt.trans_lt (max_lt hprod (hv_lt 0))

lemma psiMat_norm_le_one {v : E3} (hv : v ∈ ball01) (i j : Fin 2) : ‖psiMat v i j‖ ≤ 1 := by
  have hlt := psiMat_mem_ball hv i j
  have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℚ_[3]) i j‖ ≤ 1 := by
    fin_cases i <;> fin_cases j <;> simp
  have hsplit : psiMat v i j = (psiMat v i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[3]) i j) +
      (1 : Matrix (Fin 2) (Fin 2) ℚ_[3]) i j := by ring
  rw [hsplit]
  exact (Padic.nonarchimedean _ _).trans (max_le hlt.le h1)

def psiSL (v : E3) (hv : v ∈ ball01) : SL2Z3 :=
  let M : Matrix (Fin 2) (Fin 2) ℤ_[3] :=
    Matrix.of fun i j => ⟨psiMat v i j, psiMat_norm_le_one hv i j⟩
  have hv0 : 1 + v 0 ≠ 0 := by
    have := mem_ball_zero_iff.mp hv
    exact one_add_ne_zero ((norm_le_pi_norm v 0).trans_lt this)
  have hdet : det M = 1 := by
    apply PadicInt.ext
    change PadicInt.Coe.ringHom (det M) = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.det_fin_two]
    change psiMat v 0 0 * psiMat v 1 1 - psiMat v 0 1 * psiMat v 1 0 = 1
    simp only [psiMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hv0]
    ring
  ⟨M, hdet⟩

lemma psiSL_mem_Gamma (v : E3) (hv : v ∈ ball01) : psiSL v hv ∈ Gamma 1 := by
  rw [mem_Gamma_iff]
  intro i j
  rw [pow_one, show (3 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) from rfl, ← PadicInt.norm_lt_one_iff_dvd]
  rw [PadicInt.norm_def, PadicInt.coe_sub]
  have hsub : ((((psiSL v hv : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j : ℤ_[3]) : ℚ_[3]) -
      (((1 : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j : ℤ_[3]) : ℚ_[3]) =
      psiMat v i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[3]) i j := by
    fin_cases i <;> fin_cases j <;> rfl
  rw [hsub]
  exact psiMat_mem_ball hv i j

def psi (v : E3) (hv : v ∈ ball01) : G :=
  ⟨psiSL v hv, Gamma_one_le_S (psiSL_mem_Gamma v hv)⟩

lemma psi_mem_GammaS {v : E3} (hv : v ∈ ball01) : psi v hv ∈ GammaS 1 :=
  psiSL_mem_Gamma v hv

def coeRat (g : G) : Matrix (Fin 2) (Fin 2) ℚ_[3] :=
  Matrix.map ((g : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) (PadicInt.Coe.ringHom)

lemma coeRat_mul (g h : G) : coeRat (g * h) = coeRat g * coeRat h := by
  simp [coeRat, Matrix.map_mul]

lemma coeRat_inv (g : G) : coeRat g⁻¹ = !![coeRat g 1 1, -coeRat g 0 1; -coeRat g 1 0, coeRat g 0 0] := by
  ext i j
  have hinv := Matrix.SpecialLinearGroup.SL2_inv_expl (g : SL2Z3)
  have hij := congr_arg (fun m : SL2Z3 => ((m : Matrix (Fin 2) (Fin 2) ℤ_[3]) i j : ℚ_[3])) hinv
  fin_cases i <;> fin_cases j <;>
  · dsimp [coeRat]
    exact hij

lemma coeRat_psi {v : E3} (hv : v ∈ ball01) : coeRat (psi v hv) = psiMat v := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma coeRat_psi_inv {v : E3} (hv : v ∈ ball01) : coeRat (psi v hv)⁻¹ = psiMatInv v := by
  rw [coeRat_inv, coeRat_psi]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma isEmbedding_coeRat : Topology.IsEmbedding coeRat := by
  have h1 : Topology.IsEmbedding (fun g : G => (g : SL2Z3)) := .subtypeVal
  have h2 : Topology.IsEmbedding (fun m : SL2Z3 => (m : Matrix (Fin 2) (Fin 2) ℤ_[3])) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding
  have h3 : Topology.IsEmbedding (fun m : Matrix (Fin 2) (Fin 2) ℤ_[3] =>
      Matrix.map m (PadicInt.Coe.ringHom)) :=
    (Topology.IsEmbedding.subtypeVal :
      Topology.IsEmbedding ((↑) : ℤ_[3] → ℚ_[3])).matrix_map
  exact h3.comp (h2.comp h1)

def extractMat (m : Matrix (Fin 2) (Fin 2) ℚ_[3]) : E3 :=
  ![m 0 0 - 1, m 0 1, m 1 0]

lemma continuous_extractMat : Continuous extractMat := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact (continuous_apply_apply 0 0).sub continuous_const
  · exact continuous_apply_apply 0 1
  · exact continuous_apply_apply 1 0

lemma extractMat_psiMat (v : E3) : extractMat (psiMat v) = v := by
  ext i
  fin_cases i <;> simp [extractMat, psiMat]

lemma extractMat_mem_ball {g : G} (hg : g ∈ GammaS 1) : extractMat (coeRat g) ∈ ball01 := by
  rw [ball01, Metric.mem_ball, dist_pi_lt_iff zero_lt_one]
  intro i
  simp only [Pi.zero_apply, dist_zero_right]
  have hnorm := (mem_Gamma_iff_norm 1 (g : SL2Z3)).mp hg
  have hlt : ∀ a b : Fin 2, ‖coeRat g a b - (1 : Matrix (Fin 2) (Fin 2) ℚ_[3]) a b‖ < 1 := by
    intro a b
    have hle : ‖coeRat g a b - (1 : Matrix (Fin 2) (Fin 2) ℚ_[3]) a b‖ ≤ (3 : ℝ) ^ (-((1 : ℕ) : ℤ)) := by
      have hsub : coeRat g a b - (1 : Matrix (Fin 2) (Fin 2) ℚ_[3]) a b =
          ((((g : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) a b -
            (1 : Matrix (Fin 2) (Fin 2) ℤ_[3]) a b : ℤ_[3]) : ℚ_[3]) := by
        fin_cases a <;> fin_cases b <;> rfl
      rw [hsub, ← PadicInt.norm_def]
      exact hnorm a b
    have hlt1 : (3 : ℝ) ^ (-((1 : ℕ) : ℤ)) < 1 := by norm_num
    exact hle.trans_lt hlt1
  fin_cases i
  · simpa [extractMat] using hlt 0 0
  · simpa [extractMat] using hlt 0 1
  · simpa [extractMat] using hlt 1 0

lemma psi_extractMat {g : G} (hg : g ∈ GammaS 1) :
    psi (extractMat (coeRat g)) (extractMat_mem_ball hg) = g := by
  apply isEmbedding_coeRat.injective
  rw [coeRat_psi]
  have hdet : det (coeRat g) = 1 := by
    rw [coeRat, ← RingHom.mapMatrix_apply, ← RingHom.map_det, (g : SL2Z3).2, map_one]
  have h00_ne : coeRat g 0 0 ≠ 0 := by
    have hlt : ‖coeRat g 0 0 - 1‖ < 1 := by
      have hle : ‖coeRat g 0 0 - 1‖ ≤ (3 : ℝ) ^ (-((1 : ℕ) : ℤ)) := by
        have hsub : coeRat g 0 0 - 1 =
            ((((g : SL2Z3) : Matrix (Fin 2) (Fin 2) ℤ_[3]) 0 0 -
              (1 : Matrix (Fin 2) (Fin 2) ℤ_[3]) 0 0 : ℤ_[3]) : ℚ_[3]) := rfl
        rw [hsub, ← PadicInt.norm_def]
        exact (mem_Gamma_iff_norm 1 (g : SL2Z3)).mp hg 0 0
      have hlt1 : (3 : ℝ) ^ (-((1 : ℕ) : ℤ)) < 1 := by norm_num
      exact hle.trans_lt hlt1
    have h1 : 1 + (coeRat g 0 0 - 1) ≠ 0 := one_add_ne_zero hlt
    simpa using h1
  ext i j
  fin_cases i <;> fin_cases j
  · simp [psiMat, extractMat]
  · simp [psiMat, extractMat]
  · simp [psiMat, extractMat]
  · change psiMat (extractMat (coeRat g)) 1 1 = coeRat g 1 1
    simp [psiMat, extractMat]
    rw [Matrix.det_fin_two] at hdet
    field_simp [h00_ne]
    linear_combination -hdet

def chartSource (x : G) : Set G := { y : G | x⁻¹ * y ∈ GammaS 1 }

lemma isOpen_chartSource (x : G) : IsOpen (chartSource x) :=
  (isOpen_GammaS 1).preimage (continuous_const_mul x⁻¹)

def chartInv (x : G) (v : E3) : G := by
  classical
  exact if hv : v ∈ ball01 then x * psi v hv else x

lemma chartInv_eq {x : G} {v : E3} (hv : v ∈ ball01) : chartInv x v = x * psi v hv := by
  classical
  exact dif_pos hv

lemma continuousOn_mat_mul {α : Type*} [TopologicalSpace α]
    {f g : α → Matrix (Fin 2) (Fin 2) ℚ_[3]} {s : Set α}
    (hf : ∀ a b, ContinuousOn (fun x => f x a b) s)
    (hg : ∀ a b, ContinuousOn (fun x => g x a b) s) :
    ∀ a b, ContinuousOn (fun x => (f x * g x) a b) s := by
  intro a b
  have hfun : (fun x => (f x * g x) a b) =
      (fun x => f x a 0 * g x 0 b + f x a 1 * g x 1 b) := by
    ext x
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hfun]
  exact ((hf a 0).mul (hg 0 b)).add ((hf a 1).mul (hg 1 b))

lemma contDiffOn_psiMat : ∀ i j, ContDiffOn ℚ_[3] ω (fun v : E3 => psiMat v i j) ball01 := by
  intro i j
  fin_cases i <;> fin_cases j <;>
  · dsimp only [psiMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Fin.isValue]
    try exact (contDiff_const.add (contDiff_apply ℚ_[3] ℚ_[3] (0 : Fin 3))).contDiffOn
    try exact (contDiff_apply ℚ_[3] ℚ_[3] (1 : Fin 3)).contDiffOn
    try exact (contDiff_apply ℚ_[3] ℚ_[3] (2 : Fin 3)).contDiffOn
    try
      refine ContDiffOn.div
        (contDiff_const.add ((contDiff_apply ℚ_[3] ℚ_[3] (1 : Fin 3)).mul
          (contDiff_apply ℚ_[3] ℚ_[3] (2 : Fin 3)))).contDiffOn
        (contDiff_const.add (contDiff_apply ℚ_[3] ℚ_[3] (0 : Fin 3))).contDiffOn ?_
      intro v hv
      have := mem_ball_zero_iff.mp hv
      exact one_add_ne_zero ((norm_le_pi_norm v 0).trans_lt this)

def chartAtG (x : G) : OpenPartialHomeomorph G E3 where
  toFun y := extractMat (coeRat (x⁻¹ * y))
  invFun := chartInv x
  source := chartSource x
  target := ball01
  map_source' y hy := extractMat_mem_ball hy
  map_target' v hv := by
    change x⁻¹ * chartInv x v ∈ GammaS 1
    rw [chartInv_eq hv, inv_mul_cancel_left]
    exact psi_mem_GammaS hv
  left_inv' y hy := by
    have hmem : extractMat (coeRat (x⁻¹ * y)) ∈ ball01 := extractMat_mem_ball hy
    rw [chartInv_eq hmem, psi_extractMat hy, mul_inv_cancel_left]
  right_inv' v hv := by
    rw [chartInv_eq hv, inv_mul_cancel_left, coeRat_psi, extractMat_psiMat]
  open_source := isOpen_chartSource x
  open_target := Metric.isOpen_ball
  continuousOn_toFun :=
    (continuous_extractMat.comp (isEmbedding_coeRat.continuous.comp (continuous_const_mul x⁻¹))).continuousOn
  continuousOn_invFun := by
    rw [isEmbedding_coeRat.continuousOn_iff]
    have hcongr : Set.EqOn (coeRat ∘ chartInv x) (fun v => coeRat x * psiMat v) ball01 := by
      intro v hv
      simp only [Function.comp_apply]
      rw [chartInv_eq hv, coeRat_mul, coeRat_psi]
    refine ContinuousOn.congr ?_ hcongr
    have hmat : ∀ i j, ContinuousOn (fun v : E3 => (coeRat x * psiMat v) i j) ball01 :=
      continuousOn_mat_mul (fun _ _ => continuousOn_const) fun a b =>
        (contDiffOn_psiMat a b).continuousOn
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_matrix fun i j => (continuousOn_iff_continuous_domRestrict.mp (hmat i j))

lemma chartAtG_symm_apply {x : G} {v : E3} (hv : v ∈ ball01) :
    (chartAtG x).symm v = x * psi v hv :=
  chartInv_eq hv

lemma contDiffOn_psiMatInv : ∀ i j, ContDiffOn ℚ_[3] ω (fun v : E3 => psiMatInv v i j) ball01 := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact contDiffOn_psiMat 1 1
  · exact (contDiffOn_psiMat 0 1).neg
  · exact (contDiffOn_psiMat 1 0).neg
  · exact contDiffOn_psiMat 0 0

lemma contDiffOn_mat_mul {α : Type*} [NormedAddCommGroup α] [NormedSpace ℚ_[3] α]
    {f g : α → Matrix (Fin 2) (Fin 2) ℚ_[3]} {s : Set α}
    (hf : ∀ a b, ContDiffOn ℚ_[3] ω (fun x => f x a b) s)
    (hg : ∀ a b, ContDiffOn ℚ_[3] ω (fun x => g x a b) s) :
    ∀ a b, ContDiffOn ℚ_[3] ω (fun x => (f x * g x) a b) s := by
  intro a b
  have hfun : (fun x => (f x * g x) a b) =
      (fun x => f x a 0 * g x 0 b + f x a 1 * g x 1 b) := by
    ext x
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hfun]
  exact ((hf a 0).mul (hg 0 b)).add ((hf a 1).mul (hg 1 b))

lemma contDiffOn_extractMat_mul (M1 M2 : Matrix (Fin 2) (Fin 2) ℚ_[3])
    {s : Set E3} (hs : s ⊆ ball01) :
    ContDiffOn ℚ_[3] ω (fun v : E3 => extractMat (M1 * psiMat v * M2)) s := by
  have hentry1 : ∀ a b, ContDiffOn ℚ_[3] ω (fun v : E3 => (M1 * psiMat v) a b) ball01 :=
    contDiffOn_mat_mul (fun _ _ => contDiffOn_const) contDiffOn_psiMat
  have hentry2 : ∀ a b, ContDiffOn ℚ_[3] ω (fun v : E3 => (M1 * psiMat v * M2) a b) ball01 :=
    contDiffOn_mat_mul hentry1 (fun _ _ => contDiffOn_const)
  rw [contDiffOn_pi]
  intro i
  fin_cases i
  · exact ((hentry2 0 0).sub contDiffOn_const).mono hs
  · exact (hentry2 0 1).mono hs
  · exact (hentry2 1 0).mono hs

def chartedSpaceG : ChartedSpace E3 G where
  atlas := Set.range chartAtG
  chartAt := chartAtG
  mem_chart_source x := by
    change x⁻¹ * x ∈ GammaS 1
    rw [inv_mul_cancel]
    exact (GammaS 1).one_mem
  chart_mem_atlas x := ⟨x, rfl⟩

lemma isManifold_G : @IsManifold ℚ_[3] _ E3 _ _ E3 _ (𝓘(ℚ_[3], E3)) ω G _ chartedSpaceG := by
  letI : ChartedSpace E3 G := chartedSpaceG
  refine isManifold_of_contDiffOn (𝓘(ℚ_[3], E3)) ω G ?_
  rintro e e' ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
  have hsub : ((𝓘(ℚ_[3], E3)).symm ⁻¹' ((chartAtG x₁).symm ≫ₕ chartAtG x₂).source ∩
      Set.range (𝓘(ℚ_[3], E3))) ⊆ ball01 := by
    rintro v ⟨hv, _⟩
    exact hv.1
  have hcongr : Set.EqOn (𝓘(ℚ_[3], E3) ∘ ((chartAtG x₁).symm ≫ₕ chartAtG x₂) ∘ (𝓘(ℚ_[3], E3)).symm)
      (fun v => extractMat (coeRat (x₂⁻¹ * x₁) * psiMat v * 1))
      ((𝓘(ℚ_[3], E3)).symm ⁻¹' ((chartAtG x₁).symm ≫ₕ chartAtG x₂).source ∩ Set.range (𝓘(ℚ_[3], E3))) := by
    rintro v ⟨hv, _⟩
    have hv_ball : v ∈ ball01 := hv.1
    change chartAtG x₂ ((chartAtG x₁).symm v) = extractMat (coeRat (x₂⁻¹ * x₁) * psiMat v * 1)
    rw [chartAtG_symm_apply hv_ball]
    change extractMat (coeRat (x₂⁻¹ * (x₁ * psi v hv_ball))) = _
    rw [← mul_assoc, coeRat_mul, coeRat_psi, mul_one]
  exact (contDiffOn_extractMat_mul (coeRat (x₂⁻¹ * x₁)) 1 hsub).congr hcongr

lemma lieGroup_G : @LieGroup ℚ_[3] _ E3 _ E3 _ _ (𝓘(ℚ_[3], E3)) ω G _ _ chartedSpaceG := by
  letI : ChartedSpace E3 G := chartedSpaceG
  haveI : IsManifold (𝓘(ℚ_[3], E3)) ω G := isManifold_G
  have hchart : ∀ x : G, chartAt E3 x = chartAtG x := fun _ => rfl
  refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · rw [contMDiff_iff]
    refine ⟨continuous_mul, fun ⟨x₁, x₂⟩ y => ?_⟩
    let I2 := 𝓘(ℚ_[3], E3).prod 𝓘(ℚ_[3], E3)
    let s := (extChartAt I2 (x₁, x₂)).target ∩
      (extChartAt I2 (x₁, x₂)).symm ⁻¹'
        (fun p : G × G => p.1 * p.2) ⁻¹' (extChartAt (𝓘(ℚ_[3], E3)) y).source
    have hs_sub : s ⊆ ball01 ×ˢ ball01 := by
      rintro ⟨v₁, v₂⟩ ⟨hv, _⟩
      rw [extChartAt_prod] at hv
      have h1 : v₁ ∈ (extChartAt (𝓘(ℚ_[3], E3)) x₁).target := hv.1
      have h2 : v₂ ∈ (extChartAt (𝓘(ℚ_[3], E3)) x₂).target := hv.2
      rw [extChartAt_target] at h1 h2
      simp only [hchart, chartAtG, modelWithCornersSelf_coe_symm, Set.preimage_id_eq, id_eq] at h1 h2
      exact ⟨h1.1, h2.1⟩
    have hcongr : Set.EqOn (extChartAt (𝓘(ℚ_[3], E3)) y ∘ (fun p : G × G => p.1 * p.2) ∘
        (extChartAt I2 (x₁, x₂)).symm)
        (fun p : E3 × E3 => extractMat (coeRat (y⁻¹ * x₁) * psiMat p.1 * coeRat x₂ * psiMat p.2)) s := by
      rintro ⟨v₁, v₂⟩ hv
      have hv1 : v₁ ∈ ball01 := (hs_sub hv).1
      have hv2 : v₂ ∈ ball01 := (hs_sub hv).2
      change chartAtG y ((chartAtG x₁).symm v₁ * (chartAtG x₂).symm v₂) = _
      rw [chartAtG_symm_apply hv1, chartAtG_symm_apply hv2]
      change extractMat (coeRat (y⁻¹ * (x₁ * psi v₁ hv1 * (x₂ * psi v₂ hv2)))) = _
      rw [show y⁻¹ * (x₁ * psi v₁ hv1 * (x₂ * psi v₂ hv2)) =
          (y⁻¹ * x₁) * psi v₁ hv1 * x₂ * psi v₂ hv2 by group]
      rw [coeRat_mul, coeRat_mul, coeRat_mul, coeRat_psi, coeRat_psi]
    refine ContDiffOn.congr ?_ hcongr
    have hp1 : ∀ a b, ContDiffOn ℚ_[3] ω (fun p : E3 × E3 => psiMat p.1 a b) (ball01 ×ˢ ball01) :=
      fun a b => (contDiffOn_psiMat a b).comp contDiff_fst.contDiffOn fun p hp => hp.1
    have hp2 : ∀ a b, ContDiffOn ℚ_[3] ω (fun p : E3 × E3 => psiMat p.2 a b) (ball01 ×ˢ ball01) :=
      fun a b => (contDiffOn_psiMat a b).comp contDiff_snd.contDiffOn fun p hp => hp.2
    have h1 : ∀ a b, ContDiffOn ℚ_[3] ω
        (fun p : E3 × E3 => (coeRat (y⁻¹ * x₁) * psiMat p.1) a b) (ball01 ×ˢ ball01) :=
      contDiffOn_mat_mul (fun _ _ => contDiffOn_const) hp1
    have h2 : ∀ a b, ContDiffOn ℚ_[3] ω
        (fun p : E3 × E3 => (coeRat (y⁻¹ * x₁) * psiMat p.1 * coeRat x₂) a b) (ball01 ×ˢ ball01) :=
      contDiffOn_mat_mul h1 (fun _ _ => contDiffOn_const)
    have h3 : ∀ a b, ContDiffOn ℚ_[3] ω
        (fun p : E3 × E3 => (coeRat (y⁻¹ * x₁) * psiMat p.1 * coeRat x₂ * psiMat p.2) a b)
        (ball01 ×ˢ ball01) :=
      contDiffOn_mat_mul h2 hp2
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · exact ((h3 0 0).sub contDiffOn_const).mono hs_sub
    · exact (h3 0 1).mono hs_sub
    · exact (h3 1 0).mono hs_sub
  · rw [contMDiff_iff]
    refine ⟨continuous_inv, fun x y => ?_⟩
    let s := (extChartAt (𝓘(ℚ_[3], E3)) x).target ∩
      (extChartAt (𝓘(ℚ_[3], E3)) x).symm ⁻¹' (Inv.inv : G → G) ⁻¹' (extChartAt (𝓘(ℚ_[3], E3)) y).source
    have hs_sub : s ⊆ ball01 := by
      rintro v ⟨hv, _⟩
      rw [extChartAt_target] at hv
      simp only [hchart, chartAtG, modelWithCornersSelf_coe_symm,
        Set.preimage_id_eq, id_eq] at hv
      exact hv.1
    have hcongr : Set.EqOn (extChartAt (𝓘(ℚ_[3], E3)) y ∘ (Inv.inv : G → G) ∘
        (extChartAt (𝓘(ℚ_[3], E3)) x).symm)
        (fun v : E3 => extractMat (coeRat y⁻¹ * psiMatInv v * coeRat x⁻¹)) s := by
      rintro v hv
      have hv1 : v ∈ ball01 := hs_sub hv
      change chartAtG y ((chartAtG x).symm v)⁻¹ = _
      rw [chartAtG_symm_apply hv1]
      change extractMat (coeRat (y⁻¹ * (x * psi v hv1)⁻¹)) = _
      rw [_root_.mul_inv_rev, ← mul_assoc, coeRat_mul, coeRat_mul, coeRat_psi_inv]
    refine ContDiffOn.congr ?_ hcongr
    have h1 : ∀ a b, ContDiffOn ℚ_[3] ω
        (fun v : E3 => (coeRat y⁻¹ * psiMatInv v) a b) ball01 :=
      contDiffOn_mat_mul (fun _ _ => contDiffOn_const) contDiffOn_psiMatInv
    have h2 : ∀ a b, ContDiffOn ℚ_[3] ω
        (fun v : E3 => (coeRat y⁻¹ * psiMatInv v * coeRat x⁻¹) a b) ball01 :=
      contDiffOn_mat_mul h1 (fun _ _ => contDiffOn_const)
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · exact ((h2 0 0).sub contDiffOn_const).mono hs_sub
    · exact (h2 0 1).mono hs_sub
    · exact (h2 1 0).mono hs_sub

lemma isPAdicAnalytic_G : OMA.S_mo_441580.IsPAdicAnalytic 3 G :=
  ⟨3, chartedSpaceG, isManifold_G, lieGroup_G⟩

end

end OMA.P_mo_441580

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441580.main) := by
  intro hmain
  have htor := hmain 3 OMA.P_mo_441580.G
    OMA.P_mo_441580.isProPGroup_G
    OMA.P_mo_441580.isPAdicAnalytic_G
    OMA.P_mo_441580.isJustInfinite_G
    OMA.P_mo_441580.not_isSolvable_G
  let gA : OMA.P_mo_441580.G := ⟨OMA.P_mo_441580.matA, OMA.P_mo_441580.mem_S_matA⟩
  have hgA3 : gA ^ 3 = 1 := Subtype.ext OMA.P_mo_441580.matA_pow_three
  have hgA1 : gA = 1 := htor gA 3 (by decide) hgA3
  exact OMA.P_mo_441580.matA_ne_one (congr_arg Subtype.val hgA1)
