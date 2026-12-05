import OMAStatements.S_mo_443344

open scoped BigOperators
open OMA.S_mo_443344

namespace OMA.P_mo_443344

/-! ## Step 1: Combinatorics of Hamming distance on `{0, 1}^n` -/

def zeroVec (n : ℕ) : Fin n → Bool := fun _ => false

def xorVec {n : ℕ} (u v : Fin n → Bool) : Fin n → Bool := fun i => xor (u i) (v i)

@[simp] lemma xorVec_invol {n : ℕ} (u v : Fin n → Bool) : xorVec u (xorVec u v) = v := by
  ext i
  simp [xorVec]

lemma hammingDist_eq_xorVec {n : ℕ} (u v : Fin n → Bool) :
    hammingDist u v = hammingDist (xorVec u v) (zeroVec n) := by
  simp only [hammingDist, xorVec, zeroVec]
  congr 1
  ext i
  cases h1 : u i <;> cases h2 : v i <;> simp [h1, h2]

noncomputable def badVecs (n : ℕ) (γ : ℝ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun v : Fin n → Bool => (hammingDist v (zeroVec n) : ℝ) < γ * (n : ℝ))

noncomputable def goodVecs (n : ℕ) (γ : ℝ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun v : Fin n → Bool => γ * (n : ℝ) ≤ (hammingDist v (zeroVec n) : ℝ))

lemma card_goodVecs_add_badVecs (n : ℕ) (γ : ℝ) :
    (goodVecs n γ).card + (badVecs n γ).card = 2 ^ n := by
  have hcompl : goodVecs n γ = (badVecs n γ)ᶜ := by
    ext v
    simp [goodVecs, badVecs, not_lt]
  have hle : (badVecs n γ).card ≤ 2 ^ n := by
    calc (badVecs n γ).card ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_le_univ _
      _ = 2 ^ n := by simp
  rw [hcompl, Finset.card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  omega

lemma pairTailProb_eq (n : ℕ) (γ : ℝ) :
    pairTailProb n γ = ((badVecs n γ).card : ℝ) / (2 : ℝ) ^ n := by
  rfl

lemma one_sub_pairTailProb (n : ℕ) (γ : ℝ) :
    1 - pairTailProb n γ = ((goodVecs n γ).card : ℝ) / (2 : ℝ) ^ n := by
  rw [pairTailProb_eq]
  have hc : ((goodVecs n γ).card : ℝ) + ((badVecs n γ).card : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast card_goodVecs_add_badVecs n γ
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2]
  linarith

lemma pairTailProb_nonneg (n : ℕ) (γ : ℝ) : 0 ≤ pairTailProb n γ := by
  rw [pairTailProb_eq]
  positivity

lemma pairTailProb_le_one (n : ℕ) (γ : ℝ) : pairTailProb n γ ≤ 1 := by
  rw [pairTailProb_eq, div_le_one (by positivity)]
  have hle : (badVecs n γ).card ≤ 2 ^ n := by
    calc (badVecs n γ).card ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_le_univ _
      _ = 2 ^ n := by simp
  exact_mod_cast hle

lemma minGapProb_nonneg (N n : ℕ) (γ : ℝ) : 0 ≤ minGapProb N n γ := by
  unfold minGapProb
  positivity

lemma minGapProb_le_one (N n : ℕ) (γ : ℝ) : minGapProb N n γ ≤ 1 := by
  unfold minGapProb
  rw [div_le_one (by positivity)]
  have hle : (Finset.univ.filter (fun x : Fin N → (Fin n → Bool) =>
      ∀ i j : Fin N, i ≠ j → γ * (n : ℝ) ≤ (hammingDist (x i) (x j) : ℝ))).card ≤
      (Finset.univ : Finset (Fin N → (Fin n → Bool))).card := Finset.card_le_univ _
  have hcard : (Finset.univ : Finset (Fin N → (Fin n → Bool))).card = 2 ^ (N * n) := by
    simp [Fintype.card_bool, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [hcard] at hle
  exact_mod_cast hle

lemma card_pair_bad {N n : ℕ} (γ : ℝ) {i j : Fin N} (hij : i ≠ j) :
    (Finset.univ.filter (fun x : Fin N → (Fin n → Bool) =>
      (hammingDist (x i) (x j) : ℝ) < γ * (n : ℝ))).card =
      2 ^ ((N - 1) * n) * (badVecs n γ).card := by
  let φ : (Fin N → (Fin n → Bool)) ≃ ({k : Fin N // k ≠ j} → (Fin n → Bool)) × (Fin n → Bool) :=
    { toFun := fun x => (fun k => x k.1, xorVec (x i) (x j))
      invFun := fun p k => if hk : k = j then xorVec (p.1 ⟨i, hij⟩) p.2 else p.1 ⟨k, hk⟩
      left_inv := fun x => by
        ext k m
        by_cases hk : k = j
        · subst hk; simp [xorVec]
        · simp [hk]
      right_inv := fun p => by
        ext k m
        · simp [k.2]
        · simp [hij, xorVec] }
  have hsub : ∀ x, ((hammingDist (x i) (x j) : ℝ) < γ * (n : ℝ) ↔ (φ x).2 ∈ badVecs n γ) := by
    intro x
    rw [hammingDist_eq_xorVec (x i) (x j)]
    simp only [φ, Equiv.coe_fn_mk, badVecs, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcard : (Finset.univ.filter (fun x : Fin N → (Fin n → Bool) =>
      (hammingDist (x i) (x j) : ℝ) < γ * (n : ℝ))).card =
      (Finset.univ.filter (fun p : ({k : Fin N // k ≠ j} → (Fin n → Bool)) × (Fin n → Bool) =>
        p.2 ∈ badVecs n γ)).card := by
    refine Finset.card_bij (fun x _ => φ x) (fun x hx => ?_) (fun x y _ _ h => φ.injective h)
      (fun p hp => ⟨φ.symm p, ?_, φ.apply_symm_apply p⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (hsub x).mp hx
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact (hsub (φ.symm p)).mpr (by simpa using hp)
  rw [hcard]
  have hprod : Finset.univ.filter (fun p : ({k : Fin N // k ≠ j} → (Fin n → Bool)) × (Fin n → Bool) =>
      p.2 ∈ badVecs n γ) = Finset.univ ×ˢ badVecs n γ := by
    ext ⟨a, b⟩; simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  have hc_sub : (Finset.univ.filter (fun k : Fin N => k ≠ j)).card = N - 1 := by
    have : Finset.univ.filter (fun k : Fin N => k ≠ j) = Finset.univ.erase j := by
      ext k; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hsub_eq : Fintype.card {k : Fin N // k ≠ j} = N - 1 := by
    rw [Fintype.card_subtype]
    exact hc_sub
  rw [hsub_eq, ← pow_mul, mul_comm n (N - 1)]

lemma card_pairs_lt (N : ℕ) :
    (Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)).card = N.choose 2 := by
  let S := Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)
  let T := Finset.powersetCard 2 (Finset.univ : Finset (Fin N))
  have hcard : S.card = T.card := by
    refine Finset.card_bij (fun p _ => {p.1, p.2}) (fun p hp => ?_) (fun p hp q hq h => ?_)
      (fun A hA => ?_)
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [T, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact Finset.card_pair hp.ne
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      have h1 : p.1 ∈ ({q.1, q.2} : Finset (Fin N)) := by rw [← h]; simp
      have h2 : p.2 ∈ ({q.1, q.2} : Finset (Fin N)) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hp.ne
      · exact Prod.ext h1 h2
      · exfalso; exact lt_asymm hp (h1 ▸ h2 ▸ hq)
      · exact absurd (h1.trans h2.symm) hp.ne
    · simp only [T, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hA
      rcases Finset.card_eq_two.mp hA with ⟨a, b, hab, rfl⟩
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · refine ⟨(a, b), ?_, rfl⟩
        simp [S, hlt]
      · exact absurd rfl hab
      · refine ⟨(b, a), ?_, by ext x; simp [or_comm]⟩
        simp [S, hgt]
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma union_lower_bound (N n : ℕ) (γ : ℝ) :
    1 - (N.choose 2 : ℝ) * pairTailProb n γ ≤ minGapProb N n γ := by
  by_cases hN : N < 2
  · have hc0 : N.choose 2 = 0 := Nat.choose_eq_zero_of_lt hN
    rw [hc0]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    have hall : ∀ x : Fin N → (Fin n → Bool), ∀ i j : Fin N, i ≠ j →
        γ * (n : ℝ) ≤ (hammingDist (x i) (x j) : ℝ) := by
      intro x i j hij
      exfalso
      rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      apply hij
      ext
      omega
    have hcard : (Finset.univ.filter (fun x : Fin N → (Fin n → Bool) =>
        ∀ i j : Fin N, i ≠ j → γ * (n : ℝ) ≤ (hammingDist (x i) (x j) : ℝ))).card = 2 ^ (N * n) := by
      rw [Finset.filter_true_of_mem (fun x _ => hall x)]
      simp [Fintype.card_bool, Fintype.card_fin, ← pow_mul, mul_comm]
    simp [minGapProb, hcard]
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  let good := Finset.univ.filter (fun x : Fin N → (Fin n → Bool) =>
    ∀ i j : Fin N, i ≠ j → γ * (n : ℝ) ≤ (hammingDist (x i) (x j) : ℝ))
  let bad := goodᶜ
  let pairs := Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)
  have hbad_sub : bad ⊆ pairs.biUnion (fun p =>
      Finset.univ.filter (fun x : Fin N → (Fin n → Bool) =>
        (hammingDist (x p.1) (x p.2) : ℝ) < γ * (n : ℝ))) := by
    intro x hx
    simp only [bad, good, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      not_forall, not_le] at hx
    rcases hx with ⟨i, j, hij, hlt⟩
    rcases lt_trichotomy i j with hlt_ij | rfl | hgt_ij
    · exact Finset.mem_biUnion.mpr ⟨(i, j), by simp [pairs, hlt_ij], by simp [hlt]⟩
    · exact absurd rfl hij
    · refine Finset.mem_biUnion.mpr ⟨(j, i), by simp [pairs, hgt_ij], ?_⟩
      simpa [hammingDist_comm] using hlt
  have hcard_bad : bad.card ≤ N.choose 2 * (2 ^ ((N - 1) * n) * (badVecs n γ).card) := by
    calc bad.card ≤ (pairs.biUnion (fun p => Finset.univ.filter (fun x : Fin N → (Fin n → Bool) =>
          (hammingDist (x p.1) (x p.2) : ℝ) < γ * (n : ℝ)))).card := Finset.card_le_card hbad_sub
      _ ≤ ∑ p ∈ pairs, (Finset.univ.filter (fun x : Fin N → (Fin n → Bool) =>
          (hammingDist (x p.1) (x p.2) : ℝ) < γ * (n : ℝ))).card := Finset.card_biUnion_le
      _ = ∑ _p ∈ pairs, 2 ^ ((N - 1) * n) * (badVecs n γ).card := by
          refine Finset.sum_congr rfl fun p hp => ?_
          simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact card_pair_bad γ hp.ne
      _ = pairs.card * (2 ^ ((N - 1) * n) * (badVecs n γ).card) := by simp
      _ = N.choose 2 * (2 ^ ((N - 1) * n) * (badVecs n γ).card) := by rw [card_pairs_lt]
  have hcompl : good.card + bad.card = 2 ^ (N * n) := by
    have hle : good.card ≤ 2 ^ (N * n) := by
      calc good.card ≤ (Finset.univ : Finset (Fin N → (Fin n → Bool))).card := Finset.card_le_univ _
        _ = 2 ^ (N * n) := by simp [Fintype.card_bool, Fintype.card_fin, ← pow_mul, mul_comm]
    simp only [bad, Finset.card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      ← pow_mul, mul_comm n N]
    omega
  have hcomplR : (good.card : ℝ) + (bad.card : ℝ) = (2 : ℝ) ^ (N * n) := by
    exact_mod_cast hcompl
  have hbadR : (bad.card : ℝ) ≤ (N.choose 2 : ℝ) * ((2 : ℝ) ^ ((N - 1) * n) * ((badVecs n γ).card : ℝ)) := by
    exact_mod_cast hcard_bad
  have hpow : (2 : ℝ) ^ (N * n) = (2 : ℝ) ^ ((N - 1) * n) * (2 : ℝ) ^ n := by
    have hN1' : (N - 1) * n + n = N * n := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
    rw [← pow_add, hN1']
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (N * n) := by positivity
  rw [pairTailProb_eq]
  change 1 - (N.choose 2 : ℝ) * (((badVecs n γ).card : ℝ) / (2 : ℝ) ^ n) ≤ (good.card : ℝ) / (2 : ℝ) ^ (N * n)
  rw [le_div_iff₀ hpos, mul_comm]
  calc (2 : ℝ) ^ (N * n) * (1 - (N.choose 2 : ℝ) * (((badVecs n γ).card : ℝ) / (2 : ℝ) ^ n))
      = (2 : ℝ) ^ (N * n) - (N.choose 2 : ℝ) * ((2 : ℝ) ^ ((N - 1) * n) * ((badVecs n γ).card : ℝ)) := by
        have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
        rw [hpow]
        field_simp [h2n]
    _ ≤ (2 : ℝ) ^ (N * n) - (bad.card : ℝ) := by linarith
    _ = (good.card : ℝ) := by linarith

lemma upper_bound_indep {N n : ℕ} (hN : 2 ≤ N) (γ : ℝ) :
    minGapProb N n γ ≤ (1 - pairTailProb n γ) ^ (N - 1) := by
  have hNpos : 0 < N := by omega
  let i0 : Fin N := ⟨0, hNpos⟩
  let good := Finset.univ.filter (fun x : Fin N → (Fin n → Bool) =>
    ∀ i j : Fin N, i ≠ j → γ * (n : ℝ) ≤ (hammingDist (x i) (x j) : ℝ))
  let star := Finset.univ.filter (fun x : Fin N → (Fin n → Bool) =>
    ∀ j : Fin N, j ≠ i0 → γ * (n : ℝ) ≤ (hammingDist (x i0) (x j) : ℝ))
  have hsub : good ⊆ star := by
    intro x hx
    simp only [good, star, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro j hj
    exact hx i0 j hj.symm
  let φ : (Fin N → (Fin n → Bool)) ≃ (Fin n → Bool) × ({k : Fin N // k ≠ i0} → (Fin n → Bool)) :=
    { toFun := fun x => (x i0, fun k => xorVec (x i0) (x k.1))
      invFun := fun p k => if hk : k = i0 then p.1 else xorVec p.1 (p.2 ⟨k, hk⟩)
      left_inv := fun x => by
        ext k m
        by_cases hk : k = i0
        · subst hk; simp
        · simp [hk, xorVec]
      right_inv := fun p => by
        ext k m
        · simp
        · simp [k.2, xorVec] }
  have hstar_card : star.card = 2 ^ n * (goodVecs n γ).card ^ (N - 1) := by
    have hbij : star.card = (Finset.univ.filter
        (fun p : (Fin n → Bool) × ({k : Fin N // k ≠ i0} → (Fin n → Bool)) =>
          ∀ k, p.2 k ∈ goodVecs n γ)).card := by
      refine Finset.card_bij (fun x _ => φ x) (fun x hx => ?_) (fun x y _ _ h => φ.injective h)
        (fun p hp => ⟨φ.symm p, ?_, φ.apply_symm_apply p⟩)
      · simp only [star, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        intro k
        simp only [φ, Equiv.coe_fn_mk, goodVecs, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hammingDist_eq_xorVec]
        exact hx k.1 k.2
      · simp only [star, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        intro j hj
        have hmem := hp ⟨j, hj⟩
        simp only [goodVecs, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        have h1 : φ.symm p i0 = p.1 := by simp [φ]
        have h2 : φ.symm p j = xorVec p.1 (p.2 ⟨j, hj⟩) := by simp [φ, hj]
        rw [h1, h2, hammingDist_eq_xorVec, xorVec_invol]
        exact hmem
    rw [hbij]
    have hprod : Finset.univ.filter
        (fun p : (Fin n → Bool) × ({k : Fin N // k ≠ i0} → (Fin n → Bool)) =>
          ∀ k, p.2 k ∈ goodVecs n γ) =
        (Finset.univ : Finset (Fin n → Bool)) ×ˢ
          (Fintype.piFinset (fun _ : {k : Fin N // k ≠ i0} => goodVecs n γ)) := by
      ext ⟨a, b⟩; simp [Fintype.mem_piFinset]
    rw [hprod, Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hsub_card : Fintype.card {k : Fin N // k ≠ i0} = N - 1 := by
      rw [Fintype.card_subtype]
      have : Finset.univ.filter (fun k : Fin N => k ≠ i0) = Finset.univ.erase i0 := by
        ext k; simp
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
    rw [hsub_card]
  have hgood_le : (good.card : ℝ) ≤ (2 : ℝ) ^ n * ((goodVecs n γ).card : ℝ) ^ (N - 1) := by
    exact_mod_cast (Finset.card_le_card hsub).trans_eq hstar_card
  have hpow : (2 : ℝ) ^ (N * n) = (2 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ (N - 1) := by
    have hN1 : n + n * (N - 1) = N * n := by
      calc n + n * (N - 1) = n * (1 + (N - 1)) := by ring
        _ = n * N := by rw [Nat.add_sub_cancel' hNpos]
        _ = N * n := mul_comm n N
    rw [← pow_mul, ← pow_add, hN1]
  rw [one_sub_pairTailProb]
  change (good.card : ℝ) / (2 : ℝ) ^ (N * n) ≤ (((goodVecs n γ).card : ℝ) / (2 : ℝ) ^ n) ^ (N - 1)
  rw [div_pow, hpow]
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc (good.card : ℝ) * ((2 : ℝ) ^ n) ^ (N - 1)
      ≤ ((2 : ℝ) ^ n * ((goodVecs n γ).card : ℝ) ^ (N - 1)) * ((2 : ℝ) ^ n) ^ (N - 1) := by gcongr
    _ = ((goodVecs n γ).card : ℝ) ^ (N - 1) * ((2 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ (N - 1)) := by ring

lemma card_two_pairs_bad {N n : ℕ} (γ : ℝ) {p q : Fin N × Fin N}
    (hp : p.1 < p.2) (hq : q.1 < q.2) (hpq : p ≠ q) :
    (Finset.univ.filter (fun x : Fin N → (Fin n → Bool) =>
      (hammingDist (x p.1) (x p.2) : ℝ) < γ * (n : ℝ) ∧
      (hammingDist (x q.1) (x q.2) : ℝ) < γ * (n : ℝ))).card =
      2 ^ ((N - 2) * n) * (badVecs n γ).card ^ 2 := by
  have hex : ∃ u v p' q' : Fin N,
      u ≠ v ∧ u ≠ p' ∧ v ≠ p' ∧ u ≠ q' ∧ v ≠ q' ∧
      (∀ x : Fin N → (Fin n → Bool),
        hammingDist (x p.1) (x p.2) = hammingDist (x p') (x u) ∧
        hammingDist (x q.1) (x q.2) = hammingDist (x q') (x v)) := by
    by_cases hp1 : p.1 ≠ q.1 ∧ p.1 ≠ q.2
    · by_cases hp2 : p.2 ≠ q.1 ∧ p.2 ≠ q.2
      · refine ⟨p.2, q.2, p.1, q.1, hp2.2, hp.ne', hp1.2.symm, hp2.1, hq.ne', fun x => ⟨rfl, rfl⟩⟩
      · by_cases h21 : p.2 = q.1
        · refine ⟨p.1, q.2, p.2, q.1, hp1.2, hp.ne, h21 ▸ hq.ne', hp1.1, hq.ne', fun x =>
            ⟨hammingDist_comm _ _, rfl⟩⟩
        · have h22 : p.2 = q.2 := by tauto
          refine ⟨p.1, q.1, p.2, q.2, hp1.1, hp.ne, h22 ▸ hq.ne, hp1.2, hq.ne, fun x =>
            ⟨hammingDist_comm _ _, hammingDist_comm _ _⟩⟩
    · by_cases h11 : p.1 = q.1
      · have hne2 : p.2 ≠ q.2 := fun h => hpq (Prod.ext h11 h)
        refine ⟨p.2, q.2, p.1, q.1, hne2, hp.ne', h11 ▸ hq.ne', h11 ▸ hp.ne', hq.ne',
          fun x => ⟨rfl, rfl⟩⟩
      · have h12 : p.1 = q.2 := by tauto
        refine ⟨p.2, q.1, p.1, q.2, ?_, hp.ne', h12 ▸ hq.ne, h12 ▸ hp.ne', hq.ne,
          fun x => ⟨rfl, hammingDist_comm _ _⟩⟩
        intro h
        have hp_lt : p.1.1 < p.2.1 := hp
        have hq_lt : q.1.1 < q.2.1 := hq
        have h12' : p.1.1 = q.2.1 := congrArg Fin.val h12
        have h' : p.2.1 = q.1.1 := congrArg Fin.val h
        omega
  rcases hex with ⟨u, v, p', q', huv, hup, hvp, huq, hvq, hdist⟩
  let φ : (Fin N → (Fin n → Bool)) ≃
      ({k : Fin N // k ≠ u ∧ k ≠ v} → (Fin n → Bool)) × (Fin n → Bool) × (Fin n → Bool) :=
    { toFun := fun x => (fun k => x k.1, xorVec (x p') (x u), xorVec (x q') (x v))
      invFun := fun t k =>
        if hk1 : k = u then xorVec (t.1 ⟨p', hup.symm, hvp.symm⟩) t.2.1
        else if hk2 : k = v then xorVec (t.1 ⟨q', huq.symm, hvq.symm⟩) t.2.2
        else t.1 ⟨k, hk1, hk2⟩
      left_inv := fun x => by
        ext k m
        by_cases hk1 : k = u
        · subst hk1; simp [xorVec]
        · by_cases hk2 : k = v
          · subst hk2; simp [hk1, xorVec]
          · simp [hk1, hk2]
      right_inv := fun t => by
        ext k m
        · simp [k.2.1, k.2.2]
        · simp [hup.symm, hvp.symm, xorVec]
        · simp [huv.symm, huq.symm, hvq.symm, xorVec] }
  have hsub : ∀ x, ((hammingDist (x p.1) (x p.2) : ℝ) < γ * (n : ℝ) ∧
      (hammingDist (x q.1) (x q.2) : ℝ) < γ * (n : ℝ) ↔
      (φ x).2.1 ∈ badVecs n γ ∧ (φ x).2.2 ∈ badVecs n γ) := by
    intro x
    rw [(hdist x).1, (hdist x).2, hammingDist_eq_xorVec (x p') (x u),
      hammingDist_eq_xorVec (x q') (x v)]
    simp only [φ, Equiv.coe_fn_mk, badVecs, Finset.mem_filter, Finset.mem_univ, true_and]
  have hbij : (Finset.univ.filter (fun x : Fin N → (Fin n → Bool) =>
      (hammingDist (x p.1) (x p.2) : ℝ) < γ * (n : ℝ) ∧
      (hammingDist (x q.1) (x q.2) : ℝ) < γ * (n : ℝ))).card =
      (Finset.univ.filter (fun t : ({k : Fin N // k ≠ u ∧ k ≠ v} → (Fin n → Bool)) ×
          (Fin n → Bool) × (Fin n → Bool) =>
        t.2.1 ∈ badVecs n γ ∧ t.2.2 ∈ badVecs n γ)).card := by
    refine Finset.card_bij (fun x _ => φ x) (fun x hx => ?_) (fun x y _ _ h => φ.injective h)
      (fun t ht => ⟨φ.symm t, ?_, φ.apply_symm_apply t⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (hsub x).mp hx
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact (hsub (φ.symm t)).mpr (by simpa using ht)
  rw [hbij]
  have hprod : Finset.univ.filter (fun t : ({k : Fin N // k ≠ u ∧ k ≠ v} → (Fin n → Bool)) ×
        (Fin n → Bool) × (Fin n → Bool) =>
      t.2.1 ∈ badVecs n γ ∧ t.2.2 ∈ badVecs n γ) =
      Finset.univ ×ˢ (badVecs n γ ×ˢ badVecs n γ) := by
    ext ⟨a, b, c⟩; simp
  rw [hprod, Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hsub_card : Fintype.card {k : Fin N // k ≠ u ∧ k ≠ v} = N - 2 := by
    rw [Fintype.card_subtype]
    have : Finset.univ.filter (fun k : Fin N => k ≠ u ∧ k ≠ v) = (Finset.univ.erase u).erase v := by
      ext k; simp [and_comm]
    rw [this, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    omega
  rw [hsub_card, ← pow_mul, mul_comm n (N - 2)]
  ring

lemma upper_bound_chebyshev {N n : ℕ} (hN : 2 ≤ N) (γ : ℝ)
    (hE : 0 < (N.choose 2 : ℝ) * pairTailProb n γ) :
    minGapProb N n γ ≤ 1 / ((N.choose 2 : ℝ) * pairTailProb n γ) := by
  let Ω := (Finset.univ : Finset (Fin N → (Fin n → Bool)))
  let pairs := Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)
  let ind : (Fin N × Fin N) → (Fin N → (Fin n → Bool)) → ℝ :=
    fun p x => if (hammingDist (x p.1) (x p.2) : ℝ) < γ * (n : ℝ) then 1 else 0
  let W : (Fin N → (Fin n → Bool)) → ℝ := fun x => ∑ p ∈ pairs, ind p x
  let E : ℝ := (N.choose 2 : ℝ) * pairTailProb n γ
  let M : ℝ := (2 : ℝ) ^ (N * n)
  have hM : 0 < M := by positivity
  have hsum1 : ∑ x ∈ Ω, W x = M * E := by
    calc ∑ x ∈ Ω, W x = ∑ p ∈ pairs, ∑ x ∈ Ω, ind p x := Finset.sum_comm
      _ = ∑ p ∈ pairs, (((Finset.univ.filter (fun x : Fin N → (Fin n → Bool) =>
            (hammingDist (x p.1) (x p.2) : ℝ) < γ * (n : ℝ))).card : ℝ)) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp [ind, Ω]
      _ = ∑ p ∈ pairs, ((2 : ℝ) ^ ((N - 1) * n) * ((badVecs n γ).card : ℝ)) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact_mod_cast card_pair_bad γ hp.ne
      _ = (pairs.card : ℝ) * ((2 : ℝ) ^ ((N - 1) * n) * ((badVecs n γ).card : ℝ)) := by simp
      _ = M * E := by
          dsimp only [E]
          rw [card_pairs_lt, pairTailProb_eq]
          have hpow : M = (2 : ℝ) ^ ((N - 1) * n) * (2 : ℝ) ^ n := by
            have hN1 : (N - 1) * n + n = N * n := by
              rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
            simp only [M, ← pow_add, hN1]
          rw [hpow]
          have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp [h2n]
  have hsum2 : ∑ x ∈ Ω, W x ^ 2 ≤ M * (E + E ^ 2) := by
    have hsq : ∀ x, W x ^ 2 = ∑ p ∈ pairs, ∑ q ∈ pairs, ind p x * ind q x := by
      intro x; simp only [W, sq, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    calc ∑ x ∈ Ω, W x ^ 2
        = ∑ p ∈ pairs, ∑ q ∈ pairs, ∑ x ∈ Ω, ind p x * ind q x := by
          simp_rw [hsq]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ p ∈ pairs, (∑ x ∈ Ω, ind p x * ind p x +
            ∑ q ∈ pairs.erase p, ∑ x ∈ Ω, ind p x * ind q x) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [← Finset.add_sum_erase pairs (fun q => ∑ x ∈ Ω, ind p x * ind q x) hp]
      _ = ∑ p ∈ pairs, (M * pairTailProb n γ +
            ∑ _q ∈ pairs.erase p, M * pairTailProb n γ ^ 2) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          congr 1
          · have : ∀ x, ind p x * ind p x = ind p x := by
              intro x; by_cases h : (hammingDist (x p.1) (x p.2) : ℝ) < γ * (n : ℝ) <;> simp [ind, h]
            simp_rw [this]
            have h1 : ∑ x ∈ Ω, ind p x = ((Finset.univ.filter (fun x : Fin N → (Fin n → Bool) =>
                (hammingDist (x p.1) (x p.2) : ℝ) < γ * (n : ℝ))).card : ℝ) := by
              simp [ind, Ω]
            rw [h1]
            have hc := card_pair_bad (n := n) γ hp.ne
            have hcR : ((Finset.univ.filter (fun x : Fin N → (Fin n → Bool) =>
                (hammingDist (x p.1) (x p.2) : ℝ) < γ * (n : ℝ))).card : ℝ) =
                (2 : ℝ) ^ ((N - 1) * n) * ((badVecs n γ).card : ℝ) := by exact_mod_cast hc
            rw [hcR, pairTailProb_eq]
            have hpow : M = (2 : ℝ) ^ ((N - 1) * n) * (2 : ℝ) ^ n := by
              have hN1 : (N - 1) * n + n = N * n := by
                rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
              simp only [M, ← pow_add, hN1]
            rw [hpow]
            have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
            field_simp [h2n]
          · refine Finset.sum_congr rfl fun q hq => ?_
            have hqp := Finset.mem_erase.mp hq
            have hqlt : q.1 < q.2 := by
              have := hqp.2
              simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at this
              exact this
            have h2 : ∑ x ∈ Ω, ind p x * ind q x = ((Finset.univ.filter (fun x : Fin N → (Fin n → Bool) =>
                (hammingDist (x p.1) (x p.2) : ℝ) < γ * (n : ℝ) ∧
                (hammingDist (x q.1) (x q.2) : ℝ) < γ * (n : ℝ))).card : ℝ) := by
              have : ∀ x, ind p x * ind q x = if ((hammingDist (x p.1) (x p.2) : ℝ) < γ * (n : ℝ) ∧
                  (hammingDist (x q.1) (x q.2) : ℝ) < γ * (n : ℝ)) then 1 else 0 := by
                intro x
                by_cases h1 : (hammingDist (x p.1) (x p.2) : ℝ) < γ * (n : ℝ) <;>
                  by_cases h2 : (hammingDist (x q.1) (x q.2) : ℝ) < γ * (n : ℝ) <;>
                  simp [ind, h1, h2]
              simp_rw [this]
              simp [Ω]
            rw [h2]
            have hc2 := card_two_pairs_bad (n := n) γ hp hqlt hqp.1.symm
            have hc2R : ((Finset.univ.filter (fun x : Fin N → (Fin n → Bool) =>
                (hammingDist (x p.1) (x p.2) : ℝ) < γ * (n : ℝ) ∧
                (hammingDist (x q.1) (x q.2) : ℝ) < γ * (n : ℝ))).card : ℝ) =
                (2 : ℝ) ^ ((N - 2) * n) * ((badVecs n γ).card : ℝ) ^ 2 := by exact_mod_cast hc2
            rw [hc2R, pairTailProb_eq]
            have hpow : M = (2 : ℝ) ^ ((N - 2) * n) * ((2 : ℝ) ^ n) ^ 2 := by
              have hN2 : (N - 2) * n + n * 2 = N * n := by
                have h2le : 2 ≤ N := by
                  have hp1 := p.1.isLt; have hp2 := p.2.isLt
                  have hq1 := q.1.isLt; have hq2 := q.2.isLt
                  have hplt : p.1.1 < p.2.1 := hp
                  have hqlt' : q.1.1 < q.2.1 := hqlt
                  by_contra hlt
                  apply hqp.1
                  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
                rw [mul_comm n 2, ← add_mul, Nat.sub_add_cancel h2le]
              simp only [M, ← pow_mul, ← pow_add, hN2]
            rw [hpow, div_pow]
            have h2n : ((2 : ℝ) ^ n) ^ 2 ≠ 0 := by positivity
            field_simp [h2n]
      _ = (pairs.card : ℝ) * (M * pairTailProb n γ +
            ((pairs.card - 1 : ℕ) : ℝ) * (M * pairTailProb n γ ^ 2)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hconst : ∑ p ∈ pairs, (M * pairTailProb n γ +
                ((pairs.erase p).card : ℝ) * (M * pairTailProb n γ ^ 2)) =
              ∑ _p ∈ pairs, (M * pairTailProb n γ +
                ((pairs.card - 1 : ℕ) : ℝ) * (M * pairTailProb n γ ^ 2)) :=
            Finset.sum_congr rfl fun p hp => by rw [Finset.card_erase_of_mem hp]
          rw [hconst, Finset.sum_const, nsmul_eq_mul]
      _ ≤ M * (E + E ^ 2) := by
          rw [card_pairs_lt]
          have hle1 : ((N.choose 2 - 1 : ℕ) : ℝ) ≤ (N.choose 2 : ℝ) := by
            exact_mod_cast Nat.sub_le (N.choose 2) 1
          have hnn : 0 ≤ M * pairTailProb n γ ^ 2 := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hle1 hnn]
  let good := Finset.univ.filter (fun x : Fin N → (Fin n → Bool) =>
    ∀ i j : Fin N, i ≠ j → γ * (n : ℝ) ≤ (hammingDist (x i) (x j) : ℝ))
  have hgood_W : ∀ x ∈ good, W x = 0 := by
    intro x hx
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hge := hx p.1 p.2 hp.ne
    simp [ind, not_lt.mpr hge]
  have hvar : (good.card : ℝ) * E ^ 2 ≤ ∑ x ∈ Ω, (W x - E) ^ 2 := by
    calc (good.card : ℝ) * E ^ 2 = ∑ x ∈ good, (W x - E) ^ 2 := by
          have : ∑ x ∈ good, (W x - E) ^ 2 = ∑ _x ∈ good, E ^ 2 :=
            Finset.sum_congr rfl fun x hx => by rw [hgood_W x hx]; ring
          rw [this]; simp [mul_comm]
      _ ≤ ∑ x ∈ Ω, (W x - E) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good) (fun _ _ _ => sq_nonneg _)
  have hvar_eq : ∑ x ∈ Ω, (W x - E) ^ 2 = ∑ x ∈ Ω, W x ^ 2 - M * E ^ 2 := by
    have hΩ : (Ω.card : ℝ) = M := by
      simp [Ω, M, Fintype.card_bool, Fintype.card_fin, ← pow_mul, mul_comm]
    calc ∑ x ∈ Ω, (W x - E) ^ 2 = ∑ x ∈ Ω, (W x ^ 2 - 2 * E * W x + E ^ 2) := by
          refine Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ x ∈ Ω, W x ^ 2 - 2 * E * ∑ x ∈ Ω, W x + (Ω.card : ℝ) * E ^ 2 := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = ∑ x ∈ Ω, W x ^ 2 - M * E ^ 2 := by rw [hsum1, hΩ]; ring
  have hbound : (good.card : ℝ) * E ^ 2 ≤ M * E := by linarith
  have hdiv : (good.card : ℝ) * E ≤ M :=
    le_of_mul_le_mul_right (by linarith only [hbound, show E * E = E ^ 2 by ring]) hE
  change (good.card : ℝ) / M ≤ 1 / E
  rw [div_le_div_iff₀ hM hE]
  linarith only [hdiv]

/-! ## Step 2: Binomial sum representation of `pairTailProb` -/

lemma card_hammingDist_eq {n k : ℕ} :
    (Finset.univ.filter (fun v : Fin n → Bool => hammingDist v (zeroVec n) = k)).card =
      n.choose k := by
  let φ : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun v => Finset.univ.filter (fun i => v i = true)
      invFun := fun S i => decide (i ∈ S)
      left_inv := fun v => by ext i; cases h : v i <;> simp [h]
      right_inv := fun S => by ext i; simp }
  have hdist : ∀ v, hammingDist v (zeroVec n) = (φ v).card := by
    intro v
    simp only [hammingDist, zeroVec, φ]
    congr 1
    ext i
    cases v i <;> simp
  have hcard : (Finset.univ.filter (fun v : Fin n → Bool => hammingDist v (zeroVec n) = k)).card =
      (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun v _ => φ v) (fun v hv => ?_) (fun u v _ _ h => φ.injective h)
      (fun S hS => ⟨φ.symm S, ?_, φ.apply_symm_apply S⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdist] at hv
      simp [Finset.mem_powersetCard, hv]
    · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdist]
      simpa using hS
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma card_badVecs_eq_sum_choose (n : ℕ) {γ : ℝ} (_hγ : 0 ≤ γ) :
    (badVecs n γ).card = ∑ k ∈ Finset.range (Nat.ceil (γ * (n : ℝ))), n.choose k := by
  have hpart : badVecs n γ = (Finset.range (Nat.ceil (γ * (n : ℝ)))).biUnion (fun k =>
      Finset.univ.filter (fun v : Fin n → Bool => hammingDist v (zeroVec n) = k)) := by
    ext v
    simp only [badVecs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Nat.lt_ceil]
    constructor
    · intro h
      exact ⟨hammingDist v (zeroVec n), h, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact hk
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ => card_hammingDist_eq
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 := (Finset.mem_filter.mp hv1).2
    have h2 := (Finset.mem_filter.mp hv2).2
    exact hij (h1.symm.trans h2)

lemma pairTailProb_eq_sum_choose (n : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    pairTailProb n γ =
      (∑ k ∈ Finset.range (Nat.ceil (γ * (n : ℝ))), (n.choose k : ℝ)) / (2 : ℝ) ^ n := by
  rw [pairTailProb_eq, card_badVecs_eq_sum_choose n hγ]
  push_cast
  rfl

/-! ## Step 3: Hoeffding and Chernoff bounds -/

lemma cosh_le_exp_half_sq {u : ℝ} (hu : 0 ≤ u) :
    Real.cosh u ≤ Real.exp (u ^ 2 / 2) := by
  let h : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
  have hh_deriv : ∀ x, HasDerivAt h (x * Real.sinh x) x := fun x =>
    (((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)).congr_deriv
      (by simp)
  have hh_mono : MonotoneOn h (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (hh_deriv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 < x := by simpa [interior_Ici] using hx
      rw [(hh_deriv x).deriv]
      exact mul_nonneg hx0.le (Real.sinh_nonneg_iff.mpr hx0.le)
  have hh_nonneg : ∀ x : ℝ, 0 ≤ x → Real.sinh x ≤ x * Real.cosh x := by
    intro x hx
    have := hh_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
    simp only [h, zero_mul, Real.sinh_zero, sub_zero] at this
    linarith
  let g : ℝ → ℝ := fun x => Real.cosh x * Real.exp (-x ^ 2 / 2)
  have hg_deriv : ∀ x, HasDerivAt g ((Real.sinh x - x * Real.cosh x) * Real.exp (-x ^ 2 / 2)) x := by
    intro x
    have h1 := Real.hasDerivAt_cosh x
    have hpow : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x :=
      ((hasDerivAt_pow 2 x).neg.div_const 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2 / 2)) (-x * Real.exp (-x ^ 2 / 2)) x :=
      hpow.exp.congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun x _ => (hg_deriv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 < x := by simpa [interior_Ici] using hx
      rw [(hg_deriv x).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hh_nonneg x hx0.le))
        (Real.exp_pos _).le
  have hg_le : g u ≤ g 0 := hg_anti (by simp : (0 : ℝ) ∈ Set.Ici 0) hu hu
  simp only [g, Real.cosh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    neg_zero, zero_div, Real.exp_zero, mul_one] at hg_le
  have hpos : 0 < Real.exp (u ^ 2 / 2) := Real.exp_pos _
  have h1 := mul_le_mul_of_nonneg_right hg_le hpos.le
  have hmul : Real.cosh u * Real.exp (-u ^ 2 / 2) * Real.exp (u ^ 2 / 2) = Real.cosh u := by
    rw [mul_assoc, ← Real.exp_add, show -u ^ 2 / 2 + u ^ 2 / 2 = 0 by ring, Real.exp_zero, mul_one]
  linarith only [h1, hmul]

lemma pairTailProb_le_hoeffding (n : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    pairTailProb n γ ≤ Real.exp (-2 * (n : ℝ) * (1 / 2 - γ) ^ 2) := by
  rw [pairTailProb_eq_sum_choose n hγ0.le]
  let t : ℝ := 4 * (1 / 2 - γ)
  have ht : 0 ≤ t := by dsimp [t]; linarith
  let m := Nat.ceil (γ * (n : ℝ))
  have hm_le : m ≤ n + 1 := by
    apply Nat.ceil_le.mpr
    have h1 : γ * (n : ℝ) ≤ (n : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg n) (by linarith)
    have h2 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact h1.trans h2
  have hterm : ∀ k ∈ Finset.range m,
      (n.choose k : ℝ) ≤ (n.choose k : ℝ) * Real.exp (t * (γ * (n : ℝ) - (k : ℝ))) := by
    intro k hk
    rw [Finset.mem_range, Nat.lt_ceil] at hk
    refine le_mul_of_one_le_right (by positivity) ?_
    exact Real.one_le_exp (mul_nonneg ht (by linarith))
  have hsum_le : ∑ k ∈ Finset.range m, (n.choose k : ℝ) ≤
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * Real.exp (t * (γ * (n : ℝ) - (k : ℝ))) := by
    calc ∑ k ∈ Finset.range m, (n.choose k : ℝ)
        ≤ ∑ k ∈ Finset.range m, (n.choose k : ℝ) * Real.exp (t * (γ * (n : ℝ) - (k : ℝ))) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * Real.exp (t * (γ * (n : ℝ) - (k : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm_le) (fun _ _ _ => by positivity)
  have hbinom : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * Real.exp (t * (γ * (n : ℝ) - (k : ℝ))) =
      Real.exp (t * γ * (n : ℝ)) * (1 + Real.exp (-t)) ^ n := by
    have h1 : ∀ k : ℕ, Real.exp (t * (γ * (n : ℝ) - (k : ℝ))) =
        Real.exp (t * γ * (n : ℝ)) * (Real.exp (-t)) ^ k := by
      intro k
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    calc ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * Real.exp (t * (γ * (n : ℝ) - (k : ℝ)))
        = ∑ k ∈ Finset.range (n + 1), Real.exp (t * γ * (n : ℝ)) * ((n.choose k : ℝ) * (Real.exp (-t)) ^ k) := by
            refine Finset.sum_congr rfl fun k _ => by rw [h1 k]; ring
      _ = Real.exp (t * γ * (n : ℝ)) * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (Real.exp (-t)) ^ k := by
            rw [Finset.mul_sum]
      _ = Real.exp (t * γ * (n : ℝ)) * (1 + Real.exp (-t)) ^ n := by
            congr 1
            have hpow := add_pow (Real.exp (-t)) 1 n
            rw [add_comm] at hpow
            exact (Finset.sum_congr rfl fun k _ => by rw [one_pow, mul_one, mul_comm]).trans hpow.symm
  have hhalf : (1 + Real.exp (-t)) / 2 ≤ Real.exp (-t / 2 + t ^ 2 / 8) := by
    have hcosh : (1 + Real.exp (-t)) / 2 = Real.exp (-t / 2) * Real.cosh (t / 2) := by
      calc (1 + Real.exp (-t)) / 2
          = (Real.exp (-t / 2 + t / 2) + Real.exp (-t / 2 + -(t / 2))) / 2 := by
            rw [show -t / 2 + t / 2 = 0 by ring, Real.exp_zero, show -t / 2 + -(t / 2) = -t by ring]
        _ = Real.exp (-t / 2) * ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) := by
            rw [Real.exp_add, Real.exp_add]; ring
        _ = Real.exp (-t / 2) * Real.cosh (t / 2) := by rw [Real.cosh_eq]
    rw [hcosh]
    calc Real.exp (-t / 2) * Real.cosh (t / 2)
        ≤ Real.exp (-t / 2) * Real.exp ((t / 2) ^ 2 / 2) := by
          gcongr; exact cosh_le_exp_half_sq (by linarith)
      _ = Real.exp (-t / 2 + t ^ 2 / 8) := by rw [← Real.exp_add]; ring_nf
  calc (∑ k ∈ Finset.range m, (n.choose k : ℝ)) / (2 : ℝ) ^ n
      ≤ (Real.exp (t * γ * (n : ℝ)) * (1 + Real.exp (-t)) ^ n) / (2 : ℝ) ^ n := by
        gcongr; exact hsum_le.trans_eq hbinom
    _ = Real.exp (t * γ * (n : ℝ)) * ((1 + Real.exp (-t)) / 2) ^ n := by
        rw [div_pow]; ring
    _ ≤ Real.exp (t * γ * (n : ℝ)) * (Real.exp (-t / 2 + t ^ 2 / 8)) ^ n := by
        gcongr
    _ = Real.exp (-2 * (n : ℝ) * (1 / 2 - γ) ^ 2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        dsimp [t]
        ring

lemma binaryEntropy_exp (n : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy γ)) =
      (1 / (2 : ℝ) ^ n) / (γ ^ (γ * (n : ℝ)) * (1 - γ) ^ ((1 - γ) * (n : ℝ))) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_def_of_pos hγ0, Real.rpow_def_of_pos h1γ, ← Real.exp_add,
    ← Real.rpow_natCast (2 : ℝ) n, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    one_div, ← Real.exp_neg, ← Real.exp_sub]
  congr 1
  unfold binaryEntropy
  field_simp [hlog2]
  ring

lemma pairTailProb_le_entropy (n : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    pairTailProb n γ ≤ (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy γ)) := by
  have hγ_lt1 : γ < 1 := by linarith
  have h1γ : 0 < 1 - γ := by linarith
  rw [pairTailProb_eq_sum_choose n hγ0.le, binaryEntropy_exp n hγ0 hγ_lt1]
  let m := Nat.ceil (γ * (n : ℝ))
  have hm_le : m ≤ n + 1 := by
    apply Nat.ceil_le.mpr
    have h1 : γ * (n : ℝ) ≤ (n : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg n) (by linarith)
    have h2 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact h1.trans h2
  let denom : ℝ := γ ^ (γ * (n : ℝ)) * (1 - γ) ^ ((1 - γ) * (n : ℝ))
  have hdenom : 0 < denom := by positivity
  have hr_lt1 : γ / (1 - γ) < 1 := by rw [div_lt_one h1γ]; linarith
  have hr_pos : 0 < γ / (1 - γ) := div_pos hγ0 h1γ
  have hterm : ∀ k ∈ Finset.range m,
      (n.choose k : ℝ) ≤ ((n.choose k : ℝ) * γ ^ k * (1 - γ) ^ (n - k)) / denom := by
    intro k hk
    rw [Finset.mem_range, Nat.lt_ceil] at hk
    have hk_le : k ≤ n := by
      have : (k : ℝ) < (n : ℝ) := lt_of_lt_of_le hk (mul_le_of_le_one_left (Nat.cast_nonneg n) hγ_lt1.le)
      exact_mod_cast this.le
    rw [le_div_iff₀ hdenom]
    have hpow_eq : γ ^ (k : ℕ) * (1 - γ) ^ (n - k) / denom =
        (γ / (1 - γ)) ^ ((k : ℝ) - γ * (n : ℝ)) := by
      rw [← Real.rpow_natCast γ k, ← Real.rpow_natCast (1 - γ) (n - k), Nat.cast_sub hk_le]
      rw [Real.rpow_def_of_pos hr_pos, Real.rpow_def_of_pos hγ0, Real.rpow_def_of_pos h1γ]
      dsimp [denom]
      rw [Real.rpow_def_of_pos hγ0, Real.rpow_def_of_pos h1γ, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_sub, Real.log_div hγ0.ne' h1γ.ne']
      congr 1; ring
    have hge1 : 1 ≤ (γ / (1 - γ)) ^ ((k : ℝ) - γ * (n : ℝ)) := by
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr_pos hr_lt1.le (by linarith)
    rw [← hpow_eq, one_le_div hdenom] at hge1
    calc (n.choose k : ℝ) * denom ≤ (n.choose k : ℝ) * (γ ^ k * (1 - γ) ^ (n - k)) := by
          gcongr
      _ = (n.choose k : ℝ) * γ ^ k * (1 - γ) ^ (n - k) := by ring
  have hsum1 : ∑ k ∈ Finset.range m, (n.choose k : ℝ) ≤
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * γ ^ k * (1 - γ) ^ (n - k)) / denom := by
    calc ∑ k ∈ Finset.range m, (n.choose k : ℝ)
        ≤ ∑ k ∈ Finset.range m, ((n.choose k : ℝ) * γ ^ k * (1 - γ) ^ (n - k)) / denom :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * γ ^ k * (1 - γ) ^ (n - k)) / denom :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm_le) (fun _ _ _ => by positivity)
      _ = (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * γ ^ k * (1 - γ) ^ (n - k)) / denom := by
          rw [Finset.sum_div]
  have hbinom : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * γ ^ k * (1 - γ) ^ (n - k) = 1 := by
    have h := add_pow γ (1 - γ) n
    rw [add_sub_cancel, one_pow] at h
    exact (Finset.sum_congr rfl fun k _ => by ring).trans h.symm
  rw [hbinom] at hsum1
  calc (∑ k ∈ Finset.range m, (n.choose k : ℝ)) / (2 : ℝ) ^ n
      ≤ (1 / denom) / (2 : ℝ) ^ n := by gcongr
    _ = (1 / (2 : ℝ) ^ n) / denom := by ring

/-! ## Step 4: Lower bounds on `pairTailProb` and critical `O(n^{-1/2})` refinement -/

lemma pairTailProb_ge_quarter {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ : 1 / 2 ≤ γ) :
    1 / 4 ≤ pairTailProb n γ := by
  have hhalf : pairTailProb n (1 / 2) ≤ pairTailProb n γ := by
    rw [pairTailProb_eq, pairTailProb_eq]
    gcongr
    intro v hv
    simp only [badVecs, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact lt_of_lt_of_le hv (mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg n))
  refine le_trans ?_ hhalf
  rw [pairTailProb_eq_sum_choose n (by norm_num)]
  have hsum_all : ∑ k ∈ Finset.range (n + 1), n.choose k = 2 ^ n := Nat.sum_range_choose n
  have hsym : ∀ k ≤ n, n.choose (n - k) = n.choose k := fun k hk => Nat.choose_symm hk
  rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
  · subst hj
    have hjpos : 1 ≤ j := by omega
    have hm : Nat.ceil ((1 / 2 : ℝ) * ((j + j : ℕ) : ℝ)) = j := by
      have h : (1 / 2 : ℝ) * ((j + j : ℕ) : ℝ) = (j : ℝ) := by push_cast; ring
      rw [h, Nat.ceil_natCast]
    rw [hm]
    have hsplit : ∑ k ∈ Finset.range (j + j + 1), (j + j).choose k =
        ∑ k ∈ Finset.range j, (j + j).choose k + (j + j).choose j +
          ∑ k ∈ Finset.Ico (j + 1) (j + j + 1), (j + j).choose k := by
      have h1 : ∑ k ∈ Finset.range (j + j + 1), (j + j).choose k =
          ∑ k ∈ Finset.range (j + 1), (j + j).choose k +
            ∑ k ∈ Finset.Ico (j + 1) (j + j + 1), (j + j).choose k := by
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : j + 1 ≤ j + j + 1)]
      rw [h1, Finset.sum_range_succ]
    have hmir : ∑ k ∈ Finset.Ico (j + 1) (j + j + 1), (j + j).choose k =
        ∑ k ∈ Finset.range j, (j + j).choose k := by
      refine Finset.sum_bij (fun k _ => j + j - k) (fun k hk => ?_) (fun a ha b hb h => ?_)
        (fun k hk => ⟨j + j - k, ?_, by rw [Finset.mem_range] at hk; omega⟩) (fun k hk => ?_)
      · rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · rw [Finset.mem_Ico] at ha hb; omega
      · rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
      · rw [Finset.mem_Ico] at hk; exact (hsym k (by omega)).symm
    have htotal : 2 ^ (j + j) = 2 * (∑ k ∈ Finset.range j, (j + j).choose k) + (j + j).choose j := by
      rw [← hsum_all, hsplit, hmir]; ring
    have hmid_le : (j + j).choose j ≤ 2 * (j + j).choose (j - 1) := by
      have hid := Nat.choose_succ_right_eq (j + j) (j - 1)
      have hsub : j - 1 + 1 = j := by omega
      have hsub2 : j + j - (j - 1) = j + 1 := by omega
      rw [hsub, hsub2] at hid
      nlinarith
    have hmem : (j + j).choose (j - 1) ≤ ∑ k ∈ Finset.range j, (j + j).choose k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    have h4 : 2 ^ (j + j) ≤ 4 * ∑ k ∈ Finset.range j, (j + j).choose k := by omega
    have h4R : (2 : ℝ) ^ (j + j) ≤ 4 * ∑ k ∈ Finset.range j, ((j + j).choose k : ℝ) := by
      exact_mod_cast h4
    rw [le_div_iff₀ (by positivity)]
    linarith
  · subst hj
    have hm : Nat.ceil ((1 / 2 : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) = j + 1 := by
      have h : (1 / 2 : ℝ) * ((2 * j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 / 2 := by push_cast; ring
      rw [h]
      apply le_antisymm
      · exact Nat.ceil_le.mpr (by push_cast; linarith)
      · exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by linarith : (j : ℝ) < (j : ℝ) + 1 / 2))
    rw [hm]
    have hsplit : ∑ k ∈ Finset.range (2 * j + 1 + 1), (2 * j + 1).choose k =
        ∑ k ∈ Finset.range (j + 1), (2 * j + 1).choose k +
          ∑ k ∈ Finset.Ico (j + 1) (2 * j + 2), (2 * j + 1).choose k :=
      (Finset.sum_range_add_sum_Ico _ (by omega : j + 1 ≤ 2 * j + 2)).symm
    have hmir : ∑ k ∈ Finset.Ico (j + 1) (2 * j + 2), (2 * j + 1).choose k =
        ∑ k ∈ Finset.range (j + 1), (2 * j + 1).choose k := by
      refine Finset.sum_bij (fun k _ => 2 * j + 1 - k) (fun k hk => ?_) (fun a ha b hb h => ?_)
        (fun k hk => ⟨2 * j + 1 - k, ?_, by rw [Finset.mem_range] at hk; omega⟩) (fun k hk => ?_)
      · rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · rw [Finset.mem_Ico] at ha hb; omega
      · rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
      · rw [Finset.mem_Ico] at hk; exact (hsym k (by omega)).symm
    have h2 : 2 ^ (2 * j + 1) = 2 * ∑ k ∈ Finset.range (j + 1), (2 * j + 1).choose k := by
      rw [← hsum_all, hsplit, hmir]; ring
    have h2R : (2 : ℝ) ^ (2 * j + 1) = 2 * ∑ k ∈ Finset.range (j + 1), ((2 * j + 1).choose k : ℝ) := by
      exact_mod_cast h2
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * j + 1) := by positivity
    rw [le_div_iff₀ hpow_pos]
    linarith only [h2R, hpow_pos]

lemma binaryEntropy_lt_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    binaryEntropy γ < 1 := by
  have h1γ : 0 < 1 - γ := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt1 : Real.log (1 / (2 * γ)) < 1 / (2 * γ) - 1 := by
    apply Real.log_lt_sub_one_of_pos (by positivity)
    intro heq
    have : 2 * γ = 1 := by
      have := congrArg Inv.inv heq
      simpa using this
    linarith
  have hle2 : Real.log (1 / (2 * (1 - γ))) ≤ 1 / (2 * (1 - γ)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h1 : γ * Real.log (1 / (2 * γ)) < 1 / 2 - γ := by
    have h := mul_lt_mul_of_pos_left hlt1 hγ0
    have hr : γ * (1 / (2 * γ) - 1) = 1 / 2 - γ := by field_simp [hγ0.ne']
    linarith
  have h2 : (1 - γ) * Real.log (1 / (2 * (1 - γ))) ≤ γ - 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left hle2 h1γ.le
    have hr : (1 - γ) * (1 / (2 * (1 - γ)) - 1) = γ - 1 / 2 := by field_simp [h1γ.ne']; ring
    linarith
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
    Real.log_mul two_ne_zero hγ0.ne'] at h1
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
    Real.log_mul two_ne_zero h1γ.ne'] at h2
  have hpos : 0 < Real.log 2 + (γ * Real.log γ + (1 - γ) * Real.log (1 - γ)) := by linarith
  unfold binaryEntropy
  rw [div_lt_one hlog2]
  linarith

lemma binaryEntropy_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < binaryEntropy γ := by
  have h1γ : 0 < 1 - γ := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1 : Real.log γ < 0 := Real.log_neg hγ0 hγ1
  have hl2 : Real.log (1 - γ) < 0 := Real.log_neg h1γ (by linarith)
  unfold binaryEntropy
  apply div_pos _ hlog2
  nlinarith

lemma continuousOn_binaryEntropy : ContinuousOn binaryEntropy (Set.Ioo 0 1) := by
  unfold binaryEntropy
  refine ContinuousOn.div ?_ continuousOn_const (fun _ _ => (Real.log_pos (by norm_num)).ne')
  refine ContinuousOn.neg ?_
  refine ContinuousOn.add ?_ ?_
  · exact continuousOn_id.mul (Real.continuousOn_log.mono (fun x hx => hx.1.ne'))
  · refine (continuousOn_const.sub continuousOn_id).mul ?_
    exact Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
      (fun x hx => by intro h; rw [Set.mem_singleton_iff] at h; linarith [hx.2])

lemma pairTailProb_ge_choose_term {n : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hn : 2 / γ ≤ (n : ℝ)) :
    (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy (((Nat.ceil (γ * (n : ℝ)) - 1 : ℕ) : ℝ) / (n : ℝ)))) /
        ((n : ℝ) + 1) ≤ pairTailProb n γ := by
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by
      have : 4 < (2 / γ) := by rw [lt_div_iff₀ hγ0]; linarith
      linarith
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let m := Nat.ceil (γ * (n : ℝ))
  have hm_ge2 : 2 ≤ m := by
    have : 1 < γ * (n : ℝ) := by
      have : 2 ≤ γ * (n : ℝ) := (div_le_iff₀' hγ0).mp hn
      linarith
    exact Nat.lt_ceil.mpr (by simpa using this)
  let k := m - 1
  have hk_lt_m : k < m := by omega
  have hk_pos : 1 ≤ k := by omega
  have hk_lt_real : (k : ℝ) < γ * (n : ℝ) := Nat.lt_ceil.mp hk_lt_m
  have hk_lt_n : k < n := by
    have : (k : ℝ) < (n : ℝ) := lt_of_lt_of_le hk_lt_real (by nlinarith)
    exact_mod_cast this
  let p : ℝ := (k : ℝ) / (n : ℝ)
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by rw [div_lt_one hn_pos]; exact_mod_cast hk_lt_n
  have h1p : 0 < 1 - p := by linarith
  let term : ℕ → ℝ := fun j => (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)
  have hratio : ∀ j : ℕ, j < n →
      (j + 1 : ℝ) * (1 - p) * term (j + 1) = (n - j : ℝ) * p * term j := by
    intro j hj
    dsimp [term]
    have hid := Nat.choose_succ_right_eq n j
    have hidR : (n.choose (j + 1) : ℝ) * ((j : ℝ) + 1) = (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by
      exact_mod_cast hid
    rw [Nat.cast_sub hj.le] at hidR
    have hj1 : n - j = (n - (j + 1)) + 1 := by omega
    calc (j + 1 : ℝ) * (1 - p) * ((n.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - (j + 1)))
        = ((n.choose (j + 1) : ℝ) * ((j : ℝ) + 1)) * (p ^ j * p) * (1 - p) ^ (n - (j + 1) + 1) := by
          rw [pow_succ, pow_succ]; ring
      _ = ((n.choose j : ℝ) * (n - j : ℝ)) * (p ^ j * p) * (1 - p) ^ (n - j) := by
          rw [hidR, hj1]
      _ = (n - j : ℝ) * p * ((n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)) := by ring
  have hup : ∀ t : ℕ, k + t ≤ n → term (k + t) ≤ term k := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have hkt : k + t < n := by omega
      have hstep : term (k + t + 1) ≤ term (k + t) := by
        have hr := hratio (k + t) hkt
        have hpos_coeff : 0 < ((k + t : ℕ) + 1 : ℝ) * (1 - p) := by positivity
        have hle_coeff : ((n - (k + t : ℕ) : ℝ) * p) ≤ (((k + t : ℕ) + 1 : ℝ) * (1 - p)) := by
          have hpn : (n : ℝ) * p = (k : ℝ) := by dsimp [p]; field_simp [hn_pos.ne']
          push_cast
          linarith [show (t : ℝ) ≥ 0 by positivity, hp1]
        have hnn : 0 ≤ term (k + t) := by dsimp [term]; positivity
        nlinarith
      exact hstep.trans (ih (by omega))
  have hdown : ∀ t : ℕ, t ≤ k → term (k - t) ≤ term k := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have hkt : k - (t + 1) < n := by omega
      have hsucc : k - (t + 1) + 1 = k - t := by omega
      have hstep : term (k - (t + 1)) ≤ term (k - t) := by
        have hr := hratio (k - (t + 1)) hkt
        rw [hsucc] at hr
        have hpos_coeff : 0 < (n - (k - (t + 1) : ℕ) : ℝ) * p := by
          have : (k - (t + 1) : ℕ) < n := hkt
          have h1 : (0 : ℝ) < (n - (k - (t + 1) : ℕ) : ℝ) := by
            have : ((k - (t + 1) : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hkt
            linarith
          exact mul_pos h1 hp0
        have hle_coeff : (((k - (t + 1) : ℕ) + 1 : ℝ) * (1 - p)) ≤ ((n - (k - (t + 1) : ℕ) : ℝ) * p) := by
          have hpn : (n : ℝ) * p = (k : ℝ) := by dsimp [p]; field_simp [hn_pos.ne']
          have hsub : ((k - (t + 1) : ℕ) + 1 : ℝ) ≤ (k : ℝ) := by
            exact_mod_cast Nat.le_trans hsucc.le (Nat.sub_le k t)
          have hle_n : ((k - (t + 1) : ℕ) : ℝ) ≤ (k : ℝ) - 1 := by linarith
          linarith [hp0]
        have hnn : 0 ≤ term (k - t) := by dsimp [term]; positivity
        nlinarith
      exact hstep.trans (ih (by omega))
  have hmax : ∀ j ∈ Finset.range (n + 1), term j ≤ term k := by
    intro j hj
    rw [Finset.mem_range] at hj
    rcases le_or_gt k j with hkj | hjk
    · have h := hup (j - k) (by omega)
      rwa [Nat.add_sub_cancel' hkj] at h
    · have h := hdown (k - j) (by omega)
      rwa [Nat.sub_sub_self hjk.le] at h
  have hbinom : ∑ j ∈ Finset.range (n + 1), term j = 1 := by
    have h := add_pow p (1 - p) n
    rw [add_sub_cancel, one_pow] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => by
      dsimp [term]
      rw [mul_comm _ (n.choose j : ℝ), mul_assoc]
  have hone_le : 1 ≤ ((n : ℝ) + 1) * term k := by
    calc 1 = ∑ j ∈ Finset.range (n + 1), term j := hbinom.symm
      _ ≤ ∑ _j ∈ Finset.range (n + 1), term k := Finset.sum_le_sum hmax
      _ = ((n : ℝ) + 1) * term k := by simp
  have hpow_eq : (n.choose k : ℝ) / (2 : ℝ) ^ n =
      ((2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy p))) * term k := by
    rw [binaryEntropy_exp n hp0 hp1]
    have hp_eq : p * (n : ℝ) = (k : ℝ) := by dsimp [p]; field_simp [hn_pos.ne']
    have h1p_eq : (1 - p) * (n : ℝ) = ((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk_lt_n.le]; linarith
    rw [hp_eq, h1p_eq, Real.rpow_natCast, Real.rpow_natCast]
    dsimp [term]
    have hdenom : p ^ k * (1 - p) ^ (n - k) ≠ 0 := by positivity
    field_simp [hdenom]
  have hsingle : (n.choose k : ℝ) / (2 : ℝ) ^ n ≤ pairTailProb n γ := by
    rw [pairTailProb_eq_sum_choose n hγ0.le]
    have hsum_ge : (n.choose k : ℝ) ≤ ∑ j ∈ Finset.range m, (n.choose j : ℝ) :=
      Finset.single_le_sum (f := fun j => (n.choose j : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr hk_lt_m)
    exact div_le_div_of_nonneg_right hsum_ge (by positivity)
  refine le_trans ?_ hsingle
  change (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy p)) / ((n : ℝ) + 1) ≤ (n.choose k : ℝ) / (2 : ℝ) ^ n
  rw [hpow_eq, div_le_iff₀ (by positivity)]
  calc (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy p))
      = (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy p)) * 1 := (mul_one _).symm
    _ ≤ (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy p)) * (((n : ℝ) + 1) * term k) :=
        mul_le_mul_of_nonneg_left hone_le (by positivity)
    _ = (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy p)) * term k * ((n : ℝ) + 1) := by ring

lemma one_sub_ge_exp_neg_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    Real.exp (-2 * x) ≤ 1 - x := by
  let f : ℝ → ℝ := fun y => 1 - y - Real.exp (-2 * y)
  have hf_deriv : ∀ y, HasDerivAt f (2 * Real.exp (-2 * y) - 1) y := by
    intro y
    have h1 : HasDerivAt (fun z : ℝ => 1 - z) (-1) y :=
      ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun z : ℝ => Real.exp (-2 * z)) (-2 * Real.exp (-2 * y)) y := by
      have hz : HasDerivAt (fun z : ℝ => -2 * z) (-2) y := by
        simpa using ((hasDerivAt_id y).const_mul (-2))
      exact hz.exp.congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hexp_half : Real.exp (1 / 2) < 2 := by
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    have hlt4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith [Real.exp_pos (1 / 2)]
  have hf_mono : MonotoneOn f (Set.Icc 0 (1 / 4)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4))
    · exact fun y _ => (hf_deriv y).continuousAt.continuousWithinAt
    · exact fun y _ => (hf_deriv y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hf_deriv y).deriv]
      have hle : Real.exp (2 * y) ≤ Real.exp (1 / 2) :=
        Real.exp_le_exp.mpr (by linarith [(interior_subset hy).2])
      have hle2 : Real.exp (2 * y) < 2 := lt_of_le_of_lt hle hexp_half
      rw [show -2 * y = -(2 * y) by ring, Real.exp_neg]
      have hpos : 0 < Real.exp (2 * y) := Real.exp_pos _
      rw [sub_nonneg, ← div_eq_mul_inv, one_le_div hpos]
      exact hle2.le
  have hge0 := hf_mono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  simp only [f, sub_zero, mul_zero, Real.exp_zero, sub_self] at hge0
  linarith

lemma binom_mode_bound {n : ℕ} {γ c0 : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hc0_def : c0 = γ * (1 - γ) / 2) (hn4 : 4 ≤ (n : ℝ))
    (hcn : (Real.sqrt (n : ℝ) + 2) / (n : ℝ) ≤ c0 / 4)
    (hgn : Real.sqrt (n : ℝ) + 2 ≤ γ * (n : ℝ))
    (h1gn : 2 * (n : ℝ) * (1 - γ) ≥ 2 * (1 + Real.sqrt (n : ℝ)) + (n : ℝ) * (1 - γ)) :
    ∀ j ≤ n, (n.choose j : ℝ) * γ ^ j * (1 - γ) ^ (n - j) ≤
      Real.exp (2 / c0) / Real.sqrt (n : ℝ) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hc0 : 0 < c0 := by rw [hc0_def]; nlinarith
  have hn1 : 1 ≤ n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ n)
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  let term : ℕ → ℝ := fun j => (n.choose j : ℝ) * γ ^ j * (1 - γ) ^ (n - j)
  let m : ℕ := Nat.floor (((n : ℝ) + 1) * γ)
  have hm_ge_sqrt : Real.sqrt (n : ℝ) + 1 ≤ (m : ℝ) := by
    have : ((n : ℝ) + 1) * γ - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    linarith [hgn]
  have hm_lt_n : m < n := by
    have hm_le : (m : ℝ) ≤ ((n : ℝ) + 1) * γ := Nat.floor_le (by positivity)
    have : (m : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast this
  have hratio : ∀ j : ℕ, j < n →
      (j + 1 : ℝ) * (1 - γ) * term (j + 1) = (n - j : ℝ) * γ * term j := by
    intro j hj
    dsimp [term]
    have hid := Nat.choose_succ_right_eq n j
    have hidR : (n.choose (j + 1) : ℝ) * ((j : ℝ) + 1) = (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by
      exact_mod_cast hid
    rw [Nat.cast_sub hj.le] at hidR
    have hj1 : n - j = (n - (j + 1)) + 1 := by omega
    calc (j + 1 : ℝ) * (1 - γ) * ((n.choose (j + 1) : ℝ) * γ ^ (j + 1) * (1 - γ) ^ (n - (j + 1)))
        = ((n.choose (j + 1) : ℝ) * ((j : ℝ) + 1)) * (γ ^ j * γ) * (1 - γ) ^ (n - (j + 1) + 1) := by
          rw [pow_succ, pow_succ]; ring
      _ = ((n.choose j : ℝ) * (n - j : ℝ)) * (γ ^ j * γ) * (1 - γ) ^ (n - j) := by
          rw [hidR, hj1]
      _ = (n - j : ℝ) * γ * ((n.choose j : ℝ) * γ ^ j * (1 - γ) ^ (n - j)) := by ring
  have hup : ∀ t : ℕ, m + t ≤ n → term (m + t) ≤ term m := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have hmt : m + t < n := by omega
      have hstep : term (m + t + 1) ≤ term (m + t) := by
        have hr := hratio (m + t) hmt
        have hm_gt : ((n : ℝ) + 1) * γ - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
        have hpos_coeff : 0 < ((m + t : ℕ) + 1 : ℝ) * (1 - γ) := by positivity
        have hle_coeff : ((n - (m + t : ℕ) : ℝ) * γ) ≤ (((m + t : ℕ) + 1 : ℝ) * (1 - γ)) := by
          push_cast; linarith [show (t : ℝ) ≥ 0 by positivity]
        have hnn : 0 ≤ term (m + t) := by dsimp [term]; positivity
        nlinarith
      exact hstep.trans (ih (by omega))
  have hdown : ∀ t : ℕ, t ≤ m → term (m - t) ≤ term m := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have hmt : m - (t + 1) < n := by omega
      have hsucc : m - (t + 1) + 1 = m - t := by omega
      have hstep : term (m - (t + 1)) ≤ term (m - t) := by
        have hr := hratio (m - (t + 1)) hmt
        rw [hsucc] at hr
        have hpos_coeff : 0 < (n - (m - (t + 1) : ℕ) : ℝ) * γ := by
          have : ((m - (t + 1) : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hmt
          exact mul_pos (by linarith) hγ0
        have hm_le : (m : ℝ) ≤ ((n : ℝ) + 1) * γ := Nat.floor_le (by positivity)
        have hle_coeff : (((m - (t + 1) : ℕ) + 1 : ℝ) * (1 - γ)) ≤ ((n - (m - (t + 1) : ℕ) : ℝ) * γ) := by
          have hsub : ((m - (t + 1) : ℕ) + 1 : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast Nat.le_trans hsucc.le (Nat.sub_le m t)
          linarith
        have hnn : 0 ≤ term (m - t) := by dsimp [term]; positivity
        nlinarith
      exact hstep.trans (ih (by omega))
  have hmax : ∀ j ≤ n, term j ≤ term m := by
    intro j hj
    rcases le_or_gt m j with hmj | hjm
    · have h := hup (j - m) (by omega)
      rwa [Nat.add_sub_cancel' hmj] at h
    · have h := hdown (m - j) (by omega)
      rwa [Nat.sub_sub_self hjm.le] at h
  let T : ℕ := Nat.floor (Real.sqrt (n : ℝ))
  have hT_le_sqrt : (T : ℝ) ≤ Real.sqrt (n : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hT_le_m : T ≤ m := by
    have : (T : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hstep_lower : ∀ s : ℕ, s < T →
      Real.exp (-2 * ((s : ℝ) + 1) / (c0 * (n : ℝ))) * term (m - s) ≤ term (m - (s + 1)) := by
    intro s hs
    have hsT : (s : ℝ) + 1 ≤ Real.sqrt (n : ℝ) := by
      have : (s + 1 : ℕ) ≤ T := hs
      have : ((s + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    have hmt : m - (s + 1) < n := by omega
    have hsucc : m - (s + 1) + 1 = m - s := by omega
    have hr := hratio (m - (s + 1)) hmt
    rw [hsucc] at hr
    have hdenom_ge : c0 * (n : ℝ) ≤ (n - (m - (s + 1) : ℕ) : ℝ) * γ := by
      have hm_le : (m : ℝ) ≤ ((n : ℝ) + 1) * γ := Nat.floor_le (by positivity)
      have h1 : (m - (s + 1) : ℕ) ≤ m := Nat.sub_le _ _
      have h1R : ((m - (s + 1) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
      have hdiff : (n : ℝ) - ((m - (s + 1) : ℕ) : ℝ) ≥ (n : ℝ) * (1 - γ) - 1 := by linarith
      have hhalf_le : (n : ℝ) * (1 - γ) / 2 ≤ (n : ℝ) * (1 - γ) - 1 := by linarith
      have hc0_le : c0 * (n : ℝ) ≤ ((n : ℝ) * (1 - γ) / 2) * γ := by rw [hc0_def]; linarith
      exact le_trans hc0_le (mul_le_mul_of_nonneg_right (le_trans hhalf_le hdiff) hγ0.le)
    have hnum_le : ((m - s : ℕ) : ℝ) * (1 - γ) ≥ (n - (m - (s + 1) : ℕ) : ℝ) * γ - ((s : ℝ) + 1) := by
      have hm_gt : ((n : ℝ) + 1) * γ - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
      have hsm : s ≤ m := by omega
      have h1R : ((m - s : ℕ) : ℝ) = (m : ℝ) - (s : ℝ) := Nat.cast_sub hsm
      have hm_sub : m - (s + 1) ≤ m := Nat.sub_le _ _
      have h2R : ((m - (s + 1) : ℕ) : ℝ) = (m : ℝ) - ((s : ℝ) + 1) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [h1R, h2R]
      linarith
    let x : ℝ := ((s : ℝ) + 1) / (c0 * (n : ℝ))
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 / 4 := by
      dsimp [x]
      rw [div_le_div_iff₀ (mul_pos hc0 hn0) (by norm_num : (0 : ℝ) < 4)]
      have h1 : (s : ℝ) + 1 ≤ Real.sqrt (n : ℝ) + 2 := by linarith
      have h2 : (Real.sqrt (n : ℝ) + 2) ≤ c0 / 4 * (n : ℝ) := (div_le_iff₀ hn0).mp hcn
      linarith
    have hexp := one_sub_ge_exp_neg_two_mul hx0 hx1
    have hratio_ge : (1 - x) * (n - (m - (s + 1) : ℕ) : ℝ) * γ ≤ ((m - s : ℕ) : ℝ) * (1 - γ) := by
      have hmul : x * ((n - (m - (s + 1) : ℕ) : ℝ) * γ) ≥ (s : ℝ) + 1 := by
        dsimp [x]
        rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ (mul_pos hc0 hn0)]
        exact mul_le_mul_of_nonneg_left hdenom_ge (by positivity)
      linarith
    have hterm_nn : 0 ≤ term (m - s) := by dsimp [term]; positivity
    have hcoeff_pos : 0 < (n - (m - (s + 1) : ℕ) : ℝ) * γ := lt_of_lt_of_le (mul_pos hc0 hn0) hdenom_ge
    have hm_subR : ((m - (s + 1) : ℕ) + 1 : ℝ) = ((m - s : ℕ) : ℝ) := by exact_mod_cast hsucc
    rw [hm_subR] at hr
    have hstep1 : (1 - x) * term (m - s) ≤ term (m - (s + 1)) := by
      have hmul1 : (1 - x) * ((n - (m - (s + 1) : ℕ) : ℝ) * γ) * term (m - s) ≤
          ((m - s : ℕ) : ℝ) * (1 - γ) * term (m - s) :=
        mul_le_mul_of_nonneg_right (by linarith only [hratio_ge]) hterm_nn
      rw [hr] at hmul1
      have hmul2 : ((n - (m - (s + 1) : ℕ) : ℝ) * γ) * ((1 - x) * term (m - s)) ≤
          ((n - (m - (s + 1) : ℕ) : ℝ) * γ) * term (m - (s + 1)) := by
        linarith only [hmul1]
      exact le_of_mul_le_mul_left hmul2 hcoeff_pos
    calc Real.exp (-2 * ((s : ℝ) + 1) / (c0 * (n : ℝ))) * term (m - s)
        = Real.exp (-2 * x) * term (m - s) := by congr 2; dsimp [x]; ring
      _ ≤ (1 - x) * term (m - s) := mul_le_mul_of_nonneg_right hexp hterm_nn
      _ ≤ term (m - (s + 1)) := hstep1
  have hlower_t : ∀ t : ℕ, t ≤ T →
      Real.exp (-2 * (↑t * (↑t + 1) / 2) / (c0 * (n : ℝ))) * term m ≤ term (m - t) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have hst := hstep_lower t (by omega)
      have hih := ih (by omega)
      have hcomb := mul_le_mul_of_nonneg_left hih
        (Real.exp_pos (-2 * ((t : ℝ) + 1) / (c0 * (n : ℝ)))).le
      have hlhs : Real.exp (-2 * (((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1) / 2) / (c0 * (n : ℝ))) * term m =
          Real.exp (-2 * ((t : ℝ) + 1) / (c0 * (n : ℝ))) *
            (Real.exp (-2 * ((t : ℝ) * ((t : ℝ) + 1) / 2) / (c0 * (n : ℝ))) * term m) := by
        conv_rhs => rw [← mul_assoc, ← Real.exp_add]
        congr 1; congr 1
        push_cast; ring
      exact le_trans hlhs.le (le_trans hcomb hst)
  have hlower_const : ∀ t ∈ Finset.range (T + 1),
      Real.exp (-2 / c0) * term m ≤ term (m - t) := by
    intro t ht
    rw [Finset.mem_range] at ht
    have htle : t ≤ T := by omega
    have hl := hlower_t t htle
    have htsq : (t : ℝ) * ((t : ℝ) + 1) / 2 ≤ (n : ℝ) := by
      have h1 : (t : ℝ) ≤ Real.sqrt (n : ℝ) := le_trans (by exact_mod_cast htle) hT_le_sqrt
      have h2 : (t : ℝ) + 1 ≤ Real.sqrt (n : ℝ) + 1 := by linarith only [h1]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
      have hsqrt1 : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by linarith only [hn4])
      have hprod : (t : ℝ) * ((t : ℝ) + 1) ≤ Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) + 1) :=
        mul_le_mul h1 h2 (by positivity) (Real.sqrt_nonneg _)
      have hprod2 : Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) + 1) ≤ 2 * (n : ℝ) := by
        calc Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) + 1)
            = (n : ℝ) + Real.sqrt (n : ℝ) := by rw [mul_add, hsq, mul_one]
          _ ≤ (n : ℝ) + Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by
              gcongr; exact le_mul_of_one_le_right (Real.sqrt_nonneg _) hsqrt1
          _ = 2 * (n : ℝ) := by rw [hsq]; ring
      linarith only [hprod, hprod2]
    have hexp_le : Real.exp (-2 / c0) ≤ Real.exp (-2 * ((t : ℝ) * ((t : ℝ) + 1) / 2) / (c0 * (n : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hdiv : 2 * ((t : ℝ) * ((t : ℝ) + 1) / 2) / (c0 * (n : ℝ)) ≤ 2 / c0 := by
        calc 2 * ((t : ℝ) * ((t : ℝ) + 1) / 2) / (c0 * (n : ℝ))
            ≤ 2 * (n : ℝ) / (c0 * (n : ℝ)) := by gcongr
          _ = 2 / c0 := by field_simp [hn0.ne']
      calc -2 / c0 = -(2 / c0) := by ring
        _ ≤ -(2 * ((t : ℝ) * ((t : ℝ) + 1) / 2) / (c0 * (n : ℝ))) := neg_le_neg hdiv
        _ = -2 * ((t : ℝ) * ((t : ℝ) + 1) / 2) / (c0 * (n : ℝ)) := by ring
    have hnn : 0 ≤ term m := by dsimp [term]; positivity
    exact le_trans (mul_le_mul_of_nonneg_right hexp_le hnn) hl
  have hsum_part : ((T + 1 : ℕ) : ℝ) * (Real.exp (-2 / c0) * term m) ≤
      ∑ j ∈ Finset.range (n + 1), term j := by
    let S := (Finset.range (T + 1)).image (fun t => m - t)
    have hS_sub : S ⊆ Finset.range (n + 1) := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨t, ht, rfl⟩
      rw [Finset.mem_range] at ht ⊢
      omega
    have hS_inj : Set.InjOn (fun t => m - t) (Finset.range (T + 1)) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      dsimp only at hab
      omega
    calc ((T + 1 : ℕ) : ℝ) * (Real.exp (-2 / c0) * term m)
        = ∑ _t ∈ Finset.range (T + 1), (Real.exp (-2 / c0) * term m) := by simp
      _ ≤ ∑ t ∈ Finset.range (T + 1), term (m - t) := Finset.sum_le_sum hlower_const
      _ = ∑ j ∈ S, term j := (Finset.sum_image hS_inj).symm
      _ ≤ ∑ j ∈ Finset.range (n + 1), term j :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by dsimp [term]; positivity)
  have hbinom : ∑ j ∈ Finset.range (n + 1), term j = 1 := by
    have h := add_pow γ (1 - γ) n
    rw [add_sub_cancel, one_pow] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => by
      dsimp [term]
      rw [mul_comm _ (n.choose j : ℝ), mul_assoc]
  rw [hbinom] at hsum_part
  have hT_ge : Real.sqrt (n : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one (Real.sqrt (n : ℝ))).le
  have hmode_bound : term m ≤ Real.exp (2 / c0) / Real.sqrt (n : ℝ) := by
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
    have hterm_nn : 0 ≤ term m := by dsimp [term]; positivity
    have h1 : Real.sqrt (n : ℝ) * (Real.exp (-2 / c0) * term m) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right hT_ge (mul_nonneg (Real.exp_pos _).le hterm_nn)) hsum_part
    rw [le_div_iff₀ hsqrt_pos]
    have h2 : Real.exp (-2 / c0) = (Real.exp (2 / c0))⁻¹ := by rw [← Real.exp_neg]; ring_nf
    rw [h2] at h1
    have hexp_pos : 0 < Real.exp (2 / c0) := Real.exp_pos _
    have h3 := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    have h4 : (Real.sqrt (n : ℝ) * ((Real.exp (2 / c0))⁻¹ * term m)) * Real.exp (2 / c0) =
        term m * Real.sqrt (n : ℝ) := by
      calc (Real.sqrt (n : ℝ) * ((Real.exp (2 / c0))⁻¹ * term m)) * Real.exp (2 / c0)
          = Real.sqrt (n : ℝ) * term m * ((Real.exp (2 / c0))⁻¹ * Real.exp (2 / c0)) := by ring
        _ = term m * Real.sqrt (n : ℝ) := by rw [inv_mul_cancel₀ hexp_pos.ne', mul_one, mul_comm]
    linarith only [h3, h4]
  intro j hj
  exact (hmax j hj).trans hmode_bound

lemma pairTailProb_le_critical {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    ∃ C > 0, ∀ᶠ n : ℕ in Filter.atTop,
      pairTailProb n γ ≤ (C / Real.sqrt (n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy γ)) := by
  let c0 : ℝ := γ * (1 - γ) / 2
  have hc0 : 0 < c0 := by dsimp [c0]; nlinarith
  let r : ℝ := γ / (1 - γ)
  have h1γ : 0 < 1 - γ := by linarith
  have hr0 : 0 < r := div_pos hγ0 h1γ
  have hr1 : r < 1 := by rw [div_lt_one h1γ]; linarith
  let C : ℝ := Real.exp (2 / c0) / (1 - r)
  have hC : 0 < C := div_pos (Real.exp_pos _) (by linarith)
  refine ⟨C, hC, ?_⟩
  have hsqrt_tend : Filter.Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ) + 2) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 : Filter.Tendsto (fun n : ℕ => 2 / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsum := h1.add h2
    simp only [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
    have hsqrt0 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
    field_simp [hsqrt0, hn0.ne']
    calc (n : ℝ) + Real.sqrt (n : ℝ) * 2
        = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) + Real.sqrt (n : ℝ) * 2 := by rw [hsq]
      _ = Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) + 2) := by ring
  have hlarge : ∀ᶠ n : ℕ in Filter.atTop,
      4 ≤ (n : ℝ) ∧
      (Real.sqrt (n : ℝ) + 2) / (n : ℝ) ≤ c0 / 4 ∧
      Real.sqrt (n : ℝ) + 2 ≤ γ * (n : ℝ) ∧
      2 * (n : ℝ) * (1 - γ) ≥ 2 * (1 + Real.sqrt (n : ℝ)) + (n : ℝ) * (1 - γ) := by
    have h4 : ∀ᶠ n : ℕ in Filter.atTop, (4 : ℝ) ≤ (n : ℝ) :=
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop 4)
    have hc : ∀ᶠ n : ℕ in Filter.atTop, (Real.sqrt (n : ℝ) + 2) / (n : ℝ) ≤ c0 / 4 :=
      hsqrt_tend.eventually (Iic_mem_nhds (by positivity))
    have hg : ∀ᶠ n : ℕ in Filter.atTop, (Real.sqrt (n : ℝ) + 2) / (n : ℝ) ≤ γ :=
      hsqrt_tend.eventually (Iic_mem_nhds hγ0)
    have h1g : ∀ᶠ n : ℕ in Filter.atTop, (Real.sqrt (n : ℝ) + 2) / (n : ℝ) ≤ (1 - γ) / 2 :=
      hsqrt_tend.eventually (Iic_mem_nhds (by linarith))
    filter_upwards [h4, hc, hg, h1g] with n hn4 hcn hgn h1gn
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    refine ⟨hn4, hcn, (div_le_iff₀ hn0).mp hgn, ?_⟩
    have hle := (div_le_iff₀ hn0).mp h1gn
    linarith
  filter_upwards [hlarge] with n ⟨hn4, hcn, hgn, h1gn⟩
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  let term : ℕ → ℝ := fun j => (n.choose j : ℝ) * γ ^ j * (1 - γ) ^ (n - j)
  have hmode_le : ∀ j ≤ n, term j ≤ Real.exp (2 / c0) / Real.sqrt (n : ℝ) :=
    binom_mode_bound hγ0 hγ1 rfl hn4 hcn hgn h1gn
  let q := Nat.ceil (γ * (n : ℝ))
  have hq_pos : 1 ≤ q := Nat.one_le_ceil_iff.mpr (mul_pos hγ0 hn0)
  have hq_le : q ≤ n + 1 := by
    apply Nat.ceil_le.mpr
    have h1 : γ * (n : ℝ) ≤ (n : ℝ) := mul_le_of_le_one_left hn0.le (by linarith)
    have h2 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    linarith only [h1, h2]
  have hterm_tail : ∀ k ∈ Finset.range q,
      (n.choose k : ℝ) / (2 : ℝ) ^ n ≤
        (Real.exp (2 / c0) / Real.sqrt (n : ℝ)) *
          (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy γ)) * r ^ (q - 1 - k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk_lt_real : (k : ℝ) < γ * (n : ℝ) := Nat.lt_ceil.mp hk
    have hk_le_n : k ≤ n := by
      have : (k : ℝ) ≤ (n : ℝ) := le_trans hk_lt_real.le (mul_le_of_le_one_left hn0.le (by linarith))
      exact_mod_cast this
    have hk_sub : ((q - 1 - k : ℕ) : ℝ) ≤ γ * (n : ℝ) - (k : ℝ) := by
      have hq1 : ((q - 1 : ℕ) : ℝ) < γ * (n : ℝ) := Nat.lt_ceil.mp (by omega)
      have h1 : (q - 1 - k : ℕ) ≤ q - 1 := Nat.sub_le _ _
      rw [Nat.cast_sub (by omega)]
      have hsub1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub hq_pos]; push_cast; rfl
      linarith
    have hrpow_le : r ^ (γ * (n : ℝ) - (k : ℝ)) ≤ r ^ (q - 1 - k) := by
      rw [← Real.rpow_natCast r (q - 1 - k)]
      exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le hk_sub
    have hpow_eq : (n.choose k : ℝ) / (2 : ℝ) ^ n =
        term k * (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy γ)) * r ^ (γ * (n : ℝ) - (k : ℝ)) := by
      rw [binaryEntropy_exp n hγ0 (by linarith)]
      have hkn : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk_le_n
      dsimp [term, r]
      rw [← Real.rpow_natCast γ k, ← Real.rpow_natCast (1 - γ) (n - k), hkn]
      rw [Real.rpow_def_of_pos (div_pos hγ0 h1γ), Real.rpow_def_of_pos hγ0,
        Real.rpow_def_of_pos h1γ, Real.log_div hγ0.ne' h1γ.ne']
      rw [Real.rpow_def_of_pos hγ0, Real.rpow_def_of_pos h1γ]
      have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
      have hexp1 : Real.exp (Real.log γ * (γ * (n : ℝ))) ≠ 0 := (Real.exp_pos _).ne'
      have hexp2 : Real.exp (Real.log (1 - γ) * ((1 - γ) * (n : ℝ))) ≠ 0 := (Real.exp_pos _).ne'
      have hexp3 : Real.exp (Real.log γ * (k : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
      have hexp4 : Real.exp (Real.log (1 - γ) * ((n : ℝ) - (k : ℝ))) ≠ 0 := (Real.exp_pos _).ne'
      have hsplit : Real.exp ((Real.log γ - Real.log (1 - γ)) * (γ * (n : ℝ) - (k : ℝ))) =
          (Real.exp (Real.log γ * (γ * (n : ℝ))) / Real.exp (Real.log γ * (k : ℝ))) *
          (Real.exp (Real.log (1 - γ) * ((1 - γ) * (n : ℝ))) /
            Real.exp (Real.log (1 - γ) * ((n : ℝ) - (k : ℝ)))) := by
        rw [div_mul_div_comm, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
        congr 1; ring
      rw [hsplit]
      field_simp [h2n, hexp1, hexp2, hexp3, hexp4]
    rw [hpow_eq]
    have htk : term k ≤ Real.exp (2 / c0) / Real.sqrt (n : ℝ) :=
      hmode_le k hk_le_n
    have h2pos : 0 ≤ (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy γ)) := by positivity
    have h1 := mul_le_mul_of_nonneg_right htk h2pos
    exact mul_le_mul h1 hrpow_le (by positivity) (by positivity)
  rw [pairTailProb_eq_sum_choose n hγ0.le, Finset.sum_div]
  have hsum_le1 : ∑ k ∈ Finset.range q, (n.choose k : ℝ) / (2 : ℝ) ^ n ≤
      ∑ k ∈ Finset.range q,
        (Real.exp (2 / c0) / Real.sqrt (n : ℝ)) *
          (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy γ)) * r ^ (q - 1 - k) :=
    Finset.sum_le_sum hterm_tail
  have hsum_eq2 : ∑ k ∈ Finset.range q,
        (Real.exp (2 / c0) / Real.sqrt (n : ℝ)) *
          (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy γ)) * r ^ (q - 1 - k) =
      (Real.exp (2 / c0) / Real.sqrt (n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy γ)) *
        ∑ k ∈ Finset.range q, r ^ (q - 1 - k) := by
    rw [Finset.mul_sum]
  have hsum_eq3 : ∑ k ∈ Finset.range q, r ^ (q - 1 - k) = ∑ s ∈ Finset.range q, r ^ s := by
    refine Finset.sum_bij (fun k _ => q - 1 - k) (fun k hk => ?_) (fun a ha b hb h => ?_)
      (fun s hs => ⟨q - 1 - s, ?_, by rw [Finset.mem_range] at hs; omega⟩) (fun _ _ => rfl)
    · rw [Finset.mem_range] at hk ⊢; omega
    · rw [Finset.mem_range] at ha hb; omega
    · rw [Finset.mem_range] at hs ⊢; omega
  have hgeom_le : ∑ s ∈ Finset.range q, r ^ s ≤ 1 / (1 - r) := by
    have hgeom : (∑ s ∈ Finset.range q, r ^ s) * (1 - r) = 1 - r ^ q :=
      geom_sum_mul_neg r q
    have hrq : 0 ≤ r ^ q := pow_nonneg hr0.le q
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hpre_pos : 0 ≤ (Real.exp (2 / c0) / Real.sqrt (n : ℝ)) *
      (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy γ)) := by positivity
  have hsum_le2 : ∑ k ∈ Finset.range q, (n.choose k : ℝ) / (2 : ℝ) ^ n ≤
      (Real.exp (2 / c0) / Real.sqrt (n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy γ)) *
        (1 / (1 - r)) := by
    refine hsum_le1.trans (hsum_eq2.trans_le ?_)
    rw [hsum_eq3]
    exact mul_le_mul_of_nonneg_left hgeom_le hpre_pos
  refine hsum_le2.trans_eq ?_
  dsimp [C]; ring

/-! ## Step 5: Asymptotic phase transition for `liminf` and `limsup` -/

lemma tendsto_exp_atTop {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (c * (n : ℝ) ^ α)) Filter.atTop Filter.atTop := by
  have h1 : Filter.Tendsto (fun n : ℕ => c * (n : ℝ) ^ α) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)
  have h2 : Filter.Tendsto (fun y : ℝ => Real.exp (Real.log 2 * y)) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop (Real.log_pos (by norm_num)) Filter.tendsto_id)
  refine (h2.comp h1).congr' ?_
  filter_upwards with n
  dsimp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]

lemma phase_tendsto_zero_ge_half {γ c α : ℝ} (hγ : 1 / 2 ≤ γ) (hc : 0 < c) (hα : 0 < α) :
    Filter.Tendsto (fun n : ℕ => minGapProb (Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ) ^ α))) n γ)
      Filter.atTop (nhds 0) := by
  have hN_atTop : Filter.Tendsto (fun n : ℕ => Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ) ^ α)))
      Filter.atTop Filter.atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_exp_atTop hc hα)
  have hN1_atTop : Filter.Tendsto (fun n : ℕ => Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ) ^ α)) - 1)
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop] at hN_atTop ⊢
    intro b
    rcases hN_atTop (b + 1) with ⟨N0, hN0⟩
    refine ⟨N0, fun n hn => by have := hN0 n hn; omega⟩
  have h34 : Filter.Tendsto (fun n : ℕ => ((3 / 4 : ℝ) ^ (Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ) ^ α)) - 1)))
      Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hN1_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h34 ?_ ?_
  · filter_upwards with n
    exact minGapProb_nonneg _ _ _
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hpow : 1 < (2 : ℝ) ^ (c * (n : ℝ) ^ α) :=
      Real.one_lt_rpow (by norm_num) (mul_pos hc (Real.rpow_pos_of_pos hn0 α))
    have hN2 : 2 ≤ Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ) ^ α)) := Nat.lt_ceil.mpr (by simpa using hpow)
    calc minGapProb (Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ) ^ α))) n γ
        ≤ (1 - pairTailProb n γ) ^ (Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ) ^ α)) - 1) :=
          upper_bound_indep hN2 γ
      _ ≤ (3 / 4 : ℝ) ^ (Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ) ^ α)) - 1) := by
          gcongr
          · have := pairTailProb_le_one n γ; linarith
          · linarith [pairTailProb_ge_quarter hn hγ]

lemma phase_tendsto_one_subcritical {γ c α : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hsub : α < 1 ∨ c ≤ (1 - binaryEntropy γ) / 2) :
    Filter.Tendsto (fun n : ℕ => minGapProb (Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ) ^ α))) n γ)
      Filter.atTop (nhds 1) := by
  let N : ℕ → ℕ := fun n => Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ) ^ α))
  let E : ℕ → ℝ := fun n => ((N n).choose 2 : ℝ) * pairTailProb n γ
  have hN_le : ∀ n : ℕ, 1 ≤ n → (N n : ℝ) ≤ 2 * (2 : ℝ) ^ (c * (n : ℝ) ^ α) := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hge1 : 1 ≤ (2 : ℝ) ^ (c * (n : ℝ) ^ α) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg hc.le (Real.rpow_nonneg hn0.le _))
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 : ℝ) ^ (c * (n : ℝ) ^ α))
    linarith
  have hchoose_le : ∀ n : ℕ, 1 ≤ n → ((N n).choose 2 : ℝ) ≤ 2 * (2 : ℝ) ^ (2 * c * (n : ℝ) ^ α) := by
    intro n hn
    have hch : (N n).choose 2 * 2 ≤ N n * N n := by
      have h1 : (N n).choose 2 * 2 ≤ N n * (N n - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.div_mul_le_self _ 2
      exact h1.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have hchR : ((N n).choose 2 : ℝ) * 2 ≤ (N n : ℝ) ^ 2 := by
      have : ((N n).choose 2 : ℝ) * 2 ≤ (N n : ℝ) * (N n : ℝ) := by exact_mod_cast hch
      linarith only [this, sq (N n : ℝ)]
    have hsq : (N n : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ (2 * c * (n : ℝ) ^ α) := by
      have h1 := hN_le n hn
      have h2 : (N n : ℝ) ^ 2 ≤ (2 * (2 : ℝ) ^ (c * (n : ℝ) ^ α)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      have hpow : ((2 : ℝ) ^ (c * (n : ℝ) ^ α)) ^ 2 = (2 : ℝ) ^ (2 * c * (n : ℝ) ^ α) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
      calc (N n : ℝ) ^ 2 ≤ (2 * (2 : ℝ) ^ (c * (n : ℝ) ^ α)) ^ 2 := h2
        _ = 4 * ((2 : ℝ) ^ (c * (n : ℝ) ^ α)) ^ 2 := by ring
        _ = 4 * (2 : ℝ) ^ (2 * c * (n : ℝ) ^ α) := by rw [hpow]
    linarith only [hchR, hsq]
  have hE_tend : Filter.Tendsto E Filter.atTop (nhds 0) := by
    have hgap : 0 < 1 - binaryEntropy γ := sub_pos.mpr (binaryEntropy_lt_one hγ0 hγ1)
    rcases lt_or_eq_of_le hα1 with hα_lt | rfl
    · have hpow_tend : Filter.Tendsto (fun n : ℕ => 2 * (2 : ℝ) ^ (-(n : ℝ) * ((1 - binaryEntropy γ) / 2)))
          Filter.atTop (nhds 0) := by
        have hlin : Filter.Tendsto (fun n : ℕ => -(n : ℝ) * ((1 - binaryEntropy γ) / 2) * Real.log 2)
            Filter.atTop Filter.atBot := by
          have hpos_coef : 0 < (1 - binaryEntropy γ) / 2 * Real.log 2 :=
            mul_pos (by linarith) (Real.log_pos (by norm_num))
          have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) * ((1 - binaryEntropy γ) / 2 * Real.log 2))
              Filter.atTop Filter.atTop :=
            Filter.Tendsto.atTop_mul_const hpos_coef tendsto_natCast_atTop_atTop
          refine (Filter.tendsto_neg_atTop_atBot.comp h1).congr' ?_
          filter_upwards with n; dsimp only [Function.comp_apply]; ring
        have hexp : Filter.Tendsto (fun n : ℕ => 2 * Real.exp (-(n : ℝ) * ((1 - binaryEntropy γ) / 2) * Real.log 2))
            Filter.atTop (nhds 0) := by
          simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul (Real.tendsto_exp_atBot.comp hlin))
        refine hexp.congr' ?_
        filter_upwards with n
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2) _]
      have hratio : Filter.Tendsto (fun n : ℕ => (2 * c) * (n : ℝ) ^ (α - 1)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun x : ℝ => x ^ (-(1 - α))) Filter.atTop (nhds 0) :=
          tendsto_rpow_neg_atTop (by linarith)
        have h1' : Filter.Tendsto (fun x : ℝ => x ^ (α - 1)) Filter.atTop (nhds 0) :=
          h1.congr (fun x => by ring_nf)
        simpa using ((tendsto_const_nhds (x := 2 * c)).mul (h1'.comp tendsto_natCast_atTop_atTop))
      have hev : ∀ᶠ n : ℕ in Filter.atTop,
          2 * c * (n : ℝ) ^ α ≤ (n : ℝ) * ((1 - binaryEntropy γ) / 2) := by
        have h1 : ∀ᶠ n : ℕ in Filter.atTop, 2 * c * (n : ℝ) ^ (α - 1) ≤ (1 - binaryEntropy γ) / 2 :=
          hratio.eventually (Iic_mem_nhds (by linarith))
        filter_upwards [h1, Filter.eventually_ge_atTop 1] with n hn1 hn_ge
        have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
        have hrpow : (n : ℝ) ^ α = (n : ℝ) * (n : ℝ) ^ (α - 1) := by
          conv_lhs => rw [show α = 1 + (α - 1) by ring]
          rw [Real.rpow_add hn0, Real.rpow_one]
        rw [hrpow]
        calc 2 * c * ((n : ℝ) * (n : ℝ) ^ (α - 1))
            = (n : ℝ) * (2 * c * (n : ℝ) ^ (α - 1)) := by ring
          _ ≤ (n : ℝ) * ((1 - binaryEntropy γ) / 2) := mul_le_mul_of_nonneg_left hn1 hn0.le
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_tend ?_ ?_
      · filter_upwards with n; exact mul_nonneg (Nat.cast_nonneg _) (pairTailProb_nonneg n γ)
      · filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn hn1
        have h1 := hchoose_le n hn1
        have h2 := pairTailProb_le_entropy n hγ0 hγ1
        calc ((N n).choose 2 : ℝ) * pairTailProb n γ
            ≤ (2 * (2 : ℝ) ^ (2 * c * (n : ℝ) ^ α)) * (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy γ)) :=
              mul_le_mul h1 h2 (pairTailProb_nonneg n γ) (by positivity)
          _ = 2 * (2 : ℝ) ^ (2 * c * (n : ℝ) ^ α - (n : ℝ) * (1 - binaryEntropy γ)) := by
              rw [mul_assoc, ← Real.rpow_add (by norm_num)]; congr 2; ring
          _ ≤ 2 * (2 : ℝ) ^ (-(n : ℝ) * ((1 - binaryEntropy γ) / 2)) := by
              gcongr
              · norm_num
              · linarith
    · have hc_le : c ≤ (1 - binaryEntropy γ) / 2 := by
        rcases hsub with hlt | hle
        · exact absurd hlt (lt_irrefl _)
        · exact hle
      rcases lt_or_eq_of_le hc_le with hc_lt | rfl
      · have hδ : 0 < (1 - binaryEntropy γ) - 2 * c := by linarith
        have hpow_tend : Filter.Tendsto (fun n : ℕ => 2 * (2 : ℝ) ^ (-(n : ℝ) * ((1 - binaryEntropy γ) - 2 * c)))
            Filter.atTop (nhds 0) := by
          have hlin : Filter.Tendsto (fun n : ℕ => -(n : ℝ) * ((1 - binaryEntropy γ) - 2 * c) * Real.log 2)
              Filter.atTop Filter.atBot := by
            have hpos_coef : 0 < ((1 - binaryEntropy γ) - 2 * c) * Real.log 2 :=
              mul_pos hδ (Real.log_pos (by norm_num))
            have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) * (((1 - binaryEntropy γ) - 2 * c) * Real.log 2))
                Filter.atTop Filter.atTop :=
              Filter.Tendsto.atTop_mul_const hpos_coef tendsto_natCast_atTop_atTop
            refine (Filter.tendsto_neg_atTop_atBot.comp h1).congr' ?_
            filter_upwards with n; dsimp only [Function.comp_apply]; ring
          have hexp : Filter.Tendsto (fun n : ℕ => 2 * Real.exp (-(n : ℝ) * ((1 - binaryEntropy γ) - 2 * c) * Real.log 2))
              Filter.atTop (nhds 0) := by
            simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul (Real.tendsto_exp_atBot.comp hlin))
          refine hexp.congr' ?_
          filter_upwards with n
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2) _]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_tend ?_ ?_
        · filter_upwards with n; exact mul_nonneg (Nat.cast_nonneg _) (pairTailProb_nonneg n γ)
        · filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
          have h1 := hchoose_le n hn1
          have h2 := pairTailProb_le_entropy n hγ0 hγ1
          calc ((N n).choose 2 : ℝ) * pairTailProb n γ
              ≤ (2 * (2 : ℝ) ^ (2 * c * (n : ℝ) ^ (1 : ℝ))) *
                  (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy γ)) :=
                mul_le_mul h1 h2 (pairTailProb_nonneg n γ) (by positivity)
            _ = 2 * (2 : ℝ) ^ (-(n : ℝ) * ((1 - binaryEntropy γ) - 2 * c)) := by
                rw [Real.rpow_one, mul_assoc, ← Real.rpow_add (by norm_num)]
                congr 2; ring
      · rcases pairTailProb_le_critical hγ0 hγ1 with ⟨C, hC, hcrit⟩
        have hsqrt_tend : Filter.Tendsto (fun n : ℕ => (2 * C) / Real.sqrt (n : ℝ))
            Filter.atTop (nhds 0) :=
          (tendsto_const_nhds (x := 2 * C)).div_atTop
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_tend ?_ ?_
        · filter_upwards with n; exact mul_nonneg (Nat.cast_nonneg _) (pairTailProb_nonneg n γ)
        · filter_upwards [hcrit, Filter.eventually_ge_atTop 1] with n hcn hn1
          have h1 := hchoose_le n hn1
          calc ((N n).choose 2 : ℝ) * pairTailProb n γ
              ≤ (2 * (2 : ℝ) ^ (2 * ((1 - binaryEntropy γ) / 2) * (n : ℝ) ^ (1 : ℝ))) *
                  ((C / Real.sqrt (n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy γ))) :=
                mul_le_mul h1 hcn (pairTailProb_nonneg n γ) (by positivity)
            _ = (2 * C) / Real.sqrt (n : ℝ) := by
                rw [Real.rpow_one]
                have hcancel : (2 : ℝ) ^ (2 * ((1 - binaryEntropy γ) / 2) * (n : ℝ)) *
                    (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy γ)) = 1 := by
                  rw [← Real.rpow_add (by norm_num), show 2 * ((1 - binaryEntropy γ) / 2) * (n : ℝ) +
                    -(n : ℝ) * (1 - binaryEntropy γ) = 0 by ring, Real.rpow_zero]
                calc 2 * (2 : ℝ) ^ (2 * ((1 - binaryEntropy γ) / 2) * (n : ℝ)) *
                      ((C / Real.sqrt (n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy γ)))
                    = 2 * (C / Real.sqrt (n : ℝ)) * ((2 : ℝ) ^ (2 * ((1 - binaryEntropy γ) / 2) * (n : ℝ)) *
                        (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy γ))) := by ring
                  _ = (2 * C) / Real.sqrt (n : ℝ) := by rw [hcancel]; ring
  have h1E : Filter.Tendsto (fun n : ℕ => 1 - E n) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds.sub hE_tend)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1E tendsto_const_nhds ?_ ?_
  · filter_upwards with n; exact union_lower_bound (N n) n γ
  · filter_upwards with n; exact minGapProb_le_one (N n) n γ

lemma phase_tendsto_zero_supercritical {γ c : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hc : (1 - binaryEntropy γ) / 2 < c) :
    Filter.Tendsto (fun n : ℕ => minGapProb (Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ) ^ (1 : ℝ)))) n γ)
      Filter.atTop (nhds 0) := by
  let N : ℕ → ℕ := fun n => Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ) ^ (1 : ℝ)))
  let E : ℕ → ℝ := fun n => ((N n).choose 2 : ℝ) * pairTailProb n γ
  let δ : ℝ := (2 * c - (1 - binaryEntropy γ)) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hc_pos : 0 < c := by
    have := binaryEntropy_lt_one hγ0 hγ1
    linarith
  have hseq_tend : Filter.Tendsto (fun n : ℕ => ((Nat.ceil (γ * (n : ℝ)) - 1 : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds γ) := by
    have h1 : ∀ᶠ n : ℕ in Filter.atTop, γ - 1 / (n : ℝ) ≤ ((Nat.ceil (γ * (n : ℝ)) - 1 : ℕ) : ℝ) / (n : ℝ) ∧
        ((Nat.ceil (γ * (n : ℝ)) - 1 : ℕ) : ℝ) / (n : ℝ) ≤ γ := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / γ)] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by
        have : 4 < (2 / γ) := by rw [lt_div_iff₀ hγ0]; linarith
        linarith
      have hm1 : 1 ≤ Nat.ceil (γ * (n : ℝ)) := Nat.one_le_ceil_iff.mpr (mul_pos hγ0 hn0)
      have hceil_lt : (Nat.ceil (γ * (n : ℝ)) : ℝ) < γ * (n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hγ0.le hn0.le)
      have hceil_ge : γ * (n : ℝ) ≤ (Nat.ceil (γ * (n : ℝ)) : ℝ) := Nat.le_ceil _
      have hsub : ((Nat.ceil (γ * (n : ℝ)) - 1 : ℕ) : ℝ) = (Nat.ceil (γ * (n : ℝ)) : ℝ) - 1 := by
        rw [Nat.cast_sub hm1]; push_cast; rfl
      rw [hsub]
      constructor
      · rw [le_div_iff₀ hn0]
        calc (γ - 1 / (n : ℝ)) * (n : ℝ) = γ * (n : ℝ) - 1 := by field_simp [hn0.ne']
          _ ≤ (Nat.ceil (γ * (n : ℝ)) : ℝ) - 1 := by linarith
      · rw [div_le_iff₀ hn0]; linarith
    have hlow : Filter.Tendsto (fun n : ℕ => γ - 1 / (n : ℝ)) Filter.atTop (nhds γ) := by
      simpa using ((tendsto_const_nhds (x := γ)).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [h1] with n hn; exact hn.1
    · filter_upwards [h1] with n hn; exact hn.2
  have hcont : Filter.Tendsto (fun n : ℕ => 1 - binaryEntropy (((Nat.ceil (γ * (n : ℝ)) - 1 : ℕ) : ℝ) / (n : ℝ)))
      Filter.atTop (nhds (1 - binaryEntropy γ)) := by
    refine tendsto_const_nhds.sub ?_
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhds γ := Ioo_mem_nhds hγ0 (by linarith)
    exact (continuousOn_binaryEntropy.continuousAt hmem).tendsto.comp hseq_tend
  have h2δ : ∀ᶠ n : ℕ in Filter.atTop,
      1 - binaryEntropy (((Nat.ceil (γ * (n : ℝ)) - 1 : ℕ) : ℝ) / (n : ℝ)) ≤ 1 - binaryEntropy γ + δ :=
    hcont.eventually (Iic_mem_nhds (by linarith))
  have hN_atTop : Filter.Tendsto N Filter.atTop Filter.atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_exp_atTop hc_pos one_pos)
  have hlarge : ∀ᶠ n : ℕ in Filter.atTop,
      4 ≤ N n ∧ 2 / γ ≤ (n : ℝ) ∧
      1 - binaryEntropy (((Nat.ceil (γ * (n : ℝ)) - 1 : ℕ) : ℝ) / (n : ℝ)) ≤ 1 - binaryEntropy γ + δ := by
    exact (hN_atTop.eventually_ge_atTop 4).and
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / γ)).and h2δ)
  have hE_atTop : Filter.Tendsto E Filter.atTop Filter.atTop := by
    have hlow_atTop : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (δ * (n : ℝ)) / (4 * ((n : ℝ) + 1)))
        Filter.atTop Filter.atTop := by
      have ha : 0 < δ * Real.log 2 := mul_pos hδ (Real.log_pos (by norm_num))
      have hquad : Filter.Tendsto (fun n : ℕ => ((δ * Real.log 2) ^ 2 * (n : ℝ) ^ 2 / 2) / (4 * ((n : ℝ) + 1)))
          Filter.atTop Filter.atTop := by
        have hlin : Filter.Tendsto (fun n : ℕ => ((δ * Real.log 2) ^ 2 / 8) * ((n : ℝ) ^ 2 / ((n : ℝ) + 1)))
            Filter.atTop Filter.atTop := by
          refine Filter.Tendsto.const_mul_atTop (by positivity) ?_
          have hhalf : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) / 2 ≤ (n : ℝ) ^ 2 / ((n : ℝ) + 1) := by
            filter_upwards [Filter.eventually_ge_atTop 1] with n hn
            have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            nlinarith only [hn1R]
          exact Filter.tendsto_atTop_mono' _ hhalf
            ((Filter.Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2)
              tendsto_natCast_atTop_atTop).congr'
              (Filter.Eventually.of_forall fun n => by ring))
        refine hlin.congr' ?_
        filter_upwards with n; field_simp; ring
      refine Filter.tendsto_atTop_mono' _ ?_ hquad
      filter_upwards with n
      have hexp : ((δ * Real.log 2) ^ 2 * (n : ℝ) ^ 2 / 2) ≤ (2 : ℝ) ^ (δ * (n : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hx : 0 ≤ δ * Real.log 2 * (n : ℝ) := by positivity
        have hsum := Real.sum_le_exp_of_nonneg hx 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
          Nat.cast_ofNat] at hsum
        have hmul_eq : δ * Real.log 2 * (n : ℝ) = Real.log 2 * (δ * (n : ℝ)) := by ring
        have hsq_eq : (δ * Real.log 2 * (n : ℝ)) ^ 2 / 2 = (δ * Real.log 2) ^ 2 * (n : ℝ) ^ 2 / 2 := by ring
        rw [← hmul_eq]
        linarith only [hsum, hx, hsq_eq]
      exact div_le_div_of_nonneg_right hexp (by positivity)
    refine Filter.tendsto_atTop_mono' _ ?_ hlow_atTop
    filter_upwards [hlarge] with n ⟨hN4, hnγ, hbd⟩
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      have : 4 < 2 / γ := by rw [lt_div_iff₀ hγ0]; linarith
      linarith
    have hN_ge : (2 : ℝ) ^ (c * (n : ℝ)) ≤ (N n : ℝ) := by
      have h1 := Nat.le_ceil ((2 : ℝ) ^ (c * (n : ℝ) ^ (1 : ℝ)))
      simpa [N, Real.rpow_one] using h1
    have hch_ge : (2 : ℝ) ^ (2 * c * (n : ℝ)) / 4 ≤ ((N n).choose 2 : ℝ) := by
      have hdvd : 2 ∣ N n * (N n - 1) := by
        rcases Nat.even_or_odd (N n) with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact dvd_mul_of_dvd_left ⟨k, by omega⟩ _
        · exact dvd_mul_of_dvd_right ⟨k, by omega⟩ _
      have h1 : (N n).choose 2 * 2 = N n * (N n - 1) := by
        rw [Nat.choose_two_right, Nat.div_mul_cancel hdvd]
      have h2 : N n * N n ≤ 2 * (N n * (N n - 1)) := by
        have hsub : N n ≤ 2 * (N n - 1) := by omega
        nlinarith only [hsub]
      have h3 : (N n : ℝ) ^ 2 ≤ 4 * ((N n).choose 2 : ℝ) := by
        have h2R : (N n : ℝ) * (N n : ℝ) ≤ 2 * ((N n : ℝ) * ((N n - 1 : ℕ) : ℝ)) := by exact_mod_cast h2
        have h1R : ((N n).choose 2 : ℝ) * 2 = (N n : ℝ) * ((N n - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        linarith only [h2R, h1R, sq (N n : ℝ)]
      have hsq : (2 : ℝ) ^ (2 * c * (n : ℝ)) ≤ (N n : ℝ) ^ 2 := by
        have : (2 : ℝ) ^ (2 * c * (n : ℝ)) = ((2 : ℝ) ^ (c * (n : ℝ))) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
        rw [this]
        exact pow_le_pow_left₀ (by positivity) hN_ge 2
      linarith only [h3, hsq]
    have hp_ge := pairTailProb_ge_choose_term hγ0 hγ1 hnγ
    have hp_ge2 : (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy γ + δ)) / ((n : ℝ) + 1) ≤ pairTailProb n γ := by
      have hexp_le : -(n : ℝ) * (1 - binaryEntropy γ + δ) ≤
          -(n : ℝ) * (1 - binaryEntropy (((Nat.ceil (γ * (n : ℝ)) - 1 : ℕ) : ℝ) / (n : ℝ))) := by
        nlinarith only [hn0, hbd]
      have hrpow : (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy γ + δ)) ≤
          (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy (((Nat.ceil (γ * (n : ℝ)) - 1 : ℕ) : ℝ) / (n : ℝ)))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      exact le_trans (div_le_div_of_nonneg_right hrpow (by positivity)) hp_ge
    have heq : ((2 : ℝ) ^ (2 * c * (n : ℝ)) / 4) *
        ((2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy γ + δ)) / ((n : ℝ) + 1)) =
        (2 : ℝ) ^ (δ * (n : ℝ)) / (4 * ((n : ℝ) + 1)) := by
      have hexp : (2 : ℝ) ^ (2 * c * (n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy γ + δ)) =
          (2 : ℝ) ^ (δ * (n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        dsimp [δ]; ring
      calc ((2 : ℝ) ^ (2 * c * (n : ℝ)) / 4) *
            ((2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy γ + δ)) / ((n : ℝ) + 1))
          = ((2 : ℝ) ^ (2 * c * (n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy γ + δ))) /
              (4 * ((n : ℝ) + 1)) := by field_simp
        _ = (2 : ℝ) ^ (δ * (n : ℝ)) / (4 * ((n : ℝ) + 1)) := by rw [hexp]
    rw [← heq]
    exact mul_le_mul hch_ge hp_ge2 (by positivity) (by positivity)
  have hinv_tend : Filter.Tendsto (fun n : ℕ => 1 / E n) Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hE_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_tend ?_ ?_
  · filter_upwards with n; exact minGapProb_nonneg _ _ _
  · filter_upwards [hN_atTop.eventually_ge_atTop 2, hE_atTop.eventually_gt_atTop 0] with n hN2 hEpos
    exact upper_bound_chebyshev hN2 γ hEpos

end OMA.P_mo_443344

theorem OMA.solution : type_of% @OMA.S_mo_443344.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n N _ _ γ hγ0 hγ1
    have h1 := mul_le_mul_of_nonneg_left
      (OMA.P_mo_443344.pairTailProb_le_hoeffding n hγ0 hγ1) (Nat.cast_nonneg (N.choose 2))
    linarith only [h1, OMA.P_mo_443344.union_lower_bound N n γ]
  · intro n N _ _ γ hγ0 hγ1
    have h1 := mul_le_mul_of_nonneg_left
      (OMA.P_mo_443344.pairTailProb_le_entropy n hγ0 hγ1) (Nat.cast_nonneg (N.choose 2))
    linarith only [h1, OMA.P_mo_443344.union_lower_bound N n γ]
  · intro n N _ hN γ _ _
    exact ⟨OMA.P_mo_443344.upper_bound_indep hN γ, OMA.P_mo_443344.upper_bound_chebyshev hN γ⟩
  · intro γ c α hγ0 hγ1 hc hα0 hα1
    have hone_case : γ < 1 / 2 ∧ (α < 1 ∨ c ≤ (1 - OMA.S_mo_443344.binaryEntropy γ) / 2) →
        Filter.Tendsto (fun n : ℕ => OMA.S_mo_443344.minGapProb
          (Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ) ^ α))) n γ) Filter.atTop (nhds 1) := by
      rintro ⟨hlt, hsub⟩
      exact OMA.P_mo_443344.phase_tendsto_one_subcritical hγ0 hlt hc hα0 hα1 hsub
    have hzero_case : 1 / 2 ≤ γ ∨ (α = 1 ∧ (1 - OMA.S_mo_443344.binaryEntropy γ) / 2 < c) →
        Filter.Tendsto (fun n : ℕ => OMA.S_mo_443344.minGapProb
          (Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ) ^ α))) n γ) Filter.atTop (nhds 0) := by
      intro hcond
      by_cases hge : 1 / 2 ≤ γ
      · exact OMA.P_mo_443344.phase_tendsto_zero_ge_half hge hc hα0
      · have hlt : γ < 1 / 2 := lt_of_not_ge hge
        rcases hcond with hge' | ⟨rfl, hclt⟩
        · exact absurd hge' hge
        · exact OMA.P_mo_443344.phase_tendsto_zero_supercritical hγ0 hlt hclt
    constructor
    · constructor
      · intro hlim
        by_contra hnot
        have hone : γ < 1 / 2 ∧ (α < 1 ∨ c ≤ (1 - OMA.S_mo_443344.binaryEntropy γ) / 2) := by
          rcases lt_or_ge γ (1 / 2) with hlt | hge
          · refine ⟨hlt, ?_⟩
            rcases lt_or_eq_of_le hα1 with hαlt | rfl
            · exact Or.inl hαlt
            · right; by_contra hcgt; exact hnot (Or.inr ⟨rfl, lt_of_not_ge hcgt⟩)
          · exact absurd (Or.inl hge) hnot
        have h1 := (hone_case hone).liminf_eq
        linarith
      · intro hcond
        exact (hzero_case hcond).liminf_eq
    · constructor
      · intro hlim
        by_contra hnot
        have hzero : 1 / 2 ≤ γ ∨ (α = 1 ∧ (1 - OMA.S_mo_443344.binaryEntropy γ) / 2 < c) := by
          rcases lt_or_ge γ (1 / 2) with hlt | hge
          · right
            rcases lt_or_eq_of_le hα1 with hαlt | rfl
            · exact absurd ⟨hlt, Or.inl hαlt⟩ hnot
            · refine ⟨rfl, ?_⟩
              by_contra hcle
              exact hnot ⟨hlt, Or.inr (le_of_not_gt hcle)⟩
          · exact Or.inl hge
        have h0 := (hzero_case hzero).limsup_eq
        linarith
      · intro hcond
        exact (hone_case hcond).limsup_eq

