import OMAReductions.R_aist_alon_random_permutation_universality_R1

-- Step aist-alon-random-permutation-universality.R1.H1: hypothesis H1 of reduction aist-alon-random-permutation-universality.R1
-- Credit: @IvanWest33

/-!
# Universality of Random Permutations for Every Length `n > k²` (`3 < ε < 255`)

We prove `OMA.R_aist_alon_random_permutation_universality_R1.H1`: for every `ε` with `3 < ε`
(corresponding to `n = ⌈c k²⌉` with `c = (1 + ε) / 4 > 1`),
`Tendsto (fun k => probUniversal k (length ε k)) atTop (𝓝 1)`.

The proof is completely elementary and finite (zero `MeasureTheory`):
1. Exact finite balls-into-grid to uniform permutation coupling: throwing `m` labeled balls
   uniformly into an `R × C` grid with independent uniform tie-breakers induces an exactly
   uniform permutation in `Equiv.Perm (Fin m)` whose universality is implied deterministically
   by `MatrixUniversal k` of the occupancy matrix.
2. Purely finite Poissonization on `Fin (n + 1)`: via exact multinomial fiber counting
   (`m! / ∏ i, (f i)!`) and `probUniversal_mono`, `probUniversal k n` is lower-bounded by
   `Z^(R * C) * probBernMatrixUniversal k R C p - tail`, with elementary exponential bounds
   on both `1 - Z` and the upper tail `∑ f > n`.
3. Weighted `Bernoulli(p)` Chen-Wang greedy-strip + `b²`-coloring argument with arbitrary
   density `p ∈ (0, 1)`, `R = k + ⌈δ k⌉` rows, `S = r + ⌈δ r⌉` strips, and strip width
   `W = ⌈(1 + 2 δ) b / p₀⌉`, pushing total expected balls `λ R C ≈ (1 + O(δ)) k² < c k² = n`.
-/

namespace OMA.AlonH1

open Filter Topology
open scoped BigOperators
open OMA.S_aist_alon_random_permutation_universality

/-! ## Section 1: Monotonicity and Exact Balls-into-Grid Coupling -/

section Coupling

private lemma probUniversal_eq_card_div (k n : ℕ) :
    probUniversal k n =
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        @decide (IsUniversal k σ) (Classical.propDecidable _))).card : ℝ) /
        (n.factorial : ℝ) := by
  classical
  unfold probUniversal
  congr 1
  rw [show {σ : Equiv.Perm (Fin n) | IsUniversal k σ} =
      ↑(Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        @decide (IsUniversal k σ) (Classical.propDecidable _))) by
    ext σ; simp]
  rw [Set.ncard_coe_finset]

private lemma probUniversal_le_one (k n : ℕ) : probUniversal k n ≤ 1 := by
  classical
  rw [probUniversal_eq_card_div]
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [div_le_one hpos]
  have hle : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      @decide (IsUniversal k σ) (Classical.propDecidable _))).card ≤
      Fintype.card (Equiv.Perm (Fin n)) := Finset.card_filter_le _ _
  rw [Fintype.card_perm, Fintype.card_fin] at hle
  exact_mod_cast hle

private noncomputable def extendPerm {n : ℕ} (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  let toFun : Fin (n + 1) → Fin (n + 1) :=
    Fin.cons p (fun i => p.succAbove (e i))
  have hinj : Function.Injective toFun := by
    intro a b
    refine Fin.cases ?_ (fun a' => ?_) a
    · refine Fin.cases (fun _ => rfl) (fun b' hab => ?_) b
      simp only [toFun, Fin.cons_zero, Fin.cons_succ] at hab
      exact (Fin.succAbove_ne p (e b') hab.symm).elim
    · refine Fin.cases (fun hab => ?_) (fun b' hab => ?_) b
      · simp only [toFun, Fin.cons_zero, Fin.cons_succ] at hab
        exact (Fin.succAbove_ne p (e a') hab).elim
      · simp only [toFun, Fin.cons_succ] at hab
        have h1 : e a' = e b' := Fin.succAbove_right_injective hab
        exact congrArg Fin.succ (e.injective h1)
  Equiv.ofBijective toFun ((Finite.injective_iff_bijective).mp hinj)

private lemma extendPerm_zero {n : ℕ} (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) :
    extendPerm p e 0 = p := rfl

private lemma extendPerm_succ {n : ℕ} (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) (i : Fin n) :
    extendPerm p e i.succ = p.succAbove (e i) := rfl

private lemma extendPerm_injective (n : ℕ) :
    Function.Injective (fun x : Fin (n + 1) × Equiv.Perm (Fin n) => extendPerm x.1 x.2) := by
  rintro ⟨p₁, e₁⟩ ⟨p₂, e₂⟩ h
  have hp : p₁ = p₂ := by
    have h0 := congrArg (fun σ => σ 0) h
    simpa [extendPerm_zero] using h0
  subst hp
  have he : e₁ = e₂ := by
    ext i
    have hi := congrArg (fun σ => σ i.succ) h
    simp only [extendPerm_succ] at hi
    exact congrArg Fin.val (Fin.succAbove_right_injective hi)
  exact Prod.ext rfl he

private lemma isUniversal_extendPerm {n k : ℕ} (p : Fin (n + 1)) (e : Equiv.Perm (Fin n))
    (he : IsUniversal k e) : IsUniversal k (extendPerm p e) := by
  intro τ
  rcases he τ with ⟨f, hf_mono, hf_ord⟩
  refine ⟨fun i => (f i).succ, ?_, ?_⟩
  · intro i j hij
    exact Fin.succ_lt_succ_iff.mpr (hf_mono hij)
  · intro i j
    simp only [extendPerm_succ]
    rw [(Fin.strictMono_succAbove p).lt_iff_lt, hf_ord i j]

private lemma probUniversal_le_succ (k n : ℕ) :
    probUniversal k n ≤ probUniversal k (n + 1) := by
  classical
  rw [probUniversal_eq_card_div, probUniversal_eq_card_div]
  let A := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
    @decide (IsUniversal k σ) (Classical.propDecidable _))
  let B := Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) =>
    @decide (IsUniversal k σ) (Classical.propDecidable _))
  have hcard : (n + 1) * A.card ≤ B.card := by
    have hsub : ((Finset.univ : Finset (Fin (n + 1))) ×ˢ A).image
        (fun x => extendPerm x.1 x.2) ⊆ B := by
      intro σ hσ
      rcases Finset.mem_image.mp hσ with ⟨⟨p, e⟩, hpe, rfl⟩
      simp only [Finset.mem_product, Finset.mem_univ, true_and, A, Finset.mem_filter,
        decide_eq_true_eq] at hpe
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      exact isUniversal_extendPerm p e hpe
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (extendPerm_injective n),
      Finset.card_product, Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  have hcast : ((n + 1 : ℕ) : ℝ) * (A.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hcard
  have hfact : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; rfl
  rw [hfact, div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n)) (by positivity)]
  nlinarith

private lemma probUniversal_mono (k : ℕ) {n m : ℕ} (hnm : n ≤ m) :
    probUniversal k n ≤ probUniversal k m := by
  induction hnm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (probUniversal_le_succ k _)

/-- A Boolean `R × C` matrix is `k`-universal if every `τ ∈ Equiv.Perm (Fin k)` appears
at strictly increasing rows `row i` and strictly increasing columns `col (τ i)`. -/
private def MatrixUniversal (k R C : ℕ) (M : Fin R → Fin C → Bool) : Prop :=
  ∀ τ : Equiv.Perm (Fin k),
    ∃ (row : Fin k → Fin R) (col : Fin k → Fin C),
      StrictMono row ∧ StrictMono col ∧ ∀ i : Fin k, M (row i) (col (τ i)) = true

/-- Occupancy matrix of `m` balls placed into `Fin R × Fin C`. -/
private def occMat {m R C : ℕ} (u : Fin m → Fin R × Fin C) : Fin R → Fin C → Bool :=
  fun r c => decide (∃ j : Fin m, u j = (r, c))

/-- Lexicographic integer key breaking ties in `a : Fin m → Fin R` via `π : Equiv.Perm (Fin m)`. -/
private def lexKey {m R : ℕ} (a : Fin m → Fin R) (π : Equiv.Perm (Fin m)) (j : Fin m) : ℕ :=
  (a j).val * m + (π j).val

private lemma lexKey_injective {m R : ℕ} (a : Fin m → Fin R) (π : Equiv.Perm (Fin m)) :
    Function.Injective (lexKey a π) := by
  intro i j h
  have hpi : (π i).val < m := (π i).isLt
  have hpj : (π j).val < m := (π j).isLt
  have hEq : (a i).val * m + (π i).val = (a j).val * m + (π j).val := h
  have hdiv : (a i).val = (a j).val := by
    have h1 : ((a i).val * m + (π i).val) / m = (a i).val := by
      have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hpi
      rw [add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hpi, zero_add]
    have h2 : ((a j).val * m + (π j).val) / m = (a j).val := by
      have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hpj
      rw [add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hpj, zero_add]
    rw [← h1, hEq, h2]
  have hp_eq : (π i).val = (π j).val := by
    rw [hdiv] at hEq
    exact Nat.add_left_cancel hEq
  exact π.injective (Fin.ext hp_eq)

private lemma lexKey_lt_of_lt {m R : ℕ} (a : Fin m → Fin R) (π : Equiv.Perm (Fin m))
    {i j : Fin m} (hlt : a i < a j) : lexKey a π i < lexKey a π j := by
  unfold lexKey
  have h1 : (a i).val + 1 ≤ (a j).val := hlt
  have h2 : ((a i).val + 1) * m ≤ (a j).val * m := Nat.mul_le_mul_right m h1
  have hpi : (π i).val < m := (π i).isLt
  linarith

/-- Rank permutation induced by `(a, π)`. -/
private def rankFun {m R : ℕ} (a : Fin m → Fin R) (π : Equiv.Perm (Fin m)) (i : Fin m) : Fin m :=
  ⟨(Finset.univ.filter (fun j : Fin m => lexKey a π j < lexKey a π i)).card, by
    have hsub : Finset.univ.filter (fun j : Fin m => lexKey a π j < lexKey a π i) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun hEq => ?_⟩
      have hi : i ∈ Finset.univ.filter (fun j : Fin m => lexKey a π j < lexKey a π i) := by
        rw [hEq]; exact Finset.mem_univ i
      exact lt_irrefl _ (Finset.mem_filter.mp hi).2
    simpa [Fintype.card_fin] using Finset.card_lt_card hsub⟩

private lemma rankFun_lt_iff {m R : ℕ} (a : Fin m → Fin R) (π : Equiv.Perm (Fin m))
    (i j : Fin m) : rankFun a π i < rankFun a π j ↔ lexKey a π i < lexKey a π j := by
  have hdir : ∀ x y : Fin m, lexKey a π x < lexKey a π y → rankFun a π x < rankFun a π y := by
    intro x y hxy
    change (Finset.univ.filter (fun l : Fin m => lexKey a π l < lexKey a π x)).card <
      (Finset.univ.filter (fun l : Fin m => lexKey a π l < lexKey a π y)).card
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun l hl => ?_, fun hEq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact lt_trans hl hxy
    · have hx : x ∈ Finset.univ.filter (fun l : Fin m => lexKey a π l < lexKey a π y) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
      rw [← hEq] at hx
      exact lt_irrefl _ (Finset.mem_filter.mp hx).2
  constructor
  · intro hlt
    rcases lt_trichotomy (lexKey a π i) (lexKey a π j) with h | h | h
    · exact h
    · exfalso
      have hij : i = j := lexKey_injective a π h
      subst hij
      exact lt_irrefl _ hlt
    · exfalso
      exact lt_asymm hlt (hdir j i h)
  · exact hdir i j

private noncomputable def rankPerm {m R : ℕ} (a : Fin m → Fin R) (π : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin m) :=
  Equiv.ofBijective (rankFun a π) ((Finite.injective_iff_bijective).mp fun i j hij => by
    rcases lt_trichotomy (lexKey a π i) (lexKey a π j) with h | h | h
    · exact absurd ((rankFun_lt_iff a π i j).mpr h) (by rw [hij]; exact lt_irrefl _)
    · exact lexKey_injective a π h
    · exact absurd ((rankFun_lt_iff a π j i).mpr h) (by rw [hij]; exact lt_irrefl _))

private lemma rankPerm_apply {m R : ℕ} (a : Fin m → Fin R) (π : Equiv.Perm (Fin m)) (i : Fin m) :
    rankPerm a π i = rankFun a π i := rfl

private lemma rankPerm_comp_right {m R : ℕ} (a : Fin m → Fin R) (π ρ : Equiv.Perm (Fin m)) :
    rankPerm (a ∘ ρ) (π * ρ) = rankPerm a π * ρ := by
  ext i
  change (Finset.univ.filter (fun j : Fin m => lexKey (a ∘ ρ) (π * ρ) j < lexKey (a ∘ ρ) (π * ρ) i)).card =
    (Finset.univ.filter (fun j : Fin m => lexKey a π j < lexKey a π (ρ i))).card
  refine Finset.card_bij (fun j _ => ρ j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h
    exact ρ.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨ρ.symm j, ?_, ρ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change lexKey a π (ρ (ρ.symm j)) < lexKey a π (ρ i)
    rwa [ρ.apply_symm_apply]

private lemma card_rankPerm_fiber (m R : ℕ) (τ : Equiv.Perm (Fin m)) :
    (Finset.univ.filter (fun x : (Fin m → Fin R) × Equiv.Perm (Fin m) =>
      rankPerm x.1 x.2 = τ)).card = R ^ m := by
  have hconst : ∀ τ₁ τ₂ : Equiv.Perm (Fin m),
      (Finset.univ.filter (fun x : (Fin m → Fin R) × Equiv.Perm (Fin m) =>
        rankPerm x.1 x.2 = τ₁)).card =
      (Finset.univ.filter (fun x : (Fin m → Fin R) × Equiv.Perm (Fin m) =>
        rankPerm x.1 x.2 = τ₂)).card := by
    intro τ₁ τ₂
    let ρ : Equiv.Perm (Fin m) := τ₁⁻¹ * τ₂
    refine Finset.card_bij (fun x _ => (x.1 ∘ ρ, x.2 * ρ)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [rankPerm_comp_right, hx, show τ₁ * (τ₁⁻¹ * τ₂) = τ₂ by group]
    · rintro ⟨a₁, π₁⟩ _ ⟨a₂, π₂⟩ _ h
      have ha : a₁ ∘ ρ = a₂ ∘ ρ := congrArg Prod.fst h
      have hπ : π₁ * ρ = π₂ * ρ := congrArg Prod.snd h
      refine Prod.ext ?_ (mul_right_cancel hπ)
      funext j
      have := congrFun ha (ρ.symm j)
      simpa using this
    · rintro ⟨a, π⟩ hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨(a ∘ ⇑ρ⁻¹, π * ρ⁻¹), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [rankPerm_comp_right, hx]
        have : τ₂ * ρ⁻¹ = τ₁ := by dsimp [ρ]; group
        exact this
      · refine Prod.ext ?_ (by group)
        funext j
        change a ((ρ⁻¹ * ρ) j) = a j
        simp
  have hsum :
      ∑ σ : Equiv.Perm (Fin m),
        (Finset.univ.filter (fun x : (Fin m → Fin R) × Equiv.Perm (Fin m) =>
          rankPerm x.1 x.2 = σ)).card =
      Fintype.card ((Fin m → Fin R) × Equiv.Perm (Fin m)) := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise (f := fun x : (Fin m → Fin R) × Equiv.Perm (Fin m) =>
      rankPerm x.1 x.2) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  have heq :
      m.factorial * (Finset.univ.filter (fun x : (Fin m → Fin R) × Equiv.Perm (Fin m) =>
        rankPerm x.1 x.2 = τ)).card = R ^ m * m.factorial := by
    calc
      m.factorial * (Finset.univ.filter (fun x : (Fin m → Fin R) × Equiv.Perm (Fin m) =>
          rankPerm x.1 x.2 = τ)).card
          = ∑ _σ : Equiv.Perm (Fin m),
              (Finset.univ.filter (fun x : (Fin m → Fin R) × Equiv.Perm (Fin m) =>
                rankPerm x.1 x.2 = τ)).card := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
      _ = ∑ σ : Equiv.Perm (Fin m),
            (Finset.univ.filter (fun x : (Fin m → Fin R) × Equiv.Perm (Fin m) =>
              rankPerm x.1 x.2 = σ)).card :=
            Finset.sum_congr rfl fun σ _ => hconst τ σ
      _ = Fintype.card ((Fin m → Fin R) × Equiv.Perm (Fin m)) := hsum
      _ = R ^ m * m.factorial := by
            rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m) (heq.trans (mul_comm _ _))

/-- Induced permutation from ball placements `(a, b)` and tie-breakers `(πX, πY)`. -/
private noncomputable def gridPerm {m R C : ℕ}
    (a : Fin m → Fin R) (b : Fin m → Fin C)
    (πX πY : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m) :=
  rankPerm b πY * (rankPerm a πX)⁻¹

private lemma isUniversal_gridPerm_of_matrixUniversal {k m R C : ℕ}
    (u : Fin m → Fin R × Fin C) (πX πY : Equiv.Perm (Fin m))
    (hu : MatrixUniversal k R C (occMat u)) :
    IsUniversal k (gridPerm (Prod.fst ∘ u) (Prod.snd ∘ u) πX πY) := by
  intro τ
  rcases hu τ with ⟨row, col, hrow, hcol, hM⟩
  have hex : ∀ i : Fin k, ∃ j : Fin m, u j = (row i, col (τ i)) := fun i =>
    of_decide_eq_true (hM i)
  choose jOf hjOf using hex
  let a : Fin m → Fin R := Prod.fst ∘ u
  let b : Fin m → Fin C := Prod.snd ∘ u
  have ha : ∀ i : Fin k, a (jOf i) = row i := fun i => congrArg Prod.fst (hjOf i)
  have hb : ∀ i : Fin k, b (jOf i) = col (τ i) := fun i => congrArg Prod.snd (hjOf i)
  refine ⟨fun i => rankPerm a πX (jOf i), ?_, ?_⟩
  · intro i₁ i₂ hlt
    dsimp only
    rw [rankPerm_apply, rankPerm_apply, rankFun_lt_iff]
    exact lexKey_lt_of_lt a πX (by rw [ha, ha]; exact hrow hlt)
  · intro i₁ i₂
    have hval : ∀ i : Fin k, gridPerm a b πX πY (rankPerm a πX (jOf i)) = rankPerm b πY (jOf i) := by
      intro i
      simp [gridPerm, Equiv.Perm.mul_apply]
    rw [hval i₁, hval i₂, rankPerm_apply, rankPerm_apply, rankFun_lt_iff]
    constructor
    · intro hlt
      exact lexKey_lt_of_lt b πY (by rw [hb, hb]; exact hcol hlt)
    · intro hlt
      rcases lt_trichotomy (τ i₁) (τ i₂) with h | h | h
      · exact h
      · exfalso
        have hi : i₁ = i₂ := τ.injective h
        subst hi
        exact lt_irrefl _ hlt
      · exfalso
        have hgt : lexKey b πY (jOf i₂) < lexKey b πY (jOf i₁) :=
          lexKey_lt_of_lt b πY (by rw [hb, hb]; exact hcol h)
        exact lt_asymm hlt hgt

/-- Exact balls-into-grid lower bound on `probUniversal k m`. -/
private lemma probOccUniversal_le_probUniversal (k m R C : ℕ) (hR : 0 < R) (hC : 0 < C) :
    ((Finset.univ.filter (fun u : Fin m → Fin R × Fin C =>
      @decide (MatrixUniversal k R C (occMat u)) (Classical.propDecidable _))).card : ℝ) /
        ((R * C : ℝ) ^ m) ≤
      probUniversal k m := by
  classical
  let Space := ((Fin m → Fin R) × Equiv.Perm (Fin m)) × ((Fin m → Fin C) × Equiv.Perm (Fin m))
  let toU : Space → (Fin m → Fin R × Fin C) := fun x j => (x.1.1 j, x.2.1 j)
  let toPerm : Space → Equiv.Perm (Fin m) := fun x => gridPerm x.1.1 x.2.1 x.1.2 x.2.2
  have hfiber : ∀ σ : Equiv.Perm (Fin m),
      (Finset.univ.filter (fun x : Space => toPerm x = σ)).card =
        m.factorial * (R * C) ^ m := by
    intro σ
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun x : Space => rankPerm x.1.1 x.1.2)
      (t := (Finset.univ : Finset (Equiv.Perm (Fin m))))
      (fun _ _ => Finset.mem_univ _)]
    have hterm : ∀ τX : Equiv.Perm (Fin m),
        ((Finset.univ.filter (fun x : Space => toPerm x = σ)).filter
          (fun x : Space => rankPerm x.1.1 x.1.2 = τX)).card = (R * C) ^ m := by
      intro τX
      have heq :
          (Finset.univ.filter (fun x : Space => toPerm x = σ)).filter
            (fun x : Space => rankPerm x.1.1 x.1.2 = τX) =
          (Finset.univ.filter (fun p : (Fin m → Fin R) × Equiv.Perm (Fin m) =>
            rankPerm p.1 p.2 = τX)) ×ˢ
          (Finset.univ.filter (fun q : (Fin m → Fin C) × Equiv.Perm (Fin m) =>
            rankPerm q.1 q.2 = σ * τX)) := by
        apply Finset.ext
        rintro ⟨p, q⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        dsimp only [toPerm, gridPerm]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h2, ?_⟩
          rw [h2] at h1
          calc
            rankPerm q.1 q.2 = rankPerm q.1 q.2 * τX⁻¹ * τX := by group
            _ = σ * τX := by rw [h1]
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h1⟩
          rw [h1, h2]
          group
      rw [heq, Finset.card_product, card_rankPerm_fiber, card_rankPerm_fiber, Nat.mul_pow]
    rw [Finset.sum_congr rfl fun τX _ => hterm τX, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  let goodU := Finset.univ.filter (fun u : Fin m → Fin R × Fin C =>
    @decide (MatrixUniversal k R C (occMat u)) (Classical.propDecidable _))
  let goodPerm := Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
    @decide (IsUniversal k σ) (Classical.propDecidable _))
  have hsub :
      Finset.univ.filter (fun x : Space => toU x ∈ goodU) ⊆
      Finset.univ.filter (fun x : Space => toPerm x ∈ goodPerm) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodU, goodPerm, decide_eq_true_eq] at hx ⊢
    exact isUniversal_gridPerm_of_matrixUniversal (toU x) x.1.2 x.2.2 hx
  have hlhs :
      (Finset.univ.filter (fun x : Space => toU x ∈ goodU)).card =
        goodU.card * (m.factorial * m.factorial) := by
    have hbi :
        (Finset.univ.filter (fun x : Space => toU x ∈ goodU)).card =
        (goodU ×ˢ ((Finset.univ : Finset (Equiv.Perm (Fin m))) ×ˢ
          (Finset.univ : Finset (Equiv.Perm (Fin m))))).card := by
      refine Finset.card_bij (fun x _ => (toU x, (x.1.2, x.2.2))) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [hx]
      · rintro ⟨⟨a₁, πX₁⟩, ⟨b₁, πY₁⟩⟩ _ ⟨⟨a₂, πX₂⟩, ⟨b₂, πY₂⟩⟩ _ h
        have hu : toU ((a₁, πX₁), (b₁, πY₁)) = toU ((a₂, πX₂), (b₂, πY₂)) := congrArg Prod.fst h
        have hπX : πX₁ = πX₂ := congrArg (fun p => p.2.1) h
        have hπY : πY₁ = πY₂ := congrArg (fun p => p.2.2) h
        have ha : a₁ = a₂ := funext fun j => congrArg Prod.fst (congrFun hu j)
        have hb : b₁ = b₂ := funext fun j => congrArg Prod.snd (congrFun hu j)
        simp [ha, hb, hπX, hπY]
      · rintro ⟨u, ⟨πX, πY⟩⟩ hu
        simp only [Finset.mem_product, Finset.mem_univ, and_true] at hu
        refine ⟨((Prod.fst ∘ u, πX), (Prod.snd ∘ u, πY)), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hu
        · rfl
    rw [hbi, Finset.card_product, Finset.card_product, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
  have hrhs :
      (Finset.univ.filter (fun x : Space => toPerm x ∈ goodPerm)).card =
        goodPerm.card * (m.factorial * (R * C) ^ m) := by
    rw [Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter (fun x : Space => toPerm x ∈ goodPerm))
      (f := toPerm) (t := goodPerm)
      (fun x hx => (Finset.mem_filter.mp hx).2)]
    have hterm : ∀ σ ∈ goodPerm,
        ((Finset.univ.filter (fun x : Space => toPerm x ∈ goodPerm)).filter
          (fun x : Space => toPerm x = σ)).card = m.factorial * (R * C) ^ m := by
      intro σ hσ
      rw [← hfiber σ]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hσ, h⟩⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hnat : goodU.card * (m.factorial * m.factorial) ≤
      goodPerm.card * (m.factorial * (R * C) ^ m) := by
    rw [← hlhs, ← hrhs]
    exact Finset.card_le_card hsub
  have hcancel : goodU.card * m.factorial ≤ goodPerm.card * (R * C) ^ m := by
    have h1 : m.factorial * (goodU.card * m.factorial) ≤
        m.factorial * (goodPerm.card * (R * C) ^ m) := by
      linarith
    exact Nat.le_of_mul_le_mul_left h1 (Nat.factorial_pos m)
  rw [probUniversal_eq_card_div]
  have hRC_pos : (0 : ℝ) < (R * C : ℝ) ^ m := by positivity
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [div_le_div_iff₀ hRC_pos hfact_pos]
  exact_mod_cast hcancel

end Coupling

/-! ## Section 2: Multinomial Fiber Counting and Finite Poissonization -/

section Poissonization

private lemma sigma_cast_inj {I : Type*} {f : I → ℕ} {i : I}
    {s₁ s₂ : Σ x : I, Fin (f x)} (h₁ : s₁.1 = i) (h₂ : s₂.1 = i)
    (heq : (h₁ ▸ s₁.2 : Fin (f i)) = (h₂ ▸ s₂.2 : Fin (f i))) : s₁ = s₂ := by
  rcases s₁ with ⟨i₁, q₁⟩
  rcases s₂ with ⟨i₂, q₂⟩
  dsimp only at h₁ h₂ heq
  subst h₁; subst h₂
  exact congrArg (Sigma.mk _) heq

private lemma sigma_cast_mk {I : Type*} {f : I → ℕ} {i : I} {q : Fin (f i)}
    {s : Σ x : I, Fin (f x)} (hs : s = ⟨i, q⟩) (h1 : s.1 = i) :
    (h1 ▸ s.2 : Fin (f i)) = q := by
  subst hs; rfl

/-- Exact multinomial fiber count: for any finite type `I` and counts `f : I → ℕ` summing to `m`,
the number of maps `u : Fin m → I` with histogram `f` multiplied by `∏ i, (f i)!` equals `m!`. -/
private lemma card_hist_mul_prod_factorial {I : Type*} [Fintype I] [DecidableEq I]
    (m : ℕ) (f : I → ℕ) (hsum : ∑ i : I, f i = m) :
    (Finset.univ.filter (fun u : Fin m → I =>
      ∀ i : I, (Finset.univ.filter (fun j : Fin m => u j = i)).card = f i)).card *
      (∏ i : I, (f i).factorial) = m.factorial := by
  classical
  have hcard_sig : Fintype.card (Fin m) = Fintype.card (Σ i : I, Fin (f i)) := by
    rw [Fintype.card_fin, Fintype.card_sigma]
    simp [hsum]
  let e₀ : Fin m ≃ Σ i : I, Fin (f i) := Fintype.equivOfCardEq hcard_sig
  let u₀ : Fin m → I := fun j => (e₀ j).1
  let H : Finset (Fin m → I) := Finset.univ.filter (fun u : Fin m → I =>
    ∀ i : I, (Finset.univ.filter (fun j : Fin m => u j = i)).card = f i)
  have hu₀_card : ∀ i : I, (Finset.univ.filter (fun j : Fin m => u₀ j = i)).card = f i := by
    intro i
    trans (Finset.univ : Finset (Fin (f i))).card
    swap; · simp
    refine Finset.card_bij (fun j hj => by
      have h : (e₀ j).1 = i := (Finset.mem_filter.mp hj).2
      exact h ▸ (e₀ j).2) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ hj₁ j₂ hj₂ heq
      have h₁ : (e₀ j₁).1 = i := (Finset.mem_filter.mp hj₁).2
      have h₂ : (e₀ j₂).1 = i := (Finset.mem_filter.mp hj₂).2
      exact e₀.injective (sigma_cast_inj h₁ h₂ heq)
    · intro q _
      refine ⟨e₀.symm ⟨i, q⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, u₀, Equiv.apply_symm_apply]
      · exact sigma_cast_mk (e₀.apply_symm_apply ⟨i, q⟩) _
  have hcomp_mem : ∀ π : Equiv.Perm (Fin m), (u₀ ∘ π) ∈ H := by
    intro π
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    rw [← hu₀_card i]
    refine Finset.card_bij (fun j _ => π j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
      exact hj
    · intro j₁ _ j₂ _ h; exact π.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        Equiv.apply_symm_apply]
      exact hj
  have hfiber : ∀ u ∈ H,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => u₀ ∘ π = u)).card =
        ∏ i : I, (f i).factorial := by
    intro u hu
    have hu_card : ∀ i : I, (Finset.univ.filter (fun j : Fin m => u j = i)).card = f i :=
      (Finset.mem_filter.mp hu).2
    let Fibers := ∀ i : I, {j : Fin m // u j = i} ≃ Fin (f i)
    have hcard_fib : Fintype.card Fibers = ∏ i : I, (f i).factorial := by
      rw [Fintype.card_pi]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hc : Fintype.card {j : Fin m // u j = i} = f i := by
        rw [Fintype.card_subtype]; exact hu_card i
      have e_i : {j : Fin m // u j = i} ≃ Fin (f i) :=
        Fintype.equivOfCardEq (by rw [hc, Fintype.card_fin])
      have hcongr : ({j : Fin m // u j = i} ≃ Fin (f i)) ≃ Equiv.Perm (Fin (f i)) :=
        Equiv.equivCongr e_i (Equiv.refl _)
      rw [Fintype.card_congr hcongr, Fintype.card_perm, Fintype.card_fin]
    rw [← hcard_fib, ← Finset.card_univ]
    refine Finset.card_bij
      (fun π hπ => fun i =>
        let hEq : u₀ ∘ π = u := (Finset.mem_filter.mp hπ).2
        let toF : {j : Fin m // u j = i} → Fin (f i) := fun ⟨j, hj⟩ => by
          have h1 : (e₀ (π j)).1 = i := (congrFun hEq j).trans hj
          exact h1 ▸ (e₀ (π j)).2
        have hbij : Function.Bijective toF :=
          (Fintype.bijective_iff_injective_and_card toF).mpr
            ⟨fun ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ h => by
              have h1 : (e₀ (π j₁)).1 = i := (congrFun hEq j₁).trans hj₁
              have h2 : (e₀ (π j₂)).1 = i := (congrFun hEq j₂).trans hj₂
              exact Subtype.ext (π.injective (e₀.injective (sigma_cast_inj h1 h2 h))),
             by rw [Fintype.card_subtype, hu_card i, Fintype.card_fin]⟩
        Equiv.ofBijective toF hbij)
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro π₁ hπ₁ π₂ hπ₂ h
      have hEq₁ : u₀ ∘ π₁ = u := (Finset.mem_filter.mp hπ₁).2
      have hEq₂ : u₀ ∘ π₂ = u := (Finset.mem_filter.mp hπ₂).2
      ext j
      have hi := congrArg (fun φ : Fibers => φ (u j) ⟨j, rfl⟩) h
      dsimp only [Equiv.ofBijective_apply] at hi
      have h1 : (e₀ (π₁ j)).1 = u j := congrFun hEq₁ j
      have h2 : (e₀ (π₂ j)).1 = u j := congrFun hEq₂ j
      exact congrArg Fin.val (e₀.injective (sigma_cast_inj h1 h2 hi))
    · intro φ _
      let g : Fin m → Σ i : I, Fin (f i) := fun j => ⟨u j, φ (u j) ⟨j, rfl⟩⟩
      have hg_inj : Function.Injective g := by
        intro j₁ j₂ h
        have ⟨hu_eq, hsnd⟩ := Sigma.mk.inj_iff.mp h
        have hstep : ∀ (i₁ i₂ : I) (h₁ : u j₁ = i₁) (h₂ : u j₂ = i₂) (hi : i₁ = i₂),
            HEq (φ i₁ ⟨j₁, h₁⟩) (φ i₂ ⟨j₂, h₂⟩) → j₁ = j₂ := by
          rintro i₁ _ h₁ h₂ rfl hheq
          exact congrArg Subtype.val ((φ i₁).injective (eq_of_heq hheq))
        exact hstep (u j₁) (u j₂) rfl rfl hu_eq hsnd
      let e_g : Fin m ≃ Σ i : I, Fin (f i) :=
        Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard_sig⟩)
      let π : Equiv.Perm (Fin m) := e_g.trans e₀.symm
      have hπ_eq : u₀ ∘ π = u := by
        funext j
        change (e₀ (e₀.symm (e_g j))).1 = u j
        rw [e₀.apply_symm_apply]
        rfl
      refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ_eq⟩, ?_⟩
      funext i
      ext ⟨j, hj⟩
      dsimp only [Equiv.ofBijective_apply]
      have hval : e₀ (π j) = ⟨u j, φ (u j) ⟨j, rfl⟩⟩ := e₀.apply_symm_apply (g j)
      cases hj
      exact congrArg Fin.val (sigma_cast_mk hval _)
  have htot : m.factorial = ∑ u ∈ H,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => u₀ ∘ π = u)).card := by
    calc
      m.factorial = Fintype.card (Equiv.Perm (Fin m)) := by
            rw [Fintype.card_perm, Fintype.card_fin]
      _ = (Finset.univ : Finset (Equiv.Perm (Fin m))).card := (Finset.card_univ).symm
      _ = ∑ u ∈ H, (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => u₀ ∘ π = u)).card :=
            Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin m) => u₀ ∘ π)
              (t := H) (fun π _ => hcomp_mem π)
  rw [htot, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

/-- Truncated Poisson weight on `Fin (n + 1)` with parameter `lam > 0`. -/
private noncomputable def poisWt (lam : ℝ) {n : ℕ} (t : Fin (n + 1)) : ℝ :=
  Real.exp (-lam) * lam ^ t.val / (t.val.factorial : ℝ)

private lemma poisWt_nonneg {lam : ℝ} (hlam : 0 ≤ lam) {n : ℕ} (t : Fin (n + 1)) :
    0 ≤ poisWt lam t := by
  unfold poisWt
  positivity

private noncomputable def poisZ (lam : ℝ) (n : ℕ) : ℝ :=
  ∑ t : Fin (n + 1), poisWt lam t

private lemma poisZ_le_one {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) : poisZ lam n ≤ 1 := by
  unfold poisZ poisWt
  have hsum : ∑ t : Fin (n + 1), Real.exp (-lam) * lam ^ t.val / (t.val.factorial : ℝ) =
      Real.exp (-lam) * ∑ t ∈ Finset.range (n + 1), lam ^ t / (t.factorial : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun t => Real.exp (-lam) * lam ^ t / (t.factorial : ℝ)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [hsum]
  have hle : ∑ t ∈ Finset.range (n + 1), lam ^ t / (t.factorial : ℝ) ≤ Real.exp lam :=
    Real.sum_le_exp_of_nonneg hlam (n + 1)
  calc
    Real.exp (-lam) * ∑ t ∈ Finset.range (n + 1), lam ^ t / (t.factorial : ℝ)
        ≤ Real.exp (-lam) * Real.exp lam :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma poisZ_pos {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) : 0 < poisZ lam n := by
  unfold poisZ
  have h0 : poisWt lam ⟨0, Nat.zero_lt_succ n⟩ ≤ ∑ t : Fin (n + 1), poisWt lam t :=
    Finset.single_le_sum (fun t _ => poisWt_nonneg hlam t) (Finset.mem_univ _)
  have hpos0 : 0 < poisWt lam ⟨0, Nat.zero_lt_succ n⟩ := by
    unfold poisWt
    simp [Real.exp_pos]
  exact lt_of_lt_of_le hpos0 h0

/-- Bernoulli(`p`) probability weight of a Boolean configuration `x : ι → Bool`. -/
private def bernWeight {ι : Type*} [Fintype ι] (p : ℝ) (x : ι → Bool) : ℝ :=
  ∏ i : ι, (if x i then p else 1 - p)

private lemma sum_bernWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    ∑ x : ι → Bool, bernWeight p x = 1 := by
  unfold bernWeight
  rw [← Fintype.prod_sum (fun (_ : ι) (b : Bool) => if b then p else 1 - p)]
  simp

private lemma bernWeight_nonneg {ι : Type*} [Fintype ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : ι → Bool) : 0 ≤ bernWeight p x := by
  unfold bernWeight
  refine Finset.prod_nonneg fun i _ => ?_
  cases x i <;> simp <;> linarith

/-- Bernoulli(`p`) probability of a `k`-universal `R × C` Boolean matrix. -/
private noncomputable def probBernMatrixUniversal (k R C : ℕ) (p : ℝ) : ℝ :=
  ∑ x : Fin R × Fin C → Bool,
    if @decide (MatrixUniversal k R C (fun r c => x (r, c))) (Classical.propDecidable _)
    then bernWeight p x else 0

/-- Support indicator of a count configuration `f : I → Fin (n + 1)`. -/
private def suppBool {I : Type*} {n : ℕ} (f : I → Fin (n + 1)) : I → Bool :=
  fun i => decide (0 < (f i).val)

private lemma sum_poisWt_supp {I : Type*} [Fintype I] [DecidableEq I]
    {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) (x : I → Bool) :
    let p := (poisZ lam n - Real.exp (-lam)) / poisZ lam n
    ∑ f ∈ Finset.univ.filter (fun f : I → Fin (n + 1) => suppBool f = x),
        (∏ i : I, poisWt lam (f i)) =
      (poisZ lam n) ^ (Fintype.card I) * bernWeight p x := by
  classical
  intro p
  have hZpos : 0 < poisZ lam n := poisZ_pos hlam n
  have hZne : poisZ lam n ≠ 0 := hZpos.ne'
  have hterm : ∀ i : I,
      ∑ t ∈ Finset.univ.filter (fun t : Fin (n + 1) => decide (0 < t.val) = x i), poisWt lam t =
      poisZ lam n * (if x i then p else 1 - p) := by
    intro i
    cases hx : x i
    · have hfilt : Finset.univ.filter (fun t : Fin (n + 1) => decide (0 < t.val) = false) =
          {⟨0, Nat.zero_lt_succ n⟩} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          decide_eq_false_iff_not, not_lt, Nat.le_zero]
        exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      rw [hfilt, Finset.sum_singleton]
      have h0 : poisWt lam ⟨0, Nat.zero_lt_succ n⟩ = Real.exp (-lam) := by
        unfold poisWt; simp
      rw [h0]
      simp only [Bool.false_eq_true, ↓reduceIte, p]
      field_simp [hZne]
      ring
    · have hfilt : Finset.univ.filter (fun t : Fin (n + 1) => decide (0 < t.val) = true) =
          Finset.univ.erase ⟨0, Nat.zero_lt_succ n⟩ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
          decide_eq_true_eq]
        constructor
        · intro h heq; rw [heq] at h; exact lt_irrefl 0 h
        · intro h
          exact Nat.pos_of_ne_zero fun h0 => h (Fin.ext h0)
      rw [hfilt, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      have h0 : poisWt lam ⟨0, Nat.zero_lt_succ n⟩ = Real.exp (-lam) := by
        unfold poisWt; simp
      rw [h0]
      change poisZ lam n - Real.exp (-lam) = poisZ lam n * (if true = true then p else 1 - p)
      simp only [↓reduceIte, p]
      field_simp [hZne]
  have hprod :
      (poisZ lam n) ^ (Fintype.card I) * bernWeight p x =
      ∏ i : I, ∑ t : Fin (n + 1), if decide (0 < t.val) = x i then poisWt lam t else 0 := by
    unfold bernWeight
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, hterm i]
  rw [hprod, Fintype.prod_sum (fun (i : I) (t : Fin (n + 1)) =>
    if decide (0 < t.val) = x i then poisWt lam t else 0)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hfx : suppBool f = x
  · rw [if_pos hfx]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : decide (0 < (f i).val) = x i := congrFun hfx i
    rw [if_pos hi]
  · rw [if_neg hfx]
    have hex : ∃ i : I, decide (0 < (f i).val) ≠ x i := by
      by_contra hall
      push Not at hall
      exact hfx (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)).symm

/-- Purely finite Poissonization lower bound on `probUniversal k n`. -/
private lemma poisson_lower_bound (k n R C : ℕ) (hR : 0 < R) (hC : 0 < C)
    {lam : ℝ} (hlam : 0 < lam) :
    let I := Fin R × Fin C
    let p := (poisZ lam n - Real.exp (-lam)) / poisZ lam n
    let tail := ∑ f ∈ Finset.univ.filter (fun f : I → Fin (n + 1) =>
        n < ∑ i : I, (f i).val), ∏ i : I, poisWt lam (f i)
    (poisZ lam n) ^ (R * C) * probBernMatrixUniversal k R C p - tail ≤
      probUniversal k n := by
  classical
  intro I p tail
  have hcardI : Fintype.card I = R * C := by simp [I]
  let goodX : Finset (I → Bool) := Finset.univ.filter (fun x : I → Bool =>
    @decide (MatrixUniversal k R C (fun r c => x (r, c))) (Classical.propDecidable _))
  let goodF : Finset (I → Fin (n + 1)) := Finset.univ.filter (fun f : I → Fin (n + 1) =>
    @decide (MatrixUniversal k R C (fun r c => suppBool f (r, c))) (Classical.propDecidable _))
  -- Step 1: Rewrite Z^(R*C) * probBernMatrixUniversal as sum over goodF
  have hstep1 :
      (poisZ lam n) ^ (R * C) * probBernMatrixUniversal k R C p =
        ∑ f ∈ goodF, ∏ i : I, poisWt lam (f i) := by
    unfold probBernMatrixUniversal
    rw [← Finset.sum_filter, Finset.mul_sum]
    have h1 :
        ∑ x ∈ goodX, (poisZ lam n) ^ (R * C) * bernWeight p x =
        ∑ x ∈ goodX, ∑ f ∈ Finset.univ.filter (fun f : I → Fin (n + 1) => suppBool f = x),
          ∏ i : I, poisWt lam (f i) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hcardI]
      exact (sum_poisWt_supp hlam.le n x).symm
    rw [h1]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := goodF) (t := goodX)
      (g := suppBool) (f := fun f : I → Fin (n + 1) => ∏ i : I, poisWt lam (f i))
      (fun f hf => by
        simp only [goodF, goodX, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        exact hf)
    rw [← hfib]
    refine Finset.sum_congr rfl fun x hx => ?_
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodF]
    constructor
    · rintro rfl
      exact ⟨(Finset.mem_filter.mp hx).2, rfl⟩
    · exact fun h => h.2
  -- Step 2: Split goodF into ∑ f ≤ n and ∑ f > n
  let goodLe : Finset (I → Fin (n + 1)) := goodF.filter (fun f => ∑ i : I, (f i).val ≤ n)
  have hsplit :
      ∑ f ∈ goodF, (∏ i : I, poisWt lam (f i)) ≤
        (∑ f ∈ goodLe, ∏ i : I, poisWt lam (f i)) + tail := by
    have hpart := Finset.sum_filter_add_sum_filter_not goodF
      (fun f : I → Fin (n + 1) => ∑ i : I, (f i).val ≤ n)
      (fun f => ∏ i : I, poisWt lam (f i))
    have hgt_le :
        ∑ f ∈ goodF.filter (fun f : I → Fin (n + 1) => ¬ ∑ i : I, (f i).val ≤ n),
            (∏ i : I, poisWt lam (f i)) ≤ tail := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun f _ _ =>
        Finset.prod_nonneg fun i _ => poisWt_nonneg hlam.le (f i))
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hf ⊢
      exact hf.2
    linarith
  -- Step 3: Bound sum over goodLe by probUniversal k n
  have hle_prob :
      ∑ f ∈ goodLe, (∏ i : I, poisWt lam (f i)) ≤ probUniversal k n := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := goodLe) (t := Finset.range (n + 1))
      (g := fun f : I → Fin (n + 1) => ∑ i : I, (f i).val)
      (fun f hf => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hf).2))]
    have hm_bound : ∀ m ∈ Finset.range (n + 1),
        ∑ f ∈ goodLe.filter (fun f => ∑ i : I, (f i).val = m), (∏ i : I, poisWt lam (f i)) ≤
          (Real.exp (-(R * C : ℝ) * lam) * ((R * C : ℝ) * lam) ^ m / (m.factorial : ℝ)) *
            probUniversal k n := by
      intro m hm
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      let Sm := goodLe.filter (fun f => ∑ i : I, (f i).val = m)
      have hprod_eq : ∀ f ∈ Sm,
          ∏ i : I, poisWt lam (f i) =
            (Real.exp (-(R * C : ℝ) * lam) * lam ^ m / (m.factorial : ℝ)) *
              ((Finset.univ.filter (fun u : Fin m → I =>
                ∀ i : I, (Finset.univ.filter (fun j : Fin m => u j = i)).card = (f i).val)).card : ℝ) := by
        intro f hf
        have hsum_m : ∑ i : I, (f i).val = m := (Finset.mem_filter.mp hf).2
        have hmult := card_hist_mul_prod_factorial m (fun i => (f i).val) hsum_m
        have hmultR :
            ((Finset.univ.filter (fun u : Fin m → I =>
              ∀ i : I, (Finset.univ.filter (fun j : Fin m => u j = i)).card = (f i).val)).card : ℝ) *
              (∏ i : I, ((f i).val.factorial : ℝ)) = (m.factorial : ℝ) := by
          exact_mod_cast hmult
        have hprod_pos : (0 : ℝ) < ∏ i : I, ((f i).val.factorial : ℝ) :=
          Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos m)
        have hpw :
            ∏ i : I, poisWt lam (f i) =
              Real.exp (-(R * C : ℝ) * lam) * lam ^ m / (∏ i : I, ((f i).val.factorial : ℝ)) := by
          unfold poisWt
          rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, hcardI, ← Real.exp_nat_mul, Finset.prod_pow_eq_pow_sum, hsum_m]
          congr 3
          push_cast; ring
        rw [hpw]
        rw [div_eq_iff hprod_pos.ne']
        calc
          Real.exp (-(R * C : ℝ) * lam) * lam ^ m
              = (Real.exp (-(R * C : ℝ) * lam) * lam ^ m / (m.factorial : ℝ)) * (m.factorial : ℝ) := by
                field_simp [hfact_pos.ne']
          _ = (Real.exp (-(R * C : ℝ) * lam) * lam ^ m / (m.factorial : ℝ)) *
                (((Finset.univ.filter (fun u : Fin m → I =>
                  ∀ i : I, (Finset.univ.filter (fun j : Fin m => u j = i)).card = (f i).val)).card : ℝ) *
                  (∏ i : I, ((f i).val.factorial : ℝ))) := by rw [← hmultR]
          _ = _ := by ring
      rw [Finset.sum_congr rfl hprod_eq, ← Finset.mul_sum]
      -- Sum of histogram fiber cardinalities over Sm equals #{u : Fin m → I | MatrixUniversal k (occMat u)}
      have hcard_sum :
          ∑ f ∈ Sm,
            (Finset.univ.filter (fun u : Fin m → I =>
              ∀ i : I, (Finset.univ.filter (fun j : Fin m => u j = i)).card = (f i).val)).card =
          (Finset.univ.filter (fun u : Fin m → I =>
            @decide (MatrixUniversal k R C (occMat u)) (Classical.propDecidable _))).card := by
        let hist : (Fin m → I) → (I → Fin (n + 1)) := fun u i =>
          ⟨(Finset.univ.filter (fun j : Fin m => u j = i)).card, by
            have hle : (Finset.univ.filter (fun j : Fin m => u j = i)).card ≤ m := by
              simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun j => u j = i)
            omega⟩
        have hocc_supp : ∀ u : Fin m → I, (fun r c => suppBool (hist u) (r, c)) = occMat u := by
          intro u
          funext r c
          simp only [suppBool, hist, occMat, decide_eq_decide]
          rw [Finset.card_pos]
          simp [Finset.Nonempty]
        have hhist_sum : ∀ u : Fin m → I, ∑ i : I, (hist u i).val = m := by
          intro u
          have := (Finset.card_eq_sum_card_fiberwise (f := u) (s := (Finset.univ : Finset (Fin m)))
            (t := (Finset.univ : Finset I)) (fun _ _ => Finset.mem_univ _)).symm
          simpa [hist, Fintype.card_fin] using this
        have hmaps : ∀ u ∈ Finset.univ.filter (fun u : Fin m → I =>
            @decide (MatrixUniversal k R C (occMat u)) (Classical.propDecidable _)), hist u ∈ Sm := by
          intro u hu
          have hu' : @decide (MatrixUniversal k R C (occMat u)) (Classical.propDecidable _) = true :=
            (Finset.mem_filter.mp hu).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ?_⟩, ?_⟩, hhist_sum u⟩
          · rwa [hocc_supp u]
          · rw [hhist_sum u]; exact hmn
        rw [Finset.card_eq_sum_card_fiberwise
          (s := Finset.univ.filter (fun u : Fin m → I =>
            @decide (MatrixUniversal k R C (occMat u)) (Classical.propDecidable _)))
          (f := hist) (t := Sm) hmaps]
        refine Finset.sum_congr rfl fun f hf => ?_
        congr 1
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hEq
          have hhf : hist u = f := by
            funext i
            exact Fin.ext (hEq i)
          refine ⟨?_, hhf⟩
          have hf_good := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1).2
          rw [← hocc_supp u, hhf]
          exact hf_good
        · rintro ⟨_, rfl⟩ i
          rfl
      have hcard_sumR :
          ∑ f ∈ Sm,
            ((Finset.univ.filter (fun u : Fin m → I =>
              ∀ i : I, (Finset.univ.filter (fun j : Fin m => u j = i)).card = (f i).val)).card : ℝ) =
          ((Finset.univ.filter (fun u : Fin m → I =>
            @decide (MatrixUniversal k R C (occMat u)) (Classical.propDecidable _))).card : ℝ) := by
        exact_mod_cast hcard_sum
      rw [hcard_sumR]
      have hcoup := (probOccUniversal_le_probUniversal k m R C hR hC).trans (probUniversal_mono k hmn)
      have hRC_pos : (0 : ℝ) < (R * C : ℝ) ^ m := by positivity
      have hmul_eq :
          (Real.exp (-(R * C : ℝ) * lam) * lam ^ m / (m.factorial : ℝ)) *
            ((Finset.univ.filter (fun u : Fin m → I =>
              @decide (MatrixUniversal k R C (occMat u)) (Classical.propDecidable _))).card : ℝ) =
          (Real.exp (-(R * C : ℝ) * lam) * ((R * C : ℝ) * lam) ^ m / (m.factorial : ℝ)) *
            (((Finset.univ.filter (fun u : Fin m → I =>
              @decide (MatrixUniversal k R C (occMat u)) (Classical.propDecidable _))).card : ℝ) /
              ((R * C : ℝ) ^ m)) := by
        rw [mul_pow]
        field_simp [hRC_pos.ne']
      rw [hmul_eq]
      exact mul_le_mul_of_nonneg_left hcoup (by positivity)
    have hsum_le :
        ∑ m ∈ Finset.range (n + 1),
          ∑ f ∈ goodLe.filter (fun f => ∑ i : I, (f i).val = m), (∏ i : I, poisWt lam (f i)) ≤
        (∑ m ∈ Finset.range (n + 1),
          Real.exp (-(R * C : ℝ) * lam) * ((R * C : ℝ) * lam) ^ m / (m.factorial : ℝ)) *
            probUniversal k n := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum hm_bound
    have hpois_sum_le :
        ∑ m ∈ Finset.range (n + 1),
          Real.exp (-(R * C : ℝ) * lam) * ((R * C : ℝ) * lam) ^ m / (m.factorial : ℝ) ≤ 1 := by
      have hfac :
          ∑ m ∈ Finset.range (n + 1),
            Real.exp (-(R * C : ℝ) * lam) * ((R * C : ℝ) * lam) ^ m / (m.factorial : ℝ) =
          Real.exp (-(R * C : ℝ) * lam) *
            ∑ m ∈ Finset.range (n + 1), ((R * C : ℝ) * lam) ^ m / (m.factorial : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hfac]
      have hle := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (R * C : ℝ) * lam) (n + 1)
      calc
        Real.exp (-(R * C : ℝ) * lam) *
            ∑ m ∈ Finset.range (n + 1), ((R * C : ℝ) * lam) ^ m / (m.factorial : ℝ)
            ≤ Real.exp (-(R * C : ℝ) * lam) * Real.exp ((R * C : ℝ) * lam) :=
              mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
        _ = 1 := by
              rw [← Real.exp_add, show -(R * C : ℝ) * lam + (R * C : ℝ) * lam = 0 by ring,
                Real.exp_zero]
    have hprob_nn : 0 ≤ probUniversal k n := by
      rw [probUniversal_eq_card_div]
      positivity
    calc
      ∑ m ∈ Finset.range (n + 1),
          ∑ f ∈ goodLe.filter (fun f => ∑ i : I, (f i).val = m), (∏ i : I, poisWt lam (f i))
          ≤ (∑ m ∈ Finset.range (n + 1),
              Real.exp (-(R * C : ℝ) * lam) * ((R * C : ℝ) * lam) ^ m / (m.factorial : ℝ)) *
                probUniversal k n := hsum_le
      _ ≤ 1 * probUniversal k n := mul_le_mul_of_nonneg_right hpois_sum_le hprob_nn
      _ = probUniversal k n := one_mul _
  linarith

/-- Finite Chernoff upper bound on the Poisson sum tail `∑ f > n`. -/
private lemma tail_chernoff_bound {I : Type*} [Fintype I] [DecidableEq I]
    (n : ℕ) {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) :
    ∑ f ∈ Finset.univ.filter (fun f : I → Fin (n + 1) => n < ∑ i : I, (f i).val),
        (∏ i : I, poisWt lam (f i)) ≤
      Real.exp ((Fintype.card I : ℝ) * lam * (Real.exp θ - 1) - θ * (n : ℝ)) := by
  have h1 :
      ∑ f ∈ Finset.univ.filter (fun f : I → Fin (n + 1) => n < ∑ i : I, (f i).val),
          (∏ i : I, poisWt lam (f i)) ≤
      Real.exp (-θ * (n : ℝ)) *
        ∑ f : I → Fin (n + 1),
          ∏ i : I, (poisWt lam (f i) * Real.exp (θ * ((f i).val : ℝ))) := by
    rw [Finset.mul_sum]
    have hsub :
        ∑ f ∈ Finset.univ.filter (fun f : I → Fin (n + 1) => n < ∑ i : I, (f i).val),
            (∏ i : I, poisWt lam (f i)) ≤
        ∑ f ∈ Finset.univ.filter (fun f : I → Fin (n + 1) => n < ∑ i : I, (f i).val),
            Real.exp (-θ * (n : ℝ)) *
              ∏ i : I, (poisWt lam (f i) * Real.exp (θ * ((f i).val : ℝ))) := by
      refine Finset.sum_le_sum fun f hf => ?_
      have hgt : n < ∑ i : I, (f i).val := (Finset.mem_filter.mp hf).2
      have hgtR : (n : ℝ) ≤ ∑ i : I, ((f i).val : ℝ) := by
        exact_mod_cast le_of_lt hgt
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
      have hexp : 1 ≤ Real.exp (-θ * (n : ℝ)) * Real.exp (θ * ∑ i : I, ((f i).val : ℝ)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      calc
        ∏ i : I, poisWt lam (f i) = 1 * ∏ i : I, poisWt lam (f i) := (one_mul _).symm
        _ ≤ (Real.exp (-θ * (n : ℝ)) * Real.exp (θ * ∑ i : I, ((f i).val : ℝ))) *
              ∏ i : I, poisWt lam (f i) :=
            mul_le_mul_of_nonneg_right hexp (Finset.prod_nonneg fun i _ => poisWt_nonneg hlam.le _)
        _ = _ := by ring
    exact hsub.trans (Finset.sum_le_univ_sum_of_nonneg fun f =>
      mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ =>
        mul_nonneg (poisWt_nonneg hlam.le _) (Real.exp_pos _).le))
  have hmgf :
      ∑ f : I → Fin (n + 1),
          ∏ i : I, (poisWt lam (f i) * Real.exp (θ * ((f i).val : ℝ))) ≤
        Real.exp ((Fintype.card I : ℝ) * lam * (Real.exp θ - 1)) := by
    rw [← Fintype.prod_sum (fun (_ : I) (t : Fin (n + 1)) =>
      poisWt lam t * Real.exp (θ * (t.val : ℝ)))]
    have hone : ∀ _i : I,
        ∑ t : Fin (n + 1), poisWt lam t * Real.exp (θ * (t.val : ℝ)) ≤
          Real.exp (lam * (Real.exp θ - 1)) := by
      intro _
      have hrw :
          ∑ t : Fin (n + 1), poisWt lam t * Real.exp (θ * (t.val : ℝ)) =
          Real.exp (-lam) *
            ∑ t ∈ Finset.range (n + 1), (lam * Real.exp θ) ^ t / (t.factorial : ℝ) := by
        unfold poisWt
        rw [Fin.sum_univ_eq_sum_range
          (fun t => Real.exp (-lam) * lam ^ t / (t.factorial : ℝ) * Real.exp (θ * (t : ℝ))),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [mul_pow, ← Real.exp_nat_mul, mul_comm (t : ℝ) θ]
        ring
      rw [hrw]
      have hle := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ lam * Real.exp θ) (n + 1)
      calc
        Real.exp (-lam) * ∑ t ∈ Finset.range (n + 1), (lam * Real.exp θ) ^ t / (t.factorial : ℝ)
            ≤ Real.exp (-lam) * Real.exp (lam * Real.exp θ) :=
              mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
        _ = Real.exp (lam * (Real.exp θ - 1)) := by rw [← Real.exp_add]; congr 1; ring
    calc
      ∏ i : I, ∑ t : Fin (n + 1), poisWt lam t * Real.exp (θ * (t.val : ℝ))
          ≤ ∏ _i : I, Real.exp (lam * (Real.exp θ - 1)) :=
            Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun t _ =>
              mul_nonneg (poisWt_nonneg hlam.le _) (Real.exp_pos _).le)
              (fun i _ => hone i)
      _ = Real.exp ((Fintype.card I : ℝ) * lam * (Real.exp θ - 1)) := by
            rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
            congr 1; ring
  calc
    ∑ f ∈ Finset.univ.filter (fun f : I → Fin (n + 1) => n < ∑ i : I, (f i).val),
        (∏ i : I, poisWt lam (f i))
        ≤ Real.exp (-θ * (n : ℝ)) * Real.exp ((Fintype.card I : ℝ) * lam * (Real.exp θ - 1)) :=
          h1.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)
    _ = Real.exp ((Fintype.card I : ℝ) * lam * (Real.exp θ - 1) - θ * (n : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring

/-- Truncation error bound `1 - poisZ lam n ≤ 2 / n²` for `0 < lam ≤ 1` and `1 ≤ n`. -/
private lemma one_sub_poisZ_le {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    1 - poisZ lam n ≤ 2 / ((n : ℝ) ^ 2) := by
  have hb := Real.exp_bound (x := lam) (n := n + 1) (by rw [abs_of_pos hlam0]; exact hlam1)
    (Nat.succ_pos n)
  have hdiff :
      Real.exp lam - ∑ m ∈ Finset.range (n + 1), lam ^ m / (m.factorial : ℝ) ≤
        |lam| ^ (n + 1) * (((n + 1 : ℕ).succ : ℝ) / (((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ))) :=
    (le_abs_self _).trans hb
  have hpow : |lam| ^ (n + 1) ≤ 1 := by
    rw [abs_of_pos hlam0]
    exact pow_le_one₀ hlam0.le hlam1
  have hfrac : (((n + 1 : ℕ).succ : ℝ) / (((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ))) ≤
      2 / ((n : ℝ) ^ 2) := by
    have hfact_ge : (n : ℝ) ^ 2 ≤ ((n + 1).factorial : ℝ) := by
      have hnat : n * n ≤ (n + 1).factorial := by
        cases n with
        | zero => omega
        | succ m =>
          rw [Nat.factorial_succ, Nat.factorial_succ]
          have hpos : 1 ≤ m.factorial := Nat.factorial_pos m
          nlinarith
      simpa [sq] using (Nat.cast_le (α := ℝ)).mpr hnat
    have h1 : (((n + 1 : ℕ).succ : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
    have hrew :
        (((n + 1 : ℕ).succ : ℝ) / (((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ))) =
        (((n + 1 : ℕ).succ : ℝ) / ((n + 1 : ℕ) : ℝ)) / ((n + 1).factorial : ℝ) := by ring
    rw [hrew]
    calc
      (((n + 1 : ℕ).succ : ℝ) / ((n + 1 : ℕ) : ℝ)) / ((n + 1).factorial : ℝ)
          ≤ 2 / ((n + 1).factorial : ℝ) :=
            div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ 2 / ((n : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hfact_ge
  have hZ_eq :
      1 - poisZ lam n =
        Real.exp (-lam) *
          (Real.exp lam - ∑ m ∈ Finset.range (n + 1), lam ^ m / (m.factorial : ℝ)) := by
    unfold poisZ poisWt
    rw [Fin.sum_univ_eq_sum_range (fun t => Real.exp (-lam) * lam ^ t / (t.factorial : ℝ)),
      mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hZ_eq]
  have hexp_le : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hdiff_nn : 0 ≤ Real.exp lam - ∑ m ∈ Finset.range (n + 1), lam ^ m / (m.factorial : ℝ) :=
    sub_nonneg.mpr (Real.sum_le_exp_of_nonneg hlam0.le (n + 1))
  calc
    Real.exp (-lam) * (Real.exp lam - ∑ m ∈ Finset.range (n + 1), lam ^ m / (m.factorial : ℝ))
        ≤ 1 * (Real.exp lam - ∑ m ∈ Finset.range (n + 1), lam ^ m / (m.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hexp_le hdiff_nn
    _ = Real.exp lam - ∑ m ∈ Finset.range (n + 1), lam ^ m / (m.factorial : ℝ) := one_mul _
    _ ≤ |lam| ^ (n + 1) * (((n + 1 : ℕ).succ : ℝ) / (((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ))) := hdiff
    _ ≤ 1 * (2 / ((n : ℝ) ^ 2)) :=
          mul_le_mul hpow hfrac (by positivity) zero_le_one
    _ = 2 / ((n : ℝ) ^ 2) := one_mul _

end Poissonization

/-! ## Section 3: Weighted Bernoulli Greedy Scan and Disjoint-Coordinate Independence -/

section WeightedBernoulli

/-- Number of `true` entries of `v : Fin W → Bool` among the first `c` indices (`c ≤ W`). -/
private def countPrefix {W : ℕ} (v : Fin W → Bool) : (c : ℕ) → c ≤ W → ℕ
  | 0, _ => 0
  | c + 1, hc =>
      countPrefix v c (Nat.le_of_succ_le hc) + if v ⟨c, hc⟩ = true then 1 else 0

private lemma countPrefix_le {W : ℕ} (v : Fin W → Bool) :
    ∀ (c : ℕ) (hc : c ≤ W), countPrefix v c hc ≤ c
  | 0, _ => le_rfl
  | c + 1, hc => by
      have ih := countPrefix_le v c (Nat.le_of_succ_le hc)
      dsimp only [countPrefix]
      split_ifs <;> omega

private lemma exp_neg_mul_countPrefix {W : ℕ} (v : Fin W → Bool) (α : ℝ) :
    ∀ (c : ℕ) (hc : c ≤ W),
      Real.exp (-α * (countPrefix v c hc : ℝ)) =
        ∏ j : Fin W, (if j.val < c ∧ v j = true then Real.exp (-α) else 1)
  | 0, _ => by simp [countPrefix]
  | c + 1, hc => by
      have ih := exp_neg_mul_countPrefix v α c (Nat.le_of_succ_le hc)
      have hsplit :
          (∏ j : Fin W, (if j.val < c + 1 ∧ v j = true then Real.exp (-α) else 1)) =
          (∏ j : Fin W, (if j.val < c ∧ v j = true then Real.exp (-α) else 1)) *
            (if v ⟨c, hc⟩ = true then Real.exp (-α) else 1) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨c, hc⟩ : Fin W)),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨c, hc⟩ : Fin W))]
        have hc1 : (⟨c, hc⟩ : Fin W).val < c + 1 := Nat.lt_succ_self c
        have hc0 : ¬ (⟨c, hc⟩ : Fin W).val < c := lt_irrefl c
        simp only [hc1, hc0, true_and, false_and, ↓reduceIte, one_mul]
        rw [mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j.val ≠ c := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        have hiff : j.val < c + 1 ↔ j.val < c := by omega
        simp only [hiff]
      rw [hsplit, ← ih]
      dsimp only [countPrefix]
      cases hv : v ⟨c, hc⟩
      · simp
      · simp only [↓reduceIte, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]

/-- Greedy progress scanning columns `0, ..., c - 1` of an `R × W` Boolean strip
for the target row sequence `row : Fin L → Fin R`. -/
private def greedyProg {R W L : ℕ} (X : Fin R → Fin W → Bool) (row : Fin L → Fin R) :
    (c : ℕ) → c ≤ W → ℕ
  | 0, _ => 0
  | c + 1, hc =>
      let p := greedyProg X row c (Nat.le_of_succ_le hc)
      if hp : p < L then
        if X (row ⟨p, hp⟩) ⟨c, hc⟩ = true then p + 1 else p
      else p

private lemma greedyProg_le {R W L : ℕ} (X : Fin R → Fin W → Bool) (row : Fin L → Fin R) :
    ∀ (c : ℕ) (hc : c ≤ W), greedyProg X row c hc ≤ L
  | 0, _ => Nat.zero_le L
  | c + 1, hc => by
      have ih := greedyProg_le X row c (Nat.le_of_succ_le hc)
      dsimp only [greedyProg]
      split_ifs <;> omega

private lemma greedyProg_step_succ {R W L : ℕ} (X : Fin R → Fin W → Bool) (row : Fin L → Fin R)
    (c : ℕ) (hc : c + 1 ≤ W) :
    greedyProg X row (c + 1) hc ≤ greedyProg X row c (Nat.le_of_succ_le hc) + 1 := by
  dsimp only [greedyProg]
  split_ifs <;> omega

private lemma greedyProg_mono {R W L : ℕ} (X : Fin R → Fin W → Bool) (row : Fin L → Fin R) :
    ∀ {c₁ c₂ : ℕ} (hc₁ : c₁ ≤ W) (hc₂ : c₂ ≤ W), c₁ ≤ c₂ →
      greedyProg X row c₁ hc₁ ≤ greedyProg X row c₂ hc₂ := by
  intro c₁ c₂ hc₁ hc₂ hle
  induction hle with
  | refl => exact le_rfl
  | @step m hcm ih =>
      refine (ih (Nat.le_of_succ_le hc₂)).trans ?_
      dsimp only [greedyProg]
      split_ifs <;> omega

/-- If `greedyProg X row W le_rfl = L`, there exists a strictly increasing `col : Fin L → Fin W`
witnessing `X (row i) (col i) = true` for every `i : Fin L`. -/
private lemma greedyProg_exists_cols {R W L : ℕ} (X : Fin R → Fin W → Bool) (row : Fin L → Fin R)
    (hdone : greedyProg X row W le_rfl = L) :
    ∃ col : Fin L → Fin W, StrictMono col ∧ ∀ i : Fin L, X (row i) (col i) = true := by
  have hex : ∀ i : Fin L, ∃ c : Fin W,
      greedyProg X row c.val (le_of_lt c.isLt) = i.val ∧
      greedyProg X row (c.val + 1) c.isLt = i.val + 1 := by
    intro i
    let S : Finset (Fin (W + 1)) := Finset.univ.filter (fun t : Fin (W + 1) =>
      i.val + 1 ≤ greedyProg X row t.val (Nat.lt_succ_iff.mp t.isLt))
    have hS : S.Nonempty := by
      refine ⟨⟨W, Nat.lt_succ_self W⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [hdone]; exact i.isLt
    let m0 := S.min' hS
    have hm0_ge : i.val + 1 ≤ greedyProg X row m0.val (Nat.lt_succ_iff.mp m0.isLt) :=
      (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hm0_pos : 0 < m0.val := by
      by_contra h0
      have hm_zero : m0 = ⟨0, Nat.zero_lt_succ W⟩ := Fin.ext (by change m0.val = 0; omega)
      rw [hm_zero] at hm0_ge
      simp [greedyProg] at hm0_ge
    let c : Fin W := ⟨m0.val - 1, by have := m0.isLt; omega⟩
    have hc_val : c.val = m0.val - 1 := rfl
    have hc_prev : greedyProg X row c.val (le_of_lt c.isLt) < i.val + 1 := by
      by_contra hge
      push Not at hge
      have hc_in : (⟨c.val, by omega⟩ : Fin (W + 1)) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
      have hle := Finset.min'_le S ⟨c.val, by omega⟩ hc_in
      change m0.val ≤ c.val at hle
      omega
    have hstep := greedyProg_step_succ X row c.val c.isLt
    have hmeq : greedyProg X row (c.val + 1) c.isLt =
        greedyProg X row m0.val (Nat.lt_succ_iff.mp m0.isLt) := by
      congr 1; omega
    refine ⟨c, ?_, ?_⟩ <;> omega
  choose col hcol using hex
  refine ⟨col, ?_, ?_⟩
  · intro i₁ i₂ hlt
    by_contra hge
    push Not at hge
    have hmono := greedyProg_mono X row (le_of_lt (col i₂).isLt) (le_of_lt (col i₁).isLt) hge
    rw [(hcol i₂).1, (hcol i₁).1] at hmono
    exact not_le_of_gt hlt hmono
  · intro i
    have h1 := (hcol i).1
    have h2 := (hcol i).2
    rw [greedyProg] at h2
    have hlt : greedyProg X row (col i).val (le_of_lt (col i).isLt) < L := by rw [h1]; exact i.isLt
    rw [dif_pos hlt] at h2
    have hi_eq : (⟨greedyProg X row (col i).val (le_of_lt (col i).isLt), hlt⟩ : Fin L) = i :=
      Fin.ext h1
    have hc_eq : (⟨(col i).val, (col i).isLt⟩ : Fin W) = col i := Fin.eta _ _
    rw [hi_eq, hc_eq] at h2
    by_contra hfalse
    rw [if_neg hfalse] at h2
    omega

/-- Column-by-column row-swap bijection preserving `bernWeight p` and reducing `greedyProg`
to `countPrefix` on a single fixed row `r0`. -/
private lemma probBern_greedyProg_lt_eq_countPrefix {R W L : ℕ} (hR : 0 < R)
    (row : Fin L → Fin R) (p : ℝ) :
    ∑ x : Fin R × Fin W → Bool,
      (if greedyProg (fun r c => x (r, c)) row W le_rfl < L then bernWeight p x else 0) =
    ∑ v : Fin W → Bool,
      (if countPrefix v W le_rfl < L then bernWeight p v else 0) := by
  let r0 : Fin R := ⟨0, hR⟩
  let probeX : (Fin R × Fin W → Bool) → Fin W → Fin R := fun x c =>
    let q := greedyProg (fun r j => x (r, j)) row c.val (le_of_lt c.isLt)
    if hq : q < L then row ⟨q, hq⟩ else r0
  let probeY : (Fin R × Fin W → Bool) → Fin W → Fin R := fun y c =>
    let q := countPrefix (fun j => y (r0, j)) c.val (le_of_lt c.isLt)
    if hq : q < L then row ⟨q, hq⟩ else r0
  let Φ : (Fin R × Fin W → Bool) → (Fin R × Fin W → Bool) := fun x rc =>
    x (Equiv.swap r0 (probeX x rc.2) rc.1, rc.2)
  let Ψ : (Fin R × Fin W → Bool) → (Fin R × Fin W → Bool) := fun y rc =>
    y (Equiv.swap r0 (probeY y rc.2) rc.1, rc.2)
  have hA : ∀ (x : Fin R × Fin W → Bool) (c : ℕ) (hc : c ≤ W),
      min L (countPrefix (fun j => Φ x (r0, j)) c hc) =
        greedyProg (fun r j => x (r, j)) row c hc := by
    intro x c
    induction c with
    | zero => intro _; simp [countPrefix, greedyProg]
    | succ c ih =>
      intro hc
      have hih := ih (Nat.le_of_succ_le hc)
      simp only [countPrefix, greedyProg]
      by_cases hp : greedyProg (fun r j => x (r, j)) row c (Nat.le_of_succ_le hc) < L
      · have hcp : countPrefix (fun j => Φ x (r0, j)) c (Nat.le_of_succ_le hc) =
            greedyProg (fun r j => x (r, j)) row c (Nat.le_of_succ_le hc) := by omega
        have hbit : Φ x (r0, ⟨c, hc⟩) =
            x (row ⟨greedyProg (fun r j => x (r, j)) row c (Nat.le_of_succ_le hc), hp⟩, ⟨c, hc⟩) := by
          simp only [Φ, probeX, hp, dite_true, Equiv.swap_apply_left]
        rw [hcp]
        simp only [hbit, hp, dite_true]
        by_cases hx : x (row ⟨greedyProg (fun r j => x (r, j)) row c (Nat.le_of_succ_le hc), hp⟩, ⟨c, hc⟩) = true <;>
          simp [hx] <;> omega
      · have hleL := greedyProg_le (fun r j => x (r, j)) row c (Nat.le_of_succ_le hc)
        simp only [hp, dite_false]
        omega
  have hB : ∀ (y : Fin R × Fin W → Bool) (c : ℕ) (hc : c ≤ W),
      greedyProg (fun r j => Ψ y (r, j)) row c hc =
        min L (countPrefix (fun j => y (r0, j)) c hc) := by
    intro y c
    induction c with
    | zero => intro _; simp [countPrefix, greedyProg]
    | succ c ih =>
      intro hc
      have hih := ih (Nat.le_of_succ_le hc)
      simp only [countPrefix, greedyProg, hih]
      by_cases hcp : countPrefix (fun j => y (r0, j)) c (Nat.le_of_succ_le hc) < L
      · have hmin : min L (countPrefix (fun j => y (r0, j)) c (Nat.le_of_succ_le hc)) =
            countPrefix (fun j => y (r0, j)) c (Nat.le_of_succ_le hc) := min_eq_right (le_of_lt hcp)
        simp only [hmin, hcp, dite_true]
        have hbit : Ψ y (row ⟨countPrefix (fun j => y (r0, j)) c (Nat.le_of_succ_le hc), hcp⟩, ⟨c, hc⟩) =
            y (r0, ⟨c, hc⟩) := by
          simp only [Ψ, probeY, hcp, dite_true, Equiv.swap_apply_right]
        simp only [hbit]
        by_cases hy : y (r0, ⟨c, hc⟩) = true <;> simp [hy] <;> omega
      · have hmin : min L (countPrefix (fun j => y (r0, j)) c (Nat.le_of_succ_le hc)) = L :=
          min_eq_left (by omega)
        simp only [hmin, lt_irrefl, dite_false]
        omega
  have hΨΦ : ∀ x, Ψ (Φ x) = x := by
    intro x
    funext ⟨a, c⟩
    have hprobe : probeY (Φ x) c = probeX x c := by
      have hAc := hA x c.val (le_of_lt c.isLt)
      simp only [probeY, probeX]
      by_cases hp : greedyProg (fun r j => x (r, j)) row c.val (le_of_lt c.isLt) < L
      · have hcp : countPrefix (fun j => Φ x (r0, j)) c.val (le_of_lt c.isLt) =
            greedyProg (fun r j => x (r, j)) row c.val (le_of_lt c.isLt) := by omega
        simp [hcp, hp]
      · have hcp : ¬ countPrefix (fun j => Φ x (r0, j)) c.val (le_of_lt c.isLt) < L := by
          have := greedyProg_le (fun r j => x (r, j)) row c.val (le_of_lt c.isLt)
          omega
        simp [hcp, hp]
    simp only [Ψ, Φ, hprobe, Equiv.swap_apply_self]
  have hΦΨ : ∀ y, Φ (Ψ y) = y := by
    intro y
    funext ⟨a, c⟩
    have hprobe : probeX (Ψ y) c = probeY y c := by
      have hBc := hB y c.val (le_of_lt c.isLt)
      simp only [probeX, probeY]
      by_cases hcp : countPrefix (fun j => y (r0, j)) c.val (le_of_lt c.isLt) < L
      · have hp : greedyProg (fun r j => Ψ y (r, j)) row c.val (le_of_lt c.isLt) =
            countPrefix (fun j => y (r0, j)) c.val (le_of_lt c.isLt) := by omega
        simp [hp, hcp]
      · have hp : ¬ greedyProg (fun r j => Ψ y (r, j)) row c.val (le_of_lt c.isLt) < L := by omega
        simp [hp, hcp]
    simp only [Φ, Ψ, hprobe, Equiv.swap_apply_self]
  have hwtΦ : ∀ x, bernWeight p (Φ x) = bernWeight p x := by
    intro x
    unfold bernWeight
    rw [Fintype.prod_prod_type_right, Fintype.prod_prod_type_right]
    refine Finset.prod_congr rfl fun c _ => ?_
    exact Equiv.prod_comp (Equiv.swap r0 (probeX x c)) (fun r => if x (r, c) then p else 1 - p)
  have hbij_sum :
      ∑ x : Fin R × Fin W → Bool,
        (if greedyProg (fun r c => x (r, c)) row W le_rfl < L then bernWeight p x else 0) =
      ∑ y : Fin R × Fin W → Bool,
        (if countPrefix (fun j => y (r0, j)) W le_rfl < L then bernWeight p y else 0) := by
    refine Finset.sum_bij (fun x _ => Φ x) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro x₁ _ x₂ _ h
      have := congrArg Ψ h
      rwa [hΨΦ, hΨΦ] at this
    · intro y _
      exact ⟨Ψ y, Finset.mem_univ _, hΦΨ y⟩
    · intro x _
      have hiff : greedyProg (fun r c => x (r, c)) row W le_rfl < L ↔
          countPrefix (fun j => Φ x (r0, j)) W le_rfl < L := by
        have := hA x W le_rfl
        omega
      rw [hwtΦ x]
      by_cases hx : greedyProg (fun r c => x (r, c)) row W le_rfl < L
      · rw [if_pos hx, if_pos (hiff.mp hx)]
      · rw [if_neg hx, if_neg (mt hiff.mpr hx)]
  rw [hbij_sum]
  let splitRow : (Fin R × Fin W → Bool) ≃
      (Fin W → Bool) × ({r : Fin R // r ≠ r0} × Fin W → Bool) :=
    { toFun := fun y => (fun j => y (r0, j), fun p => y (p.1.1, p.2))
      invFun := fun q rc => if h : rc.1 = r0 then q.1 rc.2 else q.2 (⟨rc.1, h⟩, rc.2)
      left_inv := fun y => by
        funext ⟨r, c⟩
        by_cases h : r = r0
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨v, rest⟩ => by
        ext i
        · simp
        · simp [i.1.2] }
  have hwt_split : ∀ (v : Fin W → Bool) (rest : {r : Fin R // r ≠ r0} × Fin W → Bool),
      bernWeight p (splitRow.symm (v, rest)) = bernWeight p v * bernWeight p rest := by
    intro v rest
    rw [show bernWeight p (splitRow.symm (v, rest)) = ∏ r : Fin R, ∏ c : Fin W,
        (if splitRow.symm (v, rest) (r, c) = true then p else 1 - p) by
      unfold bernWeight; exact Fintype.prod_prod_type _]
    rw [show bernWeight p rest = ∏ r : {r : Fin R // r ≠ r0}, ∏ c : Fin W,
        (if rest (r, c) = true then p else 1 - p) by
      unfold bernWeight; exact Fintype.prod_prod_type _]
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin R))
      (fun r => ∏ c : Fin W, if splitRow.symm (v, rest) (r, c) = true then p else 1 - p)
      (Finset.mem_univ r0)]
    have h1 : (∏ c : Fin W, if splitRow.symm (v, rest) (r0, c) = true then p else 1 - p) =
        bernWeight p v := by
      unfold bernWeight
      refine Finset.prod_congr rfl fun c _ => ?_
      simp [splitRow]
    have h2 : (∏ r ∈ Finset.univ.erase r0,
        ∏ c : Fin W, if splitRow.symm (v, rest) (r, c) = true then p else 1 - p) =
        ∏ r : {r : Fin R // r ≠ r0}, ∏ c : Fin W, if rest (r, c) = true then p else 1 - p := by
      refine Finset.prod_bij (fun r hr => (⟨r, (Finset.mem_erase.mp hr).1⟩ : {r : Fin R // r ≠ r0}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun r _ => ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩)
        (fun r hr => ?_)
      refine Finset.prod_congr rfl fun c _ => ?_
      have hne : r ≠ r0 := (Finset.mem_erase.mp hr).1
      simp [splitRow, hne]
    rw [h1, h2]
  calc
    ∑ y : Fin R × Fin W → Bool,
        (if countPrefix (fun j => y (r0, j)) W le_rfl < L then bernWeight p y else 0)
        = ∑ q : (Fin W → Bool) × ({r : Fin R // r ≠ r0} × Fin W → Bool),
            (if countPrefix q.1 W le_rfl < L then bernWeight p (splitRow.symm q) else 0) := by
          refine Fintype.sum_equiv splitRow _ _ fun y => ?_
          have hsym : splitRow.symm (splitRow y) = y := splitRow.symm_apply_apply y
          rw [hsym]
          rfl
    _ = ∑ v : Fin W → Bool, ∑ rest : {r : Fin R // r ≠ r0} × Fin W → Bool,
          (if countPrefix v W le_rfl < L then bernWeight p v * bernWeight p rest else 0) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun rest _ => ?_
          rw [hwt_split v rest]
    _ = ∑ v : Fin W → Bool,
          (if countPrefix v W le_rfl < L then bernWeight p v else 0) *
            (∑ rest : {r : Fin R // r ≠ r0} × Fin W → Bool, bernWeight p rest) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : countPrefix v W le_rfl < L
          · simp [hv, Finset.mul_sum]
          · simp [hv]
    _ = ∑ v : Fin W → Bool, (if countPrefix v W le_rfl < L then bernWeight p v else 0) := by
          simp [sum_bernWeight]

/-- Exponential Chernoff bound for single-strip greedy failure under `Bernoulli(p)`. -/
private lemma probBern_greedyProg_lt_le {R W L b : ℕ} (hR : 0 < R) (hLb : L ≤ b)
    (row : Fin L → Fin R) {p α : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hα : 0 < α) :
    ∑ x : Fin R × Fin W → Bool,
      (if greedyProg (fun r c => x (r, c)) row W le_rfl < L then bernWeight p x else 0) ≤
    Real.exp (α * (b : ℝ) - (W : ℝ) * p * (1 - Real.exp (-α))) := by
  rw [probBern_greedyProg_lt_eq_countPrefix hR row p]
  have hstep1 :
      Real.exp (-α * (b : ℝ)) *
        (∑ v : Fin W → Bool, if countPrefix v W le_rfl < L then bernWeight p v else 0) ≤
      ∑ v : Fin W → Bool, bernWeight p v * Real.exp (-α * (countPrefix v W le_rfl : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hv : countPrefix v W le_rfl < L
    · rw [if_pos hv, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (bernWeight_nonneg hp0 hp1 v)
      have hle : (countPrefix v W le_rfl : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_trans (le_of_lt hv) hLb
      exact Real.exp_le_exp.mpr (by nlinarith)
    · rw [if_neg hv, mul_zero]
      exact mul_nonneg (bernWeight_nonneg hp0 hp1 v) (Real.exp_pos _).le
  have hmgf :
      ∑ v : Fin W → Bool, bernWeight p v * Real.exp (-α * (countPrefix v W le_rfl : ℝ)) =
        (1 - p * (1 - Real.exp (-α))) ^ W := by
    have hterm : ∀ v : Fin W → Bool,
        bernWeight p v * Real.exp (-α * (countPrefix v W le_rfl : ℝ)) =
        ∏ j : Fin W, (if v j then p * Real.exp (-α) else 1 - p) := by
      intro v
      unfold bernWeight
      rw [exp_neg_mul_countPrefix v α W le_rfl, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hj : j.val < W := j.isLt
      cases hvj : v j <;> simp [hj]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_ : Fin W) (b0 : Bool) => if b0 then p * Real.exp (-α) else 1 - p)]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    congr 1
    ring
  have hbase_nn : 0 ≤ 1 - p * (1 - Real.exp (-α)) := by
    have hexp_pos : 0 < Real.exp (-α) := Real.exp_pos _
    have hexp_le : Real.exp (-α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  have hbase_le : 1 - p * (1 - Real.exp (-α)) ≤ Real.exp (-p * (1 - Real.exp (-α))) := by
    have := Real.add_one_le_exp (-p * (1 - Real.exp (-α)))
    linarith
  have hpow_le : (1 - p * (1 - Real.exp (-α))) ^ W ≤
      Real.exp (-(W : ℝ) * p * (1 - Real.exp (-α))) := by
    calc
      (1 - p * (1 - Real.exp (-α))) ^ W
          ≤ (Real.exp (-p * (1 - Real.exp (-α)))) ^ W := pow_le_pow_left₀ hbase_nn hbase_le W
      _ = Real.exp (-(W : ℝ) * p * (1 - Real.exp (-α))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
  have hcomb :
      Real.exp (-α * (b : ℝ)) *
        (∑ v : Fin W → Bool, if countPrefix v W le_rfl < L then bernWeight p v else 0) ≤
      Real.exp (-(W : ℝ) * p * (1 - Real.exp (-α))) :=
    hstep1.trans (hmgf ▸ hpow_le)
  calc
    ∑ v : Fin W → Bool, (if countPrefix v W le_rfl < L then bernWeight p v else 0)
        = Real.exp (α * (b : ℝ)) * (Real.exp (-α * (b : ℝ)) *
            ∑ v : Fin W → Bool, if countPrefix v W le_rfl < L then bernWeight p v else 0) := by
          rw [← mul_assoc, ← Real.exp_add, show α * (b : ℝ) + -α * (b : ℝ) = 0 by ring,
            Real.exp_zero, one_mul]
    _ ≤ Real.exp (α * (b : ℝ)) * Real.exp (-(W : ℝ) * p * (1 - Real.exp (-α))) :=
          mul_le_mul_of_nonneg_left hcomb (Real.exp_pos _).le
    _ = Real.exp (α * (b : ℝ) - (W : ℝ) * p * (1 - Real.exp (-α))) := by
          rw [← Real.exp_add]; congr 1; ring

/-- Weighted union bound under `bernWeight p`. -/
private lemma probBern_union_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A : Finset α) (P : (ι → Bool) → Prop) [DecidablePred P]
    (E : α → (ι → Bool) → Prop) [∀ a, DecidablePred (E a)]
    (hcov : ∀ x, P x → ∃ a ∈ A, E a x) :
    ∑ x : ι → Bool, (if P x then bernWeight p x else 0) ≤
      ∑ a ∈ A, ∑ x : ι → Bool, (if E a x then bernWeight p x else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hPx : P x
  · rw [if_pos hPx]
    rcases hcov x hPx with ⟨a₀, ha₀, hEa₀⟩
    calc
      bernWeight p x = if E a₀ x then bernWeight p x else 0 := (if_pos hEa₀).symm
      _ ≤ ∑ a ∈ A, (if E a x then bernWeight p x else 0) :=
            Finset.single_le_sum (f := fun a => if E a x then bernWeight p x else 0)
              (fun a _ => by
                by_cases hE : E a x
                · rw [if_pos hE]; exact bernWeight_nonneg hp0 hp1 x
                · rw [if_neg hE]) ha₀
  · rw [if_neg hPx]
    exact Finset.sum_nonneg fun a _ => by
      split_ifs
      · exact bernWeight_nonneg hp0 hp1 x
      · exact le_rfl

/-- Weighted independence of two events depending on disjoint coordinate sets. -/
private lemma probBern_and_of_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (S₁ S₂ : Finset ι) (hdisj : Disjoint S₁ S₂)
    (E₁ E₂ : (ι → Bool) → Prop) [DecidablePred E₁] [DecidablePred E₂]
    (hdep₁ : ∀ x y : ι → Bool, (∀ i ∈ S₁, x i = y i) → (E₁ x ↔ E₁ y))
    (hdep₂ : ∀ x y : ι → Bool, (∀ i ∈ S₂, x i = y i) → (E₂ x ↔ E₂ y)) :
    (∑ x : ι → Bool, if E₁ x ∧ E₂ x then bernWeight p x else 0) =
      (∑ x : ι → Bool, if E₁ x then bernWeight p x else 0) *
      (∑ x : ι → Bool, if E₂ x then bernWeight p x else 0) := by
  classical
  let split : (ι → Bool) ≃ ({i : ι // i ∈ S₁} → Bool) × ({i : ι // i ∉ S₁} → Bool) :=
    { toFun := fun x => (fun i => x i.1, fun i => x i.1)
      invFun := fun q i => if h : i ∈ S₁ then q.1 ⟨i, h⟩ else q.2 ⟨i, h⟩
      left_inv := fun x => by funext i; by_cases h : i ∈ S₁ <;> simp [h]
      right_inv := fun ⟨y₁, y₂⟩ => by
        ext i
        · simp [i.2]
        · simp [i.2] }
  have hwt : ∀ y₁ y₂, bernWeight p (split.symm (y₁, y₂)) = bernWeight p y₁ * bernWeight p y₂ := by
    intro y₁ y₂
    unfold bernWeight
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : ι => i ∈ S₁)]
    congr 1
    · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
        (fun i hi => ?_)
      have hmem : i ∈ S₁ := (Finset.mem_filter.mp hi).2
      simp [split, hmem]
    · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
        (fun i hi => ?_)
      have hmem : i ∉ S₁ := (Finset.mem_filter.mp hi).2
      simp [split, hmem]
  let E₁' : ({i : ι // i ∈ S₁} → Bool) → Prop := fun y₁ =>
    E₁ (split.symm (y₁, fun _ => false))
  let E₂' : ({i : ι // i ∉ S₁} → Bool) → Prop := fun y₂ =>
    E₂ (split.symm (fun _ => false, y₂))
  have hE₁_eq : ∀ y₁ y₂, E₁ (split.symm (y₁, y₂)) ↔ E₁' y₁ := fun y₁ y₂ =>
    hdep₁ _ _ fun i hi => by simp [split, hi]
  have hE₂_eq : ∀ y₁ y₂, E₂ (split.symm (y₁, y₂)) ↔ E₂' y₂ := fun y₁ y₂ =>
    hdep₂ _ _ fun i hi => by
      have hnot : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi
      simp [split, hnot]
  have hfact : ∀ (P₁ : ({i : ι // i ∈ S₁} → Bool) → Prop) (P₂ : ({i : ι // i ∉ S₁} → Bool) → Prop)
      [DecidablePred P₁] [DecidablePred P₂],
      (∑ x : ι → Bool, if P₁ (split x).1 ∧ P₂ (split x).2 then bernWeight p x else 0) =
      (∑ y₁ : {i : ι // i ∈ S₁} → Bool, if P₁ y₁ then bernWeight p y₁ else 0) *
      (∑ y₂ : {i : ι // i ∉ S₁} → Bool, if P₂ y₂ then bernWeight p y₂ else 0) := by
    intro P₁ P₂ _ _
    calc
      ∑ x : ι → Bool, (if P₁ (split x).1 ∧ P₂ (split x).2 then bernWeight p x else 0)
          = ∑ q : ({i : ι // i ∈ S₁} → Bool) × ({i : ι // i ∉ S₁} → Bool),
              if P₁ q.1 ∧ P₂ q.2 then bernWeight p (split.symm q) else 0 := by
            refine Fintype.sum_equiv split _ _ fun x => ?_
            rw [split.symm_apply_apply]
      _ = ∑ y₁, ∑ y₂, if P₁ y₁ ∧ P₂ y₂ then bernWeight p y₁ * bernWeight p y₂ else 0 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
            rw [hwt y₁ y₂]
      _ = ∑ y₁, (if P₁ y₁ then bernWeight p y₁ else 0) *
            (∑ y₂, if P₂ y₂ then bernWeight p y₂ else 0) := by
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            by_cases h1 : P₁ y₁
            · simp only [h1, true_and, ↓reduceIte, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y₂ _ => ?_
              by_cases h2 : P₂ y₂ <;> simp [h2]
            · simp [h1]
      _ = (∑ y₁, if P₁ y₁ then bernWeight p y₁ else 0) *
            (∑ y₂, if P₂ y₂ then bernWeight p y₂ else 0) := (Finset.sum_mul _ _ _).symm
  have hlhs :
      (∑ x : ι → Bool, if E₁ x ∧ E₂ x then bernWeight p x else 0) =
      (∑ y₁, if E₁' y₁ then bernWeight p y₁ else 0) *
      (∑ y₂, if E₂' y₂ then bernWeight p y₂ else 0) := by
    rw [← hfact E₁' E₂']
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx : split.symm (split x) = x := split.symm_apply_apply x
    have hiff : (E₁ x ∧ E₂ x) ↔ (E₁' (split x).1 ∧ E₂' (split x).2) := by
      conv_lhs => rw [← hx]
      exact and_congr (hE₁_eq _ _) (hE₂_eq _ _)
    by_cases h : E₁ x ∧ E₂ x
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (mt hiff.mpr h)]
  have h1 :
      (∑ x : ι → Bool, if E₁ x then bernWeight p x else 0) =
      (∑ y₁, if E₁' y₁ then bernWeight p y₁ else 0) := by
    have htmp := hfact E₁' (fun _ => True)
    simp only [and_true, ↓reduceIte, sum_bernWeight, mul_one] at htmp
    rw [← htmp]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx : split.symm (split x) = x := split.symm_apply_apply x
    have hiff : E₁ x ↔ E₁' (split x).1 := by
      conv_lhs => rw [← hx]
      exact hE₁_eq _ _
    by_cases h : E₁ x
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (mt hiff.mpr h)]
  have h2 :
      (∑ x : ι → Bool, if E₂ x then bernWeight p x else 0) =
      (∑ y₂, if E₂' y₂ then bernWeight p y₂ else 0) := by
    have htmp := hfact (fun _ => True) E₂'
    simp only [true_and, ↓reduceIte, sum_bernWeight, one_mul] at htmp
    rw [← htmp]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx : split.symm (split x) = x := split.symm_apply_apply x
    have hiff : E₂ x ↔ E₂' (split x).2 := by
      conv_lhs => rw [← hx]
      exact hE₂_eq _ _
    by_cases h : E₂ x
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (mt hiff.mpr h)]
  rw [hlhs, h1, h2]

/-- Weighted independence of `m` events depending on pairwise disjoint coordinate sets. -/
private lemma probBern_forall_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    ∀ (m : ℕ) (S : Fin m → Finset ι)
      (E : Fin m → (ι → Bool) → Prop) [∀ j, DecidablePred (E j)],
      (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → Disjoint (S j₁) (S j₂)) →
      (∀ (j : Fin m) (x y : ι → Bool), (∀ i ∈ S j, x i = y i) → (E j x ↔ E j y)) →
      (∑ x : ι → Bool, if ∀ j : Fin m, E j x then bernWeight p x else 0) =
        ∏ j : Fin m, (∑ x : ι → Bool, if E j x then bernWeight p x else 0) := by
  intro m
  induction m with
  | zero =>
    intro _ _ _ _ _
    simp [sum_bernWeight]
  | succ m ih =>
    intro S E _ hdisj hdep
    let Srest : Finset ι := Finset.univ.biUnion (fun j : Fin m => S j.castSucc)
    have hdisj_last : Disjoint Srest (S (Fin.last m)) := by
      rw [Finset.disjoint_biUnion_left]
      intro j _
      exact hdisj j.castSucc (Fin.last m) (Fin.castSucc_ne_last j)
    have hdep_rest : ∀ x y : ι → Bool, (∀ i ∈ Srest, x i = y i) →
        ((∀ j : Fin m, E j.castSucc x) ↔ (∀ j : Fin m, E j.castSucc y)) := by
      intro x y hxy
      refine forall_congr' fun j => hdep j.castSucc x y fun i hi => ?_
      exact hxy i (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩)
    have hsplit_all :
        (∑ x : ι → Bool, if ∀ j : Fin (m + 1), E j x then bernWeight p x else 0) =
        (∑ x : ι → Bool, if (∀ j : Fin m, E j.castSucc x) ∧ E (Fin.last m) x
          then bernWeight p x else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hiff : (∀ j : Fin (m + 1), E j x) ↔
          ((∀ j : Fin m, E j.castSucc x) ∧ E (Fin.last m) x) := Fin.forall_fin_succ'
      by_cases h : ∀ j : Fin (m + 1), E j x
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (mt hiff.mpr h)]
    rw [hsplit_all, probBern_and_of_disjoint p Srest (S (Fin.last m)) hdisj_last
      (fun x => ∀ j : Fin m, E j.castSucc x) (E (Fin.last m)) hdep_rest (hdep (Fin.last m))]
    rw [ih (fun j => S j.castSucc) (fun j => E j.castSucc)
      (fun j₁ j₂ hne => hdisj _ _ (fun h => hne (Fin.castSucc_injective m h)))
      (fun j => hdep j.castSucc),
      Fin.prod_univ_castSucc]

end WeightedBernoulli

/-! ## Section 4: Generalized Chen-Wang Combinatorics and Weighted Universality Bound -/

section WeightedChenWang

/-- Greedy `d`-coloring of `Fin n` for a symmetric conflict graph with maximum degree `< d`. -/
private lemma greedy_coloring :
    ∀ (n d : ℕ) (adj : Fin n → Fin n → Prop) [DecidableRel adj],
      (∀ u v, adj u v → adj v u) →
      (∀ v : Fin n, (Finset.univ.filter (fun u : Fin n => u ≠ v ∧ adj u v)).card < d) →
      ∃ col : Fin n → Fin d, ∀ u v : Fin n, col u = col v → u ≠ v → ¬ adj u v := by
  intro n
  induction n with
  | zero =>
    intro d _ _ _ _
    exact ⟨Fin.elim0, fun u => u.elim0⟩
  | succ n ih =>
    intro d adj _ hsym hdeg
    let adj' : Fin n → Fin n → Prop := fun u v => adj u.castSucc v.castSucc
    have hsym' : ∀ u v, adj' u v → adj' v u := fun u v h => hsym _ _ h
    have hdeg' : ∀ v : Fin n, (Finset.univ.filter (fun u : Fin n => u ≠ v ∧ adj' u v)).card < d := by
      intro v
      refine lt_of_le_of_lt ?_ (hdeg v.castSucc)
      have hcard :
          (Finset.univ.filter (fun u : Fin n => u ≠ v ∧ adj' u v)).card =
          ((Finset.univ.filter (fun u : Fin n => u ≠ v ∧ adj' u v)).image Fin.castSucc).card := by
        rw [Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
      rw [hcard]
      refine Finset.card_le_card ?_
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨fun heq => hu.1 (Fin.castSucc_injective n heq), hu.2⟩
    rcases ih d adj' hsym' hdeg' with ⟨col', hcol'⟩
    let nbrs : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => adj u.castSucc (Fin.last n))
    have hnbrs_lt : nbrs.card < d := by
      refine lt_of_le_of_lt ?_ (hdeg (Fin.last n))
      have hcard : nbrs.card = (nbrs.image Fin.castSucc).card := by
        rw [Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
      rw [hcard]
      refine Finset.card_le_card ?_
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨Fin.castSucc_ne_last u, hu⟩
    let used : Finset (Fin d) := nbrs.image col'
    have hused_lt : used.card < d := (Finset.card_image_le).trans_lt hnbrs_lt
    have hfree : (Finset.univ \ used).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset (Fin d)) ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := Finset.card_le_card hsub
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
    rcases hfree with ⟨c0, hc0⟩
    have hc0_not : c0 ∉ used := (Finset.mem_sdiff.mp hc0).2
    let col : Fin (n + 1) → Fin d := fun i =>
      if h : i.val < n then col' ⟨i.val, h⟩ else c0
    refine ⟨col, fun u v huv hne hadj => ?_⟩
    by_cases hu : u.val < n
    · by_cases hv : v.val < n
      · have huv' : col' ⟨u.val, hu⟩ = col' ⟨v.val, hv⟩ := by simpa [col, hu, hv] using huv
        have hne' : (⟨u.val, hu⟩ : Fin n) ≠ ⟨v.val, hv⟩ := fun h =>
          hne (Fin.ext (congrArg (fun x : Fin n => x.val) h))
        exact hcol' ⟨u.val, hu⟩ ⟨v.val, hv⟩ huv' hne' hadj
      · have hv_last : v = Fin.last n := Fin.ext (by change v.val = n; have := v.isLt; omega)
        subst hv_last
        have hc0_eq : col' ⟨u.val, hu⟩ = c0 := by simpa [col, hu] using huv
        have hu_mem : (⟨u.val, hu⟩ : Fin n) ∈ nbrs := by
          simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hadj
        exact hc0_not (hc0_eq ▸ Finset.mem_image_of_mem col' hu_mem)
    · by_cases hv : v.val < n
      · have hu_last : u = Fin.last n := Fin.ext (by change u.val = n; have := u.isLt; omega)
        subst hu_last
        have hc0_eq : col' ⟨v.val, hv⟩ = c0 := by simpa [col, hv] using huv.symm
        have hv_mem : (⟨v.val, hv⟩ : Fin n) ∈ nbrs := by
          simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hsym _ _ hadj
        exact hc0_not (hc0_eq ▸ Finset.mem_image_of_mem col' hv_mem)
      · exact hne (Fin.ext (by have := u.isLt; have := v.isLt; omega))

/-- Extract strip `s : Fin S` of width `W` from an `R × (S * W)` matrix. -/
private def matStrip {R S W : ℕ} (M : Fin R → Fin (S * W) → Bool) (s : Fin S) :
    Fin R → Fin W → Bool :=
  fun r j => M r ⟨s.val * W + j.val, by
    have hs : s.val + 1 ≤ S := s.isLt
    have hmul : (s.val + 1) * W ≤ S * W := Nat.mul_le_mul_right W hs
    have hj : j.val < W := j.isLt
    linarith⟩

/-- Row sequence `t + w i` in `Fin (k + T)` for shift `t : Fin T` and tuple `w : Fin L → Fin k`. -/
private def shiftRow {k T L : ℕ} (w : Fin L → Fin k) (t : Fin T) (i : Fin L) : Fin (k + T) :=
  ⟨t.val + (w i).val, by have := t.isLt; have := (w i).isLt; omega⟩

/-- Whether the greedy scan of strip `s` finds `shiftRow w t`. -/
private def GoodStripTest {k T S W L : ℕ} (M : Fin (k + T) → Fin (S * W) → Bool)
    (w : Fin L → Fin k) (t : Fin T) (s : Fin S) : Prop :=
  greedyProg (matStrip M s) (shiftRow w t) W le_rfl = L

private instance instDecidableGoodStripTest {k T S W L : ℕ}
    (M : Fin (k + T) → Fin (S * W) → Bool) (w : Fin L → Fin k) (t : Fin T) (s : Fin S) :
    Decidable (GoodStripTest M w t s) :=
  inferInstanceAs (Decidable (greedyProg (matStrip M s) (shiftRow w t) W le_rfl = L))

/-- Bad `(shift, strip)` pairs for tuple `w`. -/
private def BadStripTests {k T S W L : ℕ} (M : Fin (k + T) → Fin (S * W) → Bool)
    (w : Fin L → Fin k) : Finset (Fin T × Fin S) :=
  Finset.univ.filter (fun ts : Fin T × Fin S => ¬ GoodStripTest M w ts.1 ts.2)

/-- Greedy block progress across `S` strips for `r` blocks. -/
private def blockProg {r S : ℕ} (goodAt : Fin r → Fin S → Prop) [∀ q s, Decidable (goodAt q s)] :
    (u : ℕ) → u ≤ S → ℕ
  | 0, _ => 0
  | u + 1, hu =>
      let p := blockProg goodAt u (Nat.le_of_succ_le hu)
      if hp : p < r then
        if goodAt ⟨p, hp⟩ ⟨u, hu⟩ then p + 1 else p
      else p

private lemma blockProg_le {r S : ℕ} (goodAt : Fin r → Fin S → Prop) [∀ q s, Decidable (goodAt q s)] :
    ∀ (u : ℕ) (hu : u ≤ S), blockProg goodAt u hu ≤ r
  | 0, _ => Nat.zero_le r
  | u + 1, hu => by
      have ih := blockProg_le goodAt u (Nat.le_of_succ_le hu)
      dsimp only [blockProg]
      split_ifs <;> omega

private lemma blockProg_step_succ {r S : ℕ} (goodAt : Fin r → Fin S → Prop)
    [∀ q s, Decidable (goodAt q s)] (u : ℕ) (hu : u + 1 ≤ S) :
    blockProg goodAt (u + 1) hu ≤ blockProg goodAt u (Nat.le_of_succ_le hu) + 1 := by
  dsimp only [blockProg]
  split_ifs <;> omega

private lemma blockProg_mono {r S : ℕ} (goodAt : Fin r → Fin S → Prop)
    [∀ q s, Decidable (goodAt q s)] :
    ∀ {u₁ u₂ : ℕ} (hu₁ : u₁ ≤ S) (hu₂ : u₂ ≤ S), u₁ ≤ u₂ →
      blockProg goodAt u₁ hu₁ ≤ blockProg goodAt u₂ hu₂ := by
  intro u₁ u₂ hu₁ hu₂ hle
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih =>
      refine (ih (Nat.le_of_succ_le hu₂)).trans ?_
      dsimp only [blockProg]
      split_ifs <;> omega

/-- Generalized deterministic Chen-Wang implication: if every short tuple `w` of length `1..b`
has `< M_bad` bad `(shift, strip)` pairs where `r * M_bad ≤ T * (S - r)`, then `M` is `k`-universal. -/
private lemma matrixUniversal_of_bad_lt {k b r T S W M_bad : ℕ}
    (hb : 0 < b) (_hr : 0 < r) (hkr : k ≤ r * b) (hT : 0 < T) (hrS : r < S)
    (hM : r * M_bad ≤ T * (S - r))
    (M : Fin (k + T) → Fin (S * W) → Bool)
    (hbad : ∀ (L : Fin b) (w : Fin (L.val + 1) → Fin k), (BadStripTests M w).card < M_bad) :
    MatrixUniversal k (k + T) (S * W) M := by
  intro τ
  -- Wait: if k = 0, Fin 0 is empty! Handle both via block count r₀ ≤ r with (q+1) * b covering k.
  -- Let r₀ := (k + b - 1) / b ≤ r; actually easier: assume `r * b < k + b` or just check `q.val * b < k`!
  -- To keep indexing clean, let r₀ := (k + b - 1) / b; notice r₀ ≤ r, and for q < r₀ we have q * b < k.
  let r₀ := (k + b - 1) / b
  have hr₀_le : r₀ ≤ r := by
    dsimp [r₀]
    rw [Nat.div_le_iff_le_mul_add_pred hb]
    have hcomm : b * r = r * b := mul_comm b r
    omega
  have hr₀_mul : k ≤ r₀ * b := by
    dsimp [r₀]
    have hmod := Nat.div_add_mod (k + b - 1) b
    have hlt := Nat.mod_lt (k + b - 1) hb
    rw [mul_comm] at hmod
    omega
  have hq_mul_lt : ∀ q : Fin r₀, q.val * b < k := by
    intro q
    have h1 : q.val + 1 ≤ r₀ := q.isLt
    have h2 : (q.val + 1) * b ≤ r₀ * b := Nat.mul_le_mul_right b h1
    have h3 : r₀ * b ≤ k + b - 1 := by
      dsimp [r₀]; exact Nat.div_mul_le_self (k + b - 1) b
    have hmul : (q.val + 1) * b = q.val * b + b := by ring
    omega
  let Lq : Fin r₀ → Fin b := fun q =>
    ⟨min b (k - q.val * b) - 1, by
      have hlt := hq_mul_lt q
      omega⟩
  have hLq_val : ∀ q : Fin r₀, (Lq q).val + 1 = min b (k - q.val * b) := by
    intro q
    have hlt := hq_mul_lt q
    dsimp [Lq]; omega
  let wq : ∀ q : Fin r₀, Fin ((Lq q).val + 1) → Fin k := fun q i =>
    τ.symm ⟨q.val * b + i.val, by
      have := hLq_val q
      have := i.isLt
      omega⟩
  -- NOTE: we want `M (row i) (col (τ i)) = true`, which is equivalent to `M (row (τ.symm j)) (col j) = true`!
  -- So block q covers column-indices j = q*b + i, requiring rows `t + τ.symm j` in increasing strip columns!
  let goodAt : Fin T → Fin r₀ → Fin S → Prop := fun t q s =>
    GoodStripTest M (wq q) t s
  let bProg : Fin T → (u : ℕ) → u ≤ S → ℕ := fun t => blockProg (goodAt t)
  have hbProg_le : ∀ t u hu, bProg t u hu ≤ r₀ := fun t => blockProg_le (goodAt t)
  have hbProg_step_succ : ∀ t u (hu : u + 1 ≤ S),
      bProg t (u + 1) hu ≤ bProg t u (Nat.le_of_succ_le hu) + 1 :=
    fun t => blockProg_step_succ (goodAt t)
  have hbProg_mono : ∀ t {u₁ u₂} hu₁ hu₂, u₁ ≤ u₂ → bProg t u₁ hu₁ ≤ bProg t u₂ hu₂ :=
    fun t => blockProg_mono (goodAt t)
  -- Pigeonhole: some shift t : Fin T reaches bProg t S le_rfl = r₀
  have hex_t : ∃ t : Fin T, bProg t S le_rfl = r₀ := by
    by_contra hall
    push Not at hall
    have hlt_r : ∀ t : Fin T, bProg t S le_rfl < r₀ := fun t =>
      lt_of_le_of_ne (hbProg_le t S le_rfl) (hall t)
    have hfail_t : ∀ t : Fin T,
        S - r + 1 ≤ (Finset.univ.filter (fun s : Fin S =>
          ¬ GoodStripTest M (wq ⟨bProg t s.val (le_of_lt s.isLt),
            lt_of_le_of_lt (hbProg_mono t (le_of_lt s.isLt) le_rfl (le_of_lt s.isLt)) (hlt_r t)⟩)
            t s)).card := by
      intro t
      have hgood_le : ∀ (u : ℕ) (hu : u ≤ S),
          (Finset.univ.filter (fun s : Fin S =>
            s.val < u ∧ GoodStripTest M (wq ⟨bProg t s.val (le_of_lt s.isLt),
              lt_of_le_of_lt (hbProg_mono t (le_of_lt s.isLt) le_rfl (le_of_lt s.isLt)) (hlt_r t)⟩)
              t s)).card = bProg t u hu := by
        intro u
        induction u with
        | zero => intro _; simp [bProg, blockProg]
        | succ u ihu =>
          intro hu
          let p := bProg t u (Nat.le_of_succ_le hu)
          have hp_lt : p < r₀ :=
            lt_of_le_of_lt (hbProg_mono t (Nat.le_of_succ_le hu) le_rfl (Nat.le_of_succ_le hu)) (hlt_r t)
          let su : Fin S := ⟨u, hu⟩
          have hset :
              Finset.univ.filter (fun s : Fin S =>
                s.val < u + 1 ∧ GoodStripTest M (wq ⟨bProg t s.val (le_of_lt s.isLt),
                  lt_of_le_of_lt (hbProg_mono t (le_of_lt s.isLt) le_rfl (le_of_lt s.isLt)) (hlt_r t)⟩)
                  t s) =
              (Finset.univ.filter (fun s : Fin S =>
                s.val < u ∧ GoodStripTest M (wq ⟨bProg t s.val (le_of_lt s.isLt),
                  lt_of_le_of_lt (hbProg_mono t (le_of_lt s.isLt) le_rfl (le_of_lt s.isLt)) (hlt_r t)⟩)
                  t s)) ∪
              (if GoodStripTest M (wq ⟨p, hp_lt⟩) t su then {su} else ∅) := by
            ext s
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with hG
            · simp only [Finset.mem_singleton]
              constructor
              · rintro ⟨hlt, hGs⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
                · exact Or.inl ⟨h1, hGs⟩
                · exact Or.inr (Fin.ext h2)
              · rintro (⟨h1, hGs⟩ | rfl)
                · exact ⟨Nat.lt_succ_of_lt h1, hGs⟩
                · exact ⟨Nat.lt_succ_self u, hG⟩
            · simp only [Finset.notMem_empty, or_false]
              constructor
              · rintro ⟨hlt, hGs⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
                · exact ⟨h1, hGs⟩
                · have hsu : s = su := Fin.ext h2
                  subst hsu
                  exact (hG hGs).elim
              · rintro ⟨h1, hGs⟩
                exact ⟨Nat.lt_succ_of_lt h1, hGs⟩
          rw [hset]
          have hrhs : bProg t (u + 1) hu =
              if GoodStripTest M (wq ⟨p, hp_lt⟩) t su then p + 1 else p := by
            rw [show bProg t (u + 1) hu = blockProg (goodAt t) (u + 1) hu from rfl, blockProg]
            rw [dif_pos hp_lt]
          rw [hrhs]
          split_ifs with hG
          · rw [Finset.card_union_of_disjoint, ihu (Nat.le_of_succ_le hu), Finset.card_singleton]
            rw [Finset.disjoint_singleton_right]
            simp [su]
          · simp only [Finset.union_empty]
            exact ihu (Nat.le_of_succ_le hu)
      have htot := hgood_le S le_rfl
      have hgood_eq :
          (Finset.univ.filter (fun s : Fin S =>
            GoodStripTest M (wq ⟨bProg t s.val (le_of_lt s.isLt),
              lt_of_le_of_lt (hbProg_mono t (le_of_lt s.isLt) le_rfl (le_of_lt s.isLt)) (hlt_r t)⟩)
              t s)).card = bProg t S le_rfl := by
        have hfeq :
            Finset.univ.filter (fun s : Fin S =>
              GoodStripTest M (wq ⟨bProg t s.val (le_of_lt s.isLt),
                lt_of_le_of_lt (hbProg_mono t (le_of_lt s.isLt) le_rfl (le_of_lt s.isLt)) (hlt_r t)⟩)
                t s) =
            Finset.univ.filter (fun s : Fin S =>
              s.val < S ∧ GoodStripTest M (wq ⟨bProg t s.val (le_of_lt s.isLt),
                lt_of_le_of_lt (hbProg_mono t (le_of_lt s.isLt) le_rfl (le_of_lt s.isLt)) (hlt_r t)⟩)
                t s) := by
          ext s; simp
        rw [hfeq]
        exact htot
      have hcomp :
          (Finset.univ.filter (fun s : Fin S =>
            GoodStripTest M (wq ⟨bProg t s.val (le_of_lt s.isLt),
              lt_of_le_of_lt (hbProg_mono t (le_of_lt s.isLt) le_rfl (le_of_lt s.isLt)) (hlt_r t)⟩) t s)).card +
          (Finset.univ.filter (fun s : Fin S =>
            ¬ GoodStripTest M (wq ⟨bProg t s.val (le_of_lt s.isLt),
              lt_of_le_of_lt (hbProg_mono t (le_of_lt s.isLt) le_rfl (le_of_lt s.isLt)) (hlt_r t)⟩) t s)).card = S := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h h' => h' h)]
        have hun :
            Finset.univ.filter (fun s : Fin S =>
              GoodStripTest M (wq ⟨bProg t s.val (le_of_lt s.isLt),
                lt_of_le_of_lt (hbProg_mono t (le_of_lt s.isLt) le_rfl (le_of_lt s.isLt)) (hlt_r t)⟩) t s) ∪
            Finset.univ.filter (fun s : Fin S =>
              ¬ GoodStripTest M (wq ⟨bProg t s.val (le_of_lt s.isLt),
                lt_of_le_of_lt (hbProg_mono t (le_of_lt s.isLt) le_rfl (le_of_lt s.isLt)) (hlt_r t)⟩) t s) =
            Finset.univ := by
          ext s; simp [em]
        rw [hun, Finset.card_univ, Fintype.card_fin]
      have hlt := hlt_r t
      omega
    let FailPairs : Finset (Fin T × Fin S) := Finset.univ.filter (fun p =>
      ¬ GoodStripTest M (wq ⟨bProg p.1 p.2.val (le_of_lt p.2.isLt),
        lt_of_le_of_lt (hbProg_mono p.1 (le_of_lt p.2.isLt) le_rfl (le_of_lt p.2.isLt)) (hlt_r p.1)⟩)
        p.1 p.2)
    have hFail_ge : T * (S - r + 1) ≤ FailPairs.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      calc
        T * (S - r + 1) = ∑ _t : Fin T, (S - r + 1) := by simp
        _ ≤ ∑ t : Fin T, (FailPairs.filter (fun p => p.1 = t)).card := by
          refine Finset.sum_le_sum fun t _ => ?_
          refine (hfail_t t).trans_eq ?_
          refine Finset.card_bij (fun s _ => (t, s)) ?_ ?_ ?_
          · intro s hs
            simp only [FailPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            exact ⟨hs, trivial⟩
          · intro s₁ _ s₂ _ h
            exact congrArg Prod.snd h
          · intro p hp
            simp only [FailPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            rcases hp with ⟨h1, rfl⟩
            exact ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
    have hFail_sub : FailPairs ⊆ Finset.univ.biUnion (fun q : Fin r₀ => BadStripTests M (wq q)) := by
      intro p hp
      simp only [FailPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine Finset.mem_biUnion.mpr ⟨⟨bProg p.1 p.2.val (le_of_lt p.2.isLt),
        lt_of_le_of_lt (hbProg_mono p.1 (le_of_lt p.2.isLt) le_rfl (le_of_lt p.2.isLt)) (hlt_r p.1)⟩,
        Finset.mem_univ _, ?_⟩
      simp only [BadStripTests, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hp
    have hFail_le : FailPairs.card ≤ r * M_bad := by
      calc
        FailPairs.card ≤ (Finset.univ.biUnion (fun q : Fin r₀ => BadStripTests M (wq q))).card :=
          Finset.card_le_card hFail_sub
        _ ≤ ∑ q : Fin r₀, (BadStripTests M (wq q)).card := Finset.card_biUnion_le
        _ ≤ ∑ _q : Fin r₀, M_bad := Finset.sum_le_sum fun q _ => le_of_lt (hbad (Lq q) (wq q))
        _ = r₀ * M_bad := by simp
        _ ≤ r * M_bad := Nat.mul_le_mul_right M_bad hr₀_le
    nlinarith
  -- Extract embedding from the winning shift t
  rcases hex_t with ⟨t, ht⟩
  have hex_strip : ∀ q : Fin r₀, ∃ s : Fin S,
      bProg t s.val (le_of_lt s.isLt) = q.val ∧
      bProg t (s.val + 1) s.isLt = q.val + 1 := by
    intro q
    let U : Finset (Fin (S + 1)) := Finset.univ.filter (fun s : Fin (S + 1) =>
      q.val + 1 ≤ bProg t s.val (Nat.lt_succ_iff.mp s.isLt))
    have hU : U.Nonempty := by
      refine ⟨⟨S, Nat.lt_succ_self S⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [ht]; exact q.isLt
    let m0 := U.min' hU
    have hm0_ge : q.val + 1 ≤ bProg t m0.val (Nat.lt_succ_iff.mp m0.isLt) :=
      (Finset.mem_filter.mp (Finset.min'_mem U hU)).2
    have hm0_pos : 0 < m0.val := by
      by_contra h0
      have hm_zero : m0 = ⟨0, Nat.zero_lt_succ S⟩ := Fin.ext (by change m0.val = 0; omega)
      rw [hm_zero] at hm0_ge
      simp [bProg, blockProg] at hm0_ge
    let s : Fin S := ⟨m0.val - 1, by have := m0.isLt; omega⟩
    have hs_val : s.val = m0.val - 1 := rfl
    have hs_prev : bProg t s.val (le_of_lt s.isLt) < q.val + 1 := by
      by_contra hge
      push Not at hge
      have hs_in : (⟨s.val, by omega⟩ : Fin (S + 1)) ∈ U :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
      have hle := Finset.min'_le U ⟨s.val, by omega⟩ hs_in
      change m0.val ≤ s.val at hle
      omega
    have hstep := hbProg_step_succ t s.val s.isLt
    have hmeq : bProg t (s.val + 1) s.isLt = bProg t m0.val (Nat.lt_succ_iff.mp m0.isLt) := by
      congr 1; omega
    refine ⟨s, ?_, ?_⟩ <;> omega
  choose stripOf hstripOf using hex_strip
  have hstripOf_mono : StrictMono stripOf := by
    intro q₁ q₂ hlt
    by_contra hge
    push Not at hge
    have hmono := hbProg_mono t (le_of_lt (stripOf q₂).isLt) (le_of_lt (stripOf q₁).isLt) hge
    rw [(hstripOf q₂).1, (hstripOf q₁).1] at hmono
    exact not_le_of_gt hlt hmono
  have hgood_q : ∀ q : Fin r₀, GoodStripTest M (wq q) t (stripOf q) := by
    intro q
    have h1 : blockProg (goodAt t) (stripOf q).val (le_of_lt (stripOf q).isLt) = q.val :=
      (hstripOf q).1
    have h2 := (hstripOf q).2
    rw [show bProg t ((stripOf q).val + 1) (stripOf q).isLt =
      blockProg (goodAt t) ((stripOf q).val + 1) (stripOf q).isLt from rfl, blockProg] at h2
    have hlt : blockProg (goodAt t) (stripOf q).val (le_of_lt (stripOf q).isLt) < r₀ := by
      rw [h1]; exact q.isLt
    rw [dif_pos hlt] at h2
    have hq_eq : (⟨blockProg (goodAt t) (stripOf q).val (le_of_lt (stripOf q).isLt), hlt⟩ : Fin r₀) = q :=
      Fin.ext h1
    have hs_eq : (⟨(stripOf q).val, (stripOf q).isLt⟩ : Fin S) = stripOf q := Fin.eta _ _
    rw [hq_eq, hs_eq] at h2
    by_contra hng
    rw [if_neg hng, h1] at h2
    omega
  have hex_loc : ∀ q : Fin r₀, ∃ col : Fin ((Lq q).val + 1) → Fin W,
      StrictMono col ∧ ∀ i, matStrip M (stripOf q) (shiftRow (wq q) t i) (col i) = true :=
    fun q => greedyProg_exists_cols (matStrip M (stripOf q)) (shiftRow (wq q) t) (hgood_q q)
  choose locCol hlocCol using hex_loc
  let row : Fin k → Fin (k + T) := fun i => ⟨t.val + i.val, by have := t.isLt; have := i.isLt; omega⟩
  have hq_of : ∀ j : Fin k, j.val / b < r₀ := fun j =>
    Nat.div_lt_of_lt_mul (lt_of_lt_of_le j.isLt (by rw [mul_comm]; exact hr₀_mul))
  have hi_of : ∀ j : Fin k, j.val % b < (Lq ⟨j.val / b, hq_of j⟩).val + 1 := by
    intro j
    rw [hLq_val]
    have hmod : j.val % b < b := Nat.mod_lt j.val hb
    have hdm : b * (j.val / b) + j.val % b = j.val := Nat.div_add_mod j.val b
    have hj : j.val < k := j.isLt
    have hmul : (j.val / b) * b = b * (j.val / b) := mul_comm _ _
    change j.val % b < min b (k - (j.val / b) * b)
    omega
  let col : Fin k → Fin (S * W) := fun j =>
    let q : Fin r₀ := ⟨j.val / b, hq_of j⟩
    let i : Fin ((Lq q).val + 1) := ⟨j.val % b, hi_of j⟩
    ⟨(stripOf q).val * W + (locCol q i).val, by
      have hs : (stripOf q).val + 1 ≤ S := (stripOf q).isLt
      have hmul : ((stripOf q).val + 1) * W ≤ S * W := Nat.mul_le_mul_right W hs
      have hc : (locCol q i).val < W := (locCol q i).isLt
      linarith⟩
  refine ⟨row, col, ?_, ?_, ?_⟩
  · intro i₁ i₂ hlt
    change t.val + i₁.val < t.val + i₂.val
    exact Nat.add_lt_add_left hlt t.val
  · intro j₁ j₂ hlt
    change (stripOf ⟨j₁.val / b, hq_of j₁⟩).val * W + (locCol _ _).val <
      (stripOf ⟨j₂.val / b, hq_of j₂⟩).val * W + (locCol _ _).val
    have hdiv_le : j₁.val / b ≤ j₂.val / b := Nat.div_le_div_right (le_of_lt hlt)
    rcases lt_or_eq_of_le hdiv_le with hdiv_lt | hdiv_eq
    · have hs_lt : (stripOf ⟨j₁.val / b, hq_of j₁⟩).val < (stripOf ⟨j₂.val / b, hq_of j₂⟩).val :=
        hstripOf_mono (show (⟨j₁.val / b, hq_of j₁⟩ : Fin r₀) < ⟨j₂.val / b, hq_of j₂⟩ from hdiv_lt)
      have h1 : (stripOf ⟨j₁.val / b, hq_of j₁⟩).val + 1 ≤ (stripOf ⟨j₂.val / b, hq_of j₂⟩).val := hs_lt
      have h2 : ((stripOf ⟨j₁.val / b, hq_of j₁⟩).val + 1) * W ≤
          (stripOf ⟨j₂.val / b, hq_of j₂⟩).val * W := Nat.mul_le_mul_right W h1
      have hc1 : (locCol ⟨j₁.val / b, hq_of j₁⟩ ⟨j₁.val % b, hi_of j₁⟩).val < W :=
        (locCol ⟨j₁.val / b, hq_of j₁⟩ ⟨j₁.val % b, hi_of j₁⟩).isLt
      linarith
    · have hq_eq : (⟨j₁.val / b, hq_of j₁⟩ : Fin r₀) = ⟨j₂.val / b, hq_of j₂⟩ := Fin.ext hdiv_eq
      have hmod_lt : j₁.val % b < j₂.val % b := by
        have h1 := Nat.div_add_mod j₁.val b
        have h2 := Nat.div_add_mod j₂.val b
        have hj : j₁.val < j₂.val := hlt
        rw [hdiv_eq] at h1
        omega
      have hc_lt : (locCol ⟨j₁.val / b, hq_of j₁⟩ ⟨j₁.val % b, hi_of j₁⟩).val <
          (locCol ⟨j₂.val / b, hq_of j₂⟩ ⟨j₂.val % b, hi_of j₂⟩).val := by
        have hstep : ∀ (q₁ q₂ : Fin r₀) (hq : q₁ = q₂)
            (a₁ : Fin ((Lq q₁).val + 1)) (a₂ : Fin ((Lq q₂).val + 1)),
            a₁.val < a₂.val → (locCol q₁ a₁).val < (locCol q₂ a₂).val := by
          rintro q₁ _ rfl a₁ a₂ ha
          exact (hlocCol q₁).1 ha
        exact hstep _ _ hq_eq _ _ hmod_lt
      have hstrip_eq : stripOf ⟨j₁.val / b, hq_of j₁⟩ = stripOf ⟨j₂.val / b, hq_of j₂⟩ :=
        congrArg stripOf hq_eq
      rw [hstrip_eq]
      omega
  · intro i
    let j : Fin k := τ i
    let q : Fin r₀ := ⟨j.val / b, hq_of j⟩
    let idx : Fin ((Lq q).val + 1) := ⟨j.val % b, hi_of j⟩
    have hM := (hlocCol q).2 idx
    have hrow_eq : shiftRow (wq q) t idx = row i := by
      apply Fin.ext
      change t.val + (τ.symm ⟨(j.val / b) * b + j.val % b, _⟩).val = t.val + i.val
      have hj_lt : (j.val / b) * b + j.val % b < k := by
        rw [mul_comm, Nat.div_add_mod]; exact j.isLt
      have hj_eq : (⟨(j.val / b) * b + j.val % b, hj_lt⟩ : Fin k) = j := by
        apply Fin.ext
        change (j.val / b) * b + j.val % b = j.val
        rw [mul_comm]
        exact Nat.div_add_mod j.val b
      rw [hj_eq, show τ.symm j = i from τ.symm_apply_apply i]
    rw [hrow_eq] at hM
    exact hM

/-- Single-strip bad event probability under `Bernoulli(p)` on the full `(k + T) × (S * W)` grid. -/
private lemma probBern_single_strip_bad_le {k b T S W L : ℕ} (hT : 0 < T) (hLb : L ≤ b)
    (w : Fin L → Fin k) (t : Fin T) (s : Fin S)
    {p α : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hα : 0 < α) :
    (∑ x : Fin (k + T) × Fin (S * W) → Bool,
      if ¬ GoodStripTest (fun r c => x (r, c)) w t s then bernWeight p x else 0) ≤
    Real.exp (α * (b : ℝ) - (W : ℝ) * p * (1 - Real.exp (-α))) := by
  classical
  let R := k + T
  have hR : 0 < R := by omega
  let SC : Finset (Fin R × Fin (S * W)) :=
    Finset.univ.filter (fun rc => s.val * W ≤ rc.2.val ∧ rc.2.val < (s.val + 1) * W)
  let emb : Fin R × Fin W → Fin R × Fin (S * W) := fun rj =>
    (rj.1, ⟨s.val * W + rj.2.val, by
      have hs : s.val + 1 ≤ S := s.isLt
      have hmul : (s.val + 1) * W ≤ S * W := Nat.mul_le_mul_right W hs
      have hj : rj.2.val < W := rj.2.isLt
      linarith⟩)
  let embEquiv : (Fin R × Fin W) ≃ {rc : Fin R × Fin (S * W) // rc ∈ SC} :=
    { toFun := fun rj => ⟨emb rj, by
        simp only [SC, emb, Finset.mem_filter, Finset.mem_univ, true_and]
        have hj := rj.2.isLt
        constructor <;> linarith⟩
      invFun := fun rc => (rc.1.1, ⟨rc.1.2.val - s.val * W, by
        have hmem := (Finset.mem_filter.mp rc.2).2
        have hmul : (s.val + 1) * W = s.val * W + W := by ring
        omega⟩)
      left_inv := fun ⟨r, j⟩ => by
        dsimp only [emb]
        refine Prod.ext rfl (Fin.ext ?_)
        change (s.val * W + j.val) - s.val * W = j.val
        omega
      right_inv := fun ⟨⟨r, c⟩, hrc⟩ => by
        apply Subtype.ext
        dsimp only [emb]
        refine Prod.ext rfl (Fin.ext ?_)
        have hmem : s.val * W ≤ c.val ∧ c.val < (s.val + 1) * W :=
          (Finset.mem_filter.mp hrc).2
        change s.val * W + (c.val - s.val * W) = c.val
        omega }
  let split : (Fin R × Fin (S * W) → Bool) ≃
      (Fin R × Fin W → Bool) × ({rc : Fin R × Fin (S * W) // rc ∉ SC} → Bool) :=
    { toFun := fun x => (fun rj => x (emb rj), fun rc => x rc.1)
      invFun := fun q rc =>
        if h : rc ∈ SC then q.1 (embEquiv.symm ⟨rc, h⟩) else q.2 ⟨rc, h⟩
      left_inv := fun x => by
        funext rc
        by_cases h : rc ∈ SC
        · simp only [h, ↓reduceDIte]
          have h1 : emb (embEquiv.symm ⟨rc, h⟩) = rc :=
            congrArg Subtype.val (embEquiv.apply_symm_apply ⟨rc, h⟩)
          rw [h1]
        · simp [h]
      right_inv := fun ⟨y, rest⟩ => by
        ext i
        · have hmem : emb i ∈ SC := (embEquiv i).2
          simp only [hmem, ↓reduceDIte]
          have h1 : embEquiv.symm ⟨emb i, hmem⟩ = i := embEquiv.symm_apply_apply i
          rw [h1]
        · simp [i.2] }
  have hwt : ∀ y rest, bernWeight p (split.symm (y, rest)) = bernWeight p y * bernWeight p rest := by
    intro y rest
    unfold bernWeight
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun rc : Fin R × Fin (S * W) => rc ∈ SC)]
    congr 1
    · refine Finset.prod_bij (fun rc hrc => embEquiv.symm ⟨rc, (Finset.mem_filter.mp hrc).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun rc₁ hrc₁ rc₂ hrc₂ h => by
          have := congrArg (fun rj => (embEquiv rj).1) h
          simpa [embEquiv.apply_symm_apply] using this)
        (fun rj _ => ⟨emb rj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (embEquiv rj).2⟩,
          embEquiv.symm_apply_apply rj⟩)
        (fun rc hrc => by
          have hmem : rc ∈ SC := (Finset.mem_filter.mp hrc).2
          simp [split, hmem])
    · refine Finset.prod_bij (fun rc hrc => (⟨rc, (Finset.mem_filter.mp hrc).2⟩ : {rc // rc ∉ SC}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun rc _ => ⟨rc.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rc.2⟩, rfl⟩)
        (fun rc hrc => by
          have hmem : rc ∉ SC := (Finset.mem_filter.mp hrc).2
          simp [split, hmem])
  have hmat_eq : ∀ x : Fin R × Fin (S * W) → Bool,
      matStrip (fun r c => x (r, c)) s = fun r j => (split x).1 (r, j) := by
    intro x; rfl
  have hsum_eq :
      (∑ x : Fin R × Fin (S * W) → Bool,
        if ¬ GoodStripTest (fun r c => x (r, c)) w t s then bernWeight p x else 0) =
      (∑ y : Fin R × Fin W → Bool,
        if greedyProg (fun r j => y (r, j)) (shiftRow w t) W le_rfl < L then bernWeight p y else 0) := by
    have hiff : ∀ y : Fin R × Fin W → Bool,
        (greedyProg (fun r j => y (r, j)) (shiftRow w t) W le_rfl ≠ L) ↔
        (greedyProg (fun r j => y (r, j)) (shiftRow w t) W le_rfl < L) := fun y =>
      ⟨fun hne => lt_of_le_of_ne (greedyProg_le _ _ W le_rfl) hne, fun hlt => ne_of_lt hlt⟩
    calc
      ∑ x : Fin R × Fin (S * W) → Bool,
          (if ¬ GoodStripTest (fun r c => x (r, c)) w t s then bernWeight p x else 0)
          = ∑ q : (Fin R × Fin W → Bool) × ({rc : Fin R × Fin (S * W) // rc ∉ SC} → Bool),
              if greedyProg (fun r j => q.1 (r, j)) (shiftRow w t) W le_rfl < L
              then bernWeight p (split.symm q) else 0 := by
            refine Fintype.sum_equiv split _ _ fun x => ?_
            rw [split.symm_apply_apply]
            have h1 : (¬ GoodStripTest (fun r c => x (r, c)) w t s) ↔
                (greedyProg (fun r j => (split x).1 (r, j)) (shiftRow w t) W le_rfl < L) := by
              unfold GoodStripTest
              rw [hmat_eq x]
              exact hiff (split x).1
            by_cases hx : ¬ GoodStripTest (fun r c => x (r, c)) w t s
            · rw [if_pos hx, if_pos (h1.mp hx)]
            · rw [if_neg hx, if_neg (mt h1.mpr hx)]
      _ = ∑ y : Fin R × Fin W → Bool,
            ∑ rest : {rc : Fin R × Fin (S * W) // rc ∉ SC} → Bool,
              if greedyProg (fun r j => y (r, j)) (shiftRow w t) W le_rfl < L
              then bernWeight p y * bernWeight p rest else 0 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun rest _ => ?_
            rw [hwt y rest]
      _ = ∑ y : Fin R × Fin W → Bool,
            (if greedyProg (fun r j => y (r, j)) (shiftRow w t) W le_rfl < L
              then bernWeight p y else 0) *
            (∑ rest : {rc : Fin R × Fin (S * W) // rc ∉ SC} → Bool, bernWeight p rest) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hy : greedyProg (fun r j => y (r, j)) (shiftRow w t) W le_rfl < L
            · simp [hy, Finset.mul_sum]
            · simp [hy]
      _ = ∑ y : Fin R × Fin W → Bool,
            if greedyProg (fun r j => y (r, j)) (shiftRow w t) W le_rfl < L
            then bernWeight p y else 0 := by
            simp [sum_bernWeight]
  rw [hsum_eq]
  exact probBern_greedyProg_lt_le hR hLb (shiftRow w t) hp0 hp1 hα

/-- Weighted `b²`-coloring bound for a fixed short tuple `w` having `≥ M_bad` bad pairs. -/
private lemma probBern_tuple_bad_ge_le {k b T S W M_bad m : ℕ}
    (hb : 0 < b) (_hT : 0 < T) (_hS : 0 < S) (hW : 0 < W) (hm : 0 < m)
    (hbm : (b * b) * m ≤ M_bad)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (L : Fin b) (w : Fin (L.val + 1) → Fin k)
    (hsingle : ∀ (t : Fin T) (s : Fin S),
      (∑ x : Fin (k + T) × Fin (S * W) → Bool,
        if ¬ GoodStripTest (fun r c => x (r, c)) w t s then bernWeight p x else 0) ≤ q) :
    (∑ x : Fin (k + T) × Fin (S * W) → Bool,
      if M_bad ≤ (BadStripTests (fun r c => x (r, c)) w).card then bernWeight p x else 0) ≤
    ((b * b : ℕ) : ℝ) * (((T * S : ℕ) : ℝ) ^ m * q ^ m) := by
  classical
  let adj : Fin T → Fin T → Prop := fun t₁ t₂ =>
    ∃ i₁ i₂ : Fin (L.val + 1), t₁.val + (w i₁).val = t₂.val + (w i₂).val
  have hsym : ∀ u v, adj u v → adj v u := by
    rintro u v ⟨i₁, i₂, h⟩; exact ⟨i₂, i₁, h.symm⟩
  have hdeg : ∀ v : Fin T, (Finset.univ.filter (fun u : Fin T => u ≠ v ∧ adj u v)).card < b * b := by
    intro v
    let offDiag : Finset (Fin (L.val + 1) × Fin (L.val + 1)) :=
      Finset.univ.filter (fun p => p.1 ≠ p.2)
    have hoff_lt : offDiag.card < b * b := by
      have hmem : ((⟨0, Nat.zero_lt_succ L.val⟩ : Fin (L.val + 1)),
          (⟨0, Nat.zero_lt_succ L.val⟩ : Fin (L.val + 1))) ∉ offDiag := by
        simp [offDiag]
      have hss : offDiag ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun hEq => hmem (hEq ▸ Finset.mem_univ _)⟩
      have hlt : offDiag.card < (L.val + 1) * (L.val + 1) := by
        simpa [Fintype.card_prod, Fintype.card_fin] using Finset.card_lt_card hss
      have hLb : L.val + 1 ≤ b := L.isLt
      exact lt_of_lt_of_le hlt (Nat.mul_le_mul hLb hLb)
    refine lt_of_le_of_lt ?_ hoff_lt
    -- Map each neighbor u ≠ v to an off-diagonal pair (i₁, i₂) with u + w i₁ = v + w i₂;
    -- this map is injective since u = v + w i₂ - w i₁ is uniquely determined by (i₁, i₂)!
    have hex_pair : ∀ u ∈ Finset.univ.filter (fun u : Fin T => u ≠ v ∧ adj u v),
        ∃ p ∈ offDiag, u.val + (w p.1).val = v.val + (w p.2).val := by
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨hne, i₁, i₂, hEq⟩
      have hi_ne : i₁ ≠ i₂ := by
        intro h
        subst h
        exact hne (Fin.ext (by omega))
      exact ⟨(i₁, i₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_ne⟩, hEq⟩
    let pickPair : (u : Fin T) → Fin (L.val + 1) × Fin (L.val + 1) := fun u =>
      if h : u ∈ Finset.univ.filter (fun u : Fin T => u ≠ v ∧ adj u v)
      then Classical.choose (hex_pair u h)
      else (⟨0, Nat.zero_lt_succ L.val⟩, ⟨0, Nat.zero_lt_succ L.val⟩)
    refine Finset.card_le_card_of_injOn pickPair ?_ ?_
    · intro u hu
      have hu' := Finset.mem_coe.mp hu
      simp only [Finset.mem_coe, pickPair, hu', ↓reduceDIte]
      exact (Classical.choose_spec (hex_pair u hu')).1
    · intro u₁ hu₁ u₂ hu₂ heq
      have hu₁' := Finset.mem_coe.mp hu₁
      have hu₂' := Finset.mem_coe.mp hu₂
      have h1 := (Classical.choose_spec (hex_pair u₁ hu₁')).2
      have h2 := (Classical.choose_spec (hex_pair u₂ hu₂')).2
      dsimp only [pickPair] at heq
      rw [dif_pos hu₁', dif_pos hu₂'] at heq
      rw [heq] at h1
      exact Fin.ext (by omega)
  rcases greedy_coloring T (b * b) adj hsym hdeg with ⟨col, hcol⟩
  let classPairs : Fin (b * b) → Finset (Fin T × Fin S) := fun c =>
    Finset.univ.filter (fun ts : Fin T × Fin S => col ts.1 = c)
  have hcov_col : ∀ x : Fin (k + T) × Fin (S * W) → Bool,
      M_bad ≤ (BadStripTests (fun r c => x (r, c)) w).card →
      ∃ c ∈ (Finset.univ : Finset (Fin (b * b))),
        ∃ U ∈ (classPairs c).powersetCard m,
          ∀ ts ∈ U, ¬ GoodStripTest (fun r c => x (r, c)) w ts.1 ts.2 := by
    intro x hx
    have hpart : (BadStripTests (fun r c => x (r, c)) w).card =
        ∑ c : Fin (b * b), ((BadStripTests (fun r c => x (r, c)) w).filter
          (fun ts => col ts.1 = c)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun ts : Fin T × Fin S => col ts.1)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    have hex_c : ∃ c : Fin (b * b),
        m ≤ ((BadStripTests (fun r c => x (r, c)) w).filter (fun ts => col ts.1 = c)).card := by
      by_contra hall
      push Not at hall
      have hle : ∑ c : Fin (b * b),
          ((BadStripTests (fun r c => x (r, c)) w).filter (fun ts => col ts.1 = c)).card ≤
          (b * b) * (m - 1) := by
        calc
          ∑ c : Fin (b * b),
              ((BadStripTests (fun r c => x (r, c)) w).filter (fun ts => col ts.1 = c)).card
              ≤ ∑ _c : Fin (b * b), (m - 1) :=
                Finset.sum_le_sum fun c _ => by have := hall c; omega
          _ = (b * b) * (m - 1) := by simp
      have h1 : (b * b) * (m - 1) < (b * b) * m := by
        have hbb : 0 < b * b := Nat.mul_pos hb hb
        have hm1 : m - 1 < m := Nat.sub_lt hm Nat.one_pos
        exact Nat.mul_lt_mul_of_pos_left hm1 hbb
      omega
    rcases hex_c with ⟨c, hc⟩
    rcases Finset.exists_subset_card_eq hc with ⟨U, hU_sub, hU_card⟩
    refine ⟨c, Finset.mem_univ c, U, Finset.mem_powersetCard.mpr ⟨?_, hU_card⟩, ?_⟩
    · intro ts hts
      have hmem := hU_sub hts
      simp only [classPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
      exact hmem.2
    · intro ts hts
      have hmem := hU_sub hts
      simp only [BadStripTests, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem.1
  -- Union bound over color classes c
  have h1 := probBern_union_le hp0 hp1 (Finset.univ : Finset (Fin (b * b)))
    (fun x => M_bad ≤ (BadStripTests (fun r c => x (r, c)) w).card)
    (fun c x => ∃ U ∈ (classPairs c).powersetCard m,
      ∀ ts ∈ U, ¬ GoodStripTest (fun r c => x (r, c)) w ts.1 ts.2)
    hcov_col
  have h2 : ∀ c : Fin (b * b),
      (∑ x : Fin (k + T) × Fin (S * W) → Bool,
        if (∃ U ∈ (classPairs c).powersetCard m,
          ∀ ts ∈ U, ¬ GoodStripTest (fun r c => x (r, c)) w ts.1 ts.2)
        then bernWeight p x else 0) ≤
      ((T * S : ℕ) : ℝ) ^ m * q ^ m := by
    intro c
    have hu := probBern_union_le hp0 hp1 ((classPairs c).powersetCard m)
      (fun x : Fin (k + T) × Fin (S * W) → Bool =>
        ∃ U ∈ (classPairs c).powersetCard m,
          ∀ ts ∈ U, ¬ GoodStripTest (fun r c => x (r, c)) w ts.1 ts.2)
      (fun U (x : Fin (k + T) × Fin (S * W) → Bool) =>
        ∀ ts ∈ U, ¬ GoodStripTest (fun r c => x (r, c)) w ts.1 ts.2)
      (fun _ h => h)
    have hU_bound : ∀ U ∈ (classPairs c).powersetCard m,
        (∑ x : Fin (k + T) × Fin (S * W) → Bool,
          if (∀ ts ∈ U, ¬ GoodStripTest (fun r c => x (r, c)) w ts.1 ts.2)
          then bernWeight p x else 0) ≤ q ^ m := by
      intro U hU
      rcases Finset.mem_powersetCard.mp hU with ⟨hU_sub, hU_card⟩
      have hcard_eq : Fintype.card (Fin m) = Fintype.card {ts : Fin T × Fin S // ts ∈ U} := by
        rw [Fintype.card_fin, Fintype.card_coe, hU_card]
      let e : Fin m ≃ {ts : Fin T × Fin S // ts ∈ U} := Fintype.equivOfCardEq hcard_eq
      let coordOf : Fin m → Finset (Fin (k + T) × Fin (S * W)) := fun j =>
        let ts := (e j).1
        (Finset.univ.image (fun i : Fin (L.val + 1) => shiftRow w ts.1 i)) ×ˢ
        (Finset.univ.image (fun colIdx : Fin W => (⟨ts.2.val * W + colIdx.val, by
          have hs : ts.2.val + 1 ≤ S := ts.2.isLt
          have hmul : (ts.2.val + 1) * W ≤ S * W := Nat.mul_le_mul_right W hs
          have hc : colIdx.val < W := colIdx.isLt
          linarith⟩ : Fin (S * W))))
      have hdisj : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → Disjoint (coordOf j₁) (coordOf j₂) := by
        intro j₁ j₂ hne
        rw [Finset.disjoint_left]
        intro rc hrc₁ hrc₂
        have hts_ne : (e j₁).1 ≠ (e j₂).1 := fun h => hne (e.injective (Subtype.ext h))
        rcases Finset.mem_product.mp hrc₁ with ⟨hr₁, hc₁⟩
        rcases Finset.mem_product.mp hrc₂ with ⟨hr₂, hc₂⟩
        rcases Finset.mem_image.mp hc₁ with ⟨c₁, _, hc₁_eq⟩
        rcases Finset.mem_image.mp hc₂ with ⟨c₂, _, hc₂_eq⟩
        have hcol_val : (e j₁).1.2.val * W + c₁.val = (e j₂).1.2.val * W + c₂.val :=
          congrArg Fin.val (hc₁_eq.trans hc₂_eq.symm)
        have hs_eq : (e j₁).1.2 = (e j₂).1.2 := by
          apply Fin.ext
          have h1 : ((e j₁).1.2.val * W + c₁.val) / W = (e j₁).1.2.val := by
            rw [add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt c₁.isLt, zero_add]
          have h2 : ((e j₂).1.2.val * W + c₂.val) / W = (e j₂).1.2.val := by
            rw [add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt c₂.isLt, zero_add]
          rw [← h1, hcol_val, h2]
        have ht_ne : (e j₁).1.1 ≠ (e j₂).1.1 := fun ht_eq =>
          hts_ne (Prod.ext ht_eq hs_eq)
        have hcol_eq : col (e j₁).1.1 = col (e j₂).1.1 := by
          have h1 : col (e j₁).1.1 = c := (Finset.mem_filter.mp (hU_sub (e j₁).2)).2
          have h2 : col (e j₂).1.1 = c := (Finset.mem_filter.mp (hU_sub (e j₂).2)).2
          exact h1.trans h2.symm
        rcases Finset.mem_image.mp hr₁ with ⟨i₁, _, hr₁_eq⟩
        rcases Finset.mem_image.mp hr₂ with ⟨i₂, _, hr₂_eq⟩
        have hrow_val : (e j₁).1.1.val + (w i₁).val = (e j₂).1.1.val + (w i₂).val :=
          congrArg Fin.val (hr₁_eq.trans hr₂_eq.symm)
        exact hcol (e j₁).1.1 (e j₂).1.1 hcol_eq ht_ne ⟨i₁, i₂, hrow_val⟩
      have hdep : ∀ (j : Fin m) (x y : Fin (k + T) × Fin (S * W) → Bool),
          (∀ rc ∈ coordOf j, x rc = y rc) →
          (¬ GoodStripTest (fun r c => x (r, c)) w (e j).1.1 (e j).1.2 ↔
           ¬ GoodStripTest (fun r c => y (r, c)) w (e j).1.1 (e j).1.2) := by
        intro j x y hxy
        have hgp : ∀ (c0 : ℕ) (hc0 : c0 ≤ W),
            greedyProg (matStrip (fun r c => x (r, c)) (e j).1.2) (shiftRow w (e j).1.1) c0 hc0 =
            greedyProg (matStrip (fun r c => y (r, c)) (e j).1.2) (shiftRow w (e j).1.1) c0 hc0 := by
          intro c0
          induction c0 with
          | zero => intro _; rfl
          | succ c0 ih =>
            intro hc0
            have hih := ih (Nat.le_of_succ_le hc0)
            dsimp only [greedyProg]
            rw [hih]
            by_cases hp :
                greedyProg (matStrip (fun r c => y (r, c)) (e j).1.2)
                  (shiftRow w (e j).1.1) c0 (Nat.le_of_succ_le hc0) < L.val + 1
            · rw [dif_pos hp, dif_pos hp]
              have hrc_mem : (shiftRow w (e j).1.1 ⟨_, hp⟩,
                  (⟨(e j).1.2.val * W + c0, by
                    have hs : (e j).1.2.val + 1 ≤ S := (e j).1.2.isLt
                    have hmul : ((e j).1.2.val + 1) * W ≤ S * W := Nat.mul_le_mul_right W hs
                    linarith⟩ : Fin (S * W))) ∈ coordOf j := by
                refine Finset.mem_product.mpr ⟨?_, ?_⟩
                · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
                · exact Finset.mem_image.mpr ⟨⟨c0, hc0⟩, Finset.mem_univ _, rfl⟩
              have heq_bit :
                  matStrip (fun r c => x (r, c)) (e j).1.2
                    (shiftRow w (e j).1.1 ⟨_, hp⟩) ⟨c0, hc0⟩ =
                  matStrip (fun r c => y (r, c)) (e j).1.2
                    (shiftRow w (e j).1.1 ⟨_, hp⟩) ⟨c0, hc0⟩ :=
                hxy _ hrc_mem
              rw [heq_bit]
            · rw [dif_neg hp, dif_neg hp]
        unfold GoodStripTest
        rw [hgp W le_rfl]
      have hrew :
          (∑ x : Fin (k + T) × Fin (S * W) → Bool,
            if (∀ ts ∈ U, ¬ GoodStripTest (fun r c => x (r, c)) w ts.1 ts.2)
            then bernWeight p x else 0) =
          (∑ x : Fin (k + T) × Fin (S * W) → Bool,
            if (∀ j : Fin m, ¬ GoodStripTest (fun r c => x (r, c)) w (e j).1.1 (e j).1.2)
            then bernWeight p x else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : (∀ ts ∈ U, ¬ GoodStripTest (fun r c => x (r, c)) w ts.1 ts.2) ↔
            (∀ j : Fin m, ¬ GoodStripTest (fun r c => x (r, c)) w (e j).1.1 (e j).1.2) :=
          ⟨fun h j => h (e j).1 (e j).2,
           fun h ts hts => by
             have := h (e.symm ⟨ts, hts⟩)
             simpa [e.apply_symm_apply] using this⟩
        by_cases hx : ∀ ts ∈ U, ¬ GoodStripTest (fun r c => x (r, c)) w ts.1 ts.2
        · rw [if_pos hx, if_pos (hiff.mp hx)]
        · rw [if_neg hx, if_neg (mt hiff.mpr hx)]
      rw [hrew, probBern_forall_disjoint p m coordOf
        (fun j x => ¬ GoodStripTest (fun r c => x (r, c)) w (e j).1.1 (e j).1.2) hdisj hdep]
      calc
        ∏ j : Fin m, (∑ x : Fin (k + T) × Fin (S * W) → Bool,
            if ¬ GoodStripTest (fun r c => x (r, c)) w (e j).1.1 (e j).1.2
            then bernWeight p x else 0)
            ≤ ∏ _j : Fin m, q :=
              Finset.prod_le_prod
                (fun j _ => Finset.sum_nonneg fun x _ => by
                  by_cases h : ¬ GoodStripTest (fun r c => x (r, c)) w (e j).1.1 (e j).1.2
                  · rw [if_pos h]; exact bernWeight_nonneg hp0 hp1 x
                  · rw [if_neg h])
                (fun j _ => hsingle (e j).1.1 (e j).1.2)
        _ = q ^ m := by simp
    have hcard_le : ((classPairs c).powersetCard m).card ≤ (T * S) ^ m := by
      rw [Finset.card_powersetCard]
      have hc_le : (classPairs c).card ≤ T * S := by
        calc
          (classPairs c).card ≤ (Finset.univ : Finset (Fin T × Fin S)).card :=
            Finset.card_le_card (Finset.subset_univ _)
          _ = T * S := by simp
      calc
        (classPairs c).card.choose m ≤ (T * S).choose m := Nat.choose_le_choose m hc_le
        _ ≤ (T * S).descFactorial m := by
              rw [Nat.choose_eq_descFactorial_div_factorial]
              exact Nat.div_le_self _ _
        _ ≤ (T * S) ^ m := Nat.descFactorial_le_pow _ _
    calc
      (∑ x : Fin (k + T) × Fin (S * W) → Bool,
          if (∃ U ∈ (classPairs c).powersetCard m,
            ∀ ts ∈ U, ¬ GoodStripTest (fun r c => x (r, c)) w ts.1 ts.2)
          then bernWeight p x else 0)
          ≤ ∑ U ∈ (classPairs c).powersetCard m,
              (∑ x : Fin (k + T) × Fin (S * W) → Bool,
                if (∀ ts ∈ U, ¬ GoodStripTest (fun r c => x (r, c)) w ts.1 ts.2)
                then bernWeight p x else 0) := hu
      _ ≤ ∑ _U ∈ (classPairs c).powersetCard m, q ^ m := Finset.sum_le_sum hU_bound
      _ = (((classPairs c).powersetCard m).card : ℝ) * q ^ m := by simp
      _ ≤ ((T * S : ℕ) : ℝ) ^ m * q ^ m := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 m)
            exact_mod_cast hcard_le
  calc
    (∑ x : Fin (k + T) × Fin (S * W) → Bool,
        if M_bad ≤ (BadStripTests (fun r c => x (r, c)) w).card then bernWeight p x else 0)
        ≤ ∑ c : Fin (b * b),
            (∑ x : Fin (k + T) × Fin (S * W) → Bool,
              if (∃ U ∈ (classPairs c).powersetCard m,
                ∀ ts ∈ U, ¬ GoodStripTest (fun r c => x (r, c)) w ts.1 ts.2)
              then bernWeight p x else 0) := h1
    _ ≤ ∑ _c : Fin (b * b), (((T * S : ℕ) : ℝ) ^ m * q ^ m) :=
          Finset.sum_le_sum fun c _ => h2 c
    _ = ((b * b : ℕ) : ℝ) * (((T * S : ℕ) : ℝ) ^ m * q ^ m) := by simp

/-- Weighted Bernoulli(`p`) Chen-Wang universality lower bound: under the parameter inequalities
below, `1 - 1 / k ≤ probBernMatrixUniversal k (k + T) (S * W) p`. -/
private lemma one_sub_inv_le_probBernMatrixUniversal
    {k b r T S W M_bad m : ℕ} {p α : ℝ}
    (hk1 : 1 ≤ k) (hb2 : 2 ≤ b) (hb_le_k : b ≤ k) (hr_pos : 0 < r) (hkr : k ≤ r * b)
    (hT : 0 < T) (hrS : r < S) (hW : 0 < W) (hm : 0 < m)
    (hM : r * M_bad ≤ T * (S - r))
    (hbm : (b * b) * m ≤ M_bad)
    (hTS : T * S ≤ k ^ 3)
    (hm_exp : b + 4 ≤ 5 * m)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hα : 0 < α)
    (hsingle_exp : Real.exp (α * (b : ℝ) - (W : ℝ) * p * (1 - Real.exp (-α))) ≤ 1 / (k : ℝ) ^ 8) :
    1 - 1 / (k : ℝ) ≤ probBernMatrixUniversal k (k + T) (S * W) p := by
  classical
  have hb_pos : 0 < b := by omega
  have hS_pos : 0 < S := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  let MatIdx := Fin (k + T) × Fin (S * W)
  have hfail_le :
      (∑ x : MatIdx → Bool,
        if ¬ MatrixUniversal k (k + T) (S * W) (fun r c => x (r, c))
        then bernWeight p x else 0) ≤ 1 / (k : ℝ) := by
    let TupIdx := Σ L : Fin b, (Fin (L.val + 1) → Fin k)
    have hcov : ∀ x : MatIdx → Bool,
        ¬ MatrixUniversal k (k + T) (S * W) (fun r c => x (r, c)) →
        ∃ tw ∈ (Finset.univ : Finset TupIdx),
          M_bad ≤ (BadStripTests (fun r c => x (r, c)) tw.2).card := by
      intro x hnot
      by_contra hall
      push Not at hall
      exact hnot (matrixUniversal_of_bad_lt hb_pos hr_pos hkr hT hrS hM (fun r c => x (r, c))
        fun L w => hall ⟨L, w⟩ (Finset.mem_univ _))
    have hu := probBern_union_le hp0 hp1 (Finset.univ : Finset TupIdx)
      (fun x => ¬ MatrixUniversal k (k + T) (S * W) (fun r c => x (r, c)))
      (fun tw x => M_bad ≤ (BadStripTests (fun r c => x (r, c)) tw.2).card)
      hcov
    have hstep1 :
        (∑ tw : TupIdx, ∑ x : MatIdx → Bool,
          if M_bad ≤ (BadStripTests (fun r c => x (r, c)) tw.2).card
          then bernWeight p x else 0) ≤
        (b : ℝ) ^ 3 * (k : ℝ) ^ b * (((k : ℝ) ^ 3) ^ m * (1 / (k : ℝ) ^ 8) ^ m) := by
      rw [Fintype.sum_sigma]
      have hTS_R : ((T * S : ℕ) : ℝ) ^ m ≤ ((k : ℝ) ^ 3) ^ m := by
        refine pow_le_pow_left₀ (by positivity) ?_ m
        exact_mod_cast hTS
      calc
        ∑ L : Fin b, ∑ w : Fin (L.val + 1) → Fin k,
            (∑ x : MatIdx → Bool,
              if M_bad ≤ (BadStripTests (fun r c => x (r, c)) w).card
              then bernWeight p x else 0)
            ≤ ∑ L : Fin b, ∑ _w : Fin (L.val + 1) → Fin k,
                (((b * b : ℕ) : ℝ) * (((T * S : ℕ) : ℝ) ^ m * (1 / (k : ℝ) ^ 8) ^ m)) :=
              Finset.sum_le_sum fun L _ => Finset.sum_le_sum fun w _ =>
                probBern_tuple_bad_ge_le hb_pos hT hS_pos hW hm hbm hp0 hp1 (by positivity) L w
                  (fun t s => (probBern_single_strip_bad_le hT L.isLt w t s hp0 hp1 hα).trans hsingle_exp)
        _ ≤ ∑ L : Fin b, ∑ _w : Fin (L.val + 1) → Fin k,
                (((b * b : ℕ) : ℝ) * (((k : ℝ) ^ 3) ^ m * (1 / (k : ℝ) ^ 8) ^ m)) :=
              Finset.sum_le_sum fun L _ => Finset.sum_le_sum fun _ _ =>
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hTS_R (by positivity)) (by positivity)
        _ ≤ ∑ _L : Fin b, (k : ℝ) ^ b *
              (((b * b : ℕ) : ℝ) * (((k : ℝ) ^ 3) ^ m * (1 / (k : ℝ) ^ 8) ^ m)) := by
              refine Finset.sum_le_sum fun L _ => ?_
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
                Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact pow_le_pow_right₀ (by exact_mod_cast hk1) L.isLt
        _ = (b : ℝ) ^ 3 * (k : ℝ) ^ b * (((k : ℝ) ^ 3) ^ m * (1 / (k : ℝ) ^ 8) ^ m) := by
              simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
              ring
    have hstep2 :
        (b : ℝ) ^ 3 * (k : ℝ) ^ b * (((k : ℝ) ^ 3) ^ m * (1 / (k : ℝ) ^ 8) ^ m) ≤ 1 / (k : ℝ) := by
      have hsimp :
          ((k : ℝ) ^ 3) ^ m * (1 / (k : ℝ) ^ 8) ^ m = 1 / (k : ℝ) ^ (5 * m) := by
        rw [one_div_pow, ← pow_mul, ← pow_mul, mul_one_div,
          show 8 * m = 3 * m + 5 * m by ring, pow_add,
          div_mul_eq_div_div, div_self (pow_ne_zero _ hk_pos.ne')]
      rw [hsimp]
      have hbR : (b : ℝ) ≤ (k : ℝ) := by exact_mod_cast hb_le_k
      have hb3 : (b : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hbR 3
      have hpow_ge : (k : ℝ) ^ (b + 4) ≤ (k : ℝ) ^ (5 * m) :=
        pow_le_pow_right₀ (by exact_mod_cast hk1) hm_exp
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hk_pos, one_mul]
      calc
        (b : ℝ) ^ 3 * (k : ℝ) ^ b * (k : ℝ)
            ≤ (k : ℝ) ^ 3 * (k : ℝ) ^ b * (k : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hb3 (pow_nonneg hk_pos.le b)) hk_pos.le
        _ = (k : ℝ) ^ (b + 4) := by rw [pow_add]; ring
        _ ≤ (k : ℝ) ^ (5 * m) := hpow_ge
    exact hu.trans (hstep1.trans hstep2)
  have hsum_one :
      probBernMatrixUniversal k (k + T) (S * W) p +
      (∑ x : MatIdx → Bool,
        if ¬ MatrixUniversal k (k + T) (S * W) (fun r c => x (r, c))
        then bernWeight p x else 0) = 1 := by
    unfold probBernMatrixUniversal
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ x : MatIdx → Bool,
        (if @decide (MatrixUniversal k (k + T) (S * W) (fun r c => x (r, c)))
            (Classical.propDecidable _) = true then bernWeight p x else 0) +
        (if ¬ MatrixUniversal k (k + T) (S * W) (fun r c => x (r, c))
            then bernWeight p x else 0) = bernWeight p x := by
      intro x
      by_cases h : MatrixUniversal k (k + T) (S * W) (fun r c => x (r, c))
      · simp [h]
      · simp [h]
    rw [Finset.sum_congr rfl fun x _ => hpt x, sum_bernWeight]
  linarith

end WeightedChenWang

/-! ## Section 5: Parameter Assembly for Every `3 < ε` and Main Theorem -/

section ParameterAssembly

private lemma sub_exp_neg_ge {x : ℝ} (hx : 0 ≤ x) :
    x / (1 + x) ≤ 1 - Real.exp (-x) := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hpos : 0 < 1 + x := by linarith
  have hinv : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos h1
  have hEq : 1 - (1 + x)⁻¹ = x / (1 + x) := by
    field_simp [hpos.ne']
    ring
  linarith

private lemma exp_sub_one_le_quad {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ x + 2 * x ^ 2 := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  have hexp_le : Real.exp x ≤ (1 - x)⁻¹ := by
    have hinv : (Real.exp (-x))⁻¹ ≤ (1 - x)⁻¹ := inv_anti₀ hpos h1
    rw [Real.exp_neg, inv_inv] at hinv
    exact hinv
  have hquad : (1 - x)⁻¹ - 1 ≤ x + 2 * x ^ 2 := by
    have hEq : (1 - x)⁻¹ - 1 = x / (1 - x) := by
      field_simp [hpos.ne']
      ring
    rw [hEq, div_le_iff₀ hpos]
    nlinarith only [hx1, sq_nonneg x]
  linarith

private lemma bernoulli_pow_ge {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N : ℕ) :
    1 - (N : ℝ) * x ≤ (1 - x) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1x : 0 ≤ 1 - x := by linarith
    have hmul : (1 - (N : ℝ) * x) * (1 - x) ≤ (1 - x) ^ N * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hNx : 0 ≤ (N : ℝ) * x ^ 2 := by positivity
    nlinarith only [hmul, hNx]

private lemma log_le_four_fourth_root {k : ℕ} (hk : 1 ≤ k) :
    Real.log (k : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (k : ℝ)) := by
  let u : ℝ := Real.sqrt (Real.sqrt (k : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hk_pos)
  have hu4 : u ^ 4 = (k : ℝ) := by
    have h1 : u ^ 2 = Real.sqrt (k : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
    calc
      u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (k : ℝ)) ^ 2 := by rw [h1]
      _ = (k : ℝ) := h2
  have hlog : Real.log (k : ℝ) = 4 * Real.log u := by
    rw [← hu4, Real.log_pow]
    norm_num
  have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
  linarith

private lemma poly_area_le {δ c : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 20)
    (hδ_c : 1 + 20 * δ ≤ c) :
    (1 + δ) * (1 + 2 * δ) ^ 2 * (1 + 3 * δ) * (1 + δ / 4) ≤ (1 - δ) * c := by
  have h1 : (1 + δ) * (1 + δ / 4) ≤ 1 + 2 * δ := by nlinarith only [hδ_pos, hδ_le]
  have h2 : (1 + 2 * δ) ^ 2 ≤ 1 + 5 * δ := by nlinarith only [hδ_pos, hδ_le]
  have h3 : (1 + 2 * δ) * (1 + 5 * δ) ≤ 1 + 8 * δ := by nlinarith only [hδ_pos, hδ_le]
  have h4 : (1 + 8 * δ) * (1 + 3 * δ) ≤ 1 + 13 * δ := by nlinarith only [hδ_pos, hδ_le]
  have h5 : (1 + δ) * (1 + 2 * δ) ^ 2 * (1 + 3 * δ) * (1 + δ / 4) ≤
      (1 + 2 * δ) * (1 + 5 * δ) * (1 + 3 * δ) := by
    have ha : ((1 + δ) * (1 + δ / 4)) * (1 + 2 * δ) ^ 2 ≤ (1 + 2 * δ) * (1 + 5 * δ) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have hb := mul_le_mul_of_nonneg_right ha (show 0 ≤ 1 + 3 * δ by linarith)
    linarith
  have h6 : (1 + 2 * δ) * (1 + 5 * δ) * (1 + 3 * δ) ≤ 1 + 13 * δ :=
    (mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1 + 3 * δ by linarith)).trans h4
  have h7 : 1 + 13 * δ ≤ (1 - δ) * (1 + 20 * δ) := by nlinarith only [hδ_pos, hδ_le]
  have h8 : (1 - δ) * (1 + 20 * δ) ≤ (1 - δ) * c :=
    mul_le_mul_of_nonneg_left hδ_c (by linarith)
  linarith

private lemma single_strip_exp_bound {δ p0 p W b k : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 20) (hp0_pos : 0 < p0)
    (hb_pos : 0 < b) (hk_pos : 0 < k)
    (hb_log : (64 / δ ^ 2) * Real.log k ≤ b)
    (hW_ge : (1 + 2 * δ) * b / p0 ≤ W)
    (hp_ge : (1 - δ / 4) * p0 ≤ p) :
    Real.exp ((δ / 2) * b - W * p * (1 - Real.exp (-(δ / 2)))) ≤ 1 / k ^ 8 := by
  have hWp : (1 + δ) * b ≤ W * p := by
    have hW_nn : 0 ≤ W :=
      (div_nonneg (mul_nonneg (by linarith) hb_pos.le) hp0_pos.le).trans hW_ge
    have hmul : ((1 + 2 * δ) * b / p0) * ((1 - δ / 4) * p0) ≤ W * p :=
      mul_le_mul hW_ge hp_ge (mul_nonneg (by linarith) hp0_pos.le) hW_nn
    have hsimp : ((1 + 2 * δ) * b / p0) * ((1 - δ / 4) * p0) =
        (1 + 2 * δ) * (1 - δ / 4) * b := by
      field_simp [hp0_pos.ne']
    rw [hsimp] at hmul
    have hcoef : 1 + δ ≤ (1 + 2 * δ) * (1 - δ / 4) := by nlinarith only [hδ_pos, hδ_le]
    have hmul2 : (1 + δ) * b ≤ (1 + 2 * δ) * (1 - δ / 4) * b :=
      mul_le_mul_of_nonneg_right hcoef hb_pos.le
    linarith
  have h1exp : (δ / 2) / (1 + δ / 2) ≤ 1 - Real.exp (-(δ / 2)) :=
    sub_exp_neg_ge (by linarith)
  have hprod_ge : (1 + δ) * b * ((δ / 2) / (1 + δ / 2)) ≤
      W * p * (1 - Real.exp (-(δ / 2))) :=
    mul_le_mul hWp h1exp (by positivity) (by nlinarith only [hWp, hδ_pos, hb_pos])
  have hexp_le : (δ / 2) * b - W * p * (1 - Real.exp (-(δ / 2))) ≤ -(8 : ℝ) * Real.log k := by
    have h1 : (δ / 2) * b - (1 + δ) * b * ((δ / 2) / (1 + δ / 2)) =
        -(δ ^ 2 / (4 * (1 + δ / 2))) * b := by
      have hne : (1 + δ / 2 : ℝ) ≠ 0 := by linarith
      field_simp [hne]
      ring
    have h2 : δ ^ 2 / 8 ≤ δ ^ 2 / (4 * (1 + δ / 2)) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith only [hδ_le, sq_nonneg δ]
    have h3 : -(δ ^ 2 / (4 * (1 + δ / 2))) * b ≤ -(δ ^ 2 / 8) * b := by
      nlinarith only [h2, hb_pos]
    have h4 : -(δ ^ 2 / 8) * b ≤ -(8 : ℝ) * Real.log k := by
      have hm := mul_le_mul_of_nonneg_left hb_log (show 0 ≤ δ ^ 2 / 8 by positivity)
      have hEq : (δ ^ 2 / 8) * ((64 / δ ^ 2) * Real.log k) = 8 * Real.log k := by
        field_simp [hδ_pos.ne']
        ring
      linarith
    linarith
  calc
    Real.exp ((δ / 2) * b - W * p * (1 - Real.exp (-(δ / 2))))
        ≤ Real.exp (-(8 : ℝ) * Real.log k) := Real.exp_le_exp.mpr hexp_le
    _ = 1 / k ^ 8 := by
          rw [neg_mul, Real.exp_neg, one_div]
          congr 1
          rw [show (8 : ℝ) * Real.log k = ((8 : ℕ) : ℝ) * Real.log k by norm_num,
            Real.exp_nat_mul, Real.exp_log hk_pos]

private lemma zpow_lower_bound {Z δ n k : ℝ} {N : ℕ}
    (hδ_pos : 0 < δ) (hn_pos : 0 < n) (hk_pos : 0 < k) (hn_ge_k : k ≤ n)
    (hZ_pos : 0 < Z) (hZ_le_1 : Z ≤ 1)
    (h1subZ : 1 - Z ≤ 2 / n ^ 2)
    (harea : δ * (N : ℝ) ≤ (1 - δ) * n) :
    1 - 2 / (δ * k) ≤ Z ^ N := by
  have hx0 : 0 ≤ 1 - Z := by linarith
  have hx1 : 1 - Z ≤ 1 := by linarith
  have hbernZ : 1 - (N : ℝ) * (1 - Z) ≤ Z ^ N := by
    have h := bernoulli_pow_ge hx0 hx1 N
    rw [sub_sub_cancel] at h
    exact h
  have hN_le : (N : ℝ) ≤ n / δ := by
    rw [le_div_iff₀ hδ_pos]
    nlinarith only [harea, hδ_pos, hn_pos]
  have herr_le : (N : ℝ) * (1 - Z) ≤ 2 / (δ * k) := by
    have h1 : (N : ℝ) * (1 - Z) ≤ (n / δ) * (2 / n ^ 2) :=
      mul_le_mul hN_le h1subZ hx0 (by positivity)
    have h2 : (n / δ) * (2 / n ^ 2) = 2 / (δ * n) := by
      field_simp [hδ_pos.ne', hn_pos.ne']
    have h3 : 2 / (δ * n) ≤ 2 / (δ * k) := by
      rw [div_le_div_iff₀ (mul_pos hδ_pos hn_pos) (mul_pos hδ_pos hk_pos)]
      nlinarith only [hδ_pos, hn_ge_k]
    linarith
  linarith

/-- Combine Poissonization, tail Chernoff, truncation error, and weighted Chen-Wang bounds
for any concrete grid parameters `(b, r, T, S, W, M_bad, m)`. -/
private lemma poisson_grid_combine
    {k n b r T S W M_bad m : ℕ} {δ p0 : ℝ}
    (hk_ge_1 : 1 ≤ k) (hn_ge_1 : 1 ≤ n) (hn_ge_k : (k : ℝ) ≤ (n : ℝ))
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 20)
    (hp0_def : p0 = 1 - Real.exp (-δ))
    (hp0_ge : δ / (1 + δ) ≤ p0)
    (hk_ge_16_inv : 16 / δ ^ 2 ≤ (k : ℝ))
    (hb2 : 2 ≤ b) (hb_le_k : b ≤ k) (hr_pos : 0 < r) (hkr : k ≤ r * b)
    (hT_pos : 0 < T) (hrS : r < S) (hW_pos : 0 < W) (hm_pos : 0 < m)
    (hM_ineq : r * M_bad ≤ T * (S - r))
    (hbm : (b * b) * m ≤ M_bad)
    (hTS : T * S ≤ k ^ 3)
    (hm_exp : b + 4 ≤ 5 * m)
    (hb_log : (64 / δ ^ 2) * Real.log (k : ℝ) ≤ (b : ℝ))
    (hW_ge : (1 + 2 * δ) * (b : ℝ) / p0 ≤ (W : ℝ))
    (harea : δ * (((k + T) * (S * W) : ℕ) : ℝ) ≤ (1 - δ) * (n : ℝ)) :
    (1 - 2 / (δ * (k : ℝ))) * (1 - 1 / (k : ℝ)) - Real.exp (-(δ ^ 2 / 8) * (k : ℝ)) ≤
      probUniversal k n := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge_1
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge_1
  have hb_pos : 0 < b := by omega
  have hS_pos : 0 < S := by omega
  have hR_pos : 0 < k + T := by omega
  have hC_pos : 0 < S * W := Nat.mul_pos hS_pos hW_pos
  have hlam1 : δ ≤ 1 := by linarith
  have hp0_pos : 0 < p0 := lt_of_lt_of_le (div_pos hδ_pos (by linarith)) hp0_ge
  let α : ℝ := δ / 2
  have hα_pos : 0 < α := by dsimp [α]; linarith
  let θ : ℝ := δ / 4
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith
  have hθ_half : θ ≤ 1 / 2 := by dsimp [θ]; linarith
  let Z : ℝ := poisZ δ n
  let p : ℝ := (Z - Real.exp (-δ)) / Z
  have hZ_le_1 : Z ≤ 1 := poisZ_le_one hδ_pos.le n
  have hZ_pos : 0 < Z := poisZ_pos hδ_pos.le n
  have h1subZ : 1 - Z ≤ 2 / ((n : ℝ) ^ 2) := one_sub_poisZ_le hδ_pos hlam1 hn_ge_1
  have h2n2_le : 2 / ((n : ℝ) ^ 2) ≤ (δ / 4) * p0 := by
    have hp0_ge_half : δ / 2 ≤ p0 := by
      have : δ / 2 ≤ δ / (1 + δ) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        nlinarith only [hδ_pos, hδ_le]
      linarith
    have h2n2_le_d28 : 2 / ((n : ℝ) ^ 2) ≤ δ ^ 2 / 8 := by
      have hn_ge_16 : 16 / δ ^ 2 ≤ (n : ℝ) := hk_ge_16_inv.trans hn_ge_k
      have hn2_ge : 16 / δ ^ 2 ≤ (n : ℝ) ^ 2 := by
        have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_1
        nlinarith only [hn_ge_16, hn1R]
      rw [div_le_div_iff₀ (pow_pos hn_pos 2) (by norm_num)]
      have h16 : 16 ≤ (n : ℝ) ^ 2 * δ ^ 2 := (div_le_iff₀ (pow_pos hδ_pos 2)).mp hn2_ge
      linarith
    nlinarith only [hp0_ge_half, h2n2_le_d28, hδ_pos]
  have hp_ge : (1 - δ / 4) * p0 ≤ p := by
    have hnum : (1 - δ / 4) * p0 ≤ Z - Real.exp (-δ) := by
      rw [hp0_def] at h2n2_le ⊢
      linarith only [h1subZ, h2n2_le]
    have hdiv : Z - Real.exp (-δ) ≤ (Z - Real.exp (-δ)) / Z := by
      rw [le_div_iff₀ hZ_pos]
      have hnn : 0 ≤ Z - Real.exp (-δ) := by nlinarith only [hnum, hp0_pos, hδ_le]
      nlinarith only [hZ_le_1, hnn]
    exact hnum.trans hdiv
  have hp0_nn : 0 ≤ p := by nlinarith only [hp_ge, hp0_pos, hδ_le]
  have hp_le_1 : p ≤ 1 := by
    dsimp [p]
    rw [div_le_one hZ_pos]
    linarith [Real.exp_pos (-δ)]
  have hsingle_exp :
      Real.exp (α * (b : ℝ) - (W : ℝ) * p * (1 - Real.exp (-α))) ≤ 1 / (k : ℝ) ^ 8 :=
    single_strip_exp_bound hδ_pos hδ_le hp0_pos (by exact_mod_cast hb_pos) hk_pos hb_log hW_ge hp_ge
  have hbern := one_sub_inv_le_probBernMatrixUniversal
    hk_ge_1 hb2 hb_le_k hr_pos hkr hT_pos hrS hW_pos hm_pos hM_ineq hbm hTS hm_exp
    hp0_nn hp_le_1 hα_pos hsingle_exp
  have htail_le :
      (∑ f ∈ Finset.univ.filter (fun f : (Fin (k + T) × Fin (S * W)) → Fin (n + 1) =>
          n < ∑ i : Fin (k + T) × Fin (S * W), (f i).val),
        ∏ i : Fin (k + T) × Fin (S * W), poisWt δ (f i)) ≤
        Real.exp (-(δ ^ 2 / 8) * (k : ℝ)) := by
    have htc := tail_chernoff_bound (I := Fin (k + T) × Fin (S * W)) n hδ_pos hθ_pos
    have hcard : (Fintype.card (Fin (k + T) × Fin (S * W)) : ℝ) =
        (((k + T) * (S * W) : ℕ) : ℝ) := by
      simp [Nat.cast_mul]
    rw [hcard] at htc
    refine htc.trans (Real.exp_le_exp.mpr ?_)
    have hexpθ : Real.exp θ - 1 ≤ θ + 2 * θ ^ 2 := exp_sub_one_le_quad hθ_pos.le hθ_half
    have hexp_nn : 0 ≤ Real.exp θ - 1 := by linarith [Real.add_one_le_exp θ]
    have h1 : (((k + T) * (S * W) : ℕ) : ℝ) * δ * (Real.exp θ - 1) ≤
        ((1 - δ) * (n : ℝ)) * (θ + 2 * θ ^ 2) := by
      have ha : (((k + T) * (S * W) : ℕ) : ℝ) * δ ≤ (1 - δ) * (n : ℝ) := by linarith only [harea]
      exact mul_le_mul ha hexpθ hexp_nn (by nlinarith only [hδ_le, hn_pos])
    have h2 : ((1 - δ) * (n : ℝ)) * (θ + 2 * θ ^ 2) - θ * (n : ℝ) ≤ -(δ ^ 2 / 8) * (n : ℝ) := by
      dsimp [θ]
      have hcoef : (1 - δ) * (δ / 4 + 2 * (δ / 4) ^ 2) - δ / 4 ≤ -(δ ^ 2 / 8) := by
        nlinarith only [hδ_pos, hδ_le]
      have hmul := mul_le_mul_of_nonneg_right hcoef hn_pos.le
      linarith only [hmul]
    have h3 : -(δ ^ 2 / 8) * (n : ℝ) ≤ -(δ ^ 2 / 8) * (k : ℝ) := by
      nlinarith only [hn_ge_k, sq_nonneg δ]
    linarith only [h1, h2, h3]
  have hZpow : 1 - 2 / (δ * (k : ℝ)) ≤ Z ^ ((k + T) * (S * W)) :=
    zpow_lower_bound hδ_pos hn_pos hk_pos hn_ge_k hZ_pos hZ_le_1 h1subZ harea
  have hpois := poisson_lower_bound k n (k + T) (S * W) hR_pos hC_pos hδ_pos
  dsimp only at hpois
  have h2_nn : 0 ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one hk_pos]
    exact hk1R
  have hmul_lb : (1 - 2 / (δ * (k : ℝ))) * (1 - 1 / (k : ℝ)) ≤
      Z ^ ((k + T) * (S * W)) * probBernMatrixUniversal k (k + T) (S * W) p :=
    mul_le_mul hZpow hbern h2_nn (pow_nonneg hZ_pos.le _)
  linarith only [hpois, hmul_lb, htail_le]

/-- Quantitative lower bound on `probUniversal k (length ε k)` for all sufficiently large `k`. -/
private lemma probUniversal_large_k_lower_bound
    {ε c δ A U₀ : ℝ} {k : ℕ}
    (hc : 1 < c) (hc_def : c = (1 + ε) / 4)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 20) (hδ_c : 1 + 20 * δ ≤ c)
    (hA_def : A = 2 + 256 / δ ^ 2) (hA_ge : 2 ≤ A)
    (hU₀_ge_A : 16 * A ^ 3 / δ ^ 2 ≤ U₀) (hU₀_ge_16 : 16 / δ ^ 2 ≤ U₀) (hU₀_ge_100 : 100 ≤ U₀)
    (hk_ge_1 : 1 ≤ k) (hk_ge_U4 : U₀ ^ 4 ≤ (k : ℝ)) :
    (1 - 2 / (δ * (k : ℝ))) * (1 - 1 / (k : ℝ)) - Real.exp (-(δ ^ 2 / 8) * (k : ℝ)) ≤
      probUniversal k (length ε k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge_1
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_1
  let p0 : ℝ := 1 - Real.exp (-δ)
  have hp0_ge : δ / (1 + δ) ≤ p0 := sub_exp_neg_ge hδ_pos.le
  have hp0_pos : 0 < p0 := lt_of_lt_of_le (div_pos hδ_pos (by linarith)) hp0_ge
  have hp0_le : p0 ≤ δ := by
    have h1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
    dsimp [p0]; linarith
  have hlam_div_p0 : δ / p0 ≤ 1 + δ := by
    rw [div_le_iff₀ hp0_pos]
    have h1 : δ ≤ p0 * (1 + δ) := (div_le_iff₀ (by linarith : (0 : ℝ) < 1 + δ)).mp hp0_ge
    linarith
  -- Fourth root u of k
  let u : ℝ := Real.sqrt (Real.sqrt (k : ℝ))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hk_pos)
  have hu4 : u ^ 4 = (k : ℝ) := by
    have h1 : u ^ 2 = Real.sqrt (k : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
    calc
      u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (k : ℝ)) ^ 2 := by rw [h1]
      _ = (k : ℝ) := h2
  have hu_ge_U₀ : U₀ ≤ u := by
    by_contra hlt
    push Not at hlt
    have hu2 : u ^ 2 < U₀ ^ 2 := by nlinarith only [hu_pos, hlt]
    have h4 : u ^ 4 < U₀ ^ 4 := by nlinarith only [hu2, sq_nonneg u, sq_nonneg U₀]
    linarith
  have hu_ge_100 : 100 ≤ u := hU₀_ge_100.trans hu_ge_U₀
  have hk_ge_u : u ≤ (k : ℝ) := by
    have hu3 : 1 ≤ u ^ 3 := by nlinarith only [hu_ge_100, sq_nonneg u]
    nlinarith only [hu4, hu_pos, hu3]
  have hk_ge_16_inv : 16 / δ ^ 2 ≤ (k : ℝ) := (hU₀_ge_16.trans hu_ge_U₀).trans hk_ge_u
  -- Length n
  let n : ℕ := length ε k
  have hn_ge_ck2 : c * (k : ℝ) ^ 2 ≤ (n : ℝ) := by
    dsimp [n, length]
    rw [hc_def]
    have hEq : (1 + ε) / 4 * (k : ℝ) ^ 2 = (1 + ε) * (k : ℝ) ^ 2 / 4 := by ring
    rw [hEq]
    exact Nat.le_ceil _
  have hn_ge_k2 : (k : ℝ) ^ 2 ≤ (n : ℝ) := by nlinarith only [hc, hn_ge_ck2, sq_nonneg (k : ℝ)]
  have hn_ge_k : (k : ℝ) ≤ (n : ℝ) := by nlinarith only [hk1R, hn_ge_k2]
  have hn_ge_1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := hk1R.trans hn_ge_k
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge_1
  -- Block size b
  let b : ℕ := max 2 ⌈(64 / δ ^ 2) * Real.log (k : ℝ)⌉₊
  have hb2 : 2 ≤ b := le_max_left _ _
  have hb_pos : 0 < b := by omega
  have hb_ge_2R : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
  have hb_sq_ge_4 : (4 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith only [hb_ge_2R]
  have hb_log : (64 / δ ^ 2) * Real.log (k : ℝ) ≤ (b : ℝ) := by
    have h1 : (⌈(64 / δ ^ 2) * Real.log (k : ℝ)⌉₊ : ℝ) ≤ (b : ℝ) :=
      Nat.cast_le.mpr (le_max_right 2 ⌈(64 / δ ^ 2) * Real.log (k : ℝ)⌉₊)
    exact (Nat.le_ceil _).trans h1
  have hb_le_Au : (b : ℝ) ≤ A * u := by
    rcases le_total 2 ⌈(64 / δ ^ 2) * Real.log (k : ℝ)⌉₊ with hge | hle
    · have hb_eq : b = ⌈(64 / δ ^ 2) * Real.log (k : ℝ)⌉₊ := max_eq_right hge
      rw [hb_eq]
      have hlog_nonneg : 0 ≤ (64 / δ ^ 2) * Real.log (k : ℝ) :=
        mul_nonneg (by positivity) (Real.log_nonneg hk1R)
      have hceil_lt : (⌈(64 / δ ^ 2) * Real.log (k : ℝ)⌉₊ : ℝ) <
          (64 / δ ^ 2) * Real.log (k : ℝ) + 1 := Nat.ceil_lt_add_one hlog_nonneg
      have hlog_u : Real.log (k : ℝ) ≤ 4 * u := log_le_four_fourth_root hk_ge_1
      have hmul : (64 / δ ^ 2) * Real.log (k : ℝ) ≤ (256 / δ ^ 2) * u := by
        have hEq : (64 / δ ^ 2) * (4 * u) = (256 / δ ^ 2) * u := by ring
        rw [← hEq]
        exact mul_le_mul_of_nonneg_left hlog_u (by positivity)
      rw [hA_def]
      nlinarith only [hceil_lt, hmul, hu_ge_100]
    · have hb_eq : b = 2 := max_eq_left hle
      rw [hb_eq]
      norm_num
      nlinarith only [hA_ge, hu_ge_100]
  have hb3_bound : 16 * (b : ℝ) ^ 3 ≤ δ ^ 2 * (k : ℝ) := by
    have hb3 : (b : ℝ) ^ 3 ≤ (A * u) ^ 3 := pow_le_pow_left₀ (by positivity) hb_le_Au 3
    have hU : 16 * A ^ 3 ≤ u * δ ^ 2 :=
      (div_le_iff₀ (pow_pos hδ_pos 2)).mp (hU₀_ge_A.trans hu_ge_U₀)
    have hmul : 16 * A ^ 3 * u ^ 3 ≤ u * δ ^ 2 * u ^ 3 :=
      mul_le_mul_of_nonneg_right hU (pow_nonneg hu_pos.le 3)
    have hEq1 : 16 * (A * u) ^ 3 = 16 * A ^ 3 * u ^ 3 := by ring
    have hEq2 : u * δ ^ 2 * u ^ 3 = δ ^ 2 * (k : ℝ) := by rw [← hu4]; ring
    linarith [show 16 * (b : ℝ) ^ 3 ≤ 16 * (A * u) ^ 3 by linarith]
  have hb_le_dk4 : (b : ℝ) ≤ (δ / 4) * (k : ℝ) := by
    have hb3_ge : 4 * (b : ℝ) ≤ (b : ℝ) ^ 3 := by nlinarith only [hb_sq_ge_4, hb_ge_2R]
    have hd2 : δ ^ 2 ≤ δ := by nlinarith only [hδ_pos, hδ_le]
    have h1 : 64 * (b : ℝ) ≤ δ * (k : ℝ) := by nlinarith only [hb3_ge, hb3_bound, hd2, hk_pos]
    linarith
  have hb_le_δk : (b : ℝ) ≤ δ * (k : ℝ) := by linarith [mul_nonneg hδ_pos.le hk_pos.le]
  have hb_le_k : b ≤ k := by
    have : (b : ℝ) ≤ (k : ℝ) := by nlinarith only [hb_le_δk, hδ_le, hk_pos]
    exact_mod_cast this
  -- Block count r, slack D, strips S, shifts T, rows R
  let r : ℕ := (k + b - 1) / b
  have hkr : k ≤ r * b := by
    dsimp [r]
    have hmod := Nat.div_add_mod (k + b - 1) b
    have hlt := Nat.mod_lt (k + b - 1) hb_pos
    rw [mul_comm] at hmod
    omega
  have hr_pos : 0 < r :=
    Nat.pos_of_ne_zero fun hr0 => by rw [hr0, zero_mul] at hkr; omega
  have hrb_upper : (r : ℝ) * (b : ℝ) ≤ (1 + δ / 4) * (k : ℝ) := by
    have hnat : r * b ≤ k + b - 1 := Nat.div_mul_le_self (k + b - 1) b
    have hnat2 : r * b ≤ k + b := by omega
    have hR : (r : ℝ) * (b : ℝ) ≤ (k : ℝ) + (b : ℝ) := by exact_mod_cast hnat2
    linarith
  have hδr_ge_1 : 1 ≤ δ * (r : ℝ) := by
    have hkrR : (k : ℝ) ≤ (r : ℝ) * (b : ℝ) := by exact_mod_cast hkr
    have hb_posR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
    nlinarith only [hkrR, hb_le_δk, hb_posR, hδ_pos]
  let D : ℕ := ⌈δ * (r : ℝ)⌉₊
  have hD_pos : 0 < D := Nat.ceil_pos.mpr (by positivity)
  have hD_ge : δ * (r : ℝ) ≤ (D : ℝ) := Nat.le_ceil _
  have hD_le : (D : ℝ) ≤ 2 * δ * (r : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ δ * (r : ℝ) by positivity)
    linarith
  let S : ℕ := r + D
  have hrS : r < S := by dsimp [S]; omega
  have hS_pos : 0 < S := by omega
  have hS_sub : S - r = D := by dsimp [S]; omega
  have hS_le : (S : ℝ) ≤ (1 + 2 * δ) * (r : ℝ) := by
    have : (S : ℝ) = (r : ℝ) + (D : ℝ) := by exact_mod_cast rfl
    linarith
  have hδk_ge_1 : 1 ≤ δ * (k : ℝ) := by linarith
  let T : ℕ := ⌈δ * (k : ℝ)⌉₊
  have hT_pos : 0 < T := Nat.ceil_pos.mpr (by positivity)
  have hT_ge : δ * (k : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
  have hT_le : (T : ℝ) ≤ 2 * δ * (k : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ δ * (k : ℝ) by positivity)
    linarith
  let R : ℕ := k + T
  have hR_pos : 0 < R := by omega
  have hR_le : (R : ℝ) ≤ (1 + 2 * δ) * (k : ℝ) := by
    have : (R : ℝ) = (k : ℝ) + (T : ℝ) := by exact_mod_cast rfl
    linarith
  -- M_bad and m
  let M_bad : ℕ := ⌈(δ ^ 2 / 2) * (k : ℝ)⌉₊
  have hM_ge : (δ ^ 2 / 2) * (k : ℝ) ≤ (M_bad : ℝ) := Nat.le_ceil _
  have hM_le : (M_bad : ℝ) ≤ δ ^ 2 * (k : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ (δ ^ 2 / 2) * (k : ℝ) by positivity)
    have hge1 : 1 ≤ (δ ^ 2 / 2) * (k : ℝ) := by
      have h8 : (8 : ℝ) ≤ (b : ℝ) ^ 3 := by nlinarith only [hb_sq_ge_4, hb_ge_2R]
      linarith
    linarith
  have hM_ineq : r * M_bad ≤ T * (S - r) := by
    rw [hS_sub]
    have hR_ineq : (r : ℝ) * (M_bad : ℝ) ≤ (T : ℝ) * (D : ℝ) := by
      have h1 : (r : ℝ) * (M_bad : ℝ) ≤ (r : ℝ) * (δ ^ 2 * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hM_le (by positivity)
      have h2 : (δ * (k : ℝ)) * (δ * (r : ℝ)) ≤ (T : ℝ) * (D : ℝ) :=
        mul_le_mul hT_ge hD_ge (by positivity) (by positivity)
      linarith
    exact_mod_cast hR_ineq
  let m : ℕ := b + 1
  have hm_pos : 0 < m := by omega
  have hm_exp : b + 4 ≤ 5 * m := by dsimp [m]; omega
  have hbm : (b * b) * m ≤ M_bad := by
    have hR_bm : (((b * b) * m : ℕ) : ℝ) ≤ (M_bad : ℝ) := by
      have hcast : (((b * b) * m : ℕ) : ℝ) = (b : ℝ) ^ 3 + (b : ℝ) ^ 2 := by
        dsimp [m]; push_cast; ring
      rw [hcast]
      have hsq_le : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 3 := by nlinarith only [hb_sq_ge_4, hb_ge_2R]
      linarith
    exact_mod_cast hR_bm
  have hTS : T * S ≤ k ^ 3 := by
    have hr_le_k : (r : ℝ) ≤ (k : ℝ) := by
      have h2r : (r : ℝ) * 2 ≤ (r : ℝ) * (b : ℝ) :=
        mul_le_mul_of_nonneg_left hb_ge_2R (by positivity)
      nlinarith only [h2r, hrb_upper, hδ_le, hk_pos]
    have hS_le_2k : (S : ℝ) ≤ 2 * (k : ℝ) := by nlinarith only [hS_le, hr_le_k, hδ_le]
    have hT_le_k : (T : ℝ) ≤ (k : ℝ) := by nlinarith only [hT_le, hδ_le, hk_pos]
    have hR_TS : ((T * S : ℕ) : ℝ) ≤ ((k ^ 3 : ℕ) : ℝ) := by
      push_cast
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by linarith
      have h1 : (T : ℝ) * (S : ℝ) ≤ (k : ℝ) * (2 * (k : ℝ)) :=
        mul_le_mul hT_le_k hS_le_2k (by positivity) hk_pos.le
      nlinarith only [h1, hk2, sq_nonneg (k : ℝ)]
    exact_mod_cast hR_TS
  -- Strip width W and columns C
  let W : ℕ := ⌈(1 + 2 * δ) * (b : ℝ) / p0⌉₊
  have hW_pos : 0 < W := Nat.ceil_pos.mpr (by positivity)
  have hW_ge : (1 + 2 * δ) * (b : ℝ) / p0 ≤ (W : ℝ) := Nat.le_ceil _
  have hW_le : (W : ℝ) ≤ (1 + 3 * δ) * (b : ℝ) / p0 := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ (1 + 2 * δ) * (b : ℝ) / p0 by positivity)
    have h1 : 1 ≤ δ * (b : ℝ) / p0 := by
      rw [le_div_iff₀ hp0_pos]
      nlinarith only [hp0_le, hb_ge_2R, hδ_pos]
    have hEq : (1 + 2 * δ) * (b : ℝ) / p0 + δ * (b : ℝ) / p0 = (1 + 3 * δ) * (b : ℝ) / p0 := by
      ring
    linarith
  let C : ℕ := S * W
  have hC_pos : 0 < C := Nat.mul_pos hS_pos hW_pos
  -- Area bound: δ * (R * C) ≤ (1 - δ) * n
  have harea : δ * ((R * C : ℕ) : ℝ) ≤ (1 - δ) * (n : ℝ) := by
    have hRC_cast : ((R * C : ℕ) : ℝ) = (R : ℝ) * (S : ℝ) * (W : ℝ) := by
      dsimp [C]; push_cast; ring
    rw [hRC_cast]
    have hRS : (R : ℝ) * (S : ℝ) ≤ ((1 + 2 * δ) * (k : ℝ)) * ((1 + 2 * δ) * (r : ℝ)) :=
      mul_le_mul hR_le hS_le (by positivity) (by positivity)
    have hRSW : (R : ℝ) * (S : ℝ) * (W : ℝ) ≤
        (((1 + 2 * δ) * (k : ℝ)) * ((1 + 2 * δ) * (r : ℝ))) * ((1 + 3 * δ) * (b : ℝ) / p0) :=
      mul_le_mul hRS hW_le (by positivity) (by positivity)
    have hstep1 : δ * ((R : ℝ) * (S : ℝ) * (W : ℝ)) ≤
        (δ / p0) * (1 + 2 * δ) ^ 2 * (1 + 3 * δ) * (k : ℝ) * ((r : ℝ) * (b : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hRSW hδ_pos.le
      have hEq : δ * ((((1 + 2 * δ) * (k : ℝ)) * ((1 + 2 * δ) * (r : ℝ))) *
          ((1 + 3 * δ) * (b : ℝ) / p0)) =
          (δ / p0) * (1 + 2 * δ) ^ 2 * (1 + 3 * δ) * (k : ℝ) * ((r : ℝ) * (b : ℝ)) := by ring
      linarith
    have hstep2 :
        (δ / p0) * (1 + 2 * δ) ^ 2 * (1 + 3 * δ) * (k : ℝ) * ((r : ℝ) * (b : ℝ)) ≤
        (1 + δ) * (1 + 2 * δ) ^ 2 * (1 + 3 * δ) * (1 + δ / 4) * (k : ℝ) ^ 2 := by
      have hfac1 : (δ / p0) * (1 + 2 * δ) ^ 2 * (1 + 3 * δ) ≤
          (1 + δ) * (1 + 2 * δ) ^ 2 * (1 + 3 * δ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right hlam_div_p0 (by positivity)
      have hfac2 : (k : ℝ) * ((r : ℝ) * (b : ℝ)) ≤ (k : ℝ) * ((1 + δ / 4) * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hrb_upper hk_pos.le
      have hprod := mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
      linarith [show ((1 + δ) * (1 + 2 * δ) ^ 2 * (1 + 3 * δ)) *
        ((k : ℝ) * ((1 + δ / 4) * (k : ℝ))) =
        (1 + δ) * (1 + 2 * δ) ^ 2 * (1 + 3 * δ) * (1 + δ / 4) * (k : ℝ) ^ 2 by ring]
    have hpoly := poly_area_le hδ_pos hδ_le hδ_c
    have hstep3 : (1 + δ) * (1 + 2 * δ) ^ 2 * (1 + 3 * δ) * (1 + δ / 4) * (k : ℝ) ^ 2 ≤
        (1 - δ) * (n : ℝ) := by
      calc
        (1 + δ) * (1 + 2 * δ) ^ 2 * (1 + 3 * δ) * (1 + δ / 4) * (k : ℝ) ^ 2
            ≤ ((1 - δ) * c) * (k : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hpoly (sq_nonneg _)
        _ = (1 - δ) * (c * (k : ℝ) ^ 2) := by ring
        _ ≤ (1 - δ) * (n : ℝ) := mul_le_mul_of_nonneg_left hn_ge_ck2 (by linarith)
    linarith
  exact poisson_grid_combine hk_ge_1 hn_ge_1 hn_ge_k hδ_pos hδ_le rfl hp0_ge hk_ge_16_inv
    hb2 hb_le_k hr_pos hkr hT_pos hrS hW_pos hm_pos hM_ineq hbm hTS hm_exp hb_log hW_ge harea

private lemma tendsto_probUniversal_of_gt_three (ε : ℝ) (hε : 3 < ε) :
    Tendsto (fun k : ℕ => probUniversal k (length ε k)) atTop (𝓝 1) := by
  let c : ℝ := (1 + ε) / 4
  have hc : 1 < c := by dsimp [c]; linarith
  let δ : ℝ := min ((c - 1) / 20) (1 / 20)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le : δ ≤ 1 / 20 := min_le_right _ _
  have hδ_c : 1 + 20 * δ ≤ c := by
    have h1 : δ ≤ (c - 1) / 20 := min_le_left _ _
    linarith
  let A : ℝ := 2 + 256 / δ ^ 2
  have hA_ge : 2 ≤ A := by
    have : 0 ≤ 256 / δ ^ 2 := by positivity
    dsimp [A]; linarith
  let U₀ : ℝ := max (16 * A ^ 3 / δ ^ 2) (16 / δ ^ 2)
  have hU₀_ge_16 : 16 / δ ^ 2 ≤ U₀ := le_max_right _ _
  have hU₀_ge_A : 16 * A ^ 3 / δ ^ 2 ≤ U₀ := le_max_left _ _
  have hU₀_ge_100 : 100 ≤ U₀ := by
    have h1 : (16 : ℝ) / δ ^ 2 ≥ 16 * 400 := by
      have hsq : δ ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith only [hδ_pos, hδ_le]
      rw [ge_iff_le, le_div_iff₀ (pow_pos hδ_pos 2)]
      nlinarith only [hsq]
    linarith
  let K₀ : ℕ := ⌈U₀ ^ 4⌉₊ + 1
  have hlower_tendsto :
      Tendsto (fun k : ℕ =>
        (1 - 2 / (δ * (k : ℝ))) * (1 - 1 / (k : ℝ)) - Real.exp (-(δ ^ 2 / 8) * (k : ℝ)))
        atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) - 2 / (δ * (k : ℝ))) atTop (𝓝 1) := by
      have h2 : Tendsto (fun k : ℕ => (2 / δ) * ((1 : ℝ) / (k : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 2 / δ)).mul hinv
      have h3 : (fun k : ℕ => (1 : ℝ) - 2 / (δ * (k : ℝ))) =
          (fun k : ℕ => 1 - (2 / δ) * ((1 : ℝ) / (k : ℝ))) := by
        ext k; ring
      rw [h3]
      simpa using tendsto_const_nhds.sub h2
    have h2 : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / (k : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hinv
    have h3 : Tendsto (fun k : ℕ => Real.exp (-(δ ^ 2 / 8) * (k : ℝ))) atTop (𝓝 0) := by
      have hlin : Tendsto (fun k : ℕ => -(δ ^ 2 / 8) * (k : ℝ)) atTop atBot := by
        have hpos : 0 < δ ^ 2 / 8 := by positivity
        have hnat : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
        have hmul : Tendsto (fun k : ℕ => (δ ^ 2 / 8) * (k : ℝ)) atTop atTop :=
          Tendsto.const_mul_atTop hpos hnat
        have hneg : Tendsto (fun k : ℕ => -((δ ^ 2 / 8) * (k : ℝ))) atTop atBot :=
          tendsto_neg_atTop_atBot.comp hmul
        simpa [neg_mul] using hneg
      exact Real.tendsto_exp_atBot.comp hlin
    simpa using (h1.mul h2).sub h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto tendsto_const_nhds ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨K₀, fun k hk => ?_⟩
    have hk_ge_1 : 1 ≤ k := by dsimp [K₀] at hk; omega
    have hk_ge_U4 : U₀ ^ 4 ≤ (k : ℝ) := by
      have h1 : (⌈U₀ ^ 4⌉₊ : ℝ) ≤ (k : ℝ) :=
        Nat.cast_le.mpr (show ⌈U₀ ^ 4⌉₊ ≤ k by dsimp [K₀] at hk; omega)
      exact (Nat.le_ceil (U₀ ^ 4)).trans h1
    exact probUniversal_large_k_lower_bound hc rfl hδ_pos hδ_le hδ_c rfl hA_ge
      hU₀_ge_A hU₀_ge_16 hU₀_ge_100 hk_ge_1 hk_ge_U4
  · exact Filter.Eventually.of_forall fun k => probUniversal_le_one k (length ε k)

private theorem h1_proof : OMA.R_aist_alon_random_permutation_universality_R1.H1 := by
  intro ε hε _
  exact tendsto_probUniversal_of_gt_three ε hε

end ParameterAssembly

end OMA.AlonH1

theorem OMA.solution : OMA.R_aist_alon_random_permutation_universality_R1.H1 :=
  OMA.AlonH1.h1_proof



