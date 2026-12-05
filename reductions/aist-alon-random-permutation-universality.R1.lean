import OMAStatements.S_aist_alon_random_permutation_universality

-- Reduction aist-alon-random-permutation-universality.R1 of Sharp length for a random permutation to contain every k-pattern (Alon's conjecture)
-- Credit: @IvanWest33
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_aist_alon_random_permutation_universality_R1

open Filter Topology
open scoped BigOperators Classical
open OMA.S_aist_alon_random_permutation_universality

/-!
# Quadratic-Size Random Permutations are Universal (Chen-Wang 2026) & Structural Reduction

We prove unconditionally:
1. Monotonicity of `probUniversal k n` in `n`.
2. Exact finite He-Kwan interval-minor stochastic-domination coupling from uniform
   `σ ∈ Equiv.Perm (Fin (64 * k^2))` to uniform `2k × 16k` Boolean matrices (with zero
   measure theory, via lexicographic uniform realization and first-hit fiber factorization).
3. Chen-Wang (2026) quadratic universality theorem: for every `ε ≥ 255` (so `length ε k ≥ 64 * k^2`),
   `Tendsto (fun k => probUniversal k (length ε k)) atTop (𝓝 1)`.
4. Clean split of the remaining open range `0 < ε < 255` into `H1` (`3 < ε < 255`) and
   `H2` (`0 < ε ≤ 3`, the sharp Alon `1/4` threshold regime).
-/

/-! ## Section 1: Monotonicity and Basic Bounds for `probUniversal` -/

section Monotonicity

private lemma probUniversal_eq_card_div (k n : ℕ) :
    probUniversal k n =
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => IsUniversal k σ)).card : ℝ) /
        (n.factorial : ℝ) := by
  unfold probUniversal
  congr 1
  rw [show {σ : Equiv.Perm (Fin n) | IsUniversal k σ} =
      ↑(Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => IsUniversal k σ)) by
    ext σ; simp]
  rw [Set.ncard_coe_finset]

private lemma probUniversal_le_one (k n : ℕ) : probUniversal k n ≤ 1 := by
  rw [probUniversal_eq_card_div]
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [div_le_one hpos]
  have hle : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => IsUniversal k σ)).card ≤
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
  rw [probUniversal_eq_card_div, probUniversal_eq_card_div]
  have hcard :
      (n + 1) * (Finset.univ.filter (fun e : Equiv.Perm (Fin n) => IsUniversal k e)).card ≤
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => IsUniversal k σ)).card := by
    let S := (Finset.univ : Finset (Fin (n + 1))) ×ˢ
      (Finset.univ.filter (fun e : Equiv.Perm (Fin n) => IsUniversal k e))
    have hS : S.card = (n + 1) *
        (Finset.univ.filter (fun e : Equiv.Perm (Fin n) => IsUniversal k e)).card := by
      simp [S]
    rw [← hS]
    calc
      S.card = (S.image (fun x => extendPerm x.1 x.2)).card := by
        rw [Finset.card_image_of_injective _ (extendPerm_injective n)]
      _ ≤ (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => IsUniversal k σ)).card := by
        refine Finset.card_le_card ?_
        intro σ hσ
        rcases Finset.mem_image.mp hσ with ⟨⟨p, e⟩, hpe, rfl⟩
        simp only [S, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hpe
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact isUniversal_extendPerm p e hpe
  have hpos1 : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hpos2 : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))
  rw [div_le_div_iff₀ hpos1 hpos2]
  have hfact : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ n
  rw [hfact]
  have hcardR : (((n + 1 : ℕ) : ℝ) *
      ((Finset.univ.filter (fun e : Equiv.Perm (Fin n) => IsUniversal k e)).card : ℝ)) ≤
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => IsUniversal k σ)).card : ℝ) := by
    exact_mod_cast hcard
  nlinarith

private lemma probUniversal_mono (k : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    probUniversal k m ≤ probUniversal k n := by
  induction hmn with
  | refl => exact le_rfl
  | @step n' _ ih => exact ih.trans (probUniversal_le_succ k n')

end Monotonicity

/-! ## Section 2: Finite Exact He-Kwan Coupling to Independent Bernoulli(1/2) Matrices -/

section Coupling

/-- A Boolean matrix `M : Fin R → Fin C → Bool` contains pattern `τ : Equiv.Perm (Fin k)`. -/
private def MatrixContains {R C k : ℕ} (M : Fin R → Fin C → Bool) (τ : Equiv.Perm (Fin k)) : Prop :=
  ∃ (row : Fin k → Fin R) (col : Fin k → Fin C),
    StrictMono row ∧ StrictMono col ∧ ∀ i : Fin k, M (row (τ i)) (col i) = true

/-- A Boolean matrix is `k`-universal if it contains every `k`-permutation pattern. -/
private def MatrixUniversal {R C : ℕ} (k : ℕ) (M : Fin R → Fin C → Bool) : Prop :=
  ∀ τ : Equiv.Perm (Fin k), MatrixContains M τ

private lemma matrixUniversal_mono {R C k : ℕ} {M₁ M₂ : Fin R → Fin C → Bool}
    (hle : ∀ r c, M₁ r c ≤ M₂ r c) (h1 : MatrixUniversal k M₁) :
    MatrixUniversal k M₂ := by
  intro τ
  rcases h1 τ with ⟨row, col, hrow, hcol, hM⟩
  refine ⟨row, col, hrow, hcol, fun i => ?_⟩
  have := hle (row (τ i)) (col i)
  rw [hM i] at this
  exact Bool.eq_true_of_true_le this

private noncomputable def probMatrixUniversal (k R C : ℕ) : ℝ :=
  ((Finset.univ.filter (fun M : Fin R → Fin C → Bool => MatrixUniversal k M)).card : ℝ) /
    ((2 : ℝ) ^ (R * C))

/-- Strict-order-preserving rank permutation of an injective map `f : Fin N → α`. -/
private noncomputable def rankPerm {N : ℕ} {α : Type*} [LinearOrder α]
    (f : Fin N → α) (hf : Function.Injective f) : Equiv.Perm (Fin N) :=
  let toFun : Fin N → Fin N := fun x =>
    ⟨(Finset.univ.filter (fun y : Fin N => f y < f x)).card, by
      have hss : Finset.univ.filter (fun y : Fin N => f y < f x) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, ?_⟩
        intro heq
        have hx : x ∈ Finset.univ.filter (fun y : Fin N => f y < f x) := by
          rw [heq]; exact Finset.mem_univ x
        simp at hx
      simpa using Finset.card_lt_card hss⟩
  have hord : ∀ x y : Fin N, toFun x < toFun y ↔ f x < f y := by
    intro x y
    change (Finset.univ.filter (fun z => f z < f x)).card <
        (Finset.univ.filter (fun z => f z < f y)).card ↔ f x < f y
    constructor
    · intro hlt
      by_contra hge
      push Not at hge
      have hsub : Finset.univ.filter (fun z => f z < f y) ⊆
          Finset.univ.filter (fun z => f z < f x) := by
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact lt_of_lt_of_le hz hge
      exact not_lt_of_ge (Finset.card_le_card hsub) hlt
    · intro hlt
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨x, by simp [hlt], by simp⟩
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact lt_trans hz hlt
  have hinj : Function.Injective toFun := by
    intro x y hxy
    rcases lt_trichotomy (f x) (f y) with hlt | heq | hgt
    · exact ((ne_of_lt ((hord x y).mpr hlt)) hxy).elim
    · exact hf heq
    · exact ((ne_of_gt ((hord y x).mpr hgt)) hxy).elim
  Equiv.ofBijective toFun ((Finite.injective_iff_bijective).mp hinj)

private lemma rankPerm_lt_iff {N : ℕ} {α : Type*} [LinearOrder α]
    (f : Fin N → α) (hf : Function.Injective f) (x y : Fin N) :
    rankPerm f hf x < rankPerm f hf y ↔ f x < f y := by
  change (Finset.univ.filter (fun z => f z < f x)).card <
      (Finset.univ.filter (fun z => f z < f y)).card ↔ f x < f y
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    have hsub : Finset.univ.filter (fun z => f z < f y) ⊆
        Finset.univ.filter (fun z => f z < f x) := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact lt_of_lt_of_le hz hge
    exact not_lt_of_ge (Finset.card_le_card hsub) hlt
  · intro hlt
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨x, by simp [hlt], by simp⟩
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact lt_trans hz hlt

private lemma perm_eq_of_lt_iff {N : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin N))
    (h : ∀ x y : Fin N, σ₁ x < σ₁ y ↔ σ₂ x < σ₂ y) : σ₁ = σ₂ := by
  have hmono : StrictMono (σ₁ ∘ σ₂.symm) := by
    intro a b hab
    change σ₁ (σ₂.symm a) < σ₁ (σ₂.symm b)
    rw [h]
    simpa using hab
  have hmono_inv : StrictMono (σ₂ ∘ σ₁.symm) := by
    intro a b hab
    change σ₂ (σ₁.symm a) < σ₂ (σ₁.symm b)
    rw [← h]
    simpa using hab
  ext x
  have h1 : σ₂ x ≤ σ₁ x := by
    have := hmono.id_le (σ₂ x)
    simpa using this
  have h2 : σ₁ x ≤ σ₂ x := by
    have := hmono_inv.id_le (σ₁ x)
    simpa using this
  exact le_antisymm h2 h1

/-- Lexicographic permutation determined by bucket map `B` and tie-breaker `π`. -/
private noncomputable def lexPerm {N R : ℕ} (B : Fin N → Fin R) (π : Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin N) :=
  rankPerm (fun x => toLex (B x, π x)) (fun x y h => by
    have h' : (B x, π x) = (B y, π y) := by simpa using h
    exact π.injective (congrArg Prod.snd h'))

private lemma lexPerm_lt_iff {N R : ℕ} (B : Fin N → Fin R) (π : Equiv.Perm (Fin N)) (x y : Fin N) :
    lexPerm B π x < lexPerm B π y ↔ toLex (B x, π x) < toLex (B y, π y) :=
  rankPerm_lt_iff _ _ x y

private lemma lexPerm_comp {N R : ℕ} (B : Fin N → Fin R) (π τ : Equiv.Perm (Fin N)) :
    lexPerm (B ∘ τ) (τ.trans π) = τ.trans (lexPerm B π) := by
  apply perm_eq_of_lt_iff
  intro x y
  rw [lexPerm_lt_iff]
  change toLex (B (τ x), π (τ x)) < toLex (B (τ y), π (τ y)) ↔
    lexPerm B π (τ x) < lexPerm B π (τ y)
  exact (lexPerm_lt_iff B π (τ x) (τ y)).symm

private lemma lexPerm_fiber_card {N R : ℕ} (σ : Equiv.Perm (Fin N)) :
    (Finset.univ.filter (fun p : (Fin N → Fin R) × Equiv.Perm (Fin N) =>
      lexPerm p.1 p.2 = σ)).card = R ^ N := by
  have heq : ∀ σ₁ σ₂ : Equiv.Perm (Fin N),
      (Finset.univ.filter (fun p : (Fin N → Fin R) × Equiv.Perm (Fin N) =>
        lexPerm p.1 p.2 = σ₁)).card =
      (Finset.univ.filter (fun p : (Fin N → Fin R) × Equiv.Perm (Fin N) =>
        lexPerm p.1 p.2 = σ₂)).card := by
    intro σ₁ σ₂
    let τ : Equiv.Perm (Fin N) := σ₂.trans σ₁.symm
    let e : (Fin N → Fin R) × Equiv.Perm (Fin N) ≃ (Fin N → Fin R) × Equiv.Perm (Fin N) :=
      { toFun := fun p => (p.1 ∘ τ, τ.trans p.2)
        invFun := fun p => (p.1 ∘ τ.symm, τ.symm.trans p.2)
        left_inv := fun p => by
          ext x <;> simp [Function.comp]
        right_inv := fun p => by
          ext x <;> simp [Function.comp] }
    refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      change lexPerm (p.1 ∘ τ) (τ.trans p.2) = σ₂
      rw [lexPerm_comp, hp]
      ext x
      simp [τ]
    · intro p₁ _ p₂ _ h
      exact e.injective h
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change lexPerm (q.1 ∘ τ.symm) (τ.symm.trans q.2) = σ₁
      rw [lexPerm_comp, hq]
      ext x
      simp [τ]
  have hsum : ∑ τ : Equiv.Perm (Fin N),
      (Finset.univ.filter (fun p : (Fin N → Fin R) × Equiv.Perm (Fin N) =>
        lexPerm p.1 p.2 = τ)).card = R ^ N * N.factorial := by
    have h1 := (Finset.card_eq_sum_card_fiberwise
      (f := fun p : (Fin N → Fin R) × Equiv.Perm (Fin N) => lexPerm p.1 p.2)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    rw [h1]
    simp [Fintype.card_perm, Fintype.card_fin]
  have hconst : ∑ τ : Equiv.Perm (Fin N),
      (Finset.univ.filter (fun p : (Fin N → Fin R) × Equiv.Perm (Fin N) =>
        lexPerm p.1 p.2 = τ)).card =
      N.factorial * (Finset.univ.filter (fun p : (Fin N → Fin R) × Equiv.Perm (Fin N) =>
        lexPerm p.1 p.2 = σ)).card := by
    rw [Finset.sum_congr rfl (fun τ _ => heq τ σ), Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  rw [hconst] at hsum
  have hpos : 0 < N.factorial := Nat.factorial_pos N
  exact Nat.eq_of_mul_eq_mul_left hpos (by rw [hsum, mul_comm])

private lemma probUniversal_eq_lexPerm (k N R : ℕ) (hR : 0 < R) :
    probUniversal k N =
      ((Finset.univ.filter (fun p : (Fin N → Fin R) × Equiv.Perm (Fin N) =>
        IsUniversal k (lexPerm p.1 p.2))).card : ℝ) / ((R : ℝ) ^ N * (N.factorial : ℝ)) := by
  rw [probUniversal_eq_card_div]
  have hcard :
      (Finset.univ.filter (fun p : (Fin N → Fin R) × Equiv.Perm (Fin N) =>
        IsUniversal k (lexPerm p.1 p.2))).card =
      R ^ N * (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => IsUniversal k σ)).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun p : (Fin N → Fin R) × Equiv.Perm (Fin N) => lexPerm p.1 p.2)
      (t := Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => IsUniversal k σ))]
    · have hcongr : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => IsUniversal k σ),
          (Finset.filter (fun p => lexPerm p.1 p.2 = σ)
            (Finset.univ.filter (fun p : (Fin N → Fin R) × Equiv.Perm (Fin N) =>
              IsUniversal k (lexPerm p.1 p.2)))).card = R ^ N := by
        intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        have hf : Finset.filter (fun p => lexPerm p.1 p.2 = σ)
            (Finset.univ.filter (fun p : (Fin N → Fin R) × Equiv.Perm (Fin N) =>
              IsUniversal k (lexPerm p.1 p.2))) =
            Finset.univ.filter (fun p : (Fin N → Fin R) × Equiv.Perm (Fin N) =>
              lexPerm p.1 p.2 = σ) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hσ, h⟩⟩
        rw [hf, lexPerm_fiber_card]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  rw [hcard, Nat.cast_mul, Nat.cast_pow]
  have hRpos : (R : ℝ) ^ N ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr hR.ne')
  rw [mul_div_mul_left _ _ hRpos]

/-- Block-contraction Boolean matrix of a bucket map `B : Fin (C * s) → Fin R`. -/
private def blockMatrix {R C s : ℕ} (B : Fin (C * s) → Fin R) (r : Fin R) (c : Fin C) : Bool :=
  decide (∃ j : Fin s, B ⟨c.val * s + j.val, by
    have hc : c.val + 1 ≤ C := c.isLt
    nlinarith [j.isLt]⟩ = r)

private lemma isUniversal_lexPerm_of_blockMatrix {R C s k : ℕ}
    (B : Fin (C * s) → Fin R) (π : Equiv.Perm (Fin (C * s)))
    (hM : MatrixUniversal k (blockMatrix B)) :
    IsUniversal k (lexPerm B π) := by
  intro τ
  rcases hM τ with ⟨row, col, hrow, hcol, hhit⟩
  have hex : ∀ i : Fin k, ∃ j : Fin s,
      B ⟨(col i).val * s + j.val, by have := (col i).isLt; nlinarith [j.isLt]⟩ = row (τ i) := by
    intro i
    have h := hhit i
    simp only [blockMatrix, decide_eq_true_eq] at h
    exact h
  choose jfun hjfun using hex
  let f : Fin k → Fin (C * s) := fun i =>
    ⟨(col i).val * s + (jfun i).val, by have := (col i).isLt; nlinarith [(jfun i).isLt]⟩
  refine ⟨f, ?_, ?_⟩
  · intro a b hab
    have hc : (col a).val + 1 ≤ (col b).val := hcol hab
    change (col a).val * s + (jfun a).val < (col b).val * s + (jfun b).val
    nlinarith [(jfun a).isLt]
  · intro a b
    rw [lexPerm_lt_iff]
    have hBa : B (f a) = row (τ a) := hjfun a
    have hBb : B (f b) = row (τ b) := hjfun b
    rw [hBa, hBb]
    constructor
    · intro hlt
      exact Prod.Lex.left _ _ (hrow hlt)
    · intro hlex
      rcases lt_trichotomy (τ a) (τ b) with hlt | heq | hgt
      · exact hlt
      · have hab : a = b := τ.injective heq
        subst hab
        exact (lt_irrefl _ hlex).elim
      · have hrev : toLex (row (τ b), π (f b)) < toLex (row (τ a), π (f a)) :=
          Prod.Lex.left _ _ (hrow hgt)
        exact (lt_asymm hlex hrev).elim

private lemma blockMatrix_prob_le_probUniversal (k R C s : ℕ) (hR : 0 < R) :
    ((Finset.univ.filter (fun B : Fin (C * s) → Fin R =>
      MatrixUniversal k (blockMatrix B))).card : ℝ) / ((R : ℝ) ^ (C * s)) ≤
      probUniversal k (C * s) := by
  rw [probUniversal_eq_lexPerm k (C * s) R hR]
  have hcard :
      (Finset.univ.filter (fun B : Fin (C * s) → Fin R =>
        MatrixUniversal k (blockMatrix B))).card * (C * s).factorial ≤
      (Finset.univ.filter (fun p : (Fin (C * s) → Fin R) × Equiv.Perm (Fin (C * s)) =>
        IsUniversal k (lexPerm p.1 p.2))).card := by
    let S := (Finset.univ.filter (fun B : Fin (C * s) → Fin R =>
        MatrixUniversal k (blockMatrix B))) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (C * s))))
    have hS : S.card = (Finset.univ.filter (fun B : Fin (C * s) → Fin R =>
        MatrixUniversal k (blockMatrix B))).card * (C * s).factorial := by
      simp [S, Fintype.card_perm, Fintype.card_fin]
    rw [← hS]
    refine Finset.card_le_card ?_
    rintro ⟨B, π⟩ hBp
    simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hBp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact isUniversal_lexPerm_of_blockMatrix B π hBp
  have hposR : (0 : ℝ) < (R : ℝ) ^ (C * s) := pow_pos (Nat.cast_pos.mpr hR) _
  have hposF : (0 : ℝ) < ((C * s).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_le_div_iff₀ hposR (mul_pos hposR hposF)]
  have hcardR :
      ((Finset.univ.filter (fun B : Fin (C * s) → Fin R =>
        MatrixUniversal k (blockMatrix B))).card : ℝ) * ((C * s).factorial : ℝ) ≤
      ((Finset.univ.filter (fun p : (Fin (C * s) → Fin R) × Equiv.Perm (Fin (C * s)) =>
        IsUniversal k (lexPerm p.1 p.2))).card : ℝ) := by
    exact_mod_cast hcard
  nlinarith

/-- Single-column occupancy map of `s` balls into `R` bins. -/
private def colHit {R s : ℕ} (X : Fin s → Fin R) (r : Fin R) : Bool :=
  decide (∃ j : Fin s, X j = r)

/-- Exact first-hit fiber inequality for `4k` balls into `2k` bins:
conditional on any prefix of bins `0, ..., m - 1`, bin `m` is missed with probability `≤ 1/2`. -/
private lemma colHit_prefix_false_le_half (k m : ℕ) (hk : 1 ≤ k) (hm : m < 2 * k)
    (y : Fin m → Bool) :
    2 * (Finset.univ.filter (fun X : Fin (4 * k) → Fin (2 * k) =>
      (∀ i : Fin m, colHit X ⟨i.val, by omega⟩ = y i) ∧
      colHit X ⟨m, hm⟩ = false)).card ≤
    (Finset.univ.filter (fun X : Fin (4 * k) → Fin (2 * k) =>
      ∀ i : Fin m, colHit X ⟨i.val, by omega⟩ = y i)).card := by
  let S : Finset (Fin m) := Finset.univ.filter (fun i => y i = true)
  let T : Finset (Fin m) := Finset.univ.filter (fun i => y i = false)
  let F : Finset (Fin (4 * k) → Fin (2 * k)) :=
    Finset.univ.filter (fun X => ∀ i : Fin m, colHit X ⟨i.val, by omega⟩ = y i)
  let F0 : Finset (Fin (4 * k) → Fin (2 * k)) :=
    F.filter (fun X => colHit X ⟨m, hm⟩ = false)
  have hF0_eq : F0 = Finset.univ.filter (fun X : Fin (4 * k) → Fin (2 * k) =>
      (∀ i : Fin m, colHit X ⟨i.val, by omega⟩ = y i) ∧ colHit X ⟨m, hm⟩ = false) := by
    ext X; simp [F0, F]
  rw [← hF0_eq]
  change 2 * F0.card ≤ F.card
  -- For any X, define its first-hit function φ(X) : S → Fin (4*k) (defaulting to 0 if outside F)
  let firstHit : (Fin (4 * k) → Fin (2 * k)) → (S → Fin (4 * k)) := fun X s =>
    if h : (Finset.univ.filter (fun j : Fin (4 * k) => X j = ⟨s.1.val, by omega⟩)).Nonempty then
      (Finset.univ.filter (fun j : Fin (4 * k) => X j = ⟨s.1.val, by omega⟩)).min' h
    else
      ⟨0, by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := firstHit) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _),
      Finset.card_eq_sum_card_fiberwise (f := firstHit) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _),
      Finset.mul_sum]
  refine Finset.sum_le_sum fun φ _ => ?_
  by_cases hne : (F.filter (fun X => firstHit X = φ)).Nonempty
  · -- Pick a witness X₀ in this fiber to deduce φ is injective
    rcases hne with ⟨X₀, hX₀⟩
    simp only [Finset.mem_filter] at hX₀
    have hX₀_mem : ∀ s : S, X₀ (φ s) = ⟨s.1.val, by omega⟩ := by
      intro s
      have hs : y s.1 = true := (Finset.mem_filter.mp s.2).2
      have hhit : colHit X₀ ⟨s.1.val, by omega⟩ = true := by
        rw [(Finset.mem_filter.mp hX₀.1).2 s.1, hs]
      simp only [colHit, decide_eq_true_eq] at hhit
      have hnon : (Finset.univ.filter (fun j : Fin (4 * k) => X₀ j = ⟨s.1.val, by omega⟩)).Nonempty :=
        let ⟨j, hj⟩ := hhit; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      have hφs : φ s = (Finset.univ.filter (fun j : Fin (4 * k) => X₀ j = ⟨s.1.val, by omega⟩)).min' hnon := by
        rw [← hX₀.2]
        simp [firstHit, hnon]
      rw [hφs]
      exact (Finset.mem_filter.mp (Finset.min'_mem _ hnon)).2
    have hφ_inj : Function.Injective φ := by
      intro s₁ s₂ heq
      have h1 := hX₀_mem s₁
      have h2 := hX₀_mem s₂
      rw [heq] at h1
      have hval : s₁.1.val = s₂.1.val := by simpa using congrArg Fin.val (h1.symm.trans h2)
      exact Subtype.ext (Fin.ext hval)
    let Imφ : Finset (Fin (4 * k)) := Finset.univ.image φ
    let Rem : Finset (Fin (4 * k)) := Finset.univ \ Imφ
    let A : Fin (4 * k) → Finset (Fin (2 * k)) := fun j =>
      Finset.univ.filter (fun u : Fin (2 * k) =>
        (∀ t ∈ T, u.val ≠ t.val) ∧ ∀ s : S, u.val = s.1.val → φ s < j)
    let A0 : Fin (4 * k) → Finset (Fin (2 * k)) := fun j =>
      (A j).erase ⟨m, hm⟩
    -- Exact characterization of membership in F ∩ {firstHit = φ}
    have hchar : ∀ X : Fin (4 * k) → Fin (2 * k),
        X ∈ F.filter (fun X => firstHit X = φ) ↔
        (∀ s : S, X (φ s) = ⟨s.1.val, by omega⟩) ∧ ∀ j ∈ Rem, X j ∈ A j := by
      intro X
      constructor
      · intro hX
        simp only [Finset.mem_filter] at hX
        have hXF : ∀ i : Fin m, colHit X ⟨i.val, by omega⟩ = y i :=
          (Finset.mem_filter.mp hX.1).2
        have hX_at_φ : ∀ s : S, X (φ s) = ⟨s.1.val, by omega⟩ ∧
            ∀ j : Fin (4 * k), X j = ⟨s.1.val, by omega⟩ → φ s ≤ j := by
          intro s
          have hs : y s.1 = true := (Finset.mem_filter.mp s.2).2
          have hhit : colHit X ⟨s.1.val, by omega⟩ = true := by rw [hXF s.1, hs]
          simp only [colHit, decide_eq_true_eq] at hhit
          have hnon : (Finset.univ.filter (fun j : Fin (4 * k) => X j = ⟨s.1.val, by omega⟩)).Nonempty :=
            let ⟨j, hj⟩ := hhit; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
          have hφs : φ s = (Finset.univ.filter (fun j : Fin (4 * k) => X j = ⟨s.1.val, by omega⟩)).min' hnon := by
            rw [← hX.2]; simp [firstHit, hnon]
          rw [hφs]
          refine ⟨(Finset.mem_filter.mp (Finset.min'_mem _ hnon)).2, fun j hj => ?_⟩
          exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
        refine ⟨fun s => (hX_at_φ s).1, fun j hj => ?_⟩
        simp only [Rem, Finset.mem_sdiff, Finset.mem_univ, true_and, Imφ, Finset.mem_image,
          not_exists] at hj
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun t ht hEq => ?_, fun s hEq => ?_⟩
        · have htF : y t = false := (Finset.mem_filter.mp ht).2
          have hfalse : colHit X ⟨t.val, by omega⟩ = false := by rw [hXF t, htF]
          simp only [colHit, decide_eq_false_iff_not, not_exists] at hfalse
          exact hfalse j (Fin.ext hEq)
        · have hle : φ s ≤ j := (hX_at_φ s).2 j (Fin.ext hEq)
          have hne_j : φ s ≠ j := hj s
          exact lt_of_le_of_ne hle hne_j
      · rintro ⟨hφ_eq, hRem⟩
        have hXF : ∀ i : Fin m, colHit X ⟨i.val, by omega⟩ = y i := by
          intro i
          cases hy : y i
          · simp only [colHit, decide_eq_false_iff_not, not_exists]
            intro j hj
            by_cases hmem : j ∈ Imφ
            · rcases Finset.mem_image.mp hmem with ⟨s, _, rfl⟩
              have h1 := hφ_eq s
              rw [h1] at hj
              have hval : s.1 = i := Fin.ext (by simpa using congrArg Fin.val hj)
              have hsT : y s.1 = true := (Finset.mem_filter.mp s.2).2
              rw [hval, hy] at hsT
              exact Bool.false_ne_true hsT
            · have hA := hRem j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hmem⟩)
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hA
              exact hA.1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hy⟩) (congrArg Fin.val hj)
          · simp only [colHit, decide_eq_true_eq]
            let s : S := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hy⟩⟩
            exact ⟨φ s, hφ_eq s⟩
        have hfirst : firstHit X = φ := by
          funext s
          have hnon : (Finset.univ.filter (fun j : Fin (4 * k) => X j = ⟨s.1.val, by omega⟩)).Nonempty :=
            ⟨φ s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ_eq s⟩⟩
          simp only [firstHit, hnon, dite_true]
          apply le_antisymm
          · exact Finset.min'_le _ (φ s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ_eq s⟩)
          · refine Finset.le_min' _ _ _ fun j hj => ?_
            have hXj : X j = ⟨s.1.val, by omega⟩ := (Finset.mem_filter.mp hj).2
            by_cases hmem : j ∈ Imφ
            · rcases Finset.mem_image.mp hmem with ⟨s', _, rfl⟩
              have h1 := hφ_eq s'
              rw [h1] at hXj
              have hss : s' = s := Subtype.ext (Fin.ext (by simpa using congrArg Fin.val hXj))
              rw [hss]
            · have hA := hRem j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hmem⟩)
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hA
              exact le_of_lt (hA.2 s (congrArg Fin.val hXj))
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ X, hXF⟩, hfirst⟩
    -- Exact characterization of membership in F0 ∩ {firstHit = φ}
    have hchar0 : ∀ X : Fin (4 * k) → Fin (2 * k),
        X ∈ F0.filter (fun X => firstHit X = φ) ↔
        (∀ s : S, X (φ s) = ⟨s.1.val, by omega⟩) ∧ ∀ j ∈ Rem, X j ∈ A0 j := by
      intro X
      have h0 : X ∈ F0.filter (fun X => firstHit X = φ) ↔
          X ∈ F.filter (fun X => firstHit X = φ) ∧ colHit X ⟨m, hm⟩ = false := by
        simp only [F0, Finset.mem_filter]
        tauto
      rw [h0, hchar]
      constructor
      · rintro ⟨⟨hφ_eq, hRem⟩, hmiss⟩
        simp only [colHit, decide_eq_false_iff_not, not_exists] at hmiss
        refine ⟨hφ_eq, fun j hj => Finset.mem_erase.mpr ⟨hmiss j, hRem j hj⟩⟩
      · rintro ⟨hφ_eq, hRem0⟩
        refine ⟨⟨hφ_eq, fun j hj => Finset.mem_of_mem_erase (hRem0 j hj)⟩, ?_⟩
        simp only [colHit, decide_eq_false_iff_not, not_exists]
        intro j hXm
        by_cases hmem : j ∈ Imφ
        · rcases Finset.mem_image.mp hmem with ⟨s, _, rfl⟩
          have h1 := hφ_eq s
          rw [h1] at hXm
          have hval : s.1.val = m := by simpa using congrArg Fin.val hXm
          omega
        · exact (Finset.mem_erase.mp (hRem0 j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hmem⟩))).1 hXm
    -- Compute exact cardinalities of both fibers via product over Rem
    have hcard_F : (F.filter (fun X => firstHit X = φ)).card = ∏ j ∈ Rem, (A j).card := by
      have hpi : (Fintype.piFinset (fun j : Rem => A j)).card = ∏ j ∈ Rem, (A j).card := by
        rw [Fintype.card_piFinset]
        exact Finset.prod_coe_sort Rem (fun j => (A j).card)
      rw [← hpi]
      refine Finset.card_bij (fun X _ => fun j : Rem => X j.1) ?_ ?_ ?_
      · intro X hX
        rw [Fintype.mem_piFinset]
        intro j
        exact ((hchar X).mp hX).2 j.1 j.2
      · intro X₁ hX₁ X₂ hX₂ heq
        have h1 := (hchar X₁).mp hX₁
        have h2 := (hchar X₂).mp hX₂
        funext j
        by_cases hmem : j ∈ Imφ
        · rcases Finset.mem_image.mp hmem with ⟨s, _, rfl⟩
          rw [h1.1 s, h2.1 s]
        · exact congrFun heq ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hmem⟩⟩
      · intro g hg
        rw [Fintype.mem_piFinset] at hg
        let X : Fin (4 * k) → Fin (2 * k) := fun j =>
          if hmem : j ∈ Imφ then
            let s := Classical.choose (Finset.mem_image.mp hmem)
            ⟨s.1.val, by omega⟩
          else
            g ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hmem⟩⟩
        have hX_φ : ∀ s : S, X (φ s) = ⟨s.1.val, by omega⟩ := by
          intro s
          have hmem : φ s ∈ Imφ := Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩
          simp only [X, hmem, dite_true]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
          have hs_eq : Classical.choose (Finset.mem_image.mp hmem) = s := hφ_inj hspec
          exact Fin.ext (congrArg (fun x : S => x.1.val) hs_eq)
        have hX_Rem : ∀ j (hj : j ∈ Rem), X j = g ⟨j, hj⟩ := by
          intro j hj
          have hnot : j ∉ Imφ := (Finset.mem_sdiff.mp hj).2
          simp only [X, hnot, dite_false]
        refine ⟨X, (hchar X).mpr ⟨hX_φ, fun j hj => by rw [hX_Rem j hj]; exact hg ⟨j, hj⟩⟩, ?_⟩
        funext j
        exact hX_Rem j.1 j.2
    have hcard_F0 : (F0.filter (fun X => firstHit X = φ)).card = ∏ j ∈ Rem, (A0 j).card := by
      have hpi : (Fintype.piFinset (fun j : Rem => A0 j)).card = ∏ j ∈ Rem, (A0 j).card := by
        rw [Fintype.card_piFinset]
        exact Finset.prod_coe_sort Rem (fun j => (A0 j).card)
      rw [← hpi]
      refine Finset.card_bij (fun X _ => fun j : Rem => X j.1) ?_ ?_ ?_
      · intro X hX
        rw [Fintype.mem_piFinset]
        intro j
        exact ((hchar0 X).mp hX).2 j.1 j.2
      · intro X₁ hX₁ X₂ hX₂ heq
        have h1 := (hchar0 X₁).mp hX₁
        have h2 := (hchar0 X₂).mp hX₂
        funext j
        by_cases hmem : j ∈ Imφ
        · rcases Finset.mem_image.mp hmem with ⟨s, _, rfl⟩
          rw [h1.1 s, h2.1 s]
        · exact congrFun heq ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hmem⟩⟩
      · intro g hg
        rw [Fintype.mem_piFinset] at hg
        let X : Fin (4 * k) → Fin (2 * k) := fun j =>
          if hmem : j ∈ Imφ then
            let s := Classical.choose (Finset.mem_image.mp hmem)
            ⟨s.1.val, by omega⟩
          else
            g ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hmem⟩⟩
        have hX_φ : ∀ s : S, X (φ s) = ⟨s.1.val, by omega⟩ := by
          intro s
          have hmem : φ s ∈ Imφ := Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩
          simp only [X, hmem, dite_true]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
          have hs_eq : Classical.choose (Finset.mem_image.mp hmem) = s := hφ_inj hspec
          exact Fin.ext (congrArg (fun x : S => x.1.val) hs_eq)
        have hX_Rem : ∀ j (hj : j ∈ Rem), X j = g ⟨j, hj⟩ := by
          intro j hj
          have hnot : j ∉ Imφ := (Finset.mem_sdiff.mp hj).2
          simp only [X, hnot, dite_false]
        refine ⟨X, (hchar0 X).mpr ⟨hX_φ, fun j hj => by rw [hX_Rem j hj]; exact hg ⟨j, hj⟩⟩, ?_⟩
        funext j
        exact hX_Rem j.1 j.2
    -- Every A j contains ⟨m, hm⟩ and has card ≤ 2k, so (A0 j).card / (A j).card ≤ (2k - 1)/(2k)
    rw [hcard_F, hcard_F0]
    have hm_mem : ∀ j, (⟨m, hm⟩ : Fin (2 * k)) ∈ A j := by
      intro j
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun t _ => by omega, fun s hEq => by omega⟩
    have hA_card : ∀ j, (A0 j).card + 1 = (A j).card ∧ (A j).card ≤ 2 * k := by
      intro j
      refine ⟨?_, ?_⟩
      · have := Finset.card_erase_add_one (hm_mem j)
        exact this
      · calc (A j).card ≤ (Finset.univ : Finset (Fin (2 * k))).card := Finset.card_le_card (Finset.subset_univ _)
          _ = 2 * k := by simp
    have hRem_card : 2 * k ≤ Rem.card := by
      have hIm : Imφ.card = S.card := by
        rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_coe]
      have hS_le : S.card ≤ m := by
        calc S.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
          _ = m := by simp
      have hR : Rem.card = 4 * k - Imφ.card := by
        rw [Finset.card_sdiff]
        simp
      omega
    -- Real inequality: 2 * ∏ (A0 j).card ≤ ∏ (A j).card
    suffices hR_ineq : (2 : ℝ) * (∏ j ∈ Rem, ((A0 j).card : ℝ)) ≤ ∏ j ∈ Rem, ((A j).card : ℝ) by
      exact_mod_cast hR_ineq
    have hprod_le : (∏ j ∈ Rem, ((A0 j).card : ℝ)) * ((2 * k : ℝ) ^ Rem.card) ≤
        (∏ j ∈ Rem, ((A j).card : ℝ)) * ((2 * k - 1 : ℝ) ^ Rem.card) := by
      have h1 : ∀ j ∈ Rem, ((A0 j).card : ℝ) * (2 * k : ℝ) ≤ ((A j).card : ℝ) * (2 * k - 1 : ℝ) := by
        intro j _
        rcases hA_card j with ⟨heq, hle⟩
        have heqR : ((A0 j).card : ℝ) + 1 = ((A j).card : ℝ) := by exact_mod_cast heq
        have hleR : ((A j).card : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hle
        nlinarith
      have hprod := Finset.prod_le_prod (fun j _ => by positivity) h1
      simpa [Finset.prod_mul_distrib, Finset.prod_const] using hprod
    have hbern : (2 : ℝ) * (2 * k - 1 : ℝ) ^ Rem.card ≤ (2 * k : ℝ) ^ Rem.card := by
      have hpos1 : (0 : ℝ) < (2 * k - 1 : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have h1 : (2 : ℝ) ≤ (1 + 1 / (2 * k - 1 : ℝ)) ^ Rem.card := by
        have hge : (-2 : ℝ) ≤ 1 / (2 * k - 1 : ℝ) := by
          have : (0 : ℝ) < 1 / (2 * k - 1 : ℝ) := by positivity
          linarith
        have hstep := one_add_mul_le_pow hge Rem.card
        have hRC : (2 * k : ℝ) ≤ (Rem.card : ℝ) := by exact_mod_cast hRem_card
        have hfrac : (1 : ℝ) ≤ (Rem.card : ℝ) * (1 / (2 * k - 1 : ℝ)) := by
          rw [mul_one_div, one_le_div hpos1]
          linarith
        linarith
      have hrew : (1 + 1 / (2 * k - 1 : ℝ)) = (2 * k : ℝ) / (2 * k - 1 : ℝ) := by
        field_simp [hpos1.ne']
        ring
      rw [hrew, div_pow, le_div_iff₀ (pow_pos hpos1 _)] at h1
      exact h1
    have hpos_pow : (0 : ℝ) < (2 * k : ℝ) ^ Rem.card := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      positivity
    nlinarith [Finset.prod_nonneg (s := Rem) (f := fun j => ((A0 j).card : ℝ)) (fun _ _ => by positivity),
               Finset.prod_nonneg (s := Rem) (f := fun j => ((A j).card : ℝ)) (fun _ _ => by positivity)]
  · -- Empty fiber: both sides are 0
    have hF_empty : F.filter (fun X => firstHit X = φ) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hne
    have hF0_empty : F0.filter (fun X => firstHit X = φ) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun X hX => ?_
      have : X ∈ F.filter (fun X => firstHit X = φ) := by
        simp only [F0, Finset.mem_filter] at hX ⊢
        exact ⟨hX.1.1, hX.2⟩
      rw [hF_empty] at this
      exact Finset.notMem_empty X this
    rw [hF_empty, hF0_empty]
    simp

/-- General 1D stochastic domination for Boolean vectors: if conditional on every prefix
`x_i = false` has weight at most half the prefix weight, then any monotone function has
at least its uniform expectation. -/
private lemma monotone_dom_bool_vec :
    ∀ (n : ℕ) (μ : (Fin n → Bool) → ℝ),
      (∀ x, 0 ≤ μ x) →
      (∀ (m : ℕ) (hm : m < n) (y : Fin m → Bool),
        2 * ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
            (∀ i : Fin m, x ⟨i.val, by omega⟩ = y i) ∧ x ⟨m, hm⟩ = false), μ x ≤
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
            ∀ i : Fin m, x ⟨i.val, by omega⟩ = y i), μ x) →
      ∀ f : (Fin n → Bool) → ℝ,
        (∀ x y, (∀ i, x i ≤ y i) → f x ≤ f y) →
        ((∑ x : Fin n → Bool, μ x) / (2 : ℝ) ^ n) * (∑ x : Fin n → Bool, f x) ≤
          ∑ x : Fin n → Bool, μ x * f x := by
  intro n
  induction n with
  | zero =>
    intro μ _ _ f _
    have hsub : ∀ g : (Fin 0 → Bool) → ℝ, ∑ x : Fin 0 → Bool, g x = g Fin.elim0 := fun g =>
      Fintype.sum_unique g
    rw [hsub, hsub, hsub]
    simp
  | succ n ih =>
    intro μ hμ_nonneg hcond f hf_mono
    -- Split Fin (n + 1) → Bool into prefix y : Fin n → Bool and last bit b : Bool
    let snoc : (Fin n → Bool) → Bool → (Fin (n + 1) → Bool) := fun y b i =>
      if h : i.val < n then y ⟨i.val, h⟩ else b
    let μ' : (Fin n → Bool) → ℝ := fun y => μ (snoc y false) + μ (snoc y true)
    let f' : (Fin n → Bool) → ℝ := fun y => (f (snoc y false) + f (snoc y true)) / 2
    let hsnoc_equiv : ((Fin n → Bool) × Bool) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p => snoc p.1 p.2
        invFun := fun x => (fun i => x ⟨i.val, by omega⟩, x ⟨n, Nat.lt_succ_self n⟩)
        left_inv := fun ⟨y, b⟩ => by
          ext i
          · simp [snoc, i.isLt]
          · simp [snoc]
        right_inv := fun x => by
          funext i
          by_cases h : i.val < n
          · simp [snoc, h]
          · have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by change i.val = n; have := i.isLt; omega)
            subst hi
            simp [snoc] }
    have hsum_split : ∀ g : (Fin (n + 1) → Bool) → ℝ,
        ∑ x : Fin (n + 1) → Bool, g x =
          ∑ y : Fin n → Bool, (g (snoc y false) + g (snoc y true)) := by
      intro g
      rw [← Equiv.sum_comp hsnoc_equiv]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [hsnoc_equiv, add_comm]
    have hμ'_nonneg : ∀ y, 0 ≤ μ' y := fun y => add_nonneg (hμ_nonneg _) (hμ_nonneg _)
    -- Verify the inductive prefix condition for μ'
    have hμ'_cond : ∀ (m : ℕ) (hm : m < n) (z : Fin m → Bool),
        2 * ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool =>
            (∀ i : Fin m, y ⟨i.val, by omega⟩ = z i) ∧ y ⟨m, hm⟩ = false), μ' y ≤
          ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool =>
            ∀ i : Fin m, y ⟨i.val, by omega⟩ = z i), μ' y := by
      intro m hm z
      have h1 : ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool =>
            (∀ i : Fin m, y ⟨i.val, by omega⟩ = z i) ∧ y ⟨m, hm⟩ = false), μ' y =
          ∑ x ∈ Finset.univ.filter (fun x : Fin (n + 1) → Bool =>
            (∀ i : Fin m, x ⟨i.val, by omega⟩ = z i) ∧ x ⟨m, by omega⟩ = false), μ x := by
        rw [Finset.sum_filter, Finset.sum_filter, hsum_split]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hiff : ∀ b : Bool,
            ((∀ i : Fin m, snoc y b ⟨i.val, by omega⟩ = z i) ∧ snoc y b ⟨m, by omega⟩ = false) ↔
            ((∀ i : Fin m, y ⟨i.val, by omega⟩ = z i) ∧ y ⟨m, hm⟩ = false) := by
          intro b
          simp [snoc, hm, show ∀ i : Fin m, i.val < n from fun i => by omega]
        by_cases hP : (∀ i : Fin m, y ⟨i.val, by omega⟩ = z i) ∧ y ⟨m, hm⟩ = false
        · simp [μ', hP, (hiff false).mpr hP, (hiff true).mpr hP]
        · simp [hP, mt (hiff false).mp hP, mt (hiff true).mp hP]
      have h2 : ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool =>
            ∀ i : Fin m, y ⟨i.val, by omega⟩ = z i), μ' y =
          ∑ x ∈ Finset.univ.filter (fun x : Fin (n + 1) → Bool =>
            ∀ i : Fin m, x ⟨i.val, by omega⟩ = z i), μ x := by
        rw [Finset.sum_filter, Finset.sum_filter, hsum_split]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hiff : ∀ b : Bool,
            (∀ i : Fin m, snoc y b ⟨i.val, by omega⟩ = z i) ↔
            (∀ i : Fin m, y ⟨i.val, by omega⟩ = z i) := by
          intro b
          simp [snoc, show ∀ i : Fin m, i.val < n from fun i => by omega]
        by_cases hP : ∀ i : Fin m, y ⟨i.val, by omega⟩ = z i
        · simp [μ', hP, (hiff false).mpr hP, (hiff true).mpr hP]
        · simp [hP, mt (hiff false).mp hP, mt (hiff true).mp hP]
      rw [h1, h2]
      exact hcond m (by omega) z
    have hf'_mono : ∀ y₁ y₂, (∀ i, y₁ i ≤ y₂ i) → f' y₁ ≤ f' y₂ := by
      intro y₁ y₂ hle
      have h0 : f (snoc y₁ false) ≤ f (snoc y₂ false) := hf_mono _ _ fun i => by
        by_cases h : i.val < n <;> simp [snoc, h, hle]
      have h1 : f (snoc y₁ true) ≤ f (snoc y₂ true) := hf_mono _ _ fun i => by
        by_cases h : i.val < n <;> simp [snoc, h, hle]
      dsimp [f']
      linarith
    -- For each prefix y, apply hcond at coordinate n
    have hstep_y : ∀ y : Fin n → Bool,
        μ' y * f' y ≤ μ (snoc y false) * f (snoc y false) + μ (snoc y true) * f (snoc y true) := by
      intro y
      have hcy := hcond n (Nat.lt_succ_self n) y
      have hleft : ∑ x ∈ Finset.univ.filter (fun x : Fin (n + 1) → Bool =>
            (∀ i : Fin n, x ⟨i.val, by omega⟩ = y i) ∧ x ⟨n, Nat.lt_succ_self n⟩ = false), μ x =
          μ (snoc y false) := by
        have hsing : Finset.univ.filter (fun x : Fin (n + 1) → Bool =>
            (∀ i : Fin n, x ⟨i.val, by omega⟩ = y i) ∧ x ⟨n, Nat.lt_succ_self n⟩ = false) =
            {snoc y false} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨h1, h2⟩
            funext i
            by_cases h : i.val < n
            · simp [snoc, h, h1 ⟨i.val, h⟩]
            · have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by change i.val = n; have := i.isLt; omega)
              subst hi
              simp [snoc, h2]
          · rintro rfl
            exact ⟨fun i => by simp [snoc, i.isLt], by simp [snoc]⟩
        rw [hsing, Finset.sum_singleton]
      have hright : ∑ x ∈ Finset.univ.filter (fun x : Fin (n + 1) → Bool =>
            ∀ i : Fin n, x ⟨i.val, by omega⟩ = y i), μ x =
          μ (snoc y false) + μ (snoc y true) := by
        have hpair : Finset.univ.filter (fun x : Fin (n + 1) → Bool =>
            ∀ i : Fin n, x ⟨i.val, by omega⟩ = y i) =
            {snoc y false, snoc y true} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro h1
            cases hlast : x ⟨n, Nat.lt_succ_self n⟩
            · left
              funext i
              by_cases h : i.val < n
              · simp [snoc, h, h1 ⟨i.val, h⟩]
              · have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by change i.val = n; have := i.isLt; omega)
                subst hi; simp [snoc, hlast]
            · right
              funext i
              by_cases h : i.val < n
              · simp [snoc, h, h1 ⟨i.val, h⟩]
              · have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by change i.val = n; have := i.isLt; omega)
                subst hi; simp [snoc, hlast]
          · rintro (rfl | rfl) <;> (intro i; simp [snoc, i.isLt])
        rw [hpair, Finset.sum_pair]
        intro heq
        have := congrFun heq ⟨n, Nat.lt_succ_self n⟩
        simp [snoc] at this
      rw [hleft, hright] at hcy
      have hfle : f (snoc y false) ≤ f (snoc y true) := hf_mono _ _ fun i => by
        by_cases h : i.val < n <;> simp [snoc, h]
      dsimp [μ', f']
      nlinarith
    have hIH := ih μ' hμ'_nonneg hμ'_cond f' hf'_mono
    have hsum_μ : ∑ x : Fin (n + 1) → Bool, μ x = ∑ y : Fin n → Bool, μ' y := hsum_split μ
    have hsum_f : ∑ x : Fin (n + 1) → Bool, f x = 2 * ∑ y : Fin n → Bool, f' y := by
      rw [hsum_split f, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp [f']; ring
    have hsum_mf : ∑ x : Fin (n + 1) → Bool, μ x * f x =
        ∑ y : Fin n → Bool, (μ (snoc y false) * f (snoc y false) + μ (snoc y true) * f (snoc y true)) :=
      hsum_split (fun x => μ x * f x)
    calc
      ((∑ x : Fin (n + 1) → Bool, μ x) / (2 : ℝ) ^ (n + 1)) * (∑ x : Fin (n + 1) → Bool, f x)
          = ((∑ y : Fin n → Bool, μ' y) / (2 : ℝ) ^ n) * (∑ y : Fin n → Bool, f' y) := by
            rw [hsum_μ, hsum_f, pow_succ]
            ring
      _ ≤ ∑ y : Fin n → Bool, μ' y * f' y := hIH
      _ ≤ ∑ x : Fin (n + 1) → Bool, μ x * f x := by
            rw [hsum_mf]
            exact Finset.sum_le_sum fun y _ => hstep_y y

/-- Column-by-column stochastic domination for `C` independent columns each dominating `Unif(Bool^R)`. -/
private lemma monotone_dom_cols (R : ℕ) (ν : (Fin R → Bool) → ℝ)
    (hν_nonneg : ∀ v, 0 ≤ ν v)
    (hν_dom : ∀ g : (Fin R → Bool) → ℝ, (∀ u v, (∀ i, u i ≤ v i) → g u ≤ g v) →
      (1 / (2 : ℝ) ^ R) * (∑ v : Fin R → Bool, g v) ≤ ∑ v : Fin R → Bool, ν v * g v) :
    ∀ (C : ℕ) (f : (Fin C → Fin R → Bool) → ℝ),
      (∀ M₁ M₂, (∀ c r, M₁ c r ≤ M₂ c r) → f M₁ ≤ f M₂) →
      (1 / (2 : ℝ) ^ (C * R)) * (∑ M : Fin C → Fin R → Bool, f M) ≤
        ∑ M : Fin C → Fin R → Bool, (∏ c : Fin C, ν (M c)) * f M := by
  intro C
  induction C with
  | zero =>
    intro f _
    have hsub : ∀ g : (Fin 0 → Fin R → Bool) → ℝ,
        ∑ M : Fin 0 → Fin R → Bool, g M = g Fin.elim0 := fun g => Fintype.sum_unique g
    rw [hsub, hsub]
    simp
  | succ C ih =>
    intro f hf_mono
    let e : ((Fin R → Bool) × (Fin C → Fin R → Bool)) ≃ (Fin (C + 1) → Fin R → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun M => (M 0, fun c => M c.succ)
        left_inv := fun ⟨v, M⟩ => by
          ext i <;> simp
        right_inv := fun M => by
          funext c
          refine Fin.cases ?_ (fun c' => ?_) c <;> simp }
    have he_eq : ∀ (v : Fin R → Bool) (M : Fin C → Fin R → Bool),
        e (v, M) 0 = v ∧ ∀ c : Fin C, e (v, M) c.succ = M c := by
      intro v M
      exact ⟨by simp [e], fun c => by simp [e]⟩
    have hsum_e : ∀ g : (Fin (C + 1) → Fin R → Bool) → ℝ,
        ∑ M : Fin (C + 1) → Fin R → Bool, g M =
          ∑ v : Fin R → Bool, ∑ M : Fin C → Fin R → Bool, g (e (v, M)) := by
      intro g
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hstep1 :
        (1 / (2 : ℝ) ^ ((C + 1) * R)) * (∑ M : Fin (C + 1) → Fin R → Bool, f M) ≤
          ∑ v : Fin R → Bool, (1 / (2 : ℝ) ^ R) *
            (∑ M : Fin C → Fin R → Bool, (∏ c : Fin C, ν (M c)) * f (e (v, M))) := by
      rw [hsum_e f, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      have hv_mono : ∀ M₁ M₂ : Fin C → Fin R → Bool,
          (∀ c r, M₁ c r ≤ M₂ c r) → f (e (v, M₁)) ≤ f (e (v, M₂)) := by
        intro M₁ M₂ hle
        refine hf_mono _ _ fun c r => ?_
        refine Fin.cases ?_ (fun c' => ?_) c
        · rw [(he_eq v M₁).1, (he_eq v M₂).1]
        · rw [(he_eq v M₁).2 c', (he_eq v M₂).2 c']
          exact hle c' r
      have hIH := ih (fun M => f (e (v, M))) hv_mono
      have hpow : (1 / (2 : ℝ) ^ ((C + 1) * R)) = (1 / (2 : ℝ) ^ R) * (1 / (2 : ℝ) ^ (C * R)) := by
        rw [Nat.succ_mul, pow_add, mul_comm ((2 : ℝ) ^ (C * R)), one_div_mul_one_div]
      rw [hpow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hIH (by positivity)
    have hstep2 :
        ∑ v : Fin R → Bool, (1 / (2 : ℝ) ^ R) *
          (∑ M : Fin C → Fin R → Bool, (∏ c : Fin C, ν (M c)) * f (e (v, M))) ≤
          ∑ v : Fin R → Bool, ν v *
            (∑ M : Fin C → Fin R → Bool, (∏ c : Fin C, ν (M c)) * f (e (v, M))) := by
      rw [← Finset.mul_sum]
      refine hν_dom (fun v => ∑ M : Fin C → Fin R → Bool, (∏ c : Fin C, ν (M c)) * f (e (v, M))) ?_
      intro v₁ v₂ hv
      refine Finset.sum_le_sum fun M _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun c _ => hν_nonneg (M c))
      refine hf_mono _ _ fun c r => ?_
      refine Fin.cases ?_ (fun c' => ?_) c
      · rw [(he_eq v₁ M).1, (he_eq v₂ M).1]
        exact hv r
      · rw [(he_eq v₁ M).2 c', (he_eq v₂ M).2 c']
    calc
      (1 / (2 : ℝ) ^ ((C + 1) * R)) * (∑ M : Fin (C + 1) → Fin R → Bool, f M)
          ≤ ∑ v : Fin R → Bool, ν v *
              (∑ M : Fin C → Fin R → Bool, (∏ c : Fin C, ν (M c)) * f (e (v, M))) :=
            hstep1.trans hstep2
      _ = ∑ M : Fin (C + 1) → Fin R → Bool, (∏ c : Fin (C + 1), ν (M c)) * f M := by
            rw [hsum_e]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun M _ => ?_
            rw [Fin.prod_univ_succ, (he_eq v M).1]
            simp_rw [(he_eq v M).2]
            ring

/-- Exact finite He-Kwan coupling: `probMatrixUniversal k (2 * k) C ≤ probUniversal k (C * (4 * k))`. -/
private lemma probMatrixUniversal_le_probUniversal (k C : ℕ) (hk : 1 ≤ k) :
    probMatrixUniversal k (2 * k) C ≤ probUniversal k (C * (4 * k)) := by
  let R := 2 * k
  let s := 4 * k
  have hRpos : 0 < R := by omega
  -- Define single-column distribution ν on Fin R → Bool induced by uniform X : Fin s → Fin R
  let ν : (Fin R → Bool) → ℝ := fun v =>
    ((Finset.univ.filter (fun X : Fin s → Fin R => colHit X = v)).card : ℝ) / ((R : ℝ) ^ s)
  have hν_nonneg : ∀ v, 0 ≤ ν v := fun v => by positivity
  have hν_sum : ∑ v : Fin R → Bool, ν v = 1 := by
    simp only [ν, ← Finset.sum_div]
    have hcard : ∑ v : Fin R → Bool,
        (Finset.univ.filter (fun X : Fin s → Fin R => colHit X = v)).card = R ^ s := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := fun X : Fin s → Fin R => colHit X)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      simp
    rw [show (∑ v : Fin R → Bool, ((Finset.univ.filter (fun X : Fin s → Fin R => colHit X = v)).card : ℝ)) =
        ((R ^ s : ℕ) : ℝ) by exact_mod_cast hcard, Nat.cast_pow,
        div_self (pow_ne_zero s (Nat.cast_ne_zero.mpr hRpos.ne'))]
  have hν_dom : ∀ g : (Fin R → Bool) → ℝ, (∀ u v, (∀ i, u i ≤ v i) → g u ≤ g v) →
      (1 / (2 : ℝ) ^ R) * (∑ v : Fin R → Bool, g v) ≤ ∑ v : Fin R → Bool, ν v * g v := by
    intro g hg
    have hdom := monotone_dom_bool_vec R ν hν_nonneg ?_ g hg
    · rwa [hν_sum] at hdom
    · intro m hm y
      simp only [ν, ← Finset.sum_div, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hLHS : ∑ v ∈ Finset.univ.filter (fun v : Fin R → Bool =>
            (∀ i : Fin m, v ⟨i.val, by omega⟩ = y i) ∧ v ⟨m, hm⟩ = false),
          (Finset.univ.filter (fun X : Fin s → Fin R => colHit X = v)).card =
          (Finset.univ.filter (fun X : Fin s → Fin R =>
            (∀ i : Fin m, colHit X ⟨i.val, by omega⟩ = y i) ∧ colHit X ⟨m, hm⟩ = false)).card := by
        rw [Finset.card_eq_sum_card_fiberwise
          (f := fun X : Fin s → Fin R => colHit X)
          (t := Finset.univ.filter (fun v : Fin R → Bool =>
            (∀ i : Fin m, v ⟨i.val, by omega⟩ = y i) ∧ v ⟨m, hm⟩ = false))]
        · refine Finset.sum_congr rfl fun v hv => ?_
          congr 1; ext X
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          exact ⟨fun h => ⟨by rw [h]; exact hv, h⟩, fun h => h.2⟩
        · intro X hX
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
          exact hX
      have hRHS : ∑ v ∈ Finset.univ.filter (fun v : Fin R → Bool =>
            ∀ i : Fin m, v ⟨i.val, by omega⟩ = y i),
          (Finset.univ.filter (fun X : Fin s → Fin R => colHit X = v)).card =
          (Finset.univ.filter (fun X : Fin s → Fin R =>
            ∀ i : Fin m, colHit X ⟨i.val, by omega⟩ = y i)).card := by
        rw [Finset.card_eq_sum_card_fiberwise
          (f := fun X : Fin s → Fin R => colHit X)
          (t := Finset.univ.filter (fun v : Fin R → Bool =>
            ∀ i : Fin m, v ⟨i.val, by omega⟩ = y i))]
        · refine Finset.sum_congr rfl fun v hv => ?_
          congr 1; ext X
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          exact ⟨fun h => ⟨by rw [h]; exact hv, h⟩, fun h => h.2⟩
        · intro X hX
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
          exact hX
      have hnat := colHit_prefix_false_le_half k m hk hm y
      exact_mod_cast (by rw [hLHS, hRHS]; exact hnat)
  -- Apply column-by-column domination to f(M) = 1_{MatrixUniversal k (flip M)}
  let f : (Fin C → Fin R → Bool) → ℝ := fun M =>
    if MatrixUniversal k (fun r c => M c r) then 1 else 0
  have hf_mono : ∀ M₁ M₂, (∀ c r, M₁ c r ≤ M₂ c r) → f M₁ ≤ f M₂ := by
    intro M₁ M₂ hle
    dsimp [f]
    split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 (matrixUniversal_mono (fun r c => hle c r) h1)).elim
    · norm_num
    · exact le_rfl
  have hcol_dom := monotone_dom_cols R ν hν_nonneg hν_dom C f hf_mono
  -- Identify LHS with probMatrixUniversal k R C
  have hLHS_eq : (1 / (2 : ℝ) ^ (C * R)) * (∑ M : Fin C → Fin R → Bool, f M) =
      probMatrixUniversal k R C := by
    unfold probMatrixUniversal
    rw [one_div_mul_eq_div, mul_comm C R]
    congr 1
    let flipE : (Fin C → Fin R → Bool) ≃ (Fin R → Fin C → Bool) :=
      { toFun := fun M r c => M c r
        invFun := fun M c r => M r c
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp flipE.symm]
    simp only [f, flipE, Equiv.coe_fn_symm_mk, Finset.sum_boole]
  -- Identify RHS with #{B | MatrixUniversal k (blockMatrix B)} / R^(C*s)
  have hRHS_eq : ∑ M : Fin C → Fin R → Bool, (∏ c : Fin C, ν (M c)) * f M =
      ((Finset.univ.filter (fun B : Fin (C * s) → Fin R =>
        MatrixUniversal k (blockMatrix B))).card : ℝ) / ((R : ℝ) ^ (C * s)) := by
    -- Bijection between B : Fin (C * s) → Fin R and col-blocks X : Fin C → Fin s → Fin R
    have hspos : 0 < s := by omega
    let splitB : (Fin (C * s) → Fin R) ≃ (Fin C → Fin s → Fin R) :=
      { toFun := fun B c j => B ⟨c.val * s + j.val, by have := c.isLt; nlinarith [j.isLt]⟩
        invFun := fun X idx =>
          X ⟨idx.val / s, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (mul_comm C s))⟩
            ⟨idx.val % s, Nat.mod_lt _ hspos⟩
        left_inv := fun B => by
          funext idx
          dsimp
          congr 1
          exact Fin.ext (Nat.div_add_mod' idx.val s)
        right_inv := fun X => by
          funext c j
          have h1 : (c.val * s + j.val) / s = c.val := by
            rw [add_comm, Nat.add_mul_div_right _ _ hspos, Nat.div_eq_of_lt j.isLt, zero_add]
          have h2 : (c.val * s + j.val) % s = j.val := by
            rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
          simp [h1, h2] }
    have hsplit_hit : ∀ B : Fin (C * s) → Fin R, ∀ r c,
        colHit (splitB B c) r = blockMatrix B r c := fun _ _ _ => rfl
    have hprod_ν : ∀ M : Fin C → Fin R → Bool,
        ∏ c : Fin C, ν (M c) =
          ((Finset.univ.filter (fun X : Fin C → Fin s → Fin R =>
            ∀ c, colHit (X c) = M c)).card : ℝ) / ((R : ℝ) ^ (C * s)) := by
      intro M
      simp only [ν, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← pow_mul, mul_comm s C]
      congr 1
      have hcard_pi : (Finset.univ.filter (fun X : Fin C → Fin s → Fin R =>
          ∀ c, colHit (X c) = M c)).card =
          ∏ c : Fin C, (Finset.univ.filter (fun x : Fin s → Fin R => colHit x = M c)).card := by
        rw [← Fintype.card_piFinset]
        congr 1
        ext X
        simp [Fintype.mem_piFinset]
      exact_mod_cast hcard_pi.symm
    simp_rw [hprod_ν, div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    have hsum_B :
        (Finset.univ.filter (fun B : Fin (C * s) → Fin R =>
          MatrixUniversal k (blockMatrix B))).card =
        (Finset.univ.filter (fun X : Fin C → Fin s → Fin R =>
          MatrixUniversal k (fun r c => colHit (X c) r))).card := by
      refine Finset.card_bij (fun B _ => splitB B) ?_ ?_ ?_
      · intro B hB
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
        simpa [hsplit_hit B] using hB
      · intro B₁ _ B₂ _ h
        exact splitB.injective h
      · intro X hX
        refine ⟨splitB.symm X, ?_, splitB.apply_symm_apply X⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
        have hEq : blockMatrix (splitB.symm X) = (fun r c => colHit (X c) r) := by
          funext r c
          rw [← hsplit_hit (splitB.symm X) r c, splitB.apply_symm_apply]
        rw [hEq]
        exact hX
    rw [hsum_B]
    have hfib :
        (Finset.univ.filter (fun X : Fin C → Fin s → Fin R =>
          MatrixUniversal k (fun r c => colHit (X c) r))).card =
        ∑ M ∈ Finset.univ.filter (fun M : Fin C → Fin R → Bool =>
            MatrixUniversal k (fun r c => M c r)),
          (Finset.univ.filter (fun X : Fin C → Fin s → Fin R =>
            ∀ c, colHit (X c) = M c)).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun X : Fin C → Fin s → Fin R => fun c => colHit (X c))
        (t := Finset.univ.filter (fun M : Fin C → Fin R → Bool =>
            MatrixUniversal k (fun r c => M c r)))]
      · refine Finset.sum_congr rfl fun M hM => ?_
        congr 1; ext X
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
        constructor
        · intro h c
          exact congrFun h.2 c
        · intro h
          refine ⟨?_, funext h⟩
          have hmat : (fun r c => colHit (X c) r) = (fun r c => M c r) := by
            funext r c
            rw [h c]
          rw [hmat]
          exact hM
      · intro X hX
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
        exact hX
    rw [hfib, Finset.sum_filter]
    push_cast
    refine Finset.sum_congr rfl fun M _ => ?_
    dsimp [f]
    split_ifs <;> ring
  rw [hLHS_eq, hRHS_eq] at hcol_dom
  exact hcol_dom.trans (blockMatrix_prob_le_probUniversal k R C s hRpos)

end Coupling

/-! ## Section 3: Greedy Scan Bijection and Single-Strip Failure Bound -/

section GreedyScan

/-- Progress of the greedy left-to-right scan for `row 0, ..., row (L - 1)` in strip `X`. -/
private def greedyProg {R W L : ℕ} (X : Fin R → Fin W → Bool) (row : Fin L → Fin R) :
    (c : ℕ) → c ≤ W → ℕ
  | 0, _ => 0
  | c + 1, hc =>
    let p := greedyProg X row c (Nat.le_of_succ_le hc)
    if h : p < L then
      if X (row ⟨p, h⟩) ⟨c, hc⟩ then p + 1 else p
    else
      p

private lemma greedyProg_le {R W L : ℕ} (X : Fin R → Fin W → Bool) (row : Fin L → Fin R) :
    ∀ (c : ℕ) (hc : c ≤ W), greedyProg X row c hc ≤ L
  | 0, _ => Nat.zero_le L
  | c + 1, hc => by
    simp only [greedyProg]
    split_ifs with h1 h2
    · omega
    · exact le_of_lt h1
    · exact greedyProg_le X row c (Nat.le_of_succ_le hc)

private lemma greedyProg_step_le {R W L : ℕ} (X : Fin R → Fin W → Bool) (row : Fin L → Fin R)
    (c : ℕ) (hc : c + 1 ≤ W) :
    greedyProg X row c (Nat.le_of_succ_le hc) ≤ greedyProg X row (c + 1) hc := by
  simp only [greedyProg]
  split_ifs <;> omega

private lemma greedyProg_step_le_succ {R W L : ℕ} (X : Fin R → Fin W → Bool) (row : Fin L → Fin R)
    (c : ℕ) (hc : c + 1 ≤ W) :
    greedyProg X row (c + 1) hc ≤ greedyProg X row c (Nat.le_of_succ_le hc) + 1 := by
  simp only [greedyProg]
  split_ifs <;> omega

private lemma greedyProg_mono {R W L : ℕ} (X : Fin R → Fin W → Bool) (row : Fin L → Fin R)
    {c₁ c₂ : ℕ} (hc₁ : c₁ ≤ W) (hc₂ : c₂ ≤ W) (hle : c₁ ≤ c₂) :
    greedyProg X row c₁ hc₁ ≤ greedyProg X row c₂ hc₂ := by
  induction c₂ with
  | zero =>
    have h0 : c₁ = 0 := by omega
    subst h0; exact le_rfl
  | succ c₂ ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.le_of_succ_le hc₂) (Nat.lt_succ_iff.mp hlt)).trans
        (greedyProg_step_le X row c₂ hc₂)

private lemma greedyProg_congr {R W L : ℕ} {X₁ X₂ : Fin R → Fin W → Bool} {row : Fin L → Fin R}
    (h : ∀ i : Fin L, ∀ c : Fin W, X₁ (row i) c = X₂ (row i) c) :
    ∀ (c : ℕ) (hc : c ≤ W), greedyProg X₁ row c hc = greedyProg X₂ row c hc
  | 0, _ => rfl
  | c + 1, hc => by
    simp only [greedyProg, greedyProg_congr h c (Nat.le_of_succ_le hc)]
    by_cases h1 : greedyProg X₂ row c (Nat.le_of_succ_le hc) < L
    · simp only [h1, dite_true, h ⟨_, h1⟩ ⟨c, hc⟩]
    · simp only [h1, dite_false]

/-- If the greedy scan reaches `L`, there exist strictly increasing columns hitting `row 0, ..., row (L - 1)`. -/
private lemma greedyProg_exists_cols {R W L : ℕ} (X : Fin R → Fin W → Bool) (row : Fin L → Fin R)
    (hdone : greedyProg X row W le_rfl = L) :
    ∃ col : Fin L → Fin W, StrictMono col ∧ ∀ i : Fin L, X (row i) (col i) = true := by
  have hex : ∀ i : Fin L, ∃ c : Fin W,
      greedyProg X row c.val (le_of_lt c.isLt) = i.val ∧
      greedyProg X row (c.val + 1) c.isLt = i.val + 1 := by
    intro i
    let T : Finset (Fin (W + 1)) := Finset.univ.filter (fun c : Fin (W + 1) =>
      i.val + 1 ≤ greedyProg X row c.val (Nat.lt_succ_iff.mp c.isLt))
    have hT : T.Nonempty := by
      refine ⟨⟨W, Nat.lt_succ_self W⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [hdone]; exact i.isLt
    let m : Fin (W + 1) := T.min' hT
    have hm_mem : i.val + 1 ≤ greedyProg X row m.val (Nat.lt_succ_iff.mp m.isLt) :=
      (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
    have hm_pos : 0 < m.val := by
      by_contra h0
      have hm_zero : m = ⟨0, Nat.zero_lt_succ W⟩ := Fin.ext (by change m.val = 0; omega)
      rw [hm_zero] at hm_mem
      simp [greedyProg] at hm_mem
    let c : Fin W := ⟨m.val - 1, by have := m.isLt; omega⟩
    have hc_succ : c.val + 1 = m.val := by dsimp [c]; omega
    have hprev_lt : greedyProg X row c.val (le_of_lt c.isLt) < i.val + 1 := by
      by_contra hge
      push Not at hge
      have hc_in : (⟨c.val, by omega⟩ : Fin (W + 1)) ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
      have hle := Finset.min'_le T ⟨c.val, by omega⟩ hc_in
      change m.val ≤ c.val at hle
      omega
    have hstep := greedyProg_step_le_succ X row c.val c.isLt
    have hm_eq_prog : greedyProg X row (c.val + 1) c.isLt =
        greedyProg X row m.val (Nat.lt_succ_iff.mp m.isLt) := by
      congr 1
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
    simp only [greedyProg, h1, i.isLt, dite_true] at h2
    cases hval : X (row i) (col i)
    · simp only [Fin.eta, hval, Bool.false_eq_true, ↓reduceIte] at h2
      omega
    · rfl

/-- Number of `true` entries in the prefix `0, ..., c - 1` of `v : Fin W → Bool`. -/
private def countPrefix {W : ℕ} (v : Fin W → Bool) : (c : ℕ) → c ≤ W → ℕ
  | 0, _ => 0
  | c + 1, hc => countPrefix v c (Nat.le_of_succ_le hc) + if v ⟨c, hc⟩ then 1 else 0

private lemma sum_pow_countPrefix (W : ℕ) (x : ℝ) :
    ∑ v : Fin W → Bool, x ^ (countPrefix v W le_rfl) = (1 + x) ^ W := by
  induction W with
  | zero =>
    rw [Fintype.sum_unique]
    simp [countPrefix]
  | succ W ih =>
    let snoc : (Fin W → Bool) → Bool → (Fin (W + 1) → Bool) := fun y b i =>
      if h : i.val < W then y ⟨i.val, h⟩ else b
    let e : ((Fin W → Bool) × Bool) ≃ (Fin (W + 1) → Bool) :=
      { toFun := fun p => snoc p.1 p.2
        invFun := fun v => (fun i => v ⟨i.val, by omega⟩, v ⟨W, Nat.lt_succ_self W⟩)
        left_inv := fun ⟨y, b⟩ => by
          ext i
          · simp [snoc, i.isLt]
          · simp [snoc]
        right_inv := fun v => by
          funext i
          by_cases h : i.val < W
          · simp [snoc, h]
          · have hi : i = ⟨W, Nat.lt_succ_self W⟩ := Fin.ext (by change i.val = W; have := i.isLt; omega)
            subst hi
            simp [snoc] }
    have hpref : ∀ (y : Fin W → Bool) (b : Bool) (c : ℕ) (hc : c ≤ W),
        countPrefix (snoc y b) c (Nat.le_succ_of_le hc) = countPrefix y c hc := by
      intro y b c
      induction c with
      | zero => intro _; rfl
      | succ c ihc =>
        intro hc
        simp only [countPrefix, ihc (Nat.le_of_succ_le hc), snoc, Nat.lt_of_succ_le hc, dite_true]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hsplit : ∀ y : Fin W → Bool,
        ∑ b : Bool, x ^ (countPrefix (e (y, b)) (W + 1) le_rfl) =
          (1 + x) * x ^ (countPrefix y W le_rfl) := by
      intro y
      simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk, countPrefix, hpref y _ W le_rfl,
        snoc, lt_irrefl, dite_false, ↓reduceIte, Bool.false_eq_true, add_zero, pow_succ]
      ring
    simp_rw [hsplit]
    rw [← Finset.mul_sum, ih, pow_succ']

/-- Single-strip failure probability bound: for any `1 ≤ R`, `L ≤ b`, and `row : Fin L → Fin R`,
the fraction of `R × 4b` Boolean matrices failing the greedy scan is at most `(16 / 27)^b`. -/
private lemma prob_greedyProg_fail_le {R b L : ℕ} (hR : 0 < R) (hLb : L ≤ b)
    (row : Fin L → Fin R) :
    ((Finset.univ.filter (fun X : Fin R → Fin (4 * b) → Bool =>
        greedyProg X row (4 * b) le_rfl < L)).card : ℝ) / (2 : ℝ) ^ (R * (4 * b)) ≤
      (16 / 27 : ℝ) ^ b := by
  let W := 4 * b
  let r0 : Fin R := ⟨0, hR⟩
  -- Forward bijection Φ swaps row r0 with the probed row in each column
  let probeX : (Fin R → Fin W → Bool) → Fin W → Fin R := fun X c =>
    if h : greedyProg X row c.val (le_of_lt c.isLt) < L then
      row ⟨greedyProg X row c.val (le_of_lt c.isLt), h⟩
    else r0
  let Φ : (Fin R → Fin W → Bool) → (Fin R → Fin W → Bool) := fun X a c =>
    X (Equiv.swap r0 (probeX X c) a) c
  -- Inverse bijection Ψ reconstructs the probed row solely from row r0 of Y
  let probeY : (Fin R → Fin W → Bool) → Fin W → Fin R := fun Y c =>
    if h : countPrefix (fun j => Y r0 j) c.val (le_of_lt c.isLt) < L then
      row ⟨countPrefix (fun j => Y r0 j) c.val (le_of_lt c.isLt), h⟩
    else r0
  let Ψ : (Fin R → Fin W → Bool) → (Fin R → Fin W → Bool) := fun Y a c =>
    Y (Equiv.swap r0 (probeY Y c) a) c
  have hA : ∀ (X : Fin R → Fin W → Bool) (c : ℕ) (hc : c ≤ W),
      min L (countPrefix (fun j => Φ X r0 j) c hc) = greedyProg X row c hc := by
    intro X c
    induction c with
    | zero => intro _; simp [countPrefix, greedyProg]
    | succ c ih =>
      intro hc
      have hih := ih (Nat.le_of_succ_le hc)
      simp only [countPrefix, greedyProg]
      by_cases hp : greedyProg X row c (Nat.le_of_succ_le hc) < L
      · have hcp : countPrefix (fun j => Φ X r0 j) c (Nat.le_of_succ_le hc) =
            greedyProg X row c (Nat.le_of_succ_le hc) := by
          omega
        have hbit : Φ X r0 ⟨c, hc⟩ = X (row ⟨greedyProg X row c (Nat.le_of_succ_le hc), hp⟩) ⟨c, hc⟩ := by
          simp only [Φ, probeX, hp, dite_true, Equiv.swap_apply_left]
        rw [hcp]
        simp only [hbit, hp, dite_true]
        by_cases hx : X (row ⟨greedyProg X row c (Nat.le_of_succ_le hc), hp⟩) ⟨c, hc⟩ = true <;>
          simp [hx] <;> omega
      · have hge : L ≤ countPrefix (fun j => Φ X r0 j) c (Nat.le_of_succ_le hc) := by
          have hleL := greedyProg_le X row c (Nat.le_of_succ_le hc)
          omega
        simp only [hp, dite_false]
        have hleL := greedyProg_le X row c (Nat.le_of_succ_le hc)
        omega
  have hB : ∀ (Y : Fin R → Fin W → Bool) (c : ℕ) (hc : c ≤ W),
      greedyProg (Ψ Y) row c hc = min L (countPrefix (fun j => Y r0 j) c hc) := by
    intro Y c
    induction c with
    | zero => intro _; simp [countPrefix, greedyProg]
    | succ c ih =>
      intro hc
      have hih := ih (Nat.le_of_succ_le hc)
      simp only [countPrefix, greedyProg, hih]
      by_cases hcp : countPrefix (fun j => Y r0 j) c (Nat.le_of_succ_le hc) < L
      · have hmin : min L (countPrefix (fun j => Y r0 j) c (Nat.le_of_succ_le hc)) =
            countPrefix (fun j => Y r0 j) c (Nat.le_of_succ_le hc) := min_eq_right (le_of_lt hcp)
        simp only [hmin, hcp, dite_true]
        have hbit : Ψ Y (row ⟨countPrefix (fun j => Y r0 j) c (Nat.le_of_succ_le hc), hcp⟩) ⟨c, hc⟩ =
            Y r0 ⟨c, hc⟩ := by
          simp only [Ψ, probeY, hcp, dite_true, Equiv.swap_apply_right]
        simp only [hbit]
        by_cases hy : Y r0 ⟨c, hc⟩ = true <;> simp [hy] <;> omega
      · have hmin : min L (countPrefix (fun j => Y r0 j) c (Nat.le_of_succ_le hc)) = L :=
          min_eq_left (by omega)
        simp only [hmin, lt_irrefl, dite_false]
        omega
  have hΨΦ : ∀ X, Ψ (Φ X) = X := by
    intro X
    funext a c
    have hprobe : probeY (Φ X) c = probeX X c := by
      have hAc := hA X c.val (le_of_lt c.isLt)
      simp only [probeY, probeX]
      by_cases hp : greedyProg X row c.val (le_of_lt c.isLt) < L
      · have hcp : countPrefix (fun j => Φ X r0 j) c.val (le_of_lt c.isLt) =
            greedyProg X row c.val (le_of_lt c.isLt) := by omega
        simp [hcp, hp]
      · have hcp : ¬ countPrefix (fun j => Φ X r0 j) c.val (le_of_lt c.isLt) < L := by
          have := greedyProg_le X row c.val (le_of_lt c.isLt)
          omega
        simp [hcp, hp]
    simp only [Ψ, Φ, hprobe, Equiv.swap_apply_self]
  have hΦΨ : ∀ Y, Φ (Ψ Y) = Y := by
    intro Y
    funext a c
    have hprobe : probeX (Ψ Y) c = probeY Y c := by
      have hBc := hB Y c.val (le_of_lt c.isLt)
      simp only [probeX, probeY]
      by_cases hcp : countPrefix (fun j => Y r0 j) c.val (le_of_lt c.isLt) < L
      · have hp : greedyProg (Ψ Y) row c.val (le_of_lt c.isLt) =
            countPrefix (fun j => Y r0 j) c.val (le_of_lt c.isLt) := by omega
        simp [hp, hcp]
      · have hp : ¬ greedyProg (Ψ Y) row c.val (le_of_lt c.isLt) < L := by omega
        simp [hp, hcp]
    simp only [Φ, Ψ, hprobe, Equiv.swap_apply_self]
  have hcard_bij :
      (Finset.univ.filter (fun X : Fin R → Fin W → Bool => greedyProg X row W le_rfl < L)).card =
      (Finset.univ.filter (fun Y : Fin R → Fin W → Bool =>
        countPrefix (fun j => Y r0 j) W le_rfl < L)).card := by
    refine Finset.card_bij (fun X _ => Φ X) ?_ ?_ ?_
    · intro X hX
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
      have := hA X W le_rfl
      omega
    · intro X₁ _ X₂ _ heq
      have := congrArg Ψ heq
      rwa [hΨΦ, hΨΦ] at this
    · intro Y hY
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY
      refine ⟨Ψ Y, ?_, hΦΨ Y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hB Y W le_rfl
      omega
  -- Factor out row r0 from the other (R - 1) rows
  let splitRow : (Fin R → Fin W → Bool) ≃ (Fin W → Bool) × ({r : Fin R // r ≠ r0} → Fin W → Bool) :=
    { toFun := fun Y => (Y r0, fun r => Y r.1)
      invFun := fun p r => if h : r = r0 then p.1 else p.2 ⟨r, h⟩
      left_inv := fun Y => by
        funext r
        by_cases h : r = r0 <;> simp [h]
      right_inv := fun ⟨v, rest⟩ => by
        ext i
        · simp
        · simp [i.2] }
  have hcard_split :
      (Finset.univ.filter (fun Y : Fin R → Fin W → Bool =>
        countPrefix (fun j => Y r0 j) W le_rfl < L)).card =
      (Finset.univ.filter (fun v : Fin W → Bool => countPrefix v W le_rfl < L)).card *
        2 ^ ((R - 1) * W) := by
    let S := (Finset.univ.filter (fun v : Fin W → Bool => countPrefix v W le_rfl < L)) ×ˢ
      (Finset.univ : Finset ({r : Fin R // r ≠ r0} → Fin W → Bool))
    have hcard_rest : Fintype.card ({r : Fin R // r ≠ r0} → Fin W → Bool) = 2 ^ ((R - 1) * W) := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, ← pow_mul, mul_comm]
    have hS : S.card =
        (Finset.univ.filter (fun v : Fin W → Bool => countPrefix v W le_rfl < L)).card *
          2 ^ ((R - 1) * W) := by
      simp [S, hcard_rest]
    rw [← hS]
    refine Finset.card_bij (fun Y _ => splitRow Y) ?_ ?_ ?_
    · intro Y hY
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY
      simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
        splitRow, Equiv.coe_fn_mk]
      exact hY
    · intro Y₁ _ Y₂ _ heq
      exact splitRow.injective heq
    · intro p hp
      simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
      refine ⟨splitRow.symm p, ?_, splitRow.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, splitRow, Equiv.coe_fn_symm_mk,
        dite_true]
      exact hp
  -- Cancel 2^((R - 1) * W) and apply Markov with x = 1 / 3
  have hprob_eq :
      ((Finset.univ.filter (fun X : Fin R → Fin W → Bool =>
          greedyProg X row W le_rfl < L)).card : ℝ) / (2 : ℝ) ^ (R * W) =
      ((Finset.univ.filter (fun v : Fin W → Bool =>
          countPrefix v W le_rfl < L)).card : ℝ) / (2 : ℝ) ^ W := by
    rw [hcard_bij, hcard_split, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hRW : R * W = W + (R - 1) * W := by
      have : R = 1 + (R - 1) := by omega
      conv_lhs => rw [this, Nat.add_mul, one_mul]
    rw [hRW, pow_add, mul_div_mul_right _ _ (by positivity)]
  rw [hprob_eq]
  have hcard_le :
      ((Finset.univ.filter (fun v : Fin W → Bool => countPrefix v W le_rfl < L)).card : ℝ) *
          (1 / 3 : ℝ) ^ b ≤
        (4 / 3 : ℝ) ^ (4 * b) := by
    have hsum_le :
        ((Finset.univ.filter (fun v : Fin W → Bool => countPrefix v W le_rfl < L)).card : ℝ) *
            (1 / 3 : ℝ) ^ b ≤
          ∑ v : Fin W → Bool, (1 / 3 : ℝ) ^ (countPrefix v W le_rfl) := by
      calc
        ((Finset.univ.filter (fun v : Fin W → Bool => countPrefix v W le_rfl < L)).card : ℝ) *
            (1 / 3 : ℝ) ^ b
            = ∑ v ∈ Finset.univ.filter (fun v : Fin W → Bool => countPrefix v W le_rfl < L),
                (1 / 3 : ℝ) ^ b := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin W → Bool => countPrefix v W le_rfl < L),
              (1 / 3 : ℝ) ^ (countPrefix v W le_rfl) := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hlt : countPrefix v W le_rfl < L := (Finset.mem_filter.mp hv).2
              exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        _ ≤ ∑ v : Fin W → Bool, (1 / 3 : ℝ) ^ (countPrefix v W le_rfl) := by
              exact Finset.sum_le_univ_sum_of_nonneg fun v => by positivity
    have heq := sum_pow_countPrefix W (1 / 3 : ℝ)
    have h13 : (1 + 1 / 3 : ℝ) = 4 / 3 := by norm_num
    rw [h13] at heq
    exact hsum_le.trans_eq heq
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ W := by positivity
  have hpos2 : (0 : ℝ) < (1 / 3 : ℝ) ^ b := by positivity
  rw [div_le_iff₀ hpos1]
  have hpow_eq : (16 / 27 : ℝ) ^ b * (2 : ℝ) ^ (4 * b) * (1 / 3 : ℝ) ^ b = (4 / 3 : ℝ) ^ (4 * b) := by
    rw [show (2 : ℝ) ^ (4 * b) = ((2 : ℝ) ^ 4) ^ b by rw [pow_mul],
      show (4 / 3 : ℝ) ^ (4 * b) = ((4 / 3 : ℝ) ^ 4) ^ b by rw [pow_mul],
      ← mul_pow, ← mul_pow]
    congr 1
    norm_num
  have hmul :
      ((Finset.univ.filter (fun v : Fin W → Bool => countPrefix v W le_rfl < L)).card : ℝ) *
          (1 / 3 : ℝ) ^ b ≤
        ((16 / 27 : ℝ) ^ b * (2 : ℝ) ^ W) * (1 / 3 : ℝ) ^ b := by
    calc
      ((Finset.univ.filter (fun v : Fin W → Bool => countPrefix v W le_rfl < L)).card : ℝ) *
          (1 / 3 : ℝ) ^ b
          ≤ (4 / 3 : ℝ) ^ (4 * b) := hcard_le
      _ = ((16 / 27 : ℝ) ^ b * (2 : ℝ) ^ W) * (1 / 3 : ℝ) ^ b := by
          dsimp [W]; exact hpow_eq.symm
  exact le_of_mul_le_mul_right hmul hpos2

end GreedyScan

/-! ## Section 4: Greedy Coloring, Disjoint-Coordinate Independence, and Deterministic Implication -/

section Combinatorics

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
        exact hc0_not (Finset.mem_image.mpr ⟨⟨u.val, hu⟩, hu_mem, hc0_eq⟩)
    · by_cases hv : v.val < n
      · have hu_last : u = Fin.last n := Fin.ext (by change u.val = n; have := u.isLt; omega)
        subst hu_last
        have hc0_eq : col' ⟨v.val, hv⟩ = c0 := by simpa [col, hv] using huv.symm
        have hv_mem : (⟨v.val, hv⟩ : Fin n) ∈ nbrs := by
          simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hsym _ _ hadj
        exact hc0_not (Finset.mem_image.mpr ⟨⟨v.val, hv⟩, hv_mem, hc0_eq⟩)
      · have hu_last : u = Fin.last n := Fin.ext (by change u.val = n; have := u.isLt; omega)
        have hv_last : v = Fin.last n := Fin.ext (by change v.val = n; have := v.isLt; omega)
        exact hne (hu_last.trans hv_last.symm)

/-- Two Boolean-cube events depending on complementary coordinate sets factor exactly. -/
private lemma card_filter_and_compl {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset I) (P Q : (I → Bool) → Prop)
    (hP : ∀ x y : I → Bool, (∀ i ∈ A, x i = y i) → (P x ↔ P y))
    (hQ : ∀ x y : I → Bool, (∀ i ∉ A, x i = y i) → (Q x ↔ Q y)) :
    (Finset.univ.filter (fun x : I → Bool => P x ∧ Q x)).card * 2 ^ (Fintype.card I) =
      (Finset.univ.filter (fun x : I → Bool => P x)).card *
        (Finset.univ.filter (fun x : I → Bool => Q x)).card := by
  let A' : Finset I := Finset.univ \ A
  let splitA : (I → Bool) ≃ (A → Bool) × (A' → Bool) :=
    { toFun := fun x => (fun i => x i.1, fun i => x i.1)
      invFun := fun p i =>
        if h : i ∈ A then p.1 ⟨i, h⟩ else p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
      left_inv := fun x => by
        funext i
        by_cases h : i ∈ A <;> simp [h]
      right_inv := fun ⟨x₁, x₂⟩ => by
        ext i
        · simp [i.2]
        · have hnot : i.1 ∉ A := (Finset.mem_sdiff.mp i.2).2
          simp [hnot] }
  let P₁ : (A → Bool) → Prop := fun x₁ => P (splitA.symm (x₁, fun _ => false))
  let Q₂ : (A' → Bool) → Prop := fun x₂ => Q (splitA.symm (fun _ => false, x₂))
  have hP_iff : ∀ x₁ x₂, P (splitA.symm (x₁, x₂)) ↔ P₁ x₁ := by
    intro x₁ x₂
    refine hP _ _ fun i hi => ?_
    simp [splitA, hi]
  have hQ_iff : ∀ x₁ x₂, Q (splitA.symm (x₁, x₂)) ↔ Q₂ x₂ := by
    intro x₁ x₂
    refine hQ _ _ fun i hi => ?_
    simp [splitA, hi]
  have hcard_PQ :
      (Finset.univ.filter (fun x : I → Bool => P x ∧ Q x)).card =
      (Finset.univ.filter P₁).card * (Finset.univ.filter Q₂).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun x _ => splitA x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      have hx' : P (splitA.symm (splitA x)) ∧ Q (splitA.symm (splitA x)) := by
        simpa [splitA.symm_apply_apply] using hx
      exact ⟨(hP_iff _ _).mp hx'.1, (hQ_iff _ _).mp hx'.2⟩
    · intro x₁ _ x₂ _ h
      exact splitA.injective h
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨splitA.symm p, ?_, splitA.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(hP_iff p.1 p.2).mpr hp.1, (hQ_iff p.1 p.2).mpr hp.2⟩
  have hcard_P :
      (Finset.univ.filter (fun x : I → Bool => P x)).card =
      (Finset.univ.filter P₁).card * 2 ^ A'.card := by
    have h2 : (Finset.univ : Finset (A' → Bool)).card = 2 ^ A'.card := by simp
    rw [← h2, ← Finset.card_product]
    refine Finset.card_bij (fun x _ => splitA x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      have hx' : P (splitA.symm (splitA x)) := by simpa [splitA.symm_apply_apply] using hx
      exact (hP_iff _ _).mp hx'
    · intro x₁ _ x₂ _ h
      exact splitA.injective h
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
      refine ⟨splitA.symm p, ?_, splitA.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hP_iff p.1 p.2).mpr hp
  have hcard_Q :
      (Finset.univ.filter (fun x : I → Bool => Q x)).card =
      2 ^ A.card * (Finset.univ.filter Q₂).card := by
    have h2 : (Finset.univ : Finset (A → Bool)).card = 2 ^ A.card := by simp
    rw [← h2, ← Finset.card_product]
    refine Finset.card_bij (fun x _ => splitA x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      have hx' : Q (splitA.symm (splitA x)) := by simpa [splitA.symm_apply_apply] using hx
      exact (hQ_iff _ _).mp hx'
    · intro x₁ _ x₂ _ h
      exact splitA.injective h
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨splitA.symm p, ?_, splitA.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hQ_iff p.1 p.2).mpr hp
  have hsum_card : A.card + A'.card = Fintype.card I := by
    have : A'.card = (Finset.univ : Finset I).card - A.card := by
      rw [Finset.card_sdiff]; simp
    have hle : A.card ≤ (Finset.univ : Finset I).card := Finset.card_le_card (Finset.subset_univ _)
    simp only [Finset.card_univ] at this hle
    omega
  rw [hcard_PQ, hcard_P, hcard_Q, ← hsum_card, pow_add]
  ring

/-- Exact product factorization for uniform Boolean-cube events depending on pairwise disjoint coordinates. -/
private lemma prob_forall_disjoint_coords {I α : Type*} [Fintype I] [DecidableEq I] [DecidableEq α]
    (U : Finset α) (B : α → Finset I) (E : α → (I → Bool) → Prop)
    (hdisj : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → Disjoint (B u) (B v))
    (hdep : ∀ u ∈ U, ∀ x y : I → Bool, (∀ i ∈ B u, x i = y i) → (E u x ↔ E u y)) :
    ((Finset.univ.filter (fun x : I → Bool => ∀ u ∈ U, E u x)).card : ℝ) /
        (2 : ℝ) ^ (Fintype.card I) =
      ∏ u ∈ U, (((Finset.univ.filter (fun x : I → Bool => E u x)).card : ℝ) /
        (2 : ℝ) ^ (Fintype.card I)) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hdisj_s : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → Disjoint (B u) (B v) := fun u hu v hv =>
      hdisj u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
    have hdep_s : ∀ u ∈ s, ∀ x y : I → Bool, (∀ i ∈ B u, x i = y i) → (E u x ↔ E u y) :=
      fun u hu => hdep u (Finset.mem_insert_of_mem hu)
    have hIH := ih hdisj_s hdep_s
    have hP : ∀ x y : I → Bool, (∀ i ∈ B a, x i = y i) → (E a x ↔ E a y) :=
      hdep a (Finset.mem_insert_self a s)
    have hQ : ∀ x y : I → Bool, (∀ i ∉ B a, x i = y i) →
        ((∀ u ∈ s, E u x) ↔ (∀ u ∈ s, E u y)) := by
      intro x y hxy
      refine forall₂_congr fun u hu => hdep_s u hu x y fun i hi => ?_
      have hdis : Disjoint (B a) (B u) :=
        hdisj a (Finset.mem_insert_self a s) u (Finset.mem_insert_of_mem hu) (fun h => ha (h ▸ hu))
      exact hxy i (Finset.disjoint_right.mp hdis hi)
    have hfact := card_filter_and_compl (B a) (E a) (fun x => ∀ u ∈ s, E u x) hP hQ
    have hfilt_eq : Finset.univ.filter (fun x : I → Bool => ∀ u ∈ insert a s, E u x) =
        Finset.univ.filter (fun x : I → Bool => E a x ∧ ∀ u ∈ s, E u x) := by
      ext x; simp
    rw [hfilt_eq, ← hIH]
    have hfactR :
        ((Finset.univ.filter (fun x : I → Bool => E a x ∧ ∀ u ∈ s, E u x)).card : ℝ) *
            (2 : ℝ) ^ (Fintype.card I) =
          ((Finset.univ.filter (fun x : I → Bool => E a x)).card : ℝ) *
            ((Finset.univ.filter (fun x : I → Bool => ∀ u ∈ s, E u x)).card : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) hfact
      push_cast at h
      convert h using 2 <;> (congr 2; ext x; simp)
    have hpos : (2 : ℝ) ^ (Fintype.card I) ≠ 0 := by positivity
    rw [div_mul_div_comm, div_eq_div_iff hpos (mul_ne_zero hpos hpos)]
    calc
      ((Finset.univ.filter (fun x : I → Bool => E a x ∧ ∀ u ∈ s, E u x)).card : ℝ) *
          ((2 : ℝ) ^ (Fintype.card I) * (2 : ℝ) ^ (Fintype.card I))
          = (((Finset.univ.filter (fun x : I → Bool => E a x ∧ ∀ u ∈ s, E u x)).card : ℝ) *
              (2 : ℝ) ^ (Fintype.card I)) * (2 : ℝ) ^ (Fintype.card I) := by ring
      _ = ((Finset.univ.filter (fun x : I → Bool => E a x)).card : ℝ) *
            ((Finset.univ.filter (fun x : I → Bool => ∀ u ∈ s, E u x)).card : ℝ) *
            (2 : ℝ) ^ (Fintype.card I) := by rw [hfactR]

/-- Greedy progress across `S` strips matching `r` blocks using predicate `good q s`. -/
private noncomputable def blockProg {r S : ℕ} (good : Fin r → Fin S → Prop) :
    (s : ℕ) → s ≤ S → ℕ
  | 0, _ => 0
  | s + 1, hs =>
    let p := blockProg good s (Nat.le_of_succ_le hs)
    if h : p < r then
      if good ⟨p, h⟩ ⟨s, hs⟩ then p + 1 else p
    else p

private lemma blockProg_le {r S : ℕ} (good : Fin r → Fin S → Prop) :
    ∀ (s : ℕ) (hs : s ≤ S), blockProg good s hs ≤ r
  | 0, _ => Nat.zero_le r
  | s + 1, hs => by
    simp only [blockProg]
    split_ifs with h1 h2
    · omega
    · exact le_of_lt h1
    · exact blockProg_le good s (Nat.le_of_succ_le hs)

private lemma blockProg_step_le {r S : ℕ} (good : Fin r → Fin S → Prop)
    (s : ℕ) (hs : s + 1 ≤ S) :
    blockProg good s (Nat.le_of_succ_le hs) ≤ blockProg good (s + 1) hs := by
  simp only [blockProg]
  split_ifs <;> omega

private lemma blockProg_step_succ {r S : ℕ} (good : Fin r → Fin S → Prop)
    (s : ℕ) (hs : s + 1 ≤ S) :
    blockProg good (s + 1) hs ≤ blockProg good s (Nat.le_of_succ_le hs) + 1 := by
  simp only [blockProg]
  split_ifs <;> omega

private lemma blockProg_mono {r S : ℕ} (good : Fin r → Fin S → Prop)
    {s₁ s₂ : ℕ} (hs₁ : s₁ ≤ S) (hs₂ : s₂ ≤ S) (hle : s₁ ≤ s₂) :
    blockProg good s₁ hs₁ ≤ blockProg good s₂ hs₂ := by
  induction s₂ with
  | zero =>
    have h0 : s₁ = 0 := by omega
    subst h0; exact le_rfl
  | succ s₂ ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.le_of_succ_le hs₂) (Nat.lt_succ_iff.mp hlt)).trans
        (blockProg_step_le good s₂ hs₂)

end Combinatorics

/-! ## Section 5: Chen-Wang Quadratic Universality Theorem (`ε ≥ 255`) -/

section ChenWangQuadratic

private lemma four_mul_two_pow_ge (n : ℕ) (hn : 22 ≤ n) :
    (10 * (n + 1) + 5) * (10 * (n + 1)) ^ 2 ≤ 4 * 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : (10 * (m + 2) + 5) * (10 * (m + 2)) ^ 2 ≤
        2 * ((10 * (m + 1) + 5) * (10 * (m + 1)) ^ 2) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
      nlinarith
    calc
      (10 * (m + 1 + 1) + 5) * (10 * (m + 1 + 1)) ^ 2
          ≤ 2 * ((10 * (m + 1) + 5) * (10 * (m + 1)) ^ 2) := hstep
      _ ≤ 2 * (4 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
      _ = 4 * 2 ^ (m + 1) := by rw [pow_succ]; ring

private lemma sixteen_div_twentyseven_pow_b (k : ℕ) (hk : 1 ≤ k) :
    (16 / 27 : ℝ) ^ (10 * (Nat.log 2 k + 1)) ≤ 1 / (k : ℝ) ^ 7 := by
  have h10 : (16 / 27 : ℝ) ^ 10 ≤ 1 / (2 : ℝ) ^ 7 := by norm_num
  have hpow : ((16 / 27 : ℝ) ^ 10) ^ (Nat.log 2 k + 1) ≤
      (1 / (2 : ℝ) ^ 7) ^ (Nat.log 2 k + 1) :=
    pow_le_pow_left₀ (by positivity) h10 _
  rw [← pow_mul] at hpow
  have hlog : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have hlogR : (k : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 k + 1) := by exact_mod_cast le_of_lt hlog
  have hposk : (0 : ℝ) < (k : ℝ) ^ 7 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    positivity
  have hpow7 : (k : ℝ) ^ 7 ≤ ((2 : ℝ) ^ (Nat.log 2 k + 1)) ^ 7 :=
    pow_le_pow_left₀ (by positivity) hlogR 7
  have hrhs : (1 / (2 : ℝ) ^ 7) ^ (Nat.log 2 k + 1) =
      1 / ((2 : ℝ) ^ (Nat.log 2 k + 1)) ^ 7 := by
    rw [one_div_pow, ← pow_mul, mul_comm 7, pow_mul]
  rw [hrhs] at hpow
  exact hpow.trans (one_div_le_one_div_of_le hposk hpow7)

private lemma choose_le_pow_self : ∀ (n m : ℕ), n.choose m ≤ n ^ m
  | 0, 0 => by simp
  | 0, m + 1 => by simp
  | n + 1, 0 => by simp
  | n + 1, m + 1 => by
    rw [Nat.choose_succ_succ]
    change n.choose m + n.choose (m + 1) ≤ (n + 1) ^ (m + 1)
    have h1 := choose_le_pow_self n m
    have h2 := choose_le_pow_self n (m + 1)
    have h3 : n ^ m + n ^ (m + 1) = (n + 1) * n ^ m := by rw [pow_succ']; ring
    have h4 : (n + 1) * n ^ m ≤ (n + 1) * (n + 1) ^ m :=
      Nat.mul_le_mul_left (n + 1) (Nat.pow_le_pow_left (Nat.le_succ n) m)
    have h5 : (n + 1) * (n + 1) ^ m = (n + 1) ^ (m + 1) := by rw [pow_succ']
    omega

private lemma card_filter_add_card_filter_not {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

private def matStrip {k r b : ℕ} (hstrips : 2 * r * (4 * b) ≤ 16 * k)
    (M : Fin (2 * k) → Fin (16 * k) → Bool) (j : Fin (2 * r)) :
    Fin (2 * k) → Fin (4 * b) → Bool := fun row col =>
  M row ⟨j.val * (4 * b) + col.val, by
    have hj : j.val + 1 ≤ 2 * r := j.isLt
    have hc : col.val < 4 * b := col.isLt
    nlinarith⟩

private def shiftRow {k L : ℕ} (w : Fin L → Fin k) (t : Fin k) (i : Fin L) : Fin (2 * k) :=
  ⟨t.val + (w i).val, by omega⟩

private def GoodStripTest {k r b L : ℕ} (hstrips : 2 * r * (4 * b) ≤ 16 * k)
    (M : Fin (2 * k) → Fin (16 * k) → Bool) (w : Fin L → Fin k)
    (t : Fin k) (j : Fin (2 * r)) : Prop :=
  greedyProg (matStrip hstrips M j) (shiftRow w t) (4 * b) le_rfl = L

private noncomputable def BadStripTests {k r b L : ℕ} (hstrips : 2 * r * (4 * b) ≤ 16 * k)
    (M : Fin (2 * k) → Fin (16 * k) → Bool) (w : Fin L → Fin k) :
    Finset (Fin k × Fin (2 * r)) :=
  Finset.univ.filter (fun p : Fin k × Fin (2 * r) => ¬ GoodStripTest hstrips M w p.1 p.2)

private def matToFun {k : ℕ} :
    (Fin (2 * k) × Fin (16 * k) → Bool) ≃ (Fin (2 * k) → Fin (16 * k) → Bool) where
  toFun x r c := x (r, c)
  invFun M p := M p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- Step 1 (Deterministic implication): if every short tuple `(L, w)` of length `≤ b` has strictly
fewer than `k` bad `(shift, strip)` pairs, then `M` is `k`-universal. -/
private lemma matrixUniversal_of_short_bad_lt {k r b : ℕ}
    (hk1 : 1 ≤ k) (hb_pos : 1 ≤ b) (hrb_ge : k ≤ r * b) (hrb_le : r * b ≤ k + b - 1)
    (hstrips : 2 * r * (4 * b) ≤ 16 * k)
    (M : Fin (2 * k) → Fin (16 * k) → Bool)
    (hbad : ∀ (L : Fin b) (w : Fin (L.val + 1) → Fin k), (BadStripTests hstrips M w).card < k) :
    MatrixUniversal k M := by
  intro τ
  have hq_mul_lt : ∀ q : Fin r, q.val * b < k := by
    intro q
    have hq : (q.val + 1) * b ≤ r * b := Nat.mul_le_mul_right b q.isLt
    have h1 : q.val * b + b ≤ r * b := by linarith
    omega
  let Lq : Fin r → Fin b := fun q =>
    ⟨min b (k - q.val * b) - 1, by
      have hlt := hq_mul_lt q
      omega⟩
  have hLq_val : ∀ q : Fin r, (Lq q).val + 1 = min b (k - q.val * b) := by
    intro q
    have hlt := hq_mul_lt q
    dsimp [Lq]; omega
  let wq : ∀ q : Fin r, Fin ((Lq q).val + 1) → Fin k := fun q i =>
    τ ⟨q.val * b + i.val, by
      have := hLq_val q
      have := i.isLt
      omega⟩
  let goodAt : Fin k → Fin r → Fin (2 * r) → Prop := fun t q s =>
    GoodStripTest hstrips M (wq q) t s
  let bProg : Fin k → (s : ℕ) → s ≤ 2 * r → ℕ := fun t => blockProg (goodAt t)
  have hbProg_le : ∀ t s hs, bProg t s hs ≤ r := fun t => blockProg_le (goodAt t)
  have hbProg_step_succ : ∀ t s (hs : s + 1 ≤ 2 * r),
      bProg t (s + 1) hs ≤ bProg t s (Nat.le_of_succ_le hs) + 1 :=
    fun t => blockProg_step_succ (goodAt t)
  have hbProg_mono : ∀ t {s₁ s₂} hs₁ hs₂, s₁ ≤ s₂ → bProg t s₁ hs₁ ≤ bProg t s₂ hs₂ :=
    fun t => blockProg_mono (goodAt t)
  -- Pigeonhole: some shift t reaches bProg t (2 * r) = r
  have hex_t : ∃ t : Fin k, bProg t (2 * r) le_rfl = r := by
    by_contra hall
    push Not at hall
    have hlt_r : ∀ t : Fin k, bProg t (2 * r) le_rfl < r := fun t =>
      lt_of_le_of_ne (hbProg_le t (2 * r) le_rfl) (hall t)
    have hfail_t : ∀ t : Fin k,
        r + 1 ≤ (Finset.univ.filter (fun s : Fin (2 * r) =>
          ¬ GoodStripTest hstrips M (wq ⟨bProg t s.val (le_of_lt s.isLt),
            lt_of_le_of_lt (hbProg_mono t (le_of_lt s.isLt) le_rfl (le_of_lt s.isLt)) (hlt_r t)⟩)
            t s)).card := by
      intro t
      have hgood_le : ∀ (u : ℕ) (hu : u ≤ 2 * r),
          (Finset.univ.filter (fun s : Fin (2 * r) =>
            s.val < u ∧ GoodStripTest hstrips M (wq ⟨bProg t s.val (le_of_lt s.isLt),
              lt_of_le_of_lt (hbProg_mono t (le_of_lt s.isLt) le_rfl (le_of_lt s.isLt)) (hlt_r t)⟩)
              t s)).card = bProg t u hu := by
        intro u
        induction u with
        | zero => intro _; simp [bProg, blockProg]
        | succ u ihu =>
          intro hu
          let p := bProg t u (Nat.le_of_succ_le hu)
          have hp_lt : p < r :=
            lt_of_le_of_lt (hbProg_mono t (Nat.le_of_succ_le hu) le_rfl (Nat.le_of_succ_le hu)) (hlt_r t)
          let su : Fin (2 * r) := ⟨u, hu⟩
          have hset :
              Finset.univ.filter (fun s : Fin (2 * r) =>
                s.val < u + 1 ∧ GoodStripTest hstrips M (wq ⟨bProg t s.val (le_of_lt s.isLt),
                  lt_of_le_of_lt (hbProg_mono t (le_of_lt s.isLt) le_rfl (le_of_lt s.isLt)) (hlt_r t)⟩)
                  t s) =
              (Finset.univ.filter (fun s : Fin (2 * r) =>
                s.val < u ∧ GoodStripTest hstrips M (wq ⟨bProg t s.val (le_of_lt s.isLt),
                  lt_of_le_of_lt (hbProg_mono t (le_of_lt s.isLt) le_rfl (le_of_lt s.isLt)) (hlt_r t)⟩)
                  t s)) ∪
              (if GoodStripTest hstrips M (wq ⟨p, hp_lt⟩) t su then {su} else ∅) := by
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
              if GoodStripTest hstrips M (wq ⟨p, hp_lt⟩) t su then p + 1 else p := by
            rw [show bProg t (u + 1) hu = blockProg (goodAt t) (u + 1) hu from rfl, blockProg]
            rw [dif_pos hp_lt]
          rw [hrhs]
          split_ifs with hG
          · rw [Finset.card_union_of_disjoint, ihu (Nat.le_of_succ_le hu), Finset.card_singleton]
            rw [Finset.disjoint_singleton_right]
            simp [su]
          · simp only [Finset.union_empty]
            exact ihu (Nat.le_of_succ_le hu)
      have htot := hgood_le (2 * r) le_rfl
      have hgood_eq :
          (Finset.univ.filter (fun s : Fin (2 * r) =>
            GoodStripTest hstrips M (wq ⟨bProg t s.val (le_of_lt s.isLt),
              lt_of_le_of_lt (hbProg_mono t (le_of_lt s.isLt) le_rfl (le_of_lt s.isLt)) (hlt_r t)⟩)
              t s)).card = bProg t (2 * r) le_rfl := by
        have hfeq :
            Finset.univ.filter (fun s : Fin (2 * r) =>
              GoodStripTest hstrips M (wq ⟨bProg t s.val (le_of_lt s.isLt),
                lt_of_le_of_lt (hbProg_mono t (le_of_lt s.isLt) le_rfl (le_of_lt s.isLt)) (hlt_r t)⟩)
                t s) =
            Finset.univ.filter (fun s : Fin (2 * r) =>
              s.val < 2 * r ∧ GoodStripTest hstrips M (wq ⟨bProg t s.val (le_of_lt s.isLt),
                lt_of_le_of_lt (hbProg_mono t (le_of_lt s.isLt) le_rfl (le_of_lt s.isLt)) (hlt_r t)⟩)
                t s) := by
          ext s; simp
        rw [hfeq]
        exact htot
      have hcomp := card_filter_add_card_filter_not
        (Finset.univ : Finset (Fin (2 * r)))
        (fun s : Fin (2 * r) =>
          GoodStripTest hstrips M (wq ⟨bProg t s.val (le_of_lt s.isLt),
            lt_of_le_of_lt (hbProg_mono t (le_of_lt s.isLt) le_rfl (le_of_lt s.isLt)) (hlt_r t)⟩) t s)
      simp only [Finset.card_univ, Fintype.card_fin] at hcomp
      have hlt := hlt_r t
      omega
    let FailPairs : Finset (Fin k × Fin (2 * r)) := Finset.univ.filter (fun p =>
      ¬ GoodStripTest hstrips M (wq ⟨bProg p.1 p.2.val (le_of_lt p.2.isLt),
        lt_of_le_of_lt (hbProg_mono p.1 (le_of_lt p.2.isLt) le_rfl (le_of_lt p.2.isLt)) (hlt_r p.1)⟩)
        p.1 p.2)
    have hFail_ge : k * (r + 1) ≤ FailPairs.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      calc
        k * (r + 1) = ∑ _t : Fin k, (r + 1) := by simp
        _ ≤ ∑ t : Fin k, (FailPairs.filter (fun p => p.1 = t)).card := by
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
    have hFail_sub : FailPairs ⊆ Finset.univ.biUnion (fun q : Fin r => BadStripTests hstrips M (wq q)) := by
      intro p hp
      simp only [FailPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine Finset.mem_biUnion.mpr ⟨⟨bProg p.1 p.2.val (le_of_lt p.2.isLt),
        lt_of_le_of_lt (hbProg_mono p.1 (le_of_lt p.2.isLt) le_rfl (le_of_lt p.2.isLt)) (hlt_r p.1)⟩,
        Finset.mem_univ _, ?_⟩
      simp only [BadStripTests, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hp
    have hFail_le : FailPairs.card ≤ r * k := by
      calc
        FailPairs.card ≤ (Finset.univ.biUnion (fun q : Fin r => BadStripTests hstrips M (wq q))).card :=
          Finset.card_le_card hFail_sub
        _ ≤ ∑ q : Fin r, (BadStripTests hstrips M (wq q)).card := Finset.card_biUnion_le
        _ ≤ ∑ _q : Fin r, k := Finset.sum_le_sum fun q _ => le_of_lt (hbad (Lq q) (wq q))
        _ = r * k := by simp
    nlinarith
  -- Extract the embedding from the winning shift t
  rcases hex_t with ⟨t, ht⟩
  have hex_strip : ∀ q : Fin r, ∃ s : Fin (2 * r),
      bProg t s.val (le_of_lt s.isLt) = q.val ∧
      bProg t (s.val + 1) s.isLt = q.val + 1 := by
    intro q
    let T : Finset (Fin (2 * r + 1)) := Finset.univ.filter (fun s : Fin (2 * r + 1) =>
      q.val + 1 ≤ bProg t s.val (Nat.lt_succ_iff.mp s.isLt))
    have hT : T.Nonempty := by
      refine ⟨⟨2 * r, Nat.lt_succ_self _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [ht]; exact q.isLt
    let m0 := T.min' hT
    have hm0_ge : q.val + 1 ≤ bProg t m0.val (Nat.lt_succ_iff.mp m0.isLt) :=
      (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
    have hm0_pos : 0 < m0.val := by
      by_contra h0
      have hm_zero : m0 = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by change m0.val = 0; omega)
      rw [hm_zero] at hm0_ge
      simp [bProg, blockProg] at hm0_ge
    let s : Fin (2 * r) := ⟨m0.val - 1, by have := m0.isLt; omega⟩
    have hs_val : s.val = m0.val - 1 := rfl
    have hs_prev : bProg t s.val (le_of_lt s.isLt) < q.val + 1 := by
      by_contra hge
      push Not at hge
      have hs_in : (⟨s.val, by omega⟩ : Fin (2 * r + 1)) ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
      have hle := Finset.min'_le T ⟨s.val, by omega⟩ hs_in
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
  have hgood_q : ∀ q : Fin r, GoodStripTest hstrips M (wq q) t (stripOf q) := by
    intro q
    have h1 : blockProg (goodAt t) (stripOf q).val (le_of_lt (stripOf q).isLt) = q.val :=
      (hstripOf q).1
    have h2 : blockProg (goodAt t) ((stripOf q).val + 1) (stripOf q).isLt = q.val + 1 :=
      (hstripOf q).2
    rw [blockProg] at h2
    have hlt : blockProg (goodAt t) (stripOf q).val (le_of_lt (stripOf q).isLt) < r := by
      rw [h1]; exact q.isLt
    rw [dif_pos hlt] at h2
    have hq_eq : (⟨blockProg (goodAt t) (stripOf q).val (le_of_lt (stripOf q).isLt), hlt⟩ : Fin r) = q :=
      Fin.ext h1
    have hs_eq : (⟨(stripOf q).val, (stripOf q).isLt⟩ : Fin (2 * r)) = stripOf q := Fin.eta _ _
    rw [hq_eq, hs_eq] at h2
    by_contra hng
    rw [if_neg hng] at h2
    omega
  have hex_loc : ∀ q : Fin r, ∃ col : Fin ((Lq q).val + 1) → Fin (4 * b),
      StrictMono col ∧ ∀ i, matStrip hstrips M (stripOf q) (shiftRow (wq q) t i) (col i) = true :=
    fun q => greedyProg_exists_cols (matStrip hstrips M (stripOf q)) (shiftRow (wq q) t) (hgood_q q)
  choose locCol hlocCol using hex_loc
  let row : Fin k → Fin (2 * k) := fun x => ⟨t.val + x.val, by omega⟩
  let qOf : Fin k → Fin r := fun idx =>
    ⟨idx.val / b, Nat.div_lt_of_lt_mul (lt_of_lt_of_le idx.isLt (by rw [mul_comm]; exact hrb_ge))⟩
  let iOf : ∀ idx : Fin k, Fin ((Lq (qOf idx)).val + 1) := fun idx =>
    ⟨idx.val % b, by
      rw [hLq_val (qOf idx)]
      have hdm := Nat.div_add_mod idx.val b
      have hmod : idx.val % b < b := Nat.mod_lt idx.val (by omega)
      have hqval : (qOf idx).val * b = b * (idx.val / b) := by dsimp [qOf]; ring
      have hidx : idx.val < k := idx.isLt
      omega⟩
  let col : Fin k → Fin (16 * k) := fun idx =>
    ⟨(stripOf (qOf idx)).val * (4 * b) + (locCol (qOf idx) (iOf idx)).val, by
      have hs : (stripOf (qOf idx)).val + 1 ≤ 2 * r := (stripOf (qOf idx)).isLt
      have hl : (locCol (qOf idx) (iOf idx)).val < 4 * b := (locCol (qOf idx) (iOf idx)).isLt
      nlinarith⟩
  refine ⟨row, col, ?_, ?_, ?_⟩
  · intro x y hxy
    change t.val + x.val < t.val + y.val
    exact Nat.add_lt_add_left hxy t.val
  · intro idx₁ idx₂ hlt
    change (stripOf (qOf idx₁)).val * (4 * b) + (locCol (qOf idx₁) (iOf idx₁)).val <
      (stripOf (qOf idx₂)).val * (4 * b) + (locCol (qOf idx₂) (iOf idx₂)).val
    have hqle : (qOf idx₁).val ≤ (qOf idx₂).val := Nat.div_le_div_right (le_of_lt hlt)
    rcases Nat.eq_or_lt_of_le hqle with hqeq | hqlt
    · have hq : qOf idx₁ = qOf idx₂ := Fin.ext hqeq
      have hmod_lt : (iOf idx₁).val < (iOf idx₂).val := by
        change idx₁.val % b < idx₂.val % b
        have h1 := Nat.div_add_mod idx₁.val b
        have h2 := Nat.div_add_mod idx₂.val b
        have hqeq' : idx₁.val / b = idx₂.val / b := hqeq
        have hlt' : idx₁.val < idx₂.val := hlt
        nlinarith
      have hsame : ∀ (q₁ q₂ : Fin r) (i₁ : Fin ((Lq q₁).val + 1)) (i₂ : Fin ((Lq q₂).val + 1)),
          q₁ = q₂ → i₁.val < i₂.val →
          (stripOf q₁).val * (4 * b) + (locCol q₁ i₁).val <
            (stripOf q₂).val * (4 * b) + (locCol q₂ i₂).val := by
        rintro q _ i₁ i₂ rfl hi
        exact Nat.add_lt_add_left ((hlocCol q).1 hi) _
      exact hsame (qOf idx₁) (qOf idx₂) (iOf idx₁) (iOf idx₂) hq hmod_lt
    · have hs_lt : (stripOf (qOf idx₁)).val + 1 ≤ (stripOf (qOf idx₂)).val :=
        hstripOf_mono hqlt
      have hl₁ : (locCol (qOf idx₁) (iOf idx₁)).val < 4 * b := (locCol (qOf idx₁) (iOf idx₁)).isLt
      nlinarith
  · intro idx
    have hhit := (hlocCol (qOf idx)).2 (iOf idx)
    have hidx_eq : (qOf idx).val * b + (iOf idx).val = idx.val := by
      dsimp [qOf, iOf]
      rw [mul_comm]
      exact Nat.div_add_mod idx.val b
    have hw_eq : wq (qOf idx) (iOf idx) = τ idx := by
      dsimp [wq]
      congr 1
      exact Fin.ext hidx_eq
    have hrow_eq : shiftRow (wq (qOf idx)) t (iOf idx) = row (τ idx) :=
      Fin.ext (by change t.val + (wq (qOf idx) (iOf idx)).val = t.val + (τ idx).val; rw [hw_eq])
    simpa [matStrip, col, hrow_eq] using hhit

/-- Step 2: Single-test failure probability over uniformly random `2k × 16k` Boolean matrices
is at most `(16 / 27)^b`. -/
private lemma prob_single_strip_fail_le {k r b : ℕ}
    (hb_pos : 1 ≤ b) (hr_pos : 1 ≤ r) (hstrips : 2 * r * (4 * b) ≤ 16 * k)
    (L : Fin b) (w : Fin (L.val + 1) → Fin k) (t : Fin k) (j : Fin (2 * r)) :
    ((Finset.univ.filter (fun x : Fin (2 * k) × Fin (16 * k) → Bool =>
        ¬ GoodStripTest hstrips (matToFun x) w t j)).card : ℝ) /
        (2 : ℝ) ^ (Fintype.card (Fin (2 * k) × Fin (16 * k))) ≤
      (16 / 27 : ℝ) ^ b := by
  have hcard_idx : Fintype.card (Fin (2 * k) × Fin (16 * k)) = (2 * k) * (16 * k) := by simp
  let ColSet : Finset (Fin (16 * k)) := Finset.univ.image (fun c : Fin (4 * b) =>
    (⟨j.val * (4 * b) + c.val, by
      have hj : j.val + 1 ≤ 2 * r := j.isLt
      have hc : c.val < 4 * b := c.isLt
      nlinarith⟩ : Fin (16 * k)))
  let StripBox : Finset (Fin (2 * k) × Fin (16 * k)) :=
    (Finset.univ : Finset (Fin (2 * k))) ×ˢ ColSet
  let RestBox : Finset (Fin (2 * k) × Fin (16 * k)) := Finset.univ \ StripBox
  have hcol_inj : Function.Injective (fun c : Fin (4 * b) =>
      (⟨j.val * (4 * b) + c.val, by
        have hj : j.val + 1 ≤ 2 * r := j.isLt
        have hc : c.val < 4 * b := c.isLt
        nlinarith⟩ : Fin (16 * k))) := by
    intro c₁ c₂ h
    have hval := congrArg Fin.val h
    exact Fin.ext (by dsimp at hval; omega)
  have hStrip_card : StripBox.card = (2 * k) * (4 * b) := by
    simp [StripBox, ColSet, Finset.card_image_of_injective _ hcol_inj]
  have hRest_card : RestBox.card = Fintype.card (Fin (2 * k) × Fin (16 * k)) - (2 * k) * (4 * b) := by
    rw [Finset.card_sdiff]
    simp [hStrip_card]
  let eStrip : (Fin (2 * k) × Fin (16 * k) → Bool) ≃
      (Fin (2 * k) → Fin (4 * b) → Bool) × (RestBox → Bool) :=
    { toFun := fun x => (matStrip hstrips (matToFun x) j, fun p => x p.1)
      invFun := fun q p =>
        if h : p ∈ StripBox then
          q.1 p.1 ⟨p.2.val - j.val * (4 * b), by
            simp only [StripBox, Finset.mem_product, Finset.mem_univ, true_and, ColSet,
              Finset.mem_image] at h
            rcases h with ⟨c, hc⟩
            have hval : c.val = p.2.val - j.val * (4 * b) := by
              have := congrArg Fin.val hc; dsimp at this; omega
            omega⟩
        else
          q.2 ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, h⟩⟩
      left_inv := fun x => by
        funext p
        by_cases h : p ∈ StripBox
        · simp only [h, dite_true, matStrip, matToFun, Equiv.coe_fn_mk]
          simp only [StripBox, Finset.mem_product, Finset.mem_univ, true_and, ColSet,
            Finset.mem_image] at h
          rcases h with ⟨c, hc⟩
          have hval : j.val * (4 * b) + (p.2.val - j.val * (4 * b)) = p.2.val := by
            have := congrArg Fin.val hc; dsimp at this; omega
          congr 1; exact Prod.ext rfl (Fin.ext hval)
        · simp [h]
      right_inv := fun ⟨X, rest⟩ => by
        ext a c
        · have hmem : (a, ⟨j.val * (4 * b) + c.val, by
              have hj : j.val + 1 ≤ 2 * r := j.isLt
              have hc : c.val < 4 * b := c.isLt
              nlinarith⟩) ∈ StripBox := by
            simp only [StripBox, Finset.mem_product, Finset.mem_univ, true_and, ColSet,
              Finset.mem_image]
            exact ⟨c, rfl⟩
          simp only [matStrip, matToFun, Equiv.coe_fn_mk, hmem, dite_true]
          congr 1; exact Fin.ext (Nat.add_sub_cancel_left _ _)
        · have hnot : a.1 ∉ StripBox := (Finset.mem_sdiff.mp a.2).2
          simp [hnot] }
  have hcard_eq :
      (Finset.univ.filter (fun x : Fin (2 * k) × Fin (16 * k) → Bool =>
        ¬ GoodStripTest hstrips (matToFun x) w t j)).card =
      (Finset.univ.filter (fun X : Fin (2 * k) → Fin (4 * b) → Bool =>
        greedyProg X (shiftRow w t) (4 * b) le_rfl < L.val + 1)).card * 2 ^ RestBox.card := by
    have h2 : (Finset.univ : Finset (RestBox → Bool)).card = 2 ^ RestBox.card := by simp
    rw [← h2, ← Finset.card_product]
    refine Finset.card_bij (fun x _ => eStrip x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
        eStrip, Equiv.coe_fn_mk]
      exact lt_of_le_of_ne (greedyProg_le _ _ _ _) hx
    · intro x₁ _ x₂ _ h
      exact eStrip.injective h
    · intro q hq
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hq
      refine ⟨eStrip.symm q, ?_, eStrip.apply_symm_apply q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hst : matStrip hstrips (matToFun (eStrip.symm q)) j = q.1 :=
        congrArg Prod.fst (eStrip.apply_symm_apply q)
      dsimp [GoodStripTest]
      rw [hst]
      exact ne_of_lt hq
  rw [hcard_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hsum_card : (2 * k) * (4 * b) + RestBox.card = Fintype.card (Fin (2 * k) × Fin (16 * k)) := by
    simp only [hRest_card, hcard_idx]
    have : 4 * b ≤ 16 * k := by nlinarith
    have : (2 * k) * (4 * b) ≤ (2 * k) * (16 * k) := Nat.mul_le_mul_left (2 * k) this
    omega
  rw [← hsum_card, pow_add, mul_div_mul_right _ _ (by positivity)]
  exact prob_greedyProg_fail_le (by have := t.isLt; omega) L.isLt (shiftRow w t)

/-- Step 3: For each short tuple `(L, w)`, bound `P((BadStripTests M w).card ≥ k)` via greedy
`b^2`-coloring and coordinate-disjoint independence. -/
private lemma prob_tuple_bad_ge_le {k r b m : ℕ}
    (hk1 : 1 ≤ k) (hk2 : 2 ≤ k) (hb_pos : 1 ≤ b) (hr_pos : 1 ≤ r) (hr_le_k : r ≤ k)
    (hstrips : 2 * r * (4 * b) ≤ 16 * k) (hm_sub_lt : (m - 1) * (b * b) < k)
    (hsingle_bound : (16 / 27 : ℝ) ^ b ≤ 1 / (k : ℝ) ^ 7)
    (L : Fin b) (w : Fin (L.val + 1) → Fin k) :
    ((Finset.univ.filter (fun x : Fin (2 * k) × Fin (16 * k) → Bool =>
        k ≤ (BadStripTests hstrips (matToFun x) w).card)).card : ℝ) /
        (2 : ℝ) ^ (Fintype.card (Fin (2 * k) × Fin (16 * k))) ≤
      ((b * b : ℕ) : ℝ) * (((k : ℝ) ^ 3) ^ m * (1 / (k : ℝ) ^ 7) ^ m) := by
  let MatIdx := Fin (2 * k) × Fin (16 * k)
  let RowSet : Fin k → Finset (Fin (2 * k)) := fun t => Finset.univ.image (shiftRow w t)
  let adj : Fin k → Fin k → Prop := fun t₁ t₂ => ¬ Disjoint (RowSet t₁) (RowSet t₂)
  have hsym : ∀ t₁ t₂, adj t₁ t₂ → adj t₂ t₁ := fun _ _ h hd => h hd.symm
  have hdeg : ∀ t₁ : Fin k, (Finset.univ.filter (fun t₂ : Fin k => t₂ ≠ t₁ ∧ adj t₂ t₁)).card < b * b := by
    intro t₁
    let Pairs : Finset (Fin (L.val + 1) × Fin (L.val + 1)) :=
      Finset.univ.filter (fun p => p.1 ≠ p.2)
    have hPairs_lt : Pairs.card < b * b := by
      have hdiag : (⟨(⟨0, Nat.zero_lt_succ L.val⟩ : Fin (L.val + 1)),
          ⟨0, Nat.zero_lt_succ L.val⟩⟩ : Fin (L.val + 1) × Fin (L.val + 1)) ∉ Pairs := by
        simp [Pairs]
      have hss : Pairs ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun heq => hdiag (by rw [heq]; exact Finset.mem_univ _)⟩
      have hlt := Finset.card_lt_card hss
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hlt
      have hLb : L.val + 1 ≤ b := L.isLt
      nlinarith
    refine lt_of_le_of_lt ?_ hPairs_lt
    let f : Fin k → Fin (L.val + 1) × Fin (L.val + 1) := fun t₂ =>
      if h : ∃ p ∈ Pairs, t₂.val + (w p.1).val = t₁.val + (w p.2).val then
        Classical.choose h
      else ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩⟩
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro t₂ ht₂
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, adj,
        Finset.not_disjoint_iff] at ht₂
      rcases ht₂ with ⟨hne, r0, hr₂, hr₁⟩
      simp only [RowSet, Finset.mem_image, Finset.mem_univ, true_and] at hr₂ hr₁
      rcases hr₂ with ⟨i, hi⟩
      rcases hr₁ with ⟨j, hj⟩
      have heq : t₂.val + (w i).val = t₁.val + (w j).val := congrArg Fin.val (hi.trans hj.symm)
      have hij : i ≠ j := by
        intro h; subst h
        exact hne (Fin.ext (by omega))
      have hex : ∃ p ∈ Pairs, t₂.val + (w p.1).val = t₁.val + (w p.2).val :=
        ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, heq⟩
      simp only [f, hex, dite_true]
      exact (Classical.choose_spec hex).1
    · intro u hu v hv heq_f
      have hmem_ex : ∀ t₂ ∈ Finset.univ.filter (fun t₂ : Fin k => t₂ ≠ t₁ ∧ adj t₂ t₁),
          ∃ p ∈ Pairs, t₂.val + (w p.1).val = t₁.val + (w p.2).val := by
        intro t₂ ht₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, adj, Finset.not_disjoint_iff] at ht₂
        rcases ht₂ with ⟨hne, r0, hr₂, hr₁⟩
        simp only [RowSet, Finset.mem_image, Finset.mem_univ, true_and] at hr₂ hr₁
        rcases hr₂ with ⟨i, hi⟩; rcases hr₁ with ⟨j, hj⟩
        have heq : t₂.val + (w i).val = t₁.val + (w j).val := congrArg Fin.val (hi.trans hj.symm)
        have hij : i ≠ j := fun h => by subst h; exact hne (Fin.ext (by omega))
        exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, heq⟩
      have hexu := hmem_ex u hu
      have hexv := hmem_ex v hv
      have hsu := (Classical.choose_spec hexu).2
      have hsv := (Classical.choose_spec hexv).2
      have hch : Classical.choose hexu = Classical.choose hexv := by
        dsimp only [f] at heq_f
        rw [dif_pos hexu, dif_pos hexv] at heq_f
        exact heq_f
      rw [hch] at hsu
      exact Fin.ext (by omega)
  rcases greedy_coloring k (b * b) adj hsym hdeg with ⟨col, hcol⟩
  let ClassOf : Fin (b * b) → Finset (Fin k × Fin (2 * r)) := fun c =>
    Finset.univ.filter (fun p : Fin k × Fin (2 * r) => col p.1 = c)
  have hsub_union :
      Finset.univ.filter (fun x : MatIdx → Bool => k ≤ (BadStripTests hstrips (matToFun x) w).card) ⊆
      Finset.univ.biUnion (fun c : Fin (b * b) =>
        ((ClassOf c).powersetCard m).biUnion (fun U =>
          Finset.univ.filter (fun x : MatIdx → Bool =>
            ∀ p ∈ U, ¬ GoodStripTest hstrips (matToFun x) w p.1 p.2))) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hex_c : ∃ c : Fin (b * b),
        m ≤ ((BadStripTests hstrips (matToFun x) w).filter (fun p => col p.1 = c)).card := by
      by_contra hno
      push Not at hno
      have hsum : (BadStripTests hstrips (matToFun x) w).card =
          ∑ c : Fin (b * b), ((BadStripTests hstrips (matToFun x) w).filter (fun p => col p.1 = c)).card :=
        Finset.card_eq_sum_card_fiberwise (f := fun p : Fin k × Fin (2 * r) => col p.1)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      have hle : ∑ c : Fin (b * b),
            ((BadStripTests hstrips (matToFun x) w).filter (fun p => col p.1 = c)).card ≤
          (b * b) * (m - 1) := by
        calc
          ∑ c : Fin (b * b), ((BadStripTests hstrips (matToFun x) w).filter (fun p => col p.1 = c)).card
              ≤ ∑ _c : Fin (b * b), (m - 1) := Finset.sum_le_sum fun c _ => Nat.le_sub_one_of_lt (hno c)
          _ = (b * b) * (m - 1) := by simp
      have hle' : (BadStripTests hstrips (matToFun x) w).card ≤ (m - 1) * (b * b) := by
        rw [hsum]; linarith
      omega
    rcases hex_c with ⟨c, hc⟩
    rcases Finset.exists_subset_card_eq hc with ⟨U, hU_sub, hU_card⟩
    refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_biUnion.mpr ⟨U, ?_, ?_⟩⟩
    · refine Finset.mem_powersetCard.mpr ⟨?_, hU_card⟩
      intro p hp
      have hmem := hU_sub hp
      simp only [ClassOf, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
      exact hmem.2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro p hp
      have hmem := hU_sub hp
      simp only [BadStripTests, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem.1
  have hU_bound : ∀ (c : Fin (b * b)) (U : Finset (Fin k × Fin (2 * r))),
      U ∈ (ClassOf c).powersetCard m →
      ((Finset.univ.filter (fun x : MatIdx → Bool =>
          ∀ p ∈ U, ¬ GoodStripTest hstrips (matToFun x) w p.1 p.2)).card : ℝ) /
          (2 : ℝ) ^ (Fintype.card MatIdx) ≤
        (1 / (k : ℝ) ^ 7) ^ m := by
    intro c U hU
    rcases Finset.mem_powersetCard.mp hU with ⟨hU_sub, hU_card⟩
    let ColSet : Fin (2 * r) → Finset (Fin (16 * k)) := fun j =>
      Finset.univ.image (fun col_i : Fin (4 * b) =>
        (⟨j.val * (4 * b) + col_i.val, by
          have hj : j.val + 1 ≤ 2 * r := j.isLt
          have hc : col_i.val < 4 * b := col_i.isLt
          nlinarith⟩ : Fin (16 * k)))
    let Box : Fin k × Fin (2 * r) → Finset (Fin (2 * k) × Fin (16 * k)) :=
      fun p => RowSet p.1 ×ˢ ColSet p.2
    have hdisj : ∀ p₁ ∈ U, ∀ p₂ ∈ U, p₁ ≠ p₂ → Disjoint (Box p₁) (Box p₂) := by
      intro p₁ hp₁ p₂ hp₂ hne
      rw [Finset.disjoint_left]
      intro idx h1 h2
      simp only [Box, Finset.mem_product] at h1 h2
      by_cases hj : p₁.2 = p₂.2
      · have ht_ne : p₁.1 ≠ p₂.1 := fun ht => hne (Prod.ext ht hj)
        have hc1 : col p₁.1 = c := (Finset.mem_filter.mp (hU_sub hp₁)).2
        have hc2 : col p₂.1 = c := (Finset.mem_filter.mp (hU_sub hp₂)).2
        have hdis_row : Disjoint (RowSet p₁.1) (RowSet p₂.1) := by
          have hna := hcol p₁.1 p₂.1 (hc1.trans hc2.symm) ht_ne
          dsimp [adj] at hna
          exact not_not.mp hna
        exact Finset.disjoint_left.mp hdis_row h1.1 h2.1
      · simp only [ColSet, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
        rcases h1.2 with ⟨c₁, hc₁⟩
        rcases h2.2 with ⟨c₂, hc₂⟩
        have hval : p₁.2.val * (4 * b) + c₁.val = p₂.2.val * (4 * b) + c₂.val :=
          congrArg Fin.val (hc₁.trans hc₂.symm)
        have hlt1 := c₁.isLt
        have hlt2 := c₂.isLt
        have hjval : p₁.2.val = p₂.2.val := by nlinarith
        exact hj (Fin.ext hjval)
    have hdep : ∀ p ∈ U, ∀ x y : Fin (2 * k) × Fin (16 * k) → Bool, (∀ idx ∈ Box p, x idx = y idx) →
        (¬ GoodStripTest hstrips (matToFun x) w p.1 p.2 ↔
          ¬ GoodStripTest hstrips (matToFun y) w p.1 p.2) := by
      intro p _ x y hxy
      have hprog : greedyProg (matStrip hstrips (matToFun x) p.2) (shiftRow w p.1) (4 * b) le_rfl =
          greedyProg (matStrip hstrips (matToFun y) p.2) (shiftRow w p.1) (4 * b) le_rfl := by
        refine greedyProg_congr (fun i col_i => ?_) (4 * b) le_rfl
        apply hxy
        simp only [Box, Finset.mem_product, RowSet, ColSet, Finset.mem_image, Finset.mem_univ,
          true_and]
        exact ⟨⟨i, rfl⟩, ⟨col_i, rfl⟩⟩
      simp only [GoodStripTest, hprog]
    have hprob := prob_forall_disjoint_coords U Box
      (fun p x => ¬ GoodStripTest hstrips (matToFun x) w p.1 p.2) hdisj hdep
    have hlhs_eq :
        ((Finset.univ.filter (fun x : MatIdx → Bool =>
            ∀ p ∈ U, ¬ GoodStripTest hstrips (matToFun x) w p.1 p.2)).card : ℝ) /
            (2 : ℝ) ^ (Fintype.card MatIdx) =
        ∏ p ∈ U, (((Finset.univ.filter (fun x : Fin (2 * k) × Fin (16 * k) → Bool =>
            ¬ GoodStripTest hstrips (matToFun x) w p.1 p.2)).card : ℝ) /
            (2 : ℝ) ^ (Fintype.card (Fin (2 * k) × Fin (16 * k)))) := by
      refine (Eq.trans ?_ hprob).trans ?_
      · congr 1
        exact_mod_cast congrArg Finset.card (by ext x; simp)
      · refine Finset.prod_congr rfl fun p _ => ?_
        congr 1
        exact_mod_cast congrArg Finset.card (by ext x; simp)
    rw [hlhs_eq]
    calc
      ∏ p ∈ U, (((Finset.univ.filter (fun x : Fin (2 * k) × Fin (16 * k) → Bool =>
            ¬ GoodStripTest hstrips (matToFun x) w p.1 p.2)).card : ℝ) /
            (2 : ℝ) ^ (Fintype.card (Fin (2 * k) × Fin (16 * k))))
          ≤ ∏ _p ∈ U, (1 / (k : ℝ) ^ 7) := by
            refine Finset.prod_le_prod (fun _ _ => by positivity) fun p _ => ?_
            exact (prob_single_strip_fail_le hb_pos hr_pos hstrips L w p.1 p.2).trans hsingle_bound
      _ = (1 / (k : ℝ) ^ 7) ^ m := by rw [Finset.prod_const, hU_card]
  have hcard_union :
      ((Finset.univ.filter (fun x : MatIdx → Bool =>
        k ≤ (BadStripTests hstrips (matToFun x) w).card)).card : ℝ) ≤
      ∑ c : Fin (b * b), ∑ U ∈ (ClassOf c).powersetCard m,
        ((Finset.univ.filter (fun x : MatIdx → Bool =>
          ∀ p ∈ U, ¬ GoodStripTest hstrips (matToFun x) w p.1 p.2)).card : ℝ) := by
    have hnat :
        (Finset.univ.filter (fun x : MatIdx → Bool =>
          k ≤ (BadStripTests hstrips (matToFun x) w).card)).card ≤
        ∑ c : Fin (b * b), ∑ U ∈ (ClassOf c).powersetCard m,
          (Finset.univ.filter (fun x : MatIdx → Bool =>
            ∀ p ∈ U, ¬ GoodStripTest hstrips (matToFun x) w p.1 p.2)).card := by
      calc
        (Finset.univ.filter (fun x : MatIdx → Bool =>
            k ≤ (BadStripTests hstrips (matToFun x) w).card)).card
            ≤ (Finset.univ.biUnion (fun c : Fin (b * b) =>
                ((ClassOf c).powersetCard m).biUnion (fun U =>
                  Finset.univ.filter (fun x : MatIdx → Bool =>
                    ∀ p ∈ U, ¬ GoodStripTest hstrips (matToFun x) w p.1 p.2)))).card :=
              Finset.card_le_card hsub_union
        _ ≤ ∑ c : Fin (b * b),
              (((ClassOf c).powersetCard m).biUnion (fun U =>
                Finset.univ.filter (fun x : MatIdx → Bool =>
                  ∀ p ∈ U, ¬ GoodStripTest hstrips (matToFun x) w p.1 p.2))).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ c : Fin (b * b), ∑ U ∈ (ClassOf c).powersetCard m,
              (Finset.univ.filter (fun x : MatIdx → Bool =>
                ∀ p ∈ U, ¬ GoodStripTest hstrips (matToFun x) w p.1 p.2)).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
    exact_mod_cast hnat
  have hdiv_le :
      ((Finset.univ.filter (fun x : MatIdx → Bool =>
        k ≤ (BadStripTests hstrips (matToFun x) w).card)).card : ℝ) /
          (2 : ℝ) ^ (Fintype.card MatIdx) ≤
      ∑ c : Fin (b * b), ∑ U ∈ (ClassOf c).powersetCard m,
        (((Finset.univ.filter (fun x : MatIdx → Bool =>
          ∀ p ∈ U, ¬ GoodStripTest hstrips (matToFun x) w p.1 p.2)).card : ℝ) /
          (2 : ℝ) ^ (Fintype.card MatIdx)) := by
    simp_rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hcard_union (by positivity)
  calc
    ((Finset.univ.filter (fun x : MatIdx → Bool =>
        k ≤ (BadStripTests hstrips (matToFun x) w).card)).card : ℝ) /
        (2 : ℝ) ^ (Fintype.card MatIdx)
        ≤ ∑ c : Fin (b * b), ∑ _U ∈ (ClassOf c).powersetCard m, (1 / (k : ℝ) ^ 7) ^ m :=
          hdiv_le.trans (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun U hU => hU_bound c U hU)
    _ ≤ ∑ _c : Fin (b * b), (((k : ℝ) ^ 3) ^ m * (1 / (k : ℝ) ^ 7) ^ m) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hCc_le : (ClassOf c).card ≤ k ^ 3 := by
            have h1 : (ClassOf c).card ≤ k * (2 * r) := by
              calc (ClassOf c).card ≤ (Finset.univ : Finset (Fin k × Fin (2 * r))).card :=
                    Finset.card_filter_le _ _
                _ = k * (2 * r) := by simp
            have h2 : k * (2 * r) ≤ k ^ 3 := by
              have : 2 * r ≤ k * k := by nlinarith
              calc k * (2 * r) ≤ k * (k * k) := Nat.mul_le_mul_left k this
                _ = k ^ 3 := by ring
            exact h1.trans h2
          have hch : (ClassOf c).card.choose m ≤ (k ^ 3) ^ m :=
            (choose_le_pow_self _ m).trans (Nat.pow_le_pow_left hCc_le m)
          exact_mod_cast hch
    _ = ((b * b : ℕ) : ℝ) * (((k : ℝ) ^ 3) ^ m * (1 / (k : ℝ) ^ 7) ^ m) := by
          simp [Finset.sum_const, nsmul_eq_mul]

/-- For all `k ≥ 2^22`, a uniformly random `2k × 16k` Boolean matrix is `k`-universal with
probability at least `1 - 1 / k`. -/
private lemma one_sub_inv_le_probMatrixUniversal (k : ℕ) (hk : 2 ^ 22 ≤ k) :
    1 - 1 / (k : ℝ) ≤ probMatrixUniversal k (2 * k) (16 * k) := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  let n := Nat.log 2 k
  have hn22 : 22 ≤ n := Nat.le_log_of_pow_le (by norm_num) hk
  have h2n_le : 2 ^ n ≤ k := Nat.pow_log_le_self 2 (by omega)
  let b := 10 * (n + 1)
  have hb_pos : 1 ≤ b := by dsimp [b]; omega
  have h4k_ge : (b + 5) * b ^ 2 ≤ 4 * k := by
    calc
      (b + 5) * b ^ 2 = (10 * (n + 1) + 5) * (10 * (n + 1)) ^ 2 := rfl
      _ ≤ 4 * 2 ^ n := four_mul_two_pow_ge n hn22
      _ ≤ 4 * k := Nat.mul_le_mul_left 4 h2n_le
  have hb_le_k : b ≤ k := by nlinarith [hb_pos]
  let r := (k + b - 1) / b
  have hr_pos : 1 ≤ r := by
    dsimp [r]
    exact Nat.div_pos (by omega) (by omega)
  have hrb_ge : k ≤ r * b := by
    have hdm : r * b + (k + b - 1) % b = k + b - 1 := by
      dsimp [r]; rw [mul_comm]; exact Nat.div_add_mod (k + b - 1) b
    have hlt := Nat.mod_lt (k + b - 1) (show 0 < b by omega)
    omega
  have hrb_le : r * b ≤ k + b - 1 := by
    dsimp [r]
    exact Nat.div_mul_le_self (k + b - 1) b
  have hr_le_k : r ≤ k := by
    have hb2 : 2 ≤ b := by dsimp [b]; omega
    have h1 : 2 * r ≤ r * b := by nlinarith
    have h2 : r * b ≤ k + b := by omega
    omega
  have hstrips_le : 2 * r * (4 * b) ≤ 16 * k := by
    have h1 : 2 * r * (4 * b) = 8 * (r * b) := by ring
    have h2 : r * b ≤ 2 * k := by omega
    omega
  let m := (k + b * b - 1) / (b * b)
  have hbb_pos : 0 < b * b := Nat.mul_pos (by omega) (by omega)
  have hm_pos : 1 ≤ m := Nat.div_pos (by omega) hbb_pos
  have hm_ge : k ≤ m * (b * b) := by
    have hdm : m * (b * b) + (k + b * b - 1) % (b * b) = k + b * b - 1 := by
      dsimp [m]; rw [mul_comm]; exact Nat.div_add_mod (k + b * b - 1) (b * b)
    have hlt := Nat.mod_lt (k + b * b - 1) hbb_pos
    omega
  have hm_sub_lt : (m - 1) * (b * b) < k := by
    have hle : m * (b * b) ≤ k + b * b - 1 := Nat.div_mul_le_self (k + b * b - 1) (b * b)
    have : (m - 1) * (b * b) + b * b = m * (b * b) := by
      cases hm_eq : m
      · omega
      · simp [Nat.succ_mul]
    omega
  have h4m_ge : b + 5 ≤ 4 * m := by
    have h1 : (b + 5) * (b * b) ≤ 4 * (m * (b * b)) := by
      calc (b + 5) * (b * b) = (b + 5) * b ^ 2 := by ring
        _ ≤ 4 * k := h4k_ge
        _ ≤ 4 * (m * (b * b)) := Nat.mul_le_mul_left 4 hm_ge
    have h2 : (b + 5) * (b * b) ≤ (4 * m) * (b * b) := by linarith
    exact Nat.le_of_mul_le_mul_right h2 hbb_pos
  have hsingle_bound : (16 / 27 : ℝ) ^ b ≤ 1 / (k : ℝ) ^ 7 :=
    sixteen_div_twentyseven_pow_b k hk1
  let MatIdx := Fin (2 * k) × Fin (16 * k)
  have hcard_idx : Fintype.card MatIdx = (2 * k) * (16 * k) := by simp [MatIdx]
  -- Step 4: Union bound over all short tuples (L, w)
  have hfail_total :
      ((Finset.univ.filter (fun x : MatIdx → Bool => ¬ MatrixUniversal k (matToFun x))).card : ℝ) /
          (2 : ℝ) ^ (Fintype.card MatIdx) ≤
        1 / (k : ℝ) := by
    have hsub :
        Finset.univ.filter (fun x : MatIdx → Bool => ¬ MatrixUniversal k (matToFun x)) ⊆
        Finset.univ.biUnion (fun L : Fin b =>
          Finset.univ.biUnion (fun w : Fin (L.val + 1) → Fin k =>
            Finset.univ.filter (fun x : MatIdx → Bool =>
              k ≤ (BadStripTests hstrips_le (matToFun x) w).card))) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      by_contra hnot
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, not_exists,
        not_le] at hnot
      exact hx (matrixUniversal_of_short_bad_lt hk1 hb_pos hrb_ge hrb_le hstrips_le (matToFun x) hnot)
    have hcard_le :
        ((Finset.univ.filter (fun x : MatIdx → Bool => ¬ MatrixUniversal k (matToFun x))).card : ℝ) ≤
        ∑ L : Fin b, ∑ w : Fin (L.val + 1) → Fin k,
          ((Finset.univ.filter (fun x : MatIdx → Bool =>
            k ≤ (BadStripTests hstrips_le (matToFun x) w).card)).card : ℝ) := by
      have hnat :
          (Finset.univ.filter (fun x : MatIdx → Bool => ¬ MatrixUniversal k (matToFun x))).card ≤
          ∑ L : Fin b, ∑ w : Fin (L.val + 1) → Fin k,
            (Finset.univ.filter (fun x : MatIdx → Bool =>
              k ≤ (BadStripTests hstrips_le (matToFun x) w).card)).card := by
        calc
          (Finset.univ.filter (fun x : MatIdx → Bool => ¬ MatrixUniversal k (matToFun x))).card
              ≤ (Finset.univ.biUnion (fun L : Fin b =>
                  Finset.univ.biUnion (fun w : Fin (L.val + 1) → Fin k =>
                    Finset.univ.filter (fun x : MatIdx → Bool =>
                      k ≤ (BadStripTests hstrips_le (matToFun x) w).card)))).card :=
                Finset.card_le_card hsub
          _ ≤ ∑ L : Fin b, (Finset.univ.biUnion (fun w : Fin (L.val + 1) → Fin k =>
                Finset.univ.filter (fun x : MatIdx → Bool =>
                  k ≤ (BadStripTests hstrips_le (matToFun x) w).card))).card :=
                Finset.card_biUnion_le
          _ ≤ ∑ L : Fin b, ∑ w : Fin (L.val + 1) → Fin k,
                (Finset.univ.filter (fun x : MatIdx → Bool =>
                  k ≤ (BadStripTests hstrips_le (matToFun x) w).card)).card :=
                Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      exact_mod_cast hnat
    have hdiv_le :
        ((Finset.univ.filter (fun x : MatIdx → Bool => ¬ MatrixUniversal k (matToFun x))).card : ℝ) /
            (2 : ℝ) ^ (Fintype.card MatIdx) ≤
        ∑ L : Fin b, ∑ w : Fin (L.val + 1) → Fin k,
          (((Finset.univ.filter (fun x : MatIdx → Bool =>
            k ≤ (BadStripTests hstrips_le (matToFun x) w).card)).card : ℝ) /
            (2 : ℝ) ^ (Fintype.card MatIdx)) := by
      simp_rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right hcard_le (by positivity)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hstep1 :
        ∑ L : Fin b, ∑ w : Fin (L.val + 1) → Fin k,
          (((Finset.univ.filter (fun x : MatIdx → Bool =>
            k ≤ (BadStripTests hstrips_le (matToFun x) w).card)).card : ℝ) /
            (2 : ℝ) ^ (Fintype.card MatIdx)) ≤
        (b : ℝ) ^ 3 * (k : ℝ) ^ b * (((k : ℝ) ^ 3) ^ m * (1 / (k : ℝ) ^ 7) ^ m) := by
      calc
        ∑ L : Fin b, ∑ w : Fin (L.val + 1) → Fin k,
            (((Finset.univ.filter (fun x : MatIdx → Bool =>
              k ≤ (BadStripTests hstrips_le (matToFun x) w).card)).card : ℝ) /
              (2 : ℝ) ^ (Fintype.card MatIdx))
            ≤ ∑ L : Fin b, ∑ _w : Fin (L.val + 1) → Fin k,
                (((b * b : ℕ) : ℝ) * (((k : ℝ) ^ 3) ^ m * (1 / (k : ℝ) ^ 7) ^ m)) :=
              Finset.sum_le_sum fun L _ => Finset.sum_le_sum fun w _ =>
                prob_tuple_bad_ge_le hk1 hk2 hb_pos hr_pos hr_le_k hstrips_le hm_sub_lt
                  hsingle_bound L w
        _ ≤ ∑ _L : Fin b, (k : ℝ) ^ b *
              (((b * b : ℕ) : ℝ) * (((k : ℝ) ^ 3) ^ m * (1 / (k : ℝ) ^ 7) ^ m)) := by
              refine Finset.sum_le_sum fun L _ => ?_
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
                Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact pow_le_pow_right₀ (by exact_mod_cast hk1) L.isLt
        _ = (b : ℝ) ^ 3 * (k : ℝ) ^ b * (((k : ℝ) ^ 3) ^ m * (1 / (k : ℝ) ^ 7) ^ m) := by
              simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
              ring
    have hstep2 :
        (b : ℝ) ^ 3 * (k : ℝ) ^ b * (((k : ℝ) ^ 3) ^ m * (1 / (k : ℝ) ^ 7) ^ m) ≤ 1 / (k : ℝ) := by
      have hsimp :
          ((k : ℝ) ^ 3) ^ m * (1 / (k : ℝ) ^ 7) ^ m = 1 / (k : ℝ) ^ (4 * m) := by
        rw [one_div_pow, ← pow_mul, ← pow_mul, mul_one_div,
          show 7 * m = 3 * m + 4 * m by ring, pow_add,
          div_mul_eq_div_div, div_self (pow_ne_zero _ hk_pos.ne')]
      rw [hsimp]
      have hbR : (b : ℝ) ≤ (k : ℝ) := by exact_mod_cast hb_le_k
      have hb3 : (b : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hbR 3
      have hpow_ge : (k : ℝ) ^ (b + 4) ≤ (k : ℝ) ^ (4 * m) :=
        pow_le_pow_right₀ (by exact_mod_cast hk1) (by omega)
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hk_pos, one_mul]
      calc
        (b : ℝ) ^ 3 * (k : ℝ) ^ b * (k : ℝ)
            ≤ (k : ℝ) ^ 3 * (k : ℝ) ^ b * (k : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hb3 (pow_nonneg hk_pos.le b)) hk_pos.le
        _ = (k : ℝ) ^ (b + 4) := by rw [pow_add]; ring
        _ ≤ (k : ℝ) ^ (4 * m) := hpow_ge
    exact hdiv_le.trans (hstep1.trans hstep2)
  -- Step 5: Convert failure bound to probMatrixUniversal ≥ 1 - 1 / k
  have hcomp :
      (Finset.univ.filter (fun x : MatIdx → Bool => MatrixUniversal k (matToFun x))).card +
      (Finset.univ.filter (fun x : MatIdx → Bool => ¬ MatrixUniversal k (matToFun x))).card =
      2 ^ (Fintype.card MatIdx) := by
    have h := card_filter_add_card_filter_not
      (Finset.univ : Finset (MatIdx → Bool))
      (fun x : MatIdx → Bool => MatrixUniversal k (matToFun x))
    simpa [Fintype.card_fun, Fintype.card_bool] using h
  have hcard_toMat :
      (Finset.univ.filter (fun x : MatIdx → Bool => MatrixUniversal k (matToFun x))).card =
      (Finset.univ.filter (fun M : Fin (2 * k) → Fin (16 * k) → Bool => MatrixUniversal k M)).card := by
    refine Finset.card_bij (fun x _ => matToFun x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ h
      exact matToFun.injective h
    · intro M hM
      refine ⟨matToFun.symm M, ?_, matToFun.apply_symm_apply M⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
      simpa [matToFun.apply_symm_apply] using hM
  have hsum_prob :
      probMatrixUniversal k (2 * k) (16 * k) +
      ((Finset.univ.filter (fun x : MatIdx → Bool => ¬ MatrixUniversal k (matToFun x))).card : ℝ) /
        (2 : ℝ) ^ (Fintype.card MatIdx) = 1 := by
    unfold probMatrixUniversal
    rw [← hcard_toMat, hcard_idx, ← add_div]
    have hcompR :
        ((Finset.univ.filter (fun x : MatIdx → Bool => MatrixUniversal k (matToFun x))).card : ℝ) +
        ((Finset.univ.filter (fun x : MatIdx → Bool => ¬ MatrixUniversal k (matToFun x))).card : ℝ) =
        (2 : ℝ) ^ ((2 * k) * (16 * k)) := by
      rw [← hcard_idx]
      exact_mod_cast hcomp
    rw [hcompR, div_self (by positivity)]
  linarith

/-- Chen-Wang (2026) quadratic universality theorem: for every `ε ≥ 255`
(corresponding to `n ≥ 64 k²`), `probUniversal k (length ε k) → 1` as `k → ∞`. -/
private lemma tendsto_probUniversal_of_ge_255 (ε : ℝ) (hε : 255 ≤ ε) :
    Tendsto (fun k : ℕ => probUniversal k (length ε k)) atTop (𝓝 1) := by
  have hlower : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / (k : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨2 ^ 22, fun k hk => ?_⟩
    have hmat := one_sub_inv_le_probMatrixUniversal k hk
    have hcoup := probMatrixUniversal_le_probUniversal k (16 * k) (by omega)
    have hlen : 16 * k * (4 * k) ≤ length ε k := by
      unfold length
      have hreal : ((16 * k * (4 * k) : ℕ) : ℝ) ≤ (1 + ε) * (k : ℝ) ^ 2 / 4 := by
        have hk_sq : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
        have hcast : ((16 * k * (4 * k) : ℕ) : ℝ) = 64 * (k : ℝ) ^ 2 := by push_cast; ring
        rw [hcast]
        nlinarith
      exact_mod_cast hreal.trans (Nat.le_ceil _)
    exact hmat.trans (hcoup.trans (probUniversal_mono k hlen))
  · exact Filter.Eventually.of_forall fun k => probUniversal_le_one k (length ε k)

end ChenWangQuadratic

/-! ## Section 6: Reduction Hypotheses and Main Theorem -/

/-- Intermediate quadratic regime `3 < ε < 255` (corresponding to `k² < n < 64 k²`). -/
def H1 : Prop :=
  ∀ ε : ℝ, 3 < ε → ε < 255 →
    Tendsto (fun k : ℕ => probUniversal k (length ε k)) atTop (𝓝 1)

/-- Sharp Alon threshold regime `0 < ε ≤ 3` (corresponding to `k² / 4 < n ≤ k²`). -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 3 →
    Tendsto (fun k : ℕ => probUniversal k (length ε k)) atTop (𝓝 1)

/-- Reduction of Alon's conjecture to `H1` (`3 < ε < 255`) and `H2` (`0 < ε ≤ 3`),
with the Chen-Wang quadratic regime `ε ≥ 255` proved unconditionally above. -/
theorem main :
    H1 → H2 → type_of% @OMA.S_aist_alon_random_permutation_universality.main := by
  intro h1 h2 ε hε
  rcases le_or_gt 255 ε with h255 | h255
  · exact tendsto_probUniversal_of_ge_255 ε h255
  · rcases le_or_gt ε 3 with h3 | h3
    · exact h2 ε hε h3
    · exact h1 ε h3 h255

end OMA.R_aist_alon_random_permutation_universality_R1
