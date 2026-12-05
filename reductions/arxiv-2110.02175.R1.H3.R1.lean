import OMAReductions.R_arxiv_2110_02175_R1
import Mathlib

/-!
# Delsarte–Hoffman Ratio Bound and Small-Order Split for `arxiv-2110.02175.R1.H3`

Reduces Shirazi's `t = 2` upper bound (`arXiv:2110.02175`, *Discrete Math.* 346 (2023) 113444) by:
1. Proving unconditionally that the set of perfect matchings of `Fin (2 * k)` has exact cardinality
   `Nat.doubleFactorial (2 * k - 1)`.
2. Proving unconditionally the Delsarte–Hoffman centered quadratic-form ratio bound on perfect
   matchings: any symmetric real kernel vanishing on pairwise set-wise `2`-intersecting pairs with
   constant nonnegative row sum `R` and zero-sum quadratic lower bound `-lam` satisfying
   `(2 * k - 1) * (2 * k - 3) * lam ≤ 3 * (R + lam)` forces `F.card ≤ 3 * (2 * k - 5)!!`.
3. Splitting into the finite small-order regime `4 ≤ k ≤ 6` (`H1`) and the `7 ≤ k` Delsarte–Hoffman
   kernel existence from Shirazi §3.1 / Theorem 3.3 (`H2`).
-/

namespace OMA.R_arxiv_2110_02175_R1_H3_R1

open OMA.S_arxiv_2110_02175
open scoped BigOperators Classical

/-- Small-order regime (`4 ≤ k ≤ 6`): every pairwise set-wise 2-intersecting family of perfect
matchings of `K_{2k}` has size at most `3 * (2k - 5)!!`. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 6 →
    ∀ F : Finset (Equiv.Perm (Fin (2 * k))),
      (∀ σ ∈ F, IsPerfectMatching σ) →
      (∀ σ ∈ F, ∀ τ ∈ F, SetwiseIntersecting 2 σ τ) →
      F.card ≤ 3 * Nat.doubleFactorial (2 * k - 5)

/-- Asymptotic Hoffman-kernel regime (`7 ≤ k`, Shirazi Theorem 3.3): existence of a symmetric real
kernel on perfect matchings vanishing on set-wise 2-intersecting pairs whose constant row sum `R`
and zero-sum minimum-eigenvalue bound `-lam` satisfy `(2k - 1)(2k - 3) * lam ≤ 3 * (R + lam)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 7 ≤ k →
    ∃ (W : Equiv.Perm (Fin (2 * k)) → Equiv.Perm (Fin (2 * k)) → ℝ) (R lam : ℝ),
      0 ≤ R ∧ 0 < lam ∧
      ((2 * k - 1 : ℕ) : ℝ) * ((2 * k - 3 : ℕ) : ℝ) * lam ≤ 3 * (R + lam) ∧
      let M := Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * k)) => IsPerfectMatching σ)
      (∀ σ ∈ M, ∀ τ ∈ M, W σ τ = W τ σ) ∧
      (∀ σ ∈ M, ∀ τ ∈ M, SetwiseIntersecting 2 σ τ → W σ τ = 0) ∧
      (∀ σ ∈ M, ∑ τ ∈ M, W σ τ = R) ∧
      (∀ u : Equiv.Perm (Fin (2 * k)) → ℝ, (∑ σ ∈ M, u σ = 0) →
        -lam * (∑ σ ∈ M, (u σ) ^ 2) ≤ ∑ σ ∈ M, ∑ τ ∈ M, u σ * W σ τ * u τ)

lemma card_fpf_inv :
    ∀ (k : ℕ) (α : Type) [Fintype α] [DecidableEq α],
      Fintype.card α = 2 * k →
      (Finset.univ.filter (fun σ : Equiv.Perm α => σ * σ = 1 ∧ ∀ x, σ x ≠ x)).card =
        Nat.doubleFactorial (2 * k - 1)
  | 0, α, _, _, hcard => by
    have hempty : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
    have heq :
        Finset.univ.filter (fun σ : Equiv.Perm α => σ * σ = 1 ∧ ∀ x, σ x ≠ x) = {1} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _
        exact Equiv.ext fun x => hempty.false x |>.elim
      · rintro rfl
        exact ⟨mul_one 1, fun x => hempty.false x |>.elim⟩
    rw [heq]
    rfl
  | k + 1, α, _, _, hcard => by
    classical
    obtain ⟨a⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    let M : Finset (Equiv.Perm α) :=
      Finset.univ.filter (fun σ : Equiv.Perm α => σ * σ = 1 ∧ ∀ x, σ x ≠ x)
    let B : Finset α := Finset.univ.erase a
    have hM_biUnion : M = B.biUnion (fun b => M.filter (fun σ => σ a = b)) := by
      ext σ
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hσ
        have hfp : σ a ≠ a := (Finset.mem_filter.mp hσ).2.2 a
        exact ⟨σ a, Finset.mem_erase.mpr ⟨hfp, Finset.mem_univ _⟩, hσ, rfl⟩
      · rintro ⟨_, _, hσ, _⟩
        exact hσ
    have hdisj : (B : Set α).PairwiseDisjoint (fun b => M.filter (fun σ => σ a = b)) := by
      intro b₁ _ b₂ _ hne
      refine Finset.disjoint_left.mpr fun σ h1 h2 => ?_
      have e1 : σ a = b₁ := (Finset.mem_filter.mp h1).2
      have e2 : σ a = b₂ := (Finset.mem_filter.mp h2).2
      exact hne (e1.symm.trans e2)
    have hfiber : ∀ b ∈ B,
        (M.filter (fun σ => σ a = b)).card = Nat.doubleFactorial (2 * k - 1) := by
      intro b hb
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      have hab : a ≠ b := hba.symm
      let S_ab : Finset α := B.erase b
      have hS_mem : ∀ x : α, x ∈ S_ab ↔ x ≠ b ∧ x ≠ a := by
        intro x
        simp only [S_ab, B, Finset.mem_erase, Finset.mem_univ, and_true]
      have hS_card : Fintype.card ↥S_ab = 2 * k := by
        rw [Fintype.card_coe, Finset.card_erase_of_mem hb,
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard]
        omega
      let M_sub : Finset (Equiv.Perm ↥S_ab) :=
        Finset.univ.filter (fun τ : Equiv.Perm ↥S_ab => τ * τ = 1 ∧ ∀ u, τ u ≠ u)
      let e_b : {σ : Equiv.Perm α // σ ∈ M.filter (fun σ => σ a = b)} ≃
          {τ : Equiv.Perm ↥S_ab // τ ∈ M_sub} :=
        { toFun := fun ⟨σ, hσ⟩ => by
            have hσM : σ * σ = 1 ∧ ∀ x, σ x ≠ x := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
            have hσa : σ a = b := (Finset.mem_filter.mp hσ).2
            have hinv : ∀ x : α, σ (σ x) = x := fun x => by
              have hx := Equiv.Perm.ext_iff.mp hσM.1 x
              simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using hx
            have hσb : σ b = a := by rw [← hσa]; exact hinv a
            have hmap : ∀ u : ↥S_ab, σ u.1 ∈ S_ab := fun u => by
              obtain ⟨hub, hua⟩ := (hS_mem u.1).mp u.2
              refine (hS_mem (σ u.1)).mpr ⟨?_, ?_⟩
              · intro heq
                have := congrArg σ heq
                rw [hinv, hσb] at this
                exact hua this
              · intro heq
                have := congrArg σ heq
                rw [hinv, hσa] at this
                exact hub this
            let f_to : ↥S_ab → ↥S_ab := fun u => ⟨σ u.1, hmap u⟩
            let τ : Equiv.Perm ↥S_ab :=
              ⟨f_to, f_to, fun u => Subtype.ext (hinv u.1), fun u => Subtype.ext (hinv u.1)⟩
            refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
            · exact Equiv.ext fun u => Subtype.ext (hinv u.1)
            · intro u hu_eq
              exact hσM.2 u.1 (congrArg Subtype.val hu_eq)
          invFun := fun ⟨τ, hτ⟩ => by
            have hτM : τ * τ = 1 ∧ ∀ u, τ u ≠ u := (Finset.mem_filter.mp hτ).2
            have hτ_inv : ∀ u : ↥S_ab, τ (τ u) = u := fun u => by
              have hu := Equiv.Perm.ext_iff.mp hτM.1 u
              simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using hu
            let g : α → α := fun x =>
              if hxa : x = a then b
              else if hxb : x = b then a
              else (τ ⟨x, (hS_mem x).mpr ⟨hxb, hxa⟩⟩).1
            have hg_inv : ∀ x : α, g (g x) = x := fun x => by
              by_cases hxa : x = a
              · subst hxa
                dsimp only [g]
                rw [dif_pos rfl, dif_neg hba, dif_pos rfl]
              · by_cases hxb : x = b
                · subst hxb
                  dsimp only [g]
                  rw [dif_neg hba, dif_pos rfl, dif_pos rfl]
                · let u : ↥S_ab := ⟨x, (hS_mem x).mpr ⟨hxb, hxa⟩⟩
                  have hgx : g x = (τ u).1 := by
                    dsimp only [g]
                    rw [dif_neg hxa, dif_neg hxb]
                  obtain ⟨htub, htua⟩ := (hS_mem (τ u).1).mp (τ u).2
                  rw [hgx]
                  dsimp only [g]
                  rw [dif_neg htua, dif_neg htub]
                  have hsub_eq : (⟨(τ u).1, (hS_mem (τ u).1).mpr ⟨htub, htua⟩⟩ : ↥S_ab) = τ u :=
                    Subtype.ext rfl
                  rw [hsub_eq, hτ_inv u]
            let σ : Equiv.Perm α := ⟨g, g, hg_inv, hg_inv⟩
            refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩⟩
            · exact Equiv.ext hg_inv
            · intro x
              change g x ≠ x
              by_cases hxa : x = a
              · subst hxa
                dsimp only [g]
                rw [dif_pos rfl]
                exact hba
              · by_cases hxb : x = b
                · subst hxb
                  dsimp only [g]
                  rw [dif_neg hba, dif_pos rfl]
                  exact hab
                · dsimp only [g]
                  rw [dif_neg hxa, dif_neg hxb]
                  intro heq
                  exact hτM.2 ⟨x, (hS_mem x).mpr ⟨hxb, hxa⟩⟩ (Subtype.ext heq)
            · change g a = b
              dsimp only [g]
              rw [dif_pos rfl]
          left_inv := fun ⟨σ, hσ⟩ => by
            have hσM : σ * σ = 1 ∧ ∀ x, σ x ≠ x := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
            have hσa : σ a = b := (Finset.mem_filter.mp hσ).2
            have hinv : ∀ x : α, σ (σ x) = x := fun x => by
              have hx := Equiv.Perm.ext_iff.mp hσM.1 x
              simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using hx
            have hσb : σ b = a := by rw [← hσa]; exact hinv a
            refine Subtype.ext (Equiv.ext fun x => ?_)
            by_cases hxa : x = a
            · subst x
              change (if h : a = a then b else if h2 : a = b then a else σ a) = σ a
              rw [dif_pos rfl, hσa]
            · by_cases hxb : x = b
              · subst x
                change (if h : b = a then b else if h2 : b = b then a else σ b) = σ b
                rw [dif_neg hba, dif_pos rfl, hσb]
              · change (if h : x = a then b else if h2 : x = b then a else σ x) = σ x
                rw [dif_neg hxa, dif_neg hxb]
          right_inv := fun ⟨τ, hτ⟩ => by
            refine Subtype.ext (Equiv.ext fun u => Subtype.ext ?_)
            obtain ⟨hub, hua⟩ := (hS_mem u.1).mp u.2
            change (if hxa : u.1 = a then b else if hxb : u.1 = b then a else
              (τ ⟨u.1, (hS_mem u.1).mpr ⟨hxb, hxa⟩⟩).1) = (τ u).1
            rw [dif_neg hua, dif_neg hub] }
      have hcard_eq : (M.filter (fun σ => σ a = b)).card = M_sub.card := by
        rw [← Fintype.card_coe, ← Fintype.card_coe M_sub]
        exact Fintype.card_congr e_b
      rw [hcard_eq]
      exact card_fpf_inv k ↥S_ab hS_card
    have hB_card : B.card = 2 * k + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard]
      omega
    change M.card = Nat.doubleFactorial (2 * (k + 1) - 1)
    rw [hM_biUnion, Finset.card_biUnion hdisj, Finset.sum_congr rfl hfiber,
      Finset.sum_const, smul_eq_mul, hB_card,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_add_one]

lemma card_perfectMatchings (k : ℕ) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * k)) => IsPerfectMatching σ)).card =
      Nat.doubleFactorial (2 * k - 1) := by
  convert card_fpf_inv k (Fin (2 * k)) (by simp)
  rfl

lemma hoffman_upper_bound (k : ℕ) (hk : 7 ≤ k)
    (W : Equiv.Perm (Fin (2 * k)) → Equiv.Perm (Fin (2 * k)) → ℝ) (R lam : ℝ)
    (hR_nn : 0 ≤ R) (hlam_pos : 0 < lam)
    (hratio : ((2 * k - 1 : ℕ) : ℝ) * ((2 * k - 3 : ℕ) : ℝ) * lam ≤ 3 * (R + lam))
    (hsymm : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * k)) => IsPerfectMatching σ),
      ∀ τ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * k)) => IsPerfectMatching σ),
        W σ τ = W τ σ)
    (hzero : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * k)) => IsPerfectMatching σ),
      ∀ τ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * k)) => IsPerfectMatching σ),
        SetwiseIntersecting 2 σ τ → W σ τ = 0)
    (hrow : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * k)) => IsPerfectMatching σ),
      ∑ τ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * k)) => IsPerfectMatching σ),
        W σ τ = R)
    (hquad : ∀ u : Equiv.Perm (Fin (2 * k)) → ℝ,
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * k)) => IsPerfectMatching σ),
        u σ = 0) →
      -lam * (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * k)) => IsPerfectMatching σ),
        (u σ) ^ 2) ≤
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * k)) => IsPerfectMatching σ),
        ∑ τ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * k)) => IsPerfectMatching σ),
          u σ * W σ τ * u τ)
    (F : Finset (Equiv.Perm (Fin (2 * k))))
    (hFM : ∀ σ ∈ F, IsPerfectMatching σ)
    (hF_int : ∀ σ ∈ F, ∀ τ ∈ F, SetwiseIntersecting 2 σ τ) :
    F.card ≤ 3 * Nat.doubleFactorial (2 * k - 5) := by
  classical
  by_cases hF0 : F.card = 0
  · omega
  let M : Finset (Equiv.Perm (Fin (2 * k))) :=
    Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * k)) => IsPerfectMatching σ)
  have hF_sub : F ⊆ M :=
    fun σ hσ => Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hFM σ hσ⟩
  have hM_card : M.card = Nat.doubleFactorial (2 * k - 1) := card_perfectMatchings k
  have hM_fact :
      M.card = (2 * k - 1) * (2 * k - 3) * Nat.doubleFactorial (2 * k - 5) := by
    rw [hM_card,
      show 2 * k - 1 = (2 * k - 3) + 2 by omega, Nat.doubleFactorial_add_two,
      show 2 * k - 3 = (2 * k - 5) + 2 by omega, Nat.doubleFactorial_add_two, mul_assoc]
  have hM_pos_nat : 0 < M.card := hM_card ▸ Nat.doubleFactorial_pos _
  let m : ℝ := (M.card : ℝ)
  let f : ℝ := (F.card : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr hM_pos_nat
  have hf_pos : 0 < f := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hF0)
  have hsum_ind : ∀ g : Equiv.Perm (Fin (2 * k)) → ℝ,
      (∑ σ ∈ M, if σ ∈ F then g σ else 0) = ∑ σ ∈ F, g σ := by
    intro g
    rw [← Finset.sum_subset hF_sub (fun _ _ hnot => if_neg hnot)]
    exact Finset.sum_congr rfl fun _ h => if_pos h
  let I : Equiv.Perm (Fin (2 * k)) → ℝ := fun σ => if σ ∈ F then m else 0
  let u : Equiv.Perm (Fin (2 * k)) → ℝ := fun σ => I σ - f
  have hsum_I : ∑ σ ∈ M, I σ = f * m := by
    dsimp only [I]
    rw [hsum_ind, Finset.sum_const, nsmul_eq_mul]
  have hsum_u : ∑ σ ∈ M, u σ = 0 := by
    dsimp only [u]
    rw [Finset.sum_sub_distrib, hsum_I, Finset.sum_const, nsmul_eq_mul]
    dsimp only [m, f]
    ring
  have hsum_u2 : ∑ σ ∈ M, (u σ) ^ 2 = m * f * (m - f) := by
    have hpt : ∀ σ : Equiv.Perm (Fin (2 * k)),
        (u σ) ^ 2 = (if σ ∈ F then m ^ 2 - 2 * m * f else 0) + f ^ 2 := by
      intro σ
      dsimp only [u, I]
      split_ifs <;> ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, hsum_ind, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
    dsimp only [m, f]
    ring
  have hsum_II : ∑ σ ∈ M, ∑ τ ∈ M, I σ * W σ τ * I τ = 0 := by
    refine Finset.sum_eq_zero fun σ hσM => Finset.sum_eq_zero fun τ hτM => ?_
    dsimp only [I]
    by_cases hσF : σ ∈ F
    · by_cases hτF : τ ∈ F
      · rw [if_pos hσF, if_pos hτF, hzero σ hσM τ hτM (hF_int σ hσF τ hτF)]
        ring
      · rw [if_neg hτF, mul_zero]
    · rw [if_neg hσF, zero_mul, zero_mul]
  have hsum_IW : ∑ σ ∈ M, ∑ τ ∈ M, f * I σ * W σ τ = m * f ^ 2 * R := by
    have hinner : ∀ σ ∈ M, ∑ τ ∈ M, f * I σ * W σ τ = f * R * I σ := by
      intro σ hσM
      rw [← Finset.mul_sum, hrow σ hσM]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, hsum_I]
    ring
  have hsum_WI : ∑ σ ∈ M, ∑ τ ∈ M, f * W σ τ * I τ = m * f ^ 2 * R := by
    rw [Finset.sum_comm]
    have hinner : ∀ τ ∈ M, ∑ σ ∈ M, f * W σ τ * I τ = f * R * I τ := by
      intro τ hτM
      have hswap : ∀ σ ∈ M, f * W σ τ * I τ = (f * I τ) * W τ σ := by
        intro σ hσM
        rw [hsymm σ hσM τ hτM]
        ring
      rw [Finset.sum_congr rfl hswap, ← Finset.mul_sum, hrow τ hτM]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, hsum_I]
    ring
  have hsum_WW : ∑ σ ∈ M, ∑ τ ∈ M, f ^ 2 * W σ τ = m * f ^ 2 * R := by
    have hinner : ∀ σ ∈ M, ∑ τ ∈ M, f ^ 2 * W σ τ = f ^ 2 * R := by
      intro σ hσM
      rw [← Finset.mul_sum, hrow σ hσM]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    dsimp only [m]
    ring
  have hsum_quad : ∑ σ ∈ M, ∑ τ ∈ M, u σ * W σ τ * u τ = -m * f ^ 2 * R := by
    have hexp : ∀ σ τ : Equiv.Perm (Fin (2 * k)),
        u σ * W σ τ * u τ =
          (I σ * W σ τ * I τ - f * I σ * W σ τ) + (f ^ 2 * W σ τ - f * W σ τ * I τ) := by
      intro σ τ
      dsimp only [u]
      ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsum_II, hsum_IW, hsum_WW, hsum_WI]
    ring
  have hq := hquad u hsum_u
  rw [hsum_u2, hsum_quad] at hq
  have hmf_pos : 0 < m * f := mul_pos hm_pos hf_pos
  have hkey : (R + lam) * f ≤ lam * m := by
    have hprod_le : m * f * ((R + lam) * f - lam * m) ≤ m * f * 0 := by
      linarith
    have hsub_le : (R + lam) * f - lam * m ≤ 0 :=
      le_of_mul_le_mul_left hprod_le hmf_pos
    linarith
  have hM_fact_R :
      m = ((2 * k - 1 : ℕ) : ℝ) * ((2 * k - 3 : ℕ) : ℝ) *
        (Nat.doubleFactorial (2 * k - 5) : ℝ) := by
    dsimp only [m]
    exact_mod_cast hM_fact
  have hRlam_pos : 0 < R + lam := by linarith
  have hmul_bound :
      (R + lam) * f ≤ (R + lam) * (3 * (Nat.doubleFactorial (2 * k - 5) : ℝ)) := by
    calc
      (R + lam) * f ≤ lam * m := hkey
      _ = (((2 * k - 1 : ℕ) : ℝ) * ((2 * k - 3 : ℕ) : ℝ) * lam) *
            (Nat.doubleFactorial (2 * k - 5) : ℝ) := by rw [hM_fact_R]; ring
      _ ≤ (3 * (R + lam)) * (Nat.doubleFactorial (2 * k - 5) : ℝ) :=
            mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)
      _ = (R + lam) * (3 * (Nat.doubleFactorial (2 * k - 5) : ℝ)) := by ring
  have hf_le : f ≤ 3 * (Nat.doubleFactorial (2 * k - 5) : ℝ) :=
    le_of_mul_le_mul_left hmul_bound hRlam_pos
  dsimp only [f] at hf_le
  exact_mod_cast hf_le

theorem main : H1 → H2 → OMA.R_arxiv_2110_02175_R1.H3 := by
  intro h1 h2 k hk4 F hFM hF_int
  have htarget :
      Nat.doubleFactorial (2 * 2 - 1) * Nat.doubleFactorial (2 * k - 2 * 2 - 1) =
        3 * Nat.doubleFactorial (2 * k - 5) := by
    rw [show 2 * 2 - 1 = 3 by decide, show Nat.doubleFactorial 3 = 3 by rfl,
      show 2 * k - 2 * 2 - 1 = 2 * k - 5 by omega]
  rw [htarget]
  by_cases hk6 : k ≤ 6
  · exact h1 k hk4 hk6 F hFM hF_int
  · obtain ⟨W, R, lam, hR_nn, hlam_pos, hratio, hsymm, hzero, hrow, hquad⟩ :=
      h2 k (by omega)
    exact hoffman_upper_bound k (by omega) W R lam hR_nn hlam_pos hratio
      hsymm hzero hrow hquad F hFM hF_int

end OMA.R_arxiv_2110_02175_R1_H3_R1
