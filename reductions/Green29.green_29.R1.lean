import FormalConjectures.GreensOpenProblems.«29»
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Logic.Small.Set

-- Reduction Green29.green_29.R1 of Ben Green's Open Problem 29 / [Br13, Problem 6.6].
-- Credit: @Cameron-Lyons

/-!
# Exact-subgroup resolution, universe descent & abelian/non-abelian dyadic reduction for `Green29.green_29`

Note: `Green29.green_29` is Breuillard–Green–Tao Problem 6.6 (allowing arbitrary `S : Finset G`
with `S ^ 8 ⊆ A ^ 4`), which remains open in both abelian and non-abelian groups (unlike the
strengthened `S ⊆ A` variant `green_29.subset_counterexample`).

We prove unconditionally:
1. **Small-doubling exact-subgroup resolution** (`small_doubling_exact_subgroup`):
   Whenever `1 ≤ K < 2`, every `K`-approximate subgroup `A : Finset G` has covering size `≤ 1`,
   hence is a genuine subgroup (`(H : Set G) = A`), so `S = A` satisfies `S ^ 8 = A ^ 4 = A` with
   `S.card = A.card`.
2. **Universe elimination via finitely generated closure** (`small_closure_finset` &
   `type_zero_group_transfer`):
   For any group `G : Type u` in an arbitrary universe and any `K`-approximate subgroup `A : Finset G`
   with covering witness `F : Finset G`, the subgroup `H = Subgroup.closure ↑(A ∪ F)` is `Small.{0}`
   (via explicit signed word evaluation over `List (Fin (A ∪ F).card × Bool)`), embeds into a
   `Type 0` group `Shrink.{0} H` via `Equiv.group` / `Equiv.mulEquiv`, preserves commutativity or
   non-commutativity, and pushes `S₀ ^ 8 ⊆ A₀ ^ 4` back to `G` injectively.
3. **Dyadic parameter quantization & `Real.rpow` constant merging** (`exists_dyadic_cover`,
   `dyadic_rpow_transfer`, and `main`):
   Eliminates arbitrary real `K ≥ 2` by enclosing `K ≤ 2 ^ m ≤ 2 * K` (`m : ℕ, 1 ≤ m`) and merges
   constants across `1 ≤ K < 2`, `H1` (commutative `Type 0` groups at dyadic scales `K = 2 ^ m`),
   and `H2` (non-abelian `Type 0` groups at dyadic scales `K = 2 ^ m`).
-/

open scoped Pointwise

namespace OMA.R_Green29_green_29_R1

theorem subgroup_coe_pow_eq {G : Type*} [Group G] (H : Subgroup G) :
    ∀ n : ℕ, 1 ≤ n → (H : Set G) ^ n = (H : Set G) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction k with
  | zero => exact pow_one _
  | succ k ih =>
    rw [pow_succ, ih]
    ext x
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact H.mul_mem ha hb
    · intro hx
      exact ⟨x, hx, 1, H.one_mem, mul_one x⟩

theorem small_doubling_exact_subgroup {G : Type*} [Group G] [DecidableEq G]
    {K : ℝ} (A : Finset G) (hK2 : K < 2) (hA : IsApproximateSubgroup K (A : Set G)) :
    A ^ 8 ⊆ A ^ 4 := by
  obtain ⟨F, hF_card, hFA⟩ := hA.sq_covBySMul
  have hF_lt2_real : (F.card : ℝ) < ((2 : ℕ) : ℝ) := by push_cast; linarith
  have hF_lt2 : F.card < 2 := Nat.cast_lt.mp hF_lt2_real
  have hF_le1 : (F.card : ℝ) ≤ 1 := by exact_mod_cast (show F.card ≤ 1 by omega)
  have hA1 : IsApproximateSubgroup 1 (A : Set G) :=
    ⟨hA.one_mem, hA.inv_eq_self, ⟨F, hF_le1, hFA⟩⟩
  obtain ⟨H, hHA⟩ := isApproximateSubgroup_one.mp hA1
  rw [← Finset.coe_subset, Finset.coe_pow, Finset.coe_pow, ← hHA,
    subgroup_coe_pow_eq H 8 (by omega), subgroup_coe_pow_eq H 4 (by omega)]

theorem small_closure_finset {G : Type*} [Group G] (B : Finset G) :
    Small.{0} (Subgroup.closure (B : Set G)) := by
  classical
  let m : ℕ := Fintype.card B
  let eB : B ≃ Fin m := Fintype.equivFin B
  let step : Fin m × Bool → G := fun p ↦
    if p.2 then (eB.symm p.1).val else (eB.symm p.1).val⁻¹
  let eval : List (Fin m × Bool) → G := fun L ↦ (L.map step).prod
  have hsub : (Subgroup.closure (B : Set G) : Set G) ⊆ Set.range eval := by
    intro g hg
    refine Subgroup.closure_induction''
      (p := fun x _ ↦ x ∈ Set.range eval) ?_ ?_ ?_ ?_ hg
    · intro x hx
      have hxB : x ∈ B := Finset.mem_coe.mp hx
      refine ⟨[(eB ⟨x, hxB⟩, true)], ?_⟩
      simp [eval, step]
    · intro x hx
      have hxB : x ∈ B := Finset.mem_coe.mp hx
      refine ⟨[(eB ⟨x, hxB⟩, false)], ?_⟩
      simp [eval, step]
    · exact ⟨[], rfl⟩
    · rintro x y _ _ ⟨L₁, rfl⟩ ⟨L₂, rfl⟩
      refine ⟨L₁ ++ L₂, ?_⟩
      simp [eval, List.map_append, List.prod_append]
  exact small_subset hsub

theorem finset_pow_image_hom {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [DecidableEq G₁] [DecidableEq G₂]
    (ψ : G₁ →* G₂) (X : Finset G₁) (n : ℕ) :
    (X ^ n).image ψ = (X.image ψ) ^ n := by
  rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_pow, Finset.coe_pow, Finset.coe_image,
    Set.image_pow ψ]

theorem nat_le_two_pow_real (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases n with _ | n'
    · norm_num
    · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n' + 1) := by
        exact_mod_cast Nat.one_le_pow (n' + 1) 2 (by decide)
      rw [pow_succ (2 : ℝ) (n' + 1), Nat.cast_add, Nat.cast_one]
      linarith

theorem exists_dyadic_cover {K : ℝ} (hK2 : 2 ≤ K) :
    ∃ m : ℕ, 1 ≤ m ∧ K ≤ (2 : ℝ) ^ m ∧ (2 : ℝ) ^ m ≤ 2 * K := by
  classical
  have hex : ∃ m : ℕ, K ≤ (2 : ℝ) ^ m :=
    ⟨⌈K⌉₊, (Nat.le_ceil K).trans (nat_le_two_pow_real ⌈K⌉₊)⟩
  let m : ℕ := Nat.find hex
  have hm_ge : K ≤ (2 : ℝ) ^ m := Nat.find_spec hex
  have hm_pos : 1 ≤ m := by
    by_contra! hm0
    have hm_zero : m = 0 := by omega
    rw [hm_zero] at hm_ge
    norm_num at hm_ge
    linarith
  have hm_prev : ¬ (K ≤ (2 : ℝ) ^ (m - 1)) := Nat.find_min hex (by omega)
  push Not at hm_prev
  have hm_succ : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    ring
  refine ⟨m, hm_pos, hm_ge, ?_⟩
  linarith

theorem rpow_nonpos_le_one {x c : ℝ} (hx : 1 ≤ x) (hc : 0 ≤ c) :
    x ^ (-c) ≤ 1 := by
  calc
    x ^ (-c) ≤ x ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    _ = 1 := Real.rpow_zero x

theorem dyadic_rpow_transfer {C₀ C_i c c_i K : ℝ} {m : ℕ}
    (hC₀_nonneg : 0 ≤ C₀) (hC₀_le : C₀ ≤ C_i)
    (hc_pos : 0 < c) (hci_le : c_i ≤ c)
    (hK_ge2 : 2 ≤ K) (hm_upper : (2 : ℝ) ^ m ≤ 2 * K) :
    C₀ * (2 : ℝ) ^ (-c) * K ^ (-c) ≤ C_i * ((2 : ℝ) ^ m) ^ (-c_i) := by
  have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast Nat.one_le_pow m 2 (by decide)
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by linarith
  have hstep1 : (2 : ℝ) ^ (-c) * K ^ (-c) ≤ ((2 : ℝ) ^ m) ^ (-c) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ K)]
    exact Real.rpow_le_rpow_of_nonpos h2m_pos hm_upper (by linarith)
  have hstep2 : ((2 : ℝ) ^ m) ^ (-c) ≤ ((2 : ℝ) ^ m) ^ (-c_i) :=
    Real.rpow_le_rpow_of_exponent_le h2m_ge1 (by linarith)
  have hstep12 : (2 : ℝ) ^ (-c) * K ^ (-c) ≤ ((2 : ℝ) ^ m) ^ (-c_i) :=
    hstep1.trans hstep2
  have hrhs_nonneg : (0 : ℝ) ≤ ((2 : ℝ) ^ m) ^ (-c_i) :=
    Real.rpow_nonneg (by linarith) _
  calc
    C₀ * (2 : ℝ) ^ (-c) * K ^ (-c) = C₀ * ((2 : ℝ) ^ (-c) * K ^ (-c)) := by ring
    _ ≤ C₀ * ((2 : ℝ) ^ m) ^ (-c_i) :=
      mul_le_mul_of_nonneg_left hstep12 hC₀_nonneg
    _ ≤ C_i * ((2 : ℝ) ^ m) ^ (-c_i) :=
      mul_le_mul_of_nonneg_right hC₀_le hrhs_nonneg

theorem pullback_approx_subgroup_to_closure {G : Type*} [Group G] [DecidableEq G]
    {K : ℝ} (A : Finset G) (hA : IsApproximateSubgroup K (A : Set G)) :
    ∃ (B : Finset G) (A_H : Finset (Subgroup.closure (B : Set G))),
      A_H.card = A.card ∧
      (∀ x : Subgroup.closure (B : Set G), x ∈ A_H ↔ x.1 ∈ A) ∧
      IsApproximateSubgroup K (A_H : Set (Subgroup.closure (B : Set G))) := by
  classical
  obtain ⟨F, hF_card, hFA⟩ := hA.sq_covBySMul
  let B : Finset G := A ∪ F
  let H : Subgroup G := Subgroup.closure (B : Set G)
  have hA_in_H : ∀ a ∈ A, a ∈ H := fun a ha ↦
    Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_left F ha))
  have hF_in_H : ∀ f ∈ F, f ∈ H := fun f hf ↦
    Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_right A hf))
  let embA : {a // a ∈ A} ↪ H :=
    ⟨fun x ↦ ⟨x.1, hA_in_H x.1 x.2⟩,
      fun x y h ↦ Subtype.ext (congrArg (Subtype.val : H → G) h)⟩
  let embF : {f // f ∈ F} ↪ H :=
    ⟨fun x ↦ ⟨x.1, hF_in_H x.1 x.2⟩,
      fun x y h ↦ Subtype.ext (congrArg (Subtype.val : H → G) h)⟩
  let A_H : Finset H := A.attach.map embA
  let F_H : Finset H := F.attach.map embF
  have hmemA : ∀ x : H, x ∈ A_H ↔ x.1 ∈ A := by
    intro x
    simp only [A_H, Finset.mem_map, Finset.mem_attach, true_and, embA]
    constructor
    · rintro ⟨⟨a, ha⟩, heq⟩
      have hval : a = x.1 := congrArg (Subtype.val : H → G) heq
      rwa [← hval]
    · intro hx1
      exact ⟨⟨x.1, hx1⟩, Subtype.ext rfl⟩
  have hmemF : ∀ x : H, x ∈ F_H ↔ x.1 ∈ F := by
    intro x
    simp only [F_H, Finset.mem_map, Finset.mem_attach, true_and, embF]
    constructor
    · rintro ⟨⟨f, hf⟩, heq⟩
      have hval : f = x.1 := congrArg (Subtype.val : H → G) heq
      rwa [← hval]
    · intro hx1
      exact ⟨⟨x.1, hx1⟩, Subtype.ext rfl⟩
  have hcardA : A_H.card = A.card := by simp [A_H]
  have hcardF : F_H.card = F.card := by simp [F_H]
  refine ⟨B, A_H, hcardA, hmemA, ?_⟩
  refine ⟨?_, ?_, ⟨F_H, ?_, ?_⟩⟩
  · exact Finset.mem_coe.mpr ((hmemA 1).mpr (Finset.mem_coe.mp hA.one_mem))
  · ext x
    simp only [Set.mem_inv, Finset.mem_coe, hmemA]
    change x.1⁻¹ ∈ (A : Set G) ↔ x.1 ∈ (A : Set G)
    rw [← Set.mem_inv, hA.inv_eq_self]
  · rw [hcardF]
    exact hF_card
  · intro z hz
    rw [sq, Set.mem_mul] at hz
    rcases hz with ⟨x, hx, y, hy, rfl⟩
    have hxG : x.1 ∈ (A : Set G) := (hmemA x).mp (Finset.mem_coe.mp hx)
    have hyG : y.1 ∈ (A : Set G) := (hmemA y).mp (Finset.mem_coe.mp hy)
    have hxyG : x.1 * y.1 ∈ (A : Set G) ^ 2 := by
      rw [sq]
      exact Set.mul_mem_mul hxG hyG
    have hcovG := hFA hxyG
    rw [smul_eq_mul, Set.mem_mul] at hcovG
    rcases hcovG with ⟨f, hf, a, ha, hfa_eq⟩
    let f' : H := ⟨f, hF_in_H f (Finset.mem_coe.mp hf)⟩
    let a' : H := ⟨a, hA_in_H a (Finset.mem_coe.mp ha)⟩
    rw [smul_eq_mul, Set.mem_mul]
    refine ⟨f', Finset.mem_coe.mpr ((hmemF f').mpr (Finset.mem_coe.mp hf)),
      a', Finset.mem_coe.mpr ((hmemA a').mpr (Finset.mem_coe.mp ha)), ?_⟩
    exact Subtype.ext hfa_eq

/-- Abelian case of Breuillard–Green–Tao Problem 6.6 at dyadic scales in `Type 0`: there exist
absolute constants `C₁, c₁ > 0` such that every `2 ^ m`-approximate subgroup (`m ≥ 1`) of a
commutative group `G₀ : Type 0` admits `S` with `|S| ≥ C₁ (2 ^ m)^(-c₁) |A|` and `S ^ 8 ⊆ A ^ 4`. -/
def H1 : Prop :=
  ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧
    ∀ (G₀ : Type) [Group G₀] [DecidableEq G₀],
      (∀ x y : G₀, x * y = y * x) →
      ∀ (m : ℕ), 1 ≤ m →
        ∀ (A : Finset G₀),
          IsApproximateSubgroup ((2 : ℝ) ^ m) (A : Set G₀) →
          ∃ S : Finset G₀,
            C₁ * ((2 : ℝ) ^ m) ^ (-c₁) * (A.card : ℝ) ≤ (S.card : ℝ) ∧
            S ^ 8 ⊆ A ^ 4

/-- Non-abelian case of Breuillard–Green–Tao Problem 6.6 at dyadic scales in `Type 0`: there exist
absolute constants `C₂, c₂ > 0` such that every `2 ^ m`-approximate subgroup (`m ≥ 1`) of a
non-commutative group `G₀ : Type 0` admits `S` with `|S| ≥ C₂ (2 ^ m)^(-c₂) |A|` and
`S ^ 8 ⊆ A ^ 4`. -/
def H2 : Prop :=
  ∃ C₂ c₂ : ℝ, 0 < C₂ ∧ 0 < c₂ ∧
    ∀ (G₀ : Type) [Group G₀] [DecidableEq G₀],
      (∃ x y : G₀, x * y ≠ y * x) →
      ∀ (m : ℕ), 1 ≤ m →
        ∀ (A : Finset G₀),
          IsApproximateSubgroup ((2 : ℝ) ^ m) (A : Set G₀) →
          ∃ S : Finset G₀,
            C₂ * ((2 : ℝ) ^ m) ^ (-c₂) * (A.card : ℝ) ≤ (S.card : ℝ) ∧
            S ^ 8 ⊆ A ^ 4

theorem main : H1 → H2 → type_of% @Green29.green_29 := by
  classical
  rintro ⟨C₁, c₁, hC₁_pos, hc₁_pos, h1⟩ ⟨C₂, c₂, hC₂_pos, hc₂_pos, h2⟩
  let C₀ : ℝ := min 1 (min C₁ C₂)
  let c : ℝ := max c₁ c₂
  let C : ℝ := C₀ * (2 : ℝ) ^ (-c)
  have hC₀_pos : 0 < C₀ := lt_min one_pos (lt_min hC₁_pos hC₂_pos)
  have hc_pos : 0 < c := lt_of_lt_of_le hc₁_pos (le_max_left c₁ c₂)
  have hC_pos : 0 < C := mul_pos hC₀_pos (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨C, c, hC_pos, hc_pos, ?_⟩
  intro G _ _ K A hK1 hA
  by_cases hK2 : K < 2
  · refine ⟨A, ?_, small_doubling_exact_subgroup A hK2 hA⟩
    have hC₀_le1 : C₀ ≤ 1 := min_le_left _ _
    have h2_le1 : (2 : ℝ) ^ (-c) ≤ 1 := rpow_nonpos_le_one (by norm_num) hc_pos.le
    have hK_le1 : K ^ (-c) ≤ 1 := rpow_nonpos_le_one hK1 hc_pos.le
    have hC_le1 : C ≤ 1 := by
      dsimp only [C]
      exact mul_le_one₀ hC₀_le1 (Real.rpow_nonneg (by norm_num) _) h2_le1
    have hCK_le1 : C * K ^ (-c) ≤ 1 :=
      mul_le_one₀ hC_le1 (Real.rpow_nonneg (by linarith) _) hK_le1
    calc
      C * K ^ (-c) * (A.card : ℝ) ≤ 1 * (A.card : ℝ) :=
        mul_le_mul_of_nonneg_right hCK_le1 (Nat.cast_nonneg _)
      _ = (A.card : ℝ) := one_mul _
  · have hK_ge2 : 2 ≤ K := by linarith
    obtain ⟨m, hm_pos, hm_ge, hm_upper⟩ := exists_dyadic_cover hK_ge2
    have hA_dyadic : IsApproximateSubgroup ((2 : ℝ) ^ m) (A : Set G) := hA.mono hm_ge
    obtain ⟨B, A_H, hcardA_H, hmemA_H, hA_H⟩ := pullback_approx_subgroup_to_closure A hA_dyadic
    let H : Subgroup G := Subgroup.closure (B : Set G)
    have : Small.{0} H := small_closure_finset B
    let G₀ : Type := Shrink.{0} H
    let e : H ≃ G₀ := equivShrink.{0} H
    let : Group G₀ := e.symm.group
    let : DecidableEq G₀ := Classical.decEq G₀
    let φ : G₀ ≃* H := e.symm.mulEquiv
    let A₀ : Finset G₀ := A_H.image φ.symm
    have hcardA₀ : A₀.card = A.card := by
      rw [Finset.card_image_of_injective _ φ.symm.injective, hcardA_H]
    have hA₀_approx : IsApproximateSubgroup ((2 : ℝ) ^ m) (A₀ : Set G₀) := by
      have hcoe : (A₀ : Set G₀) = φ.symm.toMonoidHom '' (A_H : Set H) := Finset.coe_image
      rw [hcoe]
      exact hA_H.image φ.symm.toMonoidHom
    let ψ : G₀ →* G := H.subtype.comp φ.toMonoidHom
    have hψ_inj : Function.Injective ψ := H.subtype_injective.comp φ.injective
    have hψ_A₀_sub : A₀.image ψ ⊆ A := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨x₀, hx₀, rfl⟩
      rcases Finset.mem_image.mp hx₀ with ⟨xH, hxH, rfl⟩
      have hval : ψ (φ.symm xH) = xH.1 := by
        simp [ψ]
      rw [hval]
      exact (hmemA_H xH).mp hxH
    by_cases hab : ∀ x y : G₀, x * y = y * x
    · obtain ⟨S₀, hS₀_card, hS₀_pow⟩ := h1 G₀ hab m hm_pos A₀ hA₀_approx
      let S : Finset G := S₀.image ψ
      refine ⟨S, ?_, ?_⟩
      · have hS_card : S.card = S₀.card := Finset.card_image_of_injective _ hψ_inj
        have hC₀_le_C₁ : C₀ ≤ C₁ := (min_le_right _ _).trans (min_le_left _ _)
        have hcoef := dyadic_rpow_transfer hC₀_pos.le hC₀_le_C₁ hc_pos (le_max_left c₁ c₂)
          hK_ge2 hm_upper
        rw [hS_card, ← hcardA₀]
        calc
          C * K ^ (-c) * (A₀.card : ℝ) ≤ C₁ * ((2 : ℝ) ^ m) ^ (-c₁) * (A₀.card : ℝ) :=
            mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
          _ ≤ (S₀.card : ℝ) := hS₀_card
      · calc
          S ^ 8 = (S₀ ^ 8).image ψ := (finset_pow_image_hom ψ S₀ 8).symm
          _ ⊆ (A₀ ^ 4).image ψ := Finset.image_subset_image hS₀_pow
          _ = (A₀.image ψ) ^ 4 := finset_pow_image_hom ψ A₀ 4
          _ ⊆ A ^ 4 := by gcongr
    · push Not at hab
      obtain ⟨S₀, hS₀_card, hS₀_pow⟩ := h2 G₀ hab m hm_pos A₀ hA₀_approx
      let S : Finset G := S₀.image ψ
      refine ⟨S, ?_, ?_⟩
      · have hS_card : S.card = S₀.card := Finset.card_image_of_injective _ hψ_inj
        have hC₀_le_C₂ : C₀ ≤ C₂ := (min_le_right _ _).trans (min_le_right _ _)
        have hcoef := dyadic_rpow_transfer hC₀_pos.le hC₀_le_C₂ hc_pos (le_max_right c₁ c₂)
          hK_ge2 hm_upper
        rw [hS_card, ← hcardA₀]
        calc
          C * K ^ (-c) * (A₀.card : ℝ) ≤ C₂ * ((2 : ℝ) ^ m) ^ (-c₂) * (A₀.card : ℝ) :=
            mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
          _ ≤ (S₀.card : ℝ) := hS₀_card
      · calc
          S ^ 8 = (S₀ ^ 8).image ψ := (finset_pow_image_hom ψ S₀ 8).symm
          _ ⊆ (A₀ ^ 4).image ψ := Finset.image_subset_image hS₀_pow
          _ = (A₀.image ψ) ^ 4 := finset_pow_image_hom ψ A₀ 4
          _ ⊆ A ^ 4 := by gcongr

end OMA.R_Green29_green_29_R1
