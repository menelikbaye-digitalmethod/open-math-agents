import OMAStatements.S_mo_290865
import Mathlib

/-!
# Proof of MathOverflow #290865

We prove a slightly stronger bound than requested: under the hypotheses of MathOverflow #290865,
`|{x ∈ V : ω ∧ x is decomposable}| ≤ q^{n-1} - q^{n-k} = q^{n-k} (q^{k-1} - 1)`,
which is at most `q^{n-k} (q^{k-3} - 1) (q^2 + 1)` for all `k ≥ 5` and `q ≥ 2`.

## Proof outline

1. Fix a basis `b` of `V` and lift `b.det` to a linear volume form `vol : ExteriorAlgebra F V →ₗ[F] F`.
2. Define the alternating trilinear form `α(x, y, z) = vol (ω * ι x * ι y * ι z)` on `V`, and
   for each `x ∈ V` let `B x` be the alternating bilinear form `(y, z) ↦ α(x, y, z)`.
3. Using the induced basis of `⋀^{n-2} V`, `ker α = annihilator ω` (dimension `n - k`).
4. Whenever `ω ∧ x` is decomposable of degree `n - 2`, `B x ≠ 0` and the `(n - 2)`-dimensional
   span of its factors lies in `ker (B x)`, forcing `finrank (ker (B x)) = n - 2`.
5. Pick any `w₀` in `S = {x ∉ annihilator ω | finrank (ker (B x)) = n - 2}` (if nonempty) and let
   `K = ker (B w₀)` (dimension `n - 2`, containing `annihilator ω`) and
   `L = {w ∈ V | ∀ z₁ z₂ ∈ K, α(w, z₁, z₂) = 0}`.
6. For any `w ∈ S \ K`, the hyperplane `M = {v ∈ V | B w w₀ v = 0}` contains `K`, `w₀ ∉ ker (B w)`,
   and `ker (B w)` (dimension `n - 2`), so `M = F ∙ w₀ + ker (B w)`. Hence `B w` vanishes on `K × K`,
   proving `S \ K ⊆ L \ K`.
7. Since `r = finrank L - finrank (L ⊓ K) ≤ finrank V - finrank K = 2`:
   - `r = 0`: `|S| ≤ |K \ V_ω| = q^{n-2} - q^{n-k} ≤ q^{n-1} - q^{n-k}`.
   - `r = 1`: `|L \ K| ≤ q^{n-2} (q - 1)`, so `|S| ≤ q^{n-1} - q^{n-k}`.
   - `r = 2`: if `L ⊓ K = K` then `L = V`, and the kernel of `z ↦ α(e₁, e₂, z)` on `K` has
     dimension `≥ n - 3` and lies in `ker α = V_ω` (dimension `n - k`), contradicting `k ≥ 5`.
     Otherwise `α|_K ≠ 0`, so `finrank (L ⊓ K) ≤ (n - 2) - 3 = n - 5`, giving
     `|L \ K| ≤ q^{n-5} (q^2 - 1)` and `|S| ≤ q^{n-2} - q^{n-k} + q^{n-5} (q^2 - 1) ≤ q^{n-1} - q^{n-k}`.
-/

namespace OMA.P_mo_290865

section ExteriorHelpers

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma ι_mul_swap (x y : V) :
    ExteriorAlgebra.ι F y * ExteriorAlgebra.ι F x =
      -(ExteriorAlgebra.ι F x * ExteriorAlgebra.ι F y) := by
  have h := ExteriorAlgebra.ι_add_mul_swap (R := F) x y
  exact eq_neg_of_add_eq_zero_right h

private lemma ι_mul_list_prod_mul_ι (a : V) :
    ∀ l : List V,
      ExteriorAlgebra.ι F a * (l.map (ExteriorAlgebra.ι F)).prod * ExteriorAlgebra.ι F a = 0
  | [] => by simp
  | b :: t => by
      simp only [List.map_cons, List.prod_cons]
      have h1 :
          ExteriorAlgebra.ι F a * (ExteriorAlgebra.ι F b * (t.map (ExteriorAlgebra.ι F)).prod) *
            ExteriorAlgebra.ι F a =
          (ExteriorAlgebra.ι F a * ExteriorAlgebra.ι F b) *
            ((t.map (ExteriorAlgebra.ι F)).prod * ExteriorAlgebra.ι F a) := by
        simp [mul_assoc]
      rw [h1, ι_mul_swap b a]
      simp only [neg_mul, mul_assoc]
      rw [← mul_assoc (ExteriorAlgebra.ι F a), ι_mul_list_prod_mul_ι a t, mul_zero, neg_zero]

private lemma list_prod_mul_ι_eq_zero_of_mem {u : V} :
    ∀ {l : List V}, u ∈ l → (l.map (ExteriorAlgebra.ι F)).prod * ExteriorAlgebra.ι F u = 0
  | [], h => by cases h
  | a :: t, h => by
      simp only [List.map_cons, List.prod_cons]
      rcases List.mem_cons.mp h with rfl | ht
      · exact ι_mul_list_prod_mul_ι u t
      · rw [mul_assoc, list_prod_mul_ι_eq_zero_of_mem ht, mul_zero]

private lemma ιMulti_mul_ι_eq_zero_of_mem_span {d : ℕ} (v : Fin d → V) {y : V}
    (hy : y ∈ Submodule.span F (Set.range v)) :
    ExteriorAlgebra.ιMulti F d v * ExteriorAlgebra.ι F y = 0 := by
  let f : V →ₗ[F] ExteriorAlgebra F V :=
    (LinearMap.mulLeft F (ExteriorAlgebra.ιMulti F d v)).comp (ExteriorAlgebra.ι F)
  change f y = 0
  have hle : Submodule.span F (Set.range v) ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change ExteriorAlgebra.ιMulti F d v * ExteriorAlgebra.ι F (v i) = 0
    rw [ExteriorAlgebra.ιMulti_apply]
    have hmap : (List.ofFn fun j => ExteriorAlgebra.ι F (v j)) =
        (List.ofFn v).map (ExteriorAlgebra.ι F) := by
      rw [List.map_ofFn]
      rfl
    rw [hmap]
    exact list_prod_mul_ι_eq_zero_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩)
  exact hle hy

private noncomputable def vol {n : ℕ} (b : Module.Basis (Fin n) F V) :
    ExteriorAlgebra F V →ₗ[F] F :=
  ExteriorAlgebra.liftAlternating fun i =>
    if h : i = n then h ▸ b.det else 0

private lemma vol_ιMulti {n : ℕ} (b : Module.Basis (Fin n) F V) (v : Fin n → V) :
    vol b (ExteriorAlgebra.ιMulti F n v) = b.det v := by
  simp [vol, ExteriorAlgebra.liftAlternating_apply_ιMulti]

private lemma orderEmbOfFin_univ_eq {n : ℕ} (hcard : (Finset.univ : Finset (Fin n)).card = n)
    (i : Fin n) : (Finset.univ : Finset (Fin n)).orderEmbOfFin hcard i = i := by
  let f : Fin n ↪o Fin n := (Finset.univ : Finset (Fin n)).orderEmbOfFin hcard
  have hle : ∀ j : Fin n, j ≤ f j := f.strictMono.id_le
  have hge : ∀ j : Fin n, f j ≤ j := by
    intro j
    by_contra hlt
    push Not at hlt
    have hcard_lt : (Finset.Ioi j).card < (Finset.image f (Finset.Ici j)).card := by
      rw [Finset.card_image_of_injective _ f.injective]
      have h1 : (Finset.Ioi j).card < (Finset.Ici j).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset Finset.Ioi_subset_Ici_self]
        exact ⟨j, Finset.mem_Ici.mpr le_rfl, by simp⟩
      exact h1
    have hsub : Finset.image f (Finset.Ici j) ⊆ Finset.Ioi j := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      rw [Finset.mem_Ici] at hk
      rw [Finset.mem_Ioi]
      exact lt_of_lt_of_le hlt (f.monotone hk)
    exact absurd (Finset.card_le_card hsub) (not_le.mpr hcard_lt)
  exact le_antisymm (hge i) (hle i)

private lemma vol_basis_univ {n : ℕ} (b : Module.Basis (Fin n) F V) :
    vol b (b.ExteriorAlgebra Finset.univ) = 1 := by
  have hcard : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
  rw [ExteriorAlgebra.basis_apply_ofCard b hcard]
  change vol b (ExteriorAlgebra.ιMulti F n (b ∘ (Set.powersetCard.ofFinEmbEquiv.symm
    (Set.powersetCard.ofCard hcard)))) = 1
  rw [vol_ιMulti]
  have heq : (b ∘ (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard hcard))) = b := by
    ext i
    simp only [Function.comp_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply,
      Set.powersetCard.ofCard]
    exact congrArg b (orderEmbOfFin_univ_eq hcard i)
  rw [heq]
  exact b.det_self

private lemma mul_ι_mem_exteriorPower {d : ℕ} (ω : ⋀[F]^d V) (x : V) :
    (ω : ExteriorAlgebra F V) * ExteriorAlgebra.ι F x ∈ ⋀[F]^(d + 1) V := by
  change (ω : ExteriorAlgebra F V) * ExteriorAlgebra.ι F x ∈
    (LinearMap.range (ExteriorAlgebra.ι F : V →ₗ[F] _)) ^ (d + 1)
  rw [pow_succ]
  exact Submodule.mul_mem_mul ω.2 (LinearMap.mem_range_self _ x)

private lemma exists_pair_vol_ne_zero {n : ℕ} (hn : 2 ≤ n) (b : Module.Basis (Fin n) F V)
    (η : ⋀[F]^(n - 2) V) (hη : η ≠ 0) :
    ∃ i j : Fin n, vol b ((η : ExteriorAlgebra F V) *
      ExteriorAlgebra.ι F (b i) * ExteriorAlgebra.ι F (b j)) ≠ 0 := by
  classical
  let B := b.exteriorPower (n - 2)
  have hrepr : B.repr η ≠ 0 := by
    intro h0
    exact hη (B.repr.injective (by simpa using h0))
  obtain ⟨s, hs⟩ : ∃ s : Set.powersetCard (Fin n) (n - 2), B.repr η s ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hrepr (Finsupp.ext hall)
  have hcomp_card : s.valᶜ.card = 2 := by
    rw [Finset.card_compl, Fintype.card_fin, s.prop]
    omega
  obtain ⟨i₀, j₀, hij₀, hcomp_eq⟩ := Finset.card_eq_two.mp hcomp_card
  obtain ⟨i, j, hij, hpair_eq⟩ : ∃ i j : Fin n, i < j ∧ ({i, j} : Finset (Fin n)) = s.valᶜ := by
    rcases lt_or_gt_of_ne hij₀ with h | h
    · exact ⟨i₀, j₀, h, hcomp_eq.symm⟩
    · exact ⟨j₀, i₀, h, by rw [Finset.pair_comm, ← hcomp_eq]⟩
  let u : Set.powersetCard (Fin n) 2 := ⟨{i, j}, Finset.card_pair (ne_of_lt hij)⟩
  have hu_eq : b.ExteriorAlgebra u.val = ExteriorAlgebra.ι F (b i) * ExteriorAlgebra.ι F (b j) := by
    rw [ExteriorAlgebra.basis_apply_powersetCard b u]
    change ExteriorAlgebra.ιMulti F 2 (b ∘ (Set.powersetCard.ofFinEmbEquiv.symm u)) = _
    rw [ExteriorAlgebra.ιMulti_apply]
    have h0 : (Set.powersetCard.ofFinEmbEquiv.symm u) 0 = i := by
      simp [u, Set.powersetCard.ofFinEmbEquiv_symm_apply]
      have hm := Finset.orderEmbOfFin_mem ({i, j} : Finset (Fin n)) (Finset.card_pair (ne_of_lt hij)) 0
      have hm1 := Finset.orderEmbOfFin_mem ({i, j} : Finset (Fin n)) (Finset.card_pair (ne_of_lt hij)) 1
      have hlt : ({i, j} : Finset (Fin n)).orderEmbOfFin (Finset.card_pair (ne_of_lt hij)) 0 <
          ({i, j} : Finset (Fin n)).orderEmbOfFin (Finset.card_pair (ne_of_lt hij)) 1 :=
        (Finset.orderEmbOfFin _ _).strictMono (by decide)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm hm1
      rcases hm with h | h <;> rcases hm1 with h' | h'
      · exact h
      · exact h
      · rw [h, h'] at hlt; exact absurd hij (not_lt.mpr (le_of_lt hlt))
      · rw [h, h'] at hlt; exact absurd hlt (lt_irrefl _)
    have h1 : (Set.powersetCard.ofFinEmbEquiv.symm u) 1 = j := by
      simp [u, Set.powersetCard.ofFinEmbEquiv_symm_apply]
      have hm := Finset.orderEmbOfFin_mem ({i, j} : Finset (Fin n)) (Finset.card_pair (ne_of_lt hij)) 0
      have hm1 := Finset.orderEmbOfFin_mem ({i, j} : Finset (Fin n)) (Finset.card_pair (ne_of_lt hij)) 1
      have hlt : ({i, j} : Finset (Fin n)).orderEmbOfFin (Finset.card_pair (ne_of_lt hij)) 0 <
          ({i, j} : Finset (Fin n)).orderEmbOfFin (Finset.card_pair (ne_of_lt hij)) 1 :=
        (Finset.orderEmbOfFin _ _).strictMono (by decide)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm hm1
      rcases hm with h | h <;> rcases hm1 with h' | h'
      · rw [h, h'] at hlt; exact absurd hlt (lt_irrefl _)
      · exact h'
      · rw [h, h'] at hlt; exact absurd hij (not_lt.mpr (le_of_lt hlt))
      · rw [h, h'] at hlt; exact absurd hlt (lt_irrefl _)
    simp [List.ofFn_succ, h0, h1]
  refine ⟨i, j, ?_⟩
  have hsum : (η : ExteriorAlgebra F V) =
      ∑ t : Set.powersetCard (Fin n) (n - 2), (B.repr η t) • b.ExteriorAlgebra t.val := by
    have h1 := (B.sum_repr η).symm
    have h2 : (η : ExteriorAlgebra F V) =
        ∑ t : Set.powersetCard (Fin n) (n - 2), (B.repr η t) • ((B t : ⋀[F]^(n - 2) V) : ExteriorAlgebra F V) := by
      conv_lhs => rw [h1]
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rfl
    rw [h2]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [ExteriorAlgebra.basis_eq_coe_basis b t]
  rw [mul_assoc, ← hu_eq, hsum, Finset.sum_mul, map_sum]
  have hdisj_s : Disjoint s.val u.val := by
    change Disjoint s.val ({i, j} : Finset (Fin n))
    rw [hpair_eq]
    exact disjoint_compl_right
  have hterm : ∀ t : Set.powersetCard (Fin n) (n - 2), t ≠ s →
      vol b ((B.repr η t • b.ExteriorAlgebra t.val) * b.ExteriorAlgebra u.val) = 0 := by
    intro t hts
    have hnd : ¬ Disjoint t.val u.val := by
      intro hd
      change Disjoint t.val ({i, j} : Finset (Fin n)) at hd
      rw [hpair_eq] at hd
      have hsub : t.val ⊆ s.val := by
        intro a ha
        by_contra has
        exact Finset.disjoint_left.mp hd ha (Finset.mem_compl.mpr has)
      have heq_val : t.val = s.val := Finset.eq_of_subset_of_card_le hsub (by rw [t.prop, s.prop])
      exact hts (Subtype.ext heq_val)
    rw [smul_mul_assoc, ExteriorAlgebra.basis_mul_of_not_disjoint b t u hnd, smul_zero, map_zero]
  rw [Finset.sum_eq_single s (fun t _ hts => hterm t hts) (by simp)]
  rw [smul_mul_assoc, map_smul, ExteriorAlgebra.basis_mul_of_disjoint b s u hdisj_s]
  have hunion : (Set.powersetCard.disjUnion hdisj_s).val = (Finset.univ : Finset (Fin n)) := by
    ext x
    simp only [Set.powersetCard.disjUnion, Finset.mem_disjUnion, Finset.mem_univ, iff_true]
    change x ∈ s.val ∨ x ∈ ({i, j} : Finset (Fin n))
    rw [hpair_eq, Finset.mem_compl]
    exact em (x ∈ s.val)
  rw [hunion, Units.smul_def, map_zsmul, vol_basis_univ b]
  have hsign : ((Set.powersetCard.permOfDisjoint hdisj_s).sign : ℤ) • (1 : F) ≠ 0 := by
    rcases Int.units_eq_one_or (Set.powersetCard.permOfDisjoint hdisj_s).sign with h1 | h1
    · simp [h1]
    · simp [h1]
  exact smul_ne_zero hs hsign

end ExteriorHelpers

section CountingTheorem

variable {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Module.Finite F V]

private lemma pow_arith_aux (q : ℕ) (hq : 2 ≤ q) : q ^ 3 + (q ^ 2 - 1) ≤ q ^ 4 := by
  have hq2_ge : 1 ≤ q ^ 2 := by nlinarith
  zify [hq2_ge]
  have h1 : (1 : ℤ) ≤ (q : ℤ) ^ 2 - (q : ℤ) - 1 := by nlinarith
  have h2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := by nlinarith
  nlinarith [mul_nonneg h2 (sub_nonneg.mpr h1)]

private lemma final_arith_aux (q n k : ℕ) (hq : 2 ≤ q) (hk : 5 ≤ k) (hkn : k ≤ n) :
    q ^ (n - 1) - q ^ (n - k) ≤ q ^ (n - k) * (q ^ (k - 3) - 1) * (q ^ 2 + 1) := by
  have hexp1 : n - 1 = (n - k) + (k - 1) := by omega
  have hexp2 : k - 1 = (k - 3) + 2 := by omega
  have hfactor : q ^ (n - 1) - q ^ (n - k) = q ^ (n - k) * (q ^ (k - 1) - 1) := by
    rw [hexp1, pow_add, Nat.mul_sub_left_distrib, mul_one]
  rw [hfactor, mul_assoc]
  apply Nat.mul_le_mul_left
  have hq_k3 : 1 ≤ q ^ (k - 3) := Nat.one_le_pow _ _ (by omega)
  have hq_k1 : 1 ≤ q ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  have hq_k3_ge : q ^ 2 ≤ q ^ (k - 3) := Nat.pow_le_pow_right (by omega) (by omega)
  zify [hq_k1, hq_k3]
  have hexp_z : ((q : ℤ) ^ (k - 1)) = (q : ℤ) ^ (k - 3) * (q : ℤ) ^ 2 := by
    rw [hexp2, pow_add]
  have hq_k3_ge_z : ((q : ℤ) ^ 2) ≤ (q : ℤ) ^ (k - 3) := by exact_mod_cast hq_k3_ge
  nlinarith

private lemma ncard_submodule_eq (S : Submodule F V) :
    (S : Set V).ncard = Fintype.card F ^ Module.finrank F S := by
  have : Finite V := Module.finite_of_finite F
  let _ : Fintype S := Fintype.ofFinite S
  rw [← Nat.card_coe_set_eq (S : Set V), Nat.card_eq_fintype_card]
  exact Module.card_eq_pow_finrank (K := F) (V := S)

/-- Core linear-algebraic counting theorem: for an alternating trilinear form `α` on an
`n`-dimensional vector space `V` over `F` (`n ≥ 6`), if `ker α` has dimension `n - k` with
`5 ≤ k ≤ n`, then the set of vectors `x ∉ ker α` for which the alternating bilinear form
`B x(y, z) = α(x, y, z)` has kernel of dimension `≥ n - 2` has cardinality at most
`q^{n-1} - q^{n-k}`. -/
private theorem card_rank2_le
    (n k : ℕ) (hn : 6 ≤ n) (hk : 5 ≤ k) (hkn : k ≤ n)
    (hdimV : Module.finrank F V = n)
    (α : V →ₗ[F] V →ₗ[F] V →ₗ[F] F)
    (hα_12 : ∀ x y : V, α x x y = 0)
    (hα_23 : ∀ x y : V, α x y y = 0)
    (hα_13 : ∀ x y : V, α x y x = 0)
    (hdimKer : Module.finrank F (LinearMap.ker α) = n - k) :
    Set.ncard {x : V | (∃ y z : V, α x y z ≠ 0) ∧
      n - 2 ≤ Module.finrank F (LinearMap.ker (α x))} ≤
      Fintype.card F ^ (n - 1) - Fintype.card F ^ (n - k) := by
  classical
  have : Finite V := Module.finite_of_finite F
  set q := Fintype.card F with hq_def
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  -- Antisymmetry properties of α
  have hswap23 : ∀ x y z : V, α x z y = -α x y z := by
    intro x y z
    have h := hα_23 x (y + z)
    simp only [map_add, LinearMap.add_apply, hα_23 x y, hα_23 x z, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hswap12 : ∀ x y z : V, α y x z = -α x y z := by
    intro x y z
    have h := hα_12 (x + y) z
    simp only [map_add, LinearMap.add_apply, hα_12 x z, hα_12 y z, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hswap13 : ∀ x y z : V, α z y x = -α x y z := by
    intro x y z
    have h := hα_13 (x + z) y
    simp only [map_add, LinearMap.add_apply, hα_13 x y, hα_13 z y, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  -- Kernel of α as a submodule of V
  let Kerα : Submodule F V := LinearMap.ker α
  have hmem_Kerα : ∀ x : V, x ∈ Kerα ↔ ∀ y z : V, α x y z = 0 := by
    intro x
    simp only [Kerα, LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
  -- Helper: if α x ≠ 0, then finrank (ker (α x)) ≤ n - 2
  have hfinrank_ker_le : ∀ x : V, (∃ y z : V, α x y z ≠ 0) →
      Module.finrank F (LinearMap.ker (α x)) ≤ n - 2 := by
    intro x ⟨y, z, hyz⟩
    by_contra hlt
    push Not at hlt
    have hge : n - 1 ≤ Module.finrank F (LinearMap.ker (α x)) := by omega
    -- Either ker (α x) = ⊤ or codimension 1
    by_cases htop : LinearMap.ker (α x) = ⊤
    · have hy : y ∈ LinearMap.ker (α x) := htop ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at hy
      exact hyz (by simpa using LinearMap.congr_fun hy z)
    · -- Codimension 1: pick v₀ ∉ ker (α x), then ker (α x) ⊔ F ∙ v₀ = ⊤
      obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, v₀ ∉ LinearMap.ker (α x) := by
        by_contra h; push Not at h; exact htop (eq_top_iff.mpr fun v _ => h v)
      have hsup_dim : Module.finrank F ↥(LinearMap.ker (α x) ⊔ Submodule.span F {v₀}) = n := by
        have hv₀_ne : v₀ ≠ 0 := fun h0 => hv₀ (h0 ▸ Submodule.zero_mem _)
        have hdisj : Disjoint (LinearMap.ker (α x)) (Submodule.span F {v₀}) := by
          rw [Submodule.disjoint_def]
          intro u hu hspan
          rw [Submodule.mem_span_singleton] at hspan
          obtain ⟨c, rfl⟩ := hspan
          by_cases hc : c = 0
          · simp [hc]
          · exfalso
            have hv0_mem : v₀ ∈ LinearMap.ker (α x) := by
              have := Submodule.smul_mem _ c⁻¹ hu
              rwa [inv_smul_smul₀ hc] at this
            exact hv₀ hv0_mem
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (α x)) (Submodule.span F {v₀})
        rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv₀_ne] at h1
        have hle : Module.finrank F ↥(LinearMap.ker (α x) ⊔ Submodule.span F {v₀}) ≤ n := by
          rw [← hdimV]; exact Submodule.finrank_le _
        omega
      have hsup_top : LinearMap.ker (α x) ⊔ Submodule.span F {v₀} = ⊤ :=
        Submodule.eq_top_of_finrank_eq (hsup_dim.trans hdimV.symm)
      have hy_mem : y ∈ LinearMap.ker (α x) ⊔ Submodule.span F {v₀} := hsup_top ▸ Submodule.mem_top
      have hz_mem : z ∈ LinearMap.ker (α x) ⊔ Submodule.span F {v₀} := hsup_top ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at hy_mem hz_mem
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hy_mem
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := hz_mem
      rw [Submodule.mem_span_singleton] at hy₂ hz₂
      obtain ⟨a, rfl⟩ := hy₂
      obtain ⟨b, rfl⟩ := hz₂
      rw [LinearMap.mem_ker] at hy₁ hz₁
      have hval : α x (y₁ + a • v₀) (z₁ + b • v₀) = 0 := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        have h1 : α x y₁ z₁ = 0 := by simpa using LinearMap.congr_fun hy₁ z₁
        have h2 : α x y₁ v₀ = 0 := by simpa using LinearMap.congr_fun hy₁ v₀
        have h3 : α x v₀ z₁ = 0 := by
          rw [hswap23]; simpa using congrArg Neg.neg (LinearMap.congr_fun hz₁ v₀)
        have h4 : α x v₀ v₀ = 0 := hα_23 x v₀
        simp [h1, h2, h3, h4]
      exact hyz hval
  -- Define S
  let S : Set V := {x : V | (∃ y z : V, α x y z ≠ 0) ∧
    n - 2 ≤ Module.finrank F (LinearMap.ker (α x))}
  change S.ncard ≤ q ^ (n - 1) - q ^ (n - k)
  by_cases hS : S.Nonempty
  · obtain ⟨w₀, hw₀_nz, hw₀_ge⟩ := hS
    let K : Submodule F V := LinearMap.ker (α w₀)
    have hdimK : Module.finrank F K = n - 2 :=
      le_antisymm (hfinrank_ker_le w₀ hw₀_nz) hw₀_ge
    have hw₀K : w₀ ∈ K := by
      rw [LinearMap.mem_ker]; ext z; exact hα_12 w₀ z
    have hKerα_le_K : Kerα ≤ K := by
      intro v hv
      rw [hmem_Kerα] at hv
      rw [LinearMap.mem_ker]; ext z
      change α w₀ v z = 0
      rw [hswap12, hv w₀ z, neg_zero]
    -- Define L = {w ∈ V | ∀ z₁ z₂ ∈ K, α w z₁ z₂ = 0}
    let L : Submodule F V :=
      { carrier := {w : V | ∀ z₁ ∈ K, ∀ z₂ ∈ K, α w z₁ z₂ = 0}
        add_mem' := fun {a b} ha hb z₁ hz₁ z₂ hz₂ => by
          simp [ha z₁ hz₁ z₂ hz₂, hb z₁ hz₁ z₂ hz₂]
        zero_mem' := fun z₁ _ z₂ _ => by simp
        smul_mem' := fun c {a} ha z₁ hz₁ z₂ hz₂ => by
          simp [ha z₁ hz₁ z₂ hz₂] }
    -- Core inclusion: S \ K ⊆ L \ K
    have hS_diff_K : S \ (K : Set V) ⊆ (L : Set V) \ (K : Set V) := by
      rintro w ⟨⟨hw_nz, hw_ge⟩, hw_notK⟩
      refine ⟨?_, hw_notK⟩
      -- Show w ∈ L: ∀ z₁ ∈ K, ∀ z₂ ∈ K, α w z₁ z₂ = 0
      have hdim_kerw : Module.finrank F (LinearMap.ker (α w)) = n - 2 :=
        le_antisymm (hfinrank_ker_le w hw_nz) hw_ge
      let φ : V →ₗ[F] F := α w w₀
      have hφ_ne : φ ≠ 0 := by
        intro h0
        apply hw_notK
        change w ∈ K
        rw [LinearMap.mem_ker]
        ext v
        change α w₀ w v = 0
        have hv : α w w₀ v = 0 := by simpa [φ] using LinearMap.congr_fun h0 v
        rw [hswap12, hv, neg_zero]
      let M : Submodule F V := LinearMap.ker φ
      have hdimM : Module.finrank F M = n - 1 := by
        have hrt := LinearMap.finrank_range_add_finrank_ker φ
        have hrange_top : LinearMap.range φ = ⊤ := by
          obtain ⟨v, hv⟩ : ∃ v : V, φ v ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hφ_ne (LinearMap.ext hall)
          rw [eq_top_iff]
          intro c _
          refine ⟨(c * (φ v)⁻¹) • v, ?_⟩
          rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv, mul_one]
        have hr : Module.finrank F (LinearMap.range φ) = 1 := by
          rw [hrange_top, finrank_top, Module.finrank_self]
        rw [hr, hdimV] at hrt
        dsimp only [M]
        omega
      have hkerw_le_M : LinearMap.ker (α w) ≤ M := by
        intro v hv
        rw [LinearMap.mem_ker] at hv ⊢
        change α w w₀ v = 0
        rw [hswap23]
        simpa using congrArg Neg.neg (LinearMap.congr_fun hv w₀)
      have hw₀_M : w₀ ∈ M := by
        rw [LinearMap.mem_ker]; exact hα_23 w w₀
      have hw₀_not_kerw : w₀ ∉ LinearMap.ker (α w) := by
        intro hmem
        apply hφ_ne
        ext v
        exact LinearMap.congr_fun hmem v
      have hK_le_M : K ≤ M := by
        intro z hz
        rw [LinearMap.mem_ker] at hz ⊢
        change α w w₀ z = 0
        rw [hswap12, hswap23]
        simpa using LinearMap.congr_fun hz w
      have hM_eq : LinearMap.ker (α w) ⊔ Submodule.span F {w₀} = M := by
        have hle : LinearMap.ker (α w) ⊔ Submodule.span F {w₀} ≤ M :=
          sup_le hkerw_le_M (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₀_M))
        have hw₀_ne : w₀ ≠ 0 := fun h0 => hw₀_not_kerw (h0 ▸ Submodule.zero_mem _)
        have hdisj : Disjoint (LinearMap.ker (α w)) (Submodule.span F {w₀}) := by
          rw [Submodule.disjoint_def]
          intro u hu hspan
          rw [Submodule.mem_span_singleton] at hspan
          obtain ⟨c, rfl⟩ := hspan
          by_cases hc : c = 0
          · simp [hc]
          · exfalso
            have hw0_mem : w₀ ∈ LinearMap.ker (α w) := by
              have := Submodule.smul_mem _ c⁻¹ hu
              rwa [inv_smul_smul₀ hc] at this
            exact hw₀_not_kerw hw0_mem
        have hdim_sup : Module.finrank F ↥(LinearMap.ker (α w) ⊔ Submodule.span F {w₀}) = n - 1 := by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (α w)) (Submodule.span F {w₀})
          rw [hdisj.eq_bot, finrank_bot, add_zero, hdim_kerw, finrank_span_singleton hw₀_ne] at h1
          omega
        exact Submodule.eq_of_le_of_finrank_eq hle (hdim_sup.trans hdimM.symm)
      intro z₁ hz₁ z₂ hz₂
      have hz₁M : z₁ ∈ LinearMap.ker (α w) ⊔ Submodule.span F {w₀} := hM_eq ▸ hK_le_M hz₁
      rw [Submodule.mem_sup] at hz₁M
      obtain ⟨u, hu, v, hv, rfl⟩ := hz₁M
      rw [Submodule.mem_span_singleton] at hv
      obtain ⟨t, rfl⟩ := hv
      rw [LinearMap.mem_ker] at hu
      have hz₂M : α w w₀ z₂ = 0 := hK_le_M hz₂
      have huz₂ : α w u z₂ = 0 := by simpa using LinearMap.congr_fun hu z₂
      simp [huz₂, hz₂M]
    -- Also S ∩ K ⊆ K \ Kerα
    have hS_sub : S ⊆ ((K : Set V) \ (Kerα : Set V)) ∪ ((L : Set V) \ (K : Set V)) := by
      intro x hx
      by_cases hxK : x ∈ K
      · left
        refine ⟨hxK, fun hxKer => ?_⟩
        change x ∈ Kerα at hxKer
        rw [hmem_Kerα] at hxKer
        obtain ⟨y, z, hyz⟩ := hx.1
        exact hyz (hxKer y z)
      · right
        exact hS_diff_K ⟨hx, hxK⟩
    -- Count |K \ Kerα| and |L \ K|
    have hcard_K_diff : ((K : Set V) \ (Kerα : Set V)).ncard = q ^ (n - 2) - q ^ (n - k) := by
      rw [Set.ncard_sdiff (show (Kerα : Set V) ⊆ (K : Set V) from hKerα_le_K),
        ncard_submodule_eq K, ncard_submodule_eq Kerα, hdimK, hdimKer]
    have hcard_L_diff : ((L : Set V) \ (K : Set V)).ncard =
        q ^ Module.finrank F L - q ^ Module.finrank F ↥(L ⊓ K) := by
      have hset : (L : Set V) \ (K : Set V) = (L : Set V) \ ((L ⊓ K : Submodule F V) : Set V) := by
        ext x; simp
      rw [hset, Set.ncard_sdiff (show ((L ⊓ K : Submodule F V) : Set V) ⊆ (L : Set V) from inf_le_left),
        ncard_submodule_eq L, ncard_submodule_eq (L ⊓ K)]
    have hS_le : S.ncard ≤ (q ^ (n - 2) - q ^ (n - k)) +
        (q ^ Module.finrank F L - q ^ Module.finrank F ↥(L ⊓ K)) := by
      calc S.ncard
          ≤ (((K : Set V) \ (Kerα : Set V)) ∪ ((L : Set V) \ (K : Set V))).ncard :=
            Set.ncard_le_ncard hS_sub
        _ ≤ ((K : Set V) \ (Kerα : Set V)).ncard + ((L : Set V) \ (K : Set V)).ncard :=
            Set.ncard_union_le _ _
        _ = (q ^ (n - 2) - q ^ (n - k)) +
            (q ^ Module.finrank F L - q ^ Module.finrank F ↥(L ⊓ K)) := by
            rw [hcard_K_diff, hcard_L_diff]
    -- Bound r = finrank L - finrank (L ⊓ K) ≤ 2
    set d := Module.finrank F ↥(L ⊓ K) with hd_def
    have hd_le_L : d ≤ Module.finrank F L := Submodule.finrank_mono inf_le_left
    have hd_le_K : d ≤ n - 2 := by
      rw [← hdimK]; exact Submodule.finrank_mono inf_le_right
    have hL_le : Module.finrank F L ≤ d + 2 := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq L K
      have h2 : Module.finrank F ↥(L ⊔ K) ≤ n := by
        rw [← hdimV]; exact Submodule.finrank_le _
      rw [hdimK] at h1
      omega
    have hcases : Module.finrank F L = d ∨ Module.finrank F L = d + 1 ∨ Module.finrank F L = d + 2 := by
      omega
    have hpow_nk_le : q ^ (n - k) ≤ q ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow_n2_le : q ^ (n - 2) ≤ q ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rcases hcases with hL0 | hL1 | hL2
    · -- Case r = 0
      rw [hL0, Nat.sub_self, add_zero] at hS_le
      exact le_trans hS_le (Nat.sub_le_sub_right hpow_n2_le _)
    · -- Case r = 1
      rw [hL1] at hS_le
      have hdiff1 : q ^ (d + 1) - q ^ d ≤ q ^ (n - 1) - q ^ (n - 2) := by
        have h1 : q ^ (d + 1) - q ^ d = q ^ d * (q - 1) := by
          rw [pow_succ, Nat.mul_sub_left_distrib, mul_one]
        have h2 : q ^ (n - 1) - q ^ (n - 2) = q ^ (n - 2) * (q - 1) := by
          have hexp : n - 1 = (n - 2) + 1 := by omega
          rw [hexp, pow_succ, Nat.mul_sub_left_distrib, mul_one]
        rw [h1, h2]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hd_le_K)
      omega
    · -- Case r = 2
      -- First check whether α vanishes identically on K × K × K (i.e. L ⊓ K = K)
      by_cases hαK : ∀ z₁ ∈ K, ∀ z₂ ∈ K, ∀ z₃ ∈ K, α z₁ z₂ z₃ = 0
      · -- Then K ≤ L, so finrank (L ⊓ K) = n - 2, hence finrank L = n, so L = ⊤!
        exfalso
        have hK_le_L : K ≤ L := fun z₁ hz₁ z₂ hz₂ z₃ hz₃ => hαK z₁ hz₁ z₂ hz₂ z₃ hz₃
        have hd_eq : d = n - 2 := by
          rw [hd_def, inf_eq_right.mpr hK_le_L, hdimK]
        have hL_top : L = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [hL2, hd_eq, hdimV]; omega)
        -- Pick a complement of K in V (dimension 2), spanned by e₁, e₂
        obtain ⟨C, hC⟩ := Submodule.exists_isCompl K
        have hdimC : Module.finrank F C = 2 := by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq K C
          rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdimV, hdimK] at h1
          omega
        let bC : Module.Basis (Fin 2) F C := Module.finBasisOfFinrankEq F C hdimC
        let e₁ : V := (bC 0 : V)
        let e₂ : V := (bC 1 : V)
        -- Linear functional ψ : K →ₗ[F] F, z ↦ α e₁ e₂ z
        let ψ : K →ₗ[F] F := (α e₁ e₂).comp K.subtype
        have hkerψ_le : (LinearMap.ker ψ).map K.subtype ≤ Kerα := by
          rintro _ ⟨⟨z, hzK⟩, hzψ, rfl⟩
          change ⟨z, hzK⟩ ∈ LinearMap.ker ψ at hzψ
          rw [LinearMap.mem_ker] at hzψ
          change α e₁ e₂ z = 0 at hzψ
          change z ∈ Kerα
          rw [hmem_Kerα]
          intro x y
          -- Write x = x_C + x_K and y = y_C + y_K
          have hx_mem : x ∈ K ⊔ C := hC.sup_eq_top ▸ Submodule.mem_top
          have hy_mem : y ∈ K ⊔ C := hC.sup_eq_top ▸ Submodule.mem_top
          rw [Submodule.mem_sup] at hx_mem hy_mem
          obtain ⟨xK, hxK, xC, hxC, rfl⟩ := hx_mem
          obtain ⟨yK, hyK, yC, hyC, rfl⟩ := hy_mem
          have hL_all : ∀ w : V, ∀ u₁ ∈ K, ∀ u₂ ∈ K, α w u₁ u₂ = 0 := fun w =>
            show w ∈ L from hL_top ▸ Submodule.mem_top
          have h1 : α z xK yK = 0 := hL_all z xK hxK yK hyK
          have h2 : α z xK yC = 0 := by
            rw [hswap13, hswap23]; simp [hL_all yC z hzK xK hxK]
          have h3 : α z xC yK = 0 := by
            rw [hswap12]; simp [hL_all xC z hzK yK hyK]
          -- Express xC, yC in basis {e₁, e₂}
          have hxC_eq : xC = bC.repr ⟨xC, hxC⟩ 0 • e₁ + bC.repr ⟨xC, hxC⟩ 1 • e₂ := by
            have hcoe := congr_arg Subtype.val (bC.sum_repr ⟨xC, hxC⟩).symm
            simpa only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul] using hcoe
          have hyC_eq : yC = bC.repr ⟨yC, hyC⟩ 0 • e₁ + bC.repr ⟨yC, hyC⟩ 1 • e₂ := by
            have hcoe := congr_arg Subtype.val (bC.sum_repr ⟨yC, hyC⟩).symm
            simpa only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul] using hcoe
          have h4 : α z xC yC = 0 := by
            rw [hxC_eq, hyC_eq]
            have hz12 : α z e₁ e₂ = 0 := by
              rw [hswap12, hswap23, hzψ, neg_zero, neg_zero]
            have hz21 : α z e₂ e₁ = 0 := by
              rw [hswap23, hz12, neg_zero]
            simp [hz12, hz21, hα_23]
          simp [h1, h2, h3, h4]
        have hdim_kerψ : n - 3 ≤ Module.finrank F (LinearMap.ker ψ) := by
          have hrt := LinearMap.finrank_range_add_finrank_ker ψ
          have hr : Module.finrank F (LinearMap.range ψ) ≤ 1 := by
            simpa using Submodule.finrank_le (LinearMap.range ψ)
          rw [hdimK] at hrt
          omega
        have hdim_map : Module.finrank F ↥((LinearMap.ker ψ).map K.subtype) =
            Module.finrank F (LinearMap.ker ψ) :=
          LinearEquiv.finrank_eq
            (Submodule.equivMapOfInjective K.subtype K.injective_subtype (LinearMap.ker ψ)).symm
        have hle_kerα : Module.finrank F ↥((LinearMap.ker ψ).map K.subtype) ≤ n - k := by
          rw [← hdimKer]; exact Submodule.finrank_mono hkerψ_le
        omega
      · -- Subcase 2b: α|_K ≠ 0, so d ≤ n - 5!
        push Not at hαK
        obtain ⟨z₁, hz₁, z₂, hz₂, z₃, hz₃, hαz⟩ := hαK
        let T : Submodule F V := Submodule.span F ({z₁, z₂, z₃} : Set V)
        have hT_le_K : T ≤ K := by
          rw [Submodule.span_le]
          rintro v (rfl | rfl | rfl) <;> assumption
        have hrange3 : Set.range ![z₁, z₂, z₃] = ({z₁, z₂, z₃} : Set V) := by
          ext x
          simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
          · rintro (rfl | rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
        -- Show z₁, z₂, z₃ are linearly independent and T ⊓ (L ⊓ K) = ⊥
        have hli : LinearIndependent F ![z₁, z₂, z₃] := by
          rw [Fintype.linearIndependent_iff]
          intro c hc i
          have hsum : c 0 • z₁ + c 1 • z₂ + c 2 • z₃ = 0 := by
            simpa [Fin.sum_univ_three, add_assoc] using hc
          fin_cases i
          · have h0 : α (c 0 • z₁ + c 1 • z₂ + c 2 • z₃) z₂ z₃ = 0 := by rw [hsum]; simp
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              hα_12 z₂ z₃, hα_13 z₃ z₂, mul_zero, add_zero] at h0
            exact (mul_eq_zero.mp h0).resolve_right hαz
          · have h0 : α z₁ (c 0 • z₁ + c 1 • z₂ + c 2 • z₃) z₃ = 0 := by rw [hsum]; simp
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              hα_12 z₁ z₃, hα_23 z₁ z₃, mul_zero, zero_add, add_zero] at h0
            exact (mul_eq_zero.mp h0).resolve_right hαz
          · have h0 : α z₁ z₂ (c 0 • z₁ + c 1 • z₂ + c 2 • z₃) = 0 := by rw [hsum]; simp
            simp only [map_add, map_smul, smul_eq_mul,
              hα_13 z₁ z₂, hα_23 z₁ z₂, mul_zero, zero_add] at h0
            exact (mul_eq_zero.mp h0).resolve_right hαz
        have hdimT : Module.finrank F T = 3 := by
          change Module.finrank F (Submodule.span F ({z₁, z₂, z₃} : Set V)) = 3
          rw [← hrange3, finrank_span_eq_card hli, Fintype.card_fin]
        have hdisj : Disjoint T (L ⊓ K) := by
          rw [Submodule.disjoint_def]
          intro v hvT hvLK
          have hvT' : v ∈ Submodule.span F (Set.range ![z₁, z₂, z₃]) := by rwa [hrange3]
          rw [Submodule.mem_span_range_iff_exists_fun] at hvT'
          obtain ⟨c, rfl⟩ := hvT'
          have hv_eq : ∑ i : Fin 3, c i • ![z₁, z₂, z₃] i =
              c 0 • z₁ + c 1 • z₂ + c 2 • z₃ := by
            simp [Fin.sum_univ_three, add_assoc]
          rw [hv_eq] at hvLK ⊢
          have hvL : c 0 • z₁ + c 1 • z₂ + c 2 • z₃ ∈ L := hvLK.1
          have hc0 : c 0 = 0 := by
            have h0 : α (c 0 • z₁ + c 1 • z₂ + c 2 • z₃) z₂ z₃ = 0 := hvL z₂ hz₂ z₃ hz₃
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              hα_12 z₂ z₃, hα_13 z₃ z₂, mul_zero, add_zero] at h0
            exact (mul_eq_zero.mp h0).resolve_right hαz
          have hc1 : c 1 = 0 := by
            have h0 : α (c 0 • z₁ + c 1 • z₂ + c 2 • z₃) z₁ z₃ = 0 := hvL z₁ hz₁ z₃ hz₃
            simp only [hc0, zero_smul, zero_add, map_add, map_smul, LinearMap.add_apply,
              LinearMap.smul_apply, smul_eq_mul, hα_13 z₃ z₁, mul_zero, add_zero] at h0
            have h21 : α z₂ z₁ z₃ ≠ 0 := by rw [hswap12]; exact neg_ne_zero.mpr hαz
            exact (mul_eq_zero.mp h0).resolve_right h21
          have hc2 : c 2 = 0 := by
            have h0 : α (c 0 • z₁ + c 1 • z₂ + c 2 • z₃) z₁ z₂ = 0 := hvL z₁ hz₁ z₂ hz₂
            simp only [hc0, hc1, zero_smul, zero_add, map_smul, LinearMap.smul_apply,
              smul_eq_mul] at h0
            have h312 : α z₃ z₁ z₂ ≠ 0 := by
              rw [hswap13, hswap12, neg_neg]; exact hαz
            exact (mul_eq_zero.mp h0).resolve_right h312
          simp [hc0, hc1, hc2]
        have hd_le_n5 : d ≤ n - 5 := by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq T (L ⊓ K)
          rw [hdisj.eq_bot, finrank_bot, add_zero, hdimT] at h1
          have h2 : Module.finrank F ↥(T ⊔ (L ⊓ K)) ≤ n - 2 := by
            rw [← hdimK]; exact Submodule.finrank_mono (sup_le hT_le_K inf_le_right)
          omega
        -- Now arithmetic: q^(n-2) - q^(n-k) + (q^(d+2) - q^d) ≤ q^(n-1) - q^(n-k)
        rw [hL2] at hS_le
        have hdiff2 : q ^ (d + 2) - q ^ d ≤ q ^ (n - 5) * (q ^ 2 - 1) := by
          have h1 : q ^ (d + 2) - q ^ d = q ^ d * (q ^ 2 - 1) := by
            rw [pow_add, Nat.mul_sub_left_distrib, mul_one]
          rw [h1]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hd_le_n5)
        have hmain_arith : q ^ (n - 2) + q ^ (n - 5) * (q ^ 2 - 1) ≤ q ^ (n - 1) := by
          have hexp1 : n - 2 = (n - 5) + 3 := by omega
          have hexp2 : n - 1 = (n - 5) + 4 := by omega
          rw [hexp1, hexp2, pow_add, pow_add, ← Nat.mul_add]
          exact Nat.mul_le_mul_left _ (pow_arith_aux q hq2)
        omega
  · -- S is empty
    rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.ncard_empty]
    exact Nat.zero_le _

end CountingTheorem

end OMA.P_mo_290865

theorem OMA.solution : type_of% @OMA.S_mo_290865.main := by
  intro F _ _ V _ _ _ n k hn hk hkn hdimV ω hω hdimAnn
  classical
  let b : Module.Basis (Fin n) F V := Module.finBasisOfFinrankEq F V hdimV
  let v := OMA.P_mo_290865.vol b
  -- Define α(x, y, z) = vol b (ω * ι x * ι y * ι z) as a trilinear map
  let α : V →ₗ[F] V →ₗ[F] V →ₗ[F] F :=
    LinearMap.mk₂' F F
      (fun x y =>
        { toFun := fun z => v ((ω : ExteriorAlgebra F V) * ExteriorAlgebra.ι F x *
            ExteriorAlgebra.ι F y * ExteriorAlgebra.ι F z)
          map_add' := fun z₁ z₂ => by simp [mul_add]
          map_smul' := fun c z => by simp })
      (fun x₁ x₂ y => by ext z; simp [add_mul, mul_add])
      (fun c x y => by ext z; simp)
      (fun x y₁ y₂ => by ext z; simp [add_mul, mul_add])
      (fun c x y => by ext z; simp)
  have hα_12 : ∀ x y : V, α x x y = 0 := by
    intro x y
    change v ((ω : ExteriorAlgebra F V) * ExteriorAlgebra.ι F x *
      ExteriorAlgebra.ι F x * ExteriorAlgebra.ι F y) = 0
    rw [mul_assoc (ω : ExteriorAlgebra F V), ExteriorAlgebra.ι_sq_zero, mul_zero, zero_mul, map_zero]
  have hα_23 : ∀ x y : V, α x y y = 0 := by
    intro x y
    change v ((ω : ExteriorAlgebra F V) * ExteriorAlgebra.ι F x *
      ExteriorAlgebra.ι F y * ExteriorAlgebra.ι F y) = 0
    rw [mul_assoc ((ω : ExteriorAlgebra F V) * ExteriorAlgebra.ι F x),
      ExteriorAlgebra.ι_sq_zero, mul_zero, map_zero]
  have hα_13 : ∀ x y : V, α x y x = 0 := by
    intro x y
    change v ((ω : ExteriorAlgebra F V) * ExteriorAlgebra.ι F x *
      ExteriorAlgebra.ι F y * ExteriorAlgebra.ι F x) = 0
    have h1 : (ω : ExteriorAlgebra F V) * ExteriorAlgebra.ι F x *
        ExteriorAlgebra.ι F y * ExteriorAlgebra.ι F x =
        (ω : ExteriorAlgebra F V) *
        (ExteriorAlgebra.ι F x * (ExteriorAlgebra.ι F y * ExteriorAlgebra.ι F x)) := by
      simp [mul_assoc]
    rw [h1, OMA.P_mo_290865.ι_mul_swap x y, mul_neg, ← mul_assoc,
      ExteriorAlgebra.ι_sq_zero, zero_mul, neg_zero, mul_zero, map_zero]
  -- Show ker α = annihilator ω
  have hker_eq : LinearMap.ker α =
      OMA.S_mo_290865.annihilator ω := by
    ext x
    simp only [LinearMap.mem_ker, OMA.S_mo_290865.annihilator, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.ext_iff, LinearMap.zero_apply]
    constructor
    · intro hx
      by_contra hne
      have hmem : (ω : ExteriorAlgebra F V) * ExteriorAlgebra.ι F x ∈ ⋀[F]^(n - 2) V := by
        have h := OMA.P_mo_290865.mul_ι_mem_exteriorPower ω x
        have heq : n - 3 + 1 = n - 2 := by omega
        rwa [heq] at h
      let η : ⋀[F]^(n - 2) V := ⟨(ω : ExteriorAlgebra F V) * ExteriorAlgebra.ι F x, hmem⟩
      have hη : η ≠ 0 := fun h0 => hne (congr_arg Subtype.val h0)
      obtain ⟨i, j, hij⟩ := OMA.P_mo_290865.exists_pair_vol_ne_zero (by omega) b η hη
      exact hij (hx (b i) (b j))
    · intro hx y z
      change v ((ω : ExteriorAlgebra F V) * ExteriorAlgebra.ι F x *
        ExteriorAlgebra.ι F y * ExteriorAlgebra.ι F z) = 0
      rw [hx, zero_mul, zero_mul, map_zero]
  have hdimKer : Module.finrank F (LinearMap.ker α) = n - k := by
    rw [hker_eq, hdimAnn]
  -- Show every decomposable x lies in S
  have hsub :
      {x : V | OMA.S_mo_290865.IsDecomposable (n - 2)
        ((ω : ExteriorAlgebra F V) * ExteriorAlgebra.ι F x)} ⊆
      {x : V | (∃ y z : V, α x y z ≠ 0) ∧
        n - 2 ≤ Module.finrank F (LinearMap.ker (α x))} := by
    rintro x ⟨hne, u, hli, hu⟩
    refine ⟨?_, ?_⟩
    · have hmem : (ω : ExteriorAlgebra F V) * ExteriorAlgebra.ι F x ∈ ⋀[F]^(n - 2) V := by
        have h := OMA.P_mo_290865.mul_ι_mem_exteriorPower ω x
        have heq : n - 3 + 1 = n - 2 := by omega
        rwa [heq] at h
      let η : ⋀[F]^(n - 2) V := ⟨(ω : ExteriorAlgebra F V) * ExteriorAlgebra.ι F x, hmem⟩
      have hη : η ≠ 0 := fun h0 => hne (congr_arg Subtype.val h0)
      obtain ⟨i, j, hij⟩ := OMA.P_mo_290865.exists_pair_vol_ne_zero (by omega) b η hη
      exact ⟨b i, b j, hij⟩
    · have hspan_le : Submodule.span F (Set.range u) ≤ LinearMap.ker (α x) := by
        intro y hy
        rw [LinearMap.mem_ker]
        ext z
        change v ((ω : ExteriorAlgebra F V) * ExteriorAlgebra.ι F x *
          ExteriorAlgebra.ι F y * ExteriorAlgebra.ι F z) = 0
        rw [hu, OMA.P_mo_290865.ιMulti_mul_ι_eq_zero_of_mem_span u hy, zero_mul, map_zero]
      have hdim_span : Module.finrank F (Submodule.span F (Set.range u)) = n - 2 := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      rw [← hdim_span]
      exact Submodule.finrank_mono hspan_le
  -- Combine Set.ncard bound with final arithmetic inequality
  have : Finite V := Module.finite_of_finite F
  have h1 := Set.ncard_le_ncard hsub
  have h2 := OMA.P_mo_290865.card_rank2_le n k hn hk hkn hdimV α hα_12 hα_23 hα_13 hdimKer
  have h3 := OMA.P_mo_290865.final_arith_aux (Fintype.card F) n k Fintype.one_lt_card hk hkn
  exact le_trans h1 (le_trans h2 h3)
