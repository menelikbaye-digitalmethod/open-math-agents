import FormalConjectures.GreensOpenProblems.«100»

/-! Transfer marked permutation inequalities through the Higman presentation. -/

open Green100

namespace OMA.R_Green100_green_100_variants_higman_isSofic_R1

private abbrev Word := FreeGroup (ZMod 4)
private abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

private def relator (i : ZMod 4) : Word :=
  (FreeGroup.of (i + 1))⁻¹ * FreeGroup.of i * FreeGroup.of (i + 1) *
    (FreeGroup.of i ^ 2)⁻¹

private def toHigman : Word →* HigmanGroup := PresentedGroup.mk (Set.range relator)

private theorem dist_left {n} (a b c : Perm n) : hammingDistNorm (c*a) (c*b) = hammingDistNorm a b := by
  have h : hammingDist (fun i => c (a i)) (fun i => c (b i)) = hammingDist (⇑a) (⇑b) :=
    hammingDist_comp (fun _ i => c i) (fun _ => c.injective)
  unfold hammingDistNorm
  exact congrArg (fun d : ℕ => (d : ℝ) / n) h

private theorem dist_right {n} (a b c : Perm n) : hammingDistNorm (a*c) (b*c) = hammingDistNorm a b := by
  classical
  have h : hammingDist (fun i => a (c i)) (fun i => b (c i)) = hammingDist (⇑a) (⇑b) := by
    unfold hammingDist
    refine Finset.card_bij (fun i _ => c i) ?_ ?_ ?_
    · intro i hi
      simpa using hi
    · intro i _ j _ he
      exact c.injective he
    · intro j hj
      exact ⟨c.symm j, by simpa using hj, c.apply_symm_apply j⟩
  unfold hammingDistNorm
  exact congrArg (fun d : ℕ => (d : ℝ) / n) h

private theorem dist_triangle {n} (a b c : Perm n) :
    hammingDistNorm a c ≤ hammingDistNorm a b + hammingDistNorm b c := by
  unfold hammingDistNorm
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hammingDist_triangle (⇑a) (⇑b) (⇑c))
    (Nat.cast_nonneg _)

private theorem dist_one {n} : hammingDistNorm (1 : Perm n) 1 = 0 := by simp [hammingDistNorm]

private theorem dist_comm {n} (a b : Perm n) : hammingDistNorm a b = hammingDistNorm b a := by
  unfold hammingDistNorm
  rw [hammingDist_comm]

private theorem dist_conjugate {n} (a b : Perm n) : hammingDistNorm (a*b*a⁻¹) 1 = hammingDistNorm b 1 := by
  calc
    hammingDistNorm (a*b*a⁻¹) 1 = hammingDistNorm ((a*b*a⁻¹)*a) (1*a) := (dist_right _ _ a).symm
    _ = hammingDistNorm (a*b) (a*1) := by simp [mul_assoc]
    _ = hammingDistNorm b 1 := dist_left b 1 a

private theorem dist_inv {n} (a : Perm n) : hammingDistNorm a⁻¹ 1 = hammingDistNorm a 1 := by
  have h := dist_right a⁻¹ 1 a
  simpa only [inv_mul_cancel, one_mul, dist_comm (1 : Perm n) a] using h.symm

private theorem dist_subadditive {n} (a b : Perm n) : hammingDistNorm (a*b) 1 ≤ hammingDistNorm a 1 + hammingDistNorm b 1 := by
  have h : hammingDistNorm (a*b) a = hammingDistNorm b 1 := by simpa using dist_left b 1 a
  exact (dist_triangle (a*b) a 1).trans_eq (by rw [h, add_comm])

private theorem dist_difference {n} (a b : Perm n) : hammingDistNorm a b = hammingDistNorm (a*b⁻¹) 1 := by
  simpa only [mul_inv_cancel] using (dist_right a b b⁻¹).symm

private def relatorError {n} (φ : Word →* Perm n) (δ : ℝ) : Prop :=
  ∀ i, hammingDistNorm (φ (relator i)) 1 ≤ δ

private def areaBound (w : Word) (C : ℕ) : Prop :=
  ∀ (n : ℕ) (φ : Word →* Perm n) (δ : ℝ), 0 ≤ δ →
    relatorError φ δ → hammingDistNorm (φ w) 1 ≤ C*δ

private theorem bounded_kernel_word (w : Word) (h : toHigman w = 1) :
    ∃ C : ℕ, areaBound w C := by
  have hw : w ∈ Subgroup.normalClosure (Set.range relator) := PresentedGroup.mk_eq_one_iff.mp h
  clear h
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨_, ⟨i, rfl⟩, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨z, rfl⟩ := isConj_iff.mp hconj
    refine ⟨1, fun n φ δ _ he => ?_⟩
    simpa only [map_mul, map_inv, dist_conjugate, Nat.cast_one, one_mul] using he i
  | one =>
    exact ⟨0, fun n φ δ _ _ => by simp [dist_one]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨C, hC⟩ := hx
    obtain ⟨D, hD⟩ := hy
    refine ⟨C+D, fun n φ δ hδ he => ?_⟩
    rw [map_mul, Nat.cast_add, add_mul]
    exact (dist_subadditive _ _).trans (add_le_add (hC n φ δ hδ he) (hD n φ δ hδ he))
  | inv x _ hx =>
    obtain ⟨C, hC⟩ := hx
    exact ⟨C, fun n φ δ hδ he => by simpa only [map_inv, dist_inv] using hC n φ δ hδ he⟩

private def generatorConjugatePower (w : Word) : Prop :=
  ∃ (i : ZMod 4) (z : ℤ) (g : HigmanGroup),
    toHigman w = g * (toHigman (FreeGroup.of i))^z * g⁻¹

private def modelsFor (S : Word → Prop) : Prop :=
  ∀ (T : Finset Word) (δ : ℝ), 0 < δ →
    ∃ (n : ℕ), 0 < n ∧ ∃ φ : Word →* Perm n,
      relatorError φ δ ∧
        ∀ w ∈ T, S w → toHigman w ≠ 1 → (1/4 : ℝ) ≤ hammingDistNorm (φ w) 1


/-- The coordinatewise product action, with its underlying set numbered by `Fin`. -/
private def productPerm {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m * n)) :=
  finProdFinEquiv.permCongr (σ.prodCongr τ)

@[simp] private theorem productPerm_one (m n : ℕ) :
    productPerm (1 : Equiv.Perm (Fin m)) (1 : Equiv.Perm (Fin n)) = 1 := by
  apply Equiv.ext
  intro x
  change finProdFinEquiv (finProdFinEquiv.symm x) = x
  exact Equiv.apply_symm_apply _ _

private theorem productPerm_mul {m n : ℕ}
    (σ σ' : Equiv.Perm (Fin m)) (τ τ' : Equiv.Perm (Fin n)) :
    productPerm (σ * σ') (τ * τ') = productPerm σ τ * productPerm σ' τ' := by
  ext x
  simp [productPerm, Equiv.Perm.mul_apply]

private theorem productPerm_at {m n : ℕ} (σ : Equiv.Perm (Fin m))
    (τ : Equiv.Perm (Fin n)) (x : Fin m × Fin n) :
    productPerm σ τ (finProdFinEquiv x) = finProdFinEquiv (σ x.1, τ x.2) := by
  rw [productPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

private theorem productPerm_dist_bound {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (σ σ' : Equiv.Perm (Fin m)) (τ τ' : Equiv.Perm (Fin n)) :
    hammingDistNorm σ σ' ≤ hammingDistNorm (productPerm σ τ) (productPerm σ' τ') ∧
    hammingDistNorm τ τ' ≤ hammingDistNorm (productPerm σ τ) (productPerm σ' τ') ∧
    hammingDistNorm (productPerm σ τ) (productPerm σ' τ') ≤
      hammingDistNorm σ σ' + hammingDistNorm τ τ' := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun x => σ x ≠ σ' x
  let T : Finset (Fin n) := Finset.univ.filter fun y => τ y ≠ τ' y
  let L : Finset (Fin m × Fin n) := S.product Finset.univ
  let R : Finset (Fin m × Fin n) := Finset.univ.product T
  have hD : hammingDist (⇑(productPerm σ τ)) (⇑(productPerm σ' τ')) = (L ∪ R).card := by
    unfold hammingDist
    rw [← Finset.card_map finProdFinEquiv.toEmbedding]
    congr 1
    ext x
    obtain ⟨⟨i, j⟩, rfl⟩ := (@finProdFinEquiv m n).surjective x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_apply_apply, Finset.mem_union, L, R, Finset.product_eq_sprod,
      Finset.mem_product, and_true, S, T, productPerm_at]
    constructor
    · intro h
      by_cases hi : σ i = σ' i
      · right
        intro hj
        exact h (congrArg (@finProdFinEquiv m n) (Prod.ext hi hj))
      · exact Or.inl hi
    · rintro (hi | hj) h
      · exact hi (congrArg Prod.fst ((@finProdFinEquiv m n).injective h))
      · exact hj (congrArg Prod.snd ((@finProdFinEquiv m n).injective h))
  have hL : L.card = (hammingDist (⇑σ) (⇑σ')) * n := by
    simp [L, S, hammingDist]
  have hR : R.card = m * (hammingDist (⇑τ) (⇑τ')) := by
    simp [R, T, hammingDist]
  have hleft : L.card ≤ (L ∪ R).card :=
    Finset.card_le_card Finset.subset_union_left
  have hright : R.card ≤ (L ∪ R).card :=
    Finset.card_le_card Finset.subset_union_right
  have hsum : (L ∪ R).card ≤ L.card + R.card :=
    Finset.card_union_le _ _
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hmn : 0 ≤ (m : ℝ) * (n : ℝ) := by positivity
  have hl (d : ℝ) : d * n / ((m : ℝ) * n) = d / m := by
    field_simp [hmR, hnR]
  have hr (d : ℝ) : (m : ℝ) * d / ((m : ℝ) * n) = d / n := by
    field_simp [hmR, hnR]
  unfold hammingDistNorm
  rw [hD, Nat.cast_mul]
  rw [hL] at hleft
  rw [hR] at hright
  rw [hL, hR] at hsum
  refine ⟨?_, ?_, ?_⟩
  · rw [← hl (hammingDist (⇑σ) (⇑σ') : ℝ)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hleft) hmn
  · rw [← hr (hammingDist (⇑τ) (⇑τ') : ℝ)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hright) hmn
  · rw [← hl (hammingDist (⇑σ) (⇑σ') : ℝ), ← hr (hammingDist (⇑τ) (⇑τ') : ℝ),
      ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hsum) hmn

/-- Construct models for finite lists of conjugates of generator powers.
Each model is tested only against the four defining relators. -/
def H1 : Prop := modelsFor generatorConjugatePower

/-- Construct models separating the complementary words, again using
only the four defining relators for the relation test. -/
def H2 : Prop := modelsFor (fun w => ¬ generatorConjugatePower w)

theorem main : H1 → H2 → type_of% @Green100.green_100.variants.higman_isSofic := by
  classical
  intro hGen hOther F ε hε
  have hs : Function.Surjective toHigman := PresentedGroup.mk_surjective _
  choose rep₀ hrep₀ using hs
  let rep (g : HigmanGroup) : Word := if g = 1 then 1 else rep₀ g
  have hrep (g : HigmanGroup) : toHigman (rep g) = g := by
    by_cases hg : g = 1 <;> simp [rep, hg, hrep₀]
  have hrepOne : rep 1 = 1 := by simp [rep]
  have harea (w : Word) : ∃ C : ℕ, toHigman w = 1 → areaBound w C := by
    by_cases hw : toHigman w = 1
    · obtain ⟨C, hC⟩ := bounded_kernel_word w hw
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => (hw h).elim⟩
  choose C hC using harea
  let defects : Finset Word :=
    (F.product F).image (fun xy => rep xy.1 * rep xy.2 * (rep (xy.1 * xy.2))⁻¹)
  let tests : Finset Word :=
    (F.product F).image (fun xy => rep xy.1 * (rep xy.2)⁻¹)
  let cap : ℕ := defects.sup C
  let δ : ℝ := ε / (2 * ((cap : ℝ) + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hbudget : (cap : ℝ)*(δ+δ) < ε := by
    have hden : 0 < (cap : ℝ)+1 := by positivity
    calc
      (cap : ℝ)*(δ+δ) = (ε*(cap : ℝ))/((cap : ℝ)+1) := by
        unfold δ
        field_simp [hden.ne'] <;> ring
      _ < ε := (div_lt_iff₀ hden).2 (by nlinarith)
  obtain ⟨m, hm, φ, hφ, hφSep⟩ := hGen tests δ hδ
  obtain ⟨n, hn, ψ, hψ, hψSep⟩ := hOther tests δ hδ
  let Φ : Word →* Perm (m*n) :=
    { toFun := fun w => productPerm (φ w) (ψ w)
      map_one' := by simp
      map_mul' := by intro x y; simp only [map_mul, productPerm_mul] }
  have hΦ : relatorError Φ (δ+δ) := by
    intro i
    change hammingDistNorm (productPerm (φ (relator i)) (ψ (relator i))) 1 ≤ δ+δ
    rw [← productPerm_one m n]
    exact (productPerm_dist_bound hm hn _ _ _ _).2.2.trans (add_le_add (hφ i) (hψ i))
  have hΦSep (w : Word) (hw : w ∈ tests) (hne : toHigman w ≠ 1) :
      (1/4 : ℝ) ≤ hammingDistNorm (Φ w) 1 := by
    change (1/4 : ℝ) ≤ hammingDistNorm (productPerm (φ w) (ψ w)) 1
    rw [← productPerm_one m n]
    have hprod := productPerm_dist_bound hm hn (φ w) 1 (ψ w) 1
    by_cases hwType : generatorConjugatePower w
    · exact (hφSep w hw hwType hne).trans hprod.1
    · exact (hψSep w hw hwType hne).trans hprod.2.1
  refine ⟨m*n, fun g => Φ (rep g), ?_, ?_, ?_⟩
  · intro g hg h hh _
    change hammingDistNorm (Φ (rep g) * Φ (rep h)) (Φ (rep (g*h))) < ε
    rw [dist_difference, ← map_mul, ← map_inv, ← map_mul]
    let w := rep g * rep h * (rep (g*h))⁻¹
    have hw : w ∈ defects :=
      Finset.mem_image.mpr ⟨(g,h), Finset.mem_product.mpr ⟨hg,hh⟩, rfl⟩
    have hzero : toHigman w = 1 := by simp [w, hrep]
    have hle : C w ≤ cap := Finset.le_sup (f := C) hw
    calc
      hammingDistNorm (Φ w) 1 ≤ (C w : ℝ)*(δ+δ) := hC w hzero (m*n) Φ _ (by positivity) hΦ
      _ ≤ (cap : ℝ)*(δ+δ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)
      _ < ε := hbudget
  · intro _
    change hammingDistNorm (Φ (rep 1)) 1 < ε
    simpa only [hrepOne, map_one, dist_one] using hε
  · intro x hx y hy hxy
    change (1/4 : ℝ) ≤ hammingDistNorm (Φ (rep x)) (Φ (rep y))
    rw [dist_difference, ← map_inv, ← map_mul]
    let w := rep x * (rep y)⁻¹
    have hw : w ∈ tests :=
      Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩, rfl⟩
    apply hΦSep w hw
    intro h
    have hxyOne : x * y⁻¹ = 1 := by simpa only [w, map_mul, map_inv, hrep] using h
    apply hxy
    calc
      x = (x * y⁻¹) * y := by simp [mul_assoc]
      _ = y := by rw [hxyOne, one_mul]

end OMA.R_Green100_green_100_variants_higman_isSofic_R1
