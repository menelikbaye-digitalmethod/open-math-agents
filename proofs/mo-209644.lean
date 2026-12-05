import OMAStatements.S_mo_209644

namespace MO209644

open CategoryTheory MonoidalCategory OMA.S_mo_209644

private lemma tensorPowAdd_assoc {B : Type*} [Category B] [MonoidalCategory B] (c : B)
    (a b : ℕ) : ∀ d : ℕ,
    ((tensorPowAdd c a b).hom ▷ tensorPow c d) ≫ (tensorPowAdd c (a + b) d).hom =
      (α_ (tensorPow c a) (tensorPow c b) (tensorPow c d)).hom ≫
        (tensorPow c a ◁ (tensorPowAdd c b d).hom) ≫
        (tensorPowAdd c a (b + d)).hom ≫
        eqToHom (congrArg (tensorPow c) (add_assoc a b d).symm)
  | 0 => by
    change ((tensorPowAdd c a b).hom ▷ 𝟙_ B) ≫ (ρ_ (tensorPow c (a + b))).hom =
      (α_ (tensorPow c a) (tensorPow c b) (𝟙_ B)).hom ≫
        (tensorPow c a ◁ (ρ_ (tensorPow c b)).hom) ≫ (tensorPowAdd c a b).hom ≫ 𝟙 (tensorPow c (a + b))
    have hcoh : (ρ_ (tensorPow c a ⊗ tensorPow c b)).hom =
        (α_ (tensorPow c a) (tensorPow c b) (𝟙_ B)).hom ≫
          (tensorPow c a ◁ (ρ_ (tensorPow c b)).hom) := by
      monoidal_coherence
    rw [Category.comp_id, rightUnitor_naturality, hcoh, Category.assoc]
  | d + 1 => by
    have ih := tensorPowAdd_assoc c a b d
    have hnat1 : ((tensorPowAdd c a b).hom ▷ (tensorPow c d ⊗ c)) ≫
        (α_ (tensorPow c (a + b)) (tensorPow c d) c).inv =
        (α_ (tensorPow c a ⊗ tensorPow c b) (tensorPow c d) c).inv ≫
          (((tensorPowAdd c a b).hom ▷ tensorPow c d) ▷ c) := by
      simp
    have ihw : (((tensorPowAdd c a b).hom ▷ tensorPow c d) ▷ c) ≫
        ((tensorPowAdd c (a + b) d).hom ▷ c) =
        ((α_ (tensorPow c a) (tensorPow c b) (tensorPow c d)).hom ▷ c) ≫
          ((tensorPow c a ◁ (tensorPowAdd c b d).hom) ▷ c) ≫
          ((tensorPowAdd c a (b + d)).hom ▷ c) ≫
          ((eqToHom (congrArg (tensorPow c) (add_assoc a b d).symm)) ▷ c) := by
      rw [← comp_whiskerRight, ih]
      simp only [comp_whiskerRight]
    have hpent : (α_ (tensorPow c a ⊗ tensorPow c b) (tensorPow c d) c).inv ≫
        ((α_ (tensorPow c a) (tensorPow c b) (tensorPow c d)).hom ▷ c) =
        (α_ (tensorPow c a) (tensorPow c b) (tensorPow c d ⊗ c)).hom ≫
          (tensorPow c a ◁ (α_ (tensorPow c b) (tensorPow c d) c).inv) ≫
          (α_ (tensorPow c a) (tensorPow c b ⊗ tensorPow c d) c).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, Iso.eq_comp_inv,
        ← whiskerLeftIso_inv, Iso.eq_comp_inv, whiskerLeftIso_hom]
      have hp := MonoidalCategory.pentagon (tensorPow c a) (tensorPow c b) (tensorPow c d) c
      simpa only [Category.assoc] using hp
    have hnat2 : (α_ (tensorPow c a) (tensorPow c b ⊗ tensorPow c d) c).inv ≫
        ((tensorPow c a ◁ (tensorPowAdd c b d).hom) ▷ c) =
        (tensorPow c a ◁ ((tensorPowAdd c b d).hom ▷ c)) ≫
          (α_ (tensorPow c a) (tensorPow c (b + d)) c).inv := by
      simp
    have heq : ((eqToHom (congrArg (tensorPow c) (add_assoc a b d).symm)) ▷ c) =
        eqToHom (congrArg (tensorPow c) (add_assoc a b (d + 1)).symm) := by
      have : ∀ {X Y : ℕ} (h1 : X = Y) (h2 : X + 1 = Y + 1),
          ((eqToHom (congrArg (tensorPow c) h1)) ▷ c) = eqToHom (congrArg (tensorPow c) h2) := by
        rintro X Y rfl h2; simp; rfl
      exact this (add_assoc a b d).symm (add_assoc a b (d + 1)).symm
    have h_mid : ((tensorPowAdd c a b).hom ▷ (tensorPow c d ⊗ c)) ≫
        (α_ (tensorPow c (a + b)) (tensorPow c d) c).inv ≫ ((tensorPowAdd c (a + b) d).hom ▷ c) =
        (α_ (tensorPow c a) (tensorPow c b) (tensorPow c d ⊗ c)).hom ≫
          (tensorPow c a ◁ ((α_ (tensorPow c b) (tensorPow c d) c).inv ≫ ((tensorPowAdd c b d).hom ▷ c))) ≫
          ((α_ (tensorPow c a) (tensorPow c (b + d)) c).inv ≫ ((tensorPowAdd c a (b + d)).hom ▷ c)) ≫
          ((eqToHom (congrArg (tensorPow c) (add_assoc a b d).symm)) ▷ c) := by
      rw [← Category.assoc, hnat1, Category.assoc, ihw, ← Category.assoc,
        hpent, Category.assoc, Category.assoc, Category.assoc,
        ← Category.assoc _ ((tensorPow c a ◁ (tensorPowAdd c b d).hom) ▷ c),
        hnat2]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    exact h_mid.trans (congrArg (fun k : tensorPow c (a + (b + d)) ⊗ c ⟶ tensorPow c (a + b + (d + 1)) =>
      (α_ (tensorPow c a) (tensorPow c b) (tensorPow c d ⊗ c)).hom ≫
        (tensorPow c a ◁ ((α_ (tensorPow c b) (tensorPow c d) c).inv ≫ ((tensorPowAdd c b d).hom ▷ c))) ≫
        ((α_ (tensorPow c a) (tensorPow c (b + d)) c).inv ≫ ((tensorPowAdd c a (b + d)).hom ▷ c)) ≫ k) heq)

private lemma tensorPowAdd_inv_assoc {B : Type*} [Category B] [MonoidalCategory B] (c : B)
    (a b d : ℕ) :
    (tensorPowAdd c (a + b) d).inv ≫ ((tensorPowAdd c a b).inv ▷ tensorPow c d) =
      eqToHom (congrArg (tensorPow c) (add_assoc a b d)) ≫
        (tensorPowAdd c a (b + d)).inv ≫
        (tensorPow c a ◁ (tensorPowAdd c b d).inv) ≫
        (α_ (tensorPow c a) (tensorPow c b) (tensorPow c d)).inv := by
  have h := tensorPowAdd_assoc c a b d
  rw [Iso.inv_comp_eq, ← Category.comp_id ((tensorPowAdd c a b).inv ▷ tensorPow c d),
    ← whiskerRightIso_inv, Iso.inv_comp_eq, whiskerRightIso_hom,
    ← Category.assoc ((tensorPowAdd c a b).hom ▷ tensorPow c d), h]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Iso.hom_inv_id_assoc]
  rw [← Category.assoc (tensorPow c a ◁ (tensorPowAdd c b d).hom),
    ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]

private lemma iterMul_one {B : Type*} [Category B] [MonoidalCategory B] (c : B) [MonObj c] :
    iterMul c 1 = (λ_ c).hom :=
  MonObj.one_mul c

private lemma iterMul_add {B : Type*} [Category B] [MonoidalCategory B] (c : B) [MonObj c]
    (a : ℕ) : ∀ b : ℕ,
    (iterMul c a ⊗ₘ iterMul c b) ≫ MonObj.mul =
      (tensorPowAdd c a b).hom ≫ iterMul c (a + b)
  | 0 => by
    change (iterMul c a ⊗ₘ MonObj.one) ≫ MonObj.mul = (ρ_ (tensorPow c a)).hom ≫ iterMul c a
    rw [MonoidalCategory.tensorHom_def, Category.assoc, MonObj.mul_one, rightUnitor_naturality]
  | b + 1 => by
    have ih := iterMul_add c a b
    change (iterMul c a ⊗ₘ ((iterMul c b ▷ c) ≫ MonObj.mul)) ≫ MonObj.mul =
      ((α_ (tensorPow c a) (tensorPow c b) c).inv ≫ ((tensorPowAdd c a b).hom ▷ c)) ≫
        ((iterMul c (a + b) ▷ c) ≫ MonObj.mul)
    have h1 : (iterMul c a ⊗ₘ ((iterMul c b ▷ c) ≫ MonObj.mul)) ≫ MonObj.mul =
        (iterMul c a ⊗ₘ (iterMul c b ▷ c)) ≫ (c ◁ MonObj.mul) ≫ MonObj.mul := by
      have hi : (iterMul c a ⊗ₘ ((iterMul c b ▷ c) ≫ MonObj.mul)) =
          (iterMul c a ⊗ₘ (iterMul c b ▷ c)) ≫ (c ◁ MonObj.mul) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
      rw [hi, Category.assoc]
    have h2 : (c ◁ MonObj.mul) ≫ MonObj.mul =
        (α_ c c c).inv ≫ (MonObj.mul ▷ c) ≫ MonObj.mul := by
      rw [MonObj.mul_assoc c, Iso.inv_hom_id_assoc]
    have h3 : (iterMul c a ⊗ₘ (iterMul c b ▷ c)) ≫ (α_ c c c).inv =
        (α_ (tensorPow c a) (tensorPow c b) c).inv ≫ ((iterMul c a ⊗ₘ iterMul c b) ▷ c) := by
      rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, Category.assoc]
      have ha1 : (c ◁ (iterMul c b ▷ c)) ≫ (α_ c c c).inv =
          (α_ c (tensorPow c b) c).inv ≫ ((c ◁ iterMul c b) ▷ c) := by
        simp
      have ha2 : (iterMul c a ▷ (tensorPow c b ⊗ c)) ≫ (α_ c (tensorPow c b) c).inv =
          (α_ (tensorPow c a) (tensorPow c b) c).inv ≫ ((iterMul c a ▷ tensorPow c b) ▷ c) := by
        simp
      rw [ha1, ← Category.assoc, ha2, Category.assoc, ← comp_whiskerRight]
    rw [h1, h2, ← Category.assoc, h3, Category.assoc, ← Category.assoc ((iterMul c a ⊗ₘ iterMul c b) ▷ c),
      ← comp_whiskerRight, ih, comp_whiskerRight, Category.assoc, Category.assoc]

private lemma iterMulBlock_comp_iterMul {B : Type*} [Category B] [MonoidalCategory B] (c : B)
    [MonObj c] : ∀ {n : ℕ} (m : Fin n → ℕ),
    iterMulBlock c m ≫ iterMul c n = iterMul c (∑ i : Fin n, m i)
  | 0, m => by
    have h0 : ∑ i : Fin 0, m i = 0 := Finset.sum_empty
    have : ∀ {k : ℕ} (hk : k = 0), eqToHom (congrArg (tensorPow c) hk) ≫ MonObj.one = iterMul c k := by
      rintro k rfl; exact Category.id_comp MonObj.one
    exact this h0
  | n + 1, m => by
    have ih := iterMulBlock_comp_iterMul c (fun i : Fin n => m i.castSucc)
    have h1 : (iterMulBlock c (fun i => m i.castSucc) ⊗ₘ iterMul c (m (Fin.last n))) ≫
        (iterMul c n ▷ c) ≫ MonObj.mul =
        ((iterMulBlock c (fun i => m i.castSucc) ≫ iterMul c n) ⊗ₘ iterMul c (m (Fin.last n))) ≫
          MonObj.mul := by
      rw [← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    have h2 : eqToHom (congrArg (tensorPow c) (Fin.sum_univ_castSucc m)) ≫
        (tensorPowAdd c (∑ i : Fin n, m i.castSucc) (m (Fin.last n))).inv ≫
        ((iterMulBlock c (fun i => m i.castSucc) ⊗ₘ iterMul c (m (Fin.last n))) ≫
          (iterMul c n ▷ c) ≫ MonObj.mul) =
        iterMul c (∑ i : Fin (n + 1), m i) := by
      rw [h1, ih, iterMul_add, ← Category.assoc (tensorPowAdd _ _ _).inv,
        Iso.inv_hom_id, Category.id_comp]
      have : ∀ {a b : ℕ} (hab : a = b),
          eqToHom (congrArg (tensorPow c) hab) ≫ iterMul c b = iterMul c a := by
        rintro a b rfl; simp
      exact this (Fin.sum_univ_castSucc m)
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans h2

private lemma iterMulBlock_ones {B : Type*} [Category B] [MonoidalCategory B] (c : B) [MonObj c] :
    ∀ n : ℕ, iterMulBlock c (fun _ : Fin n => 1) = eqToHom (by simp)
  | 0 => rfl
  | n + 1 => by
    have ih := iterMulBlock_ones c n
    have hsum : (∑ _ : Fin n, (1 : ℕ)) = n := by simp
    have hsum_all : (∑ _ : Fin (n + 1), (1 : ℕ)) = n + 1 := by simp
    have h1 : ∀ {S : ℕ} (hS : S = n)
        (h0 : ∑ _ : Fin (n + 1), (1 : ℕ) = S + 1)
        (f : tensorPow c S ⟶ tensorPow c n) (hf : f = eqToHom (congrArg (tensorPow c) hS)),
        eqToHom (congrArg (tensorPow c) h0) ≫ (tensorPowAdd c S 1).inv ≫
          (f ⊗ₘ ((λ_ c).hom : tensorPow c 1 ⟶ c)) =
          eqToHom (congrArg (tensorPow c) hsum_all) := by
      rintro S rfl h0 f rfl
      have htri' : (α_ (tensorPow c S) (𝟙_ B) c).hom ≫
          (𝟙 (tensorPow c S) ⊗ₘ (λ_ c).hom) =
          (ρ_ (tensorPow c S)).hom ▷ c := by
        rw [id_tensorHom]
        exact MonoidalCategory.triangle (tensorPow c S) c
      have hmid : (tensorPowAdd c S 1).inv ≫
          (𝟙 (tensorPow c S) ⊗ₘ ((λ_ c).hom : tensorPow c 1 ⟶ c)) =
          𝟙 (tensorPow c (S + 1)) := by
        change ((ρ_ (tensorPow c S)).inv ▷ c ≫ (α_ (tensorPow c S) (𝟙_ B) c).hom) ≫
          (𝟙 (tensorPow c S) ⊗ₘ (λ_ c).hom) = 𝟙 (tensorPow c S ⊗ c)
        rw [Category.assoc, htri', ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
      simp only [eqToHom_refl]
      exact (congrArg (eqToHom (congrArg (tensorPow c) h0) ≫ ·) hmid).trans
        (Category.comp_id (eqToHom (congrArg (tensorPow c) h0)))
    change eqToHom _ ≫ (tensorPowAdd c (∑ _ : Fin n, 1) 1).inv ≫
      (iterMulBlock c (fun _ : Fin n => 1) ⊗ₘ iterMul c 1) = _
    rw [iterMul_one]
    exact h1 hsum (Fin.sum_univ_castSucc _) _ ih

private lemma eqToHom_zero_tensorPow {B : Type*} [Category B] [MonoidalCategory B] (c : B)
    (S₁ S₂ : ℕ) (h2 : S₂ = 0) {n₁ : ℕ} (f : tensorPow c S₁ ⟶ tensorPow c n₁) :
    eqToHom (congrArg (tensorPow c) (by subst h2; rfl : S₁ = S₁ + S₂)) ≫
      (tensorPowAdd c S₁ S₂).inv ≫
      (f ⊗ₘ eqToHom (congrArg (tensorPow c) h2)) ≫
      (ρ_ (tensorPow c n₁)).hom = f := by
  subst h2
  have he1 : eqToHom (congrArg (tensorPow c) (Eq.refl S₁)) = 𝟙 (tensorPow c S₁) := eqToHom_refl _ _
  have he2 : eqToHom (congrArg (tensorPow c) (Eq.refl 0)) = 𝟙 (𝟙_ B) := eqToHom_refl _ _
  rw [he1, he2, Category.id_comp]
  change (ρ_ (tensorPow c S₁)).inv ≫ (f ⊗ₘ 𝟙 (𝟙_ B)) ≫ (ρ_ (tensorPow c n₁)).hom = f
  rw [MonoidalCategory.tensorHom_def, whiskerLeft_id, Category.comp_id, rightUnitor_naturality,
    Iso.inv_hom_id_assoc]

private lemma iterMulBlock_append {B : Type*} [Category B] [MonoidalCategory B] (c : B)
    [MonObj c] (n₁ : ℕ) : ∀ (n₂ : ℕ) (m : Fin (n₁ + n₂) → ℕ),
    iterMulBlock c m =
      eqToHom (congrArg (tensorPow c) (Fin.sum_univ_add m)) ≫
        (tensorPowAdd c (∑ i : Fin n₁, m (Fin.castAdd n₂ i))
          (∑ i : Fin n₂, m (Fin.natAdd n₁ i))).inv ≫
        (iterMulBlock c (fun i => m (Fin.castAdd n₂ i)) ⊗ₘ
          iterMulBlock c (fun i => m (Fin.natAdd n₁ i))) ≫
        (tensorPowAdd c n₁ n₂).hom
  | 0, m => by
    have hs2 : ∑ i : Fin 0, m (Fin.natAdd n₁ i) = 0 := Finset.sum_empty
    have hsum : ∑ i : Fin (n₁ + 0), m i = ∑ i : Fin n₁, m (Fin.castAdd 0 i) :=
      (Fin.sum_univ_add m).trans (by rw [hs2, add_zero])
    have hm1 : (fun i : Fin n₁ => m (Fin.castAdd 0 i)) = m := by
      funext i; rfl
    have heq_f : eqToHom (congrArg (tensorPow c) hsum) ≫
        iterMulBlock c (fun i => m (Fin.castAdd 0 i)) = iterMulBlock c m := by
      clear hs2
      have : ∀ (m' : Fin n₁ → ℕ) (hm' : m' = m)
          (h' : ∑ i : Fin (n₁ + 0), m i = ∑ i : Fin n₁, m' i),
          eqToHom (congrArg (tensorPow c) h') ≫ iterMulBlock c m' = iterMulBlock c m := by
        rintro m' rfl h'
        simp
      exact this _ hm1 hsum
    have h0 := eqToHom_zero_tensorPow c (∑ i : Fin n₁, m (Fin.castAdd 0 i))
      (∑ i : Fin 0, m (Fin.natAdd n₁ i)) hs2 (iterMulBlock c (fun i => m (Fin.castAdd 0 i)))
    have h0' : eqToHom (congrArg (tensorPow c) (by rw [hs2, add_zero])) ≫
        (tensorPowAdd c (∑ i : Fin n₁, m (Fin.castAdd 0 i))
          (∑ i : Fin 0, m (Fin.natAdd n₁ i))).inv ≫
        (iterMulBlock c (fun i => m (Fin.castAdd 0 i)) ⊗ₘ
          iterMulBlock c (fun i => m (Fin.natAdd n₁ i))) ≫
        (tensorPowAdd c n₁ 0).hom =
        iterMulBlock c (fun i => m (Fin.castAdd 0 i)) := by
      simpa only [tensorPowAdd, iterMulBlock] using h0
    calc iterMulBlock c m
        = eqToHom (congrArg (tensorPow c) hsum) ≫
            iterMulBlock c (fun i => m (Fin.castAdd 0 i)) := heq_f.symm
      _ = eqToHom (congrArg (tensorPow c) hsum) ≫
            (eqToHom (congrArg (tensorPow c) (by rw [hs2, add_zero])) ≫
              (tensorPowAdd c (∑ i : Fin n₁, m (Fin.castAdd 0 i))
                (∑ i : Fin 0, m (Fin.natAdd n₁ i))).inv ≫
              (iterMulBlock c (fun i => m (Fin.castAdd 0 i)) ⊗ₘ
                iterMulBlock c (fun i => m (Fin.natAdd n₁ i))) ≫
              (tensorPowAdd c n₁ 0).hom) := by
            congr 1
            exact h0'.symm
      _ = eqToHom (congrArg (tensorPow c) (Fin.sum_univ_add m)) ≫
            (tensorPowAdd c (∑ i : Fin n₁, m (Fin.castAdd 0 i))
              (∑ i : Fin 0, m (Fin.natAdd n₁ i))).inv ≫
            (iterMulBlock c (fun i => m (Fin.castAdd 0 i)) ⊗ₘ
              iterMulBlock c (fun i => m (Fin.natAdd n₁ i))) ≫
            (tensorPowAdd c n₁ 0).hom := by
            simp
  | n₂ + 1, m => by
    let mInit : Fin (n₁ + n₂) → ℕ := fun i => m i.castSucc
    let m₁ : Fin n₁ → ℕ := fun i => m (Fin.castAdd (n₂ + 1) i)
    let m₂ : Fin (n₂ + 1) → ℕ := fun i => m (Fin.natAdd n₁ i)
    let m₂Init : Fin n₂ → ℕ := fun i => m₂ i.castSucc
    have hm1_eq : (fun i : Fin n₁ => mInit (Fin.castAdd n₂ i)) = m₁ := by
      funext i; rfl
    have hm2_eq : (fun i : Fin n₂ => mInit (Fin.natAdd n₁ i)) = m₂Init := by
      funext i
      simp only [mInit, m₂Init, m₂]
      congr 1
    have hlast : m (Fin.last (n₁ + n₂)) = m₂ (Fin.last n₂) := by
      simp only [m₂]
      congr 1
    let S₁ := ∑ i : Fin n₁, m₁ i
    let S₂ := ∑ i : Fin n₂, m₂Init i
    let sLast := m₂ (Fin.last n₂)
    have hsum1 : ∑ i : Fin (n₁ + n₂), mInit i = S₁ + S₂ := by
      rw [Fin.sum_univ_add mInit, hm1_eq, hm2_eq]
    have ih := iterMulBlock_append c n₁ n₂ mInit
    have ih' : iterMulBlock c mInit =
        eqToHom (congrArg (tensorPow c) hsum1) ≫
          (tensorPowAdd c S₁ S₂).inv ≫
          (iterMulBlock c m₁ ⊗ₘ iterMulBlock c m₂Init) ≫
          (tensorPowAdd c n₁ n₂).hom := by
      have : ∀ (fA : Fin n₁ → ℕ) (hfA : fA = m₁) (fB : Fin n₂ → ℕ) (hfB : fB = m₂Init)
          (hs : ∑ i : Fin (n₁ + n₂), mInit i = (∑ i, fA i) + (∑ i, fB i)),
          eqToHom (congrArg (tensorPow c) hs) ≫
            (tensorPowAdd c (∑ i, fA i) (∑ i, fB i)).inv ≫
            (iterMulBlock c fA ⊗ₘ iterMulBlock c fB) ≫ (tensorPowAdd c n₁ n₂).hom =
          eqToHom (congrArg (tensorPow c) hsum1) ≫
            (tensorPowAdd c S₁ S₂).inv ≫
            (iterMulBlock c m₁ ⊗ₘ iterMulBlock c m₂Init) ≫ (tensorPowAdd c n₁ n₂).hom := by
        rintro fA rfl fB rfl hs; rfl
      exact ih.trans (this _ hm1_eq _ hm2_eq (Fin.sum_univ_add mInit))
    have h_lhs_eq : iterMulBlock c m =
        eqToHom (congrArg (tensorPow c) (Fin.sum_univ_castSucc m)) ≫
          (tensorPowAdd c (∑ i : Fin (n₁ + n₂), mInit i) sLast).inv ≫
          ((eqToHom (congrArg (tensorPow c) hsum1) ≫
            (tensorPowAdd c S₁ S₂).inv ≫
            (iterMulBlock c m₁ ⊗ₘ iterMulBlock c m₂Init) ≫
            (tensorPowAdd c n₁ n₂).hom) ⊗ₘ iterMul c sLast) := by
      have h_sub : ∀ (a : ℕ) (ha : a = sLast)
          (fInit : tensorPow c (∑ i : Fin (n₁ + n₂), mInit i) ⟶ tensorPow c (n₁ + n₂))
          (hf : fInit = eqToHom (congrArg (tensorPow c) hsum1) ≫
            (tensorPowAdd c S₁ S₂).inv ≫ (iterMulBlock c m₁ ⊗ₘ iterMulBlock c m₂Init) ≫
            (tensorPowAdd c n₁ n₂).hom)
          (hs : ∑ i : Fin (n₁ + (n₂ + 1)), m i = (∑ i : Fin (n₁ + n₂), mInit i) + a),
          (eqToHom (congrArg (tensorPow c) hs) ≫
            (tensorPowAdd c (∑ i : Fin (n₁ + n₂), mInit i) a).inv ≫
            (fInit ⊗ₘ iterMul c a) : tensorPow c (∑ i, m i) ⟶ tensorPow c (n₁ + (n₂ + 1))) =
          eqToHom (congrArg (tensorPow c) (Fin.sum_univ_castSucc m)) ≫
            (tensorPowAdd c (∑ i : Fin (n₁ + n₂), mInit i) sLast).inv ≫
            ((eqToHom (congrArg (tensorPow c) hsum1) ≫
              (tensorPowAdd c S₁ S₂).inv ≫
              (iterMulBlock c m₁ ⊗ₘ iterMulBlock c m₂Init) ≫
              (tensorPowAdd c n₁ n₂).hom) ⊗ₘ iterMul c sLast) := by
        rintro a rfl fInit rfl hs; rfl
      exact h_sub _ hlast _ ih' (Fin.sum_univ_castSucc m)
    rw [h_lhs_eq]
    have hsum2 : ∑ i : Fin (n₂ + 1), m₂ i = S₂ + sLast := Fin.sum_univ_castSucc m₂
    have hsplit_eq : (eqToHom (congrArg (tensorPow c) hsum1) ≫
          (tensorPowAdd c S₁ S₂).inv ≫
          (iterMulBlock c m₁ ⊗ₘ iterMulBlock c m₂Init) ≫
          (tensorPowAdd c n₁ n₂).hom) ⊗ₘ iterMul c sLast =
        ((eqToHom (congrArg (tensorPow c) hsum1) ▷ tensorPow c sLast) ≫
          ((tensorPowAdd c S₁ S₂).inv ▷ tensorPow c sLast) ≫
          ((iterMulBlock c m₁ ⊗ₘ iterMulBlock c m₂Init) ⊗ₘ iterMul c sLast) ≫
          ((tensorPowAdd c n₁ n₂).hom ▷ c)) := by
      simp_rw [← tensorHom_id]
      simp only [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
    have h_assoc_mid : ((iterMulBlock c m₁ ⊗ₘ iterMulBlock c m₂Init) ⊗ₘ iterMul c sLast) ≫
        ((tensorPowAdd c n₁ n₂).hom ▷ c) =
        (α_ (tensorPow c S₁) (tensorPow c S₂) (tensorPow c sLast)).hom ≫
          (iterMulBlock c m₁ ⊗ₘ (iterMulBlock c m₂Init ⊗ₘ iterMul c sLast)) ≫
          (tensorPowAdd c n₁ (n₂ + 1)).hom := by
      have ha : ((iterMulBlock c m₁ ⊗ₘ iterMulBlock c m₂Init) ⊗ₘ iterMul c sLast) =
          (α_ (tensorPow c S₁) (tensorPow c S₂) (tensorPow c sLast)).hom ≫
            (iterMulBlock c m₁ ⊗ₘ (iterMulBlock c m₂Init ⊗ₘ iterMul c sLast)) ≫
            (α_ (tensorPow c n₁) (tensorPow c n₂) c).inv := by
        rw [← Category.assoc, ← MonoidalCategory.associator_naturality, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      have ht : (α_ (tensorPow c n₁) (tensorPow c n₂) c).inv ≫ ((tensorPowAdd c n₁ n₂).hom ▷ c) =
          (tensorPowAdd c n₁ (n₂ + 1)).hom := rfl
      rw [ha, Category.assoc, Category.assoc, ht]; rfl
    have hsplit_assoc : (eqToHom (congrArg (tensorPow c) hsum1) ≫
          (tensorPowAdd c S₁ S₂).inv ≫
          (iterMulBlock c m₁ ⊗ₘ iterMulBlock c m₂Init) ≫
          (tensorPowAdd c n₁ n₂).hom) ⊗ₘ iterMul c sLast =
        (eqToHom (congrArg (tensorPow c) hsum1) ▷ tensorPow c sLast) ≫
          ((tensorPowAdd c S₁ S₂).inv ▷ tensorPow c sLast) ≫
          (α_ (tensorPow c S₁) (tensorPow c S₂) (tensorPow c sLast)).hom ≫
          (iterMulBlock c m₁ ⊗ₘ (iterMulBlock c m₂Init ⊗ₘ iterMul c sLast)) ≫
          (tensorPowAdd c n₁ (n₂ + 1)).hom := by
      rw [hsplit_eq, h_assoc_mid]; rfl
    have h_dom_assoc := tensorPowAdd_inv_assoc c S₁ S₂ sLast
    have h_eq1 : ∀ {Z} (h : tensorPow c (S₁ + S₂) ⊗ tensorPow c sLast ⟶ Z),
        eqToHom (congrArg (tensorPow c) (Fin.sum_univ_castSucc m)) ≫
          (tensorPowAdd c (∑ i : Fin (n₁ + n₂), mInit i) sLast).inv ≫
          (eqToHom (congrArg (tensorPow c) hsum1) ▷ tensorPow c sLast) ≫ h =
        eqToHom (congrArg (tensorPow c) (by
          rw [Fin.sum_univ_castSucc m]
          change ∑ i : Fin (n₁ + n₂), mInit i + sLast = S₁ + S₂ + sLast
          rw [hsum1])) ≫
          (tensorPowAdd c (S₁ + S₂) sLast).inv ≫ h := by
      intro Z h
      clear hsplit_eq h_assoc_mid hsplit_assoc h_dom_assoc
      have : ∀ {W X Y : ℕ} (hWX : W = X + sLast) (hXY : X = Y)
          {Z'} (k : tensorPow c Y ⊗ tensorPow c sLast ⟶ Z'),
          eqToHom (congrArg (tensorPow c) hWX) ≫
            (tensorPowAdd c X sLast).inv ≫ (eqToHom (congrArg (tensorPow c) hXY) ▷ tensorPow c sLast) ≫ k =
          eqToHom (congrArg (tensorPow c) (hWX.trans (congrArg (· + sLast) hXY))) ≫
            (tensorPowAdd c Y sLast).inv ≫ k := by
        rintro W X Y rfl rfl Z' k; simp
      exact this (by rw [Fin.sum_univ_castSucc m]; rfl) hsum1 h
    have h_eq2 : (tensorPow c S₁ ◁ (tensorPowAdd c S₂ sLast).inv) ≫
        (iterMulBlock c m₁ ⊗ₘ (iterMulBlock c m₂Init ⊗ₘ iterMul c sLast)) =
        (iterMulBlock c m₁ ⊗ₘ
          ((tensorPowAdd c S₂ sLast).inv ≫ (iterMulBlock c m₂Init ⊗ₘ iterMul c sLast))) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    have h_eq3 : eqToHom (congrArg (tensorPow c) hsum2) ≫
        (tensorPowAdd c S₂ sLast).inv ≫ (iterMulBlock c m₂Init ⊗ₘ iterMul c sLast) =
        iterMulBlock c m₂ := by
      simp [iterMulBlock, m₂Init, S₂, sLast]; rfl
    have h_eq5 : (tensorPowAdd c S₁ (∑ i : Fin (n₂ + 1), m₂ i)).inv ≫
        (tensorPow c S₁ ◁ eqToHom (congrArg (tensorPow c) hsum2)) =
        eqToHom (congrArg (tensorPow c) (by rw [hsum2])) ≫
          (tensorPowAdd c S₁ (S₂ + sLast)).inv := by
      clear hsplit_eq h_assoc_mid hsplit_assoc h_dom_assoc h_eq1 h_eq2 h_eq3
      have : ∀ {A B : ℕ} (hAB : A = B),
          (tensorPowAdd c S₁ A).inv ≫ (tensorPow c S₁ ◁ eqToHom (congrArg (tensorPow c) hAB)) =
            eqToHom (congrArg (tensorPow c) (by rw [hAB])) ≫ (tensorPowAdd c S₁ B).inv := by
        rintro A B rfl; simp
      exact this hsum2
    have hsum_all_1 : ∑ i, m i = S₁ + S₂ + sLast :=
      (Fin.sum_univ_castSucc m).trans (by
        change ∑ i : Fin (n₁ + n₂), mInit i + sLast = S₁ + S₂ + sLast
        rw [hsum1])
    have hsum_all_2 : ∑ i, m i = S₁ + (S₂ + sLast) :=
      hsum_all_1.trans (add_assoc S₁ S₂ sLast)
    calc (eqToHom (congrArg (tensorPow c) (Fin.sum_univ_castSucc m)) ≫
          (tensorPowAdd c (∑ i : Fin (n₁ + n₂), mInit i) sLast).inv ≫
          ((eqToHom (congrArg (tensorPow c) hsum1) ≫
            (tensorPowAdd c S₁ S₂).inv ≫
            (iterMulBlock c m₁ ⊗ₘ iterMulBlock c m₂Init) ≫
            (tensorPowAdd c n₁ n₂).hom) ⊗ₘ iterMul c sLast) :
            tensorPow c (∑ i, m i) ⟶ tensorPow c (n₁ + (n₂ + 1)))
        = eqToHom (congrArg (tensorPow c) hsum_all_1) ≫
            ((tensorPowAdd c (S₁ + S₂) sLast).inv ≫ ((tensorPowAdd c S₁ S₂).inv ▷ tensorPow c sLast)) ≫
            (α_ (tensorPow c S₁) (tensorPow c S₂) (tensorPow c sLast)).hom ≫
            (iterMulBlock c m₁ ⊗ₘ (iterMulBlock c m₂Init ⊗ₘ iterMul c sLast)) ≫
            (tensorPowAdd c n₁ (n₂ + 1)).hom := by
          rw [hsplit_assoc, h_eq1]
          rw [← Category.assoc ((tensorPowAdd c (S₁ + S₂) sLast).inv)]
      _ = eqToHom (congrArg (tensorPow c) hsum_all_2) ≫
            (tensorPowAdd c S₁ (S₂ + sLast)).inv ≫
            (tensorPow c S₁ ◁ (tensorPowAdd c S₂ sLast).inv) ≫
            (iterMulBlock c m₁ ⊗ₘ (iterMulBlock c m₂Init ⊗ₘ iterMul c sLast)) ≫
            (tensorPowAdd c n₁ (n₂ + 1)).hom := by
          rw [h_dom_assoc]
          simp only [Category.assoc, eqToHom_trans_assoc, Iso.inv_hom_id_assoc]
      _ = eqToHom (congrArg (tensorPow c) (Fin.sum_univ_add m)) ≫
            (tensorPowAdd c S₁ (∑ i : Fin (n₂ + 1), m₂ i)).inv ≫
            (iterMulBlock c m₁ ⊗ₘ iterMulBlock c m₂) ≫
            (tensorPowAdd c n₁ (n₂ + 1)).hom := by
          have hb : (iterMulBlock c m₁ ⊗ₘ
              (eqToHom (congrArg (tensorPow c) hsum2) ≫
                (tensorPowAdd c S₂ sLast).inv ≫
                (iterMulBlock c m₂Init ⊗ₘ iterMul c sLast))) =
              (tensorPow c S₁ ◁ eqToHom (congrArg (tensorPow c) hsum2)) ≫
                (iterMulBlock c m₁ ⊗ₘ ((tensorPowAdd c S₂ sLast).inv ≫
                  (iterMulBlock c m₂Init ⊗ₘ iterMul c sLast))) := by
            rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
          have h_p1 : eqToHom (congrArg (tensorPow c) hsum_all_2) ≫
              (tensorPowAdd c S₁ (S₂ + sLast)).inv ≫
              (tensorPow c S₁ ◁ (tensorPowAdd c S₂ sLast).inv) ≫
              (iterMulBlock c m₁ ⊗ₘ (iterMulBlock c m₂Init ⊗ₘ iterMul c sLast)) =
              eqToHom (congrArg (tensorPow c) (Fin.sum_univ_add m)) ≫
                (tensorPowAdd c S₁ (∑ i : Fin (n₂ + 1), m₂ i)).inv ≫
                (iterMulBlock c m₁ ⊗ₘ
                  (eqToHom (congrArg (tensorPow c) hsum2) ≫
                    (tensorPowAdd c S₂ sLast).inv ≫
                    (iterMulBlock c m₂Init ⊗ₘ iterMul c sLast))) := by
            rw [hb, ← Category.assoc, ← Category.assoc (tensorPowAdd c S₁ _).inv, h_eq5]
            simp only [Category.assoc, eqToHom_trans_assoc, h_eq2]
          have h_p2 : eqToHom (congrArg (tensorPow c) (Fin.sum_univ_add m)) ≫
              (tensorPowAdd c S₁ (∑ i : Fin (n₂ + 1), m₂ i)).inv ≫
              (iterMulBlock c m₁ ⊗ₘ
                (eqToHom (congrArg (tensorPow c) hsum2) ≫
                  (tensorPowAdd c S₂ sLast).inv ≫
                  (iterMulBlock c m₂Init ⊗ₘ iterMul c sLast))) =
              eqToHom (congrArg (tensorPow c) (Fin.sum_univ_add m)) ≫
                (tensorPowAdd c S₁ (∑ i : Fin (n₂ + 1), m₂ i)).inv ≫
                (iterMulBlock c m₁ ⊗ₘ iterMulBlock c m₂) :=
            congrArg (fun (f : tensorPow c (∑ i, m₂ i) ⟶ tensorPow c (n₂ + 1)) =>
              eqToHom (congrArg (tensorPow c) (Fin.sum_univ_add m)) ≫
                (tensorPowAdd c S₁ (∑ i : Fin (n₂ + 1), m₂ i)).inv ≫
                (iterMulBlock c m₁ ⊗ₘ f)) h_eq3
          have h_post := congrArg (· ≫ (tensorPowAdd c n₁ (n₂ + 1)).hom) (h_p1.trans h_p2)
          rw [Category.assoc, Category.assoc] at h_post
          have h_assoc_l : (eqToHom (congrArg (tensorPow c) hsum_all_2) ≫
              (tensorPowAdd c S₁ (S₂ + sLast)).inv ≫
              (tensorPow c S₁ ◁ (tensorPowAdd c S₂ sLast).inv) ≫
              (iterMulBlock c m₁ ⊗ₘ (iterMulBlock c m₂Init ⊗ₘ iterMul c sLast))) ≫
              (tensorPowAdd c n₁ (n₂ + 1)).hom =
              eqToHom (congrArg (tensorPow c) hsum_all_2) ≫
                (tensorPowAdd c S₁ (S₂ + sLast)).inv ≫
                (tensorPow c S₁ ◁ (tensorPowAdd c S₂ sLast).inv) ≫
                (iterMulBlock c m₁ ⊗ₘ (iterMulBlock c m₂Init ⊗ₘ iterMul c sLast)) ≫
                (tensorPowAdd c n₁ (n₂ + 1)).hom :=
            (Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
                (congrArg (_ ≫ _ ≫ ·) (Category.assoc _ _ _)))
          exact h_assoc_l.symm.trans h_post

private lemma F_map_id {B : Type*} [Category B] [MonoidalCategory B] (c : B) [MonObj c]
    (n : ℕ) : F_map c (OrderHom.id : Fin n →o Fin n) = 𝟙 (tensorPow c n) := by
  have hfib : fiberSize (OrderHom.id : Fin n →o Fin n) = fun _ => 1 := by
    funext i
    simp [fiberSize, Finset.filter_eq']
  have : ∀ (m : Fin n → ℕ) (hm : m = fun _ => 1) (hsum : n = ∑ i : Fin n, m i),
      eqToHom (congrArg (tensorPow c) hsum) ≫ iterMulBlock c m = 𝟙 (tensorPow c n) := by
    rintro m rfl hsum
    rw [iterMulBlock_ones]
    simp
  change eqToHom _ ≫ iterMulBlock c (fiberSize (OrderHom.id : Fin n →o Fin n)) = 𝟙 (tensorPow c n)
  exact this _ hfib (by simp [hfib])

private lemma monotone_filter_lt_eq {a b : ℕ} (h : Fin a →o Fin (b + 1)) :
    let s := (Finset.univ.filter (fun i : Fin a => h i < Fin.last b)).card
    ∀ i : Fin a, h i < Fin.last b ↔ i.val < s := by
  intro s i
  let S := Finset.univ.filter (fun j : Fin a => h j < Fin.last b)
  change h i < Fin.last b ↔ i.val < S.card
  constructor
  · intro hi
    have hsub : Finset.univ.filter (fun j : Fin a => j.val ≤ i.val) ⊆ S := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, lt_of_le_of_lt (h.monotone hj.2) hi⟩
    have hcard := Finset.card_le_card hsub
    have hfilt : (Finset.univ.filter (fun j : Fin a => j.val ≤ i.val)).card = i.val + 1 := by
      have : (Finset.univ.filter (fun j : Fin a => j.val ≤ i.val)) =
          (Finset.range (i.val + 1)).attach.map
            ⟨fun x => ⟨x.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp x.2) i.isLt⟩, by
              intro x y hxy; ext; exact Fin.mk.inj hxy⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hj; exact ⟨j.val, Nat.lt_succ_of_le hj, rfl⟩
        · rintro ⟨x, hx, hxj⟩
          have : x = j.val := congrArg Fin.val hxj
          omega
      rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
    omega
  · intro his
    by_contra hni
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin a => j.val < i.val) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hij
      have hle : i ≤ j := Fin.le_def.mpr (not_lt.mp hij)
      exact hni (lt_of_le_of_lt (h.monotone hle) hj.2)
    have hcard := Finset.card_le_card hsub
    have hfilt : (Finset.univ.filter (fun j : Fin a => j.val < i.val)).card ≤ i.val := by
      have : (Finset.univ.filter (fun j : Fin a => j.val < i.val)) ⊆
          (Finset.range i.val).attach.map
            ⟨fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) i.isLt⟩, by
              intro x y hxy; ext; exact Fin.mk.inj hxy⟩ := by
        intro j hj
        rw [Finset.mem_filter] at hj
        simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        exact ⟨j.val, hj.2, Fin.ext rfl⟩
      calc (Finset.univ.filter (fun j : Fin a => j.val < i.val)).card
          ≤ ((Finset.range i.val).attach.map _).card := Finset.card_le_card this
        _ = i.val := by rw [Finset.card_map, Finset.card_attach, Finset.card_range]
    omega

private lemma F_map_cast {B : Type*} [Category B] [MonoidalCategory B] (c : B) [MonObj c]
    {m m' n n' : ℕ} (hm : m' = m) (hn : n' = n) (f : Fin m →o Fin n) :
    F_map c ((Fin.castOrderIso hn.symm).toOrderEmbedding.toOrderHom.comp
      (f.comp (Fin.castOrderIso hm).toOrderEmbedding.toOrderHom)) =
      eqToHom (congrArg (tensorPow c) hm) ≫ F_map c f ≫ eqToHom (congrArg (tensorPow c) hn.symm) := by
  subst hm; subst hn
  simp [F_map]
  rfl

private lemma F_map_cast_dom {B : Type*} [Category B] [MonoidalCategory B] (c : B) [MonObj c]
    {m m' n : ℕ} (hm : m' = m) (f : Fin m →o Fin n) :
    F_map c (f.comp (Fin.castOrderIso hm).toOrderEmbedding.toOrderHom) =
      eqToHom (congrArg (tensorPow c) hm) ≫ F_map c f := by
  subst hm
  simp [F_map]
  rfl

private lemma F_map_comp_aux {B : Type*} [Category B] [MonoidalCategory B] (c : B) [MonObj c] :
    ∀ (k : ℕ) {m n : ℕ} (f : Fin m →o Fin n) (g : Fin n →o Fin k),
      F_map c (g.comp f) = F_map c f ≫ F_map c g
  | 0, m, n, f, g => by
    have hn0 : n = 0 := by
      by_contra hn
      exact Fin.elim0 (g ⟨0, Nat.pos_of_ne_zero hn⟩)
    have hm0 : m = 0 := by
      by_contra hm
      subst hn0
      exact Fin.elim0 (f ⟨0, Nat.pos_of_ne_zero hm⟩)
    subst hn0; subst hm0
    simp [F_map, iterMulBlock]
  | k + 1, m, n, f, g => by
    let S := Finset.univ.filter (fun i : Fin n => g i < Fin.last k)
    let n₁ := S.card
    let n₂ := fiberSize g (Fin.last k)
    have hn_eq : n₁ + n₂ = n := by
      have hdisj : Disjoint S (Finset.univ.filter (fun i : Fin n => g i = Fin.last k)) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        rw [Finset.mem_filter] at hi1 hi2
        omega
      have hunion : S ∪ Finset.univ.filter (fun i : Fin n => g i = Fin.last k) = Finset.univ := by
        ext i
        simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact lt_or_eq_of_le (Fin.le_last (g i))
      calc n₁ + n₂ = (S ∪ Finset.univ.filter (fun i : Fin n => g i = Fin.last k)).card :=
            (Finset.card_union_of_disjoint hdisj).symm
        _ = n := by rw [hunion, Finset.card_univ, Fintype.card_fin]
    let T := Finset.univ.filter (fun j : Fin m => (g.comp f) j < Fin.last k)
    let m₁ := T.card
    let m₂ := fiberSize (g.comp f) (Fin.last k)
    have hm_eq : m₁ + m₂ = m := by
      have hdisj : Disjoint T (Finset.univ.filter (fun j : Fin m => (g.comp f) j = Fin.last k)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [Finset.mem_filter] at hj1 hj2
        omega
      have hunion : T ∪ Finset.univ.filter (fun j : Fin m => (g.comp f) j = Fin.last k) = Finset.univ := by
        ext j
        simp only [T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact lt_or_eq_of_le (Fin.le_last ((g.comp f) j))
      calc m₁ + m₂ = (T ∪ Finset.univ.filter (fun j : Fin m => (g.comp f) j = Fin.last k)).card :=
            (Finset.card_union_of_disjoint hdisj).symm
        _ = m := by rw [hunion, Finset.card_univ, Fintype.card_fin]
    have hg_lt : ∀ i : Fin n, g i < Fin.last k ↔ i.val < n₁ := monotone_filter_lt_eq g
    have hgf_lt : ∀ j : Fin m, g (f j) < Fin.last k ↔ j.val < m₁ := monotone_filter_lt_eq (g.comp f)
    have hf_lt : ∀ j : Fin m, (f j).val < n₁ ↔ j.val < m₁ := fun j =>
      (hg_lt (f j)).symm.trans (hgf_lt j)
    let f' : Fin (m₁ + m₂) →o Fin (n₁ + n₂) :=
      (Fin.castOrderIso hn_eq.symm).toOrderEmbedding.toOrderHom.comp
        (f.comp (Fin.castOrderIso hm_eq).toOrderEmbedding.toOrderHom)
    let g' : Fin (n₁ + n₂) →o Fin (k + 1) :=
      g.comp (Fin.castOrderIso hn_eq).toOrderEmbedding.toOrderHom
    have hcomp_cast : (g'.comp f') =
        (g.comp f).comp (Fin.castOrderIso hm_eq).toOrderEmbedding.toOrderHom := by
      ext j; simp [f', g']
    have hred : F_map c (g'.comp f') = F_map c f' ≫ F_map c g' →
        F_map c (g.comp f) = F_map c f ≫ F_map c g := by
      intro h
      have hf_c := F_map_cast c hm_eq hn_eq f
      have hg_c : F_map c g' = eqToHom (congrArg (tensorPow c) hn_eq) ≫ F_map c g :=
        F_map_cast_dom c hn_eq g
      have hgf_c : F_map c (g'.comp f') =
          eqToHom (congrArg (tensorPow c) hm_eq) ≫ F_map c (g.comp f) := by
        rw [hcomp_cast]
        exact F_map_cast_dom c hm_eq (g.comp f)
      rw [hgf_c, hf_c, hg_c] at h
      have h' : eqToHom (congrArg (tensorPow c) hm_eq) ≫ F_map c (g.comp f) =
          eqToHom (congrArg (tensorPow c) hm_eq) ≫ (F_map c f ≫ F_map c g) := by
        rw [h]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact (cancel_epi (eqToHom (congrArg (tensorPow c) hm_eq))).mp h'
    apply hred
    clear hred hcomp_cast
    have hf'_lt : ∀ j : Fin (m₁ + m₂), (f' j).val < n₁ ↔ j.val < m₁ := fun j => by
      simpa [f'] using hf_lt (Fin.cast hm_eq j)
    have hg'_lt : ∀ i : Fin (n₁ + n₂), g' i < Fin.last k ↔ i.val < n₁ := fun i => by
      simpa [g'] using hg_lt (Fin.cast hn_eq i)
    let f₁ : Fin m₁ →o Fin n₁ :=
      { toFun := fun j => ⟨(f' (Fin.castAdd m₂ j)).val, (hf'_lt _).mpr j.isLt⟩
        monotone' := fun _ _ hab => Fin.le_def.mpr (f'.monotone hab) }
    let f₂ : Fin m₂ →o Fin n₂ :=
      { toFun := fun j => ⟨(f' (Fin.natAdd m₁ j)).val - n₁, by
          have hge : n₁ ≤ (f' (Fin.natAdd m₁ j)).val := by
            by_contra hlt
            have := (hf'_lt (Fin.natAdd m₁ j)).mp (not_le.mp hlt)
            simp at this
          have hlt := (f' (Fin.natAdd m₁ j)).isLt
          omega⟩
        monotone' := fun a b hab => by
          rw [Fin.le_def]
          exact Nat.sub_le_sub_right
            (f'.monotone (Fin.le_def.mpr (Nat.add_le_add_left (Fin.le_def.mp hab) m₁))) n₁ }
    let g₁ : Fin n₁ →o Fin k :=
      { toFun := fun i => ⟨(g' (Fin.castAdd n₂ i)).val, by
          have hlt := (hg'_lt (Fin.castAdd n₂ i)).mpr i.isLt
          exact Fin.lt_def.mp hlt⟩
        monotone' := fun _ _ hab => Fin.le_def.mpr (g'.monotone hab) }
    have hfib_f1 : (fun i : Fin n₁ => fiberSize f' (Fin.castAdd n₂ i)) = fiberSize f₁ := by
      funext i
      simp only [fiberSize]
      refine Finset.card_bij (fun j hj => ⟨j.val, by
        rw [Finset.mem_filter] at hj
        have : (f' j).val < n₁ := by rw [hj.2]; exact i.isLt
        exact (hf'_lt j).mp this⟩) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hlt : (f' j).val < n₁ := by rw [hj.2]; exact i.isLt
        have hcast : Fin.castAdd m₂ ⟨j.val, (hf'_lt j).mp hlt⟩ = j := by ext; rfl
        have hval : (f₁ ⟨j.val, (hf'_lt j).mp hlt⟩).val =
            (f' (Fin.castAdd m₂ ⟨j.val, (hf'_lt j).mp hlt⟩)).val := rfl
        ext; rw [hval, hcast, hj.2]; rfl
      · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
      · intro j hj
        rw [Finset.mem_filter] at hj
        refine ⟨Fin.castAdd m₂ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext; rfl⟩
        have h := congrArg Fin.val hj.2
        exact Fin.ext h
    have hfib_f2 : (fun i : Fin n₂ => fiberSize f' (Fin.natAdd n₁ i)) = fiberSize f₂ := by
      funext i
      simp only [fiberSize]
      refine Finset.card_bij (fun j hj => ⟨j.val - m₁, by
        rw [Finset.mem_filter] at hj
        have hge : m₁ ≤ j.val := by
          by_contra hlt
          have hlt' := (hf'_lt j).mpr (not_le.mp hlt)
          rw [hj.2] at hlt'
          simp at hlt'
        have hlt := j.isLt
        omega⟩) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hge : m₁ ≤ j.val := by
          by_contra hlt
          have hlt' := (hf'_lt j).mpr (not_le.mp hlt)
          rw [hj.2] at hlt'
          simp at hlt'
        have hnat : Fin.natAdd m₁ ⟨j.val - m₁, by omega⟩ = j := by ext; simp; omega
        have hval : (f₂ ⟨j.val - m₁, by omega⟩).val =
            (f' (Fin.natAdd m₁ ⟨j.val - m₁, by omega⟩)).val - n₁ := rfl
        ext; rw [hval, hnat, hj.2]; simp
      · intro a ha b hb hab
        rw [Finset.mem_filter] at ha hb
        have ha_ge : m₁ ≤ a.val := by
          by_contra hlt; have hlt' := (hf'_lt a).mpr (not_le.mp hlt); rw [ha.2] at hlt'; simp at hlt'
        have hb_ge : m₁ ≤ b.val := by
          by_contra hlt; have hlt' := (hf'_lt b).mpr (not_le.mp hlt); rw [hb.2] at hlt'; simp at hlt'
        have hval := congrArg Fin.val hab
        ext; dsimp at hval; omega
      · intro j hj
        rw [Finset.mem_filter] at hj
        refine ⟨Fin.natAdd m₁ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext; simp⟩
        have hge : n₁ ≤ (f' (Fin.natAdd m₁ j)).val := by
          by_contra hlt; have := (hf'_lt (Fin.natAdd m₁ j)).mp (not_le.mp hlt); simp at this
        have hval : (f' (Fin.natAdd m₁ j)).val - n₁ = i.val := congrArg Fin.val hj.2
        ext; simp; omega
    have hfib_g1 : (fun r : Fin k => fiberSize g' r.castSucc) = fiberSize g₁ := by
      funext r
      simp only [fiberSize]
      refine Finset.card_bij (fun i hi => ⟨i.val, by
        rw [Finset.mem_filter] at hi
        have hlt : g' i < Fin.last k := by rw [hi.2]; exact r.castSucc_lt_last
        exact (hg'_lt i).mp hlt⟩) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hlt : g' i < Fin.last k := by rw [hi.2]; exact r.castSucc_lt_last
        have hcast : Fin.castAdd n₂ ⟨i.val, (hg'_lt i).mp hlt⟩ = i := by ext; rfl
        have hval : (g₁ ⟨i.val, (hg'_lt i).mp hlt⟩).val =
            (g' (Fin.castAdd n₂ ⟨i.val, (hg'_lt i).mp hlt⟩)).val := rfl
        ext; rw [hval, hcast, hi.2]; rfl
      · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
      · intro i hi
        rw [Finset.mem_filter] at hi
        refine ⟨Fin.castAdd n₂ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext; rfl⟩
        have h := congrArg Fin.val hi.2
        exact Fin.ext h
    have hfib_glast : fiberSize g' (Fin.last k) = n₂ := by
      change (Finset.univ.filter (fun i : Fin (n₁ + n₂) => g' i = Fin.last k)).card =
        (Finset.univ.filter (fun i : Fin n => g i = Fin.last k)).card
      refine Finset.card_bij (fun i _ => Fin.cast hn_eq i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simpa [g'] using hi
      · intro a _ b _ hab; ext; simpa using congrArg Fin.val hab
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨Fin.cast hn_eq.symm i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [g'] using hi⟩, by ext; rfl⟩
    have hfib_gf1 : (fun r : Fin k => fiberSize (g'.comp f') r.castSucc) =
        fiberSize (g₁.comp f₁) := by
      funext r
      simp only [fiberSize]
      refine Finset.card_bij (fun j hj => ⟨j.val, by
        rw [Finset.mem_filter] at hj
        have hj' : g' (f' j) = r.castSucc := hj.2
        have hlt : g' (f' j) < Fin.last k := by rw [hj']; exact r.castSucc_lt_last
        exact (hf'_lt j).mp ((hg'_lt (f' j)).mp hlt)⟩) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hj' : g' (f' j) = r.castSucc := hj.2
        have hlt : (f' j).val < n₁ := (hg'_lt (f' j)).mp (by rw [hj']; exact r.castSucc_lt_last)
        have hcast_m : Fin.castAdd m₂ ⟨j.val, (hf'_lt j).mp hlt⟩ = j := by ext; rfl
        have hval : ((g₁.comp f₁) ⟨j.val, (hf'_lt j).mp hlt⟩).val =
            (g' (Fin.castAdd n₂ (f₁ ⟨j.val, (hf'_lt j).mp hlt⟩))).val := rfl
        have hval_f : Fin.castAdd n₂ (f₁ ⟨j.val, (hf'_lt j).mp hlt⟩) =
            f' (Fin.castAdd m₂ ⟨j.val, (hf'_lt j).mp hlt⟩) := Fin.ext rfl
        ext; rw [hval, hval_f, hcast_m, hj']; rfl
      · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
      · intro j hj
        rw [Finset.mem_filter] at hj
        refine ⟨Fin.castAdd m₂ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext; rfl⟩
        have hval := congrArg Fin.val hj.2
        have hgf : ((g₁.comp f₁) j).val = (g' (f' (Fin.castAdd m₂ j))).val :=
          congrArg (fun x => (g' x).val)
            (Fin.ext rfl : Fin.castAdd n₂ (f₁ j) = f' (Fin.castAdd m₂ j))
        rw [hgf] at hval
        exact Fin.ext hval
    have hfib_gflast : fiberSize (g'.comp f') (Fin.last k) = m₂ := by
      change (Finset.univ.filter (fun j : Fin (m₁ + m₂) => (g'.comp f') j = Fin.last k)).card =
        (Finset.univ.filter (fun j : Fin m => (g.comp f) j = Fin.last k)).card
      refine Finset.card_bij (fun j _ => Fin.cast hm_eq j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simpa [g', f'] using hj
      · intro a _ b _ hab; ext; simpa using congrArg Fin.val hab
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨Fin.cast hm_eq.symm j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [g', f'] using hj⟩, by ext; rfl⟩
    have hsum_f1 : ∑ i : Fin n₁, fiberSize f₁ i = m₁ := by
      simpa [fiberSize] using
        (Finset.card_eq_sum_card_fiberwise (f := f₁) (s := (Finset.univ : Finset (Fin m₁)))
          (t := (Finset.univ : Finset (Fin n₁))) (fun _ _ => Finset.mem_univ _)).symm
    have hsum_f2 : ∑ i : Fin n₂, fiberSize f₂ i = m₂ := by
      simpa [fiberSize] using
        (Finset.card_eq_sum_card_fiberwise (f := f₂) (s := (Finset.univ : Finset (Fin m₂)))
          (t := (Finset.univ : Finset (Fin n₂))) (fun _ _ => Finset.mem_univ _)).symm
    have hsum_g1 : ∑ i : Fin k, fiberSize g₁ i = n₁ := by
      simpa [fiberSize] using
        (Finset.card_eq_sum_card_fiberwise (f := g₁) (s := (Finset.univ : Finset (Fin n₁)))
          (t := (Finset.univ : Finset (Fin k))) (fun _ _ => Finset.mem_univ _)).symm
    have hsum_gf1 : ∑ i : Fin k, fiberSize (g₁.comp f₁) i = m₁ := by
      simpa [fiberSize] using
        (Finset.card_eq_sum_card_fiberwise (f := g₁.comp f₁) (s := (Finset.univ : Finset (Fin m₁)))
          (t := (Finset.univ : Finset (Fin k))) (fun _ _ => Finset.mem_univ _)).symm
    have ih := F_map_comp_aux c k f₁ g₁
    have ih_block : iterMulBlock c (fiberSize f₁) ≫
        eqToHom (congrArg (tensorPow c) hsum_g1.symm) ≫ iterMulBlock c (fiberSize g₁) =
        eqToHom (congrArg (tensorPow c) (hsum_f1.trans hsum_gf1.symm)) ≫
          iterMulBlock c (fiberSize (g₁.comp f₁)) := by
      have hfm : F_map c f₁ = eqToHom (congrArg (tensorPow c) hsum_f1.symm) ≫
          iterMulBlock c (fiberSize f₁) := rfl
      have hgm : F_map c g₁ = eqToHom (congrArg (tensorPow c) hsum_g1.symm) ≫
          iterMulBlock c (fiberSize g₁) := rfl
      have hgfm : F_map c (g₁.comp f₁) = eqToHom (congrArg (tensorPow c) hsum_gf1.symm) ≫
          iterMulBlock c (fiberSize (g₁.comp f₁)) := rfl
      rw [hfm, hgm, hgfm] at ih
      have hc : eqToHom (congrArg (tensorPow c) hsum_f1.symm) ≫
          (iterMulBlock c (fiberSize f₁) ≫ eqToHom (congrArg (tensorPow c) hsum_g1.symm) ≫
            iterMulBlock c (fiberSize g₁)) =
          eqToHom (congrArg (tensorPow c) hsum_f1.symm) ≫
            (eqToHom (congrArg (tensorPow c) (hsum_f1.trans hsum_gf1.symm)) ≫
              iterMulBlock c (fiberSize (g₁.comp f₁))) := by
        simpa only [← Category.assoc, eqToHom_trans] using ih.symm
      exact (cancel_epi (eqToHom (congrArg (tensorPow c) hsum_f1.symm))).mp hc
    have h_f_app := iterMulBlock_append c n₁ n₂ (fiberSize f')
    have hsum_f'_add : ∑ i : Fin (n₁ + n₂), fiberSize f' i = m₁ + m₂ := by
      simpa [hfib_f1, hfib_f2, hsum_f1, hsum_f2] using Fin.sum_univ_add (fiberSize f')
    have hsum_g'_cast : ∑ i : Fin (k + 1), fiberSize g' i = (∑ i : Fin k, fiberSize g₁ i) + n₂ := by
      simpa [hfib_g1, hfib_glast] using Fin.sum_univ_castSucc (fiberSize g')
    have hsum_gf'_cast : ∑ i : Fin (k + 1), fiberSize (g'.comp f') i =
        (∑ i : Fin k, fiberSize (g₁.comp f₁) i) + m₂ := by
      simpa [hfib_gf1, hfib_gflast] using Fin.sum_univ_castSucc (fiberSize (g'.comp f'))
    have h_cancel_mid : ∀ {A₁ A₂ : ℕ} (hAB : A₁ = A₂) {Z}
        (h : tensorPow c A₁ ⊗ tensorPow c n₂ ⟶ Z),
        (tensorPowAdd c A₂ n₂).hom ≫
          eqToHom (congrArg (tensorPow c) (by rw [hAB])) ≫
          (tensorPowAdd c A₁ n₂).inv ≫ h =
          (eqToHom (congrArg (tensorPow c) hAB.symm) ▷ tensorPow c n₂) ≫ h := by
      rintro A₁ A₂ rfl Z h; simp
    have h_f'_eq : F_map c f' =
        eqToHom (congrArg (tensorPow c) (by rw [hsum_f1, hsum_f2] :
            m₁ + m₂ = (∑ i : Fin n₁, fiberSize f₁ i) + (∑ i : Fin n₂, fiberSize f₂ i))) ≫
          (tensorPowAdd c (∑ i : Fin n₁, fiberSize f₁ i)
            (∑ i : Fin n₂, fiberSize f₂ i)).inv ≫
          (iterMulBlock c (fiberSize f₁) ⊗ₘ iterMulBlock c (fiberSize f₂)) ≫
          (tensorPowAdd c n₁ n₂).hom := by
      change eqToHom _ ≫ iterMulBlock c (fiberSize f') = _
      rw [h_f_app]
      have : ∀ (mA : Fin n₁ → ℕ) (nA : Fin n₂ → ℕ)
          (hmA : mA = fiberSize f₁) (hnA : nA = fiberSize f₂)
          (h1 : m₁ + m₂ = ∑ i : Fin (n₁ + n₂), fiberSize f' i)
          (h2 : ∑ i : Fin (n₁ + n₂), fiberSize f' i = (∑ i, mA i) + (∑ i, nA i)),
          eqToHom (congrArg (tensorPow c) h1) ≫
            eqToHom (congrArg (tensorPow c) h2) ≫
            (tensorPowAdd c (∑ i, mA i) (∑ i, nA i)).inv ≫
            (iterMulBlock c mA ⊗ₘ iterMulBlock c nA) ≫ (tensorPowAdd c n₁ n₂).hom =
          eqToHom (congrArg (tensorPow c) (by rw [hsum_f1, hsum_f2])) ≫
            (tensorPowAdd c (∑ i, fiberSize f₁ i) (∑ i, fiberSize f₂ i)).inv ≫
            (iterMulBlock c (fiberSize f₁) ⊗ₘ iterMulBlock c (fiberSize f₂)) ≫
            (tensorPowAdd c n₁ n₂).hom := by
        rintro mA nA rfl rfl h1 h2
        simp only [← Category.assoc, eqToHom_trans]
      exact this _ _ hfib_f1 hfib_f2 hsum_f'_add.symm (Fin.sum_univ_add (fiberSize f'))
    have h_g'_eq : F_map c g' =
        eqToHom (congrArg (tensorPow c) (by rw [hsum_g1])) ≫
          (tensorPowAdd c (∑ i : Fin k, fiberSize g₁ i) n₂).inv ≫
          (iterMulBlock c (fiberSize g₁) ⊗ₘ iterMul c n₂) := by
      change eqToHom _ ≫ iterMulBlock c (fiberSize g') = _
      simp only [iterMulBlock]
      have : ∀ (gA : Fin k → ℕ) (hgA : gA = fiberSize g₁) (gn : ℕ) (hgn : gn = n₂)
          (h1 : n₁ + n₂ = ∑ i : Fin (k + 1), fiberSize g' i)
          (h2 : ∑ i : Fin (k + 1), fiberSize g' i = (∑ i, gA i) + gn),
          eqToHom (congrArg (tensorPow c) h1) ≫
            eqToHom (congrArg (tensorPow c) h2) ≫
            (tensorPowAdd c (∑ i, gA i) gn).inv ≫
            (iterMulBlock c gA ⊗ₘ iterMul c gn) =
          eqToHom (congrArg (tensorPow c) (by rw [hsum_g1])) ≫
            (tensorPowAdd c (∑ i : Fin k, fiberSize g₁ i) n₂).inv ≫
            (iterMulBlock c (fiberSize g₁) ⊗ₘ iterMul c n₂) := by
        rintro gA rfl gn rfl h1 h2
        simp only [← Category.assoc, eqToHom_trans]
      exact this _ hfib_g1 _ hfib_glast
        (by rw [hsum_g'_cast, hsum_g1]) (Fin.sum_univ_castSucc (fiberSize g'))
    have h_gf'_eq : F_map c (g'.comp f') =
        eqToHom (congrArg (tensorPow c) (by rw [hsum_gf1])) ≫
          (tensorPowAdd c (∑ i : Fin k, fiberSize (g₁.comp f₁) i) m₂).inv ≫
          (iterMulBlock c (fiberSize (g₁.comp f₁)) ⊗ₘ iterMul c m₂) := by
      change eqToHom _ ≫ iterMulBlock c (fiberSize (g'.comp f')) = _
      simp only [iterMulBlock]
      have : ∀ (gfA : Fin k → ℕ) (hgfA : gfA = fiberSize (g₁.comp f₁)) (gfn : ℕ) (hgfn : gfn = m₂)
          (h1 : m₁ + m₂ = ∑ i : Fin (k + 1), fiberSize (g'.comp f') i)
          (h2 : ∑ i : Fin (k + 1), fiberSize (g'.comp f') i = (∑ i, gfA i) + gfn),
          eqToHom (congrArg (tensorPow c) h1) ≫
            eqToHom (congrArg (tensorPow c) h2) ≫
            (tensorPowAdd c (∑ i, gfA i) gfn).inv ≫
            (iterMulBlock c gfA ⊗ₘ iterMul c gfn) =
          eqToHom (congrArg (tensorPow c) (by rw [hsum_gf1])) ≫
            (tensorPowAdd c (∑ i : Fin k, fiberSize (g₁.comp f₁) i) m₂).inv ≫
            (iterMulBlock c (fiberSize (g₁.comp f₁)) ⊗ₘ iterMul c m₂) := by
        rintro gfA rfl gfn rfl h1 h2
        simp only [← Category.assoc, eqToHom_trans]
      exact this _ hfib_gf1 _ hfib_gflast
        (by rw [hsum_gf'_cast, hsum_gf1]) (Fin.sum_univ_castSucc (fiberSize (g'.comp f')))
    change @Eq (tensorPow c (m₁ + m₂) ⟶ tensorPow c k ⊗ c) (F_map c (g'.comp f')) (F_map c f' ≫ F_map c g')
    rw [h_gf'_eq, h_f'_eq, h_g'_eq]
    simp only [Category.assoc]
    rw [h_cancel_mid hsum_g1]
    have h_tens : (iterMulBlock c (fiberSize f₁) ⊗ₘ iterMulBlock c (fiberSize f₂)) ≫
        (eqToHom (congrArg (tensorPow c) hsum_g1.symm) ▷ tensorPow c n₂) ≫
        (iterMulBlock c (fiberSize g₁) ⊗ₘ iterMul c n₂) =
        ((iterMulBlock c (fiberSize f₁) ≫
          eqToHom (congrArg (tensorPow c) hsum_g1.symm) ≫
          iterMulBlock c (fiberSize g₁)) ⊗ₘ
          (iterMulBlock c (fiberSize f₂) ≫ iterMul c n₂)) := by
      rw [← tensorHom_id, ← Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
      simp only [Category.comp_id, Category.assoc]
    rw [h_tens, ih_block, iterMulBlock_comp_iterMul]
    have h_f2_sum : iterMul c (∑ i : Fin n₂, fiberSize f₂ i) =
        eqToHom (congrArg (tensorPow c) hsum_f2) ≫ iterMul c m₂ := by
      clear h_tens h_gf'_eq h_g'_eq h_f'_eq h_cancel_mid h_f_app ih_block ih
      have : ∀ {a b : ℕ} (hab : a = b), iterMul c a = eqToHom (congrArg (tensorPow c) hab) ≫ iterMul c b := by
        rintro a b rfl; simp
      exact this hsum_f2
    rw [h_f2_sum]
    have h_split_t : ((eqToHom (congrArg (tensorPow c) (hsum_f1.trans hsum_gf1.symm)) ≫
          iterMulBlock c (fiberSize (g₁.comp f₁))) ⊗ₘ
          (eqToHom (congrArg (tensorPow c) hsum_f2) ≫ iterMul c m₂)) =
        (eqToHom (congrArg (tensorPow c) (hsum_f1.trans hsum_gf1.symm)) ⊗ₘ
          eqToHom (congrArg (tensorPow c) hsum_f2)) ≫
          (iterMulBlock c (fiberSize (g₁.comp f₁)) ⊗ₘ iterMul c m₂) := by
      rw [tensorHom_comp_tensorHom]
    rw [h_split_t, ← Category.assoc (tensorPowAdd c _ _).inv]
    have h_dom2 : ∀ {A₁ A₂ B₁ B₂ : ℕ} (hA : A₁ = A₂) (hB : B₁ = B₂),
        (tensorPowAdd c A₁ B₁).inv ≫
          (eqToHom (congrArg (tensorPow c) hA) ⊗ₘ eqToHom (congrArg (tensorPow c) hB)) =
          eqToHom (congrArg (tensorPow c) (by rw [hA, hB])) ≫ (tensorPowAdd c A₂ B₂).inv := by
      rintro A₁ A₂ B₁ B₂ rfl rfl; simp
    rw [h_dom2 (hsum_f1.trans hsum_gf1.symm) hsum_f2]
    simp only [← Category.assoc, eqToHom_trans]

end MO209644

theorem OMA.solution : type_of% @OMA.S_mo_209644.main := by
  intro B _ _ c _
  exact ⟨fun n => MO209644.F_map_id c n, fun f g => MO209644.F_map_comp_aux c _ f g⟩
