import OMAStatements.S_mo_343389
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.SetTheory.Cardinal.Free

/-!
Each stage acts by left translation on copies of itself. An embedding into a
stage extends across any larger group of stage size after passing to the next
permutation group. In the direct limit, a bijection of carriers supplies an
exhaustion of the source group by subgroups of the sizes needed for these
extensions.
-/

namespace OMA.S_mo_343389

open Cardinal

universe u

private def regularProduct (A : Type u) (X : Type u) [Group A] :
    A →* Equiv.Perm (A × X) where
  toFun a := Equiv.prodCongr (Equiv.mulLeft a) (Equiv.refl X)
  map_one' := by ext p <;> simp
  map_mul' a b := by ext p <;> simp [mul_assoc]

private theorem regularProduct_injective (A : Type u) (X : Type u) [Group A] [Nonempty X] :
    Function.Injective (regularProduct A X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  intro a b h
  simpa [regularProduct] using congrArg (fun p : Equiv.Perm (A × X) => (p (1, x)).1) h

private theorem mk_prod_eq_right (B X : Type u) [Nonempty B] [Infinite X] (h : #B ≤ #X) :
    #(B × X) = #X := by
  rw [mk_prod, lift_id, lift_id, mul_eq_max_of_aleph0_le_right (mk_ne_zero B) (aleph0_le_mk X),
    max_eq_right h]

/-- Right coset representatives give coordinates in which the subgroup acts on the first factor. -/
private theorem cosetCoordinates {A B : Type u} [Group A] [Group B]
    (f : A →* B) (hf : Function.Injective f) :
    ∃ e : A × (B ⧸ f.range) ≃ B, ∀ (a b : A) (q : B ⧸ f.range),
      e (a * b, q) = f a * e (b, q) := by
  let v (p : A × (B ⧸ f.range)) : B := f p.1 * p.2.out⁻¹
  have quotient_v (a : A) (q : B ⧸ f.range) :
      QuotientGroup.mk (s := f.range) (v (a, q))⁻¹ = q := by
    refine Eq.trans ?_ (Quotient.out_eq' q)
    apply QuotientGroup.eq.mpr
    change ((f a * q.out⁻¹)⁻¹)⁻¹ * q.out ∈ f.range
    simp [mul_assoc]
  have hv : Function.Bijective v := by
    constructor
    · rintro ⟨a, q⟩ ⟨b, r⟩ hab
      have hqr : q = r := by
        rw [← quotient_v a q, ← quotient_v b r, hab]
      subst r
      exact Prod.ext (hf (mul_right_cancel hab)) rfl
    · intro b
      let q : B ⧸ f.range := QuotientGroup.mk b⁻¹
      have hq : QuotientGroup.mk (s := f.range) b⁻¹ = QuotientGroup.mk q.out :=
        (Quotient.out_eq' q).symm
      have hmem : b * q.out ∈ f.range := by
        simpa only [inv_inv] using QuotientGroup.eq.mp hq
      obtain ⟨a, ha⟩ := hmem
      exact ⟨(a, q), by change f a * q.out⁻¹ = b; rw [ha, mul_inv_cancel_right]⟩
  refine ⟨Equiv.ofBijective v hv, ?_⟩
  intro a b q
  change f (a * b) * q.out⁻¹ = f a * (f b * q.out⁻¹)
  rw [map_mul, mul_assoc]

/-- Taking an infinite set of copies makes the number of orbits independent of the subgroup index. -/
private theorem stabilizedCoordinates {A B X : Type u} [Group A] [Group B] [Infinite X]
    (f : A →* B) (hf : Function.Injective f) (hB : #B ≤ #X) :
    ∃ e : A × X ≃ B × X, ∀ (a b : A) (x : X),
      e (a * b, x) = (f a * (e (b, x)).1, (e (b, x)).2) := by
  obtain ⟨e, he⟩ := cosetCoordinates f hf
  have hQ : #(B ⧸ f.range) ≤ #X :=
    (mk_le_of_surjective QuotientGroup.mk_surjective).trans hB
  let r : X ≃ (B ⧸ f.range) × X := (Cardinal.eq.mp (mk_prod_eq_right _ _ hQ)).some.symm
  refine ⟨(Equiv.prodCongr (Equiv.refl A) r).trans
    ((Equiv.prodAssoc A (B ⧸ f.range) X).symm.trans
      (Equiv.prodCongr e (Equiv.refl X))), ?_⟩
  intro a b x
  change (e (a * b, (r x).1), (r x).2) = (f a * e (b, (r x).1), (r x).2)
  rw [he]

/-- An embedding extends across a larger group by conjugating regular actions on copies. -/
private theorem extendEmbedding {A B D : Type u} [Group A] [Group B] [Group D] [Infinite D]
    (i : A →* B) (hi : Function.Injective i) (f : A →* D) (hf : Function.Injective f)
    (hB : #B ≤ #D) :
    ∃ g : B →* Equiv.Perm (D × D), Function.Injective g ∧
      ∀ a, g (i a) = regularProduct D D (f a) := by
  obtain ⟨eB, heB⟩ := stabilizedCoordinates i hi hB
  obtain ⟨eD, heD⟩ := stabilizedCoordinates f hf (le_refl #D)
  let e : B × D ≃ D × D := eB.symm.trans eD
  refine ⟨e.permCongrHom.toMonoidHom.comp (regularProduct B D),
    e.permCongrHom.injective.comp (regularProduct_injective B D), ?_⟩
  intro a
  apply Equiv.ext
  intro p
  obtain ⟨⟨b, x⟩, rfl⟩ := eD.surjective p
  have hp : e.symm (eD (b, x)) = eB (b, x) := by simp [e]
  change e ((regularProduct B D (i a)) (e.symm (eD (b, x)))) =
    (regularProduct D D (f a)) (eD (b, x))
  rw [hp]
  change e (i a * (eB (b, x)).1, (eB (b, x)).2) =
    (f a * (eD (b, x)).1, (eD (b, x)).2)
  rw [← heB, ← heD]
  simp [e]

private def Tower : ℕ → Type u
  | 0 => ULift.{u} (Multiplicative ℤ)
  | n + 1 => Equiv.Perm (Tower n × Tower n)

private instance towerGroup (n : ℕ) : Group (Tower.{u} n) :=
  match n with
  | 0 => inferInstanceAs (Group (ULift (Multiplicative ℤ)))
  | _ + 1 => inferInstanceAs (Group (Equiv.Perm _))

private def towerStep (n : ℕ) : Tower.{u} n →* Tower.{u} (n + 1) :=
  regularProduct (Tower n) (Tower n)

private theorem towerStep_injective (n : ℕ) : Function.Injective (towerStep.{u} n) :=
  regularProduct_injective _ _

private instance towerInfinite (n : ℕ) : Infinite (Tower.{u} n) := by
  induction n with
  | zero =>
    exact Infinite.of_injective (fun z : ℤ => (⟨Multiplicative.ofAdd z⟩ : Tower.{u} 0))
      (fun _ _ h => congrArg (fun x : Tower.{u} 0 => x.down.toAdd) h)
  | succ n ih => exact Infinite.of_injective _ (towerStep_injective n)

private def towerMap (i j : ℕ) (h : i ≤ j) : Tower.{u} i →* Tower.{u} j where
  toFun := Nat.leRecOn h (fun {n} => towerStep n)
  map_one' := by
    induction h with
    | refl => rw [Nat.leRecOn_self]
    | step h ih => rw [Nat.leRecOn_succ h, ih, map_one]
  map_mul' a b := by
    induction h with
    | refl => simp only [Nat.leRecOn_self]
    | step h ih => simp only [Nat.leRecOn_succ h, ih, map_mul]

private instance towerDirected :
    DirectedSystem Tower.{u} (fun i j h => towerMap i j h) where
  map_self := by
    intro i x
    exact Nat.leRecOn_self x
  map_map := by
    intro k j i hij hjk x
    exact (Nat.leRecOn_trans hij hjk x).symm

private theorem towerMap_injective (i j : ℕ) (h : i ≤ j) :
    Function.Injective (towerMap.{u} i j h) :=
  Nat.leRecOn_injective h (fun {n} => towerStep n) towerStep_injective

private abbrev Universal := DirectLimit Tower.{u} towerMap

private noncomputable def stage (n : ℕ) : Tower.{u} n →* Universal.{u} where
  toFun x := ⟦⟨n, x⟩⟧
  map_one' := (DirectLimit.one_def (f := towerMap) n).symm
  map_mul' x y := (DirectLimit.mul_def (f := towerMap) n x y).symm

private theorem stage_injective (n : ℕ) : Function.Injective (stage.{u} n) :=
  DirectLimit.mk_injective towerMap towerMap_injective n

private theorem stage_map {i j : ℕ} (h : i ≤ j) (x : Tower.{u} i) :
    stage j (towerMap i j h x) = stage i x :=
  DirectLimit.mk_apply i j x h

private theorem stage_step (n : ℕ) (x : Tower.{u} n) :
    stage (n + 1) (towerStep n x) = stage n x := by
  rw [← stage_map (Nat.le_succ n) x]
  congr 1
  exact (Nat.leRecOn_succ' (h := Nat.le_succ n) (next := fun {k} => towerStep k) x).symm

/-- Compatible embeddings of an ascending chain give an embedding of its union. -/
private theorem glueEmbeddings {G V : Type u} [Group G] [Group V] (H : ℕ → Subgroup G)
    (hmono : Monotone H) (hcover : ∀ x : G, ∃ n, x ∈ H n)
    (f : ∀ n, H n →* V) (hf : ∀ n, Function.Injective (f n))
    (hstep : ∀ n (x : H n), f (n + 1) (Subgroup.inclusion (hmono (Nat.le_succ n)) x) = f n x) :
    ∃ F : G →* V, Function.Injective F := by
  classical
  have hcompat (n m : ℕ) (h : n ≤ m) (x : H n) :
      f m (Subgroup.inclusion (hmono h) x) = f n x := by
    induction h with
    | refl => rfl
    | step h ih =>
      rw [← ih]
      exact hstep _ (Subgroup.inclusion (hmono h) x)
  let F (g : G) : V := f (hcover g).choose ⟨g, (hcover g).choose_spec⟩
  have hF (n : ℕ) (x : H n) : F x = f n x := by
    let m := (hcover (x : G)).choose
    let z : H m := ⟨x, (hcover (x : G)).choose_spec⟩
    exact (hcompat m (max m n) (le_max_left _ _) z).symm.trans
      (hcompat n (max m n) (le_max_right _ _) x)
  have hcommon (x y : G) : ∃ n, x ∈ H n ∧ y ∈ H n := by
    obtain ⟨m, hm⟩ := hcover x
    obtain ⟨n, hn⟩ := hcover y
    exact ⟨max m n, hmono (le_max_left _ _) hm, hmono (le_max_right _ _) hn⟩
  have hOne : F 1 = 1 := (hF 0 (1 : H 0)).trans (map_one (f 0))
  have hMul (x y : G) : F (x * y) = F x * F y := by
    obtain ⟨n, hx, hy⟩ := hcommon x y
    let a : H n := ⟨x, hx⟩
    let b : H n := ⟨y, hy⟩
    change F (↑(a * b) : G) = F a * F b
    rw [hF, hF, hF, map_mul]
  refine ⟨{ toFun := F, map_one' := hOne, map_mul' := hMul }, ?_⟩
  intro x y hxy
  obtain ⟨n, hx, hy⟩ := hcommon x y
  have hab : f n ⟨x, hx⟩ = f n ⟨y, hy⟩ :=
    (hF n ⟨x, hx⟩).symm.trans (hxy.trans (hF n ⟨y, hy⟩))
  exact congrArg Subtype.val (hf n hab)

private theorem universal_embeds (G : Type u) [Group G] (h : #G = #Universal.{u}) :
    ∃ F : G →* Universal.{u}, Function.Injective F := by
  classical
  let e : G ≃ Universal.{u} := (Cardinal.eq.mp h).some
  let generators (n : ℕ) (x : Tower.{u} n) : G := e.symm (stage n x)
  let H (n : ℕ) : Subgroup G := Subgroup.closure (Set.range (generators n))
  have hmono : Monotone H := by
    intro i j hij
    apply Subgroup.closure_mono
    rintro _ ⟨x, rfl⟩
    exact ⟨towerMap i j hij x, congrArg e.symm (stage_map hij x)⟩
  have hcover (x : G) : ∃ n, x ∈ H n := by
    obtain ⟨n, y, hy⟩ := DirectLimit.exists_eq_mk towerMap (e x)
    refine ⟨n, Subgroup.subset_closure ⟨y, ?_⟩⟩
    exact (congrArg e.symm hy).symm.trans (e.symm_apply_apply x)
  -- The free group on the generators bounds the size of their subgroup.
  have hsize (n : ℕ) : #(H n) ≤ #(Tower.{u} n) := by
    change #(Subgroup.closure (Set.range (generators n))) ≤ _
    rw [← FreeGroup.range_lift_eq_closure]
    exact (mk_le_of_surjective (MonoidHom.rangeRestrict_surjective _)).trans_eq
      ((mk_freeGroup _).trans (max_eq_left (aleph0_le_mk _)))
  let e₀ : H 0 × Tower.{u} 0 ≃ Tower.{u} 0 × Tower.{u} 0 :=
    (Cardinal.eq.mp ((mk_prod_eq_right _ _ (hsize 0)).trans
      (mk_prod_eq_right _ _ le_rfl).symm)).some
  have extend (n : ℕ) (f : {f : H n →* Tower.{u} (n + 1) // Function.Injective f}) :
      ∃ g : H (n + 1) →* Tower.{u} (n + 2), Function.Injective g ∧
        ∀ x : H n, g (Subgroup.inclusion (hmono (Nat.le_succ n)) x) = towerStep (n + 1) (f.1 x) :=
    extendEmbedding (Subgroup.inclusion (hmono (Nat.le_succ n)))
      (Subgroup.inclusion_injective (hmono (Nat.le_succ n))) f.1 f.2 (hsize (n + 1))
  let emb : ∀ n, {f : H n →* Tower.{u} (n + 1) // Function.Injective f} :=
    Nat.rec
      ⟨e₀.permCongrHom.toMonoidHom.comp (regularProduct _ _),
        e₀.permCongrHom.injective.comp (regularProduct_injective _ _)⟩
      (fun n f => ⟨(extend n f).choose, (extend n f).choose_spec.1⟩)
  let f (n : ℕ) : H n →* Universal.{u} := (stage (n + 1)).comp (emb n).1
  refine glueEmbeddings H hmono hcover f
    (fun n => (stage_injective (n + 1)).comp (emb n).2) ?_
  intro n x
  have hx : (emb (n + 1)).1 (Subgroup.inclusion (hmono (Nat.le_succ n)) x) =
      towerStep (n + 1) ((emb n).1 x) := (extend n (emb n)).choose_spec.2 x
  change stage (n + 2) ((emb (n + 1)).1 (Subgroup.inclusion (hmono (Nat.le_succ n)) x)) =
    stage (n + 1) ((emb n).1 x)
  rw [hx, stage_step]

end OMA.S_mo_343389

open Cardinal OMA.S_mo_343389

theorem OMA.solution : type_of% @OMA.S_mo_343389.main := by
  refine ⟨#Universal, (aleph0_le_mk (Tower 0)).trans (mk_le_of_injective (stage_injective 0)),
    Universal, inferInstance, rfl, ?_⟩
  intro G _ h
  exact universal_embeds G h
