import OMAStatements.S_mo_257612
import Mathlib

namespace OMA.Proof_mo_257612

open OMA.S_mo_257612

/-- Splitting `(Fin (m + 1) → R)` into its first `m` coordinates and its last coordinate. -/
private def finSuccEquivProd (R : Type) [Ring R] (m : ℕ) :
    (Fin (m + 1) → R) ≃ₗ[R] ((Fin m → R) × R) where
  toFun x := (fun i => x i.castSucc, x (Fin.last m))
  invFun p := Fin.snoc p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last]
    · intro j
      simp [Fin.snoc_castSucc]
  right_inv p := by
    refine Prod.ext ?_ (by simp [Fin.snoc_last])
    funext i
    simp [Fin.snoc_castSucc]

/-- Dropping the trivial `Fin 0 → R` summand. -/
private def finZeroProdEquiv (R : Type) [Ring R] (P : Type) [AddCommGroup P] [Module R P] :
    P ≃ₗ[R] (P × (Fin 0 → R)) where
  toFun p := (p, 0)
  invFun x := x.1
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  left_inv _ := rfl
  right_inv x := Prod.ext rfl (Subsingleton.elim _ _)

/-- Reassociating a triple product of left `R`-modules. -/
private def prodAssoc (R : Type) [Ring R] (A B C : Type)
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] :
    (A × (B × C)) ≃ₗ[R] ((A × B) × C) where
  toFun x := ((x.1, x.2.1), x.2.2)
  invFun x := (x.1.1, (x.1.2, x.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Left `R`-linear evaluation against a row `u : Fin m → R`. -/
private def rowMap {R : Type} [Ring R] {m : ℕ} (u : Fin m → R) : (Fin m → R) →ₗ[R] R where
  toFun y := ∑ i : Fin m, y i * u i
  map_add' y z := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r y := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply]

/-- Every left `R`-linear functional on `Fin m → R` is given by its values on the standard basis. -/
private lemma linearMap_eq_sum {R : Type} [Ring R] {m : ℕ}
    (f : (Fin m → R) →ₗ[R] R) (x : Fin m → R) :
    f x = ∑ i : Fin m, x i * f (Pi.single i 1) := by
  have hx : x = ∑ i : Fin m, x i • Pi.single i (1 : R) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]

/-- A left unimodular row `u` defines a split surjection `(Fin m → R) →ₗ[R] R`, yielding
`(Fin m → R) ≃ₗ[R] (ker (rowMap u) × R)`. -/
private def splitOfLeftUnimodular {R : Type} [Ring R] {m : ℕ} (u d : Fin m → R)
    (hd : ∑ i : Fin m, d i * u i = 1) :
    (Fin m → R) ≃ₗ[R] (LinearMap.ker (rowMap u) × R) := by
  have hg_sec : ∀ r : R, rowMap u (fun i => r * d i) = r := fun r => by
    change ∑ i : Fin m, (r * d i) * u i = r
    simp_rw [mul_assoc, ← Finset.mul_sum, hd, mul_one]
  refine
    { toFun := fun y =>
        (⟨y - fun i => rowMap u y * d i, by
          rw [LinearMap.mem_ker, map_sub, hg_sec, sub_self]⟩, rowMap u y)
      invFun := fun p => p.1.1 + fun i => p.2 * d i
      map_add' := fun x y => by
        refine Prod.ext (Subtype.ext ?_) (map_add (rowMap u) x y)
        funext i
        simp only [Prod.fst_add, Submodule.coe_add, Pi.sub_apply, Pi.add_apply, map_add, add_mul]
        abel
      map_smul' := fun r x => by
        refine Prod.ext (Subtype.ext ?_) (map_smul (rowMap u) r x)
        funext i
        simp only [Prod.smul_fst, SetLike.val_smul, Pi.smul_apply, Pi.sub_apply,
          map_smul, smul_eq_mul, RingHom.id_apply, mul_sub, mul_assoc]
      left_inv := fun y => by
        funext i
        simp only [Pi.add_apply, Pi.sub_apply, sub_add_cancel]
      right_inv := fun p => by
        have hval : rowMap u (p.1.1 + fun i => p.2 * d i) = p.2 := by
          rw [map_add, LinearMap.mem_ker.mp p.1.2, zero_add, hg_sec]
        refine Prod.ext (Subtype.ext ?_) hval
        funext i
        simp only [hval, Pi.sub_apply, Pi.add_apply, add_sub_cancel_right] }

/-- First elementary shear on `(Fin m → R) × R`: `(y, r) ↦ (y, r + ∑ y_i t_i)`. -/
private def shearA {R : Type} [Ring R] {m : ℕ} (t : Fin m → R) :
    ((Fin m → R) × R) ≃ₗ[R] ((Fin m → R) × R) where
  toFun p := (p.1, p.2 + ∑ i : Fin m, p.1 i * t i)
  invFun p := (p.1, p.2 - ∑ i : Fin m, p.1 i * t i)
  map_add' p q := by
    refine Prod.ext rfl ?_
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    abel
  map_smul' r p := by
    refine Prod.ext rfl ?_
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_add, mul_assoc, Finset.mul_sum]
  left_inv p := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv p := Prod.ext rfl (sub_add_cancel _ _)

/-- Second elementary shear on `(Fin m → R) × R`: `(y, r) ↦ (y - r * b * d, r)`. -/
private def shearB {R : Type} [Ring R] {m : ℕ} (b : R) (d : Fin m → R) :
    ((Fin m → R) × R) ≃ₗ[R] ((Fin m → R) × R) where
  toFun p := (fun i => p.1 i - p.2 * b * d i, p.2)
  invFun p := (fun i => p.1 i + p.2 * b * d i, p.2)
  map_add' p q := by
    refine Prod.ext ?_ rfl
    funext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul]
    abel
  map_smul' r p := by
    refine Prod.ext ?_ rfl
    funext i
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_sub, mul_assoc]
  left_inv p := by
    refine Prod.ext ?_ rfl
    funext i
    exact sub_add_cancel _ _
  right_inv p := by
    refine Prod.ext ?_ rfl
    funext i
    exact add_sub_cancel_right _ _

/-- Bass cancellation of one free summand `R` when `sr_l(R) ≤ n` and `n ≤ m`. -/
private lemma cancel_one_of_sr_le {R : Type} [Ring R] {n m : ℕ}
    (hsr : HasLeftStableRangeLe R n) (hm : n ≤ m)
    (Q : Type) [AddCommGroup Q] [Module R Q]
    (e : (Q × R) ≃ₗ[R] (Fin (m + 1) → R)) :
    Nonempty (Q ≃ₗ[R] (Fin m → R)) := by
  let f : (Fin (m + 1) → R) →ₗ[R] R := (LinearMap.snd R Q R).comp e.symm.toLinearMap
  let a : Fin (m + 1) → R := fun i => f (Pi.single i 1)
  have ha : IsLeftUnimodular a := by
    refine ⟨e (0, 1), ?_⟩
    rw [← linearMap_eq_sum f]
    simp [f]
  obtain ⟨t, d, hd⟩ := hsr m hm a ha
  let u : Fin m → R := fun i => a i.castSucc + t i * a (Fin.last m)
  let b : R := a (Fin.last m)
  let φ : ((Fin m → R) × R) ≃ₗ[R] (Fin (m + 1) → R) :=
    ((shearB b d).trans (shearA t)).trans (finSuccEquivProd R m).symm
  have hfφ : ∀ p : (Fin m → R) × R, f (φ p) = rowMap u p.1 := by
    intro ⟨y, r⟩
    let y' : Fin m → R := fun i => y i - r * b * d i
    have hφ_eq : φ (y, r) = Fin.snoc y' (r + ∑ i : Fin m, y' i * t i) := rfl
    rw [hφ_eq, linearMap_eq_sum f, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have h1 :
        (∑ i : Fin m, y' i * a i.castSucc) + (r + ∑ i : Fin m, y' i * t i) * b =
        (∑ i : Fin m, y' i * u i) + r * b := by
      rw [add_mul, Finset.sum_mul]
      have hsum :
          (∑ i : Fin m, y' i * a i.castSucc) + (∑ i : Fin m, y' i * t i * b) =
          ∑ i : Fin m, y' i * u i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [u, b, mul_add, mul_assoc]
      rw [← hsum]
      abel
    rw [h1]
    have h2 :
        ∑ i : Fin m, y' i * u i = (∑ i : Fin m, y i * u i) - r * b := by
      have hsub :
          ∑ i : Fin m, (y i - r * b * d i) * u i =
          (∑ i : Fin m, y i * u i) - ∑ i : Fin m, (r * b) * (d i * u i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sub_mul, mul_assoc]
      change ∑ i : Fin m, (y i - r * b * d i) * u i = (∑ i : Fin m, y i * u i) - r * b
      rw [hsub, ← Finset.mul_sum, hd, mul_one]
    rw [h2, sub_add_cancel]
    rfl
  let ψ : (Q × R) ≃ₗ[R] ((Fin m → R) × R) := e.trans φ.symm
  have hψ_snd : ∀ p : (Fin m → R) × R, (ψ.symm p).2 = rowMap u p.1 := by
    intro p
    change (e.symm (φ p)).2 = rowMap u p.1
    exact hfφ p
  let eKer : Q ≃ₗ[R] (LinearMap.ker (rowMap u) × R) :=
    { toFun := fun q =>
        (⟨(ψ (q, 0)).1, by
          rw [LinearMap.mem_ker, ← hψ_snd (ψ (q, 0)), LinearEquiv.symm_apply_apply]⟩,
         (ψ (q, 0)).2)
      invFun := fun p => (ψ.symm (p.1.1, p.2)).1
      map_add' := fun q₁ q₂ => by
        have hadd : (q₁ + q₂, (0 : R)) = (q₁, (0 : R)) + (q₂, (0 : R)) := by simp
        refine Prod.ext (Subtype.ext ?_) ?_
        · change (ψ (q₁ + q₂, (0 : R))).1 = (ψ (q₁, (0 : R))).1 + (ψ (q₂, (0 : R))).1
          rw [hadd, map_add]
          rfl
        · change (ψ (q₁ + q₂, (0 : R))).2 = (ψ (q₁, (0 : R))).2 + (ψ (q₂, (0 : R))).2
          rw [hadd, map_add]
          rfl
      map_smul' := fun r q => by
        have hsmul : (r • q, (0 : R)) = r • (q, (0 : R)) := by simp
        refine Prod.ext (Subtype.ext ?_) ?_
        · change (ψ (r • q, (0 : R))).1 = r • (ψ (q, (0 : R))).1
          rw [hsmul, map_smul]
          rfl
        · change (ψ (r • q, (0 : R))).2 = r • (ψ (q, (0 : R))).2
          rw [hsmul, map_smul]
          rfl
      left_inv := fun q => by
        change (ψ.symm (ψ (q, 0))).1 = q
        rw [LinearEquiv.symm_apply_apply]
      right_inv := fun p => by
        have hsnd : (ψ.symm (p.1.1, p.2)).2 = 0 := by
          rw [hψ_snd, LinearMap.mem_ker.mp p.1.2]
        have hpair : ((ψ.symm (p.1.1, p.2)).1, (0 : R)) = ψ.symm (p.1.1, p.2) :=
          Prod.ext rfl hsnd.symm
        refine Prod.ext (Subtype.ext ?_) ?_
        · change (ψ ((ψ.symm (p.1.1, p.2)).1, (0 : R))).1 = p.1.1
          rw [hpair, LinearEquiv.apply_symm_apply]
        · change (ψ ((ψ.symm (p.1.1, p.2)).1, (0 : R))).2 = p.2
          rw [hpair, LinearEquiv.apply_symm_apply] }
  exact ⟨eKer.trans (splitOfLeftUnimodular u d hd).symm⟩

/-- Every ring with left stable range at most `n` is `n`-Hermite. -/
private lemma isNHermite_of_sr_le {R : Type} [Ring R] {n : ℕ}
    (hsr : HasLeftStableRangeLe R n) : IsNHermite R n := by
  intro P _ _ k
  induction k with
  | zero =>
    rintro ⟨e⟩
    exact ⟨(finZeroProdEquiv R P).trans
      (e.trans (LinearEquiv.funCongrLeft R R (finCongr (Nat.zero_add n).symm)))⟩
  | succ k ih =>
    rintro ⟨e⟩
    let eStep : ((P × (Fin k → R)) × R) ≃ₗ[R] (Fin ((k + n) + 1) → R) :=
      ((prodAssoc R P (Fin k → R) R).symm.trans
        ((LinearEquiv.refl R P).prodCongr (finSuccEquivProd R k).symm)).trans
        (e.trans (LinearEquiv.funCongrLeft R R (finCongr (by omega))))
    have hk : n ≤ k + n := Nat.le_add_left n k
    exact ih (cancel_one_of_sr_le hsr hk (P × (Fin k → R)) eStep)

end OMA.Proof_mo_257612

theorem OMA.solution : type_of% @OMA.S_mo_257612.main := by
  intro R _ hsr
  exact OMA.Proof_mo_257612.isNHermite_of_sr_le hsr.1
