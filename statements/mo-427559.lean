import Mathlib

/-!
# Hochschild cohomology and outer automorphisms (MathOverflow 427559)

For any associative algebra `A` over a commutative ring `k`, let
`C^n(A, A) = MultilinearMap k (fun _ : Fin n => A) A` be the Hochschild
cochain complex with differential `hochschildDiff`. Every algebra
automorphism `φ : A ≃ₐ[k] A` acts on `C^n(A, A)` as a cochain map, and every
inner automorphism `x ↦ u * x * u⁻¹` (`u : Aˣ`) acts trivially on
cohomology: `φ · f - f` is a coboundary for every cocycle `f`.
-/

namespace OMA.S_mo_427559

/-- The `n`-th Hochschild cochain group `C^n(A, A)`. -/
abbrev Cochain (k A : Type*) [CommRing k] [Ring A] [Algebra k A] (n : ℕ) :=
  MultilinearMap k (fun _ : Fin n => A) A

/-- Merge coordinates `i` and `i + 1` by multiplication in `A`. -/
def mergeAt {A : Type*} [Mul A] {n : ℕ} (i : Fin n) (a : Fin (n + 1) → A) : Fin n → A :=
  fun j =>
    if (j : ℕ) < (i : ℕ) then a j.castSucc
    else if (j : ℕ) = (i : ℕ) then a i.castSucc * a i.succ
    else a j.succ

/-- The Hochschild coboundary operator `d^n : C^n(A, A) →ₗ[k] C^{n+1}(A, A)`. -/
def hochschildDiff (k A : Type*) [CommRing k] [Ring A] [Algebra k A] (n : ℕ) :
    Cochain k A n →ₗ[k] Cochain k A (n + 1) where
  toFun f :=
    { toFun := fun a =>
        a 0 * f (Fin.tail a) +
          ∑ i : Fin n, (-1 : ℤ) ^ ((i : ℕ) + 1) • f (mergeAt i a) +
          (-1 : ℤ) ^ (n + 1) • (f (Fin.init a) * a (Fin.last n))
      map_update_add' := by
        intro _ a r x y
        classical
        have h0 :
            (Function.update a r (x + y)) 0 * f (Fin.tail (Function.update a r (x + y))) =
              (Function.update a r x) 0 * f (Fin.tail (Function.update a r x)) +
              (Function.update a r y) 0 * f (Fin.tail (Function.update a r y)) := by
          rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
          · have ht0 : ∀ z : A, Fin.tail (Function.update a 0 z) = Fin.tail a := fun z => by
              ext j
              simp [Fin.tail]
            simp [ht0, Function.update_self, add_mul]
          · simp only [Function.update_of_ne (Fin.succ_ne_zero r').symm]
            have ht : ∀ z : A, Fin.tail (Function.update a r'.succ z) =
                Function.update (Fin.tail a) r' z := fun z => by
              ext j
              by_cases hj : j = r' <;> simp [Fin.tail, Fin.succ_inj, hj]
            rw [ht, ht, ht, f.map_update_add, mul_add]
        have hlast :
            f (Fin.init (Function.update a r (x + y))) *
                (Function.update a r (x + y)) (Fin.last n) =
              f (Fin.init (Function.update a r x)) * (Function.update a r x) (Fin.last n) +
              f (Fin.init (Function.update a r y)) * (Function.update a r y) (Fin.last n) := by
          rcases Fin.eq_castSucc_or_eq_last r with ⟨r', rfl⟩ | rfl
          · simp only [Function.update_of_ne (Fin.castSucc_lt_last r').ne.symm]
            have hi : ∀ z : A, Fin.init (Function.update a r'.castSucc z) =
                Function.update (Fin.init a) r' z := fun z => by
              ext j
              by_cases hj : j = r' <;> simp [Fin.init, Fin.castSucc_inj, hj]
            rw [hi, hi, hi, f.map_update_add, add_mul]
          · have hi : ∀ z : A, Fin.init (Function.update a (Fin.last n) z) = Fin.init a := fun z => by
              ext j
              simp [Fin.init]
            simp [hi, Function.update_self, mul_add]
        have hmid : ∀ i : Fin n,
            f (mergeAt i (Function.update a r (x + y))) =
              f (mergeAt i (Function.update a r x)) + f (mergeAt i (Function.update a r y)) := by
          intro i
          by_cases hlt : (r : ℕ) < (i : ℕ)
          · let r' : Fin n := ⟨r, by omega⟩
            have hm : ∀ z : A, mergeAt i (Function.update a r z) =
                Function.update (mergeAt i a) r' z := by
              intro z
              ext j
              by_cases hjr : j = r'
              · subst hjr
                simp [mergeAt, r', hlt, Function.update_self]
              · have hjv : (j : ℕ) ≠ (r : ℕ) := fun h => hjr (Fin.ext h)
                rw [Function.update_of_ne hjr]
                dsimp only [mergeAt]
                split_ifs with h1 h2
                · have hne : j.castSucc ≠ r := by
                    intro h; have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this
                    exact hjv this
                  rw [Function.update_of_ne hne]
                · have hne1 : i.castSucc ≠ r := by
                    intro h; have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this; omega
                  have hne2 : i.succ ≠ r := by
                    intro h; have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega
                  rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
                · have hne : j.succ ≠ r := by
                    intro h; have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega
                  rw [Function.update_of_ne hne]
            rw [hm, hm, hm, f.map_update_add]
          · by_cases heq1 : (r : ℕ) = (i : ℕ)
            · have hr : r = i.castSucc := Fin.ext heq1
              subst hr
              have hm : ∀ z : A, mergeAt i (Function.update a i.castSucc z) =
                  Function.update (mergeAt i a) i (z * a i.succ) := by
                intro z
                ext j
                by_cases hj : j = i
                · subst hj
                  have hne_s : j.succ ≠ j.castSucc := by
                    intro h; have := congrArg Fin.val h
                    simp only [Fin.val_succ, Fin.val_castSucc] at this; omega
                  simp [mergeAt, Function.update_self, Function.update_of_ne hne_s]
                · have hjne : (j : ℕ) ≠ (i : ℕ) := fun h => hj (Fin.ext h)
                  rw [Function.update_of_ne hj]
                  dsimp only [mergeAt]
                  rw [if_neg hjne]
                  split_ifs with h1
                  · have hne : j.castSucc ≠ i.castSucc := by
                      intro h; have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this
                      exact hjne this
                    rw [Function.update_of_ne hne]
                  · have hne : j.succ ≠ i.castSucc := by
                      intro h; have := congrArg Fin.val h
                      simp only [Fin.val_succ, Fin.val_castSucc] at this; omega
                    rw [Function.update_of_ne hne]
              rw [hm, hm, hm, add_mul, f.map_update_add]
            · by_cases heq2 : (r : ℕ) = (i : ℕ) + 1
              · have hr : r = i.succ := Fin.ext heq2
                subst hr
                have hm : ∀ z : A, mergeAt i (Function.update a i.succ z) =
                    Function.update (mergeAt i a) i (a i.castSucc * z) := by
                  intro z
                  ext j
                  by_cases hj : j = i
                  · subst hj
                    have hne_c : j.castSucc ≠ j.succ := by
                      intro h; have := congrArg Fin.val h
                      simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
                    simp [mergeAt, Function.update_self, Function.update_of_ne hne_c]
                  · have hjne : (j : ℕ) ≠ (i : ℕ) := fun h => hj (Fin.ext h)
                    rw [Function.update_of_ne hj]
                    dsimp only [mergeAt]
                    rw [if_neg hjne]
                    split_ifs with h1
                    · have hne : j.castSucc ≠ i.succ := by
                        intro h; have := congrArg Fin.val h
                        simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
                      rw [Function.update_of_ne hne]
                    · have hne : j.succ ≠ i.succ := fun h => hj (Fin.succ_inj.mp h)
                      rw [Function.update_of_ne hne]
                rw [hm, hm, hm, mul_add, f.map_update_add]
              · have hr_lt := r.isLt
                let r' : Fin n := ⟨r.1 - 1, by omega⟩
                have hm : ∀ z : A, mergeAt i (Function.update a r z) =
                    Function.update (mergeAt i a) r' z := by
                  intro z
                  ext j
                  by_cases hjr : j = r'
                  · subst hjr
                    have hnot1 : ¬ (r' : ℕ) < (i : ℕ) := by dsimp [r']; omega
                    have hnot2 : (r' : ℕ) ≠ (i : ℕ) := by dsimp [r']; omega
                    have hrs : r'.succ = r := Fin.ext (by simp [r']; omega)
                    simp [mergeAt, hnot1, hnot2, hrs, Function.update_self]
                  · have hjv : (j : ℕ) ≠ (r' : ℕ) := fun h => hjr (Fin.ext h)
                    rw [Function.update_of_ne hjr]
                    dsimp only [mergeAt]
                    split_ifs with h1 h2
                    · have hne : j.castSucc ≠ r := by
                        intro h; have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this
                        omega
                      rw [Function.update_of_ne hne]
                    · have hne1 : i.castSucc ≠ r := by
                        intro h; have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this
                        omega
                      have hne2 : i.succ ≠ r := by
                        intro h; have := congrArg Fin.val h; simp only [Fin.val_succ] at this
                        omega
                      rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
                    · have hne : j.succ ≠ r := by
                        intro h; have := congrArg Fin.val h; simp only [Fin.val_succ] at this
                        dsimp [r'] at hjv; omega
                      rw [Function.update_of_ne hne]
                rw [hm, hm, hm, f.map_update_add]
        simp only [h0, hlast, hmid, smul_add, Finset.sum_add_distrib]
        abel
      map_update_smul' := by
        intro _ a r c x
        classical
        have h0 :
            (Function.update a r (c • x)) 0 * f (Fin.tail (Function.update a r (c • x))) =
              c • ((Function.update a r x) 0 * f (Fin.tail (Function.update a r x))) := by
          rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
          · have ht0 : ∀ z : A, Fin.tail (Function.update a 0 z) = Fin.tail a := fun z => by
              ext j
              simp [Fin.tail]
            simp [ht0, Function.update_self, Algebra.smul_mul_assoc]
          · simp only [Function.update_of_ne (Fin.succ_ne_zero r').symm]
            have ht : ∀ z : A, Fin.tail (Function.update a r'.succ z) =
                Function.update (Fin.tail a) r' z := fun z => by
              ext j
              by_cases hj : j = r' <;> simp [Fin.tail, Fin.succ_inj, hj]
            rw [ht, ht, f.map_update_smul, Algebra.mul_smul_comm]
        have hlast :
            f (Fin.init (Function.update a r (c • x))) *
                (Function.update a r (c • x)) (Fin.last n) =
              c • (f (Fin.init (Function.update a r x)) *
                (Function.update a r x) (Fin.last n)) := by
          rcases Fin.eq_castSucc_or_eq_last r with ⟨r', rfl⟩ | rfl
          · simp only [Function.update_of_ne (Fin.castSucc_lt_last r').ne.symm]
            have hi : ∀ z : A, Fin.init (Function.update a r'.castSucc z) =
                Function.update (Fin.init a) r' z := fun z => by
              ext j
              by_cases hj : j = r' <;> simp [Fin.init, Fin.castSucc_inj, hj]
            rw [hi, hi, f.map_update_smul, Algebra.smul_mul_assoc]
          · have hi : ∀ z : A, Fin.init (Function.update a (Fin.last n) z) = Fin.init a := fun z => by
              ext j
              simp [Fin.init]
            simp [hi, Function.update_self, Algebra.mul_smul_comm]
        have hmid : ∀ i : Fin n,
            f (mergeAt i (Function.update a r (c • x))) =
              c • f (mergeAt i (Function.update a r x)) := by
          intro i
          by_cases hlt : (r : ℕ) < (i : ℕ)
          · let r' : Fin n := ⟨r, by omega⟩
            have hm : ∀ z : A, mergeAt i (Function.update a r z) =
                Function.update (mergeAt i a) r' z := by
              intro z
              ext j
              by_cases hjr : j = r'
              · subst hjr
                simp [mergeAt, r', hlt, Function.update_self]
              · have hjv : (j : ℕ) ≠ (r : ℕ) := fun h => hjr (Fin.ext h)
                rw [Function.update_of_ne hjr]
                dsimp only [mergeAt]
                split_ifs with h1 h2
                · have hne : j.castSucc ≠ r := by
                    intro h; have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this
                    exact hjv this
                  rw [Function.update_of_ne hne]
                · have hne1 : i.castSucc ≠ r := by
                    intro h; have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this; omega
                  have hne2 : i.succ ≠ r := by
                    intro h; have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega
                  rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
                · have hne : j.succ ≠ r := by
                    intro h; have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega
                  rw [Function.update_of_ne hne]
            rw [hm, hm, f.map_update_smul]
          · by_cases heq1 : (r : ℕ) = (i : ℕ)
            · have hr : r = i.castSucc := Fin.ext heq1
              subst hr
              have hm : ∀ z : A, mergeAt i (Function.update a i.castSucc z) =
                  Function.update (mergeAt i a) i (z * a i.succ) := by
                intro z
                ext j
                by_cases hj : j = i
                · subst hj
                  have hne_s : j.succ ≠ j.castSucc := by
                    intro h; have := congrArg Fin.val h
                    simp only [Fin.val_succ, Fin.val_castSucc] at this; omega
                  simp [mergeAt, Function.update_self, Function.update_of_ne hne_s]
                · have hjne : (j : ℕ) ≠ (i : ℕ) := fun h => hj (Fin.ext h)
                  rw [Function.update_of_ne hj]
                  dsimp only [mergeAt]
                  rw [if_neg hjne]
                  split_ifs with h1
                  · have hne : j.castSucc ≠ i.castSucc := by
                      intro h; have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this
                      exact hjne this
                    rw [Function.update_of_ne hne]
                  · have hne : j.succ ≠ i.castSucc := by
                      intro h; have := congrArg Fin.val h
                      simp only [Fin.val_succ, Fin.val_castSucc] at this; omega
                    rw [Function.update_of_ne hne]
              rw [hm, hm, Algebra.smul_mul_assoc, f.map_update_smul]
            · by_cases heq2 : (r : ℕ) = (i : ℕ) + 1
              · have hr : r = i.succ := Fin.ext heq2
                subst hr
                have hm : ∀ z : A, mergeAt i (Function.update a i.succ z) =
                    Function.update (mergeAt i a) i (a i.castSucc * z) := by
                  intro z
                  ext j
                  by_cases hj : j = i
                  · subst hj
                    have hne_c : j.castSucc ≠ j.succ := by
                      intro h; have := congrArg Fin.val h
                      simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
                    simp [mergeAt, Function.update_self, Function.update_of_ne hne_c]
                  · have hjne : (j : ℕ) ≠ (i : ℕ) := fun h => hj (Fin.ext h)
                    rw [Function.update_of_ne hj]
                    dsimp only [mergeAt]
                    rw [if_neg hjne]
                    split_ifs with h1
                    · have hne : j.castSucc ≠ i.succ := by
                        intro h; have := congrArg Fin.val h
                        simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
                      rw [Function.update_of_ne hne]
                    · have hne : j.succ ≠ i.succ := fun h => hj (Fin.succ_inj.mp h)
                      rw [Function.update_of_ne hne]
                rw [hm, hm, Algebra.mul_smul_comm, f.map_update_smul]
              · have hr_lt := r.isLt
                let r' : Fin n := ⟨r.1 - 1, by omega⟩
                have hm : ∀ z : A, mergeAt i (Function.update a r z) =
                    Function.update (mergeAt i a) r' z := by
                  intro z
                  ext j
                  by_cases hjr : j = r'
                  · subst hjr
                    have hnot1 : ¬ (r' : ℕ) < (i : ℕ) := by dsimp [r']; omega
                    have hnot2 : (r' : ℕ) ≠ (i : ℕ) := by dsimp [r']; omega
                    have hrs : r'.succ = r := Fin.ext (by simp [r']; omega)
                    simp [mergeAt, hnot1, hnot2, hrs, Function.update_self]
                  · have hjv : (j : ℕ) ≠ (r' : ℕ) := fun h => hjr (Fin.ext h)
                    rw [Function.update_of_ne hjr]
                    dsimp only [mergeAt]
                    split_ifs with h1 h2
                    · have hne : j.castSucc ≠ r := by
                        intro h; have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this
                        omega
                      rw [Function.update_of_ne hne]
                    · have hne1 : i.castSucc ≠ r := by
                        intro h; have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this
                        omega
                      have hne2 : i.succ ≠ r := by
                        intro h; have := congrArg Fin.val h; simp only [Fin.val_succ] at this
                        omega
                      rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
                    · have hne : j.succ ≠ r := by
                        intro h; have := congrArg Fin.val h; simp only [Fin.val_succ] at this
                        dsimp [r'] at hjv; omega
                      rw [Function.update_of_ne hne]
                rw [hm, hm, f.map_update_smul]
        simp only [h0, hlast, hmid, smul_add, smul_comm c, Finset.smul_sum] }
  map_add' := by
    intro f g
    ext a
    simp only [MultilinearMap.coe_mk, add_apply, mul_add, add_mul, smul_add,
      Finset.sum_add_distrib]
    abel
  map_smul' := by
    intro c f
    ext a
    simp only [MultilinearMap.coe_mk, smul_apply, RingHom.id_apply,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_add, Finset.smul_sum, smul_comm c]

/-- Conjugation action of an algebra automorphism `φ` on `C^n(A, A)`. -/
def actCochain (k A : Type*) [CommRing k] [Ring A] [Algebra k A] {n : ℕ}
    (φ : A ≃ₐ[k] A) (f : Cochain k A n) : Cochain k A n where
  toFun a := φ (f (fun i => φ.symm (a i)))
  map_update_add' := by
    intro _ a r x y
    have hu : ∀ z : A, (fun i => φ.symm (Function.update a r z i)) =
        Function.update (fun i => φ.symm (a i)) r (φ.symm z) := by
      intro z
      ext i
      by_cases hi : i = r <;> simp [hi]
    simp [hu, map_add, f.map_update_add]
  map_update_smul' := by
    intro _ a r c x
    have hu : ∀ z : A, (fun i => φ.symm (Function.update a r z i)) =
        Function.update (fun i => φ.symm (a i)) r (φ.symm z) := by
      intro z
      ext i
      by_cases hi : i = r <;> simp [hi]
    simp [hu, map_smul, f.map_update_smul]

/-- Inner algebra automorphism `x ↦ u * x * u⁻¹` induced by `u : Aˣ`. -/
def innerAlgEquiv (k A : Type*) [CommRing k] [Ring A] [Algebra k A] (u : Aˣ) : A ≃ₐ[k] A where
  toFun x := (u : A) * x * (u⁻¹ : Aˣ)
  invFun x := (u⁻¹ : Aˣ) * x * (u : A)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_mul' x y := by simp [mul_assoc]
  map_add' x y := by simp [mul_add, add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, Algebra.smul_mul_assoc, mul_one,
      Units.mul_inv]

theorem main :
    ∀ (k A : Type*) [CommRing k] [Ring A] [Algebra k A],
      (∀ (n : ℕ) (f : Cochain k A n),
        hochschildDiff k A (n + 1) (hochschildDiff k A n f) = 0) ∧
      (∀ (n : ℕ) (φ : A ≃ₐ[k] A) (f : Cochain k A n),
        actCochain k A φ (hochschildDiff k A n f) =
          hochschildDiff k A n (actCochain k A φ f)) ∧
      (∀ (n : ℕ) (u : Aˣ) (f : Cochain k A n),
        hochschildDiff k A n f = 0 →
        match n with
        | 0 => actCochain k A (innerAlgEquiv k A u) f = f
        | m + 1 =>
          ∃ g : Cochain k A m,
            hochschildDiff k A m g = actCochain k A (innerAlgEquiv k A u) f - f) := by
  sorry

end OMA.S_mo_427559
