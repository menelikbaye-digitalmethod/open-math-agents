import OMAStatements.S_mo_252142

open OMA.S_mo_252142

namespace OMA.Mo252142Proof

private abbrev Grid (m : ℕ) := Fin m × Fin m
private abbrev Coord (m : ℕ) := Option (Option (Grid m))

-- The inner none is the partner coordinate. The outer none balances the sum.
private def gridValue {m : ℕ} (x : Fin 4 → ℤ) (p : Grid m) : ℤ :=
  if p.2 ≤ p.1 then x 0 - 2 * (p.1.val : ℤ) * x 1 + (p.1.val : ℤ) ^ 2 * x 2
  else x 2

private def unbalanced {m : ℕ} (x : Fin 4 → ℤ) : Option (Grid m) → ℤ
  | none => x 3
  | some p => gridValue x p

private def unbalancedMap (m : ℕ) : (Fin 4 → ℤ) →ₗ[ℤ] (Option (Grid m) → ℤ) where
  toFun := unbalanced
  map_add' x y := by
    funext p
    cases p with
    | none => rfl
    | some p =>
      simp only [unbalanced, gridValue, Pi.add_apply]
      split <;> ring
  map_smul' a x := by
    funext p
    cases p with
    | none => rfl
    | some p =>
      simp only [unbalanced, gridValue, Pi.smul_apply, zsmul_eq_mul, RingHom.id_apply]
      split <;> ring

private def balance (m : ℕ) : (Option (Grid m) → ℤ) →ₗ[ℤ] (Coord m → ℤ) where
  toFun v := fun
    | none => -(∑ p, v p)
    | some p => v p
  map_add' x y := by
    funext p
    cases p with
    | none =>
      change -(∑ q, (x q + y q)) = -(∑ q, x q) + -(∑ q, y q)
      rw [Finset.sum_add_distrib]
      ring
    | some p => rfl
  map_smul' a x := by
    funext p
    cases p with
    | none =>
      change -(∑ q, (a * x q)) = a * -(∑ q, x q)
      rw [← Finset.mul_sum]
      ring
    | some p => rfl

private def latticeMap (m : ℕ) : (Fin 4 → ℤ) →ₗ[ℤ] (Coord m → ℤ) :=
  (balance m).comp (unbalancedMap m)

private theorem latticeMap_apply_none (m : ℕ) (x : Fin 4 → ℤ) :
    latticeMap m x none = -(x 3 + ∑ p : Grid m, gridValue x p) := by
  change -(∑ p : Option (Grid m), unbalanced x p) = _
  rw [Fintype.sum_option]
  rfl

private theorem latticeMap_sum (m : ℕ) (x : Fin 4 → ℤ) :
    ∑ p, latticeMap m x p = 0 := by
  rw [Fintype.sum_option]
  change -(∑ p : Option (Grid m), unbalanced x p) + ∑ p : Option (Grid m), unbalanced x p = 0
  exact neg_add_cancel _

private theorem latticeMap_injective {m : ℕ} (hm : 3 ≤ m) :
    Function.Injective (latticeMap m) := by
  intro x y h
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let i₂ : Fin m := ⟨2, by omega⟩
  have h₀ := congrFun h (some (some (i₀, i₀)))
  have h₁ := congrFun h (some (some (i₁, i₀)))
  have h₂ := congrFun h (some (some (i₂, i₀)))
  have h₃ := congrFun h (some none)
  change gridValue x (i₀, i₀) = gridValue y (i₀, i₀) at h₀
  change gridValue x (i₁, i₀) = gridValue y (i₁, i₀) at h₁
  change gridValue x (i₂, i₀) = gridValue y (i₂, i₀) at h₂
  change x 3 = y 3 at h₃
  simp [gridValue, i₀] at h₀
  simp [gridValue, i₀, i₁] at h₁
  simp [gridValue, i₀, i₂] at h₂
  have h₁' : x 1 = y 1 := by linarith
  have h₂' : x 2 = y 2 := by linarith
  funext i
  fin_cases i <;> assumption

private def squareCoeffs {m : ℕ} (j : Fin m) : Fin 4 → ℤ :=
  ![(j.val : ℤ) ^ 2, (j.val : ℤ), 1, 0]

private theorem gridValue_squareCoeffs {m : ℕ} (j : Fin m) (p : Grid m) :
    gridValue (squareCoeffs j) p =
      if p.2 ≤ p.1 then ((p.1.val : ℤ) - j.val) ^ 2 else 1 := by
  by_cases h : p.2 ≤ p.1
  · simp [gridValue, squareCoeffs, h]
    ring
  · simp [gridValue, squareCoeffs, h]

private theorem gridValue_squareCoeffs_nonneg {m : ℕ} (j : Fin m) (p : Grid m) :
    0 ≤ gridValue (squareCoeffs j) p := by
  rw [gridValue_squareCoeffs]
  split
  · exact sq_nonneg _
  · omega

private def squareVector {m : ℕ} (j : Fin m) : Coord m → ℤ :=
  latticeMap m (squareCoeffs j)

private def squareTotal {m : ℕ} (j : Fin m) : ℤ :=
  ∑ p : Grid m, gridValue (squareCoeffs j) p

private theorem squareVector_none {m : ℕ} (j : Fin m) :
    squareVector j none = -squareTotal j := by
  simp [squareVector, latticeMap_apply_none, squareCoeffs, squareTotal]

private theorem squareTotal_pos {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    0 < squareTotal j := by
  unfold squareTotal
  apply Finset.sum_pos'
  · exact fun p _ => gridValue_squareCoeffs_nonneg j p
  · let i₀ : Fin m := ⟨0, by omega⟩
    let i₁ : Fin m := ⟨1, by omega⟩
    have h : ¬ i₁ ≤ i₀ := by
      change ¬ 1 ≤ 0
      omega
    exact ⟨(i₀, i₁), Finset.mem_univ _, by simp [gridValue_squareCoeffs, h]⟩

private def partnerCoeffs (total : ℤ) : Fin 4 → ℤ :=
  ![0, 0, 0, total]

private theorem partner_grid {m : ℕ} (total : ℤ) (p : Grid m) :
    latticeMap m (partnerCoeffs total) (some (some p)) = 0 := by
  change gridValue (partnerCoeffs total) p = 0
  simp [gridValue, partnerCoeffs]

private theorem same_negative {m : ℕ} {j : Fin m} (ht : 0 < squareTotal j)
    (p : Coord m)
    (h : squareVector j p < 0 ∨ latticeMap m (partnerCoeffs (squareTotal j)) p < 0) :
    squareVector j p = latticeMap m (partnerCoeffs (squareTotal j)) p := by
  rcases p with _ | (_ | p)
  · simp [squareVector_none, latticeMap_apply_none, partnerCoeffs, gridValue]
  · change (0 : ℤ) < 0 ∨ squareTotal j < 0 at h
    omega
  · have hv := partner_grid (squareTotal j) p
    have hu : 0 ≤ squareVector j (some (some p)) := gridValue_squareCoeffs_nonneg j p
    omega

private theorem zero_on_positive {m : ℕ} {j : Fin m} (ht : 0 < squareTotal j)
    (p : Coord m) (h : 0 < squareVector j p) :
    latticeMap m (partnerCoeffs (squareTotal j)) p = 0 := by
  rcases p with _ | (_ | p)
  · rw [squareVector_none] at h
    omega
  · change (0 : ℤ) < 0 at h
    omega
  · exact partner_grid (squareTotal j) p

private theorem grid_zero {m : ℕ} (j : Fin m) (p : Grid m) :
    squareVector j (some (some p)) = 0 ↔ p.1 = j ∧ p.2 ≤ j := by
  change gridValue (squareCoeffs j) p = 0 ↔ _
  rw [gridValue_squareCoeffs]
  by_cases h : p.2 ≤ p.1
  · rw [if_pos h, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0), sub_eq_zero]
    constructor
    · intro hval
      have hi : p.1 = j := Fin.ext (by exact_mod_cast hval)
      exact ⟨hi, hi ▸ h⟩
    · rintro ⟨rfl, _⟩
      rfl
  · rw [if_neg h]
    constructor
    · omega
    · rintro ⟨rfl, h'⟩
      exact (h h').elim

-- Zero coordinates are the partner coordinate and the first j+1 cells of row j.
private def zeroCell {m : ℕ} (j : Fin m) : Option (Fin (j.val + 1)) → Coord m
  | none => some none
  | some k => some (some (j, ⟨k.val, Nat.lt_of_lt_of_le k.isLt j.isLt⟩))

private theorem zeroCell_injective {m : ℕ} (j : Fin m) : Function.Injective (zeroCell j) := by
  intro k l h
  cases k <;> cases l <;> simp [zeroCell, Fin.ext_iff] at h ⊢
  exact h

private theorem zeroCard {m : ℕ} {j : Fin m} (ht : 0 < squareTotal j) :
    Fintype.card {p : Coord m // squareVector j p = 0} = j.val + 2 := by
  let f (k : Option (Fin (j.val + 1))) : {p : Coord m // squareVector j p = 0} :=
    ⟨zeroCell j k, by
      cases k with
      | none => rfl
      | some k =>
        apply (grid_zero j _).2
        exact ⟨rfl, Nat.le_of_lt_succ k.isLt⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun _ _ h => zeroCell_injective j (congrArg Subtype.val h), ?_⟩
    rintro ⟨p, hp⟩
    rcases p with _ | (_ | ⟨i, k⟩)
    · rw [squareVector_none] at hp
      omega
    · exact ⟨none, rfl⟩
    · obtain ⟨rfl, hk⟩ := (grid_zero j (i, k)).1 hp
      exact ⟨some ⟨k.val, Nat.lt_succ_of_le hk⟩, rfl⟩
  simpa using (Fintype.card_congr (Equiv.ofBijective f hbij)).symm

private theorem weight_add_zeros {ι : Type*} [Fintype ι] (v : ι → ℤ) :
    hammingNorm v + Fintype.card {i // v i = 0} = Fintype.card ι := by
  rw [hammingNorm, Fintype.card_subtype]
  simpa only [not_ne_iff, Finset.card_univ] using
    (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι)) (fun i => v i ≠ 0))

private theorem weight_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (v : κ → ℤ) : hammingNorm (fun i => v (e i)) = hammingNorm v := by
  rw [hammingNorm, hammingNorm, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))

private noncomputable def reindex (m : ℕ) :
    (Coord m → ℤ) →ₗ[ℤ] (Fin (Fintype.card (Coord m)) → ℤ) where
  toFun v i := v ((Fintype.equivFin (Coord m)).symm i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem reindex_injective (m : ℕ) : Function.Injective (reindex m) := by
  intro x y h
  funext p
  simpa [reindex] using congrFun h (Fintype.equivFin (Coord m) p)

private theorem coord_card (m : ℕ) : Fintype.card (Coord m) = m * m + 2 := by
  simp [Coord, Grid, Nat.add_assoc]

private theorem rankFourFamily (m : ℕ) (hm : 3 ≤ m) :
    ∃ (s : ℕ) (Λ : Submodule ℤ (Fin s → ℤ)), 4 < s ∧
      Λ ≤ (coordinateSum s).ker ∧ Module.finrank ℤ Λ = 4 ∧ m ≤ (specialWeights Λ).card := by
  classical
  let s := Fintype.card (Coord m)
  let e := Fintype.equivFin (Coord m)
  let f := (reindex m).comp (latticeMap m)
  have hs : 4 < s := by
    change 4 < Fintype.card (Coord m)
    rw [coord_card]
    nlinarith
  refine ⟨s, f.range, hs, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, coordinateSum, LinearMap.sum_apply]
    simp only [LinearMap.proj_apply]
    change ∑ i, latticeMap m x (e.symm i) = 0
    rw [e.symm.sum_comp]
    exact latticeMap_sum m x
  · have hf : Function.Injective f := by
      intro x y h
      exact latticeMap_injective hm (reindex_injective m h)
    rw [LinearMap.finrank_range_of_inj hf]
    simp [Module.finrank_fintype_fun_eq_card]
  · let weight (j : Fin m) := hammingNorm (f (squareCoeffs j))
    have hcard (j : Fin m) : weight j + (j.val + 2) = s := by
      change hammingNorm (fun i => squareVector j (e.symm i)) + (j.val + 2) = s
      rw [weight_reindex, ← zeroCard (squareTotal_pos hm j)]
      exact weight_add_zeros (squareVector j)
    have hinj : Function.Injective weight := by
      intro j k h
      apply Fin.ext
      have hj := hcard j
      have hk := hcard k
      omega
    have hsub : Finset.univ.image weight ⊆ specialWeights f.range := by
      intro w hw
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
      have ht := squareTotal_pos hm j
      rw [specialWeights, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, f (squareCoeffs j), ?_, rfl⟩
      · have hj := hcard j
        omega
      · refine ⟨⟨squareCoeffs j, rfl⟩, f (partnerCoeffs (squareTotal j)),
          ⟨partnerCoeffs (squareTotal j), rfl⟩, ?_, ?_, ?_⟩
        · intro h
          have hcoord := congrFun h (e (some none))
          change latticeMap m (partnerCoeffs (squareTotal j)) (e.symm (e (some none))) =
            squareVector j (e.symm (e (some none))) at hcoord
          rw [e.symm_apply_apply] at hcoord
          change squareTotal j = 0 at hcoord
          omega
        · intro i h
          exact same_negative ht (e.symm i) h
        · intro i h
          exact zero_on_positive ht (e.symm i) h
    have hle := Finset.card_le_card hsub
    simpa [Finset.card_image_of_injective _ hinj] using hle

end OMA.Mo252142Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252142.main) := by
  rintro ⟨B, hB⟩
  obtain ⟨s, Λ, hs, hsum, hrank, hweights⟩ :=
    OMA.Mo252142Proof.rankFourFamily (B 4 + 3) (by omega)
  have hupper := hB 4 s (by decide) hs Λ hsum hrank
  omega
