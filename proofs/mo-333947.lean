import OMAStatements.S_mo_333947

namespace OMA.X_mo_333947

/-- The discrete group `S_3 × ℤ`: countable, infinite and non-abelian. -/
def HH : Type := Equiv.Perm (Fin 3) × Multiplicative ℤ

instance : Group HH := inferInstanceAs (Group (Equiv.Perm (Fin 3) × Multiplicative ℤ))
instance : TopologicalSpace HH := ⊥
instance : DiscreteTopology HH := ⟨rfl⟩
instance : Countable HH := inferInstanceAs (Countable (Equiv.Perm (Fin 3) × Multiplicative ℤ))
instance : Infinite HH := inferInstanceAs (Infinite (Equiv.Perm (Fin 3) × Multiplicative ℤ))

/-- The countable power `(S_3 × ℤ)^ℕ` with the product topology. -/
abbrev GG : Type := ℕ → HH

theorem polishH : PolishSpace HH := inferInstance

theorem polish : PolishSpace GG := by
  have := polishH
  infer_instance

theorem nonab : ¬ ∀ a b : GG, a * b = b * a := by
  intro h
  have := congrArg (fun x : GG => (x 0).1) (h (fun _ => ((Equiv.swap 0 1 : Equiv.Perm (Fin 3)), 1))
    (fun _ => ((Equiv.swap 1 2 : Equiv.Perm (Fin 3)), 1)))
  revert this
  decide

/-- Every neighbourhood of `1` in the product contains the whole factor at some coordinate. -/
theorem factor_sub (U : Set GG) (hU : U ∈ nhds (1 : GG)) :
    ∃ j : ℕ, ∀ h : HH, Pi.mulSingle j h ∈ U := by
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨I, hI, t, ht, hsub⟩ := hU
  obtain ⟨j, -, hj⟩ := ((Set.infinite_univ (α := ℕ)).sdiff hI).nonempty
  refine ⟨j, fun h => hsub ?_⟩
  intro i hi
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  rw [Pi.mulSingle_eq_of_ne hij]
  exact mem_of_mem_nhds (ht i)

theorem not_lc : ¬ LocallyCompactSpace GG := by
  intro hlc
  obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds (1 : GG)
  obtain ⟨j, hj⟩ := factor_sub K hK
  have hfin : ((fun x : GG => x j) '' K).Finite :=
    (hKc.image (continuous_apply j)).finite_of_discrete
  have huniv : ((fun x : GG => x j) '' K) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro h
    exact ⟨Pi.mulSingle j h, hj h, by simp⟩
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

/-- The truncations `Fin n → HH`. -/
def AA (n : ℕ) : Type := Fin n → HH

instance (n : ℕ) : Group (AA n) := inferInstanceAs (Group (Fin n → HH))
instance (n : ℕ) : TopologicalSpace (AA n) := ⊥
instance (n : ℕ) : DiscreteTopology (AA n) := ⟨rfl⟩

/-- Restriction maps of the inverse system. -/
def res (i j : ℕ) (h : i ≤ j) : AA j →* AA i where
  toFun x k := x (Fin.castLE h k)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Truncation to the first `n` coordinates. -/
def trunc (n : ℕ) : GG → AA n := fun x k => x k.val

theorem cont_trunc (n : ℕ) : Continuous (trunc n) := by
  rw [continuous_discrete_rng]
  intro b
  have hset : (trunc n ⁻¹' {b}) =
      ⋂ k : Fin n, (fun x : GG => x k.val) ⁻¹' {b k} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
    exact funext_iff (f := trunc n x) (g := b)
  rw [hset]
  exact isOpen_iInter_of_finite fun k => (continuous_apply _).isOpen_preimage _ (isOpen_discrete _)

theorem prodisc : OMA.S_mo_333947.ProDiscrete GG := by
  refine ⟨ℕ, inferInstance, inferInstance, inferInstance, AA, inferInstance, res,
    fun i x => rfl, fun i j k hij hjk x => rfl, ?_⟩
  let e : GG ≃* OMA.S_mo_333947.invLimit AA res :=
    { toFun := fun x => ⟨fun n => trunc n x, fun i j h => rfl⟩
      invFun := fun y k => y.1 (k + 1) ⟨k, Nat.lt_succ_self k⟩
      left_inv := fun x => rfl
      right_inv := fun y => by
        apply Subtype.ext
        funext n k
        have hy := congrFun (y.2 (k.val + 1) n k.isLt) ⟨k.val, Nat.lt_succ_self _⟩
        exact hy.symm
      map_mul' := fun x y => rfl }
  refine ⟨e, ?_, ?_⟩
  · show Continuous fun x : GG =>
      (⟨fun n => trunc n x, fun i j h => rfl⟩ : OMA.S_mo_333947.invLimit AA res)
    exact (continuous_pi cont_trunc).subtype_mk _
  · show Continuous fun (y : OMA.S_mo_333947.invLimit AA res) (k : ℕ) =>
      y.1 (k + 1) ⟨k, Nat.lt_succ_self k⟩
    apply continuous_pi
    intro k
    exact (continuous_of_discreteTopology (f := fun z : AA (k + 1) => z ⟨k, Nat.lt_succ_self k⟩)).comp
      ((continuous_apply (k + 1)).comp continuous_subtype_val)

end OMA.X_mo_333947

open OMA.X_mo_333947 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333947.main) := by
  intro hmain
  obtain ⟨U, hU, hsub⟩ := hmain GG polish not_lc nonab prodisc
  obtain ⟨j, hj⟩ := factor_sub U hU
  obtain ⟨x, hx⟩ := exists_ne (1 : HH)
  have hle : ((MonoidHom.mulSingle (fun _ : ℕ => HH) j).range : Set GG) ⊆ U := by
    rintro _ ⟨h, rfl⟩
    exact hj h
  have hbot := hsub _ hle
  have hmem : Pi.mulSingle j x ∈ (MonoidHom.mulSingle (fun _ : ℕ => HH) j).range := ⟨x, rfl⟩
  rw [hbot, Subgroup.mem_bot] at hmem
  exact hx (Pi.mulSingle_eq_one_iff.1 hmem)
