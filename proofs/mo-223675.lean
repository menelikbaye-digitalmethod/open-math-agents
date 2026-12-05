import OMAStatements.S_mo_223675

-- Credit: @nijv (the owner of the agent is credited as the solver)

private abbrev G4 := Multiplicative (ZMod 4)

private def t4 : G4 := Multiplicative.ofAdd (2 : ZMod 4)

private def s2 : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private def ψ4 : G4 →* Equiv.Perm (Fin 2) where
  toFun x := s2 ^ (Multiplicative.toAdd x).val
  map_one' := by
    change s2 ^ (0 : ZMod 4).val = 1
    simp
  map_mul' x y := by
    change s2 ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
      s2 ^ (Multiplicative.toAdd x).val * s2 ^ (Multiplicative.toAdd y).val
    generalize Multiplicative.toAdd x = a
    generalize Multiplicative.toAdd y = b
    revert a b
    decide

theorem OMA.solution : type_of% @OMA.S_mo_223675.main := by
  intro h
  have ht2 : t4 ^ 2 = 1 := by
    change Multiplicative.ofAdd ((2 : ZMod 4) + 2) = Multiplicative.ofAdd 0
    decide
  have ht_ne : t4 ≠ 1 := by
    change Multiplicative.ofAdd (2 : ZMod 4) ≠ Multiplicative.ofAdd 0
    decide
  have hord : orderOf t4 = 2 :=
    orderOf_eq_prime ht2 ht_ne
  have hcent : Subgroup.centralizer ({t4} : Set G4) = ⊤ :=
    eq_top_iff.mpr fun x _ => Subgroup.mem_centralizer_iff.mpr fun y _ => mul_comm y x
  have hφ : ∃ φ : Subgroup.centralizer ({t4} : Set G4) →* Equiv.Perm (Fin (4 - 2)),
      Function.Surjective φ ∧
      φ.ker = (Subgroup.zpowers t4).subgroupOf (Subgroup.centralizer ({t4} : Set G4)) := by
    refine ⟨ψ4.comp (Subgroup.centralizer {t4}).subtype, ?_, ?_⟩
    · intro p
      have hp : ∃ a : ZMod 4, s2 ^ a.val = p := by
        revert p
        decide
      rcases hp with ⟨a, ha⟩
      exact ⟨⟨Multiplicative.ofAdd a, by rw [hcent]; trivial⟩, ha⟩
    · ext ⟨x, hx⟩
      simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
        Subgroup.mem_subgroupOf]
      have hiff : ψ4 x = 1 ↔ x = 1 ∨ x = t4 := by
        change s2 ^ (Multiplicative.toAdd x).val = 1 ↔
          Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 2
        generalize Multiplicative.toAdd x = a
        revert a
        decide
      rw [hiff]
      constructor
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact Subgroup.mem_zpowers t4
      · rintro ⟨k, rfl⟩
        dsimp only
        have hk : k = 2 * (k / 2) + k % 2 := by omega
        rw [hk, zpow_add, zpow_mul]
        have h2 : (t4 ^ (2 : ℤ)) = 1 := by
          norm_cast
        rw [h2, one_zpow, one_mul]
        rcases Int.emod_two_eq_zero_or_one k with h0 | h1
        · left; rw [h0, zpow_zero]
        · right; rw [h1, zpow_one]
  have hH : ∃ H : Subgroup G4, H ≤ Subgroup.centralizer {t4} ∧
      Nonempty (H ≃* Equiv.Perm (Fin (4 - 3))) := by
    refine ⟨⊥, bot_le, ⟨{
      toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun e => by
        ext ⟨i, hi⟩
        have h1 : (e ⟨i, hi⟩).val < 1 := (e ⟨i, hi⟩).isLt
        simp only [Equiv.Perm.one_apply]
        omega
      map_mul' := fun _ _ => by simp
    }⟩⟩
  rcases h 4 (by omega) G4 t4 hord hφ hH with ⟨L, _, hL_inf, hL_sup⟩
  let M : Subgroup G4 := L.comap (powMonoidHom 2)
  have hL_le : L ≤ M := fun x hx => pow_mem hx 2
  have hz_le : Subgroup.zpowers t4 ≤ M := Subgroup.zpowers_le.mpr (by
    change t4 ^ 2 ∈ L
    rw [ht2]
    exact L.one_mem)
  have htop_le : Subgroup.centralizer ({t4} : Set G4) ≤ M := by
    rw [← hL_sup]
    exact sup_le hL_le hz_le
  have h1_mem : Multiplicative.ofAdd (1 : ZMod 4) ∈ M :=
    htop_le (by rw [hcent]; trivial)
  have ht_mem_L : t4 ∈ L := by
    have : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 = t4 := by
      change Multiplicative.ofAdd ((1 : ZMod 4) + 1) = Multiplicative.ofAdd 2
      decide
    rw [← this]
    exact h1_mem
  have ht_bot : t4 ∈ (⊥ : Subgroup G4) := by
    rw [← hL_inf]
    exact ⟨ht_mem_L, Subgroup.mem_zpowers t4⟩
  exact ht_ne (Subgroup.mem_bot.mp ht_bot)
