import OMAStatements.S_mo_285694

/-!
Proof of MathOverflow 285694:
Number of unrestricted C-edge-colorings of an unlabeled complete graph K_n,
via Burnside's lemma and cycle-orbit decomposition of unordered pairs.
-/

namespace OMA.P_mo_285694

open OMA.S_mo_285694
open Classical

private instance edgeMulAction (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (Edge n) where
  smul := edgeAct
  one_smul e := by
    apply Subtype.ext
    change Sym2.map (⇑(1 : Equiv.Perm (Fin n))) e.1 = e.1
    simp
  mul_smul σ τ e := by
    apply Subtype.ext
    change Sym2.map (⇑(σ * τ)) e.1 = Sym2.map (⇑σ) (Sym2.map (⇑τ) e.1)
    simp [Equiv.Perm.coe_mul, Sym2.map_map]

private lemma orbitRel_edge_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (e₁ e₂ : Edge n) :
    MulAction.orbitRel (Subgroup.zpowers σ) (Edge n) e₁ e₂ ↔
      ∃ k : ℤ, edgeAct (σ ^ k) e₁ = e₂ := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g, m, hm⟩, hg⟩
    refine ⟨-m, ?_⟩
    rw [← hg]
    change edgeAct (σ ^ (-m)) (edgeAct g e₂) = e₂
    rw [← hm]
    apply Subtype.ext
    simp only [edgeAct, Sym2.map_map]
    have hmul : (⇑(σ ^ (-m)) : Fin n → Fin n) ∘ ⇑(σ ^ m) = id := by
      ext x
      rw [Function.comp_apply, ← Equiv.Perm.mul_apply, ← zpow_add]
      simp
    rw [hmul]
    simp
  · rintro ⟨m, rfl⟩
    refine ⟨⟨σ ^ (-m), -m, rfl⟩, ?_⟩
    change edgeAct (σ ^ (-m)) (edgeAct (σ ^ m) e₁) = e₁
    apply Subtype.ext
    simp only [edgeAct, Sym2.map_map]
    have hmul : (⇑(σ ^ (-m)) : Fin n → Fin n) ∘ ⇑(σ ^ m) = id := by
      ext x
      rw [Function.comp_apply, ← Equiv.Perm.mul_apply, ← zpow_add]
      simp
    rw [hmul]
    simp

private lemma card_fixedBy_coloring (n C : ℕ) (σ : Equiv.Perm (Fin n)) :
    Fintype.card (MulAction.fixedBy (Edge n → Fin C) σ) =
      C ^ Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) (Edge n))) := by
  have edgeAct_mul : ∀ (a b : Equiv.Perm (Fin n)) (e : Edge n),
      edgeAct (a * b) e = edgeAct a (edgeAct b e) := by
    intro a b e
    apply Subtype.ext
    simp [edgeAct, Equiv.Perm.coe_mul, Sym2.map_map]
  have hfix : ∀ f : Edge n → Fin C,
      f ∈ MulAction.fixedBy (Edge n → Fin C) σ ↔
        ∀ e₁ e₂ : Edge n, MulAction.orbitRel (Subgroup.zpowers σ) (Edge n) e₁ e₂ → f e₁ = f e₂ := by
    intro f
    rw [MulAction.mem_fixedBy]
    constructor
    · intro h e₁ e₂ hrel
      rw [orbitRel_edge_iff] at hrel
      rcases hrel with ⟨k, rfl⟩
      have hstep : ∀ e : Edge n, f (edgeAct σ e) = f e := by
        intro e
        have h1 := congrFun h (edgeAct σ e)
        have hact : edgeAct σ⁻¹ (edgeAct σ e) = e := by
          apply Subtype.ext
          simp [edgeAct, Sym2.map_map]
        change f (edgeAct σ⁻¹ (edgeAct σ e)) = f (edgeAct σ e) at h1
        rw [hact] at h1
        exact h1.symm
      have hstep_inv : ∀ e : Edge n, f (edgeAct σ⁻¹ e) = f e := fun e => congrFun h e
      induction k using Int.induction_on generalizing e₁ with
      | zero =>
        change f e₁ = f (edgeAct 1 e₁)
        rw [show edgeAct 1 e₁ = e₁ by apply Subtype.ext; simp [edgeAct]]
      | succ k ih =>
        rw [zpow_add, zpow_one, edgeAct_mul]
        exact (hstep e₁).symm.trans (ih (edgeAct σ e₁))
      | pred k ih =>
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, edgeAct_mul]
        exact (hstep_inv e₁).symm.trans (ih (edgeAct σ⁻¹ e₁))
    · intro h
      funext e
      change f (edgeAct σ⁻¹ e) = f e
      refine h _ _ ?_
      rw [orbitRel_edge_iff]
      exact ⟨1, by
        apply Subtype.ext
        simp [edgeAct, Sym2.map_map]⟩
  let eEquiv : MulAction.fixedBy (Edge n → Fin C) σ ≃
      (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) (Edge n)) → Fin C) :=
    { toFun := fun f q => Quotient.liftOn q f.1 (fun _ _ hrel => (hfix f.1).mp f.2 _ _ hrel)
      invFun := fun g => ⟨fun e => g ⟦e⟧, (hfix _).mpr fun _ _ hrel =>
        congrArg g (Quotient.sound hrel)⟩
      left_inv := fun f => Subtype.ext rfl
      right_inv := fun g => funext fun q => Quotient.inductionOn q fun _ => rfl }
  rw [Fintype.card_congr eEquiv, Fintype.card_fun, Fintype.card_fin]

private abbrev VertOrb {n : ℕ} (σ : Equiv.Perm (Fin n)) : Type :=
  Quotient (MulAction.orbitRel (Subgroup.zpowers σ) (Fin n))

private noncomputable def orbLen {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : VertOrb σ) : ℕ :=
  Fintype.card {x : Fin n // (⟦x⟧ : VertOrb σ) = o}

private lemma orbitRel_fin_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n) :
    MulAction.orbitRel (Subgroup.zpowers σ) (Fin n) x y ↔ σ.SameCycle x y := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g, m, hm⟩, hg⟩
    refine ⟨-m, ?_⟩
    rw [← hg]
    change (σ ^ (-m)) (g y) = y
    rw [← hm, ← Equiv.Perm.mul_apply, ← zpow_add]
    simp
  · rintro ⟨m, rfl⟩
    refine ⟨⟨σ ^ (-m), -m, rfl⟩, ?_⟩
    change (σ ^ (-m)) ((σ ^ m) x) = x
    rw [← Equiv.Perm.mul_apply, ← zpow_add]
    simp

private lemma orbLen_pos {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : VertOrb σ) :
    0 < orbLen σ o := by
  have : Nonempty {x : Fin n // (⟦x⟧ : VertOrb σ) = o} := ⟨⟨Quotient.out o, Quotient.out_eq o⟩⟩
  exact Fintype.card_pos

private lemma orbLen_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : VertOrb σ) :
    orbLen σ o ≤ n := by
  simpa [orbLen] using Fintype.card_subtype_le (fun x : Fin n => (⟦x⟧ : VertOrb σ) = o)

private lemma orbLen_eq_one_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    orbLen σ (⟦x⟧ : VertOrb σ) = 1 ↔ σ x = x := by
  constructor
  · intro h
    have hsub : Subsingleton {y : Fin n // (⟦y⟧ : VertOrb σ) = ⟦x⟧} :=
      Fintype.card_le_one_iff_subsingleton.mp (by simpa [orbLen] using h.le)
    have hx : (⟦σ x⟧ : VertOrb σ) = ⟦x⟧ :=
      (Quotient.sound ((orbitRel_fin_iff σ x (σ x)).mpr ⟨1, by simp⟩)).symm
    have heq : (⟨σ x, hx⟩ : {y : Fin n // (⟦y⟧ : VertOrb σ) = ⟦x⟧}) = ⟨x, rfl⟩ :=
      Subsingleton.elim _ _
    exact congrArg Subtype.val heq
  · intro hfix
    have hfix_zpow : ∀ m : ℤ, (σ ^ m) x = x := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ k ih => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hfix, ih]
      | pred k ih =>
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
          Equiv.Perm.inv_eq_iff_eq.mpr hfix.symm, ih]
    have heq : ∀ y : {y : Fin n // (⟦y⟧ : VertOrb σ) = ⟦x⟧}, y = ⟨x, rfl⟩ := by
      rintro ⟨y, hy⟩
      have hsc := (orbitRel_fin_iff σ y x).mp (Quotient.exact hy)
      rcases hsc.symm with ⟨m, rfl⟩
      exact Subtype.ext (hfix_zpow m)
    rw [orbLen]
    convert Fintype.card_eq_one_iff.mpr ⟨⟨x, rfl⟩, heq⟩

private lemma mem_orbit_iff_mem_cycleOf_support {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : Fin n) (hx : σ x ≠ x) (y : Fin n) :
    (⟦y⟧ : VertOrb σ) = ⟦x⟧ ↔ y ∈ (σ.cycleOf x).support := by
  rw [Equiv.Perm.mem_support_cycleOf_iff]
  constructor
  · intro hy
    exact ⟨(orbitRel_fin_iff σ x y).mp (Quotient.exact hy.symm), Equiv.Perm.mem_support.mpr hx⟩
  · rintro ⟨hsc, _⟩
    exact Quotient.sound ((orbitRel_fin_iff σ y x).mpr hsc.symm)

private lemma orbLen_count {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) (hk : 1 ≤ k) :
    (Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = k)).card =
      if k = 1 then Fintype.card {x : Fin n // σ x = x} else σ.cycleType.count k := by
  classical
  split_ifs with hk1
  · subst hk1
    let e : {o : VertOrb σ // orbLen σ o = 1} ≃ {x : Fin n // σ x = x} :=
      { toFun := fun o => ⟨Quotient.out o.1,
          (orbLen_eq_one_iff σ (Quotient.out o.1)).mp (by rw [Quotient.out_eq]; exact o.2)⟩
        invFun := fun x => ⟨⟦x.1⟧, (orbLen_eq_one_iff σ x.1).mpr x.2⟩
        left_inv := fun o => Subtype.ext (Quotient.out_eq o.1)
        right_inv := fun x => by
          apply Subtype.ext
          dsimp
          have hx : (⟦Quotient.out (⟦x.1⟧ : VertOrb σ)⟧ : VertOrb σ) = ⟦x.1⟧ := Quotient.out_eq _
          have h1 : orbLen σ (⟦x.1⟧ : VertOrb σ) = 1 := (orbLen_eq_one_iff σ x.1).mpr x.2
          have hsub : Subsingleton {y : Fin n // (⟦y⟧ : VertOrb σ) = ⟦x.1⟧} :=
            Fintype.card_le_one_iff_subsingleton.mp (by simpa [orbLen] using h1.le)
          have heq : (⟨Quotient.out (⟦x.1⟧ : VertOrb σ), hx⟩ :
              {y : Fin n // (⟦y⟧ : VertOrb σ) = ⟦x.1⟧}) = ⟨x.1, rfl⟩ :=
            @Subsingleton.elim _ hsub _ _
          exact congrArg Subtype.val heq }
    rw [← Fintype.card_coe]
    exact Fintype.card_congr ((Equiv.subtypeEquivRight (by simp)).trans e)
  · have hk2 : 2 ≤ k := by omega
    rw [Equiv.Perm.cycleType_def]
    have hcount : (Multiset.map (Finset.card ∘ Equiv.Perm.support) σ.cycleFactorsFinset.val).count k =
        (σ.cycleFactorsFinset.filter (fun p => p.support.card = k)).card := by
      rw [← Finset.card_val, Finset.filter_val]
      induction σ.cycleFactorsFinset.val using Multiset.induction_on with
      | empty => simp
      | cons p s ih =>
        have ih' : Multiset.count k (Multiset.map (fun x : Equiv.Perm (Fin n) => x.support.card) s) =
            (Multiset.filter (fun p => p.support.card = k) s).card := ih
        simp only [Multiset.map_cons, Function.comp_apply, Multiset.filter_cons]
        by_cases hp : p.support.card = k
        · simp [hp, ih']
        · simp [hp, Ne.symm hp, ih']
    have hbij : {o : VertOrb σ // orbLen σ o = k} ≃
        {p : Equiv.Perm (Fin n) // p ∈ σ.cycleFactorsFinset ∧ p.support.card = k} :=
      { toFun := fun o => by
          have hx_ne : σ (Quotient.out o.1) ≠ Quotient.out o.1 := by
            intro hfix
            have h1 := (orbLen_eq_one_iff σ (Quotient.out o.1)).mpr hfix
            rw [Quotient.out_eq] at h1
            omega
          refine ⟨σ.cycleOf (Quotient.out o.1),
            Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hx_ne), ?_⟩
          have heq : Finset.univ.filter (fun y : Fin n => (⟦y⟧ : VertOrb σ) = o.1) =
              (σ.cycleOf (Quotient.out o.1)).support := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            conv_lhs => rw [← Quotient.out_eq o.1]
            exact mem_orbit_iff_mem_cycleOf_support σ (Quotient.out o.1) hx_ne y
          rw [← heq]
          simpa [orbLen, Fintype.card_subtype] using o.2
        invFun := fun p => by
          have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp p.2.1).1
          let x₀ := Classical.choose hcyc.nonempty_support
          have hx₀ : x₀ ∈ p.1.support := Classical.choose_spec hcyc.nonempty_support
          have hp_eq : p.1 = σ.cycleOf x₀ :=
            (Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ p.1 p.2.1 x₀).mpr hx₀
          have hx₀_ne : σ x₀ ≠ x₀ := by
            rw [← Equiv.Perm.mem_support]
            exact Equiv.Perm.mem_cycleFactorsFinset_support_le p.2.1 hx₀
          refine ⟨⟦x₀⟧, ?_⟩
          have heq : Finset.univ.filter (fun y : Fin n => (⟦y⟧ : VertOrb σ) = ⟦x₀⟧) = p.1.support := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [mem_orbit_iff_mem_cycleOf_support σ x₀ hx₀_ne y, ← hp_eq]
          rw [orbLen, Fintype.card_subtype, heq]
          exact p.2.2
        left_inv := fun o => by
          apply Subtype.ext
          dsimp
          have hx_ne : σ (Quotient.out o.1) ≠ Quotient.out o.1 := by
            intro hfix
            have h1 := (orbLen_eq_one_iff σ (Quotient.out o.1)).mpr hfix
            rw [Quotient.out_eq] at h1
            omega
          set p := σ.cycleOf (Quotient.out o.1)
          have hp_mem : p ∈ σ.cycleFactorsFinset :=
            Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hx_ne)
          have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hp_mem).1
          let x₀ := Classical.choose hcyc.nonempty_support
          have hx₀ : x₀ ∈ p.support := Classical.choose_spec hcyc.nonempty_support
          exact ((mem_orbit_iff_mem_cycleOf_support σ (Quotient.out o.1) hx_ne x₀).mpr hx₀).trans
            (Quotient.out_eq o.1)
        right_inv := fun p => by
          apply Subtype.ext
          dsimp
          have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp p.2.1).1
          let x₀ := Classical.choose hcyc.nonempty_support
          have hx₀ : x₀ ∈ p.1.support := Classical.choose_spec hcyc.nonempty_support
          have hp_eq : p.1 = σ.cycleOf x₀ :=
            (Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ p.1 p.2.1 x₀).mpr hx₀
          have hmem : Quotient.out (⟦x₀⟧ : VertOrb σ) ∈ p.1.support := by
            have hx₀_ne : σ x₀ ≠ x₀ :=
              Equiv.Perm.mem_support.mp (Equiv.Perm.mem_cycleFactorsFinset_support_le p.2.1 hx₀)
            rw [hp_eq, ← mem_orbit_iff_mem_cycleOf_support σ x₀ hx₀_ne]
            exact Quotient.out_eq _
          exact ((Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ p.1 p.2.1 _).mpr hmem).symm }
    rw [hcount]
    rw [← Fintype.card_coe (Finset.univ.filter _), ← Fintype.card_coe (σ.cycleFactorsFinset.filter _)]
    have e1 : {o : VertOrb σ // o ∈ Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = k)} ≃
        {o : VertOrb σ // orbLen σ o = k} :=
      Equiv.subtypeEquivRight (by simp)
    have e2 : {p : Equiv.Perm (Fin n) //
          p ∈ σ.cycleFactorsFinset.filter (fun p => p.support.card = k)} ≃
        {p : Equiv.Perm (Fin n) // p ∈ σ.cycleFactorsFinset ∧ p.support.card = k} :=
      Equiv.subtypeEquivRight (by simp)
    exact Fintype.card_congr (e1.trans (hbij.trans e2.symm))


private lemma orb_equiv_zmod {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : VertOrb σ) :
    ∃ e : ZMod (orbLen σ o) ≃ {x : Fin n // (⟦x⟧ : VertOrb σ) = o},
      ∀ (a : ZMod (orbLen σ o)) (k : ℤ), (e (a + (k : ZMod (orbLen σ o)))).1 = (σ ^ k) (e a).1 := by
  classical
  let x₀ : Fin n := Quotient.out o
  have hx₀ : (⟦x₀⟧ : VertOrb σ) = o := Quotient.out_eq o
  let S : Set ℕ := {m : ℕ | 0 < m ∧ (σ ^ m) x₀ = x₀}
  have hS_ne : S.Nonempty := by
    have hnot : ¬ Function.Injective (fun m : ℕ => (σ ^ m) x₀) :=
      not_injective_infinite_finite _
    rw [Function.Injective] at hnot
    push Not at hnot
    rcases hnot with ⟨i, j, hij, hne⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
      have heq : (σ ^ j) x₀ = (σ ^ (i + (j - i))) x₀ := by rw [Nat.add_sub_of_le hlt.le]
      rw [heq, pow_add, Equiv.Perm.mul_apply] at hij
      exact (σ ^ i).injective hij.symm
    · refine ⟨i - j, Nat.sub_pos_of_lt hgt, ?_⟩
      have heq : (σ ^ i) x₀ = (σ ^ (j + (i - j))) x₀ := by rw [Nat.add_sub_of_le hgt.le]
      rw [heq, pow_add, Equiv.Perm.mul_apply] at hij
      exact (σ ^ j).injective hij
  let m := Nat.find hS_ne
  have hm_pos : 0 < m := (Nat.find_spec hS_ne).1
  have hm_pow : (σ ^ m) x₀ = x₀ := (Nat.find_spec hS_ne).2
  have hm_min : ∀ k, 0 < k → k < m → (σ ^ k) x₀ ≠ x₀ :=
    fun k hk hlt heq => Nat.find_min hS_ne hlt ⟨hk, heq⟩
  have hmem : ∀ k : ℕ, (⟦(σ ^ k) x₀⟧ : VertOrb σ) = o := by
    intro k
    rw [← hx₀]
    refine Quotient.sound ((orbitRel_fin_iff σ _ _).mpr ⟨-(k : ℤ), ?_⟩)
    rw [zpow_neg, zpow_natCast]
    exact (σ ^ k).symm_apply_apply x₀
  have hzpow_mod : ∀ k : ℤ, (σ ^ k) x₀ = (σ ^ (k % (m : ℤ)).toNat) x₀ := by
    intro k
    have hm0 : (0 : ℤ) < m := Int.natCast_pos.mpr hm_pos
    have hmod_nonneg : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k hm0.ne'
    have hpow_m : ∀ q : ℤ, (σ ^ ((m : ℤ) * q)) x₀ = x₀ := by
      intro q
      rw [zpow_mul]
      have hz : (σ ^ (m : ℤ)) x₀ = x₀ := by simpa using hm_pow
      induction q using Int.induction_on with
      | zero => simp
      | succ t ih => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hz, ih]
      | pred t ih =>
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
          Equiv.Perm.inv_eq_iff_eq.mpr hz.symm, ih]
    calc (σ ^ k) x₀ = (σ ^ ((k % (m : ℤ)) + (m : ℤ) * (k / (m : ℤ)))) x₀ := by
          conv_lhs => rw [← Int.emod_add_mul_ediv k m]
      _ = (σ ^ (k % (m : ℤ))) ((σ ^ ((m : ℤ) * (k / (m : ℤ)))) x₀) := by
          rw [zpow_add, Equiv.Perm.mul_apply]
      _ = (σ ^ (k % (m : ℤ))) x₀ := by rw [hpow_m]
      _ = (σ ^ (k % (m : ℤ)).toNat) x₀ := by
          rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nonneg]
  have : NeZero m := ⟨hm_pos.ne'⟩
  let f : ZMod m → {x : Fin n // (⟦x⟧ : VertOrb σ) = o} :=
    fun a => ⟨(σ ^ a.val) x₀, hmem a.val⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hab' : (σ ^ a.val) x₀ = (σ ^ b.val) x₀ := congrArg Subtype.val hab
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · have heq' : (σ ^ b.val) x₀ = (σ ^ (a.val + (b.val - a.val))) x₀ := by
        rw [Nat.add_sub_of_le hlt.le]
      rw [heq', pow_add, Equiv.Perm.mul_apply] at hab'
      have hcontr := (σ ^ a.val).injective hab'.symm
      exfalso
      exact hm_min (b.val - a.val) (Nat.sub_pos_of_lt hlt)
        (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt b)) hcontr
    · exact ZMod.val_injective m heq
    · have heq' : (σ ^ a.val) x₀ = (σ ^ (b.val + (a.val - b.val))) x₀ := by
        rw [Nat.add_sub_of_le hgt.le]
      rw [heq', pow_add, Equiv.Perm.mul_apply] at hab'
      have hcontr := (σ ^ b.val).injective hab'
      exfalso
      exact hm_min (a.val - b.val) (Nat.sub_pos_of_lt hgt)
        (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt a)) hcontr
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rw [← hx₀] at hy
    rcases (orbitRel_fin_iff σ x₀ y).mp (Quotient.exact hy.symm) with ⟨k, rfl⟩
    have hm0 : (0 : ℤ) < m := Int.natCast_pos.mpr hm_pos
    have hlt : (k % (m : ℤ)).toNat < m := by
      have := Int.emod_lt_of_pos k hm0
      omega
    refine ⟨((k % (m : ℤ)).toNat : ZMod m), Subtype.ext ?_⟩
    dsimp [f]
    rw [ZMod.val_natCast_of_lt hlt, ← hzpow_mod k]
  let e₀ : ZMod m ≃ {x : Fin n // (⟦x⟧ : VertOrb σ) = o} :=
    Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hm_eq : orbLen σ o = m := by
    have hc := Fintype.card_congr e₀.symm
    rw [ZMod.card m] at hc
    rw [orbLen, ← hc]
  rw [hm_eq]
  refine ⟨e₀, fun a k => ?_⟩
  change (σ ^ (a + (k : ZMod m)).val) x₀ = (σ ^ k) ((σ ^ a.val) x₀)
  have hcast : ((a + (k : ZMod m)).val : ℤ) % (m : ℤ) = ((a.val : ℤ) + k) % (m : ℤ) := by
    exact (ZMod.intCast_eq_intCast_iff ((a + (k : ZMod m)).val : ℤ) ((a.val : ℤ) + k) m).mp
      (by push_cast; simp)
  have h1 : (σ ^ (a + (k : ZMod m)).val) x₀ = (σ ^ ((a.val : ℤ) + k)) x₀ := by
    rw [← zpow_natCast, hzpow_mod, hzpow_mod ((a.val : ℤ) + k), hcast]
  rw [h1, add_comm (a.val : ℤ) k, zpow_add, Equiv.Perm.mul_apply, zpow_natCast]

private noncomputable def edgeProj {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) :
    Sym2 (VertOrb σ) :=
  Sym2.map (Quotient.mk _) e.1

private lemma edgeProj_zpow {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℤ) (e : Edge n) :
    edgeProj σ (edgeAct (σ ^ k) e) = edgeProj σ e := by
  simp only [edgeProj, edgeAct, Sym2.map_map]
  congr 1
  ext x
  exact Quotient.sound ((orbitRel_fin_iff σ _ _).mpr ⟨-k, by simp⟩)

private lemma card_diag_fiber {n : ℕ} (σ : Equiv.Perm (Fin n)) (o : VertOrb σ) :
    let fib := {e : Edge n // edgeProj σ e = s(o, o)}
    let act : MulAction (Subgroup.zpowers σ) fib :=
      { smul := fun g e => ⟨edgeAct g.1 e.1, by
          rcases g.2 with ⟨k, hk⟩
          rw [← hk, edgeProj_zpow, e.2]⟩
        one_smul := fun e => Subtype.ext (one_smul (Equiv.Perm (Fin n)) e.1)
        mul_smul := fun g h e => Subtype.ext (mul_smul g.1 h.1 e.1) }
    @Fintype.card (Quotient (@MulAction.orbitRel (Subgroup.zpowers σ) fib _ act))
      (Fintype.ofFinite _) = orbLen σ o / 2 := by
  classical
  intro fib act
  let : MulAction (Subgroup.zpowers σ) fib := act
  let l := orbLen σ o
  have hl_pos : 0 < l := orbLen_pos σ o
  have : NeZero l := ⟨hl_pos.ne'⟩
  rcases orb_equiv_zmod σ o with ⟨eo, heo⟩
  let D := Finset.Icc 1 (l / 2)
  have hD_card : Fintype.card D = l / 2 := by
    rw [Fintype.card_coe, Nat.card_Icc]
    omega
  have hneg_sum : ∀ x : ZMod l, x ≠ 0 → x.val + (-x).val = l := by
    intro x hx
    have hx0 : 0 < x.val := Nat.pos_of_ne_zero fun hz => hx ((ZMod.val_eq_zero _).mp hz)
    have h1 : x.val < l := ZMod.val_lt x
    have h2 : (-x).val < l := ZMod.val_lt (-x)
    have hcast : ((x.val + (-x).val : ℕ) : ZMod l) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_neg_cancel]
    obtain ⟨k, hk⟩ := (CharP.cast_eq_zero_iff (ZMod l) l (x.val + (-x).val)).mp hcast
    have hk1 : k = 1 := by nlinarith
    rw [hk, hk1, mul_one]
  have hl2 : fib → 2 ≤ l := fun e => by
    rcases e with ⟨⟨p, hp_diag⟩, hp_proj⟩
    induction p using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hp_diag
      simp only [edgeProj, Sym2.map_mk, Sym2.eq_iff] at hp_proj
      have hu : (⟦u⟧ : VertOrb σ) = o := by rcases hp_proj with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      have hv : (⟦v⟧ : VertOrb σ) = o := by rcases hp_proj with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
      have hcard : 2 ≤ Fintype.card {x : Fin n // (⟦x⟧ : VertOrb σ) = o} :=
        Fintype.one_lt_card_iff.mpr ⟨⟨u, hu⟩, ⟨v, hv⟩, fun h => huv (congrArg Subtype.val h)⟩
      simpa [l, orbLen] using hcard
  let dFun : ∀ (p : Fin n × Fin n),
      ((⟦p.1⟧ : VertOrb σ) = o ∧ (⟦p.2⟧ : VertOrb σ) = o ∧ p.1 ≠ p.2) → D := fun p h =>
    let a := eo.symm ⟨p.1, h.1⟩
    let b := eo.symm ⟨p.2, h.2.1⟩
    have hab : a ≠ b := fun heq => h.2.2 (by
      have := congrArg (fun z => (eo z).1) heq
      simpa [a, b] using this)
    let d := min (a - b).val (b - a).val
    have hd1 : 1 ≤ d := by
      have h1 : (a - b).val ≠ 0 := fun hz => hab (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hz))
      have h2' : (b - a).val ≠ 0 := fun hz => hab.symm (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hz))
      exact Nat.le_min.mpr ⟨Nat.pos_of_ne_zero h1, Nat.pos_of_ne_zero h2'⟩
    have hd2 : d ≤ l / 2 := by
      have hsum : (a - b).val + (b - a).val = l := by
        rw [show b - a = -(a - b) by ring]
        exact hneg_sum (a - b) (sub_ne_zero.mpr hab)
      omega
    ⟨d, Finset.mem_Icc.mpr ⟨hd1, hd2⟩⟩
  let toD : fib → D := fun e =>
    have h2 : 2 ≤ l := hl2 e
    Quot.liftOn e.1.1 (fun p =>
      if h : (⟦p.1⟧ : VertOrb σ) = o ∧ (⟦p.2⟧ : VertOrb σ) = o ∧ p.1 ≠ p.2 then
        dFun p h
      else
        ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩⟩) (fun p q hpq => by
      rcases hpq with ⟨x, y⟩ | ⟨x, y⟩
      · rfl
      · split_ifs with h1 h2 h2
        · apply Subtype.ext
          exact min_comm _ _
        · exfalso; exact h2 ⟨h1.2.1, h1.1, h1.2.2.symm⟩
        · exfalso; exact h1 ⟨h2.2.1, h2.1, h2.2.2.symm⟩
        · rfl)
  have toD_val : ∀ (u v : Fin n) (hdiag : ¬s(u, v).IsDiag)
      (hproj : edgeProj σ ⟨s(u, v), hdiag⟩ = s(o, o))
      (hu : (⟦u⟧ : VertOrb σ) = o) (hv : (⟦v⟧ : VertOrb σ) = o) (huv : u ≠ v),
      toD ⟨⟨s(u, v), hdiag⟩, hproj⟩ = dFun (u, v) ⟨hu, hv, huv⟩ := by
    intro u v hdiag hproj hu hv huv
    have hc : (⟦u⟧ : VertOrb σ) = o ∧ (⟦v⟧ : VertOrb σ) = o ∧ u ≠ v := ⟨hu, hv, huv⟩
    change (if h : (⟦u⟧ : VertOrb σ) = o ∧ (⟦v⟧ : VertOrb σ) = o ∧ u ≠ v then
      dFun (u, v) h else _) = _
    rw [dif_pos hc]
  have htoD_inv : ∀ e₁ e₂ : fib,
      @MulAction.orbitRel (Subgroup.zpowers σ) fib _ act e₁ e₂ ↔ toD e₁ = toD e₂ := by
    intro e₁ e₂
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    rcases e₁ with ⟨⟨p₁, hp₁_diag⟩, hp₁_proj⟩
    rcases e₂ with ⟨⟨p₂, hp₂_diag⟩, hp₂_proj⟩
    induction p₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction p₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have hu₁ : (⟦u₁⟧ : VertOrb σ) = o := by
          simp only [edgeProj, Sym2.map_mk, Sym2.eq_iff] at hp₁_proj
          rcases hp₁_proj with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
        have hv₁ : (⟦v₁⟧ : VertOrb σ) = o := by
          simp only [edgeProj, Sym2.map_mk, Sym2.eq_iff] at hp₁_proj
          rcases hp₁_proj with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact h2
        have hu₂ : (⟦u₂⟧ : VertOrb σ) = o := by
          simp only [edgeProj, Sym2.map_mk, Sym2.eq_iff] at hp₂_proj
          rcases hp₂_proj with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
        have hv₂ : (⟦v₂⟧ : VertOrb σ) = o := by
          simp only [edgeProj, Sym2.map_mk, Sym2.eq_iff] at hp₂_proj
          rcases hp₂_proj with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact h2
        have hu₁v₁ : u₁ ≠ v₁ := by simpa [Sym2.mk_isDiag_iff] using hp₁_diag
        have hu₂v₂ : u₂ ≠ v₂ := by simpa [Sym2.mk_isDiag_iff] using hp₂_diag
        let a₁ := eo.symm ⟨u₁, hu₁⟩
        let b₁ := eo.symm ⟨v₁, hv₁⟩
        let a₂ := eo.symm ⟨u₂, hu₂⟩
        let b₂ := eo.symm ⟨v₂, hv₂⟩
        have htoD₁ : (toD ⟨⟨s(u₁, v₁), hp₁_diag⟩, hp₁_proj⟩).1 =
            min (a₁ - b₁).val (b₁ - a₁).val := by
          rw [toD_val u₁ v₁ hp₁_diag hp₁_proj hu₁ hv₁ hu₁v₁]
        have htoD₂ : (toD ⟨⟨s(u₂, v₂), hp₂_diag⟩, hp₂_proj⟩).1 =
            min (a₂ - b₂).val (b₂ - a₂).val := by
          rw [toD_val u₂ v₂ hp₂_diag hp₂_proj hu₂ hv₂ hu₂v₂]
        have hshift2 : ∀ (k : ℤ),
            (⟨σ ^ k, k, rfl⟩ : Subgroup.zpowers σ) •
              (⟨⟨s(u₂, v₂), hp₂_diag⟩, hp₂_proj⟩ : fib) = ⟨⟨s(u₁, v₁), hp₁_diag⟩, hp₁_proj⟩ ↔
            s(a₂ + (k : ZMod l), b₂ + (k : ZMod l)) = s(a₁, b₁) := by
          intro k
          have h1 : (σ ^ k) u₂ = (eo (a₂ + (k : ZMod l))).1 := by
            have := heo a₂ k
            simpa [a₂] using this.symm
          have h2 : (σ ^ k) v₂ = (eo (b₂ + (k : ZMod l))).1 := by
            have := heo b₂ k
            simpa [b₂] using this.symm
          have hu1_eq : u₁ = (eo a₁).1 := by simp [a₁]
          have hv1_eq : v₁ = (eo b₁).1 := by simp [b₁]
          have hgoal : ((⟨σ ^ k, k, rfl⟩ : Subgroup.zpowers σ) •
              (⟨⟨s(u₂, v₂), hp₂_diag⟩, hp₂_proj⟩ : fib) = ⟨⟨s(u₁, v₁), hp₁_diag⟩, hp₁_proj⟩) ↔
              Sym2.map (σ ^ k) s(u₂, v₂) = s(u₁, v₁) :=
            ⟨fun h => congrArg (fun x => x.1.1) h, fun h => Subtype.ext (Subtype.ext h)⟩
          rw [hgoal, Sym2.map_mk, h1, h2, hu1_eq, hv1_eq, Sym2.eq_iff, Sym2.eq_iff]
          constructor
          · rintro (⟨hL, hR⟩ | ⟨hL, hR⟩)
            · exact Or.inl ⟨eo.injective (Subtype.ext hL), eo.injective (Subtype.ext hR)⟩
            · exact Or.inr ⟨eo.injective (Subtype.ext hL), eo.injective (Subtype.ext hR)⟩
          · rintro (⟨hL, hR⟩ | ⟨hL, hR⟩)
            · exact Or.inl ⟨congrArg (fun z => (eo z).1) hL, congrArg (fun z => (eo z).1) hR⟩
            · exact Or.inr ⟨congrArg (fun z => (eo z).1) hL, congrArg (fun z => (eo z).1) hR⟩
        constructor
        · rintro ⟨⟨_, k, rfl⟩, hk⟩
          have hs := (hshift2 k).mp hk
          rw [Sym2.eq_iff] at hs
          apply Subtype.ext
          rw [htoD₁, htoD₂]
          rcases hs with ⟨hL, hR⟩ | ⟨hL, hR⟩
          · have hd : a₂ - b₂ = a₁ - b₁ := by rw [← hL, ← hR]; ring
            have hd' : b₂ - a₂ = b₁ - a₁ := by rw [← hL, ← hR]; ring
            rw [hd, hd']
          · have hd : a₂ - b₂ = b₁ - a₁ := by rw [← hL, ← hR]; ring
            have hd' : b₂ - a₂ = a₁ - b₁ := by rw [← hL, ← hR]; ring
            rw [hd, hd', min_comm]
        · intro hdeq
          have hval : min (a₁ - b₁).val (b₁ - a₁).val = min (a₂ - b₂).val (b₂ - a₂).val := by
            simpa only [htoD₁, htoD₂] using congrArg Subtype.val hdeq
          have hsum1 : (a₁ - b₁).val + (b₁ - a₁).val = l := by
            have hne1 : a₁ ≠ b₁ := fun h => hp₁_diag (by
              have := congrArg (fun z => (eo z).1) h
              simp [a₁, b₁] at this; simp [this])
            rw [show b₁ - a₁ = -(a₁ - b₁) by ring]
            exact hneg_sum (a₁ - b₁) (sub_ne_zero.mpr hne1)
          have hsum2 : (a₂ - b₂).val + (b₂ - a₂).val = l := by
            have hne2 : a₂ ≠ b₂ := fun h => hp₂_diag (by
              have := congrArg (fun z => (eo z).1) h
              simp [a₂, b₂] at this; simp [this])
            rw [show b₂ - a₂ = -(a₂ - b₂) by ring]
            exact hneg_sum (a₂ - b₂) (sub_ne_zero.mpr hne2)
          have hcases : a₁ - b₁ = a₂ - b₂ ∨ a₁ - b₁ = b₂ - a₂ := by
            rcases min_cases (a₁ - b₁).val (b₁ - a₁).val with ⟨hm1, _⟩ | ⟨hm1, _⟩ <;>
            rcases min_cases (a₂ - b₂).val (b₂ - a₂).val with ⟨hm2, _⟩ | ⟨hm2, _⟩
            · left; exact ZMod.val_injective l (by omega)
            · right; exact ZMod.val_injective l (by omega)
            · right; exact ZMod.val_injective l (by omega)
            · left; exact ZMod.val_injective l (by omega)
          rcases hcases with heq | heq
          · refine ⟨⟨σ ^ ((a₁ - a₂).val : ℤ), (a₁ - a₂).val, rfl⟩, (hshift2 _).mpr ?_⟩
            rw [Sym2.eq_iff]; left
            have hk_cast : (((a₁ - a₂).val : ℤ) : ZMod l) = a₁ - a₂ := by simp
            rw [hk_cast]
            constructor
            · ring
            · linear_combination heq
          · refine ⟨⟨σ ^ ((b₁ - a₂).val : ℤ), (b₁ - a₂).val, rfl⟩, (hshift2 _).mpr ?_⟩
            rw [Sym2.eq_iff]; right
            have hk_cast : (((b₁ - a₂).val : ℤ) : ZMod l) = b₁ - a₂ := by simp
            rw [hk_cast]
            constructor
            · ring
            · linear_combination -heq
  have htoD_surj : Function.Surjective toD := by
    rintro ⟨d, hd⟩
    rw [Finset.mem_Icc] at hd
    obtain ⟨hd1, hd2⟩ := hd
    have hdl : d < l := by omega
    have hd_ne : (d : ZMod l) ≠ 0 := by
      intro hz
      have hv := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt hdl, ZMod.val_zero] at hv
      omega
    have he_diag : ¬ (s((eo 0).1, (eo (d : ZMod l)).1)).IsDiag := by
      rw [Sym2.mk_isDiag_iff]
      intro h
      exact hd_ne.symm (eo.injective (Subtype.ext h))
    have h0d : (eo 0).1 ≠ (eo (d : ZMod l)).1 := by simpa [Sym2.mk_isDiag_iff] using he_diag
    have he_proj : edgeProj σ ⟨s((eo 0).1, (eo (d : ZMod l)).1), he_diag⟩ = s(o, o) := by
      simp [edgeProj, (eo 0).2, (eo (d : ZMod l)).2]
    refine ⟨⟨⟨s((eo 0).1, (eo (d : ZMod l)).1), he_diag⟩, he_proj⟩, Subtype.ext ?_⟩
    rw [toD_val (eo 0).1 (eo (d : ZMod l)).1 he_diag he_proj (eo 0).2 (eo (d : ZMod l)).2 h0d]
    change min (eo.symm (eo 0) - eo.symm (eo (d : ZMod l))).val
        (eo.symm (eo (d : ZMod l)) - eo.symm (eo 0)).val = d
    simp only [Equiv.symm_apply_apply, sub_zero, zero_sub, ZMod.val_natCast_of_lt hdl]
    have hsumd := hneg_sum (d : ZMod l) hd_ne
    rw [ZMod.val_natCast_of_lt hdl] at hsumd
    rw [Nat.eq_sub_of_add_eq' hsumd]
    omega
  let qEquiv : Quotient (@MulAction.orbitRel (Subgroup.zpowers σ) fib _ act) ≃ D :=
    { toFun := Quotient.lift toD (fun _ _ h => (htoD_inv _ _).mp h)
      invFun := fun d => ⟦Classical.choose (htoD_surj d)⟧
      left_inv := fun q => Quotient.inductionOn q fun e =>
        Quotient.sound ((htoD_inv _ _).mpr (Classical.choose_spec (htoD_surj (toD e))))
      right_inv := fun d => Classical.choose_spec (htoD_surj d) }
  have hcard : @Fintype.card (Quotient (@MulAction.orbitRel (Subgroup.zpowers σ) fib _ act))
        (Fintype.ofFinite _) =
      Fintype.card (Quotient (@MulAction.orbitRel (Subgroup.zpowers σ) fib _ act)) := by
    congr 1; exact Subsingleton.elim _ _
  rw [hcard, Fintype.card_congr qEquiv, hD_card]

private lemma card_offdiag_fiber {n : ℕ} (σ : Equiv.Perm (Fin n)) (o₁ o₂ : VertOrb σ)
    (ho : o₁ ≠ o₂) :
    let fib := {e : Edge n // edgeProj σ e = s(o₁, o₂)}
    let act : MulAction (Subgroup.zpowers σ) fib :=
      { smul := fun g e => ⟨edgeAct g.1 e.1, by
          rcases g.2 with ⟨k, hk⟩
          rw [← hk, edgeProj_zpow, e.2]⟩
        one_smul := fun e => Subtype.ext (one_smul (Equiv.Perm (Fin n)) e.1)
        mul_smul := fun g h e => Subtype.ext (mul_smul g.1 h.1 e.1) }
    @Fintype.card (Quotient (@MulAction.orbitRel (Subgroup.zpowers σ) fib _ act))
      (Fintype.ofFinite _) = Nat.gcd (orbLen σ o₁) (orbLen σ o₂) := by
  classical
  intro fib act
  let : MulAction (Subgroup.zpowers σ) fib := act
  let l₁ := orbLen σ o₁
  let l₂ := orbLen σ o₂
  have hl₁ : 0 < l₁ := orbLen_pos σ o₁
  have hl₂ : 0 < l₂ := orbLen_pos σ o₂
  have : NeZero l₁ := ⟨hl₁.ne'⟩
  have : NeZero l₂ := ⟨hl₂.ne'⟩
  let g := Nat.gcd l₁ l₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left l₂ hl₁
  have : NeZero g := ⟨hg_pos.ne'⟩
  rcases orb_equiv_zmod σ o₁ with ⟨e₁, he₁⟩
  rcases orb_equiv_zmod σ o₂ with ⟨e₂, he₂⟩
  let fromPair : ZMod l₁ × ZMod l₂ → fib := fun ab =>
    have hne : (e₁ ab.1).1 ≠ (e₂ ab.2).1 := by
      intro heq
      apply ho
      rw [← (e₁ ab.1).2, ← (e₂ ab.2).2, heq]
    ⟨⟨s((e₁ ab.1).1, (e₂ ab.2).1), by simp [Sym2.mk_isDiag_iff, hne]⟩, by
      simp only [edgeProj, Sym2.map_mk, (e₁ ab.1).2, (e₂ ab.2).2]⟩
  have hfrom_bij : Function.Bijective fromPair := by
    constructor
    · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      have h' : s((e₁ a₁).1, (e₂ b₁).1) = s((e₁ a₂).1, (e₂ b₂).1) :=
        congrArg (fun x => x.1.1) h
      rw [Sym2.eq_iff] at h'
      rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (e₁.injective (Subtype.ext h1)) (e₂.injective (Subtype.ext h2))
      · exfalso
        apply ho
        have := congrArg (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) (Fin n))) h1
        simpa only [(e₁ a₁).2, (e₂ b₂).2] using this
    · rintro ⟨⟨p, hp⟩, hproj⟩
      induction p using Sym2.ind with
      | _ u v =>
        simp only [edgeProj, Sym2.map_mk, Sym2.eq_iff] at hproj
        rcases hproj with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · refine ⟨(e₁.symm ⟨u, hu⟩, e₂.symm ⟨v, hv⟩), Subtype.ext (Subtype.ext ?_)⟩
          simp [fromPair]
        · refine ⟨(e₁.symm ⟨v, hv⟩, e₂.symm ⟨u, hu⟩), Subtype.ext (Subtype.ext ?_)⟩
          simp [fromPair, Sym2.eq_swap]
  let toPair : fib ≃ ZMod l₁ × ZMod l₂ := (Equiv.ofBijective fromPair hfrom_bij).symm
  have hact_pair : ∀ (x : fib) (k : ℤ),
      toPair ((⟨σ ^ k, k, rfl⟩ : Subgroup.zpowers σ) • x) =
        ((toPair x).1 + (k : ZMod l₁), (toPair x).2 + (k : ZMod l₂)) := by
    intro x k
    obtain ⟨⟨a, b⟩, rfl⟩ := toPair.symm.surjective x
    have hstep : (⟨σ ^ k, k, rfl⟩ : Subgroup.zpowers σ) • (toPair.symm (a, b)) =
        fromPair (a + (k : ZMod l₁), b + (k : ZMod l₂)) := by
      apply Subtype.ext; apply Subtype.ext
      change s((σ ^ k) (e₁ a).1, (σ ^ k) (e₂ b).1) =
        s((e₁ (a + (k : ZMod l₁))).1, (e₂ (b + (k : ZMod l₂))).1)
      rw [he₁ a k, he₂ b k]
    calc toPair ((⟨σ ^ k, k, rfl⟩ : Subgroup.zpowers σ) • (toPair.symm (a, b)))
        = toPair (fromPair (a + (k : ZMod l₁), b + (k : ZMod l₂))) := congrArg toPair hstep
      _ = (a + (k : ZMod l₁), b + (k : ZMod l₂)) := toPair.apply_symm_apply _
      _ = ((toPair (toPair.symm (a, b))).1 + (k : ZMod l₁),
            (toPair (toPair.symm (a, b))).2 + (k : ZMod l₂)) := by simp
  let c₁ : ZMod l₁ →+* ZMod g := ZMod.castHom (Nat.gcd_dvd_left l₁ l₂) (ZMod g)
  let c₂ : ZMod l₂ →+* ZMod g := ZMod.castHom (Nat.gcd_dvd_right l₁ l₂) (ZMod g)
  let toG : fib → ZMod g := fun x => c₁ (toPair x).1 - c₂ (toPair x).2
  have htoG_inv : ∀ x y : fib,
      @MulAction.orbitRel (Subgroup.zpowers σ) fib _ act x y ↔ toG x = toG y := by
    intro x y
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨⟨_, k, rfl⟩, rfl⟩
      dsimp only [toG]
      rw [hact_pair]
      simp only [map_add, map_intCast]
      ring
    · intro hxy
      rcases hx : toPair x with ⟨a₁, b₁⟩
      rcases hy : toPair y with ⟨a₂, b₂⟩
      have hdiff : c₁ (a₂ - a₁) = c₂ (b₂ - b₁) := by
        have h' : c₁ a₁ - c₂ b₁ = c₁ a₂ - c₂ b₂ := by simpa [toG, hx, hy] using hxy
        rw [map_sub, map_sub]
        linear_combination -h'
      have hdvd : (g : ℤ) ∣ (((a₂ - a₁).val : ℤ) - ((b₂ - b₁).val : ℤ)) := by
        have hmod : (((a₂ - a₁).val : ℤ) : ZMod g) = (((b₂ - b₁).val : ℤ) : ZMod g) := by
          have hc1 : c₁ (a₂ - a₁) = (((a₂ - a₁).val : ℤ) : ZMod g) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val (a₂ - a₁), map_natCast]
            rw [Int.cast_natCast]
          have hc2 : c₂ (b₂ - b₁) = (((b₂ - b₁).val : ℤ) : ZMod g) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val (b₂ - b₁), map_natCast]
            rw [Int.cast_natCast]
          rw [← hc1, ← hc2, hdiff]
        rw [← sub_eq_zero] at hmod
        rw [← Int.cast_sub] at hmod
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mp hmod
      rcases hdvd with ⟨m, hm⟩
      have hbez : (g : ℤ) = (l₁ : ℤ) * Nat.gcdA l₁ l₂ + (l₂ : ℤ) * Nat.gcdB l₁ l₂ :=
        Nat.gcd_eq_gcd_ab l₁ l₂
      let k : ℤ := ((a₂ - a₁).val : ℤ) - m * (l₁ : ℤ) * Nat.gcdA l₁ l₂
      have hk1 : (k : ZMod l₁) = a₂ - a₁ := by
        dsimp [k]
        push_cast
        simp
      have hk2 : (k : ZMod l₂) = b₂ - b₁ := by
        have hk_alt : k = ((b₂ - b₁).val : ℤ) + m * (l₂ : ℤ) * Nat.gcdB l₁ l₂ := by
          dsimp [k]
          linear_combination hm + m * hbez
        rw [hk_alt]
        push_cast
        simp
      refine ⟨⟨σ ^ (-k), -k, rfl⟩, toPair.injective ?_⟩
      rw [hact_pair, hx, hy]
      simp only [Int.cast_neg]
      rw [hk1, hk2]
      ext <;> ring
  have htoG_surj : Function.Surjective toG := by
    intro r
    refine ⟨toPair.symm ((r.val : ZMod l₁), 0), ?_⟩
    simp only [toG, Equiv.apply_symm_apply, map_zero, sub_zero]
    have hnat : (r.val : ZMod l₁) = ((r.val : ℕ) : ZMod l₁) := rfl
    rw [map_natCast, ZMod.natCast_zmod_val]
  let qEquiv : Quotient (@MulAction.orbitRel (Subgroup.zpowers σ) fib _ act) ≃ ZMod g :=
    { toFun := Quotient.lift toG (fun _ _ h => (htoG_inv _ _).mp h)
      invFun := fun r => ⟦Classical.choose (htoG_surj r)⟧
      left_inv := fun q => Quotient.inductionOn q fun x =>
        Quotient.sound ((htoG_inv _ _).mpr (Classical.choose_spec (htoG_surj (toG x))))
      right_inv := fun r => Classical.choose_spec (htoG_surj r) }
  have hcard : @Fintype.card (Quotient (@MulAction.orbitRel (Subgroup.zpowers σ) fib _ act))
        (Fintype.ofFinite _) =
      Fintype.card (Quotient (@MulAction.orbitRel (Subgroup.zpowers σ) fib _ act)) := by
    congr 1; exact Subsingleton.elim _ _
  rw [hcard, Fintype.card_congr qEquiv, ZMod.card g]

private lemma card_edgeOrbits {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    @Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) (Edge n)))
        (Fintype.ofFinite _) =
      ∑ k ∈ Finset.Icc 1 n, (if k = 1 then Fintype.card {x : Fin n // σ x = x} else σ.cycleType.count k) * (k / 2) +
      ∑ k ∈ Finset.Icc 1 n, (if k = 1 then Fintype.card {x : Fin n // σ x = x} else σ.cycleType.count k).choose 2 * k +
      ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Ioo a (n + 1),
        (if a = 1 then Fintype.card {x : Fin n // σ x = x} else σ.cycleType.count a) *
        (if b = 1 then Fintype.card {x : Fin n // σ x = x} else σ.cycleType.count b) * Nat.gcd a b := by
  classical
  let fib := fun p : Sym2 (VertOrb σ) => {e : Edge n // edgeProj σ e = p}
  let act : ∀ p, MulAction (Subgroup.zpowers σ) (fib p) := fun p =>
    { smul := fun g e => ⟨edgeAct g.1 e.1, by rcases g.2 with ⟨k, hk⟩; rw [← hk, edgeProj_zpow, e.2]⟩
      one_smul := fun e => Subtype.ext (one_smul (Equiv.Perm (Fin n)) e.1)
      mul_smul := fun g h e => Subtype.ext (mul_smul g.1 h.1 e.1) }
  let fromSig : (Σ p : Sym2 (VertOrb σ),
        Quotient (@MulAction.orbitRel (Subgroup.zpowers σ) (fib p) _ (act p))) →
      Quotient (MulAction.orbitRel (Subgroup.zpowers σ) (Edge n)) :=
    fun ⟨_, q⟩ => Quotient.lift (fun e => ⟦e.1⟧) (fun e₁ e₂ h => by
      change @MulAction.orbitRel (Subgroup.zpowers σ) _ _ (act _) e₁ e₂ at h
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h
      rcases h with ⟨⟨_, m, rfl⟩, hm⟩
      exact (Quotient.sound ((orbitRel_edge_iff σ e₂.1 e₁.1).mpr ⟨m, congrArg Subtype.val hm⟩)).symm) q
  have hbij : Function.Bijective fromSig := by
    constructor
    · rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ heq
      induction q₁ using Quotient.inductionOn with
      | _ e₁ =>
        induction q₂ using Quotient.inductionOn with
        | _ e₂ =>
          have hrel : MulAction.orbitRel (Subgroup.zpowers σ) (Edge n) e₁.1 e₂.1 :=
            Quotient.exact heq
          rw [orbitRel_edge_iff] at hrel
          rcases hrel with ⟨k, hk⟩
          have hp : p₁ = p₂ := by
            rw [← e₁.2, ← e₂.2, ← hk, edgeProj_zpow]
          subst hp
          congr 1
          refine (Quotient.sound ?_).symm
          change @MulAction.orbitRel (Subgroup.zpowers σ) _ _ (act p₁) e₂ e₁
          rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
          exact ⟨⟨σ ^ k, k, rfl⟩, Subtype.ext hk⟩
    · intro q
      induction q using Quotient.inductionOn with
      | _ e => exact ⟨⟨edgeProj σ e, ⟦⟨e, rfl⟩⟧⟩, rfl⟩
  have hcard_sig : @Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) (Edge n)))
        (Fintype.ofFinite _) =
      ∑ p : Sym2 (VertOrb σ),
        @Fintype.card (Quotient (@MulAction.orbitRel (Subgroup.zpowers σ) (fib p) _ (act p)))
          (Fintype.ofFinite _) := by
    have heq1 : @Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) (Edge n)))
          (Fintype.ofFinite _) =
        Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) (Edge n))) := by
      congr 1; exact Subsingleton.elim _ _
    rw [heq1, ← Fintype.card_congr (Equiv.ofBijective fromSig hbij), Fintype.card_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1; exact Subsingleton.elim _ _
  rw [hcard_sig]
  let fpair : Sym2 (VertOrb σ) → ℕ := fun p =>
    @Fintype.card (Quotient (@MulAction.orbitRel (Subgroup.zpowers σ) (fib p) _ (act p)))
      (Fintype.ofFinite _)
  have hf_diag : ∀ o : VertOrb σ, fpair s(o, o) = orbLen σ o / 2 := by
    intro o
    convert card_diag_fiber σ o
  have hf_off : ∀ o₁ o₂ : VertOrb σ, o₁ ≠ o₂ → fpair s(o₁, o₂) = Nat.gcd (orbLen σ o₁) (orbLen σ o₂) := by
    intro o₁ o₂ ho
    convert card_offdiag_fiber σ o₁ o₂ ho
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Sym2 (VertOrb σ) => p.IsDiag)]
  have hdiag_sum : ∑ p ∈ Finset.univ.filter (fun p : Sym2 (VertOrb σ) => p.IsDiag), fpair p =
      ∑ k ∈ Finset.Icc 1 n,
        (if k = 1 then Fintype.card {x : Fin n // σ x = x} else σ.cycleType.count k) * (k / 2) := by
    let diagMap : VertOrb σ → {p : Sym2 (VertOrb σ) // p ∈ Finset.univ.filter (fun p : Sym2 (VertOrb σ) => p.IsDiag)} :=
      fun o => ⟨s(o, o), by simp⟩
    have hdiag_bij : Function.Bijective diagMap := by
      constructor
      · intro o₁ o₂ h
        have h' := congrArg Subtype.val h
        rw [Sym2.eq_iff] at h'
        tauto
      · rintro ⟨p, hp⟩
        induction p using Sym2.ind with
        | _ o₁ o₂ =>
          have ho : o₁ = o₂ := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at hp
            exact hp
          subst ho
          exact ⟨o₁, rfl⟩
    let he : {p : Sym2 (VertOrb σ) // p ∈ Finset.univ.filter (fun p : Sym2 (VertOrb σ) => p.IsDiag)} ≃
        VertOrb σ := (Equiv.ofBijective diagMap hdiag_bij).symm
    have hsum1 : ∑ p ∈ Finset.univ.filter (fun p : Sym2 (VertOrb σ) => p.IsDiag), fpair p =
        ∑ o : VertOrb σ, orbLen σ o / 2 := by
      rw [← Finset.sum_coe_sort (Finset.univ.filter (fun p : Sym2 (VertOrb σ) => p.IsDiag)) fpair]
      rw [← Fintype.sum_equiv he.symm (fun o => orbLen σ o / 2) (fun p => fpair p.1) (fun o => (hf_diag o).symm)]
    rw [hsum1]
    have hfib : (∑ o : VertOrb σ, orbLen σ o / 2) =
        ∑ k ∈ Finset.Icc 1 n, ∑ o ∈ Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = k),
          orbLen σ o / 2 := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun o _ => ?_) _
      exact Finset.mem_Icc.mpr ⟨orbLen_pos σ o, orbLen_le σ o⟩
    rw [hfib]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hconst : ∑ o ∈ Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = k), orbLen σ o / 2 =
        (Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = k)).card * (k / 2) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl ?_
      intro o ho
      rw [(Finset.mem_filter.mp ho).2]
    rw [hconst, orbLen_count σ k hk1]
  have hoff_sum : ∑ p ∈ Finset.univ.filter (fun p : Sym2 (VertOrb σ) => ¬p.IsDiag), fpair p =
      ∑ k ∈ Finset.Icc 1 n,
        (if k = 1 then Fintype.card {x : Fin n // σ x = x} else σ.cycleType.count k).choose 2 * k +
      ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Ioo a (n + 1),
        (if a = 1 then Fintype.card {x : Fin n // σ x = x} else σ.cycleType.count a) *
        (if b = 1 then Fintype.card {x : Fin n // σ x = x} else σ.cycleType.count b) * Nat.gcd a b := by
    apply Nat.mul_left_cancel (by norm_num : 0 < 2)
    have hordered : 2 * ∑ p ∈ Finset.univ.filter (fun p : Sym2 (VertOrb σ) => ¬p.IsDiag), fpair p =
        ∑ o₁ : VertOrb σ, ∑ o₂ ∈ Finset.univ.filter (· ≠ o₁), Nat.gcd (orbLen σ o₁) (orbLen σ o₂) := by
      let S := (Finset.univ : Finset (VertOrb σ × VertOrb σ)).filter (fun x => x.1 ≠ x.2)
      have hS_sum : ∑ x ∈ S, Nat.gcd (orbLen σ x.1) (orbLen σ x.2) =
          ∑ o₁ : VertOrb σ, ∑ o₂ ∈ Finset.univ.filter (· ≠ o₁), Nat.gcd (orbLen σ o₁) (orbLen σ o₂) := by
        dsimp [S]
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun o₁ _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun o₂ _ => ?_
        simp [ne_comm]
      rw [← hS_sum]
      have hfib_S : ∑ x ∈ S, Nat.gcd (orbLen σ x.1) (orbLen σ x.2) =
          ∑ p ∈ Finset.univ.filter (fun p : Sym2 (VertOrb σ) => ¬p.IsDiag),
            ∑ x ∈ S.filter (fun x => s(x.1, x.2) = p), Nat.gcd (orbLen σ x.1) (orbLen σ x.2) := by
        symm
        refine Finset.sum_fiberwise_of_maps_to (fun x hx => ?_) _
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at hx ⊢
        exact hx
      rw [hfib_S, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro p hp
      induction p using Sym2.ind with
      | _ o₁ o₂ =>
        have ho : o₁ ≠ o₂ := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at hp
          exact hp
        have hfilt : S.filter (fun x => s(x.1, x.2) = s(o₁, o₂)) = {(o₁, o₂), (o₂, o₁)} := by
          ext ⟨x₁, x₂⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Sym2.eq_iff,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> tauto
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨ho, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨ho.symm, Or.inr ⟨rfl, rfl⟩⟩
        rw [hfilt, Finset.sum_pair (by simp [ho]), hf_off o₁ o₂ ho, Nat.gcd_comm (orbLen σ o₂) (orbLen σ o₁)]
        ring
    rw [hordered]
    have hsplit : (∑ o₁ : VertOrb σ, ∑ o₂ ∈ Finset.univ.filter (· ≠ o₁), Nat.gcd (orbLen σ o₁) (orbLen σ o₂)) =
        ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
          (if a = b then (Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = a)).card *
              ((Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = a)).card - 1) * a
           else (Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = a)).card *
              (Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = b)).card * Nat.gcd a b) := by
      have h1 : ∀ o₁ : VertOrb σ,
          ∑ o₂ ∈ Finset.univ.filter (· ≠ o₁), Nat.gcd (orbLen σ o₁) (orbLen σ o₂) =
            ∑ b ∈ Finset.Icc 1 n,
              (Finset.univ.filter (fun o₂ : VertOrb σ => orbLen σ o₂ = b ∧ o₂ ≠ o₁)).card *
                Nat.gcd (orbLen σ o₁) b := by
        intro o₁
        have hfib2 : ∑ o₂ ∈ Finset.univ.filter (· ≠ o₁), Nat.gcd (orbLen σ o₁) (orbLen σ o₂) =
            ∑ b ∈ Finset.Icc 1 n,
              ∑ o₂ ∈ (Finset.univ.filter (· ≠ o₁)).filter (fun o₂ => orbLen σ o₂ = b),
                Nat.gcd (orbLen σ o₁) (orbLen σ o₂) := by
          symm
          refine Finset.sum_fiberwise_of_maps_to (fun o₂ _ => ?_) _
          exact Finset.mem_Icc.mpr ⟨orbLen_pos σ o₂, orbLen_le σ o₂⟩
        rw [hfib2]
        refine Finset.sum_congr rfl ?_
        intro b _
        have hfilt_eq : (Finset.univ.filter (· ≠ o₁)).filter (fun o₂ => orbLen σ o₂ = b) =
            Finset.univ.filter (fun o₂ : VertOrb σ => orbLen σ o₂ = b ∧ o₂ ≠ o₁) := by
          ext o₂; simp [and_comm]
        rw [hfilt_eq]
        rw [← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl ?_
        intro o₂ ho₂
        rw [(Finset.mem_filter.mp ho₂).2.1]
      simp_rw [h1]
      have hfib1 : (∑ o₁ : VertOrb σ, ∑ b ∈ Finset.Icc 1 n,
            (Finset.univ.filter (fun o₂ : VertOrb σ => orbLen σ o₂ = b ∧ o₂ ≠ o₁)).card *
              Nat.gcd (orbLen σ o₁) b) =
          ∑ a ∈ Finset.Icc 1 n, ∑ o₁ ∈ Finset.univ.filter (fun o₁ : VertOrb σ => orbLen σ o₁ = a),
            ∑ b ∈ Finset.Icc 1 n,
              (Finset.univ.filter (fun o₂ : VertOrb σ => orbLen σ o₂ = b ∧ o₂ ≠ o₁)).card *
                Nat.gcd (orbLen σ o₁) b := by
        symm
        refine Finset.sum_fiberwise_of_maps_to (fun o₁ _ => ?_) _
        exact Finset.mem_Icc.mpr ⟨orbLen_pos σ o₁, orbLen_le σ o₁⟩
      rw [hfib1]
      refine Finset.sum_congr rfl ?_
      intro a _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro b _
      split_ifs with hab
      · subst hab
        have hc : ∀ o₁ ∈ Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = a),
            (Finset.univ.filter (fun o₂ : VertOrb σ => orbLen σ o₂ = a ∧ o₂ ≠ o₁)).card *
              Nat.gcd (orbLen σ o₁) a =
            ((Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = a)).card - 1) * a := by
          intro o₁ ho₁
          have ha1 : orbLen σ o₁ = a := (Finset.mem_filter.mp ho₁).2
          rw [ha1, Nat.gcd_self]
          have hsub : Finset.univ.filter (fun o₂ : VertOrb σ => orbLen σ o₂ = a ∧ o₂ ≠ o₁) =
              (Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = a)).erase o₁ := by
            ext o₂; simp [and_comm]
          rw [hsub, Finset.card_erase_of_mem ho₁]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_assoc]
      · have hc : ∀ o₁ ∈ Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = a),
            (Finset.univ.filter (fun o₂ : VertOrb σ => orbLen σ o₂ = b ∧ o₂ ≠ o₁)).card *
              Nat.gcd (orbLen σ o₁) b =
            (Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = b)).card * Nat.gcd a b := by
          intro o₁ ho₁
          have ha1 : orbLen σ o₁ = a := (Finset.mem_filter.mp ho₁).2
          rw [ha1]
          have hsub : Finset.univ.filter (fun o₂ : VertOrb σ => orbLen σ o₂ = b ∧ o₂ ≠ o₁) =
              Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = b) := by
            ext o₂
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
            intro hb hne
            subst hne
            exact hab (ha1.symm.trans hb)
          rw [hsub]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_assoc]
    rw [hsplit]
    let c : ℕ → ℕ := fun k =>
      if k = 1 then Fintype.card {x : Fin n // σ x = x} else σ.cycleType.count k
    have hrep : ∀ k ∈ Finset.Icc 1 n,
        (Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = k)).card = c k :=
      fun k hk => orbLen_count σ k (Finset.mem_Icc.mp hk).1
    have hsplit2 :
        (∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
          if a = b then (Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = a)).card *
              ((Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = a)).card - 1) * a
          else (Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = a)).card *
              (Finset.univ.filter (fun o : VertOrb σ => orbLen σ o = b)).card * Nat.gcd a b) =
        ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
          (if a = b then c a * (c a - 1) * a else c a * c b * Nat.gcd a b) := by
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
      rw [hrep a ha, hrep b hb]
    rw [hsplit2]
    have hsplit_ab :
        (∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
          if a = b then c a * (c a - 1) * a else c a * c b * Nat.gcd a b) =
        (∑ k ∈ Finset.Icc 1 n, c k * (c k - 1) * k) +
        (∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Ioo a (n + 1), c a * c b * Nat.gcd a b) +
        (∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Ioo a (n + 1), c a * c b * Nat.gcd a b) := by
      have hrow : ∀ a ∈ Finset.Icc 1 n,
          (∑ b ∈ Finset.Icc 1 n,
            if a = b then c a * (c a - 1) * a else c a * c b * Nat.gcd a b) =
          c a * (c a - 1) * a +
            (∑ b ∈ Finset.Ioo a (n + 1), c a * c b * Nat.gcd a b) +
            (∑ b ∈ Finset.Ico 1 a, c a * c b * Nat.gcd a b) := by
        intro a ha
        have ha_mem := Finset.mem_Icc.mp ha
        have hpart : Finset.Icc 1 n = insert a (Finset.Ioo a (n + 1) ∪ Finset.Ico 1 a) := by
          ext b; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union,
            Finset.mem_Ioo, Finset.mem_Ico]; omega
        rw [hpart, Finset.sum_insert (by simp), if_pos rfl]
        rw [Finset.sum_union (Finset.disjoint_left.mpr (by intro b hb1 hb2; simp at hb1 hb2; omega))]
        have hs1 : ∑ b ∈ Finset.Ioo a (n + 1),
            (if a = b then c a * (c a - 1) * a else c a * c b * Nat.gcd a b) =
            ∑ b ∈ Finset.Ioo a (n + 1), c a * c b * Nat.gcd a b :=
          Finset.sum_congr rfl (fun b hb => if_neg (by simp at hb; omega))
        have hs2 : ∑ b ∈ Finset.Ico 1 a,
            (if a = b then c a * (c a - 1) * a else c a * c b * Nat.gcd a b) =
            ∑ b ∈ Finset.Ico 1 a, c a * c b * Nat.gcd a b :=
          Finset.sum_congr rfl (fun b hb => if_neg (by simp at hb; omega))
        rw [hs1, hs2]
        ring
      rw [Finset.sum_congr rfl hrow]
      simp_rw [Finset.sum_add_distrib]
      have hswap : (∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Ico 1 a, c a * c b * Nat.gcd a b) =
          ∑ b ∈ Finset.Icc 1 n, ∑ a ∈ Finset.Ioo b (n + 1), c b * c a * Nat.gcd b a := by
        let T := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun x => x.1 < x.2)
        have hT1 : ∑ x ∈ T, c x.1 * c x.2 * Nat.gcd x.1 x.2 =
            ∑ b ∈ Finset.Icc 1 n, ∑ a ∈ Finset.Ioo b (n + 1), c b * c a * Nat.gcd b a := by
          dsimp [T]
          rw [Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_filter]
          congr 1
          ext a
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo]
          omega
        have hT2 : ∑ x ∈ T, c x.1 * c x.2 * Nat.gcd x.1 x.2 =
            ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Ico 1 a, c a * c b * Nat.gcd a b := by
          have hT_swap : ∑ x ∈ T, c x.1 * c x.2 * Nat.gcd x.1 x.2 =
              ∑ x ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun x => x.2 < x.1),
                c x.1 * c x.2 * Nat.gcd x.1 x.2 := by
            refine Finset.sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
            · intro x hx
              simp only [T, Finset.mem_filter, Finset.mem_product] at hx ⊢
              exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩
            · intro x y _ _ h; ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]
            · intro y hy
              simp only [T, Finset.mem_filter, Finset.mem_product] at hy ⊢
              exact ⟨(y.2, y.1), ⟨⟨hy.1.2, hy.1.1⟩, hy.2⟩, rfl⟩
            · intro x _; rw [Nat.gcd_comm]; ring
          rw [hT_swap, Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha_mem := Finset.mem_Icc.mp ha
          rw [← Finset.sum_filter]
          congr 1
          ext b
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
          omega
        rw [← hT2, hT1]
      rw [hswap]
    rw [hsplit_ab]
    have hchoose : ∀ k ∈ Finset.Icc 1 n, 2 * ((c k).choose 2 * k) = c k * (c k - 1) * k := by
      intro k _
      rw [Nat.choose_two_right]
      have hdvd : 2 ∣ c k * (c k - 1) := by
        rcases Nat.even_or_odd (c k) with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact ⟨q * (c k - 1), by rw [hq]; ring⟩
        · have hpred : c k - 1 = 2 * q := by omega
          exact ⟨c k * q, by rw [hpred]; ring⟩
      rw [← mul_assoc, Nat.mul_div_cancel' hdvd]
    rw [Nat.mul_add, Finset.mul_sum, Finset.sum_congr rfl hchoose]
    ring
  rw [hdiag_sum, hoff_sum]
  ring

end OMA.P_mo_285694

open OMA.S_mo_285694 OMA.P_mo_285694 in
theorem OMA.solution : type_of% @OMA.S_mo_285694.main := by
  intro n C
  classical
  dsimp only
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Equiv.Perm (Fin n)) (Edge n → Fin C)
  rw [Fintype.card_perm, Fintype.card_fin] at hburn
  have hcard_eq : Fintype.card (Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (Edge n → Fin C))) =
      @Fintype.card (Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (Edge n → Fin C)))
        (Fintype.ofFinite _) := by
    congr 1; exact Subsingleton.elim _ _
  rw [← hcard_eq, ← hburn]
  refine Finset.sum_congr rfl ?_
  intro σ _
  have hfix_eq : Fintype.card (MulAction.fixedBy (Edge n → Fin C) σ) =
      C ^ @Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) (Edge n)))
        (Fintype.ofFinite _) := by
    convert card_fixedBy_coloring n C σ
  rw [hfix_eq, card_edgeOrbits σ]
