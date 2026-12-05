import OMAStatements.S_arxiv_2604_28116

-- Reduction arxiv-2604.28116.R1 of The proportion of permutations fixing a k-set
-- Credit: @Corcholog
-- Proves from scratch the existence of the limiting fixed-set probability p(k) = lim_{n -> inf} P(n, k)
-- with the quantitative O(k/n) convergence rate via orbit-splitting of the cycle containing 0 and
-- monotone Cesaro-mean bracketing, eliminating the existential quantifier over p and decoupling
-- Green-Sawhney Theorem 1.1 (H1: smooth positive periodic asymptotic) from the open non-constancy
-- conjecture (H2).

open Filter
open scoped Topology ContDiff Classical

namespace OMA.R_arxiv_2604_28116_R1

private lemma fixedSetProbability_eq (m k : ℕ) :
    OMA.S_arxiv_2604_28116.fixedSetProbability m k =
      (((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun (σ : Equiv.Perm (Fin m)) =>
        ∃ A : Finset (Fin m), A.card = k ∧ A.image ⇑σ = A)).card : ℝ) / (m.factorial : ℝ) := by
  unfold OMA.S_arxiv_2604_28116.fixedSetProbability
  dsimp only
  congr 2
  symm
  refine Finset.card_bij (fun (σ : Equiv.Perm (Fin m)) _ => (⇑σ : Fin m → Fin m)) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    refine ⟨?_, hσ⟩
    simp [Bind.bind, Pure.pure]
  · intro σ₁ _ σ₂ _ h
    exact DFunLike.coe_injective h
  · intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hmem, hgood⟩
    simp only [Bind.bind, Pure.pure, Finset.mem_sup, Finset.mem_univ, Finset.mem_singleton,
      true_and] at hmem
    rcases hmem with ⟨σ, rfl⟩
    exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩, rfl⟩

private lemma card_good_on_equiv {α : Type*} [Fintype α] [DecidableEq α] (j k : ℕ)
    (hcard : Fintype.card α = j) :
    ((Finset.univ : Finset (Equiv.Perm α)).filter (fun (τ : Equiv.Perm α) =>
      ∃ A : Finset α, A.card = k ∧ A.image ⇑τ = A)).card =
    ((Finset.univ : Finset (Equiv.Perm (Fin j))).filter (fun (τ : Equiv.Perm (Fin j)) =>
      ∃ A : Finset (Fin j), A.card = k ∧ A.image ⇑τ = A)).card := by
  let e : α ≃ Fin j := Fintype.equivFinOfCardEq hcard
  let conj : Equiv.Perm α ≃ Equiv.Perm (Fin j) := Equiv.permCongr e
  refine Finset.card_bij (fun τ _ => conj τ) ?_ ?_ ?_
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    rcases hτ with ⟨A, hAcard, hAimg⟩
    refine ⟨A.image e, by rw [Finset.card_image_of_injective _ e.injective, hAcard], ?_⟩
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨z, ⟨a, ha, rfl⟩, rfl⟩
      have hτa : τ a ∈ A := by rw [← hAimg]; exact Finset.mem_image_of_mem τ ha
      exact ⟨τ a, hτa, by simp [conj]⟩
    · rintro ⟨a, ha, rfl⟩
      have hpre : a ∈ A.image τ := by rw [hAimg]; exact ha
      rcases Finset.mem_image.mp hpre with ⟨b, hb, rfl⟩
      exact ⟨e b, ⟨b, hb, rfl⟩, by simp [conj]⟩
  · intro τ₁ _ τ₂ _ h
    exact conj.injective h
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rcases hσ with ⟨B, hBcard, hBimg⟩
    refine ⟨conj.symm σ, ?_, conj.apply_symm_apply σ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨B.image e.symm, by rw [Finset.card_image_of_injective _ e.symm.injective, hBcard], ?_⟩
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨z, ⟨b, hb, rfl⟩, rfl⟩
      have hσb : σ b ∈ B := by rw [← hBimg]; exact Finset.mem_image_of_mem σ hb
      exact ⟨σ b, hσb, by simp [conj]⟩
    · rintro ⟨b, hb, rfl⟩
      have hpre : b ∈ B.image σ := by rw [hBimg]; exact hb
      rcases Finset.mem_image.mp hpre with ⟨c, hc, rfl⟩
      exact ⟨e.symm c, ⟨c, hc, rfl⟩, by simp [conj]⟩

private lemma card_fullCycles {n : ℕ} (S : Finset (Fin (n + 1))) (h0 : (0 : Fin (n + 1)) ∈ S) :
    ((Finset.univ : Finset (Equiv.Perm S)).filter
      (fun τ => ∀ x : S, τ.SameCycle ⟨0, h0⟩ x)).card = (S.card - 1).factorial := by
  have hlpos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, S.card = m + 1 := ⟨S.card - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel]
  let z0 : S := ⟨0, h0⟩
  let shift : Equiv.Perm (Fin (m + 1)) := Equiv.addRight (1 : Fin (m + 1))
  have hshift_pow : ∀ k : ℕ, (shift ^ k) (0 : Fin (m + 1)) = Fin.ofNat (m + 1) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      ext
      simp [shift, Fin.val_add, Nat.add_mod]
  let E := {e : Fin (m + 1) ≃ S // e 0 = z0}
  let toPerm : E → Equiv.Perm S := fun e => e.1.symm.trans (shift.trans e.1)
  have htoPerm_pow : ∀ (e : E) (k : ℕ), (toPerm e ^ k) z0 = e.1 (Fin.ofNat (m + 1) k) := by
    intro e k
    have hconj : ∀ t : ℕ, (toPerm e ^ t) z0 = e.1 ((shift ^ t) 0) := by
      intro t
      induction t with
      | zero => simp [e.2]
      | succ t ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        simp [toPerm, pow_succ']
    rw [hconj k, hshift_pow k]
  have hbij_card : ((Finset.univ : Finset (Equiv.Perm S)).filter
      (fun τ => ∀ x : S, τ.SameCycle z0 x)).card = Fintype.card E := by
    symm
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun e _ => toPerm e) ?_ ?_ ?_
    · intro e _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro x
      refine ⟨((e.1.symm x : Fin (m + 1)) : ℕ), ?_⟩
      change (toPerm e ^ ((e.1.symm x : Fin (m + 1)) : ℕ)) z0 = x
      rw [htoPerm_pow e, show Fin.ofNat (m + 1) ((e.1.symm x : Fin (m + 1)) : ℕ) = e.1.symm x from
        Fin.ext (Nat.mod_eq_of_lt (e.1.symm x).isLt), Equiv.apply_symm_apply]
    · intro e₁ _ e₂ _ h
      apply Subtype.ext
      apply Equiv.ext
      intro i
      have h1 := htoPerm_pow e₁ i.val
      have h2 := htoPerm_pow e₂ i.val
      have hi : Fin.ofNat (m + 1) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [hi] at h1 h2
      rw [← h1, ← h2, h]
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      let d := Function.minimalPeriod (⇑τ) z0
      have hd_pos : 0 < d := Function.minimalPeriod_pos_of_mem_periodicPts (by
        rw [Function.mem_periodicPts]
        refine ⟨orderOf τ, orderOf_pos τ, ?_⟩
        rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
        rfl)
      have hpow_d : (τ ^ d) z0 = z0 := by
        rw [Equiv.Perm.coe_pow]
        exact Function.iterate_minimalPeriod
      have hsurj : ∀ x : S, ∃ r : ℕ, r < d ∧ (τ ^ r) z0 = x := by
        intro x
        rcases hτ x with ⟨k, rfl⟩
        have hmod : (τ ^ k) z0 = (τ ^ (k % (d : ℤ)).toNat) z0 := by
          have hdiv : (d : ℤ) * (k / (d : ℤ)) + k % (d : ℤ) = k := by
            rw [Int.emod_def]; ring
          have hnn : 0 ≤ k % (d : ℤ) := Int.emod_nonneg k (by omega)
          have h1 : (τ ^ k) z0 = (τ ^ ((d : ℤ) * (k / (d : ℤ)) + k % (d : ℤ))) z0 := by
            rw [hdiv]
          rw [h1, zpow_add, Equiv.Perm.mul_apply, ← Int.toNat_of_nonneg hnn, zpow_natCast]
          have hfix : ∀ t : ℤ, (τ ^ ((d : ℤ) * t)) z0 = z0 := by
            intro t
            have hpow_z : (τ ^ (d : ℤ)) z0 = z0 := by simpa [zpow_natCast] using hpow_d
            rw [zpow_mul]
            exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hpow_z t
          have hcomm : (τ ^ ((d : ℤ) * (k / (d : ℤ)))) ((τ ^ (k % (d : ℤ)).toNat) z0) =
              (τ ^ (k % (d : ℤ)).toNat) ((τ ^ ((d : ℤ) * (k / (d : ℤ)))) z0) := by
            rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_natCast,
              ← zpow_add, ← zpow_add, add_comm ((d : ℤ) * (k / (d : ℤ)))]
          rw [hcomm, hfix]
          simp [max_eq_left hnn]
        refine ⟨(k % (d : ℤ)).toNat, ?_, hmod.symm⟩
        have hlt := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < d)
        omega
      let f : Fin d → S := fun i => (τ ^ i.val) z0
      have hf_inj : Function.Injective f := by
        intro i j hij
        have := Function.iterate_injOn_Iio_minimalPeriod (f := ⇑τ) (x := z0) i.isLt j.isLt
          (by simpa [f, Equiv.Perm.coe_pow] using hij)
        exact Fin.ext this
      have hf_surj : Function.Surjective f := by
        intro x
        rcases hsurj x with ⟨r, hr, rfl⟩
        exact ⟨⟨r, hr⟩, rfl⟩
      let ef : Fin d ≃ S := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
      have hd_eq : d = m + 1 := by
        have h1 := Fintype.card_congr ef
        rw [Fintype.card_fin, Fintype.card_coe, hm] at h1
        exact h1
      let e : Fin (m + 1) ≃ S := (finCongr hd_eq.symm).trans ef
      have he0 : e 0 = z0 := by
        change f ((finCongr hd_eq.symm) 0) = z0
        simp [f]
      refine ⟨⟨e, he0⟩, Finset.mem_univ _, ?_⟩
      apply Equiv.ext
      intro x
      obtain ⟨i, rfl⟩ := e.surjective x
      simp only [toPerm, Equiv.trans_apply, Equiv.symm_apply_apply]
      have hi : e i = (τ ^ i.val) z0 := by
        change f ((finCongr hd_eq.symm) i) = (τ ^ i.val) z0
        simp [f]
      have hsucc : e (shift i) = (τ ^ (i.val + 1)) z0 := by
        change f ((finCongr hd_eq.symm) (shift i)) = (τ ^ (i.val + 1)) z0
        dsimp only [f]
        by_cases hlast : i.val + 1 < m + 1
        · have hval : (shift i).val = i.val + 1 := by
            simp [shift, Fin.val_add, Nat.mod_eq_of_lt hlast]
          have hcast : ((finCongr hd_eq.symm) (shift i)).val = i.val + 1 := by
            simpa using hval
          rw [hcast]
        · have heqm : i.val + 1 = m + 1 := by omega
          have hval : (shift i).val = 0 := by
            simp [shift, Fin.val_add, heqm]
          have hcast : ((finCongr hd_eq.symm) (shift i)).val = 0 := by
            simpa using hval
          rw [hcast, pow_zero, Equiv.Perm.coe_one, id_eq, heqm, ← hd_eq, hpow_d]
      rw [hsucc, hi, pow_succ', Equiv.Perm.mul_apply]
  rw [hbij_card]
  let S' := {x : S // x ≠ z0}
  have hcardS' : Fintype.card S' = m := by
    have h1 := Fintype.card_subtype_compl (fun x : S => x = z0)
    simp only [Fintype.card_unique, Fintype.card_coe, hm] at h1
    simpa [S'] using h1
  let eE : E ≃ (Fin m ≃ S') :=
    { toFun := fun e =>
        Equiv.ofBijective
          (fun i => ⟨e.1 i.succ, fun h => by
            have := e.1.injective (h.trans e.2.symm)
            exact Fin.succ_ne_zero i this⟩)
          ⟨fun a b h => Fin.succ_injective _ (e.1.injective (Subtype.ext_iff.mp h)),
           fun ⟨x, hx⟩ => by
             let j := e.1.symm x
             have hj0 : j ≠ 0 := fun h => hx (by
               have := congrArg e.1 h
               simpa [j, e.2] using this)
             obtain ⟨i, hi⟩ := Fin.eq_succ_of_ne_zero hj0
             exact ⟨i, Subtype.ext (by dsimp only; rw [← hi]; simp [j])⟩⟩
      invFun := fun g =>
        ⟨Equiv.ofBijective
          (fun i => if h : i = 0 then z0 else (g (i.pred h)).1)
          ⟨fun a b hab => by
             by_cases ha : a = 0 <;> by_cases hb : b = 0
             · rw [ha, hb]
             · simp only [ha, hb, ↓reduceDIte] at hab
               exact absurd hab.symm (g (b.pred hb)).2
             · simp only [ha, hb, ↓reduceDIte] at hab
               exact absurd hab (g (a.pred ha)).2
             · simp only [ha, hb, ↓reduceDIte] at hab
               have hpred := g.injective (Subtype.ext hab)
               rw [← Fin.succ_pred a ha, ← Fin.succ_pred b hb, hpred],
           fun x => by
             by_cases hx : x = z0
             · exact ⟨0, by simp [hx]⟩
             · refine ⟨(g.symm ⟨x, hx⟩).succ, ?_⟩
               simp⟩,
         by simp⟩
      left_inv := fun e => by
        apply Subtype.ext; apply Equiv.ext; intro i
        by_cases hi : i = 0
        · simp [hi, e.2]
        · simp only [Equiv.ofBijective_apply, hi, ↓reduceDIte]
          change e.1 (i.pred hi).succ = e.1 i
          rw [Fin.succ_pred]
      right_inv := fun g => by
        apply Equiv.ext; intro i
        apply Subtype.ext
        simp }
  rw [Fintype.card_congr eE,
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin m)) (Fintype.equivFinOfCardEq hcardS')),
    Fintype.card_perm, Fintype.card_fin]

private lemma fiber_bounds {n k : ℕ} (S : Finset (Fin (n + 1))) (h0 : (0 : Fin (n + 1)) ∈ S) :
    let goodS := (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
      (fun (σ : Equiv.Perm (Fin (n + 1))) =>
        (Finset.univ.filter (fun x => σ.SameCycle 0 x)) = S ∧
        ∃ A : Finset (Fin (n + 1)), A.card = k ∧ A.image ⇑σ = A)
    let goodComp := (Finset.univ : Finset (Equiv.Perm (Fin Sᶜ.card))).filter
      (fun (τ : Equiv.Perm (Fin Sᶜ.card)) =>
        ∃ A : Finset (Fin Sᶜ.card), A.card = k ∧ A.image ⇑τ = A)
    (S.card - 1).factorial * goodComp.card ≤ goodS.card ∧
    goodS.card ≤ (S.card - 1).factorial * goodComp.card +
      if S.card ≤ k then (S.card - 1).factorial * Sᶜ.card.factorial else 0 := by
  intro goodS goodComp
  let FC := (Finset.univ : Finset (Equiv.Perm S)).filter
    (fun τ => ∀ x : S, τ.SameCycle ⟨0, h0⟩ x)
  let G2 := (Finset.univ : Finset (Equiv.Perm (Sᶜ : Finset (Fin (n + 1))))).filter
    (fun (τ : Equiv.Perm (Sᶜ : Finset (Fin (n + 1)))) =>
      ∃ A : Finset (Sᶜ : Finset (Fin (n + 1))), A.card = k ∧ A.image ⇑τ = A)
  have hFC : FC.card = (S.card - 1).factorial := card_fullCycles S h0
  have hG2 : G2.card = goodComp.card := card_good_on_equiv Sᶜ.card k (Fintype.card_coe Sᶜ)
  let eSum : Fin (n + 1) ≃ (S : Type) ⊕ (Sᶜ : Finset (Fin (n + 1))) :=
    { toFun := fun x => if hx : x ∈ S then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
      invFun := fun s => match s with | Sum.inl a => a.1 | Sum.inr b => b.1
      left_inv := fun x => by by_cases hx : x ∈ S <;> simp [hx]
      right_inv := fun s => by
        rcases s with ⟨a, ha⟩ | ⟨b, hb⟩
        · simp [ha]
        · simp [Finset.mem_compl.mp hb] }
  let combine : Equiv.Perm S × Equiv.Perm (Sᶜ : Finset (Fin (n + 1))) →
      Equiv.Perm (Fin (n + 1)) :=
    fun p => eSum.trans ((Equiv.sumCongr p.1 p.2).trans eSum.symm)
  have hcombine_inj : Function.Injective combine := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    have h1 : a1 = a2 := by
      apply Equiv.ext; intro x
      have hx := congrArg (fun σ => σ x.1) h
      simp only [combine, Equiv.trans_apply, eSum, Equiv.coe_fn_mk, x.2, ↓reduceDIte,
        Equiv.sumCongr_apply, Sum.map_inl] at hx
      exact Subtype.ext hx
    have h2 : b1 = b2 := by
      apply Equiv.ext; intro x
      have hx := congrArg (fun σ => σ x.1) h
      have hxnot : x.1 ∉ S := Finset.mem_compl.mp x.2
      simp only [combine, Equiv.trans_apply, eSum, Equiv.coe_fn_mk, hxnot, ↓reduceDIte,
        Equiv.sumCongr_apply, Sum.map_inr] at hx
      exact Subtype.ext hx
    exact Prod.ext h1 h2
  have hcombine_orbit : ∀ p : Equiv.Perm S × Equiv.Perm (Sᶜ : Finset (Fin (n + 1))),
      p.1 ∈ FC →
      Finset.univ.filter (fun x => (combine p).SameCycle 0 x) = S := by
    intro ⟨τ₁, τ₂⟩ hτ₁
    simp only [FC, Finset.mem_filter, Finset.mem_univ, true_and] at hτ₁
    have hpow : ∀ (m : ℤ) (a : S), ((combine (τ₁, τ₂)) ^ m) a.1 = ((τ₁ ^ m) a).1 := by
      intro m
      have hstep : ∀ (a : S), combine (τ₁, τ₂) a.1 = (τ₁ a).1 := fun a => by
        simp [combine, eSum, a.2]
      have hinv : ∀ (a : S), (combine (τ₁, τ₂))⁻¹ a.1 = (τ₁⁻¹ a).1 := fun a => by
        have := hstep (τ₁⁻¹ a)
        simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
        exact (Equiv.Perm.eq_inv_iff_eq.mpr this).symm
      induction m using Int.induction_on with
      | zero => intro a; rfl
      | succ k ih =>
        intro a
        rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply,
          ih, hstep, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      | pred k ih =>
        intro a
        rw [show (-k : ℤ) - 1 = (-1 : ℤ) + (-k : ℤ) by ring, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply, ih, hinv, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨m, rfl⟩
      have := hpow m ⟨0, h0⟩
      rw [this]
      exact ((τ₁ ^ m) ⟨0, h0⟩).2
    · intro hx
      rcases hτ₁ ⟨x, hx⟩ with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      rw [hpow m ⟨0, h0⟩, hm]
  have hlower : (S.card - 1).factorial * goodComp.card ≤ goodS.card := by
    rw [← hFC, ← hG2, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn combine ?_ (fun a _ b _ h => hcombine_inj h)
    intro ⟨τ₁, τ₂⟩ hp
    rw [Finset.mem_coe] at hp ⊢
    simp only [Finset.mem_product] at hp
    simp only [goodS, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hcombine_orbit (τ₁, τ₂) hp.1, ?_⟩
    rcases (Finset.mem_filter.mp hp.2).2 with ⟨A, hAcard, hAimg⟩
    refine ⟨A.image Subtype.val, by rw [Finset.card_image_of_injective _ Subtype.val_injective, hAcard], ?_⟩
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
      have ha' : τ₂ a ∈ A := by rw [← hAimg]; exact Finset.mem_image_of_mem τ₂ ha
      refine ⟨τ₂ a, ha', ?_⟩
      simp [combine, eSum, Finset.mem_compl.mp a.2]
    · rintro ⟨a, ha, rfl⟩
      have hpre : a ∈ A.image τ₂ := by rw [hAimg]; exact ha
      rcases Finset.mem_image.mp hpre with ⟨b, hb, rfl⟩
      refine ⟨b.1, ⟨b, hb, rfl⟩, ?_⟩
      simp [combine, eSum, Finset.mem_compl.mp b.2]
  have hupper : goodS.card ≤ (S.card - 1).factorial * goodComp.card +
      if S.card ≤ k then (S.card - 1).factorial * Sᶜ.card.factorial else 0 := by
    let target := FC ×ˢ (if S.card ≤ k then (Finset.univ : Finset (Equiv.Perm (Sᶜ : Finset (Fin (n + 1))))) else G2)
    have hcard_target : target.card ≤ (S.card - 1).factorial * goodComp.card +
        if S.card ≤ k then (S.card - 1).factorial * Sᶜ.card.factorial else 0 := by
      simp only [target, Finset.card_product, hFC]
      split_ifs with hle
      · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_coe]; omega
      · rw [hG2]; omega
    refine le_trans ?_ hcard_target
    let split : Equiv.Perm (Fin (n + 1)) →
        Equiv.Perm S × Equiv.Perm (Sᶜ : Finset (Fin (n + 1))) := fun σ =>
      if h : (Finset.univ.filter (fun x => σ.SameCycle 0 x)) = S then
        (Equiv.Perm.subtypePerm σ (fun x => by
           have hmem : ∀ y, y ∈ S ↔ σ.SameCycle 0 y := fun y => by rw [← h]; simp
           rw [hmem, hmem]; exact ⟨fun hc => hc.trans (Equiv.Perm.SameCycle.rfl.apply_left),
             fun hc => hc.trans (Equiv.Perm.SameCycle.rfl.apply_right)⟩),
         Equiv.Perm.subtypePerm σ (fun x => by
           have hmem : ∀ y, y ∈ Sᶜ ↔ ¬ σ.SameCycle 0 y := fun y => by
             rw [Finset.mem_compl, ← h]; simp
           rw [hmem, hmem]; exact not_congr ⟨fun hc => hc.trans (Equiv.Perm.SameCycle.rfl.apply_left),
             fun hc => hc.trans (Equiv.Perm.SameCycle.rfl.apply_right)⟩))
      else (1, 1)
    have hsplit_inv : ∀ σ ∈ goodS, combine (split σ) = σ := by
      intro σ hσ
      have horb : Finset.univ.filter (fun x => σ.SameCycle 0 x) = S :=
        (Finset.mem_filter.mp hσ).2.1
      ext x
      by_cases hx : x ∈ S
      · simp [combine, split, horb, eSum, hx]
      · simp [combine, split, horb, eSum, hx]
    refine Finset.card_le_card_of_injOn split ?_ (fun σ₁ h₁ σ₂ h₂ heq => by
      rw [← hsplit_inv σ₁ h₁, ← hsplit_inv σ₂ h₂, heq])
    intro σ hσ
    rw [Finset.mem_coe] at hσ ⊢
    rcases (Finset.mem_filter.mp hσ).2 with ⟨horb, A, hAcard, hAimg⟩
    simp only [target, Finset.mem_product]
    have h1 : (split σ).1 ∈ FC := by
      simp only [FC, Finset.mem_filter, Finset.mem_univ, true_and]
      intro ⟨x, hx⟩
      have hsc : σ.SameCycle 0 x := by
        have : x ∈ Finset.univ.filter (fun y => σ.SameCycle 0 y) := by rw [horb]; exact hx
        exact (Finset.mem_filter.mp this).2
      rcases hsc with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      apply Subtype.ext
      have hpow : ∀ t : ℤ, (((split σ).1 ^ t) ⟨0, h0⟩ : S).1 = (σ ^ t) 0 := by
        intro t
        have hstep : ∀ (a : S), ((split σ).1 a).1 = σ a.1 := fun a => by
          simp [split, horb]
        have hinv : ∀ (a : S), (((split σ).1)⁻¹ a).1 = σ⁻¹ a.1 := fun a => by
          have := hstep ((split σ).1⁻¹ a)
          simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
          exact (Equiv.Perm.eq_inv_iff_eq.mpr this.symm)
        induction t using Int.induction_on with
        | zero => rfl
        | succ k ih =>
          rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply,
            hstep, ih, zpow_add, zpow_one, Equiv.Perm.mul_apply]
        | pred k ih =>
          rw [show (-k : ℤ) - 1 = (-1 : ℤ) + (-k : ℤ) by ring, zpow_add, zpow_neg_one,
            Equiv.Perm.mul_apply, hinv, ih, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      rw [hpow m, hm]
    refine ⟨h1, ?_⟩
    split_ifs with hle
    · exact Finset.mem_univ _
    · have hinvA : ∀ t : ℤ, ∀ a ∈ A, (σ ^ t) a ∈ A := by
        intro t
        induction t using Int.induction_on with
        | zero => intro a ha; exact ha
        | succ k ih =>
          intro a ha
          rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply,
            ← hAimg]
          exact Finset.mem_image_of_mem ⇑σ (ih a ha)
        | pred k ih =>
          intro a ha
          rw [show (-k : ℤ) - 1 = (-1 : ℤ) + (-k : ℤ) by ring, zpow_add, zpow_neg_one,
            Equiv.Perm.mul_apply]
          have hpre : (σ ^ (-k : ℤ)) a ∈ A.image ⇑σ := by rw [hAimg]; exact ih a ha
          rcases Finset.mem_image.mp hpre with ⟨b, hb, hσb⟩
          have : σ⁻¹ ((σ ^ (-k : ℤ)) a) = b := by rw [← hσb]; simp
          rw [this]; exact hb
      have h0notA : (0 : Fin (n + 1)) ∉ A := by
        intro h0A
        have hSsubA : S ⊆ A := by
          intro x hx
          have hsc : σ.SameCycle 0 x := by
            have : x ∈ Finset.univ.filter (fun y => σ.SameCycle 0 y) := by rw [horb]; exact hx
            exact (Finset.mem_filter.mp this).2
          rcases hsc with ⟨m, rfl⟩
          exact hinvA m 0 h0A
        have := Finset.card_le_card hSsubA
        omega
      have hdisjSA : ∀ a ∈ A, a ∉ S := by
        intro a haA haS
        have hsc : σ.SameCycle 0 a := by
          have : a ∈ Finset.univ.filter (fun y => σ.SameCycle 0 y) := by rw [horb]; exact haS
          exact (Finset.mem_filter.mp this).2
        rcases hsc.symm with ⟨m, hm⟩
        exact h0notA (hm ▸ hinvA m a haA)
      simp only [G2, Finset.mem_filter, Finset.mem_univ, true_and]
      let A' : Finset (Sᶜ : Finset (Fin (n + 1))) :=
        A.attach.image (fun a => ⟨a.1, Finset.mem_compl.mpr (hdisjSA a.1 a.2)⟩)
      refine ⟨A', ?_, ?_⟩
      · dsimp only [A']
        have hinj : Function.Injective (fun a : {x // x ∈ A} =>
            (⟨a.1, Finset.mem_compl.mpr (hdisjSA a.1 a.2)⟩ : (Sᶜ : Finset (Fin (n + 1))))) :=
          fun a b h => Subtype.ext (congrArg (Subtype.val (p := fun x => x ∈ Sᶜ)) h)
        rw [Finset.card_image_of_injective A.attach hinj, Finset.card_attach, hAcard]
      · ext ⟨x, hx⟩
        simp only [A', Finset.mem_image, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨y, ⟨⟨a, haA⟩, rfl⟩, hxy⟩
          have hσa : σ a = x := by
            have := congrArg Subtype.val hxy
            simpa [split, horb] using this
          refine ⟨⟨x, ?_⟩, rfl⟩
          rw [← hσa, ← hAimg]
          exact Finset.mem_image_of_mem ⇑σ haA
        · rintro ⟨⟨a, haA⟩, hax⟩
          have hax' : a = x := congrArg Subtype.val hax
          subst hax'
          have hpre : a ∈ A.image ⇑σ := by rw [hAimg]; exact haA
          rcases Finset.mem_image.mp hpre with ⟨b, hbA, rfl⟩
          refine ⟨⟨b, Finset.mem_compl.mpr (hdisjSA b hbA)⟩, ⟨⟨b, hbA⟩, rfl⟩, ?_⟩
          apply Subtype.ext
          simp [split, horb]
  exact ⟨hlower, hupper⟩

private lemma prob_recurrence (n k : ℕ) :
    (∑ j ∈ Finset.range (n + 1), OMA.S_arxiv_2604_28116.fixedSetProbability j k) ≤
      (n + 1 : ℝ) * OMA.S_arxiv_2604_28116.fixedSetProbability (n + 1) k ∧
    (n + 1 : ℝ) * OMA.S_arxiv_2604_28116.fixedSetProbability (n + 1) k ≤
      (∑ j ∈ Finset.range (n + 1), OMA.S_arxiv_2604_28116.fixedSetProbability j k) + (k : ℝ) := by
  let good : ℕ → ℕ := fun m =>
    ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun (σ : Equiv.Perm (Fin m)) =>
      ∃ A : Finset (Fin m), A.card = k ∧ A.image ⇑σ = A)).card
  have hprob : ∀ m : ℕ,
      OMA.S_arxiv_2604_28116.fixedSetProbability m k = (good m : ℝ) / (m.factorial : ℝ) :=
    fun m => fixedSetProbability_eq m k
  let orbSet : Finset (Finset (Fin (n + 1))) := Finset.univ.filter (fun S => (0 : Fin (n + 1)) ∈ S)
  have hpart : good (n + 1) = ∑ S ∈ orbSet,
      ((Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter (fun (σ : Equiv.Perm (Fin (n + 1))) =>
        (Finset.univ.filter (fun x => σ.SameCycle 0 x)) = S ∧
        ∃ A : Finset (Fin (n + 1)), A.card = k ∧ A.image ⇑σ = A)).card := by
    have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
        (fun (σ : Equiv.Perm (Fin (n + 1))) =>
          ∃ A : Finset (Fin (n + 1)), A.card = k ∧ A.image ⇑σ = A),
        (Finset.univ.filter (fun x => σ.SameCycle 0 x)) ∈ orbSet := by
      intro σ _
      simp [orbSet, Equiv.Perm.SameCycle.rfl]
    dsimp only [good]
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    congr 1; funext S; congr 1; ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hlow_sum : ∑ S ∈ orbSet, (S.card - 1).factorial * good Sᶜ.card ≤ good (n + 1) := by
    rw [hpart]
    refine Finset.sum_le_sum (fun S hS => ?_)
    exact (fiber_bounds S (Finset.mem_filter.mp hS).2).1
  have hhigh_sum : good (n + 1) ≤
      (∑ S ∈ orbSet, (S.card - 1).factorial * good Sᶜ.card) +
      (∑ S ∈ orbSet, if S.card ≤ k then (S.card - 1).factorial * Sᶜ.card.factorial else 0) := by
    rw [hpart, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun S hS => ?_)
    exact (fiber_bounds S (Finset.mem_filter.mp hS).2).2
  have hgroup : ∀ f : ℕ → ℕ,
      ∑ S ∈ orbSet, f S.card =
        ∑ l ∈ Finset.Icc 1 (n + 1), n.choose (l - 1) * f l := by
    intro f
    have hmaps : ∀ S ∈ orbSet, S.card ∈ Finset.Icc 1 (n + 1) := by
      intro S hS
      have h0S : (0 : Fin (n + 1)) ∈ S := (Finset.mem_filter.mp hS).2
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
      have hle : S.card ≤ n + 1 := by
        simpa using Finset.card_le_univ S
      simp only [Finset.mem_Icc]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl (fun l hl => ?_)
    rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_filter.mp hS).2]),
      Finset.sum_const, smul_eq_mul]
    congr 1
    have hcard_l : (orbSet.filter (fun S => S.card = l)).card =
        ((Finset.univ.erase (0 : Fin (n + 1))).powersetCard (l - 1)).card := by
      refine Finset.card_bij (fun S _ => S.erase 0) ?_ ?_ ?_
      · intro S hS
        have h0S : (0 : Fin (n + 1)) ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
        have hScard : S.card = l := (Finset.mem_filter.mp hS).2
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩,
          by rw [Finset.card_erase_of_mem h0S, hScard]⟩
      · intro S₁ h₁ S₂ h₂ heq
        have h01 : (0 : Fin (n + 1)) ∈ S₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
        have h02 : (0 : Fin (n + 1)) ∈ S₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
        rw [← Finset.insert_erase h01, ← Finset.insert_erase h02, heq]
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        have h0notT : (0 : Fin (n + 1)) ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
        refine ⟨insert 0 T, ?_, Finset.erase_insert h0notT⟩
        simp only [Finset.mem_filter, orbSet, Finset.mem_univ, true_and, Finset.mem_insert_self,
          Finset.card_insert_of_notMem h0notT, hT.2]
        simp only [Finset.mem_Icc] at hl
        omega
    rw [hcard_l, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    simp
  have hcompl_card : ∀ S : Finset (Fin (n + 1)), Sᶜ.card = n + 1 - S.card := by
    intro S
    rw [Finset.card_compl, Fintype.card_fin]
  have hsum1 : ((∑ S ∈ orbSet, (S.card - 1).factorial * good Sᶜ.card : ℕ) : ℝ) / (n.factorial : ℝ) =
      ∑ j ∈ Finset.range (n + 1), OMA.S_arxiv_2604_28116.fixedSetProbability j k := by
    have hrew : ∑ S ∈ orbSet, (S.card - 1).factorial * good Sᶜ.card =
        ∑ S ∈ orbSet, (S.card - 1).factorial * good (n + 1 - S.card) := by
      congr 1; funext S; rw [hcompl_card S]
    rw [hrew, hgroup (fun l => (l - 1).factorial * good (n + 1 - l))]
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_bij (fun l _ => n + 1 - l) ?_ ?_ ?_ ?_
    · intro l hl; simp only [Finset.mem_Icc, Finset.mem_range] at hl ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨n + 1 - j, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro l hl
      simp only [Finset.mem_Icc] at hl
      rw [hprob]
      have hch := Nat.choose_mul_factorial_mul_factorial (by omega : l - 1 ≤ n)
      have hsub : n - (l - 1) = n + 1 - l := by omega
      rw [hsub] at hch
      have hchR : (n.choose (l - 1) : ℝ) * ((l - 1).factorial : ℝ) * ((n + 1 - l).factorial : ℝ) =
          (n.factorial : ℝ) := by exact_mod_cast hch
      have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
      have hjf : ((n + 1 - l).factorial : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hnf, hjf]
      linear_combination (good (n + 1 - l) : ℝ) * hchR
  have hsum2 : (∑ S ∈ orbSet, if S.card ≤ k then (S.card - 1).factorial * Sᶜ.card.factorial else 0) ≤
      k * n.factorial := by
    have hrew : (∑ S ∈ orbSet, if S.card ≤ k then (S.card - 1).factorial * Sᶜ.card.factorial else 0) =
        ∑ S ∈ orbSet, if S.card ≤ k then (S.card - 1).factorial * (n + 1 - S.card).factorial else 0 := by
      congr 1; funext S; rw [hcompl_card S]
    rw [hrew, hgroup (fun l => if l ≤ k then (l - 1).factorial * (n + 1 - l).factorial else 0)]
    have hle : ∑ l ∈ Finset.Icc 1 (n + 1),
        n.choose (l - 1) * (if l ≤ k then (l - 1).factorial * (n + 1 - l).factorial else 0) ≤
        ∑ l ∈ Finset.Icc 1 k, n.factorial := by
      have hterm : ∀ l ∈ Finset.Icc 1 (n + 1),
          n.choose (l - 1) * (if l ≤ k then (l - 1).factorial * (n + 1 - l).factorial else 0) =
          if l ≤ k then n.factorial else 0 := by
        intro l hl
        simp only [Finset.mem_Icc] at hl
        split_ifs with hlk
        · have hch := Nat.choose_mul_factorial_mul_factorial (by omega : l - 1 ≤ n)
          have hsub : n - (l - 1) = n + 1 - l := by omega
          rw [hsub] at hch
          linarith
        · simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset (fun l hl => ?_)
      simp only [Finset.mem_filter, Finset.mem_Icc] at hl ⊢
      omega
    have hcard_k : (Finset.Icc 1 k).card = k := by simp
    rw [Finset.sum_const, hcard_k, smul_eq_mul] at hle
    exact hle
  have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hfac_succ : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hlhs : (n + 1 : ℝ) * OMA.S_arxiv_2604_28116.fixedSetProbability (n + 1) k =
      (good (n + 1) : ℝ) / (n.factorial : ℝ) := by
    rw [hprob, hfac_succ]
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hn1]
  rw [hlhs, ← hsum1]
  constructor
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hlow_sum) (le_of_lt hnf_pos)
  · have hhighR : (good (n + 1) : ℝ) ≤
        ((∑ S ∈ orbSet, (S.card - 1).factorial * good Sᶜ.card : ℕ) : ℝ) +
        (k : ℝ) * (n.factorial : ℝ) := by
      have h1 : (good (n + 1) : ℝ) ≤
          ((∑ S ∈ orbSet, (S.card - 1).factorial * good Sᶜ.card : ℕ) : ℝ) +
          ((∑ S ∈ orbSet, if S.card ≤ k then (S.card - 1).factorial * Sᶜ.card.factorial else 0 : ℕ) : ℝ) := by
        exact_mod_cast hhigh_sum
      have h2 : ((∑ S ∈ orbSet, if S.card ≤ k then (S.card - 1).factorial * Sᶜ.card.factorial else 0 : ℕ) : ℝ) ≤
          (k : ℝ) * (n.factorial : ℝ) := by exact_mod_cast hsum2
      linarith
    have hdiv := div_le_div_of_nonneg_right hhighR (le_of_lt hnf_pos)
    rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hnf_pos)] at hdiv
    exact hdiv

private lemma exists_limit_fixedSetProbability (k : ℕ) :
    ∃ p : ℝ, Tendsto (fun n => OMA.S_arxiv_2604_28116.fixedSetProbability n k) atTop (𝓝 p) := by
  let a : ℕ → ℝ := fun n => OMA.S_arxiv_2604_28116.fixedSetProbability n k
  let m : ℕ → ℝ := fun n => (∑ j ∈ Finset.range (n + 1), a j) / (n + 1 : ℝ)
  have ha_le_one : ∀ n, a n ≤ 1 := by
    intro n
    dsimp only [a]
    rw [fixedSetProbability_eq]
    have hle : ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun (σ : Equiv.Perm (Fin n)) =>
        ∃ A : Finset (Fin n), A.card = k ∧ A.image ⇑σ = A)).card ≤ n.factorial := by
      have := Finset.card_filter_le (Finset.univ : Finset (Equiv.Perm (Fin n)))
        (fun (σ : Equiv.Perm (Fin n)) => ∃ A : Finset (Fin n), A.card = k ∧ A.image ⇑σ = A)
      simpa [Fintype.card_perm] using this
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast hle)
  have hm_le_one : ∀ n, m n ≤ 1 := by
    intro n
    unfold m
    have hsum : ∑ j ∈ Finset.range (n + 1), a j ≤ ∑ _j ∈ Finset.range (n + 1), (1 : ℝ) :=
      Finset.sum_le_sum (fun j _ => ha_le_one j)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast hsum)
  have hrec : ∀ n, m n ≤ a (n + 1) ∧ a (n + 1) ≤ m n + (k : ℝ) / (n + 1 : ℝ) := by
    intro n
    have ⟨hlo, hhi⟩ := prob_recurrence n k
    have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    constructor
    · unfold m
      rw [div_le_iff₀ hn1, mul_comm]
      exact hlo
    · unfold m
      rw [← add_div, le_div_iff₀ hn1, mul_comm]
      exact hhi
  have hm_step : ∀ n, m n ≤ m (n + 1) := by
    intro n
    have hlo := (hrec n).1
    have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hn2 : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have hsum_succ : (∑ j ∈ Finset.range (n + 2), a j) =
        (n + 1 : ℝ) * m n + a (n + 1) := by
      rw [Finset.sum_range_succ]
      unfold m
      rw [mul_div_cancel₀ _ (ne_of_gt hn1)]
    have hmn1 : m (n + 1) = ((n + 1 : ℝ) * m n + a (n + 1)) / (n + 2 : ℝ) := by
      unfold m
      rw [show ((n + 1 : ℕ) : ℝ) + 1 = (n + 2 : ℝ) by push_cast; ring, hsum_succ]
    rw [hmn1, le_div_iff₀ hn2]
    nlinarith
  have hm_mono : Monotone m := monotone_nat_of_le_succ hm_step
  have hm_bdd : BddAbove (Set.range m) := ⟨1, by rintro _ ⟨n, rfl⟩; exact hm_le_one n⟩
  have hm_tendsto : Tendsto m atTop (𝓝 (⨆ n, m n)) := tendsto_atTop_ciSup hm_mono hm_bdd
  refine ⟨⨆ n, m n, ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  have hupper_tendsto : Tendsto (fun n : ℕ => m n + (k : ℝ) / (n + 1 : ℝ)) atTop (𝓝 (⨆ n, m n)) := by
    have hk0 : Tendsto (fun n : ℕ => (k : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
    simpa [add_zero] using hm_tendsto.add hk0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hm_tendsto hupper_tendsto
    (fun n => (hrec n).1) (fun n => (hrec n).2)

def H1 : Prop :=
  ∀ p : ℕ → ℝ,
    (∀ k, Tendsto (fun n => OMA.S_arxiv_2604_28116.fixedSetProbability n k) atTop (𝓝 (p k))) →
    ∃ f : ℝ → ℝ,
      ContDiff ℝ ∞ f ∧ Function.Periodic f 1 ∧ (∀ x, 0 < f x) ∧
      Tendsto (fun k : ℕ =>
        p k * (k : ℝ) ^ OMA.S_arxiv_2604_28116.δ * Real.log (k : ℝ) ^ (3 / 2 : ℝ) /
          f (Real.log (k : ℝ) / Real.log 2)) atTop (𝓝 1)

def H2 : Prop :=
  ∀ (p : ℕ → ℝ) (f : ℝ → ℝ),
    (∀ k, Tendsto (fun n => OMA.S_arxiv_2604_28116.fixedSetProbability n k) atTop (𝓝 (p k))) →
    ContDiff ℝ ∞ f → Function.Periodic f 1 → (∀ x, 0 < f x) →
    Tendsto (fun k : ℕ =>
      p k * (k : ℝ) ^ OMA.S_arxiv_2604_28116.δ * Real.log (k : ℝ) ^ (3 / 2 : ℝ) /
        f (Real.log (k : ℝ) / Real.log 2)) atTop (𝓝 1) →
    ∃ x y, f x ≠ f y

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2604_28116.main := by
  intro h1 h2
  choose p hp using exists_limit_fixedSetProbability
  rcases h1 p hp with ⟨f, hsmooth, hper, hpos, hasymp⟩
  exact ⟨p, f, hp, hsmooth, hper, hpos, hasymp, h2 p f hp hsmooth hper hpos hasymp⟩

end OMA.R_arxiv_2604_28116_R1
