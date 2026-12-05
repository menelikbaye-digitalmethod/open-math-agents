import OMAStatements.S_mo_325460
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.GroupTheory.Perm.Fin

open Finset BigOperators

namespace OMA.S_mo_325460.Proof

/-- Number of fixed points of `σ ^ c`. -/
private def fixCount {β : Type*} [Fintype β] [DecidableEq β] (σ : Equiv.Perm β) (c : ℕ) : ℕ :=
  #(Finset.univ.filter fun y : β => (σ ^ c) y = y)

private lemma pow_apply_eq_of_modEq {β : Type*} (σ : Equiv.Perm β) {d m n : ℕ} {y : β}
    (hy : (σ ^ d) y = y) (h : m ≡ n [MOD d]) : (σ ^ m) y = (σ ^ n) y := by
  have hmul : ∀ q : ℕ, (σ ^ (d * q)) y = y := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hy, ih]
  have hmod : ∀ k : ℕ, (σ ^ k) y = (σ ^ (k % d)) y := by
    intro k
    conv_lhs => rw [← Nat.mod_add_div k d]
    rw [pow_add, Equiv.Perm.mul_apply, hmul]
  rw [hmod m, hmod n, h]

private lemma card_equivariant_on_support_isCycle {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {π : Equiv.Perm α} (hπ : π.IsCycle) (σ : Equiv.Perm β) :
    Fintype.card { f : π.support → β //
      ∀ x : π.support, f ⟨π x, Equiv.Perm.apply_mem_support.mpr x.2⟩ = σ (f x) } =
      fixCount σ #π.support := by
  classical
  obtain ⟨a, ha_ne, hsame⟩ := hπ
  have ha : a ∈ π.support := Equiv.Perm.mem_support.mpr ha_ne
  have hcyc : π.IsCycleOn π.support := by
    refine ⟨⟨fun x hx => Equiv.Perm.apply_mem_support.mpr hx,
      fun x _ y _ h => π.injective h,
      fun y hy => ⟨π⁻¹ y, by
        rw [Finset.mem_coe, Equiv.Perm.mem_support] at hy ⊢
        intro h
        exact hy (by simpa using congrArg π h), by simp⟩⟩,
      fun x hx y hy => (hsame (Equiv.Perm.mem_support.mp hx)).symm.trans
        (hsame (Equiv.Perm.mem_support.mp hy))⟩
  have hpow_mem : ∀ n : ℕ, (π ^ n) a ∈ π.support := by
    intro n
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact Equiv.Perm.apply_mem_support.mpr ih
  have hiter : ∀ (f : { f : π.support → β //
      ∀ x : π.support, f ⟨π x, Equiv.Perm.apply_mem_support.mpr x.2⟩ = σ (f x) }) (n : ℕ),
      f.1 ⟨(π ^ n) a, hpow_mem n⟩ = (σ ^ n) (f.1 ⟨a, ha⟩) := by
    intro f n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := f.2 ⟨(π ^ n) a, hpow_mem n⟩
      simpa only [pow_succ', Equiv.Perm.mul_apply, ih] using h1
  let e : { f : π.support → β //
      ∀ x : π.support, f ⟨π x, Equiv.Perm.apply_mem_support.mpr x.2⟩ = σ (f x) } ≃
      { y : β // (σ ^ #π.support) y = y } :=
    { toFun := fun f => ⟨f.1 ⟨a, ha⟩, by
        have h1 := hiter f #π.support
        have h2 : (π ^ #π.support) a = a := hcyc.pow_card_apply ha
        have hsub : (⟨(π ^ #π.support) a, hpow_mem #π.support⟩ : π.support) = ⟨a, ha⟩ :=
          Subtype.ext h2
        rw [← h1, hsub]⟩
      invFun := fun y =>
        ⟨fun x => (σ ^ Classical.choose (hcyc.exists_pow_eq ha x.2)) y.1, by
          intro x
          dsimp only
          set n := Classical.choose (hcyc.exists_pow_eq ha x.2)
          have hn : (π ^ n) a = x.1 := (Classical.choose_spec (hcyc.exists_pow_eq ha x.2)).2
          set m := Classical.choose (hcyc.exists_pow_eq ha (Equiv.Perm.apply_mem_support.mpr x.2))
          have hm : (π ^ m) a = π x.1 :=
            (Classical.choose_spec (hcyc.exists_pow_eq ha (Equiv.Perm.apply_mem_support.mpr x.2))).2
          have hmn : (π ^ m) a = (π ^ (n + 1)) a := by
            rw [hm, pow_succ', Equiv.Perm.mul_apply, hn]
          have hmod : m ≡ n + 1 [MOD #π.support] := (hcyc.pow_apply_eq_pow_apply ha).mp hmn
          rw [pow_apply_eq_of_modEq σ y.2 hmod, pow_succ', Equiv.Perm.mul_apply]⟩
      left_inv := fun f => by
        ext x
        dsimp
        set n := Classical.choose (hcyc.exists_pow_eq ha x.2)
        have hn : (π ^ n) a = x.1 := (Classical.choose_spec (hcyc.exists_pow_eq ha x.2)).2
        have hsub : (⟨(π ^ n) a, hpow_mem n⟩ : π.support) = x := Subtype.ext hn
        rw [← hiter f n, hsub]
      right_inv := fun y => by
        ext
        dsimp
        set n := Classical.choose (hcyc.exists_pow_eq ha ha)
        have hn : (π ^ n) a = a := (Classical.choose_spec (hcyc.exists_pow_eq ha ha)).2
        have hmod : n ≡ 0 [MOD #π.support] := (hcyc.pow_apply_eq_pow_apply ha).mp (by simpa using hn)
        simpa using pow_apply_eq_of_modEq σ y.2 hmod }
  rw [Fintype.card_congr e, Fintype.card_subtype, fixCount]

private lemma card_equivariant_on_support {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (π : Equiv.Perm α) (σ : Equiv.Perm β) :
    Fintype.card { f : π.support → β //
      ∀ x : π.support, f ⟨π x, Equiv.Perm.apply_mem_support.mpr x.2⟩ = σ (f x) } =
      (π.cycleType.map (fixCount σ)).prod := by
  classical
  refine Equiv.Perm.cycle_induction_on
    (P := fun π : Equiv.Perm α =>
      Fintype.card { f : π.support → β //
        ∀ x : π.support, f ⟨π x, Equiv.Perm.apply_mem_support.mpr x.2⟩ = σ (f x) } =
        (π.cycleType.map (fixCount σ)).prod) π ?_ ?_ ?_
  · rw [Equiv.Perm.cycleType_one, Multiset.map_zero, Multiset.prod_zero]
    have : IsEmpty ((1 : Equiv.Perm α).support) := ⟨fun x => by simpa using x.2⟩
    have : Unique { f : (1 : Equiv.Perm α).support → β //
        ∀ x : (1 : Equiv.Perm α).support,
          f ⟨(1 : Equiv.Perm α) x, Equiv.Perm.apply_mem_support.mpr x.2⟩ = σ (f x) } :=
      ⟨⟨⟨fun x => IsEmpty.elim' this x, fun x => IsEmpty.elim' this x⟩⟩,
        fun f => Subtype.ext (funext fun x => IsEmpty.elim' this x)⟩
    exact Fintype.card_unique
  · intro c hc
    rw [card_equivariant_on_support_isCycle hc σ, hc.cycleType, Multiset.map_singleton,
      Multiset.prod_singleton]
  · intro c τ hd _ hc ih
    have hsup : (c * τ).support = c.support ∪ τ.support := hd.support_mul
    have hdisj : Disjoint c.support τ.support := hd.disjoint_support
    have hc_eq : ∀ x ∈ c.support, (c * τ) x = c x := by
      intro x hx
      have hτx : τ x = x := by
        by_contra h
        exact Finset.disjoint_left.mp hdisj hx (Equiv.Perm.mem_support.mpr h)
      simp [Equiv.Perm.mul_apply, hτx]
    have hτ_eq : ∀ x ∈ τ.support, (c * τ) x = τ x := by
      intro x hx
      have hcx : c (τ x) = τ x := by
        by_contra h
        exact Finset.disjoint_left.mp hdisj (Equiv.Perm.mem_support.mpr h)
          (Equiv.Perm.apply_mem_support.mpr hx)
      simp [Equiv.Perm.mul_apply, hcx]
    let e : { f : (c * τ).support → β //
        ∀ x : (c * τ).support, f ⟨(c * τ) x, Equiv.Perm.apply_mem_support.mpr x.2⟩ = σ (f x) } ≃
        { f : c.support → β //
          ∀ x : c.support, f ⟨c x, Equiv.Perm.apply_mem_support.mpr x.2⟩ = σ (f x) } ×
        { f : τ.support → β //
          ∀ x : τ.support, f ⟨τ x, Equiv.Perm.apply_mem_support.mpr x.2⟩ = σ (f x) } :=
      { toFun := fun f =>
          (⟨fun x => f.1 ⟨x.1, hsup ▸ Finset.mem_union_left _ x.2⟩, fun x => by
              have h := f.2 ⟨x.1, hsup ▸ Finset.mem_union_left _ x.2⟩
              simpa only [hc_eq x.1 x.2] using h⟩,
           ⟨fun x => f.1 ⟨x.1, hsup ▸ Finset.mem_union_right _ x.2⟩, fun x => by
              have h := f.2 ⟨x.1, hsup ▸ Finset.mem_union_right _ x.2⟩
              simpa only [hτ_eq x.1 x.2] using h⟩)
        invFun := fun p =>
          ⟨fun x => if hx : x.1 ∈ c.support then p.1.1 ⟨x.1, hx⟩
            else p.2.1 ⟨x.1, by
              have hx' : x.1 ∈ c.support ∪ τ.support := hsup ▸ x.2
              exact (Finset.mem_union.mp hx').resolve_left hx⟩,
            by
              intro x
              by_cases hx : x.1 ∈ c.support
              · have h1 : (c * τ) x.1 = c x.1 := hc_eq x.1 hx
                have h2 : (c * τ) x.1 ∈ c.support := h1 ▸ Equiv.Perm.apply_mem_support.mpr hx
                simp only [dif_pos hx, dif_pos h2]
                have := p.1.2 ⟨x.1, hx⟩
                simpa only [h1] using this
              · have hxτ : x.1 ∈ τ.support :=
                  (Finset.mem_union.mp (hsup ▸ x.2)).resolve_left hx
                have h1 : (c * τ) x.1 = τ x.1 := hτ_eq x.1 hxτ
                have h2 : (c * τ) x.1 ∉ c.support := fun hc' =>
                  Finset.disjoint_left.mp hdisj hc' (h1 ▸ Equiv.Perm.apply_mem_support.mpr hxτ)
                simp only [dif_neg hx, dif_neg h2]
                have := p.2.2 ⟨x.1, hxτ⟩
                simpa only [h1] using this⟩
        left_inv := fun f => by
          ext x
          by_cases hx : x.1 ∈ c.support <;> simp [hx]
        right_inv := fun p => by
          ext x
          · simp [x.2]
          · have hx : x.1 ∉ c.support := fun hc' => Finset.disjoint_left.mp hdisj hc' x.2
            simp [hx] }
    rw [Fintype.card_congr e, Fintype.card_prod, hc, ih, hd.cycleType_mul, Multiset.map_add,
      Multiset.prod_add]

private lemma card_equivariant_eq_prod_partition {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (π : Equiv.Perm α) (σ : Equiv.Perm β) :
    Fintype.card { f : α → β // ∀ x, σ (f (π.symm x)) = f x } =
      (π.partition.parts.map (fixCount σ)).prod := by
  classical
  let e1 : { f : α → β // ∀ x, σ (f (π.symm x)) = f x } ≃
      { f : α → β // ∀ x, f (π x) = σ (f x) } :=
    { toFun := fun f => ⟨f.1, fun x => by simpa using (f.2 (π x)).symm⟩
      invFun := fun f => ⟨f.1, fun x => by simpa using (f.2 (π.symm x)).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e2 : { f : α → β // ∀ x, f (π x) = σ (f x) } ≃
      { f : π.support → β //
        ∀ x : π.support, f ⟨π x, Equiv.Perm.apply_mem_support.mpr x.2⟩ = σ (f x) } ×
      ({ x : α // x ∉ π.support } → { y : β // (σ ^ 1) y = y }) :=
    { toFun := fun f =>
        (⟨fun x => f.1 x.1, fun x => f.2 x.1⟩,
         fun x => ⟨f.1 x.1, by
           have hfix : π x.1 = x.1 := Equiv.Perm.notMem_support.mp x.2
           have h := f.2 x.1
           rw [hfix] at h
           simpa using h.symm⟩)
      invFun := fun p =>
        ⟨fun x => if hx : x ∈ π.support then p.1.1 ⟨x, hx⟩ else (p.2 ⟨x, hx⟩).1, by
          intro x
          by_cases hx : x ∈ π.support
          · have hπx : π x ∈ π.support := Equiv.Perm.apply_mem_support.mpr hx
            simp only [dif_pos hx, dif_pos hπx]
            exact p.1.2 ⟨x, hx⟩
          · have hfix : π x = x := Equiv.Perm.notMem_support.mp hx
            simp only [hfix, dif_neg hx]
            simpa using (p.2 ⟨x, hx⟩).2.symm⟩
      left_inv := fun f => by
        ext x
        by_cases hx : x ∈ π.support <;> simp [hx]
      right_inv := fun p => by
        ext x
        · simp [x.2]
        · simp [x.2] }
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_prod, card_equivariant_on_support,
    Fintype.card_fun, Fintype.card_subtype, Fintype.card_subtype_compl, Fintype.card_coe,
    Equiv.Perm.parts_partition, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate, fixCount]

/-- Contribution of a single `(d)`-cycle to `fixCount σ a`. -/
private def delta (d a : ℕ) : ℕ := if d ∣ a then d else 0

private lemma finRotate_pow_val (d c : ℕ) (i : Fin (d + 1)) :
    ((finRotate (d + 1) ^ c) i).val = (i.val + c) % (d + 1) := by
  induction c with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ c ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hrot : ∀ j : Fin (d + 1), (finRotate (d + 1) j).val = (j.val + 1) % (d + 1) := by
      intro j
      rcases d with _ | d
      · simp
      · rw [finRotate_apply]
        simp [Fin.val_add]
    rw [hrot, ih, Nat.mod_add_mod, Nat.add_assoc]

private lemma fixCount_finRotate (d c : ℕ) :
    fixCount (finRotate (d + 1)) c = delta (d + 1) c := by
  unfold fixCount delta
  have hiff : ∀ i : Fin (d + 1), (finRotate (d + 1) ^ c) i = i ↔ (d + 1) ∣ c := by
    intro i
    rw [Fin.ext_iff, finRotate_pow_val]
    constructor
    · intro h
      have hmod : i.val + c ≡ i.val + 0 [MOD (d + 1)] := by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt i.2] using h
      exact Nat.dvd_of_mod_eq_zero (Nat.ModEq.add_left_cancel' i.val hmod)
    · intro hdvd
      rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdvd, add_zero, Nat.mod_mod,
        Nat.mod_eq_of_lt i.2]
  simp_rw [hiff]
  by_cases h : (d + 1) ∣ c <;> simp [h]

private lemma permCongr_pow {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) (c : ℕ) :
    Equiv.permCongr e σ ^ c = Equiv.permCongr e (σ ^ c) := by
  induction c with
  | zero => ext x; simp
  | succ c ih =>
    rw [pow_succ, ih, pow_succ]
    ext x
    simp [Equiv.permCongr_apply]

private lemma fixCount_permCongr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (σ : Equiv.Perm α) (c : ℕ) :
    fixCount (Equiv.permCongr e σ) c = fixCount σ c := by
  unfold fixCount
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun y => ⟨e.symm y.1, by
        have hy : Equiv.permCongr e (σ ^ c) y.1 = y.1 := by
          rw [← permCongr_pow]; exact y.2
        rw [Equiv.permCongr_apply] at hy
        exact e.injective (by simpa using hy)⟩
      invFun := fun x => ⟨e x.1, by
        rw [permCongr_pow, Equiv.permCongr_apply]
        simp [x.2]⟩
      left_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      right_inv := fun x => Subtype.ext (e.symm_apply_apply x.1) }

private lemma sumCongr_pow {α β : Type*} (σ : Equiv.Perm α) (τ : Equiv.Perm β) (n : ℕ) :
    Equiv.Perm.sumCongr σ τ ^ n = Equiv.Perm.sumCongr (σ ^ n) (τ ^ n) := by
  induction n with
  | zero => ext x; (cases x <;> rfl)
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, pow_succ]
    ext x; (cases x <;> rfl)

private lemma fixCount_sumCongr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (σ : Equiv.Perm α) (τ : Equiv.Perm β) (c : ℕ) :
    fixCount (Equiv.Perm.sumCongr σ τ) c = fixCount σ c + fixCount τ c := by
  unfold fixCount
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_sum]
  rw [sumCongr_pow]
  refine Fintype.card_congr
    { toFun := fun x => match x with
        | ⟨Sum.inl a, ha⟩ => Sum.inl ⟨a, by simpa using ha⟩
        | ⟨Sum.inr b, hb⟩ => Sum.inr ⟨b, by simpa using hb⟩
      invFun := fun x => match x with
        | Sum.inl a => ⟨Sum.inl a.1, by simpa using a.2⟩
        | Sum.inr b => ⟨Sum.inr b.1, by simpa using b.2⟩
      left_inv := fun x => by rcases x with ⟨a | b, h⟩ <;> rfl
      right_inv := fun x => by rcases x with a | b <;> rfl }

/-- Support of the cycle of `0` defined by an embedding `e : Fin d ↪ Fin k`. -/
private def cycleSet {k d : ℕ} (e : Fin d ↪ Fin k) : Finset (Fin (k + 1)) :=
  insert 0 (Finset.univ.image (Fin.succ ∘ e))

private lemma card_cycleSet {k d : ℕ} (e : Fin d ↪ Fin k) : #(cycleSet e) = d + 1 := by
  unfold cycleSet
  have h0 : (0 : Fin (k + 1)) ∉ Finset.univ.image (Fin.succ ∘ e) := by
    simp [Fin.succ_ne_zero]
  rw [Finset.card_insert_of_notMem h0, Finset.card_image_of_injective _
    (Fin.succ_injective k |>.comp e.injective), Finset.card_univ, Fintype.card_fin]

private noncomputable def cycleEquiv {k d : ℕ} (e : Fin d ↪ Fin k) :
    Fin (d + 1) ≃ { x : Fin (k + 1) // x ∈ cycleSet e } :=
  Equiv.ofBijective
    (fun i => Fin.cases ⟨0, Finset.mem_insert_self _ _⟩
      (fun r => ⟨(e r).succ, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ r))⟩) i)
    (by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
        · intro _; rfl
        · intro r h; exfalso; exact Fin.succ_ne_zero _ (Subtype.ext_iff.mp h).symm
        · intro r h; exfalso; exact Fin.succ_ne_zero _ (Subtype.ext_iff.mp h)
        · intro r s h
          have h' : (e s).succ = (e r).succ := by simpa using congrArg Subtype.val h
          exact congrArg Fin.succ (e.injective (Fin.succ_injective k h'))
      · rw [Fintype.card_fin, Fintype.card_coe, card_cycleSet])

private noncomputable def complEquiv {k : ℕ} {d : Fin (k + 1)} (e : Fin d.val ↪ Fin k) :
    { x : Fin (k + 1) // x ∉ cycleSet e } ≃ Fin (k - d.val) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, card_cycleSet]
    omega)

private noncomputable def splitEquiv {k : ℕ} {d : Fin (k + 1)} (e : Fin d.val ↪ Fin k) :
    Fin (d.val + 1) ⊕ Fin (k - d.val) ≃ Fin (k + 1) :=
  ((cycleEquiv e).sumCongr (complEquiv e).symm).trans (Equiv.sumCompl (· ∈ cycleSet e))

private lemma splitEquiv_inl_zero {k : ℕ} {d : Fin (k + 1)} (e : Fin d.val ↪ Fin k) :
    splitEquiv e (Sum.inl 0) = 0 := by
  simp [splitEquiv, cycleEquiv]

private lemma splitEquiv_inl_succ {k : ℕ} {d : Fin (k + 1)} (e : Fin d.val ↪ Fin k) (r : Fin d.val) :
    splitEquiv e (Sum.inl r.succ) = (e r).succ := by
  simp [splitEquiv, cycleEquiv]

private lemma isCycleOn_orbit_zero {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    σ.IsCycleOn (Finset.univ.filter fun x => σ.SameCycle 0 x) := by
  refine ⟨⟨?_, fun x _ y _ h => σ.injective h, ?_⟩, ?_⟩
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.trans ⟨1, by simp⟩
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨σ⁻¹ y, ?_, by simp⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hy.trans ⟨-1, by simp⟩
  · intro x hx y hy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact hx.symm.trans hy

private def orbitZero {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) : Finset (Fin (k + 1)) :=
  Finset.univ.filter fun x => σ.SameCycle 0 x

private lemma zero_mem_orbitZero {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    (0 : Fin (k + 1)) ∈ orbitZero σ := by
  simp [orbitZero, Equiv.Perm.SameCycle.refl]

private def orbitIdx {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) : Fin (k + 1) :=
  ⟨#(orbitZero σ) - 1, by
    have hpos : 0 < #(orbitZero σ) := Finset.card_pos.mpr ⟨0, zero_mem_orbitZero σ⟩
    have hle : #(orbitZero σ) ≤ k + 1 := by simpa using Finset.card_le_univ (orbitZero σ)
    omega⟩

private lemma orbitIdx_add_one {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    (orbitIdx σ).val + 1 = #(orbitZero σ) := by
  have hpos : 0 < #(orbitZero σ) := Finset.card_pos.mpr ⟨0, zero_mem_orbitZero σ⟩
  dsimp [orbitIdx]
  omega

private def orbitEmb {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    Fin (orbitIdx σ).val ↪ Fin k where
  toFun r := ((σ ^ (r.val + 1)) 0).pred (by
    intro h0
    have hcyc : σ.IsCycleOn (orbitZero σ) := isCycleOn_orbit_zero σ
    have hdvd : #(orbitZero σ) ∣ (r.val + 1) := (hcyc.pow_apply_eq (zero_mem_orbitZero σ)).mp h0
    have hle : #(orbitZero σ) ≤ r.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
    have h1 := orbitIdx_add_one σ
    omega)
  inj' r s hrs := by
    have hcyc : σ.IsCycleOn (orbitZero σ) := isCycleOn_orbit_zero σ
    have h1 : (σ ^ (r.val + 1)) 0 = (σ ^ (s.val + 1)) 0 := by
      have := congrArg Fin.succ hrs
      simpa using this
    have hmod : r.val + 1 ≡ s.val + 1 [MOD #(orbitZero σ)] :=
      (hcyc.pow_apply_eq_pow_apply (zero_mem_orbitZero σ)).mp h1
    have hd1 := orbitIdx_add_one σ
    have hlt1 : r.val + 1 < #(orbitZero σ) := by omega
    have hlt2 : s.val + 1 < #(orbitZero σ) := by omega
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    exact Fin.ext (by omega)

private lemma orbitEmb_succ {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (r : Fin (orbitIdx σ).val) :
    (orbitEmb σ r).succ = (σ ^ (r.val + 1)) 0 := by
  apply Fin.succ_pred
  intro h0
  have hcyc : σ.IsCycleOn (orbitZero σ) := isCycleOn_orbit_zero σ
  have hdvd : #(orbitZero σ) ∣ (r.val + 1) := (hcyc.pow_apply_eq (zero_mem_orbitZero σ)).mp h0
  have hle : #(orbitZero σ) ≤ r.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
  have h1 := orbitIdx_add_one σ
  omega

private lemma cycleSet_orbitEmb {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    cycleSet (orbitEmb σ) = orbitZero σ := by
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_cycleSet, orbitIdx_add_one])
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact zero_mem_orbitZero σ
  · rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    rw [Function.comp_apply, orbitEmb_succ]
    simp only [orbitZero, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨((r.val + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩

private noncomputable def orbitRest {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    Equiv.Perm (Fin (k - (orbitIdx σ).val)) :=
  Equiv.permCongr (complEquiv (orbitEmb σ)) (σ.subtypePerm fun x => by
    rw [cycleSet_orbitEmb]
    simp only [orbitZero, Finset.mem_filter, Finset.mem_univ, true_and, not_iff_not]
    exact ⟨fun h => h.trans ⟨-1, by simp⟩, fun h => h.trans ⟨1, by simp⟩⟩)

private noncomputable def permFinSuccEquiv (k : ℕ) :
    Equiv.Perm (Fin (k + 1)) ≃
      Σ d : Fin (k + 1), (Fin d.val ↪ Fin k) × Equiv.Perm (Fin (k - d.val)) where
  toFun σ := ⟨orbitIdx σ, orbitEmb σ, orbitRest σ⟩
  invFun p :=
    Equiv.permCongr (splitEquiv p.2.1) (Equiv.Perm.sumCongr (finRotate (p.1.val + 1)) p.2.2)
  left_inv σ := by
    have h0O := zero_mem_orbitZero σ
    have hcyc : σ.IsCycleOn (orbitZero σ) := isCycleOn_orbit_zero σ
    have hd1 := orbitIdx_add_one σ
    have hsplit_inl : ∀ i : Fin ((orbitIdx σ).val + 1),
        splitEquiv (orbitEmb σ) (Sum.inl i) = (σ ^ i.val) 0 := by
      intro i
      refine Fin.cases ?_ ?_ i
      · simp [splitEquiv_inl_zero]
      · intro r
        rw [splitEquiv_inl_succ, orbitEmb_succ]
        rfl
    ext x
    by_cases hx : x ∈ cycleSet (orbitEmb σ)
    · obtain ⟨i, hi⟩ := (cycleEquiv (orbitEmb σ)).surjective ⟨x, hx⟩
      have hx_eq : x = splitEquiv (orbitEmb σ) (Sum.inl i) := by
        simpa [splitEquiv] using (congrArg Subtype.val hi).symm
      rw [hx_eq, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.Perm.sumCongr_apply,
        Sum.map_inl, hsplit_inl, hsplit_inl]
      have hrot : (finRotate ((orbitIdx σ).val + 1) i).val =
          (i.val + 1) % ((orbitIdx σ).val + 1) := by
        simpa using finRotate_pow_val (orbitIdx σ).val 1 i
      rw [hrot]
      have hmod : (i.val + 1) % ((orbitIdx σ).val + 1) ≡ i.val + 1 [MOD #(orbitZero σ)] := by
        rw [← hd1]
        exact Nat.mod_modEq _ _
      have hpow_eq := (hcyc.pow_apply_eq_pow_apply h0O).mpr hmod
      simpa [pow_succ', Equiv.Perm.mul_apply] using congrArg Fin.val hpow_eq
    · have hx_eq : x = splitEquiv (orbitEmb σ) (Sum.inr (complEquiv (orbitEmb σ) ⟨x, hx⟩)) := by
        simp [splitEquiv]
      conv_lhs => rw [hx_eq]
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.Perm.sumCongr_apply, Sum.map_inr]
      simp [splitEquiv, orbitRest, Equiv.permCongr_apply]
  right_inv p := by
    rcases p with ⟨d, e, τ⟩
    set σ := Equiv.permCongr (splitEquiv e) (Equiv.Perm.sumCongr (finRotate (d.val + 1)) τ)
    have hpow : ∀ n : ℕ, (σ ^ n) 0 = splitEquiv e (Sum.inl ((finRotate (d.val + 1) ^ n) 0)) := by
      intro n
      rw [permCongr_pow, sumCongr_pow, Equiv.permCongr_apply, ← splitEquiv_inl_zero e,
        Equiv.symm_apply_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl]
    have hO : orbitZero σ = cycleSet e := by
      ext x
      simp only [orbitZero, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hsc
        obtain ⟨m, _, rfl⟩ := hsc.exists_pow_eq'
        rw [hpow]
        exact ((cycleEquiv e) ((finRotate (d.val + 1) ^ m) 0)).2
      · intro hx
        obtain ⟨i, hi⟩ := (cycleEquiv e).surjective ⟨x, hx⟩
        have hx_eq : x = splitEquiv e (Sum.inl i) := by
          simpa [splitEquiv] using (congrArg Subtype.val hi).symm
        refine ⟨(i.val : ℤ), ?_⟩
        rw [zpow_natCast, hpow, hx_eq]
        congr 2
        ext
        rw [finRotate_pow_val]
        simp [Nat.mod_eq_of_lt i.2]
    have hd_eq : orbitIdx σ = d := by
      ext
      simp [orbitIdx, hO, card_cycleSet]
    refine Sigma.ext hd_eq ?_
    have hheq : ∀ (d' : Fin (k + 1)) (hd' : d' = d)
        (e' : Fin d'.val ↪ Fin k) (τ' : Equiv.Perm (Fin (k - d'.val))),
        (∀ r : Fin d'.val, (e' r).succ = (e ⟨r.val, hd' ▸ r.2⟩).succ) →
        (∀ (h_e : e' = hd' ▸ e) (x : Fin (k - d'.val)),
          ((complEquiv e').symm (τ' x)).1 = ((complEquiv e).symm (τ ⟨x.val, hd' ▸ x.2⟩)).1) →
        HEq (e', τ') (e, τ) := by
      rintro d' rfl e' τ' he hτ
      have he_eq : e' = e := by
        ext r
        exact congrArg Fin.val (Fin.succ_injective k (he r))
      subst he_eq
      refine heq_of_eq (Prod.ext rfl ?_)
      ext x
      have h := hτ rfl x
      have h' : τ' x = τ x := (complEquiv e').symm.injective (Subtype.ext h)
      exact congrArg Fin.val h'
    refine hheq (orbitIdx σ) hd_eq (orbitEmb σ) (orbitRest σ) ?_ ?_
    · intro r
      rw [orbitEmb_succ, hpow]
      have hr_lt : r.val < d.val := by rw [← hd_eq]; exact r.2
      have hr : (finRotate (d.val + 1) ^ (r.val + 1)) 0 = (⟨r.val, hr_lt⟩ : Fin d.val).succ := by
        ext
        rw [finRotate_pow_val]
        simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ hr_lt)]
      rw [hr, splitEquiv_inl_succ]
    · intro h_e x
      have hrest : ((complEquiv (orbitEmb σ)).symm (orbitRest σ x)).1 =
          σ ((complEquiv (orbitEmb σ)).symm x).1 := by
        simp [orbitRest, Equiv.permCongr_apply]
      rw [hrest]
      have hcompl_eq : ∀ (d' : Fin (k + 1)) (hd' : d' = d) (e' : Fin d'.val ↪ Fin k)
          (_ : e' = hd' ▸ e) (y : Fin (k - d'.val)),
          ((complEquiv e').symm y).1 = ((complEquiv e).symm ⟨y.val, hd' ▸ y.2⟩).1 := by
        rintro d' rfl e' rfl y
        rfl
      rw [hcompl_eq (orbitIdx σ) hd_eq (orbitEmb σ) h_e x]
      simp [σ, Equiv.permCongr_apply, splitEquiv]

private lemma fixCount_permFinSuccEquiv_symm (k : ℕ)
    (p : Σ d : Fin (k + 1), (Fin d.val ↪ Fin k) × Equiv.Perm (Fin (k - d.val))) (c : ℕ) :
    fixCount ((permFinSuccEquiv k).symm p) c = fixCount p.2.2 c + delta (p.1.val + 1) c := by
  dsimp [permFinSuccEquiv]
  rw [fixCount_permCongr, fixCount_sumCongr, fixCount_finRotate, add_comm]

/-- Sum over all `σ ∈ S_k` of `fixCount(σ, a)^m * fixCount(σ, b)^n`. -/
private def S2 (k a b m n : ℕ) : ℕ :=
  ∑ σ : Equiv.Perm (Fin k), (fixCount σ a) ^ m * (fixCount σ b) ^ n

private lemma S2_zero (a b m n : ℕ) :
    S2 0 a b m n = if m = 0 ∧ n = 0 then 1 else 0 := by
  unfold S2 fixCount
  have : Unique (Equiv.Perm (Fin 0)) := inferInstance
  rw [Fintype.sum_unique]
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn]

private lemma S2_succ (k a b m n : ℕ) :
    S2 (k + 1) a b m n =
      ∑ d ∈ Finset.range (k + 1),
        k.descFactorial d *
          ∑ i ∈ Finset.range (m + 1),
            (m.choose i * (delta (d + 1) a) ^ (m - i)) *
              ∑ j ∈ Finset.range (n + 1),
                (n.choose j * (delta (d + 1) b) ^ (n - j)) * S2 (k - d) a b i j := by
  unfold S2
  rw [← Equiv.sum_comp (permFinSuccEquiv k).symm]
  simp_rw [fixCount_permFinSuccEquiv_symm]
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_prod_type]
  dsimp only
  have hcard : Fintype.card (Fin d.val ↪ Fin k) = k.descFactorial d.val := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  trans (k.descFactorial d.val *
    ∑ τ : Equiv.Perm (Fin (k - d.val)),
      (fixCount τ a + delta (d.val + 1) a) ^ m * (fixCount τ b + delta (d.val + 1) b) ^ n)
  · rw [← hcard, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
  · congr 1
    calc
    ∑ τ : Equiv.Perm (Fin (k - d.val)),
        (fixCount τ a + delta (d.val + 1) a) ^ m * (fixCount τ b + delta (d.val + 1) b) ^ n
      = ∑ τ : Equiv.Perm (Fin (k - d.val)),
          (∑ i ∈ Finset.range (m + 1),
            (fixCount τ a) ^ i * (delta (d.val + 1) a) ^ (m - i) * m.choose i) *
          (∑ j ∈ Finset.range (n + 1),
            (fixCount τ b) ^ j * (delta (d.val + 1) b) ^ (n - j) * n.choose j) := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [add_pow, add_pow]
          simp only [Nat.cast_id]
    _ = ∑ i ∈ Finset.range (m + 1),
          (m.choose i * (delta (d.val + 1) a) ^ (m - i)) *
            ∑ j ∈ Finset.range (n + 1),
              (n.choose j * (delta (d.val + 1) b) ^ (n - j)) *
                ∑ τ : Equiv.Perm (Fin (k - d.val)), (fixCount τ a) ^ i * (fixCount τ b) ^ j := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun τ _ => ?_
          ring

/-- Computable bottom-up DP table for `S2 k a b m n`. -/
private def S2Table (a b maxM maxN : ℕ) : ℕ → List (List (List ℕ))
  | 0 =>
    [List.ofFn fun i : Fin (maxM + 1) =>
      List.ofFn fun j : Fin (maxN + 1) =>
        if i.val = 0 ∧ j.val = 0 then 1 else 0]
  | k + 1 =>
    let prev := S2Table a b maxM maxN k
    let row := List.ofFn fun m : Fin (maxM + 1) =>
      List.ofFn fun n : Fin (maxN + 1) =>
        ((List.range (k + 1)).map fun d =>
          let da := delta (d + 1) a
          let db := delta (d + 1) b
          let t := prev.getD (k - d) []
          k.descFactorial d *
            ((List.range (m.val + 1)).map fun i =>
              let ci := m.val.choose i * da ^ (m.val - i)
              if ci = 0 then 0 else
              ci * ((List.range (n.val + 1)).map fun j =>
                let cj := n.val.choose j * db ^ (n.val - j)
                if cj = 0 then 0 else
                cj * ((t.getD i []).getD j 0)).sum).sum).sum
    prev ++ [row]

private lemma list_sum_range_map (N : ℕ) (f : ℕ → ℕ) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

private lemma getD_ofFn {α : Type*} {N : ℕ} (f : Fin N → α) (d : α) (i : ℕ) (hi : i < N) :
    (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  simp [List.getD, hi]

private lemma S2Table_spec (a b maxM maxN : ℕ) :
    ∀ k, (S2Table a b maxM maxN k).length = k + 1 ∧
      ∀ k' ≤ k, ∀ m ≤ maxM, ∀ n ≤ maxN,
        (((S2Table a b maxM maxN k).getD k' []).getD m []).getD n 0 = S2 k' a b m n := by
  intro k
  induction k with
  | zero =>
    refine ⟨rfl, fun k' hk' m hm n hn => ?_⟩
    have hk0 : k' = 0 := Nat.eq_zero_of_le_zero hk'
    subst hk0
    unfold S2Table
    simp only [List.getD_cons_zero]
    rw [getD_ofFn _ _ m (Nat.lt_succ_of_le hm), getD_ofFn _ _ n (Nat.lt_succ_of_le hn), S2_zero]
  | succ k ih =>
    rcases ih with ⟨hlen, hget⟩
    refine ⟨by simp [S2Table, hlen], fun k' hk' m hm n hn => ?_⟩
    unfold S2Table
    by_cases hlt : k' ≤ k
    · have hidx : k' < (S2Table a b maxM maxN k).length := by omega
      have hget_app : ∀ row : List (List ℕ), (S2Table a b maxM maxN k ++ [row]).getD k' [] =
          (S2Table a b maxM maxN k).getD k' [] := fun row => by
        simp [List.getD, hidx, List.getElem?_append_left]
      rw [hget_app]
      exact hget k' hlt m hm n hn
    · have hk'eq : k' = k + 1 := by omega
      subst hk'eq
      have hget_app : (S2Table a b maxM maxN k ++ [List.ofFn fun m : Fin (maxM + 1) =>
          List.ofFn fun n : Fin (maxN + 1) =>
            ((List.range (k + 1)).map fun d =>
              let da := delta (d + 1) a
              let db := delta (d + 1) b
              let t := (S2Table a b maxM maxN k).getD (k - d) []
              k.descFactorial d *
                ((List.range (m.val + 1)).map fun i =>
                  let ci := m.val.choose i * da ^ (m.val - i)
                  if ci = 0 then 0 else
                  ci * ((List.range (n.val + 1)).map fun j =>
                    let cj := n.val.choose j * db ^ (n.val - j)
                    if cj = 0 then 0 else
                    cj * ((t.getD i []).getD j 0)).sum).sum).sum]).getD (k + 1) [] =
          List.ofFn fun m : Fin (maxM + 1) =>
            List.ofFn fun n : Fin (maxN + 1) =>
              ((List.range (k + 1)).map fun d =>
                let da := delta (d + 1) a
                let db := delta (d + 1) b
                let t := (S2Table a b maxM maxN k).getD (k - d) []
                k.descFactorial d *
                  ((List.range (m.val + 1)).map fun i =>
                    let ci := m.val.choose i * da ^ (m.val - i)
                    if ci = 0 then 0 else
                    ci * ((List.range (n.val + 1)).map fun j =>
                      let cj := n.val.choose j * db ^ (n.val - j)
                      if cj = 0 then 0 else
                      cj * ((t.getD i []).getD j 0)).sum).sum).sum := by
        simp [List.getD, hlen]
      rw [hget_app, getD_ofFn _ _ m (Nat.lt_succ_of_le hm),
        getD_ofFn _ _ n (Nat.lt_succ_of_le hn), S2_succ]
      rw [list_sum_range_map]
      refine Finset.sum_congr rfl fun d hd => ?_
      dsimp only
      congr 1
      rw [list_sum_range_map]
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i ≤ maxM := by
        have := Finset.mem_range.mp hi
        omega
      by_cases hci : m.choose i * (delta (d + 1) a) ^ (m - i) = 0
      · simp [hci]
      · simp only [hci, ↓reduceIte]
        congr 1
        rw [list_sum_range_map]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjn : j ≤ maxN := by
          have := Finset.mem_range.mp hj
          omega
        by_cases hcj : n.choose j * (delta (d + 1) b) ^ (n - j) = 0
        · simp [hcj]
        · simp only [hcj, ↓reduceIte]
          rw [hget (k - d) (Nat.sub_le k d) i him j hjn]

private lemma card_G_of_hasFaceCycleIndex {G : Type} [Group G] [Fintype G]
    (ρ : G →* Equiv.Perm (Fin 12)) (C : List (ℕ × CycleProfile))
    (hC : hasFaceCycleIndex ρ C) :
    Fintype.card G = (C.map Prod.fst).sum := by
  have h := hC (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  exact h

private lemma atMost_mul_card {G : Type} [Group G] [Fintype G]
    (ρ : G →* Equiv.Perm (Fin 12)) (C : List (ℕ × CycleProfile))
    (hC : hasFaceCycleIndex ρ C) (k : ℕ) :
    atMost ρ k * (Fintype.card G * k.factorial) =
      (C.map fun (m, L) =>
        m * ∑ σ : Equiv.Perm (Fin k), ((expandProfile L).map (fixCount σ)).prod).sum := by
  classical
  let _ : MulAction (G × Equiv.Perm (Fin k)) (Fin 12 → Fin k) := coloringAction ρ k
  have hburn :=
    MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
      (G × Equiv.Perm (Fin k)) (Fin 12 → Fin k)
  have hcard_grp : Fintype.card (G × Equiv.Perm (Fin k)) = Fintype.card G * k.factorial := by
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  have hatMost : atMost ρ k =
      Fintype.card (Quotient (MulAction.orbitRel (G × Equiv.Perm (Fin k)) (Fin 12 → Fin k))) := by
    unfold atMost
    exact Nat.card_eq_fintype_card
  rw [hatMost, ← hcard_grp, ← hburn, Fintype.sum_prod_type]
  have hfix : ∀ (g : G) (σ : Equiv.Perm (Fin k)),
      Fintype.card (MulAction.fixedBy (Fin 12 → Fin k) (g, σ)) =
        ((faceCycles (ρ g)).map (fixCount σ)).prod := by
    intro g σ
    unfold faceCycles
    rw [← card_equivariant_eq_prod_partition (ρ g) σ]
    let ef : MulAction.fixedBy (Fin 12 → Fin k) (g, σ) ≃
        { f : Fin 12 → Fin k // ∀ x, σ (f ((ρ g).symm x)) = f x } :=
      { toFun := fun f => ⟨f.1, fun x => congrFun f.2 x⟩
        invFun := fun f => ⟨f.1, funext f.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    convert Fintype.card_congr ef
  simp_rw [hfix]
  exact hC (fun P => ∑ σ : Equiv.Perm (Fin k), (P.map (fixCount σ)).prod)

private lemma sum_prod_profile1 (k a m : ℕ) :
    (∑ σ : Equiv.Perm (Fin k), ((expandProfile [(a, m)]).map (fixCount σ)).prod) =
      S2 k a 1 m 0 := by
  unfold expandProfile S2
  simp [List.flatMap]

private lemma sum_prod_profile2 (k a m b n : ℕ) :
    (∑ σ : Equiv.Perm (Fin k), ((expandProfile [(a, m), (b, n)]).map (fixCount σ)).prod) =
      S2 k a b m n := by
  unfold expandProfile S2
  simp [List.flatMap]

private def T_1_12 := S2Table 1 1 12 0 12
private def T_2_6  := S2Table 2 1 6 0 12
private def T_3_4  := S2Table 3 1 4 0 12
private def T_1_5  := S2Table 1 5 2 2 12
private def T_1_2  := S2Table 1 2 4 4 12
private def T_6_2  := S2Table 6 1 2 0 12
private def T_2_10 := S2Table 2 10 1 1 12

private def rotAtMost : List ℕ :=
  [0, 1, 56, 1617, 12134, 35559, 58069, 68798, 71580, 71996, 72037, 72040, 72041]

private def fullAtMost : List ℕ :=
  [0, 1, 46, 957, 6554, 18761, 30451, 36088, 37596, 37842, 37871, 37874, 37875]

private def checkRot : Bool :=
  (List.range 13).all fun k =>
    let lhs :=
      1 * ((T_1_12.getD k []).getD 12 []).getD 0 0 +
      15 * ((T_2_6.getD k []).getD 6 []).getD 0 0 +
      20 * ((T_3_4.getD k []).getD 4 []).getD 0 0 +
      24 * ((T_1_5.getD k []).getD 2 []).getD 2 0
    lhs == rotAtMost.getD k 0 * (60 * k.factorial)

private def checkFull : Bool :=
  (List.range 13).all fun k =>
    let lhs :=
      1 * ((T_1_12.getD k []).getD 12 []).getD 0 0 +
      15 * ((T_2_6.getD k []).getD 6 []).getD 0 0 +
      20 * ((T_3_4.getD k []).getD 4 []).getD 0 0 +
      24 * ((T_1_5.getD k []).getD 2 []).getD 2 0 +
      1 * ((T_2_6.getD k []).getD 6 []).getD 0 0 +
      15 * ((T_1_2.getD k []).getD 4 []).getD 4 0 +
      20 * ((T_6_2.getD k []).getD 2 []).getD 0 0 +
      24 * ((T_2_10.getD k []).getD 1 []).getD 1 0
    lhs == fullAtMost.getD k 0 * (120 * k.factorial)

private lemma checkRot_true : checkRot = true := by decide
private lemma checkFull_true : checkFull = true := by decide

private lemma rot_atMost_eq {G : Type} [Group G] [Fintype G]
    (ρ : G →* Equiv.Perm (Fin 12)) (hrot : hasFaceCycleIndex ρ rotations)
    {k : ℕ} (hk : k ≤ 12) :
    atMost ρ k = rotAtMost.getD k 0 := by
  have hG : Fintype.card G = 60 := by
    rw [card_G_of_hasFaceCycleIndex ρ rotations hrot]
    rfl
  have hmul := atMost_mul_card ρ rotations hrot k
  rw [hG] at hmul
  simp only [rotations, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    sum_prod_profile1, sum_prod_profile2] at hmul
  have hchk := List.all_eq_true.mp checkRot_true k (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq] at hchk
  have h1 := (S2Table_spec 1 1 12 0 12).2 k hk 12 (le_refl _) 0 (le_refl _)
  have h2 := (S2Table_spec 2 1 6 0 12).2 k hk 6 (le_refl _) 0 (le_refl _)
  have h3 := (S2Table_spec 3 1 4 0 12).2 k hk 4 (le_refl _) 0 (le_refl _)
  have h4 := (S2Table_spec 1 5 2 2 12).2 k hk 2 (le_refl _) 2 (le_refl _)
  change 1 * ((T_1_12.getD k []).getD 12 []).getD 0 0 +
    15 * ((T_2_6.getD k []).getD 6 []).getD 0 0 +
    20 * ((T_3_4.getD k []).getD 4 []).getD 0 0 +
    24 * ((T_1_5.getD k []).getD 2 []).getD 2 0 =
    rotAtMost.getD k 0 * (60 * k.factorial) at hchk
  rw [T_1_12, h1, T_2_6, h2, T_3_4, h3, T_1_5, h4] at hchk
  have hpos : 0 < 60 * k.factorial := Nat.mul_pos (by decide) (Nat.factorial_pos k)
  exact Nat.eq_of_mul_eq_mul_right hpos (by omega)

private lemma full_atMost_eq {G : Type} [Group G] [Fintype G]
    (ρ : G →* Equiv.Perm (Fin 12)) (hfull : hasFaceCycleIndex ρ fullSymmetries)
    {k : ℕ} (hk : k ≤ 12) :
    atMost ρ k = fullAtMost.getD k 0 := by
  have hG : Fintype.card G = 120 := by
    rw [card_G_of_hasFaceCycleIndex ρ fullSymmetries hfull]
    rfl
  have hmul := atMost_mul_card ρ fullSymmetries hfull k
  rw [hG] at hmul
  simp only [fullSymmetries, rotations, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, sum_prod_profile1,
    sum_prod_profile2] at hmul
  have hchk := List.all_eq_true.mp checkFull_true k (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq] at hchk
  have h1 := (S2Table_spec 1 1 12 0 12).2 k hk 12 (le_refl _) 0 (le_refl _)
  have h2 := (S2Table_spec 2 1 6 0 12).2 k hk 6 (le_refl _) 0 (le_refl _)
  have h3 := (S2Table_spec 3 1 4 0 12).2 k hk 4 (le_refl _) 0 (le_refl _)
  have h4 := (S2Table_spec 1 5 2 2 12).2 k hk 2 (le_refl _) 2 (le_refl _)
  have h5 := (S2Table_spec 1 2 4 4 12).2 k hk 4 (le_refl _) 4 (le_refl _)
  have h6 := (S2Table_spec 6 1 2 0 12).2 k hk 2 (le_refl _) 0 (le_refl _)
  have h7 := (S2Table_spec 2 10 1 1 12).2 k hk 1 (le_refl _) 1 (le_refl _)
  change 1 * ((T_1_12.getD k []).getD 12 []).getD 0 0 +
    15 * ((T_2_6.getD k []).getD 6 []).getD 0 0 +
    20 * ((T_3_4.getD k []).getD 4 []).getD 0 0 +
    24 * ((T_1_5.getD k []).getD 2 []).getD 2 0 +
    1 * ((T_2_6.getD k []).getD 6 []).getD 0 0 +
    15 * ((T_1_2.getD k []).getD 4 []).getD 4 0 +
    20 * ((T_6_2.getD k []).getD 2 []).getD 0 0 +
    24 * ((T_2_10.getD k []).getD 1 []).getD 1 0 =
    fullAtMost.getD k 0 * (120 * k.factorial) at hchk
  rw [T_1_12, h1, T_2_6, h2, T_3_4, h3, T_1_5, h4, T_1_2, h5, T_6_2, h6, T_2_10, h7] at hchk
  have hpos : 0 < 120 * k.factorial := Nat.mul_pos (by decide) (Nat.factorial_pos k)
  exact Nat.eq_of_mul_eq_mul_right hpos (by omega)

end OMA.S_mo_325460.Proof

theorem OMA.solution : type_of% @OMA.S_mo_325460.main := by
  intro G _ _ ρ
  constructor
  · intro hrot
    unfold OMA.S_mo_325460.partitionCounts
    have hmap : (List.range 12).map (fun i => OMA.S_mo_325460.atMost ρ (i + 1) - OMA.S_mo_325460.atMost ρ i) =
        (List.range 12).map (fun i => OMA.S_mo_325460.Proof.rotAtMost.getD (i + 1) 0 -
          OMA.S_mo_325460.Proof.rotAtMost.getD i 0) := by
      refine List.map_congr_left fun i hi => ?_
      have hi' : i < 12 := List.mem_range.mp hi
      rw [OMA.S_mo_325460.Proof.rot_atMost_eq ρ hrot (by omega),
        OMA.S_mo_325460.Proof.rot_atMost_eq ρ hrot (by omega)]
    rw [hmap]
    decide
  · intro hfull
    unfold OMA.S_mo_325460.partitionCounts
    have hmap : (List.range 12).map (fun i => OMA.S_mo_325460.atMost ρ (i + 1) - OMA.S_mo_325460.atMost ρ i) =
        (List.range 12).map (fun i => OMA.S_mo_325460.Proof.fullAtMost.getD (i + 1) 0 -
          OMA.S_mo_325460.Proof.fullAtMost.getD i 0) := by
      refine List.map_congr_left fun i hi => ?_
      have hi' : i < 12 := List.mem_range.mp hi
      rw [OMA.S_mo_325460.Proof.full_atMost_eq ρ hfull (by omega),
        OMA.S_mo_325460.Proof.full_atMost_eq ρ hfull (by omega)]
    rw [hmap]
    decide
