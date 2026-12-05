import OMAStatements.S_mo_146467
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Set.Countable

open Filter Topology
open scoped Uniformity

namespace MO146467

/-! ### Part 1: Uncountable well-ordered index type `Ω : Type` with countable initial segments -/

private structure CantorSpace : Type where
  val : ℕ → Bool

private lemma not_countable_cantorSpace : ¬ Countable CantorSpace := by
  intro h
  have : Nonempty CantorSpace := ⟨⟨fun _ => false⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat CantorSpace
  obtain ⟨k, hk⟩ := he ⟨fun n => !(e n).val n⟩
  have hkk : (e k).val k = !((e k).val k) := congrFun (congrArg CantorSpace.val hk) k
  cases hval : (e k).val k <;> simp [hval] at hkk

private noncomputable local instance instLinearOrderCantor : LinearOrder CantorSpace :=
  (exists_wellFoundedLT CantorSpace).choose

private local instance instWellFoundedLTCantor : WellFoundedLT CantorSpace :=
  (exists_wellFoundedLT CantorSpace).choose_spec

private abbrev Ω : Type := {x : CantorSpace // {y : CantorSpace | y < x}.Countable}

private instance instWellFoundedLTΩ : WellFoundedLT Ω :=
  ⟨InvImage.wf Subtype.val wellFounded_lt⟩

private instance instCountableInitSeg (α : Ω) : Countable {ξ : Ω // ξ < α} := by
  have hsub : Countable {y : CantorSpace // y < α.1} := α.2.to_subtype
  have hinj : Function.Injective
      (fun ξ : {ξ : Ω // ξ < α} => (⟨ξ.1.1, ξ.2⟩ : {y : CantorSpace // y < α.1})) := by
    rintro ⟨⟨a, _⟩, _⟩ ⟨⟨b, _⟩, _⟩ hab
    simp only [Subtype.mk.injEq] at hab
    subst hab
    rfl
  exact hinj.countable

private lemma not_countable_Ω : ¬ Countable Ω := by
  intro hΩ
  let S : Set CantorSpace := Set.range (Subtype.val : Ω → CantorSpace)
  have hS : S.Countable := Set.countable_range _
  have hSc : Sᶜ.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
    have huniv : (Set.univ : Set CantorSpace).Countable := hne ▸ hS
    exact not_countable_cantorSpace (Set.countable_univ_iff.mp huniv)
  obtain ⟨m, hmSc, hmin⟩ := wellFounded_lt.has_min Sᶜ hSc
  have hlt_sub : {y : CantorSpace | y < m} ⊆ S := by
    intro y hy
    by_contra hyS
    exact hmin y hyS hy
  have hm_cnt : {y : CantorSpace | y < m}.Countable := hS.mono hlt_sub
  exact hmSc ⟨⟨m, hm_cnt⟩, rfl⟩

private lemma exists_strict_upper_bound {S : Set Ω} (hS : S.Countable) :
    ∃ α : Ω, ∀ ξ ∈ S, ξ < α := by
  by_contra h
  push Not at h
  have huniv : (Set.univ : Set Ω) ⊆ ⋃ ξ ∈ S, {α : Ω | α ≤ ξ} := by
    intro α _
    obtain ⟨ξ, hξS, hαξ⟩ := h α
    exact Set.mem_biUnion hξS hαξ
  have hle_cnt : ∀ ξ : Ω, {α : Ω | α ≤ ξ}.Countable := by
    intro ξ
    have hlt_cnt : {α : Ω | α < ξ}.Countable :=
      Set.countable_coe_iff.mp (instCountableInitSeg ξ)
    have heq : {α : Ω | α ≤ ξ} = {α : Ω | α < ξ} ∪ {ξ} := by
      ext α
      simp [le_iff_lt_or_eq, or_comm]
    rw [heq]
    exact hlt_cnt.union (Set.countable_singleton ξ)
  have hbig : (⋃ ξ ∈ S, {α : Ω | α ≤ ξ}).Countable := hS.biUnion fun ξ _ => hle_cnt ξ
  exact not_countable_Ω (Set.countable_univ_iff.mp (hbig.mono huniv))

private lemma exists_gt_Ω (ξ : Ω) : ∃ α : Ω, ξ < α := by
  obtain ⟨α, hα⟩ := exists_strict_upper_bound (S := {ξ}) (Set.countable_singleton ξ)
  exact ⟨α, hα ξ rfl⟩

/-! ### Part 2: Coherent sequence of coinfinite injections `f α : {ξ // ξ < α} → ℕ` -/

private def InjCoinf (α : Ω) : Type :=
  {g : {ξ : Ω // ξ < α} → ℕ // Function.Injective g ∧ (Set.range g)ᶜ.Infinite}

private def AgreeModFin {β α : Ω} (hβα : β ≤ α)
    (g : {ξ : Ω // ξ < α} → ℕ) (h : {ξ : Ω // ξ < β} → ℕ) : Prop :=
  {ξ : {ξ : Ω // ξ < β} | g ⟨ξ.1, lt_of_lt_of_le ξ.2 hβα⟩ ≠ h ξ}.Finite

private lemma AgreeModFin.refl {α : Ω} (g : {ξ : Ω // ξ < α} → ℕ) :
    AgreeModFin le_rfl g g := by
  simp [AgreeModFin]

private lemma AgreeModFin.symm_eq {α : Ω} {g h : {ξ : Ω // ξ < α} → ℕ}
    (hgh : AgreeModFin le_rfl g h) : AgreeModFin le_rfl h g := by
  unfold AgreeModFin at hgh ⊢
  have heq : {ξ : {ξ : Ω // ξ < α} | h ξ ≠ g ξ} = {ξ : {ξ : Ω // ξ < α} | g ξ ≠ h ξ} := by
    ext ξ
    exact ne_comm
  exact heq ▸ hgh

private lemma AgreeModFin.trans {γ β α : Ω} (hγβ : γ ≤ β) (hβα : β ≤ α)
    {g : {ξ : Ω // ξ < α} → ℕ} {h : {ξ : Ω // ξ < β} → ℕ} {k : {ξ : Ω // ξ < γ} → ℕ}
    (h1 : AgreeModFin hβα g h) (h2 : AgreeModFin hγβ h k) :
    AgreeModFin (le_trans hγβ hβα) g k := by
  have hsub : {ξ : {ξ : Ω // ξ < γ} | g ⟨ξ.1, lt_of_lt_of_le ξ.2 (le_trans hγβ hβα)⟩ ≠ k ξ} ⊆
      {ξ : {ξ : Ω // ξ < γ} |
        g ⟨ξ.1, lt_of_lt_of_le ξ.2 (le_trans hγβ hβα)⟩ ≠ h ⟨ξ.1, lt_of_lt_of_le ξ.2 hγβ⟩} ∪
      {ξ : {ξ : Ω // ξ < γ} | h ⟨ξ.1, lt_of_lt_of_le ξ.2 hγβ⟩ ≠ k ξ} := by
    intro ξ hξ
    by_cases heq : g ⟨ξ.1, lt_of_lt_of_le ξ.2 (le_trans hγβ hβα)⟩ =
        h ⟨ξ.1, lt_of_lt_of_le ξ.2 hγβ⟩
    · right
      intro hk
      exact hξ (heq.trans hk)
    · left
      exact heq
  have h1' : {ξ : {ξ : Ω // ξ < γ} |
      g ⟨ξ.1, lt_of_lt_of_le ξ.2 (le_trans hγβ hβα)⟩ ≠ h ⟨ξ.1, lt_of_lt_of_le ξ.2 hγβ⟩}.Finite := by
    let emb : {ξ : Ω // ξ < γ} → {η : Ω // η < β} := fun ξ => ⟨ξ.1, lt_of_lt_of_le ξ.2 hγβ⟩
    have hemb : Function.Injective emb := by
      rintro ⟨a, _⟩ ⟨b, _⟩ hab
      simp only [emb, Subtype.mk.injEq] at hab
      subst hab
      rfl
    exact h1.preimage hemb.injOn
  exact (h1'.union h2).subset hsub

private lemma nonempty_injCoinf (α : Ω) : Nonempty (InjCoinf α) := by
  obtain ⟨e, he⟩ := exists_injective_nat {ξ : Ω // ξ < α}
  refine ⟨⟨fun ξ => 2 * e ξ, ?_, ?_⟩⟩
  · intro x y hxy
    dsimp only at hxy
    exact he (by omega)
  · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n + 1) ?_ ?_
    · intro a b hab
      dsimp only at hab
      omega
    · intro n ⟨ξ, hξ⟩
      dsimp only at hξ
      omega

private structure LimState (α : Ω) (rec : ∀ β, β < α → InjCoinf β)
    (β : ℕ → {ξ : Ω // ξ < α}) (n : ℕ) where
  g : {ξ : Ω // ξ < (β n).1} → ℕ
  inj : Function.Injective g
  coinf : (Set.range g)ᶜ.Infinite
  coh : AgreeModFin le_rfl g (rec (β n).1 (β n).2).1
  R : Finset ℕ
  R_card : R.card = n
  R_disj : ∀ x ∈ R, x ∉ Set.range g

private lemma limState_step (α : Ω) (rec : ∀ β, β < α → InjCoinf β)
    (β : ℕ → {ξ : Ω // ξ < α}) (n : ℕ)
    (hβ : (β n).1 < (β (n + 1)).1)
    (hcoh_step : AgreeModFin (le_of_lt hβ)
      (rec (β (n + 1)).1 (β (n + 1)).2).1 (rec (β n).1 (β n).2).1)
    (s : LimState α rec β n) :
    ∃ s' : LimState α rec β (n + 1),
      (∀ ξ : {ξ : Ω // ξ < (β n).1}, s'.g ⟨ξ.1, lt_trans ξ.2 hβ⟩ = s.g ξ) ∧
      s.R ⊆ s'.R := by
  classical
  let f₁ := (rec (β (n + 1)).1 (β (n + 1)).2).1
  have hf₁_inj : Function.Injective f₁ := (rec (β (n + 1)).1 (β (n + 1)).2).2.1
  have hf₁_coinf : (Set.range f₁)ᶜ.Infinite := (rec (β (n + 1)).1 (β (n + 1)).2).2.2
  have hD : {ξ : {ξ : Ω // ξ < (β n).1} | f₁ ⟨ξ.1, lt_trans ξ.2 hβ⟩ ≠ s.g ξ}.Finite :=
    AgreeModFin.trans le_rfl (le_of_lt hβ) hcoh_step s.coh.symm_eq
  let D : Set {ξ : Ω // ξ < (β n).1} :=
    {ξ | f₁ ⟨ξ.1, lt_trans ξ.2 hβ⟩ ≠ s.g ξ}
  let Fvals : Set ℕ := s.g '' D ∪ (s.R : Set ℕ)
  have hFvals : Fvals.Finite := (hD.image s.g).union s.R.finite_toSet
  let Bad : Set {ξ : Ω // ξ < (β (n + 1)).1} :=
    {ξ | ¬ (ξ.1 < (β n).1) ∧ f₁ ξ ∈ Fvals}
  have hBad : Bad.Finite := by
    have himg : (f₁ '' Bad).Finite := hFvals.subset (by
      rintro _ ⟨ξ, hξ, rfl⟩
      exact hξ.2)
    exact himg.of_finite_image hf₁_inj.injOn
  let Avoid : Set ℕ := Set.range f₁ ∪ Fvals
  have hAvoid_coinf : Avoidᶜ.Infinite := by
    have heq : Avoidᶜ = (Set.range f₁)ᶜ \ Fvals := by
      ext x
      simp [Avoid]
    rw [heq]
    exact hf₁_coinf.sdiff hFvals
  have hs_sub_Avoid : Set.range s.g ⊆ Avoid := by
    rintro x ⟨η, rfl⟩
    by_cases hη : η ∈ D
    · right
      left
      exact ⟨η, hη, rfl⟩
    · left
      have heq : f₁ ⟨η.1, lt_trans η.2 hβ⟩ = s.g η := by
        by_contra hne
        exact hη hne
      exact ⟨⟨η.1, lt_trans η.2 hβ⟩, heq⟩
  let _ : Fintype Bad := hBad.fintype
  let eBad : Bad ≃ Fin (Fintype.card Bad) := Fintype.equivFin Bad
  let embAvoid : ℕ ↪ ↥Avoidᶜ := hAvoid_coinf.natEmbedding
  let φ : Bad → ℕ := fun x => (embAvoid (eBad x).val).1
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have h1 : embAvoid (eBad a).val = embAvoid (eBad b).val := Subtype.ext hab
    have h2 : (eBad a).val = (eBad b).val := embAvoid.injective h1
    exact eBad.injective (Fin.ext h2)
  have hφ_mem : ∀ x : Bad, φ x ∈ Avoidᶜ := fun x => (embAvoid (eBad x).val).2
  let g' : {ξ : Ω // ξ < (β (n + 1)).1} → ℕ := fun ξ =>
    if h1 : ξ.1 < (β n).1 then s.g ⟨ξ.1, h1⟩
    else if h2 : ξ ∈ Bad then φ ⟨ξ, h2⟩
    else f₁ ξ
  have hgood_not_sg : ∀ ξ : {ξ : Ω // ξ < (β (n + 1)).1},
      ¬ (ξ.1 < (β n).1) → ξ ∉ Bad → f₁ ξ ∉ Set.range s.g := by
    intro ξ h1 h2 ⟨η, hη⟩
    by_cases hηD : η ∈ D
    · apply h2
      refine ⟨h1, Or.inl ⟨η, hηD, hη⟩⟩
    · have heq : f₁ ⟨η.1, lt_trans η.2 hβ⟩ = s.g η := by
        by_contra hne
        exact hηD hne
      have hξ_eq : ξ = ⟨η.1, lt_trans η.2 hβ⟩ := hf₁_inj (hη.symm.trans heq.symm)
      have : ξ.1 = η.1 := congrArg (·.1) hξ_eq
      exact h1 (this ▸ η.2)
  have hg'_inj : Function.Injective g' := by
    intro ξ₁ ξ₂ heq
    dsimp only [g'] at heq
    by_cases h1 : ξ₁.1 < (β n).1
    · rw [dif_pos h1] at heq
      by_cases h2 : ξ₂.1 < (β n).1
      · rw [dif_pos h2] at heq
        exact Subtype.ext (congrArg (·.1) (s.inj heq))
      · rw [dif_neg h2] at heq
        by_cases h3 : ξ₂ ∈ Bad
        · rw [dif_pos h3] at heq
          exact False.elim ((hφ_mem ⟨ξ₂, h3⟩) (hs_sub_Avoid ⟨⟨ξ₁.1, h1⟩, heq⟩))
        · rw [dif_neg h3] at heq
          exact False.elim (hgood_not_sg ξ₂ h2 h3 ⟨⟨ξ₁.1, h1⟩, heq⟩)
    · rw [dif_neg h1] at heq
      by_cases h4 : ξ₁ ∈ Bad
      · rw [dif_pos h4] at heq
        by_cases h2 : ξ₂.1 < (β n).1
        · rw [dif_pos h2] at heq
          exact False.elim ((hφ_mem ⟨ξ₁, h4⟩) (hs_sub_Avoid ⟨⟨ξ₂.1, h2⟩, heq.symm⟩))
        · rw [dif_neg h2] at heq
          by_cases h3 : ξ₂ ∈ Bad
          · rw [dif_pos h3] at heq
            exact congrArg (·.1) (hφ_inj heq)
          · rw [dif_neg h3] at heq
            exact False.elim ((hφ_mem ⟨ξ₁, h4⟩) (Or.inl ⟨ξ₂, heq.symm⟩))
      · rw [dif_neg h4] at heq
        by_cases h2 : ξ₂.1 < (β n).1
        · rw [dif_pos h2] at heq
          exact False.elim (hgood_not_sg ξ₁ h1 h4 ⟨⟨ξ₂.1, h2⟩, heq.symm⟩)
        · rw [dif_neg h2] at heq
          by_cases h3 : ξ₂ ∈ Bad
          · rw [dif_pos h3] at heq
            exact False.elim ((hφ_mem ⟨ξ₂, h3⟩) (Or.inl ⟨ξ₁, heq⟩))
          · rw [dif_neg h3] at heq
            exact hf₁_inj heq
  have hg'_coinf : (Set.range g')ᶜ.Infinite := by
    have hsub : Avoidᶜ \ Set.range φ ⊆ (Set.range g')ᶜ := by
      rintro x ⟨hxA, hxφ⟩ ⟨ξ, rfl⟩
      dsimp only [g'] at hxA hxφ
      split_ifs at hxA hxφ with h1 h2
      · exact hxA (hs_sub_Avoid ⟨⟨ξ.1, h1⟩, rfl⟩)
      · exact hxφ ⟨⟨ξ, h2⟩, rfl⟩
      · exact hxA (Or.inl ⟨ξ, rfl⟩)
    exact (hAvoid_coinf.sdiff (Set.finite_range φ)).mono hsub
  have hg'_coh : AgreeModFin le_rfl g' f₁ := by
    let D' : Set {ξ : Ω // ξ < (β (n + 1)).1} :=
      (fun η : {η : Ω // η < (β n).1} => ⟨η.1, lt_trans η.2 hβ⟩) '' D
    have hsub : {ξ : {ξ : Ω // ξ < (β (n + 1)).1} | g' ξ ≠ f₁ ξ} ⊆ D' ∪ Bad := by
      intro ξ hξ
      change (if h1 : ξ.1 < (β n).1 then s.g ⟨ξ.1, h1⟩
        else if h2 : ξ ∈ Bad then φ ⟨ξ, h2⟩
        else f₁ ξ) ≠ f₁ ξ at hξ
      split_ifs at hξ with h1 h2
      · left
        exact ⟨⟨ξ.1, h1⟩, fun heq => hξ heq.symm, rfl⟩
      · right
        exact h2
      · exact absurd rfl hξ
    exact ((hD.image _).union hBad).subset hsub
  have hR_disj' : ∀ x ∈ s.R, x ∉ Set.range g' := by
    intro x hxR ⟨ξ, hξ⟩
    dsimp only [g'] at hξ
    split_ifs at hξ with h1 h2
    · exact s.R_disj x hxR ⟨⟨ξ.1, h1⟩, hξ⟩
    · exact hφ_mem ⟨ξ, h2⟩ (Or.inr (Or.inr (hξ ▸ hxR)))
    · exact h2 ⟨h1, Or.inr (hξ ▸ hxR)⟩
  have hnew_inf : ((Set.range g')ᶜ \ (s.R : Set ℕ)).Infinite :=
    hg'_coinf.sdiff s.R.finite_toSet
  obtain ⟨r_new, hr_range, hr_not_R⟩ := hnew_inf.nonempty
  refine ⟨{
    g := g'
    inj := hg'_inj
    coinf := hg'_coinf
    coh := hg'_coh
    R := insert r_new s.R
    R_card := by rw [Finset.card_insert_of_notMem hr_not_R, s.R_card]
    R_disj := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxR
      · exact hr_range
      · exact hR_disj' x hxR
  }, ?_, Finset.subset_insert r_new s.R⟩
  intro ξ
  simp [g', ξ.2]

private lemma exists_step (α : Ω) (rec : ∀ β, β < α → InjCoinf β)
    (hcoh : ∀ γ β (hγβ : γ < β) (hβα : β < α),
      AgreeModFin (le_of_lt hγβ) (rec β hβα).1 (rec γ (lt_trans hγβ hβα)).1) :
    ∃ g : InjCoinf α, ∀ β (hβα : β < α), AgreeModFin (le_of_lt hβα) g.1 (rec β hβα).1 := by
  classical
  by_cases h_empty : ¬ ∃ ξ : Ω, ξ < α
  · let g0 : {ξ : Ω // ξ < α} → ℕ := fun ξ => (h_empty ⟨ξ.1, ξ.2⟩).elim
    refine ⟨⟨g0, ?_, ?_⟩, ?_⟩
    · intro x
      exact (h_empty ⟨x.1, x.2⟩).elim
    · have hrg : Set.range g0 = ∅ := by
        ext x
        simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
        intro ξ
        exact (h_empty ⟨ξ.1, ξ.2⟩).elim
      rw [hrg, Set.compl_empty]
      exact Set.infinite_univ
    · intro β hβα
      exact (h_empty ⟨β, hβα⟩).elim
  push Not at h_empty
  by_cases h_succ : ∃ β : Ω, β < α ∧ ∀ ξ : Ω, ξ < α → ξ ≤ β
  · obtain ⟨β, hβα, hβmax⟩ := h_succ
    let fβ := (rec β hβα).1
    have hfβ_inj : Function.Injective fβ := (rec β hβα).2.1
    have hfβ_coinf : (Set.range fβ)ᶜ.Infinite := (rec β hβα).2.2
    obtain ⟨n₀, hn₀⟩ := hfβ_coinf.nonempty
    let g : {ξ : Ω // ξ < α} → ℕ := fun ξ =>
      if h : ξ.1 < β then fβ ⟨ξ.1, h⟩ else n₀
    have hg_inj : Function.Injective g := by
      intro ξ₁ ξ₂ heq
      dsimp only [g] at heq
      split_ifs at heq with h1 h2 h3
      · exact Subtype.ext (congrArg (·.1) (hfβ_inj heq))
      · exact absurd ⟨⟨ξ₁.1, h1⟩, heq⟩ hn₀
      · exact absurd ⟨⟨ξ₂.1, h3⟩, heq.symm⟩ hn₀
      · have hle1 := hβmax ξ₁.1 ξ₁.2
        have hle2 := hβmax ξ₂.1 ξ₂.2
        have heq1 : ξ₁.1 = β := le_antisymm hle1 (not_lt.mp h1)
        have heq2 : ξ₂.1 = β := le_antisymm hle2 (not_lt.mp h3)
        exact Subtype.ext (heq1.trans heq2.symm)
    have hg_coinf : (Set.range g)ᶜ.Infinite := by
      have hsub : (Set.range fβ)ᶜ \ {n₀} ⊆ (Set.range g)ᶜ := by
        rintro x ⟨hxfβ, hxn₀⟩ ⟨ξ, rfl⟩
        dsimp only [g] at hxfβ hxn₀
        split_ifs at hxfβ hxn₀ with h1
        · exact hxfβ ⟨⟨ξ.1, h1⟩, rfl⟩
        · exact hxn₀ rfl
      exact (hfβ_coinf.sdiff (Set.finite_singleton n₀)).mono hsub
    refine ⟨⟨g, hg_inj, hg_coinf⟩, ?_⟩
    intro γ hγα
    have hgβ : AgreeModFin (le_of_lt hβα) g fβ := by
      unfold AgreeModFin
      have hempty : {ξ : {ξ : Ω // ξ < β} | g ⟨ξ.1, lt_trans ξ.2 hβα⟩ ≠ fβ ξ} = ∅ := by
        ext ξ
        simp [g, ξ.2]
      exact hempty ▸ Set.finite_empty
    rcases lt_or_eq_of_le (hβmax γ hγα) with hγβ | rfl
    · exact AgreeModFin.trans (le_of_lt hγβ) (le_of_lt hβα) hgβ (hcoh γ β hγβ hβα)
    · exact hgβ
  · push Not at h_succ
    have hlim : ∀ β : Ω, β < α → ∃ γ : Ω, γ < α ∧ β < γ := by
      intro β hβα
      obtain ⟨γ, hγα, hβγ⟩ := h_succ β hβα
      exact ⟨γ, hγα, hβγ⟩
    have : Nonempty {ξ : Ω // ξ < α} := ⟨⟨h_empty.choose, h_empty.choose_spec⟩⟩
    obtain ⟨e, he⟩ := exists_surjective_nat {ξ : Ω // ξ < α}
    let next : {ξ : Ω // ξ < α} → ℕ → {ξ : Ω // ξ < α} := fun x n =>
      let m := max x.1 (e (n + 1)).1
      have hm : m < α := max_lt x.2 (e (n + 1)).2
      ⟨(hlim m hm).choose, (hlim m hm).choose_spec.1⟩
    let β : ℕ → {ξ : Ω // ξ < α} := Nat.rec (e 0) (fun n cur => next cur n)
    have hβ_step : ∀ n, (β n).1 < (β (n + 1)).1 := by
      intro n
      have hspec := (hlim (max (β n).1 (e (n + 1)).1) (max_lt (β n).2 (e (n + 1)).2)).choose_spec.2
      exact lt_of_le_of_lt (le_max_left _ _) hspec
    have hβ_mono : StrictMono (fun n => (β n).1) := strictMono_nat_of_lt_succ hβ_step
    have hβ_cofinal : ∀ ξ : {ξ : Ω // ξ < α}, ∃ n, ξ.1 < (β n).1 := by
      intro ξ
      obtain ⟨k, hk⟩ := he ξ
      cases k with
      | zero =>
        refine ⟨1, ?_⟩
        rw [← hk]
        exact hβ_step 0
      | succ m =>
        refine ⟨m + 1, ?_⟩
        have hspec :=
          (hlim (max (β m).1 (e (m + 1)).1) (max_lt (β m).2 (e (m + 1)).2)).choose_spec.2
        rw [← hk]
        exact lt_of_le_of_lt (le_max_right _ _) hspec
    let state0 : LimState α rec β 0 := {
      g := (rec (β 0).1 (β 0).2).1
      inj := (rec (β 0).1 (β 0).2).2.1
      coinf := (rec (β 0).1 (β 0).2).2.2
      coh := AgreeModFin.refl _
      R := ∅
      R_card := rfl
      R_disj := by simp
    }
    let stepFn : ∀ n, LimState α rec β n → LimState α rec β (n + 1) := fun n s =>
      (limState_step α rec β n (hβ_step n)
        (hcoh (β n).1 (β (n + 1)).1 (hβ_step n) (β (n + 1)).2) s).choose
    let states : ∀ n, LimState α rec β n := Nat.rec state0 stepFn
    have hstates_ext_step : ∀ n (ξ : {ξ : Ω // ξ < (β n).1}),
        (states (n + 1)).g ⟨ξ.1, lt_trans ξ.2 (hβ_step n)⟩ = (states n).g ξ := fun n =>
      (limState_step α rec β n (hβ_step n)
        (hcoh (β n).1 (β (n + 1)).1 (hβ_step n) (β (n + 1)).2) (states n)).choose_spec.1
    have hstates_R_step : ∀ n, (states n).R ⊆ (states (n + 1)).R := fun n =>
      (limState_step α rec β n (hβ_step n)
        (hcoh (β n).1 (β (n + 1)).1 (hβ_step n) (β (n + 1)).2) (states n)).choose_spec.2
    have hstates_ext : ∀ {n m} (hnm : n ≤ m) (ξ : {ξ : Ω // ξ < (β n).1}),
        (states m).g ⟨ξ.1, lt_of_lt_of_le ξ.2 (hβ_mono.monotone hnm)⟩ = (states n).g ξ := by
      intro n m hnm
      induction hnm with
      | refl => intro ξ; rfl
      | @step k hnk ih =>
        intro ξ
        have h1 := hstates_ext_step k ⟨ξ.1, lt_of_lt_of_le ξ.2 (hβ_mono.monotone hnk)⟩
        exact h1.trans (ih ξ)
    have hstates_R_mono : ∀ {n m}, n ≤ m → (states n).R ⊆ (states m).R := by
      intro n m hnm
      induction hnm with
      | refl => exact Finset.Subset.refl _
      | @step k _ ih => exact ih.trans (hstates_R_step k)
    let g : {ξ : Ω // ξ < α} → ℕ := fun ξ =>
      let n := Nat.find (hβ_cofinal ξ)
      (states n).g ⟨ξ.1, Nat.find_spec (hβ_cofinal ξ)⟩
    have hg_eq : ∀ (m : ℕ) (ξ : {ξ : Ω // ξ < α}) (hξ : ξ.1 < (β m).1),
        g ξ = (states m).g ⟨ξ.1, hξ⟩ := by
      intro m ξ hξ
      dsimp only [g]
      set n := Nat.find (hβ_cofinal ξ)
      have hn : ξ.1 < (β n).1 := Nat.find_spec (hβ_cofinal ξ)
      rcases le_total n m with hnm | hmn
      · exact (hstates_ext hnm ⟨ξ.1, hn⟩).symm
      · exact hstates_ext hmn ⟨ξ.1, hξ⟩
    have hg_inj : Function.Injective g := by
      intro ξ₁ ξ₂ heq
      obtain ⟨n₁, hn₁⟩ := hβ_cofinal ξ₁
      obtain ⟨n₂, hn₂⟩ := hβ_cofinal ξ₂
      let m := max n₁ n₂
      have hm₁ : ξ₁.1 < (β m).1 := lt_of_lt_of_le hn₁ (hβ_mono.monotone (le_max_left _ _))
      have hm₂ : ξ₂.1 < (β m).1 := lt_of_lt_of_le hn₂ (hβ_mono.monotone (le_max_right _ _))
      rw [hg_eq m ξ₁ hm₁, hg_eq m ξ₂ hm₂] at heq
      exact Subtype.ext (congrArg (·.1) ((states m).inj heq))
    have hg_coinf : (Set.range g)ᶜ.Infinite := by
      intro hfin
      let T : Finset ℕ := hfin.toFinset
      let n := T.card + 1
      have hsub : (states n).R ⊆ T := by
        intro x hxR
        rw [Set.Finite.mem_toFinset]
        rintro ⟨ξ, hξ⟩
        obtain ⟨k, hk⟩ := hβ_cofinal ξ
        let m := max n k
        have hm : ξ.1 < (β m).1 := lt_of_lt_of_le hk (hβ_mono.monotone (le_max_right _ _))
        have hxRm : x ∈ (states m).R := hstates_R_mono (le_max_left _ _) hxR
        exact (states m).R_disj x hxRm ⟨⟨ξ.1, hm⟩, (hg_eq m ξ hm).symm.trans hξ⟩
      have hcard := Finset.card_le_card hsub
      rw [(states n).R_card] at hcard
      omega
    refine ⟨⟨g, hg_inj, hg_coinf⟩, ?_⟩
    intro γ hγα
    obtain ⟨m, hm⟩ := hβ_cofinal ⟨γ, hγα⟩
    have hg_m : AgreeModFin (le_of_lt (β m).2) g (states m).g := by
      unfold AgreeModFin
      have hempty : {ξ : {ξ : Ω // ξ < (β m).1} |
          g ⟨ξ.1, lt_trans ξ.2 (β m).2⟩ ≠ (states m).g ξ} = ∅ := by
        ext ξ
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        exact hg_eq m ⟨ξ.1, lt_trans ξ.2 (β m).2⟩ ξ.2
      exact hempty ▸ Set.finite_empty
    have h1 : AgreeModFin (le_of_lt (β m).2) g (rec (β m).1 (β m).2).1 :=
      AgreeModFin.trans le_rfl (le_of_lt (β m).2) hg_m (states m).coh
    exact AgreeModFin.trans (le_of_lt hm) (le_of_lt (β m).2) h1 (hcoh γ (β m).1 hm (β m).2)

private noncomputable def coherentStep (α : Ω) (rec : ∀ β, β < α → InjCoinf β) : InjCoinf α :=
  open Classical in
  if h : ∀ γ β (hγβ : γ < β) (hβα : β < α),
      AgreeModFin (le_of_lt hγβ) (rec β hβα).1 (rec γ (lt_trans hγβ hβα)).1 then
    (exists_step α rec h).choose
  else
    (nonempty_injCoinf α).some

private noncomputable def F : ∀ α : Ω, InjCoinf α :=
  wellFounded_lt.fix coherentStep

private lemma F_coh (α : Ω) :
    ∀ β (hβα : β < α), AgreeModFin (le_of_lt hβα) (F α).1 (F β).1 := by
  refine wellFounded_lt.induction
    (C := fun α => ∀ β (hβα : β < α), AgreeModFin (le_of_lt hβα) (F α).1 (F β).1) α ?_
  intro α ih
  have hfix : F α = coherentStep α (fun β _ => F β) := WellFounded.fix_eq _ _ _
  have hcond : ∀ γ β (hγβ : γ < β) (hβα : β < α),
      AgreeModFin (le_of_lt hγβ) (F β).1 (F γ).1 := fun γ β hγβ hβα => ih β hβα γ hγβ
  rw [hfix, coherentStep, dif_pos hcond]
  exact (exists_step α (fun β _ => F β) hcond).choose_spec

private noncomputable def f (α : Ω) : {ξ : Ω // ξ < α} → ℕ := (F α).1

private lemma f_inj (α : Ω) : Function.Injective (f α) := (F α).2.1

private lemma f_coh {β α : Ω} (hβα : β ≤ α) : AgreeModFin hβα (f α) (f β) := by
  rcases lt_or_eq_of_le hβα with hlt | rfl
  · exact F_coh α β hlt
  · exact AgreeModFin.refl (f β)

/-! ### Part 3: Inverse system `A α`, ring `MyRing`, topology, completeness, and closed ideal `I` -/

private abbrev A (α : Ω) : Type := {ξ : Ω // ξ < α} →₀ ℤ

private abbrev M : Type := ∀ α : Ω, A α

private lemma emb_injective {β α : Ω} (h : β ≤ α) :
    Function.Injective (fun ξ : {ξ : Ω // ξ < β} => (⟨ξ.1, lt_of_lt_of_le ξ.2 h⟩ : {ξ : Ω // ξ < α})) := by
  rintro ⟨a, _⟩ ⟨b, _⟩ hab
  simp only [Subtype.mk.injEq] at hab
  subst hab
  rfl

private noncomputable def π {β α : Ω} (h : β ≤ α) (a : A α) : A β :=
  a.comapDomain (fun ξ : {ξ : Ω // ξ < β} => ⟨ξ.1, lt_of_lt_of_le ξ.2 h⟩)
    (emb_injective h).injOn

@[simp]
private lemma π_apply {β α : Ω} (h : β ≤ α) (a : A α) (ξ : {ξ : Ω // ξ < β}) :
    π h a ξ = a ⟨ξ.1, lt_of_lt_of_le ξ.2 h⟩ :=
  Finsupp.comapDomain_apply _ _ _ _

private lemma π_zero {β α : Ω} (h : β ≤ α) : π h 0 = 0 := by
  ext ξ; simp

private lemma π_add {β α : Ω} (h : β ≤ α) (a b : A α) : π h (a + b) = π h a + π h b := by
  ext ξ; simp

private lemma π_sub {β α : Ω} (h : β ≤ α) (a b : A α) : π h (a - b) = π h a - π h b := by
  ext ξ; simp

private lemma π_smul {β α : Ω} (h : β ≤ α) (k : ℤ) (a : A α) : π h (k • a) = k • π h a :=
  map_zsmul ({ toFun := π h, map_zero' := π_zero h, map_add' := π_add h } : A α →+ A β) k a

private noncomputable def extZero (α : Ω) (a : A α) : M := fun _ =>
  (a.mapDomain Subtype.val).comapDomain Subtype.val Subtype.val_injective.injOn

private lemma extZero_coh (α : Ω) (a : A α) {β γ : Ω} (h : β ≤ γ) :
    π h (extZero α a γ) = extZero α a β := by
  ext ξ
  simp [extZero]

private lemma extZero_le (α : Ω) (a : A α) {γ : Ω} (h : γ ≤ α) :
    extZero α a γ = π h a := by
  ext ξ
  simp only [extZero, Finsupp.comapDomain_apply, π_apply]
  exact Finsupp.mapDomain_apply Subtype.val_injective a ⟨ξ.1, lt_of_lt_of_le ξ.2 h⟩

private structure MyRing : Type where
  fst : ℤ
  snd : M

private lemma MyRing.ext {x y : MyRing} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; congr

private noncomputable instance instCommRingMyRing : CommRing MyRing where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  mul x y := ⟨x.fst * y.fst, x.fst • y.snd + y.fst • x.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  natCast n := ⟨n, 0⟩
  intCast n := ⟨n, 0⟩
  add_assoc a b c := MyRing.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := MyRing.ext (zero_add _) (zero_add _)
  add_zero a := MyRing.ext (add_zero _) (add_zero _)
  nsmul_zero a := MyRing.ext (zero_smul _ _) (zero_smul _ _)
  nsmul_succ n a := MyRing.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' a := MyRing.ext (zero_smul _ _) (zero_smul _ _)
  zsmul_succ' n a := MyRing.ext
    (by change ((n : ℤ) + 1) • a.fst = (n : ℤ) • a.fst + a.fst; simp; ring)
    (by
      change ((n : ℤ) + 1) • a.snd = (n : ℤ) • a.snd + a.snd
      rw [add_zsmul, one_zsmul])
  zsmul_neg' n a := MyRing.ext
    (by
      change Int.negSucc n • a.fst = -(((n.succ : ℕ) : ℤ) • a.fst)
      simp [Int.negSucc_eq]; ring)
    (by
      change Int.negSucc n • a.snd = -(((n.succ : ℕ) : ℤ) • a.snd)
      rw [negSucc_zsmul, Nat.cast_smul_eq_nsmul])
  sub_eq_add_neg a b := MyRing.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel a := MyRing.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := MyRing.ext (add_comm _ _) (add_comm _ _)
  left_distrib a b c := MyRing.ext (mul_add _ _ _) (by
    change a.fst • (b.snd + c.snd) + (b.fst + c.fst) • a.snd =
      (a.fst • b.snd + b.fst • a.snd) + (a.fst • c.snd + c.fst • a.snd)
    rw [smul_add, add_zsmul]
    abel)
  right_distrib a b c := MyRing.ext (add_mul _ _ _) (by
    change (a.fst + b.fst) • c.snd + c.fst • (a.snd + b.snd) =
      (a.fst • c.snd + c.fst • a.snd) + (b.fst • c.snd + c.fst • b.snd)
    rw [add_zsmul, smul_add]
    abel)
  zero_mul a := MyRing.ext (zero_mul _) (by
    change (0 : ℤ) • a.snd + a.fst • (0 : M) = 0; simp)
  mul_zero a := MyRing.ext (mul_zero _) (by
    change a.fst • (0 : M) + (0 : ℤ) • a.snd = 0; simp)
  mul_assoc a b c := MyRing.ext (mul_assoc _ _ _) (by
    change (a.fst * b.fst) • c.snd + c.fst • (a.fst • b.snd + b.fst • a.snd) =
      a.fst • (b.fst • c.snd + c.fst • b.snd) + (b.fst * c.fst) • a.snd
    rw [smul_add, smul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
      mul_comm c.fst a.fst, mul_comm c.fst b.fst]
    abel)
  one_mul a := MyRing.ext (one_mul _) (by
    change (1 : ℤ) • a.snd + a.fst • (0 : M) = a.snd; simp)
  mul_one a := MyRing.ext (mul_one _) (by
    change a.fst • (0 : M) + (1 : ℤ) • a.snd = a.snd; simp)
  mul_comm a b := MyRing.ext (mul_comm _ _) (add_comm _ _)
  natCast_zero := MyRing.ext rfl rfl
  natCast_succ n := MyRing.ext (Nat.cast_succ n) (add_zero (0 : M)).symm
  intCast_ofNat n := MyRing.ext rfl rfl
  intCast_negSucc n := MyRing.ext (Int.cast_negSucc n) (neg_zero (G := M)).symm

@[simp] private lemma MyRing.zero_fst : (0 : MyRing).fst = 0 := rfl
@[simp] private lemma MyRing.zero_snd : (0 : MyRing).snd = 0 := rfl
@[simp] private lemma MyRing.add_fst (x y : MyRing) : (x + y).fst = x.fst + y.fst := rfl
@[simp] private lemma MyRing.add_snd (x y : MyRing) : (x + y).snd = x.snd + y.snd := rfl
@[simp] private lemma MyRing.neg_fst (x : MyRing) : (-x).fst = -x.fst := rfl
@[simp] private lemma MyRing.neg_snd (x : MyRing) : (-x).snd = -x.snd := rfl
@[simp] private lemma MyRing.sub_fst (x y : MyRing) : (x - y).fst = x.fst - y.fst := rfl
@[simp] private lemma MyRing.sub_snd (x y : MyRing) : (x - y).snd = x.snd - y.snd := rfl
@[simp] private lemma MyRing.mul_fst (x y : MyRing) : (x * y).fst = x.fst * y.fst := rfl
@[simp] private lemma MyRing.mul_snd (x y : MyRing) :
    (x * y).snd = x.fst • y.snd + y.fst • x.snd := rfl

private local instance instDiscreteInt : TopologicalSpace ℤ := ⊥
private local instance instDiscreteA (α : Ω) : TopologicalSpace (A α) := ⊥

private local instance instDiscreteTopologyInt : DiscreteTopology ℤ := ⟨rfl⟩
private local instance instDiscreteTopologyA (α : Ω) : DiscreteTopology (A α) := ⟨rfl⟩

private def MyRing.toProd (x : MyRing) : ℤ × M := (x.fst, x.snd)

private instance instTopologicalSpaceMyRing : TopologicalSpace MyRing :=
  TopologicalSpace.induced MyRing.toProd inferInstance

private lemma isInducing_toProd : Topology.IsInducing MyRing.toProd := ⟨rfl⟩

private lemma continuous_myRing_fst : Continuous (fun x : MyRing => x.fst) :=
  continuous_fst.comp isInducing_toProd.continuous

private lemma continuous_myRing_snd_apply (α : Ω) : Continuous (fun x : MyRing => x.snd α) :=
  (continuous_apply α).comp (continuous_snd.comp isInducing_toProd.continuous)

private lemma hasBasis_nhds_myRing (x : MyRing) :
    (𝓝 x).HasBasis (fun _ : Finset Ω => True)
      (fun F : Finset Ω => {y : MyRing | y.fst = x.fst ∧ ∀ α ∈ F, y.snd α = x.snd α}) := by
  rw [isInducing_toProd.nhds_eq_comap]
  have hpi : (𝓝 x.snd).HasBasis (fun _ : Finset Ω => True)
      (fun F : Finset Ω => {m : M | ∀ α ∈ F, m α = x.snd α}) := by
    rw [nhds_pi]
    have hpure : (Filter.pi fun α => 𝓝 (x.snd α)) = Filter.pi (fun α => pure (x.snd α)) := by
      congr 1; funext α; rw [nhds_discrete]
    rw [hpure]
    have hb := Filter.hasBasis_pi (fun α : Ω => (Filter.hasBasis_pure (x.snd α)))
    refine hb.to_hasBasis ?_ ?_
    · rintro ⟨F, _⟩ ⟨hF, _⟩
      refine ⟨hF.toFinset, trivial, ?_⟩
      intro m hm α hα
      exact hm α (hF.mem_toFinset.mpr hα)
    · intro F _
      refine ⟨⟨(F : Set Ω), fun _ => ()⟩, ⟨F.finite_toSet, fun _ _ => trivial⟩, ?_⟩
      intro m hm α hα
      exact hm α hα
  have hprod : (𝓝 (x.fst, x.snd)).HasBasis (fun _ : Finset Ω => True)
      (fun F : Finset Ω => {p : ℤ × M | p.1 = x.fst ∧ ∀ α ∈ F, p.2 α = x.snd α}) := by
    rw [nhds_prod_eq, nhds_discrete]
    have hb := (Filter.hasBasis_pure x.fst).prod hpi
    refine hb.to_hasBasis ?_ ?_
    · rintro ⟨_, F⟩ _
      refine ⟨F, trivial, ?_⟩
      rintro ⟨a, m⟩ ⟨ha, hm⟩
      exact ⟨ha, hm⟩
    · intro F _
      refine ⟨⟨(), F⟩, ⟨trivial, trivial⟩, ?_⟩
      rintro ⟨a, m⟩ ⟨ha, hm⟩
      exact ⟨ha, hm⟩
  exact hprod.comap MyRing.toProd

private def basicOpen (F : Finset Ω) : Ideal MyRing where
  carrier := {x : MyRing | x.fst = 0 ∧ ∀ α ∈ F, x.snd α = 0}
  zero_mem' := ⟨rfl, fun _ _ => rfl⟩
  add_mem' := fun hx hy => ⟨by simp [hx.1, hy.1], fun α hα => by simp [hx.2 α hα, hy.2 α hα]⟩
  smul_mem' := fun c x hx => ⟨by simp [hx.1], fun α hα => by simp [hx.1, hx.2 α hα]⟩

private lemma hasBasis_nhds_zero_myRing :
    (𝓝 (0 : MyRing)).HasBasis (fun _ : Finset Ω => True)
      (fun F : Finset Ω => (basicOpen F : Set MyRing)) :=
  hasBasis_nhds_myRing 0

private lemma isOpen_basicOpen (F : Finset Ω) : IsOpen (basicOpen F : Set MyRing) := by
  have heq : (basicOpen F : Set MyRing) =
      {x : MyRing | x.fst = 0} ∩ ⋂ α ∈ F, {x : MyRing | x.snd α = 0} := by
    ext x
    simp [basicOpen]
  rw [heq]
  refine (isOpen_discrete ({0} : Set ℤ)).preimage continuous_myRing_fst |>.inter ?_
  exact isOpen_biInter_finset fun α _ =>
    (isOpen_discrete ({0} : Set (A α))).preimage (continuous_myRing_snd_apply α)

private instance instIsLinearTopologyMyRing : IsLinearTopology MyRing MyRing :=
  IsLinearTopology.mk_of_hasBasis MyRing hasBasis_nhds_zero_myRing

private instance instT2SpaceMyRing : T2Space MyRing := by
  refine ⟨fun x y hne => ?_⟩
  have hne' : MyRing.toProd x ≠ MyRing.toProd y := fun h =>
    hne (MyRing.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation hne'
  exact ⟨MyRing.toProd ⁻¹' u, MyRing.toProd ⁻¹' v,
    hu.preimage isInducing_toProd.continuous, hv.preimage isInducing_toProd.continuous,
    hxu, hyv, huv.preimage MyRing.toProd⟩

private instance instIsTopologicalRingMyRing : IsTopologicalRing MyRing where
  continuous_add := by
    rw [isInducing_toProd.continuous_iff]
    refine Continuous.prodMk ?_ (continuous_pi fun α => ?_)
    · exact (continuous_of_discreteTopology (f := fun p : ℤ × ℤ => p.1 + p.2)).comp
        ((continuous_myRing_fst.comp continuous_fst).prodMk
          (continuous_myRing_fst.comp continuous_snd))
    · exact (continuous_of_discreteTopology (f := fun p : A α × A α => p.1 + p.2)).comp
        (((continuous_myRing_snd_apply α).comp continuous_fst).prodMk
          ((continuous_myRing_snd_apply α).comp continuous_snd))
  continuous_neg := by
    rw [isInducing_toProd.continuous_iff]
    refine Continuous.prodMk ?_ (continuous_pi fun α => ?_)
    · exact (continuous_of_discreteTopology (f := fun x : ℤ => -x)).comp continuous_myRing_fst
    · exact (continuous_of_discreteTopology (f := fun x : A α => -x)).comp
        (continuous_myRing_snd_apply α)
  continuous_mul := by
    rw [isInducing_toProd.continuous_iff]
    refine Continuous.prodMk ?_ (continuous_pi fun α => ?_)
    · exact (continuous_of_discreteTopology (f := fun p : ℤ × ℤ => p.1 * p.2)).comp
        ((continuous_myRing_fst.comp continuous_fst).prodMk
          (continuous_myRing_fst.comp continuous_snd))
    · let g : (ℤ × A α) × (ℤ × A α) → A α := fun p => p.1.1 • p.2.2 + p.2.1 • p.1.2
      have hcoord : Continuous (fun p : MyRing × MyRing =>
          ((p.1.fst, p.1.snd α), (p.2.fst, p.2.snd α))) :=
        ((continuous_myRing_fst.comp continuous_fst).prodMk
          ((continuous_myRing_snd_apply α).comp continuous_fst)).prodMk
        ((continuous_myRing_fst.comp continuous_snd).prodMk
          ((continuous_myRing_snd_apply α).comp continuous_snd))
      exact (continuous_of_discreteTopology (f := g)).comp hcoord

private lemma completeSpace_myRing :
    @CompleteSpace MyRing (IsTopologicalAddGroup.rightUniformSpace MyRing) := by
  let _ : UniformSpace MyRing := IsTopologicalAddGroup.rightUniformSpace MyRing
  refine ⟨fun {ℱ} hℱ => ?_⟩
  have : ℱ.NeBot := hℱ.1
  have hconst : ∀ F : Finset Ω, ∃ U ∈ ℱ, ∃ x₀ : MyRing,
      ∀ y ∈ U, y.fst = x₀.fst ∧ ∀ α ∈ F, y.snd α = x₀.snd α := by
    intro F
    have hmem0 : (basicOpen F : Set MyRing) ∈ 𝓝 (0 : MyRing) :=
      (isOpen_basicOpen F).mem_nhds (zero_mem _)
    have hent : {p : MyRing × MyRing | p.2 - p.1 ∈ basicOpen F} ∈ 𝓤 MyRing := by
      exact Filter.mem_comap.mpr ⟨(basicOpen F : Set MyRing), hmem0, fun p hp => by
        simpa [sub_eq_add_neg] using hp⟩
    have hprod : {p : MyRing × MyRing | p.2 - p.1 ∈ basicOpen F} ∈ ℱ ×ˢ ℱ := hℱ.2 hent
    obtain ⟨S, hS, T, hT, hST⟩ := Filter.mem_prod_iff.mp hprod
    have hU : S ∩ T ∈ ℱ := Filter.inter_mem hS hT
    obtain ⟨x₀, hx₀⟩ := Filter.nonempty_of_mem hU
    refine ⟨S ∩ T, hU, x₀, fun y hy => ?_⟩
    have hdiff : y - x₀ ∈ basicOpen F := hST (Set.mk_mem_prod hx₀.1 hy.2)
    refine ⟨sub_eq_zero.mp hdiff.1, fun α hα => sub_eq_zero.mp (hdiff.2 α hα)⟩
  obtain ⟨U₀, hU₀, x₀, hx₀⟩ := hconst ∅
  let a₀ : ℤ := x₀.fst
  have hcoord : ∀ α : Ω, ∃ U ∈ ℱ, ∃ v : A α, ∀ y ∈ U, y.snd α = v := by
    intro α
    obtain ⟨U, hU, xα, hxα⟩ := hconst {α}
    exact ⟨U, hU, xα.snd α, fun y hy => (hxα y hy).2 α (Finset.mem_singleton_self α)⟩
  let m₀ : M := fun α => (hcoord α).choose_spec.2.choose
  refine ⟨⟨a₀, m₀⟩, ?_⟩
  rw [(hasBasis_nhds_myRing ⟨a₀, m₀⟩).ge_iff]
  intro F _
  have hU_inter : (U₀ ∩ ⋂ α ∈ F, (hcoord α).choose) ∈ ℱ :=
    Filter.inter_mem hU₀ ((Filter.biInter_finset_mem F).mpr fun α _ => (hcoord α).choose_spec.1)
  refine Filter.mem_of_superset hU_inter ?_
  intro y hy
  refine ⟨(hx₀ y hy.1).1, fun α hα => ?_⟩
  have hyα : y ∈ (hcoord α).choose := Set.mem_iInter₂.mp hy.2 α hα
  exact (hcoord α).choose_spec.2.choose_spec y hyα

private def Nset : Set M := {m : M | ∀ (β α : Ω) (h : β ≤ α), π h (m α) = m β}

private def I : Ideal MyRing where
  carrier := {x : MyRing | x.fst = 0 ∧ x.snd ∈ Nset}
  zero_mem' := ⟨rfl, fun _ _ _ => π_zero _⟩
  add_mem' := fun hx hy => ⟨by simp [hx.1, hy.1], fun β α h => by
    simp [π_add, hx.2 β α h, hy.2 β α h]⟩
  smul_mem' := fun c x hx => ⟨by simp [hx.1], fun β α h => by
    simp [hx.1, π_smul, hx.2 β α h]⟩

private lemma isClosed_I : IsClosed (I : Set MyRing) := by
  have heq : (I : Set MyRing) =
      {x : MyRing | x.fst = 0} ∩
      ⋂ (β : Ω) (α : Ω) (h : β ≤ α), {x : MyRing | π h (x.snd α) = x.snd β} := by
    ext x
    simp [I, Nset]
  rw [heq]
  refine (isClosed_eq continuous_myRing_fst continuous_const).inter ?_
  refine isClosed_iInter fun β => isClosed_iInter fun α => isClosed_iInter fun h => ?_
  exact isClosed_eq ((continuous_of_discreteTopology (f := π h)).comp
    (continuous_myRing_snd_apply α)) (continuous_myRing_snd_apply β)

/-! ### Part 4: Todorcevic 1-cocycle and non-completeness of `MyRing ⧸ I` -/

private noncomputable def c {β α : Ω} (h : β ≤ α) : A β :=
  Finsupp.ofSupportFinite
    (fun ξ : {ξ : Ω // ξ < β} => (f α ⟨ξ.1, lt_of_lt_of_le ξ.2 h⟩ : ℤ) - (f β ξ : ℤ))
    (by
      refine (f_coh h).subset ?_
      intro ξ hξ heq
      exact hξ (sub_eq_zero.mpr (congrArg Int.ofNat heq)))

@[simp]
private lemma c_apply {β α : Ω} (h : β ≤ α) (ξ : {ξ : Ω // ξ < β}) :
    c h ξ = (f α ⟨ξ.1, lt_of_lt_of_le ξ.2 h⟩ : ℤ) - (f β ξ : ℤ) := rfl

private lemma c_cocycle {γ β α : Ω} (hγβ : γ ≤ β) (hβα : β ≤ α) :
    π hγβ (c hβα) + c hγβ = c (le_trans hγβ hβα) := by
  ext ξ
  simp

private noncomputable def upperBound (F : Finset Ω) : Ω :=
  (exists_strict_upper_bound F.countable_toSet).choose

private lemma le_upperBound {F : Finset Ω} {α : Ω} (hα : α ∈ F) : α ≤ upperBound F :=
  le_of_lt ((exists_strict_upper_bound F.countable_toSet).choose_spec α hα)

private noncomputable def yNet (F : Finset Ω) : M :=
  open Classical in
  fun α => if h : α ≤ upperBound F then c h else 0

private noncomputable def qNet (F : Finset Ω) : MyRing ⧸ I :=
  Ideal.Quotient.mk I ⟨0, yNet F⟩

private noncomputable def ℱ : Filter (MyRing ⧸ I) :=
  Filter.map qNet Filter.atTop

private lemma cauchy_ℱ :
    @Cauchy (MyRing ⧸ I) (IsTopologicalAddGroup.rightUniformSpace (MyRing ⧸ I)) ℱ := by
  let _ : UniformSpace (MyRing ⧸ I) := IsTopologicalAddGroup.rightUniformSpace (MyRing ⧸ I)
  refine ⟨Filter.map_neBot, ?_⟩
  change ℱ ×ˢ ℱ ≤ comap (fun p : (MyRing ⧸ I) × (MyRing ⧸ I) => p.2 + -p.1) (𝓝 0)
  rw [Filter.le_def]
  intro U hU
  obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp hU
  have hpre : (Ideal.Quotient.mk I) ⁻¹' V ∈ 𝓝 (0 : MyRing) := by
    have hcont : Continuous (Ideal.Quotient.mk I) := continuous_quot_mk
    exact hcont.continuousAt.preimage_mem_nhds (by simpa using hV)
  obtain ⟨F, _, hFsub⟩ := (hasBasis_nhds_myRing 0).mem_iff.mp hpre
  have hS : qNet '' {F' : Finset Ω | F ⊆ F'} ∈ ℱ :=
    Filter.image_mem_map (Filter.mem_atTop F)
  refine Filter.mem_of_superset (Filter.prod_mem_prod hS hS) ?_
  rintro ⟨_, _⟩ ⟨⟨F₁, hF₁, rfl⟩, ⟨F₂, hF₂, rfl⟩⟩
  apply hVU
  change qNet F₂ + (-qNet F₁) ∈ V
  rw [← sub_eq_add_neg]
  let δ : Ω := max (upperBound F₁) (upperBound F₂)
  have h₁ : upperBound F₁ ≤ δ := le_max_left _ _
  have h₂ : upperBound F₂ ≤ δ := le_max_right _ _
  let n : M := extZero (upperBound F₁) (c h₁) - extZero (upperBound F₂) (c h₂)
  have hn_mem : (⟨0, n⟩ : MyRing) ∈ I := by
    refine ⟨rfl, fun β α hβα => ?_⟩
    simp [n, π_sub, extZero_coh]
  have hq_eq : qNet F₂ - qNet F₁ =
      Ideal.Quotient.mk I ⟨0, yNet F₂ - yNet F₁ - n⟩ := by
    dsimp only [qNet]
    have h0 : Ideal.Quotient.mk I ⟨0, n⟩ = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hn_mem
    rw [← map_sub, ← sub_zero (Ideal.Quotient.mk I _), ← h0, ← map_sub]
    congr 1
  rw [hq_eq]
  apply hFsub
  refine ⟨rfl, fun α hα => ?_⟩
  have hα₁ : α ≤ upperBound F₁ := le_upperBound (hF₁ hα)
  have hα₂ : α ≤ upperBound F₂ := le_upperBound (hF₂ hα)
  have hcoc₁ := c_cocycle hα₁ h₁
  have hcoc₂ := c_cocycle hα₂ h₂
  have heq_c : π hα₁ (c h₁) + c hα₁ = π hα₂ (c h₂) + c hα₂ := hcoc₁.trans hcoc₂.symm
  simp only [Pi.sub_apply, yNet, dif_pos hα₁, dif_pos hα₂, n, extZero_le _ _ hα₁,
    extZero_le _ _ hα₂]
  ext ξ
  have hξ := congrArg (fun a : A α => a ξ) heq_c
  simp only [Finsupp.coe_add, Pi.add_apply] at hξ
  simp only [Finsupp.coe_sub, Pi.sub_apply, MyRing.zero_snd, Pi.zero_apply, Finsupp.coe_zero]
  linarith

private lemma not_completeSpace_quotient :
    ¬ @CompleteSpace (MyRing ⧸ I) (IsTopologicalAddGroup.rightUniformSpace (MyRing ⧸ I)) := by
  intro hcomp
  obtain ⟨z, hz⟩ := @CompleteSpace.complete (MyRing ⧸ I)
    (IsTopologicalAddGroup.rightUniformSpace (MyRing ⧸ I)) hcomp ℱ cauchy_ℱ
  obtain ⟨⟨a, d⟩, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hshift : ∀ {β α : Ω} (hβα : β ≤ α) (ξ : {ξ : Ω // ξ < β}),
      (f α ⟨ξ.1, lt_of_lt_of_le ξ.2 hβα⟩ : ℤ) + d α ⟨ξ.1, lt_of_lt_of_le ξ.2 hβα⟩ =
      (f β ξ : ℤ) + d β ξ := by
    intro β α hβα ξ
    let F : Finset Ω := {β, α}
    let W : Set (MyRing ⧸ I) := Ideal.Quotient.mk I '' (basicOpen F : Set MyRing)
    have hW_open : IsOpen W := (QuotientRing.isOpenMap_coe I) _ (isOpen_basicOpen F)
    have hW_mem : W ∈ 𝓝 (0 : MyRing ⧸ I) :=
      hW_open.mem_nhds ⟨0, zero_mem _, map_zero _⟩
    let V : Set (MyRing ⧸ I) := (fun w => w - Ideal.Quotient.mk I ⟨a, d⟩) ⁻¹' W
    have hV_mem : V ∈ 𝓝 (Ideal.Quotient.mk I ⟨a, d⟩) :=
      (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
        (by simpa using hW_mem)
    have hV_ℱ : V ∈ ℱ := hz hV_mem
    obtain ⟨F₀, hF₀⟩ := Filter.mem_atTop_sets.mp hV_ℱ
    let F' : Finset Ω := F₀ ∪ F
    have hqF' : qNet F' ∈ V := hF₀ F' Finset.subset_union_left
    obtain ⟨u, hu, hu_eq⟩ := hqF'
    have hsub_mem : (⟨0, yNet F'⟩ : MyRing) - ⟨a, d⟩ - u ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub]
      change qNet F' - Ideal.Quotient.mk I ⟨a, d⟩ - Ideal.Quotient.mk I u = 0
      rw [hu_eq, sub_self]
    have hn_coh := hsub_mem.2 β α hβα
    have huβ : u.snd β = 0 := hu.2 β (by simp [F])
    have huα : u.snd α = 0 := hu.2 α (by simp [F])
    have hβF' : β ≤ upperBound F' := le_upperBound (Finset.mem_union_right _ (by simp [F]))
    have hαF' : α ≤ upperBound F' := le_upperBound (Finset.mem_union_right _ (by simp [F]))
    have hn_eq : π hβα (c hαF' - d α) = c hβF' - d β := by
      simpa [MyRing.sub_snd, Pi.sub_apply, huβ, huα, yNet, dif_pos hβF', dif_pos hαF'] using hn_coh
    rw [π_sub] at hn_eq
    have hcoc := c_cocycle hβα hαF'
    have hξ1 := congrArg (fun x : A β => x ξ) hn_eq
    have hξ2 := congrArg (fun x : A β => x ξ) hcoc
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, π_apply, c_apply] at hξ1 hξ2
    linarith
  let hfun : Ω → ℤ := fun ξ =>
    let α := (exists_gt_Ω ξ).choose
    let hα : ξ < α := (exists_gt_Ω ξ).choose_spec
    (f α ⟨ξ, hα⟩ : ℤ) + d α ⟨ξ, hα⟩
  have hhfun : ∀ (α : Ω) (ξ : Ω) (hξα : ξ < α),
      hfun ξ = (f α ⟨ξ, hξα⟩ : ℤ) + d α ⟨ξ, hξα⟩ := by
    intro α ξ hξα
    dsimp only [hfun]
    set γ := (exists_gt_Ω ξ).choose
    have hγ : ξ < γ := (exists_gt_Ω ξ).choose_spec
    rcases le_total γ α with hγα | hαγ
    · exact (hshift hγα ⟨ξ, hγ⟩).symm
    · exact hshift hαγ ⟨ξ, hξα⟩
  have hex_k : ∃ k : ℤ, {ξ : Ω | hfun ξ = k}.Infinite := by
    by_contra hall
    push Not at hall
    have hcnt : ∀ k : ℤ, {ξ : Ω | hfun ξ = k}.Countable := fun k => (hall k).countable
    have huniv : (Set.univ : Set Ω) = ⋃ k : ℤ, {ξ : Ω | hfun ξ = k} := by
      ext ξ
      simp
    have hΩcnt : (Set.univ : Set Ω).Countable := huniv ▸ Set.countable_iUnion hcnt
    exact not_countable_Ω (Set.countable_univ_iff.mp hΩcnt)
  obtain ⟨k, hk_inf⟩ := hex_k
  let emb : ℕ ↪ ↥{ξ : Ω | hfun ξ = k} := hk_inf.natEmbedding
  let s : ℕ → Ω := fun n => (emb n).1
  have hs_inj : Function.Injective s := fun a b hab => emb.injective (Subtype.ext hab)
  have hs_val : ∀ n, hfun (s n) = k := fun n => (emb n).2
  obtain ⟨α, hα⟩ := exists_strict_upper_bound (Set.countable_range s)
  have hs_lt : ∀ n, s n < α := fun n => hα (s n) ⟨n, rfl⟩
  let badN : Set ℕ := {n : ℕ | (⟨s n, hs_lt n⟩ : {ξ : Ω // ξ < α}) ∈ (d α).support}
  have hbadN_fin : badN.Finite := by
    let emb' : ℕ → {ξ : Ω // ξ < α} := fun n => ⟨s n, hs_lt n⟩
    have hemb' : Function.Injective emb' := fun a b hab => hs_inj (congrArg (·.1) hab)
    exact (d α).support.finite_toSet.preimage hemb'.injOn
  have hgoodN_inf : badNᶜ.Infinite := by
    rw [Set.compl_eq_univ_sdiff]
    exact Set.infinite_univ.sdiff hbadN_fin
  obtain ⟨n₁, hn₁, n₂, hn₂, hne⟩ := hgoodN_inf.nontrivial
  have hd₁ : d α ⟨s n₁, hs_lt n₁⟩ = 0 := Finsupp.notMem_support_iff.mp hn₁
  have hd₂ : d α ⟨s n₂, hs_lt n₂⟩ = 0 := Finsupp.notMem_support_iff.mp hn₂
  have heq₁ : (f α ⟨s n₁, hs_lt n₁⟩ : ℤ) = k := by
    have := hhfun α (s n₁) (hs_lt n₁)
    rw [hs_val n₁, hd₁, add_zero] at this
    exact this.symm
  have heq₂ : (f α ⟨s n₂, hs_lt n₂⟩ : ℤ) = k := by
    have := hhfun α (s n₂) (hs_lt n₂)
    rw [hs_val n₂, hd₂, add_zero] at this
    exact this.symm
  have hf_eq : f α ⟨s n₁, hs_lt n₁⟩ = f α ⟨s n₂, hs_lt n₂⟩ :=
    Int.ofNat.inj (heq₁.trans heq₂.symm)
  exact hne (hs_inj (congrArg (·.1) (f_inj α hf_eq)))

end MO146467

theorem OMA.solution : type_of% @OMA.S_mo_146467.main :=
  ⟨MO146467.MyRing, MO146467.instCommRingMyRing, MO146467.instTopologicalSpaceMyRing,
    MO146467.instIsTopologicalRingMyRing, MO146467.instIsLinearTopologyMyRing,
    MO146467.instT2SpaceMyRing, MO146467.I,
    MO146467.completeSpace_myRing, MO146467.isClosed_I, MO146467.not_completeSpace_quotient⟩
