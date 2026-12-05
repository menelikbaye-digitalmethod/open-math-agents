import OMAStatements.S_arxiv_2510_17135

open scoped BigOperators

namespace OMA.R_arxiv_2510_17135_R1

/-!
# Reduction R1 for `arxiv-2510.17135` (Gupta-Herman-Lacaze-Masmonteil-Maleki-Meagher, Conjecture 1.3)

We establish the algebraic, orbital, and spectral foundations of the perfect matching association
scheme `A_{2n}` unconditionally in Lean, prove Conjecture 1.3 unconditionally for `μ = {1, ..., 1}`
across all `n ≥ 2` and for all `n ∈ {2, 3}` (including the flip graph `μ = {2, 1}` on `K_6` via an
exact edge-incidence Gram identity), prove Proposition 5.2 (sharpness of `τ` on the edge-incidence
eigenspace) and Macdonald's closed-form formula for `τ` (Lemma 2.2), and orthogonally project out
the `[2n]` and `[2n - 2, 2]` eigenspaces to reduce Conjecture 1.3 to two parameter-free bounds
(`H1`, `H2`) on the edge-orthogonal complement `W_n`.
-/

def H1 : Prop :=
  ∀ (n : ℕ) [Fintype (OMA.S_arxiv_2510_17135.Matching n)], 5 ≤ n →
    ∀ p₀ : OMA.S_arxiv_2510_17135.Matching n,
    ∀ w : OMA.S_arxiv_2510_17135.Matching n → ℝ,
      (∀ u v : Fin (2 * n), u ≠ v →
        (∑ a : OMA.S_arxiv_2510_17135.Matching n, if a.val u = v then w a else 0) = 0) →
      2 * (n : ℝ) * dotProduct w ((OMA.S_arxiv_2510_17135.adjacency {n - 1, 1}).mulVec w) ≤
        (({q : OMA.S_arxiv_2510_17135.Matching n |
            OMA.S_arxiv_2510_17135.Related {n - 1, 1} p₀ q}.ncard : ℕ) : ℝ) *
          (∑ a : OMA.S_arxiv_2510_17135.Matching n, w a ^ 2)

def H2 : Prop :=
  ∀ (n : ℕ) [Fintype (OMA.S_arxiv_2510_17135.Matching n)], 4 ≤ n →
    ∀ μ : Multiset ℕ, μ.sum = n → (∀ t ∈ μ, 0 < t) →
      2 ≤ μ.count 1 → μ.count 1 < n →
      ∀ p₀ : OMA.S_arxiv_2510_17135.Matching n,
      ∀ w : OMA.S_arxiv_2510_17135.Matching n → ℝ,
        (∀ u v : Fin (2 * n), u ≠ v →
          (∑ a : OMA.S_arxiv_2510_17135.Matching n, if a.val u = v then w a else 0) = 0) →
        2 * (n : ℝ) * ((n : ℝ) - 1) *
            dotProduct w ((OMA.S_arxiv_2510_17135.adjacency μ).mulVec w) ≤
          (((2 * (n : ℝ) - 1) * (μ.count 1 : ℝ) - (n : ℝ)) *
            (({q : OMA.S_arxiv_2510_17135.Matching n |
                OMA.S_arxiv_2510_17135.Related μ p₀ q}.ncard : ℕ) : ℝ)) *
            (∑ a : OMA.S_arxiv_2510_17135.Matching n, w a ^ 2)

open OMA.S_arxiv_2510_17135

noncomputable section

/-! ### Part 1: Involution Algebra, Symmetry, and `S_{2n}`-Conjugation Invariance -/

lemma matching_apply_self {n : ℕ} (p : Matching n) (u : Fin (2 * n)) :
    p.val (p.val u) = u := by
  have h := Equiv.Perm.ext_iff.mp p.property.1 u
  simpa [Equiv.Perm.mul_apply] using h

lemma matching_inv {n : ℕ} (p : Matching n) : p.val⁻¹ = p.val :=
  inv_eq_iff_mul_eq_one.mpr p.property.1

lemma matching_eq_symm {n : ℕ} (p : Matching n) {u v : Fin (2 * n)} :
    p.val u = v ↔ p.val v = u := by
  constructor <;> intro h <;> rw [← h, matching_apply_self]

lemma matching_ne_self {n : ℕ} (p : Matching n) (u : Fin (2 * n)) :
    p.val u ≠ u :=
  p.property.2 u

lemma related_symm {n : ℕ} {μ : Multiset ℕ} {p q : Matching n} :
    Related μ p q ↔ Related μ q p := by
  unfold Related
  have hinv : (p.val * q.val)⁻¹ = q.val * p.val := by
    rw [mul_inv_rev, matching_inv, matching_inv]
  have hct : (q.val * p.val).cycleType = (p.val * q.val).cycleType := by
    rw [← hinv, Equiv.Perm.cycleType_inv]
  have hsup : (q.val * p.val).support.card = (p.val * q.val).support.card := by
    rw [← hinv, Equiv.Perm.support_inv]
  simp only [hct, hsup]

lemma adjacency_symm_apply {n : ℕ} (μ : Multiset ℕ) (p q : Matching n) :
    adjacency μ p q = adjacency μ q p := by
  classical
  change (if Related μ p q then (1 : ℝ) else 0) = if Related μ q p then 1 else 0
  by_cases h : Related μ p q
  · rw [if_pos h, if_pos (related_symm.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (related_symm.mpr h'))]

lemma dotProduct_adjacency_comm {n : ℕ} [Fintype (Matching n)] (μ : Multiset ℕ)
    (x y : Matching n → ℝ) :
    dotProduct x ((adjacency μ).mulVec y) = dotProduct y ((adjacency μ).mulVec x) := by
  simp only [dotProduct, Matrix.mulVec]
  calc
    ∑ p : Matching n, x p * ∑ q : Matching n, adjacency μ p q * y q
        = ∑ p : Matching n, ∑ q : Matching n, x p * (adjacency μ p q * y q) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ q : Matching n, ∑ p : Matching n, y q * (adjacency μ q p * x p) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
          rw [adjacency_symm_apply μ p q]
          ring
    _ = ∑ q : Matching n, y q * ∑ p : Matching n, adjacency μ q p * x p := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum]

lemma conj_is_matching {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (p : Matching n) :
    (π * p.val * π⁻¹) * (π * p.val * π⁻¹) = 1 ∧
      ∀ u : Fin (2 * n), (π * p.val * π⁻¹) u ≠ u := by
  refine ⟨?_, ?_⟩
  · calc
      (π * p.val * π⁻¹) * (π * p.val * π⁻¹)
          = π * (p.val * (π⁻¹ * π) * p.val) * π⁻¹ := by group
      _ = π * (p.val * p.val) * π⁻¹ := by simp
      _ = 1 := by rw [p.property.1]; group
  · intro u hu
    have h1 : π (p.val (π⁻¹ u)) = u := by simpa [Equiv.Perm.mul_apply] using hu
    have h2 : p.val (π⁻¹ u) = π⁻¹ u := by
      have := congrArg (⇑π⁻¹) h1
      simpa using this
    exact p.property.2 (π⁻¹ u) h2

lemma related_conj {n : ℕ} (μ : Multiset ℕ) (π : Equiv.Perm (Fin (2 * n)))
    (p q : Matching n) :
    Related μ ⟨π * p.val * π⁻¹, conj_is_matching π p⟩
      ⟨π * q.val * π⁻¹, conj_is_matching π q⟩ ↔ Related μ p q := by
  unfold Related
  dsimp only
  have hmul : (π * p.val * π⁻¹) * (π * q.val * π⁻¹) = π * (p.val * q.val) * π⁻¹ := by
    group
  rw [hmul, Equiv.Perm.cycleType_conj, Equiv.Perm.card_support_conj]

/-! ### Part 2: Intertwining Fixed-Point-Free Involutions and Orbit Invariance of `τ` -/

lemma card_subtype_ne_pair {α : Type*} [Fintype α] [DecidableEq α] {a b : α} (hab : a ≠ b) :
    Fintype.card {x : α // x ≠ a ∧ x ≠ b} + 2 = Fintype.card α := by
  have h1 : Fintype.card {x : α // x ≠ a ∧ x ≠ b} =
      ((Finset.univ.erase a).erase b).card :=
    Fintype.card_of_subtype ((Finset.univ.erase a).erase b) (by intro x; simp [and_comm])
  rw [h1]
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have ha_mem : a ∈ (Finset.univ : Finset α) := Finset.mem_univ a
  have hc1 := Finset.card_erase_add_one hb_mem
  have hc2 := Finset.card_erase_add_one ha_mem
  simp only [Finset.card_univ] at hc2
  omega

lemma card_subtype_ne_four {α : Type*} [Fintype α] [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Fintype.card {x : α // x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d} + 4 = Fintype.card α := by
  have h1 : Fintype.card {x : α // x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d} =
      (((((Finset.univ : Finset α).erase a).erase b).erase c).erase d).card :=
    Fintype.card_of_subtype (((((Finset.univ : Finset α).erase a).erase b).erase c).erase d) (by
      intro x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨h4, h3, h2, h1⟩; exact ⟨h1, h2, h3, h4⟩
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h4, h3, h2, h1⟩)
  rw [h1]
  have hd_mem : d ∈ (((Finset.univ : Finset α).erase a).erase b).erase c := by
    simp [had.symm, hbd.symm, hcd.symm]
  have hc_mem : c ∈ ((Finset.univ : Finset α).erase a).erase b := by
    simp [hac.symm, hbc.symm]
  have hb_mem : b ∈ (Finset.univ : Finset α).erase a := by
    simp [hab.symm]
  have ha_mem : a ∈ (Finset.univ : Finset α) := Finset.mem_univ a
  have k4 := Finset.card_erase_add_one hd_mem
  have k3 := Finset.card_erase_add_one hc_mem
  have k2 := Finset.card_erase_add_one hb_mem
  have k1 := Finset.card_erase_add_one ha_mem
  simp only [Finset.card_univ] at k1
  omega

lemma exists_equiv_intertwining_fpf :
    ∀ (k : ℕ) {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (f : Equiv.Perm α) (g : Equiv.Perm β),
      Fintype.card α = k → Fintype.card β = k →
      (∀ x, f (f x) = x ∧ f x ≠ x) → (∀ y, g (g y) = y ∧ g y ≠ y) →
      ∃ e : α ≃ β, ∀ x, e (f x) = g (e x) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro α β _ _ _ _ f g hkα hkβ hf hg
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have hα : IsEmpty α := Fintype.card_eq_zero_iff.mp hkα
      have hβ : IsEmpty β := Fintype.card_eq_zero_iff.mp hkβ
      exact ⟨Equiv.equivOfIsEmpty α β, fun x => isEmptyElim x⟩
    · obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (hkα ▸ hkpos)
      obtain ⟨b₀⟩ := Fintype.card_pos_iff.mp (hkβ ▸ hkpos)
      let a₁ : α := f a₀
      let b₁ : β := g b₀
      have ha₁₀ : a₁ ≠ a₀ := (hf a₀).2
      have hb₁₀ : b₁ ≠ b₀ := (hg b₀).2
      have hfa₁ : f a₁ = a₀ := (hf a₀).1
      have hgb₁ : g b₁ = b₀ := (hg b₀).1
      have hsubα : ∀ x : α, x ≠ a₀ ∧ x ≠ a₁ → f x ≠ a₀ ∧ f x ≠ a₁ := by
        rintro x ⟨hx0, hx1⟩
        refine ⟨fun h => hx1 ?_, fun h => hx0 (f.injective h)⟩
        have := congrArg (⇑f) h
        simpa [a₁, (hf x).1] using this
      have hsubβ : ∀ y : β, y ≠ b₀ ∧ y ≠ b₁ → g y ≠ b₀ ∧ g y ≠ b₁ := by
        rintro y ⟨hy0, hy1⟩
        refine ⟨fun h => hy1 ?_, fun h => hy0 (g.injective h)⟩
        have := congrArg (⇑g) h
        simpa [b₁, (hg y).1] using this
      let f' : Equiv.Perm {x : α // x ≠ a₀ ∧ x ≠ a₁} :=
        { toFun := fun x => ⟨f x.1, hsubα x.1 x.2⟩
          invFun := fun x => ⟨f x.1, hsubα x.1 x.2⟩
          left_inv := fun x => Subtype.ext (hf x.1).1
          right_inv := fun x => Subtype.ext (hf x.1).1 }
      let g' : Equiv.Perm {y : β // y ≠ b₀ ∧ y ≠ b₁} :=
        { toFun := fun y => ⟨g y.1, hsubβ y.1 y.2⟩
          invFun := fun y => ⟨g y.1, hsubβ y.1 y.2⟩
          left_inv := fun y => Subtype.ext (hg y.1).1
          right_inv := fun y => Subtype.ext (hg y.1).1 }
      have hcα := card_subtype_ne_pair ha₁₀.symm
      have hcβ := card_subtype_ne_pair hb₁₀.symm
      have hk2 : k - 2 < k := by omega
      obtain ⟨e', he'⟩ := ih (k - 2) hk2 f' g' (by omega) (by omega)
        (fun x => ⟨Subtype.ext (hf x.1).1, fun h => (hf x.1).2 (congrArg Subtype.val h)⟩)
        (fun y => ⟨Subtype.ext (hg y.1).1, fun h => (hg y.1).2 (congrArg Subtype.val h)⟩)
      let e : α ≃ β :=
        { toFun := fun x =>
            if h0 : x = a₀ then b₀
            else if h1 : x = a₁ then b₁
            else (e' ⟨x, ⟨h0, h1⟩⟩).1
          invFun := fun y =>
            if h0 : y = b₀ then a₀
            else if h1 : y = b₁ then a₁
            else (e'.symm ⟨y, ⟨h0, h1⟩⟩).1
          left_inv := fun x => by
            by_cases hx0 : x = a₀
            · subst hx0; simp
            · by_cases hx1 : x = a₁
              · rw [hx1]; simp [ha₁₀, hb₁₀]
              · have hp := (e' ⟨x, ⟨hx0, hx1⟩⟩).2
                simp [hx0, hx1, hp.1, hp.2]
          right_inv := fun y => by
            by_cases hy0 : y = b₀
            · subst hy0; simp
            · by_cases hy1 : y = b₁
              · rw [hy1]; simp [ha₁₀, hb₁₀]
              · have hp := (e'.symm ⟨y, ⟨hy0, hy1⟩⟩).2
                simp [hy0, hy1, hp.1, hp.2] }
      refine ⟨e, fun x => ?_⟩
      by_cases hx0 : x = a₀
      · rw [hx0]
        change e a₁ = g (e a₀)
        simp [e, ha₁₀, b₁]
      · by_cases hx1 : x = a₁
        · rw [hx1]
          simp [e, ha₁₀, hfa₁, hgb₁]
        · have hfx := hsubα x ⟨hx0, hx1⟩
          have hstep := congrArg Subtype.val (he' ⟨x, ⟨hx0, hx1⟩⟩)
          dsimp [e]
          rw [dif_neg hfx.1, dif_neg hfx.2, dif_neg hx0, dif_neg hx1]
          exact hstep

lemma exists_perm_conj_matching {n : ℕ} (p p' : Matching n) :
    ∃ π : Equiv.Perm (Fin (2 * n)), π * p.val * π⁻¹ = p'.val := by
  obtain ⟨π, hπ⟩ := exists_equiv_intertwining_fpf (Fintype.card (Fin (2 * n)))
    p.val p'.val rfl rfl
    (fun x => ⟨matching_apply_self p x, matching_ne_self p x⟩)
    (fun y => ⟨matching_apply_self p' y, matching_ne_self p' y⟩)
  refine ⟨π, Equiv.Perm.ext_iff.mpr fun y => ?_⟩
  simpa [Equiv.Perm.mul_apply] using hπ (π⁻¹ y)

lemma exists_perm_conj_incident {n : ℕ} {u v u' v' : Fin (2 * n)}
    (huv : u ≠ v) (huv' : u' ≠ v') (p p' : Matching n)
    (hp : p.val u = v) (hp' : p'.val u' = v') :
    ∃ π : Equiv.Perm (Fin (2 * n)), π u = u' ∧ π v = v' ∧ π * p.val * π⁻¹ = p'.val := by
  have hpv : p.val v = u := (matching_eq_symm p).mp hp
  have hpv' : p'.val v' = u' := (matching_eq_symm p').mp hp'
  have hsub : ∀ x : Fin (2 * n), x ≠ u ∧ x ≠ v → p.val x ≠ u ∧ p.val x ≠ v := by
    rintro x ⟨hxu, hxv⟩
    exact ⟨fun h => hxv (p.val.injective (h.trans hpv.symm)),
           fun h => hxu (p.val.injective (h.trans hp.symm))⟩
  have hsub' : ∀ y : Fin (2 * n), y ≠ u' ∧ y ≠ v' → p'.val y ≠ u' ∧ p'.val y ≠ v' := by
    rintro y ⟨hyu, hyv⟩
    exact ⟨fun h => hyv (p'.val.injective (h.trans hpv'.symm)),
           fun h => hyu (p'.val.injective (h.trans hp'.symm))⟩
  let f : Equiv.Perm {x : Fin (2 * n) // x ≠ u ∧ x ≠ v} :=
    { toFun := fun x => ⟨p.val x.1, hsub x.1 x.2⟩
      invFun := fun x => ⟨p.val x.1, hsub x.1 x.2⟩
      left_inv := fun x => Subtype.ext (matching_apply_self p x.1)
      right_inv := fun x => Subtype.ext (matching_apply_self p x.1) }
  let g : Equiv.Perm {y : Fin (2 * n) // y ≠ u' ∧ y ≠ v'} :=
    { toFun := fun y => ⟨p'.val y.1, hsub' y.1 y.2⟩
      invFun := fun y => ⟨p'.val y.1, hsub' y.1 y.2⟩
      left_inv := fun y => Subtype.ext (matching_apply_self p' y.1)
      right_inv := fun y => Subtype.ext (matching_apply_self p' y.1) }
  have hc1 := card_subtype_ne_pair huv
  have hc2 := card_subtype_ne_pair huv'
  obtain ⟨e, he⟩ := exists_equiv_intertwining_fpf
    (Fintype.card {x : Fin (2 * n) // x ≠ u ∧ x ≠ v}) f g rfl (by omega)
    (fun x => ⟨Subtype.ext (matching_apply_self p x.1),
      fun h => matching_ne_self p x.1 (congrArg Subtype.val h)⟩)
    (fun y => ⟨Subtype.ext (matching_apply_self p' y.1),
      fun h => matching_ne_self p' y.1 (congrArg Subtype.val h)⟩)
  let π : Equiv.Perm (Fin (2 * n)) :=
    { toFun := fun x =>
        if hu : x = u then u'
        else if hv : x = v then v'
        else (e ⟨x, ⟨hu, hv⟩⟩).1
      invFun := fun y =>
        if hu : y = u' then u
        else if hv : y = v' then v
        else (e.symm ⟨y, ⟨hu, hv⟩⟩).1
      left_inv := fun x => by
        by_cases hxu : x = u
        · rw [hxu]; simp
        · by_cases hxv : x = v
          · rw [hxv]; simp [huv.symm, huv'.symm]
          · have hp0 := (e ⟨x, ⟨hxu, hxv⟩⟩).2
            simp [hxu, hxv, hp0.1, hp0.2]
      right_inv := fun y => by
        by_cases hyu : y = u'
        · rw [hyu]; simp
        · by_cases hyv : y = v'
          · rw [hyv]; simp [huv.symm, huv'.symm]
          · have hp0 := (e.symm ⟨y, ⟨hyu, hyv⟩⟩).2
            simp [hyu, hyv, hp0.1, hp0.2] }
  refine ⟨π, by simp [π], by simp [π, huv.symm], Equiv.Perm.ext_iff.mpr fun y => ?_⟩
  change π (p.val (π⁻¹ y)) = p'.val y
  have hy : y = π (π⁻¹ y) := (π.apply_symm_apply y).symm
  generalize π⁻¹ y = x at hy ⊢
  rw [hy]
  by_cases hxu : x = u
  · rw [hxu]; simp [π, hp, hp', huv.symm]
  · by_cases hxv : x = v
    · rw [hxv]; simp [π, hpv, hpv', huv.symm]
    · have hpx := hsub x ⟨hxu, hxv⟩
      have hstep := congrArg Subtype.val (he ⟨x, ⟨hxu, hxv⟩⟩)
      dsimp [π]
      rw [dif_neg hpx.1, dif_neg hpx.2, dif_neg hxu, dif_neg hxv]
      exact hstep

lemma exists_perm_conj_nonincident {n : ℕ} {u v u' v' : Fin (2 * n)}
    (huv : u ≠ v) (huv' : u' ≠ v') (q q' : Matching n)
    (hq : q.val u ≠ v) (hq' : q'.val u' ≠ v') :
    ∃ π : Equiv.Perm (Fin (2 * n)), π u = u' ∧ π v = v' ∧ π * q.val * π⁻¹ = q'.val := by
  let u₁ := q.val u
  let v₁ := q.val v
  let u'₁ := q'.val u'
  let v'₁ := q'.val v'
  have hu_u₁ : u ≠ u₁ := (matching_ne_self q u).symm
  have hv_v₁ : v ≠ v₁ := (matching_ne_self q v).symm
  have hu_v₁ : u ≠ v₁ := fun h => hq (by rw [h, matching_apply_self])
  have hu₁_v : u₁ ≠ v := hq
  have hu₁_v₁ : u₁ ≠ v₁ := fun h => huv (q.val.injective h)
  have hu'_u'₁ : u' ≠ u'₁ := (matching_ne_self q' u').symm
  have hv'_v'₁ : v' ≠ v'₁ := (matching_ne_self q' v').symm
  have hu'_v'₁ : u' ≠ v'₁ := fun h => hq' (by rw [h, matching_apply_self])
  have hu'₁_v' : u'₁ ≠ v' := hq'
  have hu'₁_v'₁ : u'₁ ≠ v'₁ := fun h => huv' (q'.val.injective h)
  have hqu₁ : q.val u₁ = u := matching_apply_self q u
  have hqv₁ : q.val v₁ = v := matching_apply_self q v
  have hq'u'₁ : q'.val u'₁ = u' := matching_apply_self q' u'
  have hq'v'₁ : q'.val v'₁ = v' := matching_apply_self q' v'
  have hsub : ∀ x : Fin (2 * n), x ≠ u ∧ x ≠ u₁ ∧ x ≠ v ∧ x ≠ v₁ →
      q.val x ≠ u ∧ q.val x ≠ u₁ ∧ q.val x ≠ v ∧ q.val x ≠ v₁ := by
    rintro x ⟨h1, h2, h3, h4⟩
    exact ⟨fun h => h2 (q.val.injective (h.trans hqu₁.symm)),
           fun h => h1 (q.val.injective h),
           fun h => h4 (q.val.injective (h.trans hqv₁.symm)),
           fun h => h3 (q.val.injective h)⟩
  have hsub' : ∀ y : Fin (2 * n), y ≠ u' ∧ y ≠ u'₁ ∧ y ≠ v' ∧ y ≠ v'₁ →
      q'.val y ≠ u' ∧ q'.val y ≠ u'₁ ∧ q'.val y ≠ v' ∧ q'.val y ≠ v'₁ := by
    rintro y ⟨h1, h2, h3, h4⟩
    exact ⟨fun h => h2 (q'.val.injective (h.trans hq'u'₁.symm)),
           fun h => h1 (q'.val.injective h),
           fun h => h4 (q'.val.injective (h.trans hq'v'₁.symm)),
           fun h => h3 (q'.val.injective h)⟩
  let f : Equiv.Perm {x : Fin (2 * n) // x ≠ u ∧ x ≠ u₁ ∧ x ≠ v ∧ x ≠ v₁} :=
    { toFun := fun x => ⟨q.val x.1, hsub x.1 x.2⟩
      invFun := fun x => ⟨q.val x.1, hsub x.1 x.2⟩
      left_inv := fun x => Subtype.ext (matching_apply_self q x.1)
      right_inv := fun x => Subtype.ext (matching_apply_self q x.1) }
  let g : Equiv.Perm {y : Fin (2 * n) // y ≠ u' ∧ y ≠ u'₁ ∧ y ≠ v' ∧ y ≠ v'₁} :=
    { toFun := fun y => ⟨q'.val y.1, hsub' y.1 y.2⟩
      invFun := fun y => ⟨q'.val y.1, hsub' y.1 y.2⟩
      left_inv := fun y => Subtype.ext (matching_apply_self q' y.1)
      right_inv := fun y => Subtype.ext (matching_apply_self q' y.1) }
  have hc1 := card_subtype_ne_four hu_u₁ huv hu_v₁ hu₁_v hu₁_v₁ hv_v₁
  have hc2 := card_subtype_ne_four hu'_u'₁ huv' hu'_v'₁ hu'₁_v' hu'₁_v'₁ hv'_v'₁
  obtain ⟨e, he⟩ := exists_equiv_intertwining_fpf
    (Fintype.card {x : Fin (2 * n) // x ≠ u ∧ x ≠ u₁ ∧ x ≠ v ∧ x ≠ v₁}) f g rfl (by omega)
    (fun x => ⟨Subtype.ext (matching_apply_self q x.1),
      fun h => matching_ne_self q x.1 (congrArg Subtype.val h)⟩)
    (fun y => ⟨Subtype.ext (matching_apply_self q' y.1),
      fun h => matching_ne_self q' y.1 (congrArg Subtype.val h)⟩)
  let π : Equiv.Perm (Fin (2 * n)) :=
    { toFun := fun x =>
        if h1 : x = u then u'
        else if h2 : x = u₁ then u'₁
        else if h3 : x = v then v'
        else if h4 : x = v₁ then v'₁
        else (e ⟨x, ⟨h1, h2, h3, h4⟩⟩).1
      invFun := fun y =>
        if h1 : y = u' then u
        else if h2 : y = u'₁ then u₁
        else if h3 : y = v' then v
        else if h4 : y = v'₁ then v₁
        else (e.symm ⟨y, ⟨h1, h2, h3, h4⟩⟩).1
      left_inv := fun x => by
        by_cases h1 : x = u
        · rw [h1]; simp
        · by_cases h2 : x = u₁
          · rw [h2]; simp [hu_u₁.symm, hu'_u'₁.symm]
          · by_cases h3 : x = v
            · rw [h3]; simp [huv.symm, hu₁_v.symm, huv'.symm, hu'₁_v'.symm]
            · by_cases h4 : x = v₁
              · rw [h4]; simp [hu_v₁.symm, hu₁_v₁.symm, hv_v₁.symm,
                  hu'_v'₁.symm, hu'₁_v'₁.symm, hv'_v'₁.symm]
              · have hp0 := (e ⟨x, ⟨h1, h2, h3, h4⟩⟩).2
                simp [h1, h2, h3, h4, hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2]
      right_inv := fun y => by
        by_cases h1 : y = u'
        · rw [h1]; simp
        · by_cases h2 : y = u'₁
          · rw [h2]; simp [hu_u₁.symm, hu'_u'₁.symm]
          · by_cases h3 : y = v'
            · rw [h3]; simp [huv.symm, hu₁_v.symm, huv'.symm, hu'₁_v'.symm]
            · by_cases h4 : y = v'₁
              · rw [h4]; simp [hu_v₁.symm, hu₁_v₁.symm, hv_v₁.symm,
                  hu'_v'₁.symm, hu'₁_v'₁.symm, hv'_v'₁.symm]
              · have hp0 := (e.symm ⟨y, ⟨h1, h2, h3, h4⟩⟩).2
                simp [h1, h2, h3, h4, hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2] }
  refine ⟨π, by simp [π], by simp [π, huv.symm, hu₁_v.symm], Equiv.Perm.ext_iff.mpr fun y => ?_⟩
  change π (q.val (π⁻¹ y)) = q'.val y
  have hy : y = π (π⁻¹ y) := (π.apply_symm_apply y).symm
  generalize π⁻¹ y = x at hy ⊢
  rw [hy]
  by_cases h1 : x = u
  · rw [h1]
    change π u₁ = q'.val (π u)
    simp [π, hu_u₁.symm, u'₁]
  · by_cases h2 : x = u₁
    · rw [h2]; simp [π, hqu₁, hq'u'₁, hu_u₁.symm]
    · by_cases h3 : x = v
      · rw [h3]
        change π v₁ = q'.val (π v)
        simp [π, huv.symm, hu₁_v.symm, hu_v₁.symm, hu₁_v₁.symm, hv_v₁.symm, v'₁]
      · by_cases h4 : x = v₁
        · rw [h4]; simp [π, hqv₁, hq'v'₁, huv.symm, hu₁_v.symm, hu_v₁.symm, hu₁_v₁.symm,
            hv_v₁.symm]
        · have hqx := hsub x ⟨h1, h2, h3, h4⟩
          have hstep := congrArg Subtype.val (he ⟨x, ⟨h1, h2, h3, h4⟩⟩)
          dsimp [π]
          rw [dif_neg hqx.1, dif_neg hqx.2.1, dif_neg hqx.2.2.1, dif_neg hqx.2.2.2,
              dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4]
          exact hstep

lemma ncard_related_eq {n : ℕ} (μ : Multiset ℕ) (p p' : Matching n) :
    ({r : Matching n | Related μ p r}).ncard = ({r' : Matching n | Related μ p' r'}).ncard := by
  obtain ⟨π, hπ⟩ := exists_perm_conj_matching p p'
  refine Set.ncard_congr (fun r _ => (⟨π * r.val * π⁻¹, conj_is_matching π r⟩ : Matching n))
    (fun r hr => ?_) (fun r₁ r₂ _ _ h => ?_) (fun r' hr' => ?_)
  · have hp_eq : (⟨π * p.val * π⁻¹, conj_is_matching π p⟩ : Matching n) = p' := Subtype.ext hπ
    exact hp_eq ▸ (related_conj μ π p r).mpr hr
  · apply Subtype.ext
    have hval := congrArg Subtype.val h
    dsimp only at hval
    calc
      r₁.val = π⁻¹ * (π * r₁.val * π⁻¹) * π := by group
      _ = π⁻¹ * (π * r₂.val * π⁻¹) * π := by rw [hval]
      _ = r₂.val := by group
  · refine ⟨⟨π⁻¹ * r'.val * π, ?_⟩, ?_, ?_⟩
    · simpa using conj_is_matching π⁻¹ r'
    · have hp_eq : (⟨π * p.val * π⁻¹, conj_is_matching π p⟩ : Matching n) = p' := Subtype.ext hπ
      rw [← hp_eq] at hr'
      have hrr : (⟨π * (π⁻¹ * r'.val * π) * π⁻¹,
          conj_is_matching π ⟨π⁻¹ * r'.val * π, by simpa using conj_is_matching π⁻¹ r'⟩⟩ :
            Matching n) = r' := by
        apply Subtype.ext; dsimp only; group
      rw [← hrr] at hr'
      exact (related_conj μ π p _).mp hr'
    · apply Subtype.ext; dsimp only; group

lemma neighborsWithEdge_conj_eq {n : ℕ} (μ : Multiset ℕ)
    {u v u' v' : Fin (2 * n)} {p p' : Matching n}
    (π : Equiv.Perm (Fin (2 * n))) (hπu : π u = u') (hπv : π v = v')
    (hπp : π * p.val * π⁻¹ = p'.val) :
    neighborsWithEdge μ p u v = neighborsWithEdge μ p' u' v' := by
  unfold neighborsWithEdge
  refine Set.ncard_congr (fun r _ => (⟨π * r.val * π⁻¹, conj_is_matching π r⟩ : Matching n))
    (fun r hr => ?_) (fun r₁ r₂ _ _ h => ?_) (fun r' hr' => ?_)
  · refine ⟨?_, ?_⟩
    · have hp_eq : (⟨π * p.val * π⁻¹, conj_is_matching π p⟩ : Matching n) = p' := Subtype.ext hπp
      exact hp_eq ▸ (related_conj μ π p r).mpr hr.1
    · dsimp only
      have hu_inv : π⁻¹ u' = u := by rw [← hπu]; simp
      simp [Equiv.Perm.mul_apply, hu_inv, hr.2, hπv]
  · apply Subtype.ext
    have hval := congrArg Subtype.val h
    dsimp only at hval
    calc
      r₁.val = π⁻¹ * (π * r₁.val * π⁻¹) * π := by group
      _ = π⁻¹ * (π * r₂.val * π⁻¹) * π := by rw [hval]
      _ = r₂.val := by group
  · let r : Matching n := ⟨π⁻¹ * r'.val * π, by simpa using conj_is_matching π⁻¹ r'⟩
    have hrr : (⟨π * r.val * π⁻¹, conj_is_matching π r⟩ : Matching n) = r' := by
      apply Subtype.ext; dsimp only [r]; group
    refine ⟨r, ⟨?_, ?_⟩, hrr⟩
    · have hp_eq : (⟨π * p.val * π⁻¹, conj_is_matching π p⟩ : Matching n) = p' := Subtype.ext hπp
      have hr1 : Related μ ⟨π * p.val * π⁻¹, conj_is_matching π p⟩
          ⟨π * r.val * π⁻¹, conj_is_matching π r⟩ := by
        rw [hp_eq, hrr]; exact hr'.1
      exact (related_conj μ π p r).mp hr1
    · dsimp only [r]
      simp [Equiv.Perm.mul_apply, hπu, hr'.2, ← hπv]

lemma neighborsWithEdge_eq_of_eq {n : ℕ} (μ : Multiset ℕ)
    {u v u' v' : Fin (2 * n)} (huv : u ≠ v) (huv' : u' ≠ v')
    {p p' : Matching n} (hp : p.val u = v) (hp' : p'.val u' = v') :
    neighborsWithEdge μ p u v = neighborsWithEdge μ p' u' v' := by
  obtain ⟨π, hπu, hπv, hπp⟩ := exists_perm_conj_incident huv huv' p p' hp hp'
  exact neighborsWithEdge_conj_eq μ π hπu hπv hπp

lemma neighborsWithEdge_eq_of_ne {n : ℕ} (μ : Multiset ℕ)
    {u v u' v' : Fin (2 * n)} (huv : u ≠ v) (huv' : u' ≠ v')
    {q q' : Matching n} (hq : q.val u ≠ v) (hq' : q'.val u' ≠ v') :
    neighborsWithEdge μ q u v = neighborsWithEdge μ q' u' v' := by
  obtain ⟨π, hπu, hπv, hπq⟩ := exists_perm_conj_nonincident huv huv' q q' hq hq'
  exact neighborsWithEdge_conj_eq μ π hπu hπv hπq

lemma tau_indep {n : ℕ} (μ : Multiset ℕ)
    {u v u' v' : Fin (2 * n)} (huv : u ≠ v) (huv' : u' ≠ v')
    {p q p' q' : Matching n} (hp : p.val u = v) (hq : q.val u ≠ v)
    (hp' : p'.val u' = v') (hq' : q'.val u' ≠ v') :
    (neighborsWithEdge μ p u v : ℝ) - (neighborsWithEdge μ q u v : ℝ) =
      (neighborsWithEdge μ p' u' v' : ℝ) - (neighborsWithEdge μ q' u' v' : ℝ) := by
  rw [neighborsWithEdge_eq_of_eq μ huv huv' hp hp',
      neighborsWithEdge_eq_of_ne μ huv huv' hq hq']

/-! ### Part 3: Proposition 5.2 (Equitable Edge Eigenspace & Sharpness) and Macdonald's Formula -/

lemma ncard_set_eq_sum_dec {n : ℕ} [Fintype (Matching n)] (P : Matching n → Prop)
    [DecidablePred P] :
    (({r : Matching n | P r}).ncard : ℝ) =
      ∑ r : Matching n, if P r then (1 : ℝ) else 0 := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  have htf : {r : Matching n | P r}.toFinset = Finset.univ.filter P := by
    ext r; simp
  rw [htf, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : P r <;> simp [hr]

lemma ncard_set_eq_sum {n : ℕ} [Fintype (Matching n)] (P : Matching n → Prop) :
    (({r : Matching n | P r}).ncard : ℝ) =
      ∑ r : Matching n, open Classical in if P r then (1 : ℝ) else 0 := by
  classical
  exact ncard_set_eq_sum_dec P

lemma card_matching_with_edge_eq {n : ℕ} [Fintype (Matching n)]
    {u v u' v' : Fin (2 * n)} (huv : u ≠ v) (huv' : u' ≠ v')
    (p p' : Matching n) (hp : p.val u = v) (hp' : p'.val u' = v') :
    (∑ a : Matching n, if a.val u = v then (1 : ℝ) else 0) =
      (∑ a : Matching n, if a.val u' = v' then (1 : ℝ) else 0) := by
  rw [← ncard_set_eq_sum_dec (fun a : Matching n => a.val u = v),
      ← ncard_set_eq_sum_dec (fun a : Matching n => a.val u' = v')]
  congr 1
  obtain ⟨π, hπu, hπv, _⟩ := exists_perm_conj_incident huv huv' p p' hp hp'
  refine Set.ncard_congr (fun r _ => (⟨π * r.val * π⁻¹, conj_is_matching π r⟩ : Matching n))
    (fun r hr => ?_) (fun r₁ r₂ _ _ h => ?_) (fun r' hr' => ?_)
  · have hu_inv : π⁻¹ u' = u := by rw [← hπu]; simp
    have hmem : r.val u = v := hr
    change (π * r.val * π⁻¹) u' = v'
    simp [Equiv.Perm.mul_apply, hu_inv, hmem, hπv]
  · apply Subtype.ext
    have hval := congrArg Subtype.val h
    dsimp only at hval
    calc
      r₁.val = π⁻¹ * (π * r₁.val * π⁻¹) * π := by group
      _ = π⁻¹ * (π * r₂.val * π⁻¹) * π := by rw [hval]
      _ = r₂.val := by group
  · refine ⟨⟨π⁻¹ * r'.val * π, by simpa using conj_is_matching π⁻¹ r'⟩, ?_, ?_⟩
    · have hmem : r'.val u' = v' := hr'
      change (π⁻¹ * r'.val * π) u = v
      simp [Equiv.Perm.mul_apply, hπu, hmem, ← hπv]
    · apply Subtype.ext; dsimp only; group

lemma mulVec_edgeIndicator {n : ℕ} [Fintype (Matching n)] (μ : Multiset ℕ)
    {u v u' v' : Fin (2 * n)} (huv : u ≠ v) (huv' : u' ≠ v')
    {p q : Matching n} (hp : p.val u = v) (hq : q.val u ≠ v) (r : Matching n) :
    ((adjacency μ).mulVec (fun s : Matching n => if s.val u' = v' then (1 : ℝ) else 0)) r =
      ((neighborsWithEdge μ p u v : ℝ) - (neighborsWithEdge μ q u v : ℝ)) *
        (if r.val u' = v' then (1 : ℝ) else 0) +
      (neighborsWithEdge μ q u v : ℝ) := by
  have hsum : ((adjacency μ).mulVec
      (fun s : Matching n => if s.val u' = v' then (1 : ℝ) else 0)) r =
      (neighborsWithEdge μ r u' v' : ℝ) := by
    classical
    unfold neighborsWithEdge
    rw [ncard_set_eq_sum]
    simp only [Matrix.mulVec, dotProduct, adjacency]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : Related μ r s <;> by_cases h2 : s.val u' = v' <;> simp [h1, h2]
  rw [hsum]
  by_cases hr : r.val u' = v'
  · rw [if_pos hr, neighborsWithEdge_eq_of_eq μ huv' huv hr hp]
    ring
  · rw [if_neg hr, neighborsWithEdge_eq_of_ne μ huv' huv hr hq]
    ring

/-- Proposition 5.2 (sharpness): `τ` is attained as an exact eigenvalue on `1^⊥`. -/
lemma edgeDiff_eigenvector {n : ℕ} [Fintype (Matching n)] (μ : Multiset ℕ)
    {u v : Fin (2 * n)} (huv : u ≠ v) {p q : Matching n}
    (hp : p.val u = v) (hq : q.val u ≠ v) :
    let z : Matching n → ℝ := fun s =>
      (if s.val u = v then (1 : ℝ) else 0) - (if s.val u = q.val u then (1 : ℝ) else 0)
    (∑ s : Matching n, z s) = 0 ∧
      0 < (∑ s : Matching n, z s ^ 2) ∧
      (adjacency μ).mulVec z =
        ((neighborsWithEdge μ p u v : ℝ) - (neighborsWithEdge μ q u v : ℝ)) • z ∧
      dotProduct z ((adjacency μ).mulVec z) =
        ((neighborsWithEdge μ p u v : ℝ) - (neighborsWithEdge μ q u v : ℝ)) *
          (∑ s : Matching n, z s ^ 2) := by
  intro z
  have huq : u ≠ q.val u := (matching_ne_self q u).symm
  have hsum0 : (∑ s : Matching n, z s) = 0 := by
    simp only [z, Finset.sum_sub_distrib]
    rw [card_matching_with_edge_eq huv huq p q hp rfl, sub_self]
  have hpos : 0 < (∑ s : Matching n, z s ^ 2) := by
    have hzp : z p = 1 := by simp [z, hp, Ne.symm hq]
    have hle : z p ^ 2 ≤ ∑ s : Matching n, z s ^ 2 :=
      Finset.single_le_sum (fun s _ => sq_nonneg (z s)) (Finset.mem_univ p)
    rw [hzp] at hle
    linarith
  have heig : (adjacency μ).mulVec z =
      ((neighborsWithEdge μ p u v : ℝ) - (neighborsWithEdge μ q u v : ℝ)) • z := by
    ext r
    have hsub : z = (fun s : Matching n => if s.val u = v then (1 : ℝ) else 0) -
        (fun s : Matching n => if s.val u = q.val u then (1 : ℝ) else 0) := rfl
    rw [hsub, Matrix.mulVec_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        mulVec_edgeIndicator μ huv huv hp hq r,
        mulVec_edgeIndicator μ huv huq hp hq r]
    simp only [Pi.sub_apply]
    ring
  refine ⟨hsum0, hpos, heig, ?_⟩
  rw [heig]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => by ring

lemma mulVec_ones_eq_degree {n : ℕ} [Fintype (Matching n)] (μ : Multiset ℕ)
    (p r : Matching n) :
    ((adjacency μ).mulVec (fun _ : Matching n => (1 : ℝ))) r =
      (({s : Matching n | Related μ p s}.ncard : ℕ) : ℝ) := by
  rw [ncard_related_eq μ p r, ncard_set_eq_sum]
  classical
  simp only [Matrix.mulVec, dotProduct, adjacency, mul_one]

lemma degree_eq_a_add_b {n : ℕ} [Fintype (Matching n)] (hn : 1 ≤ n) (μ : Multiset ℕ)
    {u v : Fin (2 * n)} (huv : u ≠ v) {p q : Matching n}
    (hp : p.val u = v) (hq : q.val u ≠ v) :
    (({s : Matching n | Related μ p s}.ncard : ℕ) : ℝ) =
      (neighborsWithEdge μ p u v : ℝ) +
        (2 * (n : ℝ) - 2) * (neighborsWithEdge μ q u v : ℝ) := by
  have hones : ∀ s : Matching n,
      (∑ w : Fin (2 * n), if w ≠ u then (if s.val u = w then (1 : ℝ) else 0) else 0) = 1 := by
    intro s
    have hsu : s.val u ≠ u := matching_ne_self s u
    calc
      (∑ w : Fin (2 * n), if w ≠ u then (if s.val u = w then (1 : ℝ) else 0) else 0)
          = ∑ w : Fin (2 * n), if w = s.val u then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun w _ => ?_
            by_cases hw : w = s.val u
            · subst hw; simp [hsu]
            · simp [hw, Ne.symm hw]
      _ = 1 := by simp
  have h1 := mulVec_ones_eq_degree μ p p
  have hfn : (fun _ : Matching n => (1 : ℝ)) =
      (fun s : Matching n =>
        ∑ w : Fin (2 * n), if w ≠ u then (if s.val u = w then (1 : ℝ) else 0) else 0) := by
    ext s; exact (hones s).symm
  rw [hfn] at h1
  have hlin : ((adjacency μ).mulVec (fun s : Matching n =>
      ∑ w : Fin (2 * n), if w ≠ u then (if s.val u = w then (1 : ℝ) else 0) else 0)) p =
      ∑ w : Fin (2 * n), if w ≠ u then
        ((adjacency μ).mulVec (fun s : Matching n => if s.val u = w then (1 : ℝ) else 0)) p
      else 0 := by
    simp only [Matrix.mulVec, dotProduct]
    calc
      ∑ s : Matching n, adjacency μ p s *
          ∑ w : Fin (2 * n), (if w ≠ u then if s.val u = w then (1 : ℝ) else 0 else 0)
          = ∑ s : Matching n, ∑ w : Fin (2 * n),
              adjacency μ p s * (if w ≠ u then if s.val u = w then (1 : ℝ) else 0 else 0) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ w : Fin (2 * n), ∑ s : Matching n,
            adjacency μ p s * (if w ≠ u then if s.val u = w then (1 : ℝ) else 0 else 0) :=
          Finset.sum_comm
      _ = ∑ w : Fin (2 * n), if w ≠ u then
            ∑ s : Matching n, adjacency μ p s * (if s.val u = w then (1 : ℝ) else 0) else 0 := by
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases hw : w ≠ u <;> simp [hw]
  rw [hlin] at h1
  have heval : (∑ w : Fin (2 * n), if w ≠ u then
      ((adjacency μ).mulVec (fun s : Matching n => if s.val u = w then (1 : ℝ) else 0)) p
      else 0) =
      (neighborsWithEdge μ p u v : ℝ) +
        (2 * (n : ℝ) - 2) * (neighborsWithEdge μ q u v : ℝ) := by
    have hcard : ((Finset.univ.erase u).erase v).card = 2 * n - 2 := by
      have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      have hu_mem : u ∈ (Finset.univ : Finset (Fin (2 * n))) := Finset.mem_univ u
      have c1 := Finset.card_erase_add_one hv_mem
      have c2 := Finset.card_erase_add_one hu_mem
      simp only [Finset.card_univ, Fintype.card_fin] at c2
      omega
    have hsplit : (∑ w : Fin (2 * n), if w ≠ u then
        ((adjacency μ).mulVec (fun s : Matching n => if s.val u = w then (1 : ℝ) else 0)) p
        else 0) =
        ((adjacency μ).mulVec (fun s : Matching n => if s.val u = v then (1 : ℝ) else 0)) p +
        ∑ w ∈ (Finset.univ.erase u).erase v,
          ((adjacency μ).mulVec (fun s : Matching n => if s.val u = w then (1 : ℝ) else 0)) p := by
      have hv_in : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      have hfilter : (∑ w : Fin (2 * n), if w ≠ u then
          ((adjacency μ).mulVec (fun s : Matching n => if s.val u = w then (1 : ℝ) else 0)) p
          else 0) =
          ∑ w ∈ Finset.univ.erase u,
            ((adjacency μ).mulVec (fun s : Matching n => if s.val u = w then (1 : ℝ) else 0)) p := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), if_neg (not_not.mpr rfl),
          zero_add]
        exact Finset.sum_congr rfl fun w hw => if_pos (Finset.mem_erase.mp hw).1
      rw [hfilter, ← Finset.add_sum_erase (Finset.univ.erase u) _ hv_in]
    rw [hsplit, mulVec_edgeIndicator μ huv huv hp hq p, if_pos hp]
    have hrest : (∑ w ∈ (Finset.univ.erase u).erase v,
        ((adjacency μ).mulVec (fun s : Matching n => if s.val u = w then (1 : ℝ) else 0)) p) =
        ∑ _w ∈ (Finset.univ.erase u).erase v, (neighborsWithEdge μ q u v : ℝ) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
      have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
      rw [mulVec_edgeIndicator μ huv hwu.symm hp hq p, if_neg (by rw [hp]; exact hwv.symm)]
      ring
    rw [hrest, Finset.sum_const, hcard, nsmul_eq_mul]
    have hn2 : (2 : ℕ) ≤ 2 * n := by omega
    rw [Nat.cast_sub hn2]
    push_cast
    ring
  linarith

lemma fixed_points_eq_two_count_one {n : ℕ} {μ : Multiset ℕ} {p r : Matching n}
    (hrel : Related μ p r) :
    (Finset.univ.filter (fun x : Fin (2 * n) => r.val x = p.val x)).card = 2 * μ.count 1 := by
  let σ := p.val * r.val
  have hfilt : Finset.univ.filter (fun x : Fin (2 * n) => r.val x = p.val x) =
      Finset.univ \ σ.support := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Equiv.Perm.mem_support, not_not, σ, Equiv.Perm.mul_apply]
    constructor <;> intro h
    · rw [h, matching_apply_self]
    · have := congrArg (⇑p.val) h
      simpa [matching_apply_self] using this
  rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hc := congrArg (Multiset.count 1) hrel
  change ((p.val * r.val).cycleType +
    Multiset.replicate (2 * n - (p.val * r.val).support.card) 1).count 1 = (μ + μ).count 1 at hc
  have hct0 : (p.val * r.val).cycleType.count 1 = 0 :=
    Multiset.count_eq_zero.mpr fun h1 => by
      have := Equiv.Perm.two_le_of_mem_cycleType h1
      omega
  rw [Multiset.count_add, Multiset.count_add, hct0, zero_add, Multiset.count_replicate_self] at hc
  dsimp only [σ]
  omega

lemma incident_double_count {n : ℕ} [Fintype (Matching n)] (μ : Multiset ℕ)
    {u v : Fin (2 * n)} (huv : u ≠ v) {p : Matching n} (hp : p.val u = v) :
    (n : ℝ) * (neighborsWithEdge μ p u v : ℝ) =
      (μ.count 1 : ℝ) * (({r : Matching n | Related μ p r}.ncard : ℕ) : ℝ) := by
  have hL : (∑ x : Fin (2 * n), (neighborsWithEdge μ p x (p.val x) : ℝ)) =
      2 * (n : ℝ) * (neighborsWithEdge μ p u v : ℝ) := by
    have hcongr : ∀ x : Fin (2 * n),
        neighborsWithEdge μ p x (p.val x) = neighborsWithEdge μ p u v := fun x =>
      neighborsWithEdge_eq_of_eq μ (matching_ne_self p x).symm huv rfl hp
    simp only [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hR : (∑ x : Fin (2 * n), (neighborsWithEdge μ p x (p.val x) : ℝ)) =
      2 * (μ.count 1 : ℝ) * (({r : Matching n | Related μ p r}.ncard : ℕ) : ℝ) := by
    classical
    calc
      (∑ x : Fin (2 * n), (neighborsWithEdge μ p x (p.val x) : ℝ))
          = ∑ x : Fin (2 * n), ∑ r : Matching n,
              if Related μ p r ∧ r.val x = p.val x then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            unfold neighborsWithEdge
            exact ncard_set_eq_sum_dec (fun r : Matching n => Related μ p r ∧ r.val x = p.val x)
      _ = ∑ r : Matching n, ∑ x : Fin (2 * n),
            if Related μ p r ∧ r.val x = p.val x then (1 : ℝ) else 0 := Finset.sum_comm
      _ = ∑ r : Matching n, if Related μ p r then
            ((Finset.univ.filter (fun x : Fin (2 * n) => r.val x = p.val x)).card : ℝ)
          else 0 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hr : Related μ p r
            · rw [if_pos hr, Finset.card_filter]
              push_cast
              refine Finset.sum_congr rfl fun x _ => by simp [hr]
            · simp [hr]
      _ = ∑ r : Matching n, if Related μ p r then (2 * (μ.count 1 : ℝ)) else 0 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hr : Related μ p r
            · rw [if_pos hr, if_pos hr, fixed_points_eq_two_count_one hr]
              push_cast; rfl
            · simp [hr]
      _ = 2 * (μ.count 1 : ℝ) * (({r : Matching n | Related μ p r}.ncard : ℕ) : ℝ) := by
            rw [ncard_set_eq_sum (fun r : Matching n => Related μ p r), Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hr : Related μ p r <;> simp [hr]
  linarith

/-- Macdonald's closed-form formula (Lemma 2.2 of `arXiv:2510.17135`) proved combinatorially. -/
lemma macdonald_eigenvalue_formula {n : ℕ} [Fintype (Matching n)] (hn : 2 ≤ n)
    (μ : Multiset ℕ) {u v : Fin (2 * n)} (huv : u ≠ v)
    {p q : Matching n} (hp : p.val u = v) (hq : q.val u ≠ v) :
    2 * (n : ℝ) * ((n : ℝ) - 1) *
        ((neighborsWithEdge μ p u v : ℝ) - (neighborsWithEdge μ q u v : ℝ)) =
      ((2 * (n : ℝ) - 1) * (μ.count 1 : ℝ) - (n : ℝ)) *
        (({r : Matching n | Related μ p r}.ncard : ℕ) : ℝ) := by
  have hdeg := degree_eq_a_add_b (by omega : 1 ≤ n) μ huv hp hq
  have hinc := incident_double_count μ huv hp
  linear_combination (2 * (n : ℝ) - 1) * hinc + (n : ℝ) * hdeg

/-! ### Part 4: Orthogonal Block-Diagonalization onto the Edge-Orthogonal Complement -/

lemma rayleigh_of_edgeOrtho {n : ℕ} [Fintype (Matching n)] (hn : 2 ≤ n) (μ : Multiset ℕ)
    {u v : Fin (2 * n)} (huv : u ≠ v) {p q : Matching n}
    (hp : p.val u = v) (hq : q.val u ≠ v)
    (hW : ∀ w : Matching n → ℝ,
      (∀ u' v' : Fin (2 * n), u' ≠ v' →
        (∑ a : Matching n, if a.val u' = v' then w a else 0) = 0) →
      dotProduct w ((adjacency μ).mulVec w) ≤
        ((neighborsWithEdge μ p u v : ℝ) - (neighborsWithEdge μ q u v : ℝ)) *
          (∑ a : Matching n, w a ^ 2))
    (x : Matching n → ℝ) (hx : (∑ a : Matching n, x a) = 0) :
    dotProduct x ((adjacency μ).mulVec x) ≤
      ((neighborsWithEdge μ p u v : ℝ) - (neighborsWithEdge μ q u v : ℝ)) *
        (∑ a : Matching n, x a ^ 2) := by
  let τ : ℝ := (neighborsWithEdge μ p u v : ℝ) - (neighborsWithEdge μ q u v : ℝ)
  let e := EuclideanSpace.equiv (Matching n) ℝ
  let S : Set (EuclideanSpace ℝ (Matching n)) :=
    {g | ∃ u' v' : Fin (2 * n), u' ≠ v' ∧
      g = e.symm (fun a : Matching n => if a.val u' = v' then (1 : ℝ) else 0)}
  let K : Submodule ℝ (EuclideanSpace ℝ (Matching n)) := Submodule.span ℝ S
  let xE : EuclideanSpace ℝ (Matching n) := e.symm x
  let yE : EuclideanSpace ℝ (Matching n) := K.starProjection xE
  let wE : EuclideanSpace ℝ (Matching n) := xE - yE
  let y : Matching n → ℝ := e yE
  let w : Matching n → ℝ := e wE
  have hyK : yE ∈ K := K.starProjection_apply_mem xE
  have hwK : wE ∈ Kᗮ := K.sub_starProjection_mem_orthogonal xE
  have hxyw : ∀ a : Matching n, x a = y a + w a := fun a => by
    change (e xE) a = (e yE) a + (e (xE - yE)) a
    simp [map_sub]
  have hw_ortho : ∀ g ∈ K, dotProduct w (e g) = 0 := by
    intro g hg
    have hin : inner ℝ wE g = 0 := (Submodule.mem_orthogonal' K wE).mp hwK g hg
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm, w, e] using hin
  have hw_edge : ∀ u' v' : Fin (2 * n), u' ≠ v' →
      (∑ a : Matching n, if a.val u' = v' then w a else 0) = 0 := by
    intro u' v' huv'
    let g := e.symm (fun a : Matching n => if a.val u' = v' then (1 : ℝ) else 0)
    have hgK : g ∈ K := Submodule.subset_span ⟨u', v', huv', rfl⟩
    have h0 := hw_ortho g hgK
    have heg : e g = (fun a : Matching n => if a.val u' = v' then (1 : ℝ) else 0) :=
      e.apply_symm_apply _
    rw [heg] at h0
    simpa [dotProduct] using h0
  have h1K : e.symm (fun _ : Matching n => (1 : ℝ)) ∈ K := by
    let u₀ : Fin (2 * n) := ⟨0, by omega⟩
    have hsum1 : (fun _ : Matching n => (1 : ℝ)) =
        ∑ v' ∈ Finset.univ.erase u₀,
          (fun a : Matching n => if a.val u₀ = v' then (1 : ℝ) else 0) := by
      ext a
      rw [Finset.sum_apply]
      have hau : a.val u₀ ∈ Finset.univ.erase u₀ :=
        Finset.mem_erase.mpr ⟨matching_ne_self a u₀, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hau, if_pos rfl]
      have h0 : (∑ v' ∈ (Finset.univ.erase u₀).erase (a.val u₀),
          if a.val u₀ = v' then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun v' hv' => if_neg (Finset.mem_erase.mp hv').1.symm
      linarith
    rw [hsum1, map_sum]
    refine Submodule.sum_mem K fun v' hv' => Submodule.subset_span ?_
    exact ⟨u₀, v', (Finset.mem_erase.mp hv').1.symm, rfl⟩
  have hw_sum : (∑ a : Matching n, w a) = 0 := by
    have h0 := hw_ortho (e.symm (fun _ : Matching n => (1 : ℝ))) h1K
    rw [e.apply_symm_apply] at h0
    simpa [dotProduct] using h0
  have hy_sum : (∑ a : Matching n, y a) = 0 := by
    have hsplit : (∑ a : Matching n, x a) = (∑ a : Matching n, y a) + (∑ a : Matching n, w a) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => hxyw a
    linarith
  have hy_const : ∃ c : ℝ, ∀ r : Matching n,
      ((adjacency μ).mulVec y) r = τ * y r + c := by
    let M : Submodule ℝ (EuclideanSpace ℝ (Matching n)) :=
      { carrier := {z | ∃ c : ℝ, ∀ r : Matching n,
          ((adjacency μ).mulVec (e z)) r = τ * (e z) r + c}
        zero_mem' := ⟨0, fun r => by simp [Matrix.mulVec]⟩
        add_mem' := by
          rintro z₁ z₂ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
          refine ⟨c₁ + c₂, fun r => ?_⟩
          have hm : (adjacency μ).mulVec (e (z₁ + z₂)) =
              (adjacency μ).mulVec (e z₁) + (adjacency μ).mulVec (e z₂) := by
            rw [map_add, Matrix.mulVec_add]
          have hr := congrFun hm r
          rw [Pi.add_apply, hc₁ r, hc₂ r] at hr
          have he_add : (e (z₁ + z₂)) r = (e z₁) r + (e z₂) r := by simp [map_add]
          rw [he_add]
          linear_combination hr
        smul_mem' := by
          rintro α z ⟨c, hc⟩
          refine ⟨α * c, fun r => ?_⟩
          have hm : (adjacency μ).mulVec (e (α • z)) = α • (adjacency μ).mulVec (e z) := by
            rw [map_smul, Matrix.mulVec_smul]
          have hr := congrFun hm r
          rw [Pi.smul_apply, smul_eq_mul, hc r] at hr
          have he_smul : (e (α • z)) r = α * (e z) r := by simp [map_smul]
          rw [he_smul]
          linear_combination hr }
    have hKM : K ≤ M := Submodule.span_le.mpr fun g hg => by
      rcases hg with ⟨u', v', huv', rfl⟩
      refine ⟨(neighborsWithEdge μ q u v : ℝ), fun r => ?_⟩
      rw [e.apply_symm_apply]
      exact mulVec_edgeIndicator μ huv huv' hp hq r
    exact hKM hyK
  obtain ⟨c, hc⟩ := hy_const
  have hc0 : c = 0 := by
    have hsumL : (∑ r : Matching n, ((adjacency μ).mulVec y) r) = 0 := by
      have h1 : (∑ r : Matching n, ((adjacency μ).mulVec y) r) =
          dotProduct (fun _ : Matching n => (1 : ℝ)) ((adjacency μ).mulVec y) := by
        simp [dotProduct]
      rw [h1, dotProduct_adjacency_comm, dotProduct]
      have hdeg : ∀ r : Matching n,
          ((adjacency μ).mulVec (fun _ : Matching n => (1 : ℝ))) r =
            (({s : Matching n | Related μ p s}.ncard : ℕ) : ℝ) :=
        mulVec_ones_eq_degree μ p
      simp only [hdeg, ← Finset.sum_mul, hy_sum, zero_mul]
    have hsumR : (∑ r : Matching n, ((adjacency μ).mulVec y) r) =
        (Fintype.card (Matching n) : ℝ) * c := by
      simp only [hc, Finset.sum_add_distrib, ← Finset.mul_sum, hy_sum, mul_zero, zero_add,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_pos : (0 : ℝ) < (Fintype.card (Matching n) : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨p⟩
    nlinarith
  have hy_eig : (adjacency μ).mulVec y = τ • y := by
    ext r
    simp [hc r, hc0]
  have hyw0 : dotProduct w y = 0 := hw_ortho yE hyK
  have hyAw : dotProduct y ((adjacency μ).mulVec w) = 0 := by
    rw [dotProduct_adjacency_comm μ y w, hy_eig]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ a : Matching n, w a * (τ * y a)
          = τ * dotProduct w y := by
            simp only [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
      _ = 0 := by rw [hyw0, mul_zero]
  have hx_eq : x = y + w := funext hxyw
  have hquad : dotProduct x ((adjacency μ).mulVec x) =
      τ * (∑ a : Matching n, y a ^ 2) + dotProduct w ((adjacency μ).mulVec w) := by
    rw [hx_eq, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      dotProduct_adjacency_comm μ w y, hyAw, hy_eig]
    have hyy : dotProduct y (τ • y) = τ * (∑ a : Matching n, y a ^ 2) := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    linarith
  have hnorm : (∑ a : Matching n, x a ^ 2) =
      (∑ a : Matching n, y a ^ 2) + (∑ a : Matching n, w a ^ 2) := by
    have hexp : (∑ a : Matching n, x a ^ 2) =
        (∑ a : Matching n, y a ^ 2) + 2 * dotProduct w y + (∑ a : Matching n, w a ^ 2) := by
      simp only [hxyw, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    linarith
  have hw_bound : dotProduct w ((adjacency μ).mulVec w) ≤ τ * (∑ a : Matching n, w a ^ 2) :=
    hW w hw_edge
  change dotProduct x ((adjacency μ).mulVec x) ≤ τ * (∑ a : Matching n, x a ^ 2)
  rw [hquad, hnorm, mul_add]
  linarith

/-! ### Part 5: Unconditional Closure of `μ = {1, ..., 1}` (All `n ≥ 2`) and All `n ∈ {2, 3}` -/

lemma eq_replicate_one_of_count_one {n : ℕ} {μ : Multiset ℕ}
    (hsum : μ.sum = n) (hpos : ∀ t ∈ μ, 0 < t) (hc : n ≤ μ.count 1) :
    μ = Multiset.replicate n 1 := by
  have hle : Multiset.replicate n 1 ≤ μ := Multiset.le_count_iff_replicate_le.mp hc
  obtain ⟨ν, hμ⟩ := Multiset.le_iff_exists_add.mp hle
  have hν_sum : ν.sum = 0 := by
    have hs := congrArg Multiset.sum hμ
    simp [hsum] at hs
    omega
  have hν0 : ν = 0 := by
    by_contra hne
    obtain ⟨t, ht⟩ := Multiset.exists_mem_of_ne_zero hne
    have ht_pos : 0 < t := hpos t (hμ ▸ Multiset.mem_add.mpr (Or.inr ht))
    have ht_le : t ≤ ν.sum := Multiset.le_sum_of_mem ht
    omega
  rw [hμ, hν0, add_zero]

lemma related_replicate_one_iff {n : ℕ} (p r : Matching n) :
    Related (Multiset.replicate n 1) p r ↔ p = r := by
  unfold Related
  constructor
  · intro h
    let σ := p.val * r.val
    have hσ1 : σ = 1 := by
      by_contra hne
      have hct_ne : σ.cycleType ≠ 0 := mt Equiv.Perm.cycleType_eq_zero.mp hne
      obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero hct_ne
      have hm2 : 2 ≤ m := Equiv.Perm.two_le_of_mem_cycleType hm
      have hm_in : m ∈ Multiset.replicate n 1 + Multiset.replicate n 1 := by
        rw [← h]; exact Multiset.mem_add.mpr (Or.inl hm)
      rw [← Multiset.replicate_add] at hm_in
      have hm1 : m = 1 := Multiset.eq_of_mem_replicate hm_in
      omega
    have hpr : p.val * r.val = 1 := hσ1
    apply Subtype.ext
    exact (mul_eq_one_iff_eq_inv.mp hpr).trans (matching_inv r)
  · rintro rfl
    simp only [p.property.1, Equiv.Perm.cycleType_one, zero_add, Equiv.Perm.support_one,
      Finset.card_empty, Nat.sub_zero, two_mul, Multiset.replicate_add]

lemma rayleigh_replicate_one {n : ℕ} [Fintype (Matching n)]
    {u v : Fin (2 * n)} {p q : Matching n} (hp : p.val u = v) (hq : q.val u ≠ v)
    (x : Matching n → ℝ) :
    dotProduct x ((adjacency (Multiset.replicate n 1)).mulVec x) ≤
      ((neighborsWithEdge (Multiset.replicate n 1) p u v : ℝ) -
        (neighborsWithEdge (Multiset.replicate n 1) q u v : ℝ)) *
        (∑ a : Matching n, x a ^ 2) := by
  have hadj : ∀ a b : Matching n,
      adjacency (Multiset.replicate n 1) a b = if a = b then 1 else 0 := by
    intro a b
    classical
    change (if Related (Multiset.replicate n 1) a b then (1 : ℝ) else 0) =
      if a = b then 1 else 0
    simp only [related_replicate_one_iff]
  have hp_edge : (neighborsWithEdge (Multiset.replicate n 1) p u v : ℝ) = 1 := by
    unfold neighborsWithEdge
    rw [ncard_set_eq_sum]
    simp only [related_replicate_one_iff]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), if_pos ⟨rfl, hp⟩]
    have h0 : (∑ r ∈ Finset.univ.erase p,
        open Classical in if (p = r ∧ r.val u = v) then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun r hr => if_neg fun h => (Finset.mem_erase.mp hr).1 h.1.symm
    linarith
  have hq_edge : (neighborsWithEdge (Multiset.replicate n 1) q u v : ℝ) = 0 := by
    unfold neighborsWithEdge
    rw [ncard_set_eq_sum]
    refine Finset.sum_eq_zero fun r _ => if_neg ?_
    rintro ⟨hqr, hru⟩
    have hq_eq : q = r := (related_replicate_one_iff q r).mp hqr
    exact hq (hq_eq ▸ hru)
  have hquad : dotProduct x ((adjacency (Multiset.replicate n 1)).mulVec x) =
      ∑ a : Matching n, x a ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, hadj]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), if_pos rfl, one_mul]
    have h0 : (∑ b ∈ Finset.univ.erase a, (if a = b then (1 : ℝ) else 0) * x b) = 0 :=
      Finset.sum_eq_zero fun b hb => by simp [(Finset.mem_erase.mp hb).1.symm]
    rw [h0, add_zero, sq]
  rw [hquad, hp_edge, hq_edge]
  linarith

lemma not_related_two_one_self (a : Matching 3) :
    ¬ Related ({2, 1} : Multiset ℕ) a a := by
  unfold Related
  simp only [a.property.1, Equiv.Perm.cycleType_one, zero_add, Equiv.Perm.support_one,
    Finset.card_empty, Nat.sub_zero]
  intro h
  have h2 : (2 : ℕ) ∈ Multiset.replicate (2 * 3) 1 := by
    rw [h]; simp
  have := Multiset.eq_of_mem_replicate h2
  omega

lemma common_vertices_matching_three (a b : Matching 3) :
    ((Finset.univ.filter (fun x : Fin (2 * 3) => a.val x = b.val x)).card : ℝ) =
      (if a = b then (6 : ℝ) else 0) + 2 * adjacency ({2, 1} : Multiset ℕ) a b := by
  classical
  by_cases hab : a = b
  · subst hab
    have hnr := not_related_two_one_self a
    have hadj : adjacency ({2, 1} : Multiset ℕ) a a = 0 := by
      change (if Related ({2, 1} : Multiset ℕ) a a then (1 : ℝ) else 0) = 0
      exact if_neg hnr
    rw [if_pos rfl, hadj]
    simp
  · rw [if_neg hab, zero_add]
    by_cases hrel : Related ({2, 1} : Multiset ℕ) a b
    · have hadj : adjacency ({2, 1} : Multiset ℕ) a b = 1 := by
        change (if Related ({2, 1} : Multiset ℕ) a b then (1 : ℝ) else 0) = 1
        exact if_pos hrel
      have hfp := fixed_points_eq_two_count_one (related_symm.mp hrel)
      have hc1 : ({2, 1} : Multiset ℕ).count 1 = 1 := by decide
      rw [hc1] at hfp
      rw [hfp, hadj]
      norm_num
    · have hadj : adjacency ({2, 1} : Multiset ℕ) a b = 0 := by
        change (if Related ({2, 1} : Multiset ℕ) a b then (1 : ℝ) else 0) = 0
        exact if_neg hrel
      rw [hadj, mul_zero]
      suffices hemp : Finset.univ.filter (fun x : Fin (2 * 3) => a.val x = b.val x) = ∅ by
        rw [hemp]; simp
      by_contra hne
      obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hab_u₀ : a.val u₀ = b.val u₀ := (Finset.mem_filter.mp hu₀).2
      let v₀ := a.val u₀
      have hbu₀ : b.val u₀ = v₀ := hab_u₀.symm
      have hu₀v₀ : u₀ ≠ v₀ := (matching_ne_self a u₀).symm
      have hav₀ : a.val v₀ = u₀ := matching_apply_self a u₀
      have hbv₀ : b.val v₀ = u₀ := (matching_eq_symm b).mp hbu₀
      let S : Finset (Fin (2 * 3)) := (Finset.univ.erase u₀).erase v₀
      have hS_card : S.card = 4 := by
        have hv_mem : v₀ ∈ (Finset.univ : Finset (Fin (2 * 3))).erase u₀ :=
          Finset.mem_erase.mpr ⟨hu₀v₀.symm, Finset.mem_univ v₀⟩
        have c1 := Finset.card_erase_add_one hv_mem
        have c2 := Finset.card_erase_add_one (Finset.mem_univ u₀)
        simp only [Finset.card_univ, Fintype.card_fin] at c2
        dsimp only [S]
        omega
      have haS' : ∀ x ∈ S, a.val x ∈ S := by
        intro x hx
        have hxv : x ≠ v₀ := (Finset.mem_erase.mp hx).1
        have hxu : x ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
        · intro h; exact hxu (a.val.injective h)
        · intro h; exact hxv (a.val.injective (h.trans hav₀.symm))
      have hbS' : ∀ x ∈ S, b.val x ∈ S := by
        intro x hx
        have hxv : x ≠ v₀ := (Finset.mem_erase.mp hx).1
        have hxu : x ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
        · intro h; exact hxu (b.val.injective (h.trans hbu₀.symm))
        · intro h; exact hxv (b.val.injective (h.trans hbv₀.symm))
      have hne_on_S : ∀ x ∈ S, a.val x ≠ b.val x := by
        intro u₁ hu₁ h_eq
        let v₁ := a.val u₁
        have hbu₁ : b.val u₁ = v₁ := h_eq.symm
        have hu₁v₁ : u₁ ≠ v₁ := (matching_ne_self a u₁).symm
        have hv₁S : v₁ ∈ S := haS' u₁ hu₁
        have hav₁ : a.val v₁ = u₁ := matching_apply_self a u₁
        have hbv₁ : b.val v₁ = u₁ := (matching_eq_symm b).mp hbu₁
        let T : Finset (Fin (2 * 3)) := (S.erase u₁).erase v₁
        have hT_card : T.card = 2 := by
          have hv₁_in : v₁ ∈ S.erase u₁ := Finset.mem_erase.mpr ⟨hu₁v₁.symm, hv₁S⟩
          have c1 := Finset.card_erase_add_one hv₁_in
          have c2 := Finset.card_erase_add_one hu₁
          dsimp only [T]; omega
        have haT : ∀ z ∈ T, a.val z ∈ T := by
          intro z hz
          have hzv₁ : z ≠ v₁ := (Finset.mem_erase.mp hz).1
          have hzu₁ : z ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
          have hzS : z ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
          refine Finset.mem_erase.mpr ⟨fun h => hzu₁ (a.val.injective h),
            Finset.mem_erase.mpr ⟨fun h => hzv₁ (a.val.injective (h.trans hav₁.symm)),
              haS' z hzS⟩⟩
        have hbT : ∀ z ∈ T, b.val z ∈ T := by
          intro z hz
          have hzv₁ : z ≠ v₁ := (Finset.mem_erase.mp hz).1
          have hzu₁ : z ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
          have hzS : z ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
          refine Finset.mem_erase.mpr ⟨fun h => hzu₁ (b.val.injective (h.trans hbu₁.symm)),
            Finset.mem_erase.mpr ⟨fun h => hzv₁ (b.val.injective (h.trans hbv₁.symm)),
              hbS' z hzS⟩⟩
        have hab_all : a = b := by
          apply Subtype.ext
          refine Equiv.Perm.ext_iff.mpr fun z => ?_
          by_cases hzu₀ : z = u₀
          · rw [hzu₀]; exact hab_u₀
          · by_cases hzv₀ : z = v₀
            · rw [hzv₀, hav₀, hbv₀]
            · by_cases hzu₁ : z = u₁
              · rw [hzu₁]; exact h_eq
              · by_cases hzv₁ : z = v₁
                · rw [hzv₁, hav₁, hbv₁]
                · have hzS : z ∈ S := Finset.mem_erase.mpr ⟨hzv₀,
                    Finset.mem_erase.mpr ⟨hzu₀, Finset.mem_univ z⟩⟩
                  have hzT : z ∈ T := Finset.mem_erase.mpr ⟨hzv₁,
                    Finset.mem_erase.mpr ⟨hzu₁, hzS⟩⟩
                  have haz : a.val z ∈ T.erase z :=
                    Finset.mem_erase.mpr ⟨matching_ne_self a z, haT z hzT⟩
                  have hbz : b.val z ∈ T.erase z :=
                    Finset.mem_erase.mpr ⟨matching_ne_self b z, hbT z hzT⟩
                  have hc1 : (T.erase z).card ≤ 1 := by
                    have cz := Finset.card_erase_add_one hzT
                    omega
                  exact Finset.card_le_one.mp hc1 (a.val z) haz (b.val z) hbz
        exact hab hab_all
      let σ := a.val * b.val
      have hsup : σ.support = S := by
        ext x
        simp only [Equiv.Perm.mem_support, σ, Equiv.Perm.mul_apply]
        constructor
        · intro hx
          by_contra hxS
          have hmem : x = u₀ ∨ x = v₀ := by
            simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, not_and_or, not_not] at hxS
            tauto
          rcases hmem with rfl | rfl
          · exact hx (by rw [hbu₀, hav₀])
          · exact hx (by rw [hbv₀])
        · intro hxS hfix
          have heq : b.val x = a.val x := by
            rw [← matching_apply_self a (b.val x), hfix]
          exact hne_on_S x hxS heq.symm
      have hσ_sq : σ ^ 2 = 1 := by
        rw [sq]
        refine Equiv.Perm.ext_iff.mpr fun x => ?_
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
        by_cases hxS : x ∈ S
        · let p₁ := a.val x
          let q₁ := b.val x
          have hp₁S : p₁ ∈ S := haS' x hxS
          have hq₁S : q₁ ∈ S := hbS' x hxS
          have hxp₁ : x ≠ p₁ := (matching_ne_self a x).symm
          have hxq₁ : x ≠ q₁ := (matching_ne_self b x).symm
          have hp₁q₁ : p₁ ≠ q₁ := hne_on_S x hxS
          let R := ((S.erase x).erase p₁).erase q₁
          have hR_le : R.card ≤ 1 := by
            have hq₁_in : q₁ ∈ (S.erase x).erase p₁ :=
              Finset.mem_erase.mpr ⟨hp₁q₁.symm, Finset.mem_erase.mpr ⟨hxq₁.symm, hq₁S⟩⟩
            have hp₁_in : p₁ ∈ S.erase x := Finset.mem_erase.mpr ⟨hxp₁.symm, hp₁S⟩
            have c3 := Finset.card_erase_add_one hq₁_in
            have c2 := Finset.card_erase_add_one hp₁_in
            have c1 := Finset.card_erase_add_one hxS
            dsimp only [R]; omega
          have haq₁_R : a.val q₁ ∈ R := by
            refine Finset.mem_erase.mpr ⟨matching_ne_self a q₁, Finset.mem_erase.mpr ⟨?_,
              Finset.mem_erase.mpr ⟨?_, haS' q₁ hq₁S⟩⟩⟩
            · intro h; exact hxq₁.symm (a.val.injective h)
            · intro h; apply hp₁q₁.symm; dsimp only [p₁]; rw [← h, matching_apply_self]
          have hbp₁_R : b.val p₁ ∈ R := by
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨matching_ne_self b p₁,
              Finset.mem_erase.mpr ⟨?_, hbS' p₁ hp₁S⟩⟩⟩
            · intro h; exact hxp₁.symm (b.val.injective h)
            · intro h; apply hp₁q₁; dsimp only [q₁]; rw [← h, matching_apply_self]
          have heq_R : a.val q₁ = b.val p₁ :=
            Finset.card_le_one.mp hR_le (a.val q₁) haq₁_R (b.val p₁) hbp₁_R
          dsimp only [σ]
          simp only [Equiv.Perm.mul_apply]
          change a.val (b.val (a.val q₁)) = x
          rw [heq_R, matching_apply_self b p₁, matching_apply_self a x]
        · have hnot : x ∉ σ.support := hsup ▸ hxS
          have hfix : σ x = x := by
            by_contra hne_x
            exact hnot (Equiv.Perm.mem_support.mpr hne_x)
          rw [hfix, hfix]
      have hall2 : ∀ m ∈ σ.cycleType, m = 2 := by
        intro m hm
        have hm_ge : 2 ≤ m := Equiv.Perm.two_le_of_mem_cycleType hm
        have hm_dvd_lcm : m ∣ σ.cycleType.lcm := Multiset.dvd_lcm hm
        rw [Equiv.Perm.lcm_cycleType] at hm_dvd_lcm
        have hord_dvd : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one hσ_sq
        have hm_le : m ≤ 2 := Nat.le_of_dvd (by omega) (dvd_trans hm_dvd_lcm hord_dvd)
        omega
      have hct_rep : σ.cycleType = Multiset.replicate σ.cycleType.card 2 :=
        Multiset.eq_replicate.mpr ⟨rfl, hall2⟩
      have hct_sum : σ.cycleType.sum = 4 := by
        rw [Equiv.Perm.sum_cycleType, hsup, hS_card]
      have hct_card : σ.cycleType.card = 2 := by
        rw [hct_rep, Multiset.sum_replicate, smul_eq_mul] at hct_sum
        omega
      have hrel_true : Related ({2, 1} : Multiset ℕ) a b := by
        unfold Related
        change σ.cycleType + Multiset.replicate (2 * 3 - σ.support.card) 1 = {2, 1} + {2, 1}
        rw [hct_rep, hct_card, hsup, hS_card]
        decide
      exact hrel hrel_true

lemma gram_identity_matching_three [Fintype (Matching 3)] (f : Matching 3 → ℝ) :
    (∑ u' : Fin (2 * 3), ∑ v' : Fin (2 * 3),
      (∑ a : Matching 3, if a.val u' = v' then f a else 0) ^ 2) =
      6 * (∑ a : Matching 3, f a ^ 2) +
        2 * dotProduct f ((adjacency ({2, 1} : Multiset ℕ)).mulVec f) := by
  have hinner_u : ∀ u' : Fin (2 * 3),
      (∑ v' : Fin (2 * 3), (∑ a : Matching 3, if a.val u' = v' then f a else 0) ^ 2) =
        ∑ a : Matching 3, ∑ b : Matching 3,
          f a * f b * (if a.val u' = b.val u' then (1 : ℝ) else 0) := by
    intro u'
    have hsq : ∀ v' : Fin (2 * 3),
        (∑ a : Matching 3, if a.val u' = v' then f a else 0) ^ 2 =
          ∑ a : Matching 3, ∑ b : Matching 3,
            f a * f b * (if a.val u' = v' ∧ b.val u' = v' then (1 : ℝ) else 0) := by
      intro v'
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases ha : a.val u' = v' <;> by_cases hb : b.val u' = v' <;>
        simp [ha, hb, mul_comm]
    simp only [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    by_cases hab : a.val u' = b.val u'
    · rw [if_pos hab, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (a.val u')),
        if_pos ⟨rfl, hab.symm⟩]
      have h0 : (∑ v' ∈ Finset.univ.erase (a.val u'),
          if a.val u' = v' ∧ b.val u' = v' then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun v' hv' => if_neg fun h => (Finset.mem_erase.mp hv').1 h.1.symm
      linarith
    · rw [if_neg hab]
      exact Finset.sum_eq_zero fun v' _ => if_neg fun h => hab (h.1.trans h.2.symm)
  simp only [hinner_u]
  rw [Finset.sum_comm]
  have hstep : (∑ a : Matching 3, ∑ u' : Fin (2 * 3), ∑ b : Matching 3,
      f a * f b * (if a.val u' = b.val u' then (1 : ℝ) else 0)) =
      ∑ a : Matching 3, ∑ b : Matching 3,
        f a * f b * ((if a = b then (6 : ℝ) else 0) +
          2 * adjacency ({2, 1} : Multiset ℕ) a b) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, ← common_vertices_matching_three a b, Finset.card_filter]
    push_cast; rfl
  rw [hstep]
  have hsplit : (∑ a : Matching 3, ∑ b : Matching 3,
      f a * f b * ((if a = b then (6 : ℝ) else 0) +
        2 * adjacency ({2, 1} : Multiset ℕ) a b)) =
      (∑ a : Matching 3, ∑ b : Matching 3, f a * f b * (if a = b then (6 : ℝ) else 0)) +
      (∑ a : Matching 3, ∑ b : Matching 3,
        f a * f b * (2 * adjacency ({2, 1} : Multiset ℕ) a b)) := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hsplit]
  have hdiag : (∑ a : Matching 3, ∑ b : Matching 3, f a * f b * (if a = b then (6 : ℝ) else 0)) =
      6 * (∑ a : Matching 3, f a ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), if_pos rfl]
    have h0 : (∑ b ∈ Finset.univ.erase a, f a * f b * (if a = b then (6 : ℝ) else 0)) = 0 :=
      Finset.sum_eq_zero fun b hb => by simp [(Finset.mem_erase.mp hb).1.symm]
    rw [h0, add_zero]
    ring
  have hoff : (∑ a : Matching 3, ∑ b : Matching 3,
      f a * f b * (2 * adjacency ({2, 1} : Multiset ℕ) a b)) =
      2 * dotProduct f ((adjacency ({2, 1} : Multiset ℕ)).mulVec f) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hdiag, hoff]

lemma rayleigh_three_two_one [Fintype (Matching 3)]
    {u v : Fin (2 * 3)} (huv : u ≠ v) {p q : Matching 3}
    (hp : p.val u = v) (hq : q.val u ≠ v)
    (w : Matching 3 → ℝ)
    (hw : ∀ u' v' : Fin (2 * 3), u' ≠ v' →
      (∑ a : Matching 3, if a.val u' = v' then w a else 0) = 0) :
    dotProduct w ((adjacency ({2, 1} : Multiset ℕ)).mulVec w) ≤
      ((neighborsWithEdge ({2, 1} : Multiset ℕ) p u v : ℝ) -
        (neighborsWithEdge ({2, 1} : Multiset ℕ) q u v : ℝ)) *
        (∑ a : Matching 3, w a ^ 2) := by
  have hgw := gram_identity_matching_three w
  have hgw_lhs : (∑ u' : Fin (2 * 3), ∑ v' : Fin (2 * 3),
      (∑ a : Matching 3, if a.val u' = v' then w a else 0) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun v' _ => ?_
    by_cases huv' : u' = v'
    · subst huv'
      have h0 : (∑ a : Matching 3, if a.val u' = u' then w a else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => if_neg (matching_ne_self a u')
      rw [h0]; norm_num
    · rw [hw u' v' huv']; norm_num
  rw [hgw_lhs] at hgw
  have hw_quad : dotProduct w ((adjacency ({2, 1} : Multiset ℕ)).mulVec w) =
      (-3 : ℝ) * (∑ a : Matching 3, w a ^ 2) := by linarith
  obtain ⟨_, hz_pos, _, hz_quad⟩ := edgeDiff_eigenvector ({2, 1} : Multiset ℕ) huv hp hq
  let z : Matching 3 → ℝ := fun s =>
    (if s.val u = v then (1 : ℝ) else 0) - (if s.val u = q.val u then (1 : ℝ) else 0)
  have hgz := gram_identity_matching_three z
  have hgz_nonneg : 0 ≤ ∑ u' : Fin (2 * 3), ∑ v' : Fin (2 * 3),
      (∑ a : Matching 3, if a.val u' = v' then z a else 0) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htau_ge : (-3 : ℝ) ≤
      (neighborsWithEdge ({2, 1} : Multiset ℕ) p u v : ℝ) -
        (neighborsWithEdge ({2, 1} : Multiset ℕ) q u v : ℝ) := by
    nlinarith
  have hw_sq_nonneg : 0 ≤ ∑ a : Matching 3, w a ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg (w a)
  rw [hw_quad]
  nlinarith

lemma count_one_eq_three_of_two_le {μ : Multiset ℕ}
    (hsum : μ.sum = 3) (hpos : ∀ t ∈ μ, 0 < t) (h2 : 2 ≤ μ.count 1) :
    3 ≤ μ.count 1 := by
  have hle : Multiset.replicate 2 1 ≤ μ := Multiset.le_count_iff_replicate_le.mp h2
  obtain ⟨ν, hμ⟩ := Multiset.le_iff_exists_add.mp hle
  have hν_sum : ν.sum = 1 := by
    have hs := congrArg Multiset.sum hμ
    simp [hsum] at hs
    omega
  have hν_ne : ν ≠ 0 := by
    rintro rfl
    simp at hν_sum
  obtain ⟨t, ht⟩ := Multiset.exists_mem_of_ne_zero hν_ne
  have ht_pos : 0 < t := hpos t (hμ ▸ Multiset.mem_add.mpr (Or.inr ht))
  have ht_le : t ≤ ν.sum := Multiset.le_sum_of_mem ht
  have ht1 : t = 1 := by omega
  subst ht1
  obtain ⟨ν', rfl⟩ := Multiset.exists_cons_of_mem ht
  have hμ_cnt : μ.count 1 = (Multiset.replicate 2 1 + (1 ::ₘ ν')).count 1 := congrArg _ hμ
  simp only [Multiset.count_add, Multiset.count_replicate_self, Multiset.count_cons_self] at hμ_cnt
  omega

end

/-! ### Part 6: Main Reduction Theorem (`H1 → H2 → main`) -/

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2510_17135.main := by
  intro hH1 hH2 n hn μ hsum hpos hcond u v huv p q hp hq _τ x hx
  let instF : Fintype (Matching n) := Fintype.ofFinite (Matching n)
  by_cases hc_ge : n ≤ μ.count 1
  · have hrep : μ = Multiset.replicate n 1 := eq_replicate_one_of_count_one hsum hpos hc_ge
    subst hrep
    exact @rayleigh_replicate_one n instF u v p q hp hq x
  · have hc_lt : μ.count 1 < n := Nat.lt_of_not_ge hc_ge
    by_cases hn2 : n = 2
    · subst hn2
      exfalso
      rcases hcond with h2 | ⟨_, hμ_eq⟩
      · omega
      · have hc2 : μ.count 1 = 2 := by rw [hμ_eq]; decide
        omega
    · by_cases hn3 : n = 3
      · subst hn3
        rcases hcond with h2 | ⟨_, hμ_eq⟩
        · exfalso
          have hc3 := count_one_eq_three_of_two_le hsum hpos h2
          omega
        · subst hμ_eq
          exact @rayleigh_of_edgeOrtho 3 instF (by decide : 2 ≤ 3) ({2, 1} : Multiset ℕ)
            u v huv p q hp hq
            (fun w hw => @rayleigh_three_two_one instF u v huv p q hp hq w hw) x hx
      · have hn4 : 4 ≤ n := by omega
        refine @rayleigh_of_edgeOrtho n instF hn μ u v huv p q hp hq (fun w hw => ?_) x hx
        have hmac := @macdonald_eigenvalue_formula n instF hn μ u v huv p q hp hq
        have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) * ((n : ℝ) - 1) := by
          have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
          nlinarith
        rcases hcond with h2 | ⟨hne4, hμ_eq⟩
        · have hbound := @hH2 n instF hn4 μ hsum hpos h2 hc_lt p w hw
          refine le_of_mul_le_mul_left ?_ h2n_pos
          calc
            2 * (n : ℝ) * ((n : ℝ) - 1) * dotProduct w ((adjacency μ).mulVec w)
                ≤ (((2 * (n : ℝ) - 1) * (μ.count 1 : ℝ) - (n : ℝ)) *
                    (({q : Matching n | Related μ p q}.ncard : ℕ) : ℝ)) *
                    (∑ a : Matching n, w a ^ 2) := hbound
            _ = (2 * (n : ℝ) * ((n : ℝ) - 1) *
                  ((neighborsWithEdge μ p u v : ℝ) - (neighborsWithEdge μ q u v : ℝ))) *
                    (∑ a : Matching n, w a ^ 2) := by rw [← hmac]
            _ = 2 * (n : ℝ) * ((n : ℝ) - 1) *
                  (((neighborsWithEdge μ p u v : ℝ) - (neighborsWithEdge μ q u v : ℝ)) *
                    (∑ a : Matching n, w a ^ 2)) := by ring
        · have hn5 : 5 ≤ n := by omega
          have hc1 : μ.count 1 = 1 := by
            rw [hμ_eq]
            have hne1 : n - 1 ≠ 1 := by omega
            simp [hne1]
          subst hμ_eq
          have hbound := @hH1 n instF hn5 p w hw
          have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
            have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
            linarith
          have hmul := mul_le_mul_of_nonneg_left hbound (le_of_lt hn1_pos)
          rw [hc1] at hmac
          push_cast at hmac
          refine le_of_mul_le_mul_left ?_ h2n_pos
          calc
            2 * (n : ℝ) * ((n : ℝ) - 1) *
                dotProduct w ((adjacency {n - 1, 1}).mulVec w)
                = ((n : ℝ) - 1) *
                    (2 * (n : ℝ) * dotProduct w ((adjacency {n - 1, 1}).mulVec w)) := by
                  ring
            _ ≤ ((n : ℝ) - 1) *
                  ((({q : Matching n | Related {n - 1, 1} p q}.ncard : ℕ) : ℝ) *
                    (∑ a : Matching n, w a ^ 2)) := hmul
            _ = (((2 * (n : ℝ) - 1) * 1 - (n : ℝ)) *
                  (({r : Matching n | Related {n - 1, 1} p r}.ncard : ℕ) : ℝ)) *
                  (∑ a : Matching n, w a ^ 2) := by ring
            _ = (2 * (n : ℝ) * ((n : ℝ) - 1) *
                  ((neighborsWithEdge {n - 1, 1} p u v : ℝ) -
                    (neighborsWithEdge {n - 1, 1} q u v : ℝ))) *
                    (∑ a : Matching n, w a ^ 2) := by rw [← hmac]
            _ = 2 * (n : ℝ) * ((n : ℝ) - 1) *
                  (((neighborsWithEdge {n - 1, 1} p u v : ℝ) -
                    (neighborsWithEdge {n - 1, 1} q u v : ℝ)) *
                    (∑ a : Matching n, w a ^ 2)) := by ring

end OMA.R_arxiv_2510_17135_R1
