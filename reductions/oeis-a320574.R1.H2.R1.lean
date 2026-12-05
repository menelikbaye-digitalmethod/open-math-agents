import OMAReductions.R_oeis_a320574_R1

-- Credit: @mathceo

/- A half-turn pairs up the old edges. Swapping two rows from disjoint
   two-element orbits can erase at most three distinct distances. -/
namespace OMA.R_oeis_a320574_R1_H2_R1

open OMA.S_oeis_a320574

private lemma loss_pair_cover {α β : Type*} (D : α → α → β)
    (g : α → α) (x y : α) (c : β)
    (hg : Function.Involutive g)
    (hsym : ∀ a b, D a b = D b a)
    (hinv : ∀ a b, D (g a) (g b) = D a b)
    (hsep : ∀ a, (a = x ∨ a = y) → ¬ (g a = x ∨ g a = y))
    (hcover : ∀ a b, a ≠ b → D a b = c →
      (a = x ∨ a = y) ∨ (b = x ∨ b = y))
    (hreal : ∃ a b, a ≠ b ∧ D a b = c) :
    c = D x (g x) ∨ c = D y (g y) ∨ c = D x (g y) := by
  have hcross : D y (g x) = D x (g y) := by
    simpa only [hg x, hsym (g y) x] using (hinv y (g x)).symm
  have forward (a b : α) (hab : a ≠ b) (h : D a b = c)
      (ha : a = x ∨ a = y) :
      c = D x (g x) ∨ c = D y (g y) ∨ c = D x (g y) := by
    have hne : g a ≠ g b := by
      intro e
      apply hab
      simpa only [hg a, hg b] using congrArg g e
    have hgb := (hcover (g a) (g b) hne ((hinv a b).trans h)).resolve_left (hsep a ha)
    have hb : b = g x ∨ b = g y := by
      rcases hgb with hx | hy
      · exact Or.inl (by simpa only [hg b] using congrArg g hx)
      · exact Or.inr (by simpa only [hg b] using congrArg g hy)
    rcases ha with hx | hy <;> rcases hb with hbx | hby
    · exact Or.inl (by simpa only [hx, hbx] using h.symm)
    · exact Or.inr (Or.inr (by simpa only [hx, hby] using h.symm))
    · have hc : c = D y (g x) := by simpa only [hy, hbx] using h.symm
      exact Or.inr (Or.inr (hc.trans hcross))
    · exact Or.inr (Or.inl (by simpa only [hy, hby] using h.symm))
  obtain ⟨a, b, hab, h⟩ := hreal
  rcases hcover a b hab h with ha | hb
  · exact forward a b hab h ha
  · exact forward b a (Ne.symm hab) ((hsym b a).trans h) hb

-- Squared difference under reversal, from R1 by @perturbedmuffin.
private lemma revDiffSq {n : ℕ} (a b : Fin n) :
    ((a.rev : ℤ) - b.rev)^2 = ((a : ℤ) - b)^2 := by
  have h (j : Fin n) : ((j.rev : ℕ) : ℤ) = (n : ℤ) - 1 - (j : ℤ) := by
    have hsum : (j.rev : ℕ) + (j : ℕ) + 1 = n := by
      rw [Fin.val_rev]
      have := j.isLt
      omega
    omega
  change (((a.rev : ℕ) : ℤ) - ((b.rev : ℕ) : ℤ))^2 = _
  rw [h, h]
  ring

/-- The two small board sizes where four new distances need not be possible. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n < 6 → ∀ σ : Equiv.Perm (Fin n),
    Fin.revPerm * σ * Fin.revPerm = σ →
      ∃ τ : Equiv.Perm (Fin n), numD n σ < numD n τ

/-- A sufficient local condition involving only new distances. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ σ : Equiv.Perm (Fin n),
    Fin.revPerm * σ * Fin.revPerm = σ →
      ∃ x y : Fin n, x ≠ y ∧
        (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin n) =>
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card

theorem main : H1 → H2 → OMA.R_oeis_a320574_R1.H2 := by
  intro small large n hn σ hopt hσ
  have upper (τ : Equiv.Perm (Fin n)) : numD n τ ≤ numD n σ := by
    rw [show numD n σ = maxD n from (Finset.mem_filter.mp hopt).2]
    exact Finset.le_sup (f := numD n) (Finset.mem_univ τ)
  by_cases h : n < 6
  · obtain ⟨τ, hτ⟩ := small n hn h σ hσ
    exact (upper τ).not_gt hτ
  obtain ⟨x, y, _, hsep, gain⟩ := large n (by omega) σ hσ
  let τ := σ * Equiv.swap x y
  let colors := fun π : Equiv.Perm (Fin n) =>
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
      (fun p => ((p.1 : ℤ) - p.2)^2 + ((π p.1 : ℤ) - π p.2)^2)
  let D := fun a b : Fin n => ((a : ℤ) - b)^2 + ((σ a : ℤ) - σ b)^2
  have hcomm (i : Fin n) : σ i.rev = (σ i).rev := by
    have e := DFunLike.congr_fun hσ i.rev
    change (σ i.rev.rev).rev = σ i.rev at e
    rw [Fin.rev_rev] at e
    exact e.symm
  have hsym (a b : Fin n) : D a b = D b a := by dsimp [D]; ring
  have hinv (a b : Fin n) : D a.rev b.rev = D a b := by
    dsimp only [D]
    rw [hcomm, hcomm, revDiffSq, revDiffSq]
  have lost : colors σ \ colors τ ⊆ {D x x.rev, D y y.rev, D x y.rev} := by
    intro c hc
    obtain ⟨hc, hnc⟩ := Finset.mem_sdiff.mp hc
    obtain ⟨⟨i,j⟩, hlt, he⟩ := Finset.mem_image.mp hc
    have hij : i < j := (Finset.mem_filter.mp hlt).2
    have keep (a b : Fin n) (hab : a < b) (eq : D a b = c) :
        (a = x ∨ a = y) ∨ (b = x ∨ b = y) := by
      by_contra! bad
      apply hnc
      refine Finset.mem_image.mpr ⟨(a,b), by simp [hab], ?_⟩
      change ((a : ℤ) - b)^2 +
        ((σ (Equiv.swap x y a) : ℤ) - σ (Equiv.swap x y b))^2 = c
      rw [Equiv.swap_apply_of_ne_of_ne bad.1.1 bad.1.2,
        Equiv.swap_apply_of_ne_of_ne bad.2.1 bad.2.2]
      exact eq
    have cover (a b : Fin n) (hab : a ≠ b) (eq : D a b = c) :
        (a = x ∨ a = y) ∨ (b = x ∨ b = y) := by
      rcases lt_or_gt_of_ne hab with lt | gt
      · exact keep a b lt eq
      · exact (keep b a gt ((hsym b a).trans eq)).symm
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact loss_pair_cover D Fin.rev x y c Fin.rev_rev hsym hinv hsep cover ⟨i,j,hij.ne,he⟩
  have loss : (colors σ \ colors τ).card ≤ 3 := by
    apply (Finset.card_le_card lost).trans
    refine (Finset.card_insert_le _ _).trans ?_
    exact Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))
  change 4 ≤ (colors τ \ colors σ).card at gain
  have a := Finset.card_sdiff_add_card_inter (colors σ) (colors τ)
  have b := Finset.card_sdiff_add_card_inter (colors τ) (colors σ)
  rw [Finset.inter_comm] at b
  have bound : (colors τ).card ≤ (colors σ).card := upper τ
  omega

end OMA.R_oeis_a320574_R1_H2_R1
