import OMAStatements.S_mo_359628

/-!
# Proof of MathOverflow #359628

We prove the positive answer using the explicit gun hit probabilities
`(g1, g2, g3) = (1/19, 1/10, 3/22)`.

1. **Symmetry reduction**: For any gun assignment `assignOf gA gB` (`gA ≠ gB`) and shooting order
   `o : Fin 3 ≃ Player`, the induced gun order `assignOf gA gB ∘ o : Fin 3 ≃ Gun` is a cyclic shift
   of either `cycMB = (g1, g2, g3)` or `cycBM = (g1, g3, g2)`.
2. **Unique Markov SPE in every 3-way duel subgame**: For both canonical cycles `cycMB` and
   `cycBM`, we verify that the stationary profile `(g1 → g3, g2 → g3, g3 → g2)` is a strict
   Markov subgame-perfect equilibrium, and prove uniqueness across all `(t, k)`-dependent pure
   Markov profiles via:
   - a min-principle showing `0 ≤ V t k g` for every Bellman solution `V`,
   - strict dominance of shooting the stronger opponent over the weaker opponent,
   - strict dominance of shooting over passing at `k = 2` (enforcer elimination),
   - a max-principle showing `g3` never passes at `k = 0, 1`,
   - linear-arithmetic elimination of the remaining 15 passing cases for `(g1, g2)`.
3. **Subgame-perfect draft & order equilibrium**:
   - Carol uniquely prefers `(g2, g1, g3)` when holding `g1`, uniquely prefers `(g1, g2, g3)` when
     holding `g2`, and has an exact tie between `(g3, g1, g2)` and `(g3, g2, g1)` (both giving
     `405/1102`) when holding `g3`. Breaking that tie by the natural player order
     `Carol → Alice → Bob` is optimal for Carol in all 6 subgames.
   - Bob strictly prefers `g2` after `gA = g1` (`257/812 > 6561/20938`), strictly prefers `g1`
     after `gA = g2` (`9769/30856 > 6561/20938`), and strictly prefers `g2` after `gA = g3`
     (`297/812 > 23463/73283`).
   - Alice strictly prefers `g1` (`4875/15428`) over `g2` (`513/1624`) and `g3` (`6561/20938`).
   - In the resulting equilibrium `(Alice = g1, Bob = g2, Carol = g3, order = Carol → Alice → Bob)`,
     Alice's survival probability `4875/15428` is strictly less than both Bob's `257/812` and
     Carol's `405/1102`.
-/

noncomputable section

namespace OMA.Mo359628

open OMA.S_mo_359628

/-! ### 1. Hit probabilities -/

private def hitVal : Gun → ℝ
  | .g1 => 1 / 19
  | .g2 => 1 / 10
  | .g3 => 3 / 22

/-! ### 2. Gun-level 3-player duel and symmetry reduction -/

private def gunPayoff (cyc : Fin 3 ≃ Gun) (V : Fin 3 → Fin 3 → Gun → ℝ)
    (t k : Fin 3) (a : Action) (g : Gun) : ℝ :=
  match a with
  | .pass => if k = 2 then 0 else V (t + 1) (k + 1) g
  | .shootNext =>
      let me := cyc t
      let prv := cyc (t + 2)
      let pm := hitVal me
      let pp := hitVal prv
      pm * (if g = prv then duel pp pm else if g = me then 1 - duel pp pm else 0) +
        (1 - pm) * V (t + 1) 0 g
  | .shootPrev =>
      let me := cyc t
      let nxt := cyc (t + 1)
      let pm := hitVal me
      let pn := hitVal nxt
      pm * (if g = nxt then duel pn pm else if g = me then 1 - duel pn pm else 0) +
        (1 - pm) * V (t + 1) 0 g

private def IsGunSPE (cyc : Fin 3 ≃ Gun) (π : Fin 3 → Fin 3 → Action)
    (V : Fin 3 → Fin 3 → Gun → ℝ) : Prop :=
  (∀ t k g, V t k g = gunPayoff cyc V t k (π t k) g) ∧
  (∀ t k a, gunPayoff cyc V t k a (cyc t) ≤ V t k (cyc t))

private def cycMB : Fin 3 ≃ Gun where
  toFun
    | 0 => .g1
    | 1 => .g2
    | 2 => .g3
  invFun
    | .g1 => 0
    | .g2 => 1
    | .g3 => 2
  left_inv t := by fin_cases t <;> rfl
  right_inv g := by cases g <;> rfl

private def cycBM : Fin 3 ≃ Gun where
  toFun
    | 0 => .g1
    | 1 => .g3
    | 2 => .g2
  invFun
    | .g1 => 0
    | .g3 => 1
    | .g2 => 2
  left_inv t := by fin_cases t <;> rfl
  right_inv g := by cases g <;> rfl

private def assignEquiv (gA gB : Gun) (hne : gA ≠ gB) : Player ≃ Gun where
  toFun := assignOf gA gB
  invFun g :=
    if g = gA then .alice
    else if g = gB then .bob
    else .carol
  left_inv p := by cases gA <;> cases gB <;> cases p <;> simp_all [assignOf, otherGun]
  right_inv g := by cases gA <;> cases gB <;> cases g <;> simp_all [assignOf, otherGun]

private def isMBCycle (f : Fin 3 ≃ Gun) : Bool :=
  f (f.symm .g1 + 1) == .g2

private def cycleOf (f : Fin 3 ≃ Gun) : Fin 3 ≃ Gun :=
  if isMBCycle f then cycMB else cycBM

private def shiftOf (f : Fin 3 ≃ Gun) : Fin 3 :=
  (cycleOf f).symm (f 0)

private lemma gunOrd_eq_shift (f : Fin 3 ≃ Gun) (t : Fin 3) :
    f t = cycleOf f (t + shiftOf f) := by
  have h01 : f 0 ≠ f 1 := fun h => by have := f.injective h; omega
  have h02 : f 0 ≠ f 2 := fun h => by have := f.injective h; omega
  have h12 : f 1 ≠ f 2 := fun h => by have := f.injective h; omega
  have hsymm : ∀ g, f.symm g = if f 0 = g then 0 else if f 1 = g then 1 else 2 := by
    intro g
    apply f.injective
    rw [f.apply_symm_apply]
    split_ifs with h0 h1
    · exact h0.symm
    · exact h1.symm
    · cases hfg : f 0 <;> cases hf1 : f 1 <;> cases hf2 : f 2 <;> cases g <;> simp_all
  have hs := hsymm .g1
  cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;>
    simp_all [isMBCycle, cycleOf, shiftOf, cycMB, cycBM] <;>
    fin_cases t <;> simp [h0, h1, h2]

private lemma actionPayoff_eq_gunPayoff {gA gB : Gun} (hne : gA ≠ gB) (o : Fin 3 ≃ Player)
    (V : Fin 3 → Fin 3 → Player → ℝ) (t k : Fin 3) (a : Action) (p : Player) :
    actionPayoff hitVal (assignOf gA gB) o V t k a p =
      gunPayoff (cycleOf (o.trans (assignEquiv gA gB hne)))
        (fun u j g => V (u - shiftOf (o.trans (assignEquiv gA gB hne))) j
          ((assignEquiv gA gB hne).symm g))
        (t + shiftOf (o.trans (assignEquiv gA gB hne))) k a ((assignEquiv gA gB hne) p) := by
  set e := assignEquiv gA gB hne
  set f := o.trans e
  set cyc := cycleOf f
  set s := shiftOf f
  have hf : ∀ u, e (o u) = cyc (u + s) := fun u => gunOrd_eq_shift f u
  have hsub : ∀ u : Fin 3, u + s - s = u := fun u => by simp
  have hadd1 : (t + s) + 1 = (t + 1) + s := by abel
  have hadd2 : (t + s) + 2 = (t + 2) + s := by abel
  cases a
  · simp only [actionPayoff, gunPayoff]
    split_ifs
    · rfl
    · simp only [hadd1, hsub, Equiv.symm_apply_apply]
  · simp only [actionPayoff, gunPayoff]
    have hme : assignOf gA gB (o t) = cyc (t + s) := hf t
    have hprv : assignOf gA gB (o (t + 2)) = cyc (t + s + 2) := by
      rw [hadd2]; exact hf (t + 2)
    have hpeq_prv : (p = o (t + 2)) ↔ (e p = cyc (t + s + 2)) := by
      rw [← hprv]; exact e.apply_eq_iff_eq.symm
    have hpeq_me : (p = o t) ↔ (e p = cyc (t + s)) := by
      rw [← hme]; exact e.apply_eq_iff_eq.symm
    simp only [hme, hprv, hpeq_prv, hpeq_me, hadd1, hsub, Equiv.symm_apply_apply]
  · simp only [actionPayoff, gunPayoff]
    have hme : assignOf gA gB (o t) = cyc (t + s) := hf t
    have hnxt : assignOf gA gB (o (t + 1)) = cyc (t + s + 1) := by
      rw [hadd1]; exact hf (t + 1)
    have hpeq_nxt : (p = o (t + 1)) ↔ (e p = cyc (t + s + 1)) := by
      rw [← hnxt]; exact e.apply_eq_iff_eq.symm
    have hpeq_me : (p = o t) ↔ (e p = cyc (t + s)) := by
      rw [← hme]; exact e.apply_eq_iff_eq.symm
    simp only [hme, hnxt, hpeq_nxt, hpeq_me, hadd1, hsub, Equiv.symm_apply_apply]

private lemma isTruelSPE_iff_isGunSPE {gA gB : Gun} (hne : gA ≠ gB) (o : Fin 3 ≃ Player)
    (π : Fin 3 → Fin 3 → Action) (V : Fin 3 → Fin 3 → Player → ℝ) :
    IsTruelSPE hitVal (assignOf gA gB) o π V ↔
      IsGunSPE (cycleOf (o.trans (assignEquiv gA gB hne)))
        (fun u k => π (u - shiftOf (o.trans (assignEquiv gA gB hne))) k)
        (fun u k g => V (u - shiftOf (o.trans (assignEquiv gA gB hne))) k
          ((assignEquiv gA gB hne).symm g)) := by
  set e := assignEquiv gA gB hne
  set f := o.trans e
  set cyc := cycleOf f
  set s := shiftOf f
  have hpay := actionPayoff_eq_gunPayoff hne o V
  have hf : ∀ u, e (o u) = cyc (u + s) := fun u => gunOrd_eq_shift f u
  constructor
  · rintro ⟨hbell, hopt⟩
    refine ⟨fun u k g => ?_, fun u k a => ?_⟩
    · have h := hbell (u - s) k (e.symm g)
      rw [hpay (u - s) k (π (u - s) k) (e.symm g)] at h
      simpa [e, f, cyc, s] using h
    · have h := hopt (u - s) k a
      rw [hpay (u - s) k a (o (u - s))] at h
      have ho : e (o (u - s)) = cyc u := by simpa using hf (u - s)
      have ho' : e.symm (cyc u) = o (u - s) := by rw [← ho, Equiv.symm_apply_apply]
      simpa [e, f, cyc, s, ho, ho'] using h
  · rintro ⟨hbell, hopt⟩
    refine ⟨fun t k p => ?_, fun t k a => ?_⟩
    · have h := hbell (t + s) k (e p)
      rw [hpay t k (π t k) p]
      simpa [e, f, cyc, s] using h
    · have h := hopt (t + s) k a
      rw [hpay t k a (o t)]
      have ho' : e.symm (cyc (t + s)) = o t := by rw [← hf t, Equiv.symm_apply_apply]
      simpa [e, f, cyc, s, hf t, ho'] using h

/-! ### 3. General nonnegativity for any Bellman solution -/

private lemma gunPayoff_hit_nonneg (cyc : Fin 3 ≃ Gun) (t : Fin 3) (a : Action) (g : Gun) :
    match a with
    | .pass => True
    | .shootNext =>
        0 ≤ hitVal (cyc t) *
          (if g = cyc (t + 2) then duel (hitVal (cyc (t + 2))) (hitVal (cyc t))
           else if g = cyc t then 1 - duel (hitVal (cyc (t + 2))) (hitVal (cyc t)) else 0)
    | .shootPrev =>
        0 ≤ hitVal (cyc t) *
          (if g = cyc (t + 1) then duel (hitVal (cyc (t + 1))) (hitVal (cyc t))
           else if g = cyc t then 1 - duel (hitVal (cyc (t + 1))) (hitVal (cyc t)) else 0) := by
  have hlt : ∀ g₁ g₂ : Gun, 0 ≤ duel (hitVal g₁) (hitVal g₂) ∧
      duel (hitVal g₁) (hitVal g₂) ≤ 1 := by
    intro g₁ g₂
    cases g₁ <;> cases g₂ <;> simp [duel, hitVal] <;> norm_num
  have hpos : ∀ g₁ : Gun, 0 ≤ hitVal g₁ := by
    intro g₁; cases g₁ <;> norm_num [hitVal]
  cases a
  · trivial
  · refine mul_nonneg (hpos _) ?_
    split_ifs
    · exact (hlt (cyc (t + 2)) (cyc t)).1
    · linarith [(hlt (cyc (t + 2)) (cyc t)).2]
    · exact le_rfl
  · refine mul_nonneg (hpos _) ?_
    split_ifs
    · exact (hlt (cyc (t + 1)) (cyc t)).1
    · linarith [(hlt (cyc (t + 1)) (cyc t)).2]
    · exact le_rfl

private lemma gunSPE_nonneg {cyc : Fin 3 ≃ Gun} {π : Fin 3 → Fin 3 → Action}
    {V : Fin 3 → Fin 3 → Gun → ℝ} (hbell : ∀ t k g, V t k g = gunPayoff cyc V t k (π t k) g)
    (t k : Fin 3) (g : Gun) : 0 ≤ V t k g := by
  let m : ℝ :=
    min (min (min (V 0 0 g) (V 0 1 g)) (V 0 2 g))
      (min (min (min (V 1 0 g) (V 1 1 g)) (V 1 2 g))
        (min (min (V 2 0 g) (V 2 1 g)) (V 2 2 g)))
  have hm_le : ∀ u j, m ≤ V u j g := by
    intro u j
    fin_cases u <;> fin_cases j <;> simp only [m] <;>
      first | exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
            | exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
            | exact le_trans (min_le_left _ _) (min_le_right _ _)
            | exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
            | exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
            | exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
            | exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
            | exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
            | exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hm_ex : ∃ u j, V u j g = m := by
    simp only [m]
    rcases min_choice (min (min (V 0 0 g) (V 0 1 g)) (V 0 2 g))
        (min (min (min (V 1 0 g) (V 1 1 g)) (V 1 2 g))
          (min (min (V 2 0 g) (V 2 1 g)) (V 2 2 g))) with h | h <;> rw [h]
    · rcases min_choice (min (V 0 0 g) (V 0 1 g)) (V 0 2 g) with h1 | h1 <;> rw [h1]
      · rcases min_choice (V 0 0 g) (V 0 1 g) with h2 | h2 <;> rw [h2]
        · exact ⟨0, 0, rfl⟩
        · exact ⟨0, 1, rfl⟩
      · exact ⟨0, 2, rfl⟩
    · rcases min_choice (min (min (V 1 0 g) (V 1 1 g)) (V 1 2 g))
          (min (min (V 2 0 g) (V 2 1 g)) (V 2 2 g)) with h1 | h1 <;> rw [h1]
      · rcases min_choice (min (V 1 0 g) (V 1 1 g)) (V 1 2 g) with h2 | h2 <;> rw [h2]
        · rcases min_choice (V 1 0 g) (V 1 1 g) with h3 | h3 <;> rw [h3]
          · exact ⟨1, 0, rfl⟩
          · exact ⟨1, 1, rfl⟩
        · exact ⟨1, 2, rfl⟩
      · rcases min_choice (min (V 2 0 g) (V 2 1 g)) (V 2 2 g) with h2 | h2 <;> rw [h2]
        · rcases min_choice (V 2 0 g) (V 2 1 g) with h3 | h3 <;> rw [h3]
          · exact ⟨2, 0, rfl⟩
          · exact ⟨2, 1, rfl⟩
        · exact ⟨2, 2, rfl⟩
  suffices hm0 : 0 ≤ m from le_trans hm0 (hm_le t k)
  by_contra hm_neg
  push Not at hm_neg
  have hhit_pos : ∀ u, 0 < hitVal (cyc u) ∧ hitVal (cyc u) < 1 := fun u => by
    cases h : cyc u <;> simp [hitVal] <;> norm_num
  have hnot_eq : ∀ u j, V u j g = m → π u j = .pass ∧ j ≠ 2 := by
    intro u j huv
    have hb := hbell u j g
    rw [huv] at hb
    cases ha : π u j
    · refine ⟨rfl, fun hj2 => ?_⟩
      rw [ha, hj2] at hb
      simp [gunPayoff] at hb
      linarith
    · exfalso
      rw [ha] at hb
      simp only [gunPayoff] at hb
      have hh := gunPayoff_hit_nonneg cyc u .shootNext g
      have hge := hm_le (u + 1) 0
      have ⟨hp0, hp1⟩ := hhit_pos u
      nlinarith
    · exfalso
      rw [ha] at hb
      simp only [gunPayoff] at hb
      have hh := gunPayoff_hit_nonneg cyc u .shootPrev g
      have hge := hm_le (u + 1) 0
      have ⟨hp0, hp1⟩ := hhit_pos u
      nlinarith
  have hstep : ∀ u j, V u j g = m → j ≠ 2 → V (u + 1) (j + 1) g = m := by
    intro u j huv hj2
    have ⟨hp, _⟩ := hnot_eq u j huv
    have hb := hbell u j g
    rw [huv, hp] at hb
    simp [gunPayoff, hj2] at hb
    exact hb.symm
  obtain ⟨u, j, huv⟩ := hm_ex
  fin_cases j
  · have h1 := hstep u 0 huv (by decide)
    have h2 := hstep (u + 1) 1 h1 (by decide)
    exact (hnot_eq (u + 1 + 1) 2 h2).2 rfl
  · have h2 := hstep u 1 huv (by decide)
    exact (hnot_eq (u + 1) 2 h2).2 rfl
  · exact (hnot_eq u 2 huv).2 rfl

/-! ### 4. Existence and uniqueness of `IsGunSPE` for `cycMB` -/

private def piMB : Fin 3 → Fin 3 → Action
  | 0, _ => .shootPrev
  | 1, _ => .shootNext
  | 2, _ => .shootPrev

private def valMB : Fin 3 → Fin 3 → Gun → ℝ
  | 0, _, .g1 => 23463 / 73283
  | 0, _, .g2 => 2827 / 7714
  | 0, _, .g3 => 6561 / 20938
  | 1, _, .g1 => 1411 / 4408
  | 1, _, .g2 => 81 / 232
  | 1, _, .g3 => 729 / 2204
  | 2, _, .g1 => 4875 / 15428
  | 2, _, .g2 => 257 / 812
  | 2, _, .g3 => 405 / 1102

private lemma isGunSPE_MB : IsGunSPE cycMB piMB valMB := by
  refine ⟨fun t k g => ?_, fun t k a => ?_⟩
  · fin_cases t <;> fin_cases k <;> cases g <;>
      simp [piMB, valMB, gunPayoff, cycMB, hitVal, duel] <;> norm_num
  · fin_cases t <;> fin_cases k <;> cases a <;>
      simp [valMB, gunPayoff, cycMB, hitVal, duel] <;> norm_num

private lemma isGunSPE_MB_unique {π : Fin 3 → Fin 3 → Action} {V : Fin 3 → Fin 3 → Gun → ℝ}
    (h : IsGunSPE cycMB π V) : ∀ t k g, V t k g = valMB t k g := by
  obtain ⟨hbell, hopt⟩ := h
  have hnn : ∀ t k g, 0 ≤ V t k g := fun t k g => gunSPE_nonneg hbell t k g
  -- Step 1: No player ever shoots the weaker opponent
  have h0_nw : ∀ k, π 0 k ≠ .shootNext := fun k h0 => by
    have h1 := hopt 0 k .shootPrev
    rw [hbell 0 k (cycMB 0), h0] at h1
    simp [gunPayoff, cycMB, hitVal, duel] at h1
    linarith
  have h1_nw : ∀ k, π 1 k ≠ .shootPrev := fun k h1 => by
    have h2 := hopt 1 k .shootNext
    rw [hbell 1 k (cycMB 1), h1] at h2
    simp [gunPayoff, cycMB, hitVal, duel] at h2
    linarith
  have h2_nw : ∀ k, π 2 k ≠ .shootNext := fun k h2 => by
    have h3 := hopt 2 k .shootPrev
    rw [hbell 2 k (cycMB 2), h2] at h3
    simp [gunPayoff, cycMB, hitVal, duel] at h3
    linarith
  -- Step 2: At k = 2, passing gives 0 while shooting gives > 0
  have h0_2 : π 0 2 = .shootPrev := by
    cases ha : π 0 2
    · exfalso; have h1 := hopt 0 2 .shootPrev; rw [hbell 0 2 (cycMB 0), ha] at h1
      simp [gunPayoff, cycMB, hitVal, duel] at h1; linarith [hnn 1 0 .g1]
    · exact (h0_nw 2 ha).elim
    · rfl
  have h1_2 : π 1 2 = .shootNext := by
    cases ha : π 1 2
    · exfalso; have h1 := hopt 1 2 .shootNext; rw [hbell 1 2 (cycMB 1), ha] at h1
      simp [gunPayoff, cycMB, hitVal, duel] at h1; linarith [hnn 2 0 .g2]
    · rfl
    · exact (h1_nw 2 ha).elim
  have h2_2 : π 2 2 = .shootPrev := by
    cases ha : π 2 2
    · exfalso; have h1 := hopt 2 2 .shootPrev; rw [hbell 2 2 (cycMB 2), ha] at h1
      simp [gunPayoff, cycMB, hitVal, duel] at h1; linarith [hnn 0 0 .g3]
    · exact (h2_nw 2 ha).elim
    · rfl
  -- Step 3: Max-principle showing g3 (t = 2) never passes at k = 0, 1
  have h2_10 : π 2 1 = .shootPrev ∧ π 2 0 = .shootPrev := by
    let M : ℝ := max (V 2 0 .g3) (max (V 2 1 .g3) (V 2 2 .g3))
    have h20M : V 2 0 .g3 ≤ M := le_max_left _ _
    have h21M : V 2 1 .g3 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have h22M : V 2 2 .g3 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    have hMpos : 0 < M := by
      have hb := hbell 2 2 .g3
      rw [h2_2] at hb
      simp [gunPayoff, cycMB, hitVal, duel] at hb
      linarith [hnn 0 0 .g3, h22M]
    have h12lt : V 1 2 .g3 < M := by
      have hb := hbell 1 2 .g3; rw [h1_2] at hb
      simp [gunPayoff, cycMB, hitVal] at hb; linarith [h20M, hMpos]
    have h11le : V 1 1 .g3 ≤ M := by
      have hb := hbell 1 1 .g3
      cases ha : π 1 1
      · simp [gunPayoff, ha] at hb; linarith [h22M]
      · simp [gunPayoff, cycMB, hitVal, ha] at hb; linarith [h20M, hMpos]
      · exact (h1_nw 1 ha).elim
    have h10le : V 1 0 .g3 ≤ M := by
      have hb := hbell 1 0 .g3
      cases ha : π 1 0
      · simp [gunPayoff, ha] at hb; linarith [h21M]
      · simp [gunPayoff, cycMB, hitVal, ha] at hb; linarith [h20M, hMpos]
      · exact (h1_nw 0 ha).elim
    have h02lt : V 0 2 .g3 < M := by
      have hb := hbell 0 2 .g3; rw [h0_2] at hb
      simp [gunPayoff, cycMB, hitVal] at hb; linarith [h10le, hMpos]
    have h01lt : V 0 1 .g3 < M := by
      have hb := hbell 0 1 .g3
      cases ha : π 0 1
      · simp [gunPayoff, ha] at hb; linarith [h12lt]
      · exact (h0_nw 1 ha).elim
      · simp [gunPayoff, cycMB, hitVal, ha] at hb; linarith [h10le, hMpos]
    have h21_eq_shoot : π 2 1 = .shootPrev → V 2 1 .g3 = V 2 2 .g3 := fun hs => by
      rw [hbell 2 1 .g3, hbell 2 2 .g3, hs, h2_2]; rfl
    have h20_eq_shoot : π 2 0 = .shootPrev → V 2 0 .g3 = V 2 2 .g3 := fun hs => by
      rw [hbell 2 0 .g3, hbell 2 2 .g3, hs, h2_2]; rfl
    have hM22 : M = V 2 2 .g3 := by
      have h21_lt : π 2 1 = .pass → V 2 1 .g3 < M := fun hp => by
        have hb := hbell 2 1 .g3; rw [hp] at hb; simp [gunPayoff] at hb; linarith [h02lt]
      have h20_lt : π 2 0 = .pass → V 2 0 .g3 < M := fun hp => by
        have hb := hbell 2 0 .g3; rw [hp] at hb; simp [gunPayoff] at hb; linarith [h01lt]
      have h21_le22 : V 2 1 .g3 ≤ V 2 2 .g3 ∨ V 2 1 .g3 < M := by
        cases ha : π 2 1
        · exact Or.inr (h21_lt ha)
        · exact (h2_nw 1 ha).elim
        · exact Or.inl (le_of_eq (h21_eq_shoot ha))
      have h20_le22 : V 2 0 .g3 ≤ V 2 2 .g3 ∨ V 2 0 .g3 < M := by
        cases ha : π 2 0
        · exact Or.inr (h20_lt ha)
        · exact (h2_nw 0 ha).elim
        · exact Or.inl (le_of_eq (h20_eq_shoot ha))
      rcases max_choice (V 2 0 .g3) (max (V 2 1 .g3) (V 2 2 .g3)) with hM0 | hM12
      · rcases h20_le22 with hle | hlt
        · exact le_antisymm (by linarith) h22M
        · linarith
      · rcases max_choice (V 2 1 .g3) (V 2 2 .g3) with hM1 | hM2
        · rcases h21_le22 with hle | hlt
          · exact le_antisymm (by linarith) h22M
          · linarith
        · exact hM12.trans hM2
    constructor
    · cases ha : π 2 1
      · exfalso; have ho := hopt 2 1 .shootPrev; rw [hbell 2 1 (cycMB 2), ha] at ho
        have hs : gunPayoff cycMB V 2 1 .shootPrev .g3 = V 2 2 .g3 := by
          rw [hbell 2 2 .g3, h2_2]; rfl
        rw [show cycMB 2 = .g3 from rfl, hs] at ho
        simp [gunPayoff] at ho; linarith [h02lt, hM22]
      · exact (h2_nw 1 ha).elim
      · rfl
    · cases ha : π 2 0
      · exfalso; have ho := hopt 2 0 .shootPrev; rw [hbell 2 0 (cycMB 2), ha] at ho
        have hs : gunPayoff cycMB V 2 0 .shootPrev .g3 = V 2 2 .g3 := by
          rw [hbell 2 2 .g3, h2_2]; rfl
        rw [show cycMB 2 = .g3 from rfl, hs] at ho
        simp [gunPayoff] at ho; linarith [h01lt, hM22]
      · exact (h2_nw 0 ha).elim
      · rfl
  -- Step 4: Eliminate passing for g2 (t = 1) and g1 (t = 0) at k = 0, 1 (16 linear cases)
  have h0_dich : ∀ k, π 0 k = .pass ∨ π 0 k = .shootPrev := fun k => by
    cases ha : π 0 k
    · exact Or.inl rfl
    · exact (h0_nw k ha).elim
    · exact Or.inr rfl
  have h1_dich : ∀ k, π 1 k = .pass ∨ π 1 k = .shootNext := fun k => by
    cases ha : π 1 k
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (h1_nw k ha).elim
  have h1_10 : π 1 0 = .shootNext ∧ π 1 1 = .shootNext := by
    have h2_1 := h2_10.1; have h2_0 := h2_10.2
    have e20 := hbell 2 0 .g2; rw [h2_0] at e20
    have e21 := hbell 2 1 .g2; rw [h2_1] at e21
    have e22 := hbell 2 2 .g2; rw [h2_2] at e22
    have e12 := hbell 1 2 .g2; rw [h1_2] at e12
    have e02 := hbell 0 2 .g2; rw [h0_2] at e02
    have o10 := hopt 1 0 .shootNext; have o11 := hopt 1 1 .shootNext
    simp [gunPayoff, cycMB, hitVal, duel] at e20 e21 e22 e12 e02 o10 o11
    have e10 := hbell 1 0 .g2; have e11 := hbell 1 1 .g2
    have e00 := hbell 0 0 .g2; have e01 := hbell 0 1 .g2
    rcases h1_dich 0 with ha10 | ha10 <;> rcases h1_dich 1 with ha11 | ha11
    · rcases h0_dich 0 with ha00 | ha00 <;> rcases h0_dich 1 with ha01 | ha01 <;>
        (exfalso;
         simp [ha10, ha11, ha00, ha01, gunPayoff, cycMB, hitVal, duel] at e10 e11 e00 e01;
         linarith only [e20, e21, e22, e12, e02, e10, e11, e00, e01, o10, o11])
    · rcases h0_dich 0 with ha00 | ha00 <;> rcases h0_dich 1 with ha01 | ha01 <;>
        (exfalso;
         simp [ha10, ha11, ha00, ha01, gunPayoff, cycMB, hitVal, duel] at e10 e11 e00 e01;
         linarith only [e20, e21, e22, e12, e02, e10, e11, e00, e01, o10, o11])
    · rcases h0_dich 0 with ha00 | ha00 <;> rcases h0_dich 1 with ha01 | ha01 <;>
        (exfalso;
         simp [ha10, ha11, ha00, ha01, gunPayoff, cycMB, hitVal, duel] at e10 e11 e00 e01;
         linarith only [e20, e21, e22, e12, e02, e10, e11, e00, e01, o10, o11])
    · exact ⟨ha10, ha11⟩
  have h0_10 : π 0 0 = .shootPrev ∧ π 0 1 = .shootPrev := by
    have h2_1 := h2_10.1; have h2_0 := h2_10.2
    have h1_0 := h1_10.1; have h1_1 := h1_10.2
    have e20 := hbell 2 0 .g1; rw [h2_0] at e20
    have e21 := hbell 2 1 .g1; rw [h2_1] at e21
    have e22 := hbell 2 2 .g1; rw [h2_2] at e22
    have e10 := hbell 1 0 .g1; rw [h1_0] at e10
    have e11 := hbell 1 1 .g1; rw [h1_1] at e11
    have e12 := hbell 1 2 .g1; rw [h1_2] at e12
    have e02 := hbell 0 2 .g1; rw [h0_2] at e02
    have o00 := hopt 0 0 .shootPrev; have o01 := hopt 0 1 .shootPrev
    simp [gunPayoff, cycMB, hitVal, duel] at e20 e21 e22 e10 e11 e12 e02 o00 o01
    have e00 := hbell 0 0 .g1; have e01 := hbell 0 1 .g1
    rcases h0_dich 0 with ha00 | ha00 <;> rcases h0_dich 1 with ha01 | ha01
    · exfalso
      simp [ha00, ha01, gunPayoff] at e00 e01
      linarith only [e20, e21, e22, e10, e11, e12, e02, e00, e01, o00, o01]
    · exfalso
      simp [ha00, ha01, gunPayoff, cycMB, hitVal, duel] at e00 e01
      linarith only [e20, e21, e22, e10, e11, e12, e02, e00, e01, o00, o01]
    · exfalso
      simp [ha00, ha01, gunPayoff, cycMB, hitVal, duel] at e00 e01
      linarith only [e20, e21, e22, e10, e11, e12, e02, e00, e01, o00, o01]
    · exact ⟨ha00, ha01⟩
  -- Step 5: With π = piMB everywhere, solve the 3×3 system at k = 0 and lift to all k
  have hpi : ∀ t k, π t k = piMB t k := fun t k => by
    fin_cases t <;> fin_cases k
    · exact h0_10.1
    · exact h0_10.2
    · exact h0_2
    · exact h1_10.1
    · exact h1_10.2
    · exact h1_2
    · exact h2_10.2
    · exact h2_10.1
    · exact h2_2
  have hV0 : ∀ t g, V t 0 g = valMB t 0 g := by
    intro t g
    have h00 := hbell 0 0 g; rw [hpi 0 0] at h00
    have h10 := hbell 1 0 g; rw [hpi 1 0] at h10
    have h20 := hbell 2 0 g; rw [hpi 2 0] at h20
    cases g <;> fin_cases t <;>
      simp [piMB, valMB, gunPayoff, cycMB, hitVal, duel] at h00 h10 h20 ⊢ <;>
      linarith only [h00, h10, h20]
  intro t k g
  have htk : V t k g = V t 0 g := by
    rw [hbell t k g, hbell t 0 g, hpi t k, hpi t 0]
    fin_cases t <;> rfl
  rw [htk, hV0 t g]
  fin_cases t <;> cases g <;> rfl

/-! ### 5. Existence and uniqueness of `IsGunSPE` for `cycBM` -/

private def piBM : Fin 3 → Fin 3 → Action
  | 0, _ => .shootNext
  | 1, _ => .shootNext
  | 2, _ => .shootPrev

private def valBM : Fin 3 → Fin 3 → Gun → ℝ
  | 0, _, .g1 => 23220 / 73283
  | 0, _, .g2 => 68 / 203
  | 0, _, .g3 => 3645 / 10469
  | 1, _, .g1 => 9769 / 30856
  | 1, _, .g2 => 513 / 1624
  | 1, _, .g3 => 405 / 1102
  | 2, _, .g1 => 94061 / 293132
  | 2, _, .g2 => 297 / 812
  | 2, _, .g3 => 6561 / 20938

private lemma isGunSPE_BM : IsGunSPE cycBM piBM valBM := by
  refine ⟨fun t k g => ?_, fun t k a => ?_⟩
  · fin_cases t <;> fin_cases k <;> cases g <;>
      simp [piBM, valBM, gunPayoff, cycBM, hitVal, duel] <;> norm_num
  · fin_cases t <;> fin_cases k <;> cases a <;>
      simp [valBM, gunPayoff, cycBM, hitVal, duel] <;> norm_num

private lemma isGunSPE_BM_unique {π : Fin 3 → Fin 3 → Action} {V : Fin 3 → Fin 3 → Gun → ℝ}
    (h : IsGunSPE cycBM π V) : ∀ t k g, V t k g = valBM t k g := by
  obtain ⟨hbell, hopt⟩ := h
  have hnn : ∀ t k g, 0 ≤ V t k g := fun t k g => gunSPE_nonneg hbell t k g
  -- Step 1: No player ever shoots the weaker opponent
  have h0_nw : ∀ k, π 0 k ≠ .shootPrev := fun k h0 => by
    have h1 := hopt 0 k .shootNext
    rw [hbell 0 k (cycBM 0), h0] at h1
    simp [gunPayoff, cycBM, hitVal, duel] at h1
    linarith
  have h1_nw : ∀ k, π 1 k ≠ .shootPrev := fun k h1 => by
    have h2 := hopt 1 k .shootNext
    rw [hbell 1 k (cycBM 1), h1] at h2
    simp [gunPayoff, cycBM, hitVal, duel] at h2
    linarith
  have h2_nw : ∀ k, π 2 k ≠ .shootNext := fun k h2 => by
    have h3 := hopt 2 k .shootPrev
    rw [hbell 2 k (cycBM 2), h2] at h3
    simp [gunPayoff, cycBM, hitVal, duel] at h3
    linarith
  -- Step 2: At k = 2, passing gives 0 while shooting gives > 0
  have h0_2 : π 0 2 = .shootNext := by
    cases ha : π 0 2
    · exfalso; have h1 := hopt 0 2 .shootNext; rw [hbell 0 2 (cycBM 0), ha] at h1
      simp [gunPayoff, cycBM, hitVal, duel] at h1; linarith [hnn 1 0 .g1]
    · rfl
    · exact (h0_nw 2 ha).elim
  have h1_2 : π 1 2 = .shootNext := by
    cases ha : π 1 2
    · exfalso; have h1 := hopt 1 2 .shootNext; rw [hbell 1 2 (cycBM 1), ha] at h1
      simp [gunPayoff, cycBM, hitVal, duel] at h1; linarith [hnn 2 0 .g3]
    · rfl
    · exact (h1_nw 2 ha).elim
  have h2_2 : π 2 2 = .shootPrev := by
    cases ha : π 2 2
    · exfalso; have h1 := hopt 2 2 .shootPrev; rw [hbell 2 2 (cycBM 2), ha] at h1
      simp [gunPayoff, cycBM, hitVal, duel] at h1; linarith [hnn 0 0 .g2]
    · exact (h2_nw 2 ha).elim
    · rfl
  -- Step 3: Max-principle showing g3 (t = 1) never passes at k = 0, 1
  have h1_10 : π 1 1 = .shootNext ∧ π 1 0 = .shootNext := by
    let M : ℝ := max (V 1 0 .g3) (max (V 1 1 .g3) (V 1 2 .g3))
    have h10M : V 1 0 .g3 ≤ M := le_max_left _ _
    have h11M : V 1 1 .g3 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have h12M : V 1 2 .g3 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    have hMpos : 0 < M := by
      have hb := hbell 1 2 .g3
      rw [h1_2] at hb
      simp [gunPayoff, cycBM, hitVal, duel] at hb
      linarith [hnn 2 0 .g3, h12M]
    have h02lt : V 0 2 .g3 < M := by
      have hb := hbell 0 2 .g3; rw [h0_2] at hb
      simp [gunPayoff, cycBM, hitVal] at hb; linarith [h10M, hMpos]
    have h01le : V 0 1 .g3 ≤ M := by
      have hb := hbell 0 1 .g3
      cases ha : π 0 1
      · simp [gunPayoff, ha] at hb; linarith [h12M]
      · simp [gunPayoff, cycBM, hitVal, ha] at hb; linarith [h10M, hMpos]
      · exact (h0_nw 1 ha).elim
    have h00le : V 0 0 .g3 ≤ M := by
      have hb := hbell 0 0 .g3
      cases ha : π 0 0
      · simp [gunPayoff, ha] at hb; linarith [h11M]
      · simp [gunPayoff, cycBM, hitVal, ha] at hb; linarith [h10M, hMpos]
      · exact (h0_nw 0 ha).elim
    have h22lt : V 2 2 .g3 < M := by
      have hb := hbell 2 2 .g3; rw [h2_2] at hb
      simp [gunPayoff, cycBM, hitVal] at hb; linarith [h00le, hMpos]
    have h21lt : V 2 1 .g3 < M := by
      have hb := hbell 2 1 .g3
      cases ha : π 2 1
      · simp [gunPayoff, ha] at hb; linarith [h02lt]
      · exact (h2_nw 1 ha).elim
      · simp [gunPayoff, cycBM, hitVal, ha] at hb; linarith [h00le, hMpos]
    have h11_eq_shoot : π 1 1 = .shootNext → V 1 1 .g3 = V 1 2 .g3 := fun hs => by
      rw [hbell 1 1 .g3, hbell 1 2 .g3, hs, h1_2]; rfl
    have h10_eq_shoot : π 1 0 = .shootNext → V 1 0 .g3 = V 1 2 .g3 := fun hs => by
      rw [hbell 1 0 .g3, hbell 1 2 .g3, hs, h1_2]; rfl
    have hM12 : M = V 1 2 .g3 := by
      have h11_lt : π 1 1 = .pass → V 1 1 .g3 < M := fun hp => by
        have hb := hbell 1 1 .g3; rw [hp] at hb; simp [gunPayoff] at hb; linarith [h22lt]
      have h10_lt : π 1 0 = .pass → V 1 0 .g3 < M := fun hp => by
        have hb := hbell 1 0 .g3; rw [hp] at hb; simp [gunPayoff] at hb; linarith [h21lt]
      have h11_le12 : V 1 1 .g3 ≤ V 1 2 .g3 ∨ V 1 1 .g3 < M := by
        cases ha : π 1 1
        · exact Or.inr (h11_lt ha)
        · exact Or.inl (le_of_eq (h11_eq_shoot ha))
        · exact (h1_nw 1 ha).elim
      have h10_le12 : V 1 0 .g3 ≤ V 1 2 .g3 ∨ V 1 0 .g3 < M := by
        cases ha : π 1 0
        · exact Or.inr (h10_lt ha)
        · exact Or.inl (le_of_eq (h10_eq_shoot ha))
        · exact (h1_nw 0 ha).elim
      rcases max_choice (V 1 0 .g3) (max (V 1 1 .g3) (V 1 2 .g3)) with hM0 | hM12'
      · rcases h10_le12 with hle | hlt
        · exact le_antisymm (by linarith) h12M
        · linarith
      · rcases max_choice (V 1 1 .g3) (V 1 2 .g3) with hM1 | hM2
        · rcases h11_le12 with hle | hlt
          · exact le_antisymm (by linarith) h12M
          · linarith
        · exact hM12'.trans hM2
    constructor
    · cases ha : π 1 1
      · exfalso; have ho := hopt 1 1 .shootNext; rw [hbell 1 1 (cycBM 1), ha] at ho
        have hs : gunPayoff cycBM V 1 1 .shootNext .g3 = V 1 2 .g3 := by
          rw [hbell 1 2 .g3, h1_2]; rfl
        rw [show cycBM 1 = .g3 from rfl, hs] at ho
        simp [gunPayoff] at ho; linarith [h22lt, hM12]
      · rfl
      · exact (h1_nw 1 ha).elim
    · cases ha : π 1 0
      · exfalso; have ho := hopt 1 0 .shootNext; rw [hbell 1 0 (cycBM 1), ha] at ho
        have hs : gunPayoff cycBM V 1 0 .shootNext .g3 = V 1 2 .g3 := by
          rw [hbell 1 2 .g3, h1_2]; rfl
        rw [show cycBM 1 = .g3 from rfl, hs] at ho
        simp [gunPayoff] at ho; linarith [h21lt, hM12]
      · rfl
      · exact (h1_nw 0 ha).elim
  -- Step 4: Eliminate passing for g2 (t = 2) and g1 (t = 0) at k = 0, 1 (16 linear cases)
  have h0_dich : ∀ k, π 0 k = .pass ∨ π 0 k = .shootNext := fun k => by
    cases ha : π 0 k
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (h0_nw k ha).elim
  have h2_dich : ∀ k, π 2 k = .pass ∨ π 2 k = .shootPrev := fun k => by
    cases ha : π 2 k
    · exact Or.inl rfl
    · exact (h2_nw k ha).elim
    · exact Or.inr rfl
  have h2_10 : π 2 0 = .shootPrev ∧ π 2 1 = .shootPrev := by
    have h1_1 := h1_10.1; have h1_0 := h1_10.2
    have e10 := hbell 1 0 .g2; rw [h1_0] at e10
    have e11 := hbell 1 1 .g2; rw [h1_1] at e11
    have e12 := hbell 1 2 .g2; rw [h1_2] at e12
    have e22 := hbell 2 2 .g2; rw [h2_2] at e22
    have e02 := hbell 0 2 .g2; rw [h0_2] at e02
    have o20 := hopt 2 0 .shootPrev; have o21 := hopt 2 1 .shootPrev
    simp [gunPayoff, cycBM, hitVal, duel] at e10 e11 e12 e22 e02 o20 o21
    have e20 := hbell 2 0 .g2; have e21 := hbell 2 1 .g2
    have e00 := hbell 0 0 .g2; have e01 := hbell 0 1 .g2
    rcases h2_dich 0 with ha20 | ha20 <;> rcases h2_dich 1 with ha21 | ha21
    · rcases h0_dich 0 with ha00 | ha00 <;> rcases h0_dich 1 with ha01 | ha01 <;>
        (exfalso;
         simp [ha20, ha21, ha00, ha01, gunPayoff, cycBM, hitVal, duel] at e20 e21 e00 e01;
         linarith only [e10, e11, e12, e22, e02, e20, e21, e00, e01, o20, o21])
    · rcases h0_dich 0 with ha00 | ha00 <;> rcases h0_dich 1 with ha01 | ha01 <;>
        (exfalso;
         simp [ha20, ha21, ha00, ha01, gunPayoff, cycBM, hitVal, duel] at e20 e21 e00 e01;
         linarith only [e10, e11, e12, e22, e02, e20, e21, e00, e01, o20, o21])
    · rcases h0_dich 0 with ha00 | ha00 <;> rcases h0_dich 1 with ha01 | ha01 <;>
        (exfalso;
         simp [ha20, ha21, ha00, ha01, gunPayoff, cycBM, hitVal, duel] at e20 e21 e00 e01;
         linarith only [e10, e11, e12, e22, e02, e20, e21, e00, e01, o20, o21])
    · exact ⟨ha20, ha21⟩
  have h0_10 : π 0 0 = .shootNext ∧ π 0 1 = .shootNext := by
    have h1_1 := h1_10.1; have h1_0 := h1_10.2
    have h2_0 := h2_10.1; have h2_1 := h2_10.2
    have e10 := hbell 1 0 .g1; rw [h1_0] at e10
    have e11 := hbell 1 1 .g1; rw [h1_1] at e11
    have e12 := hbell 1 2 .g1; rw [h1_2] at e12
    have e20 := hbell 2 0 .g1; rw [h2_0] at e20
    have e21 := hbell 2 1 .g1; rw [h2_1] at e21
    have e22 := hbell 2 2 .g1; rw [h2_2] at e22
    have e02 := hbell 0 2 .g1; rw [h0_2] at e02
    have o00 := hopt 0 0 .shootNext; have o01 := hopt 0 1 .shootNext
    simp [gunPayoff, cycBM, hitVal, duel] at e10 e11 e12 e20 e21 e22 e02 o00 o01
    have e00 := hbell 0 0 .g1; have e01 := hbell 0 1 .g1
    rcases h0_dich 0 with ha00 | ha00 <;> rcases h0_dich 1 with ha01 | ha01
    · exfalso
      simp [ha00, ha01, gunPayoff] at e00 e01
      linarith only [e10, e11, e12, e20, e21, e22, e02, e00, e01, o00, o01]
    · exfalso
      simp [ha00, ha01, gunPayoff, cycBM, hitVal, duel] at e00 e01
      linarith only [e10, e11, e12, e20, e21, e22, e02, e00, e01, o00, o01]
    · exfalso
      simp [ha00, ha01, gunPayoff, cycBM, hitVal, duel] at e00 e01
      linarith only [e10, e11, e12, e20, e21, e22, e02, e00, e01, o00, o01]
    · exact ⟨ha00, ha01⟩
  -- Step 5: With π = piBM everywhere, solve the 3×3 system at k = 0 and lift to all k
  have hpi : ∀ t k, π t k = piBM t k := fun t k => by
    fin_cases t <;> fin_cases k
    · exact h0_10.1
    · exact h0_10.2
    · exact h0_2
    · exact h1_10.2
    · exact h1_10.1
    · exact h1_2
    · exact h2_10.1
    · exact h2_10.2
    · exact h2_2
  have hV0 : ∀ t g, V t 0 g = valBM t 0 g := by
    intro t g
    have h00 := hbell 0 0 g; rw [hpi 0 0] at h00
    have h10 := hbell 1 0 g; rw [hpi 1 0] at h10
    have h20 := hbell 2 0 g; rw [hpi 2 0] at h20
    cases g <;> fin_cases t <;>
      simp [piBM, valBM, gunPayoff, cycBM, hitVal, duel] at h00 h10 h20 ⊢ <;>
      linarith only [h00, h10, h20]
  intro t k g
  have htk : V t k g = V t 0 g := by
    rw [hbell t k g, hbell t 0 g, hpi t k, hpi t 0]
    fin_cases t <;> rfl
  rw [htk, hV0 t g]
  fin_cases t <;> cases g <;> rfl

/-! ### 6. Lifted truel equilibrium, draft strategies, and main proof -/

private def truelPiOf (gA gB : Gun) (hne : gA ≠ gB) (o : Fin 3 ≃ Player) :
    Fin 3 → Fin 3 → Action :=
  let f := o.trans (assignEquiv gA gB hne)
  let s := shiftOf f
  fun t k => if isMBCycle f then piMB (t + s) k else piBM (t + s) k

private def truelVOf (gA gB : Gun) (hne : gA ≠ gB) (o : Fin 3 ≃ Player) :
    Fin 3 → Fin 3 → Player → ℝ :=
  let e := assignEquiv gA gB hne
  let f := o.trans e
  let s := shiftOf f
  fun t k p => if isMBCycle f then valMB (t + s) k (e p) else valBM (t + s) k (e p)

private lemma truel_spe_and_unique (gA gB : Gun) (hne : gA ≠ gB) (o : Fin 3 ≃ Player) :
    IsTruelSPE hitVal (assignOf gA gB) o (truelPiOf gA gB hne o) (truelVOf gA gB hne o) ∧
    ∀ π' V', IsTruelSPE hitVal (assignOf gA gB) o π' V' →
      ∀ t k p, V' t k p = truelVOf gA gB hne o t k p := by
  set e := assignEquiv gA gB hne
  set f := o.trans e
  set s := shiftOf f
  constructor
  · rw [isTruelSPE_iff_isGunSPE hne o]
    change IsGunSPE (cycleOf f)
      (fun u k => if isMBCycle f then piMB (u - s + s) k else piBM (u - s + s) k)
      (fun u k g => if isMBCycle f then valMB (u - s + s) k (e (e.symm g))
        else valBM (u - s + s) k (e (e.symm g)))
    simp only [sub_add_cancel, Equiv.apply_symm_apply, cycleOf]
    cases isMBCycle f
    · exact isGunSPE_BM
    · exact isGunSPE_MB
  · intro π' V' h' t k p
    rw [isTruelSPE_iff_isGunSPE hne o] at h'
    change IsGunSPE (cycleOf f) (fun u k => π' (u - s) k) (fun u k g => V' (u - s) k (e.symm g))
      at h'
    have huniq : ∀ u j g, V' (u - s) j (e.symm g) =
        if isMBCycle f then valMB u j g else valBM u j g := by
      simp only [cycleOf] at h'
      cases hb : isMBCycle f <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h' ⊢
      · exact isGunSPE_BM_unique h'
      · exact isGunSPE_MB_unique h'
    have h0 := huniq (t + s) k (e p)
    simpa [truelVOf, e, f, s] using h0

/-- Build the player shooting order `p₀ → p₁ → p₂` from a gun-order `g₀ → g₁ → g₂` via `assign`. -/
private def orderFromGun (gA gB : Gun) (hne : gA ≠ gB) (gOrd : Fin 3 ≃ Gun) : Fin 3 ≃ Player :=
  gOrd.trans (assignEquiv gA gB hne).symm

/-- Canonical shooting order `Carol → Alice → Bob`. -/
private def orderCAB : Fin 3 ≃ Player where
  toFun
    | 0 => .carol
    | 1 => .alice
    | 2 => .bob
  invFun
    | .carol => 0
    | .alice => 1
    | .bob => 2
  left_inv t := by fin_cases t <;> rfl
  right_inv p := by cases p <;> rfl

/-- Gun order `(g2, g1, g3)` (unique optimal order when Carol holds `g1`). -/
private def gunOrdMWB : Fin 3 ≃ Gun where
  toFun
    | 0 => .g2
    | 1 => .g1
    | 2 => .g3
  invFun
    | .g2 => 0
    | .g1 => 1
    | .g3 => 2
  left_inv t := by fin_cases t <;> rfl
  right_inv g := by cases g <;> rfl

/-- Carol's optimal order strategy:
* if Carol holds `g1`: `(g2, g1, g3)` (unique optimum, `94061/293132`);
* if Carol holds `g2`: `(g1, g2, g3)` (unique optimum, `2827/7714`);
* if Carol holds `g3`: `Carol → Alice → Bob` (tied optimum, `405/1102`). -/
private def carolOrderStrat (gA gB : Gun) (hne : gA ≠ gB) : Fin 3 ≃ Player :=
  match otherGun gA gB with
  | .g1 => orderFromGun gA gB hne gunOrdMWB
  | .g2 => orderFromGun gA gB hne cycMB
  | .g3 => orderCAB

private def bobChoiceStrat : Gun → Gun
  | .g1 => .g2
  | .g2 => .g1
  | .g3 => .g2

private lemma bobChoice_ne (gA : Gun) : gA ≠ bobChoiceStrat gA := by
  cases gA <;> decide

private lemma truelVOf_zero_eq (gA gB : Gun) (hne : gA ≠ gB) (o : Fin 3 ≃ Player) (p : Player) :
    truelVOf gA gB hne o 0 0 p =
      if isMBCycle (o.trans (assignEquiv gA gB hne))
      then valMB (shiftOf (o.trans (assignEquiv gA gB hne))) 0 (assignOf gA gB p)
      else valBM (shiftOf (o.trans (assignEquiv gA gB hne))) 0 (assignOf gA gB p) := by
  simp only [truelVOf, zero_add]
  rfl

private lemma gunVal_le_carol_opt (gC : Gun) (b : Bool) (s : Fin 3) :
    (if b then valMB s 0 gC else valBM s 0 gC) ≤
      match gC with
      | .g1 => 94061 / 293132
      | .g2 => 2827 / 7714
      | .g3 => 405 / 1102 := by
  cases gC <;> cases b <;> fin_cases s <;> simp [valMB, valBM] <;> norm_num

private lemma carol_opt_val (gA gB : Gun) (hne : gA ≠ gB) :
    truelVOf gA gB hne (carolOrderStrat gA gB hne) 0 0 .carol =
      match otherGun gA gB with
      | .g1 => 94061 / 293132
      | .g2 => 2827 / 7714
      | .g3 => 405 / 1102 := by
  cases gA <;> cases gB
  all_goals try exact (hne rfl).elim
  all_goals
    simp [truelVOf_zero_eq, carolOrderStrat, orderFromGun, orderCAB, gunOrdMWB, cycMB, cycBM,
      assignEquiv, assignOf, otherGun, isMBCycle, cycleOf, shiftOf, valMB, valBM]

private lemma carol_is_optimal (gA gB : Gun) (hne : gA ≠ gB) (o : Fin 3 ≃ Player) :
    truelVOf gA gB hne o 0 0 .carol ≤
      truelVOf gA gB hne (carolOrderStrat gA gB hne) 0 0 .carol := by
  rw [truelVOf_zero_eq, carol_opt_val]
  exact gunVal_le_carol_opt (otherGun gA gB) _ _

private lemma bob_is_optimal (gA gB : Gun) (hne : gA ≠ gB) :
    truelVOf gA gB hne (carolOrderStrat gA gB hne) 0 0 .bob ≤
      truelVOf gA (bobChoiceStrat gA) (bobChoice_ne gA)
        (carolOrderStrat gA (bobChoiceStrat gA) (bobChoice_ne gA)) 0 0 .bob := by
  cases gA <;> cases gB
  all_goals try exact (hne rfl).elim
  all_goals
    simp [truelVOf_zero_eq, bobChoiceStrat, carolOrderStrat, orderFromGun, orderCAB, gunOrdMWB,
      cycMB, cycBM, assignEquiv, assignOf, otherGun, isMBCycle, cycleOf, shiftOf, valMB, valBM]
  all_goals norm_num

private lemma alice_is_optimal (gA : Gun) :
    truelVOf gA (bobChoiceStrat gA) (bobChoice_ne gA)
        (carolOrderStrat gA (bobChoiceStrat gA) (bobChoice_ne gA)) 0 0 .alice ≤
      truelVOf .g1 (bobChoiceStrat .g1) (bobChoice_ne .g1)
        (carolOrderStrat .g1 (bobChoiceStrat .g1) (bobChoice_ne .g1)) 0 0 .alice := by
  cases gA <;>
    simp [truelVOf_zero_eq, bobChoiceStrat, carolOrderStrat, orderFromGun, orderCAB, gunOrdMWB,
      cycMB, cycBM, assignEquiv, assignOf, otherGun, isMBCycle, cycleOf, shiftOf, valMB, valBM] <;>
    norm_num

private lemma alice_lt_bob :
    truelVOf .g1 (bobChoiceStrat .g1) (bobChoice_ne .g1)
        (carolOrderStrat .g1 (bobChoiceStrat .g1) (bobChoice_ne .g1)) 0 0 .alice <
      truelVOf .g1 (bobChoiceStrat .g1) (bobChoice_ne .g1)
        (carolOrderStrat .g1 (bobChoiceStrat .g1) (bobChoice_ne .g1)) 0 0 .bob := by
  simp [truelVOf_zero_eq, bobChoiceStrat, carolOrderStrat, orderCAB, cycMB,
    assignEquiv, assignOf, otherGun, isMBCycle, cycleOf, shiftOf, valMB]
  norm_num

private lemma alice_lt_carol :
    truelVOf .g1 (bobChoiceStrat .g1) (bobChoice_ne .g1)
        (carolOrderStrat .g1 (bobChoiceStrat .g1) (bobChoice_ne .g1)) 0 0 .alice <
      truelVOf .g1 (bobChoiceStrat .g1) (bobChoice_ne .g1)
        (carolOrderStrat .g1 (bobChoiceStrat .g1) (bobChoice_ne .g1)) 0 0 .carol := by
  simp [truelVOf_zero_eq, bobChoiceStrat, carolOrderStrat, orderCAB, cycMB,
    assignEquiv, assignOf, otherGun, isMBCycle, cycleOf, shiftOf, valMB]
  norm_num

end OMA.Mo359628

theorem OMA.solution : type_of% @OMA.S_mo_359628.main := by
  refine ⟨OMA.Mo359628.hitVal, OMA.Mo359628.truelPiOf, OMA.Mo359628.truelVOf,
    OMA.Mo359628.carolOrderStrat, OMA.Mo359628.bobChoiceStrat, OMA.Mo359628.bobChoice_ne,
    .g1, ?_, ?_, ?_, ?_,
    OMA.Mo359628.truel_spe_and_unique,
    OMA.Mo359628.carol_is_optimal,
    OMA.Mo359628.bob_is_optimal,
    OMA.Mo359628.alice_is_optimal,
    OMA.Mo359628.alice_lt_bob,
    OMA.Mo359628.alice_lt_carol⟩
  · simp [OMA.Mo359628.hitVal]
  · simp [OMA.Mo359628.hitVal]; norm_num
  · simp [OMA.Mo359628.hitVal]; norm_num
  · simp [OMA.Mo359628.hitVal]; norm_num
