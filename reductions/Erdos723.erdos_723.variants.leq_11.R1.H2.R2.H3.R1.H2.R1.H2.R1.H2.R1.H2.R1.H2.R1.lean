import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Normalize the matching at the opposite column double point. -/
-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @denstu473

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

private abbrev F := Fin 4
private abbrev L := F ⊕ F
private abbrev Q := {e : F × F // e.1 < e.2}
private abbrev P := ((F × F) ⊕ (Unit ⊕ (Q ⊕ ((F × Fin 6) ⊕ (F × F))))) ⊕ Fin 48
private abbrev Line := L ⊕ Fin 72
private abbrev Inc := Line → P → Bool

private def g (a b : F) : P := .inl (.inl (a, b))
private def quad : P := .inl (.inr (.inl ()))
private def q (e : Q) : P := .inl (.inr (.inr (.inl e)))
private def q01 : P := q ⟨(0, 1), by decide⟩
private def q23 : P := q ⟨(2, 3), by decide⟩
private def rv (b : F) (i : Fin 6) : P := .inl (.inr (.inr (.inr (.inl (b, i)))))
private def cv (b : F) (i : F) : P := .inl (.inr (.inr (.inr (.inr (b, i)))))
private def r (a : F) : Line := .inl (.inl a)
private def c (a : F) : Line := .inl (.inr a)
private def m (i : Fin 72) : Line := .inr i
private def first (a : F) : Fin 72 := ⟨a.val, by omega⟩

private def U : Finset P := univ.filter fun p => ∃ a b : F, p = g a b
private def A (M : Inc) (p : P) := (univ.filter fun l : L => M (.inl l) p = true).card
private def B (M : Inc) (p : P) := (univ.filter fun l : Fin 72 => M (m l) p = true).card

private def Counterexample (M : Inc) (extra : Inc → Prop) : Prop :=
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ b : Fin 72, (U.filter fun p => M (m b) p = true).card = 2) ∧
    (∀ p ∈ U, A M p = 2 ∧ B M p = 9) ∧
    (∀ p ∉ U, 2 * A M p + B M p = 8) ∧
    (∀ l k, l ≠ k → ∃! p, M l p = true ∧ M k p = true) ∧
    (∀ p t, p ≠ t → ∀ l k, M l p = true → M l t = true → M k p = true → M k t = true → l = k) ∧
    (∀ a b j, M (r a) (g b j) = decide (a = b)) ∧
    (∀ a b j, M (c a) (g j b) = decide (a = b)) ∧
    (∀ a, M (r a) quad = true ∧ M (c a) quad = false) ∧
    (∀ a (e : Q), M (r a) (q e) = false ∧
      M (c a) (q e) = decide (a = e.1.1 ∨ a = e.1.2)) ∧
    (∀ a b i, M (r a) (rv b i) = decide (a = b) ∧ M (c a) (rv b i) = false) ∧
    (∀ a b i, M (r a) (cv b i) = false ∧ M (c a) (cv b i) = decide (a = b)) ∧
    (∀ a i, M (.inl a) (.inr i) = false) ∧ extra M

private def Claim (extra : Inc → Prop) : Prop :=
  ¬ ∃ M : Inc, Counterexample M extra

private def Anchor (seed : F → F) (M : Inc) : Prop :=
  ∀ a, M (m (first a)) q23 = true ∧
    M (m (first a)) (g a 0) = true ∧ M (m (first a)) (g (seed a) 1) = true

private def Opposite (perm : F → F) (M : Inc) : Prop :=
  ∀ a, ∃ b : Fin 72, M (m b) q01 = true ∧
    M (m b) (g a 2) = true ∧ M (m b) (g (perm a) 3) = true

private def Refined (seed perm : F → F) : Prop :=
  Claim fun M => Anchor seed M ∧ Opposite perm M

private theorem match_opposite {M : Inc}
    (sec : ∀ b : Fin 72, (U.filter fun p => M (m b) p = true).card = 2)
    (outside : ∀ p ∉ U, 2 * A M p + B M p = 8)
    (pairs : ∀ l k, l ≠ k → ∃! p, M l p = true ∧ M k p = true)
    (rows : ∀ a b j, M (r a) (g b j) = decide (a = b))
    (cols : ∀ a b j, M (c a) (g j b) = decide (a = b))
    (atQ : ∀ a (e : Q), M (r a) (q e) = false ∧
      M (c a) (q e) = decide (a = e.1.1 ∨ a = e.1.2)) :
    ∃ π : Equiv.Perm F, (∀ a, π a ≠ a) ∧ Opposite π M := by
  classical
  have unique {l k : Line} (ne : l ≠ k) {p t : P}
      (hlp : M l p = true) (hkp : M k p = true)
      (hlt : M l t = true) (hkt : M k t = true) : p = t :=
    (pairs l k ne).unique ⟨hlp, hkp⟩ ⟨hlt, hkt⟩
  have ng (a b : F) : g a b ≠ q01 := by simp [g, q01, q]
  have hU : q01 ∉ U := by simp [U, ng, Ne.symm]
  have support : (univ.filter fun l : L => M (.inl l) q01 = true) =
      {Sum.inr 0, Sum.inr 1} := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    cases l with
    | inl a =>
      have h : M (r a) q01 = false := (atQ a ⟨(0, 1), by decide⟩).1
      change M (r a) q01 = true ↔ _
      simp [h]
    | inr a =>
      have h : M (c a) q01 = decide (a = 0 ∨ a = 1) := (atQ a ⟨(0, 1), by decide⟩).2
      change M (c a) q01 = true ↔ _
      simp [h]
  have hA : A M q01 = 2 := by rw [A, support, card_pair (by decide)]
  let S := univ.filter fun b : Fin 72 => M (m b) q01 = true
  have hS : S.card = 4 := by
    have h := outside q01 hU
    change 2 * A M q01 + S.card = 8 at h
    omega
  have at01 (b : ↥S) : M (m b.1) q01 = true := (mem_filter.mp b.2).2
  have endpointCol (b : ↥S) {a j : F} (on : M (m b.1) (g a j) = true) : j = 2 ∨ j = 3 := by
    have no01 (k : F) (hk : k = 0 ∨ k = 1) (eq : j = k) : False := by
      subst j
      exact ng a k (unique (by simp [c, m]) (by simp [cols]) on
        ((atQ k ⟨(0, 1), by decide⟩).2.trans (by simp [hk])) (at01 b))
    have key : ∀ j : F, (j = 0 ∨ j = 1) ∨ (j = 2 ∨ j = 3) := by decide
    rcases key j with bad | good
    · exact (no01 j bad rfl).elim
    · exact good
  have endpoints (b : ↥S) : ∃ a d : F, a ≠ d ∧
      M (m b.1) (g a 2) = true ∧ M (m b.1) (g d 3) = true := by
    obtain ⟨x, y, ne, hxy⟩ := card_eq_two.mp (sec b.1)
    have hx : x ∈ U.filter (fun p => M (m b.1) p = true) := by rw [hxy]; simp
    have hy : y ∈ U.filter (fun p => M (m b.1) p = true) := by rw [hxy]; simp
    obtain ⟨hxU, hax⟩ := mem_filter.mp hx
    obtain ⟨hyU, hdy⟩ := mem_filter.mp hy
    obtain ⟨a, j, rfl⟩ := (mem_filter.mp hxU).2
    obtain ⟨d, k, rfl⟩ := (mem_filter.mp hyU).2
    have hneRow : a ≠ d := by
      rintro rfl
      exact ne (unique (l := r a) (by simp [r, m]) (by simp [rows]) hax (by simp [rows]) hdy)
    have hneCol : j ≠ k := by
      rintro rfl
      exact ne (unique (l := c j) (by simp [c, m]) (by simp [cols]) hax (by simp [cols]) hdy)
    rcases endpointCol b hax with rfl | rfl <;> rcases endpointCol b hdy with rfl | rfl
    · exact (hneCol rfl).elim
    · exact ⟨a, d, hneRow, hax, hdy⟩
    · exact ⟨d, a, hneRow.symm, hdy, hax⟩
    · exact (hneCol rfl).elim
  choose left right ends using endpoints
  have inject (f : ↥S → F) (j : F) (on : ∀ b, M (m b.1) (g (f b) j) = true) :
      Function.Injective f := by
    intro b d eq
    apply Subtype.ext
    by_contra ne
    exact ng (f b) j (unique (fun h => ne (Sum.inr.inj h))
      (on b) (by rw [eq]; exact on d) (at01 b) (at01 d))
  have cardS : Fintype.card ↥S = Fintype.card F := by rw [Fintype.card_coe, hS, Fintype.card_fin]
  let eL := Equiv.ofBijective left ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inject left 2 (fun b => (ends b).2.1), cardS⟩)
  let eR := Equiv.ofBijective right ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inject right 3 (fun b => (ends b).2.2), cardS⟩)
  refine ⟨eL.symm.trans eR, ?_, ?_⟩
  · intro a h
    exact (ends (eL.symm a)).1 ((eL.apply_symm_apply a).trans h.symm)
  · intro a
    let b := eL.symm a
    exact ⟨b.1, at01 b, (eL.apply_symm_apply a) ▸ (ends b).2.1, (ends b).2.2⟩

private def colEquiv (flip : Bool) : Equiv.Perm F :=
  if flip then Equiv.swap 2 3 else Equiv.refl F

private def qEquiv (flip : Bool) : Equiv.Perm Q :=
  if flip then
    (Equiv.swap ⟨(0, 2), by decide⟩ ⟨(0, 3), by decide⟩).trans
      (Equiv.swap ⟨(1, 2), by decide⟩ ⟨(1, 3), by decide⟩)
  else Equiv.refl Q

private theorem col_at_q : ∀ (flip : Bool) (a : F) (e : Q),
    (colEquiv flip a = (qEquiv flip e).1.1 ∨ colEquiv flip a = (qEquiv flip e).1.2) ↔
      (a = e.1.1 ∨ a = e.1.2) := by decide

private theorem col_values : ∀ flip : Bool,
    colEquiv flip 0 = 0 ∧ colEquiv flip 1 = 1 ∧
      colEquiv flip 2 = (if flip then 3 else 2) ∧
      colEquiv flip 3 = (if flip then 2 else 3) := by decide

private theorem q_values : ∀ flip : Bool,
    qEquiv flip ⟨(0, 1), by decide⟩ = ⟨(0, 1), by decide⟩ ∧
      qEquiv flip ⟨(2, 3), by decide⟩ = ⟨(2, 3), by decide⟩ := by decide

private def lightEquiv (ρ : Equiv.Perm F) : Equiv.Perm (Fin 72) :=
  ((finSumFinEquiv (m := 4) (n := 68)).symm.trans
    (Equiv.sumCongr ρ (Equiv.refl (Fin 68)))).trans finSumFinEquiv

private theorem light_first (ρ : Equiv.Perm F) (a : F) :
    lightEquiv ρ (first a) = first (ρ a) := by
  have h (x : F) : finSumFinEquiv (n := 68) (Sum.inl x) = first x := rfl
  rw [← h a, ← h (ρ a)]
  simp [lightEquiv]

private def heavyEquiv (ρ : Equiv.Perm F) (flip : Bool) : Equiv.Perm L :=
  Equiv.sumCongr ρ (colEquiv flip)

private def lineEquiv (ρ : Equiv.Perm F) (flip : Bool) : Equiv.Perm Line :=
  Equiv.sumCongr (heavyEquiv ρ flip) (lightEquiv ρ)

private def pointEquiv (ρ : Equiv.Perm F) (flip : Bool) : Equiv.Perm P :=
  Equiv.sumCongr
    (Equiv.sumCongr (Equiv.prodCongr ρ (colEquiv flip))
      (Equiv.sumCongr (Equiv.refl Unit)
        (Equiv.sumCongr (qEquiv flip)
          (Equiv.sumCongr (Equiv.prodCongr ρ (Equiv.refl (Fin 6)))
            (Equiv.prodCongr (colEquiv flip) (Equiv.refl F))))))
    (Equiv.refl (Fin 48))

private theorem grid_equiv (ρ : Equiv.Perm F) (flip : Bool) (p : P) :
    pointEquiv ρ flip p ∈ U ↔ p ∈ U := by
  simp only [U, mem_filter, mem_univ, true_and]
  cases p with
  | inl p =>
    cases p with
    | inl ab =>
      rcases ab with ⟨a, b⟩
      simp [pointEquiv, g]
    | inr p => simp [pointEquiv, g]
  | inr p => simp [pointEquiv, g]

private theorem filter_card {X : Type} [Fintype X] (e : Equiv.Perm X)
    (test : X → Prop) [DecidablePred test] :
    (univ.filter fun p => test (e p)).card = (univ.filter test).card := by
  have h := filter_map (s := univ) (p := test) (f := e.toEmbedding)
  rw [map_univ_equiv] at h
  rw [h, card_map]
  rfl

private theorem transport {M : Inc} {seed target : F → F} (ρ : Equiv.Perm F) (flip : Bool)
    (commute : ∀ a, ρ (seed a) = seed (ρ a))
    (π : Equiv.Perm F) (hop : Opposite π M)
    (align : ∀ a, if flip then π (ρ (target a)) = ρ a else π (ρ a) = ρ (target a))
    (valid : Counterexample M (Anchor seed)) :
    ∃ M' : Inc, Counterexample M' (fun N => Anchor seed N ∧ Opposite target N) := by
  classical
  obtain ⟨size, sec, inside, outside, intersect, shared, rows, cols, atQuad,
    atQ, atRow, atCol, atZero, anchor⟩ := valid
  let eL := lineEquiv ρ flip
  let eP := pointEquiv ρ flip
  let N : Inc := fun l p => M (eL l) (eP p)
  have grid (p : P) : eP p ∈ U ↔ p ∈ U := grid_equiv ρ flip p
  have heavy (p : P) : A N p = A M (eP p) :=
    filter_card (heavyEquiv ρ flip) (fun l : L => M (.inl l) (eP p) = true)
  have light (p : P) : B N p = B M (eP p) :=
    filter_card (lightEquiv ρ) (fun b : Fin 72 => M (m b) (eP p) = true)
  have onGrid (a b : F) : eP (g a b) = g (ρ a) (colEquiv flip b) := rfl
  have onQ01 : eP q01 = q01 := congrArg q (q_values flip).1
  have onQ23 : eP q23 = q23 := congrArg q (q_values flip).2
  refine ⟨N, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    exact (filter_card eP fun p => M (eL l) p = true).trans (size _)
  · intro b
    have restrict (test : P → Prop) [DecidablePred test] :
        (univ.filter fun p => p ∈ U ∧ test p) = U.filter test := by ext p; simp
    have h := filter_card eP (fun p => p ∈ U ∧ M (eL (m b)) p = true)
    simp only [grid, restrict] at h
    exact h.trans (sec (lightEquiv ρ b))
  · intro p hp
    rw [heavy, light]
    exact inside _ ((grid p).2 hp)
  · intro p hp
    rw [heavy, light]
    exact outside _ (fun h => hp ((grid p).1 h))
  · intro l k ne
    obtain ⟨p, hp, uniq⟩ := intersect (eL l) (eL k) (fun h => ne (eL.injective h))
    refine ⟨eP.symm p, ?_, ?_⟩
    · simpa only [N, Equiv.apply_symm_apply] using hp
    · intro t ht
      exact eP.injective ((uniq _ ht).trans (eP.apply_symm_apply p).symm)
  · intro p t ne l k h₁ h₂ h₃ h₄
    exact eL.injective (shared (eP p) (eP t) (fun h => ne (eP.injective h)) _ _ h₁ h₂ h₃ h₄)
  · intro a b j
    change M (r (ρ a)) (g (ρ b) (colEquiv flip j)) = _
    simpa using rows (ρ a) (ρ b) (colEquiv flip j)
  · intro a b j
    change M (c (colEquiv flip a)) (g (ρ j) (colEquiv flip b)) = _
    simpa using cols (colEquiv flip a) (colEquiv flip b) (ρ j)
  · intro a
    exact ⟨(atQuad (ρ a)).1, (atQuad (colEquiv flip a)).2⟩
  · intro a e
    refine ⟨(atQ (ρ a) (qEquiv flip e)).1, ?_⟩
    change M (c (colEquiv flip a)) (q (qEquiv flip e)) = _
    simpa only [col_at_q] using (atQ (colEquiv flip a) (qEquiv flip e)).2
  · intro a b i
    refine ⟨?_, (atRow (colEquiv flip a) (ρ b) i).2⟩
    change M (r (ρ a)) (rv (ρ b) i) = _
    simpa using (atRow (ρ a) (ρ b) i).1
  · intro a b i
    refine ⟨(atCol (ρ a) (colEquiv flip b) i).1, ?_⟩
    change M (c (colEquiv flip a)) (cv (colEquiv flip b) i) = _
    simpa using (atCol (colEquiv flip a) (colEquiv flip b) i).2
  · intro a i
    exact atZero (heavyEquiv ρ flip a) i
  · intro a
    change M (m (lightEquiv ρ (first a))) (eP q23) = true ∧
      M (m (lightEquiv ρ (first a))) (eP (g a 0)) = true ∧
      M (m (lightEquiv ρ (first a))) (eP (g (seed a) 1)) = true
    rw [light_first, onQ23, onGrid, onGrid, (col_values flip).1, (col_values flip).2.1, commute]
    exact anchor (ρ a)
  · intro a
    cases hflip : flip
    · obtain ⟨b, hbq, hb2, hb3⟩ := hop (ρ a)
      refine ⟨(lightEquiv ρ).symm b, ?_⟩
      change M (m (lightEquiv ρ ((lightEquiv ρ).symm b))) (eP q01) = true ∧
        M (m (lightEquiv ρ ((lightEquiv ρ).symm b))) (eP (g a 2)) = true ∧
        M (m (lightEquiv ρ ((lightEquiv ρ).symm b))) (eP (g (target a) 3)) = true
      rw [Equiv.apply_symm_apply, onQ01, onGrid, onGrid, (col_values flip).2.2.1,
        (col_values flip).2.2.2, hflip]
      have eq : π (ρ a) = ρ (target a) := by simpa [hflip] using align a
      exact ⟨hbq, hb2, eq ▸ hb3⟩
    · obtain ⟨b, hbq, hb2, hb3⟩ := hop (ρ (target a))
      refine ⟨(lightEquiv ρ).symm b, ?_⟩
      change M (m (lightEquiv ρ ((lightEquiv ρ).symm b))) (eP q01) = true ∧
        M (m (lightEquiv ρ ((lightEquiv ρ).symm b))) (eP (g a 2)) = true ∧
        M (m (lightEquiv ρ ((lightEquiv ρ).symm b))) (eP (g (target a) 3)) = true
      rw [Equiv.apply_symm_apply, onQ01, onGrid, onGrid, (col_values flip).2.2.1,
        (col_values flip).2.2.2, hflip]
      have eq : π (ρ (target a)) = ρ a := by simpa [hflip] using align a
      exact ⟨hbq, eq ▸ hb3, hb2⟩

private def Covers (seed : F → F) (reps : F → F → F) : Prop :=
  ∀ π : Equiv.Perm F, (∀ a, π a ≠ a) →
    ∃ (ρ : Equiv.Perm F) (flip : Bool) (i : F),
      (∀ a, ρ (seed a) = seed (ρ a)) ∧
      (∀ a, if flip then π (ρ (reps i a)) = ρ a else π (ρ a) = ρ (reps i a))

private theorem reduce {seed : F → F} {reps : F → F → F} (covered : Covers seed reps)
    (branches : ∀ i, Refined seed (reps i)) : Claim (Anchor seed) := by
  rintro ⟨M, valid⟩
  have constraints := valid
  obtain ⟨_, sec, _, outside, pairs, _, rows, cols, _, atQ, _⟩ := constraints
  obtain ⟨π, hπ, op⟩ := match_opposite sec outside pairs rows cols atQ
  obtain ⟨ρ, flip, i, commute, align⟩ := covered π hπ
  exact branches i (transport ρ flip commute π op align valid)

private def cycle (a : F) : F := a + 1
private def involution (a : F) : F := if a.val % 2 = 0 then a + 1 else a - 1
private def involutionReps : F → F → F
  | 0 => involution
  | 1 => cycle
  | 2 => ![2, 3, 0, 1]
  | 3 => ![2, 3, 1, 0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem involution_covers : Covers involution involutionReps := by
  unfold Covers
  decide

def H1 : Prop := Refined involution (involutionReps 0)
def H2 : Prop := Refined involution (involutionReps 1)
def H3 : Prop := Refined involution (involutionReps 2)
def H4 : Prop := Refined involution (involutionReps 3)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  change Claim (Anchor involution)
  exact reduce involution_covers (fun i =>
    Fin.cases h1 (Fin.cases h2 (Fin.cases h3 (Fin.cases h4 (fun j => j.elim0)))) i)

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
