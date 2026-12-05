import OMAReductions.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1
import Mathlib

/-! Lift E255 across a congruence on a finite E677 magma when the classes
have at most three elements. Left translations restrict to equivalences,
and the remaining three-point permutation identity is checked by the kernel. -/

namespace OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2

open EquationalTheories_677_255
open OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1

/-- The term inverse to a left translation preserves every congruence. -/
lemma cancel_left_related {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (y : G) {x z : G} (hxz : r.r (y ◇ x) (y ◇ z)) : r.r x z := by
  have hinverse := hc _ _ _ _ hxz
    (hc _ _ _ _ (hc _ _ _ _ (r.refl y) hxz) (r.refl y))
  simpa only [inverse_left h y x, inverse_left h y z] using hinverse

/-- A two-cycle of squaring in a quotient satisfying E255 is trivial. -/
lemma square_two_cycle_in_quotient {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    {x y : G} (hq : r.r x (((x ◇ x) ◇ x) ◇ x))
    (hxy : r.r (x ◇ x) y) (hyx : r.r (y ◇ y) x) : r.r x y := by
  have hfix : r.r x ((y ◇ x) ◇ x) :=
    r.trans hq (hc _ _ _ _ (hc _ _ _ _ hxy (r.refl x)) (r.refl x))
  have houter : r.r (y ◇ y) (y ◇ (x ◇ ((y ◇ x) ◇ y))) := by
    rw [← h x y]
    exact hyx
  have hinner : r.r y (x ◇ ((y ◇ x) ◇ y)) := cancel_left_related h r hc y houter
  have hswap : r.r x ((y ◇ x) ◇ y) := cancel_left_related h r hc x (r.trans hxy hinner)
  exact cancel_left_related h r hc (y ◇ x) (r.trans (r.symm hfix) hswap)

end OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2

namespace OMA.E677SmallFibres

private def permValue (code : Fin 6) (x : Fin 3) : Fin 3 :=
  (![![0, 1, 2], ![1, 0, 2], ![2, 1, 0], ![0, 2, 1], ![1, 2, 0], ![2, 0, 1]] :
    Fin 6 → Fin 3 → Fin 3) code x

private def inverseCode (code : Fin 6) : Fin 6 :=
  ![0, 1, 2, 3, 5, 4] code

private theorem permLeftInverse :
    ∀ c : Fin 6, ∀ x : Fin 3, permValue (inverseCode c) (permValue c x) = x := by
  decide +kernel

private theorem permRightInverse :
    ∀ c : Fin 6, ∀ x : Fin 3, permValue c (permValue (inverseCode c) x) = x := by
  decide +kernel

private def decodePerm (c : Fin 6) : Equiv.Perm (Fin 3) where
  toFun := permValue c
  invFun := permValue (inverseCode c)
  left_inv := permLeftInverse c
  right_inv := permRightInverse c

private theorem permValuesInjective :
    ∀ i j : Fin 6, (permValue i 0, permValue i 1) = (permValue j 0, permValue j 1) →
      i = j := by
  decide +kernel

private theorem decodePermInjective : Function.Injective decodePerm := by
  intro i j h
  exact permValuesInjective i j
    (congrArg (fun f : Equiv.Perm (Fin 3) => (f 0, f 1)) h)

private theorem decodePermSurjective : Function.Surjective decodePerm := by
  refine ((Fintype.bijective_iff_injective_and_card decodePerm).mpr
    ⟨decodePermInjective, ?_⟩).2
  simp [Fintype.card_perm] <;> decide

private def forcedValue (p inverse : Fin 3 → Fin 6) (z u : Fin 3) : Fin 3 :=
  let v := inverseCode (p u)
  let t := permValue v z
  permValue (inverse t) (permValue v t)

/- There are six permutations on three labels. With the inverse row at zero
normalized to the identity, only two inverse rows need to be enumerated. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem checkedThree :
    ∀ a b c : Fin 6,
      (permValue a 0 ≠ 0 ∧ permValue b 0 ≠ 0 ∧ permValue c 0 ≠ 0) →
      (a ≠ b ∧ a ≠ c ∧ b ≠ c) →
      ∀ i j : Fin 6,
        let p : Fin 3 → Fin 6 := ![a, b, c]
        let inverse : Fin 3 → Fin 6 := ![0, i, j]
        (∀ z : Fin 3,
          forcedValue p inverse z 0 ≠ forcedValue p inverse z 1 ∧
          forcedValue p inverse z 0 ≠ forcedValue p inverse z 2 ∧
          forcedValue p inverse z 1 ≠ forcedValue p inverse z 2) →
        (∀ s z : Fin 3, permValue (inverse s) z = z) ∧
          (∃ u : Fin 3, ∀ z : Fin 3, forcedValue p inverse z u = z) := by
  decide +kernel

end OMA.E677SmallFibres

namespace OMA.E677SmallFibres

private theorem decode_zero : decodePerm 0 = Equiv.refl (Fin 3) := by
  ext x
  fin_cases x <;> rfl

private theorem normalizedThree (P I : Fin 3 → Equiv.Perm (Fin 3))
    (iZero : I 0 = Equiv.refl (Fin 3))
    (missing : ∀ u, P u 0 ≠ 0)
    (rows : ∀ z, Function.Injective (fun u => I ((P u).symm z) ((P u).symm ((P u).symm z)))) :
    (∀ s z, I s z = z) ∧
      (∃ u, ∀ z, I ((P u).symm z) ((P u).symm ((P u).symm z)) = z) := by
  obtain ⟨p0, hp0⟩ := decodePermSurjective (P 0)
  obtain ⟨p1, hp1⟩ := decodePermSurjective (P 1)
  obtain ⟨p2, hp2⟩ := decodePermSurjective (P 2)
  obtain ⟨i1, hi1⟩ := decodePermSurjective (I 1)
  obtain ⟨i2, hi2⟩ := decodePermSurjective (I 2)
  let p : Fin 3 → Fin 6 := ![p0, p1, p2]
  let i : Fin 3 → Fin 6 := ![0, i1, i2]
  have hp (u : Fin 3) : decodePerm (p u) = P u := by
    fin_cases u
    · exact hp0
    · exact hp1
    · exact hp2
  have hi (s : Fin 3) : decodePerm (i s) = I s := by
    fin_cases s
    · exact decode_zero.trans iZero.symm
    · exact hi1
    · exact hi2
  have q (z u : Fin 3) :
      forcedValue p i z u = I ((P u).symm z) ((P u).symm ((P u).symm z)) := by
    change decodePerm (i ((decodePerm (p u)).symm z))
      ((decodePerm (p u)).symm ((decodePerm (p u)).symm z)) = _
    rw [hp u, hi]
  have nofix (u : Fin 3) : permValue (p u) 0 ≠ 0 := by
    change decodePerm (p u) 0 ≠ 0
    rw [hp u]
    exact missing u
  have injectiveRows (z u v : Fin 3) (h : forcedValue p i z u = forcedValue p i z v) : u = v := by
    rw [q z u, q z v] at h
    exact rows z h
  have pInjective : Function.Injective p := by
    intro u v eq
    apply injectiveRows 0 u v
    simp [forcedValue, eq]
  have different : p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 :=
    ⟨fun h => (by decide : (0 : Fin 3) ≠ 1) (pInjective (show p 0 = p 1 from h)),
     fun h => (by decide : (0 : Fin 3) ≠ 2) (pInjective (show p 0 = p 2 from h)),
     fun h => (by decide : (1 : Fin 3) ≠ 2) (pInjective (show p 1 = p 2 from h))⟩
  have differentRows (z : Fin 3) :
      forcedValue p i z 0 ≠ forcedValue p i z 1 ∧
      forcedValue p i z 0 ≠ forcedValue p i z 2 ∧
      forcedValue p i z 1 ≠ forcedValue p i z 2 :=
    ⟨fun h => (by decide : (0 : Fin 3) ≠ 1) (injectiveRows z 0 1 h),
     fun h => (by decide : (0 : Fin 3) ≠ 2) (injectiveRows z 0 2 h),
     fun h => (by decide : (1 : Fin 3) ≠ 2) (injectiveRows z 1 2 h)⟩
  obtain ⟨identity, u, column⟩ := checkedThree p0 p1 p2
    ⟨nofix 0, nofix 1, nofix 2⟩ different i1 i2 differentRows
  constructor
  · intro s z
    have h : decodePerm (i s) z = z := identity s z
    rwa [hi s] at h
  · refine ⟨u, fun z => ?_⟩
    have h : forcedValue p i z u = z := column z
    rwa [q z u] at h

/-- Cancel the two left translations in the first local identity. -/
private theorem forcedByFirst {A B F : Type} (P : A → Equiv.Perm B)
    (Q : B → A ≃ F) (R : B → F ≃ B)
    (law : ∀ u t, t = P u (R t (Q (P u t) u))) (z : B) (u : A) :
    Q z u = (R ((P u).symm z)).symm ((P u).symm ((P u).symm z)) := by
  let s := (P u).symm z
  have ps : P u s = z := (P u).apply_symm_apply z
  have step := law u s
  rw [ps] at step
  apply (R s).injective
  change R s (Q z u) = R s ((R s).symm ((P u).symm s))
  rw [Equiv.apply_symm_apply]
  have key := congrArg (P u).symm step
  simpa only [Equiv.symm_apply_apply] using key.symm

private theorem foundFixerThree {A B C F : Type} (P : A → Equiv.Perm B)
    (Q : B → A ≃ F) (R : B → F ≃ B) (D : B → B ≃ C) (E : C → B ≃ A)
    (law : ∀ u t, t = P u (R t (Q (P u t) u)))
    (lawTwo : ∀ s t, t = R s (Q t (E (D s t) s)))
    (labelA : A ≃ Fin 3) (labelB : B ≃ Fin 3) (t0 : B) (zero : labelB t0 = 0) :
    ∃ u, P u t0 = t0 := by
  classical
  by_contra absent
  let labelF := (R t0).trans labelB
  let p (z : Fin 3) : Equiv.Perm (Fin 3) :=
    (labelB.symm.trans (P (labelA.symm z))).trans labelB
  let i (z : Fin 3) : Equiv.Perm (Fin 3) :=
    (labelB.symm.trans (R (labelB.symm z)).symm).trans labelF
  let q (z : Fin 3) : Equiv.Perm (Fin 3) :=
    (labelA.symm.trans (Q (labelB.symm z))).trans labelF
  have unlabelZero : labelB.symm 0 = t0 := by
    rw [← zero, Equiv.symm_apply_apply]
  have iZero : i 0 = Equiv.refl (Fin 3) := by
    ext z
    simp [i, labelF, unlabelZero]
  have missing (u : Fin 3) : p u 0 ≠ 0 := by
    intro eq
    apply absent
    refine ⟨labelA.symm u, labelB.injective ?_⟩
    simpa [p, unlabelZero, zero] using eq
  have qFormula (z u : Fin 3) :
      q z u = i ((p u).symm z) ((p u).symm ((p u).symm z)) := by
    simpa [q, i, p] using
      congrArg labelF (forcedByFirst P Q R law (labelB.symm z) (labelA.symm u))
  have rows (z : Fin 3) :
      Function.Injective (fun u => i ((p u).symm z) ((p u).symm ((p u).symm z))) := by
    intro u v eq
    apply (q z).injective
    rwa [qFormula z u, qFormula z v]
  obtain ⟨identity, u, column⟩ := normalizedThree p i iZero missing rows
  have normalized (z : Fin 3) : q z u = z := (qFormula z u).trans (column z)
  have fixedColumn (s t : B) : R s (Q t (labelA.symm u)) = t := by
    have eqQ : labelF (Q t (labelA.symm u)) = labelB t := by
      simpa [q] using normalized (labelB t)
    have eqI : labelF ((R s).symm t) = labelB t := by
      simpa [i] using identity (labelB s) (labelB t)
    have eq := labelF.injective (eqQ.trans eqI.symm)
    simpa only [Equiv.apply_symm_apply] using congrArg (R s) eq
  have constant (c : C) (s : B) : E c s = labelA.symm u := by
    let t := (D s).symm c
    have eq := lawTwo s t
    have dt : D s t = c := (D s).apply_symm_apply c
    rw [dt] at eq
    exact (Q t).injective ((R s).injective (eq.symm.trans (fixedColumn s t).symm))
  let c := D t0 t0
  have eq := (E c).injective
    ((constant c (labelB.symm 0)).trans (constant c (labelB.symm 1)).symm)
  exact (by decide : (0 : Fin 3) ≠ 1) (labelB.symm.injective eq)

private theorem foundFixerSmall {A B C F : Type} [Finite A] [Finite B]
    (P : A → Equiv.Perm B) (Q : B → A ≃ F) (R : B → F ≃ B)
    (D : B → B ≃ C) (E : C → B ≃ A)
    (law : ∀ u t, t = P u (R t (Q (P u t) u)))
    (lawTwo : ∀ s t, t = R s (Q t (E (D s t) s)))
    (equal : Nat.card A = Nat.card B) (small : Nat.card B ≤ 3) (t0 : B) :
    ∃ u, P u t0 = t0 := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  letI : Fintype B := Fintype.ofFinite B
  have same : Fintype.card A = Fintype.card B := by
    simpa only [Nat.card_eq_fintype_card] using equal
  have cardSmall : Fintype.card B ≤ 3 := by
    simpa only [Nat.card_eq_fintype_card] using small
  have nonzero : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨t0⟩
  by_cases three : Fintype.card B = 3
  · let labelA : A ≃ Fin 3 := (Fintype.equivFin A).trans (finCongr (same.trans three))
    let firstLabel : B ≃ Fin 3 := (Fintype.equivFin B).trans (finCongr three)
    let labelB : B ≃ Fin 3 := firstLabel.trans (Equiv.swap (firstLabel t0) 0)
    have zero : labelB t0 = 0 := by simp [labelB]
    exact foundFixerThree P Q R D E law lawTwo labelA labelB t0 zero
  · have injective : Function.Injective P := by
      intro u v eq
      apply (Q t0).injective
      rw [forcedByFirst P Q R law t0 u, forcedByFirst P Q R law t0 v, eq]
    have permCard : Fintype.card A = Fintype.card (Equiv.Perm B) := by
      have cases : Fintype.card B = 1 ∨ Fintype.card B = 2 := by omega
      rcases cases with one | two
      · simp [Fintype.card_perm, same, one, Nat.factorial]
      · simp [Fintype.card_perm, same, two, Nat.factorial]
    obtain ⟨u, eq⟩ := ((Fintype.bijective_iff_injective_and_card P).mpr
      ⟨injective, permCard⟩).2 (Equiv.refl B)
    exact ⟨u, by simp [eq]⟩

end OMA.E677SmallFibres

namespace OMA.E677SmallFibres

open EquationalTheories_677_255
open OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1
open OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2

private abbrev Fibre {G : Type} (r : Setoid G) (x : G) := {y : G // r.r y x}

private def relatedFibres {G : Type} (r : Setoid G) {x y : G} (hr : r.r x y) :
    Fibre r x ≃ Fibre r y where
  toFun z := ⟨z.val, r.trans z.property hr⟩
  invFun z := ⟨z.val, r.trans z.property (r.symm hr)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private noncomputable def transport {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (y a b : G) (hy : r.r (y ◇ a) b) : Fibre r a ≃ Fibre r b :=
  (Equiv.ofBijective _ (fibre_transport h r hc y a)).trans (relatedFibres r hy)

theorem liftAtSmallClass {G : Type} [Magma G] [Finite G] (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (hq : ∀ x : G, r.r x (((x ◇ x) ◇ x) ◇ x))
    (x : G) (small : Nat.card (Fibre r x) ≤ 3) :
    x = ((x ◇ x) ◇ x) ◇ x := by
  let cRef := x ◇ x
  let aRef := cRef ◇ x
  let fRef := x ◇ aRef
  let B := Fibre r x
  let A := Fibre r aRef
  let C := Fibre r cRef
  let F := Fibre r fRef
  have ab : r.r (aRef ◇ x) x := r.symm (hq x)
  have bf : r.r (x ◇ fRef) x := by
    have pair : r.r ((aRef ◇ x) ◇ aRef) fRef :=
      hc _ _ _ _ ab (r.refl aRef)
    have equation : r.r
        (aRef ◇ (x ◇ ((aRef ◇ x) ◇ aRef))) (aRef ◇ (x ◇ fRef)) :=
      hc _ _ _ _ (r.refl aRef) (hc _ _ _ _ (r.refl x) pair)
    rw [← h x aRef] at equation
    exact cancel_left_related h r hc aRef (r.trans (r.symm equation) (r.symm ab))
  let P (u : A) : Equiv.Perm B :=
    transport h r hc u.val x x (r.trans (hc _ _ _ _ u.property (r.refl x)) ab)
  let Q (t : B) : A ≃ F :=
    transport h r hc t.val aRef fRef (hc _ _ _ _ t.property (r.refl aRef))
  let R (s : B) : F ≃ B :=
    transport h r hc s.val fRef x (r.trans (hc _ _ _ _ s.property (r.refl fRef)) bf)
  let D (s : B) : B ≃ C :=
    transport h r hc s.val x cRef (hc _ _ _ _ s.property (r.refl x))
  let E (v : C) : B ≃ A :=
    transport h r hc v.val x aRef (hc _ _ _ _ v.property (r.refl x))
  have law (u : A) (t : B) : t = P u (R t (Q (P u t) u)) := by
    apply Subtype.ext
    exact h t.val u.val
  have lawTwo (s t : B) : t = R s (Q t (E (D s t) s)) := by
    apply Subtype.ext
    exact h t.val s.val
  let c0 : C := ⟨cRef, r.refl cRef⟩
  let t0 : B := ⟨x, r.refl x⟩
  have equal : Nat.card A = Nat.card B := (Nat.card_congr (E c0)).symm
  obtain ⟨u, fixes⟩ := foundFixerSmall P Q R D E law lawTwo equal small t0
  have fixed : u.val ◇ x = x := congrArg Subtype.val fixes
  have formula := diagonal_preimage h fixed
  rw [formula] at fixed
  exact fixed.symm

theorem fibreCardEqual {G : Type} [Magma G] [Finite G] (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d)) (x y : G) :
    Nat.card (Fibre r x) = Nat.card (Fibre r y) := by
  let e₁ := transport h r hc (y ◇ x) y ((y ◇ x) ◇ y) (r.refl _)
  let e₂ := transport h r hc x ((y ◇ x) ◇ y) (x ◇ ((y ◇ x) ◇ y)) (r.refl _)
  have hx : r.r (y ◇ (x ◇ ((y ◇ x) ◇ y))) x := by rw [← h x y]
  let e₃ := transport h r hc y (x ◇ ((y ◇ x) ◇ y)) x hx
  exact (Nat.card_congr (e₁.trans (e₂.trans e₃))).symm

end OMA.E677SmallFibres

namespace OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2

open EquationalTheories_677_255
open OMA.E677SmallFibres

/-- Lift E255 from a proper quotient whose fibres all have size four. -/
def H1 : Prop :=
  ∀ (G : Type) [Magma G] [Finite G], Equation677 G →
    ∀ r : Setoid G,
      (∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d)) →
      r ≠ ⊥ → r ≠ ⊤ →
      (∀ x : G, r.r x (((x ◇ x) ◇ x) ◇ x)) →
      (∀ x : G, Nat.card {y : G // r.r y x} = 4) →
      (∀ x y : G, r.r (x ◇ x) y → r.r (y ◇ y) x → r.r x y) →
      Equation255 G

/-- Lift E255 from a proper quotient whose fibres have size at least five. -/
def H2 : Prop :=
  ∀ (G : Type) [Magma G] [Finite G], Equation677 G →
    ∀ r : Setoid G,
      (∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d)) →
      r ≠ ⊥ → r ≠ ⊤ →
      (∀ x : G, r.r x (((x ◇ x) ◇ x) ◇ x)) →
      (∀ x : G, 5 ≤ Nat.card {y : G // r.r y x}) → Equation255 G

theorem main : H1 → H2 → OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1.H2 := by
  intro four large G _ _ h r hc hbot htop hq x
  by_cases small : Nat.card {y : G // r.r y x} ≤ 3
  · exact liftAtSmallClass h r hc hq x small
  · by_cases equalFour : Nat.card {y : G // r.r y x} = 4
    · have sizes (z : G) : Nat.card {y : G // r.r y z} = 4 :=
        (fibreCardEqual h r hc z x).trans equalFour
      have squares (u v : G) (hu : r.r (u ◇ u) v) (hv : r.r (v ◇ v) u) : r.r u v :=
        square_two_cycle_in_quotient h r hc (hq u) hu hv
      exact four G h r hc hbot htop hq sizes squares x
    · have sizes (z : G) : 5 ≤ Nat.card {y : G // r.r y z} := by
        have equal : Nat.card {y : G // r.r y z} = Nat.card {y : G // r.r y x} :=
          fibreCardEqual h r hc z x
        omega
      exact large G h r hc hbot htop hq sizes x

end OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2
