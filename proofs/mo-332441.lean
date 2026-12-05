import OMAStatements.S_mo_332441
import Mathlib

open OMA.S_mo_332441

section Helpers

private lemma zmod3_cases (v : ZMod 3) : v = 0 ∨ v = 1 ∨ v = 2 := by
  fin_cases v
  · left; rfl
  · right; left; rfl
  · right; right; rfl

private lemma fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  fin_cases j
  · left; rfl
  · right; left; rfl
  · right; right; rfl

/-- 2-shift on `[3]^3`: fixes coordinate `fixed` at `val`, shifts coordinate `dir` by `+1`. -/
private def s2 (fixed dir : Fin 3) (val : ZMod 3) : Equiv.Perm (Fin 3 → ZMod 3) :=
  shift (Finset.univ.erase fixed) dir (fun _ => val)

private lemma s2_mem_G2 (fixed dir : Fin 3) (val : ZMod 3) (h : dir ≠ fixed) :
    s2 fixed dir val ∈ G 3 3 2 := by
  apply Subgroup.subset_closure
  refine ⟨Finset.univ.erase fixed, dir, Finset.mem_erase.mpr ⟨h, Finset.mem_univ dir⟩,
    fun _ => val, ?_, rfl⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ fixed), Finset.card_fin]

private lemma onLayer_s2 (fixed dir : Fin 3) (val : ZMod 3) (h : dir ≠ fixed)
    (x : Fin 3 → ZMod 3) :
    OnLayer (Finset.univ.erase fixed) dir (fun _ => val) x ↔ x fixed = val := by
  constructor
  · intro hx
    exact hx fixed (Finset.notMem_erase fixed Finset.univ) h.symm
  · intro hx j hj _
    have hjeq : j = fixed := by
      by_contra hne
      exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
    rw [hjeq, hx]

private lemma s2_apply (fixed dir : Fin 3) (val : ZMod 3) (h : dir ≠ fixed)
    (x : Fin 3 → ZMod 3) :
    s2 fixed dir val x = if x fixed = val then Function.update x dir (x dir + 1) else x := by
  change (if OnLayer (Finset.univ.erase fixed) dir (fun _ => val) x then
    Function.update x dir (x dir + 1) else x) = _
  simp only [onLayer_s2 fixed dir val h]

private lemma s2_inv_apply (fixed dir : Fin 3) (val : ZMod 3) (h : dir ≠ fixed)
    (x : Fin 3 → ZMod 3) :
    (s2 fixed dir val)⁻¹ x = if x fixed = val then Function.update x dir (x dir - 1) else x := by
  change (if OnLayer (Finset.univ.erase fixed) dir (fun _ => val) x then
    Function.update x dir (x dir - 1) else x) = _
  simp only [onLayer_s2 fixed dir val h]

/-- Direction 1: `G 3 3 2 ≤ G 3 3 1`. Every 2-shift is a product of three 1-shifts. -/
private lemma G2_le_G1 : G 3 3 2 ≤ G 3 3 1 := by
  rw [G, Subgroup.closure_le]
  rintro σ ⟨S, i, hi, y, hScard, rfl⟩
  have herase_card : (S.erase i).card = 1 := by
    rw [Finset.card_erase_of_mem hi, hScard]
  obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp herase_card
  have hj_mem_erase : j ∈ S.erase i := by rw [hj_eq]; exact Finset.mem_singleton_self j
  have hji : j ≠ i := (Finset.mem_erase.mp hj_mem_erase).1
  have hjS : j ∈ S := (Finset.mem_erase.mp hj_mem_erase).2
  have hS_eq : S = {i, j} := by
    rw [← Finset.insert_erase hi, hj_eq]
  let σ0 : Equiv.Perm (Fin 3 → ZMod 3) := shift {i} i (Function.update y j 0)
  let σ1 : Equiv.Perm (Fin 3 → ZMod 3) := shift {i} i (Function.update y j 1)
  let σ2 : Equiv.Perm (Fin 3 → ZMod 3) := shift {i} i (Function.update y j 2)
  have hmem : ∀ v : ZMod 3, shift {i} i (Function.update y j v) ∈ G 3 3 1 := fun v =>
    Subgroup.subset_closure ⟨{i}, i, Finset.mem_singleton_self i, Function.update y j v,
      Finset.card_singleton i, rfl⟩
  have hlayer : ∀ (v : ZMod 3) (x : Fin 3 → ZMod 3),
      OnLayer {i} i (Function.update y j v) x ↔ OnLayer S i y x ∧ x j = v := by
    intro v x
    constructor
    · intro hx
      refine ⟨fun l hl hli => ?_, ?_⟩
      · have hlj : l ≠ j := fun h => hl (h ▸ hjS)
        have h1 := hx l (by simp [hli]) hli
        rwa [Function.update_of_ne hlj] at h1
      · have h1 := hx j (by simp [hji]) hji
        rwa [Function.update_self] at h1
    · rintro ⟨hx, hxj⟩ l _ hli
      by_cases hlj : l = j
      · subst hlj
        rw [Function.update_self, hxj]
      · rw [Function.update_of_ne hlj]
        apply hx l _ hli
        rw [hS_eq]
        simp [hli, hlj]
  have hprod : σ0 * σ1 * σ2 = shift S i y := by
    ext x k
    change (σ0 (σ1 (σ2 x))) k = (shift S i y x) k
    have hshift : ∀ (v : ZMod 3) (z : Fin 3 → ZMod 3),
        shift {i} i (Function.update y j v) z =
          if OnLayer S i y z ∧ z j = v then Function.update z i (z i + 1) else z := by
      intro v z
      change (if OnLayer {i} i (Function.update y j v) z then
        Function.update z i (z i + 1) else z) = _
      simp only [hlayer v z]
    have hstep_on : ∀ z : Fin 3 → ZMod 3, OnLayer S i y z →
        OnLayer S i y (Function.update z i (z i + 1)) := by
      intro z hz l hl hli
      rw [Function.update_of_ne hli]
      exact hz l hl hli
    have hstep_j : ∀ z : Fin 3 → ZMod 3, Function.update z i (z i + 1) j = z j := fun z =>
      Function.update_of_ne hji _ _
    dsimp only [σ0, σ1, σ2]
    rw [hshift 2 x]
    by_cases hL : OnLayer S i y x
    · have hS_rhs : shift S i y x = Function.update x i (x i + 1) := by
        change (if OnLayer S i y x then Function.update x i (x i + 1) else x) = _
        simp [hL]
      rw [hS_rhs]
      rcases zmod3_cases (x j) with hxj | hxj | hxj
      · have h02 : (0 : ZMod 3) ≠ 2 := by decide
        have h01 : (0 : ZMod 3) ≠ 1 := by decide
        simp only [hxj, hL, h02, h01, and_false, and_true, ↓reduceIte, hshift]
      · have h12 : (1 : ZMod 3) ≠ 2 := by decide
        have h10 : (1 : ZMod 3) ≠ 0 := by decide
        simp only [hxj, hL, h12, h10, and_false, and_true, ↓reduceIte, hshift, hstep_j,
          hstep_on x hL]
      · have h21 : (2 : ZMod 3) ≠ 1 := by decide
        have h20 : (2 : ZMod 3) ≠ 0 := by decide
        simp only [hxj, hL, h21, h20, and_false, and_true, ↓reduceIte, hshift, hstep_j,
          hstep_on x hL]
    · have hS_rhs : shift S i y x = x := by
        change (if OnLayer S i y x then Function.update x i (x i + 1) else x) = _
        simp [hL]
      rw [hS_rhs]
      simp only [hL, false_and, ↓reduceIte, hshift]
  rw [← hprod]
  exact (G 3 3 1).mul_mem ((G 3 3 1).mul_mem (hmem 0) (hmem 1)) (hmem 2)

/-- Coordinate triple representation of points in `Fin 3 → ZMod 3`. -/
private abbrev P3 := ZMod 3 × ZMod 3 × ZMod 3

private def toTriple (x : Fin 3 → ZMod 3) : P3 := (x 0, x 1, x 2)

private lemma toTriple_injective : Function.Injective toTriple := by
  intro x y h
  have h0 : x 0 = y 0 := congrArg Prod.fst h
  have h1 : x 1 = y 1 := congrArg (fun p => p.2.1) h
  have h2 : x 2 = y 2 := congrArg (fun p => p.2.2) h
  funext i
  rcases fin3_cases i with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

private lemma toTriple_mul {σ τ : Equiv.Perm (Fin 3 → ZMod 3)} {f g : P3 → P3}
    (hσ : ∀ x, toTriple (σ x) = f (toTriple x))
    (hτ : ∀ x, toTriple (τ x) = g (toTriple x)) (x : Fin 3 → ZMod 3) :
    toTriple ((σ * τ) x) = (f ∘ g) (toTriple x) := by
  change toTriple (σ (τ x)) = f (g (toTriple x))
  rw [hσ, hτ]

private lemma toTriple_comm {σ τ : Equiv.Perm (Fin 3 → ZMod 3)} {f f' g g' : P3 → P3}
    (hσ : ∀ x, toTriple (σ x) = f (toTriple x))
    (hσ' : ∀ x, toTriple (σ⁻¹ x) = f' (toTriple x))
    (hτ : ∀ x, toTriple (τ x) = g (toTriple x))
    (hτ' : ∀ x, toTriple (τ⁻¹ x) = g' (toTriple x)) (x : Fin 3 → ZMod 3) :
    toTriple ((σ * τ * σ⁻¹ * τ⁻¹) x) = (f ∘ g ∘ f' ∘ g') (toTriple x) := by
  change toTriple (σ (τ (σ⁻¹ (τ⁻¹ x)))) = f (g (f' (g' (toTriple x))))
  rw [hσ, hτ, hσ', hτ']

private lemma toTriple_conj {σ τ : Equiv.Perm (Fin 3 → ZMod 3)} {f f' g : P3 → P3}
    (hσ : ∀ x, toTriple (σ x) = f (toTriple x))
    (hσ' : ∀ x, toTriple (σ⁻¹ x) = f' (toTriple x))
    (hτ : ∀ x, toTriple (τ x) = g (toTriple x)) (x : Fin 3 → ZMod 3) :
    toTriple ((σ * τ * σ⁻¹) x) = (f ∘ g ∘ f') (toTriple x) := by
  change toTriple (σ (τ (σ⁻¹ x))) = f (g (f' (toTriple x)))
  rw [hσ, hτ, hσ']

private lemma toTriple_inv_of_left_inv {σ : Equiv.Perm (Fin 3 → ZMod 3)} {f f' : P3 → P3}
    (hσ : ∀ x, toTriple (σ x) = f (toTriple x))
    (hinv : ∀ p, f' (f p) = p) (x : Fin 3 → ZMod 3) :
    toTriple (σ⁻¹ x) = f' (toTriple x) := by
  have h1 := hσ (σ⁻¹ x)
  have h2 : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
  rw [h2] at h1
  rw [← hinv (toTriple (σ⁻¹ x)), ← h1]

private def fa (p : P3) : P3 := if p.2.2 = 0 then (p.1 + 1, p.2.1, p.2.2) else p
private def fa' (p : P3) : P3 := if p.2.2 = 0 then (p.1 - 1, p.2.1, p.2.2) else p
private def fb (p : P3) : P3 := if p.2.1 = 0 then (p.1, p.2.1, p.2.2 + 1) else p
private def fb' (p : P3) : P3 := if p.2.1 = 0 then (p.1, p.2.1, p.2.2 - 1) else p
private def fc (p : P3) : P3 := if p.2.2 = 0 then (p.1, p.2.1 + 1, p.2.2) else p
private def fc' (p : P3) : P3 := if p.2.2 = 0 then (p.1, p.2.1 - 1, p.2.2) else p
private def fd (p : P3) : P3 := if p.1 = 0 then (p.1, p.2.1 + 1, p.2.2) else p
private def fd' (p : P3) : P3 := if p.1 = 0 then (p.1, p.2.1 - 1, p.2.2) else p
private def fe1 (p : P3) : P3 := if p.1 = 2 then (p.1, p.2.1 + 1, p.2.2) else p
private def fe1' (p : P3) : P3 := if p.1 = 2 then (p.1, p.2.1 - 1, p.2.2) else p
private def fe2 (p : P3) : P3 := if p.2.1 = 2 then (p.1 + 1, p.2.1, p.2.2) else p
private def fe2' (p : P3) : P3 := if p.2.1 = 2 then (p.1 - 1, p.2.1, p.2.2) else p

private def g1 (p : P3) : P3 :=
  if p.2.1 = 0 ∧ p.2.2 = 0 then (p.1 + 1, p.2.1, p.2.2)
  else if p.2.1 = 0 ∧ p.2.2 = 1 then (p.1 - 1, p.2.1, p.2.2)
  else p

private def g1' (p : P3) : P3 :=
  if p.2.1 = 0 ∧ p.2.2 = 0 then (p.1 - 1, p.2.1, p.2.2)
  else if p.2.1 = 0 ∧ p.2.2 = 1 then (p.1 + 1, p.2.1, p.2.2)
  else p

private def g2 (p : P3) : P3 :=
  if p.2.1 = 0 ∧ p.2.2 = 0 then (p.1 + 1, p.2.1, p.2.2)
  else if p.2.1 = 1 ∧ p.2.2 = 0 then (p.1 - 1, p.2.1, p.2.2)
  else p

private def g2' (p : P3) : P3 :=
  if p.2.1 = 0 ∧ p.2.2 = 0 then (p.1 - 1, p.2.1, p.2.2)
  else if p.2.1 = 1 ∧ p.2.2 = 0 then (p.1 + 1, p.2.1, p.2.2)
  else p

private def g4 (p : P3) : P3 :=
  if p = (0, 0, 0) then (1, 0, 0)
  else if p = (1, 0, 0) then (2, 1, 0)
  else if p = (2, 1, 0) then (0, 2, 0)
  else if p = (0, 2, 0) then (0, 1, 0)
  else if p = (0, 1, 0) then (0, 0, 0)
  else p

private def g4' (p : P3) : P3 :=
  if p = (1, 0, 0) then (0, 0, 0)
  else if p = (2, 1, 0) then (1, 0, 0)
  else if p = (0, 2, 0) then (2, 1, 0)
  else if p = (0, 1, 0) then (0, 2, 0)
  else if p = (0, 0, 0) then (0, 1, 0)
  else p

private def gτ' (p : P3) : P3 :=
  if p = (0, 0, 0) then (1, 0, 0)
  else if p = (1, 0, 0) then (0, 2, 0)
  else if p = (0, 2, 0) then (0, 0, 0)
  else p

private def fh : P3 → P3 := fe1 ∘ fe2'
private def fh' : P3 → P3 := fe2 ∘ fe1'

private def fshift0 (p : P3) : P3 :=
  if p.2.1 = 0 ∧ p.2.2 = 0 then (p.1 + 1, p.2.1, p.2.2) else p

private lemma fc1_eq_g1 : ∀ p : P3, (fa ∘ fb ∘ fa' ∘ fb') p = g1 p := by decide
private lemma g1_left_inv : ∀ p : P3, g1' (g1 p) = p := by decide
private lemma fc2_eq_g2 : ∀ p : P3, (g1 ∘ fc ∘ g1' ∘ fc') p = g2 p := by decide
private lemma g2_left_inv : ∀ p : P3, g2' (g2 p) = p := by decide
private lemma fc4_eq_g4 : ∀ p : P3, (g2 ∘ fd ∘ g2' ∘ fd') p = g4 p := by decide
private lemma g4_left_inv : ∀ p : P3, g4' (g4 p) = p := by decide
private lemma gτ_left_inv : ∀ p : P3, gτ' ((g4 ∘ fd ∘ g4' ∘ fd') p) = p := by decide
private lemma fh_left_inv : ∀ p : P3, fh' (fh p) = p := by decide
private lemma conj_gτ'_eq_fshift0 : ∀ p : P3, (fh ∘ gτ' ∘ fh') p = fshift0 p := by decide

/-- Core computation: the single 1-shift `shift {0} 0 0` lies in `G 3 3 2`. -/
private lemma shift_zero_mem_G2 : shift {0} 0 (0 : Fin 3 → ZMod 3) ∈ G 3 3 2 := by
  let a := s2 2 0 0
  let b := s2 1 2 0
  let c := s2 2 1 0
  let d := s2 0 1 0
  let e1 := s2 0 1 2
  let e2 := s2 1 0 2
  have ha_mem : a ∈ G 3 3 2 := s2_mem_G2 2 0 0 (by decide)
  have hb_mem : b ∈ G 3 3 2 := s2_mem_G2 1 2 0 (by decide)
  have hc_mem : c ∈ G 3 3 2 := s2_mem_G2 2 1 0 (by decide)
  have hd_mem : d ∈ G 3 3 2 := s2_mem_G2 0 1 0 (by decide)
  have he1_mem : e1 ∈ G 3 3 2 := s2_mem_G2 0 1 2 (by decide)
  have he2_mem : e2 ∈ G 3 3 2 := s2_mem_G2 1 0 2 (by decide)
  let c1 := a * b * a⁻¹ * b⁻¹
  let c2 := c1 * c * c1⁻¹ * c⁻¹
  let c4 := c2 * d * c2⁻¹ * d⁻¹
  let τ := c4 * d * c4⁻¹ * d⁻¹
  let h := e1 * e2⁻¹
  let w := h * τ⁻¹ * h⁻¹
  have hw_mem : w ∈ G 3 3 2 := by
    have hc1 : c1 ∈ G 3 3 2 :=
      (G 3 3 2).mul_mem ((G 3 3 2).mul_mem ((G 3 3 2).mul_mem ha_mem hb_mem)
        ((G 3 3 2).inv_mem ha_mem)) ((G 3 3 2).inv_mem hb_mem)
    have hc2 : c2 ∈ G 3 3 2 :=
      (G 3 3 2).mul_mem ((G 3 3 2).mul_mem ((G 3 3 2).mul_mem hc1 hc_mem)
        ((G 3 3 2).inv_mem hc1)) ((G 3 3 2).inv_mem hc_mem)
    have hc4 : c4 ∈ G 3 3 2 :=
      (G 3 3 2).mul_mem ((G 3 3 2).mul_mem ((G 3 3 2).mul_mem hc2 hd_mem)
        ((G 3 3 2).inv_mem hc2)) ((G 3 3 2).inv_mem hd_mem)
    have hτ : τ ∈ G 3 3 2 :=
      (G 3 3 2).mul_mem ((G 3 3 2).mul_mem ((G 3 3 2).mul_mem hc4 hd_mem)
        ((G 3 3 2).inv_mem hc4)) ((G 3 3 2).inv_mem hd_mem)
    have hh : h ∈ G 3 3 2 := (G 3 3 2).mul_mem he1_mem ((G 3 3 2).inv_mem he2_mem)
    exact (G 3 3 2).mul_mem ((G 3 3 2).mul_mem hh ((G 3 3 2).inv_mem hτ)) ((G 3 3 2).inv_mem hh)
  have ha : ∀ x, toTriple (a x) = fa (toTriple x) := fun x => by
    dsimp only [a]
    rw [s2_apply 2 0 0 (by decide)]
    by_cases hx : x 2 = 0 <;> simp [toTriple, fa, hx]
  have ha' : ∀ x, toTriple (a⁻¹ x) = fa' (toTriple x) := fun x => by
    dsimp only [a]
    rw [s2_inv_apply 2 0 0 (by decide)]
    by_cases hx : x 2 = 0 <;> simp [toTriple, fa', hx]
  have hb : ∀ x, toTriple (b x) = fb (toTriple x) := fun x => by
    dsimp only [b]
    rw [s2_apply 1 2 0 (by decide)]
    by_cases hx : x 1 = 0 <;> simp [toTriple, fb, hx]
  have hb' : ∀ x, toTriple (b⁻¹ x) = fb' (toTriple x) := fun x => by
    dsimp only [b]
    rw [s2_inv_apply 1 2 0 (by decide)]
    by_cases hx : x 1 = 0 <;> simp [toTriple, fb', hx]
  have hc : ∀ x, toTriple (c x) = fc (toTriple x) := fun x => by
    dsimp only [c]
    rw [s2_apply 2 1 0 (by decide)]
    by_cases hx : x 2 = 0 <;> simp [toTriple, fc, hx]
  have hc' : ∀ x, toTriple (c⁻¹ x) = fc' (toTriple x) := fun x => by
    dsimp only [c]
    rw [s2_inv_apply 2 1 0 (by decide)]
    by_cases hx : x 2 = 0 <;> simp [toTriple, fc', hx]
  have hd : ∀ x, toTriple (d x) = fd (toTriple x) := fun x => by
    dsimp only [d]
    rw [s2_apply 0 1 0 (by decide)]
    by_cases hx : x 0 = 0 <;> simp [toTriple, fd, hx]
  have hd' : ∀ x, toTriple (d⁻¹ x) = fd' (toTriple x) := fun x => by
    dsimp only [d]
    rw [s2_inv_apply 0 1 0 (by decide)]
    by_cases hx : x 0 = 0 <;> simp [toTriple, fd', hx]
  have he1 : ∀ x, toTriple (e1 x) = fe1 (toTriple x) := fun x => by
    dsimp only [e1]
    rw [s2_apply 0 1 2 (by decide)]
    by_cases hx : x 0 = 2 <;> simp [toTriple, fe1, hx]
  have he2' : ∀ x, toTriple (e2⁻¹ x) = fe2' (toTriple x) := fun x => by
    dsimp only [e2]
    rw [s2_inv_apply 1 0 2 (by decide)]
    by_cases hx : x 1 = 2 <;> simp [toTriple, fe2', hx]
  have hc1_t : ∀ x, toTriple (c1 x) = g1 (toTriple x) := fun x =>
    (toTriple_comm ha ha' hb hb' x).trans (fc1_eq_g1 (toTriple x))
  have hc1'_t : ∀ x, toTriple (c1⁻¹ x) = g1' (toTriple x) :=
    toTriple_inv_of_left_inv hc1_t g1_left_inv
  have hc2_t : ∀ x, toTriple (c2 x) = g2 (toTriple x) := fun x =>
    (toTriple_comm hc1_t hc1'_t hc hc' x).trans (fc2_eq_g2 (toTriple x))
  have hc2'_t : ∀ x, toTriple (c2⁻¹ x) = g2' (toTriple x) :=
    toTriple_inv_of_left_inv hc2_t g2_left_inv
  have hc4_t : ∀ x, toTriple (c4 x) = g4 (toTriple x) := fun x =>
    (toTriple_comm hc2_t hc2'_t hd hd' x).trans (fc4_eq_g4 (toTriple x))
  have hc4'_t : ∀ x, toTriple (c4⁻¹ x) = g4' (toTriple x) :=
    toTriple_inv_of_left_inv hc4_t g4_left_inv
  have hτ_t : ∀ x, toTriple (τ x) = (g4 ∘ fd ∘ g4' ∘ fd') (toTriple x) :=
    toTriple_comm hc4_t hc4'_t hd hd'
  have hτ'_t : ∀ x, toTriple (τ⁻¹ x) = gτ' (toTriple x) :=
    toTriple_inv_of_left_inv hτ_t gτ_left_inv
  have hh_t : ∀ x, toTriple (h x) = fh (toTriple x) :=
    toTriple_mul he1 he2'
  have hh'_t : ∀ x, toTriple (h⁻¹ x) = fh' (toTriple x) :=
    toTriple_inv_of_left_inv hh_t fh_left_inv
  have hw_t : ∀ x, toTriple (w x) = fshift0 (toTriple x) := fun x =>
    (toTriple_conj hh_t hh'_t hτ'_t x).trans (conj_gτ'_eq_fshift0 (toTriple x))
  have hw_eq : w = shift {0} 0 (0 : Fin 3 → ZMod 3) := by
    ext1 x
    apply toTriple_injective
    rw [hw_t x]
    have hlayer0 : OnLayer ({0} : Finset (Fin 3)) 0 (0 : Fin 3 → ZMod 3) x ↔ x 1 = 0 ∧ x 2 = 0 := by
      constructor
      · intro hx
        exact ⟨hx 1 (by decide) (by decide), hx 2 (by decide) (by decide)⟩
      · rintro ⟨h1, h2⟩ j hj _
        rcases fin3_cases j with rfl | rfl | rfl
        · exact absurd (by decide) hj
        · exact h1
        · exact h2
    change fshift0 (toTriple x) = toTriple (if OnLayer {0} 0 (0 : Fin 3 → ZMod 3) x then
      Function.update x 0 (x 0 + 1) else x)
    by_cases hx : x 1 = 0 ∧ x 2 = 0
    · have hL : OnLayer ({0} : Finset (Fin 3)) 0 (0 : Fin 3 → ZMod 3) x := hlayer0.mpr hx
      simp [fshift0, toTriple, hx, hL]
    · have hL : ¬ OnLayer ({0} : Finset (Fin 3)) 0 (0 : Fin 3 → ZMod 3) x := fun h => hx (hlayer0.mp h)
      simp [fshift0, toTriple, hx, hL]
  rwa [← hw_eq]

/-- Global translation adding `1` to coordinate `dir` everywhere on `[3]^3`. -/
private def shiftAll (dir : Fin 3) : Equiv.Perm (Fin 3 → ZMod 3) :=
  s2 (dir + 1) dir 0 * s2 (dir + 1) dir 1 * s2 (dir + 1) dir 2

private lemma dir_ne_add_one (dir : Fin 3) : dir ≠ dir + 1 := by
  rcases fin3_cases dir with rfl | rfl | rfl <;> decide

private lemma shiftAll_mem_G2 (dir : Fin 3) : shiftAll dir ∈ G 3 3 2 := by
  have h := dir_ne_add_one dir
  exact (G 3 3 2).mul_mem ((G 3 3 2).mul_mem (s2_mem_G2 _ _ 0 h) (s2_mem_G2 _ _ 1 h))
    (s2_mem_G2 _ _ 2 h)

private lemma shiftAll_apply (dir : Fin 3) (x : Fin 3 → ZMod 3) :
    shiftAll dir x = Function.update x dir (x dir + 1) := by
  have h := dir_ne_add_one dir
  have hne : dir + 1 ≠ dir := h.symm
  change s2 (dir + 1) dir 0 (s2 (dir + 1) dir 1 (s2 (dir + 1) dir 2 x)) = _
  rw [s2_apply _ _ 2 h]
  rcases zmod3_cases (x (dir + 1)) with hx | hx | hx
  · have h02 : (0 : ZMod 3) ≠ 2 := by decide
    have h01 : (0 : ZMod 3) ≠ 1 := by decide
    simp only [hx, h02, h01, ↓reduceIte, s2_apply _ _ _ h]
  · have h12 : (1 : ZMod 3) ≠ 2 := by decide
    have h10 : (1 : ZMod 3) ≠ 0 := by decide
    simp only [hx, h12, h10, ↓reduceIte, s2_apply _ _ _ h, Function.update_of_ne hne]
  · have h21 : (2 : ZMod 3) ≠ 1 := by decide
    have h20 : (2 : ZMod 3) ≠ 0 := by decide
    simp only [hx, h21, h20, ↓reduceIte, s2_apply _ _ _ h, Function.update_of_ne hne]

private lemma shiftAll_pow_apply (dir : Fin 3) (m : ℕ) (x : Fin 3 → ZMod 3) :
    ((shiftAll dir) ^ m) x = Function.update x dir (x dir + (m : ZMod 3)) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [pow_succ']
    change shiftAll dir (((shiftAll dir) ^ m) x) = _
    rw [ih, shiftAll_apply, Function.update_self, Function.update_idem]
    push_cast
    ring_nf

private lemma shiftAll_pow_inv_apply (dir : Fin 3) (m : ℕ) (x : Fin 3 → ZMod 3) :
    (((shiftAll dir) ^ m)⁻¹) x = Function.update x dir (x dir - (m : ZMod 3)) := by
  apply ((shiftAll dir) ^ m).injective
  have hinv : ((shiftAll dir) ^ m) (((shiftAll dir) ^ m)⁻¹ x) = x :=
    ((shiftAll dir) ^ m).apply_symm_apply x
  rw [hinv, shiftAll_pow_apply, Function.update_self, Function.update_idem]
  simp

/-- Every 1-shift along coordinate `0` lies in `G 3 3 2`, by conjugating `shift {0} 0 0`. -/
private lemma shift_zero_y_mem_G2 (y : Fin 3 → ZMod 3) : shift {0} 0 y ∈ G 3 3 2 := by
  let g : Equiv.Perm (Fin 3 → ZMod 3) := (shiftAll 1) ^ (y 1).val * (shiftAll 2) ^ (y 2).val
  have hg_mem : g ∈ G 3 3 2 :=
    (G 3 3 2).mul_mem ((G 3 3 2).pow_mem (shiftAll_mem_G2 1) _)
      ((G 3 3 2).pow_mem (shiftAll_mem_G2 2) _)
  have hg_apply : ∀ x : Fin 3 → ZMod 3,
      g x = Function.update (Function.update x 2 (x 2 + y 2)) 1 (x 1 + y 1) := by
    intro x
    change ((shiftAll 1) ^ (y 1).val) (((shiftAll 2) ^ (y 2).val) x) = _
    rw [shiftAll_pow_apply, shiftAll_pow_apply, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  have hg_inv_apply : ∀ x : Fin 3 → ZMod 3,
      g⁻¹ x = Function.update (Function.update x 1 (x 1 - y 1)) 2 (x 2 - y 2) := by
    intro x
    have hinv : g⁻¹ = ((shiftAll 2) ^ (y 2).val)⁻¹ * ((shiftAll 1) ^ (y 1).val)⁻¹ := mul_inv_rev _ _
    rw [hinv]
    change (((shiftAll 2) ^ (y 2).val)⁻¹) ((((shiftAll 1) ^ (y 1).val)⁻¹) x) = _
    rw [shiftAll_pow_inv_apply, shiftAll_pow_inv_apply, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  have hconj : g * shift {0} 0 (0 : Fin 3 → ZMod 3) * g⁻¹ = shift {0} 0 y := by
    ext x k
    change (g (shift {0} 0 (0 : Fin 3 → ZMod 3) (g⁻¹ x))) k = (shift {0} 0 y x) k
    have hon : OnLayer ({0} : Finset (Fin 3)) 0 (0 : Fin 3 → ZMod 3) (g⁻¹ x) ↔
        OnLayer ({0} : Finset (Fin 3)) 0 y x := by
      have h1 : (g⁻¹ x) 1 = x 1 - y 1 := by rw [hg_inv_apply]; simp
      have h2 : (g⁻¹ x) 2 = x 2 - y 2 := by rw [hg_inv_apply]; simp
      constructor
      · intro hx j hj _
        rcases fin3_cases j with rfl | rfl | rfl
        · exact absurd (by decide) hj
        · have := hx 1 (by decide) (by decide)
          rw [h1] at this
          exact sub_eq_zero.mp this
        · have := hx 2 (by decide) (by decide)
          rw [h2] at this
          exact sub_eq_zero.mp this
      · intro hx j hj _
        rcases fin3_cases j with rfl | rfl | rfl
        · exact absurd (by decide) hj
        · rw [h1, hx 1 (by decide) (by decide), sub_self]; rfl
        · rw [h2, hx 2 (by decide) (by decide), sub_self]; rfl
    change (g (if OnLayer {0} 0 (0 : Fin 3 → ZMod 3) (g⁻¹ x) then
      Function.update (g⁻¹ x) 0 ((g⁻¹ x) 0 + 1) else g⁻¹ x)) k =
      (if OnLayer {0} 0 y x then Function.update x 0 (x 0 + 1) else x) k
    simp only [hon]
    split_ifs with hL
    · rw [hg_apply, hg_inv_apply]
      rcases fin3_cases k with rfl | rfl | rfl <;> simp
    · exact congrFun (g.apply_symm_apply x) k
  rw [← hconj]
  exact (G 3 3 2).mul_mem ((G 3 3 2).mul_mem hg_mem shift_zero_mem_G2) ((G 3 3 2).inv_mem hg_mem)

/-- Coordinate permutation on `Fin 3 → ZMod 3` induced by `π : Equiv.Perm (Fin 3)`. -/
private def coordPerm (π : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3 → ZMod 3) where
  toFun x := x ∘ π
  invFun x := x ∘ π.symm
  left_inv x := by ext j; simp
  right_inv x := by ext j; simp

private lemma conj_coordPerm_shift (π : Equiv.Perm (Fin 3)) (S : Finset (Fin 3))
    (i : Fin 3) (y : Fin 3 → ZMod 3) :
    coordPerm π * shift S i y * (coordPerm π)⁻¹ =
      shift (S.map π.symm.toEmbedding) (π.symm i) (y ∘ π) := by
  ext x k
  change (coordPerm π (shift S i y ((coordPerm π)⁻¹ x))) k = _
  have hlayer : OnLayer S i y ((coordPerm π)⁻¹ x) ↔
      OnLayer (S.map π.symm.toEmbedding) (π.symm i) (y ∘ π) x := by
    constructor
    · intro hx j hj hji
      have hπj : π j ∉ S := fun h =>
        hj (Finset.mem_map.mpr ⟨π j, h, by simp⟩)
      have hπji : π j ≠ i := fun h => hji (by rw [← h, Equiv.symm_apply_apply])
      have h1 := hx (π j) hπj hπji
      simpa [coordPerm] using h1
    · intro hx j hj hji
      have hsymm_j : π.symm j ∉ S.map π.symm.toEmbedding := by
        intro h
        rcases Finset.mem_map.mp h with ⟨a, haS, haeq⟩
        have : a = j := π.symm.injective haeq
        exact hj (this ▸ haS)
      have hsymm_ji : π.symm j ≠ π.symm i := fun h => hji (π.symm.injective h)
      have h1 := hx (π.symm j) hsymm_j hsymm_ji
      simpa [coordPerm] using h1
  change (coordPerm π (if OnLayer S i y ((coordPerm π)⁻¹ x) then
      Function.update ((coordPerm π)⁻¹ x) i (((coordPerm π)⁻¹ x) i + 1) else (coordPerm π)⁻¹ x)) k =
    (if OnLayer (S.map π.symm.toEmbedding) (π.symm i) (y ∘ π) x then
      Function.update x (π.symm i) (x (π.symm i) + 1) else x) k
  simp only [hlayer]
  split_ifs with hL
  · change Function.update (x ∘ π.symm) i ((x ∘ π.symm) i + 1) (π k) =
      Function.update x (π.symm i) (x (π.symm i) + 1) k
    by_cases hk : k = π.symm i
    · subst hk
      simp
    · have hπk : π k ≠ i := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
      simp [hk, hπk]
  · change (x ∘ π.symm) (π k) = x k
    simp

private lemma conj_coordPerm_mem_G2 (π : Equiv.Perm (Fin 3)) {σ : Equiv.Perm (Fin 3 → ZMod 3)}
    (hσ : σ ∈ G 3 3 2) :
    coordPerm π * σ * (coordPerm π)⁻¹ ∈ G 3 3 2 := by
  let φ : Equiv.Perm (Fin 3 → ZMod 3) →* Equiv.Perm (Fin 3 → ZMod 3) :=
    (MulAut.conj (coordPerm π)).toMonoidHom
  change φ σ ∈ G 3 3 2
  have hle : G 3 3 2 ≤ (G 3 3 2).comap φ := by
    rw [G, Subgroup.closure_le]
    rintro τ ⟨S, i, hi, y, hcard, rfl⟩
    change coordPerm π * shift S i y * (coordPerm π)⁻¹ ∈ G 3 3 2
    rw [conj_coordPerm_shift]
    apply Subgroup.subset_closure
    refine ⟨S.map π.symm.toEmbedding, π.symm i,
      Finset.mem_map.mpr ⟨i, hi, rfl⟩, y ∘ π, ?_, rfl⟩
    rw [Finset.card_map, hcard]
  exact hle hσ

/-- Direction 2: `G 3 3 1 ≤ G 3 3 2`. -/
private lemma G1_le_G2 : G 3 3 1 ≤ G 3 3 2 := by
  rw [G, Subgroup.closure_le]
  rintro σ ⟨S, i, hi, y, hScard, rfl⟩
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hScard
  have hji : i = j := Finset.mem_singleton.mp (hj ▸ hi)
  have hS : S = {i} := by rw [hj, hji]
  rw [hS]
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 i
  have hmem0 : shift {0} 0 (y ∘ π) ∈ G 3 3 2 := shift_zero_y_mem_G2 (y ∘ π)
  have hconj := conj_coordPerm_mem_G2 π hmem0
  rw [conj_coordPerm_shift] at hconj
  have hmap : ({0} : Finset (Fin 3)).map π.symm.toEmbedding = {i} := by
    ext k
    simp [π]
  have hsymm0 : π.symm 0 = i := by simp [π]
  have hcomp : (y ∘ π) ∘ π = y := by
    ext k
    simp [π]
  rwa [hmap, hsymm0, hcomp] at hconj

private lemma G331_eq_G332 : G 3 3 1 = G 3 3 2 :=
  le_antisymm G1_le_G2 G2_le_G1

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_332441.main :=
  ⟨3, 3, 1, by omega, by omega, by omega, G331_eq_G332⟩
