import OMAStatements.S_mo_379512

/-!
A nonidentity element of Kurosh's group is killed by every homomorphism to the
level-two congruence subgroup of `SL(2, ℤ)`. For the second presentation, maps
to this same subgroup separate points. The maps truncate the presentation at
a finite stage, with a commutator of two fresh generators at the cutoff.
-/

open scoped Matrix Pointwise Function commutatorElement

namespace OMAKurosh

open OMA.S_mo_379512

private abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℤ

private def shear (c k : ℤ) : SL :=
  ⟨!![1 + c*k, -(c*c*k); k, 1 - c*k], by simp [Matrix.det_fin_two_of]; ring⟩

private theorem shear_inv (c k : ℤ) : (shear c k)⁻¹ = shear c (-k) := by
  apply Subtype.ext
  change Matrix.adjugate (!![1 + c*k, -(c*c*k); k, 1 - c*k] : Matrix (Fin 2) (Fin 2) ℤ) =
    !![1 + c*(-k), -(c*c*(-k)); -k, 1 - c*(-k)]
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private abbrev first (g : SL) : ℤ := g.1 0 0
private abbrev second (g : SL) : ℤ := g.1 1 0

private theorem column_ne_zero (g : SL) : first g ≠ 0 ∨ second g ≠ 0 := by
  by_contra! h
  have hd := g.2
  rw [Matrix.det_fin_two] at hd
  change first g * g.1 1 1 - g.1 0 1 * second g = 1 at hd
  rw [h.1, h.2, zero_mul, mul_zero, sub_zero] at hd
  exact zero_ne_one hd

private theorem shear_first_col (c k : ℤ) (g : SL) :
    second (shear c k * g) = k * (first g - c * second g) + second g ∧
    first (shear c k * g) - c * second (shear c k * g) = first g - c * second g := by
  change ((shear c k).1 * g.1) 1 0 = k * (first g - c * second g) + second g ∧
    ((shear c k).1 * g.1) 0 0 - c * ((shear c k).1 * g.1) 1 0 = first g - c * second g
  simp [shear, Matrix.mul_apply, Fin.sum_univ_two, first, second]
  constructor <;> ring

private def gen (i : ℕ) : SL := shear (2 * (i : ℤ)) 4

private def plus (i : ℕ) : Set SL :=
  {g | |4 * (first g - 2 * (i : ℤ) * second g) - second g| < |second g|}

private def minus (i : ℕ) : Set SL :=
  {g | second g ≠ 0 ∧ |4 * (first g - 2 * (i : ℤ) * second g) + second g| ≤ |second g|}

private theorem plus_nonempty (i : ℕ) : (plus i).Nonempty := by
  let c : ℤ := 2 * i
  refine ⟨⟨!![1 + 4*c, c; 4, 1], by simp [Matrix.det_fin_two_of]; ring⟩, ?_⟩
  change |4 * ((1 + 4*c) - c * 4) - 4| < 4
  have : 4 * (1 + 4*c - c*4) - 4 = 0 := by ring
  rw [this, abs_zero]
  decide

private theorem band_disjoint {i j : ℕ} (hij : i ≠ j) (g : SL)
    (hy : second g ≠ 0)
    (hi : 2 * |first g - 2 * (i : ℤ) * second g| ≤ |second g|)
    (hj : 2 * |first g - 2 * (j : ℤ) * second g| ≤ |second g|) : False := by
  have hsub : (first g - 2*(i : ℤ)*second g) - (first g - 2*(j : ℤ)*second g) =
      (2 * ((j : ℤ) - (i : ℤ))) * second g := by ring
  have h := abs_sub_le (first g - 2*(i : ℤ)*second g) 0 (first g - 2*(j : ℤ)*second g)
  simp only [sub_zero, zero_sub, abs_neg] at h
  rw [hsub, abs_mul, abs_mul, show |(2 : ℤ)| = 2 by decide] at h
  have hz : ((j : ℤ) - (i : ℤ)) ≠ 0 := by omega
  have hmul := mul_le_mul_of_nonneg_right (Int.one_le_abs hz) (abs_nonneg (second g))
  have hp := abs_pos.mpr hy
  rw [mul_assoc] at h
  omega

private theorem plus_band {i : ℕ} {g : SL} (h : g ∈ plus i) :
    second g ≠ 0 ∧ 2 * |first g - 2 * (i : ℤ) * second g| ≤ |second g| := by
  change |4 * (first g - 2 * (i : ℤ) * second g) - second g| < |second g| at h
  constructor
  · intro hy
    simp [hy] at h
    exact (mul_nonneg (by decide : (0 : ℤ) ≤ 4) (abs_nonneg _)).not_gt h
  · let x := first g - 2 * (i : ℤ) * second g
    let y := second g
    have h' := abs_add_le (4*x-y) y
    rw [sub_add_cancel, abs_mul, show |(4 : ℤ)| = 4 by decide] at h'
    change |4*x-y| < |y| at h
    change 2*|x| ≤ |y|
    omega

private theorem minus_band {i : ℕ} {g : SL} (h : g ∈ minus i) :
    2 * |first g - 2 * (i : ℤ) * second g| ≤ |second g| := by
  let x := first g - 2 * (i : ℤ) * second g
  let y := second g
  have h' := abs_sub_le (4*x+y) 0 y
  simp only [sub_zero, zero_sub, abs_neg] at h'
  rw [add_sub_cancel_right, abs_mul, show |(4 : ℤ)| = 4 by decide] at h'
  have hb : |4*x+y| ≤ |y| := h.2
  change 2*|x| ≤ |y|
  omega

private theorem plus_disjoint : Pairwise (Disjoint on plus) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun g hi hj =>
    band_disjoint hij g (plus_band hi).1 (plus_band hi).2 (plus_band hj).2

private theorem minus_disjoint : Pairwise (Disjoint on minus) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun g hi hj =>
    band_disjoint hij g hi.1 (minus_band hi) (minus_band hj)

private theorem cross_disjoint (i j : ℕ) : Disjoint (plus i) (minus j) := by
  by_cases hij : i = j
  · subst j
    apply Set.disjoint_left.mpr
    intro g hg hg'
    let x := first g - 2 * (i : ℤ) * second g
    let y := second g
    have hx : |4*x-y| < |y| := hg
    have hy : |4*x+y| ≤ |y| := hg'.2
    have h := abs_sub_le (4*x+y) 0 (4*x-y)
    simp only [sub_zero, zero_sub, abs_neg] at h
    rw [show (4*x+y)-(4*x-y) = 2*y by ring, abs_mul, show |(2 : ℤ)| = 2 by decide] at h
    omega
  · exact Set.disjoint_left.mpr fun g hi hj =>
      band_disjoint hij g hj.1 (plus_band hi).2 (minus_band hj)

private theorem gen_to_plus (i : ℕ) {g : SL} (h : g ∉ minus i) : gen i * g ∈ plus i := by
  let c : ℤ := 2 * i
  let x := first g - c * second g
  let y := second g
  have ac := shear_first_col c 4 g
  have ha : |y| < |4*x+y| := by
    by_cases hy : y = 0
    · have hx : x ≠ 0 := by
        rcases column_ne_zero g with hx | hn
        · simpa [x, y, show second g = 0 from hy] using hx
        · exact (hn hy).elim
      simpa [hy] using abs_pos.mpr (mul_ne_zero (by decide : (4 : ℤ) ≠ 0) hx)
    · exact lt_of_not_ge fun hh => h ⟨hy, hh⟩
  change |4 * (first (shear c 4 * g) - c * second (shear c 4 * g)) -
    second (shear c 4 * g)| < |second (shear c 4 * g)|
  rw [ac.2, ac.1]
  change |4*x-(4*x+y)| < |4*x+y|
  simpa [show 4*x-(4*x+y) = -y by ring] using ha

private theorem inv_to_minus (i : ℕ) {g : SL} (h : g ∉ plus i) : (gen i)⁻¹ * g ∈ minus i := by
  let c : ℤ := 2 * i
  let x := first g - c * second g
  let y := second g
  have ac := shear_first_col c (-4) g
  have ha : |y| ≤ |4*x-y| := le_of_not_gt h
  have hy' : -4*x+y ≠ 0 := by
    intro h0
    rw [show 4*x-y = 0 by omega, abs_zero] at ha
    have hcol := column_ne_zero g
    have hz : y = 0 := abs_eq_zero.mp (le_antisymm ha (abs_nonneg y))
    change second g = 0 at hz
    have hx : first g = 0 := by
      dsimp [x, y] at h0
      rw [hz, mul_zero, sub_zero, add_zero] at h0
      omega
    exact hcol.elim (fun h => h hx) (fun h => h hz)
  change (shear c 4)⁻¹ * g ∈ minus i
  rw [shear_inv]
  change second (shear c (-4) * g) ≠ 0 ∧
    |4 * (first (shear c (-4) * g) - c * second (shear c (-4) * g)) +
      second (shear c (-4) * g)| ≤ |second (shear c (-4) * g)|
  rw [ac.2, ac.1]
  change -4*x+y ≠ 0 ∧ |4*x+(-4*x+y)| ≤ |-4*x+y|
  refine ⟨hy', ?_⟩
  rwa [show 4*x+(-4*x+y) = y by ring, show -4*x+y = -(4*x-y) by ring, abs_neg]

private theorem comm_to_plus {i j : ℕ} (hij : i ≠ j) {g : SL}
    (hg : g ∉ plus j) : ⁅gen i, gen j⁆ * g ∈ plus i := by
  have h₁ := inv_to_minus j hg
  have h₂ := inv_to_minus i (Set.disjoint_left.mp (cross_disjoint i j) · h₁)
  have h₃ := gen_to_plus j (Set.disjoint_left.mp (minus_disjoint hij) h₂ ·)
  have h₄ := gen_to_plus i (Set.disjoint_left.mp (cross_disjoint j i) h₃)
  simpa only [commutatorElement_def, mul_assoc] using h₄

private def evenPart : SL →* Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom _)

private theorem gen_even (i : ℕ) : evenPart (gen i) = 1 := by
  apply Subtype.ext
  change (gen i).1.map (fun x : ℤ => (x : ZMod 2)) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))
  have h4 : (4 : ZMod 2) = 0 := by decide
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [gen, shear, Int.cast_add, Int.cast_sub, Int.cast_mul, h4]

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

private def depth (n : ℕ) (g : SL) : Prop :=
  ∃ x : Mat, g.1 - 1 = (2 : ℤ)^n • x

private theorem even_depth {g : SL} (h : evenPart g = 1) : depth 1 g := by
  have hdiv : ∀ i j : Fin 2, (2 : ℤ) ∣ g.1 i j - (1 : Mat) i j := by
    intro i j
    have heq := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) => A.1 i j) h
    change (g.1 i j : ZMod 2) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j at heq
    have hc : ((g.1 i j - (1 : Mat) i j : ℤ) : ZMod 2) = 0 := by
      rw [Int.cast_sub, sub_eq_zero]
      simpa [Matrix.one_apply] using heq
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc
  choose x hx using hdiv
  refine ⟨x, ?_⟩
  ext i j
  change g.1 i j - (1 : Mat) i j = ((2 : ℤ)^1) • x i j
  rw [pow_one, zsmul_eq_mul]
  exact hx i j

private theorem comm_depth {n : ℕ} {a b : SL} (ha : depth n a) (hb : depth 1 b) :
    depth (n + 1) ⁅a, b⁆ := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  have hc : a.1 * b.1 - b.1 * a.1 = (2 : ℤ)^(n+1) • (x*y-y*x) := by
    rw [sub_eq_iff_eq_add.mp hx, sub_eq_iff_eq_add.mp hy, pow_one, pow_succ]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_smul, smul_sub]
    rw [mul_comm (2 : ℤ) ((2 : ℤ)^n)]
    abel
  have cancel : (b.1 * a.1) * a⁻¹.val * b⁻¹.val = (1 : Mat) := by
    change (b * a * a⁻¹ * b⁻¹).val = 1
    simp [mul_assoc]
  refine ⟨(x*y-y*x) * a⁻¹.val * b⁻¹.val, ?_⟩
  change a.1 * b.1 * a⁻¹.val * b⁻¹.val - 1 = _
  rw [← cancel, ← sub_mul, ← sub_mul, hc, smul_mul_assoc, smul_mul_assoc]

private theorem depth_all_one {g : SL} (h : ∀ n, depth n g) : g = 1 := by
  apply Subtype.ext
  change g.1 = 1
  apply sub_eq_zero.mp
  ext i j
  let k : ℤ := (g.1 - 1) i j
  change k = 0
  by_contra hk
  obtain ⟨x, hx⟩ := h (k.natAbs + 1)
  have hd : (2 : ℤ)^(k.natAbs+1) ∣ k := by
    refine ⟨x i j, ?_⟩
    exact congrArg (fun A : Mat => A i j) hx
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  have hl : k.natAbs < 2 ^ (k.natAbs + 1) :=
    (Nat.lt_succ_self _).trans (Nat.lt_pow_self (by decide : 1 < 2))
  have hpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  have hle := Nat.le_of_dvd hpos hd'
  exact hl.not_ge (by norm_num [Int.natAbs_pow] at hle ⊢; exact hle)

private abbrev G := PresentedGroup relG
private abbrev H := PresentedGroup relH

private def gA (n : ℕ) : G := PresentedGroup.of (Sum.inl n)
private def gB (n : ℕ) : G := PresentedGroup.of (Sum.inr n)
private def hA (n : ℕ) : H := PresentedGroup.of (Sum.inl n)
private def hR (p : ℕ × Fin 3) : H := PresentedGroup.of (Sum.inr p)

private theorem free_comm {α : Type} (x y : FreeGroup α) :
    OMA.S_mo_379512.comm x y = ⁅x, y⁆ := by
  simp only [OMA.S_mo_379512.comm, commutatorElement_def, mul_assoc]

private theorem g_relation (n : ℕ) : ⁅gA (n+1), gB n⁆ = gA n := by
  have h := PresentedGroup.one_of_mem (rels := relG) (Set.mem_range_self n)
  change PresentedGroup.mk relG
      (OMA.S_mo_379512.comm (FreeGroup.of (Sum.inl (n+1))) (FreeGroup.of (Sum.inr n)) *
        (FreeGroup.of (Sum.inl n))⁻¹) = 1 at h
  rw [free_comm, map_mul, map_inv, map_commutatorElement] at h
  exact mul_inv_eq_one.mp h

private theorem h_relation (n : ℕ) :
    ⁅hA (n+1), hR (n, 0)⁆ * ⁅hR (n, 1), hR (n, 2)⁆ = hA n := by
  have h := PresentedGroup.one_of_mem (rels := relH) (Set.mem_range_self n)
  change PresentedGroup.mk relH
      (OMA.S_mo_379512.comm (FreeGroup.of (Sum.inl (n+1))) (FreeGroup.of (Sum.inr (n,0))) *
        OMA.S_mo_379512.comm (FreeGroup.of (Sum.inr (n,1))) (FreeGroup.of (Sum.inr (n,2))) *
        (FreeGroup.of (Sum.inl n))⁻¹) = 1 at h
  rw [free_comm, free_comm, map_mul, map_mul, map_inv, map_commutatorElement,
    map_commutatorElement] at h
  exact mul_inv_eq_one.mp h

private def cycle : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
private def flip : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private def gEvalA (n : ℕ) : Equiv.Perm (Fin 3) :=
  if n % 2 = 0 then cycle else cycle⁻¹

private theorem g_evalA_rel (n : ℕ) : ⁅gEvalA (n+1), flip⁆ = gEvalA n := by
  by_cases h : n % 2 = 0
  · have hn : (n + 1) % 2 ≠ 0 := by omega
    simp only [gEvalA, if_pos h, if_neg hn]
    decide
  · have hn : (n + 1) % 2 = 0 := by omega
    simp only [gEvalA, if_neg h, if_pos hn]
    decide

private theorem gA_ne_one : gA 0 ≠ 1 := by
  let f : (ℕ ⊕ ℕ) → Equiv.Perm (Fin 3) := Sum.elim gEvalA (fun _ => flip)
  have hf : ∀ r ∈ relG, FreeGroup.lift f r = 1 := by
    rintro r ⟨n, rfl⟩
    change FreeGroup.lift f (⁅FreeGroup.of (α := ℕ ⊕ ℕ) (Sum.inl (n+1)), FreeGroup.of (α := ℕ ⊕ ℕ) (Sum.inr n)⁆ *
      (FreeGroup.of (α := ℕ ⊕ ℕ) (Sum.inl n))⁻¹) = 1
    simp [f, g_evalA_rel]
  let F := PresentedGroup.toGroup hf
  intro h
  have he := congrArg F h
  have hc : cycle = 1 := by
    simpa [F, f, gA, gEvalA, PresentedGroup.toGroup.of] using he
  exact (by decide : cycle ≠ 1) hc

private theorem gA_killed (f : G →* SL) (hf : ∀ x, evenPart (f x) = 1) : f (gA 0) = 1 := by
  have hs : ∀ n j, depth (n + 1) (f (gA j)) := by
    intro n
    induction n with
    | zero => exact fun j => even_depth (hf _)
    | succ n ih =>
      intro j
      have h := comm_depth (ih (j+1)) (even_depth (hf (gB j)))
      rw [← map_commutatorElement, g_relation] at h
      exact h
  apply depth_all_one
  intro n
  cases n with
  | zero => exact ⟨(f (gA 0)).1 - 1, by simp⟩
  | succ n => exact hs n 0


private abbrev Slot := Option (ℕ × Fin 3)

private def slotIndex (p : ℕ × Fin 3) : ℕ := 3 * p.1 + p.2.val + 2

private theorem slotIndex_injective : Function.Injective slotIndex := by
  intro p q h
  have hp := p.2.isLt
  have hq := q.2.isLt
  unfold slotIndex at h
  exact Prod.ext (by omega) (Fin.ext (by omega))

private theorem slotIndex_ge (p : ℕ × Fin 3) : 2 ≤ slotIndex p := by
  simp [slotIndex]

private def basisGen : Slot → SL
  | none => ⁅gen 0, gen 1⁆
  | some p => gen (slotIndex p)

private def pongX : Slot → Set SL
  | none => plus 0
  | some p => plus (slotIndex p)

private def pongY : Slot → Set SL
  | none => plus 1
  | some p => minus (slotIndex p)

private theorem basis_injective : Function.Injective (FreeGroup.lift basisGen) := by
  apply FreeGroup.injective_lift_of_ping_pong basisGen pongX pongY
  · rintro (_ | p)
    · exact plus_nonempty 0
    · exact plus_nonempty (slotIndex p)
  · intro a b hab
    cases a with
    | none =>
      cases b with
      | none => exact (hab rfl).elim
      | some q => exact plus_disjoint (by have := slotIndex_ge q; omega)
    | some p =>
      cases b with
      | none => exact plus_disjoint (by have := slotIndex_ge p; omega)
      | some q => exact plus_disjoint (fun h => hab (congrArg some (slotIndex_injective h)))
  · intro a b hab
    cases a with
    | none =>
      cases b with
      | none => exact (hab rfl).elim
      | some q => exact cross_disjoint 1 (slotIndex q)
    | some p =>
      cases b with
      | none => exact (cross_disjoint 1 (slotIndex p)).symm
      | some q => exact minus_disjoint (fun h => hab (congrArg some (slotIndex_injective h)))
  · intro a b
    cases b with
    | none =>
      cases a with
      | none => exact plus_disjoint (by decide : (0 : ℕ) ≠ 1)
      | some p => exact plus_disjoint (by have := slotIndex_ge p; omega)
    | some q =>
      cases a with
      | none => exact cross_disjoint 0 (slotIndex q)
      | some p => exact cross_disjoint (slotIndex p) (slotIndex q)
  · intro i
    rintro _ ⟨g, hg, rfl⟩
    cases i with
    | none => exact comm_to_plus (by decide : (0 : ℕ) ≠ 1) hg
    | some p => exact gen_to_plus _ hg
  · intro i
    rintro _ ⟨g, hg, rfl⟩
    cases i with
    | none =>
      change ⁅gen 0, gen 1⁆⁻¹ * g ∈ plus 1
      rw [commutatorElement_inv]
      exact comm_to_plus (by decide : (1 : ℕ) ≠ 0) hg
    | some p => exact inv_to_minus _ hg

-- A cutoff replaces its terminal a-generator by the commutator of two
-- fresh generators. Mathlib's ping-pong lemma above shows this substitution
-- remains injective on the free group of generators at that stage.
private def truncR (N : ℕ) (p : ℕ × Fin 3) : SL :=
  if p.1 < N then basisGen (some p)
  else if p.1 = N then
    if p.2 = 1 then gen 0 else if p.2 = 2 then gen 1 else 1
  else 1

private def truncA (N n : ℕ) : SL :=
  if n ≤ N then
    ⁅truncA N (n+1), truncR N (n,0)⁆ * ⁅truncR N (n,1), truncR N (n,2)⁆
  else 1
termination_by N+1-n
decreasing_by omega

private theorem truncA_past {N n : ℕ} (h : N < n) : truncA N n = 1 := by
  rw [truncA, if_neg (Nat.not_le.mpr h)]

private theorem truncA_rel (N n : ℕ) :
    truncA N n = ⁅truncA N (n+1), truncR N (n,0)⁆ *
      ⁅truncR N (n,1), truncR N (n,2)⁆ := by
  conv_lhs => rw [truncA]
  split
  · rfl
  · have h : N < n := by omega
    simp [truncR, Nat.not_lt.mpr h.le, h.ne', truncA_past (h.trans (Nat.lt_succ_self _))]

private theorem truncA_here (N : ℕ) : truncA N N = basisGen none := by
  rw [truncA_rel, truncA_past (Nat.lt_succ_self _)]
  simp [truncR, basisGen]

private def truncHom (N : ℕ) : H →* SL :=
  PresentedGroup.toGroup (f := Sum.elim (truncA N) (truncR N)) (by
    rintro r ⟨n, rfl⟩
    change FreeGroup.lift (Sum.elim (truncA N) (truncR N))
      (⁅FreeGroup.of (α := ℕ ⊕ (ℕ × Fin 3)) (Sum.inl (n+1)), FreeGroup.of (α := ℕ ⊕ (ℕ × Fin 3)) (Sum.inr (n,0))⁆ *
        ⁅FreeGroup.of (α := ℕ ⊕ (ℕ × Fin 3)) (Sum.inr (n,1)), FreeGroup.of (α := ℕ ⊕ (ℕ × Fin 3)) (Sum.inr (n,2))⁆ *
          (FreeGroup.of (α := ℕ ⊕ (ℕ × Fin 3)) (Sum.inl n))⁻¹) = 1
    simpa only [map_mul, map_inv, map_commutatorElement, FreeGroup.lift_apply_of,
      Sum.elim_inl, Sum.elim_inr] using mul_inv_eq_one.mpr (truncA_rel N n).symm)

@[simp] private theorem truncHom_a (N n : ℕ) : truncHom N (hA n) = truncA N n := by
  simp [truncHom, hA]

@[simp] private theorem truncHom_r (N : ℕ) (p : ℕ × Fin 3) :
    truncHom N (hR p) = truncR N p := by
  simp [truncHom, hR]

private theorem truncR_even (N : ℕ) (p : ℕ × Fin 3) : evenPart (truncR N p) = 1 := by
  unfold truncR
  split
  · exact gen_even _
  · split
    · split
      · exact gen_even _
      · split
        · exact gen_even _
        · exact map_one _
    · exact map_one _

private theorem truncA_even (N n : ℕ) : evenPart (truncA N n) = 1 := by
  by_cases h : n ≤ N
  · refine Nat.decreasingInduction (motive := fun n _ => evenPart (truncA N n) = 1) ?_ ?_ h
    · intro k _ ih
      rw [truncA_rel]
      simp [map_commutatorElement, ih, truncR_even]
    · rw [truncA_here]
      simp [basisGen, map_commutatorElement, gen_even]
  · rw [truncA_past (by omega), map_one]

private theorem truncHom_even (N : ℕ) (g : H) : evenPart (truncHom N g) = 1 := by
  have h : evenPart.comp (truncHom N) = (1 : H →* _) := by
    apply PresentedGroup.ext
    rintro (n | p)
    · change evenPart (truncHom N (hA n)) = 1
      rw [truncHom_a]
      exact truncA_even N n
    · change evenPart (truncHom N (hR p)) = 1
      rw [truncHom_r]
      exact truncR_even N p
  exact DFunLike.congr_fun h g

private def includeStage (N : ℕ) : FreeGroup Slot →* H :=
  FreeGroup.lift fun
    | none => hA N
    | some p => if p.1 < N then hR p else 1

private def trimStage (N : ℕ) : FreeGroup Slot →* FreeGroup Slot :=
  FreeGroup.lift fun
    | none => FreeGroup.of none
    | some p => if p.1 < N then FreeGroup.of (some p) else 1

private theorem include_trim (N : ℕ) :
    (includeStage N).comp (trimStage N) = includeStage N := by
  apply FreeGroup.ext_hom
  rintro (_ | p)
  · simp [trimStage]
  · by_cases hp : p.1 < N <;> simp [trimStage, includeStage, hp]

private theorem eval_stage (N : ℕ) :
    (truncHom N).comp (includeStage N) = (FreeGroup.lift basisGen).comp (trimStage N) := by
  apply FreeGroup.ext_hom
  rintro (_ | p)
  · simp [includeStage, trimStage, truncA_here]
  · by_cases hp : p.1 < N <;> simp [includeStage, trimStage, truncR, hp]

private theorem r_in_stage {N : ℕ} {p : ℕ × Fin 3} (hp : p.1 < N) :
    hR p ∈ (includeStage N).range := by
  exact ⟨FreeGroup.of (some p), by simp [includeStage, hp]⟩

private theorem a_in_stage {N n : ℕ} (hn : n ≤ N) : hA n ∈ (includeStage N).range := by
  refine Nat.decreasingInduction (motive := fun n _ => hA n ∈ (includeStage N).range) ?_ ?_ hn
  · intro k hk ih
    rw [← h_relation k]
    let S := (includeStage N).range
    have r (i : Fin 3) : hR (k,i) ∈ S := r_in_stage hk
    have hc {x y : H} (hx : x ∈ S) (hy : y ∈ S) : ⁅x, y⁆ ∈ S := by
      rw [commutatorElement_def]
      exact S.mul_mem (S.mul_mem (S.mul_mem hx hy) (S.inv_mem hx)) (S.inv_mem hy)
    exact S.mul_mem (hc ih (r 0)) (hc (r 1) (r 2))
  · exact ⟨FreeGroup.of none, by simp [includeStage]⟩

private theorem in_some_stage (g : H) : ∃ N, g ∈ (includeStage N).range := by
  refine PresentedGroup.induction_on (C := fun g => ∃ N, g ∈ (includeStage N).range) g ?_
  intro word
  suffices h : ∃ K, ∀ N ≥ K, PresentedGroup.mk relH word ∈ (includeStage N).range by
    obtain ⟨K, hK⟩ := h
    exact ⟨K, hK K le_rfl⟩
  induction word using FreeGroup.induction_on with
  | C1 => exact ⟨0, fun N _ => by rw [map_one]; exact (includeStage N).range.one_mem⟩
  | of s =>
    cases s with
    | inl n => exact ⟨n, fun _ hn => a_in_stage hn⟩
    | inr p => exact ⟨p.1+1, fun _ hp => r_in_stage hp⟩
  | inv_of _ ih =>
    obtain ⟨K, hK⟩ := ih
    exact ⟨K, fun N hN => by rw [map_inv]; exact (includeStage N).range.inv_mem (hK N hN)⟩
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨K, hK⟩ := ih₁
    obtain ⟨L, hL⟩ := ih₂
    exact ⟨max K L, fun N hN => by
      rw [map_mul]
      exact (includeStage N).range.mul_mem (hK N ((le_max_left _ _).trans hN))
        (hL N ((le_max_right _ _).trans hN))⟩

private theorem truncHom_separates {g : H} (hg : ∀ N, truncHom N g = 1) : g = 1 := by
  obtain ⟨N, w, rfl⟩ := in_some_stage g
  have he := hg N
  change ((truncHom N).comp (includeStage N)) w = 1 at he
  rw [eval_stage] at he
  have hw : trimStage N w = 1 := basis_injective (he.trans (map_one _).symm)
  have hh := DFunLike.congr_fun (include_trim N) w
  exact hh.symm.trans (by change includeStage N (trimStage N w) = 1; rw [hw, map_one])

theorem result : IsEmpty (G ≃* H) := by
  constructor
  intro e
  apply gA_ne_one
  apply e.injective
  rw [map_one]
  apply truncHom_separates
  intro N
  exact gA_killed ((truncHom N).comp e.toMonoidHom) (fun g => truncHom_even N (e g))

end OMAKurosh

theorem OMA.solution : type_of% @OMA.S_mo_379512.main :=
  OMAKurosh.result
