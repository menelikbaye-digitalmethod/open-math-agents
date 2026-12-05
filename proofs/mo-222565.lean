import OMAStatements.S_mo_222565
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
The straight triomino has at least as many domino tilings as the bent triomino.

Approach: The row-major Kasteleyn sign has one factor `(-1)^x` per vertical
domino in column `x`. Crossing parity follows by assigning each crossing to
a vertical endpoint and pairing off horizontal endpoints to its left.
The signed determinant factors through the coarse lattice as its two equal
Gram determinants. Comparing the coarse operators by Schur complement
amounts to comparing their boundary Green matrices. The near seam dominates
the far seam by the inverse order of positive definite matrices and the
matrix continued fraction for a strip with one reflecting end.
-/


namespace Kasteleyn222565
open scoped BigOperators

def cmpSign {m : ℕ} (a b : Fin m) : ℤˣ := if a < b then 1 else -1

def crossSign {m : ℕ} (a b c d : Fin m) : ℤˣ :=
  cmpSign a c * cmpSign a d * cmpSign b c * cmpSign b d

def pairedSign {n : ℕ} (e : Fin n × Fin 2 ≃ Fin (n*2)) : ℤˣ :=
  Equiv.Perm.sign (finProdFinEquiv.symm.trans e)

private theorem prod_from_fin {n : ℕ} {R : Type*} [CommMonoid R]
    (f : Fin (n*2) → R) :
    (∏ i, f i) = ∏ j : Fin n, ∏ a : Fin 2, f (finProdFinEquiv (j,a)) := by
  rw [← Fintype.prod_prod_type']
  apply Fintype.prod_equiv finProdFinEquiv.symm f
  intro x
  rw [Equiv.apply_symm_apply]

private theorem fin_prod_lt {n : ℕ} (i j : Fin n) (x y : Fin 2) :
    finProdFinEquiv (i,x) < finProdFinEquiv (j,y) ↔ i < j ∨ (i = j ∧ x < y) := by
  have hx := x.isLt
  have hy := y.isLt
  change x.val + 2 * i.val < y.val + 2 * j.val ↔ _
  rw [Fin.lt_def, Fin.lt_def, Fin.ext_iff]
  omega

theorem pairedSign_factor {n : ℕ} (e : Fin n × Fin 2 ≃ Fin (n*2)) :
    pairedSign e =
      (∏ i : Fin n, cmpSign (e (i,0)) (e (i,1))) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, crossSign (e (i,0)) (e (i,1)) (e (j,0)) (e (j,1))) := by
  let F (i : Fin n) (x : Fin 2) (j : Fin n) (y : Fin 2) :=
    if i < j ∨ (i = j ∧ x < y) then cmpSign (e (i,x)) (e (j,y)) else 1
  have hstart : pairedSign e = ∏ i : Fin n, ∏ x : Fin 2, ∏ j : Fin n, ∏ y : Fin 2, F i x j y := by
    unfold pairedSign
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
    have hfilter (i : Fin (n*2)) : Finset.Ioi i = Finset.univ.filter (i < ·) := by ext; simp
    simp_rw [hfilter, Finset.prod_filter, prod_from_fin]
    simp only [F, cmpSign, fin_prod_lt, Equiv.trans_apply, Equiv.symm_apply_apply]
  have hpair (i j : Fin n) : (∏ x : Fin 2, ∏ y : Fin 2, F i x j y) =
      (if i = j then cmpSign (e (i,0)) (e (i,1)) else 1) *
      (if i < j then crossSign (e (i,0)) (e (i,1)) (e (j,0)) (e (j,1)) else 1) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [F, crossSign, Fin.prod_univ_two, h, h.ne, mul_assoc]
    · simp [F, Fin.prod_univ_two]
    · simp [F, h.not_gt, h.ne']
  rw [hstart]
  have hs (i : Fin n) : (∏ x : Fin 2, ∏ j : Fin n, ∏ y : Fin 2, F i x j y) =
      (∏ j : Fin n, ∏ x : Fin 2, ∏ y : Fin 2, F i x j y) := Finset.prod_comm
  have hIoi (i : Fin n) : Finset.Ioi i = Finset.univ.filter (i < ·) := by ext; simp
  simp_rw [hs, hpair, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, if_true,
    hIoi, Finset.prod_filter]

private theorem crossSign_swap_left {m : ℕ} (a b c d : Fin m) :
    crossSign a b c d = crossSign b a c d := by
  unfold crossSign
  ac_rfl

private theorem crossSign_swap_right {m : ℕ} (a b c d : Fin m) :
    crossSign a b c d = crossSign a b d c := by
  unfold crossSign
  ac_rfl

private theorem crossSign_sorted {m : ℕ} {a b c d : Fin m} (hab : a < b) (hcd : c < d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    crossSign a b c d =
      if (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) then -1 else 1 := by
  rcases lt_or_gt_of_ne hac with hac' | hca
  · have had' := hac'.trans hcd
    rcases lt_or_gt_of_ne hbc with hbc' | hcb
    · have hbd' := hbc'.trans hcd
      simp [crossSign, cmpSign, hac', had', hbc', hbd', hbc'.not_gt, hac'.not_gt]
    · rcases lt_or_gt_of_ne hbd with hbd' | hdb
      · simp [crossSign, cmpSign, hac', had', hcb, hcb.not_gt, hbd']
      · simp [crossSign, cmpSign, hac', had', hcb.not_gt, hdb.not_gt, hac'.not_gt]
  · have hcb := hca.trans hab
    rcases lt_or_gt_of_ne had with had' | hda
    · rcases lt_or_gt_of_ne hbd with hbd' | hdb
      · simp [crossSign, cmpSign, hca, hca.not_gt, had', hcb.not_gt, hbd', hbd'.not_gt]
      · simp [crossSign, cmpSign, hca, hca.not_gt, had', hcb.not_gt, hdb, hdb.not_gt]
    · have hdb := hda.trans hab
      simp [crossSign, cmpSign, hca.not_gt, hda.not_gt, hcb.not_gt, hdb.not_gt]

def Interleaves {m : ℕ} (a b c d : Fin m) : Prop :=
  (min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) ∨
  (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b)

instance {m : ℕ} (a b c d : Fin m) : Decidable (Interleaves a b c d) := by
  unfold Interleaves
  infer_instance

theorem crossSign_eq {m : ℕ} {a b c d : Fin m} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    crossSign a b c d = if Interleaves a b c d then -1 else 1 := by
  rcases lt_or_gt_of_ne hab with hab' | hba <;> rcases lt_or_gt_of_ne hcd with hcd' | hdc
  · simpa [Interleaves, min_eq_left hab'.le, max_eq_right hab'.le,
      min_eq_left hcd'.le, max_eq_right hcd'.le] using crossSign_sorted hab' hcd' hac had hbc hbd
  · rw [crossSign_swap_right]
    simpa [Interleaves, min_eq_left hab'.le, max_eq_right hab'.le,
      min_eq_right hdc.le, max_eq_left hdc.le] using crossSign_sorted hab' hdc had hac hbd hbc
  · rw [crossSign_swap_left]
    simpa [Interleaves, min_eq_right hba.le, max_eq_left hba.le,
      min_eq_left hcd'.le, max_eq_right hcd'.le] using crossSign_sorted hba hcd' hbc hbd hac had
  · rw [crossSign_swap_left, crossSign_swap_right]
    simpa [Interleaves, min_eq_right hba.le, max_eq_left hba.le,
      min_eq_right hdc.le, max_eq_left hdc.le] using crossSign_sorted hba hdc hbd hbc had hac

def pairLift {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n × Fin 2) :=
  Equiv.prodCongrLeft (fun c => if c = 0 then 1 else σ)

@[simp] theorem pairLift_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    pairLift σ (i,0) = (i,0) := by simp [pairLift]

@[simp] theorem pairLift_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    pairLift σ (i,1) = (σ i,1) := by simp [pairLift]

theorem pairedSign_perm_second {n : ℕ} (e : Fin n × Fin 2 ≃ Fin (n*2))
    (σ : Equiv.Perm (Fin n)) :
    pairedSign ((pairLift σ).trans e) = Equiv.Perm.sign σ * pairedSign e := by
  unfold pairedSign
  rw [Equiv.Perm.sign_trans_trans]
  simp [pairLift, Equiv.Perm.sign_prodCongrLeft, Fin.prod_univ_two]

def crossingPairs {n : ℕ} (e : Fin n × Fin 2 ≃ Fin (n*2)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p =>
    p.1 < p.2 ∧ Interleaves (e (p.1,0)) (e (p.1,1)) (e (p.2,0)) (e (p.2,1))

theorem pairedSign_crossings {n : ℕ} (e : Fin n × Fin 2 ≃ Fin (n*2)) :
    pairedSign e =
      (∏ i : Fin n, cmpSign (e (i,0)) (e (i,1))) * (-1) ^ (crossingPairs e).card := by
  rw [pairedSign_factor]
  congr 1
  have hcross (i j : Fin n) (hij : i < j) :
      crossSign (e (i,0)) (e (i,1)) (e (j,0)) (e (j,1)) =
      if Interleaves (e (i,0)) (e (i,1)) (e (j,0)) (e (j,1)) then -1 else 1 := by
    apply crossSign_eq <;> (intro h; have he := e.injective h)
    · exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd he)
    · exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd he)
    all_goals exact hij.ne (congrArg Prod.fst he)
  calc
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, crossSign (e (i,0)) (e (i,1)) (e (j,0)) (e (j,1))) =
      ∏ i : Fin n, ∏ j : Fin n,
        if i < j ∧ Interleaves (e (i,0)) (e (i,1)) (e (j,0)) (e (j,1)) then -1 else 1 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hIoi : Finset.Ioi i =
          (Finset.univ : Finset (Fin n)).filter (i < ·) := by ext; simp
      rw [hIoi, Finset.prod_filter]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases h : i < j
      · simp [h, hcross i j h]
      · simp [h]
    _ = (-1) ^ (crossingPairs e).card := by
      rw [← Fintype.prod_prod_type', ← Finset.prod_filter]
      simp [crossingPairs]

def flippedPairs {n : ℕ} (e : Fin n × Fin 2 ≃ Fin (n*2)) : Finset (Fin n) :=
  Finset.univ.filter fun i => e (i,1) < e (i,0)

theorem pairedSign_counts {n : ℕ} (e : Fin n × Fin 2 ≃ Fin (n*2)) :
    pairedSign e = (-1) ^ ((flippedPairs e).card + (crossingPairs e).card) := by
  rw [pairedSign_crossings, pow_add]
  congr 1
  have h (i : Fin n) : e (i,0) < e (i,1) ↔ ¬ e (i,1) < e (i,0) := by
    have hne : e (i,0) ≠ e (i,1) := fun he =>
      (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd (e.injective he))
    exact ⟨fun hlt => hlt.not_gt, fun hn => lt_of_le_of_ne (le_of_not_gt hn) hne⟩
  simp_rw [cmpSign, h, ite_not]
  rw [← Finset.prod_filter]
  simp [flippedPairs]

end Kasteleyn222565


namespace LahTriomino

open OMA.S_mo_222565

def fine (C : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (C ×ˢ (Finset.univ : Finset (Bool × Bool))).image
    (fun c => (2*c.1.1 + c.2.1.toNat, 2*c.1.2 + c.2.2.toNat))

def coarseI (n : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range (3*n) ×ˢ Finset.range n

def coarseL (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (2*n) ×ˢ Finset.range n) ∪
    (Finset.range n ×ˢ Finset.Ico n (2*n))

theorem div_two_bit (x : ℕ) (p : Bool) : (2*x + p.toNat) / 2 = x := by
  cases p
  · change (2*x+0)/2 = x
    omega
  · change (2*x+1)/2 = x
    omega

theorem num_to_bits (x : ℕ) : 2 * (x / 2) + (x % 2 == 1).toNat = x := by
  by_cases h : x % 2 = 1
  · simp only [h, beq_self_eq_true]
    change 2*(x/2)+1 = x
    omega
  · have hz : x % 2 = 0 := by omega
    simp only [hz, show ((0:ℕ) == 1) = false by decide]
    change 2*(x/2)+0 = x
    omega

theorem fine_mem_iff {C : Finset (ℕ × ℕ)} {z : ℕ × ℕ} :
    z ∈ fine C ↔ (z.1 / 2, z.2 / 2) ∈ C := by
  simp only [fine, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨⟨⟨x,y⟩,⟨a,b⟩⟩, h, rfl⟩
    simpa only [div_two_bit] using h
  · intro h
    refine ⟨((z.1/2, z.2/2), (z.1 % 2 == 1, z.2 % 2 == 1)), h, ?_⟩
    simp only [num_to_bits]

theorem fine_coarseI (n : ℕ) : fine (coarseI n) = IShape n := by
  ext z
  simp only [fine_mem_iff, coarseI, IShape, Finset.mem_product, Finset.mem_range]
  omega

theorem fine_coarseL (n : ℕ) : fine (coarseL n) = LShape n := by
  ext z
  simp only [fine_mem_iff, coarseL, LShape, Finset.mem_union, Finset.mem_product, Finset.mem_range,
    Finset.mem_Ico]
  omega

def pCell (C : Finset (ℕ × ℕ)) (p q : Bool) (c : C) : fine C :=
  ⟨(2*c.val.1 + p.toNat, 2*c.val.2 + q.toNat), by
    rw [fine_mem_iff]
    simpa only [div_two_bit, Prod.eta] using c.property⟩

def white (C : Finset (ℕ × ℕ)) : C ⊕ C → fine C
  | .inl c => pCell C true false c
  | .inr c => pCell C false true c

def black (C : Finset (ℕ × ℕ)) : C ⊕ C → fine C
  | .inl c => pCell C false false c
  | .inr c => pCell C true true c

def skewWeight (c d : ℕ × ℕ) : ℝ :=
  if c.2 = d.2 ∧ c.1 + 1 = d.1 then 1 else
  if c.2 = d.2 ∧ d.1 + 1 = c.1 then -1 else
  if c.1 = d.1 ∧ c.2 + 1 = d.2 then (if c.1 % 2 = 0 then 1 else -1) else
  if c.1 = d.1 ∧ d.2 + 1 = c.2 then -(if c.1 % 2 = 0 then 1 else -1) else
  0

def skewBoard (C : Finset (ℕ × ℕ)) : Matrix (C ⊕ C) (C ⊕ C) ℝ :=
  fun w b => skewWeight (white C w).val (black C b).val

noncomputable def black_white_equiv (C : Finset (ℕ × ℕ)) :
    (C ⊕ C) ⊕ (C ⊕ C) ≃ fine C := by
  let f : (C ⊕ C) ⊕ (C ⊕ C) → fine C := Sum.elim (white C) (black C)
  have parity : ∀ (x : ℕ) (p : Bool), (2*x+p.toNat)%2 = p.toNat := by
    intro x p
    cases p
    · change (2*x+0)%2 = 0
      omega
    · change (2*x+1)%2 = 1
      omega
  have bit_cell {c d : C} {p q r s : Bool}
      (h : pCell C p q c = pCell C r s d) :
      p = r ∧ q = s ∧ c = d := by
    have h₁ := congrArg (fun x : fine C => x.val.1) h
    have h₂ := congrArg (fun x : fine C => x.val.2) h
    change 2*c.val.1+p.toNat = 2*d.val.1+r.toNat at h₁
    change 2*c.val.2+q.toNat = 2*d.val.2+s.toNat at h₂
    have h₁b := congrArg (fun x : ℕ => x % 2) h₁
    have h₂b := congrArg (fun x : ℕ => x % 2) h₂
    simp only [parity] at h₁b h₂b
    have h₁c := congrArg (fun x : ℕ => x / 2) h₁
    have h₂c := congrArg (fun x : ℕ => x / 2) h₂
    simp only [div_two_bit] at h₁c h₂c
    exact ⟨by cases p <;> cases r <;> simp_all [Bool.toNat],
      by cases q <;> cases s <;> simp_all [Bool.toNat],
      Subtype.ext (Prod.ext h₁c h₂c)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    rcases a with (a | a) | (a | a) <;> rcases b with (b | b) | (b | b) <;>
      first
      | obtain ⟨-, -, rfl⟩ := bit_cell h
        rfl
      | obtain ⟨h₁, h₂, -⟩ := bit_cell h
        contradiction
  · intro z
    let c : C := ⟨(z.val.1 / 2, z.val.2 / 2), fine_mem_iff.mp z.property⟩
    have h : pCell C (z.val.1 % 2 == 1) (z.val.2 % 2 == 1) c = z := by
      apply Subtype.ext
      change (2*(z.val.1 / 2)+(z.val.1 % 2 == 1).toNat,
        2*(z.val.2 / 2)+(z.val.2 % 2 == 1).toNat) = z.val
      simp only [num_to_bits, Prod.eta]
    by_cases hx : (z.val.1 % 2 == 1) = true <;>
      by_cases hy : (z.val.2 % 2 == 1) = true
    · exact ⟨.inr (.inr c), by simpa only [hx,hy,f,white,black,Sum.elim_inl,Sum.elim_inr] using h⟩
    · simp only [Bool.not_eq_true] at hy
      exact ⟨.inl (.inl c), by simpa only [hx,hy,f,white,black,Sum.elim_inl,Sum.elim_inr] using h⟩
    · simp only [Bool.not_eq_true] at hx
      exact ⟨.inl (.inr c), by simpa only [hx,hy,f,white,black,Sum.elim_inl,Sum.elim_inr] using h⟩
    · simp only [Bool.not_eq_true] at hx hy
      exact ⟨.inr (.inl c), by simpa only [hx,hy,f,white,black,Sum.elim_inl,Sum.elim_inr] using h⟩

end LahTriomino


namespace LahTriomino
open OMA.S_mo_222565

theorem adj_comm {x y : ℕ × ℕ} : Adj x y ↔ Adj y x := by
  unfold Adj
  constructor <;> intro h <;> rcases h with ⟨h,h' | h'⟩ | ⟨h,h' | h'⟩ <;> aesop

theorem white_white_nonadj {C : Finset (ℕ × ℕ)} (w z : C ⊕ C) :
    ¬ Adj (white C w).val (white C z).val := by
  rcases w with w | w <;> rcases z with z | z <;>
    simp only [white, pCell, Bool.toNat_false, Bool.toNat_true, Adj] <;> omega

theorem black_black_nonadj {C : Finset (ℕ × ℕ)} (w z : C ⊕ C) :
    ¬ Adj (black C w).val (black C z).val := by
  rcases w with w | w <;> rcases z with z | z <;>
    simp only [black, pCell, Bool.toNat_false, Bool.toNat_true, Adj] <;> omega

@[simp] theorem bw_inl {C : Finset (ℕ × ℕ)} (w : C ⊕ C) :
    black_white_equiv C (.inl w) = white C w := rfl
@[simp] theorem bw_inr {C : Finset (ℕ × ℕ)} (w : C ⊕ C) :
    black_white_equiv C (.inr w) = black C w := rfl

def DominoPerm (C : Finset (ℕ × ℕ)) :=
  {e : Equiv.Perm (C ⊕ C) // ∀ w, Adj (black C (e w)).val (white C w).val}

def SwapTiling (C : Finset (ℕ × ℕ)) :=
  {f : ((C ⊕ C) ⊕ (C ⊕ C)) → ((C ⊕ C) ⊕ (C ⊕ C)) //
    ∀ z, Adj (black_white_equiv C (f z)).val (black_white_equiv C z).val ∧ f (f z) = z}

noncomputable def tilingCongr (C : Finset (ℕ × ℕ)) :
    Tilings (fine C) ≃ SwapTiling C := by
  let e := black_white_equiv C
  refine
    { toFun := fun f => ⟨fun z => e.symm (f.val (e z)), ?_⟩
      invFun := fun f => ⟨fun z => e (f.val (e.symm z)), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro z
    change Adj (e (e.symm (f.val (e z)))).val (e z).val ∧ _
    simp only [Equiv.apply_symm_apply]
    exact ⟨(f.property (e z)).1, by rw [(f.property (e z)).2, e.symm_apply_apply]⟩
  · intro z
    change Adj (e (f.val (e.symm z))).val z.val ∧
      e (f.val (e.symm (e (f.val (e.symm z))))) = z
    simp only [Equiv.symm_apply_apply]
    exact ⟨by
      have hh := (f.property (e.symm z)).1
      change Adj (e (f.val (e.symm z))).val (e (e.symm z)).val at hh
      simpa only [Equiv.apply_symm_apply] using hh,
      by rw [(f.property (e.symm z)).2, e.apply_symm_apply]⟩
  · intro f
    apply Subtype.ext
    funext z
    simp only [Equiv.apply_symm_apply]
  · intro f
    apply Subtype.ext
    funext z
    simp only [Equiv.symm_apply_apply]

theorem swap_white {C : Finset (ℕ × ℕ)} (f : SwapTiling C) (w : C ⊕ C) :
    ∃ b : C ⊕ C, f.val (.inl w) = .inr b := by
  cases h : f.val (.inl w) with
  | inl z =>
      have h' := (f.property (.inl w)).1
      rw [h, bw_inl, bw_inl] at h'
      exact False.elim (white_white_nonadj z w h')
  | inr b => exact ⟨b, rfl⟩

theorem swap_black {C : Finset (ℕ × ℕ)} (f : SwapTiling C) (b : C ⊕ C) :
    ∃ w : C ⊕ C, f.val (.inr b) = .inl w := by
  cases h : f.val (.inr b) with
  | inl w => exact ⟨w, rfl⟩
  | inr z =>
      have h' := (f.property (.inr b)).1
      rw [h, bw_inr, bw_inr] at h'
      exact False.elim (black_black_nonadj z b h')

noncomputable def asPerm {C : Finset (ℕ × ℕ)} (f : SwapTiling C) :
    Equiv.Perm (C ⊕ C) where
  toFun w := (swap_white f w).choose
  invFun b := (swap_black f b).choose
  left_inv w := by
    apply Sum.inl.inj
    change Sum.inl (swap_black f ((swap_white f w).choose)).choose = .inl w
    rw [← (swap_black f ((swap_white f w).choose)).choose_spec,
      ← (swap_white f w).choose_spec, (f.property _).2]
  right_inv b := by
    apply Sum.inr.inj
    change Sum.inr (swap_white f ((swap_black f b).choose)).choose = .inr b
    rw [← (swap_white f ((swap_black f b).choose)).choose_spec,
      ← (swap_black f b).choose_spec, (f.property _).2]

noncomputable def swapEquivPerm (C : Finset (ℕ × ℕ)) : SwapTiling C ≃ DominoPerm C where
  toFun f := ⟨asPerm f, fun w => by
    have h := (f.property (.inl w)).1
    rw [(swap_white f w).choose_spec, bw_inl, bw_inr] at h
    exact h⟩
  invFun p := ⟨(fun z => z.elim (fun w => .inr (p.val w)) (fun b => .inl (p.val.symm b))), fun z => by
    cases z with
    | inl w => exact ⟨p.property w, by simp⟩
    | inr b =>
      constructor
      · exact adj_comm.mp (by simpa only [p.val.apply_symm_apply, bw_inl, bw_inr, Sum.elim_inr] using p.property (p.val.symm b))
      · simp⟩
  left_inv f := by
    apply Subtype.ext
    funext z
    cases z with
    | inl w => exact ((swap_white f w).choose_spec).symm
    | inr b => exact ((swap_black f b).choose_spec).symm
  right_inv p := by
    apply Subtype.ext
    ext w
    have h := (swap_white
      ⟨(fun z => z.elim (fun w => .inr (p.val w)) (fun b => .inl (p.val.symm b))), fun z => by
        cases z with
        | inl w => exact ⟨p.property w, by simp⟩
        | inr b =>
          constructor
          · exact adj_comm.mp (by simpa only [p.val.apply_symm_apply, bw_inl, bw_inr, Sum.elim_inr] using p.property (p.val.symm b))
          · simp⟩ w).choose_spec
    exact (Sum.inr.inj h).symm

noncomputable def tilingPermEquiv (C : Finset (ℕ × ℕ)) :
    Tilings (fine C) ≃ DominoPerm C :=
  (tilingCongr C).trans (swapEquivPerm C)

noncomputable def pairedTiling {C : Finset (ℕ × ℕ)} (p : DominoPerm C) : Tilings (fine C) :=
  (tilingPermEquiv C).symm p

@[simp] theorem pairedTiling_white {C : Finset (ℕ × ℕ)} (p : DominoPerm C) (w : C ⊕ C) :
    (pairedTiling p).val (white C w) = black C (p.val w) := by
  change (black_white_equiv C) (Sum.elim (fun w => .inr (p.val w)) (fun b => .inl (p.val.symm b))
    ((black_white_equiv C).symm (white C w))) = black C (p.val w)
  rw [← bw_inl, Equiv.symm_apply_apply, Sum.elim_inl, bw_inr]

@[simp] theorem pairedTiling_black {C : Finset (ℕ × ℕ)} (p : DominoPerm C) (b : C ⊕ C) :
    (pairedTiling p).val (black C b) = white C (p.val.symm b) := by
  change (black_white_equiv C) (Sum.elim (fun w => .inr (p.val w)) (fun b => .inl (p.val.symm b))
    ((black_white_equiv C).symm (black C b))) = white C (p.val.symm b)
  rw [← bw_inr, Equiv.symm_apply_apply, Sum.elim_inr, bw_inl]

end LahTriomino


namespace LahTriomino
noncomputable section
open Matrix OMA.S_mo_222565

theorem skewWeight_zero_iff {u v : ℕ × ℕ} :
    skewWeight u v = 0 ↔ ¬ Adj v u := by
  unfold skewWeight Adj
  split_ifs <;> simp_all

theorem det_skew_const {C : Finset (ℕ × ℕ)} {eps : ℝ}
    (heps : |eps| = 1)
    (hsign : ∀ p : DominoPerm C,
      (↑↑(Equiv.Perm.sign p.val) : ℝ) * ∏ w, skewBoard C w (p.val w) = eps) :
    |(skewBoard C).det| = (numTilings (fine C) : ℝ) := by
  classical
  let Q : Equiv.Perm (C ⊕ C) → Prop := fun e =>
    ∀ w, Adj (black C (e w)).val (white C w).val
  let f : Equiv.Perm (C ⊕ C) → ℝ := fun e =>
    (↑↑(Equiv.Perm.sign e) : ℝ) * ∏ w, skewBoard C w (e w)
  have hdet : (skewBoard C).det = ∑ e, f e := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  have hf (e : Equiv.Perm (C ⊕ C)) : f e = if Q e then eps else 0 := by
    by_cases h : Q e
    · rw [if_pos h]
      exact hsign ⟨e,h⟩
    · rw [if_neg h]
      dsimp only [f]
      have h' : ∃ w, ¬ Adj (black C (e w)).val (white C w).val := by
        simpa only [Q, not_forall] using h
      obtain ⟨w, hw⟩ := h'
      have h0 : skewBoard C w (e w) = 0 := skewWeight_zero_iff.mpr hw
      rw [Finset.prod_eq_zero (Finset.mem_univ w) h0, mul_zero]
  let _ : Fintype (DominoPerm C) := inferInstanceAs (Fintype {e // Q e})
  have hcard : numTilings (fine C) = (Finset.univ.filter Q).card := by
    rw [numTilings, Nat.card_congr (tilingPermEquiv C), Nat.card_eq_fintype_card]
    exact Fintype.card_subtype Q
  rw [hdet, hcard]
  simp_rw [hf]
  rw [← Finset.sum_filter Q (fun _ => eps), Finset.sum_const, nsmul_eq_mul, abs_mul, heps,
    mul_one, Nat.abs_cast]

end
end LahTriomino


namespace LahTriomino
open OMA.S_mo_222565

abbrev pairIdx (C : Finset (ℕ × ℕ)) := Fintype.card (C ⊕ C)

def RowCell (C : Finset (ℕ × ℕ)) := (fine C : Type)

def toRowCell (C : Finset (ℕ × ℕ)) : fine C ≃ RowCell C := Equiv.refl _

instance (C : Finset (ℕ × ℕ)) : Fintype (RowCell C) :=
  Fintype.ofEquiv (fine C) (toRowCell C)

instance (C : Finset (ℕ × ℕ)) : LinearOrder (RowCell C) :=
  LinearOrder.lift' (fun u : RowCell C => (toLex ((toRowCell C).symm u).val.swap : ℕ ×ₗ ℕ))
    (fun _ _ he => (toRowCell C).symm.injective (Subtype.ext (Prod.swap_injective (congrArg ofLex he))))

theorem card_fine (C : Finset (ℕ × ℕ)) :
    Fintype.card (fine C) = pairIdx C * 2 := by
  have h := Fintype.card_congr (black_white_equiv C)
  rw [← h, Fintype.card_sum, Nat.mul_two]

theorem card_rowCell (C : Finset (ℕ × ℕ)) :
    Fintype.card (RowCell C) = pairIdx C * 2 :=
  (Fintype.card_congr (toRowCell C)).symm.trans (card_fine C)

noncomputable def pairOrder (C : Finset (ℕ × ℕ)) : fine C ≃ Fin (pairIdx C * 2) :=
  (toRowCell C).trans (Fintype.orderIsoFinOfCardEq (RowCell C) (card_rowCell C)).symm.toEquiv

theorem pairOrder_lt_iff {C : Finset (ℕ × ℕ)} (a b : fine C) :
    pairOrder C a < pairOrder C b ↔
    a.val.2 < b.val.2 ∨ (a.val.2 = b.val.2 ∧ a.val.1 < b.val.1) := by
  change (Fintype.orderIsoFinOfCardEq (RowCell C) (card_rowCell C)).symm (toRowCell C a) <
    (Fintype.orderIsoFinOfCardEq (RowCell C) (card_rowCell C)).symm (toRowCell C b) ↔ _
  rw [OrderIso.lt_iff_lt]
  change Prod.Lex (· < ·) (· < ·) a.val.swap b.val.swap ↔ _
  rw [Prod.lex_iff]
  rfl

noncomputable def whiteOrder (C : Finset (ℕ × ℕ)) : C ⊕ C ≃ Fin (pairIdx C) :=
  Fintype.equivFin _

def pairSum (α : Type*) : (α × Fin 2) ≃ α ⊕ α where
  toFun p := if p.2 = 0 then .inl p.1 else .inr p.1
  invFun s := s.elim (fun a => (a,0)) (fun a => (a,1))
  left_inv := by
    intro p
    rcases p with ⟨a,i⟩
    fin_cases i <;> simp
  right_inv := by intro s; cases s <;> simp

@[simp] theorem pairSum_zero {α : Type*} (a : α) : pairSum α (a,0) = .inl a := by simp [pairSum]
@[simp] theorem pairSum_one {α : Type*} (a : α) : pairSum α (a,1) = .inr a := by simp [pairSum]

noncomputable def pairingBase (C : Finset (ℕ × ℕ)) : Fin (pairIdx C) × Fin 2 ≃ Fin (pairIdx C*2) :=
  (((Equiv.prodCongr (whiteOrder C).symm (Equiv.refl _)).trans (pairSum _)).trans
    (black_white_equiv C)).trans (pairOrder C)

noncomputable def permWhite {C : Finset (ℕ × ℕ)} (p : Equiv.Perm (C ⊕ C)) :
    Equiv.Perm (Fin (pairIdx C)) :=
  Equiv.permCongr (whiteOrder C) p

noncomputable def pairing (C : Finset (ℕ × ℕ)) (p : Equiv.Perm (C ⊕ C)) :
    Fin (pairIdx C) × Fin 2 ≃ Fin (pairIdx C*2) :=
  (Kasteleyn222565.pairLift (permWhite p)).trans (pairingBase C)

@[simp] theorem pairing_zero {C : Finset (ℕ × ℕ)} (p : Equiv.Perm (C ⊕ C))
    (i : Fin (pairIdx C)) :
    pairing C p (i,0) = pairOrder C (white C ((whiteOrder C).symm i)) := by
  simp only [pairing, Equiv.trans_apply, Kasteleyn222565.pairLift_zero, pairingBase,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, pairSum_zero, bw_inl]

@[simp] theorem pairing_one {C : Finset (ℕ × ℕ)} (p : Equiv.Perm (C ⊕ C))
    (i : Fin (pairIdx C)) :
    pairing C p (i,1) = pairOrder C (black C (p ((whiteOrder C).symm i))) := by
  simp only [pairing, Equiv.trans_apply, Kasteleyn222565.pairLift_one, pairingBase,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, pairSum_one, bw_inr, permWhite,
    Equiv.permCongr_apply, Equiv.symm_apply_apply]

end LahTriomino


namespace LahTriomino
open Matrix OMA.S_mo_222565 Kasteleyn222565
noncomputable section

def castUnit : ℤˣ →* ℝ := (Int.castRingHom ℝ).toMonoidHom.comp (Units.coeHom ℤ)

@[simp] theorem castUnit_apply (u : ℤˣ) : castUnit u = (↑↑u : ℝ) := rfl
@[simp] theorem castUnit_neg_one : castUnit (-1) = -1 := by
  simp

theorem abs_castUnit (u : ℤˣ) : |castUnit u| = 1 := by
  rcases Int.units_eq_one_or u with (rfl | rfl) <;> simp

theorem castUnit_mul_self (u : ℤˣ) : castUnit u * castUnit u = 1 := by
  rcases Int.units_eq_one_or u with (rfl | rfl) <;> simp

def edgePower {C : Finset (ℕ × ℕ)} (a b : fine C) : ℕ :=
  if a.val.2 = b.val.2 then 0 else a.val.1

def edgeExp (C : Finset (ℕ × ℕ)) (p : Equiv.Perm (C ⊕ C)) : ℕ :=
  ∑ w, edgePower (white C w) (black C (p w))

private theorem sign_x (x : ℕ) : (if x % 2 = 0 then 1 else -1 : ℝ) = (-1)^x := by
  rw [neg_one_pow_eq_pow_mod_two]
  by_cases h : x % 2 = 0
  · simp [h]
  · have h' : x % 2 = 1 := by omega
    simp [h']

theorem skew_edge_factor {C : Finset (ℕ × ℕ)} (a b : fine C)
    (h : Adj a.val b.val) :
    skewWeight a.val b.val =
      castUnit (cmpSign (pairOrder C a) (pairOrder C b)) * (-1)^edgePower a b := by
  rcases h with ⟨hx,hy | hy⟩ | ⟨hy,hx | hx⟩
  · have h₁ : ¬(a.val.2=b.val.2) := by omega
    have h₂ : pairOrder C a < pairOrder C b := (pairOrder_lt_iff a b).mpr (Or.inl (by omega))
    simp [skewWeight, edgePower, h₁, hx, hy, cmpSign, h₂, sign_x]
  · have h₁ : ¬(a.val.2=b.val.2) := by omega
    have h₂ : ¬(pairOrder C a < pairOrder C b) := by rw [pairOrder_lt_iff]; omega
    have h₃ : ¬(a.val.2+1=b.val.2) := by omega
    simp [skewWeight, edgePower, h₁, hx, hy, h₃, cmpSign, h₂, sign_x]
  · have h₂ : pairOrder C a < pairOrder C b := (pairOrder_lt_iff a b).mpr (Or.inr ⟨hy,by omega⟩)
    simp [skewWeight, edgePower, hx, hy, cmpSign, h₂]
  · have h₂ : ¬(pairOrder C a < pairOrder C b) := by rw [pairOrder_lt_iff]; omega
    have h₃ : ¬(a.val.1+1=b.val.1) := by omega
    simp [skewWeight, edgePower, hx, hy, h₃, cmpSign, h₂]

theorem skew_prod_factor {C : Finset (ℕ × ℕ)} (p : DominoPerm C) :
    (∏ w, skewBoard C w (p.val w)) =
      (∏ i : Fin (pairIdx C), castUnit (cmpSign (pairing C p.val (i,0))
        (pairing C p.val (i,1)))) * (-1)^edgeExp C p.val := by
  have hprod : (∏ w, skewBoard C w (p.val w)) =
      ∏ w, castUnit (cmpSign (pairOrder C (white C w))
          (pairOrder C (black C (p.val w)))) * (-1)^edgePower (white C w) (black C (p.val w)) := by
    apply Finset.prod_congr rfl
    intro w _
    exact skew_edge_factor _ _ (adj_comm.mp (p.property w))
  rw [hprod, Finset.prod_mul_distrib, edgeExp, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  apply Fintype.prod_equiv (whiteOrder C) _ _
  intro w
  simp

theorem det_skew_of_cross {C : Finset (ℕ × ℕ)}
    (hc : ∀ p : DominoPerm C, (crossingPairs (pairing C p.val)).card % 2 = edgeExp C p.val % 2) :
    |(skewBoard C).det| = (numTilings (fine C) : ℝ) := by
  apply det_skew_const (eps := castUnit (pairedSign (pairingBase C))) (abs_castUnit _)
  intro p
  have he : (-1 : ℝ)^edgeExp C p.val = (-1)^(crossingPairs (pairing C p.val)).card := by
    rw [neg_one_pow_eq_pow_mod_two (edgeExp C p.val),
      neg_one_pow_eq_pow_mod_two ((crossingPairs (pairing C p.val)).card), hc p]
  have h₁ := congrArg castUnit (pairedSign_crossings (pairing C p.val))
  have h₂ := congrArg castUnit (pairedSign_perm_second (pairingBase C) (permWhite p.val))
  simp only [map_mul, map_prod, map_pow, castUnit_neg_one] at h₁ h₂
  change castUnit (pairedSign (pairing C p.val)) =
     castUnit (Equiv.Perm.sign (permWhite p.val)) * castUnit (pairedSign (pairingBase C)) at h₂
  have hs : Equiv.Perm.sign (permWhite p.val) = Equiv.Perm.sign p.val := by
    simp [permWhite]
  rw [hs] at h₂
  rw [skew_prod_factor p, he, ← h₁, h₂, ← castUnit_apply, ← mul_assoc,
    castUnit_mul_self, one_mul]

end
end LahTriomino


namespace LahTriomino
open OMA.S_mo_222565

theorem fine_left_closed {C : Finset (ℕ × ℕ)}
    (hC : ∀ ⦃v⦄, v ∈ C → ∀ ⦃u⦄, u.1 ≤ v.1 → u.2 ≤ v.2 → u ∈ C)
    (e : fine C) (x : ℕ) (hx : x < e.val.1) : (x,e.val.2) ∈ fine C := by
  rw [fine_mem_iff]
  exact hC (fine_mem_iff.mp e.property) (Nat.div_le_div_right hx.le) le_rfl

theorem edgeExp_verticalSum {C : Finset (ℕ × ℕ)} (p : DominoPerm C) :
    edgeExp C p.val =
      ∑ a : fine C, if ((pairedTiling p).val a).val.2 = a.val.2+1 then a.val.1 else 0 := by
  let F : fine C → ℕ := fun a => if ((pairedTiling p).val a).val.2 = a.val.2+1 then a.val.1 else 0
  change edgeExp C p.val = ∑ a, F a
  have hsum : (∑ a : fine C, F a) = (∑ w : C ⊕ C, F (white C w)) + ∑ b : C ⊕ C, F (black C b) := by
    calc
      _ = ∑ z : (C ⊕ C) ⊕ (C ⊕ C), F (black_white_equiv C z) :=
        (Fintype.sum_equiv (black_white_equiv C) _ _ (fun _ => rfl)).symm
      _ = _ := by rw [Fintype.sum_sum_type]; simp only [bw_inl,bw_inr]
  have hb : (∑ b : C ⊕ C, F (black C b)) = ∑ w : C ⊕ C, F (black C (p.val w)) := by
    apply Eq.symm
    exact Fintype.sum_equiv p.val _ _ (fun _ => rfl)
  rw [hsum, hb, ← Finset.sum_add_distrib, edgeExp]
  apply Finset.sum_congr rfl
  intro w _
  unfold edgePower
  dsimp only [F]
  rw [pairedTiling_white, pairedTiling_black, Equiv.symm_apply_apply]
  rcases p.property w with ⟨hx,hy | hy⟩ | ⟨hy,hx | hx⟩
  · have hne : ¬ ((white C w).val.2 = (black C (p.val w)).val.2) := by omega
    have hne' : ¬ ((black C (p.val w)).val.2 = (white C w).val.2 + 1) := by omega
    simp [hne, hne', hy, hx]
  · have hne : ¬ ((white C w).val.2 = (black C (p.val w)).val.2) := by omega
    have hne' : ¬ ((white C w).val.2 = (black C (p.val w)).val.2 + 1) := by omega
    simp [hne, hne', hy]
  · simp [hy]
  · simp [hy]

end LahTriomino

namespace Domino222565

open OMA.S_mo_222565

abbrev Cell := ℕ × ℕ
abbrev BoardCell (R : Finset Cell) := {c : Cell // c ∈ R}

variable {R : Finset Cell} (f : BoardCell R → BoardCell R)

def rowLeft (d : BoardCell R) : Finset (BoardCell R) :=
  R.attach.filter fun c => c.val.2 = d.val.2 ∧ c.val.1 < d.val.1

def horizontal (d : BoardCell R) : Finset (BoardCell R) :=
  (rowLeft d).filter fun c => (f c).val.2 = c.val.2

def vertical (d : BoardCell R) : Finset (BoardCell R) :=
  (rowLeft d).filter fun c => (f c).val.2 ≠ c.val.2

theorem rowLeft_card (d : BoardCell R)
    (closed : ∀ (e : BoardCell R) (x : ℕ), x < e.val.1 → (x,e.val.2) ∈ R) :
    (rowLeft d).card = d.val.1 := by
  rw [← Finset.card_range d.val.1]
  apply Finset.card_bij (fun c _ => c.val.1)
  · intro c hc
    have hc' := (Finset.mem_filter.mp hc).2
    exact Finset.mem_range.mpr hc'.2
  · intro c hc e he h
    have hc' := (Finset.mem_filter.mp hc).2
    have he' := (Finset.mem_filter.mp he).2
    exact Subtype.ext (Prod.ext h (hc'.1.trans he'.1.symm))
  · intro x hx
    have h := Finset.mem_range.mp hx
    exact ⟨⟨(x,d.val.2), closed d x h⟩, by simp [rowLeft, h], rfl⟩

private theorem horizontal_closed (d : BoardCell R)
    (hinv : Function.Involutive f) (hadj : ∀ c, Adj (f c).val c.val)
    (hd : (f d).val.2 ≠ d.val.2) {c : BoardCell R}
    (hc : c ∈ horizontal f d) : f c ∈ horizontal f d := by
  have hc0 := Finset.mem_filter.mp hc
  have hc1 := (Finset.mem_filter.mp hc0.1).2
  have hcoord : (f c).val.1 ≤ c.val.1 + 1 := by
    rcases hadj c with (h | h)
    · omega
    · omega
  have hn : (f c).val.1 ≠ d.val.1 := by
    intro heq
    have hcfd : f c = d := Subtype.ext (Prod.ext heq (hc0.2.trans hc1.1))
    have hfd : f d = c := by rw [← hcfd, hinv]
    exact hd (by rw [hfd, hc1.1])
  have h₁ : (f c).val.1 < d.val.1 := by omega
  have h₂ : (f c).val.2 = d.val.2 := hc0.2.trans hc1.1
  rw [horizontal, Finset.mem_filter]
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h₂, h₁⟩,
    by rw [hinv]; exact hc0.2.symm⟩

private theorem horizontal_x_ne (d : BoardCell R)
    (hadj : ∀ c, Adj (f c).val c.val) {c : BoardCell R}
    (hc : c ∈ horizontal f d) : c.val.1 ≠ (f c).val.1 := by
  have hEq := (Finset.mem_filter.mp hc).2
  rcases hadj c with (h | h) <;> omega

theorem horizontal_even (d : BoardCell R)
    (hinv : Function.Involutive f) (hadj : ∀ c, Adj (f c).val c.val)
    (hd : (f d).val.2 ≠ d.val.2) :
    Even (horizontal f d).card := by
  classical
  let S := horizontal f d
  let A := S.filter fun c => c.val.1 < (f c).val.1
  let B := S.filter fun c => ¬ c.val.1 < (f c).val.1
  have hdvd : A.card = B.card := by
    apply Finset.card_bij (fun c _ => f c)
    · intro c hc
      have s := Finset.mem_filter.mp hc
      refine Finset.mem_filter.mpr ⟨horizontal_closed f d hinv hadj hd s.1, ?_⟩
      rw [hinv]
      exact not_lt_of_ge s.2.le
    · intro c hc e he heq
      exact hinv.injective heq
    · intro c hc
      have s := Finset.mem_filter.mp hc
      have hgt : (f c).val.1 < c.val.1 := lt_of_le_of_ne (le_of_not_gt s.2)
        (horizontal_x_ne f d hadj s.1).symm
      refine ⟨f c, Finset.mem_filter.mpr ⟨horizontal_closed f d hinv hadj hd s.1, ?_⟩,
        hinv c⟩
      rwa [hinv]
  refine ⟨A.card, ?_⟩
  change S.card = A.card + A.card
  have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun c => c.val.1 < (f c).val.1)
  change A.card + B.card = S.card at h
  omega

theorem vertical_parity (d : BoardCell R)
    (closed : ∀ (e : BoardCell R) (x : ℕ), x < e.val.1 → (x,e.val.2) ∈ R)
    (hinv : Function.Involutive f) (hadj : ∀ c, Adj (f c).val c.val)
    (hd : (f d).val.2 ≠ d.val.2) :
    (vertical f d).card % 2 = d.val.1 % 2 := by
  obtain ⟨k, hk⟩ := horizontal_even f d hinv hadj hd
  have h := Finset.card_filter_add_card_filter_not (s := rowLeft d)
    (p := fun c => (f c).val.2 = c.val.2)
  change (horizontal f d).card + (vertical f d).card = (rowLeft d).card at h
  rw [rowLeft_card d closed, hk] at h
  omega


def before (a b : BoardCell R) : Prop :=
  a.val.2 < b.val.2 ∨ (a.val.2 = b.val.2 ∧ a.val.1 < b.val.1)

instance (a b : BoardCell R) : Decidable (before a b) := by
  unfold before
  infer_instance

def starts : Finset (BoardCell R) :=
  R.attach.filter fun x => before x (f x)

def vStarts : Finset (BoardCell R) :=
  R.attach.filter fun x => (f x).val.2 = x.val.2 + 1

def crossOriented (a b : BoardCell R) : Prop :=
  before a b ∧ before b (f a) ∧ before (f a) (f b)

instance (a b : BoardCell R) : Decidable (crossOriented f a b) := by
  unfold crossOriented
  infer_instance

private theorem vertical_coords {c : BoardCell R} (ha : Adj (f c).val c.val)
    (hc : (f c).val.2 ≠ c.val.2) :
    (f c).val.1 = c.val.1 ∧
    ((f c).val.2 = c.val.2 + 1 ∨ c.val.2 = (f c).val.2 + 1) := by
  rcases ha with (h | h) <;> omega

private theorem directed_adj {c : BoardCell R} (ha : Adj (f c).val c.val)
    (hc : before c (f c)) :
    ((f c).val.2 = c.val.2 ∧ (f c).val.1 = c.val.1+1) ∨
    ((f c).val.2 = c.val.2+1 ∧ (f c).val.1 = c.val.1) := by
  unfold before at hc
  rcases ha with (h | h) <;> omega

theorem cross_geometry {a b : BoardCell R} (haa : Adj (f a).val a.val)
    (hab : Adj (f b).val b.val) (ha : before a (f a)) (hb : before b (f b)) :
    crossOriented f a b ↔
    ((f a).val.2 = a.val.2+1 ∧ (f b).val.2 = b.val.2+1) ∧
    ((b.val.2 = a.val.2 ∧ a.val.1 < b.val.1) ∨
      (b.val.2 = a.val.2+1 ∧ b.val.1 < a.val.1)) := by
  rcases directed_adj f haa ha with (ha | ha) <;>
    rcases directed_adj f hab hb with (hb | hb) <;>
    unfold crossOriented before <;> omega

def assigned (a : BoardCell R) : Finset (BoardCell R) :=
  (vStarts f).filter fun b =>
    (b.val.2 = a.val.2 ∨ b.val.2 = a.val.2+1) ∧ b.val.1 < a.val.1

private def liftEnd (a b : BoardCell R) :=
  if b.val.2 = a.val.2 then f b else b

private def lowerEnd (b : BoardCell R) :=
  if b.val.2 < (f b).val.2 then b else f b

theorem assigned_card (a : BoardCell R)
    (hinv : Function.Involutive f) (hadj : ∀ c, Adj (f c).val c.val)
    (ha : (f a).val.2 = a.val.2+1) :
    (assigned f a).card = (vertical f (f a)).card := by
  have hax : (f a).val.1 = a.val.1 := (vertical_coords f (hadj a) (by omega)).1
  have hleftInv (b : BoardCell R) (hb : b ∈ assigned f a) :
      lowerEnd f (liftEnd f a b) = b := by
    have hbv : (f b).val.2 = b.val.2+1 :=
      (Finset.mem_filter.mp ((Finset.mem_filter.mp hb).1)).2
    unfold liftEnd
    split_ifs
    · unfold lowerEnd
      rw [hinv]
      rw [if_neg (by omega)]
    · unfold lowerEnd
      rw [if_pos (by omega)]
  apply Finset.card_bij (fun b _ => liftEnd f a b)
  · intro b hb
    have hb0 := Finset.mem_filter.mp hb
    have hbv : (f b).val.2 = b.val.2+1 := (Finset.mem_filter.mp hb0.1).2
    have hbx : (f b).val.1 = b.val.1 := (vertical_coords f (hadj b) (by omega)).1
    have hblt := hb0.2.2
    have hby := hb0.2.1
    unfold liftEnd
    split_ifs with h
    · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, ?_⟩
      · exact ⟨by omega, by omega⟩
      · rw [hinv]; omega
    · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, ?_⟩
      · exact ⟨by omega, by omega⟩
      · omega
  · intro b hb c hc heq
    rw [← hleftInv b hb, ← hleftInv c hc, heq]
  · intro c hc
    have hc0 := Finset.mem_filter.mp hc
    have hcr := (Finset.mem_filter.mp hc0.1).2
    obtain ⟨hcx, hcy | hcy⟩ := vertical_coords f (hadj c) hc0.2
    · refine ⟨c, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hcy⟩, ?_⟩
        exact ⟨Or.inr (by omega), by omega⟩
      · unfold liftEnd
        rw [if_neg (by omega)]
    · refine ⟨f c, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, ?_⟩
        · rw [hinv]
          exact hcy
        · exact ⟨Or.inl (by omega), by omega⟩
      · unfold liftEnd
        rw [if_pos (by omega), hinv]


def orderedCrosses : Finset (BoardCell R × BoardCell R) :=
  ((starts f) ×ˢ (starts f)).filter fun p => crossOriented f p.1 p.2

def assignedPairs : Finset (BoardCell R × BoardCell R) :=
  ((vStarts f) ×ˢ (vStarts f)).filter fun p =>
    (p.2.val.2 = p.1.val.2 ∨ p.2.val.2 = p.1.val.2+1) ∧ p.2.val.1 < p.1.val.1

private def flipSameRow (p : BoardCell R × BoardCell R) :=
  if p.1.val.2 = p.2.val.2 then p.swap else p

private theorem flipSameRow_inv : Function.Involutive
    (flipSameRow : BoardCell R × BoardCell R → _) := by
  rintro ⟨a,b⟩
  by_cases h : a.val.2 = b.val.2
  · simp [flipSameRow, h]
  · simp [flipSameRow, h]

private theorem assigned_mem_iff (p : BoardCell R × BoardCell R)
    (hadj : ∀ c, Adj (f c).val c.val) :
    p ∈ orderedCrosses f ↔ flipSameRow p ∈ assignedPairs f := by
  rcases p with ⟨a,b⟩
  constructor
  · intro h
    have hh := Finset.mem_filter.mp h
    have h1 := Finset.mem_product.mp hh.1
    have hA : before a (f a) := (Finset.mem_filter.mp h1.1).2
    have hB : before b (f b) := (Finset.mem_filter.mp h1.2).2
    obtain ⟨⟨ha, hb⟩, hh⟩ := (cross_geometry f (hadj a) (hadj b) hA hB).mp hh.2
    unfold flipSameRow
    rcases hh with (⟨he, hlt⟩ | ⟨he, hlt⟩)
    · rw [if_pos he.symm]
      simp [assignedPairs, vStarts, ha, hb, he, hlt]
    · have hne : a.val.2 ≠ b.val.2 := by omega
      rw [if_neg hne]
      simp [assignedPairs, vStarts, ha, hb, he, hlt]
  · intro h
    have hclass : ∀ x y : BoardCell R, (x,y) ∈ assignedPairs f →
        ((f x).val.2 = x.val.2+1 ∧ (f y).val.2 = y.val.2+1) ∧
          ((y.val.2 = x.val.2 ∨ y.val.2 = x.val.2+1) ∧ y.val.1 < x.val.1) := by
      intro x y h
      simp [assignedPairs, vStarts] at h
      exact h
    by_cases he : a.val.2 = b.val.2
    · have h' : (b,a) ∈ assignedPairs f := by simpa [flipSameRow, he] using h
      obtain ⟨⟨hb, ha⟩, _, hl⟩ := hclass b a h'
      have hA : before a (f a) := Or.inl (by omega)
      have hB : before b (f b) := Or.inl (by omega)
      have hc := (cross_geometry f (hadj a) (hadj b) hA hB).mpr
        ⟨⟨ha, hb⟩, Or.inl ⟨he.symm, hl⟩⟩
      simp [orderedCrosses, starts, hA, hB, hc]
    · have h' : (a,b) ∈ assignedPairs f := by simpa [flipSameRow, he] using h
      obtain ⟨⟨ha, hb⟩, hrow, hl⟩ := hclass a b h'
      have hA : before a (f a) := Or.inl (by omega)
      have hB : before b (f b) := Or.inl (by omega)
      have hc := (cross_geometry f (hadj a) (hadj b) hA hB).mpr
        ⟨⟨ha, hb⟩, Or.inr ⟨by omega, hl⟩⟩
      simp [orderedCrosses, starts, hA, hB, hc]

theorem orderedCrosses_card (hadj : ∀ c, Adj (f c).val c.val) :
    (orderedCrosses f).card = (assignedPairs f).card := by
  apply Finset.card_bij (fun p _ => flipSameRow p)
  · intro p hp
    exact (assigned_mem_iff f p hadj).mp hp
  · intro p hp q hq h
    exact flipSameRow_inv.injective h
  · intro p hp
    have h : flipSameRow (flipSameRow p) = p := flipSameRow_inv p
    exact ⟨flipSameRow p, (assigned_mem_iff f _ hadj).mpr (h.symm ▸ hp), h⟩

theorem assignedPairs_card :
    (assignedPairs f).card = ∑ p ∈ vStarts f, (assigned f p).card := by
  classical
  have hEq : assignedPairs f = (vStarts f).biUnion fun p =>
      (assigned f p).image fun q => (p,q) := by
    ext q
    rcases q with ⟨p,q⟩
    constructor
    · intro h
      have hh := Finset.mem_filter.mp h
      have hx := Finset.mem_product.mp hh.1
      exact Finset.mem_biUnion.mpr ⟨p, hx.1, Finset.mem_image.mpr
        ⟨q, Finset.mem_filter.mpr ⟨hx.2, hh.2⟩, rfl⟩⟩
    · intro h
      obtain ⟨a, ha, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨b, hb, h⟩ := Finset.mem_image.mp h
      cases h
      have hh := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hh.1⟩, hh.2⟩
  rw [hEq, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro p hp
    exact Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)
  · intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro z hz hzz
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hzz
    exact hpq ((congrArg Prod.fst heq).symm)

theorem orderedCrosses_parity
    (closed : ∀ (e : BoardCell R) (x : ℕ), x < e.val.1 → (x,e.val.2) ∈ R)
    (hinv : Function.Involutive f) (hadj : ∀ c, Adj (f c).val c.val) :
    (orderedCrosses f).card % 2 = (∑ p ∈ vStarts f, p.val.1) % 2 := by
  rw [orderedCrosses_card f hadj, assignedPairs_card f]
  have heq : ∀ p ∈ vStarts f, (assigned f p).card % 2 = p.val.1 % 2 := by
    intro p hp
    have hpy : (f p).val.2 = p.val.2+1 := (Finset.mem_filter.mp hp).2
    have hpx : (f p).val.1 = p.val.1 := (vertical_coords f (hadj p) (by omega)).1
    rw [assigned_card f p hinv hadj hpy, vertical_parity f (f p) closed hinv hadj
      (by rw [hinv]; omega), hpx]
  exact Nat.ModEq.sum heq

end Domino222565

namespace Domino222565

open Kasteleyn222565

variable {R : Finset Cell}
variable {n : ℕ} (f : BoardCell R → BoardCell R)
variable (rank : BoardCell R ≃ Fin (n*2)) (e : Fin n × Fin 2 ≃ Fin (n*2))

private def e0 (i : Fin n) : BoardCell R := rank.symm (e (i,0))
private def e1 (i : Fin n) : BoardCell R := rank.symm (e (i,1))

private def matchedStart (i : Fin n) : BoardCell R :=
  if e (i,0) < e (i,1) then e0 rank e i else e1 rank e i

private theorem matchedStart_rank (i : Fin n) :
    rank (matchedStart rank e i) = min (e (i,0)) (e (i,1)) := by
  unfold matchedStart
  split_ifs with h
  · simp [e0, min_eq_left h.le]
  · simp [e1, min_eq_right (le_of_not_gt h)]

private theorem matchedStart_other_rank (i : Fin n) (hinv : Function.Involutive f)
    (hpair : ∀ i, f (e0 rank e i) = e1 rank e i) :
    rank (f (matchedStart rank e i)) = max (e (i,0)) (e (i,1)) := by
  unfold matchedStart
  split_ifs with h
  · rw [hpair]
    simp [e1, max_eq_right h.le]
  · rw [← hpair, hinv]
    simp [e0, max_eq_left (le_of_not_gt h)]

private theorem matchedStart_inj : Function.Injective (matchedStart rank e) := by
  intro i j h
  unfold matchedStart at h
  split_ifs at h <;> simp only [e0, e1] at h <;>
    exact congrArg Prod.fst (e.injective (rank.symm.injective h))

private theorem matchedStart_mem (i : Fin n)
    (rowOrder : ∀ a b, before a b ↔ rank a < rank b)
    (hinv : Function.Involutive f) (hpair : ∀ i, f (e0 rank e i) = e1 rank e i) :
    matchedStart rank e i ∈ starts f := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (rowOrder _ _).mpr ?_⟩
  rw [matchedStart_rank, matchedStart_other_rank f rank e i hinv hpair]
  have hn : e (i,0) ≠ e (i,1) := by
    intro h
    have : (0:Fin 2) = 1 := congrArg Prod.snd (e.injective h)
    exact (by decide : (0:Fin 2) ≠ 1) this
  rcases lt_or_gt_of_ne hn with h | h
  · rwa [min_eq_left h.le, max_eq_right h.le]
  · rwa [min_eq_right h.le, max_eq_left h.le]

private theorem matchedStart_surj {a : BoardCell R}
    (ha : a ∈ starts f)
    (rowOrder : ∀ a b, before a b ↔ rank a < rank b)
    (hinv : Function.Involutive f) (hpair : ∀ i, f (e0 rank e i) = e1 rank e i) :
    ∃ i, matchedStart rank e i = a := by
  obtain ⟨⟨i,t⟩, hit⟩ := e.surjective (rank a)
  have hab : rank a < rank (f a) := (rowOrder _ _).mp ((Finset.mem_filter.mp ha).2)
  have htf : t = 0 ∨ t = 1 := by omega
  refine ⟨i, ?_⟩
  rcases htf with ht | ht
  · subst t
    have h0 : e0 rank e i = a := by simp [e0, hit]
    have hlt : e (i,0) < e (i,1) := by
      rw [← (show rank (e0 rank e i) = e (i,0) by simp [e0]),
        ← (show rank (e1 rank e i) = e (i,1) by simp [e1]), ← hpair, h0]
      exact hab
    simp [matchedStart, hlt, h0]
  · subst t
    have h1 : e1 rank e i = a := by simp [e1, hit]
    have h0 : f a = e0 rank e i := by rw [← h1, ← hpair, hinv]
    have hgt : e (i,1) < e (i,0) := calc
      _ = rank a := hit
      _ < rank (f a) := hab
      _ = _ := by simp [h0, e0]
    simp [matchedStart, not_lt_of_gt hgt, h1]

theorem crossingPairs_card_of_pairing
    (rowOrder : ∀ a b, before a b ↔ rank a < rank b)
    (hinv : Function.Involutive f)
    (hpair : ∀ i, f (rank.symm (e (i,0))) = rank.symm (e (i,1))) :
    (crossingPairs e).card = (orderedCrosses f).card := by
  let s := matchedStart rank e
  have hinj : Function.Injective s := matchedStart_inj rank e
  have hmem : ∀ i, s i ∈ starts f := fun i => matchedStart_mem f rank e i rowOrder hinv hpair
  have hsurj : ∀ a ∈ starts f, ∃ i, s i = a :=
    fun _ ha => matchedStart_surj f rank e ha rowOrder hinv hpair
  have hcross (i j : Fin n) : Interleaves (e (i,0)) (e (i,1)) (e (j,0)) (e (j,1)) ↔
      crossOriented f (s i) (s j) ∨ crossOriented f (s j) (s i) := by
    unfold Interleaves crossOriented
    simp_rw [rowOrder]
    simp_rw [s, matchedStart_rank, matchedStart_other_rank f rank e _ hinv hpair]
  have hbefore (a b : BoardCell R) (h : before a b) : ¬ before b a :=
    fun h' => ((rowOrder _ _).mp h).not_gt ((rowOrder _ _).mp h')
  let mapPair (p : Fin n × Fin n) : BoardCell R × BoardCell R :=
    if before (s p.1) (s p.2) then (s p.1,s p.2) else (s p.2,s p.1)
  apply Finset.card_bij (fun p _ => mapPair p)
  · rintro ⟨i,j⟩ hp
    have h := (hcross i j).mp (Finset.mem_filter.mp hp).2.2
    rcases h with h | h
    · simp [mapPair, h.1, orderedCrosses, hmem, h]
    · have hn := hbefore _ _ h.1
      simp [mapPair, hn, orderedCrosses, hmem, h]
  · rintro ⟨i,j⟩ hp ⟨a,b⟩ hq h
    have hij : i < j := (Finset.mem_filter.mp hp).2.1
    have hab : a < b := (Finset.mem_filter.mp hq).2.1
    unfold mapPair at h
    split_ifs at h <;>
      have h1 := hinj (congrArg Prod.fst h) <;>
      have h2 := hinj (congrArg Prod.snd h) <;>
      simp only [Prod.mk.injEq]
    all_goals
      dsimp at h1 h2
      constructor <;> omega
  · rintro ⟨a,b⟩ hp
    have hp' := Finset.mem_filter.mp hp
    have hp'' := Finset.mem_product.mp hp'.1
    have h := hp'.2
    obtain ⟨i, rfl⟩ := hsurj a hp''.1
    obtain ⟨j, rfl⟩ := hsurj b hp''.2
    rcases lt_trichotomy i j with hl | hl | hl
    · exact ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl,
        (hcross i j).mpr (Or.inl h)⟩, by simp [mapPair, h.1]⟩
    · subst j
      exfalso
      have hh := (rowOrder _ _).mp h.1
      exact lt_irrefl _ hh
    · exact ⟨(j,i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl,
        (hcross j i).mpr (Or.inr h)⟩, by simp [mapPair, hbefore _ _ h.1]⟩

end Domino222565


namespace Tri222565
open Matrix

theorem det_gram_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (ha : IsUnit A.det) (h : A * B = B * A) :
    (A * Aᵀ + B * Bᵀ).det = (Aᵀ * A + Bᵀ * B).det := by
  let C := A⁻¹ * B
  have hac : A * C = B := A.mul_nonsing_inv_cancel_left B ha
  have hca : C * A = B := by
    dsimp only [C]
    rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A ha, Matrix.one_mul]
  have hleft : A * Aᵀ + B * Bᵀ = A * (1 + C * Cᵀ) * Aᵀ := by
    calc
      A * Aᵀ + B * Bᵀ = A * Aᵀ + (A * C) * (A * C)ᵀ := by rw [hac]
      _ = _ := by rw [Matrix.transpose_mul, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
                  simp only [Matrix.mul_assoc]
  have hright : Aᵀ * A + Bᵀ * B = Aᵀ * (1 + Cᵀ * C) * A := by
    calc
      Aᵀ * A + Bᵀ * B = Aᵀ * A + (C * A)ᵀ * (C * A) := by rw [hca]
      _ = _ := by rw [Matrix.transpose_mul, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
                  simp only [Matrix.mul_assoc]
  rw [hleft, hright, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_one_add_mul_comm C Cᵀ]

def gramK {ι : Type*} (A B : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks Aᵀ B Bᵀ (-A)

theorem gramK_gram {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℝ) (h : A * B = B * A) :
    (gramK A B)ᵀ * gramK A B =
      Matrix.fromBlocks (A * Aᵀ + B * Bᵀ) 0 0 (Aᵀ * A + Bᵀ * B) := by
  rw [gramK, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  have ht := congrArg Matrix.transpose h
  simp only [Matrix.transpose_mul] at ht
  simp only [Matrix.transpose_transpose, Matrix.transpose_neg, Matrix.mul_neg,
    Matrix.neg_mul, neg_neg, h, ht, add_neg_cancel, add_comm]

theorem abs_det_gramK {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (ha : IsUnit A.det) (h : A * B = B * A)
    (hn : 0 ≤ (A * Aᵀ + B * Bᵀ).det) :
    |(gramK A B).det| = (A * Aᵀ + B * Bᵀ).det := by
  have hd := congrArg Matrix.det (gramK_gram A B h)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_fromBlocks_zero₂₁,
    ← det_gram_commute A B ha h] at hd
  have hp : |(gramK A B).det| * |(gramK A B).det| =
      (A * Aᵀ + B * Bᵀ).det * (A * Aᵀ + B * Bᵀ).det := by
    rw [← abs_mul, hd, abs_of_nonneg (mul_nonneg hn hn)]
  have hn' := abs_nonneg (gramK A B).det
  nlinarith
end Tri222565


namespace Tri222565

open Matrix

def Down (C : Finset (ℕ × ℕ)) : Prop :=
  ∀ ⦃v⦄, v ∈ C → ∀ ⦃u⦄, u.1 ≤ v.1 → u.2 ≤ v.2 → u ∈ C

def shift (C : Finset (ℕ × ℕ)) (p q : ℕ) : Matrix (↥C) (↥C) ℝ :=
  fun u v => if u.1.1 = v.1.1 + p ∧ u.1.2 = v.1.2 + q then 1 else 0

abbrev sx (C : Finset (ℕ × ℕ)) := shift C 1 0
abbrev sy (C : Finset (ℕ × ℕ)) := shift C 0 1
def dx (C : Finset (ℕ × ℕ)) : Matrix (↥C) (↥C) ℝ := 1 - sx C
def dy (C : Finset (ℕ × ℕ)) : Matrix (↥C) (↥C) ℝ := 1 - sy C

theorem shift_mul {C : Finset (ℕ × ℕ)} (hC : Down C) (p q a b : ℕ) :
    shift C p q * shift C a b = shift C (p+a) (q+b) := by
  classical
  ext u v
  change (∑ w : ↥C, shift C p q u w * shift C a b w v) = _
  by_cases h : u.1.1 = v.1.1 + (p+a) ∧ u.1.2 = v.1.2 + (q+b)
  · let w : ↥C := ⟨(v.1.1+a, v.1.2+b), hC u.2 (by simpa using show v.1.1+a ≤ u.1.1 by omega)
      (by simpa using show v.1.2+b ≤ u.1.2 by omega)⟩
    rw [Finset.sum_eq_single w]
    · simp [shift, w, h]
      omega
    · intro t _ ht
      have ht' : ¬ (t.1.1 = v.1.1 + a ∧ t.1.2 = v.1.2 + b) := by
        intro ht'
        apply ht
        exact Subtype.ext (Prod.ext ht'.1 ht'.2)
      simp [shift, ht']
    · simp
  · rw [show shift C (p+a) (q+b) u v = 0 by simp [shift,h]]
    apply Finset.sum_eq_zero
    intro w _
    by_cases h₁ : u.1.1 = w.1.1 + p ∧ u.1.2 = w.1.2 + q
    · have h₂ : ¬ (w.1.1 = v.1.1 + a ∧ w.1.2 = v.1.2 + b) := fun hh => h (by omega)
      simp [shift, h₂]
    · simp [shift, h₁]

theorem dx_mul_dy {C : Finset (ℕ × ℕ)} (hC : Down C) : dx C * dy C = dy C * dx C := by
  have h : sx C * sy C = sy C * sx C := by
    rw [shift_mul hC, shift_mul hC]
  simp only [dx, dy, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, h]
  abel

private theorem det_one_sub_shift {C : Finset (ℕ × ℕ)} (p q : ℕ) (h : p + q ≠ 0) :
    ((1 : Matrix (↥C) (↥C) ℝ) - shift C p q).det = 1 := by
  let ord : LinearOrder (↥C) :=
    LinearOrder.lift' (fun u : ↥C => (toLex u.1 : ℕ ×ₗ ℕ))
      (fun _ _ he => Subtype.ext (congrArg ofLex he))
  have ht : ∀ u v : ↥C, Prod.Lex (· < ·) (· < ·) u.1 v.1 →
      ((1 : Matrix (↥C) (↥C) ℝ) - shift C p q) u v = 0 := by
    intro u v huv
    have hlt := huv
    have hne : u ≠ v := by
      rintro rfl
      rw [Prod.lex_iff] at huv
      omega
    have hs : ¬(u.1.1 = v.1.1 + p ∧ u.1.2 = v.1.2 + q) := by
      rw [Prod.lex_iff] at hlt
      omega
    simp [hne, shift, hs]
  rw [@Matrix.det_of_isLowerTriangular _ _ _ _ _ ord _ (fun u v hlt => ht u v hlt)]
  exact Finset.prod_eq_one fun u _ => by
    simp [shift]
    omega

@[simp] theorem det_dx (C : Finset (ℕ × ℕ)) : (dx C).det = 1 :=
  det_one_sub_shift 1 0 (by decide)

@[simp] theorem det_dy (C : Finset (ℕ × ℕ)) : (dy C).det = 1 :=
  det_one_sub_shift 0 1 (by decide)

theorem shift_gram_apply {C : Finset (ℕ × ℕ)} (hC : Down C) (p q : ℕ) (u v : ↥C) :
    (shift C p q * (shift C p q)ᵀ) u v =
      if u = v ∧ p ≤ u.1.1 ∧ q ≤ u.1.2 then 1 else 0 := by
  classical
  change (∑ w : ↥C, shift C p q u w * shift C p q v w) = _
  by_cases h : u = v ∧ p ≤ u.1.1 ∧ q ≤ u.1.2
  · obtain ⟨rfl, hp, hq⟩ := h
    let w : ↥C := ⟨(u.1.1-p, u.1.2-q), hC u.2 (Nat.sub_le _ _) (Nat.sub_le _ _)⟩
    rw [Finset.sum_eq_single w]
    · simp [shift, w, Nat.sub_add_cancel hp, Nat.sub_add_cancel hq, hp, hq]
    · intro t _ ht
      have ht' : ¬ (u.1.1 = t.1.1 + p ∧ u.1.2 = t.1.2 + q) := by
        intro hh
        apply ht
        apply Subtype.ext
        apply Prod.ext
        · change t.1.1 = u.1.1-p
          omega
        · change t.1.2 = u.1.2-q
          omega
      simp [shift, ht']
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro w _
    by_cases hu : u.1.1 = w.1.1 + p ∧ u.1.2 = w.1.2 + q
    · have hv : ¬(v.1.1 = w.1.1 + p ∧ v.1.2 = w.1.2 + q) := by
        intro hv
        apply h
        refine ⟨Subtype.ext (Prod.ext (by omega) (by omega)), by omega, by omega⟩
      simp [shift, hv]
    · simp [shift, hu]

/-- The fixed-diagonal coarse operator; the backward shifts are present exactly when
their coordinate is positive. -/
def coarse {C : Finset (ℕ × ℕ)} : Matrix (↥C) (↥C) ℝ :=
  fun u v => (if u = v then 4 - (if u.1.1 = 0 then 1 else 0) -
      (if u.1.2 = 0 then 1 else 0) else 0) -
    sx C u v - sx C v u - sy C u v - sy C v u

theorem gram_dx_dy_eq_coarse {C : Finset (ℕ × ℕ)} (hC : Down C) :
    dx C * (dx C)ᵀ + dy C * (dy C)ᵀ = coarse := by
  classical
  ext u v
  simp only [dx, dy, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_one, Matrix.one_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply,
    coarse, shift_gram_apply hC]
  by_cases huv : u = v
  · subst v
    have hp : 1 ≤ u.1.1 ↔ u.1.1 ≠ 0 := by omega
    have hq : 1 ≤ u.1.2 ↔ u.1.2 ≠ 0 := by omega
    by_cases hx : u.1.1 = 0 <;> by_cases hy : u.1.2 = 0 <;>
      simp [hp, hq, hx, hy] <;> ring
  · simp [huv]
    ring


theorem lap_posDef {C : Finset (ℕ × ℕ)} (hC : Down C) :
    (coarse (C := C)).PosDef := by
  rw [← gram_dx_dy_eq_coarse hC]
  have hd : IsUnit (dx C).det := by simp
  have hinj : Function.Injective (dx C).vecMul :=
    Matrix.vecMul_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hd)
  have hx : (dx C * (dx C)ᵀ).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.PosDef.mul_conjTranspose_self (dx C) hinj
  have hy : (dy C * (dy C)ᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_self_mul_conjTranspose (dy C)
  exact hx.add_posSemidef hy

end Tri222565


namespace Tri222565

open Matrix

theorem abs_det_coarse_gramK {C : Finset (ℕ × ℕ)} (hC : Down C) :
    |(gramK (dx C) (dy C)).det| = (coarse (C := C)).det := by
  have hn : 0 ≤ (dx C * (dx C)ᵀ + dy C * (dy C)ᵀ).det := by
    rw [gram_dx_dy_eq_coarse hC]
    exact (lap_posDef hC).posSemidef.det_nonneg
  rw [abs_det_gramK _ _ (by simp) (dx_mul_dy hC) hn, gram_dx_dy_eq_coarse hC]

end Tri222565


namespace TriCompare222565

def rect (a b : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range a) ×ˢ (Finset.range b)

@[simp] theorem mem_rect {a b : ℕ} {p : ℕ × ℕ} : p ∈ rect a b ↔ p.1 < a ∧ p.2 < b := by
  simp [rect]

def shiftY (d : ℕ) : (ℕ × ℕ) ↪ (ℕ × ℕ) where
  toFun p := (p.1,p.2+d)
  inj' := by rintro ⟨a,b⟩ ⟨c,e⟩ h; simp_all

def shiftX (d : ℕ) : (ℕ × ℕ) ↪ (ℕ × ℕ) where
  toFun p := (p.1+d,p.2)
  inj' := by rintro ⟨a,b⟩ ⟨c,e⟩ h; simp_all

@[simp] theorem shiftY_apply (d : ℕ) (p : ℕ × ℕ) : shiftY d p = (p.1,p.2+d) := rfl
@[simp] theorem shiftX_apply (d : ℕ) (p : ℕ × ℕ) : shiftX d p = (p.1+d,p.2) := rfl

def bend (n : ℕ) : Finset (ℕ × ℕ) := rect (2*n) n ∪ ((rect n n).map (shiftY n))

def Adj (p q : ℕ × ℕ) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
    (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))

instance decAdj (p q : ℕ × ℕ) : Decidable (Adj p q) := by unfold Adj; infer_instance

def lapEntry (p q : ℕ × ℕ) : ℝ :=
  if p = q then 4 - (if p.1 = 0 then 1 else 0) - (if p.2 = 0 then 1 else 0)
  else if Adj p q then -1 else 0

def lap (s : Finset (ℕ × ℕ)) : Matrix s s ℝ :=
  fun p q => lapEntry p.1 q.1

@[simp] theorem lap_apply (s : Finset (ℕ × ℕ)) (p q : s) : lap s p q = lapEntry p.1 q.1 := rfl

end TriCompare222565


namespace LahTriomino
open Matrix OMA.S_mo_222565

theorem coarseI_down (n : ℕ) : Tri222565.Down (coarseI n) := by
  intro z hz w hx hy
  simp only [coarseI,Finset.mem_product,Finset.mem_range] at hz ⊢
  omega

theorem coarseL_down (n : ℕ) : Tri222565.Down (coarseL n) := by
  intro z hz w hx hy
  simp only [coarseL,Finset.mem_union,Finset.mem_product,Finset.mem_range,Finset.mem_Ico] at hz ⊢
  omega

theorem coarseI_eq_rect (n : ℕ) : coarseI n = TriCompare222565.rect (3*n) n := rfl

theorem coarseL_eq_bend (n : ℕ) : coarseL n = TriCompare222565.bend n := by
  ext z
  simp only [coarseL,TriCompare222565.bend,TriCompare222565.rect,Finset.mem_union,
    Finset.mem_product,Finset.mem_range,Finset.mem_Ico,Finset.mem_map]
  suffices z.1<n ∧ n≤z.2 ∧ z.2<2*n ↔
      ∃ a : ℕ × ℕ, (a.1<n ∧ a.2<n) ∧ TriCompare222565.shiftY n a = z by rw [this]
  constructor
  · intro h
    refine ⟨(z.1,z.2-n), ⟨h.1,by omega⟩, ?_⟩
    apply Prod.ext
    · rfl
    · change z.2 - n + n = z.2
      omega
  · rintro ⟨a, ha, rfl⟩
    change a.1<n ∧ n≤a.2+n ∧ a.2+n<2*n
    omega

theorem skewBoard_eq (C : Finset (ℕ × ℕ)) :
    skewBoard C = -Tri222565.gramK (Tri222565.dx C) (Tri222565.dy C) := by
  classical
  ext w b
  have sub_eq (u v : C) : u = v ↔ u.val.1 = v.val.1 ∧ u.val.2 = v.val.2 := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · rintro ⟨h₁,h₂⟩
      exact Subtype.ext (Prod.ext h₁ h₂)
  rcases w with w | w <;> rcases b with b | b <;>
    simp only [skewBoard, white, black, pCell, Bool.toNat_false, Bool.toNat_true, Nat.add_zero,
      skewWeight, Tri222565.gramK, Matrix.neg_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Tri222565.dx, Tri222565.dy, Tri222565.sx, Tri222565.sy, Tri222565.shift,
      Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply, sub_eq, neg_neg]
  · simp only [show (2*w.val.2 = 2*b.val.2 ∧ 2*w.val.1+1+1 = 2*b.val.1) ↔
        b.val.1 = w.val.1+1 ∧ b.val.2 = w.val.2 by omega,
      show (2*w.val.2 = 2*b.val.2 ∧ 2*b.val.1+1 = 2*w.val.1+1) ↔
        b.val.1 = w.val.1 ∧ b.val.2 = w.val.2 by omega,
      show ¬(2*w.val.1+1 = 2*b.val.1) by omega, false_and, if_false]
    split_ifs <;> first | omega | norm_num
  · simp only [show ¬(2*w.val.2 = 2*b.val.2+1) by omega, false_and, if_false,
      show (2*w.val.1+1 = 2*b.val.1+1 ∧ 2*w.val.2+1 = 2*b.val.2+1) ↔
        w.val.1 = b.val.1 ∧ w.val.2 = b.val.2 by omega,
      show (2*w.val.1+1 = 2*b.val.1+1 ∧ 2*b.val.2+1+1 = 2*w.val.2) ↔
        w.val.1 = b.val.1 ∧ w.val.2 = b.val.2+1 by omega,
      show (2*w.val.1+1)%2 ≠ 0 by omega, neg_neg]
    split_ifs <;> first | omega | norm_num
  · simp only [show ¬(2*w.val.2+1 = 2*b.val.2) by omega, false_and, if_false,
      show (2*w.val.1 = 2*b.val.1 ∧ 2*w.val.2+1+1 = 2*b.val.2) ↔
        b.val.1 = w.val.1 ∧ b.val.2 = w.val.2+1 by omega,
      show (2*w.val.1 = 2*b.val.1 ∧ 2*b.val.2+1 = 2*w.val.2+1) ↔
        b.val.1 = w.val.1 ∧ b.val.2 = w.val.2 by omega,
      show (2*w.val.1)%2 = 0 by omega, if_true]
    split_ifs <;> first | omega | norm_num
  · simp only [show (2*w.val.2+1 = 2*b.val.2+1 ∧ 2*w.val.1+1 = 2*b.val.1+1) ↔
        w.val.1 = b.val.1 ∧ w.val.2 = b.val.2 by omega,
      show (2*w.val.2+1 = 2*b.val.2+1 ∧ 2*b.val.1+1+1 = 2*w.val.1) ↔
        w.val.1 = b.val.1+1 ∧ w.val.2 = b.val.2 by omega,
      show ¬(2*w.val.1 = 2*b.val.1+1) by omega, false_and, if_false]
    split_ifs <;> first | omega | norm_num

theorem compareLap_eq (C : Finset (ℕ × ℕ)) :
    TriCompare222565.lap C = (Tri222565.coarse (C := C)) := by
  classical
  ext u v
  by_cases h : u = v
  · subst v
    simp [TriCompare222565.lapEntry, Tri222565.coarse, Tri222565.shift]
  · have hv : u.val ≠ v.val := fun he => h (Subtype.ext he)
    let E := u.val.1 = v.val.1 + 1 ∧ u.val.2 = v.val.2
    let W := v.val.1 = u.val.1 + 1 ∧ v.val.2 = u.val.2
    let N := u.val.1 = v.val.1 ∧ u.val.2 = v.val.2 + 1
    let S := v.val.1 = u.val.1 ∧ v.val.2 = u.val.2 + 1
    have ha : TriCompare222565.Adj u.val v.val ↔ E ∨ W ∨ N ∨ S := by
      unfold TriCompare222565.Adj E W N S
      omega
    simp only [TriCompare222565.lap_apply, TriCompare222565.lapEntry, hv, h, if_false,
      Tri222565.coarse, Tri222565.sx, Tri222565.sy, Tri222565.shift, Nat.add_zero, ha]
    change (if E ∨ W ∨ N ∨ S then (-1 : ℝ) else 0) =
      0 - (if E then 1 else 0) - (if W then 1 else 0) - (if N then 1 else 0) -
      (if S then 1 else 0)
    by_cases he : E <;> by_cases hw : W <;> by_cases hn : N <;> by_cases hs : S <;>
      simp only [he, hw, hn, hs, true_or, false_or, or_false, if_true, if_false] <;>
      norm_num <;> (dsimp only [E,W,N,S] at he hw hn hs; omega)

end LahTriomino


namespace TriCompare222565

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator


variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem pd_inv_le_inv {A B : Matrix ι ι ℝ} (ha : A.PosDef) (hb : B.PosDef)
    (hab : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  let C := B - A
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr ha.det_pos.ne'
  have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr hb.det_pos.ne'
  have eq₁ : A⁻¹ - B⁻¹ = A⁻¹ * C * B⁻¹ := by
    dsimp [C]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc A⁻¹ B B⁻¹, mul_nonsing_inv _ hB,
      Matrix.mul_one, nonsing_inv_mul _ hA, Matrix.one_mul]
  have eq₂ : A⁻¹ - B⁻¹ = B⁻¹ * C * A⁻¹ := by
    dsimp [C]
    rw [Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ hB, Matrix.one_mul,
      Matrix.mul_assoc B⁻¹ A A⁻¹, mul_nonsing_inv _ hA, Matrix.mul_one]
  have hbH : (B⁻¹)ᴴ = B⁻¹ := hb.isHermitian.inv.eq
  have hC : C.PosSemidef := hab
  have hm₁ : (B⁻¹ * C * B⁻¹).PosSemidef := by
    simpa only [hbH] using hC.mul_mul_conjTranspose_same B⁻¹
  have hm₂ := ha.inv.posSemidef.mul_mul_conjTranspose_same (B⁻¹ * C)
  rw [conjTranspose_mul, hC.isHermitian.eq, hbH] at hm₂
  rw [Matrix.le_iff]
  suffices heq : A⁻¹ - B⁻¹ = B⁻¹ * C * B⁻¹ + (B⁻¹ * C) * A⁻¹ * (C * B⁻¹) by
    rw [heq]
    exact hm₁.add hm₂
  calc
    A⁻¹ - B⁻¹ = B⁻¹ * C * A⁻¹ := eq₂
    _ = B⁻¹ * C * B⁻¹ + B⁻¹ * C * (A⁻¹ - B⁻¹) := by noncomm_ring
    _ = B⁻¹ * C * B⁻¹ + (B⁻¹ * C) * A⁻¹ * (C * B⁻¹) := by rw [eq₁]; noncomm_ring

theorem pd_schur {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} {B : Matrix ι κ ℝ}
    (ha : A.PosDef) (hm : (fromBlocks A B Bᴴ D).PosDef) :
    (D - Bᴴ * A⁻¹ * B).PosDef := by
  have hU : IsUnit A.det := isUnit_iff_ne_zero.mpr ha.det_pos.ne'
  let := invertibleOfIsUnitDet A hU
  have hM : IsUnit (fromBlocks A B Bᴴ D).det := isUnit_iff_ne_zero.mpr hm.det_pos.ne'
  let := invertibleOfIsUnitDet _ hM
  have hPSD := (Matrix.PosDef.fromBlocks₁₁ B D ha).mp hm.posSemidef
  let := invertibleOfFromBlocks₁₁Invertible A B Bᴴ D
  have hSchur : IsUnit (D - Bᴴ * ⅟A * B).det := isUnit_det_of_invertible _
  rw [invOf_eq_nonsing_inv] at hSchur
  exact hPSD.posDef_iff_det_ne_zero.mpr hSchur.ne_zero

theorem inverse_block_lower_right {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ}
    {B : Matrix ι κ ℝ} (ha : A.PosDef) (hm : (fromBlocks A B Bᴴ D).PosDef) :
    ((fromBlocks A B Bᴴ D)⁻¹).toBlocks₂₂ = (D - Bᴴ * A⁻¹ * B)⁻¹ := by
  have hU : IsUnit A.det := isUnit_iff_ne_zero.mpr ha.det_pos.ne'
  let := invertibleOfIsUnitDet A hU
  have hM : IsUnit (fromBlocks A B Bᴴ D).det := isUnit_iff_ne_zero.mpr hm.det_pos.ne'
  let := invertibleOfIsUnitDet _ hM
  let := invertibleOfFromBlocks₁₁Invertible A B Bᴴ D
  rw [← invOf_eq_nonsing_inv, invOf_fromBlocks₁₁_eq, toBlocks_fromBlocks₂₂]
  simp only [invOf_eq_nonsing_inv]

set_option maxHeartbeats 1000000 in
theorem inverse_block_upper_left_ge {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ}
    {B : Matrix ι κ ℝ} (ha : A.PosDef) (hm : (fromBlocks A B Bᴴ D).PosDef) :
    A⁻¹ ≤ ((fromBlocks A B Bᴴ D)⁻¹).toBlocks₁₁ := by
  have hU : IsUnit A.det := isUnit_iff_ne_zero.mpr ha.det_pos.ne'
  let := invertibleOfIsUnitDet A hU
  have hM : IsUnit (fromBlocks A B Bᴴ D).det := isUnit_iff_ne_zero.mpr hm.det_pos.ne'
  let := invertibleOfIsUnitDet _ hM
  let := invertibleOfFromBlocks₁₁Invertible A B Bᴴ D
  rw [← invOf_eq_nonsing_inv (fromBlocks _ _ _ _), invOf_fromBlocks₁₁_eq, toBlocks_fromBlocks₁₁]
  simp only [invOf_eq_nonsing_inv, Matrix.le_iff, add_sub_cancel_left]
  have hAs : (A⁻¹)ᴴ = A⁻¹ := ha.isHermitian.inv.eq
  have hCong := (pd_schur ha hm).inv.posSemidef.mul_mul_conjTranspose_same (A⁻¹ * B)
  rw [conjTranspose_mul, hAs] at hCong
  simpa only [Matrix.mul_assoc] using hCong

theorem det_fromBlocks_pd {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ}
    {B : Matrix ι κ ℝ} (ha : A.PosDef) :
    (fromBlocks A B Bᴴ D).det = A.det * (D - Bᴴ * A⁻¹ * B).det := by
  let := invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr ha.det_pos.ne')
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]

theorem block_posDef {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} {B : Matrix ι κ ℝ}
    (ha : A.PosDef) (hs : (D - Bᴴ * A⁻¹ * B).PosDef) :
    (fromBlocks A B Bᴴ D).PosDef := by
  let := invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr ha.det_pos.ne')
  have hp := (Matrix.PosDef.fromBlocks₁₁ B D ha).mpr hs.posSemidef
  apply hp.posDef_iff_det_ne_zero.mpr
  rw [det_fromBlocks_pd ha]
  exact mul_ne_zero ha.det_pos.ne' hs.det_pos.ne'

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem submatrix_le {A B : Matrix ι ι ℝ} (hle : A ≤ B) (e : κ → ι) :
    A.submatrix e e ≤ B.submatrix e e := by
  rw [Matrix.le_iff] at hle ⊢
  exact hle.submatrix e

private noncomputable def splitEmbedding (e : κ ↪ ι) :
    κ ⊕ {i : ι // i ∉ Set.range e} ≃ ι :=
  Equiv.ofBijective (Sum.elim e Subtype.val) (by
    constructor
    · intro x y h
      cases x with
      | inl a =>
        cases y with
        | inl b => exact congrArg Sum.inl (e.injective h)
        | inr b => exact (b.2 ⟨a,h⟩).elim
      | inr a =>
        cases y with
        | inl b => exact (a.2 ⟨b,h.symm⟩).elim
        | inr b => exact congrArg Sum.inr (Subtype.ext h)
    · intro i
      by_cases h : i ∈ Set.range e
      · obtain ⟨x,hx⟩ := h
        exact ⟨.inl x,hx⟩
      · exact ⟨.inr ⟨i,h⟩,rfl⟩)

theorem principal_inv_ge (A : Matrix ι ι ℝ) (ha : A.PosDef) (e : κ ↪ ι) :
    (A.submatrix e e)⁻¹ ≤ (A⁻¹).submatrix e e := by
  classical
  let f := splitEmbedding e
  let Q := A.submatrix f f
  have hQ : Q.PosDef := ha.submatrix f.injective
  have hQeq : Q = fromBlocks Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₁₂ᴴ Q.toBlocks₂₂ := by
    ext i j
    cases i <;> cases j
    · rfl
    · rfl
    · exact (hQ.isHermitian.apply _ _).symm
    · rfl
  have hQ₁ : (Q.toBlocks₁₁).PosDef := hQ.submatrix Sum.inl_injective
  have h := inverse_block_upper_left_ge hQ₁ (hQeq ▸ hQ)
  rw [← hQeq] at h
  change (A.submatrix e e)⁻¹ ≤ Q⁻¹.toBlocks₁₁ at h
  rw [show Q = A.submatrix f f from rfl, inv_submatrix_equiv] at h
  exact h

omit [Fintype ι] [DecidableEq ι] in
theorem pdOfLe {A B : Matrix ι ι ℝ} (ha : A.PosDef) (hle : A ≤ B) : B.PosDef := by
  have hadd : A + (B - A) = B := by abel
  exact hadd ▸ ha.add_posSemidef hle

private theorem one_le_det_one_add {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    1 ≤ (1 + C).det := by
  let e := hC.isHermitian.eigenvectorUnitary
  have hd : (1 : Matrix ι ι ℝ) + C =
      Unitary.conjStarAlgAut ℝ _ e
        (1 + diagonal (RCLike.ofReal ∘ hC.isHermitian.eigenvalues)) := by
    rw [map_add, map_one, ← hC.isHermitian.spectral_theorem]
  have hu : (star (e : Matrix ι ι ℝ)).det * (e : Matrix ι ι ℝ).det = 1 := by
    rw [← det_mul, Unitary.coe_star_mul_self, det_one]
  have hD : ((Unitary.conjStarAlgAut ℝ _ e)
        (1 + diagonal (RCLike.ofReal ∘ hC.isHermitian.eigenvalues))).det =
      ((1 : Matrix ι ι ℝ) + diagonal (RCLike.ofReal ∘ hC.isHermitian.eigenvalues)).det := by
    rw [Unitary.conjStarAlgAut_apply, det_mul, det_mul]
    rw [mul_comm (_ * _) _, ← mul_assoc, hu, one_mul]
  rw [hd, hD, ← diagonal_one, diagonal_add, det_diagonal]
  refine Finset.one_le_prod fun i hi => ?_
  simpa only [Pi.add_apply, Pi.one_apply, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq] using
    le_add_of_nonneg_right (hC.eigenvalues_nonneg i)

theorem pd_det_le_det {A B : Matrix ι ι ℝ} (ha : A.PosDef) (hle : A ≤ B) : A.det ≤ B.det := by
  obtain ⟨S, hsU, hsH, hS⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_exists_isUnit_and_isSelfAdjoint_and_eq_mul_self.mp
      ha.isStrictlyPositive
  have hsDet := (isUnit_iff_isUnit_det S).mp hsU
  have hsInv : S⁻¹ * S = 1 := nonsing_inv_mul _ hsDet
  have hsInv' : S * S⁻¹ = 1 := mul_nonsing_inv _ hsDet
  have hsTr : (S⁻¹)ᴴ = S⁻¹ := (show S.IsHermitian from hsH.star_eq).inv.eq
  have hCong : (S⁻¹ * (B - A) * S⁻¹).PosSemidef := by
    simpa only [hsTr] using (Matrix.le_iff.mp hle).mul_mul_conjTranspose_same S⁻¹
  have heq : B = S * (1 + S⁻¹ * (B - A) * S⁻¹) * S := by
    have hcancel : S * (S⁻¹ * (B - A) * S⁻¹) * S = B - A := by
      calc
        _ = (S * S⁻¹) * (B - A) * (S⁻¹ * S) := by noncomm_ring
        _ = _ := by rw [hsInv, hsInv', Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hcancel, ← hS]
    abel
  rw [heq, det_mul, det_mul]
  have hSq : A.det = S.det * S.det := by rw [hS, det_mul]
  rw [mul_right_comm, ← hSq]
  exact le_mul_of_one_le_right ha.det_pos.le (one_le_det_one_add hCong)

end TriCompare222565


namespace TriCompare222565

open Matrix

def neigh (i j : ℕ) : Prop := i + 1 = j ∨ j + 1 = i

instance decNeigh (i j : ℕ) : Decidable (neigh i j) := by unfold neigh; infer_instance

def axis (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => if i = j then 2 - (if i.val = 0 then 1 else 0)
    else if neigh i.val j.val then -1 else 0

def tangent (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := 2 + axis m

variable {α β : Type*} [DecidableEq α]

def pick (e : β → α) : Matrix α β ℝ := fun i j => if i = e j then 1 else 0

def strip (B : Matrix α α ℝ) (p : ℕ) : Matrix (Fin p × α) (Fin p × α) ℝ :=
  fun (i,a) (j,b) =>
    if i = j then B a b - (if i.val = 0 ∧ a = b then 1 else 0)
    else if neigh i.val j.val ∧ a = b then -1 else 0

def seamIdx (k : ℕ) (a : α) : Fin (k+1) × α := (Fin.last k,a)

end TriCompare222565


namespace TriCompare222565

open Matrix
open scoped MatrixOrder

def stepAxis (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => if j.val + 1 = i.val then 1 else 0

private theorem stepAxis_mul_transpose (m : ℕ) (i j : Fin m) :
    (stepAxis m * (stepAxis m)ᵀ) i j = if i = j ∧ i.val ≠ 0 then 1 else 0 := by
  classical
  rw [Matrix.mul_apply]
  simp only [stepAxis, transpose_apply]
  by_cases hi : i.val = 0
  · simp [hi]
  · let k : Fin m := ⟨i.val - 1, by omega⟩
    have hk : k.val + 1 = i.val := by dsimp [k]; omega
    rw [Finset.sum_eq_single k]
    · rw [if_pos hk, one_mul]
      by_cases he : i = j
      · subst j
        simp [hi,hk]
      · have hkn : k.val + 1 ≠ j.val := fun hh => he (Fin.ext (hk.symm.trans hh))
        simp [he,hkn]
    · intro b hb hne
      have hn : b.val + 1 ≠ i.val := by
        intro hh
        apply hne
        apply Fin.ext
        omega
      simp [hn]
    · simp

private theorem axis_gram (m : ℕ) :
    axis m = (1 - stepAxis m) * (1 - stepAxis m)ᵀ := by
  simp only [Matrix.transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp only [axis, Matrix.sub_apply, Matrix.one_apply, transpose_apply, stepAxis_mul_transpose]
  by_cases h : i = j
  · subst j
    by_cases hi : i.val = 0 <;> simp [stepAxis, hi] <;> norm_num
  · by_cases h₁ : i.val + 1 = j.val <;> by_cases h₂ : j.val + 1 = i.val
    · omega
    · simp [h, h₁, h₂, neigh, stepAxis]
    · simp [h, h₁, h₂, neigh, stepAxis]
    · simp [h, h₁, h₂, neigh, stepAxis]

theorem axis_posDef (m : ℕ) : (axis m).PosDef := by
  rw [axis_gram]
  let V : Matrix (Fin m) (Fin m) ℝ := 1 - stepAxis m
  have hv : V.IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    have hne : i ≠ j := hij'.ne
    have hnot : j.val + 1 ≠ i.val := by
      have hh : i.val < j.val := hij
      omega
    simp [V, stepAxis, hne, hnot]
  have hdet : V.det = 1 := by
    rw [det_of_isLowerTriangular V hv]
    simp [V, stepAxis]
  have hu : IsUnit V := (isUnit_iff_isUnit_det _).mpr (hdet ▸ isUnit_one)
  have hV : Function.Injective V.vecMul := vecMul_injective_iff_isUnit.mpr hu
  simpa [V] using PosDef.mul_conjTranspose_self V hV

theorem tangent_sub_two_posDef (m : ℕ) : (tangent m - 2).PosDef := by
  have he : tangent m - 2 = axis m := by unfold tangent; abel
  rw [he]
  exact axis_posDef m

end TriCompare222565


namespace TriCompare222565

open Matrix
open scoped MatrixOrder


variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

omit [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ] in
theorem mul_pick (A : Matrix γ α ℝ) (e : β → α) :
    A * pick e = A.submatrix id e := by
  ext i j
  simp only [Matrix.mul_apply, pick, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Matrix.submatrix_apply, id_eq]

omit [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ] in
theorem pickH_mul (A : Matrix α γ ℝ) (e : β → α) :
    (pick e)ᴴ * A = A.submatrix e id := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, pick, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.submatrix_apply, id_eq]

omit [Fintype β] [DecidableEq β] in
theorem seam_picked (A : Matrix α α ℝ) (e : β → α) :
    (pick e)ᴴ * A * pick e = A.submatrix e e := by
  rw [pickH_mul, mul_pick, submatrix_submatrix]
  rfl

noncomputable def seam (B : Matrix α α ℝ) (k : ℕ) : Matrix α α ℝ :=
  (strip B (k+1))⁻¹.submatrix (seamIdx k) (seamIdx k)

private def stripOneEquiv (α : Type*) : α ≃ Fin 1 × α where
  toFun a := (0,a)
  invFun x := x.2
  left_inv _ := rfl
  right_inv _x := Prod.ext (Subsingleton.elim _ _) rfl

omit [Fintype α] in
private theorem strip_one (B : Matrix α α ℝ) :
    (strip B 1).submatrix (stripOneEquiv α) (stripOneEquiv α) = B - 1 := by
  ext a b
  simp [strip, stripOneEquiv, Matrix.one_apply]

theorem seam_zero (B : Matrix α α ℝ) : seam B 0 = (B - 1)⁻¹ := by
  rw [← strip_one B, inv_submatrix_equiv]
  rfl

private def stripSumEquiv (k : ℕ) (α : Type*) : (Fin (k+1) × α) ⊕ α ≃ Fin (k+2) × α :=
  ((Equiv.sumCongr (Equiv.refl _) (stripOneEquiv α)).trans
    ((Equiv.sumProdDistrib (Fin (k+1)) (Fin 1) α).symm.trans
      (Equiv.prodCongr finSumFinEquiv (Equiv.refl α))))

omit [Fintype α] [DecidableEq α] in
private theorem stripSumEquiv_left (k : ℕ) (x : Fin (k+1) × α) :
    stripSumEquiv k α (Sum.inl x) = (x.1.castSucc,x.2) := by
  simp [stripSumEquiv, finSumFinEquiv_apply_left]
  rfl

omit [Fintype α] [DecidableEq α] in
private theorem stripSumEquiv_right (k : ℕ) (x : α) :
    stripSumEquiv k α (Sum.inr x) = (Fin.last (k+1),x) := by
  simp [stripSumEquiv, stripOneEquiv, finSumFinEquiv_apply_right]
  apply Fin.ext
  simp

omit [Fintype α] in
private theorem strip_succ_block (B : Matrix α α ℝ) (k : ℕ) :
    (strip B (k+2)).submatrix (stripSumEquiv k α) (stripSumEquiv k α) =
      fromBlocks (strip B (k+1)) (-pick (seamIdx k)) (-pick (seamIdx k))ᴴ B := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [stripSumEquiv_left, strip]
    | inr j =>
      have hne : i.1.castSucc ≠ Fin.last (k+1) := Fin.castSucc_ne_last i.1
      have h₁ : neigh i.1.val (k+1) ↔ i.1 = Fin.last k := by
        rw [Fin.ext_iff]; simp only [neigh, Fin.val_last]; omega
      simp [stripSumEquiv_left, stripSumEquiv_right, strip, hne, h₁, pick, seamIdx, Prod.ext_iff]
      split <;> simp_all
  | inr i =>
    cases j with
    | inl j =>
      have hne : Fin.last (k+1) ≠ j.1.castSucc := (Fin.castSucc_ne_last j.1).symm
      have h₁ : neigh (k+1) j.1.val ↔ j.1 = Fin.last k := by
        rw [Fin.ext_iff]; simp only [neigh, Fin.val_last]; omega
      simp [stripSumEquiv_left, stripSumEquiv_right, strip, hne, h₁, pick, seamIdx, Prod.ext_iff,
        and_comm, eq_comm]
      split <;> simp_all
    | inr j => simp [stripSumEquiv_right, strip]

private theorem strip_schur (B : Matrix α α ℝ) (k : ℕ) :
    B - (-pick (seamIdx (α:=α) k))ᴴ * (strip B (k+1))⁻¹ * (-pick (seamIdx k)) =
      B - seam B k := by
  erw [conjTranspose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, seam_picked]
  rfl

private theorem strip_seam_as_block (B : Matrix α α ℝ) (k : ℕ) :
    seam B (k+1) = (((strip B (k+2)).submatrix (stripSumEquiv k α) (stripSumEquiv k α))⁻¹).toBlocks₂₂ := by
  rw [inv_submatrix_equiv]
  ext i j
  simp only [seam, toBlocks₂₂, submatrix_apply, stripSumEquiv_right, seamIdx]
  rfl

set_option maxHeartbeats 1000000 in
/-- The positive definiteness and the matrix-valued continued fraction at the far seam. -/
theorem strip_posDef_seam (B : Matrix α α ℝ) (hB : (B - 2).PosDef) (k : ℕ) :
    (strip B (k+1)).PosDef ∧ (seam B k).PosDef ∧ seam B k ≤ 1 := by
  induction k with
  | zero =>
    have hh : (1 : Matrix α α ℝ) ≤ B - 1 := by
      rw [Matrix.le_iff]
      simpa only [← sub_add_eq_sub_sub, one_add_one_eq_two] using hB.posSemidef
    have hp := pdOfLe Matrix.PosDef.one hh
    rw [seam_zero]
    exact ⟨by
      have he := hp.submatrix (stripOneEquiv α).symm.injective
      rw [← strip_one, submatrix_submatrix] at he
      simpa using he,
      hp.inv, by simpa using pd_inv_le_inv Matrix.PosDef.one hp hh⟩
  | succ k ih =>
    have hh : (1 : Matrix α α ℝ) ≤ B - seam B k := by
      have hA : (1 : Matrix α α ℝ) ≤ B - 1 := by
        rw [Matrix.le_iff]
        simpa only [← sub_add_eq_sub_sub, one_add_one_eq_two] using hB.posSemidef
      exact hA.trans (sub_le_sub_left ih.2.2 B)
    have hs := pdOfLe Matrix.PosDef.one hh
    have hb := block_posDef (D := B) (B := -pick (seamIdx (α:=α) k)) ih.1 (by erw [strip_schur]; exact hs)
    rw [← strip_succ_block] at hb
    have hFull : (strip B (k+2)).PosDef := by
      have he := hb.submatrix (stripSumEquiv k α).symm.injective
      rw [submatrix_submatrix] at he
      simpa using he
    have heq : seam B (k+1) = (B - seam B k)⁻¹ := by
      erw [strip_seam_as_block, strip_succ_block, inverse_block_lower_right ih.1, strip_schur]
      rwa [← strip_succ_block]
    rw [heq]
    exact ⟨hFull, hs.inv, by simpa using pd_inv_le_inv Matrix.PosDef.one hs hh⟩

theorem seam_succ (B : Matrix α α ℝ) (hB : (B - 2).PosDef) (k : ℕ) :
    seam B (k+1) = (B - seam B k)⁻¹ := by
  have hp := (strip_posDef_seam B hB k).1
  have hFull := (strip_posDef_seam B hB (k+1)).1
  erw [strip_seam_as_block, strip_succ_block, inverse_block_lower_right hp, strip_schur]
  rw [← strip_succ_block]
  exact hFull.submatrix (stripSumEquiv k α).injective

theorem seam_antitone (B : Matrix α α ℝ) (hB : (B - 2).PosDef) : Antitone (seam B) := by
  have hOne : (1 : Matrix α α ℝ) ≤ B - 1 := by
    rw [Matrix.le_iff]
    simpa only [← sub_add_eq_sub_sub, one_add_one_eq_two] using hB.posSemidef
  have hP (k : ℕ) : (B - seam B k).PosDef :=
    pdOfLe (pdOfLe Matrix.PosDef.one hOne)
      (sub_le_sub_left (strip_posDef_seam B hB k).2.2 B)
  apply antitone_nat_of_succ_le
  intro k
  induction k with
  | zero =>
    have hsub : B - 1 ≤ B - seam B 0 :=
      sub_le_sub_left (strip_posDef_seam B hB 0).2.2 B
    have hinv : (B - seam B 0)⁻¹ ≤ (B - 1)⁻¹ :=
      pd_inv_le_inv (A := B - 1) (B := B - seam B 0)
        (pdOfLe Matrix.PosDef.one hOne) (hP 0) hsub
    calc
      seam B (0+1) = (B - seam B 0)⁻¹ := seam_succ B hB 0
      _ ≤ (B - 1)⁻¹ := hinv
      _ = seam B 0 := (seam_zero B).symm
  | succ k ih =>
    have hsub : B - seam B k ≤ B - seam B (k+1) := sub_le_sub_left ih B
    have hinv : (B - seam B (k+1))⁻¹ ≤ (B - seam B k)⁻¹ :=
      pd_inv_le_inv (A := B - seam B k) (B := B - seam B (k+1)) (hP k) (hP (k+1)) hsub
    calc
      seam B (k+1+1) = (B - seam B (k+1))⁻¹ := seam_succ B hB (k+1)
      _ ≤ (B - seam B k)⁻¹ := hinv
      _ = seam B (k+1) := (seam_succ B hB k).symm

end TriCompare222565


namespace TriCompare222565

open Matrix

abbrev Width (k : ℕ) : ℕ := (2*k+1)+1
abbrev BaseGrid (k : ℕ) := Fin (Width k) × Fin (k+1)
abbrev ArmGrid (k : ℕ) := Fin (k+1) × Fin (k+1)

def baseXY {k : ℕ} (u : BaseGrid k) : ℕ × ℕ := (u.1.val,u.2.val)
def straightXY {k : ℕ} (v : ArmGrid k) : ℕ × ℕ := (Width k + v.1.val,v.2.val)
def bentXY {k : ℕ} (v : ArmGrid k) : ℕ × ℕ := (v.2.val,k+1 + v.1.val)

def straightSeam {k : ℕ} (j : Fin (k+1)) : BaseGrid k :=
  (Fin.last (2*k+1), j)

def bentSeam {k : ℕ} (j : Fin (k+1)) : BaseGrid k :=
  (⟨j.val, by simp only [Width]; omega⟩, Fin.last k)

def armSeam {k : ℕ} (j : Fin (k+1)) : ArmGrid k := (0,j)

noncomputable def straightIso (k : ℕ) :
    BaseGrid k ⊕ ArmGrid k ≃ ↥(rect (3*(k+1)) (k+1)) := by
  let F : BaseGrid k ⊕ ArmGrid k → ↥(rect (3*(k+1)) (k+1))
    | .inl u => ⟨baseXY u, by rw [mem_rect]; dsimp [baseXY]; simp only [Width] at *; omega⟩
    | .inr v => ⟨straightXY v, by rw [mem_rect]; dsimp [straightXY]; simp only [Width] at *; omega⟩
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro u v h
    have hh := congrArg Subtype.val h
    cases u <;> cases v <;> simp [F, baseXY, straightXY, Width, Prod.ext_iff, Fin.ext_iff] at hh ⊢
    all_goals
      first | exact hh | omega
  · rintro ⟨⟨i,j⟩,h⟩
    rw [mem_rect] at h
    dsimp at h
    by_cases hi : i < Width k
    · exact ⟨.inl (⟨i,hi⟩,⟨j,h.2⟩), rfl⟩
    · exact ⟨.inr (⟨i-Width k, by simp only [Width] at *; omega⟩,⟨j,h.2⟩), Subtype.ext (Prod.ext (by
      change Width k + (i-Width k) = i
      omega) rfl)⟩

noncomputable def bentIso (k : ℕ) :
    BaseGrid k ⊕ ArmGrid k ≃ ↥(bend (k+1)) := by
  let F : BaseGrid k ⊕ ArmGrid k → ↥(bend (k+1))
    | .inl u => ⟨baseXY u, by
        apply Finset.mem_union_left
        rw [mem_rect]
        dsimp [baseXY]
        simp only [Width] at *
        omega⟩
    | .inr v => ⟨bentXY v, by
        apply Finset.mem_union_right
        refine Finset.mem_map.mpr ⟨(v.2.val,v.1.val), ?_, ?_⟩
        · rw [mem_rect]; exact ⟨v.2.isLt,v.1.isLt⟩
        · simp [bentXY, Nat.add_comm]⟩
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro u v h
    have hh := congrArg Subtype.val h
    cases u <;> cases v <;> simp [F, baseXY, bentXY, Width, Prod.ext_iff, Fin.ext_iff] at hh ⊢
    all_goals
      first | exact hh | omega
  · rintro ⟨⟨i,j⟩,h⟩
    rcases Finset.mem_union.mp h with hh | hh
    · rw [mem_rect] at hh
      have h' : i < Width k := by simp only [Width] at *; omega
      exact ⟨.inl (⟨i,h'⟩,⟨j,hh.2⟩), rfl⟩
    · obtain ⟨⟨u,v⟩, hv, he⟩ := Finset.mem_map.mp hh
      rw [mem_rect] at hv
      refine ⟨.inr (⟨v,hv.2⟩,⟨u,hv.1⟩), Subtype.ext ?_⟩
      simpa [F, bentXY, Nat.add_comm] using he

@[simp] theorem straightIso_left {k} (u : BaseGrid k) :
    (straightIso k (.inl u)).1 = baseXY u := rfl
@[simp] theorem straightIso_right {k} (u : ArmGrid k) :
    (straightIso k (.inr u)).1 = straightXY u := rfl
@[simp] theorem bentIso_left {k} (u : BaseGrid k) :
    (bentIso k (.inl u)).1 = baseXY u := rfl
@[simp] theorem bentIso_right {k} (u : ArmGrid k) :
    (bentIso k (.inr u)).1 = bentXY u := rfl

def baseLap (k : ℕ) : Matrix (BaseGrid k) (BaseGrid k) ℝ :=
  strip (tangent (k+1)) (Width k)

def armLap (k : ℕ) : Matrix (ArmGrid k) (ArmGrid k) ℝ :=
  fun u v => if u = v then 4 - (if u.2.val = 0 then 1 else 0)
    else if Adj (u.1.val,u.2.val) (v.1.val,v.2.val) then -1 else 0

def attachment {k : ℕ} (e : Fin (k+1) → BaseGrid k) :
    Matrix (BaseGrid k) (ArmGrid k) ℝ := -(pick e * (pick (armSeam (k:=k)))ᴴ)

theorem attachment_entry {k : ℕ} (e : Fin (k+1) → BaseGrid k) (u : BaseGrid k) (v : ArmGrid k) :
    attachment e u v = if u = e v.2 ∧ v.1 = 0 then -1 else 0 := by
  classical
  dsimp only [attachment]
  rw [Matrix.neg_apply, Matrix.mul_apply]
  simp only [conjTranspose_apply, star_trivial, pick]
  by_cases h : v.1 = 0
  · have he (j : Fin (k+1)) : v = armSeam j ↔ j = v.2 := by
      simp [armSeam, Prod.ext_iff, h, eq_comm]
    simp [he, h]; split_ifs <;> simp
  · have he (j : Fin (k+1)) : v ≠ armSeam j := fun hv => h (congrArg Prod.fst hv)
    simp [he,h]

/-- Both rectangular axis entries combine to the coarse grid entry. -/
theorem rect_entry {p q : ℕ} (u v : Fin p × Fin q) :
    strip (tangent q) p u v = lapEntry (u.1.val,u.2.val) (v.1.val,v.2.val) := by
  obtain ⟨i,a⟩ := u
  obtain ⟨j,b⟩ := v
  have ha : a.val = b.val ↔ a = b := ⟨Fin.ext, fun h => h ▸ rfl⟩
  have hi : i.val = j.val ↔ i = j := ⟨Fin.ext, fun h => h ▸ rfl⟩
  by_cases h : i = j
  · subst j
    have hn : ¬ neigh i.val i.val := by unfold neigh; omega
    by_cases h' : a = b
    · subst b
      by_cases hh : i.val = 0 <;> by_cases hh' : a.val = 0 <;>
        simp [strip, tangent, axis, lapEntry, hh, hh', Matrix.add_apply, Matrix.ofNat_apply] <;> norm_num
    · simp [strip, tangent, axis, lapEntry, Adj, neigh, Prod.ext_iff, ha, h',
        Matrix.add_apply, Matrix.ofNat_apply]
  · have hi' : ¬ i.val = j.val := fun he => h (hi.mp he)
    by_cases h' : a = b
    · subst b
      simp [strip, lapEntry, Adj, neigh, Prod.ext_iff, hi', h]
    · simp [strip, lapEntry, Adj, neigh, Prod.ext_iff, hi', h, ha, h']

theorem lapEntry_symm (u v : ℕ × ℕ) : lapEntry u v = lapEntry v u := by
  by_cases h : u=v
  · simp [h]
  · simp only [lapEntry, if_neg h, if_neg (Ne.symm h)]
    congr 1
    apply propext
    unfold Adj
    omega

private theorem straight_arm_entry {k : ℕ} (u v : ArmGrid k) :
    lapEntry (straightXY u) (straightXY v) = armLap k u v := by
  have he : straightXY u = straightXY v ↔ u = v := by
    simp [straightXY, Prod.ext_iff, Fin.ext_iff]
  unfold armLap lapEntry
  by_cases h : u=v
  · subst v
    simp [straightXY]
  · simp only [if_neg h, if_neg (fun hh => h (he.mp hh))]
    congr 1
    apply propext
    unfold Adj
    simp only [straightXY]
    constructor <;> intro h' <;> rcases h' with ⟨a,b|b⟩|⟨a,b|b⟩ <;> omega

private theorem bent_arm_entry {k : ℕ} (u v : ArmGrid k) :
    lapEntry (bentXY u) (bentXY v) = armLap k u v := by
  have he : bentXY u = bentXY v ↔ u = v := by
    simp [bentXY, Prod.ext_iff, Fin.ext_iff, and_comm]
  unfold armLap lapEntry
  by_cases h : u=v
  · subst v
    simp [bentXY]
  · simp only [if_neg h, if_neg (fun hh => h (he.mp hh))]
    congr 1
    apply propext
    unfold Adj
    simp only [bentXY]
    constructor <;> intro h' <;> rcases h' with ⟨a,b|b⟩|⟨a,b|b⟩ <;> omega

private theorem straight_cross_entry {k : ℕ} (u : BaseGrid k) (v : ArmGrid k) :
    lapEntry (baseXY u) (straightXY v) = attachment straightSeam u v := by
  have hn : baseXY u ≠ straightXY v := by
    intro h
    have he := congrArg Prod.fst h
    dsimp [baseXY, straightXY] at he
    omega
  rw [lapEntry, if_neg hn, attachment_entry]
  congr 1
  simp only [Adj, baseXY, straightXY, straightSeam, Prod.ext_iff, Fin.ext_iff, Fin.val_last]
  have h0 : (0 : Fin (k+1)).val = 0 := rfl
  rw [h0]
  apply propext
  simp only [Width] at *
  constructor <;> intro h' <;> first
    | rcases h' with ⟨a,b|b⟩|⟨a,b|b⟩ <;> omega
    | omega

private theorem bent_cross_entry {k : ℕ} (u : BaseGrid k) (v : ArmGrid k) :
    lapEntry (baseXY u) (bentXY v) = attachment bentSeam u v := by
  have hn : baseXY u ≠ bentXY v := by
    intro h
    have he := congrArg Prod.snd h
    dsimp [baseXY, bentXY] at he
    omega
  rw [lapEntry, if_neg hn, attachment_entry]
  congr 1
  simp only [Adj, baseXY, bentXY, bentSeam, Prod.ext_iff, Fin.ext_iff, Fin.val_last]
  have h0 : (0 : Fin (k+1)).val = 0 := rfl
  rw [h0]
  apply propext
  simp only [Width] at *
  constructor <;> intro h' <;> first
    | rcases h' with ⟨a,b|b⟩|⟨a,b|b⟩ <;> omega
    | omega

theorem straight_lap_blocks (k : ℕ) :
    (lap (rect (3*(k+1)) (k+1))).submatrix (straightIso k) (straightIso k) =
      fromBlocks (baseLap k) (attachment straightSeam) (attachment straightSeam)ᴴ (armLap k) := by
  ext u v
  cases u <;> cases v
  · simpa [baseLap, baseXY] using (rect_entry _ _).symm
  · simpa using straight_cross_entry _ _
  · simpa [lapEntry_symm] using (straight_cross_entry _ _)
  · simpa using straight_arm_entry _ _

theorem bent_lap_blocks (k : ℕ) :
    (lap (bend (k+1))).submatrix (bentIso k) (bentIso k) =
      fromBlocks (baseLap k) (attachment bentSeam) (attachment bentSeam)ᴴ (armLap k) := by
  ext u v
  cases u <;> cases v
  · simpa [baseLap, baseXY] using (rect_entry _ _).symm
  · simpa using bent_cross_entry _ _
  · simpa [lapEntry_symm] using (bent_cross_entry _ _)
  · simpa using bent_arm_entry _ _

end TriCompare222565


namespace TriCompare222565

open Matrix
open scoped MatrixOrder

private def tangLift (k : ℕ) : Fin (k+1) ↪ Fin (Width k) :=
  ⟨fun i => ⟨i.val, by unfold Width; omega⟩,
    fun _ _ h => Fin.ext (congrArg (fun z : Fin (Width k) => z.val) h)⟩

private def gridLift (k : ℕ) : Fin (k+1) × Fin (k+1) ↪ Fin (k+1) × Fin (Width k) :=
  ⟨fun x => (x.1,tangLift k x.2), fun _ _ h =>
    Prod.ext (congrArg (fun z : Fin (k+1) × Fin (Width k) => z.1) h)
      ((tangLift k).injective (congrArg (fun z : Fin (k+1) × Fin (Width k) => z.2) h))⟩

private theorem rot_base (k : ℕ) :
    (baseLap k).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) =
      strip (tangent (Width k)) (k+1) := by
  ext i j
  change strip (tangent (k+1)) (Width k) (i.2,i.1) (j.2,j.1) = _
  rw [rect_entry, rect_entry]
  unfold lapEntry Adj
  simp [Prod.ext_iff, and_comm, or_comm, sub_right_comm]

private theorem narrow_strip (k : ℕ) :
    (strip (tangent (Width k)) (k+1)).submatrix (gridLift k) (gridLift k) =
      strip (tangent (k+1)) (k+1) := by
  ext i j
  change strip (tangent (Width k)) (k+1) (i.1,tangLift k i.2) (j.1,tangLift k j.2) = _
  rw [rect_entry, rect_entry]
  rfl

private theorem tangent_lift_order (k : ℕ) :
    seam (tangent (k+1)) k ≤
      (seam (tangent (Width k)) k).submatrix (tangLift k) (tangLift k) := by
  have pd := (strip_posDef_seam (tangent (Width k)) (tangent_sub_two_posDef _) k).1
  have hp := principal_inv_ge _ pd (gridLift k)
  rw [narrow_strip] at hp
  exact submatrix_le hp (seamIdx k)

theorem compare_seam_green (k : ℕ) :
    (baseLap k)⁻¹.submatrix (@straightSeam k) (@straightSeam k) ≤
      (baseLap k)⁻¹.submatrix (@bentSeam k) (@bentSeam k) := by
  change seam (tangent (k+1)) (2*k+1) ≤ _
  have h := seam_antitone (tangent (k+1)) (tangent_sub_two_posDef _) (show k ≤ 2*k+1 by omega)
  apply h.trans
  have h₁ := tangent_lift_order k
  have hr := congrArg Inv.inv (rot_base k)
  rw [inv_submatrix_equiv] at hr
  change seam (tangent (k+1)) k ≤
    (((strip (tangent (Width k)) (k+1))⁻¹).submatrix (seamIdx k) (seamIdx k)).submatrix
      (tangLift k) (tangLift k) at h₁
  rw [← hr, submatrix_submatrix, submatrix_submatrix] at h₁
  exact h₁

private theorem attachment_schur (k : ℕ) (e : Fin (k+1) → BaseGrid k) :
    (attachment e)ᴴ * (baseLap k)⁻¹ * attachment e =
      pick (armSeam (k:=k)) * ((baseLap k)⁻¹.submatrix e e) * (pick (armSeam (k:=k)))ᴴ := by
  rw [← seam_picked]
  unfold attachment
  rw [conjTranspose_neg, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

theorem coarse_det_le_of_posDef (k : ℕ) (hBent : (lap (bend (k+1))).PosDef)
    (hStraight : (lap (rect (3*(k+1)) (k+1))).PosDef) :
    (lap (bend (k+1))).det ≤ (lap (rect (3*(k+1)) (k+1))).det := by
  have hBase := (strip_posDef_seam (tangent (k+1)) (tangent_sub_two_posDef _) (2*k+1)).1
  change (baseLap k).PosDef at hBase
  have hb := hBent.submatrix (bentIso k).injective
  have hi := hStraight.submatrix (straightIso k).injective
  rw [bent_lap_blocks] at hb
  rw [straight_lap_blocks] at hi
  have hbS := pd_schur hBase hb
  have hGreen := compare_seam_green k
  rw [Matrix.le_iff] at hGreen
  have hS_le : (attachment (@straightSeam k))ᴴ * (baseLap k)⁻¹ * attachment (@straightSeam k) ≤
      (attachment (@bentSeam k))ᴴ * (baseLap k)⁻¹ * attachment (@bentSeam k) := by
    rw [attachment_schur, attachment_schur, Matrix.le_iff]
    have h := hGreen.mul_mul_conjTranspose_same (pick (armSeam (k:=k)))
    simpa only [Matrix.mul_sub, Matrix.sub_mul] using h
  have hdS := pd_det_le_det hbS (sub_le_sub_left hS_le (armLap k))
  rw [← det_submatrix_equiv_self (bentIso k), ← det_submatrix_equiv_self (straightIso k),
    bent_lap_blocks, straight_lap_blocks, det_fromBlocks_pd hBase, det_fromBlocks_pd hBase]
  exact mul_le_mul_of_nonneg_left hdS hBase.det_pos.le

theorem coarse_eq_lap (C : Finset (ℕ × ℕ)) : Tri222565.coarse (C := C) = lap C :=
  (LahTriomino.compareLap_eq C).symm

private theorem rect_down (a b : ℕ) : Tri222565.Down (rect a b) := by
  intro v hv u hx hy
  simp only [mem_rect] at hv ⊢
  exact ⟨lt_of_le_of_lt hx hv.1,lt_of_le_of_lt hy hv.2⟩

private theorem bend_down (n : ℕ) : Tri222565.Down (bend n) := by
  intro v hv u hx hy
  rcases Finset.mem_union.mp hv with h | h
  · exact Finset.mem_union_left _ (rect_down _ _ h hx hy)
  · obtain ⟨w,hw,he⟩ := Finset.mem_map.mp h
    rw [← he] at hx hy
    have h₁ : u.1 < n := by
      simp only [mem_rect] at hw
      exact lt_of_le_of_lt hx hw.1
    by_cases h₂ : u.2 < n
    · exact Finset.mem_union_left _ (mem_rect.mpr ⟨by omega,h₂⟩)
    · apply Finset.mem_union_right
      refine Finset.mem_map.mpr ⟨(u.1,u.2-n), mem_rect.mpr ⟨h₁, ?_⟩, ?_⟩
      · have hh := (mem_rect.mp hw).2
        change u.2 ≤ w.2 + n at hy
        change u.2 - n < n
        omega
      · simp [Nat.sub_add_cancel (Nat.le_of_not_gt h₂)]

theorem coarse_det_le (n : ℕ) : (lap (bend n)).det ≤ (lap (rect (3*n) n)).det := by
  cases n with
  | zero =>
    have h : bend 0 = rect (3*0) 0 := by simp [bend, rect]
    rw [h]
  | succ k =>
    apply coarse_det_le_of_posDef
    · rw [← coarse_eq_lap]
      exact Tri222565.lap_posDef (bend_down _)
    · rw [← coarse_eq_lap]
      exact Tri222565.lap_posDef (rect_down _ _)

end TriCompare222565


namespace LahTriomino
open OMA.S_mo_222565 Kasteleyn222565 TriCompare222565

theorem numTilings_eq_lap {C : Finset (ℕ × ℕ)} (h : Tri222565.Down C)
    (hc : ∀ p : DominoPerm C, (crossingPairs (pairing C p.val)).card % 2 = edgeExp C p.val % 2) :
    (numTilings (fine C) : ℝ) = (lap C).det := by
  rw [← det_skew_of_cross hc, skewBoard_eq, Matrix.det_neg, abs_mul, abs_pow]
  norm_num
  rw [Tri222565.abs_det_coarse_gramK h, compareLap_eq]

theorem assemble
    (hc : ∀ {C : Finset (ℕ × ℕ)}, Tri222565.Down C →
      ∀ p : DominoPerm C, (crossingPairs (pairing C p.val)).card % 2 = edgeExp C p.val % 2)
    (hcmp : ∀ n : ℕ, (lap (bend n)).det ≤ (lap (rect (3*n) n)).det) :
    ∀ n : ℕ, numTilings (LShape n) ≤ numTilings (IShape n) := by
  intro n
  have hL := numTilings_eq_lap (coarseL_down n) (hc (coarseL_down n))
  have hI := numTilings_eq_lap (coarseI_down n) (hc (coarseI_down n))
  rw [fine_coarseL, coarseL_eq_bend] at hL
  rw [fine_coarseI, coarseI_eq_rect] at hI
  exact_mod_cast hL.trans_le ((hcmp n).trans_eq hI.symm)

end LahTriomino


namespace LahTriomino
open OMA.S_mo_222565 Kasteleyn222565 Domino222565

theorem cross_parity {C : Finset (ℕ × ℕ)} (hC : Tri222565.Down C) (p : DominoPerm C) :
    (crossingPairs (pairing C p.val)).card % 2 = edgeExp C p.val % 2 := by
  let f := (pairedTiling p).val
  have hinv : Function.Involutive f := fun a => ((pairedTiling p).property a).2
  have hadj : ∀ a, Adj (f a).val a.val := fun a => ((pairedTiling p).property a).1
  have horder (a b : fine C) : before a b ↔ pairOrder C a < pairOrder C b :=
    (pairOrder_lt_iff a b).symm
  have hpair (i : Fin (pairIdx C)) :
      f ((pairOrder C).symm (pairing C p.val (i,0))) =
        (pairOrder C).symm (pairing C p.val (i,1)) := by
    simp only [pairing_zero, pairing_one, Equiv.symm_apply_apply, f, pairedTiling_white]
  rw [crossingPairs_card_of_pairing f (pairOrder C) (pairing C p.val) horder hinv hpair,
    orderedCrosses_parity f (fine_left_closed hC) hinv hadj, edgeExp_verticalSum]
  congr 1
  rw [vStarts, Finset.sum_filter]
  rfl

theorem complete : ∀ n : ℕ, numTilings (LShape n) ≤ numTilings (IShape n) :=
  assemble (fun hC p => cross_parity hC p) TriCompare222565.coarse_det_le

end LahTriomino

theorem OMA.solution : type_of% @OMA.S_mo_222565.main := LahTriomino.complete
