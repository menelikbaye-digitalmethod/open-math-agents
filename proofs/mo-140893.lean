import OMAStatements.S_mo_140893
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

open scoped BigOperators
open LaurentPolynomial TrivSqZeroExt Equiv Equiv.Perm
open OMA.S_mo_140893

namespace OMA.S_mo_140893

noncomputable section

private abbrev Jet := DualNumber ℤ

private def jetPowers : Multiplicative ℤ →* Jetˣ where
  toFun k :=
    { val := ⟨1, k.toAdd⟩
      inv := ⟨1, -k.toAdd⟩
      val_inv := by
        apply TrivSqZeroExt.ext
        · rfl
        · change 1 * (-k.toAdd) + k.toAdd * 1 = 0
          simp
      inv_val := by
        apply TrivSqZeroExt.ext
        · rfl
        · change 1 * k.toAdd + (-k.toAdd) * 1 = 0
          simp }
  map_one' := by apply Units.ext; rfl
  map_mul' k l := by
    apply Units.ext
    apply TrivSqZeroExt.ext
    · rfl
    · change k.toAdd + l.toAdd = 1 * l.toAdd + k.toAdd * 1
      simp [add_comm]

private def jet : Laurent →+* Jet :=
  LaurentPolynomial.eval₂ (Int.castRingHom Jet) (jetPowers (Multiplicative.ofAdd 1))

private theorem jet_T (k : ℤ) : jet (T k) = ⟨1, k⟩ := by
  rw [jet, LaurentPolynomial.eval₂_T, ← map_zpow,
    ← ofAdd_zsmul, zsmul_eq_mul, mul_one]
  rfl

private theorem jet_C (k : ℤ) : jet (C k) = (k : Jet) :=
  LaurentPolynomial.eval₂_C _ _ _

private theorem jet_fst_T (k : ℤ) : (jet (T k)).fst = 1 := by rw [jet_T]; rfl

private theorem jet_snd_T (k : ℤ) : (jet (T k)).snd = k := by rw [jet_T]; rfl

private theorem jet_fst_add (a b : Laurent) :
    (jet (a + b)).fst = (jet a).fst + (jet b).fst := by rw [map_add]; rfl

private theorem jet_snd_add (a b : Laurent) :
    (jet (a + b)).snd = (jet a).snd + (jet b).snd := by rw [map_add]; rfl

private theorem jet_fst_sub (a b : Laurent) :
    (jet (a - b)).fst = (jet a).fst - (jet b).fst := by rw [map_sub]; rfl

private theorem jet_snd_sub (a b : Laurent) :
    (jet (a - b)).snd = (jet a).snd - (jet b).snd := by rw [map_sub]; rfl

private theorem jet_fst_neg (a : Laurent) :
    (jet (-a)).fst = -(jet a).fst := by rw [map_neg]; rfl

private theorem Crossing.left_ne_right {n : ℕ} (c : Crossing n) : c.left ≠ c.right := by
  intro h
  have hn := c.adjacent
  rw [h] at hn
  omega

private theorem const_of_fixed {n : ℕ} (p : Perm (Fin (n + 1)))
    (hp : ∀ i j, p.SameCycle i j) (x : Colors (n + 1)) (h : x ∘ p = x) :
    x = Function.const _ (x 0) := by
  ext i
  obtain ⟨k, hk⟩ := (hp 0 i).exists_nat_pow_eq
  have step (a : Fin (n + 1)) : x (p a) = x a := congrFun h a
  have eqn (k : ℕ) : x ((p ^ k) 0) = x 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply, step, ih]
  simpa [← hk] using eqn k

/-- Cutting a cyclic strand permutation at two distinct strands gives two coloring classes.
Prescribing colors at the cut strands determines a unique coloring of the cut permutation. -/
private theorem cut_coloring {n : ℕ} (p : Perm (Fin (n + 1)))
    (hp : ∀ i j, p.SameCycle i j) {i j : Fin (n + 1)} (hij : i ≠ j) (a b : Bool) :
    ∃! x : Colors (n + 1), x ∘ (p * Equiv.swap i j) = x ∧ x i = a ∧ x j = b := by
  classical
  let N := n + 1
  have hcycle : p.IsCycleOn (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)) := by
    rw [Finset.coe_univ]
    exact ⟨p.bijective.bijOn_univ, fun _ _ _ _ => hp _ _⟩
  have hall (z : Fin N) : ∃ k < N, (p ^ k) i = z := by
    simpa [N] using hcycle.exists_pow_eq (Finset.mem_univ i) (Finset.mem_univ z)
  let r (k : ℕ) := (p ^ k) i
  have r0 : r 0 = i := by simp [r]
  have rN : r N = i := by
    simpa [r, N] using hcycle.pow_card_apply (Finset.mem_univ i)
  have rs (k : ℕ) : r (k + 1) = p (r k) := by simp [r, pow_succ', mul_apply]
  have rinj {k l : ℕ} (hk : k < N) (hl : l < N) (he : r k = r l) : k = l := by
    have hm := (hcycle.pow_apply_eq_pow_apply (Finset.mem_univ i)).mp he
    simpa [Nat.ModEq, N, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] using hm
  obtain ⟨d, hd, rd⟩ := hall j
  change r d = j at rd
  have hd0 : 0 < d := by
    by_contra! h
    have : d = 0 := by omega
    exact hij (r0.symm.trans (this ▸ rd))
  let e : Fin N ≃ Fin N := Equiv.ofBijective (fun k : Fin N => r k)
    ⟨fun k l h => Fin.ext (rinj k.isLt l.isLt h),
      fun z => by obtain ⟨k, hk, he⟩ := hall z; exact ⟨⟨k, hk⟩, he⟩⟩
  let mark (k : ℕ) := if 0 < k ∧ k ≤ d then b else a
  let x : Colors N := fun z => mark (e.symm z).val
  have hx (k : ℕ) (hk : k < N) : x (r k) = mark k := by
    change mark (e.symm (e ⟨k, hk⟩)).val = _
    rw [e.symm_apply_apply]
  have hxi : x i = a := by rw [← r0, hx 0 (by omega)]; simp [mark]
  have hxj : x j = b := by rw [← rd, hx d hd]; simp [mark, hd0]
  have hxN : x (r N) = mark N := by rw [rN, hxi]; simp [mark, not_le_of_gt hd]
  have hxl (k : ℕ) (hk : k ≤ N) : x (r k) = mark k := by
    rcases hk.lt_or_eq with h | rfl
    · exact hx k h
    · exact hxN
  let q := p * Equiv.swap i j
  have qi : q i = r (d + 1) := by simp [q, mul_apply, rs, rd]
  have qj : q j = r 1 := by simp [q, mul_apply, rs, r0]
  have qother (k : ℕ) (hk : k < N) (hk0 : k ≠ 0) (hkd : k ≠ d) :
      q (r k) = r (k + 1) := by
    change p (Equiv.swap i j (r k)) = r (k + 1)
    rw [Equiv.swap_apply_of_ne_of_ne, rs]
    · intro h; exact hk0 (rinj hk (by omega) (h.trans r0.symm))
    · intro h; exact hkd (rinj hk hd (h.trans rd.symm))
  refine ⟨x, ⟨?_, hxi, hxj⟩, ?_⟩
  · funext z
    change x (q z) = x z
    obtain ⟨k, hk, h⟩ := hall z
    change r k = z at h
    rw [← h]
    by_cases hk0 : k = 0
    · subst k
      rw [r0, qi, hxl _ (by omega), hxi]
      simp [mark]
    by_cases hkd : k = d
    · subst k
      rw [rd, qj, hxl _ (by omega), hxj]
      simp [mark, show 1 ≤ d by omega]
    · rw [qother k hk hk0 hkd, hxl _ (by omega), hx k hk]
      have hm : (0 < k + 1 ∧ k + 1 ≤ d) ↔ (0 < k ∧ k ≤ d) := by omega
      simp only [mark, hm]
  · intro y ⟨hy, hyi, hyj⟩
    have step (z : Fin N) : y (q z) = y z := congrFun hy z
    have hval (k : ℕ) (hk : k < N) : y (r k) = mark k := by
      induction k with
      | zero => simp [r0, hyi, mark]
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst k
          rw [← qj, step, hyj]
          simp [mark, show 1 ≤ d by omega]
        by_cases hkd : k = d
        · subst k
          rw [← qi, step, hyi]
          simp [mark]
        · rw [← qother k (by omega) hk0 hkd, step, ih (by omega)]
          have hm : (0 < k + 1 ∧ k + 1 ≤ d) ↔ (0 < k ∧ k ≤ d) := by omega
          simp only [mark, hm]
    funext z
    obtain ⟨k, hk, h⟩ := hall z
    change r k = z at h
    rw [← h, hval k hk, hx k hk]

private abbrev ColorMatrix (n : ℕ) (R : Type) := Matrix (Colors n) (Colors n) R

private def valueMatrix {n : ℕ} (M : ColorMatrix n Laurent) : ColorMatrix n ℤ :=
  M.map fun x => (jet x).fst

private def slopeMatrix {n : ℕ} (M : ColorMatrix n Laurent) : ColorMatrix n ℤ :=
  M.map fun x => (jet x).snd

private def permMatrix {n : ℕ} (p : Perm (Fin n)) : ColorMatrix n ℤ := by
  classical
  exact Matrix.of fun x y => if y = x ∘ p then 1 else 0

private theorem permMatrix_one {n : ℕ} : permMatrix (1 : Perm (Fin n)) = 1 := by
  classical
  ext x y
  simp [permMatrix, Matrix.one_apply, eq_comm]

private theorem permMatrix_diag {n : ℕ} (p : Perm (Fin n)) (x : Colors n) :
    permMatrix p x x = if x ∘ p = x then 1 else 0 := by
  classical
  by_cases h : x ∘ p = x
  · simp [permMatrix, h]
  · simp [permMatrix, h, Ne.symm h]

private theorem permMatrix_mul_apply {n : ℕ} (p : Perm (Fin n))
    (M : ColorMatrix n ℤ) (x y : Colors n) :
    (permMatrix p * M) x y = M (x ∘ p) y := by
  classical
  simp [permMatrix, Matrix.mul_apply, ite_mul]

private theorem permMatrix_mul {n : ℕ} (p q : Perm (Fin n)) :
    permMatrix p * permMatrix q = permMatrix (p * q) := by
  classical
  ext x y
  rw [permMatrix_mul_apply]
  rfl

private theorem valueMatrix_one {n : ℕ} : valueMatrix (1 : ColorMatrix n Laurent) = 1 := by
  classical
  ext x y
  by_cases h : x = y <;> simp [valueMatrix, Matrix.one_apply, h]

private theorem slopeMatrix_one {n : ℕ} : slopeMatrix (1 : ColorMatrix n Laurent) = 0 := by
  classical
  ext x y
  by_cases h : x = y <;> simp [slopeMatrix, h]

private theorem valueMatrix_mul {n : ℕ} (M N : ColorMatrix n Laurent) :
    valueMatrix (M * N) = valueMatrix M * valueMatrix N := by
  classical
  ext x y
  simp [valueMatrix, Matrix.mul_apply, TrivSqZeroExt.fst_sum]

private theorem slopeMatrix_mul {n : ℕ} (M N : ColorMatrix n Laurent) :
    slopeMatrix (M * N) = slopeMatrix M * valueMatrix N + valueMatrix M * slopeMatrix N := by
  classical
  ext x y
  simp [slopeMatrix, valueMatrix, Matrix.mul_apply, TrivSqZeroExt.snd_sum,
    Finset.sum_add_distrib, add_comm]

private theorem value_crossing {n : ℕ} (c : Crossing n) :
    valueMatrix (crossingMatrix c) = permMatrix c.swap := by
  classical
  ext x y
  change (jet (crossingMatrix c x y)).fst = permMatrix c.swap x y
  simp only [crossingMatrix, permMatrix, Matrix.of_apply]
  split_ifs <;> simp only [jet_fst_add, jet_fst_sub, jet_fst_T, map_zero,
    TrivSqZeroExt.fst_zero, sub_self, add_zero, zero_add]

private theorem slope_crossing_apply {n : ℕ} (c : Crossing n) (x y : Colors n) :
    (slopeMatrix (crossingMatrix c)) x y =
      (if y = x ∘ c.swap then
        if x c.left = x c.right then -2 * c.sign else -4 * c.sign
      else 0) +
      (if y = x ∧ x c.left ≠ x c.right then
        2 * c.sign - colorExponent (x c.left)
      else 0) := by
  classical
  change (jet (crossingMatrix c x y)).snd = _
  simp only [crossingMatrix, Matrix.of_apply]
  split_ifs <;> simp only [jet_snd_add, jet_snd_sub, jet_snd_T, map_zero,
    TrivSqZeroExt.snd_zero, add_zero, zero_add] <;> ring

private theorem sum_fixed {n : ℕ} (p : Perm (Fin (n + 1))) (hp : ∀ i j, p.SameCycle i j)
    (f : Colors (n + 1) → ℤ) :
    (∑ x, if x ∘ p = x then f x else 0) =
      f (Function.const _ false) + f (Function.const _ true) := by
  classical
  let x₀ : Colors (n + 1) := Function.const _ false
  let x₁ : Colors (n + 1) := Function.const _ true
  have hne : x₀ ≠ x₁ := by
    intro h
    have hh := congrFun h 0
    simp [x₀, x₁] at hh
  let g : Colors (n + 1) → ℤ := fun x => if x ∘ p = x then f x else 0
  change ∑ x, g x = f x₀ + f x₁
  have hsum : (∑ x ∈ ({x₀, x₁} : Finset (Colors (n + 1))), g x) = ∑ x, g x := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro x _ hx
    have hf : ¬x ∘ p = x := by
      intro h
      apply hx
      have he := const_of_fixed p hp x h
      rw [he]
      cases x 0 <;> simp [x₀, x₁]
    simp [g, hf]
  rw [← hsum, Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
  simp [g, x₀, x₁, Function.const_comp]

private theorem sum_prescribed {n : ℕ} (p : Perm (Fin (n + 1))) {i j : Fin (n + 1)}
    (a b : Bool) (h : ∃! x : Colors (n + 1), x ∘ p = x ∧ x i = a ∧ x j = b)
    (t : ℤ) :
    (∑ x : Colors (n + 1), if x ∘ p = x ∧ x i = a ∧ x j = b then t else 0) = t := by
  classical
  obtain ⟨x, hx, huniq⟩ := h
  rw [Finset.sum_eq_single x]
  · simp [hx]
  · intro y _ hy
    simp [show ¬(y ∘ p = y ∧ y i = a ∧ y j = b) from fun hy' => hy (huniq y hy')]
  · simp

private theorem trace_crossing_slope {n : ℕ} (c : Crossing (n + 1))
    (p : Perm (Fin (n + 1))) (hp : ∀ i j, (p * c.swap).SameCycle i j) :
    Matrix.trace (permMatrix p * slopeMatrix (crossingMatrix c)) = 0 := by
  classical
  have hswap : c.swap * c.swap = 1 := by simp [Crossing.swap]
  have hs (a b : Bool) :
      ∃! x : Colors (n + 1), x ∘ p = x ∧ x c.left = a ∧ x c.right = b := by
    have h := cut_coloring (p * c.swap) hp c.left_ne_right a b
    change ∃! x : Colors (n + 1),
      x ∘ ((p * c.swap) * c.swap) = x ∧ x c.left = a ∧ x c.right = b at h
    simpa only [mul_assoc, hswap, mul_one] using h
  simp only [Matrix.trace, Matrix.diag, permMatrix_mul_apply, slope_crossing_apply]
  have hsum (x : Colors (n + 1)) :
      (if x = (x ∘ p) ∘ c.swap then
        if (x ∘ p) c.left = (x ∘ p) c.right then -2 * c.sign else -4 * c.sign
      else 0) +
      (if x = x ∘ p ∧ (x ∘ p) c.left ≠ (x ∘ p) c.right then
        2 * c.sign - colorExponent ((x ∘ p) c.left)
      else 0) =
      (if x ∘ (p * c.swap) = x then -2 * c.sign else 0) +
      (if x ∘ p = x ∧ x c.left = false ∧ x c.right = true then 2 * c.sign - 2 else 0) +
      (if x ∘ p = x ∧ x c.left = true ∧ x c.right = false then 2 * c.sign + 2 else 0) := by
    have hcomp : (x ∘ p) ∘ c.swap = x ∘ (p * c.swap) := rfl
    rw [hcomp]
    have hfirst :
        (if x = x ∘ (p * c.swap) then
          if (x ∘ p) c.left = (x ∘ p) c.right then -2 * c.sign else -4 * c.sign
        else 0) = (if x ∘ (p * c.swap) = x then -2 * c.sign else 0) := by
      by_cases hf : x ∘ (p * c.swap) = x
      · simp only [if_pos hf, if_pos hf.symm]
        have he := const_of_fixed _ hp x hf
        rw [he]
        simp
      · simp only [if_neg hf, if_neg (Ne.symm hf)]
    rw [hfirst]
    by_cases hx : x ∘ p = x
    · simp only [hx, eq_self, true_and]
      cases x c.left <;> cases x c.right <;> simp [colorExponent]
    · simp only [hx, Ne.symm hx, false_and, if_false, add_zero]
  simp_rw [hsum, Finset.sum_add_distrib, sum_fixed _ hp,
    sum_prescribed p false true (hs false true), sum_prescribed p true false (hs true false)]
  ring

private theorem value_braid {n : ℕ} (w : List (Crossing n)) :
    valueMatrix (braidMatrix w) = permMatrix (strandPerm w) := by
  induction w with
  | nil => rw [braidMatrix, strandPerm, List.map_nil, List.map_nil, List.prod_nil, List.prod_nil,
      valueMatrix_one, permMatrix_one]
  | cons c w ih =>
    change valueMatrix (crossingMatrix c * braidMatrix w) = permMatrix (c.swap * strandPerm w)
    rw [valueMatrix_mul, value_crossing, ih, permMatrix_mul]

/-- Each first-order crossing contribution to the trace vanishes for a one-component closure. -/
private theorem trace_braid_slope {n : ℕ} (w : List (Crossing (n + 1)))
    (p q : Perm (Fin (n + 1))) (h : ∀ i j, (p * strandPerm w * q).SameCycle i j) :
    Matrix.trace (permMatrix p * slopeMatrix (braidMatrix w) * permMatrix q) = 0 := by
  induction w generalizing p q with
  | nil => simp [braidMatrix, slopeMatrix_one]
  | cons c w ih =>
    change Matrix.trace
      (permMatrix p * slopeMatrix (crossingMatrix c * braidMatrix w) * permMatrix q) = 0
    have hwhole : ∀ i j, (p * (c.swap * strandPerm w) * q).SameCycle i j := h
    have htail : ∀ i j, ((p * c.swap) * strandPerm w * q).SameCycle i j := by
      simpa only [mul_assoc] using hwhole
    have hrotate : ∀ i j, ((strandPerm w * q * p) * c.swap).SameCycle i j := by
      intro i j
      have hh := (hwhole ((p * c.swap) i) ((p * c.swap) j)).conj (g := (p * c.swap)⁻¹)
      convert hh using 1
      · group
      · simp
      · simp
    rw [slopeMatrix_mul, value_braid, value_crossing, mul_add, add_mul, Matrix.trace_add]
    have hleft :
        Matrix.trace
          (permMatrix p * (slopeMatrix (crossingMatrix c) * permMatrix (strandPerm w)) *
            permMatrix q) = 0 := by
      calc
        _ = Matrix.trace ((permMatrix p * slopeMatrix (crossingMatrix c)) *
            (permMatrix (strandPerm w) * permMatrix q)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (((permMatrix (strandPerm w) * permMatrix q) * permMatrix p) *
            slopeMatrix (crossingMatrix c)) := by
              rw [Matrix.trace_mul_comm]
              simp only [Matrix.mul_assoc]
        _ = 0 := by
          rw [permMatrix_mul, permMatrix_mul]
          exact trace_crossing_slope c _ hrotate
    rw [hleft, zero_add, ← Matrix.mul_assoc, permMatrix_mul]
    exact ih (p * c.swap) q htail

private theorem numerator_jet {n : ℕ} (w : List (Crossing (n + 1))) (hw : IsKnot w) :
    (jet (normalizedNumerator w)).snd = 0 ∧ (jet (normalizedNumerator w)).fst ≠ 0 := by
  classical
  let z : Laurent := ∑ x, colorWeight x * braidMatrix w x x
  have hv : (jet z).fst = 2 := by
    simp only [z, map_sum, TrivSqZeroExt.fst_sum]
    simp_rw [map_mul, TrivSqZeroExt.fst_mul, colorWeight, jet_T, TrivSqZeroExt.fst_mk, one_mul]
    change ∑ x, valueMatrix (braidMatrix w) x x = 2
    rw [value_braid]
    simp only [permMatrix_diag]
    simpa using sum_fixed (strandPerm w) hw (fun _ => 1)
  have hs : (jet z).snd = 0 := by
    simp only [z, map_sum, TrivSqZeroExt.snd_sum]
    simp_rw [map_mul, DualNumber.snd_mul, colorWeight, jet_T, TrivSqZeroExt.fst_mk,
      TrivSqZeroExt.snd_mk, one_mul]
    change
      (∑ x, (slopeMatrix (braidMatrix w) x x +
        (∑ i, colorExponent (x i)) * valueMatrix (braidMatrix w) x x)) = 0
    rw [Finset.sum_add_distrib]
    have ht : Matrix.trace (slopeMatrix (braidMatrix w)) = 0 := by
      have h := trace_braid_slope w 1 1 (by simpa [IsKnot] using hw)
      simpa only [permMatrix_one, Matrix.one_mul, Matrix.mul_one] using h
    change Matrix.trace (slopeMatrix (braidMatrix w)) + _ = 0
    rw [ht, zero_add, value_braid]
    simp only [permMatrix_diag, mul_ite, mul_one, mul_zero]
    rw [sum_fixed (strandPerm w) hw]
    simp [colorExponent, Finset.sum_const]
  change (jet ((-1) ^ (n + 1 + w.length) * z)).snd = 0 ∧
    (jet ((-1) ^ (n + 1 + w.length) * z)).fst ≠ 0
  constructor
  · simp [map_mul, map_pow, hs]
  · simp [map_mul, map_pow, TrivSqZeroExt.fst_pow, hv]

private def monomialUnits : Multiplicative ℤ →* Laurentˣ where
  toFun k :=
    { val := T k.toAdd
      inv := T (-k.toAdd)
      val_inv := by rw [← T_add, add_neg_cancel, T_zero]
      inv_val := by rw [← T_add, neg_add_cancel, T_zero] }
  map_one' := by apply Units.ext; exact T_zero
  map_mul' k l := by apply Units.ext; exact T_add k.toAdd l.toAdd

private theorem monomialUnits_apply (k : ℤ) :
    (↑(monomialUnits (Multiplicative.ofAdd k)) : Laurent) = T k := rfl

private theorem jet_twist (k : ℤ) :
    jet (↑(twistUnit ^ k) : Laurent) =
      (↑(↑(Int.negOnePow k) : ℤ) : Jet) * ⟨1, 3 * k⟩ := by
  have hbase : twistUnit =
      Units.map (LaurentPolynomial.C : ℤ →+* Laurent).toMonoidHom (-1) *
        monomialUnits (Multiplicative.ofAdd 3) := by
    apply Units.ext
    simp [twistUnit, monomialUnits]
  rw [hbase, mul_zpow, ← map_zpow, ← map_zpow, ← ofAdd_zsmul]
  rw [Units.val_mul, Units.coe_map, ← Int.negOnePow_def, monomialUnits_apply, map_mul]
  change jet (C (↑(Int.negOnePow k) : ℤ)) * jet (T (k • (3 : ℤ))) = _
  have hexp : k • (3 : ℤ) = 3 * k := (zsmul_eq_mul _ _).trans (mul_comm _ _)
  rw [hexp, jet_C, jet_T]

private theorem circle_ne_zero :
    algebraMap Laurent (FractionRing Laurent) circleFactor ≠ 0 := by
  intro h
  have h' := (IsFractionRing.injective Laurent (FractionRing Laurent))
    (h.trans (map_zero _).symm)
  have hj := congrArg (fun f : Laurent => (jet f).fst) h'
  have : (-2 : ℤ) = 0 := by
    simpa only [circleFactor, jet_fst_sub, jet_fst_neg, jet_fst_T, map_zero,
      TrivSqZeroExt.fst_zero, show -(1 : ℤ) - 1 = -2 by decide] using hj
  omega

end
end OMA.S_mo_140893

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_140893.main) := by
  rintro ⟨n, m, u, v, hu, hv, ⟨k, hk⟩, hne⟩
  let ι := algebraMap Laurent (FractionRing Laurent)
  let l := k + writhe v - writhe u
  have hc : ι (↑(twistUnit ^ (-writhe u))) * ι (↑(twistUnit ^ writhe u)) = 1 := by
    rw [← map_mul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, map_one]
  have hshift :
      normalizedBracket u = ι (↑(twistUnit ^ l)) * normalizedBracket v := by
    calc
      normalizedBracket u = ι (↑(twistUnit ^ (-writhe u))) * bracket u := by
        rw [bracket, ← mul_assoc, hc, one_mul]
      _ = _ := by
        rw [hk, bracket]
        dsimp only [l]
        rw [sub_eq_add_neg, zpow_add, zpow_add]
        simp only [Units.val_mul, map_mul]
        ring
  have hnum : normalizedNumerator u = (↑(twistUnit ^ l) : Laurent) * normalizedNumerator v := by
    apply IsFractionRing.injective Laurent (FractionRing Laurent)
    apply (div_left_inj' circle_ne_zero).mp
    simpa only [normalizedBracket, map_mul, mul_div_assoc] using hshift
  have hjet := congrArg (fun f : Laurent => (jet f).snd) hnum
  rw [map_mul, DualNumber.snd_mul, (numerator_jet u hu).1, (numerator_jet v hv).1,
    mul_zero, zero_add, jet_twist] at hjet
  change 0 = (((↑(Int.negOnePow l) : ℤ) * (3 * l) + 0) *
    (jet (normalizedNumerator v)).fst) at hjet
  rw [add_zero] at hjet
  have hunit : (↑(Int.negOnePow l) : ℤ) ≠ 0 := Units.ne_zero _
  have hl : l = 0 := by
    rcases mul_eq_zero.mp hjet.symm with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact False.elim (hunit h)
      · omega
    · exact False.elim ((numerator_jet v hv).2 h)
  rw [hl, zpow_zero, Units.val_one, map_one, one_mul] at hshift
  exact hne hshift
