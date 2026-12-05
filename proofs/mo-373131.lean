import OMAStatements.S_mo_373131
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases

/-!
Normalize the one-dimensional corners in descending row order. The unique
right-socle endpoint determines a compatible diagonal change of basis. A
unital algebra isomorphism permutes the diagonal characters, and the trace
of the map z ↦ (x z) y recovers each corner dimension. The final component
gives a finite Boolean test for existence of a multiplication table.
Source: https://mathoverflow.net/questions/373131
-/


namespace OMA.S_mo_373131

variable {n : ℕ} {K : Type} [Field K] {C : Pattern n} {t u : Table n K}

/-- A supported corner extends nontrivially to the unique terminal corner of its row. -/
private theorem reachesEndpoint (hC : shape C) (ht : algebraTable C t) (i r : Fin n)
    (uniqueTerminal : ∀ j, (C i j = true ∧ ∀ k, k ≠ j → ¬ t i j k ≠ 0) → j = r)
    (j : Fin n) (hj : C i j = true) : t i j r ≠ 0 := by
  by_cases h : j = r
  · subst j
    simp [ht.2.2.1 i r, hj]
  · obtain ⟨k, hkj, hk⟩ : ∃ k, k ≠ j ∧ t i j k ≠ 0 := by
      by_contra hex
      exact h (uniqueTerminal j ⟨hj, fun k hkj hk => hex ⟨k, hkj, hk⟩⟩)
    have hs := ht.1.1 i j k hk
    have hjk : j < k := lt_of_le_of_ne (hC.2.2.1 j k hs.2.1) (Ne.symm hkj)
    have hn := mul_ne_zero hk (reachesEndpoint hC ht i r uniqueTerminal k hs.2.2)
    rw [ht.2.2.2 i j k r] at hn
    exact (mul_ne_zero_iff.mp hn).2
termination_by n - j.val
decreasing_by
  change j.val < k.val at hjk
  have := k.isLt
  omega

/-- The maximum of the supported row is a nonzero product endpoint for every corner. -/
theorem normalization_rowEndpoint (hC : shape C) (ht : algebraTable C t) (i : Fin n) :
    ∃ r, C i r = true ∧ (∀ j, C i j = true → j ≤ r) ∧
      ∀ j, C i j = true → t i j r ≠ 0 := by
  obtain ⟨r, hr, hu⟩ := ht.1.2.2 i
  have reach := reachesEndpoint hC ht i r hu
  exact ⟨r, hr.1, fun j hj => hC.2.2.1 j r (ht.1.1 i j r (reach j hj)).2.1, reach⟩

/-- The endpoint depends only on C, so both tables extend to the same vertex. -/
theorem normalization_commonEndpoints (hC : shape C) (ht : algebraTable C t)
    (hu : algebraTable C u) :
    ∃ E : Fin n → Fin n, ∀ i, C i (E i) = true ∧
      (∀ j, C i j = true → j ≤ E i) ∧
      ∀ j, C i j = true → t i j (E i) ≠ 0 ∧ u i j (E i) ≠ 0 := by
  classical
  choose E hE hmax hreach using normalization_rowEndpoint hC ht
  refine ⟨E, fun i => ⟨hE i, hmax i, ?_⟩⟩
  obtain ⟨r, hr, hmax', hreach'⟩ := normalization_rowEndpoint hC hu i
  have heq : r = E i := le_antisymm (hmax i r hr) (hmax' _ (hE i))
  subst r
  exact fun j hj => ⟨hreach i j hj, hreach' j hj⟩

private def rowScale (C : Pattern n) (t u : Table n K) (E : Fin n → Fin n)
    (i j : Fin n) : K :=
  if _h : C i j = true ∧ i < j then
    t i j (E i) / (rowScale C t u E j (E i) * u i j (E i))
  else 1
termination_by n - i.val
decreasing_by
  exact Nat.sub_lt_sub_left i.isLt (show i.val < j.val from _h.2)

private theorem scaleNeZero (E : Fin n → Fin n)
    (reach : ∀ i j, C i j = true → t i j (E i) ≠ 0 ∧ u i j (E i) ≠ 0)
    (i j : Fin n) : rowScale C t u E i j ≠ 0 := by
  rw [rowScale]
  split
  next h =>
    exact div_ne_zero (reach i j h.1).1
      (mul_ne_zero (scaleNeZero E reach j (E i)) (reach i j h.1).2)
  next => exact one_ne_zero
termination_by n - i.val
decreasing_by
  exact Nat.sub_lt_sub_left i.isLt (show i.val < j.val from (‹C i j = true ∧ i < j›).2)

private theorem scaleDiagonal (E : Fin n → Fin n) (i : Fin n) :
    rowScale C t u E i i = 1 := by
  rw [rowScale]
  simp

private theorem scaleAtEndpoint (E : Fin n → Fin n)
    (reach : ∀ i j, C i j = true → t i j (E i) ≠ 0 ∧ u i j (E i) ≠ 0)
    {i j : Fin n} (hs : C i j = true) (hlt : i < j) :
    rowScale C t u E i j * (rowScale C t u E j (E i) * u i j (E i)) =
      t i j (E i) := by
  conv_lhs => lhs; rw [rowScale, dif_pos ⟨hs, hlt⟩]
  exact div_mul_cancel₀ _ (mul_ne_zero (scaleNeZero E reach _ _) (reach i j hs).2)

private theorem scaleRespectsProduct (hC : shape C) (ht : algebraTable C t)
    (hu : algebraTable C u) (E : Fin n → Fin n)
    (reach : ∀ i j, C i j = true → t i j (E i) ≠ 0 ∧ u i j (E i) ≠ 0)
    (i j k : Fin n) (hij : C i j = true) (hjk : C j k = true) (hik : C i k = true) :
    t i j k * rowScale C t u E i k =
      rowScale C t u E i j * rowScale C t u E j k * u i j k := by
  by_cases he : i = j
  · subst j
    simp [ht.2.1 i k, hu.2.1 i k, hik, scaleDiagonal]
  · have hlt := lt_of_le_of_ne (hC.2.2.1 i j hij) he
    have hlt' := lt_of_lt_of_le hlt (hC.2.2.1 j k hjk)
    let s := rowScale C t u E
    let r := E i
    have hjr : C j r = true := (ht.1.1 i j r (reach i j hij).1).2.1
    have hkr : C k r = true := (ht.1.1 i k r (reach i k hik).1).2.1
    have ih := scaleRespectsProduct hC ht hu E reach j k r hjk hkr hjr
    have normJ := scaleAtEndpoint E reach hij hlt
    have normK := scaleAtEndpoint E reach hik hlt'
    change s i j * (s j r * u i j r) = t i j r at normJ
    change s i k * (s k r * u i k r) = t i k r at normK
    change t i j k * s i k = s i j * s j k * u i j k
    apply mul_right_cancel₀ (mul_ne_zero (scaleNeZero E reach k r) (reach i k hik).2)
    calc
      t i j k * s i k * (s k r * u i k r) = t i j k * t i k r := by
        rw [mul_assoc, normK]
      _ = t j k r * t i j r := ht.2.2.2 i j k r
      _ = (t j k r * s j r) * s i j * u i j r := by
        rw [← normJ]
        ac_rfl
      _ = (s j k * s k r * u j k r) * s i j * u i j r := by rw [ih]
      _ = (s i j * s j k * s k r) * (u j k r * u i j r) := by ac_rfl
      _ = (s i j * s j k * s k r) * (u i j k * u i k r) := by rw [hu.2.2.2 i j k r]
      _ = s i j * s j k * u i j k * (s k r * u i k r) := by ac_rfl
termination_by n - i.val
decreasing_by
  change i.val < j.val at hlt
  have := j.isLt
  omega

/-- Diagonal change of basis for two algebra tables having the same triangular shape. -/
theorem normalization_samePattern (hC : shape C) (ht : algebraTable C t)
    (hu : algebraTable C u) :
    ∃ s : Fin n → Fin n → K, (∀ i j, s i j ≠ 0) ∧ (∀ i, s i i = 1) ∧
      ∀ i j k, C i j = true → C j k = true → C i k = true →
        t i j k * s i k = s i j * s j k * u i j k := by
  obtain ⟨E, hE⟩ := normalization_commonEndpoints hC ht hu
  have reach := fun i => (hE i).2.2
  exact ⟨rowScale C t u E, scaleNeZero E reach, scaleDiagonal E,
    scaleRespectsProduct hC ht hu E reach⟩

end OMA.S_mo_373131

open OMA.S_mo_373131

namespace ComboIsomorphism

abbrev Cell {n : ℕ} (C : Pattern n) := {z : Fin n × Fin n // C z.1 z.2 = true}
variable {n m : ℕ} {C : Pattern n} {D : Pattern m} (p : Fin n ≃ Fin m)
variable (h : ∀ i j, C i j = D (p i) (p j))

def move : Cell C ≃ Cell D where
  toFun z := ⟨(p z.val.1,p z.val.2), (h _ _).symm.trans z.property⟩
  invFun z := ⟨(p.symm z.val.1,p.symm z.val.2), by rw [h]; simpa using z.property⟩
  left_inv _ := by apply Subtype.ext; simp
  right_inv _ := by apply Subtype.ext; simp

variable {K : Type} [Field K] (s : Fin n → Fin n → K)
variable (hs : ∀ i j, C i j = true → s i j ≠ 0)

noncomputable def scaleMove : Carrier C K ≃ₗ[K] Carrier D K where
  toFun x z := let k := (move p h).symm z; s k.val.1 k.val.2 * x k
  invFun y k := (s k.val.1 k.val.2)⁻¹ * y (move p h k)
  left_inv x := by
    funext k
    simp [hs _ _ k.property]
  right_inv y := by
    funext k
    have hn := hs _ _ ((move p h).symm k).property
    simp [hn]
  map_add' x y := by funext z; exact mul_add _ _ _
  map_smul' a x := by funext z; change _ * (a * _) = a * (_ * _); ring

theorem transportedCoeff (x : Carrier C K) (i j : Fin n) :
    coeff (scaleMove p h s hs x) (p i) (p j) = s i j * coeff x i j := by
  by_cases hc : C i j = true
  · have hd := (h i j).symm.trans hc
    simp only [coeff,hc,hd, dite_true]
    change s (p.symm (p i)) (p.symm (p j)) * x _ = s i j * x _
    simp [move]
  · have hd : D (p i) (p j) ≠ true := fun H => hc ((h i j).trans H)
    simp [coeff,hc,hd]

theorem iso_of_gauge (h : ∀ i j, C i j = D (p i) (p j))
    (hs : ∀ i j, C i j = true → s i j ≠ 0) (t : Table n K) (u : Table m K)
    (hd : ∀ i, s i i = 1)
    (hg : ∀ i j k, C i j = true → C j k = true → C i k = true →
      t i j k * s i k = s i j * s j k * u (p i) (p j) (p k)) :
    isomorphic C D t u := by
  classical
  let E := move p h
  let F := scaleMove p h s hs
  refine ⟨F, ?_, ?_⟩
  · funext z
    obtain ⟨k,rfl⟩ := E.surjective z
    change s (E.symm (E k)).val.1 (E.symm (E k)).val.2 * unitVec C K (E.symm (E k)) =
      unitVec D K (E k)
    rw [E.symm_apply_apply]
    simp only [unitVec, E, move, Equiv.coe_fn_mk, p.injective.eq_iff]
    split_ifs with eq
    · rw [eq,hd,mul_one]
    · exact mul_zero _
  · intro x y
    funext z
    obtain ⟨k,rfl⟩ := E.surjective z
    change s (E.symm (E k)).val.1 (E.symm (E k)).val.2 *
      product t x y (E.symm (E k)) = product u (F x) (F y) (E k)
    rw [E.symm_apply_apply]
    change s k.val.1 k.val.2 * (∑ j, coeff x k.val.1 j * coeff y j k.val.2 * t k.val.1 j k.val.2) =
      ∑ a, coeff (F x) (p k.val.1) a * coeff (F y) a (p k.val.2) * u (p k.val.1) a (p k.val.2)
    rw [Finset.mul_sum, ← Equiv.sum_comp p]
    apply Finset.sum_congr rfl
    intro j _
    rw [transportedCoeff,transportedCoeff]
    by_cases hj : C k.val.1 j = true
    · by_cases hl : C j k.val.2 = true
      · have hg' := hg _ _ _ hj hl k.property
        linear_combination coeff x k.val.1 j * coeff y j k.val.2 * hg'
      · simp [coeff,hl]
    · simp [coeff,hj]

end ComboIsomorphism


namespace ComboTransport

theorem pullTable {K : Type} [Field K] {n m : ℕ} {C : Pattern n} {D : Pattern m}
    (p : Fin n ≃ Fin m) (h : ∀ i j, C i j = D (p i) (p j))
    (u : Table m K) (hu : algebraTable D u) :
    algebraTable C (fun i j k => u (p i) (p j) (p k)) := by
  rcases hu with ⟨⟨ht, hcols, hrows⟩, hL, hR, hA⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, fun i j k l => hA _ _ _ _⟩
  · intro i j k a
    simpa only [h] using ht _ _ _ a
  · intro j
    obtain ⟨b,⟨hb,hb'⟩,hun⟩ := hcols (p j)
    refine ⟨p.symm b, ⟨?_,?_⟩,?_⟩
    · simpa [h] using hb
    · intro i hi
      simpa using hb' (p i) (fun he => hi (p.eq_symm_apply.mpr he))
    · rintro i ⟨hi,hi'⟩
      apply p.eq_symm_apply.mpr
      apply hun (p i)
      refine ⟨(h i j).symm.trans hi,?_⟩
      intro x hx
      obtain ⟨y,rfl⟩ := p.surjective x
      exact hi' y (fun hy => hx (congrArg p hy))
  · intro i
    obtain ⟨b,⟨hb,hb'⟩,hun⟩ := hrows (p i)
    refine ⟨p.symm b, ⟨?_,?_⟩,?_⟩
    · simpa [h] using hb
    · intro j hj
      simpa using hb' (p j) (fun he => hj (p.eq_symm_apply.mpr he))
    · rintro j ⟨hj,hj'⟩
      apply p.eq_symm_apply.mpr
      apply hun (p j)
      refine ⟨(h i j).symm.trans hj,?_⟩
      intro x hx
      obtain ⟨y,rfl⟩ := p.surjective x
      exact hj' y (fun hy => hx (congrArg p hy))
  · intro i j; simpa only [h] using hL (p i) (p j)
  · intro i j; simpa only [h] using hR (p i) (p j)

end ComboTransport
namespace ComboClassification
open OMA.S_mo_373131

theorem of_sameCartan {K : Type} [Field K] {n m : ℕ} {C : Pattern n} {D : Pattern m}
    (t : Table n K) (u : Table m K) (hC : shape C) (ht : algebraTable C t)
    (hu : algebraTable D u) (heq : sameCartan C D) : isomorphic C D t u := by
  obtain ⟨p,h⟩ := heq
  have pulled := ComboTransport.pullTable p h u hu
  obtain ⟨s,hs,hd,hg⟩ := normalization_samePattern hC ht pulled
  exact ComboIsomorphism.iso_of_gauge p s h (fun i j _ => hs i j) t u hd hg

end ComboClassification

open OMA.S_mo_373131
namespace ComboInvariant

abbrev Cell {n : ℕ} (C : Pattern n) := {ij : Fin n × Fin n // C ij.1 ij.2 = true}
variable {K : Type} [Field K] {n : ℕ} {C : Pattern n}

def delta (a : Cell C) : Carrier C K := fun b => if a = b then 1 else 0

theorem coeff_delta (a : Cell C) (i j : Fin n) :
    coeff (delta a : Carrier C K) i j = if a.val.1 = i ∧ a.val.2 = j then 1 else 0 := by
  classical
  rcases a with ⟨⟨u,v⟩,ha⟩
  by_cases hi : u = i
  · subst u
    by_cases hj : v = j
    · subst v; simp [coeff,delta,ha]
    · simp [coeff,delta,hj]
  · simp [coeff,delta,hi]

theorem unit_expand (hc : shape C) :
    unitVec C K = ∑ i, delta (⟨(i,i),hc.2.1 i⟩ : Cell C) := by
  classical
  funext a
  rcases a with ⟨⟨u,v⟩,ha⟩
  simp only [unitVec,Finset.sum_apply,delta,Subtype.mk.injEq,Prod.mk.injEq]
  by_cases h : u = v
  · subst v; simp
  · symm
    simpa [h] using Finset.sum_eq_zero (s := Finset.univ)
      (f := fun i : Fin n => if i = u ∧ i = v then (1:K) else 0)
      (fun i _ => if_neg (fun hh => h (hh.1.symm.trans hh.2)))

theorem diagprod (hc : shape C) (t : Table n K) (ht : algebraTable C t)
    (x y : Carrier C K) (i : Fin n) :
    coeff (product t x y) i i = coeff x i i * coeff y i i := by
  classical
  have hii := hc.2.1 i
  change (if _ : C i i = true then _ else _) = _
  rw [dif_pos hii]
  change (∑ j, coeff x i j * coeff y j i * t i j i) = _
  rw [Finset.sum_eq_single i]
  · simp [ht.2.1 i i,hii]
  · intro j _ hj
    by_cases hz : C i j = true
    · have hz' : C j i ≠ true := fun h' => hj (le_antisymm (hc.2.2.1 _ _ h') (hc.2.2.1 _ _ hz))
      simp [coeff,hz']
    · simp [coeff,hz]
  · simp

theorem coeff_unit (hc : shape C) (i : Fin n) : coeff (unitVec C K) i i = 1 := by
  simp [coeff,unitVec,hc.2.1]

theorem sandwich (t : Table n K) (ht : algebraTable C t) (x y : Carrier C K)
    (a : Cell C) :
    product t (product t x (delta a)) y a =
      coeff x a.val.1 a.val.1 * coeff y a.val.2 a.val.2 := by
  classical
  rcases a with ⟨⟨i,j⟩,hij⟩
  change (∑ k, coeff (product t x (delta ⟨(i,j),hij⟩)) i k * coeff y k j * t i k j) = _
  have inner (k : Fin n) : coeff (product t x (delta ⟨(i,j),hij⟩)) i k =
      if j = k then coeff x i i else 0 := by
    by_cases h : j = k
    · subst k
      rw [show coeff (product t x (delta ⟨(i,j),hij⟩)) i j =
          ∑ l, coeff x i l * coeff (delta ⟨(i,j),hij⟩) l j * t i l j by
            simp only [coeff, hij, dite_true, product]]
      simp only [coeff_delta, and_true, eq_self]
      rw [Finset.sum_eq_single i]
      · simp [ht.2.1 i j,hij]
      · intro l _ hl; simp [Ne.symm hl]
      · simp
    · by_cases hk : C i k = true
      · rw [show coeff (product t x (delta ⟨(i,j),hij⟩)) i k =
            ∑ l, coeff x i l * coeff (delta ⟨(i,j),hij⟩) l k * t i l k by
              simp only [coeff, hk, dite_true, product]]
        simp [coeff_delta,h]
      · simp [coeff, hk,h]
  simp_rw [inner]
  rw [Finset.sum_eq_single j]
  · simp [ht.2.2.1 i j,hij]
  · intro k _ hk; simp [Ne.symm hk]
  · simp

def vertex (hc : shape C) (i : Fin n) : Carrier C K := delta ⟨(i,i),hc.2.1 i⟩

theorem vertex_diag (hc : shape C) (i j : Fin n) :
    coeff (vertex hc i : Carrier C K) j j = if i = j then 1 else 0 := by
  simp [vertex, coeff_delta]

theorem vertex_left (hc : shape C) {t : Table n K} (ht : algebraTable C t)
    (i : Fin n) (x : Carrier C K) (a : Cell C) :
    product t (vertex hc i) x a = if i = a.val.1 then x a else 0 := by
  classical
  obtain ⟨⟨r,s⟩,ha⟩ := a
  change (∑ l, coeff (vertex hc i) r l * coeff x l s * t r l s) = _
  by_cases hi : i = r
  · subst r
    rw [Finset.sum_eq_single i]
    · simp [vertex, delta, ht.2.1, ha, coeff, hc.2.1]
    · intro l _ hl; simp [vertex, coeff_delta, Ne.symm hl]
    · simp
  · simp [vertex, coeff_delta, hi]

theorem vertex_right (hc : shape C) {t : Table n K} (ht : algebraTable C t)
    (i : Fin n) (x : Carrier C K) (a : Cell C) :
    product t x (vertex hc i) a = if i = a.val.2 then x a else 0 := by
  classical
  obtain ⟨⟨r,s⟩,ha⟩ := a
  change (∑ l, coeff x r l * coeff (vertex hc i) l s * t r l s) = _
  by_cases hi : i = s
  · subst s
    rw [Finset.sum_eq_single i]
    · simp [vertex, delta, ht.2.2.1, ha, coeff, hc.2.1]
    · intro l _ hl; simp [vertex, coeff_delta, Ne.symm hl]
    · simp
  · simp [vertex, coeff_delta, hi]

theorem vertex_corner (hc : shape C) {t : Table n K} (ht : algebraTable C t)
    (i : Fin n) (x : Carrier C K) :
    product t (product t (vertex hc i) x) (vertex hc i) = coeff x i i • vertex hc i := by
  funext a
  obtain ⟨⟨r,s⟩,ha⟩ := a
  rw [vertex_right hc ht, vertex_left hc ht]
  by_cases hr : i = r <;> by_cases hs : i = s <;>
    simp_all [vertex, delta, coeff, hc.2.1, Pi.smul_apply]

/-- A unital multiplicative linear functional is a diagonal evaluation. -/
theorem character (hc : shape C) {t : Table n K} (ht : algebraTable C t)
    (χ : Carrier C K →ₗ[K] K) (h1 : χ (unitVec C K) = 1)
    (hm : ∀ x y, χ (product t x y) = χ x * χ y) :
    ∃ i, ∀ x, χ x = coeff x i i := by
  classical
  have hsum : (∑ i, χ (vertex hc i)) = 1 := by
    simpa only [unit_expand (K := K) hc, map_sum, vertex] using h1
  obtain ⟨i,hi⟩ : ∃ i, χ (vertex hc i) ≠ 0 := by
    by_contra! h
    simp [h] at hsum
  have hid : product t (vertex hc i) (vertex hc i) = vertex hc i := by
    funext a
    rw [vertex_left hc ht]
    split_ifs with h
    · rfl
    · rcases a with ⟨⟨r,s⟩,ha⟩
      simp_all [vertex,delta]
  have he := hm (vertex hc i) (vertex hc i)
  rw [hid] at he
  have hone : χ (vertex hc i) = 1 := by
    apply mul_left_cancel₀ hi
    simpa only [mul_one] using he.symm
  refine ⟨i,fun x => ?_⟩
  have eq := congrArg χ (vertex_corner hc ht i x)
  simpa only [hm, hone, one_mul, mul_one, map_smul, smul_eq_mul] using eq


variable {m : ℕ} {D : Pattern m}

def diagEval (hc : shape C) (i : Fin n) : Carrier C K →ₗ[K] K :=
  LinearMap.proj ⟨(i,i),hc.2.1 i⟩

theorem diagEval_apply (hc : shape C) (i : Fin n) (x : Carrier C K) :
    diagEval hc i x = coeff x i i := by simp [diagEval, coeff, hc.2.1]

theorem diagonal_pullback (hc : shape C) (hd : shape D) {t : Table n K} {u : Table m K}
    (ht : algebraTable C t) (hu : algebraTable D u) (f : Carrier C K ≃ₗ[K] Carrier D K)
    (h1 : f (unitVec C K) = unitVec D K)
    (hm : ∀ x y, f (product t x y) = product u (f x) (f y)) (r : Fin m) :
    ∃ i, ∀ x, coeff (f x) r r = coeff x i i := by
  let χ := (diagEval hd r).comp f.toLinearMap
  have he (x : Carrier C K) : χ x = coeff (f x) r r := diagEval_apply hd r _
  obtain ⟨i,hi⟩ := character hc ht χ (by rw [he,h1,coeff_unit hd])
    (fun x y => by rw [he,he,he,hm,diagprod hd u hu])
  exact ⟨i,fun x => (he x).symm.trans (hi x)⟩

theorem diag_separates (hc : shape C) {i j : Fin n}
    (h : ∀ x : Carrier C K, coeff x i i = coeff x j j) : i = j := by
  by_contra hij
  simpa [vertex_diag, hij] using h (vertex hc i)

/-- The permutation transports every diagonal coordinate, even if the isomorphism moves
the individual vertex idempotents. -/
theorem vertices_equiv (hc : shape C) (hd : shape D) {t : Table n K} {u : Table m K}
    (ht : algebraTable C t) (hu : algebraTable D u) (f : Carrier C K ≃ₗ[K] Carrier D K)
    (h1 : f (unitVec C K) = unitVec D K)
    (hm : ∀ x y, f (product t x y) = product u (f x) (f y)) :
    ∃ p : Fin n ≃ Fin m, ∀ x i, coeff (f x) (p i) (p i) = coeff x i i := by
  classical
  choose g hg using diagonal_pullback hc hd ht hu f h1 hm
  have hsym x y : f.symm (product u x y) = product t (f.symm x) (f.symm y) := by
    apply f.injective
    simp [hm]
  choose h hh using diagonal_pullback hd hc hu ht f.symm
    (by rw [← h1, f.symm_apply_apply]) hsym
  have hgh (i : Fin n) : g (h i) = i := by
    apply diag_separates (K := K) hc
    intro x
    rw [← hg (h i), ← hh i (f x), f.symm_apply_apply]
  have hhg (j : Fin m) : h (g j) = j := by
    apply diag_separates (K := K) hd
    intro y
    rw [← hh (g j), ← hg j (f.symm y), f.apply_symm_apply]
  refine ⟨⟨h,g,hgh,hhg⟩,fun x i => ?_⟩
  exact (hg (h i) x).trans (by rw [hgh])

private theorem coeff_add (x y : Carrier C K) (i j : Fin n) :
    coeff (x+y) i j = coeff x i j + coeff y i j := by
  by_cases h : C i j = true <;> simp [coeff, h]

private theorem coeff_smul (c : K) (x : Carrier C K) (i j : Fin n) :
    coeff (c • x) i j = c * coeff x i j := by
  by_cases h : C i j = true <;> simp [coeff, h]

def leftMul (t : Table n K) (x : Carrier C K) : Carrier C K →ₗ[K] Carrier C K where
  toFun := product t x
  map_add' a b := by
    funext z
    simp [product, coeff_add, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    funext z
    simp [product, coeff_smul, Finset.mul_sum, mul_left_comm, mul_assoc]

def rightMul (t : Table n K) (y : Carrier C K) : Carrier C K →ₗ[K] Carrier C K where
  toFun := fun a => product t a y
  map_add' a b := by
    funext z
    simp [product, coeff_add, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    funext z
    simp [product, coeff_smul, Finset.mul_sum, mul_assoc]

def sandwichMap (t : Table n K) (x y : Carrier C K) :=
  (rightMul t y).comp (leftMul t x)

theorem sandwich_trace (t : Table n K) (ht : algebraTable C t) (x y : Carrier C K) :
    LinearMap.trace K _ (sandwichMap t x y) =
      ∑ a : Cell C, coeff x a.val.1 a.val.1 * coeff y a.val.2 a.val.2 := by
  classical
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Cell C))]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  have h : Pi.single a (1 : K) = delta a := by
    ext b
    by_cases h : a = b <;> simp [delta, h, eq_comm]
  rw [h]
  exact sandwich t ht x y a

/-- A trace test supported at one ordered pair counts either one coordinate or none. -/
theorem trace_entry {u : Table m K} (hu : algebraTable D u)
    (x y : Carrier D K) (r s : Fin m)
    (hx : ∀ v, coeff x v v = if r = v then 1 else 0)
    (hy : ∀ v, coeff y v v = if s = v then 1 else 0) :
    LinearMap.trace K _ (sandwichMap u x y) = if D r s then 1 else 0 := by
  classical
  rw [sandwich_trace u hu]
  simp_rw [hx,hy]
  by_cases h : D r s = true
  · let a : Cell D := ⟨(r,s),h⟩
    rw [Finset.sum_eq_single a]
    · simp [a,h]
    · intro b _ hb
      by_cases hr : r = b.val.1
      · have hs : s ≠ b.val.2 := fun hs => hb (Subtype.ext (Prod.ext hr.symm hs.symm))
        simp [hs]
      · simp [hr]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hr : r = b.val.1
    · have hs : s ≠ b.val.2 := fun hs => h (hr ▸ hs ▸ b.property)
      simp [hs]
    · simp [hr]

/-- The forward implication of Question 2, over an arbitrary field. -/
theorem sameCartan_of_isomorphic {t : Table n K} {u : Table m K}
    (hc : shape C) (hd : shape D) (ht : algebraTable C t) (hu : algebraTable D u)
    (hf : isomorphic C D t u) : sameCartan C D := by
  classical
  obtain ⟨f,h1,hm⟩ := hf
  obtain ⟨p,hp⟩ := vertices_equiv hc hd ht hu f h1 hm
  refine ⟨p, fun i j => ?_⟩
  let e (i : Fin n) : Carrier C K := vertex hc i
  have he i r : coeff (f (e i)) r r = if p i = r then 1 else 0 := by
    obtain ⟨v,rfl⟩ := p.surjective r
    simp [hp, e, vertex_diag]
  have hconj : f.conj (sandwichMap t (e i) (e j)) = sandwichMap u (f (e i)) (f (e j)) := by
    apply LinearMap.ext
    intro a
    change f (product t (product t (e i) (f.symm a)) (e j)) = _
    simp only [hm, f.apply_symm_apply]
    rfl
  have htrace := LinearMap.trace_conj' (sandwichMap t (e i) (e j)) f
  rw [hconj, trace_entry hu _ _ _ _ (he i) (he j),
    trace_entry ht _ _ _ _ (vertex_diag hc i) (vertex_diag hc j)] at htrace
  cases hC : C i j <;> cases hD : D (p i) (p j) <;> simp_all

end ComboInvariant

open OMA.S_mo_373131

namespace ComboRecognition

/-- Every possible multiplication has a zero pattern. Conversely a consistent
zero pattern gives a multiplication taking only the values zero and one. -/
theorem recognition (K : Type) [Field K] (n : ℕ) (C : Pattern n) :
    (∃ t : Table n K, algebraTable C t) ↔ ∃ b : Table n Bool, certificate C b := by
  classical
  constructor
  · rintro ⟨t,hS,hL,hR,hA⟩
    let b : Table n Bool := fun i j k => decide (t i j k ≠ 0)
    refine ⟨b, ?_, ?_, ?_, ?_⟩
    · simpa [b] using hS
    · intro i j
      cases h : C i j <;> simp [b,hL,h]
    · intro i j
      cases h : C i j <;> simp [b,hR,h]
    · intro i j k l
      have h := congrArg (fun z : K => decide (z ≠ 0)) (hA i j k l)
      simpa [b,mul_ne_zero_iff] using h
  · rintro ⟨b,hS,hL,hR,hA⟩
    let t : Table n K := fun i j k => if b i j k then 1 else 0
    refine ⟨t, ?_, ?_, ?_, ?_⟩
    · simpa [t] using hS
    · intro i j; simp [t,hL]
    · intro i j; simp [t,hR]
    · intro i j k l
      have h := hA i j k l
      change (if b i j k then (1:K) else 0) * (if b i k l then 1 else 0) =
        (if b j k l then 1 else 0) * (if b i j l then 1 else 0)
      split_ifs <;> simp_all

end ComboRecognition

namespace ComboBalance
open OMA.S_mo_373131
variable {n : ℕ} {K : Type} [Field K] {C : Pattern n} {t : Table n K}

private theorem nonzeroTriangle (hC : shape C) (ht : algebraTable C t)
    (E : Fin n → Fin n) (reach : ∀ i j, C i j = true → t i j (E i) ≠ 0)
    (i j k : Fin n) (hij : C i j = true) (hjk : C j k = true) (hik : C i k = true) :
    t i j k ≠ 0 := by
  by_cases eq : i = j
  · subst j; simp [ht.2.1 i k,hik]
  have ltij := lt_of_le_of_ne (hC.2.2.1 i j hij) eq
  have a := reach i j hij
  have b := reach i k hik
  have c := nonzeroTriangle hC ht E reach j k (E i) hjk
    (ht.1.1 i k (E i) b).2.1 (ht.1.1 i j (E i) a).2.1
  have h := mul_ne_zero c a
  rw [← ht.2.2.2 i j k (E i)] at h
  exact (mul_ne_zero_iff.mp h).1
termination_by n - i.val
decreasing_by
  have := j.isLt
  change i.val < j.val at ltij
  omega

theorem canonicalSupport (hC : shape C) (ht : algebraTable C t) (i j k : Fin n) :
    t i j k ≠ 0 ↔ C i j = true ∧ C j k = true ∧ C i k = true := by
  classical
  choose E h using normalization_rowEndpoint hC ht
  exact ⟨ht.1.1 i j k,fun ⟨a,b,c⟩ => nonzeroTriangle hC ht E
    (fun i => (h i).2.2) i j k a b c⟩

def maximalTable (C : Pattern n) : Table n Bool :=
  fun i j k => C i j && C j k && C i k

theorem matrixOnly (hC : shape C) :
    (∃ t : Table n K, algebraTable C t) ↔ certificate C (maximalTable C) := by
  classical
  constructor
  · rintro ⟨t,ht⟩
    have he (i j k) : decide (t i j k ≠ 0) = maximalTable C i j k := by
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq,maximalTable,Bool.and_eq_true,and_assoc] using
        canonicalSupport hC ht i j k
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [← he,decide_eq_true_eq] using ht.1
    · intro i j; rw [← he,ht.2.1]; cases C i j <;> simp
    · intro i j; rw [← he,ht.2.2.1]; cases C i j <;> simp
    · intro i j k l
      have assoc := congrArg (fun a : K => decide (a ≠ 0)) (ht.2.2.2 i j k l)
      simpa [mul_ne_zero_iff,he] using assoc
  · intro h
    exact (ComboRecognition.recognition K n C).2 ⟨_,h⟩

end ComboBalance

namespace ComboDirect
open OMA.S_mo_373131
variable {n : ℕ} (C : Pattern n)

def balanced : Prop :=
  ∀ a b c d : Fin n, C a b = true → C b c = true → C c d = true → C a d = true →
    (C a c = true ↔ C b d = true)

def terminalRows : Prop :=
  ∀ i, ∃! j, C i j = true ∧ ∀ h, h ≠ j → ¬ (C j h = true ∧ C i h = true)

def terminalCols : Prop :=
  ∀ j, ∃! i, C i j = true ∧ ∀ h, h ≠ i → ¬ (C h i = true ∧ C h j = true)

theorem readable (shapeC : shape C) :
    certificate C (ComboBalance.maximalTable C) ↔ balanced C ∧ terminalRows C ∧ terminalCols C := by
  classical
  constructor
  · rintro ⟨⟨_,cols,rows⟩,_,_,assoc⟩
    refine ⟨?_,?_,?_⟩
    · intro a b c d hab hbc hcd had
      have h := assoc a b c d
      have heq : C a c = C b d := by simpa [ComboBalance.maximalTable,hab,hbc,hcd,had] using h
      rw [heq]
    · intro i
      convert rows i using 1
      funext j
      apply propext
      by_cases h : C i j = true <;> simp [ComboBalance.maximalTable,h]
    · intro j
      convert cols j using 1
      funext i
      apply propext
      by_cases h : C i j = true <;> simp [ComboBalance.maximalTable,h]
  · rintro ⟨balance,rows,cols⟩
    refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
    · intro i j k h
      simpa [ComboBalance.maximalTable,and_assoc] using h
    · intro j
      convert cols j using 1
      funext i
      apply propext
      by_cases h : C i j = true <;> simp [ComboBalance.maximalTable,h]
    · intro i
      convert rows i using 1
      funext j
      apply propext
      by_cases h : C i j = true <;> simp [ComboBalance.maximalTable,h]
    · intro i j; simp [ComboBalance.maximalTable,shapeC.2.1]
    · intro i j; simp [ComboBalance.maximalTable,shapeC.2.1]
    · intro a b c d
      by_cases hab : C a b = true <;> by_cases hbc : C b c = true <;>
        by_cases hcd : C c d = true <;> by_cases had : C a d = true <;>
        simp [ComboBalance.maximalTable,hab,hbc,hcd,had]
      exact Bool.eq_iff_iff.mpr (balance a b c d hab hbc hcd had)

end ComboDirect


namespace ComboGrid
open OMA.S_mo_373131

def near (a b : ℕ) : Bool := decide (a ≤ b ∧ b ≤ a+1)
def grid (i j : Fin 9) : Bool :=
  near (i.val / 3) (j.val / 3) && near (i.val % 3) (j.val % 3)
def keep (i j k : Fin 9) : Bool := grid i j && grid j k && grid i k

theorem grid_order {i j : Fin 9} (h : grid i j = true) : i ≤ j := by
  simp [grid, near] at h
  omega

theorem grid_shape : shape grid := by
  refine ⟨by decide, fun i => by simp [grid, near], fun _ _ h => grid_order h, ?_⟩
  have fromZero (i : Fin 9) : Relation.EqvGen (fun x y => grid x y = true) 0 i := by
    have mid : ∃ j : Fin 9, grid 0 j = true ∧ grid j i = true := by
      fin_cases i <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ |
        exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩
    obtain ⟨j,hj,hi⟩ := mid
    exact .trans _ j _ (.rel _ _ hj) (.rel _ _ hi)
  exact fun i j => .trans _ 0 _ (.symm _ _ (fromZero i)) (fromZero j)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem grid_certificate : certificate grid keep := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro i j k h; simpa [keep, and_assoc] using h
  · intro j
    fin_cases j <;> first | exact ⟨0, by decide, by decide⟩ |
      exact ⟨1, by decide, by decide⟩ | exact ⟨3, by decide, by decide⟩ |
      exact ⟨4, by decide, by decide⟩
  · intro i
    fin_cases i <;> first | exact ⟨4, by decide, by decide⟩ |
      exact ⟨5, by decide, by decide⟩ | exact ⟨7, by decide, by decide⟩ |
      exact ⟨8, by decide, by decide⟩
  · intro i j; simp [keep,grid,near]
  · intro i j; simp [keep,grid,near]
  · intro i; fin_cases i <;> decide +kernel

end ComboGrid
namespace ComboGrid
open OMA.S_mo_373131

theorem grid_example (K : Type) [Field K] :
    shape grid ∧ ∃ t : Table 9 K, algebraTable grid t :=
  ⟨grid_shape, (ComboRecognition.recognition K 9 grid).2 ⟨keep, grid_certificate⟩⟩

end ComboGrid
theorem OMA.solution : type_of% @OMA.S_mo_373131.main := by
  constructor
  · intro K _ n m C D t u hc hd ht hu
    exact ⟨ComboInvariant.sameCartan_of_isomorphic hc hd ht hu,
      ComboClassification.of_sameCartan t u hc ht hu⟩
  · intro K _ n C _
    exact ComboRecognition.recognition K n C
