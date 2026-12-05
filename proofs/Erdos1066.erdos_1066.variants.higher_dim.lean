import FormalConjectures.ErdosProblems.«1066»
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Disproof of `Erdos1066.erdos_1066.variants.higher_dim` via an explicit Kerdock two-angle
configuration in `ℝ^(3·2^(2t+1))` with the explicit quadratic form `∑_{j<t} tr(x^(2^(j+1)+1))`. -/

open Finset
open scoped InnerProductSpace

namespace Erdos1066Short

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private lemma bit_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private def sgn (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

private lemma sgn_add (x y : ZMod 2) : sgn (x + y) = sgn x * sgn y := by
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;>
    simp [sgn, CharTwo.add_self_eq_zero]

private lemma sum_sgn_zero {α : Type*} [Fintype α] [AddGroup α]
    (f : α → ZMod 2) (h : α) (hf : ∀ x, f (x + h) = f x + 1) :
    (∑ x : α, sgn (f x)) = 0 := by
  have hs := Equiv.sum_comp (Equiv.addRight h) (fun x => sgn (f x))
  simp_rw [Equiv.coe_addRight, hf, sgn_add, show sgn 1 = -1 by simp [sgn],
    mul_neg, mul_one, sum_neg_distrib] at hs
  linarith

private lemma walsh_sq {α : Type*} [Fintype α] [AddGroup α]
    (q : α → ZMod 2) (B : α → α → ZMod 2)
    (q0 : q 0 = 0) (B0 : ∀ x, B x 0 = 0)
    (hq : ∀ x h, q (x + h) = q x + q h + B x h)
    (hB : ∀ x y h, B (x + y) h = B x h + B y h)
    (hne : ∀ h ≠ 0, ∃ y, B y h = 1) :
    (∑ x : α, sgn (q x)) ^ 2 = (Fintype.card α : ℝ) := by
  classical
  calc (∑ x : α, sgn (q x)) ^ 2
      = ∑ x : α, ∑ y : α, sgn (q x) * sgn (q y) := by simp [pow_two, mul_sum, mul_comm]
    _ = ∑ x : α, ∑ h : α, sgn (q x) * sgn (q (x + h)) :=
        sum_congr rfl fun x _ => (Equiv.sum_comp (Equiv.addLeft x) _).symm
    _ = ∑ h : α, sgn (q h) * ∑ x : α, sgn (B x h) := by
        rw [sum_comm]; refine sum_congr rfl fun h _ => ?_; rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [← sgn_add, ← sgn_add, hq]; congr 1
        rw [show q x + (q x + q h + B x h) = (q x + q x) + (q h + B x h) by abel,
          CharTwo.add_self_eq_zero, zero_add]
    _ = (Fintype.card α : ℝ) := by
        have ht (h : α) : (∑ x : α, sgn (B x h)) = if h = 0 then (Fintype.card α : ℝ) else 0 := by
          split_ifs with hz
          · simp [hz, B0, sgn]
          · obtain ⟨y, hy⟩ := hne h hz
            exact sum_sgn_zero _ y fun x => by rw [hB, hy]
        simp_rw [ht]; simp [q0, sgn]

private abbrev F (t : ℕ) := GaloisField 2 (2 * t + 1)
private abbrev V (t : ℕ) := F t × ZMod 2
private noncomputable abbrev tr (t : ℕ) : F t →ₗ[ZMod 2] ZMod 2 := Algebra.trace (ZMod 2) (F t)
private noncomputable instance instFintypeF (t : ℕ) : Fintype (F t) := Fintype.ofFinite _

private lemma card_F (t : ℕ) : Fintype.card (F t) = 2 ^ (2 * t + 1) := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 _ (by omega)

private lemma tr_alg {t : ℕ} (z : ZMod 2) : tr t (algebraMap (ZMod 2) (F t) z) = z := by
  rw [tr, Algebra.trace_algebraMap, GaloisField.finrank 2 (by omega),
    add_nsmul, mul_nsmul, two_nsmul, CharTwo.add_self_eq_zero, nsmul_zero, zero_add, one_nsmul]

private lemma tr_sq {t : ℕ} (x : F t) : tr t (x ^ 2) = tr t x := by
  apply (algebraMap (ZMod 2) (F t)).injective
  have hsq : ∀ r : ZMod 2, r ^ 2 = r := fun r => by rcases bit_cases r with rfl | rfl <;> simp
  calc algebraMap (ZMod 2) (F t) (tr t (x ^ 2))
      = ∑ i ∈ range (Module.finrank (ZMod 2) (F t)), (x ^ 2) ^ (Nat.card (ZMod 2) ^ i) :=
        FiniteField.algebraMap_trace_eq_sum_pow _ _ _
    _ = ∑ i ∈ range (Module.finrank (ZMod 2) (F t)), (x ^ (Nat.card (ZMod 2) ^ i)) ^ 2 :=
        sum_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul]; exact congrArg (x ^ ·) (Nat.mul_comm 2 _)
    _ = (∑ i ∈ range (Module.finrank (ZMod 2) (F t)), x ^ (Nat.card (ZMod 2) ^ i)) ^ 2 :=
        (map_sum (frobenius (F t) 2) _ _).symm
    _ = algebraMap (ZMod 2) (F t) (tr t x) := by
        rw [← FiniteField.algebraMap_trace_eq_sum_pow, ← map_pow, hsq]

private lemma tr_pow_two {t : ℕ} (k : ℕ) (x : F t) : tr t (x ^ (2 ^ k)) = tr t x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, tr_sq, ih]

private noncomputable def q0 {t : ℕ} (x : F t) : ZMod 2 :=
  ∑ j ∈ range t, tr t (x ^ (2 ^ (j + 1) + 1))

private lemma q0_polar {t : ℕ} (x y : F t) :
    q0 (x + y) = q0 x + q0 y + tr t (x * y) + tr t x * tr t y := by
  have hterm (j : ℕ) (hj : j < t) :
      tr t ((x + y) ^ (2 ^ (j + 1) + 1)) + tr t (x ^ (2 ^ (j + 1) + 1)) +
        tr t (y ^ (2 ^ (j + 1) + 1)) =
      tr t (x * y ^ (2 ^ (j + 1))) + tr t (x * y ^ (2 ^ (2 * t - j))) := by
    have hp : ∀ n, (x + y) ^ (2 ^ n) = x ^ (2 ^ n) + y ^ (2 ^ n) := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_mul, ih, CharTwo.add_sq, ← pow_mul, ← pow_mul]
    have hexp : (x + y) ^ (2 ^ (j + 1) + 1) + x ^ (2 ^ (j + 1) + 1) + y ^ (2 ^ (j + 1) + 1) =
        x * y ^ (2 ^ (j + 1)) + x ^ (2 ^ (j + 1)) * y := by
      rw [pow_succ (x + y), pow_succ x, pow_succ y, hp]
      calc (x ^ 2 ^ (j + 1) + y ^ 2 ^ (j + 1)) * (x + y) + x ^ 2 ^ (j + 1) * x + y ^ 2 ^ (j + 1) * y
          = (x ^ 2 ^ (j + 1) * x + x ^ 2 ^ (j + 1) * x) +
            (y ^ 2 ^ (j + 1) * y + y ^ 2 ^ (j + 1) * y) +
            (x * y ^ 2 ^ (j + 1) + x ^ 2 ^ (j + 1) * y) := by ring
        _ = _ := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_add, zero_add]
    rw [← map_add, ← map_add, hexp, map_add]
    congr 1
    rw [← tr_pow_two (2 * t - j) (x ^ (2 ^ (j + 1)) * y), mul_pow, ← pow_mul, ← pow_add,
      show 2 ^ (j + 1 + (2 * t - j)) = Fintype.card (F t) by rw [card_F]; congr 1; omega,
      FiniteField.pow_card]
  have hsum : q0 (x + y) + q0 x + q0 y =
      tr t (x * (∑ j ∈ range t, y ^ (2 ^ (j + 1)) + ∑ j ∈ range t, y ^ (2 ^ (2 * t - j)))) := by
    rw [q0, q0, q0, ← sum_add_distrib, ← sum_add_distrib, mul_add, map_add,
      mul_sum, mul_sum, map_sum, map_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j hj => hterm j (mem_range.mp hj)
  have htr : y + (∑ j ∈ range t, y ^ (2 ^ (j + 1)) + ∑ j ∈ range t, y ^ (2 ^ (2 * t - j))) =
      algebraMap (ZMod 2) (F t) (tr t y) := by
    rw [FiniteField.algebraMap_trace_eq_sum_pow, GaloisField.finrank 2 (by omega),
      show Nat.card (ZMod 2) = 2 by simp]
    have hsplit : ∑ i ∈ range (2 * t + 1), y ^ (2 ^ i) =
        y + ∑ i ∈ range t, y ^ (2 ^ (i + 1)) + ∑ i ∈ range t, y ^ (2 ^ (i + t + 1)) := by
      have heq : range (2 * t + 1) = range ((1 + t) + t) := by congr 1; omega
      rw [heq, sum_range_add, sum_range_add]
      simp only [range_one, sum_singleton, pow_zero, pow_one, add_assoc]
      congr 2
      · exact sum_congr rfl fun i _ => by congr 2; omega
      · exact sum_congr rfl fun i _ => by congr 2; omega
    rw [hsplit, add_assoc]
    congr 2
    refine sum_bij (fun j _ => t - 1 - j) (fun j hj => mem_range.mpr (by rw [mem_range] at hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h => by rw [mem_range] at hj₁ hj₂; omega)
      (fun i hi => ⟨t - 1 - i, mem_range.mpr (by rw [mem_range] at hi; omega), by rw [mem_range] at hi; omega⟩)
      (fun j hj => by rw [mem_range] at hj; congr 2; omega)
  have htot : tr t (x * y) + (q0 (x + y) + q0 x + q0 y) = tr t x * tr t y := by
    rw [hsum, ← map_add, ← mul_add, htr, mul_comm x, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  calc q0 (x + y)
      = q0 (x + y) + ((q0 x + q0 x) + (q0 y + q0 y) + (tr t (x * y) + tr t (x * y))) := by
          simp [CharTwo.add_self_eq_zero]
    _ = q0 x + q0 y + tr t (x * y) + (tr t (x * y) + (q0 (x + y) + q0 x + q0 y)) := by ring
    _ = _ := by rw [htot]

private noncomputable def eval {t : ℕ} (a : F t) (x y : V t) : ZMod 2 :=
  tr t (a ^ 2 * x.1 * y.1) + tr t (a * x.1) * tr t (a * y.1) +
    x.2 * tr t (a * y.1) + y.2 * tr t (a * x.1)

private noncomputable def phase {t : ℕ} (a : F t) (u v : V t) : ZMod 2 :=
  q0 (a * v.1) + v.2 * tr t (a * v.1) + tr t (u.1 * v.1) + u.2 * v.2

private lemma phase_add {t : ℕ} (a : F t) (u x y : V t) :
    phase a u (x + y) = phase a u x + phase a u y + eval a x y := by
  simp only [phase, eval, Prod.fst_add, Prod.snd_add, mul_add, q0_polar, map_add,
    show a * x.1 * (a * y.1) = a ^ 2 * x.1 * y.1 by ring]
  ring

private lemma exists_eval_diff_one {t : ℕ} {a b : F t} (hab : a ≠ b) {x : V t} (hx : x ≠ 0) :
    ∃ y : V t, eval a y x + eval b y x = 1 := by
  by_contra! h
  have hz (y : V t) : eval a y x + eval b y x = 0 := (bit_cases _).resolve_right (h y)
  set δ := a + b
  have hδ : δ ≠ 0 := fun h0 => hab (CharTwo.add_eq_zero.mp h0)
  have htr : tr t (δ * x.1) = 0 := by
    have := hz (0, 1); simp only [eval, mul_zero, map_zero, zero_mul, add_zero, zero_add, one_mul] at this
    simpa [δ, add_mul] using this
  have hA : tr t (b * x.1) = tr t (a * x.1) :=
    (CharTwo.add_eq_zero.mp (by simpa [δ, add_mul] using htr)).symm
  set ell := algebraMap (ZMod 2) (F t) (tr t (a * x.1) + x.2)
  set c := δ ^ 2 * x.1 + ell * δ
  have hcoef (y : F t) : tr t (c * y) = 0 := by
    have h1 : δ ^ 2 * x.1 * y = a ^ 2 * y * x.1 + b ^ 2 * y * x.1 := by
      dsimp [δ]; rw [CharTwo.add_sq]; ring
    have h2 : tr t (c * y) = eval a (y, 0) x + eval b (y, 0) x := by
      dsimp [c, eval]
      rw [add_mul, map_add, h1, map_add, mul_assoc ell, ← Algebra.smul_def, map_smul,
        smul_eq_mul, show δ * y = a * y + b * y by dsimp [δ]; ring, map_add, hA]
      simp only [zero_mul, add_zero]; ring
    exact h2.trans (hz (y, 0))
  have hc : c = 0 := by
    by_contra hne
    have := hcoef c⁻¹; rw [mul_inv_cancel₀ hne, show tr t 1 = 1 by simpa using tr_alg (t := t) 1] at this
    exact one_ne_zero this
  have heq : δ * x.1 = ell :=
    CharTwo.add_eq_zero.mp ((mul_eq_zero.mp (show δ * (δ * x.1 + ell) = 0 by
      rw [show δ * (δ * x.1 + ell) = c by dsimp [c]; ring]; exact hc)).resolve_left hδ)
  have ht : tr t (a * x.1) + x.2 = 0 := by
    rw [← tr_alg (t := t) (tr t (a * x.1) + x.2)]; change tr t ell = 0; rw [← heq]; exact htr
  have hx1 : x.1 = 0 := (mul_eq_zero.mp (by rw [heq]; dsimp [ell]; rw [ht, map_zero])).resolve_left hδ
  exact hx (Prod.ext hx1 (by simpa [hx1] using ht))

private lemma gDim_two_angle {d k : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    {a b : ℝ} (ha : 0 < a) (hb : b = 1 / 2 + a) (hk : b + a ≤ (k : ℝ) * a)
    (hdiag : ∀ x ∈ X, ⟪x, x⟫_ℝ = b)
    (hoff : (X : Set (EuclideanSpace ℝ (Fin d))).Pairwise fun x y => ⟪x, y⟫_ℝ = a ∨ ⟪x, y⟫_ℝ = -a) :
    Erdos1066.gDim d X.card ≤ k := by
  classical
  have hdist {x y} (hx : x ∈ X) (hy : y ∈ X) : (dist x y) ^ 2 = 2 * b - 2 * ⟪x, y⟫_ℝ := by
    rw [dist_eq_norm, norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hdiag x hx, hdiag y hy]; ring
  apply csSup_le'
  intro m hm
  obtain ⟨Y, hYX, hmY, hY⟩ := hm X rfl fun x hx y hy hne => by
    have := dist_nonneg (x := x) (y := y)
    rcases hoff hx hy hne with h | h <;> have hd := hdist hx hy <;> rw [h, hb] at hd <;> nlinarith
  refine hmY.trans ?_
  by_cases hne : Y.Nonempty
  · have hneg : (Y : Set (EuclideanSpace ℝ (Fin d))).Pairwise fun x y => ⟪x, y⟫_ℝ = -a :=
      fun x hx y hy hxy => (hoff (hYX hx) (hYX hy) hxy).resolve_left fun h => by
        have := hdist (hYX hx) (hYX hy); have := hY hx hy hxy; rw [h, hb] at *; nlinarith
    have hp : 0 ≤ ⟪∑ x ∈ Y, x, ∑ y ∈ Y, y⟫_ℝ := real_inner_self_nonneg
    rw [sum_inner] at hp; simp_rw [inner_sum] at hp
    have hrow (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ Y) :
        (∑ y ∈ Y, ⟪x, y⟫_ℝ) = b + a - (Y.card : ℝ) * a := by
      calc ∑ y ∈ Y, ⟪x, y⟫_ℝ
          = ∑ y ∈ Y, ((if y = x then b + a else 0) - a) := sum_congr rfl fun y hy => by
              split_ifs with h
              · subst y; rw [hdiag x (hYX hx)]; ring
              · rw [hneg hx hy (Ne.symm h)]; ring
        _ = _ := by rw [sum_sub_distrib, sum_ite_eq' Y x _, if_pos hx, sum_const, nsmul_eq_mul]
    rw [sum_congr rfl hrow, sum_const, nsmul_eq_mul] at hp
    have hc : (0 : ℝ) < Y.card := by exact_mod_cast card_pos.mpr hne
    exact_mod_cast le_of_mul_le_mul_right ((sub_nonneg.mp (nonneg_of_mul_nonneg_right hp hc)).trans hk) ha
  · simp [not_nonempty_iff_eq_empty.mp hne]

private lemma family_bound (t : ℕ) :
    Erdos1066.gDim (3 * 2 ^ (2 * t + 1)) (2 * (2 ^ (2 * t + 1)) ^ 2) ≤ 2 ^ (t + 1) + 2 := by
  classical
  let k : ℕ := 2 ^ (t + 1)
  have hkpos : (0 : ℝ) < k := by dsimp [k]; positivity
  have hcardV : Fintype.card (V t) = 2 * 2 ^ (2 * t + 1) := by
    rw [Fintype.card_prod, card_F, ZMod.card, mul_comm]
  have hsq : (Fintype.card (V t) : ℝ) = (k : ℝ) ^ 2 := by
    rw [hcardV]; exact_mod_cast show 2 * 2 ^ (2 * t + 1) = (2 ^ (t + 1)) ^ 2 by
      rw [← pow_succ', ← pow_mul]; congr 1; omega
  let C := V t ⊕ F t
  let L := F t × V t
  have hC : Fintype.card C = 3 * 2 ^ (2 * t + 1) := by
    rw [Fintype.card_sum, hcardV, card_F]; ring
  have hL : Fintype.card L = 2 * (2 ^ (2 * t + 1)) ^ 2 := by
    rw [Fintype.card_prod, hcardV, card_F]; ring
  let e : Fin (3 * 2 ^ (2 * t + 1)) ≃ C := (Fintype.equivFinOfCardEq hC).symm
  let raw : L → C → ℝ := fun u => Sum.elim (fun v => sgn (phase u.1 u.2 v))
    (fun a => if a = u.1 then Real.sqrt k else 0)
  have hdot (u w : L) : (∑ i : C, raw u i * raw w i) =
      (∑ v : V t, sgn (phase u.1 u.2 v) * sgn (phase w.1 w.2 v)) + if u.1 = w.1 then (k : ℝ) else 0 := by
    rw [Fintype.sum_sum_type]; simp only [raw, Sum.elim_inl, Sum.elim_inr]; congr 1
    by_cases h : u.1 = w.1
    · rw [if_pos h, ← h]
      simp_rw [show ∀ a : F t, (if a = u.1 then Real.sqrt k else 0) * (if a = u.1 then Real.sqrt k else 0) =
        if a = u.1 then (k : ℝ) else 0 from fun a => by split_ifs <;> simp [Real.mul_self_sqrt hkpos.le]]
      simp
    · rw [if_neg h]; exact sum_eq_zero fun a _ => by split_ifs <;> simp_all
  let R := Real.sqrt (2 * (k : ℝ) ^ 2)
  let a : ℝ := (k : ℝ) / (2 * (k : ℝ) ^ 2)
  let b : ℝ := ((k : ℝ) ^ 2 + k) / (2 * (k : ℝ) ^ 2)
  let f : L → EuclideanSpace ℝ (Fin (3 * 2 ^ (2 * t + 1))) :=
    fun u => WithLp.toLp 2 fun i => raw u (e i) / R
  have hden : 0 < 2 * (k : ℝ) ^ 2 := by positivity
  have hscale (u w : L) : ⟪f u, f w⟫_ℝ = (∑ i : C, raw u i * raw w i) / (2 * (k : ℝ) ^ 2) := by
    rw [PiLp.inner_apply]
    have hs (i) : ⟪f u i, f w i⟫_ℝ = raw u (e i) * raw w (e i) / (2 * (k : ℝ) ^ 2) := by
      change (raw w (e i) / R) * (raw u (e i) / R) = _
      rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt hden.le, mul_comm (raw w _)]
    simp_rw [hs, div_eq_mul_inv, ← sum_mul]
    rw [Equiv.sum_comp e (fun i => raw u i * raw w i)]
  have hdiag (u : L) : ⟪f u, f u⟫_ℝ = b := by
    rw [hscale, hdot, if_pos rfl]
    simp_rw [← sgn_add, CharTwo.add_self_eq_zero, show sgn 0 = 1 by rfl, sum_const, card_univ,
      nsmul_eq_mul, mul_one, hsq]; rfl
  have hoff {u w : L} (huw : u ≠ w) : ⟪f u, f w⟫_ℝ = a ∨ ⟪f u, f w⟫_ℝ = -a := by
    rw [hscale, hdot]
    by_cases h : u.1 = w.1
    · have h' : u.2 ≠ w.2 := fun he => huw (Prod.ext h he)
      have hun : u.2 + w.2 ≠ 0 := fun hz => h' (Prod.ext
        (CharTwo.add_eq_zero.mp (congrArg Prod.fst hz))
        (CharTwo.add_eq_zero.mp (congrArg Prod.snd hz)))
      have hpair : ∃ y : V t, tr t ((u.2 + w.2).1 * y.1) + (u.2 + w.2).2 * y.2 = 1 := by
        by_cases h1 : (u.2 + w.2).1 = 0
        · exact ⟨(0, 1), by simpa using (bit_cases (u.2 + w.2).2).resolve_left fun e2 => hun (Prod.ext h1 e2)⟩
        · exact ⟨((u.2 + w.2).1⁻¹, 0), by
            rw [mul_inv_cancel₀ h1, mul_zero, add_zero]; simpa using tr_alg (t := t) 1⟩
      obtain ⟨y, hy⟩ := hpair
      have hph (v : V t) : phase u.1 u.2 v + phase w.1 w.2 v =
          tr t ((u.2 + w.2).1 * v.1) + (u.2 + w.2).2 * v.2 := by
        rw [← h]; dsimp only [phase, Prod.fst_add, Prod.snd_add]; rw [add_mul, map_add]
        calc _ = (q0 (u.1 * v.1) + q0 (u.1 * v.1)) +
              (v.2 * tr t (u.1 * v.1) + v.2 * tr t (u.1 * v.1)) +
              (tr t (u.2.1 * v.1) + tr t (w.2.1 * v.1) + (u.2.2 + w.2.2) * v.2) := by ring
          _ = _ := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_add, zero_add]
      have hs0 : (∑ v : V t, sgn (phase u.1 u.2 v) * sgn (phase w.1 w.2 v)) = 0 := by
        simp_rw [← sgn_add, hph]
        exact sum_sgn_zero _ y fun v => by
          simp only [Prod.fst_add, Prod.snd_add, mul_add, map_add] at hy ⊢; linear_combination hy
      rw [if_pos h, hs0, zero_add]; exact Or.inl rfl
    · rw [if_neg h, add_zero]
      have hsq' : (∑ v : V t, sgn (phase u.1 u.2 v) * sgn (phase w.1 w.2 v)) ^ 2 = (k : ℝ) ^ 2 := by
        simp_rw [← sgn_add]; rw [← hsq]
        refine walsh_sq _ (fun x y => eval u.1 x y + eval w.1 x y)
          (by simp [phase, q0]) (fun x => by simp [eval])
          (fun x y => by rw [phase_add, phase_add]; abel)
          (fun x y z => by
            simp only [eval, Prod.fst_add, Prod.snd_add, mul_add, add_mul, map_add]; ring)
          (fun z hz => exists_eval_diff_one h hz)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h1 | h1
      · exact Or.inl (by rw [h1])
      · exact Or.inr (by rw [h1, neg_div])
  have hinj : Function.Injective f := fun u w hf => by
    by_contra hne; rcases hoff hne with h | h <;> rw [← hf, hdiag] at h <;>
      dsimp [a, b] at h <;> field_simp at h <;> nlinarith
  have hX : (univ.image f).card = 2 * (2 ^ (2 * t + 1)) ^ 2 := by
    rw [card_image_of_injective _ hinj, card_univ, hL]
  rw [← hX]
  refine gDim_two_angle (a := a) (b := b) (univ.image f) (div_pos hkpos hden)
    (by dsimp [a, b]; field_simp)
    (by dsimp [a, b, k]; push_cast; field_simp; ring_nf; exact le_rfl)
    (fun x hx => by obtain ⟨u, _, rfl⟩ := mem_image.mp hx; exact hdiag u)
    (fun x hx y hy hxy => by
      obtain ⟨u, _, rfl⟩ := mem_image.mp hx; obtain ⟨w, _, rfl⟩ := mem_image.mp hy
      exact hoff fun h => hxy (congrArg f h))

end Erdos1066Short

theorem OMA.disproof : ¬ (type_of% @Erdos1066.erdos_1066.variants.higher_dim) := by
  rintro ⟨c, hc, hgood⟩
  obtain ⟨t, ht⟩ := exists_nat_gt (6 / c)
  set q : ℕ := 2 ^ (2 * t + 1); set k : ℕ := 2 ^ (t + 1)
  have hq : (0 : ℝ) < q := by positivity
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast Nat.le_self_pow (by omega : t + 1 ≠ 0) 2
  have hck : (6 : ℝ) < c * k := by
    have htk : (t : ℝ) < k := by exact_mod_cast (Nat.lt_succ_self t).trans (t + 1).lt_two_pow_self
    exact ((div_lt_iff₀ hc).mp (ht.trans htk)).trans_eq (mul_comm _ _)
  have h1 : c * (2 * (q : ℝ) ^ 2) / (3 * q) ≤ (k : ℝ) + 2 := by
    have hup : ((Erdos1066.gDim (3 * q) (2 * q ^ 2) : ℕ) : ℝ) ≤ (k + 2 : ℕ) := by
      exact_mod_cast Erdos1066Short.family_bound t
    have := (hgood (3 * q) (2 * q ^ 2) (Nat.one_le_iff_ne_zero.mpr (by dsimp [q]; positivity))).trans hup
    push_cast at this; exact this
  have h2 : c * (2 * (q : ℝ)) ≤ ((k : ℝ) + 2) * 3 :=
    le_of_mul_le_mul_right (by convert (div_le_iff₀ (show (0 : ℝ) < 3 * q by positivity)).mp h1 using 1 <;> ring) hq
  have hsq : 2 * (q : ℝ) = (k : ℝ) ^ 2 := by
    exact_mod_cast show 2 * 2 ^ (2 * t + 1) = (2 ^ (t + 1)) ^ 2 by
      rw [← pow_succ', ← pow_mul]; congr 1; omega
  rw [hsq] at h2
  nlinarith
