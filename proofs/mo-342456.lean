import OMAStatements.S_mo_342456
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
The certificate uses a rational factor with a simple root in the proposed
interval. A finite partition certifies that there are no roots to its right
up to the Cauchy bound. On the proposed interval, either a strict sign bound
or divisibility by the simple-root factor determines the sign.

For completeness, the minimal polynomial supplies the simple-root factor.
Continuity and compactness guarantee that sufficiently small intervals pass
the rational sign checks.
-/

namespace OMA.S_mo_342456

open Polynomial Set
open scoped NNReal Topology

private noncomputable def listPoly {R : Type*} [Semiring R] (p : List R) : R[X] :=
  horner C X p

private theorem coeff_listPoly {R : Type*} [Semiring R] (p : List R) (i : ℕ) :
    (listPoly p).coeff i = p[i]?.getD 0 := by
  induction p generalizing i with
  | nil => simp [listPoly, horner]
  | cons a p ih =>
    cases i with
    | zero => simp [listPoly, horner]
    | succ i =>
      rw [show listPoly (a :: p) = C a + X * listPoly p from rfl]
      simpa [coeff_X_mul, Nat.succ_eq_add_one] using ih i

private theorem listPoly_coeffList {R : Type*} [Semiring R] (p : R[X]) :
    listPoly p.coeffList.reverse = p := by
  ext i
  rw [coeff_listPoly]
  simp only [Polynomial.coeffList, ← List.map_reverse, List.reverse_reverse, List.getElem?_map]
  by_cases hi : i < p.degree.succ
  · rw [List.getElem?_range hi]
    rfl
  · have hzero : p.coeff i = 0 := by
      by_cases hp : p = 0
      · simp [hp]
      · have hs := withBotSucc_degree_eq_natDegree_add_one hp
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    rw [List.getElem?_eq_none (by simpa using hi), hzero]
    rfl

private theorem listPoly_map {R S : Type*} [Semiring R] [Semiring S]
    (cast : R →+* S) (p : List R) : listPoly (p.map cast) = (listPoly p).map cast := by
  induction p with
  | nil => simp [listPoly, horner]
  | cons a p ih =>
    change C (cast a) + X * listPoly (p.map cast) = (C a + X * listPoly p).map cast
    rw [ih]
    simp

private theorem eval₂_listPoly {R S : Type*} [Semiring R] [CommSemiring S]
    (cast : R →+* S) (x : S) (p : List R) :
    (listPoly p).eval₂ cast x = horner cast x p := by
  induction p with
  | nil => simp [listPoly, horner]
  | cons a p ih =>
    change (C a + X * listPoly p).eval₂ cast x = cast a + x * horner cast x p
    simp [eval₂_add, eval₂_mul, ih]

private noncomputable abbrev reval (p : List ℚ) (x : ℝ) : ℝ :=
  horner (algebraMap ℚ ℝ) x p

private theorem reval_eq (p : List ℚ) (x : ℝ) :
    reval p x = aeval x (listPoly p) :=
  (eval₂_listPoly (algebraMap ℚ ℝ) x p).symm

private theorem reval_int (p : List ℤ) (x : ℝ) :
    reval (p.map Int.cast) x = (listPoly p).eval₂ (Int.castRingHom ℝ) x := by
  rw [eval₂_listPoly]
  induction p with
  | nil => rfl
  | cons a p ih =>
    change ((a : ℚ) : ℝ) + x * reval (p.map Int.cast) x =
      (a : ℝ) + x * horner (Int.castRingHom ℝ) x p
    rw [ih]
    simp

private theorem continuous_reval (p : List ℚ) : Continuous (reval p) := by
  change Continuous (fun x => reval p x)
  simpa only [reval_eq, aeval_def, ← eval_map] using
    ((listPoly p).map (algebraMap ℚ ℝ)).continuous

private theorem cast_horner (p : List ℚ) (a : ℚ) :
    ((horner id a p : ℚ) : ℝ) = reval p (a : ℝ) := by
  induction p with
  | nil => simp [horner]
  | cons c p ih =>
    change ((c + a * horner id a p : ℚ) : ℝ) = (c : ℝ) + (a : ℝ) * reval p (a : ℝ)
    rw [Rat.cast_add, Rat.cast_mul, ih]

private theorem natDegree_listPoly {R : Type*} [Semiring R] (p : List R) :
    (listPoly p).natDegree ≤ p.length := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_listPoly, List.getElem?_eq_none (by omega)]
  rfl

private theorem productCheck_iff (p g h : List ℚ) (m : ℕ) :
    productCheck p g h m = true ↔ listPoly p = listPoly g ^ m * listPoly h := by
  have eval_eq (q : List ℚ) (x : ℚ) : (listPoly q).eval x = horner id x q :=
    eval₂_listPoly (RingHom.id ℚ) x q
  constructor
  · intro H
    let N := max p.length (m * g.length + h.length) + 1
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : Fin N => (i.val : ℚ))
      (fun i j hij => Fin.ext (Nat.cast_injective (R := ℚ) hij))
    · intro i
      have hi := i.isLt
      have hh := List.all_eq_true.mp H i.val (List.mem_range.mpr hi)
      simpa only [eval_eq, eval_mul, eval_pow, beq_iff_eq] using hh
    · have hpow := (natDegree_pow_le (p := listPoly g) (n := m)).trans
          (Nat.mul_le_mul_left m (natDegree_listPoly g))
      have hmul := (natDegree_mul_le (p := listPoly g ^ m) (q := listPoly h)).trans
        (Nat.add_le_add hpow (natDegree_listPoly h))
      simpa only [Fintype.card_fin] using
        Nat.lt_succ_of_le (max_le_max (natDegree_listPoly p) hmul)
  · intro H
    apply List.all_eq_true.mpr
    intro i _
    simpa only [eval_eq, eval_mul, eval_pow, beq_iff_eq] using
      congrArg (eval (i : ℚ)) H

private theorem abs_coeff_le_sum (p : List ℤ) (i : ℕ) :
    ((listPoly p).coeff i).natAbs ≤ (p.map Int.natAbs).sum := by
  rw [coeff_listPoly]
  cases h : p[i]? with
  | none => simp
  | some a =>
    have ha : a ∈ p := List.mem_of_getElem? h
    exact List.single_le_sum (fun x _ => Nat.zero_le x) a.natAbs (List.mem_map_of_mem ha)

private theorem root_abs_lt (p : List ℤ) (hp : listPoly p ≠ 0) {x : ℝ}
    (hx : (listPoly p).eval₂ (Int.castRingHom ℝ) x = 0) :
    |x| < (rootLimit p : ℝ) := by
  let P := (listPoly p).map (Int.castRingHom ℝ)
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hp
  have hroot : P.IsRoot x := by simpa [P, IsRoot, eval_map] using hx
  let B : ℝ≥0 := ⟨(rootLimit p : ℝ), by unfold rootLimit; positivity⟩
  have hbound : P.cauchyBound ≤ B := by
    have hlead : 1 ≤ ‖P.leadingCoeff‖₊ := by
      have hn : 1 ≤ (listPoly p).leadingCoeff.natAbs := by
        have := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp)
        omega
      change (1 : ℝ) ≤ ‖P.leadingCoeff‖
      rw [show P.leadingCoeff = ((listPoly p).leadingCoeff : ℝ) from
        leadingCoeff_map_of_injective (f := Int.castRingHom ℝ) Int.cast_injective (listPoly p)]
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs (α := ℝ)]
      exact_mod_cast hn
    have hs : (Finset.range P.natDegree).sup (fun i => ‖P.coeff i‖₊) ≤
        ((p.map Int.natAbs).sum : ℝ≥0) := by
      apply Finset.sup_le
      intro i _
      change ‖P.coeff i‖ ≤ ((p.map Int.natAbs).sum : ℝ)
      rw [show P.coeff i = ((listPoly p).coeff i : ℝ) from coeff_map (Int.castRingHom ℝ) i,
        Real.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs (α := ℝ)]
      exact_mod_cast abs_coeff_le_sum p i
    have hdiv : (Finset.range P.natDegree).sup (fun i => ‖P.coeff i‖₊) /
        ‖P.leadingCoeff‖₊ ≤ ((p.map Int.natAbs).sum : ℝ≥0) :=
      (div_le_self bot_le hlead).trans hs
    have hcast : B = ((p.map Int.natAbs).sum : ℝ≥0) + (1 : ℝ≥0) := by
      apply NNReal.coe_injective
      change (rootLimit p : ℝ) = (↑(((p.map Int.natAbs).sum : ℝ≥0) + 1) : ℝ)
      simp only [rootLimit, Rat.cast_add, Rat.cast_one, Rat.cast_natCast, NNReal.coe_add,
        NNReal.coe_natCast, NNReal.coe_one, add_comm]
    rw [cauchyBound, hcast]
    gcongr
  have H := hroot.norm_lt_cauchyBound hP |>.trans_le hbound
  change ‖x‖ < (rootLimit p : ℝ) at H
  simpa [Real.norm_eq_abs] using H

private theorem magnitude_nonneg {B : ℚ} (hB : 0 ≤ B) (p : List ℚ) :
    0 ≤ magnitude B p := by
  induction p with
  | nil => simp [magnitude]
  | cons c p ih => exact add_nonneg (abs_nonneg c) (mul_nonneg hB ih)

private theorem variation_nonneg {B : ℚ} (hB : 0 ≤ B) (p : List ℚ) :
    0 ≤ variation B p := by
  induction p with
  | nil => simp [variation]
  | cons c p ih => exact add_nonneg (magnitude_nonneg hB p) (mul_nonneg hB ih)

private theorem reval_abs_le (p : List ℚ) {B : ℚ} (hB : 0 ≤ B)
    {x : ℝ} (hx : |x| ≤ (B : ℝ)) : |reval p x| ≤ (magnitude B p : ℝ) := by
  induction p with
  | nil => simp [horner, magnitude]
  | cons c p ih =>
    change |(c : ℝ) + x * reval p x| ≤ ((|c| + B * magnitude B p : ℚ) : ℝ)
    push_cast
    calc
      _ ≤ |(c : ℝ)| + |x * reval p x| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul]
        gcongr

private theorem reval_lipschitz (p : List ℚ) {B : ℚ} (hB : 0 ≤ B) {x y : ℝ}
    (hx : |x| ≤ (B : ℝ)) (hy : |y| ≤ (B : ℝ)) :
    |reval p x - reval p y| ≤ (variation B p : ℝ) * |x - y| := by
  induction p with
  | nil => simp [horner, variation]
  | cons c p ih =>
    change |((c : ℝ) + x * reval p x) - ((c : ℝ) + y * reval p y)| ≤
      ((magnitude B p + B * variation B p : ℚ) : ℝ) * |x - y|
    push_cast
    rw [show ((c : ℝ) + x * reval p x) - ((c : ℝ) + y * reval p y) =
      (x - y) * reval p x + y * (reval p x - reval p y) by ring]
    calc
      _ ≤ |(x - y) * reval p x| + |y * (reval p x - reval p y)| := abs_add_le _ _
      _ ≤ |x - y| * (magnitude B p : ℝ) +
          (B : ℝ) * ((variation B p : ℝ) * |x - y|) := by
        simp only [abs_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (reval_abs_le p hB hx) (abs_nonneg _))
          (mul_le_mul hy ih (abs_nonneg _) (by exact_mod_cast hB))
      _ = _ := by ring

private theorem intervalSign_sound (p : List ℚ) {B a b : ℚ} {x : ℝ}
    (hB : 0 ≤ B) (ha : -B ≤ a) (hb : b ≤ B)
    (hx : (a : ℝ) ≤ x ∧ x ≤ (b : ℝ)) {s : Ordering}
    (hs : intervalSign p B a b = some s) : HasSign (reval p x) s ∧ s ≠ .eq := by
  have ha' : -(B : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ (B : ℝ) := by exact_mod_cast hb
  have hxB : |x| ≤ (B : ℝ) := abs_le.mpr ⟨ha'.trans hx.1, hx.2.trans hb'⟩
  have haB : |(a : ℝ)| ≤ (B : ℝ) := abs_le.mpr ⟨ha', hx.1.trans (hx.2.trans hb')⟩
  have hv : 0 ≤ (variation B p : ℝ) := by exact_mod_cast variation_nonneg hB p
  have H := reval_lipschitz p hB hxB haB
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at H
  have Hd : |reval p x - reval p (a : ℝ)| ≤
      (variation B p : ℝ) * ((b : ℝ) - (a : ℝ)) :=
    H.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 _) hv)
  dsimp only [intervalSign] at hs
  split at hs
  · rename_i hpos
    injection hs with he
    subst s
    have hpos' : (variation B p : ℝ) * ((b : ℝ) - (a : ℝ)) < reval p (a : ℝ) := by
      rw [← cast_horner]
      exact_mod_cast hpos
    exact ⟨by
      change 0 < reval p x
      linarith [(abs_le.mp Hd).1], by decide⟩
  · split at hs
    · rename_i hneg
      injection hs with he
      subst s
      have hneg' : reval p (a : ℝ) < -((variation B p : ℝ) * ((b : ℝ) - (a : ℝ))) := by
        rw [← cast_horner]
        exact_mod_cast hneg
      exact ⟨by
        change reval p x < 0
        linarith [(abs_le.mp Hd).2], by decide⟩
    · contradiction

private theorem intervalSign_nonzero (p : List ℚ) {B a b : ℚ} {x : ℝ}
    (hB : 0 ≤ B) (ha : -B ≤ a) (hb : b ≤ B)
    (hx : (a : ℝ) ≤ x ∧ x ≤ (b : ℝ))
    (hs : (intervalSign p B a b).isSome = true) : reval p x ≠ 0 := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨hsign, hne⟩ := intervalSign_sound p hB ha hb hx hs
  cases s with
  | lt => exact ne_of_lt hsign
  | eq => exact (hne rfl).elim
  | gt => exact ne_of_gt hsign

private theorem intervalSign_some (p : List ℚ) {B a b : ℚ}
    (h : (variation B p : ℝ) * ((b : ℝ) - (a : ℝ)) < |reval p (a : ℝ)|) :
    (intervalSign p B a b).isSome = true := by
  rw [← cast_horner] at h
  have hr : variation B p * (b - a) < |horner id a p| := by exact_mod_cast h
  rcases le_total 0 (horner id a p) with hp | hn
  · rw [abs_of_nonneg hp] at hr
    simp [intervalSign, hr]
  · rw [abs_of_nonpos hn] at hr
    have H : horner id a p < -(variation B p * (b - a)) := by linarith
    by_cases hpos : variation B p * (b - a) < horner id a p
    · simp [intervalSign, hpos]
    · simp [intervalSign, hpos, H]

private theorem near_intervalSign (p : List ℚ) {B : ℚ} {r : ℝ}
    (hB : 0 ≤ B) (hrB : |r| ≤ (B : ℝ)) (hr : reval p r ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {a b : ℚ}, -B ≤ a → b ≤ B →
      (a : ℝ) < r → r < (b : ℝ) → (b : ℝ) - (a : ℝ) < ε →
      (intervalSign p B a b).isSome = true := by
  let V : ℝ := (variation B p : ℝ)
  have hV : 0 ≤ V := by
    change 0 ≤ (variation B p : ℝ)
    exact_mod_cast variation_nonneg hB p
  let ε := |reval p r| / (2 * (V + 1))
  have hε : 0 < ε := div_pos (abs_pos.mpr hr) (by positivity)
  have heq : ε * (2 * (V + 1)) = |reval p r| :=
    div_mul_cancel₀ _ (by positivity)
  refine ⟨ε, hε, ?_⟩
  intro a b ha hb har hrb hw
  have haB : |(a : ℝ)| ≤ (B : ℝ) := by
    apply abs_le.mpr
    exact ⟨by exact_mod_cast ha, har.le.trans (hrb.le.trans (by exact_mod_cast hb))⟩
  have Hd := reval_lipschitz p hB hrB haB
  rw [abs_of_pos (sub_pos.mpr har)] at Hd
  have H := abs_add_le (reval p r - reval p (a : ℝ)) (reval p (a : ℝ))
  rw [sub_add_cancel] at H
  have H1 := mul_le_mul_of_nonneg_left hw.le hV
  have H2 := mul_le_mul_of_nonneg_left
    (show r - (a : ℝ) ≤ ε by linarith) hV
  apply intervalSign_some
  change V * ((b : ℝ) - (a : ℝ)) < _
  change |reval p r - reval p (a : ℝ)| ≤ V * (r - (a : ℝ)) at Hd
  nlinarith

private theorem grid_cast (a b : ℚ) (n i : ℕ) :
    (grid a b n i : ℝ) = (a : ℝ) + ((b : ℝ) - (a : ℝ)) * (i : ℝ) / (n : ℝ) := by
  simp [grid]

private theorem grid_zero (a b : ℚ) (n : ℕ) : grid a b n 0 = a := by
  simp [grid]

private theorem grid_self (a b : ℚ) {n : ℕ} (hn : 0 < n) : grid a b n n = b := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [grid, mul_div_cancel_right₀ _ hn']
  ring

private theorem grid_mono {a b : ℚ} (hab : a ≤ b) (n : ℕ) :
    Monotone (grid a b n) := by
  intro i j hij
  unfold grid
  gcongr

private theorem grid_gap (a b : ℚ) (n i : ℕ) :
    (grid a b n (i + 1) : ℝ) - (grid a b n i : ℝ) =
      ((b : ℝ) - (a : ℝ)) / (n : ℝ) := by
  simp only [grid_cast, Nat.cast_add, Nat.cast_one]
  ring

private theorem exists_grid_cell (u : ℕ → ℝ) {x : ℝ} :
    ∀ {n : ℕ}, 0 < n → u 0 ≤ x → x ≤ u n →
      ∃ i < n, u i ≤ x ∧ x ≤ u (i + 1) := by
  intro n hn hl hu
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : u n ≤ x
    · exact ⟨n, Nat.lt_succ_self _, h, hu⟩
    · have hn' : 0 < n := by
        by_contra! hz
        have : n = 0 := by omega
        rw [this] at h
        exact h hl
      obtain ⟨i, hi, hix⟩ := ih hn' (le_of_not_ge h)
      exact ⟨i, hi.trans (Nat.lt_succ_self _), hix⟩

private theorem tailCheck_sound (p : List ℚ) {B b : ℚ} {n : ℕ}
    (hB : 0 ≤ B) (hb₁ : -B ≤ b) (hb₂ : b ≤ B) (hn : 0 < n)
    (ht : tailCheck p B b n = true) {x : ℝ}
    (hx : (b : ℝ) ≤ x ∧ x ≤ (B : ℝ)) : reval p x ≠ 0 := by
  obtain ⟨i, hi, hix⟩ := exists_grid_cell (fun i => (grid b B n i : ℝ)) hn
    (by simpa [grid_zero] using hx.1) (by simpa [grid_self b B hn] using hx.2)
  have hm := grid_mono hb₂ n
  have ha := hm (show 0 ≤ i from Nat.zero_le i)
  have hb := hm (show i + 1 ≤ n from hi)
  rw [grid_zero] at ha
  rw [grid_self _ _ hn] at hb
  exact intervalSign_nonzero p hB (hb₁.trans ha) hb hix
    (List.all_eq_true.mp ht i (List.mem_range.mpr hi))

private theorem tailCheck_complete (p : List ℚ) {B b : ℚ} (hb : b ≤ B)
    (hnz : ∀ x : ℝ, (b : ℝ) ≤ x → x ≤ (B : ℝ) → reval p x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ tailCheck p B b n = true := by
  obtain ⟨x, hx, hxMin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show (b : ℝ) ≤ (B : ℝ) by exact_mod_cast hb))
    (continuous_reval p).abs.continuousOn
  let μ := |reval p x|
  have hμ : 0 < μ := abs_pos.mpr (hnz x hx.1 hx.2)
  let V : ℝ := (variation B p : ℝ)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (V * ((B : ℝ) - (b : ℝ)) / μ))
  have hn' : 0 < n := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hn)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn'
  have hV := (div_lt_iff₀ hμ).mp ((le_max_right _ _).trans_lt hn)
  have hgap : V * (((B : ℝ) - (b : ℝ)) / (n : ℝ)) < μ := by
    rw [← mul_div_assoc, div_lt_iff₀ hnR, mul_comm μ]
    exact hV
  refine ⟨n, hn', List.all_eq_true.mpr ?_⟩
  intro i hi
  have hlt := List.mem_range.mp hi
  have hm := grid_mono hb n
  have hlow := hm (show 0 ≤ i from Nat.zero_le i)
  have hupp := hm (show i ≤ n from hlt.le)
  rw [grid_zero] at hlow
  rw [grid_self _ _ hn'] at hupp
  have hix : (grid b B n i : ℝ) ∈ Icc (b : ℝ) (B : ℝ) :=
    ⟨by exact_mod_cast hlow, by exact_mod_cast hupp⟩
  apply intervalSign_some
  rw [grid_gap]
  exact hgap.trans_le (hxMin hix)

private theorem factor_reval {p g h : List ℚ} {m : ℕ}
    (H : listPoly p = listPoly g ^ m * listPoly h) (x : ℝ) :
    reval p x = reval g x ^ m * reval h x := by
  simpa only [reval_eq, map_pow, map_mul] using congrArg (aeval x) H

private def IsLargest (p : List ℤ) (r : ℝ) : Prop :=
  IsGreatest {x : ℝ | reval (p.map Int.cast) x = 0} r

private theorem ne_zero_of_largest {p : List ℤ} {r : ℝ} (hr : IsLargest p r) :
    listPoly p ≠ 0 := by
  intro hp
  have h : r + 1 ≤ r := hr.2 (show reval (p.map Int.cast) (r + 1) = 0 by
    simp [reval_int, hp])
  linarith

private theorem root_abs_lt_of_largest {p : List ℤ} {r : ℝ} (hr : IsLargest p r) :
    |r| < (rootLimit p : ℝ) := by
  apply root_abs_lt p (ne_zero_of_largest hr)
  simpa only [reval_int] using (show reval (p.map Int.cast) r = 0 from hr.1)

private theorem root_of_opposite_signs (g : List ℚ) {a b : ℚ} (hab : a ≤ b)
    (hg : horner id a g * horner id b g < 0) :
    ∃ x : ℝ, (a : ℝ) ≤ x ∧ x ≤ (b : ℝ) ∧ reval g x = 0 := by
  have hg' : reval g (a : ℝ) * reval g (b : ℝ) < 0 := by
    rw [← cast_horner, ← cast_horner]
    exact_mod_cast hg
  have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  rcases mul_neg_iff.mp hg' with han | hbn
  · obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc' hab' (continuous_reval g).continuousOn
      (show (0 : ℝ) ∈ Icc (reval g (b : ℝ)) (reval g (a : ℝ)) from ⟨han.2.le, han.1.le⟩)
    exact ⟨x, hx.1, hx.2, hgx⟩
  · obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc hab' (continuous_reval g).continuousOn
      (show (0 : ℝ) ∈ Icc (reval g (a : ℝ)) (reval g (b : ℝ)) from ⟨hbn.1.le, hbn.2.le⟩)
    exact ⟨x, hx.1, hx.2, hgx⟩

private theorem checkCertificate_sound (p f : List ℤ) {r : ℝ} (hr : IsLargest p r)
    (c : Certificate) {s : Ordering} (hs : checkCertificate p f c = some s) :
    HasSign (reval (f.map Int.cast) r) s := by
  obtain ⟨a, b, n, m, g, h, q⟩ := c
  let B := rootLimit p
  let P : List ℚ := p.map Int.cast
  let F : List ℚ := f.map Int.cast
  change (if -B ≤ a ∧ a < b ∧ b ≤ B ∧ 0 < n ∧ 0 < m ∧
      productCheck P g h m = true ∧ horner id a g * horner id b g < 0 ∧
      (intervalSign h B a b).isSome = true ∧ tailCheck P B b n = true then
    if productCheck F g q 1 then some .eq else intervalSign F B a b
    else none) = some s at hs
  split at hs
  · rename_i H
    obtain ⟨ha, hab, hb, hn, hm, hp, hg, hh, ht⟩ := H
    have hB : 0 ≤ B := by dsimp [B, rootLimit]; positivity
    have hrB := root_abs_lt_of_largest hr
    have pr : reval P r = 0 := hr.1
    obtain ⟨x, hax, _, hx⟩ := root_of_opposite_signs g hab.le hg
    have hpx : reval P x = 0 := by
      rw [factor_reval ((productCheck_iff P g h m).mp hp) x, hx, zero_pow hm.ne', zero_mul]
    have har := hax.trans (hr.2 hpx)
    have hrb : r < (b : ℝ) := by
      by_contra! H
      exact (tailCheck_sound P hB (ha.trans hab.le) hb hn ht
        ⟨H, (abs_lt.mp hrB).2.le⟩) pr
    split at hs
    · rename_i hf
      injection hs with he
      subst s
      change reval F r = 0
      have hhr := intervalSign_nonzero h hB ha hb ⟨har, hrb.le⟩ hh
      have hgr : reval g r = 0 := by
        rw [factor_reval ((productCheck_iff P g h m).mp hp) r] at pr
        by_contra hgz
        exact pow_ne_zero m hgz ((mul_eq_zero.mp pr).resolve_right hhr)
      rw [factor_reval ((productCheck_iff F g q 1).mp hf) r, hgr, pow_one, zero_mul]
    · exact (intervalSign_sound F hB ha hb ⟨har, hrb.le⟩ hs).1
  · contradiction

private theorem rational_factor_at {P : ℚ[X]} {r : ℝ} (hP : P ≠ 0) (hr : aeval r P = 0) :
    ∃ (g h : ℚ[X]) (m : ℕ), 0 < m ∧ P = g ^ m * h ∧ aeval r g = 0 ∧
      aeval r g.derivative ≠ 0 ∧ aeval r h ≠ 0 ∧
      ∀ f : ℚ[X], aeval r f = 0 → g ∣ f := by
  have hInt : IsIntegral ℚ r := IsAlgebraic.isIntegral ⟨P, hP, hr⟩
  let g := minpoly ℚ r
  have hg : aeval r g = 0 := minpoly.aeval ℚ r
  have hdvd (f : ℚ[X]) (hf : aeval r f = 0) : g ∣ f := minpoly.dvd ℚ r hf
  have hmul := finiteMultiplicity_of_degree_pos_of_monic (minpoly.degree_pos hInt)
    (minpoly.monic hInt) hP
  obtain ⟨h, hEq, hh⟩ := hmul.exists_eq_pow_mul_and_not_dvd
  refine ⟨g, h, multiplicity g P, ?_, hEq, hg, ?_, ?_, hdvd⟩
  · exact Nat.pos_of_ne_zero (multiplicity_ne_zero.mpr (hdvd P hr))
  · exact (minpoly.irreducible hInt).separable.aeval_derivative_ne_zero hg
  · exact fun hz => hh (hdvd h hz)

private theorem opposite_signs_near (g : List ℚ) {r : ℝ}
    (hg : reval g r = 0) (hg' : aeval r (listPoly g).derivative ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {a b : ℚ}, (a : ℝ) < r → r < (b : ℝ) →
      r - (a : ℝ) < ε → (b : ℝ) - r < ε →
      horner id a g * horner id b g < 0 := by
  let G := (listPoly g).map (algebraMap ℚ ℝ)
  have hG (x : ℝ) : G.eval x = reval g x := by
    rw [reval_eq, aeval_def, eval_map]
  obtain ⟨K, hK⟩ := dvd_iff_isRoot.mpr (show G.IsRoot r from (hG r).trans hg)
  have hg'R : G.derivative.eval r ≠ 0 := by
    simpa only [G, derivative_map, eval_map, aeval_def] using hg'
  have hKr : K.eval r ≠ 0 := by
    simpa [hK, derivative_mul] using hg'R
  have hc : Continuous (fun x : ℝ => K.eval x * K.eval r) :=
    K.continuous.mul continuous_const
  have hev : ∀ᶠ x in 𝓝 r, 0 < K.eval x * K.eval r :=
    hc.continuousAt (Ioi_mem_nhds (mul_self_pos.mpr hKr))
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε, hε, ?_⟩
  intro a b har hrb ha hb
  have haK := hε' (show dist (a : ℝ) r < ε by
    simpa [Real.dist_eq, abs_sub_comm (a : ℝ) r, abs_of_pos (sub_pos.mpr har)] using ha)
  have hbK := hε' (show dist (b : ℝ) r < ε by
    simpa [Real.dist_eq, abs_of_pos (sub_pos.mpr hrb)] using hb)
  have hKP : 0 < K.eval (a : ℝ) * K.eval (b : ℝ) := by
    rcases mul_pos_iff.mp haK with haK | haK
    · exact mul_pos haK.1 ((mul_pos_iff_of_pos_right haK.2).mp hbK)
    · rcases mul_pos_iff.mp hbK with hbK | hbK
      · exact (not_lt_of_gt hbK.2 haK.2).elim
      · exact mul_pos_of_neg_of_neg haK.1 hbK.1
  have hEval (x : ℝ) : reval g x = (x - r) * K.eval x := by
    rw [← hG, hK]
    simp
  have hsgn : reval g (a : ℝ) * reval g (b : ℝ) < 0 := by
    calc
      _ = ((a : ℝ) - r) * ((b : ℝ) - r) * (K.eval (a : ℝ) * K.eval (b : ℝ)) := by
        rw [hEval (a : ℝ), hEval (b : ℝ)]
        ring
      _ < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr har) (sub_pos.mpr hrb)) hKP
  rw [← cast_horner, ← cast_horner] at hsgn
  exact_mod_cast hsgn

private theorem small_rational_interval {B : ℚ} {r ε : ℝ}
    (hr : |r| < (B : ℝ)) (hε : 0 < ε) :
    ∃ a b : ℚ, -B ≤ a ∧ b ≤ B ∧ (a : ℝ) < r ∧ r < (b : ℝ) ∧
      (b : ℝ) - (a : ℝ) < ε := by
  obtain ⟨a, ha, har⟩ := exists_rat_btwn (max_lt (abs_lt.mp hr).1
    (show r - ε / 2 < r by linarith))
  obtain ⟨b, hrb, hb⟩ := exists_rat_btwn (lt_min (abs_lt.mp hr).2
    (show r < r + ε / 2 by linarith))
  have haB : -(B : ℝ) < (a : ℝ) := (le_max_left _ _).trans_lt ha
  have hbB : (b : ℝ) < (B : ℝ) := hb.trans_le (min_le_left _ _)
  have haε : r - ε / 2 < (a : ℝ) := (le_max_right _ _).trans_lt ha
  have hbε : (b : ℝ) < r + ε / 2 := hb.trans_le (min_le_right _ _)
  exact ⟨a, b, by exact_mod_cast haB.le, by exact_mod_cast hbB.le, har, hrb, by linarith⟩

private theorem checkCertificate_complete (p f : List ℤ) {r : ℝ} (hr : IsLargest p r) :
    ∃ c s, checkCertificate p f c = some s := by
  let B := rootLimit p
  let P : List ℚ := p.map Int.cast
  let F : List ℚ := f.map Int.cast
  have hB : 0 ≤ B := by dsimp [B, rootLimit]; positivity
  have hrB : |r| < (B : ℝ) := root_abs_lt_of_largest hr
  have hP : listPoly P ≠ 0 := by
    change listPoly (p.map (Int.castRingHom ℚ)) ≠ 0
    rw [listPoly_map]
    exact (Polynomial.map_ne_zero_iff Int.cast_injective).mpr (ne_zero_of_largest hr)
  have hPr : aeval r (listPoly P) = 0 := (reval_eq P r).symm.trans hr.1
  obtain ⟨G, H, m, hm, hPH, hGr, hGderiv, hHr, hdiv⟩ := rational_factor_at hP hPr
  let g := G.coeffList.reverse
  let h := H.coeffList.reverse
  have hG : listPoly g = G := listPoly_coeffList G
  have hH : listPoly h = H := listPoly_coeffList H
  have hp : productCheck P g h m = true := (productCheck_iff P g h m).mpr (by
    rwa [hG, hH])
  obtain ⟨εg, hεg, hgNear⟩ := opposite_signs_near g
    (by rwa [reval_eq, hG]) (by rwa [hG])
  obtain ⟨εh, hεh, hhNear⟩ := near_intervalSign h hB hrB.le (by rwa [reval_eq, hH])
  have hfNear : ∃ ε : ℝ, 0 < ε ∧ ∀ {a b : ℚ}, -B ≤ a → b ≤ B →
      (a : ℝ) < r → r < (b : ℝ) → (b : ℝ) - (a : ℝ) < ε →
      reval F r ≠ 0 → (intervalSign F B a b).isSome = true := by
    by_cases hf : reval F r = 0
    · exact ⟨1, zero_lt_one, fun _ _ _ _ _ hnz => (hnz hf).elim⟩
    · obtain ⟨ε, hε, hF⟩ := near_intervalSign F hB hrB.le hf
      exact ⟨ε, hε, fun ha hb har hrb hw _ => hF ha hb har hrb hw⟩
  obtain ⟨εf, hεf, hfNear⟩ := hfNear
  obtain ⟨a, b, ha, hb, har, hrb, hw⟩ :=
    small_rational_interval hrB (lt_min hεg (lt_min hεh hεf))
  have hab : a < b := by exact_mod_cast har.trans hrb
  have hg := hgNear har hrb
    (show r - (a : ℝ) < εg by linarith [hw.trans_le (min_le_left _ _)])
    (show (b : ℝ) - r < εg by linarith [hw.trans_le (min_le_left _ _)])
  have hh := hhNear ha hb har hrb
    (hw.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨n, hn, ht⟩ := tailCheck_complete P hb fun x hx _ hpx =>
    (not_le_of_gt (hrb.trans_le hx)) (hr.2 hpx)
  have hc : -B ≤ a ∧ a < b ∧ b ≤ B ∧ 0 < n ∧ 0 < m ∧
      productCheck P g h m = true ∧ horner id a g * horner id b g < 0 ∧
      (intervalSign h B a b).isSome = true ∧ tailCheck P B b n = true :=
    ⟨ha, hab, hb, hn, hm, hp, hg, hh, ht⟩
  have hcheck (q : List ℚ) : checkCertificate p f (a, b, n, m, g, h, q) =
      (if productCheck F g q 1 then some .eq else intervalSign F B a b) := by
    change (if -B ≤ a ∧ a < b ∧ b ≤ B ∧ 0 < n ∧ 0 < m ∧
      productCheck P g h m = true ∧ horner id a g * horner id b g < 0 ∧
      (intervalSign h B a b).isSome = true ∧ tailCheck P B b n = true then
      if productCheck F g q 1 then some .eq else intervalSign F B a b
      else none) = _
    rw [if_pos hc]
  by_cases hf : reval F r = 0
  · have hf' : aeval r (listPoly F) = 0 := (reval_eq F r).symm.trans hf
    obtain ⟨Q, hF⟩ := hdiv (listPoly F) hf'
    let q := Q.coeffList.reverse
    have hfq : productCheck F g q 1 = true :=
      (productCheck_iff F g q 1).mpr (by simpa [hG, q, listPoly_coeffList] using hF)
    exact ⟨(a, b, n, m, g, h, q), .eq, by
      simp [hcheck, hfq]⟩
  · have hsign := hfNear ha hb har hrb
      (hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hf
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsign
    cases hq : productCheck F g [] 1
    · exact ⟨(a, b, n, m, g, h, []), s, by
        simpa [hcheck, hq] using hs⟩
    · exact ⟨(a, b, n, m, g, h, []), .eq, by
        simp [hcheck, hq]⟩

end OMA.S_mo_342456

open Polynomial OMA.S_mo_342456 in
theorem OMA.solution : type_of% @OMA.S_mo_342456.main := by
  intro p f r hr
  let pc := p.coeffList.reverse
  let fc := f.coeffList.reverse
  have hpc : IsLargest pc r := by
    simpa only [IsLargest, reval_int, pc, listPoly_coeffList] using hr
  constructor
  · obtain ⟨c, s, hs⟩ := checkCertificate_complete pc fc hpc
    exact ⟨Encodable.encode c, s, by simpa [exactSignStep, Encodable.encodek] using hs⟩
  · intro n s hs
    change exactSignStep pc fc n = some s at hs
    unfold exactSignStep at hs
    cases h : Encodable.decode (α := Certificate) n with
    | none => simp [h] at hs
    | some c =>
      have hcert : checkCertificate pc fc c = some s := by simpa [h] using hs
      simpa only [reval_int, fc, listPoly_coeffList] using
        checkCertificate_sound pc fc hpc c hcert
