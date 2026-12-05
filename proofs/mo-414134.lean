import OMAStatements.S_mo_414134
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Tactic.Group
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
open Matrix

namespace OMA.S_mo_414134

private theorem act_eq_mulVec {n : ℕ} (a : GLQ n) (x : Vec n ℚ) :
    act a x = a.val *ᵥ x := rfl

@[simp] private theorem act_one {n : ℕ} (x : Vec n ℚ) :
    act 1 x = x := by
  simp [act_eq_mulVec]

private theorem act_mul {n : ℕ} (a b : GLQ n) (x : Vec n ℚ) :
    act (a * b) x = act a (act b x) := by
  simp [act_eq_mulVec, Matrix.mulVec_mulVec]

@[simp] private theorem act_inv_act {n : ℕ} (a : GLQ n) (x : Vec n ℚ) :
    act a⁻¹ (act a x) = x := by rw [← act_mul, inv_mul_cancel, act_one]

@[simp] private theorem act_act_inv {n : ℕ} (a : GLQ n) (x : Vec n ℚ) :
    act a (act a⁻¹ x) = x := by rw [← act_mul, mul_inv_cancel, act_one]

private theorem mem_standard {n : ℕ} {x : Vec n ℚ} :
    x ∈ standardLattice n ↔ ∀ i, ∃ z : ℤ, (z : ℚ) = x i := by
  classical
  constructor
  · rintro ⟨z, rfl⟩ i
    exact ⟨z i, rfl⟩
  · intro h
    choose z hz using h
    exact ⟨z, funext hz⟩

private theorem castVec_mem {n : ℕ} (x : Vec n ℤ) :
    castVec x ∈ standardLattice n := ⟨x, rfl⟩

private theorem rationalize_injective (n : ℕ) : Function.Injective (rationalize n) := by
  intro a b h
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  exact Int.cast_injective (α := ℚ) (congrArg (fun g : GLQ n => g i j) h)

private theorem rationalize_preserves {n : ℕ} (g : GLZ n) {x : Vec n ℚ}
    (hx : x ∈ standardLattice n) : act (rationalize n g) x ∈ standardLattice n := by
  obtain ⟨z, rfl⟩ := hx
  refine ⟨g.val *ᵥ z, ?_⟩
  ext i
  simp [act_eq_mulVec, Matrix.mulVec, dotProduct, rationalize, castVec]

private theorem act_single {n : ℕ} (a : GLQ n) (i j : Fin n) :
    act a (Pi.single j 1) i = a i j := by
  classical
  simp [act_eq_mulVec, Matrix.mulVec_single]

private theorem from_integral_action {n : ℕ} (a : GLQ n)
    (ha : ∀ x ∈ standardLattice n, act a x ∈ standardLattice n)
    (hai : ∀ x ∈ standardLattice n, act a⁻¹ x ∈ standardLattice n) :
    ∃ g : GLZ n, rationalize n g = a := by
  classical
  have hcol (i j : Fin n) : ∃ z : ℤ, (z : ℚ) = a i j := by
    have hstd : Pi.single j (1 : ℚ) ∈ standardLattice n := by
      refine ⟨Pi.single j (1 : ℤ), ?_⟩
      ext k
      by_cases hk : k = j <;> simp [castVec, hk, Pi.single_eq_of_ne]
    simpa only [act_single] using (mem_standard.mp (ha _ hstd) i)
  have hcol' (i j : Fin n) : ∃ z : ℤ, (z : ℚ) = a⁻¹ i j := by
    have hstd : Pi.single j (1 : ℚ) ∈ standardLattice n := by
      refine ⟨Pi.single j (1 : ℤ), ?_⟩
      ext k
      by_cases hk : k = j <;> simp [castVec, hk, Pi.single_eq_of_ne]
    simpa only [act_single] using (mem_standard.mp (hai _ hstd) i)
  choose m hm using hcol
  choose m' hm' using hcol'
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of m
  let M' : Matrix (Fin n) (Fin n) ℤ := Matrix.of m'
  let mQ : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℚ :=
    (Int.castRingHom ℚ).mapMatrix
  have hmap : mQ M = a.val := Matrix.ext hm
  have hmap' : mQ M' = a⁻¹.val := Matrix.ext hm'
  have hi : Function.Injective mQ := by
    intro x y h
    ext i j
    exact Int.cast_injective (α := ℚ) (congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M i j) h)
  have hmul : M * M' = 1 := hi (by rw [map_mul, hmap, hmap', map_one, a.mul_inv])
  have hmul' : M' * M = 1 := hi (by rw [map_mul, hmap, hmap', map_one, a.inv_mul])
  exact ⟨⟨M, M', hmul, hmul'⟩, Units.ext hmap⟩

private theorem denominator_pos (n : ℕ) : 0 < denominator n :=
  Nat.factorial_pos _

private theorem std_box_finite {n : ℕ} (C : ℚ) :
    {x : Vec n ℚ | x ∈ standardLattice n ∧ ∀ i, |x i| ≤ C}.Finite := by
  classical
  let T : Finset ℤ := Finset.Icc (-⌈C⌉) ⌈C⌉
  refine ((Set.toFinite {z : Fin n → T | True}).image
    (fun z => castVec (fun i => (z i).val))).subset ?_
  intro x hx
  obtain ⟨z, rfl⟩ := hx.1
  have hb : ∀ i, z i ∈ T := by
    intro i
    apply Finset.mem_Icc.mpr
    have h : |(z i : ℚ)| ≤ C := hx.2 i
    have hc : C ≤ (⌈C⌉ : ℤ) := Int.le_ceil C
    have hr : |(z i : ℚ)| ≤ (⌈C⌉ : ℤ) := h.trans hc
    exact abs_le.mp (by exact_mod_cast hr)
  exact ⟨fun i => ⟨z i, hb i⟩, trivial, rfl⟩

private theorem integer_multiple {n : ℕ} (x : Vec n ℚ) :
    ∃ d : ℚ, 0 < d ∧ d • x ∈ standardLattice n := by
  let d : ℕ := ∏ i, (x i).den
  have hd : 0 < d := Finset.prod_pos fun i _ => (x i).den_pos
  refine ⟨(d : ℚ), by exact_mod_cast hd, mem_standard.mpr ?_⟩
  intro i
  have hdi : (x i).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨m, hm⟩ := hdi
  refine ⟨(m : ℤ) * (x i).num, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  have he : ((x i).den : ℚ) * x i = (x i).num := by
    calc
      ((x i).den : ℚ) * x i = x i * (x i).den := mul_comm _ _
      _ = _ := Rat.mul_den_eq_num (x i)
  rw [hm, Nat.cast_mul, mul_comm ((x i).den : ℚ), mul_assoc, he]

private structure LatticeNorm {n : ℕ} (L : Submodule ℤ (Vec n ℚ)) where
  value : Vec n ℚ → ℚ
  nonneg : ∀ x, 0 ≤ value x
  add_le : ∀ x y, value (x + y) ≤ value x + value y
  smul_eq : ∀ (a : ℚ) x, value (a • x) = |a| * value x
  lower : ∀ x ∈ L, x ≠ 0 → 1 ≤ value x
  controls : ∃ c : ℚ, 0 < c ∧ ∀ x i, c * |x i| ≤ value x

private theorem LatticeNorm.zero {n : ℕ} {L : Submodule ℤ (Vec n ℚ)}
    (p : LatticeNorm L) : p.value 0 = 0 := by
  simpa using p.smul_eq 0 (0 : Vec n ℚ)

private theorem LatticeNorm.pos {n : ℕ} {L : Submodule ℤ (Vec n ℚ)}
    (p : LatticeNorm L) {x : Vec n ℚ} (hx : x ≠ 0) : 0 < p.value x := by
  obtain ⟨c, hc, hp⟩ := p.controls
  have hi : ∃ i, x i ≠ 0 := by contrapose! hx; exact funext hx
  obtain ⟨i, hi⟩ := hi
  exact (mul_pos hc (abs_pos.mpr hi)).trans_le (hp x i)

private theorem LatticeNorm.sum_le {n : ℕ} {L : Submodule ℤ (Vec n ℚ)}
    (p : LatticeNorm L) {ι : Type*} (s : Finset ι) (v : ι → Vec n ℚ) :
    p.value (∑ i ∈ s, v i) ≤ ∑ i ∈ s, p.value (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [p.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (p.add_le _ _).trans (add_le_add le_rfl ih)

private theorem LatticeNorm.sublevel_finite {n : ℕ} (p : LatticeNorm (standardLattice n))
    (r : ℚ) : {x | x ∈ standardLattice n ∧ p.value x ≤ r}.Finite := by
  obtain ⟨c, hc, hp⟩ := p.controls
  exact (std_box_finite (r / c)).subset fun x hx =>
    ⟨hx.1, fun i => (le_div_iff₀ hc).mpr (by simpa [mul_comm] using (hp x i).trans hx.2)⟩

private def unitVectors {n : ℕ} (p : LatticeNorm (standardLattice n)) : Set (Vec n ℚ) :=
  {x | x ∈ standardLattice n ∧ p.value x = 1}

private theorem units_finite {n : ℕ} (p : LatticeNorm (standardLattice n)) :
    (unitVectors p).Finite :=
  (p.sublevel_finite 1).subset fun _ h => ⟨h.1, h.2.le⟩

private def IsInvariant {n : ℕ} (G : Subgroup (GLQ n))
    (p : LatticeNorm (standardLattice n)) : Prop :=
  ∀ g ∈ G, ∀ x, p.value (act g x) = p.value x

private theorem exists_invariant_norm {n : ℕ} (G : Subgroup (GLQ n)) [Finite G] :
    ∃ p : LatticeNorm (standardLattice n), IsInvariant G p := by
  classical
  let := Fintype.ofFinite G
  let p (x : Vec n ℚ) := ∑ g : G, ∑ i : Fin n, |act g.val x i|
  have hcoord (x : Vec n ℚ) (i : Fin n) : |x i| ≤ p x := by
    have hi : |act (1 : G).val x i| ≤ ∑ j : Fin n, |act (1 : G).val x j| :=
      Finset.single_le_sum (f := fun j : Fin n => |act (1 : G).val x j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have hg : (∑ j : Fin n, |act (1 : G).val x j|) ≤ p x :=
      Finset.single_le_sum (f := fun g : G => ∑ j : Fin n, |act g.val x j|)
        (fun g _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ (1 : G))
    simpa using hi.trans hg
  refine ⟨⟨p, ?_, ?_, ?_, ?_, ⟨1, by norm_num, fun x i => by simpa using hcoord x i⟩⟩, ?_⟩
  · exact fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  · intro x y
    simp only [p, ← Finset.sum_add_distrib, map_add, Pi.add_apply]
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => abs_add_le _ _
  · intro a x
    simp only [p, map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]
  · intro x hx hne
    have hi : ∃ i, x i ≠ 0 := by contrapose! hne; exact funext hne
    obtain ⟨i, hi⟩ := hi
    obtain ⟨z, hz⟩ := mem_standard.mp hx i
    apply le_trans _ (hcoord x i)
    rw [← hz]
    have hz' : z ≠ 0 := fun h => hi (by simpa [h] using hz.symm)
    exact_mod_cast (Int.one_le_abs hz')
  · intro g hg x
    let a : G := ⟨g, hg⟩
    change p (act a.val x) = p x
    simpa only [p, ← act_mul] using
      (Fintype.sum_equiv (Equiv.mulRight a)
        (fun h : G => ∑ i : Fin n, |act (h.val * a.val) x i|)
        (fun h : G => ∑ i : Fin n, |act h.val x i|) (fun _ => rfl))


private theorem invariant_projection {n : ℕ} (G : Subgroup (GLQ n)) [Finite G]
    (W : Submodule ℚ (Vec n ℚ)) (hW : ∀ g ∈ G, ∀ x ∈ W, act g x ∈ W) :
    ∃ P : Vec n ℚ →ₗ[ℚ] Vec n ℚ,
      (∀ x, P x ∈ W) ∧ (∀ x ∈ W, P x = x) ∧
      ∀ g ∈ G, ∀ x, P (act g x) = act g (P x) := by
  classical
  let := Fintype.ofFinite G
  obtain ⟨W', hWW'⟩ := Submodule.exists_isCompl W
  let Q := W.subtype.comp (W.projectionOnto W' hWW')
  let term (g : G) : Vec n ℚ →ₗ[ℚ] Vec n ℚ :=
    (act g.val⁻¹).toLinearMap.comp (Q.comp (act g.val).toLinearMap)
  let k : ℚ := Fintype.card G
  have hk : k ≠ 0 := by
    change (Fintype.card G : ℚ) ≠ 0
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)
  let P := k⁻¹ • ∑ g : G, term g
  have hP (x : Vec n ℚ) : P x = k⁻¹ • ∑ g : G, act g.val⁻¹ (Q (act g.val x)) := by
    simp [P, term, LinearMap.sum_apply]
  have hQ (x : Vec n ℚ) : Q x ∈ W := (W.projectionOnto W' hWW' x).property
  have hQfix (x : Vec n ℚ) (hx : x ∈ W) : Q x = x := by
    exact congrArg Subtype.val (W.projectionOnto_apply_left hWW' ⟨x, hx⟩)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro x
    rw [hP]
    exact W.smul_mem _ (W.sum_mem fun g _ => hW _ (G.inv_mem g.property) _ (hQ _))
  · intro x hx
    rw [hP]
    simp_rw [fun g : G => hQfix _ (hW g.val g.property x hx), act_inv_act,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ, ← smul_assoc,
      smul_eq_mul, show (Fintype.card G : ℚ) = k from rfl, inv_mul_cancel₀ hk, one_smul]
  · intro g hg x
    let a : G := ⟨g, hg⟩
    rw [hP, hP, map_smul, map_sum]
    congr 1
    apply Fintype.sum_equiv (Equiv.mulRight a)
    intro h
    change act h.val⁻¹ (Q (act h.val (act g x))) =
      act g (act (h.val * g)⁻¹ (Q (act (h.val * g) x)))
    rw [← act_mul, ← act_mul, _root_.mul_inv_rev, mul_inv_cancel_left]

-- Shrink an invariant complementary direction until another lattice vector reaches length one.
private theorem enlarge_unit_span {n : ℕ} (G : Subgroup (GLQ n)) [Finite G]
    (hstd : ∀ g ∈ G, ∀ x ∈ standardLattice n, act g x ∈ standardLattice n)
    (p : LatticeNorm (standardLattice n)) (hp : IsInvariant G p)
    (hproper : Submodule.span ℚ (unitVectors p) ≠ ⊤) :
    ∃ q : LatticeNorm (standardLattice n), IsInvariant G q ∧
      Submodule.span ℚ (unitVectors p) < Submodule.span ℚ (unitVectors q) := by
  classical
  let W := Submodule.span ℚ (unitVectors p)
  have hW : ∀ g ∈ G, ∀ x ∈ W, act g x ∈ W := by
    intro g hg x hx
    refine Submodule.span_induction (p := fun x _ => act g x ∈ W) ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact Submodule.subset_span ⟨hstd _ hg _ hy.1, (hp _ hg _).trans hy.2⟩
    · simp
    · intro y z _ _ hy hz
      simpa only [map_add] using W.add_mem hy hz
    · intro a y _ hy
      simpa only [map_smul] using W.smul_mem a hy
  obtain ⟨P, hP, hfix, hcomm⟩ := invariant_projection G W hW
  have hy : ∃ y : Vec n ℚ, y ∉ W := by
    by_contra! h
    exact hproper (eq_top_iff.mpr fun x _ => h x)
  obtain ⟨y, hy⟩ := hy
  let Q : Vec n ℚ →ₗ[ℚ] Vec n ℚ := LinearMap.id - P
  have hQ (x : Vec n ℚ) : Q x = x - P x := rfl
  have hdecomp (x : Vec n ℚ) : P x + Q x = x := by rw [hQ]; abel
  have hQy : Q y ≠ 0 := by
    intro e
    rw [hQ, sub_eq_zero] at e
    exact hy (e ▸ hP y)
  have hPQ : P (Q y) = 0 := by rw [hQ, map_sub, hfix _ (hP y), sub_self]
  obtain ⟨d, hd, hdmem⟩ := integer_multiple (Q y)
  let z := d • Q y
  have hzne : z ≠ 0 := smul_ne_zero hd.ne' hQy
  have hPz : P z = 0 := by simp [z, hPQ]
  let f (t : ℚ) (x : Vec n ℚ) := p.value (P x) + t * p.value (Q x)
  let δ : ℚ := (1 + p.value z)⁻¹
  have hδpos : 0 < δ := inv_pos.mpr (by linarith [p.nonneg z])
  have hδ : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [p.nonneg z])
  have hsmall : f δ z < 1 := by
    have hp0 : 0 < 1 + p.value z := by linarith [p.nonneg z]
    simp only [f, hPz, p.zero, hQ, sub_zero, zero_add, δ, ← div_eq_inv_mul]
    exact (div_lt_iff₀ hp0).mpr (by linarith)
  have hbase (x : Vec n ℚ) : p.value x ≤ p.value (P x) + p.value (Q x) := by
    simpa only [hdecomp] using p.add_le (P x) (Q x)
  have hδbase (x : Vec n ℚ) : δ * p.value x ≤ f δ x := by
    have hmul := mul_le_mul_of_nonneg_left (hbase x) hδpos.le
    have hp' := mul_le_mul_of_nonneg_right hδ (p.nonneg (P x))
    simp only [f]
    linarith only [hmul, hp', mul_add δ (p.value (P x)) (p.value (Q x))]
  let bad := {x | x ∈ standardLattice n ∧ x ≠ 0 ∧ f δ x < 1}
  have hbad : bad.Finite := (p.sublevel_finite (1 / δ)).subset fun x hx =>
    ⟨hx.1, (le_div_iff₀ hδpos).mpr
      (by simpa only [mul_comm (p.value x) δ] using (hδbase x).trans hx.2.2.le)⟩
  have hzbad : z ∈ bad := ⟨hdmem, hzne, hsmall⟩
  let τ (x : Vec n ℚ) := (1 - p.value (P x)) / p.value (Q x)
  have hden (x : Vec n ℚ) (hx : x ∈ bad) : 0 < p.value (Q x) := by
    apply p.pos
    intro h
    have hpx : P x = x := by simpa [h] using hdecomp x
    have := hx.2.2
    simp only [f, hpx, h, p.zero, mul_zero, add_zero] at this
    exact (not_lt_of_ge (p.lower x hx.1 hx.2.1)) this
  have hτ1 (x : Vec n ℚ) (hx : x ∈ bad) : τ x ≤ 1 := by
    change (1 - p.value (P x)) / p.value (Q x) ≤ 1
    rw [div_le_iff₀ (hden x hx), one_mul]
    linarith only [hbase x, p.lower x hx.1 hx.2.1]
  have hδτ (x : Vec n ℚ) (hx : x ∈ bad) : δ < τ x := by
    change δ < (1 - p.value (P x)) / p.value (Q x)
    rw [lt_div_iff₀ (hden x hx)]
    have h := hx.2.2
    change p.value (P x) + δ * p.value (Q x) < 1 at h
    linarith only [h]
  obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_max_image hbad.toFinset τ
    ⟨z, hbad.mem_toFinset.mpr hzbad⟩
  have hx₀bad := hbad.mem_toFinset.mp hx₀
  let t := τ x₀
  have hδt : δ ≤ t := (hδτ x₀ hx₀bad).le
  have ht1 : t ≤ 1 := hτ1 x₀ hx₀bad
  have htpos : 0 < t := hδpos.trans_le hδt
  have hlevel (x : Vec n ℚ) (hx : x ∈ standardLattice n) (hxne : x ≠ 0) : 1 ≤ f t x := by
    by_cases hb : f δ x < 1
    · have hxb : x ∈ bad := ⟨hx, hxne, hb⟩
      have hh : τ x ≤ t := hmax x (hbad.mem_toFinset.mpr hxb)
      change (1 - p.value (P x)) / p.value (Q x) ≤ t at hh
      have := (div_le_iff₀ (hden x hxb)).mp hh
      change 1 ≤ p.value (P x) + t * p.value (Q x)
      linarith only [this]
    · have hmono := mul_le_mul_of_nonneg_right hδt (p.nonneg (Q x))
      change 1 ≤ p.value (P x) + t * p.value (Q x)
      exact (le_of_not_gt hb).trans (add_le_add le_rfl hmono)
  have hfbase (x : Vec n ℚ) : t * p.value x ≤ f t x := by
    have hmul := mul_le_mul_of_nonneg_left (hbase x) htpos.le
    have hp' := mul_le_mul_of_nonneg_right ht1 (p.nonneg (P x))
    simp only [f]
    linarith only [hmul, hp', mul_add t (p.value (P x)) (p.value (Q x))]
  let q : LatticeNorm (standardLattice n) :=
    { value := f t
      nonneg := fun x => add_nonneg (p.nonneg _) (mul_nonneg htpos.le (p.nonneg _))
      add_le := by
        intro x y
        simp only [f, map_add]
        have h₁ := p.add_le (P x) (P y)
        have h₂ := mul_le_mul_of_nonneg_left (p.add_le (Q x) (Q y)) htpos.le
        linarith only [h₁, h₂, mul_add t (p.value (Q x)) (p.value (Q y))]
      smul_eq := by intro a x; simp only [f, map_smul, p.smul_eq]; ring
      lower := hlevel
      controls := by
        obtain ⟨c, hc, hcoord⟩ := p.controls
        exact ⟨t * c, mul_pos htpos hc, fun x i => by
          rw [mul_assoc]
          exact (mul_le_mul_of_nonneg_left (hcoord x i) htpos.le).trans (hfbase x)⟩ }
  refine ⟨q, ?_, ?_⟩
  · intro g hg x
    have hcomm' : Q (act g x) = act g (Q x) := by
      rw [hQ, hQ, hcomm g hg, map_sub]
    change f t (act g x) = f t x
    simp only [f, hcomm g hg, hcomm', hp g hg]
  · have hfW (r : ℚ) (x : Vec n ℚ) (hx : x ∈ W) : f r x = p.value x := by
      simp [f, hQ, hfix x hx, p.zero]
    have hsub : W ≤ Submodule.span ℚ (unitVectors q) := Submodule.span_mono fun x hx =>
      ⟨hx.1, (hfW t x (Submodule.subset_span hx)).trans hx.2⟩
    refine lt_of_le_of_ne hsub ?_
    intro h
    have hvalue : f t x₀ = 1 := by
      change p.value (P x₀) +
        ((1 - p.value (P x₀)) / p.value (Q x₀)) * p.value (Q x₀) = 1
      rw [div_mul_cancel₀ _ (hden x₀ hx₀bad).ne']
      ring
    have hmem : x₀ ∈ W := by
      change x₀ ∈ Submodule.span ℚ (unitVectors p)
      rw [h]
      exact Submodule.subset_span ⟨hx₀bad.1, hvalue⟩
    have hlt := hx₀bad.2.2
    rw [hfW δ x₀ hmem] at hlt
    exact (not_lt_of_ge (p.lower x₀ hx₀bad.1 hx₀bad.2.1)) hlt

private theorem exists_spanning_norm {n : ℕ} (G : Subgroup (GLQ n)) [Finite G]
    (hstd : ∀ g ∈ G, ∀ x ∈ standardLattice n, act g x ∈ standardLattice n) :
    ∃ p : LatticeNorm (standardLattice n), IsInvariant G p ∧
      Submodule.span ℚ (unitVectors p) = ⊤ := by
  classical
  let d (p : LatticeNorm (standardLattice n)) :=
    Module.finrank ℚ (Submodule.span ℚ (unitVectors p))
  let s := (Finset.range (n + 1)).filter
    (fun k => ∃ p : LatticeNorm (standardLattice n), IsInvariant G p ∧ d p = k)
  have hs (p : LatticeNorm (standardLattice n)) (hp : IsInvariant G p) : d p ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Submodule.finrank_le _).trans (by simp [Vec]))), ⟨p, hp, rfl⟩⟩
  obtain ⟨p₀, hp₀⟩ := exists_invariant_norm G
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image s id ⟨d p₀, hs p₀ hp₀⟩
  obtain ⟨p, hp, hpdim⟩ := (Finset.mem_filter.mp hk).2
  refine ⟨p, hp, ?_⟩
  by_contra h
  obtain ⟨q, hq, hlt⟩ := enlarge_unit_span G hstd p hp h
  have hdlt : d p < d q := Submodule.finrank_lt_finrank_of_lt hlt
  exact (not_lt_of_ge (hpdim ▸ hmax (d q) (hs q hq))) hdlt


private theorem unit_basis_bound {n : ℕ} {L : Submodule ℤ (Vec n ℚ)}
    (p : LatticeNorm L) (hunit : ∀ i, p.value (Pi.single i 1) ≤ 1) (x : Vec n ℚ) :
    p.value x ≤ ∑ i, |x i| := by
  classical
  have hx : (∑ i : Fin n, (x i) • Pi.single i (1 : ℚ)) = x := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  calc
    p.value x ≤ ∑ i : Fin n, p.value ((x i) • Pi.single i 1) :=
      calc
        p.value x = p.value (∑ i : Fin n, (x i) • Pi.single i 1) := congrArg p.value hx.symm
        _ ≤ _ := p.sum_le Finset.univ _
    _ ≤ ∑ i, |x i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [p.smul_eq]
      simpa using mul_le_mul_of_nonneg_left (hunit i) (abs_nonneg (x i))

-- Pigeonhole the fractional parts of consecutive multiples of a lattice vector.
private theorem grid_coordinates {n : ℕ} {L : Submodule ℤ (Vec n ℚ)}
    (hL : standardLattice n ≤ L) (p : LatticeNorm L)
    (hunit : ∀ i, p.value (Pi.single i 1) ≤ 1) {x : Vec n ℚ} (hx : x ∈ L) :
    (denominator n : ℚ) • x ∈ standardLattice n := by
  classical
  let m := n + 1
  let k := m ^ n
  have hm : 0 < (m : ℚ) := by exact_mod_cast Nat.succ_pos n
  let v (a : Fin (k + 1)) : Vec n ℚ := fun i => Int.fract ((a.val : ℚ) * x i)
  have hv (a : Fin (k + 1)) : v a ∈ L := by
    have h₁ := L.smul_mem (a.val : ℤ) hx
    have h₂ := hL (castVec_mem (fun i => ⌊(a.val : ℚ) * x i⌋))
    convert L.sub_mem h₁ h₂ using 1
    ext i
    change Int.fract ((a.val : ℚ) * x i) =
      (a.val : ℤ) • x i - (⌊(a.val : ℚ) * x i⌋ : ℤ)
    rw [Int.fract, zsmul_eq_mul, Int.cast_natCast]
  let c (a : Fin (k + 1)) (i : Fin n) : Fin m :=
    ⟨⌊(m : ℚ) * v a i⌋.toNat, by
      have hlt : (m : ℚ) * v a i < (m : ℚ) := by
        simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one ((a.val : ℚ) * x i)) hm
      have hf : ⌊(m : ℚ) * v a i⌋ < (m : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast hlt)
      have hm' : 0 < m := Nat.succ_pos n
      omega⟩
  have hc (a : Fin (k + 1)) (i : Fin n) : ((c a i).val : ℤ) = ⌊(m : ℚ) * v a i⌋ := by
    apply Int.toNat_of_nonneg
    exact Int.floor_nonneg.mpr (mul_nonneg hm.le (Int.fract_nonneg _))
  have hinj : ¬ Function.Injective c := by
    intro h
    have hh := Fintype.card_le_of_injective _ h
    simp [k] at hh
  have hpair : ∃ a b : Fin (k + 1), a.val < b.val ∧ c a = c b := by
    by_contra! h
    apply hinj
    intro a b hab
    exact Fin.ext (le_antisymm (le_of_not_gt (fun hba => h b a hba hab.symm))
      (le_of_not_gt (fun hba => h a b hba hab)))
  obtain ⟨a, b, hab, hcode⟩ := hpair
  let y := v b - v a
  have hy : y ∈ L := L.sub_mem (hv b) (hv a)
  have hbnd (i : Fin n) : |y i| ≤ 1 / (m : ℚ) := by
    apply (le_div_iff₀ hm).mpr
    have hfloor : ⌊(m : ℚ) * v a i⌋ = ⌊(m : ℚ) * v b i⌋ :=
      (hc a i).symm.trans ((congrArg (fun f : Fin n → Fin m => ((f i).val : ℤ)) hcode).trans
        (hc b i))
    have h₁ := Int.floor_le ((m : ℚ) * v a i)
    have h₂ := Int.floor_le ((m : ℚ) * v b i)
    have h₃ := Int.lt_floor_add_one ((m : ℚ) * v a i)
    have h₄ := Int.lt_floor_add_one ((m : ℚ) * v b i)
    rw [hfloor] at h₁ h₃
    rw [mul_comm, ← abs_of_nonneg hm.le, ← abs_mul, abs_le]
    simp only [y, Pi.sub_apply, mul_sub]
    constructor <;> linarith only [h₁, h₂, h₃, h₄]
  have hy_small : p.value y < 1 := by
    calc
      p.value y ≤ ∑ i, |y i| := unit_basis_bound p hunit y
      _ ≤ ∑ _i : Fin n, (1 / (m : ℚ)) := Finset.sum_le_sum fun i _ => hbnd i
      _ < 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one_div]
        exact (div_lt_one hm).mpr (by dsimp [m]; exact_mod_cast Nat.lt_succ_self n)
  have hy_zero : y = 0 := by
    by_contra h
    exact (not_lt_of_ge (p.lower y hy h)) hy_small
  let d := b.val - a.val
  have hdpos : 0 < d := Nat.sub_pos_of_lt hab
  have hdle : d ≤ k := (Nat.sub_le ..).trans (Nat.le_of_lt_succ b.isLt)
  obtain ⟨q, hq⟩ := Nat.dvd_factorial hdpos hdle
  apply mem_standard.mpr
  intro i
  let w := ⌊(b.val : ℚ) * x i⌋ - ⌊(a.val : ℚ) * x i⌋
  have hd : (d : ℚ) * x i = (w : ℚ) := by
    have he := congrFun hy_zero i
    change Int.fract ((b.val : ℚ) * x i) - Int.fract ((a.val : ℚ) * x i) = 0 at he
    simp only [Int.fract] at he
    simp only [d, w, Nat.cast_sub hab.le, Int.cast_sub, sub_mul]
    linarith only [he]
  refine ⟨(q : ℤ) * w, ?_⟩
  have hD : denominator n = d * q := hq
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, hD, Nat.cast_mul]
  rw [mul_comm (d : ℚ), mul_assoc, hd]

private theorem lattice_presentation {n : ℕ} (L : Submodule ℤ (Vec n ℚ))
    (hstd : standardLattice n ≤ L)
    (hgrid : ∀ x ∈ L, (denominator n : ℚ) • x ∈ standardLattice n) :
    ∃ U : Finset (Vec n ℤ),
      (∀ u ∈ U, ∀ i, 0 ≤ u i ∧ u i < (denominator n : ℤ)) ∧
      candidateLattice U = L := by
  classical
  let D := denominator n
  have hD : 0 < (D : ℚ) := by exact_mod_cast denominator_pos n
  let box : Finset (Vec n ℤ) := (Finset.univ : Finset (Fin n → Fin D)).image
    (fun u i => ((u i).val : ℤ))
  have hbox (z : Vec n ℤ) : z ∈ box ↔ ∀ i, 0 ≤ z i ∧ z i < (D : ℤ) := by
    constructor
    · intro hz
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
      intro i
      change 0 ≤ ((u i).val : ℤ) ∧ ((u i).val : ℤ) < (D : ℤ)
      exact ⟨by positivity, by exact_mod_cast (u i).isLt⟩
    · intro hz
      let u (i : Fin n) : Fin D :=
        ⟨(z i).toNat, by have h := hz i; omega⟩
      exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, funext fun i =>
        Int.toNat_of_nonneg (hz i).1⟩
  let U := box.filter fun u => (D : ℚ)⁻¹ • castVec u ∈ L
  refine ⟨U, fun u hu => (hbox u).mp (Finset.mem_filter.mp hu).1, le_antisymm ?_ ?_⟩
  · apply sup_le hstd
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    exact (Finset.mem_filter.mp hu).2
  · intro x hx
    let floorVec := castVec (fun i => ⌊x i⌋)
    have hfloor : floorVec ∈ standardLattice n := castVec_mem _
    have hfrac : x - floorVec ∈ L := L.sub_mem hx (hstd hfloor)
    obtain ⟨z, hz⟩ := hgrid _ hfrac
    have hzi (i : Fin n) : (z i : ℚ) = (D : ℚ) * Int.fract (x i) := congrFun hz i
    have hzbox : z ∈ box := (hbox z).mpr fun i => by
      have hn := mul_nonneg hD.le (Int.fract_nonneg (x i))
      have hl := mul_lt_mul_of_pos_left (Int.fract_lt_one (x i)) hD
      rw [← hzi i] at hn hl
      exact ⟨by exact_mod_cast hn, by exact_mod_cast (by simpa using hl : (z i : ℚ) < D)⟩
    have hscale : (D : ℚ)⁻¹ • castVec z = x - floorVec := by
      rw [hz, smul_smul, inv_mul_cancel₀ hD.ne', one_smul]
    have hzU : z ∈ U := Finset.mem_filter.mpr ⟨hzbox, hscale ▸ hfrac⟩
    have hsub : (D : ℚ)⁻¹ • castVec z ∈ candidateLattice U :=
      Submodule.mem_sup_right (Submodule.subset_span ⟨z, hzU, rfl⟩)
    have hadd := (candidateLattice U).add_mem hsub (Submodule.mem_sup_left hfloor)
    rwa [hscale, sub_add_cancel] at hadd


set_option maxHeartbeats 1200000 in
private theorem exists_candidate {n : ℕ} (G : Subgroup (GLQ n)) [Finite G]
    (hstd : ∀ g ∈ G, ∀ x ∈ standardLattice n, act g x ∈ standardLattice n) :
    ∃ U b, Candidate U (conjugate b G) ∧
      Transports b (standardLattice n) (candidateLattice U) := by
  classical
  obtain ⟨p, hp, hspan⟩ := exists_spanning_norm G hstd
  let S := unitVectors p
  have : Fintype S := (units_finite p).fintype
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℚ S
  have hn : Module.finrank ℚ (Submodule.span ℚ S) = n := by
    change Module.finrank ℚ (Submodule.span ℚ (unitVectors p)) = n
    rw [hspan]
    simp [Vec]
  rw [hn] at hex
  obtain ⟨w, hw, hwspan, hwli⟩ := hex
  -- Replacing a column of a largest-determinant tuple bounds each normalized coordinate by one.
  let mat (v : Fin n → S) : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.of fun i j => (v j).val i
  let v₀ : Fin n → S := fun j => ⟨w j, hw j⟩
  have hv₀ : (mat v₀).det ≠ 0 := by
    have hdet := ((Pi.basisFun ℚ (Fin n)).is_basis_iff_det (v := w)).mp
      ⟨hwli, hwspan.trans hspan⟩
    have heq : (Pi.basisFun ℚ (Fin n)).toMatrix w = mat v₀ := by
      ext i j
      simp [Module.Basis.toMatrix_apply, mat, v₀]
    rw [Module.Basis.det_apply, heq] at hdet
    exact hdet.ne_zero
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ (fun u => |(mat u).det|)
    ⟨v₀, Finset.mem_univ _⟩
  have hvdet : (mat v).det ≠ 0 := abs_pos.mp ((abs_pos.mpr hv₀).trans_le (hv _ (Finset.mem_univ _)))
  let P := Matrix.GeneralLinearGroup.mkOfDetNeZero (mat v) hvdet
  let b := P⁻¹
  have hPval : P.val = mat v := rfl
  have hPcol (i : Fin n) : act P (Pi.single i 1) = (v i).val := by
    ext j
    rw [act_single]
    rfl
  have hbounded {x : Vec n ℚ} (hx : x ∈ S) (i : Fin n) : |act b x i| ≤ 1 := by
    let v' := Function.update v i (⟨x, hx⟩ : S)
    have hupdate : mat v' = (mat v).updateCol i x := by
      ext j k
      by_cases hk : k = i
      · subst k
        simp [mat, v']
      · simp [mat, v', hk, Function.update_of_ne, Matrix.updateCol_ne]
    have hcomb : (fun k => ∑ j : Fin n, (act b x j) • mat v k j) = x := by
      have h := act_act_inv P x
      rw [act_eq_mulVec, hPval] at h
      calc
        _ = mat v *ᵥ act b x := by ext k; simp [Matrix.mulVec, dotProduct, mul_comm]
        _ = x := h
    have hcramer := Matrix.det_updateCol_sum (mat v) i (act b x)
    rw [hcomb] at hcramer
    have h := hv v' (Finset.mem_univ _)
    simp only [hupdate, hcramer, smul_eq_mul, abs_mul] at h
    by_contra! hlarge
    have hlt := mul_lt_mul_of_pos_right hlarge (abs_pos.mpr hvdet)
    rw [one_mul] at hlt
    exact (not_le_of_gt hlt) h
  let L := (standardLattice n).comap ((act P).toLinearMap.restrictScalars ℤ)
  have hL (x : Vec n ℚ) : x ∈ L ↔ act P x ∈ standardLattice n := Iff.rfl
  have htrans : Transports b (standardLattice n) L := by
    intro x
    rw [hL, act_act_inv]
  have hstdL : standardLattice n ≤ L := by
    intro x hx
    obtain ⟨z, hz⟩ := hx
    apply (hL x).mpr
    have alleq : act P x = ∑ i : Fin n, (z i) • (v i).val := by
      rw [← hz, act_eq_mulVec, hPval]
      ext j
      simp [Matrix.mulVec, dotProduct, mat, castVec, zsmul_eq_mul, mul_comm]
    rw [alleq]
    exact (standardLattice n).sum_mem fun i _ =>
      (standardLattice n).smul_mem _ (v i).property.1
  let q : LatticeNorm L :=
    { value := fun x => p.value (act P x)
      nonneg := fun x => p.nonneg _
      add_le := fun x y => by rw [map_add]; exact p.add_le _ _
      smul_eq := fun a x => by rw [map_smul, p.smul_eq]
      lower := fun x hx hne => p.lower _ ((hL x).mp hx) (fun h =>
        hne ((act P).injective (h.trans ((act P).map_zero).symm)))
      controls := by
        obtain ⟨c, hc, hcoord⟩ := p.controls
        let C : ℚ := 1 + ∑ i : Fin n, ∑ j : Fin n, |b i j|
        have hC : 0 < C := by
          dsimp [C]
          positivity
        refine ⟨c / C, div_pos hc hC, fun x i => ?_⟩
        rw [div_mul_eq_mul_div, div_le_iff₀ hC]
        let y := act P x
        have hxi : x i = ∑ j : Fin n, b i j * y j :=
          (congrFun (act_inv_act P x) i).symm
        rw [hxi]
        calc
          c * |∑ j : Fin n, b i j * y j| ≤ c * ∑ j, |b i j * y j| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc.le
          _ ≤ ∑ j : Fin n, |b i j| * p.value y := by
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro j _
            rw [abs_mul, mul_left_comm]
            exact mul_le_mul_of_nonneg_left (hcoord y j) (abs_nonneg _)
          _ ≤ p.value y * C := by
            simp only [← Finset.sum_mul, mul_comm (p.value y)]
            apply mul_le_mul_of_nonneg_right _ (p.nonneg y)
            have hs : (∑ j : Fin n, |b i j|) ≤ ∑ k : Fin n, ∑ j : Fin n, |b k j| :=
              Finset.single_le_sum (f := fun k : Fin n => ∑ j : Fin n, |b k j|)
                (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
            dsimp [C]
            linarith only [hs] }
  have hq (i : Fin n) : q.value (Pi.single i 1) ≤ 1 := by
    change p.value (act P (Pi.single i 1)) ≤ 1
    rw [hPcol, (v i).property.2]
  have hgrid (x : Vec n ℚ) (hx : x ∈ L) :
      (denominator n : ℚ) • x ∈ standardLattice n := grid_coordinates hstdL q hq hx
  obtain ⟨U, hU, hUL⟩ := lattice_presentation L hstdL hgrid
  refine ⟨U, b, ⟨hU, ?_⟩, hUL.symm ▸ htrans⟩
  intro a ha
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp ha
  change (∀ i j, ∃ z : ℤ, |z| ≤ (denominator n : ℤ) ∧
      (b * g * b⁻¹) i j = (z : ℚ) / denominator n) ∧
    ∀ x ∈ candidateLattice U, act (b * g * b⁻¹) x ∈ candidateLattice U
  rw [hUL]
  have hstep (x : Vec n ℚ) :
      act (b * g * b⁻¹) x = act b (act g (act P x)) := by
    simp only [act_mul, b, inv_inv]
  constructor
  · intro i j
    let x := act g (v j).val
    have hx : x ∈ S := ⟨hstd _ hg _ (v j).property.1, (hp _ hg _).trans (v j).property.2⟩
    have habs := hbounded hx i
    have heq : (b * g * b⁻¹) i j = act b x i := by
      rw [← act_single, hstep, hPcol]
    obtain ⟨z, hz⟩ := mem_standard.mp (hgrid _ ((htrans x).mpr hx.1)) i
    have hz' : (z : ℚ) = (denominator n : ℚ) * act b x i := hz
    have hpos : 0 < (denominator n : ℚ) := by exact_mod_cast denominator_pos n
    refine ⟨z, ?_, ?_⟩
    · have hrat : |(z : ℚ)| ≤ (denominator n : ℚ) := by
        rw [hz', abs_mul, abs_of_pos hpos]
        simpa using mul_le_mul_of_nonneg_left habs hpos.le
      exact_mod_cast hrat
    · rw [heq]
      apply (eq_div_iff hpos.ne').mpr
      simpa [mul_comm] using hz'.symm
  · intro x hx
    rw [hstep]
    exact (htrans _).mpr (hstd _ hg _ ((hL _).mp hx))


private theorem finite_candidate {n : ℕ} {U : Finset (Vec n ℤ)} {A : Subgroup (GLQ n)}
    (hA : Candidate U A) : Finite A := by
  classical
  let D := (denominator n : ℤ)
  let I := Finset.Icc (-D) D
  have h (a : A) (i j : Fin n) : ∃ z : I, a.val i j = (z.val : ℚ) / denominator n := by
    obtain ⟨z, hz, heq⟩ := (hA.2 a.val a.property).1 i j
    exact ⟨⟨z, Finset.mem_Icc.mpr (abs_le.mp hz)⟩, heq⟩
  choose f hf using h
  refine Finite.of_injective f ?_
  intro a b hab
  apply Subtype.ext
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [hf a i j, hf b i j, hab]

private theorem conjugate_mul {n : ℕ} (a b : GLQ n) (A : Subgroup (GLQ n)) :
    conjugate a (conjugate b A) = conjugate (a * b) A := by
  unfold conjugate
  rw [Subgroup.map_map]
  congr 1
  ext x
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, _root_.mul_inv_rev]
  group

@[simp] private theorem conjugate_one {n : ℕ} (A : Subgroup (GLQ n)) :
    conjugate 1 A = A := by
  unfold conjugate
  have h : (MulAut.conj (1 : GLQ n)).toMonoidHom = MonoidHom.id _ := by
    ext x
    simp
  rw [h, Subgroup.map_id]

private theorem transports_mul {n : ℕ} {a b : GLQ n} {L M N : Submodule ℤ (Vec n ℚ)}
    (ha : Transports a M N) (hb : Transports b L M) : Transports (a * b) L N := by
  intro x
  rw [act_mul, ha, hb]

private theorem transports_inv {n : ℕ} {a : GLQ n} {L M : Submodule ℤ (Vec n ℚ)}
    (ha : Transports a L M) : Transports a⁻¹ M L := by
  intro x
  simpa only [act_act_inv] using (ha (act a⁻¹ x)).symm

private theorem conjugate_card {n : ℕ} (a : GLQ n) (A : Subgroup (GLQ n)) :
    Nat.card (conjugate a A) = Nat.card A :=
  (Nat.card_congr (A.equivMapOfInjective (MulAut.conj a).toMonoidHom
    (MulAut.conj a).injective).toEquiv).symm

private theorem rationalize_card {n : ℕ} (G : Subgroup (GLZ n)) :
    Nat.card (G.map (rationalize n)) = Nat.card G :=
  (Nat.card_congr (G.equivMapOfInjective _ (rationalize_injective n)).toEquiv).symm

private theorem rationalize_subgroup_preserves {n : ℕ} (G : Subgroup (GLZ n)) :
    ∀ g ∈ G.map (rationalize n), ∀ x ∈ standardLattice n, act g x ∈ standardLattice n := by
  intro g hg x hx
  obtain ⟨a, _, rfl⟩ := Subgroup.mem_map.mp hg
  exact rationalize_preserves a hx

private theorem pull_back {n : ℕ} (A : Subgroup (GLQ n))
    (hA : ∀ a ∈ A, ∀ x ∈ standardLattice n, act a x ∈ standardLattice n) :
    (A.comap (rationalize n)).map (rationalize n) = A := by
  ext a
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact hg
  · intro ha
    obtain ⟨g, rfl⟩ := from_integral_action a (hA a ha) (hA a⁻¹ (A.inv_mem ha))
    exact ⟨g, ha, rfl⟩

private theorem transported_subgroup_preserves {n : ℕ} {a : GLQ n}
    {L M : Submodule ℤ (Vec n ℚ)} (ha : Transports a L M) (A : Subgroup (GLQ n))
    (hA : ∀ g ∈ A, ∀ x ∈ L, act g x ∈ L) :
    ∀ g ∈ conjugate a A, ∀ x ∈ M, act g x ∈ M := by
  intro g hg x hx
  obtain ⟨g₀, hg₀, rfl⟩ := Subgroup.mem_map.mp hg
  change act (a * g₀ * a⁻¹) x ∈ M
  rw [act_mul (a * g₀) a⁻¹, act_mul a g₀, ha]
  have he : act a⁻¹ x ∈ L := (transports_inv ha x).mpr hx
  exact hA _ hg₀ _ he

private theorem classification : type_of% @OMA.S_mo_414134.main := by
  classical
  intro n G
  let f := rationalize n
  constructor
  · rintro ⟨hG, hmax⟩
    let : Finite G := hG
    let : Finite (G.map f) := Finite.of_equiv G
      (G.equivMapOfInjective f (rationalize_injective n)).toEquiv
    obtain ⟨U, b, hU, hb⟩ := exists_candidate (G.map f) (rationalize_subgroup_preserves G)
    refine ⟨U, conjugate b (G.map f), b, hU, hb, rfl, ?_⟩
    rintro U' A' hU' ⟨c, hc, hinc⟩
    let d := c * b
    let K := conjugate d⁻¹ A'
    have hd : Transports d (standardLattice n) (candidateLattice U') := transports_mul hc hb
    have hKpres : ∀ g ∈ K, ∀ x ∈ standardLattice n, act g x ∈ standardLattice n :=
      transported_subgroup_preserves (transports_inv hd) A' (fun a ha => (hU'.2 a ha).2)
    let H := K.comap f
    have hHK : H.map f = K := pull_back K hKpres
    let : Finite A' := finite_candidate hU'
    let : Finite K := Finite.of_equiv A'
      (A'.equivMapOfInjective (MulAut.conj d⁻¹).toMonoidHom (MulAut.conj d⁻¹).injective).toEquiv
    let : Finite H := Finite.of_injective (fun x : H => (⟨f x.val, x.property⟩ : K))
      (fun x y h => Subtype.ext (rationalize_injective n (congrArg Subtype.val h)))
    have hinc' : G.map f ≤ K := by
      have hi := Subgroup.map_mono (f := (MulAut.conj d⁻¹).toMonoidHom) hinc
      change conjugate d⁻¹ (conjugate c (conjugate b (G.map f))) ≤ K at hi
      rwa [conjugate_mul c b, ← show d = c * b from rfl, conjugate_mul, inv_mul_cancel,
        conjugate_one] at hi
    have hGH : G ≤ H := by
      intro g hg
      exact hinc' ⟨g, hg, rfl⟩
    have hHG : H = G := hmax H inferInstance hGH
    have hEq : K = G.map f := hHK.symm.trans (congrArg (fun B : Subgroup (GLZ n) => B.map f) hHG)
    apply Nat.le_of_eq
    calc
      Nat.card A' = Nat.card K := (conjugate_card d⁻¹ A').symm
      _ = Nat.card (G.map f) := congrArg (fun B : Subgroup (GLQ n) => Nat.card B) hEq
      _ = Nat.card (conjugate b (G.map f)) := (conjugate_card b (G.map f)).symm
  · rintro ⟨U, A, b, hA, hb, heq, hmax⟩
    let : Finite A := finite_candidate hA
    let : Finite (conjugate b (G.map f)) := by rw [heq]; infer_instance
    have hfin : Finite G := Finite.of_injective
      (fun g : G => (⟨(MulAut.conj b) (f g.val), ⟨f g.val, ⟨g.val, g.property, rfl⟩, rfl⟩⟩ :
        conjugate b (G.map f)))
      (fun x y h => Subtype.ext
        (rationalize_injective n ((MulAut.conj b).injective (congrArg Subtype.val h))))
    refine ⟨hfin, ?_⟩
    intro H hH hGH
    let : Finite H := hH
    let : Finite (H.map f) := Finite.of_equiv H
      (H.equivMapOfInjective f (rationalize_injective n)).toEquiv
    obtain ⟨U', b', hU', hb'⟩ := exists_candidate (H.map f) (rationalize_subgroup_preserves H)
    let c := b' * b⁻¹
    have hc : Transports c (candidateLattice U) (candidateLattice U') :=
      transports_mul hb' (transports_inv hb)
    have hle : conjugate c A ≤ conjugate b' (H.map f) := by
      rw [← heq, conjugate_mul, show c * b = b' by dsimp [c]; group]
      exact Subgroup.map_mono (Subgroup.map_mono hGH)
    have hcard := hmax U' _ hU' ⟨c, hc, hle⟩
    rw [← heq, conjugate_card, conjugate_card, rationalize_card, rationalize_card] at hcard
    exact (Subgroup.eq_of_le_of_card_ge hGH hcard).symm

end OMA.S_mo_414134

theorem OMA.solution : type_of% @OMA.S_mo_414134.main :=
  OMA.S_mo_414134.classification
