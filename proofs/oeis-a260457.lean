import OMAStatements.S_oeis_a260457
import Mathlib

/-!
The relative norm sends u²y²+v² to (uv)²x²+(u²+v²)² for y²=1+xy.
The admissible residue pairs are stable under this substitution. For odd seed r
their initial rational values are 5 modulo 8, so induction excludes a square
at every stage and proves that each extension is quadratic.

C. J. Smyth, "On the measure of totally real algebraic integers", Lemma 4,
proved degree 2^n for every odd integer seed. The divisibility below is thus
a corollary of Smyth and the tower discriminant formula. Here we independently
verify the quadratic steps by relative norms. For the binary Q-transform
irreducibility criterion see Varshamov and Garakov
(see H. Meyn and W. Götz, "Self-reciprocal polynomials over finite fields").
The project proofs #36446 and #36544 treat Kimberling's even seeds 2 and 4.
The field discriminant consequence uses the standard tower formula.
-/

namespace OddTower

open OMA.S_oeis_a260457

private def Good (u v : ZMod 8) : Prop :=
  (u^2 = 1 ∧ v^2 = 4) ∨ (u^2 = 4 ∧ v^2 = 1)

private theorem stable : ∀ u v : ZMod 8, Good u v → Good (u*v) (u^2+v^2) := by
  unfold Good
  decide +revert

private theorem initial : ∀ u v r : ZMod 8, Good u v →
    ∀ t : ZMod 8, u^2*(2*r+1)^2+v^2 ≠ t*t := by
  unfold Good
  decide +revert

private def Strong {F : Type*} [Field F] (t : F) : Prop :=
  ∀ u v : ℕ, Good (u : ZMod 8) v → ¬ IsSquare ((u:F)^2*t^2+(v:F)^2)

private theorem noRoot {F : Type*} [Field F] {t : F} (ht : Strong t) :
    ∀ z : F, z ^ 2 ≠ 1 + t*z := by
  intro z hz
  apply ht 1 2 (by unfold Good; decide)
  refine ⟨2*z-t, ?_⟩
  push_cast
  linear_combination -4 * hz

private theorem norm_form {F : Type*} [Field F] (x : F) (u v : ℕ) :
    QuadraticAlgebra.norm ((u : QuadraticAlgebra F 1 x)^2 *
      QuadraticAlgebra.omega^2 + (v : QuadraticAlgebra F 1 x)^2) =
      ((u:F)*(v:F))^2*x^2+((u:F)^2+(v:F)^2)^2 := by
  simp [QuadraticAlgebra.norm_def, pow_two]
  ring

private theorem evolve {F L : Type*} [Field F] [Field L] [Algebra F L]
    {x : F} {y : L} (hx : Strong x)
    (hy : y*y = 1 + algebraMap F L x * y)
    (hgen : IntermediateField.adjoin F {y} = ⊤) :
    Module.finrank F L = 2 ∧ Strong y := by
  let : Fact (∀ z : F, z^2 ≠ 1+x*z) := ⟨noRoot hx⟩
  let A := QuadraticAlgebra F 1 x
  let w : A := QuadraticAlgebra.omega
  let f : A →ₐ[F] L := QuadraticAlgebra.lift ⟨y, by simpa [Algebra.smul_def] using hy⟩
  have hw : f w = y := by simp [f, w, QuadraticAlgebra.lift]
  have hsur : Function.Surjective f := by
    apply AlgHom.fieldRange_eq_top.mp
    apply top_le_iff.mp
    rw [← hgen, IntermediateField.adjoin_le_iff]
    exact Set.singleton_subset_iff.mpr ⟨w, hw⟩
  let e := AlgEquiv.ofBijective f ⟨f.injective, hsur⟩
  refine ⟨e.toLinearEquiv.finrank_eq.symm.trans (QuadraticAlgebra.finrank_eq_two 1 x), ?_⟩
  intro u v huv hs
  obtain ⟨z, hz⟩ := hs
  obtain ⟨b, rfl⟩ := hsur z
  have he : (u:A)^2*w^2 + (v:A)^2 = b*b := by
    apply f.injective
    change f ((u:A)^2*w^2 + (v:A)^2) = f (b*b)
    simpa only [map_add, map_mul, map_pow, map_natCast, hw] using hz
  have hn := congrArg QuadraticAlgebra.norm he
  rw [map_mul] at hn
  have hform : QuadraticAlgebra.norm ((u:A)^2*w^2 + (v:A)^2) =
      ((u:F)*(v:F))^2*x^2+((u:F)^2+(v:F)^2)^2 := norm_form x u v
  rw [hform] at hn
  apply hx (u*v) (u^2+v^2) (by push_cast; exact stable _ _ huv)
  exact ⟨_, by push_cast; exact hn⟩

private noncomputable def gen (r n : ℕ) : K r n :=
  ⟨x r n, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩

private theorem root_eq (r n : ℕ) : x r (n+1)*x r (n+1) = 1 + x r n*x r (n+1) := by
  rw [x]
  nlinarith [Real.sq_sqrt (show 0 ≤ (x r n)^2+4 by positivity)]

private theorem nested (r n : ℕ) : K r n ≤ K r (n+1) := by
  apply IntermediateField.adjoin_le_iff.mpr
  apply Set.singleton_subset_iff.mpr
  let y := x r (n+1)
  have he : y*y = 1+x r n*y := root_eq r n
  have hn : y ≠ 0 := by intro hh; simp [hh] at he
  have hx : x r n = (y*y-1)/y := by apply (eq_div_iff hn).mpr; linarith
  have hy := (gen r (n+1)).property
  rw [hx]
  exact (K r (n+1)).div_mem ((K r (n+1)).sub_mem ((K r (n+1)).mul_mem hy hy)
    (K r (n+1)).one_mem) hy

private theorem base (r : ℕ) (hr : Odd r) : Strong (gen r 0) := by
  obtain ⟨s, rfl⟩ := hr
  intro u v huv hs
  obtain ⟨b, hb⟩ := hs
  have hbot : K (2*s+1) 0 = ⊥ := by
    apply bot_unique
    apply IntermediateField.adjoin_le_iff.mpr
    exact Set.singleton_subset_iff.mpr ((⊥ : IntermediateField ℚ ℝ).natCast_mem _)
  have hm : (b:ℝ) ∈ (⊥ : IntermediateField ℚ ℝ) := hbot.le b.property
  rw [IntermediateField.mem_bot] at hm
  obtain ⟨q, hq⟩ := hm
  have hreal := congrArg Subtype.val hb
  change (u:ℝ)^2*((2*s+1:ℕ):ℝ)^2+(v:ℝ)^2 = (b:ℝ)*(b:ℝ) at hreal
  rw [← hq] at hreal
  have hsquare : IsSquare (((u^2*(2*s+1)^2+v^2:ℕ):ℚ)) := by
    refine ⟨q, ?_⟩
    apply (algebraMap ℚ ℝ).injective
    push_cast at hreal ⊢
    exact hreal
  obtain ⟨t, ht⟩ := Rat.isSquare_natCast_iff.mp hsquare
  apply initial _ _ (s:ZMod 8) huv (t:ZMod 8)
  exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 8) ht

private theorem step (r n : ℕ) (h : Strong (gen r n)) :
    (NumberField.discr (K r n))^2 ∣ NumberField.discr (K r (n+1)) ∧
    Strong (gen r (n+1)) := by
  let F := K r n
  let L := K r (n+1)
  let : Algebra F L := (IntermediateField.inclusion (nested r n)).toRingHom.toAlgebra
  let : Algebra ℚ L := L.algebra'
  let : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hgen : IntermediateField.adjoin F {gen r (n+1)} = ⊤ := by
    apply IntermediateField.adjoin_eq_top_of_adjoin_eq_top ℚ
    apply IntermediateField.lift_injective L
    exact (IntermediateField.lift_adjoin_simple ℚ L _).trans (IntermediateField.lift_top ℚ L).symm
  have hq : gen r (n+1)*gen r (n+1) = 1+algebraMap F L (gen r n)*gen r (n+1) :=
    Subtype.ext (root_eq r n)
  obtain ⟨hd, hnext⟩ := evolve h hq hgen
  refine ⟨?_, hnext⟩
  change (NumberField.discr F)^2 ∣ NumberField.discr L
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_pow, NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F
    (NumberField.RingOfIntegers F) L (NumberField.RingOfIntegers L), hd]
  exact dvd_mul_left _ _

theorem result (r : ℕ) (hr : Odd r) (n : ℕ) :
    NumberField.discr (K r n)^2 ∣ NumberField.discr (K r (n+1)) := by
  have hall : ∀ j, Strong (gen r j) := fun j => by
    induction j with
    | zero => exact base r hr
    | succ j ih => exact (step r j ih).2
  exact (step r n (hall n)).1

end OddTower

theorem OMA.solution : type_of% @OMA.S_oeis_a260457.main := OddTower.result
