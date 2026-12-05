import OMAStatements.S_mo_171797
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Data.Nat.Pairing
import Mathlib.Algebra.CharP.IntermediateField

open scoped Polynomial
open Polynomial IntermediateField

/-!
We build an increasing sequence of finite extensions of the rational function
field over F₂. For each independent pair of units, a fresh odd prime creates a
root of the product without creating a root of its first factor. The degree of
each later extension preserves the absence of that root. In a direct product
of two nontrivial subgroups, the projection of the product's root would give
the missing root, so the unit group of the union is indecomposable.
-/

namespace MO171797

abbrev BaseField := ZMod 2
abbrev RationalFunctionField := RatFunc BaseField
abbrev AmbientField := AlgebraicClosure RationalFunctionField

def NoTorsion (G : Type*) [Group G] : Prop :=
  ∀ (x : G) (n : ℕ), 0 < n → x ^ n = 1 → x = 1

def PairIndependent {G : Type*} [Group G] (x y : G) : Prop :=
  ∀ a b : ℤ, x ^ a * y ^ b = 1 → a = 0 ∧ b = 0

lemma noTorsion_zpow {G : Type*} [Group G] (h : NoTorsion G) {x : G} {a : ℤ}
    (ha : a ≠ 0) (hpow : x ^ a = 1) : x = 1 := by
  cases a with
  | ofNat n =>
    have hn : n ≠ 0 := fun hn => ha (by simp [hn])
    exact h x n (Nat.pos_of_ne_zero hn) (by simpa using hpow)
  | negSucc n =>
    rw [zpow_negSucc, inv_eq_one] at hpow
    exact h x (n + 1) (Nat.succ_pos _) hpow

lemma testIndecomposable {G : Type*} [CommGroup G] (h : NoTorsion G)
    (test : ∀ x y : G, PairIndependent x y →
      ∃ n : ℕ, (∃ z : G, z ^ n = x * y) ∧ ¬ (∃ z : G, z ^ n = x)) :
    ∀ H K : Subgroup G, IsCompl H K → H = ⊥ ∨ K = ⊥ := by
  classical
  intro H K hcompl
  by_contra! hne
  obtain ⟨⟨x, hx⟩, hx'⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne.1
  obtain ⟨⟨y, hy⟩, hy'⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne.2
  have hx1 : x ≠ 1 := fun h => hx' (Subtype.ext h)
  have hy1 : y ≠ 1 := fun h => hy' (Subtype.ext h)
  have htrivial {u : G} (hu : u ∈ H) (hv : u ∈ K) : u = 1 := by
    exact Subgroup.mem_bot.mp (hcompl.inf_eq_bot ▸ Subgroup.mem_inf.mpr ⟨hu, hv⟩)
  have hind : PairIndependent x y := by
    intro a b hab
    have hxy : x ^ a = (y ^ b)⁻¹ := eq_inv_of_mul_eq_one_left hab
    have hxa : x ^ a = 1 :=
      htrivial (H.zpow_mem hx _) (hxy ▸ K.inv_mem (K.zpow_mem hy b))
    have hyb : y ^ b = 1 := by simpa [hxa] using hab
    exact ⟨not_not.mp (fun ha => hx1 (noTorsion_zpow h ha hxa)),
      not_not.mp (fun hb => hy1 (noTorsion_zpow h hb hyb))⟩
  obtain ⟨n, ⟨z, hz⟩, hnot⟩ := test x y hind
  have hmem : z ∈ H ⊔ K := hcompl.sup_eq_top ▸ Subgroup.mem_top z
  obtain ⟨u, hu, v, hv, huv⟩ := Subgroup.mem_sup.mp hmem
  have eq : u ^ n * (x⁻¹) = y * (v ^ n)⁻¹ := by
    have he : u ^ n * v ^ n = x * y := by rw [← mul_pow, huv, hz]
    apply mul_right_cancel (b := x * v ^ n)
    calc
      u ^ n * x⁻¹ * (x * v ^ n) = (u ^ n * v ^ n) * (x⁻¹ * x) := by ac_rfl
      _ = x * y := by simp [he]
      _ = (x * y) * ((v ^ n)⁻¹ * v ^ n) := by simp
      _ = y * (v ^ n)⁻¹ * (x * v ^ n) := by ac_rfl
  have eq1 : u ^ n * x⁻¹ = 1 := htrivial
    (H.mul_mem (H.pow_mem hu _) (H.inv_mem hx))
    (eq ▸ K.mul_mem hy (K.inv_mem (K.pow_mem hv _)))
  exact hnot ⟨u, (mul_inv_eq_one.mp eq1)⟩

lemma rationalCountable : Countable RationalFunctionField := by
  have hcount : Countable BaseField[X] := by
    have hi : Function.Injective (fun f : BaseField[X] => f.toFinsupp.coeff) := by
      intro f g h
      exact Polynomial.toFinsupp_injective (AddMonoidAlgebra.coeffAddEquiv.injective h)
    exact hi.countable
  have hinj : Function.Injective (fun x : RationalFunctionField => (x.num, x.denom)) := by
    intro x y h
    have hnum : x.num = y.num := congrArg Prod.fst h
    have hdenom : x.denom = y.denom := congrArg Prod.snd h
    calc
      x = algebraMap _ _ x.num / algebraMap _ _ x.denom := (RatFunc.num_div_denom x).symm
      _ = algebraMap _ _ y.num / algebraMap _ _ y.denom := by
        rw [hnum, hdenom]
      _ = y := RatFunc.num_div_denom y
  exact hinj.countable

lemma ambientCountable : Countable AmbientField := by
  have := rationalCountable
  rw [← Set.countable_univ_iff]
  convert Algebraic.countable RationalFunctionField AmbientField using 1
  ext x
  exact ⟨fun _ => Algebra.IsAlgebraic.isAlgebraic x, fun _ => Set.mem_univ x⟩

lemma rationalNoTorsion : NoTorsion RationalFunctionFieldˣ := by
  intro u n hn hpow
  apply Units.ext
  have hp : (u : RationalFunctionField) ^ n = 1 := by
    simpa using congrArg Units.val hpow
  by_contra hne
  have hc : ¬ ∃ c : BaseField, (u : RationalFunctionField) = RatFunc.C c := by
    rintro ⟨c, hc⟩
    have hh : c = 0 ∨ c = 1 := by
      have bound := c.val_lt
      by_cases hv : c.val = 0
      · left
        simpa [hv] using (ZMod.natCast_zmod_val c).symm
      · right
        have hv' : c.val = 1 := by omega
        simpa [hv'] using (ZMod.natCast_zmod_val c).symm
    rcases hh with rfl | rfl
    · simp at hc
    · exact hne (by simpa using hc)
  apply RatFunc.transcendental_of_ne_C _ hc
  refine ⟨X ^ n - 1, ?_, by simp [hp]⟩
  simpa using X_pow_sub_C_ne_zero hn (1 : BaseField)

noncomputable def rationalDegree : RationalFunctionFieldˣ →* Multiplicative ℤ where
  toFun x := RatFunc.intDegree (x : RationalFunctionField)
  map_one' := RatFunc.intDegree_one
  map_mul' x y := RatFunc.intDegree_mul (Units.ne_zero x) (Units.ne_zero y)

lemma transcendenceDegreeRational : Algebra.trdeg BaseField RationalFunctionField = 1 := by
  have halg : Algebra.IsAlgebraic BaseField[X] RationalFunctionField := by
    constructor
    intro z
    refine ⟨C z.denom * X - C z.num, ?_, ?_⟩
    · intro hz
      have hs := congrArg (fun q : BaseField[X][X] => q.coeff 1) hz
      exact z.denom_ne_zero (by simpa using hs)
    · simp only [map_sub, map_mul, aeval_C, aeval_X]
      rw [sub_eq_zero]
      calc
        algebraMap BaseField[X] RationalFunctionField z.denom * z =
            algebraMap BaseField[X] RationalFunctionField z.denom *
              (algebraMap _ _ z.num / algebraMap _ _ z.denom) :=
          congrArg (fun x => algebraMap BaseField[X] RationalFunctionField z.denom * x)
            (RatFunc.num_div_denom z).symm
        _ = algebraMap BaseField[X] RationalFunctionField z.num := by
          have hn : algebraMap BaseField[X] RationalFunctionField z.denom ≠ 0 := by
            simpa only [map_zero] using
              (RatFunc.algebraMap_injective BaseField).ne z.denom_ne_zero
          rw [mul_comm, div_mul_cancel₀ _ hn]
  have h : IsTranscendenceBasis BaseField (fun _ : Unit => (RatFunc.X : RationalFunctionField)) := by
    have hPoly : IsTranscendenceBasis BaseField (fun _ : Unit => (X : BaseField[X])) :=
      IsTranscendenceBasis.polynomial Unit BaseField
    simpa [Function.comp_def, RatFunc.algebraMap_X] using
      (hPoly.algebraMap_comp (A := RationalFunctionField))
  simpa using h.cardinalMk_eq_trdeg.symm

lemma transcendentalUnit {E : Type} [Field E] [Algebra BaseField E] (hT : NoTorsion Eˣ)
    (x : Eˣ) (hx : x ≠ 1) : Transcendental BaseField (x : E) := by
  intro h
  let F := BaseField⟮(x : E)⟯
  have hfin : FiniteDimensional BaseField F := IntermediateField.adjoin.finiteDimensional h.isIntegral
  have hfinite : Finite F := Module.finite_of_finite BaseField
  let y : Fˣ := Units.mk0 (AdjoinSimple.gen BaseField (x : E)) (by
    intro hz
    exact Units.ne_zero x (congrArg Subtype.val hz))
  let f : Fˣ →* Eˣ := Units.map (algebraMap F E)
  have hy : f y = x := by ext; rfl
  let := Fintype.ofFinite Fˣ
  have he : y ^ Fintype.card Fˣ = 1 := pow_card_eq_one
  have his : x ^ Fintype.card Fˣ = 1 := by
    simpa only [map_pow, map_one, hy] using congrArg f he
  exact hx (hT x _ Fintype.card_pos his)

lemma intDegreeXPow (n : ℕ) : RatFunc.intDegree ((RatFunc.X : RationalFunctionField) ^ n) =
    (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ RatFunc.X_ne_zero) RatFunc.X_ne_zero,
      ih, RatFunc.intDegree_X, Nat.cast_succ]

lemma separateUnit {E : Type} [Field E] [Algebra BaseField E] [Algebra RationalFunctionField E]
    [IsScalarTower BaseField RationalFunctionField E] [FiniteDimensional RationalFunctionField E]
    (hT : NoTorsion Eˣ) (x : Eˣ) (hx : x ≠ 1) :
    ∃ f : Eˣ →* Multiplicative ℤ, f x ≠ 1 := by
  classical
  have hxtr := transcendentalUnit hT x hx
  have hdE : Algebra.trdeg BaseField E = 1 := by
    have := Algebra.IsAlgebraic.of_finite RationalFunctionField E
    rw [← trdeg_add_eq BaseField RationalFunctionField (A := E), transcendenceDegreeRational,
      trdeg_eq_zero, add_zero]
  let F := BaseField⟮(x : E)⟯
  let equivalence := RatFunc.algEquivOfTranscendental (x : E) hxtr
  have hdF : Algebra.trdeg BaseField F = 1 :=
    equivalence.trdeg_eq.symm.trans transcendenceDegreeRational
  have hFalg : Algebra.IsAlgebraic F E := by
    apply trdeg_eq_zero_iff.mp
    have heq := trdeg_add_eq BaseField F (A := E)
    rw [hdF, hdE] at heq
    by_contra hn
    have hpos : 1 ≤ Algebra.trdeg F E := Cardinal.one_le_iff_ne_zero.mpr hn
    have hbad : (1 : Cardinal) + 1 ≤ 1 := (add_le_add_right hpos 1).trans heq.le
    norm_num at hbad
  have : Algebra.EssFiniteType BaseField RationalFunctionField := by
    exact IntermediateField.fg_top_iff.mp ⟨{RatFunc.X}, by simpa using RatFunc.adjoin_X⟩
  have : Algebra.EssFiniteType BaseField E :=
    Algebra.EssFiniteType.comp BaseField RationalFunctionField E
  have : Algebra.EssFiniteType F E := Algebra.EssFiniteType.of_comp BaseField F E
  have hFD : FiniteDimensional F E := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let normUnits : Eˣ →* Fˣ := Units.map (Algebra.norm F : E →* F)
  let transport : Fˣ →* RationalFunctionFieldˣ := Units.map equivalence.symm.toMonoidHom
  refine ⟨rationalDegree.comp (transport.comp normUnits), ?_⟩
  change RatFunc.intDegree (equivalence.symm (Algebra.norm F (x : E))) ≠ 0
  have hxmap : algebraMap F E (AdjoinSimple.gen BaseField (x : E)) = x := rfl
  have hn : Algebra.norm F (x : E) =
      (AdjoinSimple.gen BaseField (x : E)) ^ Module.finrank F E :=
    (congrArg (fun t : E => Algebra.norm F t) hxmap.symm).trans (Algebra.norm_algebraMap _)
  have htransport : equivalence.symm (AdjoinSimple.gen BaseField (x : E)) =
      (RatFunc.X : RationalFunctionField) := RatFunc.algEquivOfTranscendental_symm_gen _ _
  rw [hn, map_pow, htransport, intDegreeXPow]
  exact_mod_cast (Module.finrank_pos (R := F) (M := E)).ne'

def IndependentModulo {G : Type*} [CommGroup G] (x y : G) (p : ℕ) : Prop :=
  ∀ (a b : ℤ) (z : G), x ^ a * y ^ b = z ^ p → (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b

lemma tagMul (a b : Multiplicative ℤ) : (a * b).toAdd = a.toAdd + b.toAdd := rfl

lemma tagZPow (a : Multiplicative ℤ) (n : ℤ) : (a ^ n).toAdd = n * a.toAdd :=
  zsmul_eq_mul a.toAdd n

lemma tagPow (a : Multiplicative ℤ) (n : ℕ) : (a ^ n).toAdd = (n : ℤ) * a.toAdd :=
  nsmul_eq_mul n a.toAdd

lemma freshIndependentPrime {G : Type*} [CommGroup G]
    (sep : ∀ x : G, x ≠ 1 → ∃ v : G →* Multiplicative ℤ, v x ≠ 1)
    {x y : G} (hind : PairIndependent x y) (bound : ℕ) :
    ∃ p, p.Prime ∧ max bound 2 < p ∧ IndependentModulo x y p := by
  classical
  have hx : x ≠ 1 := by
    intro h
    exact one_ne_zero (hind 1 0 (by simp [h])).1
  obtain ⟨v, hv⟩ := sep x hx
  let a := (v x).toAdd
  let b := (v y).toAdd
  let z := x ^ b * y ^ (-a)
  have ha : a ≠ 0 := hv
  have hz : z ≠ 1 := by
    intro h
    exact ha (neg_eq_zero.mp (hind b (-a) h).2)
  obtain ⟨w, hw⟩ := sep z hz
  let c := (w x).toAdd
  let d := (w y).toAdd
  let det := a * d - b * c
  have hdet : det ≠ 0 := by
    change (w z).toAdd ≠ 0 at hw
    simp only [z, map_mul, map_zpow, tagMul, tagZPow] at hw
    unfold det c d
    intro h
    apply hw
    linear_combination -h
  obtain ⟨p, hpBound, hp⟩ := Nat.exists_infinite_primes (max (max bound 2) det.natAbs + 1)
  refine ⟨p, hp, by omega, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hd : (det : ZMod p) ≠ 0 := by
    intro hd
    have hdvd : (p : ℤ) ∣ det := (ZMod.intCast_zmod_eq_zero_iff_dvd det p).mp hd
    have hdvdNat : p ∣ det.natAbs := by
      simpa only [← Int.natCast_dvd, Int.dvd_natAbs] using hdvd
    exact (not_le_of_gt (show det.natAbs < p by omega))
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hdet) hdvdNat)
  intro i j u hu
  have h₁ := congrArg (fun t => (v t).toAdd) hu
  have h₂ := congrArg (fun t => (w t).toAdd) hu
  simp only [map_mul, map_zpow, map_pow, tagMul, tagZPow, tagPow] at h₁ h₂
  have hvz : (i : ZMod p) * (a : ZMod p) + (j : ZMod p) * (b : ZMod p) = 0 := by
    have hZ := congrArg (fun z : ℤ => (z : ZMod p)) h₁
    simpa [a, b] using hZ
  have hwz : (i : ZMod p) * (c : ZMod p) + (j : ZMod p) * (d : ZMod p) = 0 := by
    have hZ := congrArg (fun z : ℤ => (z : ZMod p)) h₂
    simpa [c, d] using hZ
  constructor
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    apply (mul_eq_zero.mp (show (i : ZMod p) * (det : ZMod p) = 0 by
      push_cast [det]
      linear_combination (d : ZMod p) * hvz - (b : ZMod p) * hwz)).resolve_right hd
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    apply (mul_eq_zero.mp (show (j : ZMod p) * (det : ZMod p) = 0 by
      push_cast [det]
      linear_combination (a : ZMod p) * hwz - (c : ZMod p) * hvz)).resolve_right hd

end MO171797

namespace MO171797

section PrimeDegree

variable {E L : Type*} [Field E] [Field L] [Algebra E L]

lemma powRootIntegral {p : ℕ} (hp : p ≠ 0) {a : E} {z : L}
    (hz : z ^ p = algebraMap E L a) : IsIntegral E z := by
  exact ⟨X ^ p - C a, monic_X_pow_sub_C a hp, by simp [hz]⟩

lemma minpolyPowRoot {p : ℕ} (hp : p.Prime) {a : E} {z : L}
    (hfree : ∀ x : E, x ^ p ≠ a) (hz : z ^ p = algebraMap E L a) :
    minpoly E z = X ^ p - C a :=
  (minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hp hfree)
    (by simp [hz]) (monic_X_pow_sub_C a hp.ne_zero)).symm

lemma adjoinPowRootDegree {p : ℕ} (hp : p.Prime) {a : E} {z : L}
    (hfree : ∀ x : E, x ^ p ≠ a) (hz : z ^ p = algebraMap E L a) :
    Module.finrank E E⟮z⟯ = p := by
  rw [adjoin.finrank (powRootIntegral hp.ne_zero hz), minpolyPowRoot hp hfree hz,
    natDegree_X_pow_sub_C]

lemma notPowUnderPrimeToDegree {p : ℕ} (hp : p.Prime) {a : E}
    (hfree : ∀ x : E, x ^ p ≠ a) (hdeg : ¬ p ∣ Module.finrank E L) :
    ∀ z : L, z ^ p ≠ algebraMap E L a := by
  intro z hz
  apply hdeg
  have hd := IntermediateField.finrank_dvd_of_le_right (le_top : E⟮z⟯ ≤ ⊤)
  rwa [adjoinPowRootDegree hp hfree hz, finrank_top'] at hd

lemma baseOrGenerates {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank E L = p) (z : L) :
    (∃ a : E, algebraMap E L a = z) ∨ E⟮z⟯ = ⊤ := by
  have : IsSimpleOrder (IntermediateField E L) :=
    IntermediateField.isSimpleOrder_of_finrank_prime E L (hdeg ▸ hp)
  rcases IsSimpleOrder.eq_bot_or_eq_top E⟮z⟯ with h | h
  · exact Or.inl (IntermediateField.mem_bot.mp (h ▸ mem_adjoin_simple_self E z))
  · exact Or.inr h

lemma primitiveRootDegreeLt {p : ℕ} (hp : p.Prime) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) : Module.finrank E E⟮ζ⟯ < p := by
  let g : E[X] := ∑ i ∈ Finset.range p, X ^ i
  have hmul : g * (X - 1) = X ^ p - 1 := geom_sum_mul X p
  have hgnz : g ≠ 0 := by
    intro hg
    rw [hg, zero_mul, ← C_1] at hmul
    exact X_pow_sub_C_ne_zero hp.pos 1 hmul.symm
  have hdeg : g.natDegree < p := by
    have heq : g * (X - C 1) = X ^ p - C 1 := by simpa using hmul
    have h := congrArg natDegree heq
    rw [natDegree_mul hgnz (X_sub_C_ne_zero 1), natDegree_X_sub_C,
      natDegree_X_pow_sub_C] at h
    omega
  have heval : aeval ζ g = 0 := by
    have h := congrArg (aeval ζ) hmul
    simp only [map_mul, map_sub, map_one, aeval_X, map_pow, hζ.pow_eq_one, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (hζ.ne_one hp.one_lt))
  rw [adjoin.finrank (powRootIntegral hp.ne_zero (a := (1 : E)) (by
    simp [hζ.pow_eq_one]))]
  exact (natDegree_le_of_dvd (minpoly.dvd E ζ heval) hgnz).trans_lt hdeg

lemma torsionFreeOfNonnormalPrime {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank E L = p)
    [FiniteDimensional E L] (hT : NoTorsion Eˣ) (hnot : ¬ Normal E L) :
    NoTorsion Lˣ := by
  intro u n hn hu
  let ζ : L := u
  rcases baseOrGenerates hp hdeg ζ with ⟨a, ha⟩ | hgen
  · have ha0 : a ≠ 0 := by
      intro h
      apply Units.ne_zero u
      exact ha.symm.trans (by simp [h])
    let v := Units.mk0 a ha0
    let f : Eˣ →* Lˣ := Units.map (algebraMap E L).toMonoidHom
    have hv : f v = u := Units.ext ha
    have hmap : Function.Injective f := by
      intro x y he
      exact Units.ext ((algebraMap E L).injective (congrArg Units.val he))
    have hpow : v ^ n = 1 := hmap (by rw [map_pow, hv, map_one]; exact hu)
    simpa only [hv, map_one] using congrArg f (hT v n hn hpow)
  · exfalso
    apply hnot
    have hζ : IsPrimitiveRoot ζ (orderOf u) := by
      refine ⟨?_, fun m hm => orderOf_dvd_of_pow_eq_one (Units.ext hm)⟩
      exact congrArg (fun v : Lˣ => (v : L)) (pow_orderOf_eq_one u)
    have hζn : 0 < orderOf u :=
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hu⟩).orderOf_pos
    let f : E[X] := X ^ orderOf u - C 1
    have hf : aeval ζ f = 0 := by simp [f, hζ.pow_eq_one]
    have hf0 : f ≠ 0 := X_pow_sub_C_ne_zero hζn 1
    have hs : Splits (f.map (algebraMap E L)) := by
      simpa [f] using X_pow_sub_C_splits_of_isPrimitiveRoot hζ hζ.pow_eq_one
    have hmin : Splits ((minpoly E ζ).map (algebraMap E L)) :=
      hs.of_dvd (Polynomial.map_ne_zero hf0) (Polynomial.map_dvd _ (minpoly.dvd E ζ hf))
    apply normal_iff.mpr
    intro x
    refine ⟨IsIntegral.of_finite E x, ?_⟩
    apply splits_of_mem_adjoin (F := E) (K := L) (S := {ζ}) (L := L)
    · intro z hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      exact ⟨IsIntegral.of_finite E ζ, hmin⟩
    · rw [hgen]
      exact IntermediateField.mem_top

set_option maxHeartbeats 1200000 in
lemma radicalNotNormal {p : ℕ} (hp : p.Prime) {a : E} (ha : a ≠ 0)
    (hfree : ∀ x : E, x ^ p ≠ a) (hT : NoTorsion Eˣ)
    {ζ z : L} (hζ : IsPrimitiveRoot ζ p) (hz : z ^ p = algebraMap E L a) :
    ¬ Normal E E⟮z⟯ := by
  intro hnorm
  let F := E⟮z⟯
  let r : F := AdjoinSimple.gen E z
  have hmin : minpoly E r = X ^ p - C a := by
    rw [← minpoly.algHom_eq F.val F.val.injective r]
    exact minpolyPowRoot hp hfree hz
  have hsplit := hnorm.splits r
  have hroot : (((minpoly E r).map (algebraMap E F)).map F.val.toRingHom).IsRoot
      (ζ * z) := by
    have hcomp : F.val.toRingHom.comp (algebraMap E F) = algebraMap E L :=
      RingHom.ext F.val.commutes
    rw [Polynomial.map_map, hcomp, IsRoot.def,
      Polynomial.eval_map_algebraMap, hmin]
    simp [mul_pow, hζ.pow_eq_one, hz]
  obtain ⟨r', hr'⟩ := hsplit.mem_range_of_isRoot
    (Polynomial.map_ne_zero (minpoly.ne_zero (hnorm.isIntegral r))) hroot
  have hz0 : z ≠ 0 := by
    intro hz0
    exact ha ((algebraMap E L).injective (by simpa [hz0, hp.ne_zero] using hz.symm))
  let ξ : F := r' / r
  have hξ : F.val ξ = ζ := by
    have hmap : F.val r' = ζ * z := hr'
    rw [map_div₀, hmap]
    change ζ * z / z = ζ
    exact mul_div_cancel_right₀ ζ hz0
  have hξprim : IsPrimitiveRoot ξ p := by
    refine ⟨F.val.injective ?_, ?_⟩
    · rw [map_pow, map_one]
      change (F.val ξ) ^ p = 1
      rw [hξ, hζ.pow_eq_one]
    · intro k hk
      apply hζ.dvd_of_pow_eq_one k
      rw [← hξ, ← map_pow, hk, map_one]
  have hξdeg : Module.finrank E E⟮ξ⟯ < p := primitiveRootDegreeLt hp hξprim
  have hFdeg : Module.finrank E F = p := adjoinPowRootDegree hp hfree hz
  rcases baseOrGenerates hp (adjoinPowRootDegree hp hfree hz) ξ with ⟨b, hb⟩ | hb
  · have hbL : algebraMap E L b = ζ := by
      exact (F.val.commutes b).symm.trans ((congrArg F.val hb).trans hξ)
    have hb0 : b ≠ 0 := by
      intro h
      exact hζ.ne_zero hp.ne_zero (hbL.symm.trans (by simp [h]))
    have hbpow : (Units.mk0 b hb0 : Eˣ) ^ p = 1 := by
      apply Units.ext
      change b ^ p = (1 : E)
      apply (algebraMap E L).injective
      rw [map_pow, hbL, map_one]
      exact hζ.pow_eq_one
    have hb1 : b = (1 : E) := congrArg Units.val (hT _ p hp.pos hbpow)
    apply hζ.ne_one hp.one_lt
    rw [← hbL, hb1, map_one]
  · rw [hb, finrank_top', hFdeg] at hξdeg
    exact (lt_irrefl p) hξdeg

lemma fixedElementInBaseOfPrimeDegree {p : ℕ} (hp : p.Prime)
    (hdeg : Module.finrank E L = p) (σ : L →ₐ[E] L)
    (hnontriv : ∃ z, σ z ≠ z) {x : L} (hx : σ x = x) :
    ∃ a : E, algebraMap E L a = x := by
  rcases baseOrGenerates hp hdeg x with h | h
  · exact h
  · obtain ⟨z, hz⟩ := hnontriv
    exfalso
    apply hz
    have hzmem : z ∈ E⟮x⟯ := by rw [h]; exact IntermediateField.mem_top
    obtain ⟨P, Q, hzform⟩ := (mem_adjoin_simple_iff E z).mp hzmem
    rw [hzform, map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply, hx]

lemma radicalKeepsNoRoot {p : ℕ} (hp : p.Prime) {a b : E} (ha : a ≠ 0) (hb : b ≠ 0)
    (hfree : ∀ x : E, x ^ p ≠ a) (hquot : ∀ (k : ℕ) (x : E), x ^ p ≠ b / a ^ k)
    {ζ z : L} (hζ : IsPrimitiveRoot ζ p) (hz : z ^ p = algebraMap E L a) :
    ∀ w : E⟮z⟯, w ^ p ≠ algebraMap E E⟮z⟯ b := by
  intro w hw
  have : NeZero p := ⟨hp.ne_zero⟩
  let U := E⟮ζ⟯
  have hUfin : FiniteDimensional E U := adjoin.finiteDimensional
    (powRootIntegral hp.ne_zero (a := (1 : E)) (by simp [hζ.pow_eq_one]))
  have hun : ¬ p ∣ Module.finrank E U := fun h =>
    (not_le_of_gt (primitiveRootDegreeLt (E := E) hp hζ)) (Nat.le_of_dvd Module.finrank_pos h)
  let aU : U := algebraMap E U a
  let bU : U := algebraMap E U b
  have hUfree : ∀ x : U, x ^ p ≠ aU := notPowUnderPrimeToDegree hp hfree hun
  have hzU : z ^ p = algebraMap U L aU := by simpa [aU] using hz
  let W := U⟮z⟯
  have hWdeg : Module.finrank U W = p := adjoinPowRootDegree hp hUfree hzU
  let q : W := AdjoinSimple.gen U z
  have hq : q ^ p = algebraMap U W aU := by
    apply W.val.injective
    simpa [q] using hzU
  have hq0 : q ≠ 0 := by
    intro h
    have haU : aU ≠ 0 := by simpa [aU] using ha
    exact haU ((algebraMap U W).injective (by simpa [h, hp.ne_zero] using hq.symm))
  let η : W := algebraMap U W (AdjoinSimple.gen E ζ)
  have hηcoe : W.val η = ζ := rfl
  have hη : IsPrimitiveRoot η p := by
    refine ⟨W.val.injective ?_, ?_⟩
    · rw [map_pow, map_one]
      change (W.val η) ^ p = 1
      rw [hηcoe, hζ.pow_eq_one]
    · intro k hk
      apply hζ.dvd_of_pow_eq_one k
      rw [← hηcoe, ← map_pow, hk, map_one]
  have hsub : E⟮z⟯ ≤ W.restrictScalars E := by
    apply adjoin_le_iff.mpr
    rw [Set.singleton_subset_iff]
    exact mem_adjoin_simple_self U z
  let β : W := (IntermediateField.inclusion hsub) w
  have hβ : β ^ p = algebraMap U W bU := by
    apply W.val.injective
    change (w : L) ^ p = algebraMap E L b
    have hh := congrArg (fun w : E⟮z⟯ => (w : L)) hw
    exact hh
  have hβ0 : β ≠ 0 := by
    intro h
    have hbU : bU ≠ 0 := by simpa [bU] using hb
    exact hbU ((algebraMap U W).injective (by simpa [h, hp.ne_zero] using hβ.symm))
  let pb := adjoin.powerBasis (powRootIntegral hp.ne_zero hzU)
  have hgen : pb.gen = q := adjoin.powerBasis_gen _
  have hs : aeval (η * q) (minpoly U pb.gen) = 0 := by
    rw [hgen, minpolyPowRoot hp hUfree hq]
    simp [mul_pow, hη.pow_eq_one, hq]
  let σ : W →ₐ[U] W := pb.lift (η * q) hs
  have hσ : σ q = η * q := by
    have hσ' := pb.lift_gen (η * q) hs
    change σ pb.gen = _
      at hσ'
    simpa only [hgen] using hσ'
  have hσp : (σ β) ^ p = β ^ p := by
    rw [← map_pow, hβ, AlgHom.commutes]
  have hroot : (σ β / β) ^ p = 1 := by
    rw [div_pow, hσp, div_self (pow_ne_zero _ hβ0)]
  obtain ⟨k, _hk, hkβ⟩ := hη.eq_pow_of_pow_eq_one hroot
  have hσβ : σ β = η ^ k * β := by
    rw [hkβ, div_mul_cancel₀ _ hβ0]
  let c : W := β / q ^ k
  have hc : σ c = c := by
    change σ (β / q ^ k) = β / q ^ k
    rw [map_div₀, map_pow, hσβ, hσ, mul_pow]
    exact mul_div_mul_left _ _ (pow_ne_zero _ (hη.ne_zero hp.ne_zero))
  have hn : σ q ≠ q := by
    rw [hσ]
    intro h
    apply hη.ne_one hp.one_lt
    exact mul_right_cancel₀ hq0 (h.trans (one_mul q).symm)
  obtain ⟨u, hu⟩ := fixedElementInBaseOfPrimeDegree hp hWdeg σ ⟨q, hn⟩ hc
  have hu' : u ^ p = algebraMap E U (b / a ^ k) := by
    apply (algebraMap U W).injective
    rw [map_pow, hu]
    change (β / q ^ k) ^ p = _
    rw [div_pow, hβ, pow_right_comm, hq, ← map_pow, ← map_div₀]
    simp [bU, aU]
  exact notPowUnderPrimeToDegree hp (hquot k) hun u hu'

end PrimeDegree

end MO171797

namespace MO171797

abbrev AssemblyField := IntermediateField RationalFunctionField AmbientField

structure AssemblyStage where
  F : AssemblyField
  finite : FiniteDimensional RationalFunctionField F
  noTorsion : NoTorsion Fˣ

def StageRoot (F : AssemblyField) (u : AmbientFieldˣ) (p : ℕ) : Prop :=
  ∃ z : AmbientFieldˣ, (z : AmbientField) ∈ F ∧ z ^ p = u

structure StepData (S : AssemblyStage) (x y : AmbientFieldˣ) where
  next : AssemblyStage
  le_next : S.F ≤ next.F
  persists : ∀ (p : ℕ) (u : AmbientFieldˣ), p.Prime →
    p ≤ Module.finrank RationalFunctionField S.F → (u : AmbientField) ∈ S.F →
    ¬ StageRoot S.F u p → ¬ StageRoot next.F u p
  separates : (x : AmbientField) ∈ S.F → (y : AmbientField) ∈ S.F →
    PairIndependent x y → ∃ p : ℕ, p.Prime ∧
      p ≤ Module.finrank RationalFunctionField next.F ∧
      StageRoot next.F (x * y) p ∧ ¬ StageRoot next.F x p

abbrev ChooseStep := ∀ (S : AssemblyStage) (x y : AmbientFieldˣ), StepData S x y

private noncomputable def initialStage : AssemblyStage where
  F := ⊥
  finite := (IntermediateField.botEquiv RationalFunctionField
    AmbientField).symm.toLinearEquiv.finiteDimensional
  noTorsion := by
    intro u n hn hu
    let e := Units.map (IntermediateField.botEquiv RationalFunctionField
      AmbientField).toMonoidHom
    have he : Function.Injective e :=
      Units.map_injective (IntermediateField.botEquiv RationalFunctionField AmbientField).injective
    apply he
    rw [map_one]
    apply rationalNoTorsion (e u) n hn
    simpa only [map_pow, map_one] using congrArg e hu

private abbrev AmbientPair := AmbientFieldˣ × AmbientFieldˣ

private noncomputable def assembly (chooseStep : ChooseStep)
    (schedule : ℕ → AmbientPair) : ℕ → AssemblyStage
  | 0 => initialStage
  | n + 1 => (chooseStep (assembly chooseStep schedule n) (schedule n).1 (schedule n).2).next

private lemma assembly_mono (chooseStep : ChooseStep) (schedule : ℕ → AmbientPair) :
    Monotone (fun n => (assembly chooseStep schedule n).F) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (chooseStep (assembly chooseStep schedule n) (schedule n).1 (schedule n).2).le_next

private lemma assembly_finrank_mono (chooseStep : ChooseStep) (schedule : ℕ → AmbientPair) :
    Monotone (fun n => Module.finrank RationalFunctionField (assembly chooseStep schedule n).F) := by
  intro n m hnm
  let := (assembly chooseStep schedule m).finite
  exact IntermediateField.finrank_le_of_le_right (assembly_mono chooseStep schedule hnm)

private lemma no_root_later (chooseStep : ChooseStep) (schedule : ℕ → AmbientPair)
    {n m p : ℕ} (hnm : n ≤ m) (u : AmbientFieldˣ) (hp : p.Prime)
    (hbound : p ≤ Module.finrank RationalFunctionField (assembly chooseStep schedule n).F)
    (hmem : (u : AmbientField) ∈ (assembly chooseStep schedule n).F)
    (hroot : ¬ StageRoot (assembly chooseStep schedule n).F u p) :
    ¬ StageRoot (assembly chooseStep schedule m).F u p := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction j with
  | zero => simpa using hroot
  | succ j ih =>
      let D := chooseStep (assembly chooseStep schedule (n + j))
        (schedule (n + j)).1 (schedule (n + j)).2
      exact D.persists p u hp
        (hbound.trans (assembly_finrank_mono chooseStep schedule (by omega : n ≤ n + j)))
        (assembly_mono chooseStep schedule (by omega : n ≤ n + j) hmem) ih

noncomputable def assemblyUnitMap (F : AssemblyField) : Fˣ →* AmbientFieldˣ :=
  Units.map (algebraMap F AmbientField).toMonoidHom

lemma assemblyUnitMap_injective (F : AssemblyField) :
    Function.Injective (assemblyUnitMap F) :=
  Units.map_injective (algebraMap F AmbientField).injective

lemma assemblyUnitMap_mem (F : AssemblyField) (u : Fˣ) :
    (assemblyUnitMap F u : AmbientField) ∈ F :=
  (u : F).property

noncomputable def assemblyLiftUnit (F : AssemblyField) (u : AmbientFieldˣ)
    (h : (u : AmbientField) ∈ F) : Fˣ :=
  Units.mk0 ⟨u, h⟩ (fun hz => Units.ne_zero u (congrArg Subtype.val hz))

@[simp] lemma assemblyUnitMap_lift (F : AssemblyField) (u : AmbientFieldˣ)
    (h : (u : AmbientField) ∈ F) :
    assemblyUnitMap F (assemblyLiftUnit F u h) = u := by
  apply Units.ext
  rfl

private lemma stageRoot_mono {F E : AssemblyField} (h : F ≤ E)
    {u : AmbientFieldˣ} {p : ℕ} :
    StageRoot F u p → StageRoot E u p := by
  rintro ⟨z, hz, heq⟩
  exact ⟨z, h hz, heq⟩

/-- An exhaustive schedule of finite extensions produces a field with the required unit group. -/
theorem assembleField (chooseStep : ChooseStep) :
    ∃ F : Type, ∃ field : Field F, letI := field
      Infinite F ∧ CharP F 2 ∧ NoTorsion Fˣ ∧
        ∀ H K : Subgroup Fˣ, IsCompl H K → H = ⊥ ∨ K = ⊥ := by
  classical
  let _ : Countable AmbientField := ambientCountable
  let _ : Countable AmbientFieldˣ := Units.val_injective.countable
  obtain ⟨enumerate, hEnum⟩ := exists_surjective_nat AmbientPair
  let schedule (n : ℕ) : AmbientPair := enumerate (Nat.unpair n).1
  let fieldAt (n : ℕ) : AssemblyField := (assembly chooseStep schedule n).F
  let U : AssemblyField := ⨆ n, fieldAt n
  have incl (n : ℕ) : fieldAt n ≤ U := le_iSup fieldAt n
  have fieldMono : Monotone fieldAt := assembly_mono chooseStep schedule
  have inStage {u : AmbientField} (hu : u ∈ U) : ∃ n, u ∈ fieldAt n := by
    change u ∈ (U : Set AmbientField) at hu
    rw [show (U : Set AmbientField) = ⋃ n, (fieldAt n : Set AmbientField) from
      IntermediateField.coe_iSup_of_directed fieldMono.directed_le, Set.mem_iUnion] at hu
    exact hu
  have infinitelyMany : Infinite U := by
    let f (n : ℕ) : U := algebraMap RationalFunctionField U ((RatFunc.X : RationalFunctionField) ^ n)
    have hf : Function.Injective f := by
      intro i j hij
      have h := (algebraMap RationalFunctionField U).injective hij
      have hd := congrArg (RatFunc.intDegree : RationalFunctionField → ℤ) h
      rw [intDegreeXPow, intDegreeXPow] at hd
      exact_mod_cast hd
    exact Infinite.of_injective f hf
  have charTwo : CharP U 2 :=
    charP_of_injective_algebraMap (algebraMap RationalFunctionField U).injective 2
  have torsionFree : NoTorsion Uˣ := by
    intro u p hp hpow
    let v := assemblyUnitMap U u
    obtain ⟨n, hv⟩ := inStage (assemblyUnitMap_mem U u)
    let w := assemblyLiftUnit (fieldAt n) v hv
    have hmap : assemblyUnitMap (fieldAt n) w = v := assemblyUnitMap_lift _ _ _
    have hwp : w ^ p = 1 := by
      apply assemblyUnitMap_injective (fieldAt n)
      simpa only [map_pow, map_one, hmap, v] using congrArg (assemblyUnitMap U) hpow
    have hw : w = 1 := (assembly chooseStep schedule n).noTorsion w p hp hwp
    apply assemblyUnitMap_injective U
    rw [map_one]
    change v = 1
    rw [← hmap, hw, map_one]
  refine ⟨U, inferInstance, infinitelyMany, charTwo, torsionFree, ?_⟩
  apply testIndecomposable torsionFree
  intro x y hind
  let a := assemblyUnitMap U x
  let b := assemblyUnitMap U y
  have hind' : PairIndependent a b := by
    intro i j h
    apply hind i j
    apply assemblyUnitMap_injective U
    simpa only [map_zpow, map_mul, map_one, a, b] using h
  obtain ⟨ix, hx⟩ := inStage (assemblyUnitMap_mem U x)
  obtain ⟨iy, hy⟩ := inStage (assemblyUnitMap_mem U y)
  obtain ⟨r, hpair⟩ := hEnum (a, b)
  let i := Nat.pair r (max ix iy)
  have hi : max ix iy ≤ i := Nat.right_le_pair _ _
  have hs : schedule i = (a, b) := by
    simpa [schedule, i, Nat.unpair_pair] using hpair
  have ha : (a : AmbientField) ∈ fieldAt i :=
    fieldMono ((le_max_left ix iy).trans hi) hx
  have hb : (b : AmbientField) ∈ fieldAt i :=
    fieldMono ((le_max_right ix iy).trans hi) hy
  let D := chooseStep (assembly chooseStep schedule i) (schedule i).1 (schedule i).2
  have ha' : (↑(schedule i).1 : AmbientField) ∈ fieldAt i := by simpa [hs] using ha
  have hb' : (↑(schedule i).2 : AmbientField) ∈ fieldAt i := by simpa [hs] using hb
  have hind'' : PairIndependent (schedule i).1 (schedule i).2 := by simpa [hs] using hind'
  obtain ⟨p, hp, hpbound, hprod, hnot⟩ := D.separates ha' hb' hind''
  have hroot : StageRoot (fieldAt (i + 1)) (a * b) p := by
    change StageRoot D.next.F (a * b) p
    simpa only [hs, Prod.fst, Prod.snd] using hprod
  have hnot' : ¬ StageRoot (fieldAt (i + 1)) a p := by
    change ¬ StageRoot D.next.F a p
    simpa only [hs, Prod.fst] using hnot
  obtain ⟨z, hz, hpow⟩ := stageRoot_mono (incl (i + 1)) hroot
  refine ⟨p, ⟨assemblyLiftUnit U z hz, ?_⟩, ?_⟩
  · apply assemblyUnitMap_injective U
    simpa only [map_pow, map_mul, assemblyUnitMap_lift, a, b] using hpow
  · rintro ⟨w, hw⟩
    obtain ⟨j, hj⟩ := inStage (assemblyUnitMap_mem U w)
    have hwr : assemblyUnitMap U w ^ p = a := by
      simpa only [map_pow, a] using congrArg (assemblyUnitMap U) hw
    have hf : (a : AmbientField) ∈ fieldAt (i + 1) := fieldMono (Nat.le_succ _) ha
    have hh := no_root_later chooseStep schedule (le_max_left (i + 1) j)
      a hp hpbound hf hnot'
    exact hh ⟨assemblyUnitMap U w, fieldMono (le_max_right (i + 1) j) hj, hwr⟩

end MO171797

namespace MO171797

lemma nonpowerOfUnit {E : Type*} [Field E] {p : ℕ} (hp : p ≠ 0) {u : Eˣ}
    (h : ∀ z : Eˣ, z ^ p ≠ u) : ∀ a : E, a ^ p ≠ (u : E) := by
  intro a ha
  have ha0 : a ≠ 0 := fun hz => Units.ne_zero u (ha.symm.trans (by simp [hz, hp]))
  exact h (Units.mk0 a ha0) (Units.ext ha)

lemma quotientUnit {G : Type*} [CommGroup G] (x y : G) (k : ℕ) :
    x / (x * y) ^ k = x ^ (1 - (k : ℤ)) * y ^ (-(k : ℤ)) := by
  simp only [zpow_sub, zpow_one, zpow_natCast, zpow_neg, div_eq_mul_inv, mul_pow, mul_inv_rev]
  rw [mul_comm (y ^ k)⁻¹ (x ^ k)⁻¹, mul_assoc]

lemma unitIndependentNonpowers {E : Type*} [Field E] {p : ℕ} (hp : p.Prime)
    {x y : Eˣ} (h : IndependentModulo x y p) :
    (∀ a : E, a ^ p ≠ ((x * y : Eˣ) : E)) ∧
      (∀ k : ℕ, ∀ a : E, a ^ p ≠ ((x : E) / ((x * y : Eˣ) : E) ^ k)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : ¬ (p : ℤ) ∣ 1 := by
    intro h1
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd 1 p).mpr h1
    exact one_ne_zero (by simpa only [Int.cast_one] using this)
  constructor
  · apply nonpowerOfUnit hp.ne_zero
    intro a ha
    exact hp1 (h 1 1 a (by simpa only [zpow_one] using ha.symm)).1
  · intro k
    have hno : ∀ a : Eˣ, a ^ p ≠ x / (x * y) ^ k := by
      intro a ha
      rw [quotientUnit] at ha
      have d := h (1 - k) (-(k : ℤ)) a ha.symm
      apply hp1
      have hd := dvd_sub d.1 d.2
      have ht : (1 - (k : ℤ)) - (-(k : ℤ)) = 1 := by ring
      rwa [ht] at hd
    simpa only [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val] using
      nonpowerOfUnit hp.ne_zero hno

lemma toAmbientUnitRoot (S : AssemblyStage) {p : ℕ} (hp : p ≠ 0) {u : AmbientFieldˣ}
    (hu : (u : AmbientField) ∈ S.F) (a : S.F)
    (ha : a ^ p = (⟨(u : AmbientField), hu⟩ : S.F)) : StageRoot S.F u p := by
  have h0 : (a : AmbientField) ≠ 0 := by
    intro h
    apply Units.ne_zero u
    have hh := congrArg Subtype.val ha
    change (a : AmbientField) ^ p = (u : AmbientField) at hh
    rw [h, zero_pow hp] at hh
    exact hh.symm
  refine ⟨Units.mk0 (a : AmbientField) h0, a.2, Units.ext ?_⟩
  exact congrArg Subtype.val ha

noncomputable def constructStep (S : AssemblyStage) (x y : AmbientFieldˣ) :
    StepData S x y := by
  classical
  by_cases eligible : (x : AmbientField) ∈ S.F ∧ (y : AmbientField) ∈ S.F ∧
      PairIndependent x y
  · let E := S.F
    let L := AmbientField
    let K := RationalFunctionField
    have hEfin : FiniteDimensional K E := S.finite
    let xE : Eˣ := Units.mk0 ⟨(x : L), eligible.1⟩ (by
      intro h
      exact Units.ne_zero x (congrArg Subtype.val h))
    let yE : Eˣ := Units.mk0 ⟨(y : L), eligible.2.1⟩ (by
      intro h
      exact Units.ne_zero y (congrArg Subtype.val h))
    let f : Eˣ →* Lˣ := Units.map (algebraMap E L).toMonoidHom
    have hxmap : f xE = x := Units.ext rfl
    have hymap : f yE = y := Units.ext rfl
    have hind : PairIndependent xE yE := by
      intro a b h
      exact eligible.2.2 a b (by simpa only [map_mul, map_zpow, map_one, hxmap, hymap] using congrArg f h)
    have hasPrime := freshIndependentPrime (separateUnit S.noTorsion) hind (Module.finrank K E)
    let p := Classical.choose hasPrime
    have hp := (Classical.choose_spec hasPrime).1
    have hpBound : Module.finrank K E < p :=
      (le_max_left _ _).trans_lt (Classical.choose_spec hasPrime).2.1
    have hpTwo : 2 < p := (le_max_right _ _).trans_lt (Classical.choose_spec hasPrime).2.1
    have hpow := unitIndependentNonpowers hp (Classical.choose_spec hasPrime).2.2
    let a : E := (xE * yE : Eˣ)
    let b : E := xE
    have ha : a ≠ 0 := Units.ne_zero _
    have hb : b ≠ 0 := Units.ne_zero _
    have hfree : ∀ w : E, w ^ p ≠ a := hpow.1
    have hquot : ∀ k : ℕ, ∀ w : E, w ^ p ≠ b / a ^ k := hpow.2
    have hrootExists := IsAlgClosed.exists_pow_nat_eq (algebraMap E L a) hp.pos
    let root := Classical.choose hrootExists
    have hroot : root ^ p = algebraMap E L a := Classical.choose_spec hrootExists
    have hr0 : root ≠ 0 := by
      intro hz
      apply ha
      apply (algebraMap E L).injective
      rw [← hroot, hz, zero_pow hp.ne_zero, map_zero]
    have charL : CharP L 2 := charP_of_injective_algebraMap (algebraMap BaseField L).injective 2
    have : NeZero (p : L) := ⟨by
      intro h
      rcases (Nat.dvd_prime hp).mp ((CharP.cast_eq_zero_iff L 2 p).mp h) with h1 | he
      · exact (by decide : (2 : ℕ) ≠ 1) h1
      · exact (Nat.ne_of_gt hpTwo) he.symm⟩
    have hzExists := HasEnoughRootsOfUnity.exists_primitiveRoot L p
    let ζ := Classical.choose hzExists
    have hζ : IsPrimitiveRoot ζ p := Classical.choose_spec hzExists
    let U := E⟮root⟯
    have hUfin : FiniteDimensional E U := adjoin.finiteDimensional
      (powRootIntegral hp.ne_zero hroot)
    have hUfinK : FiniteDimensional K U := FiniteDimensional.trans K E U
    have hUdeg : Module.finrank E U = p := adjoinPowRootDegree hp hfree hroot
    have hUT : NoTorsion Uˣ := torsionFreeOfNonnormalPrime hp hUdeg S.noTorsion
      (radicalNotNormal hp ha hfree S.noTorsion hζ hroot)
    let T : AssemblyStage :=
      ⟨U.restrictScalars K, hUfinK, hUT⟩
    have hST : S.F ≤ T.F := fun z hz => U.algebraMap_mem (⟨z, hz⟩ : E)
    refine ⟨T, hST, ?_, ?_⟩
    · intro q u hq hqLe hu hnot ⟨w, hw, heq⟩
      let uE : E := ⟨(u : L), hu⟩
      have huPow : ∀ v : E, v ^ q ≠ uE := fun v hv =>
        hnot (toAmbientUnitRoot S hq.ne_zero hu v hv)
      have hqd : ¬ q ∣ Module.finrank E U := by
        rw [hUdeg]
        intro h
        rcases (Nat.dvd_prime hp).mp h with h1 | he
        · exact hq.ne_one h1
        · change q ≤ Module.finrank K E at hqLe
          exact (Nat.ne_of_lt (hqLe.trans_lt hpBound)) he
      have hi := notPowUnderPrimeToDegree hq huPow hqd (⟨(w : L), hw⟩ : U)
      apply hi
      apply Subtype.ext
      exact congrArg Units.val heq
    · intro _ _ _
      have hple : p ≤ Module.finrank K T.F := by
        change p ≤ Module.finrank K U
        have hDvd : Module.finrank E U ∣ Module.finrank K U :=
          Module.finrank_dvd_finrank_left K E U
        rw [hUdeg] at hDvd
        exact Nat.le_of_dvd Module.finrank_pos hDvd
      refine ⟨p, hp, hple, ⟨Units.mk0 root hr0, mem_adjoin_simple_self E root, Units.ext hroot⟩, ?_⟩
      rintro ⟨w, hw, heq⟩
      apply radicalKeepsNoRoot hp ha hb hfree hquot hζ hroot (⟨(w : L), hw⟩ : U)
      apply Subtype.ext
      exact congrArg Units.val heq
  · exact ⟨S, le_rfl, fun _ _ _ _ _ h => h, fun hx hy hind => (eligible ⟨hx, hy, hind⟩).elim⟩

end MO171797

theorem OMA.solution : type_of% @OMA.S_mo_171797.main := by
  exact MO171797.assembleField MO171797.constructStep
