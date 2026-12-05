import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace EnergyExtraction
/- Published progression mathematics by OpenAI. Registry port and source extraction
by Thomas Fredrickson with Codex. Registry reduction R3 by @mucoucah. -/

section
namespace OAI

section

section BSGIndicatorOrder



namespace Set
open scoped _root_.Set
variable {α M : Type*} [Zero M] [One M]

section Preorder
variable [Preorder M] [ZeroLEOneClass M] {s : Set α}

@[simp] lemma indicator_one_nonneg : 0 ≤ s.indicator (fun _ ↦ (1 : M)) :=
  _root_.Set.indicator_nonneg (by simp)

@[simp] lemma indicator_one_apply_nonneg {a : α} :
    0 ≤ s.indicator (fun _ ↦ (1 : M)) a := indicator_one_nonneg a

end Preorder

section PartialOrder
variable [PartialOrder M] [ZeroLEOneClass M] [NeZero (1 : M)] {s : Set α}

@[simp]
lemma indicator_one_pos [Nontrivial M] : 0 < s.indicator (fun _ ↦ (1 : M)) ↔ s.Nonempty := by
  classical
  simp [_root_.Set.indicator_apply, lt_iff_le_not_ge, Pi.le_def, apply_ite, ite_apply, Set.Nonempty,
    zero_lt_one.not_ge]

end PartialOrder
end Set

end BSGIndicatorOrder

section BSGIndicatorStar

open scoped ComplexConjugate

namespace Set
open scoped _root_.Set
variable {α R : Type*} [CommSemiring R] [StarRing R]

@[simp] lemma conj_indicator_one_apply (s : Set α) (a : α) : conj ((_root_.Set.indicator s (fun _ => (1 : R))) a) = (_root_.Set.indicator s (fun _ => (1 : _))) a := by
  classical simp [_root_.Set.indicator_apply]

end Set

end BSGIndicatorStar

end

end OAI
end

section
namespace OAI

section

section BSGCast

namespace NNRat
open scoped _root_.NNRat
variable {K : Type*} [DivisionRing K] [CharZero K]

@[simp] lemma cast_sub {p q : ℚ≥0} (h : p ≤ q) : (↑(q - p) : K) = q - p := by
  rw [eq_sub_iff_add_eq]; norm_cast; exact tsub_add_cancel_of_le h

end NNRat

end BSGCast

section BSGDensity

namespace Finset
open scoped _root_.Finset
variable {K α β : Type*} [DivisionRing K] [CharZero K] [Fintype α] [Fintype β]
  {s t : Finset α} {a : α}

@[simp] lemma dens_product (s : Finset α) (t : Finset β) : (s ×ˢ t).dens = s.dens * t.dens := by
  simp [_root_.Finset.dens, mul_div_mul_comm]

variable [DecidableEq α]

lemma dens_sdiff_of_subset (h : s ⊆ t) : (t \ s).dens = t.dens - s.dens := by
  suffices (t \ s).dens = (t \ s ∪ s).dens - s.dens by rwa [_root_.Finset.sdiff_union_of_subset h] at this
  rw [_root_.Finset.dens_union_of_disjoint _root_.Finset.sdiff_disjoint, add_tsub_cancel_right]

lemma cast_dens_inter : ((s ∩ t).dens : K) = s.dens + t.dens - (s ∪ t).dens := by
  rw [eq_sub_iff_add_eq]; norm_cast; exact _root_.Finset.dens_inter_add_dens_union ..

lemma cast_dens_sdiff (h : s ⊆ t) : ((t \ s).dens : K) = t.dens - s.dens := by
  rw [dens_sdiff_of_subset h, NNRat.cast_sub (_root_.Finset.dens_mono h)]

end Finset

end BSGDensity

end

end OAI
end

section
namespace OAI

section

namespace Finset
open scoped _root_.Finset

variable {G : Type*} [Fintype G] [DecidableEq G] [AddGroup G]

def addEnergy' (s t : Finset G) : ℚ≥0 :=
  #{x ∈ ((s ×ˢ s) ×ˢ t ×ˢ t) | x.1.1 + x.2.1 = x.1.2 + x.2.2} / Fintype.card G ^ 3

theorem addEnergy'_eq_div_energy (s t : Finset G) :
    addEnergy' s t = (_root_.Finset.addEnergy s t : ℚ≥0) / Fintype.card G ^ 3 := rfl

theorem cast_addEnergy' (s t : Finset G) :
    (addEnergy' s t : ℝ) = (_root_.Finset.addEnergy s t : ℝ) / (Fintype.card G : ℝ) ^ 3 := by
  rw [addEnergy'_eq_div_energy]
  simp

end Finset

end

section

namespace Erdos3.BSG

open _root_.Finset _root_.EnergyExtraction.OAI.Finset Fintype Function
open scoped BigOperators ComplexConjugate NNReal Pointwise translate


variable {G K : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  [Semifield K] [CharZero K] [StarRing K]

def dconv (f g : G → K) : G → K :=
  fun a => 𝔼 x : G × G with x.1 - x.2 = a, f x.1 * conj g x.2



theorem dconv_eq_expect_add (f g : G → K) (a : G) :
    ((dconv f g)) a = 𝔼 t, f (a + t) * conj (g t) := by
  unfold dconv
  refine expect_nbij (fun x => x.2) (fun x _ => mem_univ _) ?_ ?_ fun b _ =>
    ⟨(a + b, b), mem_filter.mpr ⟨mem_univ _, add_sub_cancel_right _ _⟩, rfl⟩
  · intro x hx
    have heq : x.1 = a + x.2 := (sub_eq_iff_eq_add).mp (mem_filter.mp hx).2
    simp only [heq, Pi.conj_apply]
  · unfold Set.InjOn
    intro x hx y hy hxy
    apply Prod.ext
    · have hx' := (sub_eq_iff_eq_add).mp (mem_filter.mp hx).2
      have hy' := (sub_eq_iff_eq_add).mp (mem_filter.mp hy).2
      simp only [hx', hy', hxy]
    · exact hxy

theorem dconv_eq_expect_sub (f g : G → K) (a : G) :
    ((dconv f g)) a = 𝔼 t, f t * conj (g (t - a)) := by
  rw [dconv_eq_expect_add]
  symm
  refine Fintype.expect_equiv (Equiv.subRight a) _ _ fun t => ?_
  simp only [Equiv.subRight_apply]
  rw [add_comm a, sub_add_cancel]

theorem expect_dconv_mul (f g h : G → K) :
    𝔼 a, ((dconv f g)) a * h a = 𝔼 a, 𝔼 b, f a * conj (g b) * h (a - b) := by
  simp_rw [dconv_eq_expect_sub, expect_mul]
  rw [expect_comm]
  exact expect_congr rfl fun x _ => Fintype.expect_equiv (Equiv.subLeft x) _ _ fun y => by simp

theorem expect_dconv (f g : G → K) :
    𝔼 a, ((dconv f g)) a = (𝔼 a, f a) * 𝔼 a, conj (g a) := by
  simpa only [Fintype.expect_mul_expect, Pi.one_apply, mul_one] using expect_dconv_mul f g 1

theorem dconv_indicator_one (f : G → K) (s : Finset G) :
    (dconv f (_root_.Set.indicator s (fun _ => (1 : _)))) = ((Fintype.card G : ℚ≥0)⁻¹ • ∑ a ∈ s, τ (-a) f) := by
  ext
  simp [dconv_eq_expect_add, Set.indicator_apply, expect]

theorem indicator_one_dconv_indicator_one_eq_dens (s t : Finset G) (a : G) :
    ((dconv (_root_.Set.indicator s (fun _ => (1 : K))) (_root_.Set.indicator t (fun _ => (1 : _))))) a = (s ∩ (a +ᵥ t)).dens := by
  rw [← dens_vadd_finset (-a), inter_comm, vadd_finset_inter]
  simp [dconv_indicator_one, Set.indicator_apply, NNRat.smul_def, dens, div_eq_inv_mul,
    ← filter_mem_eq_inter, ← neg_vadd_mem_iff, sub_eq_add_neg]

theorem indicator_one_dconv_indicator_one_eq_addConvolution_div (s t : Finset G) (a : G) :
    ((dconv (_root_.Set.indicator s (fun _ => (1 : K))) (_root_.Set.indicator t (fun _ => (1 : _))))) a = s.addConvolution (-t) a / card G := by
  rw [indicator_one_dconv_indicator_one_eq_dens, dens, card_inter_vadd]
  simp

theorem expect_indicator_one_dconv_indicator_one (s t : Finset G) :
    𝔼 a, ((dconv (_root_.Set.indicator (s : Set G) (fun _ => (1 : K))) (_root_.Set.indicator t (fun _ => (1 : _))))) a = s.dens * t.dens := by
  simp [expect_dconv, Set.conj_indicator_one_apply]
  simp [← Pi.one_def]

theorem expect_indicator_one_dconv_indicator_sq (s t : Finset G) :
    𝔼 x, ((dconv (_root_.Set.indicator (s : Set G) (fun _ => (1 : K))) (_root_.Set.indicator t (fun _ => (1 : _))))) x ^ 2 = (_root_.EnergyExtraction.OAI.Finset.addEnergy' s t) := by
  suffices
      ∑ x, #{yz ∈ s ×ˢ t | yz.1 - yz.2 = x} ^ 2 =
        #{x ∈ (s ×ˢ s) ×ˢ t ×ˢ t | x.1.1 + x.2.1 = x.1.2 + x.2.2} by
    simp only [expect, card_univ, indicator_one_dconv_indicator_one_eq_dens, dens, NNRat.cast_div,
      NNRat.cast_natCast, sq, div_mul_div_comm, ← sum_div, NNRat.smul_def, NNRat.cast_inv,
      addEnergy', NNRat.cast_pow, card_inter_vadd, ← card_sub_eq]
    field_simp
    norm_cast
  simp only [_root_.Finset.card_eq_sum_ones, sq, Finset.sum_mul_sum, sum_filter, sum_product, boole_mul,
    univ.sum_comm, Finset.sum_ite_eq, mem_univ, ite_true, sub_eq_sub_iff_add_eq_add]
  exact sum_comm

end Erdos3.BSG

end

section

namespace Erdos3.BSG

open _root_.Finset _root_.EnergyExtraction.OAI.Finset Function
open scoped ComplexConjugate

variable {G K : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
  [Semifield K] [CharZero K] [LinearOrder K] [IsStrictOrderedRing K]
  [StarRing K] [StarOrderedRing K] {f g : G → K}

omit [IsStrictOrderedRing K] in
theorem dconv_nonneg (hf : 0 ≤ f) (hg : 0 ≤ g) : 0 ≤ (dconv f g) :=
  fun _ => expect_nonneg fun x _ => mul_nonneg (hf x.1) (star_nonneg_iff.mpr (hg x.2))

omit [IsStrictOrderedRing K] in
theorem dconv_apply_nonneg (hf : 0 ≤ f) (hg : 0 ≤ g) (a : G) : 0 ≤ ((dconv f g)) a :=
  dconv_nonneg hf hg a

theorem dconv_pos (hf : 0 < f) (hg : 0 < g) : 0 < (dconv f g) := by
  rw [Pi.lt_def] at hf hg ⊢
  obtain ⟨hf, a, ha⟩ := hf
  obtain ⟨hg, b, hb⟩ := hg
  change 0 < f a at ha
  change 0 < g b at hb
  refine ⟨dconv_nonneg hf hg, a - b, ?_⟩
  change 0 < ((dconv f g)) (a - b)
  rw [dconv_eq_expect_add]
  apply expect_pos' (fun x _ => mul_nonneg (hf (a - b + x)) (star_nonneg_iff.mpr (hg x)))
  refine ⟨b, mem_univ _, ?_⟩
  rw [sub_add_cancel]
  exact mul_pos ha (star_pos_iff.mpr hb)

end Erdos3.BSG

end

section

namespace Erdos3.BSG

open _root_.Finset hiding card
open _root_.EnergyExtraction.OAI.Finset
open Fintype
open scoped BigOperators Pointwise

section
variable {α : Type*} [Fintype α] [DecidableEq α] {H : Finset (α × α)} {A B X : Finset α} {a b x : α}
  {K : ℝ}

omit [Fintype α] in
lemma oneOfPair_aux (hH : H ⊆ X ×ˢ X) : #{yz ∈ H | yz.1 = x} = #{c ∈ X | (x, c) ∈ H} := by
  refine card_nbij' Prod.snd (fun c ↦ (x, c)) ?_ (by simp [Set.MapsTo])
    (by grind [Set.LeftInvOn]) (by simp [Set.LeftInvOn])
  simpa +contextual [Set.MapsTo, eq_comm] using fun a b hab _ ↦ (mem_product.1 (hH hab)).2

noncomputable def oneOfPair (H : Finset (α × α)) (X : Finset α) : Finset α :=
  {x ∈ X | (3 / 4 : ℝ) * X.dens ≤ {c ∈ X | (x, c) ∈ H}.dens}

lemma oneOfPair_subset : oneOfPair H X ⊆ X := filter_subset ..

lemma mem_oneOfPair :
    x ∈ oneOfPair H X ↔ x ∈ X ∧ (3 / 4 : ℝ) * X.dens ≤ {c ∈ X | (x, c) ∈ H}.dens := mem_filter

lemma oneOfPair_bound_one :
    (∑ x ∈ X \ oneOfPair H X, {c ∈ X | (x, c) ∈ H}.dens : ℝ) / card α ≤ (3 / 4) * X.dens ^ 2 := calc
  _ ≤ (∑ _x ∈ X \ oneOfPair H X, 3 / 4 * X.dens : ℝ) / card α := by
    gcongr
    grind [oneOfPair]
  _ = (X \ oneOfPair H X).dens * (3 / 4 * X.dens) := by simp [dens]; ring
  _ ≤ X.dens * (3 / 4 * X.dens) := by grw [sdiff_subset]
  _ = _ := by ring

lemma oneOfPair_bound_two (hH : H ⊆ X ×ˢ X) (Hcard : (7 / 8 : ℝ) * X.dens ^ 2 ≤ H.dens) :
    (1 / 8 : ℝ) * X.dens ^ 2 ≤ X.dens * (oneOfPair H X).dens := calc
  _ ≤ H.dens - (3 / 4 : ℝ) * X.dens ^ 2 := by linarith
  _ ≤ H.dens - (∑ x ∈ X \ oneOfPair H X, {c ∈ X | (x, c) ∈ H}.dens : ℝ) / card α := by
    gcongr; exact oneOfPair_bound_one
  _ = H.dens - (∑ x ∈ X, {c ∈ X | (x, c) ∈ H}.dens : ℝ) / card α
    + (∑ x ∈ oneOfPair H X, {c ∈ X | (x, c) ∈ H}.dens : ℝ) / card α := by
    rw [sum_sdiff_eq_sub oneOfPair_subset, sub_add, sub_div]
  _ = (∑ x ∈ oneOfPair H X, {c ∈ X | (x, c) ∈ H}.dens : ℝ) / card α := by
    simp only [dens, Fintype.card_prod, Nat.cast_mul, NNRat.cast_div, NNRat.cast_natCast,
      NNRat.cast_mul, ← sum_div, div_div, add_eq_right, sub_eq_zero, ← oneOfPair_aux hH]
    norm_cast
    rw [← card_eq_sum_card_fiberwise fun x hx ↦ (mem_product.1 (hH hx)).1]
  _ ≤ (∑ _x ∈ oneOfPair H X, (X.dens : ℝ)) / card α := by gcongr with i; exact filter_subset ..
  _ = X.dens * (oneOfPair H X).dens := by simp [dens]; ring

lemma oneOfPair_bound (hH : H ⊆ X ×ˢ X) (hX : X.Nonempty)
    (Hcard : (7 / 8 : ℝ) * X.dens ^ 2 ≤ H.dens) (h : A.dens / (2 * K) ≤ X.dens) :
    A.dens / (2 ^ 4 * K : ℝ) ≤ (oneOfPair H X).dens := calc
    _ = (A.dens / (2 * K) : ℝ) / 8 := by ring
    _ ≤ (X.dens / 8 : ℝ) := by gcongr
    _ ≤ (oneOfPair H X).dens :=
      le_of_mul_le_mul_left ((oneOfPair_bound_two hH Hcard).trans_eq' (by ring)) <| by positivity

lemma quadruple_bound_c {a b : α} (ha : a ∈ oneOfPair H X) (hb : b ∈ oneOfPair H X) :
    (X.dens : ℝ) / 2 ≤ {c ∈ X | (a, c) ∈ H ∧ (b, c) ∈ H}.dens := by
  rw [mem_oneOfPair] at ha hb
  rw [filter_and, cast_dens_inter, ← filter_or]
  have : ({c ∈ X | (a, c) ∈ H ∨ (b, c) ∈ H}.dens : ℝ) ≤ X.dens := by grw [filter_subset]
  linarith [ha.2, hb.2, this]

end

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {A B : Finset G} {x : G}

omit [Fintype G] in
lemma quadruple_bound_right {a b : G} (H : Finset (G × G)) (X : Finset G) (h : x = a - b) :
    (#({c ∈ X | (a, c) ∈ H ∧ (b, c) ∈ H}.sigma fun c ↦ ((B ×ˢ B) ×ˢ B ×ˢ B).filter
        fun ⟨⟨a₁, a₂⟩, a₃, a₄⟩ ↦ a₁ - a₂ = a - c ∧ a₃ - a₄ = b - c) : ℝ)
      ≤ #(((B ×ˢ B) ×ˢ B ×ˢ B).filter fun ⟨⟨a₁, a₂⟩, a₃, a₄⟩ ↦ (a₁ - a₂) - (a₃ - a₄) = a - b) := by
  rw [← h, Nat.cast_le]
  refine card_le_card_of_injOn Sigma.snd (by simp +contextual [Set.MapsTo, *]) ?_
  simp +contextual [Set.InjOn]
  aesop

variable {K : Type*} [Semifield K] [CharZero K] [StarRing K]

section lemma1

lemma claim_one : 𝔼 x : G, ((dconv (_root_.Set.indicator A (fun _ => (1 : K))) (_root_.Set.indicator B (fun _ => (1 : _))))) x * (A ∩ (x +ᵥ B)).dens = (_root_.EnergyExtraction.OAI.Finset.addEnergy' A B) := by
  simp only [← expect_indicator_one_dconv_indicator_sq, ← indicator_one_dconv_indicator_one_eq_dens,
    sq]

lemma claim_two :
    ((_root_.EnergyExtraction.OAI.Finset.addEnergy' A B)) ^ 2 / (A.dens * B.dens) ≤
      𝔼 x, ((dconv (_root_.Set.indicator (A : Set G) (fun _ => (1 : ℝ))) (_root_.Set.indicator B (fun _ => (1 : _))))) x * (A ∩ (x +ᵥ B)).dens ^ 2 := by
  let f := fun x ↦ (((dconv (_root_.Set.indicator (A : Set G) (fun _ => (1 : ℝ))) (_root_.Set.indicator B (fun _ => (1 : _))))) x).sqrt
  have hf : ∀ x, f x ^ 2 = ((dconv (_root_.Set.indicator A (fun _ => (1 : ℝ))) (_root_.Set.indicator B (fun _ => (1 : _))))) x := by
    intro x
    rw [Real.sq_sqrt]
    exact dconv_apply_nonneg Set.indicator_one_nonneg Set.indicator_one_nonneg x
  have := expect_mul_sq_le_sq_mul_sq univ f (fun x ↦ f x * (A ∩ (x +ᵥ B)).dens)
  refine div_le_of_le_mul₀ (by positivity) ?_ ?_
  · refine expect_nonneg fun i _ ↦ ?_

    exact mul_nonneg (dconv_apply_nonneg Set.indicator_one_nonneg Set.indicator_one_nonneg _)
      (by positivity)
  simp only [← sq, ← mul_assoc, hf, expect_indicator_one_dconv_indicator_one, mul_pow, claim_one]
    at this
  grind

lemma claim_three {H : Finset (G × G)} (hH : H ⊆ A ×ˢ A) :
    𝔼 x : G, ((dconv (_root_.Set.indicator A (fun _ => (1 : ℝ))) (_root_.Set.indicator B (fun _ => (1 : _))))) x * ((A ∩ (x +ᵥ B)) ×ˢ (A ∩ (x +ᵥ B)) ∩ H).dens =
      (∑ ab ∈ H, 𝔼 x, ((dconv (_root_.Set.indicator A (fun _ => (1 : ℝ))) (_root_.Set.indicator B (fun _ => (1 : _))))) x * ((_root_.Set.indicator B (fun _ => (1 : _))) (ab.1 - x) * (_root_.Set.indicator B (fun _ => (1 : _))) (ab.2 - x)))
        / card G ^ 2 := by
  simp only [dens, Fintype.card_prod, Nat.cast_mul, NNRat.cast_div, NNRat.cast_natCast,
    NNRat.cast_mul, mul_div, Fintype.expect_eq_sum_div_card, ← sum_div]
  field_simp
  simp only [sum_comm (s := H), mul_sum, _root_.Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  congr! 1 with x
  rw [inter_comm, ← filter_mem_eq_inter, sum_filter]
  congr! 1 with ⟨a, b⟩ hab
  have : a ∈ A ∧ b ∈ A := by simpa using hH hab
  simp [this, Set.indicator_apply, ← neg_vadd_mem_iff, neg_add_eq_sub]
  grind

lemma claim_four (ab : G × G) :
    𝔼 x : G, ((dconv (_root_.Set.indicator A (fun _ => (1 : ℝ))) (_root_.Set.indicator B (fun _ => (1 : _))))) x * ((_root_.Set.indicator B (fun _ => (1 : _))) (ab.1 - x) * (_root_.Set.indicator B (fun _ => (1 : _))) (ab.2 - x)) ≤
      B.dens * ((dconv (_root_.Set.indicator B (fun _ => (1 : _))) (_root_.Set.indicator B (fun _ => (1 : _))))) (ab.1 - ab.2) := by
  obtain ⟨a, b⟩ := ab
  have (x : G) : ((dconv (_root_.Set.indicator A (fun _ => (1 : ℝ))) (_root_.Set.indicator B (fun _ => (1 : _))))) x ≤ B.dens := by
    simp only [dconv_eq_expect_add, Set.conj_indicator_one_apply, dens,
      Fintype.expect_eq_sum_div_card, NNRat.cast_div, NNRat.cast_natCast]
    gcongr
    simp only [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    simp only [Set.indicator_apply, mul_boole, SetLike.mem_coe,
      ← sum_filter (· ∈ B), filter_mem_eq_inter, univ_inter]
    gcongr with i
    grind
  have : 𝔼 x : G, ((dconv (_root_.Set.indicator A (fun _ => (1 : ℝ))) (_root_.Set.indicator B (fun _ => (1 : _))))) x * ((_root_.Set.indicator B (fun _ => (1 : _))) ((a, b).1 - x) * (_root_.Set.indicator B (fun _ => (1 : _))) ((a, b).2 - x)) ≤
    B.dens * 𝔼 x : G, ((_root_.Set.indicator B (fun _ => (1 : _))) ((a, b).1 - x) * (_root_.Set.indicator B (fun _ => (1 : _))) ((a, b).2 - x)) := by
    rw [mul_expect]
    gcongr with s hs
    · exact mul_nonneg Set.indicator_one_apply_nonneg Set.indicator_one_apply_nonneg
    · exact this _
  refine this.trans_eq ?_
  congr 1
  simp only [dconv_eq_expect_add]
  exact Fintype.expect_equiv (Equiv.subLeft b) _ _ <| by simp

lemma claim_five {H : Finset (G × G)} (hH : H ⊆ A ×ˢ A) :
    𝔼 x : G, ((dconv (_root_.Set.indicator A (fun _ => (1 : ℝ))) (_root_.Set.indicator B (fun _ => (1 : _))))) x * ((A ∩ (x +ᵥ B)) ×ˢ (A ∩ (x +ᵥ B)) ∩ H).dens ≤
      B.dens * (∑ ab ∈ H, ((dconv (_root_.Set.indicator B (fun _ => (1 : _))) (_root_.Set.indicator B (fun _ => (1 : _))))) (ab.1 - ab.2)) / card G ^ 2 := by
  rw [claim_three hH, mul_sum]; gcongr; exact claim_four _

noncomputable def choiceH (A B : Finset G) (c : ℝ) : Finset (G × G) :=
  {ab ∈ A ×ˢ A |
    ((dconv (_root_.Set.indicator B (fun _ => (1 : ℝ))) (_root_.Set.indicator B (fun _ => (1 : _))))) (ab.1 - ab.2) ≤ c / 2 * ((_root_.EnergyExtraction.OAI.Finset.addEnergy' A B) ^ 2 / (A.dens ^ 3 * B.dens ^ 2))}

lemma choiceH_subset {c : ℝ} : choiceH A B c ⊆ A ×ˢ A := filter_subset ..

lemma claim_six (c : ℝ) (hc : 0 ≤ c) :
    𝔼 x : G, ((dconv (_root_.Set.indicator A (fun _ => (1 : ℝ))) (_root_.Set.indicator B (fun _ => (1 : _))))) x * ((A ∩ (x +ᵥ B)) ×ˢ (A ∩ (x +ᵥ B)) ∩ choiceH A B c).dens ≤
      c / 2 * ((_root_.EnergyExtraction.OAI.Finset.addEnergy' A B) ^ 2 / (A.dens * B.dens)) := by
  have : ∑ ab ∈ choiceH A B c, ((dconv (_root_.Set.indicator B (fun _ => (1 : _))) (_root_.Set.indicator B (fun _ => (1 : _))))) (ab.1 - ab.2) ≤
      #(choiceH A B c) * (c / 2 * ((_root_.EnergyExtraction.OAI.Finset.addEnergy' A B) ^ 2 / (A.dens ^ 3 * B.dens ^ 2))) := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x hx ↦ (mem_filter.1 hx).2
  replace : (∑ ab ∈ choiceH A B c, ((dconv (_root_.Set.indicator B (fun _ => (1 : _))) (_root_.Set.indicator B (fun _ => (1 : _))))) (ab.1 - ab.2)) / card G ^ 2 ≤
      (choiceH A B c).dens * (c / 2 * ((_root_.EnergyExtraction.OAI.Finset.addEnergy' A B) ^ 2 / (A.dens ^ 3 * B.dens ^ 2))) := by
    grw [this, mul_div_right_comm]; simp [dens, sq]
  have hH : ((choiceH A B c).dens : ℝ) ≤ A.dens ^ 2 := by grw [choiceH_subset]; simp [sq]
  grw [claim_five choiceH_subset, ← mul_div, this, hH]
  field_simp
  rfl

lemma claim_seven {c : ℝ} (hc : 0 ≤ c) :
    𝔼 x : G,
      ((dconv (_root_.Set.indicator A (fun _ => (1 : ℝ))) (_root_.Set.indicator B (fun _ => (1 : _))))) x *
          ((c / 2) * ((_root_.EnergyExtraction.OAI.Finset.addEnergy' A B) ^ 2 / (A.dens ^ 2 * B.dens ^ 2)) +
            ((A ∩ (x +ᵥ B)) ×ˢ (A ∩ (x +ᵥ B)) ∩ choiceH A B c).dens) ≤
      𝔼 x : G, ((dconv (_root_.Set.indicator A (fun _ => (1 : ℝ))) (_root_.Set.indicator B (fun _ => (1 : _))))) x * (c * (A ∩ (x +ᵥ B)).dens ^ 2) :=
  calc
    _ = (c / 2 * ((_root_.EnergyExtraction.OAI.Finset.addEnergy' A B) ^ 2 / (A.dens * B.dens))) + 𝔼 x : G,
          ((dconv (_root_.Set.indicator A (fun _ => (1 : ℝ))) (_root_.Set.indicator B (fun _ => (1 : _))))) x * ((A ∩ (x +ᵥ B)) ×ˢ (A ∩ (x +ᵥ B)) ∩ choiceH A B c).dens := by
        simp only [mul_add, expect_add_distrib, expect_indicator_one_dconv_indicator_one,
          ← expect_mul, ← mul_pow]
        field_simp
    _ ≤ _ := by
      grw [claim_six c hc, ← add_mul, add_halves]
      simp only [mul_left_comm _ c, ← mul_expect]
      gcongr
      exact claim_two

lemma claim_eight {c : ℝ} (hc : 0 ≤ c) (A B : Finset G) :
    ∃ x : G, ((c / 2) * ((_root_.EnergyExtraction.OAI.Finset.addEnergy' A B) ^ 2 / (A.dens ^ 2 * B.dens ^ 2)) +
          ((A ∩ (x +ᵥ B)) ×ˢ (A ∩ (x +ᵥ B)) ∩ choiceH A B c).dens) ≤
      c * (A ∩ (x +ᵥ B)).dens ^ 2 := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp
  obtain rfl | hB := B.eq_empty_or_nonempty
  · simp
  by_contra!
  refine (claim_seven hc (A := A) (B := B)).not_gt <| expect_lt_expect (fun x _ ↦ ?_) ?_
  · grw [this x]
    exact dconv_apply_nonneg Set.indicator_one_nonneg Set.indicator_one_nonneg x
  have : 0 < (dconv (_root_.Set.indicator (A : Set G) (fun _ => (1 : ℝ))) (_root_.Set.indicator B (fun _ => (1 : _)))) := by apply dconv_pos <;> simpa
  rw [Pi.lt_def] at this
  obtain ⟨-, i, hi : 0 < _⟩ := this
  exact ⟨i, by simp, mul_lt_mul_of_pos_left (this i) hi⟩

lemma lemma_one {c K : ℝ} (hc : 0 < c) (hK : 0 < K) (hE : K⁻¹ * (A.dens ^ 2 * B.dens) ≤ (_root_.EnergyExtraction.OAI.Finset.addEnergy' A B))
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ x : G, ∃ X ⊆ A ∩ (x +ᵥ B), A.dens / (Real.sqrt 2 * K) ≤ X.dens ∧
      (1 - c) * X.dens ^ 2 ≤
      ((X ×ˢ X).filter fun ⟨a, b⟩ ↦ c / 2 * (K ^ 2)⁻¹ * A.dens ≤ ((dconv (_root_.Set.indicator B (fun _ => (1 : _))) (_root_.Set.indicator B (fun _ => (1 : _))))) (a - b)).dens := by
  obtain ⟨x, hx⟩ := claim_eight hc.le A B
  set X := A ∩ (x +ᵥ B)
  refine ⟨x, X, subset_rfl, ?_, ?_⟩
  · have : (2 : ℝ)⁻¹ * ((_root_.EnergyExtraction.OAI.Finset.addEnergy' A B) / (A.dens * B.dens)) ^ 2 ≤ X.dens ^ 2 := by
      refine le_of_mul_le_mul_left (hx.trans' ?_) hc
      exact (le_add_of_nonneg_right <| NNRat.cast_nonneg _).trans_eq' (by ring)
    grw [← sq_le_sq₀ (by positivity) (by positivity), ← this, ← hE]

    field_simp
    norm_num
  rw [one_sub_mul, sub_le_comm]
  refine ((le_add_of_nonneg_left (by positivity)).trans hx).trans' ?_
  rw [sq, ← NNRat.cast_mul, ← dens_product, ← cast_dens_sdiff (filter_subset _ _), ← filter_not,
    ← filter_mem_eq_inter]
  gcongr ↑(dens ?_)
  rintro ⟨a, b⟩
  simp +contextual only [not_le, mem_product, mem_inter, and_imp, mem_filter, choiceH, and_self,
    true_and, X]
  rintro _ _ _ _ h
  grw [h, ← hE]
  apply le_of_eq
  field_simp [hA, hB, hK, le_div_iff₀, div_le_iff₀] at hE ⊢

lemma lemma_one' {c K : ℝ} (hc : 0 < c) (hK : 0 < K) (hE : K⁻¹ * (A.dens ^ 2 * B.dens) ≤ (_root_.EnergyExtraction.OAI.Finset.addEnergy' A B))
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ x : G, ∃ X ⊆ A ∩ (x +ᵥ B), A.dens / (2 * K) ≤ X.dens ∧
      (1 - c) * X.dens ^ 2 ≤
      ((X ×ˢ X).filter fun ⟨a, b⟩ ↦ c / 2 * (K ^ 2)⁻¹ * A.dens ≤ ((dconv (_root_.Set.indicator B (fun _ => (1 : _))) (_root_.Set.indicator B (fun _ => (1 : _))))) (a - b)).dens := by
  obtain ⟨x, X, hX₁, hX₂, hX₃⟩ := lemma_one hc hK hE hA hB
  refine ⟨x, X, hX₁, hX₂.trans' ?_, hX₃⟩
  gcongr _ / (?_ * _)
  rw [Real.sqrt_le_iff]
  norm_num

end lemma1

section lemma2
variable {H : Finset (G × G)} {X : Finset G}

lemma quadruple_bound_other {a b c : G} {K : ℝ} {H : Finset (G × G)}
    (hac : (a, c) ∈ H) (hbc : (b, c) ∈ H)
    (hH : ∀ x ∈ H, A.dens / (2 ^ 4 * K ^ 2) ≤ ((dconv (_root_.Set.indicator B (fun _ => (1 : _))) (_root_.Set.indicator B (fun _ => (1 : _))))) (x.1 - x.2)) :
    (A.dens / (2 ^ 4 * K ^ 2)) ^ 2 ≤ #(((B ×ˢ B) ×ˢ B ×ˢ B).filter fun ⟨⟨a₁, a₂⟩, a₃, a₄⟩ ↦
        a₁ - a₂ = a - c ∧ a₃ - a₄ = b - c) / card G ^ 2 := by
  rw [filter_product (s := B ×ˢ B) (t := B ×ˢ B) (fun z ↦ z.1 - z.2 = a - c)
    (fun z ↦ z.1 - z.2 = b - c), card_product, sq, sq (card G : ℝ), Nat.cast_mul,
      mul_div_mul_comm]
  gcongr ?_ * ?_
  · grw [card_sub_eq, hH _ hac, indicator_one_dconv_indicator_one_eq_addConvolution_div]
  · grw [card_sub_eq, hH _ hbc, indicator_one_dconv_indicator_one_eq_addConvolution_div]

lemma quadruple_bound_left {a b : G} {K : ℝ} {H : Finset (G × G)}
    (ha : a ∈ oneOfPair H X) (hb : b ∈ oneOfPair H X)
    (hH : ∀ x ∈ H, A.dens / (2 ^ 4 * K ^ 2) ≤ ((dconv (_root_.Set.indicator B (fun _ => (1 : _))) (_root_.Set.indicator B (fun _ => (1 : _))))) (x.1 - x.2)) :
    X.dens / 2 * (A.dens / (2 ^ 4 * K ^ 2)) ^ 2 ≤
      #({c ∈ X | (a, c) ∈ H ∧ (b, c) ∈ H}.sigma fun c ↦
      ((B ×ˢ B) ×ˢ B ×ˢ B).filter fun ⟨⟨a₁, a₂⟩, a₃, a₄⟩ ↦
        a₁ - a₂ = a - c ∧ a₃ - a₄ = b - c) / card G ^ 3  :=
  calc
    _ ≤ (∑ c ∈ X with (a, c) ∈ H ∧ (b, c) ∈ H, ((A.dens / (2 ^ 4 * K ^ 2)) ^ 2 : ℝ))
      / card G := by
      grw [sum_const, quadruple_bound_c ha hb]
      apply le_of_eq
      simp [dens]
      ring
    _ ≤ (∑ c ∈ X with (a, c) ∈ H ∧ (b, c) ∈ H, #(((B ×ˢ B) ×ˢ B ×ˢ B).filter
        fun ((a₁, a₂), a₃, a₄) ↦ a₁ - a₂ = a - c ∧ a₃ - a₄ = b - c) / card G ^ 2 : ℝ)
          / card G := by
      gcongr with i hi
      simp only [mem_filter] at hi
      convert quadruple_bound_other hi.2.1 hi.2.2 hH
    _ = _ := by rw [_root_.Finset.card_sigma, Nat.cast_sum, ← sum_div]; ring

lemma quadruple_bound {K : ℝ} {x : G} (hx : x ∈ oneOfPair H X - oneOfPair H X)
    (hH : ∀ x ∈ H, A.dens / (2 ^ 4 * K ^ 2) ≤ ((dconv (_root_.Set.indicator B (fun _ => (1 : _))) (_root_.Set.indicator B (fun _ => (1 : _))))) (x.1 - x.2)) :
    (A.dens ^ 2 * X.dens) / (2 ^ 9 * K ^ 4) ≤
      #(((B ×ˢ B) ×ˢ B ×ˢ B).filter fun ⟨⟨a₁, a₂⟩, a₃, a₄⟩ ↦ (a₁ - a₂) - (a₃ - a₄) = x) /
      card G ^ 3 := by
  rw [mem_sub] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  grw [← quadruple_bound_right H X rfl, ← quadruple_bound_left ha hb hH]
  apply le_of_eq
  ring

lemma big_quadruple_bound {K : ℝ}
    (hH : ∀ x ∈ H, A.dens / (2 ^ 4 * K ^ 2) ≤ ((dconv (_root_.Set.indicator B (fun _ => (1 : _))) (_root_.Set.indicator B (fun _ => (1 : _))))) (x.1 - x.2))
    (hX : A.dens / (2 * K) ≤ X.dens) :
    (oneOfPair H X - oneOfPair H X).dens * (A.dens ^ 3 / (2 ^ 10 * K ^ 5)) ≤ B.dens ^ 4 :=
  calc
    _ = (oneOfPair H X - oneOfPair H X).dens * ((A.dens ^ 2 * (A.dens / (2 * K)))
      / (2 ^ 9 * K ^ 4)) := by ring
    _ ≤ (oneOfPair H X - oneOfPair H X).dens * ((A.dens ^ 2 * X.dens) / (2 ^ 9 * K ^ 4)) := by
      gcongr
    _ = (∑ _x ∈ oneOfPair H X - oneOfPair H X, (A.dens ^ 2 * X.dens) / (2 ^ 9 * K ^ 4) : ℝ)
      / card G := by simp [dens]; ring
    _ ≤ (∑ x ∈ oneOfPair H X - oneOfPair H X,
          #(((B ×ˢ B) ×ˢ B ×ˢ B).filter fun ⟨⟨a₁, a₂⟩, a₃, a₄⟩ ↦ (a₁ - a₂) - (a₃ - a₄) = x) /
            card G ^ 3 : ℝ)
      / card G := by gcongr (∑ _ ∈ _, ?_) / _ with x hx; exact quadruple_bound hx hH
    _ ≤ 𝔼 x, (#(((B ×ˢ B) ×ˢ B ×ˢ B).filter fun ⟨⟨a₁, a₂⟩, a₃, a₄⟩ ↦ (a₁ - a₂) - (a₃ - a₄) = x) /
          card G ^ 3 : ℝ) := by grw [Fintype.expect_eq_sum_div_card, ← subset_univ]
    _ = _ := by
      rw [Fintype.expect_eq_sum_div_card, ← sum_div]
      norm_cast
      rw [← card_eq_sum_card_fiberwise (by simp [Set.mapsTo_univ])]
      simp [dens]
      field_simp

lemma BSG_aux {K : ℝ} (hK : 0 < K) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : K⁻¹ * (A.dens ^ 2 * B.dens) ≤ (_root_.EnergyExtraction.OAI.Finset.addEnergy' A B)) :
    ∃ x : G, ∃ A' ⊆ A ∩ (x +ᵥ B), (2 ^ 4)⁻¹ * K⁻¹ * A.dens ≤ A'.dens ∧
      (A' - A').dens ≤ 2 ^ 10 * K ^ 5 * B.dens ^ 4 / A.dens ^ 3 := by
  obtain ⟨x, X, hX₁, hX₂, hX₃⟩ := lemma_one' (c := 1 / 8) (by norm_num) hK hAB hA hB
  set H : Finset (G × G) := (X ×ˢ X).filter
    fun ⟨a, b⟩ ↦ A.dens / (2 ^ 4 * K ^ 2) ≤ ((dconv (_root_.Set.indicator B (fun _ => (1 : _))) (_root_.Set.indicator B (fun _ => (1 : _))))) (a - b)
  have : (0 : ℝ) < X.dens := hX₂.trans_lt' (by positivity)
  refine ⟨x, oneOfPair H X, (filter_subset _ _).trans hX₁, ?_, ?_⟩
  · rw [← mul_inv, inv_mul_eq_div]
    refine oneOfPair_bound (filter_subset _ _) (by simpa using this) ?_ hX₂
    convert hX₃ using 2
    · norm_num
    · unfold H
      ring_nf
  have := big_quadruple_bound (H := H) (fun x hx ↦ (mem_filter.1 hx).2) hX₂
  rw [le_div_iff₀ (by positivity)]
  rw [mul_div_assoc', div_le_iff₀ (by positivity)] at this
  grind

end lemma2

theorem balogSzemerediGowers {K : ℝ} (hK : 0 ≤ K) (hB : B.Nonempty)
    (hAB : K⁻¹ * (A.dens ^ 2 * B.dens) ≤ (_root_.EnergyExtraction.OAI.Finset.addEnergy' A B)) :
    ∃ A' ⊆ A, (2 ^ 4)⁻¹ * K⁻¹ * A.dens ≤ A'.dens ∧
      (A' - A').dens ≤ 2 ^ 10 * K ^ 5 * B.dens ^ 4 / A.dens ^ 3 := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp
  obtain rfl | hK := eq_or_lt_of_le hK
  · simp
  · grind [BSG_aux]

theorem BSG_self {K : ℝ} (hK : 0 ≤ K) (hA : A.Nonempty) (hAK : K⁻¹ * A.dens ^ 3 ≤ (_root_.EnergyExtraction.OAI.Finset.addEnergy' A A)) :
    ∃ A' ⊆ A, (2 ^ 4)⁻¹ * K⁻¹ * A.dens ≤ A'.dens ∧ (A' - A').dens ≤ 2 ^ 10 * K ^ 5 * A.dens := by
  convert balogSzemerediGowers hK hA ?_ using 5 <;> grind

theorem BSG_self' {K : ℝ} (hK : 0 ≤ K) (hA : A.Nonempty) (hAK : K⁻¹ * A.dens ^ 3 ≤ (_root_.EnergyExtraction.OAI.Finset.addEnergy' A A)) :
    ∃ A' ⊆ A, (2 ^ 4)⁻¹ * K⁻¹ * A.dens ≤ A'.dens ∧ (A' - A').dens ≤ 2 ^ 14 * K ^ 6 * A'.dens := by
  obtain ⟨A', hA', hAA', hAK'⟩ := BSG_self hK hA hAK
  refine ⟨A', hA', hAA', hAK'.trans ?_⟩
  calc
    _ = 2 ^ 14 * K ^ 6 * ((2 ^ 4)⁻¹ * K⁻¹ * A.dens) := ?_
    _ ≤ _ := by gcongr
  grind

end Erdos3.BSG

end

section

namespace Erdos3.BSG

open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
theorem density_mul_le_iff_card_mul_le (s t : Finset G) (c : ℝ) :
    c * (s.dens : ℝ) ≤ t.dens ↔ c * (s.card : ℝ) ≤ t.card := by
  simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast]
  rw [← mul_div_assoc]
  exact div_le_div_iff_of_pos_right (by exact_mod_cast Fintype.card_pos (α := G))

omit [DecidableEq G] in
theorem density_le_mul_iff_card_le_mul (s t : Finset G) (c : ℝ) :
    (s.dens : ℝ) ≤ c * t.dens ↔ (s.card : ℝ) ≤ c * t.card := by
  simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast]
  rw [← mul_div_assoc]
  exact div_le_div_iff_of_pos_right (by exact_mod_cast Fintype.card_pos (α := G))

theorem exists_large_subset_small_difference (A : Finset G) (hA : A.Nonempty)
    {K : ℝ} (hK : 0 < K) (henergy : K⁻¹ * (A.card : ℝ) ^ 3 ≤ (Finset.addEnergy A A : ℝ)) :
    ∃ S ⊆ A, S.Nonempty ∧ (2 ^ 4 : ℝ)⁻¹ * K⁻¹ * A.card ≤ (S.card : ℝ) ∧
      ((S - S).card : ℝ) ≤ (2 ^ 14 : ℝ) * K ^ 6 * S.card := by
  have he : K⁻¹ * (A.dens : ℝ) ^ 3 ≤ (Finset.addEnergy' A A : ℝ) := by
    rw [Finset.cast_addEnergy']
    simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast, div_pow]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right henergy (by positivity)
  obtain ⟨S, hSA, hsize, hsmall⟩ := BSG_self' hK.le hA he
  have hsize' := (density_mul_le_iff_card_mul_le A S ((2 ^ 4 : ℝ)⁻¹ * K⁻¹)).mp
    (by simpa only [mul_assoc] using hsize)
  have hsmall' := (density_le_mul_iff_card_le_mul (S - S) S ((2 ^ 14 : ℝ) * K ^ 6)).mp
    (by simpa only [mul_assoc] using hsmall)
  have hpos : (0 : ℝ) < S.card :=
    (mul_pos (mul_pos (by positivity) (inv_pos.mpr hK))
      (by exact_mod_cast hA.card_pos)).trans_le hsize'
  exact ⟨S, hSA, Finset.card_pos.mp (by exact_mod_cast hpos), hsize', hsmall'⟩

end Erdos3.BSG

end

end OAI
end

namespace Erdos142Energy
open scoped Pointwise Finset Classical
def Input : Prop :=
 ∀ (G : Type) [Fintype G] [AddCommGroup G] (A : Finset G), let a := #A
 let E := A.addEnergy A
 ∃ S ⊆ A, E ≤ 16*#S*a^2 ∧ #(S-S)*E^6 ≤ 16384*a^18*#S
theorem forward : Input := by
  classical
  intro G _ _ A a E
  by_cases hA : A.Nonempty
  · let k : ℝ := (a:ℝ)^3/E
    have ha : (0:ℝ) < a := by exact_mod_cast hA.card_pos
    have he : (0:ℝ) < E := by exact_mod_cast Finset.addEnergy_pos hA hA
    have hk : 0 < k := div_pos (by positivity) he
    have henergy : k⁻¹*(a:ℝ)^3 = E := by dsimp [k]; field_simp
    obtain ⟨S,hS,_,hl,hd⟩ := OAI.Erdos3.BSG.exists_large_subset_small_difference A hA hk henergy.le
    refine ⟨S,hS,?_,?_⟩
    · have hh : (E:ℝ)/(16*a^2) ≤ (#S:ℝ) := by
        convert hl using 1
        dsimp [k,a]
        field_simp
        <;> ring
      have hh' : (E:ℝ) ≤ 16*(#S:ℝ)*a^2 := ((div_le_iff₀ (by positivity : (0:ℝ)<16*a^2)).mp hh).trans_eq (by ring)
      exact_mod_cast hh'
    · have hh : (#(S-S):ℝ) ≤ 16384*(a:ℝ)^18*#S/(E:ℝ)^6 := by
        convert hd using 1
        dsimp [k]
        field_simp
        <;> ring
      exact_mod_cast (le_div_iff₀ (by positivity : (0:ℝ)<(E:ℝ)^6)).mp hh
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hA
    subst A
    exact ⟨∅,by simp,by simp [E,a],by simp [E,a]⟩
end Erdos142Energy
end EnergyExtraction

/-! OpenAI’s Balog–Szemerédi–Gowers proof. Integer form and rectangular R1 integration by Thomas Fredrickson with Codex. -/
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := EnergyExtraction.Erdos142Energy.forward
