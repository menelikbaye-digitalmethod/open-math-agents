import OMAStatements.S_mo_311941
import Mathlib

namespace OMA.P311941

section Abstract

open NumberField

variable {K : Type} [Field K] [NumberField K] (c1 c2 c3 c4 : 𝓞 K →+* ZMod 2)

def Ssub : Subring (𝓞 K) where
  carrier := {y | c1 y = c2 y ∧ c2 y = c3 y ∧ c3 y = c4 y}
  mul_mem' := by
    rintro a b ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    simp only [Set.mem_setOf_eq, map_mul]
    exact ⟨by rw [h1, h1'], by rw [h2, h2'], by rw [h3, h3']⟩
  one_mem' := by simp
  add_mem' := by
    rintro a b ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    simp only [Set.mem_setOf_eq, map_add]
    exact ⟨by rw [h1, h1'], by rw [h2, h2'], by rw [h3, h3']⟩
  zero_mem' := by simp
  neg_mem' := by
    rintro a ⟨h1, h2, h3⟩
    simp only [Set.mem_setOf_eq, map_neg]
    exact ⟨by rw [h1], by rw [h2], by rw [h3]⟩

def Ord : Subalgebra ℤ K := subalgebraOfSubring ((Ssub c1 c2 c3 c4).map (algebraMap (𝓞 K) K))

lemma mem_Ord (x : K) : x ∈ Ord c1 c2 c3 c4 ↔
    ∃ y : 𝓞 K, (c1 y = c2 y ∧ c2 y = c3 y ∧ c3 y = c4 y) ∧ (y : K) = x := by
  show x ∈ (Ssub c1 c2 c3 c4).map (algebraMap (𝓞 K) K) ↔ _
  rw [Subring.mem_map]
  rfl

def Aid : Submodule (Ord c1 c2 c3 c4) K where
  carrier := {x | ∃ y : 𝓞 K, (y : K) * 2 = x ∧ c2 y = c3 y ∧ c1 y + c4 y = c2 y}
  add_mem' := by
    rintro a b ⟨y, rfl, h1, h2⟩ ⟨y', rfl, h1', h2'⟩
    refine ⟨y + y', by push_cast; ring, by simp [h1, h1'], ?_⟩
    simp only [map_add]; rw [← h2, ← h2']; ring
  zero_mem' := ⟨0, by simp, by simp, by simp⟩
  smul_mem' := by
    rintro ⟨o, ho⟩ x ⟨y, rfl, h1, h2⟩
    obtain ⟨z, ⟨hz1, hz2, hz3⟩, rfl⟩ := (mem_Ord c1 c2 c3 c4 o).1 ho
    refine ⟨z * y, ?_, ?_, ?_⟩
    · rw [Subalgebra.smul_def]; push_cast; ring
    · simp only [map_mul]; rw [h1, hz2]
    · simp only [map_mul]; rw [← h2, hz1, ← hz3, ← hz2]; ring

lemma two_eq_zero : (2 : ZMod 2) = 0 := rfl

theorem key (e f p q r : 𝓞 K)
    (he1 : c1 e = 1) (he2 : c2 e = 1) (he3 : c3 e = 1) (he4 : c4 e = 0)
    (hf1 : c1 f = 0) (hf2 : c2 f = 1) (hf3 : c3 f = 1) (hf4 : c4 f = 1)
    (hid : p * e + q * f + 2 * r = 1) :
    ¬ (∀ A : Submodule (Ord c1 c2 c3 c4) K, (∀ x ∈ A, x ∈ Ord c1 c2 c3 c4) →
      (∀ x : K, x ∈ Ord c1 c2 c3 c4 ↔ ∀ a ∈ A, x*a ∈ A) →
        ∃ I : Submodule (Ord c1 c2 c3 c4) K, IsUnit I ∧ I ≤ A ∧
          Submodule.span (𝓞 K) (I : Set K) = Submodule.span (𝓞 K) (A : Set K)) := by
  have hz8 : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : ZMod 2, a2 = a3 → a1 + a4 = a2 → a1 * b1 = a2 * b2 →
      a2 * b2 = a3 * b3 → a3 * b3 = a4 * b4 → a1 * b1 = 0 := by decide
  have hcoe : ∀ a b : 𝓞 K, (a : K) = b → a = b := fun a b h => RingOfIntegers.coe_injective h
  have hc2 : ∀ c : 𝓞 K →+* ZMod 2, c 2 = 0 := fun c => by rw [map_ofNat]; rfl
  have hcoe2 : ((2 : 𝓞 K) : K) = 2 := by norm_cast
  intro h
  have hAO : ∀ x ∈ Aid c1 c2 c3 c4, x ∈ Ord c1 c2 c3 c4 := by
    rintro x ⟨y, rfl, -, -⟩
    refine (mem_Ord c1 c2 c3 c4 _).2 ⟨y * 2, ?_, by simp [hcoe2]⟩
    simp [map_mul, hc2]
  have hmemA : ∀ y : 𝓞 K, c2 y = c3 y → c1 y + c4 y = c2 y → (y : K) * 2 ∈ Aid c1 c2 c3 c4 :=
    fun y h1 h2 => ⟨y, rfl, h1, h2⟩
  have heA := hmemA e (by rw [he2, he3]) (by rw [he1, he4, he2]; rfl)
  have hfA := hmemA f (by rw [hf2, hf3]) (by rw [hf1, hf4, hf2]; rfl)
  have h4A := hmemA 2 (by simp [hc2]) (by simp [hc2])
  have hmult : ∀ x : K, x ∈ Ord c1 c2 c3 c4 ↔ ∀ a ∈ Aid c1 c2 c3 c4, x * a ∈ Aid c1 c2 c3 c4 := by
    intro x
    constructor
    · intro hx a ha
      exact (Aid c1 c2 c3 c4).smul_mem ⟨x, hx⟩ ha
    · intro hx
      let N := (Aid c1 c2 c3 c4).restrictScalars ℤ
      let φ : 𝓞 K →ₗ[ℤ] K := (Algebra.linearMap (𝓞 K) K).restrictScalars ℤ
      have hNle : N ≤ LinearMap.range φ := by
        rintro z ⟨y, rfl, -, -⟩
        exact ⟨y * 2, by simp [φ, hcoe2]⟩
      have hFG : N.FG := by
        rw [← Submodule.map_comap_eq_of_le hNle]
        exact (IsNoetherian.noetherian _).map _
      have hN : N ≠ ⊥ := by
        intro hb
        have : ((2 : 𝓞 K) : K) * 2 ∈ N := h4A
        rw [hb, Submodule.mem_bot] at this
        norm_num at this
      have hint := isIntegral_of_smul_mem_submodule (R := ℤ) (A := K) (M := K) N hN hFG x
        (fun n hn => hx n hn)
      obtain ⟨y, rfl⟩ : ∃ y : 𝓞 K, (y : K) = x := ⟨⟨x, hint⟩, rfl⟩
      obtain ⟨y1, hy1, h11, h12⟩ := hx _ heA
      obtain ⟨y2, hy2, h21, h22⟩ := hx _ hfA
      have e1 : y1 = y * e := hcoe _ _ (by
        push_cast
        have : (y1 : K) * 2 = (y * e : K) * 2 := by rw [hy1]; ring
        exact mul_right_cancel₀ two_ne_zero this)
      have e2 : y2 = y * f := hcoe _ _ (by
        push_cast
        have : (y2 : K) * 2 = (y * f : K) * 2 := by rw [hy2]; ring
        exact mul_right_cancel₀ two_ne_zero this)
      subst e1 e2
      simp only [map_mul, he1, he2, he3, he4, hf1, hf2, hf3, hf4, mul_one, mul_zero,
        add_zero, zero_add] at h11 h12 h21 h22
      exact (mem_Ord c1 c2 c3 c4 _).2 ⟨y, ⟨h12, h11, by rw [← h21, h22]⟩, rfl⟩
  obtain ⟨I, hI, hIA, hspan⟩ := h (Aid c1 c2 c3 c4) hAO hmult
  obtain ⟨J, hJ⟩ := hI.exists_right_inv
  have hmemO : ∀ a ∈ I, ∀ b ∈ J, a * b ∈ Ord c1 c2 c3 c4 := by
    intro a ha b hb
    have : a * b ∈ I * J := Submodule.mul_mem_mul ha hb
    rw [hJ, Submodule.mem_one] at this
    obtain ⟨y, hy⟩ := this
    rw [← hy]; exact y.2
  have h2A : (2 : K) ∈ Submodule.span (𝓞 K) ((Aid c1 c2 c3 c4 : Set K)) := by
    have hid' : (p : K) * e + q * f + 2 * r = 1 := by
      have := congrArg (fun z : 𝓞 K => (z : K)) hid
      push_cast at this; exact this
    have : (2 : K) = p • ((e : K) * 2) + q • ((f : K) * 2) + r • (((2 : 𝓞 K) : K) * 2) := by
      simp only [Algebra.smul_def, hcoe2]
      linear_combination (-2 : K) * hid'
    rw [this]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ‹_›)
  rw [← hspan] at h2A
  have h2b : ∀ b ∈ J, ∃ β : 𝓞 K, (β : K) = 2 * b := by
    intro b hb
    suffices hs : ∀ z ∈ Submodule.span (𝓞 K) (I : Set K), ∃ β : 𝓞 K, (β : K) = z * b by
      obtain ⟨β, hβ⟩ := hs 2 h2A
      exact ⟨β, hβ⟩
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, -, hy⟩ := (mem_Ord c1 c2 c3 c4 _).1 (hmemO z hz b hb)
      exact ⟨y, hy⟩
    | zero => exact ⟨0, by simp⟩
    | add z w _ _ hz hw =>
      obtain ⟨β1, h1⟩ := hz
      obtain ⟨β2, h2⟩ := hw
      exact ⟨β1 + β2, by push_cast; linear_combination h1 + h2⟩
    | smul a z _ hz =>
      obtain ⟨β1, h1⟩ := hz
      refine ⟨a * β1, ?_⟩
      rw [Algebra.smul_def]
      push_cast
      linear_combination (algebraMap (𝓞 K) K a) * h1
  have h1 : (1 : K) ∈ I * J := by
    rw [hJ, Submodule.mem_one]; exact ⟨1, map_one _⟩
  have hC : ∀ z ∈ I * J, ∃ w : 𝓞 K, (w : K) = z ∧ c1 w = 0 := by
    intro z hz
    refine Submodule.mul_induction_on (C := fun z => ∃ w : 𝓞 K, (w : K) = z ∧ c1 w = 0) hz ?_ ?_
    · intro a ha b hb
      obtain ⟨α, hα, hα1, hα2⟩ := hIA ha
      obtain ⟨β, hβ⟩ := h2b b hb
      obtain ⟨y, ⟨hy1, hy2, hy3⟩, hy⟩ := (mem_Ord c1 c2 c3 c4 _).1 (hmemO a ha b hb)
      have hyab : y = α * β := hcoe _ _ (by
        push_cast; rw [hy]; linear_combination (-(α : K)) * hβ - b * hα)
      subst hyab
      simp only [map_mul] at hy1 hy2 hy3
      refine ⟨α * β, hy, ?_⟩
      rw [map_mul]
      exact hz8 _ _ _ _ _ _ _ _ hα1 hα2 hy1 hy2 hy3
    · intro x y hx hy
      obtain ⟨w1, hw1, h1⟩ := hx
      obtain ⟨w2, hw2, h2⟩ := hy
      exact ⟨w1 + w2, by push_cast; linear_combination hw1 + hw2, by rw [map_add, h1, h2, add_zero]⟩
  obtain ⟨w, hw, hw1⟩ := hC 1 h1
  have : w = 1 := hcoe _ _ (by rw [hw]; simp)
  rw [this, map_one] at hw1
  exact one_ne_zero hw1

end Abstract

end OMA.P311941

namespace OMA.P311941

open Polynomial NumberField

lemma not_sq (n : ℕ) (hn : ∀ m : ℕ, m * m ≠ n) (q : ℚ) : q ^ 2 ≠ (n : ℚ) := by
  intro h
  have : IsSquare (n : ℚ) := ⟨q, by rw [← h]; ring⟩
  obtain ⟨m, hm⟩ := Rat.isSquare_natCast_iff.1 this
  exact hn m hm.symm

lemma ns17 : ∀ m : ℕ, m * m ≠ 17 := by
  intro m h
  rcases Nat.lt_or_ge m 5 with h1 | h1 <;> nlinarith

lemma ns41 : ∀ m : ℕ, m * m ≠ 41 := by
  intro m h
  rcases Nat.lt_or_ge m 7 with h1 | h1 <;> nlinarith

lemma ns697 : ∀ m : ℕ, m * m ≠ 697 := by
  intro m h
  rcases Nat.lt_or_ge m 27 with h1 | h1 <;> nlinarith

noncomputable def fL : ℚ[X] := X ^ 2 - X - C 4

lemma natDeg2 {F : Type} [Field F] (c : F) : (X ^ 2 - X - C c : F[X]).natDegree = 2 := by
  compute_degree!

lemma fL_irr : Irreducible fL := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [fL, natDeg2]; decide
  · intro x hx
    simp [fL, IsRoot] at hx
    apply not_sq 17 ns17 (2 * x - 1)
    push_cast
    linear_combination 4 * hx

instance : Fact (Irreducible fL) := ⟨fL_irr⟩

abbrev L := AdjoinRoot fL

noncomputable def uL : L := AdjoinRoot.root fL

lemma uL_sq : uL ^ 2 = uL + 4 := by
  have h0 : uL ^ 2 - uL - 4 = 0 := by
    have := AdjoinRoot.mk_self (f := fL)
    rw [show fL = X ^ 2 - X - C 4 from rfl] at this
    simp only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at this
    have h4 : (AdjoinRoot.of (X ^ 2 - X - C 4 : ℚ[X])) 4 = 4 := map_ofNat _ 4
    rw [h4] at this
    exact this
  linear_combination h0

lemma L_repr (y : L) : ∃ a b : ℚ, y = algebraMap ℚ L a + algebraMap ℚ L b * uL := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
  have hmon : fL.Monic := by unfold fL; monicity!
  have hdeg : (g %ₘ fL).degree ≤ 1 := by
    have h1 := Polynomial.degree_modByMonic_lt g hmon
    have h2 : fL.degree = 2 := by
      rw [Polynomial.degree_eq_natDegree hmon.ne_zero, fL, natDeg2]; rfl
    rw [h2] at h1
    exact Order.le_of_lt_succ h1
  have he := Polynomial.eq_X_add_C_of_degree_le_one hdeg
  refine ⟨(g %ₘ fL).coeff 0, (g %ₘ fL).coeff 1, ?_⟩
  have hmk : AdjoinRoot.mk fL g = AdjoinRoot.mk fL (g %ₘ fL) := by
    rw [AdjoinRoot.mk_eq_mk]
    refine ⟨g /ₘ fL, ?_⟩
    have := Polynomial.modByMonic_add_div (p := g) (q := fL)
    linear_combination -this
  rw [hmk, he]
  simp [uL, AdjoinRoot.algebraMap_eq]
  ring

lemma L_indep (a b : ℚ) (h : algebraMap ℚ L a + algebraMap ℚ L b * uL = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp at h
    exact ⟨h, rfl⟩
  · exfalso
    have hu : uL = algebraMap ℚ L (-a / b) := by
      rw [map_div₀, map_neg]
      have : algebraMap ℚ L b ≠ 0 := by simpa using hb
      field_simp
      linear_combination h
    have h2 := uL_sq
    rw [hu, ← map_pow, ← map_ofNat (algebraMap ℚ L) 4, ← map_add] at h2
    have h3 := (algebraMap ℚ L).injective h2
    apply not_sq 17 ns17 (2 * (-a / b) - 1)
    push_cast
    linear_combination 4 * h3

noncomputable def fK : L[X] := X ^ 2 - X - C 10

lemma fK_irr : Irreducible fK := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [fK, natDeg2]; decide
  · intro y hy
    simp [fK, IsRoot] at hy
    obtain ⟨a, b, rfl⟩ := L_repr y
    have h := uL_sq
    have key : algebraMap ℚ L (a ^ 2 + 4 * b ^ 2 - a - 10) +
        algebraMap ℚ L (2 * a * b + b ^ 2 - b) * uL = 0 := by
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
      linear_combination hy - (algebraMap ℚ L b) ^ 2 * h
    obtain ⟨h1, h2⟩ := L_indep _ _ key
    have hb : b * (2 * a + b - 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 hb with hb | hb
    · subst hb
      apply not_sq 41 ns41 (2 * a - 1)
      push_cast
      linear_combination 4 * h1
    · have hb' : b = 1 - 2 * a := by linear_combination hb
      subst hb'
      apply not_sq 697 ns697 (34 * a - 17)
      push_cast
      linear_combination 68 * h1

instance : Fact (Irreducible fK) := ⟨fK_irr⟩

abbrev KK := AdjoinRoot fK

instance : NumberField KK where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ KK).injective
  to_finiteDimensional := by
    haveI : Module.Finite ℚ L := (AdjoinRoot.powerBasis fL_irr.ne_zero).finite
    haveI : Module.Finite L KK := (AdjoinRoot.powerBasis fK_irr.ne_zero).finite
    exact Module.Finite.trans L KK

noncomputable def vK : KK := AdjoinRoot.root fK

lemma vK_sq : vK ^ 2 = vK + 10 := by
  have h0 : vK ^ 2 - vK - 10 = 0 := by
    have := AdjoinRoot.mk_self (f := fK)
    rw [show fK = X ^ 2 - X - C 10 from rfl] at this
    simp only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at this
    have h4 : (AdjoinRoot.of (X ^ 2 - X - C 10 : L[X])) 10 = 10 := map_ofNat _ 10
    rw [h4] at this
    exact this
  linear_combination h0

noncomputable def uK : KK := AdjoinRoot.of fK uL

lemma uK_sq : uK ^ 2 = uK + 4 := by
  have := congrArg (AdjoinRoot.of fK) uL_sq
  rw [map_pow, map_add] at this
  rw [uK, this, map_ofNat]

instance fact2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

lemma hroot (c : ℤ) (hc : (2 : ℤ) ∣ c) (a : ℤ) :
    ∃ z : ℤ_[2], z ^ 2 - z - c = 0 ∧ PadicInt.toZMod z = (a : ZMod 2) := by
  have e1 : Polynomial.aeval (a : ℤ_[2]) (X ^ 2 - X - C c : ℤ[X]) = ((a ^ 2 - a - c : ℤ) : ℤ_[2]) := by
    simp
  have e2 : Polynomial.aeval (a : ℤ_[2]) (Polynomial.derivative (X ^ 2 - X - C c : ℤ[X])) =
      ((2 * a - 1 : ℤ) : ℤ_[2]) := by
    simp
    left
    exact map_ofNat _ 2
  have h1 : ‖((2 * a - 1 : ℤ) : ℤ_[2])‖ = 1 := by
    apply le_antisymm (PadicInt.norm_le_one _)
    by_contra hlt
    push_neg at hlt
    rw [PadicInt.norm_int_lt_one_iff_dvd] at hlt
    omega
  have hF : ‖Polynomial.aeval (a : ℤ_[2]) (X ^ 2 - X - C c : ℤ[X])‖ <
      ‖Polynomial.aeval (a : ℤ_[2]) (Polynomial.derivative (X ^ 2 - X - C c : ℤ[X]))‖ ^ 2 := by
    rw [e1, e2]
    rw [h1, one_pow, PadicInt.norm_int_lt_one_iff_dvd]
    obtain ⟨k, hk⟩ := hc
    have : (2 : ℤ) ∣ a * (a - 1) := by
      rcases Int.even_or_odd a with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m * (a - 1), by rw [hm]; ring⟩
      · exact ⟨a * m, by rw [hm]; ring⟩
    obtain ⟨m, hm⟩ := this
    exact ⟨m - k, by push_cast; linear_combination hm - hk⟩
  obtain ⟨z, hz, hz2, -, -⟩ := hensels_lemma hF
  refine ⟨z, by simpa using hz, ?_⟩
  rw [e2, h1, PadicInt.norm_lt_one_iff_dvd] at hz2
  obtain ⟨w, hw⟩ := hz2
  have : z = (a : ℤ_[2]) + 2 * w := by
    have : z = (z - (a : ℤ_[2])) + a := by ring
    rw [this, hw]; push_cast; ring
  rw [this, map_add, map_mul, map_intCast]
  have h2 : PadicInt.toZMod (2 : ℤ_[2]) = 0 := by rw [map_ofNat]; rfl
  rw [h2, zero_mul, add_zero]

lemma integral_pad {x : ℚ_[2]} (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  have hx' : IsIntegral ℤ_[2] x := hx.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx'
  rw [← hy]; exact y.2

noncomputable def tau (z : ℤ_[2]) (hz : z ^ 2 - z - 4 = 0) : L →+* ℚ_[2] :=
  AdjoinRoot.lift (algebraMap ℚ ℚ_[2]) (z : ℚ_[2]) (by
    simp only [fL, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
    rw [map_ofNat]
    have := congrArg (fun t : ℤ_[2] => (t : ℚ_[2])) hz
    have hc : ((4 : ℤ_[2]) : ℚ_[2]) = 4 := map_ofNat PadicInt.Coe.ringHom 4
    push_cast at this ⊢
    rw [hc] at this
    linear_combination this)

lemma tau_u (z : ℤ_[2]) (hz : z ^ 2 - z - 4 = 0) : tau z hz uL = z := AdjoinRoot.lift_root _

noncomputable def sig (z w : ℤ_[2]) (hz : z ^ 2 - z - 4 = 0) (hw : w ^ 2 - w - 10 = 0) :
    KK →+* ℚ_[2] :=
  AdjoinRoot.lift (tau z hz) (w : ℚ_[2]) (by
    simp only [fK, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
    rw [map_ofNat]
    have := congrArg (fun t : ℤ_[2] => (t : ℚ_[2])) hw
    have hc : ((10 : ℤ_[2]) : ℚ_[2]) = 10 := map_ofNat PadicInt.Coe.ringHom 10
    push_cast at this ⊢
    rw [hc] at this
    linear_combination this)

noncomputable def psi (z w : ℤ_[2]) (hz : z ^ 2 - z - 4 = 0) (hw : w ^ 2 - w - 10 = 0) :
    𝓞 KK →+* ℤ_[2] where
  toFun x := ⟨sig z w hz hw (x : KK),
    integral_pad ((RingOfIntegers.isIntegral_coe x).map (sig z w hz hw).toIntAlgHom)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by
    show sig z w hz hw ((a * b : 𝓞 KK) : KK) = sig z w hz hw (a : KK) * sig z w hz hw (b : KK)
    simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by
    show sig z w hz hw ((a + b : 𝓞 KK) : KK) = sig z w hz hw (a : KK) + sig z w hz hw (b : KK)
    simp)

noncomputable def chi (z w : ℤ_[2]) (hz : z ^ 2 - z - 4 = 0) (hw : w ^ 2 - w - 10 = 0) :
    𝓞 KK →+* ZMod 2 := PadicInt.toZMod.comp (psi z w hz hw)

lemma uK_int : IsIntegral ℤ uK := by
  refine ⟨X ^ 2 - X - C 4, by monicity!, ?_⟩
  simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
  rw [map_ofNat]
  linear_combination uK_sq

lemma vK_int : IsIntegral ℤ vK := by
  refine ⟨X ^ 2 - X - C 10, by monicity!, ?_⟩
  simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
  rw [map_ofNat]
  linear_combination vK_sq

noncomputable def uO : 𝓞 KK := ⟨uK, uK_int⟩
noncomputable def vO : 𝓞 KK := ⟨vK, vK_int⟩

lemma chi_u (z w : ℤ_[2]) (hz : z ^ 2 - z - 4 = 0) (hw : w ^ 2 - w - 10 = 0) :
    chi z w hz hw uO = PadicInt.toZMod z := by
  have : psi z w hz hw uO = z := by
    apply Subtype.ext
    show sig z w hz hw uK = z
    rw [uK, sig, AdjoinRoot.lift_of, tau_u]
  rw [chi, RingHom.comp_apply, this]

lemma chi_v (z w : ℤ_[2]) (hz : z ^ 2 - z - 4 = 0) (hw : w ^ 2 - w - 10 = 0) :
    chi z w hz hw vO = PadicInt.toZMod w := by
  have : psi z w hz hw vO = w := by
    apply Subtype.ext
    show sig z w hz hw vK = w
    rw [vK, sig, AdjoinRoot.lift_root]
  rw [chi, RingHom.comp_apply, this]

end OMA.P311941

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_311941.main) := by
  open OMA.P311941 NumberField in
  intro h
  obtain ⟨z0, hz0, hz0'⟩ := hroot 4 ⟨2, rfl⟩ 0
  obtain ⟨z1, hz1, hz1'⟩ := hroot 4 ⟨2, rfl⟩ 1
  obtain ⟨w0, hw0, hw0'⟩ := hroot 10 ⟨5, rfl⟩ 0
  obtain ⟨w1, hw1, hw1'⟩ := hroot 10 ⟨5, rfl⟩ 1
  replace hz0 : z0 ^ 2 - z0 - 4 = 0 := by simpa using hz0
  replace hz1 : z1 ^ 2 - z1 - 4 = 0 := by simpa using hz1
  replace hw0 : w0 ^ 2 - w0 - 10 = 0 := by simpa using hw0
  replace hw1 : w1 ^ 2 - w1 - 10 = 0 := by simpa using hw1
  simp only [Int.cast_zero, Int.cast_one] at hz0' hz1' hw0' hw1'
  have hc2 : ∀ c : 𝓞 KK →+* ZMod 2, c 2 = 0 := fun c => by rw [map_ofNat]; rfl
  have hcoe : ∀ a b : 𝓞 KK, (a : KK) = b → a = b := fun a b h => RingOfIntegers.coe_injective h
  let c1 := chi z0 w0 hz0 hw0
  let c2 := chi z0 w1 hz0 hw1
  let c3 := chi z1 w0 hz1 hw0
  let c4 := chi z1 w1 hz1 hw1
  have hid : (1 - uO * vO) * (1 - uO * vO) + uO * vO * (uO + vO - uO * vO) +
      2 * (-(5 * uO) - 2 * vO) = 1 := by
    apply hcoe
    push_cast
    show (1 - uK * vK) * (1 - uK * vK) + uK * vK * (uK + vK - uK * vK) +
      2 * (-(5 * uK) - 2 * vK) = 1
    linear_combination vK * uK_sq + uK * vK_sq
  refine key c1 c2 c3 c4 (1 - uO * vO) (uO + vO - uO * vO) (1 - uO * vO) (uO * vO)
    (-(5 * uO) - 2 * vO) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hid ?_ <;>
    try (simp only [c1, c2, c3, c4, map_sub, map_one, map_mul, map_add, chi_u, chi_v,
      hz0', hz1', hw0', hw1']; decide)
  intro A hA hm
  refine h KK (Ord c1 c2 c3 c4) ?_ ⟨2, two_pos, ?_⟩ A hA hm
  · intro x hx
    obtain ⟨y, -, rfl⟩ := (mem_Ord c1 c2 c3 c4 x).1 hx
    exact RingOfIntegers.isIntegral_coe y
  · intro x
    refine (mem_Ord c1 c2 c3 c4 _).2 ⟨2 * x, ?_, by push_cast; rfl⟩
    simp [map_mul, hc2]
