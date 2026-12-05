import OMAReductions.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1
import Mathlib

/-!
# Pfister's Theorem on Sums of `2 ^ n` Squares in `ℝ(X_1, ..., X_n)`

Direct, self-contained proof of `OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1.H1`:
for every `n : ℕ`, every sum of squares in `MvRatFunc (Fin n) ℝ` is a sum of `2 ^ n` squares.

Following Pfister (1967, *Invent. Math.* 4, 229-237; 1971, *Actes ICM Nice 1970*, Tome 1,
pp. 297-300, Theorem 2 & Corollary 1):
1. Diagonal nondegenerate quadratic forms over a characteristic-zero field `K`: isotropy implies
   universality (Prop. 1), binary identity `⟨a, b⟩ ≅ ⟨a + b, a b (a + b)⟩` (Prop. 2),
   multiplicativity of `n`-fold Pfister forms `φ = ⟨1, a_1⟩ ⊗ ... ⊗ ⟨1, a_n⟩` (Prop. 3), and
   the pure subform representation lemma (`b_1 ∈ D(φ') → φ ≅ ⟨1, b_1⟩ ⊗ χ`).
2. Tsen-Lang `C_n` theorem for `MvRatFunc (Fin n) ℂ`:
   - Base `n = 0` (`C_0` for `ℂ`) via Hilbert's Nullstellensatz and Krull's height theorem.
   - Inductive step `C_n(K) → C_{n+1}(RatFunc K)` via polynomial substitution and degree counting,
     transferred along `MvRatFunc (Fin (n + 1)) ℂ ≃+* RatFunc (MvRatFunc (Fin n) ℂ)`.
3. Pfister's Theorem 2: over any formally real characteristic-zero field `K` whose complexification
   `L = K(i)` makes every `(2 ^ n + 1)`-dimensional diagonal quadratic form isotropic, every
   `n`-fold Pfister form represents every nonzero sum of `k` squares (induction on `k`).
4. Specialization to `K = MvRatFunc (Fin n) ℝ`, `L = MvRatFunc (Fin n) ℂ`, and
   `φ = ⟨1, 1⟩^{⊗ n}`.
-/

-- Step PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H1: hypothesis H1 of reduction PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1
-- Credit: @OjusSinghal

namespace PfisterUpperBound

open Finset MvPolynomial Polynomial
open scoped BigOperators Classical

/- ## Section 1: Diagonal Quadratic Forms and Pfister's Preliminaries -/

section QuadForms

variable {K : Type*} [Field K] [CharZero K]

/-- Evaluation of a diagonal quadratic form `∑ i, d i * (v i) ^ 2`. -/
def evalDiag {α : Type*} [Fintype α] (d : α → K) (v : α → K) : K :=
  ∑ i, d i * v i ^ 2

/-- Associated symmetric bilinear form `∑ i, d i * u i * v i`. -/
def bilinDiag {α : Type*} [Fintype α] (d : α → K) (u v : α → K) : K :=
  ∑ i, d i * u i * v i

/-- Nondegeneracy of a diagonal form. -/
def Nondeg {α : Type*} (d : α → K) : Prop :=
  ∀ i, d i ≠ 0

/-- Representation of a scalar `c` by a diagonal form `d`. -/
def Represents {α : Type*} [Fintype α] (d : α → K) (c : K) : Prop :=
  ∃ v : α → K, evalDiag d v = c

/-- Isotropy of a diagonal form `d`. -/
def Isotropic {α : Type*} [Fintype α] (d : α → K) : Prop :=
  ∃ v : α → K, v ≠ 0 ∧ evalDiag d v = 0

/-- Equivalence (isometry) of diagonal quadratic forms via a `K`-linear equivalence. -/
def QEquiv {α β : Type*} [Fintype α] [Fintype β] (d₁ : α → K) (d₂ : β → K) : Prop :=
  ∃ e : (α → K) ≃ₗ[K] (β → K), ∀ v, evalDiag d₂ (e v) = evalDiag d₁ v

private lemma evalDiag_add_smul {α : Type*} [Fintype α] (d u v : α → K) (t : K) :
    evalDiag d (u + t • v) = evalDiag d u + 2 * t * bilinDiag d u v + t ^ 2 * evalDiag d v := by
  simp only [evalDiag, bilinDiag, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma evalDiag_smul {α : Type*} [Fintype α] (d v : α → K) (t : K) :
    evalDiag d (t • v) = t ^ 2 * evalDiag d v := by
  simp only [evalDiag, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma evalDiag_scale {α : Type*} [Fintype α] (c : K) (d v : α → K) :
    evalDiag (c • d) v = c * evalDiag d v := by
  simp only [evalDiag, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma evalDiag_sumElim {α β : Type*} [Fintype α] [Fintype β]
    (d₁ : α → K) (d₂ : β → K) (v : α ⊕ β → K) :
    evalDiag (Sum.elim d₁ d₂) v =
      evalDiag d₁ (fun a => v (Sum.inl a)) + evalDiag d₂ (fun b => v (Sum.inr b)) := by
  simp [evalDiag, Fintype.sum_sum_type]

private lemma QEquiv.refl {α : Type*} [Fintype α] (d : α → K) : QEquiv d d :=
  ⟨LinearEquiv.refl K _, fun _ => rfl⟩

private lemma QEquiv.symm {α β : Type*} [Fintype α] [Fintype β] {d₁ : α → K} {d₂ : β → K}
    (h : QEquiv d₁ d₂) : QEquiv d₂ d₁ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun v => ?_⟩
  have := he (e.symm v)
  simpa using this.symm

private lemma QEquiv.trans {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {d₁ : α → K} {d₂ : β → K} {d₃ : γ → K}
    (h₁ : QEquiv d₁ d₂) (h₂ : QEquiv d₂ d₃) : QEquiv d₁ d₃ := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  exact ⟨e₁.trans e₂, fun v => by simp [he₂, he₁]⟩

private lemma QEquiv.represents_iff {α β : Type*} [Fintype α] [Fintype β]
    {d₁ : α → K} {d₂ : β → K} (h : QEquiv d₁ d₂) {c : K} :
    Represents d₁ c ↔ Represents d₂ c := by
  obtain ⟨e, he⟩ := h
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨e v, by rw [he, hv]⟩
  · rintro ⟨w, hw⟩
    refine ⟨e.symm w, ?_⟩
    have := he (e.symm w)
    simpa [hw] using this.symm

private lemma QEquiv.isotropic_iff {α β : Type*} [Fintype α] [Fintype β]
    {d₁ : α → K} {d₂ : β → K} (h : QEquiv d₁ d₂) :
    Isotropic d₁ ↔ Isotropic d₂ := by
  obtain ⟨e, he⟩ := h
  constructor
  · rintro ⟨v, hv0, hv⟩
    refine ⟨e v, fun h0 => hv0 (e.injective (by simpa using h0)), by rw [he, hv]⟩
  · rintro ⟨w, hw0, hw⟩
    refine ⟨e.symm w, fun h0 => hw0 (e.symm.injective (by simpa using h0)), ?_⟩
    have := he (e.symm w)
    simpa [hw] using this.symm

private lemma QEquiv.reindex {α β : Type*} [Fintype α] [Fintype β]
    (d : β → K) (σ : α ≃ β) : QEquiv (d ∘ σ) d := by
  refine ⟨LinearEquiv.funCongrLeft K K σ.symm, fun v => ?_⟩
  simp only [evalDiag, LinearEquiv.funCongrLeft_apply, Function.comp_apply]
  exact Fintype.sum_equiv σ.symm _ _ fun b => by simp

private lemma QEquiv.scale {α β : Type*} [Fintype α] [Fintype β]
    {d₁ : α → K} {d₂ : β → K} (c : K) (h : QEquiv d₁ d₂) :
    QEquiv (c • d₁) (c • d₂) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun v => by rw [evalDiag_scale, evalDiag_scale, he]⟩

private lemma QEquiv.sum {α₁ β₁ α₂ β₂ : Type*} [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    {d₁ : α₁ → K} {d₁' : β₁ → K} {d₂ : α₂ → K} {d₂' : β₂ → K}
    (h₁ : QEquiv d₁ d₁') (h₂ : QEquiv d₂ d₂') :
    QEquiv (Sum.elim d₁ d₂) (Sum.elim d₁' d₂') := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  let e : (α₁ ⊕ α₂ → K) ≃ₗ[K] (β₁ ⊕ β₂ → K) :=
    (LinearEquiv.sumArrowLequivProdArrow α₁ α₂ K K).trans
      ((LinearEquiv.prodCongr e₁ e₂).trans
        (LinearEquiv.sumArrowLequivProdArrow β₁ β₂ K K).symm)
  refine ⟨e, fun v => ?_⟩
  rw [evalDiag_sumElim, evalDiag_sumElim]
  have hL : (fun b => e v (Sum.inl b)) = e₁ (fun a => v (Sum.inl a)) := rfl
  have hR : (fun b => e v (Sum.inr b)) = e₂ (fun a => v (Sum.inr a)) := rfl
  rw [hL, hR, he₁, he₂]

private lemma QEquiv.tensor_right {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {d₁ : α → K} {d₂ : β → K} (h : QEquiv d₁ d₂) (g : γ → K) :
    QEquiv (fun p : α × γ => d₁ p.1 * g p.2) (fun p : β × γ => d₂ p.1 * g p.2) := by
  obtain ⟨e, he⟩ := h
  let φ : (α × γ → K) ≃ₗ[K] (β × γ → K) :=
    { toFun := fun f p => e (fun a => f (a, p.2)) p.1
      invFun := fun f p => e.symm (fun b => f (b, p.2)) p.1
      map_add' := fun f₁ f₂ => by
        ext ⟨b, c⟩
        change e ((fun a => f₁ (a, c)) + (fun a => f₂ (a, c))) b = _
        simp
      map_smul' := fun r f => by
        ext ⟨b, c⟩
        change e (r • fun a => f (a, c)) b = _
        simp
      left_inv := fun f => by
        ext ⟨a, c⟩
        change e.symm (e (fun a' => f (a', c))) a = f (a, c)
        simp
      right_inv := fun f => by
        ext ⟨b, c⟩
        change e (e.symm (fun b' => f (b', c))) b = f (b, c)
        simp }
  refine ⟨φ, fun v => ?_⟩
  simp only [evalDiag, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc := he (fun a => v (a, c))
  simp only [evalDiag] at hc
  calc ∑ b : β, d₂ b * g c * (φ v (b, c)) ^ 2
      = g c * ∑ b : β, d₂ b * (e (fun a => v (a, c)) b) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [φ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        ring
    _ = g c * ∑ a : α, d₁ a * (v (a, c)) ^ 2 := by rw [hc]
    _ = ∑ a : α, d₁ a * g c * (v (a, c)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring

/-- Prop. 1a: An isotropic nondegenerate diagonal form is universal. -/
private lemma universal_of_isotropic {α : Type*} [Fintype α] {d : α → K}
    (hnd : Nondeg d) (hiso : Isotropic d) (c : K) : Represents d c := by
  obtain ⟨v, hv0, hv⟩ := hiso
  have hex : ∃ i : α, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv0 (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  let w : α → K := fun j => if j = i₀ then (2 * d i₀ * v i₀)⁻¹ else 0
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hbw : 2 * bilinDiag d w v = 1 := by
    simp only [bilinDiag, w]
    rw [Finset.sum_eq_single i₀]
    · simp only [↓reduceIte]
      have hd0 : d i₀ ≠ 0 := hnd i₀
      field_simp [h2, hd0, hi₀]
    · intro j _ hj; simp [hj]
    · intro h; exact (h (Finset.mem_univ i₀)).elim
  refine ⟨w + (c - evalDiag d w) • v, ?_⟩
  rw [evalDiag_add_smul, hv, mul_zero, add_zero]
  have hcomm : 2 * (c - evalDiag d w) * bilinDiag d w v = (c - evalDiag d w) * (2 * bilinDiag d w v) := by
    ring
  rw [hcomm, hbw, mul_one]
  ring

/-- Prop. 1b: If `d` is anisotropic and `d ⊕ ⟨-c⟩` is isotropic, then `d` represents `c`. -/
private lemma represents_of_anisotropic_add {α : Type*} [Fintype α] {d : α → K}
    (haniso : ¬ Isotropic d) {c : K}
    (hiso : Isotropic (Sum.elim d (fun _ : Unit => -c))) : Represents d c := by
  obtain ⟨w, hw0, hw⟩ := hiso
  rw [evalDiag_sumElim] at hw
  simp only [evalDiag, Finset.univ_unique, Finset.sum_singleton] at hw
  let u : α → K := fun a => w (Sum.inl a)
  let t : K := w (Sum.inr ())
  have hwu : evalDiag d u + -c * t ^ 2 = 0 := hw
  have ht : t ≠ 0 := by
    intro ht0
    apply haniso
    refine ⟨u, ?_, ?_⟩
    · intro hu0
      apply hw0
      ext x
      cases x with
      | inl a => exact congrFun hu0 a
      | inr b => cases b; exact ht0
    · rw [ht0, zero_pow two_ne_zero, mul_zero, add_zero] at hwu
      exact hwu
  refine ⟨t⁻¹ • u, ?_⟩
  rw [evalDiag_smul]
  have heq : evalDiag d u = c * t ^ 2 := by
    linear_combination hwu
  rw [heq]
  field_simp [ht]

/-- Prop. 2: Binary equivalence `⟨a, b⟩ ≅ ⟨a + b, a * b * (a + b)⟩` when `a + b ≠ 0`. -/
private lemma binary_equiv {a b : K} (hc : a + b ≠ 0) :
    QEquiv (fun x : Bool => if x then b else a)
      (fun x : Bool => if x then a * b * (a + b) else a + b) := by
  let c := a + b
  let e : (Bool → K) ≃ₗ[K] (Bool → K) :=
    { toFun := fun f x => if x then (f true - f false) / c else (a * f false + b * f true) / c
      invFun := fun g x => if x then g false + a * g true else g false - b * g true
      map_add' := fun f₁ f₂ => by
        ext x; cases x <;> simp <;> ring
      map_smul' := fun r f => by
        ext x; cases x <;> simp <;> ring
      left_inv := fun f => by
        ext x; cases x <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          (dsimp only [c]; field_simp [hc]; ring)
      right_inv := fun g => by
        ext x; cases x <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          (dsimp only [c]; field_simp [hc]; ring) }
  refine ⟨e, fun v => ?_⟩
  simp only [evalDiag, Fintype.sum_bool, e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    ↓reduceIte, Bool.false_eq_true]
  dsimp only [c]
  field_simp [hc]
  ring

/-- The `n`-fold Pfister form `⟨1, a_0⟩ ⊗ ... ⊗ ⟨1, a_{n-1}⟩` indexed by `Fin n → Bool`. -/
def pfisterForm {n : ℕ} (a : Fin n → K) (s : Fin n → Bool) : K :=
  ∏ i : Fin n, if s i then a i else 1

/-- The pure subform `φ'` of an `n`-fold Pfister form (`s ≠ fun _ => false`). -/
def pfisterPure {n : ℕ} (a : Fin n → K) (s : {s : Fin n → Bool // s ≠ fun _ => false}) : K :=
  pfisterForm a s.1

private lemma pfisterForm_nondeg {n : ℕ} {a : Fin n → K} (ha : ∀ i, a i ≠ 0) :
    Nondeg (pfisterForm a) := by
  intro s
  unfold pfisterForm
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  cases s i <;> simp [ha i]

private lemma pfisterForm_zero_entry {n : ℕ} (a : Fin n → K) :
    pfisterForm a (fun _ => false) = 1 := by
  simp [pfisterForm]

/-- Splitting `Fin (n + 1) → Bool` by the `0`-th coordinate. -/
private def splitFinBool (n : ℕ) : (Fin n → Bool) ⊕ (Fin n → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun := Sum.elim (fun s => Fin.cons false s) (fun s => Fin.cons true s)
  invFun := fun s => if s 0 then Sum.inr (Fin.tail s) else Sum.inl (Fin.tail s)
  left_inv := fun x => by cases x <;> simp [Fin.tail_cons]
  right_inv := fun s => by
    cases h : s 0 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Sum.elim_inl]
      ext i; refine Fin.cases ?_ ?_ i <;> simp [h, Fin.tail]
    | true =>
      simp only [↓reduceIte, Sum.elim_inr]
      ext i; refine Fin.cases ?_ ?_ i <;> simp [h, Fin.tail]

private lemma pfisterForm_cons_equiv {n : ℕ} (a₀ : K) (a : Fin n → K) :
    QEquiv (Sum.elim (pfisterForm a) (a₀ • pfisterForm a)) (pfisterForm (Fin.cons a₀ a)) := by
  have hcomp : pfisterForm (Fin.cons a₀ a) ∘ splitFinBool n =
      Sum.elim (pfisterForm a) (a₀ • pfisterForm a) := by
    ext x
    cases x with
    | inl s =>
      simp [splitFinBool, pfisterForm, Fin.prod_univ_succ]
    | inr s =>
      simp [splitFinBool, pfisterForm, Fin.prod_univ_succ]
  rw [← hcomp]
  exact QEquiv.reindex (pfisterForm (Fin.cons a₀ a)) (splitFinBool n)

/-- Splitting `pfisterForm a ≅ ⟨1⟩ ⊕ pfisterPure a`. -/
private lemma pfisterForm_split_pure {n : ℕ} (a : Fin n → K) :
    QEquiv (Sum.elim (fun _ : Unit => (1 : K)) (pfisterPure a)) (pfisterForm a) := by
  let σ : Unit ⊕ {s : Fin n → Bool // s ≠ fun _ => false} ≃ (Fin n → Bool) :=
    { toFun := Sum.elim (fun _ => fun _ => false) Subtype.val
      invFun := fun s => if h : s = fun _ => false then Sum.inl () else Sum.inr ⟨s, h⟩
      left_inv := fun x => by
        cases x with
        | inl u => cases u; simp
        | inr s => simp [s.2]
      right_inv := fun s => by
        by_cases h : s = fun _ => false
        · simp [h]
        · simp [h] }
  have hcomp : pfisterForm a ∘ σ = Sum.elim (fun _ : Unit => (1 : K)) (pfisterPure a) := by
    ext x
    cases x with
    | inl u => simp [σ, pfisterForm_zero_entry]
    | inr s => rfl
  rw [← hcomp]
  exact QEquiv.reindex (pfisterForm a) σ

private lemma pfisterForm_swap_first_two {n : ℕ} (a₀ a₁ : K) (a : Fin n → K) :
    QEquiv (pfisterForm (Fin.cons a₀ (Fin.cons a₁ a)))
      (pfisterForm (Fin.cons a₁ (Fin.cons a₀ a))) := by
  let swap01 : Fin (n + 2) ≃ Fin (n + 2) := Equiv.swap 0 1
  let σ : (Fin (n + 2) → Bool) ≃ (Fin (n + 2) → Bool) := Equiv.arrowCongr swap01 (Equiv.refl Bool)
  have hcomp : pfisterForm (Fin.cons a₁ (Fin.cons a₀ a)) ∘ σ =
      pfisterForm (Fin.cons a₀ (Fin.cons a₁ a)) := by
    ext s
    simp only [Function.comp_apply, pfisterForm, σ, Equiv.arrowCongr_apply, Equiv.refl_apply,
      Equiv.symm_swap]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have htail : ∀ i : Fin n, Equiv.swap (0 : Fin (n + 2)) 1 i.succ.succ = i.succ.succ := fun i => by
      apply Equiv.swap_apply_of_ne_of_ne
      · exact Fin.succ_ne_zero _
      · intro h
        have hv := congrArg Fin.val h
        simp at hv
    simp only [swap01, Equiv.symm_swap, Fin.succ_zero_eq_one, Equiv.swap_apply_left,
      Equiv.swap_apply_right, htail]
    rcases Bool.eq_false_or_eq_true (s 0) with h0 | h0 <;>
      rcases Bool.eq_false_or_eq_true (s 1) with h1 | h1 <;>
      simp [h0, h1] <;> ring
  rw [← hcomp]
  exact QEquiv.reindex _ σ

private lemma pfisterForm_represents_one {n : ℕ} (a : Fin n → K) :
    Represents (pfisterForm a) 1 := by
  refine ⟨fun s => if s = fun _ => false then 1 else 0, ?_⟩
  simp only [evalDiag]
  rw [Finset.sum_eq_single (fun _ : Fin n => false)]
  · simp [pfisterForm_zero_entry]
  · intro s _ hs; simp [hs]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Prop. 3 (Pfister): Every `n`-fold Pfister form is multiplicative. -/
private lemma pfister_multiplicative :
    ∀ {n : ℕ} {a : Fin n → K} (_ha : ∀ i, a i ≠ 0) {c : K} (_hc : c ≠ 0),
      Represents (pfisterForm a) c → QEquiv (c • pfisterForm a) (pfisterForm a)
  | 0, a, _, c, hc, ⟨v, hv⟩ => by
    have hcard : ∀ s : Fin 0 → Bool, s = Fin.elim0 := fun s => funext fun i => i.elim0
    have hv0 : (v Fin.elim0) ^ 2 = c := by
      rw [← hv]
      simp only [evalDiag]
      rw [Finset.sum_eq_single Fin.elim0]
      · simp [pfisterForm]
      · intro s _ hs; exact (hs (hcard s)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hne : v Fin.elim0 ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero] at hv0; exact hc hv0.symm
    let e : ((Fin 0 → Bool) → K) ≃ₗ[K] ((Fin 0 → Bool) → K) :=
      LinearEquiv.smulOfNeZero K _ (v Fin.elim0) hne
    refine ⟨e, fun w => ?_⟩
    simp only [evalDiag, evalDiag_scale, e, LinearEquiv.smulOfNeZero_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single Fin.elim0, Finset.sum_eq_single Fin.elim0]
    · simp only [pfisterForm, Finset.univ_eq_empty, Finset.prod_empty, one_mul, ← hv0]
      ring
    · intro s _ hs; exact (hs (hcard s)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro s _ hs; exact (hs (hcard s)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  | n + 1, a, ha, c, hc, hrep => by
    let a₀ := a 0
    let a' : Fin n → K := Fin.tail a
    have ha₀ : a₀ ≠ 0 := ha 0
    have ha' : ∀ i, a' i ≠ 0 := fun i => ha i.succ
    have haeq : Fin.cons a₀ a' = a := Fin.cons_self_tail a
    have hsplit : QEquiv (Sum.elim (pfisterForm a') (a₀ • pfisterForm a')) (pfisterForm a) := by
      rw [← haeq]; exact pfisterForm_cons_equiv a₀ a'
    have hrep' : Represents (Sum.elim (pfisterForm a') (a₀ • pfisterForm a')) c :=
      hsplit.represents_iff.mpr hrep
    obtain ⟨w, hw⟩ := hrep'
    rw [evalDiag_sumElim, evalDiag_scale] at hw
    let x := evalDiag (pfisterForm a') (fun s => w (Sum.inl s))
    let y := evalDiag (pfisterForm a') (fun s => w (Sum.inr s))
    have hxy : x + a₀ * y = c := hw
    have hxrep : Represents (pfisterForm a') x := ⟨_, rfl⟩
    have hyrep : Represents (pfisterForm a') y := ⟨_, rfl⟩
    by_cases hx0 : x = 0
    · have hy0 : y ≠ 0 := by
        intro hy; rw [hx0, hy, mul_zero, add_zero] at hxy; exact hc hxy.symm
      have hcy : c = a₀ * y := by rw [hx0, zero_add] at hxy; exact hxy.symm
      have hyq : QEquiv (y • pfisterForm a') (pfisterForm a') :=
        pfister_multiplicative ha' hy0 hyrep
      have hsq : QEquiv ((a₀ * a₀) • pfisterForm a') (pfisterForm a') := by
        refine ⟨LinearEquiv.smulOfNeZero K _ a₀ ha₀, fun v => ?_⟩
        rw [evalDiag_scale, LinearEquiv.smulOfNeZero_apply, evalDiag_smul]
        ring
      have h1 : QEquiv (Sum.elim (c • pfisterForm a') (c • (a₀ • pfisterForm a')))
          (Sum.elim (a₀ • pfisterForm a') (pfisterForm a')) := by
        refine QEquiv.sum ?_ ?_
        · have heq : c • pfisterForm a' = a₀ • (y • pfisterForm a') := by
            ext s; simp [hcy, mul_assoc]
          rw [heq]; exact hyq.scale a₀
        · have heq : c • (a₀ • pfisterForm a') = (a₀ * a₀) • (y • pfisterForm a') := by
            ext s; simp [hcy]; ring
          rw [heq]; exact (hyq.scale (a₀ * a₀)).trans hsq
      have hswap : QEquiv (Sum.elim (a₀ • pfisterForm a') (pfisterForm a'))
          (Sum.elim (pfisterForm a') (a₀ • pfisterForm a')) := by
        have hcomp : Sum.elim (pfisterForm a') (a₀ • pfisterForm a') ∘ Equiv.sumComm _ _ =
            Sum.elim (a₀ • pfisterForm a') (pfisterForm a') := by
          ext s; cases s <;> rfl
        rw [← hcomp]; exact QEquiv.reindex _ (Equiv.sumComm _ _)
      have hsumc : c • Sum.elim (pfisterForm a') (a₀ • pfisterForm a') =
          Sum.elim (c • pfisterForm a') (c • (a₀ • pfisterForm a')) := by
        ext s; cases s <;> simp
      exact (hsplit.symm.scale c).trans (by rw [hsumc]; exact h1.trans (hswap.trans hsplit))
    · by_cases hy0 : y = 0
      · have hcx : c = x := by rw [hy0, mul_zero, add_zero] at hxy; exact hxy.symm
        have hxq : QEquiv (x • pfisterForm a') (pfisterForm a') :=
          pfister_multiplicative ha' hx0 hxrep
        have hsumc : c • Sum.elim (pfisterForm a') (a₀ • pfisterForm a') =
            Sum.elim (c • pfisterForm a') (a₀ • (c • pfisterForm a')) := by
          ext s; cases s <;> simp [mul_left_comm]
        exact (hsplit.symm.scale c).trans (by
          rw [hsumc, hcx]
          exact (QEquiv.sum hxq (hxq.scale a₀)).trans hsplit)
      · -- Both `x ≠ 0` and `y ≠ 0`: Pfister's Prop. 3 using Prop. 2!
        have hxq : QEquiv (x • pfisterForm a') (pfisterForm a') :=
          pfister_multiplicative ha' hx0 hxrep
        have hyq : QEquiv (y • pfisterForm a') (pfisterForm a') :=
          pfister_multiplicative ha' hy0 hyrep
        have hbin : QEquiv (fun b : Bool => if b then a₀ * y else x)
            (fun b : Bool => if b then x * (a₀ * y) * c else c) := by
          simpa [hxy] using binary_equiv (a := x) (b := a₀ * y) (by rwa [hxy])
        have hten := hbin.tensor_right (pfisterForm a')
        -- Equivalence between `Bool × (Fin n → Bool)` and `(Fin n → Bool) ⊕ (Fin n → Bool)`
        let σ : (Fin n → Bool) ⊕ (Fin n → Bool) ≃ Bool × (Fin n → Bool) :=
          { toFun := Sum.elim (fun s => (false, s)) (fun s => (true, s))
            invFun := fun p => if p.1 then Sum.inr p.2 else Sum.inl p.2
            left_inv := fun s => by cases s <;> simp
            right_inv := fun p => by cases p with | mk b s => cases b <;> simp }
        have hL : (fun p : Bool × (Fin n → Bool) => (if p.1 then a₀ * y else x) * pfisterForm a' p.2) ∘ σ =
            Sum.elim (x • pfisterForm a') ((a₀ * y) • pfisterForm a') := by
          ext s; cases s <;> simp [σ]
        have hR : (fun p : Bool × (Fin n → Bool) => (if p.1 then x * (a₀ * y) * c else c) * pfisterForm a' p.2) ∘ σ =
            Sum.elim (c • pfisterForm a') ((x * (a₀ * y) * c) • pfisterForm a') := by
          ext s; cases s <;> simp [σ]
        have hmid : QEquiv (Sum.elim (x • pfisterForm a') ((a₀ * y) • pfisterForm a'))
            (Sum.elim (c • pfisterForm a') ((x * (a₀ * y) * c) • pfisterForm a')) := by
          have h1 := QEquiv.reindex (fun p : Bool × (Fin n → Bool) =>
            (if p.1 then a₀ * y else x) * pfisterForm a' p.2) σ
          have h2 := QEquiv.reindex (fun p : Bool × (Fin n → Bool) =>
            (if p.1 then x * (a₀ * y) * c else c) * pfisterForm a' p.2) σ
          rw [hL] at h1; rw [hR] at h2
          exact h1.trans (hten.trans h2.symm)
        have hxy_cancel : QEquiv ((x * (a₀ * y) * c) • pfisterForm a')
            ((c * a₀) • pfisterForm a') := by
          have heq1 : (x * (a₀ * y) * c) • pfisterForm a' =
              (c * a₀) • (x • (y • pfisterForm a')) := by
            ext s; simp only [Pi.smul_apply, smul_eq_mul]; ring
          rw [heq1]
          exact ((hyq.scale x).trans hxq).scale (c * a₀)
        have hleft : QEquiv (Sum.elim (pfisterForm a') (a₀ • pfisterForm a'))
            (Sum.elim (x • pfisterForm a') ((a₀ * y) • pfisterForm a')) := by
          refine QEquiv.sum hxq.symm ?_
          have heq : (a₀ * y) • pfisterForm a' = a₀ • (y • pfisterForm a') := by
            ext s; simp [mul_assoc]
          rw [heq]; exact hyq.symm.scale a₀
        have hright : QEquiv (Sum.elim (c • pfisterForm a') ((x * (a₀ * y) * c) • pfisterForm a'))
            (c • Sum.elim (pfisterForm a') (a₀ • pfisterForm a')) := by
          have heq : c • Sum.elim (pfisterForm a') (a₀ • pfisterForm a') =
              Sum.elim (c • pfisterForm a') ((c * a₀) • pfisterForm a') := by
            ext s; cases s <;> simp [mul_assoc]
          rw [heq]
          exact QEquiv.sum (QEquiv.refl _) hxy_cancel
        exact (hsplit.symm.trans (hleft.trans (hmid.trans (hright.trans (hsplit.scale c))))).symm

/-- Pfister's pure-subform lemma: if `b₁ ≠ 0` is represented by the pure subform `φ'` of an
`(n + 1)`-fold Pfister form `φ`, then `φ ≅ ⟨1, b₁⟩ ⊗ χ` for an `n`-fold Pfister form `χ`. -/
private lemma pfister_pure_subform :
    ∀ {n : ℕ} {a : Fin (n + 1) → K} (_ha : ∀ i, a i ≠ 0) {b₁ : K} (_hb₁ : b₁ ≠ 0),
      Represents (pfisterPure a) b₁ →
      ∃ b : Fin n → K, (∀ i, b i ≠ 0) ∧ QEquiv (pfisterForm a) (pfisterForm (Fin.cons b₁ b))
  | 0, a, ha, b₁, hb₁, ⟨v, hv⟩ => by
    let s₁ : Fin 1 → Bool := fun _ => true
    have hs₁ : s₁ ≠ fun _ => false := by
      intro h; exact Bool.noConfusion (congrFun h 0)
    have huniq : ∀ s : {s : Fin 1 → Bool // s ≠ fun _ => false}, s = ⟨s₁, hs₁⟩ := by
      rintro ⟨s, hs⟩
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      cases h0 : s 0 with
      | true => exact h0
      | false =>
        exfalso; apply hs; ext j
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj; exact h0
    have hval : a 0 * (v ⟨s₁, hs₁⟩) ^ 2 = b₁ := by
      rw [← hv]
      simp only [evalDiag]
      rw [Finset.sum_eq_single ⟨s₁, hs₁⟩]
      · simp [pfisterPure, pfisterForm, s₁]
      · intro s _ hs; exact (hs (huniq s)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    let t := v ⟨s₁, hs₁⟩
    have ht : t ≠ 0 := by
      intro h0; rw [show v ⟨s₁, hs₁⟩ = 0 from h0, zero_pow two_ne_zero, mul_zero] at hval
      exact hb₁ hval.symm
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    let e : ((Fin 1 → Bool) → K) ≃ₗ[K] ((Fin 1 → Bool) → K) :=
      { toFun := fun w s => if s 0 then t⁻¹ * w s else w s
        invFun := fun w s => if s 0 then t * w s else w s
        map_add' := fun w₁ w₂ => by ext s; cases hs : s 0 <;> simp [hs] <;> ring
        map_smul' := fun r w => by ext s; cases hs : s 0 <;> simp [hs] <;> ring
        left_inv := fun w => by ext s; cases hs : s 0 <;> simp [hs, ht]
        right_inv := fun w => by ext s; cases hs : s 0 <;> simp [hs, ht] }
    refine ⟨e, fun w => ?_⟩
    simp only [evalDiag]
    refine Finset.sum_congr rfl fun s _ => ?_
    cases hs : s 0 with
    | false =>
      simp [e, hs, pfisterForm]
    | true =>
      simp only [e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hs, ↓reduceIte,
        pfisterForm, Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
        Fin.cons_zero]
      rw [← hval]
      change a 0 * t ^ 2 * (t⁻¹ * w s) ^ 2 = a 0 * w s ^ 2
      field_simp [ht]
  | n + 1, a, ha, b₁, hb₁, hrep => by
    let a₀ := a 0
    let a' : Fin (n + 1) → K := Fin.tail a
    have ha₀ : a₀ ≠ 0 := ha 0
    have ha' : ∀ i, a' i ≠ 0 := fun i => ha i.succ
    have haeq : Fin.cons a₀ a' = a := Fin.cons_self_tail a
    -- Split `pfisterPure a ≅ pfisterPure a' ⊕ (a₀ • pfisterForm a')`
    let σp : {s : Fin (n + 1) → Bool // s ≠ fun _ => false} ⊕ (Fin (n + 1) → Bool) ≃
        {s : Fin (n + 2) → Bool // s ≠ fun _ => false} :=
      { toFun := Sum.elim
          (fun s => ⟨Fin.cons false s.1, fun h => s.2 (by
            ext i; simpa using congrFun h i.succ)⟩)
          (fun s => ⟨Fin.cons true s, fun h => Bool.noConfusion (congrFun h 0)⟩)
        invFun := fun s =>
          if h0 : s.1 0 then Sum.inr (Fin.tail s.1)
          else Sum.inl ⟨Fin.tail s.1, fun ht => s.2 (by
            ext i; refine Fin.cases ?_ ?_ i
            · simp [h0]
            · intro j; exact congrFun ht j)⟩
        left_inv := fun x => by
          cases x with
          | inl s => simp [Fin.tail_cons]
          | inr s => simp [Fin.tail_cons]
        right_inv := fun s => by
          cases h0 : s.1 0 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceDIte, Sum.elim_inl]
            ext i; refine Fin.cases ?_ ?_ i <;> simp [h0, Fin.tail]
          | true =>
            simp only [↓reduceDIte, Sum.elim_inr]
            ext i; refine Fin.cases ?_ ?_ i <;> simp [h0, Fin.tail] }
    have hcomp_p : pfisterPure a ∘ σp = Sum.elim (pfisterPure a') (a₀ • pfisterForm a') := by
      ext x
      cases x with
      | inl s =>
        simp [σp, pfisterPure, pfisterForm, ← haeq, Fin.prod_univ_succ]
      | inr s =>
        simp [σp, pfisterPure, pfisterForm, ← haeq, Fin.prod_univ_succ]
    have hpure_eq : QEquiv (Sum.elim (pfisterPure a') (a₀ • pfisterForm a')) (pfisterPure a) := by
      rw [← hcomp_p]; exact QEquiv.reindex _ σp
    obtain ⟨w, hw⟩ := hpure_eq.represents_iff.mpr hrep
    rw [evalDiag_sumElim, evalDiag_scale] at hw
    let u := evalDiag (pfisterPure a') (fun s => w (Sum.inl s))
    let v := evalDiag (pfisterForm a') (fun s => w (Sum.inr s))
    have huv : u + a₀ * v = b₁ := hw
    have hurep : Represents (pfisterPure a') u := ⟨_, rfl⟩
    have hvrep : Represents (pfisterForm a') v := ⟨_, rfl⟩
    have hsplit : QEquiv (Sum.elim (pfisterForm a') (a₀ • pfisterForm a')) (pfisterForm a) := by
      rw [← haeq]; exact pfisterForm_cons_equiv a₀ a'
    by_cases hu0 : u = 0
    · have hv0 : v ≠ 0 := by
        intro hv; rw [hu0, hv, mul_zero, add_zero] at huv; exact hb₁ huv.symm
      have hb1eq : b₁ = a₀ * v := by rw [hu0, zero_add] at huv; exact huv.symm
      have hvq : QEquiv (v • pfisterForm a') (pfisterForm a') :=
        pfister_multiplicative ha' hv0 hvrep
      refine ⟨a', ha', ?_⟩
      have hscale : QEquiv (a₀ • pfisterForm a') (b₁ • pfisterForm a') := by
        have heq : b₁ • pfisterForm a' = a₀ • (v • pfisterForm a') := by
          ext s; simp [hb1eq, mul_assoc]
        rw [heq]; exact hvq.symm.scale a₀
      exact hsplit.symm.trans ((QEquiv.sum (QEquiv.refl _) hscale).trans
        (pfisterForm_cons_equiv b₁ a'))
    · by_cases hv0 : v = 0
      · have hub : u = b₁ := by rw [hv0, mul_zero, add_zero] at huv; exact huv
        obtain ⟨c, hc, hcq⟩ := pfister_pure_subform ha' hb₁ (hub ▸ hurep)
        refine ⟨Fin.cons a₀ c, Fin.forall_fin_succ.mpr ⟨ha₀, hc⟩, ?_⟩
        exact hsplit.symm.trans ((QEquiv.sum hcq (hcq.scale a₀)).trans
          ((pfisterForm_cons_equiv a₀ (Fin.cons b₁ c)).trans
            (pfisterForm_swap_first_two a₀ b₁ c)))
      · -- Both `u ≠ 0` and `v ≠ 0`
        obtain ⟨c, hc, hcq⟩ := pfister_pure_subform ha' hu0 hurep
        have hvq : QEquiv (v • pfisterForm a') (pfisterForm a') :=
          pfister_multiplicative ha' hv0 hvrep
        let d := a₀ * v
        have hd : d ≠ 0 := mul_ne_zero ha₀ hv0
        have hud : u * d ≠ 0 := mul_ne_zero hu0 hd
        refine ⟨Fin.cons (u * d) c, Fin.forall_fin_succ.mpr ⟨hud, hc⟩, ?_⟩
        -- `pfisterForm a ≅ pfisterForm (Fin.cons u c) ⊕ d • pfisterForm (Fin.cons u c)`
        have hstep1 : QEquiv (pfisterForm a)
            (Sum.elim (pfisterForm (Fin.cons u c)) (d • pfisterForm (Fin.cons u c))) := by
          have hd_eq : QEquiv (a₀ • pfisterForm a') (d • pfisterForm (Fin.cons u c)) := by
            have heq : d • pfisterForm a' = a₀ • (v • pfisterForm a') := by
              ext s; simp [d, mul_assoc]
            exact ((hvq.symm.scale a₀).trans (by rw [← heq]; exact hcq.scale d))
          exact hsplit.symm.trans (QEquiv.sum hcq hd_eq)
        -- Express both sides as `4`-fold tensor over `pfisterForm c`
        let f₁ : Fin 4 → K := ![1, u, d, u * d]
        let f₂ : Fin 4 → K := ![1, b₁, u * d, b₁ * (u * d)]
        have hf12 : QEquiv f₁ f₂ := by
          -- Swap middle two entries `u, d` via `binary_equiv` into `b₁, u * d * b₁`
          have hbin : QEquiv (fun x : Bool => if x then d else u)
              (fun x : Bool => if x then u * d * b₁ else b₁) := by
            simpa [d, huv] using binary_equiv (a := u) (b := d) (by rwa [show u + d = b₁ from huv])
          let σ₁ : Bool ⊕ Bool ≃ Fin 4 :=
            { toFun := Sum.elim (fun x => if x then 3 else 0) (fun x => if x then 2 else 1)
              invFun := fun i => match i with
                | ⟨0, _⟩ => Sum.inl false
                | ⟨1, _⟩ => Sum.inr false
                | ⟨2, _⟩ => Sum.inr true
                | ⟨3, _⟩ => Sum.inl true
              left_inv := fun s => by cases s with | inl b => cases b <;> rfl | inr b => cases b <;> rfl
              right_inv := fun i => by fin_cases i <;> rfl }
          let σ₂ : Bool ⊕ Bool ≃ Fin 4 :=
            { toFun := Sum.elim (fun x => if x then 2 else 0) (fun x => if x then 3 else 1)
              invFun := fun i => match i with
                | ⟨0, _⟩ => Sum.inl false
                | ⟨1, _⟩ => Sum.inr false
                | ⟨2, _⟩ => Sum.inl true
                | ⟨3, _⟩ => Sum.inr true
              left_inv := fun s => by cases s with | inl b => cases b <;> rfl | inr b => cases b <;> rfl
              right_inv := fun i => by fin_cases i <;> rfl }
          have hc1 : f₁ ∘ σ₁ = Sum.elim (fun x : Bool => if x then u * d else 1)
              (fun x : Bool => if x then d else u) := by
            ext s; cases s with | inl b => cases b <;> rfl | inr b => cases b <;> rfl
          have hc2 : f₂ ∘ σ₂ = Sum.elim (fun x : Bool => if x then u * d else 1)
              (fun x : Bool => if x then u * d * b₁ else b₁) := by
            ext s; cases s with
            | inl b => cases b <;> rfl
            | inr b => cases b <;> simp [f₂, σ₂, mul_comm]
          have h1 := QEquiv.reindex f₁ σ₁
          have h2 := QEquiv.reindex f₂ σ₂
          rw [hc1] at h1; rw [hc2] at h2
          exact h1.symm.trans ((QEquiv.sum (QEquiv.refl _) hbin).trans h2)
        have hten := hf12.tensor_right (pfisterForm c)
        -- Identify `f₁ ⊗ pfisterForm c` with `pfisterForm (Fin.cons u c) ⊕ d • pfisterForm (Fin.cons u c)`
        let τ₁ : (Fin (n + 1) → Bool) ⊕ (Fin (n + 1) → Bool) ≃ Fin 4 × (Fin n → Bool) :=
          { toFun := Sum.elim
              (fun s => (if s 0 then 1 else 0, Fin.tail s))
              (fun s => (if s 0 then 3 else 2, Fin.tail s))
            invFun := fun p => match p.1 with
              | ⟨0, _⟩ => Sum.inl (Fin.cons false p.2)
              | ⟨1, _⟩ => Sum.inl (Fin.cons true p.2)
              | ⟨2, _⟩ => Sum.inr (Fin.cons false p.2)
              | ⟨3, _⟩ => Sum.inr (Fin.cons true p.2)
            left_inv := fun x => by
              cases x with
              | inl s =>
                cases h0 : s 0 <;> simp only [Sum.elim_inl, h0, ↓reduceIte, Bool.false_eq_true]
                · congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp [h0, Fin.tail]
                · congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp [h0, Fin.tail]
              | inr s =>
                cases h0 : s 0 <;> simp only [Sum.elim_inr, h0, ↓reduceIte, Bool.false_eq_true]
                · congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp [h0, Fin.tail]
                · congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp [h0, Fin.tail]
            right_inv := fun ⟨i, s⟩ => by
              fin_cases i <;> simp [Fin.tail_cons] }
        have hτ₁ : (fun p : Fin 4 × (Fin n → Bool) => f₁ p.1 * pfisterForm c p.2) ∘ τ₁ =
            Sum.elim (pfisterForm (Fin.cons u c)) (d • pfisterForm (Fin.cons u c)) := by
          ext x
          cases x with
          | inl s =>
            cases h0 : s 0 <;>
              simp [τ₁, f₁, pfisterForm, Fin.prod_univ_succ, h0, Fin.tail]
          | inr s =>
            cases h0 : s 0 <;>
              simp [τ₁, f₁, pfisterForm, Fin.prod_univ_succ, h0, Fin.tail] <;> ring
        -- Identify `f₂ ⊗ pfisterForm c` with `pfisterForm (Fin.cons b₁ (Fin.cons (u * d) c))`
        let τ₂ : (Fin (n + 2) → Bool) ≃ Fin 4 × (Fin n → Bool) :=
          { toFun := fun s =>
              (if s 0 then (if s 1 then 3 else 1) else (if s 1 then 2 else 0),
                Fin.tail (Fin.tail s))
            invFun := fun p => match p.1 with
              | ⟨0, _⟩ => Fin.cons false (Fin.cons false p.2)
              | ⟨1, _⟩ => Fin.cons true (Fin.cons false p.2)
              | ⟨2, _⟩ => Fin.cons false (Fin.cons true p.2)
              | ⟨3, _⟩ => Fin.cons true (Fin.cons true p.2)
            left_inv := fun s => by
              cases h0 : s 0 <;> cases h1 : s 1 <;>
                simp only [h0, h1, ↓reduceIte, Bool.false_eq_true]
              · ext i; refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i <;>
                  simp [h0, h1, Fin.tail]
              · ext i; refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i <;>
                  simp [h0, h1, Fin.tail]
              · ext i; refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i <;>
                  simp [h0, h1, Fin.tail]
              · ext i; refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i <;>
                  simp [h0, h1, Fin.tail]
            right_inv := fun ⟨i, s⟩ => by
              fin_cases i <;> simp [Fin.tail_cons] }
        have hτ₂ : (fun p : Fin 4 × (Fin n → Bool) => f₂ p.1 * pfisterForm c p.2) ∘ τ₂ =
            pfisterForm (Fin.cons b₁ (Fin.cons (u * d) c)) := by
          ext s
          simp only [Function.comp_apply, pfisterForm, Fin.prod_univ_succ, Fin.cons_zero,
            Fin.cons_succ]
          cases h0 : s 0 <;> cases h1 : s 1 <;>
            simp [τ₂, f₂, h0, h1, Fin.tail] <;> ring
        have hL := QEquiv.reindex (fun p : Fin 4 × (Fin n → Bool) => f₁ p.1 * pfisterForm c p.2) τ₁
        have hR := QEquiv.reindex (fun p : Fin 4 × (Fin n → Bool) => f₂ p.1 * pfisterForm c p.2) τ₂
        rw [hτ₁] at hL; rw [hτ₂] at hR
        exact hstep1.trans (hL.trans (hten.trans hR.symm))

end QuadForms

/- ## Section 2: Pfister's Theorem 2 (1971) -/

section PfisterTheorem2

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

/-- Pfister (1971, Theorem 2): if `K` is formally real, `L = K(I)` (`I^2 = -1`) makes every
`(2 ^ n + 1)`-dimensional diagonal form isotropic, then every `n`-fold Pfister form over `K`
represents every nonzero sum of `k` squares in `K`. -/
private theorem pfister_theorem_2 (n : ℕ)
    (hreal : ∀ (m : ℕ) (v : Fin m → K), (∑ i, v i ^ 2) = 0 → ∀ i, v i = 0)
    (ι : K →+* L) (I : L) (hI : I ^ 2 = -1)
    (hspan : ∀ z : L, ∃ x y : K, z = ι x + I * ι y)
    (hindep : ∀ x y : K, ι x + I * ι y = 0 → x = 0 ∧ y = 0)
    (hiso : ∀ d : Fin (2 ^ n + 1) → L, Isotropic d) :
    ∀ (k : ℕ) (a : Fin n → K), (∀ i, a i ≠ 0) →
      ∀ b : K, b ≠ 0 → IsSumSqOfLength k b → Represents (pfisterForm a) b := by
  have h1_add_sq_ne : ∀ x : K, 1 + x ^ 2 ≠ 0 := by
    intro x h0
    have hsum : (∑ i : Fin 2, (![1, x] i) ^ 2) = 0 := by
      simp [Fin.sum_univ_two, h0]
    have := hreal 2 ![1, x] hsum 0
    simp at this
  -- Part (a): `k = 2` (and `k = 1`)
  have hbase1 : ∀ (a : Fin n → K), (∀ i, a i ≠ 0) →
      ∀ b : K, b ≠ 0 → IsSumSqOfLength 1 b → Represents (pfisterForm a) b := by
    intro a _ b _ ⟨f, hf⟩
    simp only [Fin.sum_univ_one] at hf
    obtain ⟨v, hv⟩ := pfisterForm_represents_one a
    refine ⟨f 0 • v, ?_⟩
    rw [evalDiag_smul, hv, mul_one, hf, sq]
  have hbase2 : ∀ (a : Fin n → K), (∀ i, a i ≠ 0) →
      ∀ b : K, b ≠ 0 → IsSumSqOfLength 2 b → Represents (pfisterForm a) b := by
    intro a ha b hb ⟨f, hf⟩
    simp only [Fin.sum_univ_two] at hf
    let b₁ := f 0
    let b₂ := f 1
    have hbeq : b = b₁ ^ 2 + b₂ ^ 2 := by simpa [b₁, b₂, sq] using hf
    by_cases hb₂ : b₂ = 0
    · exact hbase1 a ha b hb ⟨fun _ => b₁, by simp [hbeq, hb₂, sq]⟩
    by_cases hφ_iso : Isotropic (pfisterForm a)
    · exact universal_of_isotropic (pfisterForm_nondeg ha) hφ_iso b
    -- Over `L = K(I)`, `ι ∘ pfisterForm a` represents `β = ι b₁ + I * ι b₂`
    let β : L := ι b₁ + I * ι b₂
    have hrepL : Represents (ι ∘ pfisterForm a) β := by
      by_cases hφL : Isotropic (ι ∘ pfisterForm a)
      · exact universal_of_isotropic (fun s => by simp [pfisterForm_nondeg ha s]) hφL β
      · apply represents_of_anisotropic_add hφL
        let e : (Fin n → Bool) ⊕ Unit ≃ Fin (2 ^ n + 1) :=
          (Equiv.sumCongr (Fintype.equivFinOfCardEq (by simp)) (Equiv.refl Unit)).trans
            (Equiv.sumCongr (Equiv.refl _) (Equiv.equivPUnit (Fin 1)).symm |>.trans
              finSumFinEquiv)
        have htr : QEquiv (Sum.elim (ι ∘ pfisterForm a) (fun _ : Unit => -β))
            ((Sum.elim (ι ∘ pfisterForm a) (fun _ : Unit => -β)) ∘ e.symm) :=
          (QEquiv.reindex _ e.symm).symm
        exact htr.isotropic_iff.mpr (hiso _)
    obtain ⟨w, hw⟩ := hrepL
    -- Express each `w s` in the `{1, β}` basis of `L` over `K`
    have hβ_basis : ∀ z : L, ∃ u v : K, z = ι u + β * ι v := by
      intro z
      obtain ⟨x, y, rfl⟩ := hspan z
      refine ⟨x - b₁ * b₂⁻¹ * y, b₂⁻¹ * y, ?_⟩
      simp only [β, map_sub, map_mul, map_inv₀]
      have hb₂L : ι b₂ ≠ 0 := by simp [hb₂]
      field_simp [hb₂L]
      ring
    choose u v huv using fun s => hβ_basis (w s)
    -- `β ^ 2 = ι (2 * b₁) * β - ι b`
    have hβsq : β ^ 2 = ι (2 * b₁) * β - ι b := by
      simp only [β, hbeq, map_add, map_mul, map_ofNat, map_pow]
      calc (ι b₁ + I * ι b₂) ^ 2
          = ι b₁ ^ 2 + 2 * ι b₁ * (I * ι b₂) + I ^ 2 * ι b₂ ^ 2 := by ring
        _ = ι b₁ ^ 2 + 2 * ι b₁ * (I * ι b₂) + (-1) * ι b₂ ^ 2 := by rw [hI]
        _ = 2 * ι b₁ * (ι b₁ + I * ι b₂) - (ι b₁ ^ 2 + ι b₂ ^ 2) := by ring
    -- Expand `evalDiag (ι ∘ pfisterForm a) w = β`
    have hexpand : ι (evalDiag (pfisterForm a) u - b * evalDiag (pfisterForm a) v) +
        β * ι (2 * bilinDiag (pfisterForm a) u v + 2 * b₁ * evalDiag (pfisterForm a) v - 1) = 0 := by
      have hcalc : evalDiag (ι ∘ pfisterForm a) w =
          ι (evalDiag (pfisterForm a) u - b * evalDiag (pfisterForm a) v) +
          β * ι (2 * bilinDiag (pfisterForm a) u v + 2 * b₁ * evalDiag (pfisterForm a) v) := by
        simp only [evalDiag, bilinDiag, Function.comp_apply, map_sub, map_add, map_mul,
          map_ofNat, map_sum, map_pow, mul_add, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [huv s]
        calc ι (pfisterForm a s) * (ι (u s) + β * ι (v s)) ^ 2
            = ι (pfisterForm a s) * ι (u s) ^ 2 +
              2 * ι (pfisterForm a s) * ι (u s) * ι (v s) * β +
              ι (pfisterForm a s) * ι (v s) ^ 2 * β ^ 2 := by ring
          _ = ι (pfisterForm a s) * ι (u s) ^ 2 +
              2 * ι (pfisterForm a s) * ι (u s) * ι (v s) * β +
              ι (pfisterForm a s) * ι (v s) ^ 2 * (ι (2 * b₁) * β - ι b) := by rw [hβsq]
          _ = (ι (pfisterForm a s) * ι (u s) ^ 2 - ι b * (ι (pfisterForm a s) * ι (v s) ^ 2)) +
              (β * (2 * (ι (pfisterForm a s) * ι (u s) * ι (v s))) +
              β * (2 * ι b₁ * (ι (pfisterForm a s) * ι (v s) ^ 2))) := by
                simp only [map_mul, map_ofNat]; ring
      have h1 : ι (evalDiag (pfisterForm a) u - b * evalDiag (pfisterForm a) v) +
          β * ι (2 * bilinDiag (pfisterForm a) u v + 2 * b₁ * evalDiag (pfisterForm a) v) = β := by
        rw [← hcalc, hw]
      have h2 : ι (2 * bilinDiag (pfisterForm a) u v + 2 * b₁ * evalDiag (pfisterForm a) v - 1) =
          ι (2 * bilinDiag (pfisterForm a) u v + 2 * b₁ * evalDiag (pfisterForm a) v) - 1 := by
        rw [map_sub, map_one]
      rw [h2]
      linear_combination h1
    -- `{1, β}` is `K`-linearly independent since `b₂ ≠ 0`
    have hβ_indep : ∀ r t : K, ι r + β * ι t = 0 → r = 0 ∧ t = 0 := by
      intro r t hrt
      have hrt' : ι (r + b₁ * t) + I * ι (b₂ * t) = 0 := by
        simp only [map_add, map_mul]
        linear_combination hrt
      obtain ⟨h1, h2⟩ := hindep _ _ hrt'
      have ht0 : t = 0 := (mul_eq_zero.mp h2).resolve_left hb₂
      exact ⟨by simpa [ht0] using h1, ht0⟩
    have hrel := (hβ_indep _ _ hexpand).1
    have hrel' : evalDiag (pfisterForm a) u = b * evalDiag (pfisterForm a) v := sub_eq_zero.mp hrel
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h2 := (hβ_indep _ _ hexpand).2
      have hb0 : bilinDiag (pfisterForm a) u v = 0 := by simp [bilinDiag, hv0]
      have he0 : evalDiag (pfisterForm a) v = 0 := by simp [evalDiag, hv0]
      rw [hb0, he0] at h2
      norm_num at h2
    have hφv_ne : evalDiag (pfisterForm a) v ≠ 0 := fun h0 => hφ_iso ⟨v, hv_ne, h0⟩
    have hmult : QEquiv (evalDiag (pfisterForm a) v • pfisterForm a) (pfisterForm a) :=
      pfister_multiplicative ha hφv_ne ⟨v, rfl⟩
    have hrep_u : Represents (evalDiag (pfisterForm a) v • pfisterForm a)
        (evalDiag (pfisterForm a) u) := hmult.represents_iff.mpr ⟨u, rfl⟩
    obtain ⟨z, hz⟩ := hrep_u
    rw [evalDiag_scale, hrel'] at hz
    exact ⟨z, mul_left_cancel₀ hφv_ne (by linear_combination hz)⟩
  -- Part (b): induction on `k`
  intro k
  induction k with
  | zero =>
    intro a _ b hb ⟨f, hf⟩
    simp at hf
    exact (hb hf).elim
  | succ k ih =>
    intro a ha c hc ⟨f, hf⟩
    rcases k with _ | _ | k'
    · exact hbase1 a ha c hc ⟨f, hf⟩
    · exact hbase2 a ha c hc ⟨f, hf⟩
    · -- `k + 1 = k' + 3 ≥ 3`, so `k' + 2 ≥ 2`
      by_cases hφ_iso : Isotropic (pfisterForm a)
      · exact universal_of_isotropic (pfisterForm_nondeg ha) hφ_iso c
      rw [Fin.sum_univ_succ] at hf
      by_cases hf0 : f 0 = 0
      · rw [hf0, mul_zero, zero_add] at hf
        exact ih a ha c hc ⟨fun i => f i.succ, hf⟩
      -- Scale by `(f 0)⁻¹` so `c' = 1 + b` where `b` is a sum of `k' + 2` squares
      let c' := (f 0)⁻¹ ^ 2 * c
      let g : Fin (k' + 2) → K := fun i => (f 0)⁻¹ * f i.succ
      let b := ∑ i : Fin (k' + 2), g i * g i
      have hc'eq : c' = 1 + b := by
        simp only [c', b, g, hf, mul_add, Finset.mul_sum]
        have h1 : (f 0)⁻¹ ^ 2 * (f 0 * f 0) = 1 := by field_simp [hf0]
        rw [h1]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      have hc'ne : c' ≠ 0 := mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hf0)) hc
      have hscale_back : Represents (pfisterForm a) c' → Represents (pfisterForm a) c := by
        rintro ⟨v, hv⟩
        refine ⟨f 0 • v, ?_⟩
        rw [evalDiag_smul, hv]
        dsimp only [c']
        field_simp [hf0]
      apply hscale_back
      by_cases hb0 : b = 0
      · rw [hc'eq, hb0, add_zero]
        exact pfisterForm_represents_one a
      -- By IH, `pfisterForm a` represents `b`
      have hrep_b : Represents (pfisterForm a) b := ih a ha b hb0 ⟨g, rfl⟩
      obtain ⟨w, hw⟩ := (pfisterForm_split_pure a).represents_iff.mpr hrep_b
      rw [evalDiag_sumElim] at hw
      simp only [evalDiag, Finset.univ_unique, Finset.sum_singleton, one_mul] at hw
      let b₀ := w (Sum.inl ())
      let b₂ := evalDiag (pfisterPure a) (fun s => w (Sum.inr s))
      have hbeq : b₀ ^ 2 + b₂ = b := hw
      by_cases hb₂ : b₂ = 0
      · have hc'2 : IsSumSqOfLength 2 c' :=
          ⟨![1, b₀], by simp [Fin.sum_univ_two, hc'eq, ← hbeq, hb₂, sq]⟩
        exact hbase2 a ha c' hc'ne hc'2
      -- Consider `ψ = pfisterForm (Fin.cons (-c') a)` of fold `n + 1`
      have hψ_ha : ∀ i : Fin (n + 1), (Fin.cons (-c') a : Fin (n + 1) → K) i ≠ 0 := by
        intro i
        refine Fin.cases ?_ ?_ i
        · simpa using neg_ne_zero.mpr hc'ne
        · intro j; simpa using ha j
      -- Show `pfisterPure (Fin.cons (-c') a)` represents `b₂ - c' = -(1 + b₀ ^ 2)`
      have hpure_rep : Represents (pfisterPure (Fin.cons (-c') a)) (-(1 + b₀ ^ 2)) := by
        let v : {s : Fin (n + 1) → Bool // s ≠ fun _ => false} → K := fun s =>
          if h0 : s.1 0 then
            if Fin.tail s.1 = fun _ => false then 1 else 0
          else
            w (Sum.inr ⟨Fin.tail s.1, fun ht => s.2 (by
              ext i; refine Fin.cases ?_ ?_ i
              · simp [h0]
              · intro j; exact congrFun ht j)⟩)
        refine ⟨v, ?_⟩
        -- Split the sum over `s.1 0 = false` and `s.1 0 = true`
        let σp : {s : Fin n → Bool // s ≠ fun _ => false} ⊕ (Fin n → Bool) ≃
            {s : Fin (n + 1) → Bool // s ≠ fun _ => false} :=
          { toFun := Sum.elim
              (fun s => ⟨Fin.cons false s.1, fun h => s.2 (by
                ext i; simpa using congrFun h i.succ)⟩)
              (fun s => ⟨Fin.cons true s, fun h => Bool.noConfusion (congrFun h 0)⟩)
            invFun := fun s =>
              if h0 : s.1 0 then Sum.inr (Fin.tail s.1)
              else Sum.inl ⟨Fin.tail s.1, fun ht => s.2 (by
                ext i; refine Fin.cases ?_ ?_ i
                · simp [h0]
                · intro j; exact congrFun ht j)⟩
            left_inv := fun x => by
              cases x with
              | inl s => simp [Fin.tail_cons]
              | inr s => simp [Fin.tail_cons]
            right_inv := fun s => by
              cases h0 : s.1 0 with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceDIte, Sum.elim_inl]
                ext i; refine Fin.cases ?_ ?_ i <;> simp [h0, Fin.tail]
              | true =>
                simp only [↓reduceDIte, Sum.elim_inr]
                ext i; refine Fin.cases ?_ ?_ i <;> simp [h0, Fin.tail] }
        rw [evalDiag, ← Equiv.sum_comp σp, Fintype.sum_sum_type]
        have hleft : ∑ s : {s : Fin n → Bool // s ≠ fun _ => false},
            pfisterPure (Fin.cons (-c') a) (σp (Sum.inl s)) * (v (σp (Sum.inl s))) ^ 2 = b₂ := by
          dsimp only [b₂, evalDiag]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp [σp, v, pfisterPure, pfisterForm, Fin.prod_univ_succ, Fin.tail_cons]
        have hright : ∑ s : Fin n → Bool,
            pfisterPure (Fin.cons (-c') a) (σp (Sum.inr s)) * (v (σp (Sum.inr s))) ^ 2 = -c' := by
          rw [Finset.sum_eq_single (fun _ : Fin n => false)]
          · simp [σp, v, pfisterPure, pfisterForm, Fin.prod_univ_succ, Fin.tail_cons]
          · intro s _ hs
            simp [σp, v, Fin.tail_cons, hs]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hleft, hright]
        linear_combination hbeq - hc'eq
      -- Apply Pfister's pure-subform lemma to `ψ = pfisterForm (Fin.cons (-c') a)`!
      have hneg_ne : -(1 + b₀ ^ 2) ≠ 0 := neg_ne_zero.mpr (h1_add_sq_ne b₀)
      obtain ⟨d, hd, hψ_eq⟩ := pfister_pure_subform hψ_ha hneg_ne hpure_rep
      -- Apply `k = 2` to `χ = pfisterForm d` and `1 + b₀ ^ 2`
      have hχ_rep : Represents (pfisterForm d) (1 + b₀ ^ 2) :=
        hbase2 d hd (1 + b₀ ^ 2) (h1_add_sq_ne b₀)
          ⟨![1, b₀], by simp [Fin.sum_univ_two, sq]⟩
      -- Hence `pfisterForm (Fin.cons (-(1 + b₀ ^ 2)) d)` is isotropic!
      have hχ_iso : Isotropic (pfisterForm (Fin.cons (-(1 + b₀ ^ 2)) d)) := by
        rw [← (pfisterForm_cons_equiv (-(1 + b₀ ^ 2)) d).isotropic_iff]
        obtain ⟨u₁, hu₁⟩ := hχ_rep
        obtain ⟨u₂, hu₂⟩ := pfisterForm_represents_one d
        refine ⟨Sum.elim u₁ u₂, ?_, ?_⟩
        · intro h0
          have hu₂0 : u₂ = 0 := funext fun s => congrFun h0 (Sum.inr s)
          rw [hu₂0] at hu₂
          simp [evalDiag] at hu₂
        · rw [evalDiag_sumElim, evalDiag_scale]
          simp only [Sum.elim_inl, Sum.elim_inr, hu₁, hu₂]
          ring
      -- Therefore `ψ = pfisterForm (Fin.cons (-c') a)` is isotropic!
      have hψ_iso : Isotropic (Sum.elim (pfisterForm a) ((-c') • pfisterForm a)) :=
        (pfisterForm_cons_equiv (-c') a).isotropic_iff.mpr (hψ_eq.isotropic_iff.mpr hχ_iso)
      obtain ⟨z, hz0, hz⟩ := hψ_iso
      rw [evalDiag_sumElim, evalDiag_scale] at hz
      let u_vec : (Fin n → Bool) → K := fun s => z (Sum.inl s)
      let v_vec : (Fin n → Bool) → K := fun s => z (Sum.inr s)
      have hrel : evalDiag (pfisterForm a) u_vec = c' * evalDiag (pfisterForm a) v_vec := by
        change evalDiag (pfisterForm a) u_vec + (-c') * evalDiag (pfisterForm a) v_vec = 0 at hz
        linear_combination hz
      have hv_ne : v_vec ≠ 0 := by
        intro hv0
        apply hφ_iso
        refine ⟨u_vec, ?_, ?_⟩
        · intro hu0
          apply hz0; ext s; cases s with
          | inl a => exact congrFun hu0 a
          | inr a => exact congrFun hv0 a
        · rw [hrel, show evalDiag (pfisterForm a) v_vec = 0 by simp [evalDiag, hv0], mul_zero]
      have hφv_ne : evalDiag (pfisterForm a) v_vec ≠ 0 := fun h0 => hφ_iso ⟨v_vec, hv_ne, h0⟩
      have hmult : QEquiv (evalDiag (pfisterForm a) v_vec • pfisterForm a) (pfisterForm a) :=
        pfister_multiplicative ha hφv_ne ⟨v_vec, rfl⟩
      obtain ⟨y, hy⟩ := hmult.represents_iff.mpr ⟨u_vec, rfl⟩
      rw [evalDiag_scale, hrel] at hy
      exact ⟨y, mul_left_cancel₀ hφv_ne (by linear_combination hy)⟩

end PfisterTheorem2

/- ## Section 3: Tsen-Lang `C_n` Theorem for `MvRatFunc (Fin n) ℂ` -/

section TsenLang

/-- A field `K` is `C_n` if every system of `r` homogeneous polynomials of degree `d ≥ 1`
in `m > r * d ^ n` variables has a nontrivial common zero in `K ^ m`. -/
def IsCiField (n : ℕ) (K : Type*) [Field K] : Prop :=
  ∀ (r m d : ℕ), 0 < d → r * d ^ n < m →
    ∀ P : Fin r → MvPolynomial (Fin m) K,
      (∀ j, (P j).IsHomogeneous d) →
      ∃ x : Fin m → K, x ≠ 0 ∧ ∀ j, MvPolynomial.eval x (P j) = 0

private lemma isCiField_transfer {n : ℕ} {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) (hK : IsCiField n K) : IsCiField n L := by
  intro r m d hd hrm P hP
  let Q : Fin r → MvPolynomial (Fin m) K := fun j => MvPolynomial.map e.symm (P j)
  have hQ : ∀ j, (Q j).IsHomogeneous d := fun j => (hP j).map e.symm.toRingHom
  obtain ⟨x, hx0, hx⟩ := hK r m d hd hrm Q hQ
  refine ⟨fun i => e (x i), ?_, ?_⟩
  · intro h0
    apply hx0; ext i
    exact e.injective (by simpa using congrFun h0 i)
  · intro j
    have hev : MvPolynomial.eval (fun i => e (x i)) (P j) = e (MvPolynomial.eval x (Q j)) := by
      have hcomp : (e.toRingHom.comp (MvPolynomial.eval x)).comp
          (MvPolynomial.map e.symm.toRingHom) = MvPolynomial.eval (fun i => e (x i)) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro i; simp
      exact (congrFun (congrArg DFunLike.coe hcomp) (P j)).symm
    rw [hev, hx j, map_zero]

/-- Base case `n = 0`: `ℂ` is `C_0` via Hilbert's Nullstellensatz and Krull's height theorem. -/
private lemma isCiField_zero_complex : IsCiField 0 ℂ := by
  intro r m d hd hrm P hP
  rw [pow_zero, mul_one] at hrm
  by_contra hnone
  push Not at hnone
  let S : Finset (MvPolynomial (Fin m) ℂ) := Finset.univ.image P
  let I : Ideal (MvPolynomial (Fin m) ℂ) := Ideal.span (S : Set (MvPolynomial (Fin m) ℂ))
  let m0 : Ideal (MvPolynomial (Fin m) ℂ) := MvPolynomial.vanishingIdeal ℂ ({0} : Set (Fin m → ℂ))
  have hm0_eq_ker : m0 = RingHom.ker (MvPolynomial.eval (0 : Fin m → ℂ)) := by
    ext p
    simp [m0, MvPolynomial.mem_vanishingIdeal_singleton_iff]
  have hm0_prime : m0.IsPrime := by
    rw [hm0_eq_ker]
    exact RingHom.ker_isPrime _
  have hzero_in_P : ∀ j, MvPolynomial.eval (0 : Fin m → ℂ) (P j) = 0 := by
    intro j
    have hcoeff0 : (P j).coeff 0 = 0 := by
      by_contra hne
      have hdeg := hP j hne
      simp at hdeg
      omega
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, hcoeff0]
  have hI_le : I ≤ m0 := by
    rw [Ideal.span_le]
    rintro p hp
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨j, _, rfl⟩
    change P j ∈ m0
    rw [hm0_eq_ker, RingHom.mem_ker]
    exact hzero_in_P j
  have hzeroLocus : MvPolynomial.zeroLocus ℂ I = ({0} : Set (Fin m → ℂ)) := by
    ext x
    simp only [Set.mem_singleton_iff, MvPolynomial.mem_zeroLocus_iff]
    constructor
    · intro hx
      by_contra hx0
      obtain ⟨j, hj⟩ := hnone x hx0
      exact hj (hx (P j) (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem P (Finset.mem_univ j)))))
    · rintro rfl p hp
      have := hI_le hp
      rw [hm0_eq_ker, RingHom.mem_ker] at this
      exact this
  have hrad : I.radical = m0 := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I, hzeroLocus]
  have hm0_min : m0 ∈ I.minimalPrimes := by
    refine ⟨⟨hm0_prime, hI_le⟩, fun Q hQ hQm => ?_⟩
    have hQrad : I.radical ≤ Q := by
      have := Ideal.radical_mono hQ.2
      rwa [hQ.1.radical] at this
    rwa [hrad] at hQrad
  have hheight_le : m0.height ≤ (r : ℕ∞) := by
    have h1 : m0.height ≤ (S.card : ℕ∞) :=
      Ideal.height_le_card_of_mem_minimalPrimes_span_finset hm0_min
    have h2 : S.card ≤ r := by
      calc S.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
        _ = r := Fintype.card_fin r
    exact h1.trans (Nat.cast_le.mpr h2)
  -- Lower bound `m ≤ m0.height` via the strict chain of `m + 1` prime ideals `Q 0 < ... < Q m = m0`
  let φ : Fin (m + 1) → MvPolynomial (Fin m) ℂ →+* MvPolynomial (Fin m) ℂ :=
    fun k => MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin m => if i.val < k.val then 0 else MvPolynomial.X i)
  let Q : Fin (m + 1) → Ideal (MvPolynomial (Fin m) ℂ) := fun k => RingHom.ker (φ k)
  have hQ_prime : ∀ k, (Q k).IsPrime := fun k => RingHom.ker_isPrime (φ k)
  have hQ_step : ∀ k : Fin m, Q k.castSucc < Q k.succ := by
    intro k
    refine lt_of_le_of_ne ?_ ?_
    · intro p hp
      rw [RingHom.mem_ker] at hp ⊢
      -- `φ k.succ = (eval₂Hom C (fun i => if i = k then 0 else X i)).comp (φ k.castSucc)`
      let ψ : MvPolynomial (Fin m) ℂ →+* MvPolynomial (Fin m) ℂ :=
        MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin m => if i = k then 0 else MvPolynomial.X i)
      have hcomp : φ k.succ = ψ.comp (φ k.castSucc) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [φ, ψ]
        · intro i
          simp only [RingHom.comp_apply, φ, ψ, MvPolynomial.eval₂Hom_X']
          by_cases hlt : i.val < k.val
          · have hlt' : i.val < k.val + 1 := by omega
            simp [hlt, hlt']
          · by_cases heq : i = k
            · subst heq; simp
            · have hne : i.val ≠ k.val := fun h => heq (Fin.ext h)
              have hlt' : ¬ (i.val < k.val + 1) := by omega
              simp [hlt, hlt', heq]
      rw [hcomp, RingHom.comp_apply, hp, map_zero]
    · intro heq
      have hmem : MvPolynomial.X k ∈ Q k.succ := by
        simp [Q, φ]
      rw [← heq] at hmem
      have hx0 : (MvPolynomial.X k : MvPolynomial (Fin m) ℂ) = 0 := by
        simpa [Q, φ] using hmem
      exact MvPolynomial.X_ne_zero k hx0
  have hQ_height : ∀ (j : ℕ) (hj : j ≤ m), (j : ℕ∞) ≤ (Q ⟨j, Nat.lt_succ_of_le hj⟩).height := by
    intro j
    induction j with
    | zero => intro _; exact bot_le
    | succ j ih =>
      intro hj
      have hj' : j ≤ m := Nat.le_of_succ_le hj
      haveI : (Q ⟨j, Nat.lt_succ_of_le hj'⟩).IsPrime := hQ_prime _
      haveI : (Q ⟨j + 1, Nat.lt_succ_of_le hj⟩).IsPrime := hQ_prime _
      have hlt : Q ⟨j, Nat.lt_succ_of_le hj'⟩ < Q ⟨j + 1, Nat.lt_succ_of_le hj⟩ :=
        hQ_step ⟨j, hj⟩
      have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
      have h2 := ih hj'
      calc ((j + 1 : ℕ) : ℕ∞) = (j : ℕ∞) + 1 := by push_cast; rfl
        _ ≤ (Q ⟨j, Nat.lt_succ_of_le hj'⟩).height + 1 := add_le_add_left h2 1
        _ ≤ (Q ⟨j + 1, Nat.lt_succ_of_le hj⟩).height := h1
  have hQ_last : Q (Fin.last m) = m0 := by
    ext p
    rw [hm0_eq_ker, RingHom.mem_ker, RingHom.mem_ker]
    have hφlast : φ (Fin.last m) p = MvPolynomial.C (MvPolynomial.eval (0 : Fin m → ℂ) p) := by
      have heq : φ (Fin.last m) = MvPolynomial.C.comp (MvPolynomial.eval (0 : Fin m → ℂ)) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [φ]
        · intro i; simp [φ, i.isLt]
      exact congrFun (congrArg DFunLike.coe heq) p
    rw [hφlast]
    exact MvPolynomial.C_eq_zero
  have hm_le : (m : ℕ∞) ≤ m0.height := by
    rw [← hQ_last]
    exact hQ_height m le_rfl
  have hmr : (m : ℕ∞) ≤ (r : ℕ∞) := hm_le.trans hheight_le
  have hmr' : m ≤ r := Nat.cast_le.mp hmr
  omega

/-- Helper: clear denominators of finitely many polynomials in `MvPolynomial (Fin m) (RatFunc K)`. -/
private lemma clear_denom_ratFunc {K : Type*} [Field K] {r m : ℕ}
    (P : Fin r → MvPolynomial (Fin m) (RatFunc K)) :
    ∃ (den : K[X]) (Q : Fin r → MvPolynomial (Fin m) K[X]),
      den ≠ 0 ∧
      ∀ j μ, algebraMap K[X] (RatFunc K) ((Q j).coeff μ) =
        algebraMap K[X] (RatFunc K) den * (P j).coeff μ := by
  let supp : Finset (Fin r × (Fin m →₀ ℕ)) :=
    Finset.univ.biUnion fun j => (P j).support.image fun μ => (j, μ)
  have hrep : ∀ p : Fin r × (Fin m →₀ ℕ), ∃ (num : K[X]) (d : nonZeroDivisors K[X]),
      algebraMap K[X] (RatFunc K) (d : K[X]) * (P p.1).coeff p.2 =
        algebraMap K[X] (RatFunc K) num := by
    intro p
    obtain ⟨⟨num, d⟩, hd⟩ := IsLocalization.mk'_surjective (nonZeroDivisors K[X]) ((P p.1).coeff p.2)
    refine ⟨num, d, ?_⟩
    rw [← hd]; dsimp only
    exact IsLocalization.mk'_spec' (RatFunc K) num d
  choose num d hspec using hrep
  let den : K[X] := ∏ p ∈ supp, (d p : K[X])
  have hden : den ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => nonZeroDivisors.ne_zero (d p).2
  let Q : Fin r → MvPolynomial (Fin m) K[X] := fun j =>
    ∑ μ ∈ (P j).support,
      MvPolynomial.monomial μ ((∏ p ∈ supp.erase (j, μ), (d p : K[X])) * num (j, μ))
  refine ⟨den, Q, hden, fun j μ => ?_⟩
  by_cases hμ : μ ∈ (P j).support
  · have hmem : (j, μ) ∈ supp :=
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hμ⟩
    have hQcoeff : (Q j).coeff μ = (∏ p ∈ supp.erase (j, μ), (d p : K[X])) * num (j, μ) := by
      dsimp only [Q]
      rw [MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single μ]
      · simp
      · intro ν _ hν; simp [MvPolynomial.coeff_monomial, hν]
      · intro h; exact (h hμ).elim
    rw [hQcoeff, map_mul, ← hspec (j, μ)]
    have hprod : den = (∏ p ∈ supp.erase (j, μ), (d p : K[X])) * (d (j, μ) : K[X]) := by
      dsimp only [den]
      rw [mul_comm, Finset.mul_prod_erase supp (fun p => (d p : K[X])) hmem]
    rw [hprod, map_mul, mul_assoc]
  · have hP0 : (P j).coeff μ = 0 := MvPolynomial.notMem_support_iff.mp hμ
    have hQ0 : (Q j).coeff μ = 0 := by
      dsimp only [Q]
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun ν hν => ?_
      have hne : ν ≠ μ := fun h => hμ (h ▸ hν)
      simp [MvPolynomial.coeff_monomial, hne]
    simp [hP0, hQ0]

private lemma poly_coeff_isHomogeneous_mul {σ K : Type*} [CommSemiring K]
    {f g : Polynomial (MvPolynomial σ K)} {d₁ d₂ : ℕ}
    (hf : ∀ ℓ, (f.coeff ℓ).IsHomogeneous d₁) (hg : ∀ ℓ, (g.coeff ℓ).IsHomogeneous d₂) :
    ∀ ℓ, ((f * g).coeff ℓ).IsHomogeneous (d₁ + d₂) := by
  intro ℓ
  rw [Polynomial.coeff_mul]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun p _ => (hf p.1).mul (hg p.2)

private lemma poly_coeff_isHomogeneous_pow {σ K : Type*} [CommSemiring K]
    {f : Polynomial (MvPolynomial σ K)} {d : ℕ}
    (hf : ∀ ℓ, (f.coeff ℓ).IsHomogeneous d) :
    ∀ t ℓ, ((f ^ t).coeff ℓ).IsHomogeneous (t * d)
  | 0, ℓ => by
    rw [pow_zero, zero_mul, Polynomial.coeff_one]
    split_ifs
    · exact MvPolynomial.isHomogeneous_one σ K
    · exact MvPolynomial.isHomogeneous_zero σ K 0
  | t + 1, ℓ => by
    rw [pow_succ, Nat.succ_mul]
    exact poly_coeff_isHomogeneous_mul (poly_coeff_isHomogeneous_pow hf t) hf ℓ

private lemma poly_coeff_isHomogeneous_prod {α σ K : Type*} [CommSemiring K]
    (S : Finset α) (f : α → Polynomial (MvPolynomial σ K)) (e : α → ℕ)
    (hf : ∀ a, ∀ ℓ, ((f a).coeff ℓ).IsHomogeneous 1) :
    ∀ ℓ, ((∏ a ∈ S, (f a) ^ (e a)).coeff ℓ).IsHomogeneous (∑ a ∈ S, e a) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ℓ
    simp only [Finset.prod_empty, Finset.sum_empty, Polynomial.coeff_one]
    split_ifs
    · exact MvPolynomial.isHomogeneous_one σ K
    · exact MvPolynomial.isHomogeneous_zero σ K 0
  | insert a S ha ih =>
    intro ℓ
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hpow := poly_coeff_isHomogeneous_pow (hf a) (e a)
    simpa [mul_one] using poly_coeff_isHomogeneous_mul hpow ih ℓ

/-- Inductive step of Tsen-Lang: `IsCiField n K → IsCiField (n + 1) (RatFunc K)`. -/
private lemma isCiField_ratFunc {n : ℕ} {K : Type*} [Field K] (hK : IsCiField n K) :
    IsCiField (n + 1) (RatFunc K) := by
  intro r m d hd hrm P hP
  obtain ⟨den, Q, hden, hQ⟩ := clear_denom_ratFunc P
  have hinj : Function.Injective (algebraMap K[X] (RatFunc K)) :=
    IsFractionRing.injective K[X] (RatFunc K)
  have hQ_hom : ∀ j, (Q j).IsHomogeneous d := by
    intro j μ hμ
    have hPne : (P j).coeff μ ≠ 0 := by
      intro h0
      have := hQ j μ
      rw [h0, mul_zero] at this
      exact hμ (hinj (by simpa using this))
    exact hP j hPne
  -- Common degree bound `e` on coefficients of `Q j` in `K[X]`
  let degSet : Finset ℕ :=
    Finset.univ.biUnion fun j => (Q j).support.image fun μ => ((Q j).coeff μ).natDegree
  let e : ℕ := degSet.sup id
  have hdeg_le : ∀ j μ, ((Q j).coeff μ).natDegree ≤ e := by
    intro j μ
    by_cases hμ : μ ∈ (Q j).support
    · exact Finset.le_sup (f := id)
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hμ⟩)
    · rw [MvPolynomial.notMem_support_iff.mp hμ, Polynomial.natDegree_zero]
      exact Nat.zero_le e
  -- Polynomial substitution parameter `s`
  let s : ℕ := r * (e + 1) * d ^ n
  let R_num : ℕ := r * (d * s + e + 1)
  let M_num : ℕ := m * (s + 1)
  have hRM : R_num * d ^ n < M_num := by
    dsimp only [R_num, M_num]
    have hstep : r * d ^ (n + 1) + 1 ≤ m := hrm
    have hpow : d ^ (n + 1) = d * d ^ n := by rw [pow_succ']
    calc r * (d * s + e + 1) * d ^ n
        = r * d ^ (n + 1) * s + r * (e + 1) * d ^ n := by rw [hpow]; ring
      _ = r * d ^ (n + 1) * s + s := rfl
      _ = (r * d ^ (n + 1) + 1) * s := by ring
      _ ≤ m * s := Nat.mul_le_mul_right s hstep
      _ < m * (s + 1) := by
          have hmpos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hrm
          nlinarith
  -- Formal polynomial `Y a = ∑_{k=0}^s X_{(a, k)} t^k` in `Polynomial (MvPolynomial (Fin m × Fin (s+1)) K)`
  let Y : Fin m → Polynomial (MvPolynomial (Fin m × Fin (s + 1)) K) :=
    fun a => ∑ k : Fin (s + 1), Polynomial.monomial k.val (MvPolynomial.X (a, k))
  have hY_hom : ∀ a ℓ, ((Y a).coeff ℓ).IsHomogeneous 1 := by
    intro a ℓ
    simp only [Y, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => ?_
    split_ifs
    · exact MvPolynomial.isHomogeneous_X _ _
    · exact MvPolynomial.isHomogeneous_zero _ _ 1
  have hY_deg : ∀ a, (Y a).natDegree ≤ s := by
    intro a
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun k _ => ?_
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ k.isLt)
  let liftC : K[X] →+* Polynomial (MvPolynomial (Fin m × Fin (s + 1)) K) :=
    Polynomial.mapRingHom MvPolynomial.C
  let Rpoly : Fin r → Polynomial (MvPolynomial (Fin m × Fin (s + 1)) K) :=
    fun j => MvPolynomial.eval₂Hom liftC Y (Q j)
  have hRpoly_hom : ∀ j ℓ, ((Rpoly j).coeff ℓ).IsHomogeneous d := by
    intro j ℓ
    have hQsum : Q j = ∑ μ ∈ (Q j).support, MvPolynomial.monomial μ ((Q j).coeff μ) :=
      MvPolynomial.as_sum (Q j)
    have hEval : Rpoly j = ∑ μ ∈ (Q j).support,
        liftC ((Q j).coeff μ) * ∏ a : Fin m, (Y a) ^ (μ a) := by
      dsimp only [Rpoly]
      conv_lhs => rw [hQsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [MvPolynomial.eval₂Hom_monomial]
      congr 1
      rw [Finsupp.prod_fintype]
      intro a; simp
    rw [hEval, Polynomial.finsetSum_coeff]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ hμ => ?_
    have hdeg_μ : ∑ a : Fin m, μ a = d := by
      have h := hQ_hom j (MvPolynomial.mem_support_iff.mp hμ)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype] at h
      · simpa using h
      · intro a; simp
    have hC0 : ∀ ℓ', ((liftC ((Q j).coeff μ)).coeff ℓ').IsHomogeneous 0 := fun ℓ' => by
      simp [liftC, MvPolynomial.isHomogeneous_C]
    have hprod := poly_coeff_isHomogeneous_prod Finset.univ Y μ hY_hom
    rw [hdeg_μ] at hprod
    simpa [zero_add] using poly_coeff_isHomogeneous_mul hC0 hprod ℓ
  have hRpoly_deg : ∀ j, (Rpoly j).natDegree ≤ d * s + e := by
    intro j
    have hQsum : Q j = ∑ μ ∈ (Q j).support, MvPolynomial.monomial μ ((Q j).coeff μ) :=
      MvPolynomial.as_sum (Q j)
    have hEval : Rpoly j = ∑ μ ∈ (Q j).support,
        liftC ((Q j).coeff μ) * ∏ a : Fin m, (Y a) ^ (μ a) := by
      dsimp only [Rpoly]
      conv_lhs => rw [hQsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [MvPolynomial.eval₂Hom_monomial]
      congr 1
      rw [Finsupp.prod_fintype]
      intro a; simp
    rw [hEval]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun μ hμ => ?_
    have hdeg_μ : ∑ a : Fin m, μ a = d := by
      have h := hQ_hom j (MvPolynomial.mem_support_iff.mp hμ)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype] at h
      · simpa using h
      · intro a; simp
    have h1 : (liftC ((Q j).coeff μ)).natDegree ≤ e :=
      Polynomial.natDegree_map_le.trans (hdeg_le j μ)
    have h2 : (∏ a : Fin m, (Y a) ^ (μ a)).natDegree ≤ d * s := by
      calc (∏ a : Fin m, (Y a) ^ (μ a)).natDegree
          ≤ ∑ a : Fin m, ((Y a) ^ (μ a)).natDegree := Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ a : Fin m, μ a * (Y a).natDegree :=
            Finset.sum_le_sum fun a _ => Polynomial.natDegree_pow_le
        _ ≤ ∑ a : Fin m, μ a * s :=
            Finset.sum_le_sum fun a _ => Nat.mul_le_mul_left _ (hY_deg a)
        _ = (∑ a : Fin m, μ a) * s := (Finset.sum_mul _ _ _).symm
        _ = d * s := by rw [hdeg_μ]
    calc (liftC ((Q j).coeff μ) * ∏ a : Fin m, (Y a) ^ (μ a)).natDegree
        ≤ (liftC ((Q j).coeff μ)).natDegree + (∏ a : Fin m, (Y a) ^ (μ a)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ e + d * s := Nat.add_le_add h1 h2
      _ = d * s + e := Nat.add_comm _ _
  -- Reindex equations and variables to `Fin R_num` and `Fin M_num`, then apply `hK`
  let eqIdx : Fin R_num ≃ Fin r × Fin (d * s + e + 1) := finProdFinEquiv.symm
  let varIdx : Fin m × Fin (s + 1) ≃ Fin M_num := finProdFinEquiv
  let eqs : Fin R_num → MvPolynomial (Fin M_num) K := fun idx =>
    MvPolynomial.rename varIdx ((Rpoly (eqIdx idx).1).coeff (eqIdx idx).2.val)
  have heqs_hom : ∀ idx, (eqs idx).IsHomogeneous d := by
    intro idx μ hμ
    set p := (Rpoly (eqIdx idx).1).coeff (eqIdx idx).2.val
    have hp : p.IsHomogeneous d := hRpoly_hom (eqIdx idx).1 (eqIdx idx).2.val
    have hsum : eqs idx =
        ∑ ν ∈ p.support, MvPolynomial.monomial (Finsupp.mapDomain varIdx ν) (p.coeff ν) := by
      change MvPolynomial.rename varIdx p = _
      conv_lhs => rw [MvPolynomial.as_sum p]
      rw [map_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [MvPolynomial.rename_monomial]
    rw [hsum, MvPolynomial.coeff_sum] at hμ
    obtain ⟨ν, hν, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
    rw [MvPolynomial.coeff_monomial] at hne
    have hνμ : Finsupp.mapDomain varIdx ν = μ := by
      by_contra h
      exact hne (if_neg h)
    subst hνμ
    have hdeg := hp (MvPolynomial.mem_support_iff.mp hν)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype] at hdeg ⊢
    · simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg ⊢
      rw [← hdeg]
      refine (Fintype.sum_equiv varIdx _ _ fun x => ?_).symm
      rw [Finsupp.mapDomain_apply varIdx.injective]
    · intro i; simp
    · intro i; simp
  obtain ⟨y0, hy0_ne, hy0⟩ := hK R_num M_num d hd hRM eqs heqs_hom
  let y : Fin m × Fin (s + 1) → K := fun p => y0 (varIdx p)
  have hy_ne : y ≠ 0 := by
    intro h0; apply hy0_ne; ext i
    have := congrFun h0 (varIdx.symm i)
    simpa [y] using this
  have hy_zero : ∀ j (ℓ : ℕ), MvPolynomial.eval y ((Rpoly j).coeff ℓ) = 0 := by
    intro j ℓ
    by_cases hℓ : ℓ < d * s + e + 1
    · have h := hy0 (eqIdx.symm (j, ⟨ℓ, hℓ⟩))
      simp only [eqs, Equiv.apply_symm_apply, MvPolynomial.eval_rename] at h
      exact h
    · have hcoeff0 : (Rpoly j).coeff ℓ = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hRpoly_deg j) (by omega))
      rw [hcoeff0, map_zero]
  -- Define polynomial solution `x_poly a = ∑ k, y(a, k) t^k ∈ K[X]`
  let x_poly : Fin m → K[X] := fun a => ∑ k : Fin (s + 1), Polynomial.monomial k.val (y (a, k))
  have hx_poly_ne : x_poly ≠ 0 := by
    intro h0
    apply hy_ne
    ext ⟨a, k⟩
    have ha0 := congrFun h0 a
    have hc := congrArg (fun p : K[X] => p.coeff k.val) ha0
    simp only [x_poly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial] at hc
    rw [Finset.sum_eq_single k] at hc
    · simpa using hc
    · intro k' _ hk'
      have hne : k'.val ≠ k.val := fun h => hk' (Fin.ext h)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ k)).elim
  -- Verify `MvPolynomial.eval x_poly (Q j) = 0`
  have hQ_eval : ∀ j, MvPolynomial.eval x_poly (Q j) = 0 := by
    intro j
    have hmap : Polynomial.map (MvPolynomial.eval y) (Rpoly j) = MvPolynomial.eval x_poly (Q j) := by
      dsimp only [Rpoly]
      have hcomp : (Polynomial.mapRingHom (MvPolynomial.eval y)).comp
          (MvPolynomial.eval₂Hom liftC Y) = MvPolynomial.eval x_poly := by
        apply MvPolynomial.ringHom_ext
        · intro p
          simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.eval_C, liftC,
            Polynomial.coe_mapRingHom, Polynomial.map_map]
          have hce : (MvPolynomial.eval y).comp MvPolynomial.C = RingHom.id K := by
            ext c; simp
          rw [hce, Polynomial.map_id]
        · intro a
          simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X,
            Polynomial.coe_mapRingHom, Y, x_poly, Polynomial.map_sum, Polynomial.map_monomial,
            MvPolynomial.eval_X]
      exact congrFun (congrArg DFunLike.coe hcomp) (Q j)
    rw [← hmap]
    ext ℓ
    simp [Polynomial.coeff_map, hy_zero j ℓ]
  -- Embed into `RatFunc K`
  let x : Fin m → RatFunc K := fun a => algebraMap K[X] (RatFunc K) (x_poly a)
  refine ⟨x, ?_, ?_⟩
  · intro h0
    apply hx_poly_ne
    funext a
    exact hinj (by simpa [x] using congrFun h0 a)
  · intro j
    have hden_ne : algebraMap K[X] (RatFunc K) den ≠ 0 := by
      intro h; exact hden (hinj (by simpa using h))
    apply mul_left_cancel₀ hden_ne
    rw [mul_zero]
    have hmapQ : MvPolynomial.map (algebraMap K[X] (RatFunc K)) (Q j) =
        MvPolynomial.C (algebraMap K[X] (RatFunc K) den) * P j := by
      ext μ
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
      exact hQ j μ
    have hev : MvPolynomial.eval x (MvPolynomial.map (algebraMap K[X] (RatFunc K)) (Q j)) = 0 := by
      have hcomp : (MvPolynomial.eval x).comp (MvPolynomial.map (algebraMap K[X] (RatFunc K))) =
          (algebraMap K[X] (RatFunc K)).comp (MvPolynomial.eval x_poly) := by
        apply MvPolynomial.ringHom_ext
        · intro p; simp
        · intro a; simp [x]
      have heq := congrFun (congrArg DFunLike.coe hcomp) (Q j)
      simp only [RingHom.comp_apply] at heq
      rw [heq, hQ_eval j, map_zero]
    rw [hmapQ, map_mul, MvPolynomial.eval_C] at hev
    exact hev

private lemma mk'_eq_div_field {R F : Type*} [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] (p : R) (q : nonZeroDivisors R) :
    IsLocalization.mk' F p q = algebraMap R F p / algebraMap R F (q : R) := by
  have hq : algebraMap R F (q : R) ≠ 0 :=
    fun h => nonZeroDivisors.ne_zero q.2 (IsFractionRing.injective R F (h.trans (map_zero _).symm))
  rw [eq_div_iff hq, mul_comm]
  exact IsLocalization.mk'_spec' F p q

/-- Ring equivalence `MvRatFunc (Fin (n + 1)) K ≃+* RatFunc (MvRatFunc (Fin n) K)`. -/
private noncomputable def mvRatFuncSuccEquiv (n : ℕ) (K : Type*) [Field K] :
    MvRatFunc (Fin (n + 1)) K ≃+* RatFunc (MvRatFunc (Fin n) K) := by
  let ePoly : MvPolynomial (Fin (n + 1)) K ≃+* Polynomial (MvPolynomial (Fin n) K) :=
    MvPolynomial.finSuccEquiv K n
  let toRat : MvPolynomial (Fin (n + 1)) K →+* RatFunc (MvRatFunc (Fin n) K) :=
    ((algebraMap (Polynomial (MvRatFunc (Fin n) K)) (RatFunc (MvRatFunc (Fin n) K))).comp
      (Polynomial.mapRingHom (algebraMap (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K)))).comp
      ePoly.toRingHom
  have htoRat_inj : Function.Injective toRat := by
    have h1 : Function.Injective (algebraMap (Polynomial (MvRatFunc (Fin n) K))
        (RatFunc (MvRatFunc (Fin n) K))) := IsFractionRing.injective _ _
    have h2 : Function.Injective (Polynomial.mapRingHom
        (algebraMap (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K))) :=
      Polynomial.map_injective _ (IsFractionRing.injective _ _)
    exact h1.comp (h2.comp ePoly.injective)
  have hunit : ∀ s : nonZeroDivisors (MvPolynomial (Fin (n + 1)) K), IsUnit (toRat s) := fun s =>
    isUnit_iff_ne_zero.mpr fun h0 =>
      nonZeroDivisors.ne_zero s.2 (htoRat_inj (by simpa using h0))
  let φ : MvRatFunc (Fin (n + 1)) K →+* RatFunc (MvRatFunc (Fin n) K) :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin (n + 1)) K)) hunit
  have hφ_inj : Function.Injective φ := φ.injective
  have hφ_surj : Function.Surjective φ := by
    intro z
    obtain ⟨⟨p, q⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial (MvRatFunc (Fin n) K))) z
    have hq_ne : (q : Polynomial (MvRatFunc (Fin n) K)) ≠ 0 := nonZeroDivisors.ne_zero q.2
    -- Clear denominators of coefficients of `p` and `q` in `MvRatFunc (Fin n) K`
    have hclear : ∀ (f : Polynomial (MvRatFunc (Fin n) K)),
        ∃ (d : MvPolynomial (Fin n) K) (f₀ : Polynomial (MvPolynomial (Fin n) K)),
          d ≠ 0 ∧ Polynomial.map (algebraMap _ _) f₀ = Polynomial.C (algebraMap _ _ d) * f := by
      intro f
      have hrep : ∀ k : ℕ, ∃ (num : MvPolynomial (Fin n) K)
          (den : nonZeroDivisors (MvPolynomial (Fin n) K)),
          algebraMap _ (MvRatFunc (Fin n) K) (den : MvPolynomial (Fin n) K) * f.coeff k =
            algebraMap _ (MvRatFunc (Fin n) K) num := by
        intro k
        obtain ⟨⟨num, den⟩, h⟩ :=
          IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin n) K)) (f.coeff k)
        refine ⟨num, den, ?_⟩
        rw [← h]; dsimp only
        exact IsLocalization.mk'_spec' (MvRatFunc (Fin n) K) num den
      choose num den hspec using hrep
      let d : MvPolynomial (Fin n) K := ∏ k ∈ f.support, (den k : MvPolynomial (Fin n) K)
      have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => nonZeroDivisors.ne_zero (den k).2
      let f₀ : Polynomial (MvPolynomial (Fin n) K) :=
        ∑ k ∈ f.support, Polynomial.monomial k
          ((∏ j ∈ f.support.erase k, (den j : MvPolynomial (Fin n) K)) * num k)
      refine ⟨d, f₀, hd, ?_⟩
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      by_cases hk : k ∈ f.support
      · have hcoeff : f₀.coeff k =
            (∏ j ∈ f.support.erase k, (den j : MvPolynomial (Fin n) K)) * num k := by
          dsimp only [f₀]
          rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
          · simp
          · intro j _ hj; simp [Polynomial.coeff_monomial, hj]
          · intro h; exact (h hk).elim
        rw [hcoeff, map_mul, ← hspec k]
        have hprod : d = (∏ j ∈ f.support.erase k, (den j : MvPolynomial (Fin n) K)) *
            (den k : MvPolynomial (Fin n) K) := by
          dsimp only [d]
          rw [mul_comm, Finset.mul_prod_erase f.support (fun j => (den j : MvPolynomial (Fin n) K)) hk]
        rw [hprod, map_mul, mul_assoc]
      · have hf0 : f.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
        have hf₀0 : f₀.coeff k = 0 := by
          dsimp only [f₀]
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hne : j ≠ k := fun h => hk (h ▸ hj)
          simp [Polynomial.coeff_monomial, hne]
        simp [hf0, hf₀0]
    obtain ⟨dp, p₀, hdp, hp₀⟩ := hclear p
    obtain ⟨dq, q₀, hdq, hq₀⟩ := hclear q
    let P₁ : MvPolynomial (Fin (n + 1)) K := ePoly.symm (Polynomial.C dq * p₀)
    let Q₁ : MvPolynomial (Fin (n + 1)) K := ePoly.symm (Polynomial.C dp * q₀)
    have hinjM : Function.Injective (algebraMap (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K)) :=
      IsFractionRing.injective (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K)
    have hinjP : Function.Injective (algebraMap (Polynomial (MvRatFunc (Fin n) K))
        (RatFunc (MvRatFunc (Fin n) K))) :=
      IsFractionRing.injective (Polynomial (MvRatFunc (Fin n) K)) (RatFunc (MvRatFunc (Fin n) K))
    have hq₀_ne : q₀ ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hq₀
      have hcdq : Polynomial.C (algebraMap (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K) dq) ≠ 0 :=
        Polynomial.C_ne_zero.mpr fun h => hdq (hinjM (h.trans (map_zero _).symm))
      exact hq_ne ((mul_eq_zero.mp hq₀.symm).resolve_left hcdq)
    have hQ₁_ne : Q₁ ≠ 0 := by
      intro h0
      have h1 : Polynomial.C dp * q₀ = 0 := ePoly.symm.injective (by simpa [Q₁] using h0)
      have hcdp : Polynomial.C dp ≠ 0 := Polynomial.C_ne_zero.mpr hdp
      exact hq₀_ne ((mul_eq_zero.mp h1).resolve_left hcdp)
    refine ⟨algebraMap _ _ P₁ / algebraMap _ _ Q₁, ?_⟩
    rw [map_div₀]
    have hφP : φ (algebraMap _ _ P₁) = toRat P₁ := IsLocalization.lift_eq _ P₁
    have hφQ : φ (algebraMap _ _ Q₁) = toRat Q₁ := IsLocalization.lift_eq _ Q₁
    rw [hφP, hφQ]
    simp only [toRat, RingHom.comp_apply, P₁, Q₁, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_mul, Polynomial.map_C, hp₀, hq₀]
    let fM := algebraMap (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K)
    let fP := algebraMap (Polynomial (MvRatFunc (Fin n) K)) (RatFunc (MvRatFunc (Fin n) K))
    have hdpdq : fP (Polynomial.C (fM dq) * Polynomial.C (fM dp)) ≠ 0 := by
      intro h0
      have h1 : Polynomial.C (fM dq) * Polynomial.C (fM dp) = 0 :=
        hinjP (h0.trans (map_zero _).symm)
      rcases mul_eq_zero.mp h1 with h | h
      · exact hdq (hinjM ((Polynomial.C_eq_zero.mp h).trans (map_zero _).symm))
      · exact hdp (hinjM ((Polynomial.C_eq_zero.mp h).trans (map_zero _).symm))
    rw [mk'_eq_div_field]
    simp only [map_mul]
    have hcomm : fP (Polynomial.C (fM dp)) * fP (Polynomial.C (fM dq)) =
        fP (Polynomial.C (fM dq) * Polynomial.C (fM dp)) := by
      rw [map_mul, mul_comm]
    have hnum : fP (Polynomial.C (fM dq)) * (fP (Polynomial.C (fM dp)) * fP p) =
        fP (Polynomial.C (fM dq) * Polynomial.C (fM dp)) * fP p := by
      rw [map_mul, mul_assoc]
    have hden' : fP (Polynomial.C (fM dp)) * (fP (Polynomial.C (fM dq)) * fP q) =
        fP (Polynomial.C (fM dq) * Polynomial.C (fM dp)) * fP q := by
      rw [← mul_assoc, hcomm]
    change (fP (Polynomial.C (fM dq)) * (fP (Polynomial.C (fM dp)) * fP p)) /
        (fP (Polynomial.C (fM dp)) * (fP (Polynomial.C (fM dq)) * fP q)) = fP p / fP q
    rw [hnum, hden', mul_div_mul_left _ _ hdpdq]
  exact RingEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩

/-- Tsen-Lang theorem: `MvRatFunc (Fin n) ℂ` is a `C_n` field for every `n : ℕ`. -/
private theorem isCiField_mvRatFunc_complex : ∀ n : ℕ, IsCiField n (MvRatFunc (Fin n) ℂ)
  | 0 => by
    let e0 : MvPolynomial (Fin 0) ℂ ≃+* ℂ := MvPolynomial.isEmptyRingEquiv ℂ (Fin 0)
    let φ : MvRatFunc (Fin 0) ℂ →+* ℂ :=
      IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin 0) ℂ)) (g := e0.toRingHom)
        fun s => isUnit_iff_ne_zero.mpr fun h0 =>
          nonZeroDivisors.ne_zero s.2 (e0.injective (h0.trans (map_zero _).symm))
    have hsurj : Function.Surjective φ := fun c =>
      ⟨algebraMap _ _ (e0.symm c), by simp [φ]⟩
    let e : MvRatFunc (Fin 0) ℂ ≃+* ℂ := RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩
    exact isCiField_transfer e.symm isCiField_zero_complex
  | n + 1 =>
    isCiField_transfer (mvRatFuncSuccEquiv n ℂ).symm
      (isCiField_ratFunc (isCiField_mvRatFunc_complex n))

/-- Every `(2 ^ n + 1)`-dimensional diagonal quadratic form over a `C_n` field is isotropic. -/
private lemma isotropic_of_isCiField {n : ℕ} {K : Type*} [Field K] (hK : IsCiField n K)
    (d : Fin (2 ^ n + 1) → K) : Isotropic d := by
  let Q : MvPolynomial (Fin (2 ^ n + 1)) K :=
    ∑ i : Fin (2 ^ n + 1), MvPolynomial.C (d i) * MvPolynomial.X i ^ 2
  have hQ_hom : Q.IsHomogeneous 2 := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
    have h1 : (MvPolynomial.C (d i) : MvPolynomial (Fin (2 ^ n + 1)) K).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C _ _
    have h2 : ((MvPolynomial.X i : MvPolynomial (Fin (2 ^ n + 1)) K) ^ 2).IsHomogeneous 2 := by
      simpa using (MvPolynomial.isHomogeneous_X K i).pow 2
    simpa [zero_add] using h1.mul h2
  have hlt : 1 * 2 ^ n < 2 ^ n + 1 := by simp
  obtain ⟨x, hx0, hx⟩ := hK 1 (2 ^ n + 1) 2 (by norm_num) hlt (fun _ => Q) (fun _ => hQ_hom)
  refine ⟨x, hx0, ?_⟩
  have h0 := hx 0
  simpa [Q, evalDiag] using h0

end TsenLang

/- ## Section 4: `MvRatFunc (Fin n) ℝ` Formally Real and Complexification -/

section RealComplexRatFunc

private lemma real_poly_eq_zero_of_eval_eq_zero (p : ℝ[X]) (h : ∀ x : ℝ, p.eval x = 0) : p = 0 := by
  by_contra hp
  have hsub : (Finset.range (p.natDegree + 1)).image (fun n : ℕ => (n : ℝ)) ⊆ p.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact h x
  have hcard : p.natDegree + 1 ≤ p.roots.toFinset.card := by
    calc p.natDegree + 1 = (Finset.range (p.natDegree + 1)).card := (Finset.card_range _).symm
      _ = ((Finset.range (p.natDegree + 1)).image (fun n : ℕ => (n : ℝ))).card :=
          (Finset.card_image_of_injective _ Nat.cast_injective).symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
  have hle : p.roots.toFinset.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)
  omega

private lemma mvPoly_real_eq_zero_of_eval_eq_zero :
    ∀ {k : ℕ} (p : MvPolynomial (Fin k) ℝ), (∀ x : Fin k → ℝ, MvPolynomial.eval x p = 0) → p = 0
  | 0, p, h => by
    have h0 := h Fin.elim0
    have hp : p = MvPolynomial.C (MvPolynomial.eval Fin.elim0 p) := by
      ext m
      have hm : m = 0 := Finsupp.ext fun i => i.elim0
      subst hm
      rw [MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.eval_eq']
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; exact (hb (Finsupp.ext fun i => i.elim0)).elim
      · intro hb; simp [MvPolynomial.notMem_support_iff.mp hb]
    rw [hp, h0, map_zero]
  | k + 1, p, h => by
    let q : Polynomial (MvPolynomial (Fin k) ℝ) := MvPolynomial.finSuccEquiv ℝ k p
    have hq0 : q = 0 := by
      refine Polynomial.ext fun d => ?_
      rw [Polynomial.coeff_zero]
      apply mvPoly_real_eq_zero_of_eval_eq_zero (q.coeff d)
      intro y
      let r : ℝ[X] := q.map (MvPolynomial.eval y)
      have hr : ∀ t : ℝ, r.eval t = 0 := by
        intro t
        have hev : r.eval t = MvPolynomial.eval (Fin.cons t y) p := by
          have hcomp : ((Polynomial.evalRingHom t).comp
              (Polynomial.mapRingHom (MvPolynomial.eval y))).comp
              (MvPolynomial.finSuccEquiv ℝ k).toRingHom =
              MvPolynomial.eval (Fin.cons t y) := by
            apply MvPolynomial.ringHom_ext
            · intro c
              have hC : (MvPolynomial.finSuccEquiv ℝ k) (MvPolynomial.C c) =
                  Polynomial.C (MvPolynomial.C c) := by
                rw [← MvPolynomial.algebraMap_eq, (MvPolynomial.finSuccEquiv ℝ k).commutes c,
                  IsScalarTower.algebraMap_apply ℝ (MvPolynomial (Fin k) ℝ)
                    (Polynomial (MvPolynomial (Fin k) ℝ)),
                  Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
              simp [hC]
            · intro i
              refine Fin.cases ?_ ?_ i
              · simp [MvPolynomial.finSuccEquiv_X_zero]
              · intro j; simp [MvPolynomial.finSuccEquiv_X_succ]
          exact congrFun (congrArg DFunLike.coe hcomp) p
        rw [hev]
        exact h (Fin.cons t y)
      have hr0 := real_poly_eq_zero_of_eval_eq_zero r hr
      have := congrArg (fun f : ℝ[X] => f.coeff d) hr0
      simpa [r, Polynomial.coeff_map] using this
    exact (MvPolynomial.finSuccEquiv ℝ k).injective (by simpa [q] using hq0)

private lemma clear_denom_tuple {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    (v : Fin m → FractionRing R) :
    ∃ (d : R) (p : Fin m → R), d ≠ 0 ∧
      ∀ i, algebraMap R (FractionRing R) d * v i = algebraMap R (FractionRing R) (p i) := by
  have hrep : ∀ i : Fin m, ∃ (n : R) (den : nonZeroDivisors R),
      algebraMap R (FractionRing R) (den : R) * v i = algebraMap R (FractionRing R) n := by
    intro i
    obtain ⟨⟨n, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) (v i)
    refine ⟨n, den, ?_⟩
    rw [← h]; dsimp only
    exact IsLocalization.mk'_spec' (FractionRing R) n den
  choose num den hspec using hrep
  refine ⟨∏ j : Fin m, (den j : R),
    fun i => (∏ j ∈ univ.erase i, (den j : R)) * num i, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => nonZeroDivisors.ne_zero (den j).2
  · intro i
    have hprod : (∏ j : Fin m, (den j : R)) =
        (∏ j ∈ univ.erase i, (den j : R)) * (den i : R) := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun j => (den j : R)) (Finset.mem_univ i)]
    rw [hprod, map_mul, mul_assoc, hspec i, ← map_mul]

/-- `MvRatFunc (Fin n) ℝ` is formally real. -/
private lemma mvRatFunc_real_formally_real (n : ℕ) (m : ℕ)
    (v : Fin m → MvRatFunc (Fin n) ℝ) (hv : ∑ i, v i ^ 2 = 0) : ∀ i, v i = 0 := by
  obtain ⟨d, p, hd, hp⟩ := clear_denom_tuple v
  have hinjR : Function.Injective (algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ)) :=
    IsFractionRing.injective (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ)
  have hsum_poly : ∑ i : Fin m, p i ^ 2 = 0 := by
    apply hinjR
    rw [map_sum, map_zero]
    have hmul : algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ) d ^ 2 *
        ∑ i : Fin m, v i ^ 2 = 0 := by rw [hv, mul_zero]
    rw [Finset.mul_sum] at hmul
    convert hmul using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, ← hp i, mul_pow]
  intro i
  have hpi0 : p i = 0 := by
    apply mvPoly_real_eq_zero_of_eval_eq_zero
    intro x
    have hx : ∑ j : Fin m, (MvPolynomial.eval x (p j)) ^ 2 = 0 := by
      have := congrArg (MvPolynomial.eval x) hsum_poly
      simpa [map_sum, map_pow] using this
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hx i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hsq
  have hdv := hp i
  rw [hpi0, map_zero] at hdv
  have hd_ne : algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ) d ≠ 0 :=
    fun h => hd (hinjR (h.trans (map_zero _).symm))
  exact (mul_eq_zero.mp hdv).resolve_left hd_ne

/-- Canonical embedding `MvRatFunc (Fin n) ℝ →+* MvRatFunc (Fin n) ℂ`. -/
private noncomputable def realToComplexRat (n : ℕ) :
    MvRatFunc (Fin n) ℝ →+* MvRatFunc (Fin n) ℂ :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin n) ℝ))
    (g := (algebraMap (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)).comp
      (MvPolynomial.map (algebraMap ℝ ℂ))) fun s =>
    isUnit_iff_ne_zero.mpr fun h0 => by
      have hinjC : Function.Injective (algebraMap (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)) :=
        IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)
      have h1 : MvPolynomial.map (algebraMap ℝ ℂ) (s : MvPolynomial (Fin n) ℝ) = 0 :=
        hinjC (h0.trans (map_zero _).symm)
      have h2 : (s : MvPolynomial (Fin n) ℝ) = 0 :=
        MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
          (h1.trans (map_zero _).symm)
      exact nonZeroDivisors.ne_zero s.2 h2

private noncomputable def ratI (n : ℕ) : MvRatFunc (Fin n) ℂ :=
  algebraMap (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ) (MvPolynomial.C Complex.I)

private lemma ratI_sq (n : ℕ) : ratI n ^ 2 = -1 := by
  dsimp only [ratI]
  rw [← map_pow, ← map_pow, Complex.I_sq, map_neg, map_one, map_neg, map_one]

private lemma realToComplexRat_algebraMap (n : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    realToComplexRat n (algebraMap _ _ p) =
      algebraMap (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)
        (MvPolynomial.map (algebraMap ℝ ℂ) p) :=
  IsLocalization.lift_eq _ p

private lemma realToComplexRat_indep (n : ℕ) (x y : MvRatFunc (Fin n) ℝ)
    (h : realToComplexRat n x + ratI n * realToComplexRat n y = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨d, p, hd, hp⟩ := clear_denom_tuple ![x, y]
  have hinjR : Function.Injective (algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ)) :=
    IsFractionRing.injective (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ)
  have hinjC : Function.Injective (algebraMap (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)) :=
    IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)
  have hx := hp 0
  have hy := hp 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
  have hmul : realToComplexRat n (algebraMap _ _ d * x) +
      ratI n * realToComplexRat n (algebraMap _ _ d * y) = 0 := by
    rw [map_mul, map_mul]
    linear_combination realToComplexRat n (algebraMap _ _ d) * h
  rw [hx, hy, realToComplexRat_algebraMap, realToComplexRat_algebraMap] at hmul
  dsimp only [ratI] at hmul
  rw [← map_mul, ← map_add] at hmul
  have hpoly0 : MvPolynomial.map (algebraMap ℝ ℂ) (p 0) +
      MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ) (p 1) = 0 :=
    hinjC (hmul.trans (map_zero _).symm)
  have hp0 : p 0 = 0 ∧ p 1 = 0 := by
    constructor <;> ext μ
    · have hc := congrArg (fun f => (MvPolynomial.coeff μ f).re) hpoly0
      simpa [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] using hc
    · have hc := congrArg (fun f => (MvPolynomial.coeff μ f).im) hpoly0
      simpa [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] using hc
  have hd_real : algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ) d ≠ 0 :=
    fun h0 => hd (hinjR (h0.trans (map_zero _).symm))
  rw [hp0.1, map_zero] at hx
  rw [hp0.2, map_zero] at hy
  exact ⟨(mul_eq_zero.mp hx).resolve_left hd_real, (mul_eq_zero.mp hy).resolve_left hd_real⟩

private noncomputable def rePoly {n : ℕ} (p : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℝ :=
  ∑ μ ∈ p.support, MvPolynomial.monomial μ (p.coeff μ).re

private noncomputable def imPoly {n : ℕ} (p : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℝ :=
  ∑ μ ∈ p.support, MvPolynomial.monomial μ (p.coeff μ).im

private lemma rePoly_coeff {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (μ : Fin n →₀ ℕ) :
    (rePoly p).coeff μ = (p.coeff μ).re := by
  dsimp only [rePoly]
  rw [MvPolynomial.coeff_sum]
  by_cases hμ : μ ∈ p.support
  · rw [Finset.sum_eq_single μ]
    · simp
    · intro ν _ hν; simp [MvPolynomial.coeff_monomial, hν]
    · intro h; exact (h hμ).elim
  · rw [MvPolynomial.notMem_support_iff.mp hμ, Complex.zero_re]
    refine Finset.sum_eq_zero fun ν hν => ?_
    have hne : ν ≠ μ := fun h => hμ (h ▸ hν)
    simp [MvPolynomial.coeff_monomial, hne]

private lemma imPoly_coeff {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (μ : Fin n →₀ ℕ) :
    (imPoly p).coeff μ = (p.coeff μ).im := by
  dsimp only [imPoly]
  rw [MvPolynomial.coeff_sum]
  by_cases hμ : μ ∈ p.support
  · rw [Finset.sum_eq_single μ]
    · simp
    · intro ν _ hν; simp [MvPolynomial.coeff_monomial, hν]
    · intro h; exact (h hμ).elim
  · rw [MvPolynomial.notMem_support_iff.mp hμ, Complex.zero_im]
    refine Finset.sum_eq_zero fun ν hν => ?_
    have hne : ν ≠ μ := fun h => hμ (h ▸ hν)
    simp [MvPolynomial.coeff_monomial, hne]

private lemma mvPoly_complex_decomp {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    p = MvPolynomial.map (algebraMap ℝ ℂ) (rePoly p) +
      MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ) (imPoly p) := by
  ext μ
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map, rePoly_coeff, imPoly_coeff]
  apply Complex.ext <;> simp

private lemma realToComplexRat_span (n : ℕ) (z : MvRatFunc (Fin n) ℂ) :
    ∃ x y : MvRatFunc (Fin n) ℝ, z = realToComplexRat n x + ratI n * realToComplexRat n y := by
  obtain ⟨⟨p, q⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin n) ℂ)) z
  let conj : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ :=
    MvPolynomial.map (starRingEnd ℂ)
  let q' : MvPolynomial (Fin n) ℂ := conj q
  have hq_ne : (q : MvPolynomial (Fin n) ℂ) ≠ 0 := nonZeroDivisors.ne_zero q.2
  have hq'_ne : q' ≠ 0 := fun h0 =>
    hq_ne (MvPolynomial.map_injective (starRingEnd ℂ) (starRingEnd ℂ).injective (by simpa [q', conj] using h0))
  let denomC : MvPolynomial (Fin n) ℂ := (q : MvPolynomial (Fin n) ℂ) * q'
  have hdenomC_ne : denomC ≠ 0 := mul_ne_zero hq_ne hq'_ne
  have hconj_denom : conj denomC = denomC := by
    dsimp only [denomC, q']
    rw [map_mul]
    have hinv : conj (conj q) = q := by
      ext μ; simp [conj, MvPolynomial.coeff_map]
    rw [hinv, mul_comm]
  have him0 : imPoly denomC = 0 := by
    ext μ
    rw [imPoly_coeff, MvPolynomial.coeff_zero]
    have hc := congrArg (MvPolynomial.coeff μ) hconj_denom
    simp only [conj, MvPolynomial.coeff_map] at hc
    have him := congrArg Complex.im hc
    simp only [Complex.conj_im] at him
    linarith
  have hdenom_eq : denomC = MvPolynomial.map (algebraMap ℝ ℂ) (rePoly denomC) := by
    conv_lhs => rw [mvPoly_complex_decomp denomC]
    rw [him0, map_zero, mul_zero, add_zero]
  have hre_ne : rePoly denomC ≠ 0 := by
    intro h0; rw [h0, map_zero] at hdenom_eq; exact hdenomC_ne hdenom_eq
  let numC : MvPolynomial (Fin n) ℂ := p * q'
  let rx : MvRatFunc (Fin n) ℝ := algebraMap _ _ (rePoly numC) / algebraMap _ _ (rePoly denomC)
  let ry : MvRatFunc (Fin n) ℝ := algebraMap _ _ (imPoly numC) / algebraMap _ _ (rePoly denomC)
  refine ⟨rx, ry, ?_⟩
  dsimp only
  rw [mk'_eq_div_field]
  simp only [rx, ry, map_div₀, realToComplexRat_algebraMap]
  dsimp only [ratI]
  rw [← hdenom_eq]
  have hinjC : Function.Injective (algebraMap (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)) :=
    IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)
  let fC := algebraMap (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)
  have hq'_rat : fC q' ≠ 0 :=
    fun h0 => hq'_ne (hinjC (h0.trans (map_zero _).symm))
  have hnum_decomp : fC numC =
      fC (MvPolynomial.map (algebraMap ℝ ℂ) (rePoly numC)) +
      fC (MvPolynomial.C Complex.I) *
        fC (MvPolynomial.map (algebraMap ℝ ℂ) (imPoly numC)) := by
    rw [← map_mul, ← map_add, ← mvPoly_complex_decomp numC]
  change fC p / fC (q : MvPolynomial (Fin n) ℂ) =
      fC (MvPolynomial.map (algebraMap ℝ ℂ) (rePoly numC)) / fC denomC +
      fC (MvPolynomial.C Complex.I) *
        (fC (MvPolynomial.map (algebraMap ℝ ℂ) (imPoly numC)) / fC denomC)
  calc fC p / fC (q : MvPolynomial (Fin n) ℂ)
      = (fC p * fC q') / (fC (q : MvPolynomial (Fin n) ℂ) * fC q') :=
        (mul_div_mul_right _ _ hq'_rat).symm
    _ = fC numC / fC denomC := by
        simp only [numC, denomC, map_mul]
    _ = fC (MvPolynomial.map (algebraMap ℝ ℂ) (rePoly numC)) / fC denomC +
        fC (MvPolynomial.C Complex.I) *
          (fC (MvPolynomial.map (algebraMap ℝ ℂ) (imPoly numC)) / fC denomC) := by
        rw [hnum_decomp, add_div, mul_div_assoc]

end RealComplexRatFunc

private lemma isSumSq_exists_length {R : Type*} [CommRing R] {a : R} (ha : IsSumSq a) :
    ∃ k : ℕ, IsSumSqOfLength k a := by
  induction ha with
  | zero => exact ⟨0, ⟨Fin.elim0, by simp⟩⟩
  | sq_add x _ ih =>
    obtain ⟨k, f, hf⟩ := ih
    refine ⟨k + 1, Fin.cons x f, ?_⟩
    rw [Fin.sum_univ_succ]
    simp [hf]

end PfisterUpperBound

theorem OMA.solution :
    OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1.H1 := by
  intro n a ha
  by_cases ha0 : a = 0
  · exact ⟨fun _ => 0, by simp [ha0]⟩
  obtain ⟨k, hk⟩ := PfisterUpperBound.isSumSq_exists_length ha
  have hrep := PfisterUpperBound.pfister_theorem_2 n
    (PfisterUpperBound.mvRatFunc_real_formally_real n)
    (PfisterUpperBound.realToComplexRat n)
    (PfisterUpperBound.ratI n)
    (PfisterUpperBound.ratI_sq n)
    (PfisterUpperBound.realToComplexRat_span n)
    (PfisterUpperBound.realToComplexRat_indep n)
    (PfisterUpperBound.isotropic_of_isCiField (PfisterUpperBound.isCiField_mvRatFunc_complex n))
    k (fun _ => 1) (fun _ => one_ne_zero) a ha0 hk
  obtain ⟨v, hv⟩ := hrep
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun i => v (e i), ?_⟩
  rw [← hv]
  simp only [PfisterUpperBound.evalDiag, PfisterUpperBound.pfisterForm, ite_self,
    Finset.prod_const_one, one_mul, sq]
  exact (Equiv.sum_comp e (fun s => v s * v s)).symm
