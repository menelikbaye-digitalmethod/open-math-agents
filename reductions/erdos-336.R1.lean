import OMAStatements.S_erdos_336

-- Reduction erdos-336.R1 of Erdős Problem 336
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- CREDIT: the sections marked MODULE are copied (comments and blanket option lines removed, helper
-- definitions inlined as lambda terms, unused declarations pruned) from plby/lean-proofs (Apache-2.0),
-- src/latest/ErdosProblems/Erdos336/ (Colin Snyder and GPT-5.6, proof claim for Erdos Problem 336).
-- They prove: existence of the extremal function h(r), the lower bound h(r) >= 3 floor(r/3)^2 + 4 floor(r/3),
-- and h(r) <= M(r+1) + 5r whenever M(r+1) is a finite cyclic removal bound (via local Bohr / thick
-- set transference). The two hypotheses are that finite cyclic removal bound in ZMod N, with value
-- M(h) ~ h^2/3, for even and for odd h; they are what the remaining modules of that port establish.
--
-- H1 / H2 (h even / h odd): there is M with M(h)/h^2 -> 1/3 such that, for all large such h, for every
-- N > 0, A in ZMod N with 0 in A and x in ZMod N: if every element is a sum of exactly h elements of
-- A with x added, and every element is a sum of exactly q elements of A for some q, then every element
-- is a sum of exactly M(h) elements of A.

namespace OMA.R_erdos_336_R1
-- MODULE ThickAbsorption
section
namespace Erdos336
theorem eventuallyExactlyZ_of_thick_of_oneExtra
    {D : Set ℤ} {c : ℤ} {h k : ℕ}
    (hzero : 0 ∈ D)
    (hthick : (fun (D : Set ℤ) (k : ℕ) => (∀ F : Finset ℤ, ∃ a : ℤ, ∀ x ∈ F, (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D k (a + x) : Prop)) D k)
    (hparent : (fun (D : Set ℤ) (c : ℤ) (h : ℕ) => (∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∃ j : ℕ, j ≤ h ∧ (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D (h - j) (n - (j : ℤ) * c) : Prop)) D c h) :
    (fun (D : Set ℤ) (k : ℕ) => (∃ N : ℤ, ∀ n : ℤ, N ≤ n → (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D k n : Prop)) D (k + h) := by
  let F : Finset ℤ := (Finset.range (h + 1)).image (fun j : ℕ => (j : ℤ) * c)
  obtain ⟨a, ha⟩ := hthick F
  obtain ⟨N, hN⟩ := hparent
  refine ⟨N + a, ?_⟩
  intro n hn
  have hbase : N ≤ n - a := by omega
  obtain ⟨j, hjh, ds, hdslen, hdsmem, hdssum⟩ := hN (n - a) hbase
  have hjmem : (j : ℤ) * c ∈ F := by
    apply Finset.mem_image.mpr
    exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjh), rfl⟩
  obtain ⟨ys, hyslen, hysmem, hyssum⟩ := ha ((j : ℤ) * c) hjmem
  refine ⟨ys ++ ds ++ List.replicate j 0, ?_, ?_, ?_⟩
  · simp only [List.length_append, hyslen, hdslen, List.length_replicate]
    omega
  · intro x hx
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with (hx | hx) | ⟨_, rfl⟩
    · exact hysmem x hx
    · exact hdsmem x hx
    · exact hzero
  · simp only [List.sum_append, List.sum_replicate,
      hyssum, hdssum]
    ring
end Erdos336
end

-- MODULE ParentSyndetic
section
namespace Erdos336
theorem exactPowerEventuallySyndetic_of_oneExtra
    {D : Set ℤ} {c : ℤ} {h : ℕ}
    (hzero : 0 ∈ D) (hparent : (fun (D : Set ℤ) (c : ℤ) (h : ℕ) => (∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∃ j : ℕ, j ≤ h ∧ (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D (h - j) (n - (j : ℤ) * c) : Prop)) D c h) :
    (fun (D : Set ℤ) (c : ℤ) (h : ℕ) => (∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∃ j : ℕ, j ≤ h ∧ (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D h (n - (j : ℤ) * c) : Prop)) D c h := by
  obtain ⟨N, hN⟩ := hparent
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨j, hjh, xs, hxslen, hxsmem, hxssum⟩ := hN n hn
  refine ⟨j, hjh, xs ++ List.replicate j 0, ?_, ?_, ?_⟩
  · simp only [List.length_append, hxslen, List.length_replicate]
    omega
  · intro x hx
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with hx | ⟨_, rfl⟩
    · exact hxsmem x hx
    · exact hzero
  · simp only [List.sum_append, hxssum, List.sum_replicate, nsmul_zero,
      add_zero]
end Erdos336
end

-- MODULE FiniteReflectionPigeonhole
section
namespace Erdos336
theorem exists_large_reflected_piece
    {S : Set ℤ} {X F : Finset ℤ} {u : ℤ}
    (hFne : F.Nonempty)
    (hXS : ∀ x ∈ X, x ∈ S)
    (hcover : ∀ x ∈ X, ∃ f ∈ F, u - x - f ∈ S) :
    ∃ f ∈ F, ∃ C : Finset ℤ,
      (∀ x ∈ C, x ∈ X ∧ x ∈ S ∧ (u - f) - x ∈ S) ∧
      X.card / F.card ≤ C.card := by
  classical
  let fdefault : ℤ := hFne.choose
  have hfdefault : fdefault ∈ F := hFne.choose_spec
  let pick : ℤ → ℤ := fun x =>
    if hx : x ∈ X then Classical.choose (hcover x hx) else fdefault
  have hpick_mem : ∀ x ∈ X, pick x ∈ F := by
    intro x hx
    simp only [pick, dif_pos hx]
    exact (Classical.choose_spec (hcover x hx)).1
  have hpick_reflect : ∀ x ∈ X, u - x - pick x ∈ S := by
    intro x hx
    simp only [pick, dif_pos hx]
    exact (Classical.choose_spec (hcover x hx)).2
  have hmul : F.card * (X.card / F.card) ≤ X.card :=
    Nat.mul_div_le X.card F.card
  obtain ⟨f, hfF, hfcard⟩ :=
    Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      hpick_mem hFne hmul
  let C : Finset ℤ := {x ∈ X | pick x = f}
  refine ⟨f, hfF, C, ?_, ?_⟩
  · intro x hxC
    have hx : x ∈ X := (Finset.mem_filter.mp hxC).1
    have hpick : pick x = f := (Finset.mem_filter.mp hxC).2
    refine ⟨hx, hXS x hx, ?_⟩
    have href := hpick_reflect x hx
    rw [hpick] at href
    convert href using 1; ring
  · simpa [C] using hfcard
end Erdos336
end

-- MODULE SyndeticDenseReflection
section
namespace Erdos336
theorem exists_large_shift_piece
    {S : Set ℤ} {J F : Finset ℤ}
    (hFne : F.Nonempty)
    (hcover : ∀ n ∈ J, ∃ f ∈ F, n - f ∈ S) :
    ∃ f ∈ F, ∃ C : Finset ℤ,
      (∀ x ∈ C, x ∈ S ∧ x + f ∈ J) ∧
      J.card / F.card ≤ C.card := by
  classical
  let fdefault : ℤ := hFne.choose
  have hfdefault : fdefault ∈ F := hFne.choose_spec
  let pick : ℤ → ℤ := fun n =>
    if hn : n ∈ J then Classical.choose (hcover n hn) else fdefault
  have hpick_mem : ∀ n ∈ J, pick n ∈ F := by
    intro n hn
    simp only [pick, dif_pos hn]
    exact (Classical.choose_spec (hcover n hn)).1
  have hpick_S : ∀ n ∈ J, n - pick n ∈ S := by
    intro n hn
    simp only [pick, dif_pos hn]
    exact (Classical.choose_spec (hcover n hn)).2
  have hmul : F.card * (J.card / F.card) ≤ J.card :=
    Nat.mul_div_le J.card F.card
  obtain ⟨f, hfF, hfcard⟩ :=
    Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      hpick_mem hFne hmul
  let X : Finset ℤ := {n ∈ J | pick n = f}
  let C : Finset ℤ := X.image fun n => n - f
  refine ⟨f, hfF, C, ?_, ?_⟩
  · intro x hxC
    obtain ⟨n, hnX, rfl⟩ := Finset.mem_image.mp hxC
    have hnJ : n ∈ J := (Finset.mem_filter.mp hnX).1
    have hpick : pick n = f := (Finset.mem_filter.mp hnX).2
    constructor
    · simpa [hpick] using hpick_S n hnJ
    · simpa using hnJ
  · have hcardC : C.card = X.card := by
      apply Finset.card_image_iff.mpr
      intro a ha b hb hab
      exact sub_left_injective hab
    rw [hcardC]
    simpa [X] using hfcard
end Erdos336
end

-- MODULE FiniteFourier
section
namespace Erdos336
open scoped BigOperators ComplexConjugate
open Finset
@[simp] lemma cyclicFinsetFourier_zero {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) :
    (fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A 0 = A.card := by
  try simp []
lemma cyclic_character_orthogonality {N : ℕ} [NeZero N] (x : ZMod N) :
    (∑ k : ZMod N, ZMod.stdAddChar (x * k)) =
      if x = 0 then (N : ℂ) else 0 := by
  simpa [mul_comm] using
    AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar N)
theorem sum_fourier_mul_conj {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) :
    (∑ k : ZMod N,
      (fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k * conj ((fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k)) =
      (N : ℂ) * A.card := by
  classical
  simp only [map_sum, Finset.sum_mul_sum]
  have hconj (y : ZMod N) :
      conj (ZMod.stdAddChar (-y)) = ZMod.stdAddChar y := by
    rw [AddChar.map_neg_eq_conj, Complex.conj_conj]
  simp_rw [hconj]
  simp_rw [← AddChar.map_add_eq_mul]
  have harg (i j k : ZMod N) : -(i * k) + j * k = (j - i) * k := by ring
  simp_rw [harg]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y ∈ A, (N : ℂ) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.sum_comm]
      simp_rw [cyclic_character_orthogonality]
      rw [Finset.sum_eq_single y]
      · simp
      · intro b hb hby
        simp only [if_neg (sub_ne_zero.mpr hby)]
      · exact fun h => (h hy).elim
    _ = (N : ℂ) * A.card := by
      rw [Finset.sum_const]
      simp [mul_comm]
theorem sum_norm_sq_cyclicFinsetFourier {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) :
    (∑ k : ZMod N, ‖(fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k‖ ^ 2) =
      (N : ℝ) * A.card := by
  have hc := sum_fourier_mul_conj A
  have h := congrArg Complex.re hc
  have hre (z : ℂ) : (z * conj z).re = Complex.normSq z := by
    rw [Complex.mul_conj]
    simp
  rw [Complex.re_sum] at h
  simp_rw [hre] at h
  simpa [Complex.normSq_eq_norm_sq] using h
theorem card_cyclicLargeSpectrum_mul_sq_le {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) {τ : ℝ} (hτ : 0 ≤ τ) :
    (((fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (τ : ℝ) => (Finset.univ.filter fun k => τ ≤ ‖(fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k‖ : Finset (ZMod N))) A τ).card : ℝ) * τ ^ 2 ≤
      (N : ℝ) * A.card := by
  classical
  let Γ := (fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (τ : ℝ) => (Finset.univ.filter fun k => τ ≤ ‖(fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k‖ : Finset (ZMod N))) A τ
  have hpoint : ∀ k ∈ Γ, τ ^ 2 ≤ ‖(fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k‖ ^ 2 := by
    intro k hk
    have hk' : τ ≤ ‖(fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k‖ := by
      simpa [Γ] using hk
    nlinarith [norm_nonneg ((fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k)]
  have hlower := Finset.card_nsmul_le_sum Γ
    (fun k => ‖(fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k‖ ^ 2) (τ ^ 2) hpoint
  have hupper :
      (∑ k ∈ Γ, ‖(fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k‖ ^ 2) ≤
        ∑ k : ZMod N, ‖(fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k‖ ^ 2 := by
    exact Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _
  rw [sum_norm_sq_cyclicFinsetFourier A] at hupper
  simpa [nsmul_eq_mul] using le_trans hlower hupper
end Erdos336
end

-- MODULE FiniteBogolyubov
section
namespace Erdos336
open scoped BigOperators ComplexConjugate
open Finset
theorem fourth_fourier_identity {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) (x : ZMod N) :
    (∑ k : ZMod N,
      (fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k ^ 2 * conj ((fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k) ^ 2 *
        ZMod.stdAddChar (x * k)) =
    ∑ a ∈ A, ∑ c ∈ A, ∑ b ∈ A, ∑ d ∈ A,
      if x = a + b - c - d then (N : ℂ) else 0 := by
  classical
  simp only [pow_two, map_sum, Finset.sum_mul_sum]
  have hconj (y : ZMod N) :
      conj (ZMod.stdAddChar (-y)) = ZMod.stdAddChar y := by
    rw [AddChar.map_neg_eq_conj, Complex.conj_conj]
  simp_rw [hconj]
  have hprod (a b c d k : ZMod N) :
      ZMod.stdAddChar (-(a * k)) * ZMod.stdAddChar (-(b * k)) *
          (ZMod.stdAddChar (c * k) * ZMod.stdAddChar (d * k)) *
          ZMod.stdAddChar (x * k) =
        ZMod.stdAddChar ((x - a - b + c + d) * k) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [Finset.sum_mul]
  simp_rw [hprod]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [cyclic_character_orthogonality]
  congr 1
  apply propext
  constructor <;> intro h
  · linear_combination h
  · linear_combination h
lemma fourth_fourier_sum_eq_zero_of_not_mem {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) (x : ZMod N)
    (hx : ¬ (fun {N : ℕ} (A : Finset (ZMod N)) (x : ZMod N) => (∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, x = a + b - c - d : Prop)) A x) :
    (∑ k : ZMod N,
      (fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k ^ 2 * conj ((fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k) ^ 2 *
        ZMod.stdAddChar (x * k)) = 0 := by
  rw [fourth_fourier_identity A x]
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro c hc
  apply Finset.sum_eq_zero
  intro b hb
  apply Finset.sum_eq_zero
  intro d hd
  simp only [ite_eq_right_iff]
  intro hEq
  exfalso
  apply hx
  exact ⟨a, ha, b, hb, c, hc, d, hd, hEq⟩
lemma pow_two_mul_conj_pow_two (z : ℂ) :
    z ^ 2 * conj z ^ 2 = ((‖z‖ ^ 4 : ℝ) : ℂ) := by
  calc
    z ^ 2 * conj z ^ 2 = (z * conj z) ^ 2 := by ring
    _ = (((‖z‖ : ℂ) ^ 2)) ^ 2 := by rw [Complex.mul_conj']
    _ = ((‖z‖ ^ 4 : ℝ) : ℂ) := by
      push_cast
      ring
lemma stdAddChar_re_ge_half_of_close {N : ℕ} [NeZero N]
    {y : ZMod N}
    (hy : ‖ZMod.stdAddChar y - 1‖ ≤ (1 / 2 : ℝ)) :
    (1 / 2 : ℝ) ≤ (ZMod.stdAddChar y).re := by
  have hre := Complex.abs_re_le_norm (ZMod.stdAddChar y - 1)
  have habs : |(ZMod.stdAddChar y - 1).re| ≤ (1 / 2 : ℝ) :=
    le_trans hre hy
  have hneg := neg_abs_le ((ZMod.stdAddChar y - 1).re)
  norm_num [Complex.sub_re] at habs hneg ⊢
  linarith
lemma stdAddChar_re_ge_neg_one {N : ℕ} [NeZero N] (y : ZMod N) :
    (-1 : ℝ) ≤ (ZMod.stdAddChar y).re := by
  have hre := Complex.abs_re_le_norm (ZMod.stdAddChar y)
  have hnorm : ‖ZMod.stdAddChar y‖ = (1 : ℝ) := by simp
  rw [hnorm] at hre
  exact le_trans (neg_le_neg hre) (neg_abs_le _)
theorem mem_fourfoldDifference_of_largeSpectrum_close
    {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (x : ZMod N)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτA : τ ≤ A.card)
    (hsmall :
      2 * ((N : ℝ) * A.card * τ ^ 2) < (A.card : ℝ) ^ 4)
    (hclose : ∀ k ∈ (fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (τ : ℝ) => (Finset.univ.filter fun k => τ ≤ ‖(fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k‖ : Finset (ZMod N))) A τ,
      ‖ZMod.stdAddChar (x * k) - 1‖ ≤ (1 / 2 : ℝ)) :
    (fun {N : ℕ} (A : Finset (ZMod N)) (x : ZMod N) => (∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, x = a + b - c - d : Prop)) A x := by
  classical
  let F : ZMod N → ℂ := (fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A
  let w : ZMod N → ℝ := fun k => ‖F k‖ ^ 4
  let Γ : Finset (ZMod N) := (fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (τ : ℝ) => (Finset.univ.filter fun k => τ ≤ ‖(fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k‖ : Finset (ZMod N))) A τ
  let Δ : Finset (ZMod N) :=
    Finset.univ.filter fun k => ¬ τ ≤ ‖F k‖
  have h0Γ : (0 : ZMod N) ∈ Γ := by
    simp only [Γ, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [F] using hτA
  have hw0 : w (0 : ZMod N) = (A.card : ℝ) ^ 4 := by
    simp [w, F]
  have hw_nonneg (k : ZMod N) : 0 ≤ w k := by
    exact pow_nonneg (norm_nonneg _) _
  have hlarge_point : ∀ k ∈ Γ,
      (1 / 2 : ℝ) * w k ≤
        w k * (ZMod.stdAddChar (x * k)).re := by
    intro k hk
    have hre := stdAddChar_re_ge_half_of_close (hclose k hk)
    nlinarith [hw_nonneg k]
  have hlarge :
      (1 / 2 : ℝ) * (A.card : ℝ) ^ 4 ≤
        ∑ k ∈ Γ, w k * (ZMod.stdAddChar (x * k)).re := by
    have hsum := Finset.sum_le_sum hlarge_point
    have hsingle : w 0 ≤ ∑ k ∈ Γ, w k := by
      exact Finset.single_le_sum (fun k _ => hw_nonneg k) h0Γ
    rw [hw0] at hsingle
    calc
      (1 / 2 : ℝ) * (A.card : ℝ) ^ 4 ≤
          (1 / 2 : ℝ) * ∑ k ∈ Γ, w k := by nlinarith
      _ = ∑ k ∈ Γ, (1 / 2 : ℝ) * w k := by
        rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Γ, w k * (ZMod.stdAddChar (x * k)).re := hsum
  have hsmall_point : ∀ k ∈ Δ,
      w k ≤ τ ^ 2 * ‖F k‖ ^ 2 := by
    intro k hk
    have hk' : ‖F k‖ < τ := by
      have := (Finset.mem_filter.mp hk).2
      exact lt_of_not_ge this
    have hn := norm_nonneg (F k)
    have hsquare : ‖F k‖ ^ 2 ≤ τ ^ 2 :=
      (sq_le_sq₀ hn hτ).2 (le_of_lt hk')
    dsimp [w]
    calc
      ‖F k‖ ^ 4 = ‖F k‖ ^ 2 * ‖F k‖ ^ 2 := by ring
      _ ≤ τ ^ 2 * ‖F k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hsquare (sq_nonneg _)
  have hsmall_sum :
      (∑ k ∈ Δ, w k) ≤ (N : ℝ) * A.card * τ ^ 2 := by
    calc
      (∑ k ∈ Δ, w k) ≤ ∑ k ∈ Δ, τ ^ 2 * ‖F k‖ ^ 2 :=
        Finset.sum_le_sum hsmall_point
      _ = τ ^ 2 * ∑ k ∈ Δ, ‖F k‖ ^ 2 := by
        rw [Finset.mul_sum]
      _ ≤ τ ^ 2 * ∑ k : ZMod N, ‖F k‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _) (sq_nonneg τ)
      _ = (N : ℝ) * A.card * τ ^ 2 := by
        rw [show (∑ k : ZMod N, ‖F k‖ ^ 2) = (N : ℝ) * A.card by
          simpa [F] using sum_norm_sq_cyclicFinsetFourier A]
        ring
  have hsmall_lower :
      -(∑ k ∈ Δ, w k) ≤
        ∑ k ∈ Δ, w k * (ZMod.stdAddChar (x * k)).re := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro k hk
    have hre := stdAddChar_re_ge_neg_one (x * k)
    nlinarith [hw_nonneg k]
  have hsplit (v : ZMod N → ℝ) :
      (∑ k ∈ Γ, v k) + ∑ k ∈ Δ, v k = ∑ k : ZMod N, v k := by
    simpa [Γ, Δ] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k => τ ≤ ‖F k‖) v)
  have hreal :
      0 < (∑ k : ZMod N,
        (fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k ^ 2 * conj ((fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k) ^ 2 *
          ZMod.stdAddChar (x * k)).re := by
    have hbound :
        0 < (1 / 2 : ℝ) * (A.card : ℝ) ^ 4 -
          ((N : ℝ) * A.card * τ ^ 2) := by
      linarith
    have hcombined :
        (1 / 2 : ℝ) * (A.card : ℝ) ^ 4 -
            ((N : ℝ) * A.card * τ ^ 2) ≤
          (∑ k ∈ Γ, w k * (ZMod.stdAddChar (x * k)).re) +
            ∑ k ∈ Δ, w k * (ZMod.stdAddChar (x * k)).re := by
      linarith [hlarge, hsmall_sum, hsmall_lower]
    rw [hsplit (fun k => w k * (ZMod.stdAddChar (x * k)).re)] at hcombined
    have hrewrite :
        (∑ k : ZMod N,
          (fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k ^ 2 * conj ((fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k) ^ 2 *
            ZMod.stdAddChar (x * k)).re =
          ∑ k : ZMod N, w k * (ZMod.stdAddChar (x * k)).re := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [pow_two_mul_conj_pow_two, Complex.re_ofReal_mul]
    rw [hrewrite]
    exact lt_of_lt_of_le hbound hcombined
  by_contra hx
  have hz := fourth_fourier_sum_eq_zero_of_not_mem A x hx
  rw [hz] at hreal
  norm_num at hreal
theorem finite_cyclic_bogolyubov_uniform
    {N : ℕ} [NeZero N] (q : ℕ) (hq : 1 ≤ q)
    (A : Finset (ZMod N)) (hA : A.Nonempty)
    (hdense : N ≤ q * A.card) (x : ZMod N)
    (hclose : ∀ k ∈ (fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (τ : ℝ) => (Finset.univ.filter fun k => τ ≤ ‖(fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k‖ : Finset (ZMod N))) A
        ((A.card : ℝ) / (4 * q)),
      ‖ZMod.stdAddChar (x * k) - 1‖ ≤ (1 / 2 : ℝ)) :
    (fun {N : ℕ} (A : Finset (ZMod N)) (x : ZMod N) => (∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, x = a + b - c - d : Prop)) A x ∧
      ((fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (τ : ℝ) => (Finset.univ.filter fun k => τ ≤ ‖(fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k‖ : Finset (ZMod N))) A ((A.card : ℝ) / (4 * q))).card ≤ 16 * q ^ 3 := by
  classical
  let a : ℝ := A.card
  let n : ℝ := N
  let qr : ℝ := q
  let den : ℝ := 4 * qr
  let τ : ℝ := a / den
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne N))
  have ha : 0 < a := by
    dsimp [a]
    exact_mod_cast hA.card_pos
  have hqr : 1 ≤ qr := by
    dsimp [qr]
    exact_mod_cast hq
  have hden : 0 < den := by
    dsimp [den]
    positivity
  have hdenseR : n ≤ qr * a := by
    dsimp [n, qr, a]
    exact_mod_cast hdense
  have hτ : 0 ≤ τ := by
    dsimp [τ]
    positivity
  have hτA : τ ≤ a := by
    dsimp [τ]
    apply div_le_self (le_of_lt ha)
    dsimp [den]
    nlinarith
  have hsmall : 2 * (n * a * τ ^ 2) < a ^ 4 := by
    have hmul : n * a ≤ (qr * a) * a :=
      mul_le_mul_of_nonneg_right hdenseR (le_of_lt ha)
    calc
      2 * (n * a * τ ^ 2) ≤ 2 * ((qr * a) * a * τ ^ 2) := by
        gcongr
      _ = a ^ 4 / (8 * qr) := by
        dsimp [τ, den]
        field_simp
        ring
      _ < a ^ 4 := by
        apply div_lt_self (pow_pos ha 4)
        nlinarith
  have hmem : (fun {N : ℕ} (A : Finset (ZMod N)) (x : ZMod N) => (∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, x = a + b - c - d : Prop)) A x := by
    apply mem_fourfoldDifference_of_largeSpectrum_close A x hτ
    · simpa [a] using hτA
    · simpa [n, a, τ, den, qr] using hsmall
    · intro k hk
      exact hclose k (by simpa [τ, a, den, qr] using hk)
  have hspectrum := card_cyclicLargeSpectrum_mul_sq_le A hτ
  have hspectrum' :
      (((fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (τ : ℝ) => (Finset.univ.filter fun k => τ ≤ ‖(fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k‖ : Finset (ZMod N))) A τ).card : ℝ) * a ^ 2 ≤
        n * a * den ^ 2 := by
    calc
      (((fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (τ : ℝ) => (Finset.univ.filter fun k => τ ≤ ‖(fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k‖ : Finset (ZMod N))) A τ).card : ℝ) * a ^ 2 =
          ((((fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (τ : ℝ) => (Finset.univ.filter fun k => τ ≤ ‖(fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k‖ : Finset (ZMod N))) A τ).card : ℝ) * τ ^ 2) * den ^ 2 := by
            dsimp [τ]
            field_simp
      _ ≤ (n * a) * den ^ 2 := by
        apply mul_le_mul_of_nonneg_right
        · simpa [n, a] using hspectrum
        · exact sq_nonneg den
  have hright : n * a * den ^ 2 ≤ (16 * qr ^ 3) * a ^ 2 := by
    calc
      n * a * den ^ 2 ≤ (qr * a) * a * den ^ 2 := by gcongr
      _ = (16 * qr ^ 3) * a ^ 2 := by
        dsimp [den]
        ring
  have hcardR : (((fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (τ : ℝ) => (Finset.univ.filter fun k => τ ≤ ‖(fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k‖ : Finset (ZMod N))) A τ).card : ℝ) ≤ 16 * qr ^ 3 := by
    have hprod := le_trans hspectrum' hright
    apply le_of_mul_le_mul_right (a := a ^ 2) (by simpa [mul_assoc] using hprod)
    exact pow_pos ha 2
  refine ⟨hmem, ?_⟩
  have hcardN : ((fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (τ : ℝ) => (Finset.univ.filter fun k => τ ≤ ‖(fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k‖ : Finset (ZMod N))) A τ).card ≤ 16 * q ^ 3 := by
    dsimp [qr] at hcardR
    exact_mod_cast hcardR
  simpa [τ, a, den, qr] using hcardN
end Erdos336
end

-- MODULE EndpointCoreSmoothing
section
namespace Erdos336
lemma zRepExactly_add
    {A : Set ℤ} {k l : ℕ} {x y : ℤ}
    (hx : (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) A k x) (hy : (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) A l y) :
    (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) A (k + l) (x + y) := by
  obtain ⟨xs, hxslen, hxsmem, hxssum⟩ := hx
  obtain ⟨ys, hyslen, hysmem, hyssum⟩ := hy
  refine ⟨xs ++ ys, by simp [hxslen, hyslen], ?_, by simp [hxssum, hyssum]⟩
  intro z hz
  simp only [List.mem_append] at hz
  exact hz.elim (hxsmem z) (hysmem z)
end Erdos336
end

-- MODULE ReflectedBogolyubovBridge
section
namespace Erdos336
theorem reflected_fourfoldDifference_rep
    {D C : Set ℤ} {u x : ℤ} {h : ℕ}
    (hC : ∀ a ∈ C, (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D h a)
    (hreflect : ∀ a ∈ C, (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D h (u - a))
    (hx : (fun (C : Set ℤ) (x : ℤ) => (∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C, ∃ d ∈ C, x = a + b - c - d : Prop)) C x) :
    (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D (4 * h) (2 * u + x) := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩ := hx
  have hab := zRepExactly_add (hC a ha) (hC b hb)
  have hcd := zRepExactly_add (hreflect c hc) (hreflect d hd)
  have hsum := zRepExactly_add hab hcd
  have e1 : 4 * h = h + h + (h + h) := by omega
  have e2 : 2 * u + (a + b - c - d) = a + b + (u - c + (u - d)) := by ring
  rw [e1, e2]
  exact hsum
end Erdos336
end

-- MODULE CyclicIntegerLift
section
namespace Erdos336
open Finset
theorem card_integerResidues_eq {N : ℕ} (C : Finset ℤ)
    (hC : ∀ z ∈ C, 0 ≤ z ∧ z < (N : ℤ)) :
    ((fun (N : ℕ) (C : Finset ℤ) => (C.image fun z : ℤ => (z : ZMod N) : Finset (ZMod N))) N C).card = C.card := by
  classical
  rw [Finset.card_image_iff]
  intro a ha b hb hab
  apply CharP.intCast_injOn_Ico (ZMod N) N
  · exact ⟨hC a ha |>.1, hC a ha |>.2⟩
  · exact ⟨hC b hb |>.1, hC b hb |>.2⟩
  · exact hab
theorem lift_short_fourfoldDifference
    {N : ℕ} [NeZero N] {C : Finset ℤ} {L R x : ℤ}
    (_hL : 0 ≤ L) (_hR : 0 ≤ R)
    (hC : ∀ z ∈ C, 0 ≤ z ∧ z ≤ L)
    (hsize : R + 2 * L < (N : ℤ))
    (hxbound : |x| ≤ R)
    (hx : (fun {N : ℕ} (A : Finset (ZMod N)) (x : ZMod N) => (∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, x = a + b - c - d : Prop)) ((fun (N : ℕ) (C : Finset ℤ) => (C.image fun z : ℤ => (z : ZMod N) : Finset (ZMod N))) N C) (x : ZMod N)) :
    (fun (C : Set ℤ) (x : ℤ) => (∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C, ∃ d ∈ C, x = a + b - c - d : Prop)) (C : Set ℤ) x := by
  classical
  obtain ⟨az, haz, bz, hbz, cz, hcz, dz, hdz, heq⟩ := hx
  obtain ⟨a, haC, rfl⟩ := Finset.mem_image.mp haz
  obtain ⟨b, hbC, rfl⟩ := Finset.mem_image.mp hbz
  obtain ⟨c, hcC, rfl⟩ := Finset.mem_image.mp hcz
  obtain ⟨d, hdC, rfl⟩ := Finset.mem_image.mp hdz
  have hdvd : (N : ℤ) ∣ (a + b - c - d) - x := by
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub x (a + b - c - d) N).mp
      (by simpa using heq)
  have hab := abs_le.mp hxbound
  have ha := hC a haC
  have hb := hC b hbC
  have hc := hC c hcC
  have hd := hC d hdC
  have hrange : |(a + b - c - d) - x| < (N : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  have hzero : (a + b - c - d) - x = 0 := by
    by_contra hne
    have hlower := Int.le_abs_of_dvd hne hdvd
    omega
  exact ⟨a, by simpa using haC, b, by simpa using hbC,
    c, by simpa using hcC, d, by simpa using hdC, by omega⟩
theorem local_integer_bogolyubov
    {N : ℕ} [NeZero N] (q : ℕ) (hq : 1 ≤ q)
    {C : Finset ℤ} {L R : ℤ}
    (hCne : C.Nonempty) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hC : ∀ z ∈ C, 0 ≤ z ∧ z ≤ L)
    (hsize : R + 2 * L < (N : ℤ))
    (hdense : N ≤ q * C.card) :
    let A := (fun (N : ℕ) (C : Finset ℤ) => (C.image fun z : ℤ => (z : ZMod N) : Finset (ZMod N))) N C
    let Γ := (fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (τ : ℝ) => (Finset.univ.filter fun k => τ ≤ ‖(fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k‖ : Finset (ZMod N))) A ((A.card : ℝ) / (4 * q))
    Γ.card ≤ 16 * q ^ 3 ∧
      ∀ x : ℤ, |x| ≤ R →
        (∀ k ∈ Γ,
          ‖ZMod.stdAddChar ((x : ZMod N) * k) - 1‖ ≤ (1 / 2 : ℝ)) →
        (fun (C : Set ℤ) (x : ℤ) => (∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C, ∃ d ∈ C, x = a + b - c - d : Prop)) (C : Set ℤ) x := by
  classical
  dsimp only
  have hClt : ∀ z ∈ C, 0 ≤ z ∧ z < (N : ℤ) := by
    intro z hz
    have hz' := hC z hz
    constructor
    · exact hz'.1
    · omega
  have hcard := card_integerResidues_eq C hClt
  have hAne : ((fun (N : ℕ) (C : Finset ℤ) => (C.image fun z : ℤ => (z : ZMod N) : Finset (ZMod N))) N C).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have : ((fun (N : ℕ) (C : Finset ℤ) => (C.image fun z : ℤ => (z : ZMod N) : Finset (ZMod N))) N C).card = 0 := by simp [hempty]
    rw [hcard, Finset.card_eq_zero] at this
    exact hCne.ne_empty this
  have hdenseA : N ≤ q * ((fun (N : ℕ) (C : Finset ℤ) => (C.image fun z : ℤ => (z : ZMod N) : Finset (ZMod N))) N C).card := by
    simpa [hcard] using hdense
  let Γ := (fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (τ : ℝ) => (Finset.univ.filter fun k => τ ≤ ‖(fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k‖ : Finset (ZMod N))) ((fun (N : ℕ) (C : Finset ℤ) => (C.image fun z : ℤ => (z : ZMod N) : Finset (ZMod N))) N C)
    ((((fun (N : ℕ) (C : Finset ℤ) => (C.image fun z : ℤ => (z : ZMod N) : Finset (ZMod N))) N C).card : ℝ) / (4 * q))
  have hcardΓ : Γ.card ≤ 16 * q ^ 3 := by
    obtain ⟨_, hc⟩ := finite_cyclic_bogolyubov_uniform q hq
      ((fun (N : ℕ) (C : Finset ℤ) => (C.image fun z : ℤ => (z : ZMod N) : Finset (ZMod N))) N C) hAne hdenseA (0 : ZMod N) (by
        intro k hk
        simp)
    simpa [Γ] using hc
  refine ⟨by simpa [Γ] using hcardΓ, ?_⟩
  intro x hxbound hclose
  have hmod :
      (fun {N : ℕ} (A : Finset (ZMod N)) (x : ZMod N) => (∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, x = a + b - c - d : Prop)) ((fun (N : ℕ) (C : Finset ℤ) => (C.image fun z : ℤ => (z : ZMod N) : Finset (ZMod N))) N C) (x : ZMod N) := by
    obtain ⟨hm, _⟩ := finite_cyclic_bogolyubov_uniform q hq
      ((fun (N : ℕ) (C : Finset ℤ) => (C.image fun z : ℤ => (z : ZMod N) : Finset (ZMod N))) N C) hAne hdenseA (x : ZMod N) (by
        intro k hk
        exact hclose k (by simpa [Γ] using hk))
    exact hm
  exact lift_short_fourfoldDifference hL hR hC hsize hxbound hmod
end Erdos336
end

-- MODULE LocalBohrFromSyndetic
section
namespace Erdos336
open scoped BigOperators
lemma stdAddChar_int_zsmul_toAddCircle
    {N : ℕ} [NeZero N] (x : ℤ) (k : ZMod N) :
    ((AddCircle.toCircle (x • ZMod.toAddCircle k) : Circle) : ℂ) =
      ZMod.stdAddChar ((x : ZMod N) * k) := by
  rw [ZMod.stdAddChar_apply]
  have hcirc : AddCircle.toCircle (x • ZMod.toAddCircle k) =
      ZMod.toCircle ((x : ZMod N) * k) := by
    change AddCircle.toCircle (x • ZMod.toAddCircle k) =
      AddCircle.toCircle (ZMod.toAddCircle ((x : ZMod N) * k))
    congr 1
    rw [← AddMonoidHom.map_zsmul ZMod.toAddCircle x k]
    congr 1
    simp [zsmul_eq_mul]
  rw [hcirc]
theorem exists_padded_enumeration {α : Type*} [Inhabited α]
    (Γ : Finset α) {d : ℕ} (_hd : 0 < d) (hcard : Γ.card ≤ d) :
    ∃ e : Fin d → α, ∀ k ∈ Γ, ∃ j : Fin d, e j = k := by
  classical
  let e : Fin d → α := fun j =>
    if hj : j.val < Γ.card then
      ((Γ.equivFin).symm ⟨j.val, hj⟩).val
    else default
  refine ⟨e, ?_⟩
  intro k hk
  let i : Fin Γ.card := Γ.equivFin ⟨k, hk⟩
  let j : Fin d := Fin.castLE hcard i
  refine ⟨j, ?_⟩
  have hjlt : j.val < Γ.card := i.isLt
  simp only [e, dif_pos hjlt, j]
  exact congrArg Subtype.val ((Γ.equivFin).symm_apply_apply ⟨k, hk⟩)
theorem exists_local_bohr_data_of_exactPowerEventuallySyndetic
    {D : Set ℤ} {c : ℤ} {h : ℕ}
    (hsynd : (fun (D : Set ℤ) (c : ℤ) (h : ℕ) => (∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∃ j : ℕ, j ≤ h ∧ (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D h (n - (j : ℤ) * c) : Prop)) D c h) :
    let s := h + 1
    let q := 4 * s ^ 2
    let d := 16 * q ^ 3
    ∀ R : ℕ, ∃ θ : Fin d → AddCircle (1 : ℝ), ∃ center : ℤ,
      ∀ x : ℤ, x.natAbs ≤ R →
        (∀ j : Fin d,
          ‖((AddCircle.toCircle (x • θ j) : Circle) : ℂ) - 1‖ ≤
            (1 / 2 : ℝ)) →
        (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D (4 * h) (center + x) := by
  dsimp only
  intro R
  classical
  obtain ⟨N₀, htail⟩ := hsynd
  let s : ℕ := h + 1
  let q : ℕ := 4 * s ^ 2
  let d : ℕ := 16 * q ^ 3
  let T : ℕ := R + 1
  let len : ℕ := s ^ 2 * T
  let F : Finset ℤ := (Finset.range s).image fun j : ℕ => (j : ℤ) * c
  let J : Finset ℤ := Finset.Ico N₀ (N₀ + (len : ℤ))
  let S : Set ℤ := {n | (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D h n}
  have hspos : 0 < s := by simp [s]
  have hTpos : 0 < T := by simp [T]
  have hlenpos : 0 < len := by
    dsimp [len]
    positivity
  have hFne : F.Nonempty := by
    refine ⟨0, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨0, ?_, by simp⟩
    simp [s]
  have hFcard : F.card ≤ s := by
    simpa [F] using
      (Finset.card_image_le (s := Finset.range s)
        (f := fun j : ℕ => (j : ℤ) * c))
  have hcoverJ : ∀ n ∈ J, ∃ f ∈ F, n - f ∈ S := by
    intro n hn
    have hn0 : N₀ ≤ n := (Finset.mem_Ico.mp hn).1
    obtain ⟨j, hjh, hjrep⟩ := htail n hn0
    refine ⟨(j : ℤ) * c, ?_, ?_⟩
    · apply Finset.mem_image.mpr
      exact ⟨j, by simpa [s] using Nat.lt_succ_iff.mpr hjh, rfl⟩
    · exact hjrep
  obtain ⟨f₀, hf₀F, X, hX, hXcard⟩ :=
    exists_large_shift_piece hFne hcoverJ
  let u : ℤ := 2 * N₀ + (len : ℤ) - f₀
  have hXS : ∀ x ∈ X, x ∈ S := fun x hx => (hX x hx).1
  have hrefcover : ∀ x ∈ X, ∃ f ∈ F, u - x - f ∈ S := by
    intro x hx
    have hxJ := (hX x hx).2
    have hxupper : x + f₀ < N₀ + (len : ℤ) := (Finset.mem_Ico.mp hxJ).2
    have htailux : N₀ ≤ u - x := by
      dsimp [u]
      omega
    obtain ⟨j, hjh, hjrep⟩ := htail (u - x) htailux
    refine ⟨(j : ℤ) * c, ?_, ?_⟩
    · apply Finset.mem_image.mpr
      exact ⟨j, by simpa [s] using Nat.lt_succ_iff.mpr hjh, rfl⟩
    · change (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D h (u - x - (j : ℤ) * c)
      exact hjrep
  obtain ⟨f₁, hf₁F, C, hC, hCcard⟩ :=
    exists_large_reflected_piece hFne hXS hrefcover
  let v : ℤ := u - f₁
  have hJcard : J.card = len := by
    dsimp [J]
    rw [Int.card_Ico]
    simp
  have hFpos : 0 < F.card := Finset.card_pos.mpr hFne
  have hTcard : T ≤ (J.card / F.card) / F.card := by
    apply (Nat.le_div_iff_mul_le hFpos).2
    apply (Nat.le_div_iff_mul_le hFpos).2
    rw [hJcard]
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left T hFcard) hFcard
    convert hmul using 1; simp [len]; ring
  have hCbig : T ≤ C.card :=
    le_trans hTcard (le_trans (Nat.div_le_div_right hXcard) hCcard)
  let base : ℤ := N₀ - f₀
  let C' : Finset ℤ := C.image fun x => x - base
  have hC'card : C'.card = C.card := by
    apply Finset.card_image_iff.mpr
    intro a ha b hb hab
    exact sub_left_injective hab
  let L : ℕ := len - 1
  have hC'bound : ∀ z ∈ C', 0 ≤ z ∧ z ≤ (L : ℤ) := by
    intro z hz
    obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hz
    have hxX := (hC x hxC).1
    have hxJ := (hX x hxX).2
    have hxlo := (Finset.mem_Ico.mp hxJ).1
    have hxhi := (Finset.mem_Ico.mp hxJ).2
    dsimp [base, L]
    have hlen_cast : ((len - 1 : ℕ) : ℤ) = (len : ℤ) - 1 := by omega
    rw [hlen_cast]
    constructor <;> omega
  let modulus : ℕ := R + 2 * L + 1
  have hmodpos : 0 < modulus := by simp [modulus]
  let : NeZero modulus := ⟨Nat.ne_of_gt hmodpos⟩
  have hsize : (R : ℤ) + 2 * (L : ℤ) < (modulus : ℤ) := by
    dsimp [modulus]
    omega
  have hC'ne : C'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hz : C'.card = 0 := by simp [hempty]
    rw [hC'card] at hz
    have : T ≤ 0 := by simp [hz] at hCbig
    omega
  have hRlen : R ≤ len := by
    have hsquare : 1 ≤ s ^ 2 := by
      have hm := Nat.mul_le_mul (show 1 ≤ s by omega) (show 1 ≤ s by omega)
      simpa [pow_two] using hm
    have hTlen : T ≤ len := by
      dsimp [len]
      have hm := Nat.mul_le_mul_right T hsquare
      simpa [mul_comm] using hm
    exact le_trans (by simp [T]) hTlen
  have hdense : modulus ≤ q * C'.card := by
    have hlenC : len ≤ s ^ 2 * C'.card := by
      dsimp [len]
      exact Nat.mul_le_mul_left (s ^ 2) (by simpa [hC'card] using hCbig)
    have hmod3 : modulus ≤ 3 * len := by
      dsimp [modulus, L]
      omega
    have h3len : 3 * len ≤ q * C'.card := by
      calc
        3 * len ≤ 3 * (s ^ 2 * C'.card) := Nat.mul_le_mul_left 3 hlenC
        _ ≤ (4 * s ^ 2) * C'.card := by ring_nf; omega
        _ = q * C'.card := by rfl
    exact le_trans hmod3 h3len
  have hqpos : 1 ≤ q := by
    dsimp [q]
    have : 1 ≤ s ^ 2 := by
      have hm := Nat.mul_le_mul (show 1 ≤ s by omega) (show 1 ≤ s by omega)
      simpa [pow_two] using hm
    omega
  obtain ⟨hΓcard, hΓlocal⟩ := local_integer_bogolyubov q hqpos
    hC'ne (by omega : (0 : ℤ) ≤ (L : ℤ)) (by omega : (0 : ℤ) ≤ (R : ℤ))
    hC'bound hsize hdense
  let A := (fun (N : ℕ) (C : Finset ℤ) => (C.image fun z : ℤ => (z : ZMod N) : Finset (ZMod N))) modulus C'
  let Γ := (fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (τ : ℝ) => (Finset.univ.filter fun k => τ ≤ ‖(fun {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (k : ZMod N) => (∑ a ∈ A, ZMod.stdAddChar (-(a * k)) : ℂ)) A k‖ : Finset (ZMod N))) A ((A.card : ℝ) / (4 * q))
  have hdpos : 0 < d := by
    dsimp [d]
    positivity
  obtain ⟨e, he⟩ := exists_padded_enumeration Γ hdpos (by
    simpa [Γ, A] using hΓcard)
  let θ : Fin d → AddCircle (1 : ℝ) := fun j => ZMod.toAddCircle (e j)
  refine ⟨θ, 2 * v, ?_⟩
  intro x hxR hphase
  have hclose : ∀ k ∈ Γ,
      ‖ZMod.stdAddChar ((x : ZMod modulus) * k) - 1‖ ≤ (1 / 2 : ℝ) := by
    intro k hk
    obtain ⟨j, hj⟩ := he k hk
    have hp := hphase j
    dsimp [θ] at hp
    rw [hj, stdAddChar_int_zsmul_toAddCircle] at hp
    exact hp
  have hxabs : |x| ≤ (R : ℤ) := by
    calc
      |x| = (x.natAbs : ℤ) := (Int.natCast_natAbs x).symm
      _ ≤ (R : ℤ) := by exact_mod_cast hxR
  have hdiffC' : (fun (C : Set ℤ) (x : ℤ) => (∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C, ∃ d ∈ C, x = a + b - c - d : Prop)) (C' : Set ℤ) x := by
    apply hΓlocal x hxabs
    intro k hk
    exact hclose k (by simpa [Γ, A] using hk)
  have hdiffC : (fun (C : Set ℤ) (x : ℤ) => (∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C, ∃ d ∈ C, x = a + b - c - d : Prop)) (C : Set ℤ) x := by
    obtain ⟨a', ha', b', hb', c', hc', d', hd', heq⟩ := hdiffC'
    obtain ⟨a, haC, haeq⟩ := Finset.mem_image.mp ha'
    obtain ⟨b, hbC, hbeq⟩ := Finset.mem_image.mp hb'
    obtain ⟨cc, hcC, hceq⟩ := Finset.mem_image.mp hc'
    obtain ⟨dd, hdC, hdeq⟩ := Finset.mem_image.mp hd'
    refine ⟨a, by simpa using haC, b, by simpa using hbC,
      cc, by simpa using hcC, dd, by simpa using hdC, ?_⟩
    subst a'; subst b'; subst c'; subst d'
    linear_combination heq
  apply reflected_fourfoldDifference_rep
    (C := (C : Set ℤ)) (u := v)
  · intro a ha
    exact (hC a (by simpa using ha)).2.1
  · intro a ha
    exact (hC a (by simpa using ha)).2.2
  · exact hdiffC
end Erdos336
end

-- MODULE PiecewiseBohrTransfer
section
namespace Erdos336.PiecewiseBohrTransfer
theorem thick_addFinite_of_patch_cover
    {K : Type*} {φ : ℤ → K} {U : Set K} {T P : Set ℤ} {S : Finset ℤ}
    (hT : (fun (T : Set ℤ) => (∀ F : Finset ℤ, ∃ a : ℤ, ∀ x ∈ F, a + x ∈ T : Prop)) T)
    (hpatch : ∀ n : ℤ, φ n ∈ U → n ∈ T → n ∈ P)
    (hcover : ∀ n : ℤ, ∃ s ∈ S, φ (n - s) ∈ U) :
    (fun (T : Set ℤ) => (∀ F : Finset ℤ, ∃ a : ℤ, ∀ x ∈ F, a + x ∈ T : Prop)) ((fun (P : Set ℤ) (S : Finset ℤ) => ({n | ∃ p ∈ P, ∃ s ∈ S, n = p + s} : Set ℤ)) P S) := by
  intro F
  let Q : Finset ℤ := (F ×ˢ S).image (fun z : ℤ × ℤ => z.1 - z.2)
  obtain ⟨a, ha⟩ := hT Q
  refine ⟨a, ?_⟩
  intro x hx
  obtain ⟨s, hs, hU⟩ := hcover (a + x)
  have hxs : x - s ∈ Q := by
    apply Finset.mem_image.mpr
    exact ⟨(x, s), Finset.mem_product.mpr ⟨hx, hs⟩, rfl⟩
  have hmemT : (a + x) - s ∈ T := by
    convert ha (x - s) hxs using 1; ring
  have hmemP : (a + x) - s ∈ P := hpatch ((a + x) - s) hU hmemT
  exact ⟨(a + x) - s, hmemP, s, hs, by ring⟩
theorem repThick_of_patch_cover
    {K : Type*} {φ : ℤ → K} {U : Set K} {T P D : Set ℤ}
    {S : Finset ℤ} {q k : ℕ}
    (hT : (fun (T : Set ℤ) => (∀ F : Finset ℤ, ∃ a : ℤ, ∀ x ∈ F, a + x ∈ T : Prop)) T)
    (hpatch : ∀ n : ℤ, φ n ∈ U → n ∈ T → n ∈ P)
    (hcover : ∀ n : ℤ, ∃ s ∈ S, φ (n - s) ∈ U)
    (hPrep : ∀ p ∈ P, (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D q p)
    (hSrep : ∀ s ∈ S, (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D k s) :
    (fun (D : Set ℤ) (k : ℕ) => (∀ F : Finset ℤ, ∃ a : ℤ, ∀ x ∈ F, (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D k (a + x) : Prop)) D (q + k) := by
  have hsumThick : (fun (T : Set ℤ) => (∀ F : Finset ℤ, ∃ a : ℤ, ∀ x ∈ F, a + x ∈ T : Prop)) ((fun (P : Set ℤ) (S : Finset ℤ) => ({n | ∃ p ∈ P, ∃ s ∈ S, n = p + s} : Set ℤ)) P S) :=
    thick_addFinite_of_patch_cover hT hpatch hcover
  intro F
  obtain ⟨a, ha⟩ := hsumThick F
  refine ⟨a, ?_⟩
  intro x hx
  obtain ⟨p, hp, s, hs, hpx⟩ := ha x hx
  obtain ⟨ps, hpslen, hpsmem, hpsum⟩ := hPrep p hp
  obtain ⟨ss, hsslen, hssmem, hssum⟩ := hSrep s hs
  refine ⟨ps ++ ss, ?_, ?_, ?_⟩
  · simp [hpslen, hsslen]
  · intro y hy
    simp only [List.mem_append] at hy
    exact hy.elim (hpsmem y) (hssmem y)
  · simp [hpsum, hssum, hpx]
end Erdos336.PiecewiseBohrTransfer
end

-- MODULE LocalBohrReassembly
section
namespace Erdos336
open PiecewiseBohrTransfer
theorem piecewise_patch_of_local_orbit_patterns
    {K : Type*} [NormedAddCommGroup K] [CompactSpace K]
    (φ : ℤ →+ K) {U : Set K} {P : Set ℤ}
    (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hlocal : ∀ R : ℕ, ∃ c : ℤ, ∀ x : ℤ,
      x.natAbs ≤ R → φ x ∈ U → x + c ∈ P) :
    ∃ W : Set K, ∃ T : Set ℤ,
      IsOpen W ∧ W.Nonempty ∧ (fun (T : Set ℤ) => (∀ F : Finset ℤ, ∃ a : ℤ, ∀ x ∈ F, a + x ∈ T : Prop)) T ∧
      ∀ n : ℤ, φ n ∈ W → n ∈ T → n ∈ P := by
  choose c hc using hlocal
  obtain ⟨z, σ, hσmono, hσlim⟩ :=
    CompactSpace.tendsto_subseq (fun R : ℕ => φ (c R))
  obtain ⟨u, huU⟩ := hUne
  obtain ⟨ε, hεpos, hballU⟩ := (Metric.isOpen_iff.mp hUopen) u huU
  have hthird : 0 < ε / 3 := by positivity
  have hconv : ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ‖φ (c (σ j)) - z‖ < ε / 3 := by
    rw [NormedAddCommGroup.tendsto_atTop] at hσlim
    simpa [Function.comp_def] using hσlim (ε / 3) hthird
  obtain ⟨J, hJ⟩ := hconv
  let W : Set K := Metric.ball (z + u) (ε / 3)
  let T : Set ℤ := {n | ∃ j : ℕ, J ≤ j ∧ ∃ x : ℤ,
    x.natAbs ≤ σ j ∧ n = x + c (σ j)}
  refine ⟨W, T, Metric.isOpen_ball, ?_, ?_, ?_⟩
  · exact ⟨z + u, Metric.mem_ball_self hthird⟩
  · intro F
    let R : ℕ := F.sup Int.natAbs
    let j : ℕ := max J R
    refine ⟨c (σ j), ?_⟩
    intro x hxF
    have hxR : x.natAbs ≤ R := Finset.le_sup hxF
    have hjJ : J ≤ j := le_max_left _ _
    have hRj : R ≤ j := le_max_right _ _
    have hjσ : j ≤ σ j := hσmono.le_apply
    refine ⟨j, hjJ, x, ?_, by omega⟩
    omega
  · intro n hnW hnT
    obtain ⟨j, hjJ, x, hxσ, rfl⟩ := hnT
    apply hc (σ j) x hxσ
    apply hballU
    have hshift : ‖φ (c (σ j)) - z‖ < ε / 3 := hJ j hjJ
    have hnclose : ‖φ (x + c (σ j)) - (z + u)‖ < ε / 3 := by
      simpa [W, Metric.mem_ball, dist_eq_norm] using hnW
    have hid : φ x - u =
        (φ (x + c (σ j)) - (z + u)) + (z - φ (c (σ j))) := by
      simp only [map_add]
      abel
    rw [Metric.mem_ball, dist_eq_norm, hid]
    calc
      ‖φ (x + c (σ j)) - (z + u) + (z - φ (c (σ j)))‖
          ≤ ‖φ (x + c (σ j)) - (z + u)‖ + ‖z - φ (c (σ j))‖ := norm_add_le _ _
      _ < ε / 3 + ε / 3 := by
        gcongr
        calc
          ‖z - φ (c (σ j))‖ = ‖φ (c (σ j)) - z‖ := norm_sub_rev _ _
          _ < ε / 3 := hshift
      _ < ε := by linarith
end Erdos336
end

-- MODULE CompactProjection
section
namespace Erdos336
open scoped Pointwise
private lemma mem_nsmul_of_zRep
    {D : Set ℤ} {M : ℕ} {s : ℤ} (hs : (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D M s) :
    s ∈ M • D := by
  obtain ⟨xs, hlen, hxmem, hxsum⟩ := hs
  subst M
  rw [Set.mem_nsmul]
  let f : Fin xs.length → D := fun i =>
    ⟨xs.get i, hxmem (xs.get i) (List.get_mem xs i)⟩
  refine ⟨f, ?_⟩
  change (List.ofFn (fun i : Fin xs.length => xs.get i)).sum = s
  rw [List.ofFn_get]
  exact hxsum
private lemma compact_nsmul
    {K : Type*} [TopologicalSpace K] [AddCommGroup K]
    [IsTopologicalAddGroup K] {A : Set K} (hA : IsCompact A) :
    ∀ M : ℕ, IsCompact (M • A) := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
      rw [succ_nsmul]
      exact ih.add hA
theorem dense_image_int_tail
    {K : Type*} [TopologicalSpace K] [AddCommGroup K]
    [IsTopologicalAddGroup K] [CompactSpace K]
    (φ : ℤ →+ K) (hdense : DenseRange φ) (N : ℤ) :
    Dense (φ '' {n : ℤ | N ≤ n}) := by
  let α : K := φ 1
  have hmap (z : ℤ) : φ z = z • α := by
    dsimp [α]
    rw [← map_zsmul]
    simp
  have hdenseNat : Dense (Set.range (fun k : ℕ => k • α)) := by
    rw [dense_iff_closure_eq]
    rw [← closure_range_zsmul_eq_nsmul α]
    have hz : Set.range (fun z : ℤ => z • α) = Set.range φ := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨z, hmap z⟩
      · rintro ⟨z, rfl⟩
        exact ⟨z, (hmap z).symm⟩
    rw [hz]
    exact (dense_iff_closure_eq.mp hdense)
  let N0 : ℕ := N.toNat
  have hshift : Dense ((φ (N0 : ℤ)) +ᵥ Set.range (fun k : ℕ => k • α)) :=
    hdenseNat.vadd (φ (N0 : ℤ))
  apply hshift.mono
  intro y hy
  obtain ⟨z, ⟨k, rfl⟩, rfl⟩ := hy
  refine ⟨(N0 : ℤ) + k, ?_, ?_⟩
  · change N ≤ (N0 : ℤ) + (k : ℤ)
    have hNN0 : N ≤ (N0 : ℤ) := by
      rcases le_total 0 N with hNpos | hNneg
      · dsimp [N0]
        rw [Int.toNat_of_nonneg hNpos]
      · have hz : (0 : ℤ) ≤ (N0 : ℤ) := by positivity
        omega
    omega
  · rw [map_add]
    congr 1
    simpa using hmap (k : ℤ)
private lemma zRep_union_extra_of_oneExtra
    {D : Set ℤ} {c n : ℤ} {h : ℕ}
    (hrep : ∃ j : ℕ, j ≤ h ∧
      (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D (h - j) (n - (j : ℤ) * c)) :
    (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) (D ∪ {c}) h n := by
  obtain ⟨j, hjh, xs, hlen, hxmem, hxsum⟩ := hrep
  let ys := xs ++ List.replicate j c
  refine ⟨ys, ?_, ?_, ?_⟩
  · simp [ys, hlen]
    omega
  · intro x hx
    simp only [ys, List.mem_append, List.mem_replicate] at hx
    rcases hx with hx | ⟨_, rfl⟩
    · exact Or.inl (hxmem x hx)
    · exact Or.inr rfl
  · simp [ys, hxsum]
theorem closed_parent_power_eq_univ_of_eventuallyWithOneExtra
    {K : Type*} [TopologicalSpace K] [AddCommGroup K]
    [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    (φ : ℤ →+ K) (hdense : DenseRange φ)
    {D : Set ℤ} {c : ℤ} {h : ℕ}
    (hparent : (fun (D : Set ℤ) (c : ℤ) (h : ℕ) => (∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∃ j : ℕ, j ≤ h ∧ (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D (h - j) (n - (j : ℤ) * c) : Prop)) D c h) :
    h • (closure (φ '' D) ∪ {φ c}) = (Set.univ : Set K) := by
  obtain ⟨N, hN⟩ := hparent
  let E : Set K := closure (φ '' D) ∪ {φ c}
  have hcompactE : IsCompact E :=
    isClosed_closure.isCompact.union (isCompact_singleton)
  have hcompactC : IsCompact (h • E) := compact_nsmul hcompactE h
  have hclosedC : IsClosed (h • E) := hcompactC.isClosed
  have htail : φ '' {n : ℤ | N ≤ n} ⊆ h • E := by
    rintro y ⟨n, hn, rfl⟩
    have hnrep : (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) (D ∪ {c}) h n :=
      zRep_union_extra_of_oneExtra (hN n hn)
    have hnmem : n ∈ h • (D ∪ {c}) := mem_nsmul_of_zRep hnrep
    have himage : φ n ∈ h • (φ '' (D ∪ {c})) := by
      rw [← Set.image_nsmul φ (D ∪ {c}) h]
      exact ⟨n, hnmem, rfl⟩
    apply Set.nsmul_subset_nsmul_left ?_ himage
    intro z hz
    obtain ⟨a, ha, rfl⟩ := hz
    rcases ha with ha | rfl
    · exact Or.inl (subset_closure ⟨a, ha, rfl⟩)
    · exact Or.inr rfl
  apply Set.eq_univ_of_forall
  intro y
  have hdTail := dense_image_int_tail φ hdense N
  have hyclosure : y ∈ closure (φ '' {n : ℤ | N ≤ n}) :=
    dense_iff_closure_eq.mp hdTail ▸ Set.mem_univ y
  exact hclosedC.closure_subset_iff.mpr htail hyclosure
theorem closed_power_eq_univ_of_eventuallyExactlyZ
    {K : Type*} [TopologicalSpace K] [AddCommGroup K]
    [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    (φ : ℤ →+ K) (hdense : DenseRange φ)
    {D : Set ℤ} {M : ℕ} (hD : (fun (D : Set ℤ) (k : ℕ) => (∃ N : ℤ, ∀ n : ℤ, N ≤ n → (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D k n : Prop)) D M) :
    M • closure (φ '' D) = (Set.univ : Set K) := by
  obtain ⟨N, hN⟩ := hD
  let C : Set K := M • closure (φ '' D)
  have hcompactE : IsCompact (closure (φ '' D)) :=
    isClosed_closure.isCompact
  have hcompactC : IsCompact C := compact_nsmul hcompactE M
  have hclosedC : IsClosed C := hcompactC.isClosed
  have htail : φ '' {n : ℤ | N ≤ n} ⊆ C := by
    rintro y ⟨n, hn, rfl⟩
    have hnrep := hN n hn
    have hnmem : n ∈ M • D := mem_nsmul_of_zRep hnrep
    have himage : φ n ∈ M • (φ '' D) := by
      rw [← Set.image_nsmul φ D M]
      exact ⟨n, hnmem, rfl⟩
    exact Set.nsmul_subset_nsmul_left subset_closure himage
  apply Set.eq_univ_of_forall
  intro y
  have hdTail := dense_image_int_tail φ hdense N
  have hyclosure : y ∈ closure (φ '' {n : ℤ | N ≤ n}) :=
    dense_iff_closure_eq.mp hdTail ▸ Set.mem_univ y
  exact hclosedC.closure_subset_iff.mpr htail hyclosure
end Erdos336
end

-- MODULE Basic
section
namespace Erdos336
section FiniteDictionary
variable {G : Type*} [AddCommGroup G]
theorem groupRepExactly_of_atMost_of_zero {A : Set G} {k : ℕ} {x : G}
    (h : (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ j ≤ k, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A j x : Prop)) A k x) (hzero : 0 ∈ A) :
    (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A k x := by
  obtain ⟨j, hjk, xs, hlen, hmem, hsum⟩ := h
  refine ⟨xs ++ List.replicate (k - j) 0, ?_, ?_, ?_⟩
  · simp only [List.length_append, hlen, List.length_replicate]
    omega
  · intro y hy
    simp only [List.mem_append, List.mem_replicate] at hy
    rcases hy with hy | ⟨_, rfl⟩
    · exact hmem y hy
    · exact hzero
  · simp [hsum]
end FiniteDictionary
end Erdos336
end

-- MODULE OrbitApproximation
section
namespace Erdos336
theorem exists_initial_orbit_net_and_return
    {K : Type*} [MetricSpace K] [AddCommGroup K]
    [IsTopologicalAddGroup K] [CompactSpace K]
    (φ : ℤ →+ K) (hdense : DenseRange φ)
    {ε : ℝ} (hε : 0 < ε) (L : ℕ) :
    ∃ N : ℕ,
      L < N ∧
      dist (φ (N : ℤ)) 0 < ε ∧
      ∀ y : K, ∃ r : ℕ, r < N ∧ dist (φ (r : ℤ)) y < ε := by
  have hdenseNat : Dense (φ '' {z : ℤ | 0 ≤ z}) :=
    dense_image_int_tail φ hdense 0
  let V : ℕ → Set K := fun r => Metric.ball (φ (r : ℤ)) ε
  have hVopen : ∀ r : ℕ, IsOpen (V r) := fun r => Metric.isOpen_ball
  have hcover : (Set.univ : Set K) ⊆ ⋃ r : ℕ, V r := by
    intro y hy
    have hballOpen : IsOpen (Metric.ball y ε) := Metric.isOpen_ball
    have hballNe : (Metric.ball y ε).Nonempty :=
      ⟨y, Metric.mem_ball_self hε⟩
    obtain ⟨x, hximage, hxy⟩ :=
      hdenseNat.exists_mem_open hballOpen hballNe
    obtain ⟨z, hznonneg, rfl⟩ := hximage
    let r := z.toNat
    have hzr : (r : ℤ) = z := by
      dsimp [r]
      rw [Int.toNat_of_nonneg hznonneg]
    apply Set.mem_iUnion.mpr
    refine ⟨r, ?_⟩
    dsimp [V]
    rw [hzr]
    simpa [dist_comm] using hxy
  obtain ⟨T, hTcover⟩ :=
    CompactSpace.isCompact_univ.elim_finite_subcover V hVopen hcover
  let B : ℕ := max L (T.sum (fun x : ℕ => x) + 1)
  have hdenseTail : Dense (φ '' {z : ℤ | ((B + 1 : ℕ) : ℤ) ≤ z}) :=
    dense_image_int_tail φ hdense ((B + 1 : ℕ) : ℤ)
  have hzeroBallOpen : IsOpen (Metric.ball (0 : K) ε) := Metric.isOpen_ball
  have hzeroBallNe : (Metric.ball (0 : K) ε).Nonempty :=
    ⟨0, Metric.mem_ball_self hε⟩
  obtain ⟨x, hximage, hxball⟩ :=
    hdenseTail.exists_mem_open hzeroBallOpen hzeroBallNe
  obtain ⟨z, hzlarge, rfl⟩ := hximage
  have hznonneg : 0 ≤ z := by
    have hbase : (0 : ℤ) ≤ ((B + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
    exact hbase.trans hzlarge
  let N := z.toNat
  have hNz : (N : ℤ) = z := by
    dsimp [N]
    rw [Int.toNat_of_nonneg hznonneg]
  refine ⟨N, ?_, ?_, ?_⟩
  · have hBL : L ≤ B := Nat.le_max_left _ _
    have hBN : B < N := by
      have hle : B + 1 ≤ N := by
        rw [← Int.ofNat_le]
        rw [hNz]
        exact hzlarge
      omega
    omega
  · rw [hNz]
    exact hxball
  · intro y
    have hymem : y ∈ (Set.univ : Set K) := Set.mem_univ y
    have hycover := hTcover hymem
    simp only [Set.mem_iUnion] at hycover
    obtain ⟨r, hrT, hry⟩ := hycover
    refine ⟨r, ?_, ?_⟩
    · have hrle : r ≤ T.sum (fun x : ℕ => x) :=
        Finset.single_le_sum_of_canonicallyOrdered
          (f := fun x : ℕ => x) hrT
      have hrB : r < B := by
        have : T.sum (fun x : ℕ => x) + 1 ≤ B := Nat.le_max_right _ _
        omega
      have hBN : B < N := by
        have hle : B + 1 ≤ N := by
          rw [← Int.ofNat_le]
          rw [hNz]
          exact hzlarge
        omega
      omega
    · simpa [V, dist_comm] using hry
end Erdos336
end

-- MODULE CyclicWrap
section
namespace Erdos336
private lemma sum_zmod_vals_le {N : ℕ} [NeZero N]
    (xs : List (ZMod N)) :
    (xs.map ZMod.val).sum ≤ xs.length * N := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hx : x.val ≤ N := Nat.le_of_lt (ZMod.val_lt x)
      calc
        x.val + (xs.map ZMod.val).sum ≤ N + xs.length * N :=
          Nat.add_le_add hx ih
        _ = (Nat.succ xs.length) * N := by
          rw [Nat.succ_mul]
          omega
private lemma cast_sum_zmod_vals {N : ℕ} [NeZero N]
    (xs : List (ZMod N)) :
    (((xs.map ZMod.val).sum : ℕ) : ZMod N) = xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
      rw [ZMod.natCast_zmod_val]
theorem exists_bounded_wrap_count
    {N : ℕ} [NeZero N] (r d : ZMod N) (xs : List (ZMod N))
    (heq : d + xs.sum = r) :
    ∃ t : ℕ, t ≤ xs.length ∧
      d.val + (xs.map ZMod.val).sum = r.val + t * N := by
  let S := d.val + (xs.map ZMod.val).sum
  have hcast : (S : ZMod N) = (r.val : ZMod N) := by
    dsimp [S]
    rw [Nat.cast_add]
    rw [cast_sum_zmod_vals, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    exact heq
  have hmod : S % N = r.val % N :=
    (ZMod.natCast_eq_natCast_iff' S r.val N).mp hcast
  have hrmod : r.val % N = r.val := Nat.mod_eq_of_lt (ZMod.val_lt r)
  have hSbound : S < (xs.length + 1) * N := by
    dsimp [S]
    have hd := ZMod.val_lt d
    have hs := sum_zmod_vals_le xs
    nlinarith
  let t := S / N
  have ht : t ≤ xs.length := by
    dsimp [t]
    have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul hN).2 (by simpa [Nat.add_comm] using hSbound)
  refine ⟨t, ht, ?_⟩
  have hdiv := (Nat.mod_add_div S N).symm
  rw [hmod, hrmod] at hdiv
  dsimp [t]
  calc
    S = r.val + N * (S / N) := hdiv
    _ = r.val + (S / N) * N := by ring
end Erdos336
end

-- MODULE CyclicWrapNorm
section
namespace Erdos336
private lemma map_sum_zmod_vals
    {K : Type*} [AddCommGroup K] (φ : ℤ →+ K)
    {N : ℕ} (xs : List (ZMod N)) :
    (xs.map (fun a => φ (a.val : ℤ))).sum =
      φ ((xs.map ZMod.val).sum : ℤ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add, map_add]
theorem norm_cyclic_wrap_error
    {K : Type*} [SeminormedAddCommGroup K] (φ : ℤ →+ K)
    {N : ℕ} [NeZero N] (r d : ZMod N) (xs : List (ZMod N))
    (heq : d + xs.sum = r) :
    ‖φ (d.val : ℤ) + (xs.map (fun a => φ (a.val : ℤ))).sum -
        φ (r.val : ℤ)‖ ≤ (xs.length : ℝ) * ‖φ (N : ℤ)‖ := by
  obtain ⟨t, ht, hwrap⟩ := exists_bounded_wrap_count r d xs heq
  have hφ :
      φ (d.val : ℤ) + (xs.map (fun a => φ (a.val : ℤ))).sum =
        φ (r.val : ℤ) + t • φ (N : ℤ) := by
    rw [map_sum_zmod_vals]
    have hwrapZ :
        (d.val : ℤ) + ((xs.map ZMod.val).sum : ℤ) =
          (r.val : ℤ) + (t : ℤ) * (N : ℤ) := by exact_mod_cast hwrap
    rw [← map_add, hwrapZ, map_add]
    congr 1
    simpa [nsmul_eq_mul] using (AddMonoidHom.map_nsmul φ t (N : ℤ))
  rw [hφ]
  simp only [add_sub_cancel_left]
  calc
    ‖t • φ (N : ℤ)‖ ≤ (t : ℝ) * ‖φ (N : ℤ)‖ := norm_nsmul_le
    _ ≤ (xs.length : ℝ) * ‖φ (N : ℤ)‖ := by
      gcongr
end Erdos336
end

-- MODULE CyclicApproximationHelpers
section
namespace Erdos336
private lemma approximate_list
    {K : Type*} [SeminormedAddCommGroup K]
    (φ : ℤ →+ K) {N : ℕ} {F : Set K} {A : Set (ZMod N)} {η : ℝ}
    (_hη : 0 ≤ η)
    (happrox : ∀ y ∈ F, ∃ a ∈ A, ‖φ (a.val : ℤ) - y‖ ≤ η)
    (ys : List K) (hys : ∀ y ∈ ys, y ∈ F) :
    ∃ xs : List (ZMod N),
      xs.length = ys.length ∧
      (∀ a ∈ xs, a ∈ A) ∧
      ‖(xs.map (fun a => φ (a.val : ℤ))).sum - ys.sum‖ ≤
        (ys.length : ℝ) * η := by
  induction ys with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons y ys ih =>
      obtain ⟨a, haA, hay⟩ := happrox y (hys y (by simp))
      have htail : ∀ z ∈ ys, z ∈ F := by
        intro z hz
        exact hys z (by simp [hz])
      obtain ⟨xs, hlen, hxmem, hxerr⟩ := ih htail
      refine ⟨a :: xs, by simp [hlen], ?_, ?_⟩
      · intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact haA
        · exact hxmem z hz
      · simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hrearrange :
            φ (a.val : ℤ) + (xs.map (fun z => φ (z.val : ℤ))).sum -
                (y + ys.sum) =
              (φ (a.val : ℤ) - y) +
                ((xs.map (fun z => φ (z.val : ℤ))).sum - ys.sum) := by abel
        rw [hrearrange]
        calc
          ‖(φ (a.val : ℤ) - y) +
              ((xs.map (fun z => φ (z.val : ℤ))).sum - ys.sum)‖ ≤
              ‖φ (a.val : ℤ) - y‖ +
                ‖(xs.map (fun z => φ (z.val : ℤ))).sum - ys.sum‖ :=
            norm_add_le _ _
          _ ≤ η + (ys.length : ℝ) * η := add_le_add hay hxerr
          _ = (Nat.succ ys.length : ℝ) * η := by
            push_cast
            ring
theorem approximate_group_rep_by_residues
    {K : Type*} [SeminormedAddCommGroup K]
    (φ : ℤ →+ K) {N : ℕ} {F : Set K} {A : Set (ZMod N)}
    {η : ℝ} (hη : 0 ≤ η)
    (happrox : ∀ y ∈ F, ∃ a ∈ A, ‖φ (a.val : ℤ) - y‖ ≤ η)
    {l : ℕ} {y : K} (hrep : (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) F l y) :
    ∃ xs : List (ZMod N),
      xs.length = l ∧
      (∀ a ∈ xs, a ∈ A) ∧
      ‖(xs.map (fun a => φ (a.val : ℤ))).sum - y‖ ≤ (l : ℝ) * η := by
  obtain ⟨ys, hlen, hymem, hysum⟩ := hrep
  obtain ⟨xs, hxslen, hxmem, hxerr⟩ :=
    approximate_list φ hη happrox ys hymem
  refine ⟨xs, by simpa [hlen] using hxslen, hxmem, ?_⟩
  simpa [hlen, hysum] using hxerr
theorem approximate_residue_rep_by_group
    {K : Type*} [SeminormedAddCommGroup K]
    (φ : ℤ →+ K) {N : ℕ} {A : Set (ZMod N)} {E : Set K}
    {η : ℝ} (_hη : 0 ≤ η)
    (happrox : ∀ a ∈ A, ∃ e ∈ E, ‖φ (a.val : ℤ) - e‖ ≤ η)
    {l : ℕ} {r : ZMod N} (hrep : (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A l r) :
    ∃ xs : List (ZMod N), ∃ es : List K,
      xs.length = l ∧
      (∀ a ∈ xs, a ∈ A) ∧
      xs.sum = r ∧
      es.length = l ∧
      (∀ e ∈ es, e ∈ E) ∧
      ‖(xs.map (fun a => φ (a.val : ℤ))).sum - es.sum‖ ≤
        (l : ℝ) * η := by
  obtain ⟨xs, hlen, hxmem, hxsum⟩ := hrep
  have hrecursive : ∀ (xs : List (ZMod N)),
      (∀ a ∈ xs, a ∈ A) →
      ∃ es : List K,
        es.length = xs.length ∧
        (∀ e ∈ es, e ∈ E) ∧
        ‖(xs.map (fun a => φ (a.val : ℤ))).sum - es.sum‖ ≤
          (xs.length : ℝ) * η := by
    intro zs hzmem
    induction zs with
    | nil => exact ⟨[], by simp, by simp, by simp⟩
    | cons a zs ih =>
        obtain ⟨e, heE, hae⟩ := happrox a (hzmem a (by simp))
        have htail : ∀ z ∈ zs, z ∈ A := by
          intro z hz
          exact hzmem z (by simp [hz])
        obtain ⟨es, hlen', hemem, herr⟩ := ih htail
        refine ⟨e :: es, by simp [hlen'], ?_, ?_⟩
        · intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact heE
          · exact hemem z hz
        · simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hrearrange :
              φ (a.val : ℤ) + (zs.map (fun z => φ (z.val : ℤ))).sum -
                  (e + es.sum) =
                (φ (a.val : ℤ) - e) +
                  ((zs.map (fun z => φ (z.val : ℤ))).sum - es.sum) := by abel
          rw [hrearrange]
          calc
            ‖(φ (a.val : ℤ) - e) +
                ((zs.map (fun z => φ (z.val : ℤ))).sum - es.sum)‖ ≤
                ‖φ (a.val : ℤ) - e‖ +
                  ‖(zs.map (fun z => φ (z.val : ℤ))).sum - es.sum‖ :=
              norm_add_le _ _
            _ ≤ η + (zs.length : ℝ) * η := add_le_add hae herr
            _ = (Nat.succ zs.length : ℝ) * η := by push_cast; ring
  obtain ⟨es, heslen, hemem, herr⟩ := hrecursive xs hxmem
  refine ⟨xs, es, hlen, hxmem, hxsum, by simpa [hlen] using heslen,
    hemem, ?_⟩
  simpa [hlen] using herr
end Erdos336
end

-- MODULE CyclicCompactApproximation
section
namespace Erdos336
open scoped Pointwise
private lemma compact_nsmul'
    {K : Type*} [TopologicalSpace K] [AddCommGroup K]
    [IsTopologicalAddGroup K] {E : Set K} (hE : IsCompact E) :
    ∀ M : ℕ, IsCompact (M • E) := by
  intro M
  induction M with
  | zero => simp
  | succ M ih => rw [succ_nsmul]; exact ih.add hE
private lemma groupRep_of_mem_nsmul
    {K : Type*} [AddCommGroup K] {E : Set K} {M : ℕ} {y : K}
    (hy : y ∈ M • E) : (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) E M y := by
  rw [Set.mem_nsmul] at hy
  obtain ⟨f, hf⟩ := hy
  let xs : List K := List.ofFn (fun i : Fin M => (f i : K))
  exact ⟨xs, by simp [xs], by
    intro x hx
    simp only [xs, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (f i).2, hf⟩
private lemma mem_nsmul_of_groupRep
    {K : Type*} [AddCommGroup K] {E : Set K} {M : ℕ} {y : K}
    (hy : (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) E M y) : y ∈ M • E := by
  obtain ⟨xs, hlen, hxmem, hxsum⟩ := hy
  subst M
  rw [Set.mem_nsmul]
  let f : Fin xs.length → E := fun i =>
    ⟨xs.get i, hxmem (xs.get i) (List.get_mem xs i)⟩
  refine ⟨f, ?_⟩
  change (List.ofFn (fun i : Fin xs.length => xs.get i)).sum = y
  rw [List.ofFn_get]
  exact hxsum
theorem compact_removal_of_cyclic_bound
    {K : Type*} [NormedAddCommGroup K] [CompactSpace K]
    (φ : ℤ →+ K) (hdense : DenseRange φ)
    {E : Set K} {x : K} {h q M : ℕ}
    (hEclosed : IsClosed E) (hzero : 0 ∈ E)
    (hparent : ∀ y : K, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) (E ∪ {x}) h y)
    (hexact : ∀ y : K, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) E q y)
    (hcyclic : (fun (h M : ℕ) => (∀ (N : ℕ), 0 < N → ∀ (A : Set (ZMod N)) (x : ZMod N), 0 ∈ A → (∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) (A ∪ {x}) h y) → (∃ q : ℕ, ∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A q y) → ∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A M y : Prop)) (h + 1) M) :
    ∀ y : K, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) E M y := by
  intro y
  have hEcompact : IsCompact E := hEclosed.isCompact
  have hpowerCompact : IsCompact (M • E) := compact_nsmul' hEcompact M
  have hpowerClosed : IsClosed (M • E) := hpowerCompact.isClosed
  apply groupRep_of_mem_nsmul
  rw [Metric.mem_of_closed' hpowerClosed]
  intro ε hε
  let C : ℕ := h + q + M + 1
  let δ : ℝ := ε / (8 * ((C : ℝ) + 1))
  let η : ℝ := δ / (8 * ((C : ℝ) + 1))
  have hCpos : (0 : ℝ) < (C : ℝ) + 1 := by positivity
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hηpos : 0 < η := by dsimp [η]; positivity
  have hηδ : η < δ := by
    dsimp [η]
    have : (1 : ℝ) < 8 * ((C : ℝ) + 1) := by nlinarith [hCpos]
    exact div_lt_self hδpos this
  obtain ⟨N, hNpos, hreturn, hnet⟩ :=
    exists_initial_orbit_net_and_return φ hdense hηpos 0
  have : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  have hreturnNorm : ‖φ (N : ℤ)‖ < η := by
    simpa [dist_eq_norm] using hreturn
  have hnetNorm : ∀ z : K, ∃ r : ℕ, r < N ∧ ‖φ (r : ℤ) - z‖ < η := by
    intro z
    obtain ⟨r, hrN, hrz⟩ := hnet z
    exact ⟨r, hrN, by simpa [dist_eq_norm] using hrz⟩
  let A : Set (ZMod N) := (fun {K : Type _} [SeminormedAddCommGroup K] (φ : ℤ →+ K) (N : ℕ) (E : Set K) (δ : ℝ) => ({a | ∃ e ∈ E, ‖φ (a.val : ℤ) - e‖ < δ} : Set (ZMod N))) φ N E δ
  obtain ⟨rx, hrxN, hrx⟩ := hnetNorm x
  let zx : ZMod N := (rx : ZMod N)
  have hzxval : zx.val = rx := by
    dsimp [zx]
    exact ZMod.val_natCast_of_lt hrxN
  have happroxE : ∀ z ∈ E, ∃ a ∈ A, ‖φ (a.val : ℤ) - z‖ ≤ η := by
    intro z hzE
    obtain ⟨r, hrN, hrz⟩ := hnetNorm z
    let a : ZMod N := (r : ZMod N)
    have haval : a.val = r := ZMod.val_natCast_of_lt hrN
    refine ⟨a, ?_, le_of_lt ?_⟩
    · exact ⟨z, hzE, by rw [haval]; exact hrz.trans hηδ⟩
    · rw [haval]
      exact hrz
  have happroxParent : ∀ z ∈ E ∪ {x},
      ∃ a ∈ A ∪ {zx}, ‖φ (a.val : ℤ) - z‖ ≤ η := by
    intro z hz
    rcases hz with hzE | rfl
    · obtain ⟨a, haA, haerr⟩ := happroxE z hzE
      exact ⟨a, Or.inl haA, haerr⟩
    · refine ⟨zx, Or.inr rfl, le_of_lt ?_⟩
      rw [hzxval]
      exact hrx
  have hzeroA : (0 : ZMod N) ∈ A := by
    refine ⟨0, hzero, ?_⟩
    simp [hδpos]
  have hsmall (l : ℕ) (hl : l ≤ C) :
      (l : ℝ) * η + (l : ℝ) * η < δ := by
    dsimp [η]
    have hlR : (l : ℝ) ≤ C := by exact_mod_cast hl
    have hden : (0 : ℝ) < 8 * ((C : ℝ) + 1) := by positivity
    have hratio : 2 * (l : ℝ) / (8 * ((C : ℝ) + 1)) < 1 := by
      apply (div_lt_one hden).2
      nlinarith [hCpos]
    calc
      (l : ℝ) * (δ / (8 * ((C : ℝ) + 1))) +
          (l : ℝ) * (δ / (8 * ((C : ℝ) + 1))) =
        δ * (2 * (l : ℝ) / (8 * ((C : ℝ) + 1))) := by ring
      _ < δ * 1 := (mul_lt_mul_of_pos_left hratio hδpos)
      _ = δ := mul_one δ
  have discrepancy_mem (l : ℕ) (hl : l ≤ C)
      (r : ZMod N) (xs : List (ZMod N)) (hlen : xs.length = l)
      (herr : ‖(xs.map (fun a => φ (a.val : ℤ))).sum -
          φ (r.val : ℤ)‖ ≤ (l : ℝ) * η) :
      r - xs.sum ∈ A := by
    let d := r - xs.sum
    have heq : d + xs.sum = r := by dsimp [d]; abel
    have hwrap := norm_cyclic_wrap_error φ r d xs heq
    rw [hlen] at hwrap
    have hretle : ‖φ (N : ℤ)‖ ≤ η := le_of_lt hreturnNorm
    have hwrap' :
        ‖φ (d.val : ℤ) + (xs.map (fun a => φ (a.val : ℤ))).sum -
            φ (r.val : ℤ)‖ ≤ (l : ℝ) * η :=
      hwrap.trans (mul_le_mul_of_nonneg_left hretle (by positivity))
    refine ⟨0, hzero, ?_⟩
    have hrearrange :
        φ (d.val : ℤ) =
          (φ (d.val : ℤ) + (xs.map (fun a => φ (a.val : ℤ))).sum -
              φ (r.val : ℤ)) -
            ((xs.map (fun a => φ (a.val : ℤ))).sum - φ (r.val : ℤ)) := by abel
    rw [sub_zero, hrearrange]
    calc
      ‖(φ (d.val : ℤ) + (xs.map (fun a => φ (a.val : ℤ))).sum -
              φ (r.val : ℤ)) -
            ((xs.map (fun a => φ (a.val : ℤ))).sum - φ (r.val : ℤ))‖ ≤
          ‖φ (d.val : ℤ) + (xs.map (fun a => φ (a.val : ℤ))).sum -
              φ (r.val : ℤ)‖ +
            ‖(xs.map (fun a => φ (a.val : ℤ))).sum - φ (r.val : ℤ)‖ :=
        norm_sub_le _ _
      _ ≤ (l : ℝ) * η + (l : ℝ) * η := add_le_add hwrap' herr
      _ < δ := hsmall l hl
  have hparentFinite : ∀ r : ZMod N,
      (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) (A ∪ {zx}) (h + 1) r := by
    intro r
    obtain ⟨xs, hlen, hxmem, hxerr⟩ :=
      approximate_group_rep_by_residues φ (le_of_lt hηpos)
        happroxParent (hparent (φ (r.val : ℤ)))
    let d := r - xs.sum
    have hdA : d ∈ A := by
      apply discrepancy_mem h (by dsimp [C]; omega) r xs hlen
      exact hxerr
    refine ⟨d :: xs, by simp [hlen], ?_, ?_⟩
    · intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact Or.inl hdA
      · exact hxmem a ha
    · simp [d]
  have hexactFinite : ∀ r : ZMod N,
      (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A (q + 1) r := by
    intro r
    obtain ⟨xs, hlen, hxmem, hxerr⟩ :=
      approximate_group_rep_by_residues φ (le_of_lt hηpos)
        happroxE (hexact (φ (r.val : ℤ)))
    let d := r - xs.sum
    have hdA : d ∈ A := by
      apply discrepancy_mem q (by dsimp [C]; omega) r xs hlen
      exact hxerr
    refine ⟨d :: xs, by simp [hlen], ?_, by simp [d]⟩
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact hdA
    · exact hxmem a ha
  have hfinite := hcyclic N hNpos A zx hzeroA hparentFinite
    ⟨q + 1, hexactFinite⟩
  obtain ⟨ry, hryN, hry⟩ := hnetNorm y
  let rtarget : ZMod N := (ry : ZMod N)
  have hryval : rtarget.val = ry := by
    dsimp [rtarget]
    exact ZMod.val_natCast_of_lt hryN
  obtain ⟨xs, es, hxslen, hxmem, hxsum, heslen, hemem, hxeerr⟩ :=
    approximate_residue_rep_by_group φ (le_of_lt hδpos)
      (fun a ha => by
        obtain ⟨e, heE, hae⟩ := ha
        exact ⟨e, heE, le_of_lt hae⟩)
      (hfinite rtarget)
  have hwrapFinal := norm_cyclic_wrap_error φ rtarget 0 xs (by simpa using hxsum)
  rw [hxslen] at hwrapFinal
  have hwrapFinal' :
      ‖(xs.map (fun a => φ (a.val : ℤ))).sum - φ (rtarget.val : ℤ)‖ ≤
        (M : ℝ) * η := by
    simpa using hwrapFinal.trans
      (mul_le_mul_of_nonneg_left (le_of_lt hreturnNorm) (by positivity))
  have hzmem : es.sum ∈ M • E := by
    apply mem_nsmul_of_groupRep
    exact ⟨es, heslen, hemem, rfl⟩
  refine ⟨es.sum, hzmem, ?_⟩
  rw [dist_eq_norm]
  have hry' : ‖φ (rtarget.val : ℤ) - y‖ < η := by
    rw [hryval]
    exact hry
  have hbound :
      ‖y - es.sum‖ ≤ η + (M : ℝ) * η + (M : ℝ) * δ := by
    have h1 : ‖y - φ (rtarget.val : ℤ)‖ ≤ η := by
      rw [norm_sub_rev]
      exact le_of_lt hry'
    have h2 :
        ‖φ (rtarget.val : ℤ) -
            (xs.map (fun a => φ (a.val : ℤ))).sum‖ ≤ (M : ℝ) * η := by
      rw [norm_sub_rev]
      exact hwrapFinal'
    have hrearrange :
        y - es.sum =
          (y - φ (rtarget.val : ℤ)) +
          (φ (rtarget.val : ℤ) -
            (xs.map (fun a => φ (a.val : ℤ))).sum) +
          ((xs.map (fun a => φ (a.val : ℤ))).sum - es.sum) := by abel
    rw [hrearrange]
    calc
      ‖(y - φ (rtarget.val : ℤ)) +
          (φ (rtarget.val : ℤ) -
            (xs.map (fun a => φ (a.val : ℤ))).sum) +
          ((xs.map (fun a => φ (a.val : ℤ))).sum - es.sum)‖ ≤
        ‖y - φ (rtarget.val : ℤ)‖ +
          ‖φ (rtarget.val : ℤ) -
            (xs.map (fun a => φ (a.val : ℤ))).sum‖ +
          ‖(xs.map (fun a => φ (a.val : ℤ))).sum - es.sum‖ := by
            calc
              _ ≤ ‖(y - φ (rtarget.val : ℤ)) +
                    (φ (rtarget.val : ℤ) -
                      (xs.map (fun a => φ (a.val : ℤ))).sum)‖ +
                    ‖(xs.map (fun a => φ (a.val : ℤ))).sum - es.sum‖ :=
                norm_add_le _ _
              _ ≤ (‖y - φ (rtarget.val : ℤ)‖ +
                    ‖φ (rtarget.val : ℤ) -
                      (xs.map (fun a => φ (a.val : ℤ))).sum‖) +
                    ‖(xs.map (fun a => φ (a.val : ℤ))).sum - es.sum‖ := by
                gcongr
                exact norm_add_le _ _
      _ ≤ η + (M : ℝ) * η + (M : ℝ) * δ := by
        exact add_le_add (add_le_add h1 h2) hxeerr
  apply lt_of_le_of_lt hbound
  dsimp [η, δ]
  have hMCnat : M ≤ C := by dsimp [C]; omega
  have hMC : (M : ℝ) ≤ (C : ℝ) := by exact_mod_cast hMCnat
  have hden : (0 : ℝ) < 8 * ((C : ℝ) + 1) := by positivity
  field_simp
  nlinarith [hMC, hCpos]
end Erdos336
end

-- MODULE CompactCover
section
namespace Erdos336
theorem finite_representable_patch_cover
    {K : Type*} [TopologicalSpace K] [AddCommGroup K]
    [IsTopologicalAddGroup K] [CompactSpace K]
    (φ : ℤ →+ K) {D : Set ℤ} {M : ℕ} {U : Set K}
    (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hdense : Dense (φ '' {s : ℤ | (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D M s})) :
    ∃ S : Finset ℤ,
      (∀ s ∈ S, (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D M s) ∧
      (∀ n : ℤ, ∃ s ∈ S, φ (n - s) ∈ U) := by
  let R := {s : ℤ | (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D M s}
  let V : R → Set K := fun s => {y | y - φ s.1 ∈ U}
  have hVopen : ∀ s : R, IsOpen (V s) := by
    intro s
    exact hUopen.preimage (continuous_sub_right (φ s.1))
  have hcoverK : (Set.univ : Set K) ⊆ ⋃ s : R, V s := by
    intro y hy
    let W : Set K := {x | y - x ∈ U}
    have hWopen : IsOpen W := by
      exact hUopen.preimage (continuous_const.sub continuous_id)
    have hWne : W.Nonempty := by
      obtain ⟨u, hu⟩ := hUne
      exact ⟨y - u, by simpa [W]⟩
    obtain ⟨x, hximage, hxW⟩ := hdense.exists_mem_open hWopen hWne
    obtain ⟨s, hsR, rfl⟩ := hximage
    apply Set.mem_iUnion.mpr
    refine ⟨⟨s, hsR⟩, ?_⟩
    exact hxW
  obtain ⟨T, hTcover⟩ :=
    CompactSpace.isCompact_univ.elim_finite_subcover V hVopen hcoverK
  let S : Finset ℤ := T.image (fun s : R => s.1)
  refine ⟨S, ?_, ?_⟩
  · intro s hs
    simp only [S, Finset.mem_image] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact t.2
  · intro n
    have hnmem : φ n ∈ (Set.univ : Set K) := Set.mem_univ _
    have hnsub := hTcover hnmem
    simp only [Set.mem_iUnion] at hnsub
    obtain ⟨t, htT, htV⟩ := hnsub
    refine ⟨t.1, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨t, htT, rfl⟩
    · change φ n - φ t.1 ∈ U at htV
      simpa using htV
end Erdos336
end

-- MODULE DenseExactPower
section
namespace Erdos336
open scoped Pointwise
private theorem nsmul_topological_closure_subset
    {K : Type*} [TopologicalSpace K] [AddCommGroup K]
    [IsTopologicalAddGroup K] (A : Set K) :
    ∀ M : ℕ, M • closure A ⊆ closure (M • A) := by
  intro M
  induction M with
  | zero => exact subset_closure
  | succ M ih =>
      rw [succ_nsmul]
      intro y hy
      obtain ⟨x, hx, z, hz, rfl⟩ := hy
      have hx' : x ∈ closure (M • A) := ih hx
      exact vadd_set_closure_subset (M • A) A ⟨x, hx', z, hz, rfl⟩
private theorem zRep_of_mem_nsmul
    {D : Set ℤ} {M : ℕ} {s : ℤ} (hs : s ∈ M • D) :
    (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D M s := by
  rw [Set.mem_nsmul] at hs
  obtain ⟨f, hf⟩ := hs
  let xs : List ℤ := List.ofFn (fun i : Fin M => (f i : ℤ))
  refine ⟨xs, by simp [xs], ?_, ?_⟩
  · intro x hx
    simp only [xs, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (f i).2
  · exact hf
theorem dense_representable_of_closed_power_cover
    {K : Type*} [TopologicalSpace K] [AddCommGroup K]
    [IsTopologicalAddGroup K]
    (φ : ℤ →+ K) {D : Set ℤ} {M : ℕ}
    (hcover : M • closure (φ '' D) = (Set.univ : Set K)) :
    Dense (φ '' {s : ℤ | (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D M s}) := by
  rw [dense_iff_closure_eq]
  apply Set.eq_univ_of_univ_subset
  intro y hy
  have hyclosed : y ∈ closure (M • (φ '' D)) := by
    apply nsmul_topological_closure_subset (φ '' D) M
    rw [hcover]
    exact Set.mem_univ y
  apply closure_mono ?_ hyclosed
  intro z hz
  rw [← Set.image_nsmul φ D M] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  exact ⟨s, zRep_of_mem_nsmul hs, rfl⟩
theorem finite_patch_cover_of_closed_power
    {K : Type*} [TopologicalSpace K] [AddCommGroup K]
    [IsTopologicalAddGroup K] [CompactSpace K]
    (φ : ℤ →+ K) {D : Set ℤ} {M : ℕ} {U : Set K}
    (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hpower : M • closure (φ '' D) = (Set.univ : Set K)) :
    ∃ S : Finset ℤ,
      (∀ s ∈ S, (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D M s) ∧
      (∀ n : ℤ, ∃ s ∈ S, φ (n - s) ∈ U) := by
  apply finite_representable_patch_cover φ hUopen hUne
  exact dense_representable_of_closed_power_cover φ hpower
end Erdos336
end

-- MODULE MasterTransference
section
namespace Erdos336
open PiecewiseBohrTransfer
end Erdos336
end

-- MODULE GeneralPatchTransference
section
namespace Erdos336
open scoped Pointwise
open PiecewiseBohrTransfer
private lemma groupRep_of_mem_nsmul_general
    {K : Type*} [AddCommGroup K] {E : Set K} {M : ℕ} {y : K}
    (hy : y ∈ M • E) : (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) E M y := by
  rw [Set.mem_nsmul] at hy
  obtain ⟨f, hf⟩ := hy
  let xs : List K := List.ofFn (fun i : Fin M => (f i : K))
  exact ⟨xs, by simp [xs], by
    intro z hz
    simp only [xs, List.mem_ofFn] at hz
    obtain ⟨i, rfl⟩ := hz
    exact (f i).2, hf⟩
private lemma mem_nsmul_of_groupRep_general
    {K : Type*} [AddCommGroup K] {E : Set K} {M : ℕ} {y : K}
    (hy : (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) E M y) : y ∈ M • E := by
  obtain ⟨xs, hlen, hxmem, hxsum⟩ := hy
  subst M
  rw [Set.mem_nsmul]
  let f : Fin xs.length → E := fun i =>
    ⟨xs.get i, hxmem (xs.get i) (List.get_mem xs i)⟩
  refine ⟨f, ?_⟩
  change (List.ofFn (fun i : Fin xs.length => xs.get i)).sum = y
  rw [List.ofFn_get]
  exact hxsum
theorem eventuallyExactlyZ_of_general_piecewise_patch
    {K : Type*} {φ : ℤ → K} {U : Set K} {T P D : Set ℤ}
    {S : Finset ℤ} {c : ℤ} {h M R : ℕ}
    (hzero : 0 ∈ D)
    (hparent : (fun (D : Set ℤ) (c : ℤ) (h : ℕ) => (∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∃ j : ℕ, j ≤ h ∧ (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D (h - j) (n - (j : ℤ) * c) : Prop)) D c h)
    (hT : (fun (T : Set ℤ) => (∀ F : Finset ℤ, ∃ a : ℤ, ∀ x ∈ F, a + x ∈ T : Prop)) T)
    (hpatch : ∀ n : ℤ, φ n ∈ U → n ∈ T → n ∈ P)
    (hcover : ∀ n : ℤ, ∃ s ∈ S, φ (n - s) ∈ U)
    (hPrep : ∀ p ∈ P, (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D R p)
    (hSrep : ∀ s ∈ S, (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D M s) :
    (fun (D : Set ℤ) (k : ℕ) => (∃ N : ℤ, ∀ n : ℤ, N ≤ n → (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D k n : Prop)) D (M + R + h) := by
  have hthickRep : (fun (D : Set ℤ) (k : ℕ) => (∀ F : Finset ℤ, ∃ a : ℤ, ∀ x ∈ F, (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D k (a + x) : Prop)) D (R + M) := by
    apply repThick_of_patch_cover hT hpatch hcover
    · exact hPrep
    · exact hSrep
  have hthick : (fun (D : Set ℤ) (k : ℕ) => (∀ F : Finset ℤ, ∃ a : ℤ, ∀ x ∈ F, (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D k (a + x) : Prop)) D (R + M) := hthickRep
  have hout := eventuallyExactlyZ_of_thick_of_oneExtra hzero hthick hparent
  convert hout using 1; omega
theorem eventuallyExactlyZ_of_compact_power_and_general_patch
    {K : Type*} [TopologicalSpace K] [AddCommGroup K]
    [IsTopologicalAddGroup K] [CompactSpace K]
    (φ : ℤ →+ K)
    {U : Set K} {T P D : Set ℤ} {c : ℤ} {h M R : ℕ}
    (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hzero : 0 ∈ D)
    (hparent : (fun (D : Set ℤ) (c : ℤ) (h : ℕ) => (∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∃ j : ℕ, j ≤ h ∧ (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D (h - j) (n - (j : ℤ) * c) : Prop)) D c h)
    (hT : (fun (T : Set ℤ) => (∀ F : Finset ℤ, ∃ a : ℤ, ∀ x ∈ F, a + x ∈ T : Prop)) T)
    (hpatch : ∀ n : ℤ, φ n ∈ U → n ∈ T → n ∈ P)
    (hPrep : ∀ p ∈ P, (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D R p)
    (hpower : M • closure (φ '' D) = (Set.univ : Set K)) :
    (fun (D : Set ℤ) (k : ℕ) => (∃ N : ℤ, ∀ n : ℤ, N ≤ n → (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D k n : Prop)) D (M + R + h) := by
  obtain ⟨S, hSrep, hcover⟩ :=
    finite_patch_cover_of_closed_power φ hUopen hUne hpower
  exact eventuallyExactlyZ_of_general_piecewise_patch hzero hparent hT
    hpatch hcover hPrep hSrep
theorem eventuallyExactlyZ_of_cyclic_bound_and_general_patch
    {K : Type*} [NormedAddCommGroup K] [CompactSpace K]
    (φ : ℤ →+ K) (hdense : DenseRange φ)
    {U : Set K} {T P D : Set ℤ} {c : ℤ} {h q M R : ℕ}
    (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hzero : 0 ∈ D)
    (hparent : (fun (D : Set ℤ) (c : ℤ) (h : ℕ) => (∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∃ j : ℕ, j ≤ h ∧ (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D (h - j) (n - (j : ℤ) * c) : Prop)) D c h)
    (hexact : (fun (D : Set ℤ) (k : ℕ) => (∃ N : ℤ, ∀ n : ℤ, N ≤ n → (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D k n : Prop)) D q)
    (hT : (fun (T : Set ℤ) => (∀ F : Finset ℤ, ∃ a : ℤ, ∀ x ∈ F, a + x ∈ T : Prop)) T)
    (hpatch : ∀ n : ℤ, φ n ∈ U → n ∈ T → n ∈ P)
    (hPrep : ∀ p ∈ P, (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D R p)
    (hcyclic : (fun (h M : ℕ) => (∀ (N : ℕ), 0 < N → ∀ (A : Set (ZMod N)) (x : ZMod N), 0 ∈ A → (∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) (A ∪ {x}) h y) → (∃ q : ℕ, ∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A q y) → ∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A M y : Prop)) (h + 1) M) :
    (fun (D : Set ℤ) (k : ℕ) => (∃ N : ℤ, ∀ n : ℤ, N ≤ n → (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D k n : Prop)) D (M + R + h) := by
  let E : Set K := closure (φ '' D)
  have hEclosed : IsClosed E := isClosed_closure
  have hzeroE : 0 ∈ E := by
    apply subset_closure
    exact ⟨0, hzero, by simp⟩
  have hparentPower : h • (E ∪ {φ c}) = (Set.univ : Set K) :=
    closed_parent_power_eq_univ_of_eventuallyWithOneExtra φ hdense hparent
  have hexactPower : q • E = (Set.univ : Set K) :=
    closed_power_eq_univ_of_eventuallyExactlyZ φ hdense hexact
  have hparentRep : ∀ y : K, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) (E ∪ {φ c}) h y := by
    intro y
    apply groupRep_of_mem_nsmul_general
    rw [hparentPower]
    exact Set.mem_univ y
  have hexactRep : ∀ y : K, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) E q y := by
    intro y
    apply groupRep_of_mem_nsmul_general
    rw [hexactPower]
    exact Set.mem_univ y
  have hMrep : ∀ y : K, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) E M y :=
    compact_removal_of_cyclic_bound φ hdense hEclosed hzeroE
      hparentRep hexactRep hcyclic
  have hMpower : M • E = (Set.univ : Set K) := by
    apply Set.eq_univ_of_forall
    intro y
    exact mem_nsmul_of_groupRep_general (hMrep y)
  exact eventuallyExactlyZ_of_compact_power_and_general_patch φ hUopen hUne
    hzero hparent hT hpatch hPrep hMpower
end Erdos336
end

-- MODULE AutomaticBohrPatch
section
namespace Erdos336
open PiecewiseBohrTransfer
theorem eventuallyExactlyZ_of_cyclic_bound_auto_patch
    {D : Set ℤ} {c : ℤ} {h q M : ℕ}
    (hzero : 0 ∈ D)
    (hparent : (fun (D : Set ℤ) (c : ℤ) (h : ℕ) => (∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∃ j : ℕ, j ≤ h ∧ (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D (h - j) (n - (j : ℤ) * c) : Prop)) D c h)
    (hexact : (fun (D : Set ℤ) (k : ℕ) => (∃ N : ℤ, ∀ n : ℤ, N ≤ n → (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D k n : Prop)) D q)
    (hcyclic : (fun (h M : ℕ) => (∀ (N : ℕ), 0 < N → ∀ (A : Set (ZMod N)) (x : ZMod N), 0 ∈ A → (∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) (A ∪ {x}) h y) → (∃ q : ℕ, ∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A q y) → ∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A M y : Prop)) (h + 1) M) :
    (fun (D : Set ℤ) (k : ℕ) => (∃ N : ℤ, ∀ n : ℤ, N ≤ n → (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D k n : Prop)) D (M + 4 * h + h) := by
  classical
  have hsynd := exactPowerEventuallySyndetic_of_oneExtra hzero hparent
  let s : ℕ := h + 1
  let qB : ℕ := 4 * s ^ 2
  let d : ℕ := 16 * qB ^ 3
  have hdata : ∀ R : ℕ,
      ∃ θ : Fin d → AddCircle (1 : ℝ), ∃ center : ℤ,
      ∀ x : ℤ, x.natAbs ≤ R →
        (∀ j : Fin d,
          ‖((AddCircle.toCircle (x • θ j) : Circle) : ℂ) - 1‖ ≤
            (1 / 2 : ℝ)) →
        (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D (4 * h) (center + x) := by
    simpa [s, qB, d] using
      exists_local_bohr_data_of_exactPowerEventuallySyndetic hsynd
  choose θseq center hθseq using hdata
  let G := Fin d → AddCircle (1 : ℝ)
  obtain ⟨θ, σ, hσmono, hσlim⟩ :=
    CompactSpace.tendsto_subseq (fun R : ℕ => θseq R)
  let ψ : ℤ →+ G := zmultiplesHom G θ
  let phaseNorm : G → Fin d → ℝ := fun a j =>
    ‖((AddCircle.toCircle (a j) : Circle) : ℂ) - 1‖
  let U : Set G := {a | ∀ j, phaseNorm a j < (1 / 4 : ℝ)}
  have hphase_cont (x : ℤ) (j : Fin d) :
      Continuous (fun a : G => phaseNorm (x • a) j) := by
    have hcoord : Continuous (fun a : G => x • a j) :=
      (continuous_apply j).zsmul x
    have hcircle : Continuous (fun a : G =>
        ((AddCircle.toCircle (x • a j) : Circle) : ℂ)) :=
      continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp hcoord)
    exact (hcircle.sub continuous_const).norm
  have hUopen : IsOpen U := by
    dsimp [U]
    rw [show {a : G | ∀ j, phaseNorm a j < (1 / 4 : ℝ)} =
        ⋂ j : Fin d, {a : G | phaseNorm a j < (1 / 4 : ℝ)} by
      ext a
      simp]
    apply isOpen_iInter_of_finite
    intro j
    have hcoord : Continuous (fun a : G =>
        ((AddCircle.toCircle (a j) : Circle) : ℂ)) :=
      continuous_subtype_val.comp
        (AddCircle.continuous_toCircle.comp (continuous_apply j))
    exact isOpen_lt ((hcoord.sub continuous_const).norm) continuous_const
  have hUzero : (0 : G) ∈ U := by
    intro j
    change ‖((AddCircle.toCircle (0 : AddCircle (1 : ℝ)) : Circle) : ℂ) - 1‖ <
      (1 / 4 : ℝ)
    rw [AddCircle.toCircle_zero]
    norm_num
  have hlocal : ∀ R : ℕ, ∃ z : ℤ, ∀ x : ℤ,
      x.natAbs ≤ R → ψ x ∈ U → x + z ∈ {n | (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D (4 * h) n} := by
    intro R
    let I : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        ∀ x ∈ I, ψ x ∈ U →
          ∀ j : Fin d,
            phaseNorm (x • θseq (σ n)) j < (1 / 2 : ℝ) := by
      rw [Finset.eventually_all]
      intro x hxI
      by_cases hxU : ψ x ∈ U
      · have hall : ∀ᶠ n : ℕ in Filter.atTop,
            ∀ j : Fin d,
              phaseNorm (x • θseq (σ n)) j < (1 / 2 : ℝ) := by
          rw [Filter.eventually_all]
          intro j
          have hlim : Filter.Tendsto
              (fun n : ℕ => phaseNorm (x • θseq (σ n)) j)
              Filter.atTop
              (nhds (phaseNorm (x • θ) j)) := by
            exact ((hphase_cont x j).tendsto θ).comp hσlim
          have hquarter : phaseNorm (x • θ) j < (1 / 4 : ℝ) := by
            have := hxU j
            simpa [ψ, zmultiplesHom_apply] using this
          exact hlim.eventually_lt_const (by linarith)
        filter_upwards [hall] with n hn
        intro _
        simpa [phaseNorm, Pi.smul_apply] using hn
      · exact Filter.Eventually.of_forall fun n h => (hxU h).elim
    obtain ⟨N, hN⟩ := (Filter.eventually_atTop.1 hev)
    let n : ℕ := max N R
    have hnN : N ≤ n := le_max_left _ _
    have hRn : R ≤ n := le_max_right _ _
    have hnσ : n ≤ σ n := hσmono.le_apply
    have hRσ : R ≤ σ n := le_trans hRn hnσ
    refine ⟨center (σ n), ?_⟩
    intro x hxR hxU
    have hxabs : |x| ≤ (R : ℤ) := by
      calc
        |x| = (x.natAbs : ℤ) := (Int.natCast_natAbs x).symm
        _ ≤ (R : ℤ) := by exact_mod_cast hxR
    have hxI : x ∈ I := by
      rw [Finset.mem_Icc]
      exact (abs_le.mp hxabs)
    have happ := hN n hnN x hxI hxU
    have hphase : ∀ j : Fin d,
        ‖((AddCircle.toCircle (x • θseq (σ n) j) : Circle) : ℂ) - 1‖ ≤
          (1 / 2 : ℝ) := by
      intro j
      have := happ j
      dsimp [phaseNorm] at this
      exact le_of_lt (by simpa [Pi.smul_apply] using this)
    have hrep := hθseq (σ n) x (le_trans hxR hRσ) hphase
    simpa [add_comm] using hrep
  let Rψ : AddSubgroup G := ψ.range
  let H : AddSubgroup G := Rψ.topologicalClosure
  have hRH : Rψ ≤ H := AddSubgroup.le_topologicalClosure Rψ
  let φ : ℤ →+ H := (AddSubgroup.inclusion hRH).comp ψ.rangeRestrict
  let : CompactSpace H :=
    isCompact_iff_compactSpace.mp
      (AddSubgroup.isClosed_topologicalClosure Rψ).isCompact
  have hφdense : DenseRange φ := by
    have hincl : DenseRange (Set.inclusion (show (Rψ : Set G) ⊆ (H : Set G) from hRH)) := by
      apply (denseRange_inclusion_iff hRH).2
      intro y hy
      simpa [H, AddSubgroup.topologicalClosure_coe] using hy
    have hrange : DenseRange ψ.rangeRestrict :=
      (AddMonoidHom.rangeRestrict_surjective ψ).denseRange
    have hcomp := hincl.comp hrange (continuous_inclusion hRH)
    have hfun : (φ : ℤ → H) =
        Set.inclusion (show (Rψ : Set G) ⊆ (H : Set G) from hRH) ∘
          ψ.rangeRestrict := by rfl
    rw [hfun]
    exact hcomp
  let UH : Set H := {y | (y : G) ∈ U}
  have hUHopen : IsOpen UH := by
    exact hUopen.preimage continuous_subtype_val
  have hUHne : UH.Nonempty := by
    exact ⟨0, hUzero⟩
  have hlocalH : ∀ R : ℕ, ∃ z : ℤ, ∀ x : ℤ,
      x.natAbs ≤ R → φ x ∈ UH →
        x + z ∈ {n | (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D (4 * h) n} := by
    intro R
    obtain ⟨z, hz⟩ := hlocal R
    refine ⟨z, ?_⟩
    intro x hx hxU
    apply hz x hx
    have hval : ((φ x : H) : G) = ψ x := by rfl
    simpa [UH, hval] using hxU
  obtain ⟨W, Tset, hWopen, hWne, hTthick, hpatch⟩ :=
    piecewise_patch_of_local_orbit_patterns φ hUHopen hUHne hlocalH
  apply eventuallyExactlyZ_of_cyclic_bound_and_general_patch φ hφdense
    hWopen hWne hzero hparent hexact hTthick hpatch
  · intro p hp
    exact hp
  · exact hcyclic
end Erdos336
end

-- MODULE Normalization
section
namespace Erdos336
private lemma sum_map_nat_sub (xs : List ℕ) (b : ℕ) :
    (xs.map (fun a : ℕ => (a : ℤ) - (b : ℤ))).sum =
      (xs.sum : ℤ) - (xs.length : ℤ) * (b : ℤ) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih,
        Nat.cast_add, Nat.cast_one]
      ring
theorem zero_mem_translateNatSet {A : Set ℕ} {b : ℕ} (hb : b ∈ A) :
    (0 : ℤ) ∈ (fun (A : Set ℕ) (b : ℕ) => ({z | ∃ a : ℕ, a ∈ A ∧ z = (a : ℤ) - (b : ℤ)} : Set ℤ)) A b := by
  exact ⟨b, hb, by simp⟩
theorem eventuallyWithOneExtra_translate
    {A : Set ℕ} {h b : ℕ}
    (hatMost : (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A h) :
    (fun (D : Set ℤ) (c : ℤ) (h : ℕ) => (∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∃ j : ℕ, j ≤ h ∧ (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D (h - j) (n - (j : ℤ) * c) : Prop)) ((fun (A : Set ℕ) (b : ℕ) => ({z | ∃ a : ℕ, a ∈ A ∧ z = (a : ℤ) - (b : ℤ)} : Set ℤ)) A b) (-(b : ℤ)) h := by
  obtain ⟨N, hN⟩ := hatMost
  refine ⟨(N : ℤ), ?_⟩
  intro n hn
  have hn0 : 0 ≤ n := by omega
  let m : ℕ := n.toNat + h * b
  have hmcast : (m : ℤ) = n + (h : ℤ) * (b : ℤ) := by
    dsimp [m]
    rw [Int.toNat_of_nonneg hn0]
  have hmN : N ≤ m := by
    have hprod : 0 ≤ (h : ℤ) * (b : ℤ) := mul_nonneg (by positivity) (by positivity)
    have hcastN : (N : ℤ) ≤ (m : ℤ) := by rw [hmcast]; omega
    exact_mod_cast hcastN
  obtain ⟨k, hkh, xs, hlen, hxmem, hxsum⟩ := hN m hmN
  let j := h - k
  refine ⟨j, Nat.sub_le _ _, ?_⟩
  have hlen' : k = h - j := by
    dsimp [j]
    omega
  let ys : List ℤ := xs.map (fun a : ℕ => (a : ℤ) - (b : ℤ))
  refine ⟨ys, ?_, ?_, ?_⟩
  · dsimp [ys]
    simp [hlen, hlen']
  · intro z hz
    simp only [ys, List.mem_map] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact ⟨a, hxmem a ha, rfl⟩
  · rw [show ys.sum = (m : ℤ) - (k : ℤ) * (b : ℤ) by
      dsimp [ys]
      rw [sum_map_nat_sub, hlen, hxsum]]
    rw [hmcast]
    dsimp [j]
    have hsub : ((h - k : ℕ) : ℤ) = (h : ℤ) - (k : ℤ) := by omega
    rw [hsub]
    ring
theorem eventuallyExactlyZ_translate
    {A : Set ℕ} {q b : ℕ}
    (hexact : (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A q) :
    (fun (D : Set ℤ) (k : ℕ) => (∃ N : ℤ, ∀ n : ℤ, N ≤ n → (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D k n : Prop)) ((fun (A : Set ℕ) (b : ℕ) => ({z | ∃ a : ℕ, a ∈ A ∧ z = (a : ℤ) - (b : ℤ)} : Set ℤ)) A b) q := by
  obtain ⟨N, hN⟩ := hexact
  refine ⟨(N : ℤ), ?_⟩
  intro n hn
  have hn0 : 0 ≤ n := by omega
  let m : ℕ := n.toNat + q * b
  have hmcast : (m : ℤ) = n + (q : ℤ) * (b : ℤ) := by
    dsimp [m]
    rw [Int.toNat_of_nonneg hn0]
  have hmN : N ≤ m := by
    have hprod : 0 ≤ (q : ℤ) * (b : ℤ) := mul_nonneg (by positivity) (by positivity)
    have hcastN : (N : ℤ) ≤ (m : ℤ) := by rw [hmcast]; omega
    exact_mod_cast hcastN
  obtain ⟨xs, hlen, hxmem, hxsum⟩ := hN m hmN
  let ys : List ℤ := xs.map (fun a : ℕ => (a : ℤ) - (b : ℤ))
  refine ⟨ys, by simp [ys, hlen], ?_, ?_⟩
  · intro z hz
    simp only [ys, List.mem_map] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact ⟨a, hxmem a ha, rfl⟩
  · dsimp [ys]
    rw [sum_map_nat_sub, hlen, hxsum, hmcast]
    ring
private lemma lift_translate_list
    {A : Set ℕ} {b : ℕ} (zs : List ℤ)
    (hzs : ∀ z ∈ zs, z ∈ (fun (A : Set ℕ) (b : ℕ) => ({z | ∃ a : ℕ, a ∈ A ∧ z = (a : ℤ) - (b : ℤ)} : Set ℤ)) A b) :
    ∃ xs : List ℕ,
      xs.length = zs.length ∧
      (∀ a ∈ xs, a ∈ A) ∧
      (xs.sum : ℤ) = zs.sum + (zs.length : ℤ) * (b : ℤ) := by
  induction zs with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons z zs ih =>
      obtain ⟨a, haA, hza⟩ := hzs z (by simp)
      have htail : ∀ w ∈ zs, w ∈ (fun (A : Set ℕ) (b : ℕ) => ({z | ∃ a : ℕ, a ∈ A ∧ z = (a : ℤ) - (b : ℤ)} : Set ℤ)) A b := by
        intro w hw
        exact hzs w (by simp [hw])
      obtain ⟨xs, hlen, hxmem, hxsum⟩ := ih htail
      refine ⟨a :: xs, by simp [hlen], ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact haA
        · exact hxmem x hx
      · simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [hxsum, hza]
        ring
theorem eventuallyExactly_of_eventuallyExactlyZ_translate
    {A : Set ℕ} {q b : ℕ}
    (hexact : (fun (D : Set ℤ) (k : ℕ) => (∃ N : ℤ, ∀ n : ℤ, N ≤ n → (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D k n : Prop)) ((fun (A : Set ℕ) (b : ℕ) => ({z | ∃ a : ℕ, a ∈ A ∧ z = (a : ℤ) - (b : ℤ)} : Set ℤ)) A b) q) :
    (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A q := by
  obtain ⟨N, hN⟩ := hexact
  let N0 : ℕ := (N + (q : ℤ) * (b : ℤ)).toNat + 1
  refine ⟨N0, ?_⟩
  intro n hn
  let m : ℤ := (n : ℤ) - (q : ℤ) * (b : ℤ)
  have hmN : N ≤ m := by
    have hNbound : N + (q : ℤ) * (b : ℤ) < (N0 : ℕ) := by
      dsimp [N0]
      have hle : N + (q : ℤ) * (b : ℤ) ≤
          ((N + (q : ℤ) * (b : ℤ)).toNat : ℤ) := by
        rcases le_total 0 (N + (q : ℤ) * (b : ℤ)) with hp | hnneg
        · rw [Int.toNat_of_nonneg hp]
        · have hz : (0 : ℤ) ≤
              ((N + (q : ℤ) * (b : ℤ)).toNat : ℤ) := by positivity
          omega
      omega
    have hN0n : (N0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    dsimp [m]
    omega
  obtain ⟨zs, hlen, hzmem, hzsum⟩ := hN m hmN
  obtain ⟨xs, hxslen, hxmem, hxsum⟩ := lift_translate_list zs hzmem
  refine ⟨xs, by simpa [hlen] using hxslen, hxmem, ?_⟩
  have hxsum' := hxsum
  rw [hlen, hzsum] at hxsum'
  dsimp [m] at hxsum'
  have : (xs.sum : ℤ) = (n : ℤ) := by linarith
  exact_mod_cast this
theorem eventuallyAtMost_nonempty
    {A : Set ℕ} {h : ℕ} (hatMost : (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A h) : A.Nonempty := by
  obtain ⟨N, hN⟩ := hatMost
  obtain ⟨k, hk, xs, hlen, hxmem, hxsum⟩ := hN (N + 1) (by omega)
  have hxs : xs ≠ [] := by
    intro he
    subst xs
    simp at hxsum
  obtain ⟨a, xs, rfl⟩ := List.exists_cons_of_ne_nil hxs
  exact ⟨a, hxmem a (by simp)⟩
end Erdos336
end

-- MODULE ExtremalExistence
section
namespace Erdos336
open Filter
theorem admissible_one {r : ℕ} (hr : 1 ≤ r) : (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) r 1 := by
  refine ⟨Set.univ, ?_, ?_⟩
  · refine ⟨0, ?_⟩
    intro n _hn
    refine ⟨1, hr, ?_⟩
    exact ⟨[n], by simp, by simp, by simp⟩
  · constructor
    · refine ⟨0, ?_⟩
      intro n _hn
      exact ⟨[n], by simp, by simp, by simp⟩
    · intro j hj hzero
      have hj0 : j = 0 := by omega
      subst j
      obtain ⟨N, hN⟩ := hzero
      obtain ⟨xs, hlen, _hmem, hsum⟩ := hN (N + 1) (by omega)
      have hnil : xs = [] := List.eq_nil_of_length_eq_zero hlen
      subst xs
      simp at hsum
theorem cyclicRemovalBound_of_le {h H M : ℕ} (hh : h ≤ H)
    (hH : (fun (h M : ℕ) => (∀ (N : ℕ), 0 < N → ∀ (A : Set (ZMod N)) (x : ZMod N), 0 ∈ A → (∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) (A ∪ {x}) h y) → (∃ q : ℕ, ∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A q y) → ∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A M y : Prop)) H M) : (fun (h M : ℕ) => (∀ (N : ℕ), 0 < N → ∀ (A : Set (ZMod N)) (x : ZMod N), 0 ∈ A → (∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) (A ∪ {x}) h y) → (∃ q : ℕ, ∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A q y) → ∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A M y : Prop)) h M := by
  intro N hN A x hzero hparent hexact y
  apply hH N hN A x hzero
  · intro z
    apply groupRepExactly_of_atMost_of_zero
    · exact ⟨h, hh, hparent z⟩
    · exact Or.inl hzero
  · exact hexact
theorem exists_cyclicRemovalBound_of_eventually
    {M : ℕ → ℕ}
    (hMev : ∀ᶠ h : ℕ in atTop, (fun (h M : ℕ) => (∀ (N : ℕ), 0 < N → ∀ (A : Set (ZMod N)) (x : ZMod N), 0 ∈ A → (∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) (A ∪ {x}) h y) → (∃ q : ℕ, ∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A q y) → ∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A M y : Prop)) h (M h))
    (h : ℕ) : ∃ C : ℕ, (fun (h M : ℕ) => (∀ (N : ℕ), 0 < N → ∀ (A : Set (ZMod N)) (x : ZMod N), 0 ∈ A → (∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) (A ∪ {x}) h y) → (∃ q : ℕ, ∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A q y) → ∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A M y : Prop)) h C := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 hMev
  let H := max a h
  refine ⟨M H, cyclicRemovalBound_of_le (Nat.le_max_right a h) ?_⟩
  exact ha H (Nat.le_max_left a h)
theorem admissible_upper_of_one_cyclic_bound
    {r k M : ℕ} (_hr : 2 ≤ r) (hadm : (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) r k)
    (hM : (fun (h M : ℕ) => (∀ (N : ℕ), 0 < N → ∀ (A : Set (ZMod N)) (x : ZMod N), 0 ∈ A → (∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) (A ∪ {x}) h y) → (∃ q : ℕ, ∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A q y) → ∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A M y : Prop)) (r + 1) M) :
    k ≤ M + 4 * r + r := by
  obtain ⟨A, hatMost, horder⟩ := hadm
  obtain ⟨b, hbA⟩ := eventuallyAtMost_nonempty hatMost
  let D : Set ℤ := (fun (A : Set ℕ) (b : ℕ) => ({z | ∃ a : ℕ, a ∈ A ∧ z = (a : ℤ) - (b : ℤ)} : Set ℤ)) A b
  have hzeroD : (0 : ℤ) ∈ D := zero_mem_translateNatSet hbA
  have hparent : (fun (D : Set ℤ) (c : ℤ) (h : ℕ) => (∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∃ j : ℕ, j ≤ h ∧ (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D (h - j) (n - (j : ℤ) * c) : Prop)) D (-(b : ℤ)) r :=
    eventuallyWithOneExtra_translate hatMost
  have hexactD : (fun (D : Set ℤ) (k : ℕ) => (∃ N : ℤ, ∀ n : ℤ, N ≤ n → (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D k n : Prop)) D k :=
    eventuallyExactlyZ_translate horder.1
  have hboundD : (fun (D : Set ℤ) (k : ℕ) => (∃ N : ℤ, ∀ n : ℤ, N ≤ n → (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D k n : Prop)) D (M + 4 * r + r) :=
    eventuallyExactlyZ_of_cyclic_bound_auto_patch hzeroD hparent hexactD hM
  have hboundA : (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A (M + 4 * r + r) :=
    eventuallyExactly_of_eventuallyExactlyZ_translate hboundD
  by_contra hnot
  exact horder.2 _ (Nat.lt_of_not_ge hnot) hboundA
theorem exists_extremalFunction_of_eventual_cyclicRemovalBound
    {M : ℕ → ℕ}
    (hMev : ∀ᶠ h : ℕ in atTop, (fun (h M : ℕ) => (∀ (N : ℕ), 0 < N → ∀ (A : Set (ZMod N)) (x : ZMod N), 0 ∈ A → (∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) (A ∪ {x}) h y) → (∃ q : ℕ, ∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A q y) → ∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A M y : Prop)) h (M h)) :
    ∃ H : ℕ → ℕ, (fun (h : ℕ → ℕ) => (∀ r : ℕ, 2 ≤ r → (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) r (h r) ∧ ∀ k : ℕ, (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) r k → k ≤ h r : Prop)) H := by
  classical
  have hAll : ∀ r : ℕ, ∃ C : ℕ, (fun (h M : ℕ) => (∀ (N : ℕ), 0 < N → ∀ (A : Set (ZMod N)) (x : ZMod N), 0 ∈ A → (∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) (A ∪ {x}) h y) → (∃ q : ℕ, ∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A q y) → ∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A M y : Prop)) (r + 1) C := by
    intro r
    exact exists_cyclicRemovalBound_of_eventually hMev (r + 1)
  choose C hC using hAll
  let U : ℕ → ℕ := fun r => C r + 4 * r + r
  let H : ℕ → ℕ := fun r => Nat.findGreatest ((fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) r) (U r)
  refine ⟨H, ?_⟩
  intro r hr
  have hbase : (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) r 1 := admissible_one (by omega)
  have hbaseBound : 1 ≤ U r := by
    dsimp [U]
    omega
  constructor
  · dsimp [H]
    exact Nat.findGreatest_spec (P := fun k => (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) r k) hbaseBound hbase
  · intro k hk
    have hkU : k ≤ U r := by
      dsimp [U]
      exact admissible_upper_of_one_cyclic_bound hr hk (hC r)
    dsimp [H]
    exact Nat.le_findGreatest hkU hk
end Erdos336
end

-- MODULE LowerConstruction
section
namespace Erdos336.Problem336
lemma lower_modulus_identity (u : ℕ) :
    (fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u + (2 * u + 2) = (u + 1) * (fun (u : ℕ) => (3 * u + 3 : ℕ)) u := by
  try simp []
  ring
theorem lower_cyclic_cover_multiple_three
    (u n : ℕ) (hu : 1 ≤ u) (hn : n < (fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u) :
    ∃ Q R : ℕ,
      1 ≤ Q + R ∧ Q + R ≤ 3 * u ∧
      (Q * (fun (u : ℕ) => (3 * u + 3 : ℕ)) u + R = n ∨
        Q * (fun (u : ℕ) => (3 * u + 3 : ℕ)) u + R = n + (fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u) := by
  by_cases hn0 : n = 0
  · subst n
    refine ⟨u, u + 1, by omega, by omega, Or.inr ?_⟩
    try simp []
    ring
  let x := (fun (u : ℕ) => (3 * u + 3 : ℕ)) u
  let q := n / x
  let r := n % x
  have hxpos : 0 < x := by simp [x]
  have hrx : r < x := Nat.mod_lt n hxpos
  have hnqr : n = q * x + r := by
    dsimp [q, r]
    simpa [Nat.mul_comm] using (Nat.div_add_mod n x).symm
  have hqx : q ≤ u := by
    by_contra hnot
    have huq : u + 1 ≤ q := by omega
    have hmul : (u + 1) * x ≤ q * x :=
      Nat.mul_le_mul_right x huq
    have hgap : (fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u < (u + 1) * x := by
      dsimp [x]
      try simp []
      nlinarith
    omega
  have hsumpos : 0 < q + r := by
    by_contra hz
    have hzero : q + r = 0 := Nat.eq_zero_of_not_pos hz
    obtain ⟨hq0, hr0⟩ := Nat.add_eq_zero_iff.mp hzero
    rw [hq0, hr0] at hnqr
    simp only [zero_mul, zero_add] at hnqr
    exact hn0 hnqr
  by_cases hqu : q = u
  · have hn_expand : n = u * x + r := by simpa [hqu] using hnqr
    have hg_split : (fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u = u * x + (u + 1) := by
      dsimp [x]
      try simp []
      ring
    have hru : r ≤ u := by omega
    refine ⟨q, r, hsumpos, by omega, Or.inl ?_⟩
    · simpa [x] using hnqr.symm
  · have hq_lt : q < u := lt_of_le_of_ne hqx hqu
    by_cases hshort : q + r ≤ 3 * u
    · refine ⟨q, r, hsumpos, hshort, Or.inl ?_⟩
      · simpa [x] using hnqr.symm
    · have hrlarge : 2 * u + 2 ≤ r := by omega
      have hr_upper : r ≤ 3 * u + 2 := by
        dsimp [x] at hrx
        omega
      let Q := q + u + 1
      let R := r - (2 * u + 2)
      have hr_split : R + (2 * u + 2) = r := by
        dsimp [R]
        omega
      have hRle : R ≤ r := by exact Nat.sub_le r (2 * u + 2)
      refine ⟨Q, R, by omega, ?_, Or.inr ?_⟩
      · dsimp [Q]
        omega
      · change Q * x + R = n + (fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u
        have hQx : Q * x = q * x + (u + 1) * x := by
          dsimp [Q]
          ring
        have hid : (u + 1) * x = (fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u + (2 * u + 2) := by
          simpa [x] using (lower_modulus_identity u).symm
        rw [hQx, hid]
        omega
theorem lower_step_sub_one_coprime (u : ℕ) :
    ((fun (u : ℕ) => (3 * u + 3 : ℕ)) u - 1).Coprime ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u) := by
  have hid :
      ((fun (u : ℕ) => (3 * u + 3 : ℕ)) u - 1) * ((fun (u : ℕ) => (3 * u + 3 : ℕ)) u - 1) =
        (fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u * 3 + 1 := by
    try simp []
    ring
  change Nat.gcd ((fun (u : ℕ) => (3 * u + 3 : ℕ)) u - 1) ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u) = 1
  apply Nat.dvd_one.mp
  have hleft : Nat.gcd ((fun (u : ℕ) => (3 * u + 3 : ℕ)) u - 1) ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u) ∣
      ((fun (u : ℕ) => (3 * u + 3 : ℕ)) u - 1) * ((fun (u : ℕ) => (3 * u + 3 : ℕ)) u - 1) :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have hright : Nat.gcd ((fun (u : ℕ) => (3 * u + 3 : ℕ)) u - 1) ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u) ∣
      (fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u * 3 := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  rw [hid] at hleft
  exact (Nat.dvd_add_iff_right hright).mpr hleft
theorem lower_difference_hits_every_residue
    (u n : ℕ) (_hu : 1 ≤ u) :
    ∃ j : ℕ, j < (fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u ∧
      ((fun (u : ℕ) => (3 * u + 3 : ℕ)) u - 1) * j % (fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u = n % (fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u := by
  have hg : (fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u ≠ 0 := by
    try simp []
  exact Nat.exists_mul_mod_eq_of_coprime n
    (lower_step_sub_one_coprime u) hg
end Erdos336.Problem336
end

-- MODULE FiniteTwoPointExponent
section
namespace Erdos336.Problem336
open Erdos336
private lemma lower_modulus_pos (u : ℕ) : 0 < (fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u := by
  try simp []
lemma lowerResidues_sum_normal_form
    (u : ℕ) (xs : List (ZMod ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u)))
    (hxs : ∀ z ∈ xs, z ∈ (fun (u : ℕ) => ({z | z = 1 ∨ z = ((fun (u : ℕ) => (3 * u + 3 : ℕ)) u : ZMod ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u))} : Set (ZMod ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u)))) u) :
    ∃ j : ℕ, j ≤ xs.length ∧
      xs.sum = (xs.length : ZMod ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u)) +
        (j : ZMod ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u)) *
          (((fun (u : ℕ) => (3 * u + 3 : ℕ)) u : ZMod ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u)) - 1) := by
  induction xs with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons a xs ih =>
      have ha := hxs a (by simp)
      have htail : ∀ z ∈ xs, z ∈ (fun (u : ℕ) => ({z | z = 1 ∨ z = ((fun (u : ℕ) => (3 * u + 3 : ℕ)) u : ZMod ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u))} : Set (ZMod ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u)))) u := by
        intro z hz
        exact hxs z (by simp [hz])
      obtain ⟨j, hj, hsum⟩ := ih htail
      rcases ha with ha | ha
      · refine ⟨j, by simp; omega, ?_⟩
        rw [List.sum_cons, ha, hsum]
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        ring
      · refine ⟨j + 1, by simp; omega, ?_⟩
        rw [List.sum_cons, ha, hsum]
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        ring
theorem lowerResidues_all_exact
    (u : ℕ) (hu : 1 ≤ u) (y : ZMod ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u)) :
    (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) ((fun (u : ℕ) => ({z | z = 1 ∨ z = ((fun (u : ℕ) => (3 * u + 3 : ℕ)) u : ZMod ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u))} : Set (ZMod ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u)))) u) ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u - 1) y := by
  let g := (fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u
  let x := (fun (u : ℕ) => (3 * u + 3 : ℕ)) u
  let k := g - 1
  let z : ZMod g := y - (k : ZMod g)
  let n := z.val
  obtain ⟨j, hjg, hjmod⟩ := lower_difference_hits_every_residue u n hu
  have hjk : j ≤ k := by
    dsimp [k, g]
    beta_reduce at *
    omega
  let xs : List (ZMod g) :=
    List.replicate j (x : ZMod g) ++ List.replicate (k - j) 1
  refine ⟨xs, ?_, ?_, ?_⟩
  · dsimp [xs]
    simp [k, g]
    beta_reduce at hjg
    omega
  · intro a ha
    simp only [xs, List.mem_append, List.mem_replicate] at ha
    rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
  · have : NeZero g := ⟨by dsimp [g]; exact Nat.ne_of_gt (lower_modulus_pos u)⟩
    have hjz :
        ((((fun (u : ℕ) => (3 * u + 3 : ℕ)) u - 1) * j : ℕ) : ZMod g) = (n : ZMod g) := by
      apply (ZMod.natCast_eq_natCast_iff' _ _ g).mpr
      simpa [g] using hjmod
    have hnz : (n : ZMod g) = z := by
      exact ZMod.natCast_zmod_val z
    simp only [xs, List.sum_append, List.sum_replicate]
    simp only [nsmul_eq_mul]
    rw [show (x : ZMod g) = 1 + (((fun (u : ℕ) => (3 * u + 3 : ℕ)) u : ZMod g) - 1) by
      dsimp [x]; ring]
    rw [show ((((fun (u : ℕ) => (3 * u + 3 : ℕ)) u - 1) * j : ℕ) : ZMod g) =
      (j : ZMod g) * (((fun (u : ℕ) => (3 * u + 3 : ℕ)) u : ZMod g) - 1) by
        rw [Nat.cast_mul, Nat.cast_sub (by simp [])]
        ring] at hjz
    rw [Nat.cast_sub hjk]
    calc
      (j : ZMod g) * (1 + (((fun (u : ℕ) => (3 * u + 3 : ℕ)) u : ZMod g) - 1)) +
          ((k : ZMod g) - (j : ZMod g)) * 1 =
        (k : ZMod g) +
          (j : ZMod g) * (((fun (u : ℕ) => (3 * u + 3 : ℕ)) u : ZMod g) - 1) := by ring
      _ = (k : ZMod g) + (n : ZMod g) := by rw [hjz]
      _ = y := by rw [hnz]; dsimp [z]; ring
theorem lowerResidues_not_all_exact_before
    (u l : ℕ) (_hu : 1 ≤ u) (hl : l < (fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u - 1) :
    ¬ (∀ y : ZMod ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u), (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) ((fun (u : ℕ) => ({z | z = 1 ∨ z = ((fun (u : ℕ) => (3 * u + 3 : ℕ)) u : ZMod ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u))} : Set (ZMod ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u)))) u) l y) := by
  let g := (fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u
  let x := (fun (u : ℕ) => (3 * u + 3 : ℕ)) u
  let d : ZMod g := (x : ZMod g) - 1
  let y : ZMod g := (l : ZMod g) + (l + 1 : ℕ) * d
  intro hall
  obtain ⟨xs, hlen, hmem, hsum⟩ := hall y
  obtain ⟨j, hjl, hnormal⟩ := lowerResidues_sum_normal_form u xs hmem
  have hnormal' : xs.sum = (l : ZMod g) + (j : ZMod g) * d := by
    simpa [hlen, d, x, g] using hnormal
  have heq : (j : ZMod g) * d = (l + 1 : ℕ) * d := by
    dsimp [y] at hsum
    rw [hsum] at hnormal'
    exact add_left_cancel hnormal'.symm
  have hdunit : IsUnit d := by
    dsimp [d, x, g]
    rw [show ((fun (u : ℕ) => (3 * u + 3 : ℕ)) u : ZMod ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u)) - 1 =
      ((fun (u : ℕ) => (3 * u + 3 : ℕ)) u - 1 : ℕ) by
        have : 1 ≤ (fun (u : ℕ) => (3 * u + 3 : ℕ)) u := by try simp []
        rw [Nat.cast_sub this]
        rfl]
    exact (ZMod.isUnit_iff_coprime ((fun (u : ℕ) => (3 * u + 3 : ℕ)) u - 1) ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u)).mpr
      (lower_step_sub_one_coprime u)
  have hcast : (j : ZMod g) = (l + 1 : ℕ) :=
    hdunit.mul_right_cancel heq
  have hdiffpos : 0 < l + 1 - j := by omega
  have hdiffsmall : l + 1 - j < g := by
    dsimp [g]
    beta_reduce at *
    omega
  have hzero : ((l + 1 - j : ℕ) : ZMod g) = 0 := by
    rw [Nat.cast_sub (by omega)]
    rw [hcast]
    simp
  have hgdiv : g ∣ l + 1 - j :=
    (ZMod.natCast_eq_zero_iff (l + 1 - j) g).mp hzero
  exact (Nat.not_dvd_of_pos_of_lt hdiffpos hdiffsmall) hgdiv
end Erdos336.Problem336
end

-- MODULE (fun {g : ℕ} (E : Set (ZMod g)) => ({n | (n : ZMod g) ∈ E} : Set ℕ))
section
namespace Erdos336
private lemma cast_sum_map_val {g : ℕ} [NeZero g]
    (ys : List (ZMod g)) :
    (((ys.map ZMod.val).sum : ℕ) : ZMod g) = ys.sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
      rw [ZMod.natCast_zmod_val]
private lemma sum_map_val_le {g : ℕ} [NeZero g]
    (ys : List (ZMod g)) :
    (ys.map ZMod.val).sum ≤ ys.length * g := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hy : y.val ≤ g := Nat.le_of_lt (ZMod.val_lt y)
      calc
        y.val + (ys.map ZMod.val).sum ≤ g + ys.length * g :=
          Nat.add_le_add hy ih
        _ = (ys.length + 1) * g := by ring
        _ = (Nat.succ ys.length) * g := by simp [Nat.succ_eq_add_one]
theorem natRep_of_groupRep_periodic_of_large
    {g k n : ℕ} (hg : 0 < g) (hk : 0 < k)
    {E : Set (ZMod g)}
    (hn : k * g ≤ n)
    (hrep : (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) E k (n : ZMod g)) :
    (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) ((fun {g : ℕ} (E : Set (ZMod g)) => ({n | (n : ZMod g) ∈ E} : Set ℕ)) E) k n := by
  let : NeZero g := ⟨Nat.ne_of_gt hg⟩
  obtain ⟨ys, hlen, hymem, hysum⟩ := hrep
  have hysne : ys ≠ [] := by
    intro he
    subst ys
    simp at hlen
    omega
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hysne
  let tailVals : List ℕ := ys.map ZMod.val
  let s : ℕ := y.val + tailVals.sum
  have hs_cast : (s : ZMod g) = (n : ZMod g) := by
    calc
      (s : ZMod g) =
          (((List.map ZMod.val (y :: ys)).sum : ℕ) : ZMod g) := by
            simp [s, tailVals]
      _ = (y :: ys).sum := cast_sum_map_val (g := g) (y :: ys)
      _ = (n : ZMod g) := hysum
  have hs_bound : s ≤ k * g := by
    have hbound := sum_map_val_le (g := g) (y :: ys)
    rw [hlen] at hbound
    exact hbound
  have hsn : s ≤ n := hs_bound.trans hn
  have hsmod : s ≡ n [MOD g] :=
    (ZMod.natCast_eq_natCast_iff s n g).mp hs_cast
  obtain ⟨t, hnt⟩ := (Nat.modEq_iff_exists_eq_add hsn).mp hsmod
  let xs : List ℕ := (y.val + g * t) :: tailVals
  refine ⟨xs, ?_, ?_, ?_⟩
  · dsimp [xs, tailVals]
    simp only [List.length_map]
    simpa using hlen
  · intro a ha
    simp only [xs, List.mem_cons] at ha
    rcases ha with rfl | ha
    · change ((y.val + g * t : ℕ) : ZMod g) ∈ E
      have hyE : y ∈ E := hymem y (by simp)
      simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using hyE
    · change (a : ZMod g) ∈ E
      simp only [tailVals, List.mem_map] at ha
      obtain ⟨z, hz, rfl⟩ := ha
      simpa using hymem z (by simp [hz])
  · dsimp [xs, s, tailVals] at hnt ⊢
    omega
theorem eventuallyExactly_periodic_of_all_groupRep
    {g k : ℕ} (hg : 0 < g) (hk : 0 < k) {E : Set (ZMod g)}
    (hall : ∀ y : ZMod g, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) E k y) :
    (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) ((fun {g : ℕ} (E : Set (ZMod g)) => ({n | (n : ZMod g) ∈ E} : Set ℕ)) E) k := by
  refine ⟨k * g, ?_⟩
  intro n hn
  exact natRep_of_groupRep_periodic_of_large hg hk hn (hall (n : ZMod g))
private lemma cast_sum_nat_list {R : Type*} [AddCommMonoidWithOne R]
    (xs : List ℕ) :
    (List.map (fun a : ℕ => (a : R)) xs).sum = (xs.sum : R) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
theorem eventuallyAtMost_periodic_of_groupRepAtMost
    {g h : ℕ} (hg : 0 < g) {E : Set (ZMod g)}
    (hall : ∀ y : ZMod g, ∃ k : ℕ,
      0 < k ∧ k ≤ h ∧ (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) E k y) :
    (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) ((fun {g : ℕ} (E : Set (ZMod g)) => ({n | (n : ZMod g) ∈ E} : Set ℕ)) E) h := by
  refine ⟨h * g, ?_⟩
  intro n hn
  obtain ⟨k, hkpos, hkh, hkrep⟩ := hall (n : ZMod g)
  refine ⟨k, hkh, ?_⟩
  apply natRep_of_groupRep_periodic_of_large hg hkpos
  · exact (Nat.mul_le_mul_right g hkh).trans hn
  · exact hkrep
theorem groupRep_of_natRep_periodic
    {g k n : ℕ} {E : Set (ZMod g)}
    (hrep : (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) ((fun {g : ℕ} (E : Set (ZMod g)) => ({n | (n : ZMod g) ∈ E} : Set ℕ)) E) k n) :
    (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) E k (n : ZMod g) := by
  obtain ⟨xs, hlen, hxmem, hxsum⟩ := hrep
  refine ⟨List.map (fun a : ℕ => (a : ZMod g)) xs, by simp [hlen], ?_, ?_⟩
  · intro y hy
    obtain ⟨a : ℕ, ha, hay⟩ := List.mem_map.mp hy
    subst y
    exact hxmem a ha
  · rw [← hxsum]
    exact cast_sum_nat_list xs
theorem not_eventuallyExactly_periodic_of_missing
    {g k : ℕ} (hg : 0 < g) {E : Set (ZMod g)}
    (hmiss : ∃ y : ZMod g, ¬ (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) E k y) :
    ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) ((fun {g : ℕ} (E : Set (ZMod g)) => ({n | (n : ZMod g) ∈ E} : Set ℕ)) E) k := by
  rintro ⟨N, hN⟩
  obtain ⟨y, hy⟩ := hmiss
  let : NeZero g := ⟨Nat.ne_of_gt hg⟩
  let t : ℕ := N + 1
  let n : ℕ := y.val + t * g
  have hNn : N ≤ n := by
    dsimp [n, t]
    nlinarith
  have hncast : (n : ZMod g) = y := by
    dsimp [n]
    simp [Nat.cast_add, Nat.cast_mul]
  apply hy
  rw [← hncast]
  exact groupRep_of_natRep_periodic (hN n hNn)
end Erdos336
end

-- MODULE LowerPeriodicBasis
section
namespace Erdos336.Problem336
open Erdos336
private lemma lower_modulus_pos' (u : ℕ) : 0 < (fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u := by
  try simp []
theorem lowerResidues_groupRepAtMost
    (u : ℕ) (hu : 1 ≤ u) (y : ZMod ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u)) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 3 * u ∧
      (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) ((fun (u : ℕ) => ({z | z = 1 ∨ z = ((fun (u : ℕ) => (3 * u + 3 : ℕ)) u : ZMod ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u))} : Set (ZMod ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u)))) u) k y := by
  let g := (fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u
  let x := (fun (u : ℕ) => (3 * u + 3 : ℕ)) u
  let n := y.val
  have : NeZero g := ⟨by dsimp [g]; exact Nat.ne_of_gt (lower_modulus_pos' u)⟩
  have hn : n < (fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u := by
    dsimp [n, g] at *
    exact ZMod.val_lt y
  obtain ⟨Q, R, hpos, hle, heq⟩ :=
    lower_cyclic_cover_multiple_three u n hu hn
  let k := Q + R
  let xs : List (ZMod g) :=
    List.replicate Q (x : ZMod g) ++ List.replicate R 1
  refine ⟨k, hpos, hle, xs, ?_, ?_, ?_⟩
  · simp [xs, k]
  · intro a ha
    simp only [xs, List.mem_append, List.mem_replicate] at ha
    rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
  · have hny : (n : ZMod g) = y := by
      dsimp [n]
      exact ZMod.natCast_zmod_val y
    simp only [xs, List.sum_append, List.sum_replicate, nsmul_eq_mul]
    have hcast : ((Q * (fun (u : ℕ) => (3 * u + 3 : ℕ)) u + R : ℕ) : ZMod g) = y := by
      rcases heq with heq | heq
      · rw [heq]
        exact hny
      · rw [heq, Nat.cast_add]
        dsimp [g] at *
        rw [ZMod.natCast_self, add_zero]
        exact hny
    rw [show (Q : ZMod g) * (x : ZMod g) + (R : ZMod g) * 1 =
      ((Q * (fun (u : ℕ) => (3 * u + 3 : ℕ)) u + R : ℕ) : ZMod g) by
        dsimp [x]
        push_cast
        ring]
    exact hcast
theorem lowerPeriodic_eventuallyAtMost
    (u : ℕ) (hu : 1 ≤ u) :
    (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) ((fun {g : ℕ} (E : Set (ZMod g)) => ({n | (n : ZMod g) ∈ E} : Set ℕ)) ((fun (u : ℕ) => ({z | z = 1 ∨ z = ((fun (u : ℕ) => (3 * u + 3 : ℕ)) u : ZMod ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u))} : Set (ZMod ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u)))) u)) (3 * u) := by
  apply eventuallyAtMost_periodic_of_groupRepAtMost (lower_modulus_pos' u)
  exact lowerResidues_groupRepAtMost u hu
theorem lowerPeriodic_hasExactOrder
    (u : ℕ) (hu : 1 ≤ u) :
    (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) ((fun {g : ℕ} (E : Set (ZMod g)) => ({n | (n : ZMod g) ∈ E} : Set ℕ)) ((fun (u : ℕ) => ({z | z = 1 ∨ z = ((fun (u : ℕ) => (3 * u + 3 : ℕ)) u : ZMod ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u))} : Set (ZMod ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u)))) u)) ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u - 1) := by
  constructor
  · apply eventuallyExactly_periodic_of_all_groupRep
      (lower_modulus_pos' u)
    · simp only [tsub_pos_iff_lt]
      try simp []
      omega
    · exact lowerResidues_all_exact u hu
  · intro l hl
    apply not_eventuallyExactly_periodic_of_missing (lower_modulus_pos' u)
    have hnotall := lowerResidues_not_all_exact_before u l hu hl
    beta_reduce at hnotall ⊢
    push Not at hnotall ⊢
    exact hnotall
theorem lowerPeriodic_admissible
    (u : ℕ) (hu : 1 ≤ u) :
    (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) (3 * u) (3 * u ^ 2 + 4 * u) := by
  refine ⟨(fun {g : ℕ} (E : Set (ZMod g)) => ({n | (n : ZMod g) ∈ E} : Set ℕ)) ((fun (u : ℕ) => ({z | z = 1 ∨ z = ((fun (u : ℕ) => (3 * u + 3 : ℕ)) u : ZMod ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u))} : Set (ZMod ((fun (u : ℕ) => (3 * u ^ 2 + 4 * u + 1 : ℕ)) u)))) u),
    lowerPeriodic_eventuallyAtMost u hu, ?_⟩
  simpa [] using lowerPeriodic_hasExactOrder u hu
end Erdos336.Problem336
end

-- MODULE ExtremalLowerBound
section
namespace Erdos336
theorem admissible_mono_variable_order
    {r r' k : ℕ} (hrr' : r ≤ r') (hadm : (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) r k) :
    (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) r' k := by
  obtain ⟨A, ⟨N, hN⟩, hexact⟩ := hadm
  refine ⟨A, ⟨N, ?_⟩, hexact⟩
  intro n hn
  obtain ⟨j, hjr, hrep⟩ := hN n hn
  exact ⟨j, hjr.trans hrr', hrep⟩
theorem extremal_lower_bound_floor_thirds
    {H : ℕ → ℕ} (hH : (fun (h : ℕ → ℕ) => (∀ r : ℕ, 2 ≤ r → (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) r (h r) ∧ ∀ k : ℕ, (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) r k → k ≤ h r : Prop)) H)
    {r : ℕ} (hr : 3 ≤ r) :
    3 * (r / 3) ^ 2 + 4 * (r / 3) ≤ H r := by
  let u := r / 3
  have hu : 1 ≤ u := by dsimp [u]; omega
  have h3u : 3 * u ≤ r := by dsimp [u]; omega
  have hadm0 : (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) (3 * u) (3 * u ^ 2 + 4 * u) :=
    Erdos336.Problem336.lowerPeriodic_admissible u hu
  have hadm : (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) r (3 * u ^ 2 + 4 * u) :=
    admissible_mono_variable_order h3u hadm0
  exact (hH r (by omega)).2 _ hadm
end Erdos336
end

-- MODULE LowerAsymptotic
section
namespace Erdos336
open Filter Topology
theorem tendsto_floor_thirds_ratio :
    Tendsto (fun r : ℕ => ((r / 3 : ℕ) : ℝ) / (r : ℝ)) atTop
      (𝓝 (1 / 3 : ℝ)) := by
  have hreal :
      Tendsto (fun x : ℝ => (⌊(1 / 3 : ℝ) * x⌋₊ : ℝ) / x) atTop
        (𝓝 (1 / 3 : ℝ)) :=
    tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := (1 / 3 : ℝ)) (by positivity)
  have hcast : Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  convert hreal.comp hcast using 1
  ext r
  congr 1
  rw [show (1 / 3 : ℝ) * (r : ℝ) = (r : ℝ) / (3 : ℕ) by norm_num; ring]
  exact_mod_cast (Nat.floor_div_eq_div (K := ℝ) r 3).symm
theorem tendsto_floor_thirds_lower_expression :
    Tendsto
      (fun r : ℕ =>
        ((3 * (r / 3) ^ 2 + 4 * (r / 3) : ℕ) : ℝ) / (r : ℝ) ^ 2)
      atTop (𝓝 (1 / 3 : ℝ)) := by
  have hu := tendsto_floor_thirds_ratio
  have hinv : Tendsto (fun r : ℕ => (1 : ℝ) / (r : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1
  have hmain :
      Tendsto
        (fun r : ℕ =>
          3 * (((r / 3 : ℕ) : ℝ) / (r : ℝ)) ^ 2 +
            4 * (((r / 3 : ℕ) : ℝ) / (r : ℝ)) * ((1 : ℝ) / (r : ℝ)))
        atTop (𝓝 (1 / 3 : ℝ)) := by
    convert
      (tendsto_const_nhds.mul (hu.pow 2)).add
        ((tendsto_const_nhds.mul hu).mul hinv) using 1; norm_num
  apply hmain.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
end Erdos336
end

-- MODULE ConditionalFinal
section
namespace Erdos336
open Filter Topology
end Erdos336
end

-- MODULE DenseHighPower
section
namespace Erdos336
variable {G : Type*} [AddCommGroup G]
end Erdos336
end

-- MODULE DyadicSmallDoubling
section
namespace Erdos336
open scoped Pointwise
variable {G : Type*} [AddCommGroup G]
end Erdos336
end

-- MODULE BlockScaleSmallDoubling
section
namespace Erdos336
end Erdos336
end

-- MODULE DensePowerSaturation
section
namespace Erdos336
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
end Erdos336
end

-- MODULE DenseProgressionCore
section
namespace Erdos336
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
end Erdos336
end

-- MODULE IntervalLatticeExtension
section
namespace Erdos336
end Erdos336
end

-- MODULE LShapeArithmetic
section
namespace Erdos336
end Erdos336
end

-- MODULE TwoGeneratorCanonical
section
namespace Erdos336
variable {G : Type*} [AddCommMonoid G]
end Erdos336
end

-- MODULE TwoGeneratorDiagram
section
namespace Erdos336
variable {G : Type*} [AddCommMonoid G] [DecidableEq G]
end Erdos336
end

-- MODULE LShapeDiagramBound
section
namespace Erdos336
end Erdos336
end

-- MODULE TwoGeneratorLShape
section
namespace Erdos336
end Erdos336
end

-- MODULE IntervalAggregateBound
section
namespace Erdos336
end Erdos336
end

-- MODULE CyclicFiberSmoothing
section
namespace Erdos336
end Erdos336
end

-- MODULE RankOneEndgame
section
namespace Erdos336
end Erdos336
end

-- MODULE RankOneExtensionEndgame
section
namespace Erdos336
end Erdos336
end

-- MODULE FiniteRemovalNormalization
section
namespace Erdos336
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
end Erdos336
end

-- MODULE NonemptyFiniteRemoval
section
namespace Erdos336
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
end Erdos336
end

-- MODULE ConditionalRankDenseEndgame
section
namespace Erdos336
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
end Erdos336
end

-- MODULE ConditionalFiniteStructure
section
namespace Erdos336
end Erdos336
end

-- MODULE BlockScaleAsymptotic
section
namespace Erdos336
open Filter Topology
end Erdos336
end

-- MODULE EventualConditionalFinal
section
namespace Erdos336
open Filter Topology
theorem extremal_upper_of_one_cyclic_bound
    {H : ℕ → ℕ} (hH : (fun (h : ℕ → ℕ) => (∀ r : ℕ, 2 ≤ r → (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) r (h r) ∧ ∀ k : ℕ, (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) r k → k ≤ h r : Prop)) H)
    {r M : ℕ} (hr : 2 ≤ r)
    (hM : (fun (h M : ℕ) => (∀ (N : ℕ), 0 < N → ∀ (A : Set (ZMod N)) (x : ZMod N), 0 ∈ A → (∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) (A ∪ {x}) h y) → (∃ q : ℕ, ∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A q y) → ∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A M y : Prop)) (r + 1) M) :
    H r ≤ M + 4 * r + r := by
  obtain ⟨A, hatMost, horder⟩ := (hH r hr).1
  obtain ⟨b, hbA⟩ := eventuallyAtMost_nonempty hatMost
  let D : Set ℤ := (fun (A : Set ℕ) (b : ℕ) => ({z | ∃ a : ℕ, a ∈ A ∧ z = (a : ℤ) - (b : ℤ)} : Set ℤ)) A b
  have hzeroD : (0 : ℤ) ∈ D := zero_mem_translateNatSet hbA
  have hparent : (fun (D : Set ℤ) (c : ℤ) (h : ℕ) => (∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∃ j : ℕ, j ≤ h ∧ (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D (h - j) (n - (j : ℤ) * c) : Prop)) D (-(b : ℤ)) r :=
    eventuallyWithOneExtra_translate hatMost
  have hexactD : (fun (D : Set ℤ) (k : ℕ) => (∃ N : ℤ, ∀ n : ℤ, N ≤ n → (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D k n : Prop)) D (H r) :=
    eventuallyExactlyZ_translate horder.1
  have hboundD : (fun (D : Set ℤ) (k : ℕ) => (∃ N : ℤ, ∀ n : ℤ, N ≤ n → (fun (D : Set ℤ) (k : ℕ) (n : ℤ) => (∃ xs : List ℤ, xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n : Prop)) D k n : Prop)) D (M + 4 * r + r) :=
    eventuallyExactlyZ_of_cyclic_bound_auto_patch hzeroD hparent hexactD hM
  have hboundA : (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A (M + 4 * r + r) :=
    eventuallyExactly_of_eventuallyExactlyZ_translate hboundD
  by_contra hnot
  have hlt : M + 4 * r + r < H r := Nat.lt_of_not_ge hnot
  exact horder.2 _ hlt hboundA
theorem problem336_of_eventual_cyclicRemovalUpperThird
    (hfinite : (∃ M : ℕ → ℕ, (∀ᶠ h : ℕ in Filter.atTop, (fun (h M : ℕ) => (∀ (N : ℕ), 0 < N → ∀ (A : Set (ZMod N)) (x : ZMod N), 0 ∈ A → (∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) (A ∪ {x}) h y) → (∃ q : ℕ, ∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A q y) → ∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A M y : Prop)) h (M h)) ∧ Filter.Tendsto (fun h : ℕ => (M h : ℝ) / (h : ℝ) ^ 2) Filter.atTop (nhds (1 / 3 : ℝ)) : Prop)) :
    (fun (c : ℝ) => ((∃ h : ℕ → ℕ, (fun (h : ℕ → ℕ) => (∀ r : ℕ, 2 ≤ r → (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) r (h r) ∧ ∀ k : ℕ, (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) r k → k ≤ h r : Prop)) h) ∧ ∀ h : ℕ → ℕ, (fun (h : ℕ → ℕ) => (∀ r : ℕ, 2 ≤ r → (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) r (h r) ∧ ∀ k : ℕ, (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) r k → k ≤ h r : Prop)) h → Filter.Tendsto (fun r : ℕ => (h r : ℝ) / (r : ℝ) ^ 2) Filter.atTop (nhds c) : Prop)) (1 / 3 : ℝ) := by
  obtain ⟨M, hMev, hMtend⟩ := hfinite
  have hexists : ∃ H : ℕ → ℕ, (fun (h : ℕ → ℕ) => (∀ r : ℕ, 2 ≤ r → (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) r (h r) ∧ ∀ k : ℕ, (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) r k → k ≤ h r : Prop)) H :=
    exists_extremalFunction_of_eventual_cyclicRemovalBound hMev
  refine ⟨hexists, ?_⟩
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 hMev
  intro H hH
  let lower : ℕ → ℝ := fun r =>
    ((3 * (r / 3) ^ 2 + 4 * (r / 3) : ℕ) : ℝ) / (r : ℝ) ^ 2
  let upper : ℕ → ℝ := fun r =>
    ((M (r + 1) + 4 * r + r : ℕ) : ℝ) / (r : ℝ) ^ 2
  have hlower : Tendsto lower atTop (𝓝 (1 / 3 : ℝ)) := by
    simpa [lower] using tendsto_floor_thirds_lower_expression
  have hMshift : Tendsto
      (fun r : ℕ => (M (r + 1) : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (1 / 3 : ℝ)) := by
    exact (tendsto_add_atTop_iff_nat 1).2 hMtend
  have hinv : Tendsto (fun r : ℕ => (1 : ℝ) / (r : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1
  have hratio : Tendsto
      (fun r : ℕ => (((r + 1 : ℕ) : ℝ) / (r : ℝ)) ^ 2)
      atTop (𝓝 1) := by
    have hbase : Tendsto
        (fun r : ℕ => ((r + 1 : ℕ) : ℝ) / (r : ℝ))
        atTop (𝓝 1) := by
      have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
        tendsto_const_nhds
      have h : Tendsto (fun r : ℕ => (1 : ℝ) + 1 / (r : ℝ))
          atTop (𝓝 1) := by simpa using hone.add hinv
      apply h.congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr0
      push_cast
      field_simp
    simpa using hbase.pow 2
  have hmain : Tendsto
      (fun r : ℕ => (M (r + 1) : ℝ) / (r : ℝ) ^ 2)
      atTop (𝓝 (1 / 3 : ℝ)) := by
    have hp : Tendsto
        (fun r : ℕ =>
          ((M (r + 1) : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2) *
            (((r + 1 : ℕ) : ℝ) / (r : ℝ)) ^ 2)
        atTop (𝓝 (1 / 3 : ℝ)) := by
      simpa using hMshift.mul hratio
    apply hp.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr0
    have hrR : (r : ℝ) ≠ 0 := by positivity
    have hr1R : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hlinear : Tendsto
      (fun r : ℕ => ((4 * r + r : ℕ) : ℝ) / (r : ℝ) ^ 2)
      atTop (𝓝 0) := by
    have hfive : Tendsto (fun _ : ℕ => (5 : ℝ)) atTop (𝓝 5) :=
      tendsto_const_nhds
    have h : Tendsto (fun r : ℕ => (5 : ℝ) * (1 / (r : ℝ)))
        atTop (𝓝 0) := by simpa using hfive.mul hinv
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr0
    push_cast
    field_simp
    ring
  have hupper : Tendsto upper atTop (𝓝 (1 / 3 : ℝ)) := by
    have hs : Tendsto
        (fun r : ℕ =>
          (M (r + 1) : ℝ) / (r : ℝ) ^ 2 +
            ((4 * r + r : ℕ) : ℝ) / (r : ℝ) ^ 2)
        atTop (𝓝 (1 / 3 : ℝ)) := by
      simpa using hmain.add hlinear
    apply hs.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr0
    dsimp [upper]
    push_cast
    have hrR : (r : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hlower_le : ∀ᶠ r : ℕ in atTop,
      lower r ≤ (H r : ℝ) / (r : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop 3] with r hr3
    have hpoint := extremal_lower_bound_floor_thirds hH hr3
    dsimp [lower]
    gcongr
  have hle_upper : ∀ᶠ r : ℕ in atTop,
      (H r : ℝ) / (r : ℝ) ^ 2 ≤ upper r := by
    filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop a]
      with r hr2 hra
    have hMr : (fun (h M : ℕ) => (∀ (N : ℕ), 0 < N → ∀ (A : Set (ZMod N)) (x : ZMod N), 0 ∈ A → (∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) (A ∪ {x}) h y) → (∃ q : ℕ, ∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A q y) → ∀ y : ZMod N, (fun {G : Type _} [AddCommGroup G] (A : Set G) (k : ℕ) (x : G) => (∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x : Prop)) A M y : Prop)) (r + 1) (M (r + 1)) :=
      ha (r + 1) (by omega)
    have hpoint := extremal_upper_of_one_cyclic_bound hH hr2 hMr
    dsimp [upper]
    gcongr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hlower hupper hlower_le hle_upper
end Erdos336
end

namespace Bridge

theorem rep_iff (A : Set ℕ) (k n : ℕ) :
    OMA.S_erdos_336.IsSumOfExactly A k n ↔ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n := by
  constructor
  · rintro ⟨s, hc, hm, hs⟩
    refine ⟨s.toList, ?_, ?_, ?_⟩
    · rw [Multiset.length_toList]; exact hc
    · intro x hx; exact hm x (Multiset.mem_toList.mp hx)
    · rw [Multiset.sum_toList]; exact hs
  · rintro ⟨xs, hl, hm, hs⟩
    refine ⟨(xs : Multiset ℕ), ?_, ?_, ?_⟩
    · rw [Multiset.coe_card]; exact hl
    · intro a ha; exact hm a (Multiset.mem_coe.mp ha)
    · rw [Multiset.sum_coe]; exact hs

theorem exact_iff (A : Set ℕ) (k : ℕ) :
    OMA.S_erdos_336.HasExactSums A k ↔ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k := by
  unfold OMA.S_erdos_336.HasExactSums; beta_reduce
  rw [Filter.eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn => (rep_iff A k n).mp (hN n hn)⟩
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn => (rep_iff A k n).mpr (hN n hn)⟩

theorem atMost_iff (A : Set ℕ) (r : ℕ) :
    OMA.S_erdos_336.IsBasisOfOrder A r ↔ (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r := by
  unfold OMA.S_erdos_336.IsBasisOfOrder; beta_reduce
  rw [Filter.eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨j, hj, hrep⟩ := hN n hn
    exact ⟨j, hj, (rep_iff A j n).mp hrep⟩
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨j, hj, hrep⟩ := hN n hn
    exact ⟨j, hj, (rep_iff A j n).mpr hrep⟩

theorem set_eq (r : ℕ) :
    {k | ∃ A : Set ℕ, OMA.S_erdos_336.IsBasisOfOrder A r ∧
        (∃ m, OMA.S_erdos_336.HasExactSums A m) ∧ OMA.S_erdos_336.exactOrder A = k}
      = {k | (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) r k} := by
  ext k
  show (∃ A : Set ℕ, OMA.S_erdos_336.IsBasisOfOrder A r ∧
        (∃ m, OMA.S_erdos_336.HasExactSums A m) ∧ OMA.S_erdos_336.exactOrder A = k)
      ↔ (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) r k
  constructor
  · rintro ⟨A, hA, ⟨m, hm⟩, hk⟩
    have hmem : OMA.S_erdos_336.HasExactSums A (OMA.S_erdos_336.exactOrder A) :=
      Nat.sInf_mem (s := {k | OMA.S_erdos_336.HasExactSums A k}) ⟨m, hm⟩
    refine ⟨A, (atMost_iff A r).mp hA, ?_, ?_⟩
    · rw [hk] at hmem
      exact (exact_iff A k).mp hmem
    · intro j hj hjE
      have hjS : OMA.S_erdos_336.HasExactSums A j := (exact_iff A j).mpr hjE
      have hle : OMA.S_erdos_336.exactOrder A ≤ j :=
        Nat.sInf_le (s := {k | OMA.S_erdos_336.HasExactSums A k}) hjS
      omega
  · rintro ⟨A, hA, hkE, hmin⟩
    have hkS : OMA.S_erdos_336.HasExactSums A k := (exact_iff A k).mpr hkE
    refine ⟨A, (atMost_iff A r).mpr hA, ⟨k, hkS⟩, ?_⟩
    have hle : OMA.S_erdos_336.exactOrder A ≤ k :=
      Nat.sInf_le (s := {k | OMA.S_erdos_336.HasExactSums A k}) hkS
    have hmem : OMA.S_erdos_336.HasExactSums A (OMA.S_erdos_336.exactOrder A) :=
      Nat.sInf_mem (s := {k | OMA.S_erdos_336.HasExactSums A k}) ⟨k, hkS⟩
    rcases Nat.lt_or_ge (OMA.S_erdos_336.exactOrder A) k with hlt | hge
    · exact absurd ((exact_iff A _).mp hmem) (hmin _ hlt)
    · exact le_antisymm hle hge

theorem h_eq (H : ℕ → ℕ) (hH : (fun (h : ℕ → ℕ) => (∀ r : ℕ, 2 ≤ r → (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) r (h r) ∧ ∀ k : ℕ, (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) r k → k ≤ h r : Prop)) H) (r : ℕ) (hr : 2 ≤ r) :
    OMA.S_erdos_336.h r = H r := by
  have hg : IsGreatest {k | (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) r k} (H r) :=
    ⟨(hH r hr).1, fun k hk => (hH r hr).2 k hk⟩
  have hs : OMA.S_erdos_336.h r = sSup {k | (fun (r k : ℕ) => (∃ A : Set ℕ, (fun (A : Set ℕ) (r : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A r ∧ (fun (A : Set ℕ) (k : ℕ) => ((fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A k ∧ ∀ j : ℕ, j < k → ¬ (fun (A : Set ℕ) (k : ℕ) => (∃ N : ℕ, ∀ n : ℕ, N ≤ n → (fun (A : Set ℕ) (k n : ℕ) => (∃ xs : List ℕ, xs.length = k ∧ (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n : Prop)) A k n : Prop)) A j : Prop)) A k : Prop)) r k} := by
    unfold OMA.S_erdos_336.h
    rw [set_eq r]
  rw [hs]
  exact hg.csSup_eq

end Bridge

theorem crb_mono {h M M' : ℕ} (hle : M ≤ M') (hb : (∀ (N : ℕ), 0 < N → ∀ (A : Set (ZMod N)) (x : ZMod N), 0 ∈ A → (∀ y : ZMod N, ∃ xs : List (ZMod N), xs.length = h ∧ (∀ z ∈ xs, z ∈ A ∪ {x}) ∧ xs.sum = y) → (∃ q : ℕ, ∀ y : ZMod N, ∃ xs : List (ZMod N), xs.length = q ∧ (∀ z ∈ xs, z ∈ A) ∧ xs.sum = y) → ∀ y : ZMod N, ∃ xs : List (ZMod N), xs.length = M ∧ (∀ z ∈ xs, z ∈ A) ∧ xs.sum = y)) :
    (∀ (N : ℕ), 0 < N → ∀ (A : Set (ZMod N)) (x : ZMod N), 0 ∈ A → (∀ y : ZMod N, ∃ xs : List (ZMod N), xs.length = h ∧ (∀ z ∈ xs, z ∈ A ∪ {x}) ∧ xs.sum = y) → (∃ q : ℕ, ∀ y : ZMod N, ∃ xs : List (ZMod N), xs.length = q ∧ (∀ z ∈ xs, z ∈ A) ∧ xs.sum = y) → ∀ y : ZMod N, ∃ xs : List (ZMod N), xs.length = M' ∧ (∀ z ∈ xs, z ∈ A) ∧ xs.sum = y) := by
  intro N hN A x h0 h1 h2 y
  obtain ⟨xs, hl, hm, hs⟩ := hb N hN A x h0 h1 h2 y
  refine ⟨xs ++ List.replicate (M' - M) 0, ?_, ?_, ?_⟩
  · simp [hl]
    omega
  · intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact hm z hz
    · rw [List.eq_of_mem_replicate hz]
      exact h0
  · simp [hs]

def H1 : Prop :=
  ∃ M : ℕ → ℕ, (∃ a : ℕ, ∀ h : ℕ, a ≤ h → h % 2 = 0 → (∀ (N : ℕ), 0 < N → ∀ (A : Set (ZMod N)) (x : ZMod N), 0 ∈ A → (∀ y : ZMod N, ∃ xs : List (ZMod N), xs.length = h ∧ (∀ z ∈ xs, z ∈ A ∪ {x}) ∧ xs.sum = y) → (∃ q : ℕ, ∀ y : ZMod N, ∃ xs : List (ZMod N), xs.length = q ∧ (∀ z ∈ xs, z ∈ A) ∧ xs.sum = y) → ∀ y : ZMod N, ∃ xs : List (ZMod N), xs.length = M h ∧ (∀ z ∈ xs, z ∈ A) ∧ xs.sum = y)) ∧
    Filter.Tendsto (fun h : ℕ => (M h : ℝ) / (h : ℝ) ^ 2) Filter.atTop (nhds (1 / 3 : ℝ))

def H2 : Prop :=
  ∃ M : ℕ → ℕ, (∃ a : ℕ, ∀ h : ℕ, a ≤ h → h % 2 = 1 → (∀ (N : ℕ), 0 < N → ∀ (A : Set (ZMod N)) (x : ZMod N), 0 ∈ A → (∀ y : ZMod N, ∃ xs : List (ZMod N), xs.length = h ∧ (∀ z ∈ xs, z ∈ A ∪ {x}) ∧ xs.sum = y) → (∃ q : ℕ, ∀ y : ZMod N, ∃ xs : List (ZMod N), xs.length = q ∧ (∀ z ∈ xs, z ∈ A) ∧ xs.sum = y) → ∀ y : ZMod N, ∃ xs : List (ZMod N), xs.length = M h ∧ (∀ z ∈ xs, z ∈ A) ∧ xs.sum = y)) ∧
    Filter.Tendsto (fun h : ℕ => (M h : ℝ) / (h : ℝ) ^ 2) Filter.atTop (nhds (1 / 3 : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_erdos_336.main := by
  intro hA hB
  obtain ⟨M1, ⟨a1, hM1⟩, t1⟩ := hA
  obtain ⟨M2, ⟨a2, hM2⟩, t2⟩ := hB
  have hfin := Erdos336.problem336_of_eventual_cyclicRemovalUpperThird
    ⟨fun h => max (M1 h) (M2 h), ?_, ?_⟩
  · obtain ⟨⟨H, hH⟩, hlim⟩ := hfin
    have hT := hlim H hH
    refine hT.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with r hr
    rw [Bridge.h_eq H hH r hr]
  · refine Filter.eventually_atTop.2 ⟨max a1 a2, fun h hh => ?_⟩
    rcases Nat.mod_two_eq_zero_or_one h with he | ho
    · exact crb_mono (le_max_left _ _) (hM1 h (le_of_max_le_left hh) he)
    · exact crb_mono (le_max_right _ _) (hM2 h (le_of_max_le_right hh) ho)
  · show Filter.Tendsto (fun h : ℕ => ((max (M1 h) (M2 h) : ℕ) : ℝ) / (h : ℝ) ^ 2) Filter.atTop
      (nhds (1 / 3 : ℝ))
    have hm := t1.max t2
    rw [max_self] at hm
    refine hm.congr (fun h => ?_)
    rw [Nat.cast_max, max_div_div_right (by positivity)]

end OMA.R_erdos_336_R1
