import OMAStatements.S_mo_498708
import Mathlib

/-! STATUS: NEW

Michael Ren asked whether d forbidden values per input in a prime field can
always be avoided by a polynomial of degree at most d, and whether d is
always the least workable bound. This file refutes universal optimality.
At the Mersenne prime p = 2^127 - 1, any three allowed values per input
already permit degree at most p-4, one degree below d = p-3.

The key is to realize three moments simultaneously. Binary choices on
weighted Vandermonde directions either fill the space by translation growth,
or put many points into an affine plane. Pair swaps in that plane fill a
translate of its direction space. The remaining triples cover the scalar
quotient by Cauchy–Davenport. The Fourier expansion argument follows Alon
and Dubiner (Combinatorica 15, 1995, Proposition 2.4). The concentration
alternative is motivated by Nguyen and Vu (JCTA 119, 2012, Theorem 1.2).
This proof supplies the quantitative expansion and the plane argument
directly in Lean. Ren proposed the moment formulation on MathOverflow 498708.
-/

section
open Polynomial
open scoped BigOperators Polynomial

namespace OMA.R_mo_498708_R1

variable {p : ℕ} [Fact p.Prime]

private lemma interpolate_eval (y : ZMod p → ZMod p) (x : ZMod p) :
    (∑ t : ZMod p, C (y t) * (1 - (X + C (-t)) ^ (p - 1))).eval x = y x := by
  classical
  have hp : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  simp only [eval_finsetSum, eval_mul, eval_C, eval_sub, eval_one,
    eval_pow, eval_add, eval_X]
  rw [Finset.sum_eq_single x]
  · simp [zero_pow hp.ne']
  · intro t _ htx
    have hn : x + -t ≠ 0 := by simpa [← sub_eq_add_neg] using sub_ne_zero.mpr htx.symm
    simp [ZMod.pow_card_sub_one_eq_one hn]
  · simp

private lemma interpolate_natDegree_le {d : ℕ} (y : ZMod p → ZMod p)
    (h : ∀ j < p - 1 - d, ∑ t : ZMod p, t ^ j * y t = 0) :
    (∑ t : ZMod p, C (y t) * (1 - (X + C (-t)) ^ (p - 1))).natDegree ≤ d := by
  classical
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have hzero : (1 : (ZMod p)[X]).coeff i = 0 := by simp [coeff_one, show i ≠ 0 by omega]
  simp only [finsetSum_coeff, coeff_C_mul, coeff_sub, hzero, zero_sub,
    coeff_X_add_C_pow]
  by_cases he : i ≤ p - 1
  · have hz := h (p - 1 - i) (by omega)
    calc
      _ = ∑ t : ZMod p, ((-( (-1 : ZMod p) ^ (p - 1 - i))) *
          ((p - 1).choose i : ZMod p)) * (t ^ (p - 1 - i) * y t) := by
            apply Finset.sum_congr rfl
            intro t _
            rw [← neg_one_mul t, mul_pow]
            ring
      _ = 0 := by rw [← Finset.mul_sum, hz, mul_zero]
  · simp [Nat.choose_eq_zero_of_lt (by omega : p - 1 < i)]

theorem polynomial_of_moments {d : ℕ} (y : ZMod p → ZMod p)
    (h : ∀ j < p - 1 - d, ∑ t : ZMod p, t ^ j * y t = 0) :
    ∃ f : (ZMod p)[X], f.natDegree ≤ d ∧ ∀ x, f.eval x = y x :=
  ⟨_, interpolate_natDegree_le y h, interpolate_eval y⟩


end OMA.R_mo_498708_R1
end

section
open Polynomial
open scoped BigOperators Pointwise

namespace RenSharpness

abbrev V (p : ℕ) := Fin 3 → ZMod p

def dir {p : ℕ} (t : ZMod p) : V p := fun j => t ^ j.val

private lemma dir_roots {p : ℕ} [Fact p.Prime]
    (L : V p →ₗ[ZMod p] ZMod p) (hL : L ≠ 0) :
    (Finset.univ.filter (fun t : ZMod p => L (dir t) = 0)).card ≤ 2 := by
  classical
  let w (i : Fin 3) := L (Pi.single i 1)
  have apply_eq (v : V p) : L v = ∑ i, v i * w i := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hi : Pi.single i (v i) = v i • (Pi.single i 1 : V p) := by
      ext j
      by_cases he : j = i <;> simp [he]
    rw [hi, map_smul]; rfl
  let P : Polynomial (ZMod p) := C (w 0) + C (w 1) * X + C (w 2) * X ^ 2
  have hn : P ≠ 0 := by
    intro he
    have h0 := congrArg (fun q : Polynomial (ZMod p) => q.coeff 0) he
    have h1 := congrArg (fun q : Polynomial (ZMod p) => q.coeff 1) he
    have h2 := congrArg (fun q : Polynomial (ZMod p) => q.coeff 2) he
    simp [P, coeff_X_pow, coeff_C] at h0 h1 h2
    apply hL
    ext v
    simp [apply_eq, Fin.sum_univ_three, h0, h1, h2]
  have hdeg : P.natDegree ≤ 2 := by unfold P; compute_degree
  refine (Polynomial.card_le_degree_of_subset_roots (p := P) ?_).trans hdeg
  intro t ht
  apply (Polynomial.mem_roots hn).mpr
  have h := (Finset.mem_filter.mp ht).2
  rw [apply_eq] at h
  simp [Fin.sum_univ_three, dir] at h
  change P.eval t = 0
  simp only [P, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  linear_combination h

/-- Scalar sums obtainable using one listed value at every index of `I`. -/
noncomputable def sums {p : ℕ} [Fact p.Prime] {ι : Type*}
    (I : Finset ι) (C : ι → Finset (ZMod p)) : Finset (ZMod p) := by
  classical
  exact Finset.univ.filter (fun z => ∃ f : ι → ZMod p, (∀ i ∈ I, f i ∈ C i) ∧ I.sum f = z)

private lemma mem_sums {p : ℕ} [Fact p.Prime] {ι : Type*}
    {I : Finset ι} {C : ι → Finset (ZMod p)} {z : ZMod p} :
    z ∈ sums I C ↔ ∃ f : ι → ZMod p, (∀ i ∈ I, f i ∈ C i) ∧ I.sum f = z := by
  classical
  simp [sums]

private lemma triple_sum_bound {p : ℕ} [Fact p.Prime] {ι : Type*}
    (I : Finset ι) (C : ι → Finset (ZMod p)) (h : ∀ i ∈ I, 3 ≤ (C i).card) :
    min p (1 + 2 * I.card) ≤ (sums I C).card := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have hh : (0 : ZMod p) ∈ sums (∅ : Finset ι) C := mem_sums.mpr ⟨0, by simp, by simp⟩
    have hn := Finset.card_pos.mpr ⟨_, hh⟩
    simpa using (min_le_right p 1).trans hn
  | @insert i I hi ih =>
    have hcard := h i (Finset.mem_insert_self i I)
    have hprev := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hn : (sums I C).Nonempty := by
      apply Finset.card_pos.mp
      have hp := (Fact.out : p.Prime).two_le
      omega
    have hc := ZMod.cauchy_davenport (Fact.out : p.Prime) (Finset.card_pos.mp (by omega : 0 < (C i).card)) hn
    have incl : C i + sums I C ⊆ sums (insert i I) C := by
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨f, hf, rfl⟩ := mem_sums.mp hb
      apply mem_sums.mpr
      refine ⟨Function.update f i a, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa using ha
        · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)] using hf j hj
      · rw [Finset.sum_insert hi, Function.update_self, Finset.sum_update_of_notMem hi]
    have hle := Finset.card_le_card incl
    rw [Finset.card_insert_of_notMem hi]
    omega

private lemma everywhere {p : ℕ} [Fact p.Prime] (u : ZMod p → ZMod p)
    (J : Finset (ZMod p)) :
    (∑ t : ZMod p, (if t ∈ J then u t else 0) • dir t) = ∑ t ∈ J, u t • dir t := by
  classical
  simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]

private lemma normalized {p : ℕ} [Fact p.Prime] (hp : 12 ≤ p)
    (D : ZMod p → Finset (ZMod p)) (hd : ∀ t, 3 ≤ (D t).card)
    (h0 : ∀ t, 0 ∈ D t) (u : ZMod p → ZMod p) (hu : ∀ t, u t ∈ D t)
    (z : V p)
    (hh : (∀ v : V p, ∃ J : Finset (ZMod p), (∑ t ∈ J, u t • dir t) = v) ∨
      ∃ I : Finset (ZMod p), 4 * I.card ≤ p ∧
        ∃ L : V p →ₗ[ZMod p] ZMod p, L ≠ 0 ∧ ∃ c : ZMod p,
          ∀ v : V p, L v = c → ∃ J ⊆ I, (∑ t ∈ J, u t • dir t) = v) :
    ∃ y : ZMod p → ZMod p, (∀ t, y t ∈ D t) ∧ (∑ t, y t • dir t) = z := by
  classical
  rcases hh with all | ⟨I, hi, L, hL, c, lift⟩
  · obtain ⟨J, hJ⟩ := all z
    refine ⟨fun t => if t ∈ J then u t else 0, fun t => ?_, (everywhere u J).trans hJ⟩
    by_cases ht : t ∈ J <;> simp [ht, hu, h0]
  let E := Finset.univ.filter (fun t : ZMod p => L (dir t) = 0)
  let G := Iᶜ \ E
  let C (t : ZMod p) := (D t).image (fun a => a * L (dir t))
  have outside {t : ZMod p} (ht : t ∈ G) : t ∉ I ∧ L (dir t) ≠ 0 := by
    simpa [G, E] using ht
  have hcard (t) (ht : t ∈ G) : 3 ≤ (C t).card := by
    unfold C
    rw [Finset.card_image_of_injective _ (mul_left_injective₀ (outside ht).2)]
    exact hd t
  have hc := triple_sum_bound G C hcard
  have enough : p ≤ 1 + 2 * G.card := by
    have bad := dir_roots L hL
    change E.card ≤ 2 at bad
    have size := Finset.le_card_sdiff E Iᶜ
    rw [Finset.card_compl, ZMod.card] at size
    change p - I.card - E.card ≤ G.card at size
    omega
  rw [min_eq_left enough] at hc
  have full : sums G C = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [ZMod.card]; exact le_antisymm (by simpa using Finset.card_le_univ (sums G C)) hc)
  obtain ⟨v, hv, hsum⟩ := mem_sums.mp (show L z - c ∈ sums G C by simp [full])
  have sel (t : ZMod p) : ∃ y ∈ D t, (t ∈ G → y * L (dir t) = v t) ∧ (t ∉ G → y = 0) := by
    by_cases ht : t ∈ G
    · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp (hv t ht)
      exact ⟨y, hy, fun _ => he, by simp [ht]⟩
    · exact ⟨0, h0 t, by simp [ht], by simp⟩
  choose y hy hgood hrest using sel
  let R := ∑ t, y t • dir t
  have hR : L R = L z - c := by
    unfold R
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [← hsum]
    calc
      _ = ∑ t ∈ G, y t * L (dir t) := (Finset.sum_subset (Finset.subset_univ G) (by
        intro t _ ht; simp [hrest t ht])).symm
      _ = _ := Finset.sum_congr rfl (fun t ht => hgood t ht)
  obtain ⟨J, hj, he⟩ := lift (z - R) (by rw [map_sub, hR]; abel)
  refine ⟨fun t => (if t ∈ J then u t else 0) + y t, fun t => ?_, ?_⟩
  · by_cases ht : t ∈ J
    · have hng : t ∉ G := fun hg => (outside hg).1 (hj ht)
      simpa [ht, hrest t hng] using hu t
    · simpa [ht] using hy t
  · simp only [add_smul, Finset.sum_add_distrib]
    rw [everywhere, he]; change z - R + R = z; abel

def AlternativeAt (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ a : ZMod p → V p,
    (∀ L : V p →ₗ[ZMod p] ZMod p, L ≠ 0 →
      (Finset.univ.filter (fun t => L (a t) = 0)).card ≤ 2) →
    (∀ v : V p, ∃ J : Finset (ZMod p), (∑ t ∈ J, a t) = v) ∨
    ∃ I : Finset (ZMod p), 4 * I.card ≤ p ∧
      ∃ L : V p →ₗ[ZMod p] ZMod p, L ≠ 0 ∧ ∃ c : ZMod p,
        ∀ v : V p, L v = c → ∃ J ⊆ I, (∑ t ∈ J, a t) = v

theorem three_moments_at {p : ℕ} [Fact p.Prime] (hp : 12 ≤ p)
    (structural : AlternativeAt p) (B : ZMod p → Finset (ZMod p))
    (hb : ∀ t, 3 ≤ (B t).card) (z : V p) :
    ∃ y : ZMod p → ZMod p, (∀ t, y t ∈ B t) ∧ (∑ t, y t • dir t) = z := by
  classical
  have pairs (t : ZMod p) : ∃ a b, a ∈ B t ∧ b ∈ B t ∧ a ≠ b :=
    Finset.one_lt_card_iff.mp (by have := hb t; omega)
  choose b c hB hC hbc using pairs
  let D (t : ZMod p) := (B t).image (fun v => v - b t)
  let u (t : ZMod p) := c t - b t
  have hsz (t : ZMod p) : 3 ≤ (D t).card := by simpa [D, Finset.card_image_of_injective _ (fun a b hab => sub_left_injective hab)] using hb t
  have hzero (t : ZMod p) : 0 ∈ D t := Finset.mem_image.mpr ⟨_,hB t,sub_self _⟩
  have hu (t : ZMod p) : u t ∈ D t := Finset.mem_image.mpr ⟨_, hC t,rfl⟩
  have hnon (t : ZMod p) : u t ≠ 0 := sub_ne_zero.mpr (hbc t).symm
  have hstruct := structural (fun t => u t • dir t) (fun L hL => by
    simpa [map_smul, smul_eq_mul, hnon] using dir_roots L hL)
  obtain ⟨y, hy, he⟩ := normalized (by omega) D hsz hzero u hu (z - ∑ t, b t • dir t) hstruct
  refine ⟨fun t => y t + b t, fun t => ?_, ?_⟩
  · obtain ⟨v, hv, he⟩ := Finset.mem_image.mp (hy t)
    simpa [← he] using hv
  · simp only [add_smul, Finset.sum_add_distrib]; rw [he]; abel


theorem not_main_at {p : ℕ} [Fact p.Prime] (hp : 12 ≤ p)
    (structural : AlternativeAt p) : ¬ (type_of% @OMA.S_mo_498708.main) := by
  classical
  intro main
  have h := main p (p-3) (by omega)
  have h' : p - 3 ≤ p - 4 := h.2 (by
    intro B hB
    obtain ⟨y, hy, he⟩ := three_moments_at hp structural (fun t => (B t)ᶜ) (fun t => by
      rw [Finset.card_compl, ZMod.card, hB]; omega) 0
    obtain ⟨f, hf, hv⟩ := OMA.R_mo_498708_R1.polynomial_of_moments (d := p-4) y (by
      intro j hj
      let i : Fin 3 := ⟨j, by omega⟩
      have hh := congrFun he i
      simpa [Finset.sum_apply, dir, i, mul_comm] using hh)
    exact ⟨f, hf, fun t => hv t ▸ Finset.mem_compl.mp (hy t)⟩)
  omega


end RenSharpness
end

section
/-! Fixed numerical parameters for the three-dimensional translation argument.
Primality of the Mersenne number is certified by the Lucas–Lehmer test in the kernel. -/
namespace Ren.Witness
abbrev p : ℕ := 2^127-1
abbrev W₃ : ℕ := 2^16
abbrev L₃ : ℕ := 2^111
abbrev D₃ : ℕ := 8*L₃
abbrev T₃ : ℕ := (3*127)*D₃
abbrev s : ℕ := 2^107
abbrev W₂ : ℕ := 2^101
abbrev L₂ : ℕ := 2^26
abbrev D₂ : ℕ := 8*L₂
abbrev T₂ : ℕ := (2*127)*D₂

theorem prime : p.Prime := by
  change (mersenne 127).Prime
  apply lucas_lehmer_sufficiency 127 (by decide)
  norm_num

theorem ambient_bounds :
    W₃*L₃ ≥ p ∧ L₃ ≤ p ∧ 8*T₃ < p ∧ 4*W₃*s ≤ p-2*T₃ ∧
    p^3 ≤ 2^(3*127) := by decide +kernel

theorem plane_bounds :
    W₂*L₂ ≥ p ∧ L₂ ≤ p ∧ 8*W₂ ≤ s-4*T₂-1 ∧
    8*T₂ ≤ s ∧ 4*s ≤ p ∧ p^2 ≤ 2^(2*127) := by decide +kernel

end Ren.Witness
end

section
/-! Finite Fourier estimates for the translation-growth argument of Alon and Dubiner.
The scalar character sums are taken without normalization. -/
namespace Ren.Fourier
open Finset ZMod AddChar
open scoped BigOperators

private lemma orthogonal {p : ℕ} [NeZero p] (s : ZMod p) :
    ∑ u : ZMod p, stdAddChar (s*u) = if s=0 then (p:ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar p h)

theorem scalar_energy {p : ℕ} [NeZero p] (J : Finset (ZMod p)) :
    ∑ u : ZMod p, ‖∑ j ∈ J, stdAddChar (j*u)‖ ^ 2 = (p:ℝ) * J.card := by
  classical
  apply Complex.ofReal_inj.mp
  simp_rw [Complex.sq_norm]
  rw [Complex.ofReal_sum, Complex.ofReal_mul]
  simp only [Complex.ofReal_natCast]
  simp_rw [← Complex.mul_conj, map_sum, Finset.sum_mul, Finset.mul_sum]
  have term (j k u : ZMod p) :
      stdAddChar (j*u) * (starRingEnd ℂ) (stdAddChar (k*u)) =
        stdAddChar ((j-k)*u) := by
    rw [← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [term]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod p))) (t := J), orthogonal, sub_eq_zero]
  simp [mul_comm]

theorem multiplier_bound {ι : Type*} {p : ℕ} [NeZero p] (A : Finset ι)
    (J : Finset (ZMod p)) (f : ι → ZMod p) (B : ℕ)
    (cap : ∀ u, (A.filter (fun a => f a = u)).card ≤ B) :
    ‖∑ a ∈ A, ∑ j ∈ J, stdAddChar (j*f a)‖ ^ 2 ≤ (A.card:ℝ)*B*p*J.card := by
  classical
  let D (u : ZMod p) : ℂ := ∑ j ∈ J, stdAddChar (j*u)
  have h : (∑ a ∈ A, ‖D (f a)‖^2) ≤ B * ((p:ℝ)*J.card) := by
    rw [← scalar_energy J, Finset.mul_sum,
      ← Finset.sum_fiberwise_of_maps_to (s:=A) (t:=Finset.univ) (g:=f) (fun _ _ => mem_univ _) (fun a => ‖D (f a)‖^2)]
    apply Finset.sum_le_sum
    intro u _
    calc
      _ = ∑ _a ∈ A.filter (fun a => f a = u), ‖D u‖^2 := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [(Finset.mem_filter.mp ha).2]
      _ = ((A.filter (fun a => f a = u)).card:ℝ) * ‖D u‖^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast cap u) (sq_nonneg _)
  calc
    _ ≤ (∑ a ∈ A, ‖D (f a)‖)^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le A _) 2
    _ ≤ (A.card:ℝ) * ∑ a ∈ A, ‖D (f a)‖^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (A.card:ℝ) * (B * ((p:ℝ) * J.card)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring
end Ren.Fourier
end

section
/-! A spectral estimate for translations of a set in a finite abelian group.
This is the correlation step in the Alon–Dubiner expansion argument. -/
namespace Ren.Fourier
open Finset AddChar
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def energy (Y : Finset G) (χ : AddChar G ℂ) : ℝ := ‖∑ y ∈ Y, χ y‖^2

theorem correlation (Y : Finset G) (z : G) :
    ∑ χ : AddChar G ℂ, χ z * (energy Y χ : ℂ) =
      (Fintype.card G : ℂ) * (Y.filter (fun y => z+y ∈ Y)).card := by
  classical
  have h (χ : AddChar G ℂ) (x y : G) :
      χ z * (χ x * (starRingEnd ℂ) (χ y)) = χ (z+x-y) := by
    rw [← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    congr 1
    abel
  simp_rw [energy, Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul, mul_sum, h]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s:=univ) (t:=Y), AddChar.sum_apply_eq_ite, sub_eq_zero]
  simp [← Finset.sum_filter, mul_comm]

theorem total_energy (Y : Finset G) :
    ∑ χ : AddChar G ℂ, energy Y χ = (Fintype.card G : ℝ) * Y.card := by
  have h := congrArg Complex.re (correlation Y 0)
  simpa [Complex.re_sum, Complex.mul_re] using h

theorem translation_energy (Y : Finset G) (z : G) :
    ∑ χ : AddChar G ℂ, (χ z).re * energy Y χ =
      (Fintype.card G : ℝ) * (Y.filter (fun y => z+y ∈ Y)).card := by
  have h := congrArg Complex.re (correlation Y z)
  simpa [Complex.re_sum, Complex.mul_re] using h

/-- If nontrivial multipliers have real part at most half the degree, at least a quarter
of the indexed translations from a small set leave the set, counted with multiplicity. -/
theorem spectral_escape {ι : Type*} (I : Finset ι) (h : ι → G) (Y : Finset G)
    (hY : 2*Y.card ≤ Fintype.card G)
    (gap : ∀ χ : AddChar G ℂ, χ ≠ 0 → 2*(∑ i ∈ I, (χ (h i)).re) ≤ (I.card:ℝ)) :
    I.card * Y.card ≤ 4 * ∑ i ∈ I, (Y.filter (fun y => h i+y ∉ Y)).card := by
  classical
  let m : ℝ := I.card
  let y : ℝ := Y.card
  let g : ℝ := Fintype.card G
  let stay : ℝ := ∑ i ∈ I, ((Y.filter (fun v => h i+v ∈ Y)).card:ℝ)
  let leave : ℝ := ∑ i ∈ I, ((Y.filter (fun v => h i+v ∉ Y)).card:ℝ)
  have en : ∑ χ : AddChar G ℂ, energy Y χ = g*y := total_energy Y
  have co : ∑ χ : AddChar G ℂ, (∑ i ∈ I, (χ (h i)).re) * energy Y χ = g*stay := by
    simp_rw [sum_mul]
    rw [Finset.sum_comm]
    simp_rw [translation_energy]
    exact (Finset.mul_sum ..).symm
  have each (χ : AddChar G ℂ) :
      2*((∑ i ∈ I, (χ (h i)).re)*energy Y χ) ≤
        m*energy Y χ + (if χ=0 then m*y^2 else 0) := by
    by_cases hz : χ=0
    · subst χ
      simp [energy, m, y]
      ring_nf
      rfl
    · simp only [hz, if_false, add_zero, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (gap χ hz) (sq_nonneg _)
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun χ _ => each χ)
  rw [← mul_sum, co, sum_add_distrib, ← mul_sum, en] at total
  simp only [sum_ite_eq', mem_univ, if_true] at total
  have split : stay+leave=m*y := by
    dsimp [stay,leave,m,y]
    rw [← sum_add_distrib]
    simp_rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not]
    simp
  have half : 2*y ≤ g := by dsimp [y,g]; exact_mod_cast hY
  have gm : 0 < g := by dsimp [g]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have my : 0 ≤ m*y := by dsimp [m,y]; positivity
  have final : m*y ≤ 4*leave := by
    apply le_of_mul_le_mul_left (a:=g) _ gm
    nlinarith [mul_nonneg my (sub_nonneg.mpr half), congrArg (fun x : ℝ => g*x) split]
  dsimp [m,y,leave] at final
  exact_mod_cast final
end Ren.Fourier
end

section
/-! Single-row expansion from an affine-hyperplane fiber bound, using character
orthogonality and the translation-boundary argument of Alon and Dubiner. -/
namespace Ren.Fourier
open Finset ZMod AddChar
open scoped BigOperators Pointwise

variable {p : ℕ} [Fact p.Prime]
variable {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V]
variable {ι : Type*}

omit [DecidableEq V] in
/-- Every additive character on the vector space factors through the standard
character on the field via a linear form. -/
theorem exists_linear_character (χ : AddChar V ℂ) :
    ∃ ℓ : V →ₗ[ZMod p] ZMod p, ∀ v, χ v = stdAddChar (ℓ v) := by
  classical
  let T (f : V →ₗ[ZMod p] ZMod p) : AddChar V ℂ :=
    stdAddChar.compAddMonoidHom f.toAddMonoidHom
  let e := (Module.finBasis (ZMod p) V).toDualEquiv
  let _ : Fintype (V →ₗ[ZMod p] ZMod p) := Fintype.ofEquiv V e.toEquiv
  have inj : Function.Injective T := by
    intro f g he
    ext v
    exact ZMod.injective_stdAddChar (congrArg (fun ψ : AddChar V ℂ => ψ v) he)
  have hs : Function.Bijective T :=
    (Fintype.bijective_iff_injective_and_card T).mpr ⟨inj,by
      rw [AddChar.card_eq]
      exact Fintype.card_congr e.toEquiv.symm⟩
  obtain ⟨f,h⟩ := hs.2 χ
  exact ⟨f, fun v => congrArg (fun ψ : AddChar V ℂ => ψ v) h.symm⟩

/-- The number of elements leaving a set under translation. -/
def boundary (Y : Finset V) (g : V) : ℕ := (Y.filter (fun y => g+y ∉ Y)).card

omit [Fintype V] in
theorem boundary_add (Y : Finset V) (g h : V) :
    boundary Y (g+h) ≤ boundary Y g + boundary Y h := by
  classical
  let T := Y.filter (fun y => g+h+y ∉ Y)
  have left : (T.filter (fun y => h+y ∈ Y)).card ≤ boundary Y g := by
    apply Finset.card_le_card_of_injOn (fun y => h+y)
    · intro y hy
      obtain ⟨hy,hh⟩ := Finset.mem_filter.mp hy
      obtain ⟨_,hg⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hh,by rwa [← add_assoc]⟩
    · exact (add_right_injective h).injOn
  have right : (T.filter (fun y => h+y ∉ Y)).card ≤ boundary Y h := by
    apply Finset.card_le_card
    intro y hy
    obtain ⟨ht, hn⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,hn⟩
  have split := Finset.card_filter_add_card_filter_not (s:=T) (fun y => h+y ∈ Y)
  change T.card ≤ _
  omega

omit [Fintype V] in
theorem boundary_nsmul (Y : Finset V) (g : V) (j : ℕ) :
    boundary Y (j • g) ≤ j * boundary Y g := by
  induction j with
  | zero => simp [boundary]
  | succ j ih =>
    rw [succ_nsmul,Nat.succ_mul]
    exact (boundary_add Y _ _).trans (Nat.add_le_add_right ih _)

/-- A nontrivial linear form cannot concentrate more than B row positions on
one value. The conclusion selects one available row, not a scalar multiple. -/
theorem single_step (A : Finset ι) (x : ι → V) (Y : Finset V) (B L : ℕ)
    (hA : A.Nonempty) (hL : 0 < L) (hLp : L ≤ p)
    (half : 2*Y.card ≤ Fintype.card V) (num : 4*B*p ≤ A.card*L)
    (cap : ∀ ℓ : V →ₗ[ZMod p] ZMod p, ℓ ≠ 0 → ∀ t : ZMod p,
      (A.filter (fun i => ℓ (x i) = t)).card ≤ B) :
    ∃ i ∈ A, Y.card ≤ 4*L*boundary Y (x i) := by
  classical
  let J := (Finset.range L).image (fun j : ℕ => (j : ZMod p))
  have hj (j : ZMod p) (h : j ∈ J) : j.val < L := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    have hv := Finset.mem_range.mp hv
    rwa [ZMod.val_natCast_of_lt (hv.trans_le hLp)]
  have jc : J.card = L := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb he
    simpa only [ZMod.val_natCast_of_lt ((Finset.mem_range.mp ha).trans_le hLp),
      ZMod.val_natCast_of_lt ((Finset.mem_range.mp hb).trans_le hLp)] using congrArg ZMod.val he
  let I := A ×ˢ J
  let g (i : ι × ZMod p) : V := i.2.val • x i.1
  have gap (χ : AddChar V ℂ) (hne : χ ≠ 0) :
      2*(∑ i ∈ I, (χ (g i)).re) ≤ (I.card:ℝ) := by
    obtain ⟨ℓ,hℓ⟩ := exists_linear_character (p:=p) χ
    have nz : ℓ ≠ 0 := by
      rintro rfl
      apply hne
      ext v
      simpa using hℓ v
    let z : ℂ := ∑ a ∈ A, ∑ j ∈ J, stdAddChar (j*ℓ (x a))
    have hb := multiplier_bound A J (fun a => ℓ (x a)) B (cap ℓ nz)
    change ‖z‖^2 ≤ _ at hb
    have hr : 2*‖z‖ ≤ (A.card:ℝ)*L := by
      rw [jc] at hb
      have hn : (4:ℝ)*B*p ≤ (A.card:ℝ)*L := by exact_mod_cast num
      have prod := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (A.card:ℝ)*L)
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      nlinarith only [hb,prod]
    have eval : ∑ i ∈ I, (χ (g i)).re = z.re := by
      rw [Finset.sum_product]
      simp only [z, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro j h
      rw [hℓ]
      simp [g,map_nsmul,nsmul_eq_mul]
    rw [eval]
    simpa only [I,Finset.card_product,jc,Nat.cast_mul] using
      (mul_le_mul_of_nonneg_left (Complex.re_le_norm z) (by norm_num : (0:ℝ) ≤ 2)).trans hr
  have esc := spectral_escape I g Y half gap
  have ne : I.Nonempty := hA.product (Finset.card_pos.mp (jc ▸ hL))
  obtain ⟨i,hi,hiY⟩ : ∃ i ∈ I, Y.card ≤ 4*boundary Y (g i) := by
    by_contra! hn
    have bad := Finset.sum_lt_sum_of_nonempty ne hn
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, ← Finset.mul_sum] at bad
    exact (Nat.not_lt.mpr esc) bad
  obtain ⟨ha,hj'⟩ := Finset.mem_product.mp hi
  refine ⟨i.1,ha,hiY.trans ?_⟩
  have h := (boundary_nsmul Y (x i.1) i.2.val).trans
    (Nat.mul_le_mul_right (boundary Y (x i.1)) (hj _ hj').le)
  simpa [g, Nat.mul_assoc] using Nat.mul_le_mul_left 4 h

omit [Fintype V] in
theorem union_translate_card (Y : Finset V) (g : V) :
    Y.card + boundary Y g ≤ (Y ∪ (g +ᵥ Y)).card := by
  classical
  have e : boundary Y g ≤ ((g +ᵥ Y) \ Y).card := by
    apply Finset.card_le_card_of_injOn (fun y => g+y)
    · intro y hy
      obtain ⟨hy, hn⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_sdiff.mpr ⟨Finset.vadd_mem_vadd_finset hy,hn⟩
    · exact (add_right_injective g).injOn
  have h := Finset.card_sdiff_add_card (g +ᵥ Y) Y
  rw [Finset.union_comm] at h
  omega

/-- Growth of the actual union with a single available translate. -/
theorem single_step_growth (A : Finset ι) (x : ι → V) (Y : Finset V) (B L : ℕ)
    (hA : A.Nonempty) (hL : 0 < L) (hLp : L ≤ p)
    (half : 2*Y.card ≤ Fintype.card V) (num : 4*B*p ≤ A.card*L)
    (cap : ∀ ℓ : V →ₗ[ZMod p] ZMod p, ℓ ≠ 0 → ∀ t : ZMod p,
      (A.filter (fun i => ℓ (x i) = t)).card ≤ B) :
    ∃ i ∈ A, (1 + 1/(4*(L:ℝ))) * Y.card ≤ ((Y ∪ (x i +ᵥ Y)).card : ℝ) := by
  obtain ⟨i,hi,h⟩ := single_step A x Y B L hA hL hLp half num cap
  refine ⟨i,hi,?_⟩
  have lower : (Y.card:ℝ) ≤ (4*(L:ℝ))*boundary Y (x i) := by exact_mod_cast h
  have upper : (Y.card:ℝ) + boundary Y (x i) ≤ ((Y ∪ (x i +ᵥ Y)).card:ℝ) := by
    exact_mod_cast union_translate_card Y (x i)
  have hlr : (0:ℝ) < L := by exact_mod_cast hL
  have small := (div_le_iff₀ (show (0:ℝ)<4*L by positivity)).mpr
    (by simpa [mul_comm] using lower : (Y.card:ℝ) ≤ (boundary Y (x i):ℝ)*(4*L))
  linarith only [upper,small,show (1+1/(4*(L:ℝ)))*Y.card = Y.card + (Y.card:ℝ)/(4*L) by ring]

end Ren.Fourier
end

section
open scoped Pointwise
namespace RenGrowth

/-- A phase consumes at most `cost` fresh positions per move. The invariant can
record which partial sums have witnesses using the consumed positions. -/
theorem packed_growth {ι G : Type*} [DecidableEq ι]
    (rows : Finset ι) (Y₀ : Finset G) (cost steps : ℕ)
    (factor cutoff : ℝ) (hf : 0 ≤ factor) (bad : Prop)
    (packed : Finset ι → Finset G → Prop) (seed : packed ∅ Y₀)
    (enough : cutoff < factor ^ steps * Y₀.card)
    (move : ∀ I ⊆ rows, ∀ Y, packed I Y → I.card ≤ cost * steps →
      (Y.card : ℝ) ≤ cutoff → bad ∨
      ∃ J ⊆ rows \ I, J.card ≤ cost ∧ ∃ Z, packed (I ∪ J) Z ∧
        factor * (Y.card : ℝ) ≤ Z.card) :
    bad ∨ ∃ I ⊆ rows, I.card ≤ cost * steps ∧
      ∃ Y, packed I Y ∧ cutoff < (Y.card : ℝ) := by
  classical
  by_cases hb : bad
  · exact Or.inl hb
  right
  by_contra failure
  have small (I : Finset ι) (hI : I ⊆ rows) (hc : I.card ≤ cost * steps)
      (Y : Finset G) (hy : packed I Y) : (Y.card : ℝ) ≤ cutoff :=
    le_of_not_gt (fun h => failure ⟨I, hI, hc, Y, hy, h⟩)
  have run (t : ℕ) (ht : t ≤ steps) :
      ∃ I ⊆ rows, I.card ≤ cost * t ∧ ∃ Y, packed I Y ∧
        factor ^ t * (Y₀.card : ℝ) ≤ Y.card := by
    induction t with
    | zero => exact ⟨∅, Finset.empty_subset _, by simp, Y₀, seed, by simp⟩
    | succ t ih =>
      obtain ⟨I, hI, hc, Y, hy, hg⟩ := ih (by omega)
      have hc' := hc.trans (Nat.mul_le_mul_left cost (by omega : t ≤ steps))
      obtain ⟨J, hJ, hj, Z, hz, hgz⟩ :=
        (move I hI Y hy hc' (small I hI hc' Y hy)).resolve_left hb
      refine ⟨I ∪ J, Finset.union_subset hI (hJ.trans Finset.sdiff_subset), ?_, Z, hz, ?_⟩
      · exact (Finset.card_union_le _ _).trans (by simpa [Nat.mul_succ] using Nat.add_le_add hc hj)
      · calc
          factor ^ (t + 1) * (Y₀.card : ℝ) = factor * (factor ^ t * Y₀.card) := by ring
          _ ≤ factor * Y.card := mul_le_mul_of_nonneg_left hg hf
          _ ≤ Z.card := hgz
  obtain ⟨I, hi, hc, Y, hy, hg⟩ := run steps le_rfl
  exact (not_lt_of_ge (small I hi hc Y hy)) (enough.trans_le hg)

/-- Bernoulli's inequality converts a bound on single-step growth into an
explicit iteration count. -/
theorem iterated_doubling (q : ℝ) (D blocks : ℕ) (hq : 0 ≤ q)
    (hD : 1 ≤ D * q) : (2 : ℝ) ^ blocks ≤ (1+q) ^ (D * blocks) := by
  rw [pow_mul]
  apply pow_le_pow_left₀ (by norm_num)
  have h := one_add_mul_le_pow (show -(2 : ℝ) ≤ q by linarith) D
  linarith

end RenGrowth
end

section
open scoped Pointwise
namespace RenGrowth

variable {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [DecidableEq G]

/-- Each element has a binary-choice witness using only the displayed rows. -/
def BinaryPacked (x : ι → G) (I : Finset ι) (Y : Finset G) : Prop :=
  ∀ y ∈ Y, ∃ K ⊆ I, K.sum x = y

lemma binary_extend (x : ι → G) (I : Finset ι) (Y : Finset G)
    (h : BinaryPacked x I Y) {i : ι} (hi : i ∉ I) :
    BinaryPacked x (I ∪ {i}) (Y ∪ (x i +ᵥ Y)) := by
  classical
  intro y hy
  rcases Finset.mem_union.mp hy with h₁ | h₂
  · obtain ⟨K, hK, he⟩ := h y h₁
    exact ⟨K, hK.trans Finset.subset_union_left, he⟩
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_vadd_finset.mp h₂
    obtain ⟨K, hK, rfl⟩ := h b hb
    have hn : i ∉ K := fun hiK => hi (hK hiK)
    refine ⟨insert i K, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp
      · exact Finset.mem_union_left _ (hK hj)
    · rw [Finset.sum_insert hn]; rfl

/-- One phase either locates a deficient residual sequence or packs a set of
more than the requested size into at most the stated number of rows. -/
theorem binary_phase (x : ι → G) (rows : Finset ι) (steps : ℕ)
    (q cutoff : ℝ) (hq : 0 ≤ q) (enough : cutoff < (1+q)^steps)
    (deficient : Finset ι → Prop)
    (grow : ∀ R ⊆ rows, rows.card ≤ R.card + steps → ¬ deficient R →
      ∀ Y : Finset G, Y.Nonempty → (Y.card : ℝ) ≤ cutoff →
      ∃ i ∈ R, (1+q) * Y.card ≤ ((Y ∪ (x i +ᵥ Y)).card : ℝ)) :
    (∃ R ⊆ rows, rows.card ≤ R.card + steps ∧ deficient R) ∨
    ∃ I ⊆ rows, I.card ≤ steps ∧
      ∃ Y : Finset G, BinaryPacked x I Y ∧ cutoff < (Y.card : ℝ) := by
  classical
  let bad := ∃ R ⊆ rows, rows.card ≤ R.card + steps ∧ deficient R
  let packed (I : Finset ι) (Y : Finset G) := Y.Nonempty ∧ BinaryPacked x I Y
  have seed : packed ∅ {0} := by
    refine ⟨Finset.singleton_nonempty _, ?_⟩
    intro y hy
    have : y = 0 := Finset.mem_singleton.mp hy
    exact ⟨∅, by simp, by simp [this]⟩
  have step (I : Finset ι) (hI : I ⊆ rows) (Y : Finset G) (hp : packed I Y)
      (ht : I.card ≤ 1*steps) (hy : (Y.card : ℝ) ≤ cutoff) :
      bad ∨ ∃ J ⊆ rows \ I, J.card ≤ 1 ∧ ∃ Z, packed (I ∪ J) Z ∧
        (1+q) * Y.card ≤ (Z.card : ℝ) := by
    have hres : rows.card ≤ (rows \ I).card + steps := by
      have he := Finset.card_sdiff_add_card_eq_card hI
      omega
    by_cases hd : deficient (rows \ I)
    · exact Or.inl ⟨_, Finset.sdiff_subset, hres, hd⟩
    obtain ⟨i, hi, hg⟩ := grow _ Finset.sdiff_subset hres hd Y hp.1 hy
    exact Or.inr ⟨{i}, Finset.singleton_subset_iff.mpr hi, by simp, _,
      ⟨hp.1.mono Finset.subset_union_left, binary_extend x I Y hp.2 (Finset.mem_sdiff.mp hi).2⟩, hg⟩
  rcases packed_growth rows {0} 1 steps (1+q) cutoff (by linarith) bad packed
      seed (by simpa using enough) step with b | ⟨I,hI,hc,Y,hp,hy⟩
  · exact Or.inl b
  · exact Or.inr ⟨I,hI,by simpa using hc,Y,hp.2,hy⟩

theorem cover_of_halves [Fintype G] (Y Z : Finset G)
    (hy : Fintype.card G < 2 * Y.card) (hz : Fintype.card G < 2 * Z.card) (g : G) :
    ∃ y ∈ Y, ∃ z ∈ Z, y + z = g := by
  classical
  let T := Z.image (fun z => g-z)
  have hc : T.card = Z.card := Finset.card_image_of_injective _ (sub_right_injective)
  by_contra! no
  have dis : Disjoint Y T := by
    refine Finset.disjoint_left.mpr ?_
    intro y hy hT
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hT
    exact no _ hy _ hz (by abel)
  have hu := Finset.card_le_univ (Y ∪ T)
  rw [Finset.card_union_of_disjoint dis, hc] at hu
  omega

/-- On disjoint rows two sets of binary partial sums exceeding half suffice to
give a binary representation for every target. -/
theorem join_halves [Fintype G] (x : ι → G) (I J : Finset ι)
    (hd : Disjoint I J) (Y Z : Finset G) (hY : BinaryPacked x I Y)
    (hZ : BinaryPacked x J Z) (hy : Fintype.card G < 2 * Y.card)
    (hz : Fintype.card G < 2 * Z.card) (g : G) :
    ∃ K ⊆ I ∪ J, K.sum x = g := by
  obtain ⟨y, hy', z, hz', he⟩ := cover_of_halves Y Z hy hz g
  obtain ⟨K, hK, rfl⟩ := hY y hy'
  obtain ⟨L, hL, rfl⟩ := hZ z hz'
  exact ⟨K ∪ L, Finset.union_subset_union hK hL, (Finset.sum_union (hd.mono hK hL)).trans he⟩

end RenGrowth
end

section
namespace RenGrowth

variable {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [DecidableEq G]

/-- Run the same phase on the original rows and then on the complement of the
rows used in the first phase. -/
theorem two_phases (rows : Finset ι) (quota : ℕ) (bad : Prop) (P : Finset ι → Prop)
    (phase : ∀ R ⊆ rows, rows.card ≤ R.card + quota →
      bad ∨ ∃ I ⊆ R, I.card ≤ quota ∧ P I) :
    bad ∨ ∃ I ⊆ rows, ∃ J ⊆ rows, Disjoint I J ∧
      I.card ≤ quota ∧ J.card ≤ quota ∧ P I ∧ P J := by
  classical
  rcases phase rows (by rfl) (by omega) with h | ⟨I, hI, hi, hp⟩
  · exact Or.inl h
  have hcard := Finset.card_sdiff_add_card_eq_card hI
  rcases phase (rows \ I) Finset.sdiff_subset (by omega) with h | ⟨J, hJ, hj, hq⟩
  · exact Or.inl h
  · have dis : Disjoint I J := Finset.disjoint_left.mpr
        (fun i hi hj => (Finset.mem_sdiff.mp (hJ hj)).2 hi)
    exact Or.inr ⟨I,hI,J,hJ.trans Finset.sdiff_subset,dis,hi,hj,hp,hq⟩

open scoped Pointwise

/-- The whole group is represented by binary choices, or some unused sequence
loses the expansion hypothesis while fewer than two phase budgets were spent. -/
theorem binary_cover_or_deficient [Fintype G] (x : ι → G) (rows : Finset ι) (steps : ℕ)
    (q : ℝ) (hq : 0 ≤ q) (enough : (Fintype.card G : ℝ)/2 < (1+q)^steps)
    (deficient : Finset ι → Prop)
    (grow : ∀ R ⊆ rows, rows.card ≤ R.card + 2*steps → ¬ deficient R →
      ∀ Y : Finset G, Y.Nonempty → (Y.card : ℝ) ≤ (Fintype.card G : ℝ)/2 →
      ∃ i ∈ R, (1+q) * Y.card ≤ ((Y ∪ (x i +ᵥ Y)).card : ℝ)) :
    (∃ R ⊆ rows, rows.card ≤ R.card + 2*steps ∧ deficient R) ∨
      ∀ g : G, ∃ K ⊆ rows, K.sum x = g := by
  classical
  let B := ∃ R ⊆ rows, rows.card ≤ R.card + 2*steps ∧ deficient R
  let P (I : Finset ι) := ∃ Y : Finset G,
    BinaryPacked x I Y ∧ (Fintype.card G : ℝ)/2 < Y.card
  have phase (R : Finset ι) (hr : R ⊆ rows) (hc : rows.card ≤ R.card + steps) :
      B ∨ ∃ I ⊆ R, I.card ≤ steps ∧ P I := by
    have gh S (hs : S ⊆ R) (hcS : R.card ≤ S.card + steps) :=
      grow S (hs.trans hr) (by omega : rows.card ≤ S.card + 2*steps)
    rcases binary_phase x R steps q _ hq enough deficient gh with
      ⟨S,hs,hn,hd⟩ | h
    · exact Or.inl ⟨S,hs.trans hr,by omega,hd⟩
    · exact Or.inr h
  rcases two_phases rows steps B P phase with b |
    ⟨I,hI,J,hJ,hd,_,_,⟨Y,hy,hY⟩,⟨Z,hz,hZ⟩⟩
  · exact Or.inl b
  · right
    have hy' : Fintype.card G < 2 * Y.card := by exact_mod_cast (show
        (Fintype.card G : ℝ) < 2 * Y.card by linarith)
    have hz' : Fintype.card G < 2 * Z.card := by exact_mod_cast (show
        (Fintype.card G : ℝ) < 2 * Z.card by linarith)
    intro g
    obtain ⟨K,hK,he⟩ := join_halves x I J hd Y Z hy hz hy' hz' g
    exact ⟨K,hK.trans (Finset.union_subset hI hJ),he⟩

end RenGrowth
end

section
open scoped Pointwise
namespace RenGrowth

variable {ι G H : Type*} [DecidableEq ι] [AddCommGroup G] [AddCommGroup H] [DecidableEq H]

/-- An entire translate of the represented set is attainable by binary choices. -/
def TranslatePacked (x : ι → G) (f : H →+ G) (I : Finset ι) (Y : Finset H) : Prop :=
  ∃ u : G, ∀ y ∈ Y, ∃ K ⊆ I, K.sum x = u + f y

theorem pair_extend (x : ι → G) (f : H →+ G) (I : Finset ι) (Y : Finset H)
    (h : TranslatePacked x f I Y) {i j : ι} (hi : i ∉ I) (hj : j ∉ I)
    (d : H) (hd : f d = x j - x i) :
    TranslatePacked x f (I ∪ {i,j}) (Y ∪ (d +ᵥ Y)) := by
  classical
  obtain ⟨u,hu⟩ := h
  refine ⟨u + x i, ?_⟩
  intro y hy
  rcases Finset.mem_union.mp hy with h₁ | h₂
  · obtain ⟨K, hK, he⟩ := hu y h₁
    refine ⟨insert i K, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · simp
      · exact Finset.mem_union_left _ (hK hw)
    · rw [Finset.sum_insert (fun h => hi (hK h)), he]; abel
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_vadd_finset.mp h₂
    obtain ⟨K,hK,he⟩ := hu b hb
    refine ⟨insert j K, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · simp
      · exact Finset.mem_union_left _ (hK hw)
    · change (∑ w ∈ insert j K, x w) = u + x i + f (d+b)
      rw [Finset.sum_insert (fun h => hj (hK h)), he, map_add, hd]; abel

/-- Two phases of pair swaps fill a translate using at most four positions
for each unit of the one-phase step budget. The map embeds the direction space
in the ambient additive group; the conclusion needs only additivity. -/
theorem pair_cover [Fintype H] (x : ι → G) (f : H →+ G) (rows : Finset ι) (steps : ℕ)
    (q : ℝ) (hq : 0 ≤ q) (enough : (Fintype.card H : ℝ)/2 < (1+q)^steps)
    (grow : ∀ R ⊆ rows, rows.card ≤ R.card + 4*steps →
      ∀ Y : Finset H, Y.Nonempty → (Y.card : ℝ) ≤ (Fintype.card H : ℝ)/2 →
      ∃ i ∈ R, ∃ j ∈ R, ∃ d : H, f d = x j - x i ∧
        (1+q) * Y.card ≤ ((Y ∪ (d +ᵥ Y)).card : ℝ)) :
    ∃ I ⊆ rows, I.card ≤ 4*steps ∧
      ∃ u : G, ∀ y : H, ∃ K ⊆ I, K.sum x = u + f y := by
  classical
  let P (I : Finset ι) := ∃ Y : Finset H, TranslatePacked x f I Y ∧
    (Fintype.card H : ℝ)/2 < Y.card
  have phase (R : Finset ι) (hr : R ⊆ rows) (hc : rows.card ≤ R.card + 2*steps) :
      False ∨ ∃ I ⊆ R, I.card ≤ 2*steps ∧ P I := by
    let packed (I : Finset ι) (Y : Finset H) := Y.Nonempty ∧ TranslatePacked x f I Y
    have seed : packed ∅ {0} := by
      refine ⟨Finset.singleton_nonempty _, 0, ?_⟩
      intro y hy
      have he := Finset.mem_singleton.mp hy
      exact ⟨∅, by simp, by simp [he]⟩
    have move (I : Finset ι) (hI : I ⊆ R) (Y : Finset H) (hp : packed I Y)
        (ht : I.card ≤ 2*steps) (hy : (Y.card : ℝ) ≤ (Fintype.card H : ℝ)/2) :
        False ∨ ∃ J ⊆ R \ I, J.card ≤ 2 ∧ ∃ Z, packed (I ∪ J) Z ∧
          (1+q) * Y.card ≤ (Z.card : ℝ) := by
      have he := Finset.card_sdiff_add_card_eq_card hI
      obtain ⟨i,hi,j,hj,d,hd,hg⟩ := grow (R \ I) (Finset.sdiff_subset.trans hr)
        (by omega) Y hp.1 hy
      refine Or.inr ⟨{i,j}, ?_, ?_, _, ⟨hp.1.mono Finset.subset_union_left,
        pair_extend x f I Y hp.2 (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).2 d hd⟩, hg⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | h
        · exact hi
        · simpa [Finset.mem_singleton.mp h] using hj
      · exact (Finset.card_insert_le _ _).trans (by simp)
    rcases packed_growth R {0} 2 steps (1+q) _ (by linarith) False packed seed
        (by simpa using enough) move with b | ⟨I,hI,ha,Y,hp,hy⟩
    · exact Or.inl b
    · exact Or.inr ⟨I,hI,ha,Y,hp.2,hy⟩
  obtain ⟨I,hI,J,hJ,hd,hi,hj,⟨Y,⟨u,hu⟩,hY⟩,⟨Z,⟨v,hv⟩,hZ⟩⟩ :=
    (two_phases rows (2*steps) False P phase).resolve_left id
  refine ⟨I ∪ J, Finset.union_subset hI hJ, (Finset.card_union_le _ _).trans (by omega), u+v, ?_⟩
  have hy' : Fintype.card H < 2 * Y.card := by exact_mod_cast (show
      (Fintype.card H : ℝ) < 2 * Y.card by linarith)
  have hz' : Fintype.card H < 2 * Z.card := by exact_mod_cast (show
      (Fintype.card H : ℝ) < 2 * Z.card by linarith)
  intro y
  obtain ⟨a,ha,b,hb,rfl⟩ := cover_of_halves Y Z hy' hz' y
  obtain ⟨K,hK,he⟩ := hu a ha
  obtain ⟨L,hL,he'⟩ := hv b hb
  refine ⟨K ∪ L, Finset.union_subset_union hK hL, ?_⟩
  rw [Finset.sum_union (hd.mono hK hL), he, he', map_add]; abel

end RenGrowth
end

section
namespace RenGrowth

/-- At the specified boundary gain there are enough steps to exceed half. -/
theorem enough_steps (volume L bits : ℕ) (hL : 0 < L) (hv : 0 < volume)
    (hb : volume ≤ 2 ^ bits) :
    (volume : ℝ)/2 < (1 + 1 / (4*(L:ℝ))) ^ (bits*(8*L)) := by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hg : 1 ≤ ((8*L : ℕ) : ℝ) * (1 / (4*(L:ℝ))) := by
    push_cast
    field_simp
    linarith
  have h := iterated_doubling (1/(4*(L:ℝ))) (8*L) bits (by positivity) hg
  rw [Nat.mul_comm (8*L) bits] at h
  exact lt_of_lt_of_le (show (volume : ℝ)/2 < (2 : ℝ)^bits by
    have hb' : (volume : ℝ) ≤ (2 : ℝ)^bits := by exact_mod_cast hb
    have hv' : (0 : ℝ) < volume := by exact_mod_cast hv
    linarith) h

end RenGrowth
end

section
/-! The linear-algebra ingredients for the explicit three-dimensional threshold.
The hypothesis on origin hyperplanes implies the required affine-line incidence
bound inside every affine plane and after subtraction of an anchor. -/

namespace RenSharpness

open scoped BigOperators

/-- Differences of points in one affine fiber, measured from an anchor. -/
def kerDifference {F U : Type*} [Field F] [AddCommGroup U] [Module F U]
    (L : U →ₗ[F] F) (x y : U) (h : L x = L y) : LinearMap.ker L :=
  ⟨x-y, by rw [LinearMap.mem_ker, map_sub, h, sub_self]⟩

/-- The preimage of an affine line inside the rich plane lies in some
origin hyperplane, even when the rich plane passes through the origin. -/
theorem plane_difference_fiber_bound {p : ℕ} [Fact p.Prime]
    (x : ZMod p → V p)
    (generic : ∀ L : V p →ₗ[ZMod p] ZMod p, L ≠ 0 →
      (Finset.univ.filter (fun t => L (x t) = 0)).card ≤ 2)
    (L : V p →ₗ[ZMod p] ZMod p) (hL : L ≠ 0) (y : V p)
    (R : Finset (ZMod p)) (hr : ∀ t ∈ R, L (x t) = L y)
    (φ : LinearMap.ker L →ₗ[ZMod p] ZMod p) (hφ : φ ≠ 0) (b : ZMod p) :
    (R.attach.filter (fun (t : R) => φ (kerDifference L (x t) y (hr t t.2)) = b)).card ≤ 2 := by
  classical
  let C := R.attach.filter (fun (t : R) => φ (kerDifference L (x t) y (hr t t.2)) = b)
  obtain ⟨f, hf⟩ := φ.exists_extend
  have extf (z : LinearMap.ker L) : f z = φ z := LinearMap.congr_fun hf z
  let c := L y
  let d := b + f y
  let ψ : V p →ₗ[ZMod p] ZMod p := c • f - d • L
  have bounds (g : V p →ₗ[ZMod p] ZMod p) (hg : g ≠ 0)
      (vanish : ∀ (t : R), t ∈ C → g (x t) = 0) : C.card ≤ 2 := by
    have incl : C.image Subtype.val ⊆ Finset.univ.filter (fun t => g (x t) = 0) := by
      intro t ht
      obtain ⟨s,hs,heq⟩ := Finset.mem_image.mp ht
      rw [← heq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, vanish s hs⟩
    have bound := (Finset.card_le_card incl).trans (generic g hg)
    simpa [Finset.card_image_of_injective _ Subtype.val_injective] using bound
  by_cases hc : c = 0
  · exact bounds L hL (fun t _ => (hr t t.2).trans hc)
  have hψ : ψ ≠ 0 := by
    intro hz
    apply hφ
    ext v
    have h := LinearMap.congr_fun hz (v : V p)
    have hl : L v = 0 := v.2
    simp only [ψ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hl, mul_zero, sub_zero,
      LinearMap.zero_apply, extf] at h
    exact (mul_eq_zero.mp h).resolve_left hc
  apply bounds ψ hψ
  intro t ht
  have h := (Finset.mem_filter.mp ht).2
  have hh := extf (kerDifference L (x t) y (hr t t.2))
  change f (x t - y) = _ at hh
  rw [map_sub, h] at hh
  change c * f (x t) - d * L (x t) = 0
  rw [hr t t.2]; change c * f (x t) - (b + f y) * c = 0
  linear_combination c * hh

/-- A nonzero functional on three coordinates has exactly p² vectors in its kernel. -/
theorem card_ker_three {p : ℕ} [Fact p.Prime]
    (L : V p →ₗ[ZMod p] ZMod p) (hL : L ≠ 0) [Fintype (LinearMap.ker L)] :
    Fintype.card (LinearMap.ker L) = p^2 := by
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero hL
  have dim : Module.finrank (ZMod p) (LinearMap.ker L) = 2 := by
    have hv : Module.finrank (ZMod p) (V p) = 3 := by simp [V]
    omega
  simpa [ZMod.card, dim] using Module.card_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker L)

end RenSharpness
end

section
open scoped Pointwise
namespace RenGrowth
open Ren.Witness

/-- Failure of binary subset sums to cover the whole 3-space forces a fiber
of some nonzero linear map to contain s rows, at the fixed witness prime. -/
theorem ambient {V : Type*} [Fact p.Prime] [AddCommGroup V]
    [Module (ZMod p) V] [Fintype V] [DecidableEq V] (hV : Fintype.card V = p^3)
    (x : ZMod p → V) :
    (∀ v : V, ∃ K : Finset (ZMod p), K.sum x = v) ∨
      ∃ ℓ : V →ₗ[ZMod p] ZMod p, ℓ ≠ 0 ∧ ∃ t : ZMod p,
        s ≤ ((Finset.univ : Finset (ZMod p)).filter (fun i => ℓ (x i) = t)).card := by
  classical
  let bad (R : Finset (ZMod p)) := ∃ ℓ : V →ₗ[ZMod p] ZMod p, ℓ ≠ 0 ∧
    ∃ t : ZMod p, s ≤ (R.filter (fun i => ℓ (x i) = t)).card
  let q : ℝ := 1/(4*(L₃:ℝ))
  have q0 : 0 ≤ q := by dsimp [q]; positivity
  have enough : (Fintype.card V : ℝ)/2 < (1+q)^T₃ := by
    apply enough_steps _ L₃ (3*127) (by decide) Fintype.card_pos
    exact hV ▸ ambient_bounds.2.2.2.2
  have grow (R : Finset (ZMod p)) (_ : R ⊆ Finset.univ)
      (hc : (Finset.univ : Finset (ZMod p)).card ≤ R.card + 2*T₃)
      (hbad : ¬ bad R) (Y : Finset V) (_ : Y.Nonempty)
      (hs : (Y.card : ℝ) ≤ (Fintype.card V : ℝ)/2) :
      ∃ i ∈ R, (1+q) * Y.card ≤ ((Y ∪ (x i +ᵥ Y)).card : ℝ) := by
    rw [Finset.card_univ, ZMod.card] at hc
    have hR : 4*W₃*s ≤ R.card := ambient_bounds.2.2.2.1.trans (by omega)
    have hcard : 0 < R.card := lt_of_lt_of_le (by decide : 0 < 4*W₃*s) hR
    have num : 4*s*p ≤ R.card*L₃ := calc
      4*s*p ≤ 4*s*(W₃*L₃) := Nat.mul_le_mul_left _ ambient_bounds.1
      _ = (4*W₃*s)*L₃ := by ring
      _ ≤ R.card*L₃ := Nat.mul_le_mul_right _ hR
    apply Ren.Fourier.single_step_growth R x Y s L₃ (Finset.card_pos.mp hcard) (by decide) ambient_bounds.2.1 (by exact_mod_cast (show
      2 * (Y.card : ℝ) ≤ Fintype.card V by linarith only [hs])) num
    intro ℓ hℓ t
    exact Nat.le_of_lt (lt_of_not_ge (fun hb => hbad ⟨ℓ,hℓ,t,hb⟩))
  rcases binary_cover_or_deficient x Finset.univ T₃ q q0 enough bad grow with
    ⟨R, hR, _, ℓ, hℓ, t, hh⟩ | all
  · exact Or.inr ⟨ℓ,hℓ,t,hh.trans (Finset.card_le_card (Finset.filter_subset_filter _ hR))⟩
  · exact Or.inl (fun v => by obtain ⟨K,_,hv⟩ := all v; exact ⟨K,hv⟩)

end RenGrowth
end

section
/-! Convert pair-swap growth in a rich affine plane into binary subset sums
covering an entire fiber of a linear functional. -/

open scoped BigOperators Pointwise Classical
namespace RenSharpness

variable {p : ℕ} [Fact p.Prime]

/-- A rich affine plane supplies the fiber alternative in the selection argument.
Here `dist` is the Fourier sampling cutoff L and `steps` is the budget in each phase. -/
theorem rich_plane (x : ZMod p → V p)
    (generic : ∀ L : V p →ₗ[ZMod p] ZMod p, L ≠ 0 →
      (Finset.univ.filter (fun t => L (x t) = 0)).card ≤ 2)
    (L : V p →ₗ[ZMod p] ZMod p) (hL : L ≠ 0)
    (c : ZMod p) (rows : Finset (ZMod p)) (hrow : ∀ i ∈ rows, L (x i) = c)
    (steps dist : ℕ) (hd : 0 < dist) (hdp : dist ≤ p)
    (hnum : 8*p ≤ (rows.card - 4*steps)*dist) (hbud : 16*steps ≤ p)
    (henough : ((p : ℝ)^2)/2 < (1 + 1 / (4 * (dist : ℝ))) ^ steps) :
    ∃ I : Finset (ZMod p), 4*I.card ≤ p ∧
      ∃ d : ZMod p, ∀ v : V p, L v = d → ∃ J ⊆ I, (∑ t ∈ J, x t) = v := by
  classical
  let H := LinearMap.ker L
  let f : H →+ V p := (LinearMap.ker L).subtype.toAddMonoidHom
  let q : ℝ := 1 / (4 * (dist : ℝ))
  have hf (v : H) : f v = (v : V p) := rfl
  have he : (Fintype.card H : ℝ) / 2 < (1+q)^steps := by
    have hc : Fintype.card H = p^2 := card_ker_three L hL
    simpa only [hc, Nat.cast_pow, q] using henough
  obtain ⟨I, _, hI, offset, fill⟩ := RenGrowth.pair_cover x f rows steps q (by dsimp [q]; positivity) he (by
    intro R hR hr Y _ hY
    have hsize : rows.card - 4*steps ≤ R.card := by omega
    have htotal : 8*p ≤ R.card * dist := hnum.trans (Nat.mul_le_mul_right dist hsize)
    have hne : R.Nonempty := by
      apply Finset.card_pos.mp
      by_contra! zz
      have he : R.card = 0 := by omega
      have hp := (Fact.out : p.Prime).two_le
      simp [he] at htotal
      omega
    obtain ⟨i, hi⟩ := hne
    have same (t) (ht : t ∈ R) : L (x t) = L (x i) := (hrow t (hR ht)).trans (hrow i (hR hi)).symm
    let v (t : R) : H := kerDifference L (x t) (x i) (same t t.2)
    have hhalf : 2 * Y.card ≤ Fintype.card H := by exact_mod_cast (show (2:ℝ)*Y.card ≤ Fintype.card H by linarith)
    have htotal' : 4*2*p ≤ R.attach.card * dist := by simpa using htotal
    obtain ⟨j, _, grow⟩ := Ren.Fourier.single_step_growth R.attach v Y 2 dist
      ⟨⟨i,hi⟩, R.mem_attach _⟩ hd hdp hhalf htotal' (fun φ hφ b =>
        plane_difference_fiber_bound x generic L hL (x i) R same φ hφ b)
    exact ⟨i, hi, j, j.2, v j, rfl, grow⟩)
  refine ⟨I, by omega, L offset, ?_⟩
  intro v hv
  let w : H := kerDifference L v offset hv
  obtain ⟨J, hJ, hsum⟩ := fill w
  refine ⟨J, hJ, hsum.trans ?_⟩
  change offset + (v - offset) = v
  abel

end RenSharpness
end

section
namespace Ren.Witness

/-- A concrete prime at which the universal degree optimality claim fails. -/
theorem alternative [Fact p.Prime] : RenSharpness.AlternativeAt p := by
  classical
  intro x generic
  have hV : Fintype.card (RenSharpness.V p) = p^3 := by
    simp only [RenSharpness.V, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have step := RenGrowth.ambient hV x
  rcases step with full | ⟨L,hL,c,hrows⟩
  · exact Or.inl full
  · let rows := (Finset.univ : Finset (ZMod p)).filter (fun i => L (x i) = c)
    have enough : ((p:ℝ)^2)/2 < (1+1/(4*(L₂:ℝ)))^T₂ := by
      simpa only [Nat.cast_pow, T₂,D₂] using
        RenGrowth.enough_steps (p^2) L₂ (2*127) (by decide) (by decide) plane_bounds.2.2.2.2.2
    have num : 8*p ≤ (rows.card-4*T₂)*L₂ :=
      le_trans (by decide +kernel : 8*p ≤ (s-4*T₂)*L₂)
        (Nat.mul_le_mul_right L₂ (Nat.sub_le_sub_right hrows _))
    obtain ⟨I,hI,d,fill⟩ := RenSharpness.rich_plane x generic L hL c rows
      (fun _ hi => (Finset.mem_filter.mp hi).2) T₂ L₂ (by decide) plane_bounds.2.1
      num (by decide +kernel) enough
    exact Or.inr ⟨I,hI,L,hL,d,fill⟩

end Ren.Witness

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498708.main) := by
  let : Fact Ren.Witness.p.Prime := ⟨Ren.Witness.prime⟩
  exact RenSharpness.not_main_at (by decide : 12 ≤ Ren.Witness.p) Ren.Witness.alternative
end
