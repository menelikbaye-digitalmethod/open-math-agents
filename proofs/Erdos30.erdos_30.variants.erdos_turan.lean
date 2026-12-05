import FormalConjectures.ErdosProblems.«30»
import Mathlib.Combinatorics.Additive.Energy

/-!
The Erdős–Turán upper bound for finite Sidon sets.
Erdős and Turán, J. London Math. Soc. 16 (1941), 212–215,
https://doi.org/10.1112/jlms/s1-16.4.212.

The additive-energy argument follows the existing proof in Left to Solve
PR #61725. The first formal proof is recorded in PR #314. Apply Cauchy–Schwarz directly on the containing range of
window sums, then use `N + u + 1 ≤ (t + 1) * (u + 1)` for `t = N^(1/4)` and
`u = ⌊t^3⌋` to cancel the window length before estimating the
cardinality.
-/

open Finset

private abbrev Quadruple := (ℕ × ℕ) × ℕ × ℕ

private lemma energy_le (A B : Finset ℕ) (hS : IsSidon (A : Set ℕ)) :
    addEnergy A B ≤ A.card * B.card + B.offDiag.card := by
  unfold addEnergy
  rw [← card_filter_add_card_filter_not (fun x : Quadruple => x.1.1 = x.1.2)]
  rw [← card_product]
  refine add_le_add
    (card_le_card_of_injOn (fun x : Quadruple => (x.1.1, x.2.1)) (t := A ×ˢ B) ?_ ?_)
    (card_le_card_of_injOn (fun x : Quadruple => x.2) (t := B.offDiag) ?_ ?_)
  · rintro ⟨⟨a, c⟩, b, d⟩ hx
    simp at hx ⊢
    grind
  · rintro ⟨⟨a, c⟩, b, d⟩ hx ⟨⟨e, f⟩, g, h⟩ hy hxy
    simp at hx hy hxy ⊢
    grind
  · rintro ⟨⟨a, c⟩, b, d⟩ hx
    simp at hx ⊢
    grind
  · rintro ⟨⟨a, c⟩, b, d⟩ hx ⟨⟨e, f⟩, g, h⟩ hy hxy
    simp at hx hy hxy ⊢
    obtain ⟨rfl, rfl⟩ := hxy
    have := hS a (by simp [hx]) e (by simp [hy]) f (by simp [hy]) c (by simp [hx])
      (by omega)
    grind

private lemma window_bound {N : ℕ} (A : Finset ℕ) (hA : A ⊆ Icc 1 N)
    (hS : IsSidon (A : Set ℕ)) (u : ℕ) :
    A.card ^ 2 * (u + 1) ≤ (A.card + u) * (N + u + 1) := by
  have hfilter : ((A ×ˢ range (u + 1)).filter
      (fun x => x.1 + x.2 ∈ range (N + u + 1))) = A ×ˢ range (u + 1) := by
    apply filter_eq_self.2
    intro x hx
    obtain ⟨ha, hb⟩ := mem_product.mp hx
    have := (mem_Icc.mp (hA ha)).2
    simp only [mem_range] at hb ⊢
    omega
  have h := card_sq_le_card_mul_addEnergy A (range (u + 1)) (range (N + u + 1))
  simp only [hfilter, card_product, card_range, mul_pow] at h
  have he := energy_le A (range (u + 1)) hS
  simp [offDiag_card, ← Nat.mul_sub_one] at he
  refine le_of_mul_le_mul_left (a := u + 1) ?_ u.succ_pos
  nlinarith [Nat.mul_le_mul_left (N + u + 1) he]

theorem OMA.solution : type_of% @Erdos30.erdos_30.variants.erdos_turan := by
  refine ⟨2, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  obtain ⟨A, hA, hcard⟩ := exists_mem_eq_sup
    ((Icc 1 N).powerset.filter fun B : Finset ℕ => IsSidon (B : Set ℕ))
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, fun a ha => by simp at ha⟩⟩ card
  rw [mem_filter, mem_powerset] at hA
  change Erdos30.h N = A.card at hcard
  set t : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have ht4 : t ^ 4 = (N : ℝ) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hs : (N : ℝ).sqrt = t ^ 2 := by
    rw [← ht4, show t ^ 4 = (t ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [hcard, hs]
  let u := ⌊t ^ 3⌋₊
  have hu : (u : ℝ) ≤ t ^ 3 := Nat.floor_le (by positivity)
  have hu' : t ^ 3 ≤ (u : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hv : (N : ℝ) + u + 1 ≤ (t + 1) * ((u : ℝ) + 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hu' (show 0 ≤ t by positivity)]
  have hbound : (A.card : ℝ) ^ 2 ≤ ((A.card : ℝ) + t ^ 3) * (t + 1) := by
    refine le_of_mul_le_mul_right (a := (u : ℝ) + 1) ?_ (by positivity)
    calc
      _ ≤ ((A.card : ℝ) + u) * ((N : ℝ) + u + 1) := by
        exact_mod_cast window_bound A hA.1 hA.2 u
      _ ≤ ((A.card : ℝ) + t ^ 3) * ((t + 1) * ((u : ℝ) + 1)) :=
        mul_le_mul (add_le_add le_rfl hu) hv (by positivity) (by positivity)
      _ = _ := by ring
  by_contra! h
  have hlower : (t ^ 2 + 2 * t) * t ^ 2 ≤ (A.card : ℝ) * ((A.card : ℝ) - t - 1) :=
    mul_le_mul h.le (by linarith) (sq_nonneg t) (by positivity)
  nlinarith [pow_pos (by linarith : 0 < t) 3]
