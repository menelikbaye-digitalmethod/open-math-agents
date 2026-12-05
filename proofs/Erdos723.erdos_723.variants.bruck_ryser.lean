import FormalConjectures.ErdosProblems.«723»
import Mathlib.Algebra.Quaternion

/-!
# The Bruck–Ryser theorem (1949)

Quaternion multiplication scales each block of four squared coordinates.
Cancelling one square for each line leaves `1 + s² = n t²` over the
rationals. After clearing denominators, the two-square criterion applies.
-/

open Configuration
open scoped Classical

/-- Count the common lines of each ordered pair of points in the expanded square. -/
private theorem incidence {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (x : P → ℚ) :
    ∑ l : L, (∑ p : P, if p ∈ l then x p else 0) ^ 2 =
      (pp.order : ℚ) * (∑ p, x p ^ 2) + (∑ p, x p) ^ 2 := by
  have hcount (p q : P) :
      (∑ l : L, if p ∈ l ∧ q ∈ l then (1 : ℚ) else 0) =
        if p = q then (pp.order : ℚ) + 1 else 1 := by
    by_cases hpq : p = q
    · subst q
      simp only [and_self, ↓reduceIte, Finset.sum_boole]
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      change (lineCount L p : ℚ) = _
      rw [ProjectivePlane.lineCount_eq L p, Nat.cast_add, Nat.cast_one]
    · obtain ⟨l₀, hl₀, huniq⟩ := HasLines.existsUnique_line P L p q hpq
      have heq (l : L) : (p ∈ l ∧ q ∈ l) ↔ l = l₀ :=
        ⟨huniq l, fun h => h ▸ hl₀⟩
      simp [heq, hpq]
  have splitWeight (p q : P) :
      (if p = q then (pp.order : ℚ) + 1 else 1) * (x p * x q) =
        (if p = q then (pp.order : ℚ) * x p * x q else 0) + x p * x q := by
    split_ifs <;> ring
  calc
    _ = ∑ p : P, ∑ q : P,
        (∑ l : L, if p ∈ l ∧ q ∈ l then (1 : ℚ) else 0) * (x p * x q) := by
      simp_rw [pow_two, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
      simp [ite_mul, mul_ite, ← ite_and, and_comm]
    _ = _ := by
      rw [pow_two (∑ p, x p), Finset.sum_mul_sum]
      simp_rw [hcount, splitWeight]
      simp [Finset.sum_add_distrib, Finset.mul_sum, pow_two, mul_assoc]

open scoped Quaternion

/-- Four squares supply a quaternion whose norm square is `n`. -/
private theorem fourBlocks {ι : Type} [Fintype ι] (n : ℕ) (hn : 0 < n)
    (h : 4 ∣ Fintype.card ι) :
    ∃ B : (ι → ℚ) ≃ₗ[ℚ] (ι → ℚ), ∀ x,
      (∑ i, (B x i) ^ 2) = (n : ℚ) * ∑ i, (x i) ^ 2 := by
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares n
  let q : ℍ[ℚ] := ⟨a, b, c, d⟩
  have hq : Quaternion.normSq q = n := by
    rw [Quaternion.normSq_def']
    dsimp [q]
    exact_mod_cast habcd
  let u := Units.mk0 q (Quaternion.normSq_ne_zero.mp (hq ▸ by positivity))
  let T : ℍ[ℚ] ≃ₗ[ℚ] (Fin 4 → ℚ) := QuaternionAlgebra.linearEquivTuple (-1) 0 (-1)
  have norm (z : ℍ[ℚ]) : (∑ j, (T z j) ^ 2) = Quaternion.normSq z := by
    rw [Fin.sum_univ_four, Quaternion.normSq_def']
    rfl
  obtain ⟨k, hk⟩ := h
  let e : (Fin k × Fin 4) ≃ ι := Fintype.equivOfCardEq (by simpa [mul_comm] using hk.symm)
  let B := (LinearEquiv.funCongrLeft ℚ ℚ e).trans (LinearEquiv.curry ℚ ℚ (Fin k) (Fin 4))
  let P := LinearEquiv.piCongrRight (fun _ : Fin k =>
    T.symm.trans ((u.mulLeftLinearEquiv ℚ ℍ[ℚ]).trans T))
  have blocks (x : ι → ℚ) : (∑ i, ∑ j, (B x i j) ^ 2) = ∑ i, (x i) ^ 2 := by
    exact (Fintype.sum_prod_type' (fun i j => (B x i j) ^ 2)).symm.trans (e.sum_comp fun i => (x i) ^ 2)
  refine ⟨B.trans (P.trans B.symm), fun x => ?_⟩
  rw [← blocks, ← blocks x, Finset.mul_sum]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ j, (T (q * T.symm (B x i)) j) ^ 2) = _
  rw [norm, map_mul, hq, ← norm, T.apply_symm_apply]

/-- Choose a sign at each pivot, preserving the extra coordinate throughout. -/
private theorem eliminate {ι : Type} [Fintype ι]
    (f : (Option ι → ℚ) →ₗ[ℚ] (ι → ℚ)) :
    ∃ z : Option ι → ℚ, z none = 1 ∧ ∀ i, (f z i) ^ 2 = (z (some i)) ^ 2 := by
  suffices h : ∀ s : Finset ι, ∀ g : (Option ι → ℚ) →ₗ[ℚ] (ι → ℚ),
      ∃ z, z none = 1 ∧ ∀ i ∈ s, (g z i) ^ 2 = (z (some i)) ^ 2 by
    simpa using h Finset.univ f
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ ↦ ⟨fun _ ↦ 1, rfl, by simp⟩
  | @insert i s hi ih =>
    intro g
    let u : Option ι → ℚ := Pi.single (some i) 1
    let l : (Option ι → ℚ) →ₗ[ℚ] ℚ := (LinearMap.proj i).comp g
    obtain ⟨e, he, hd⟩ : ∃ e : ℚ, e ^ 2 = 1 ∧ e - l u ≠ 0 := by
      by_cases h : l u = 1
      · exact ⟨-1, by norm_num, by rw [h]; norm_num⟩
      · exact ⟨1, by norm_num, sub_ne_zero.mpr (Ne.symm h)⟩
    -- Correct only coordinate i so that the two linear forms agree up to sign.
    let k := (e - l u)⁻¹ • (l - e • LinearMap.proj (some i))
    let C := LinearMap.id (R := ℚ) (M := Option ι → ℚ) + k.smulRight u
    have hfix (x) (j) (hj : j ≠ some i) : C x j = x j := by
      simp [C, u, Pi.single_eq_of_ne hj]
    have hpivot (x) : l (C x) = e * C x (some i) := by
      change l (x + k x • u) = e * (x (some i) + k x * u (some i))
      rw [map_add, map_smul, show u (some i) = 1 from Pi.single_eq_same ..]
      simp only [smul_eq_mul, mul_one, k, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.proj_apply]
      field_simp
      ring
    obtain ⟨x, hx, hs⟩ := ih (g.comp C)
    refine ⟨C x, (hfix x none (by simp)).trans hx, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · change (l (C x)) ^ 2 = _
      rw [hpivot, mul_pow, he, one_mul]
    · rw [hfix x _ (by simpa using ne_of_mem_of_not_mem hj hi)]
      exact hs j hj

/-- Removing a nonzero square factor preserves parity at every prime congruent to 3 mod 4. -/
private theorem cancelSquare {n w d u : ℕ} (hn : n ≠ 0) (hw : w ≠ 0)
    (h : n * w ^ 2 = d ^ 2 + u ^ 2) : ∃ a b, n = a ^ 2 + b ^ 2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp h₄
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hm := Nat.primeFactors_mono (dvd_mul_right n (w ^ 2)) (mul_ne_zero hn (pow_ne_zero 2 hw)) hp
  have hv := Nat.eq_sq_add_sq_iff.mp ⟨d, u, h⟩ p hm h₄
  rw [padicValNat.mul hn (pow_ne_zero 2 hw), padicValNat.pow] at hv
  exact (Nat.even_add.mp hv).mpr (even_two_mul _)

private theorem descend {n : ℕ} (hn : 0 < n) (s t : ℚ) (h : 1 + s ^ 2 = n * t ^ 2) :
    ∃ a b, n = a ^ 2 + b ^ 2 := by
  have ht : t ≠ 0 := by rintro rfl; nlinarith [sq_nonneg s]
  apply cancelSquare hn.ne' (w := t.num.natAbs * s.den) (d := s.den * t.den)
    (u := s.num.natAbs * t.den)
  · exact mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr ht)) s.den_ne_zero
  · rw [← s.num_div_den, ← t.num_div_den] at h
    field_simp at h
    zify
    simp only [mul_pow, sq_abs]
    qify
    linear_combination -h

theorem OMA.solution :
    type_of% @Erdos723.erdos_723.variants.bruck_ryser := by
  intro P L _ _ _ n pp hpp h₄
  have hn : 0 < n := hpp ▸ (ProjectivePlane.one_lt_order P L).le
  have hd : 4 ∣ Fintype.card (Option P) := by
    rw [Fintype.card_option, ProjectivePlane.card_points P L, hpp]
    apply Nat.modEq_zero_iff_dvd.mp
    rcases h₄ with h | h <;>
      exact ((((h.pow 2).add h).add_right 1).add_right 1).trans (by decide)
  obtain ⟨B, hB⟩ := fourBlocks n hn hd
  -- The extra coordinate is none. Pair each remaining coordinate with one line.
  let e : P ≃ L := Fintype.equivOfCardEq (ProjectivePlane.card_points_eq_card_lines P L)
  let Y : (Option P → ℚ) →ₗ[ℚ] (P → ℚ) :=
    { toFun x p := ∑ q : P, if q ∈ e p then x (some q) else 0
      map_add' x y := by ext p; simp [ite_add_zero, Finset.sum_add_distrib]
      map_smul' c x := by ext p; simp [Finset.mul_sum, mul_ite] }
  obtain ⟨z, hz, he⟩ := eliminate (Y.comp B.symm.toLinearMap)
  let x := B.symm z
  have hnorm := hB x
  rw [show B x = z from B.apply_symm_apply z, Fintype.sum_option, Fintype.sum_option, hz] at hnorm
  have hinc := incidence pp (fun p ↦ x (some p))
  rw [hpp, ← e.sum_comp] at hinc
  change (∑ p, (Y x p) ^ 2) = _ at hinc
  simp only [show ∀ p, (Y x p) ^ 2 = (z (some p)) ^ 2 from he] at hinc
  exact descend hn (∑ p, x (some p)) (x none) (by linear_combination hnorm - hinc)
