import OMAReductions.R_Erdos723_erdos_723_R1
import Mathlib

/-!
Reduction R1 of Erdos723.erdos_723.R1.H1 (projective planes of order at most 11):
1. Eliminates orders 0 and 1 via ProjectivePlane.one_lt_order and proves IsPrimePow n
   for all n ∈ {2, 3, 4, 5, 7, 8, 9, 11}.
2. Closes order n = 6 completely by proving the Bruck-Ryser necessary condition
   (adapted from @schulzee's proof of Erdos723.erdos_723.R1.H2) and ruling out 6 = a^2 + b^2.
3. Extracts a finite Fin 111 → Fin 111 → Bool incidence matrix for any plane of order 10
   and proves via the 112-bit doubly-even self-dual binary code weight enumerator
   (adapted from @avivorly's analysis in Erdos723.variants.leq_11) that such a plane must
   produce a codeword of tail weight 12, 15, 16, or a primitive codeword of tail weight 19,
   isolating the four Lam-Thiel-Swiercz codeword exclusions as H1..H4.
-/


--
-- Claim: if a finite projective plane has order n with n = 1 or 2 mod 4, then n is a sum of
-- two squares.
-- Proof sketch (the classical argument, in a linear-algebra form):
-- 1. For x : P -> Q: sum over lines l of (sum of x_p for p on l)^2 = n * sum x_p^2 + (sum x_p)^2.
-- 2. The plane has N = n^2 + n + 1 points, and 4 divides N + 1. Add one variable t. With
--    n = a^2 + b^2 + c^2 + d^2 (Lagrange) and the Euler four-square matrix on blocks of four
--    variables, there are N + 1 linear forms y_i with sum y_i^2 = n * (sum x_p^2 + t^2).
-- 3. Sign matching (lemma elim): signs e_l can be chosen such that a vector with
--    L_l = e_l * y_(s l) for all lines l and y_(i0) = 0 is zero. The N equations
--    L_l = e_l * y_(s l) have a nonzero solution in dimension N + 1, so y_(i0) is not 0 there.
-- 4. For this solution n * t^2 = y_(i0)^2 + (sum x_p)^2 with t not 0, so n is a sum of two
--    rational squares, hence of two integer squares (Nat.eq_sq_add_sq_iff).

namespace E723BruckRyser

/-- Sign matching: the signs `ε` can be chosen so that a vector that satisfies
`Lf l v = ε l * y (σ l) v` for `l ∈ S` and has `y i v = 0` outside `σ '' S` is zero. -/
lemma elim {V κ ι : Type} [AddCommGroup V] [Module ℚ V] [DecidableEq κ] [DecidableEq ι]
    (y : ι → V →ₗ[ℚ] ℚ) (Lf : κ → V →ₗ[ℚ] ℚ) (σ : κ → ι)
    (hy : ∀ v : V, (∀ i, y i v = 0) → v = 0) (S : Finset κ) :
    ∃ ε : κ → ℚ, (∀ l, ε l * ε l = 1) ∧
      ∀ v : V, (∀ l ∈ S, Lf l v = ε l * y (σ l) v) →
        (∀ i, i ∉ S.image σ → y i v = 0) → v = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 1, fun _ => by norm_num, fun v _ h => hy v (fun i => h i (by simp))⟩
  | insert l S hl ih =>
    obtain ⟨ε, hε, hS⟩ := ih
    have key : ∀ v : V, (∀ l' ∈ S, Lf l' v = ε l' * y (σ l') v) →
        (∀ i, i ∉ (insert l S).image σ → y i v = 0) → y (σ l) v = 0 → v = 0 := by
      intro v h1 h2 h3
      apply hS v h1
      intro i hi
      by_cases hil : i = σ l
      · rw [hil]; exact h3
      · apply h2 i
        simp only [Finset.image_insert, Finset.mem_insert, not_or]
        exact ⟨hil, hi⟩
    have restr : ∀ (c : ℚ) (v : V),
        (∀ l' ∈ insert l S, Lf l' v = Function.update ε l c l' * y (σ l') v) →
        (∀ l' ∈ S, Lf l' v = ε l' * y (σ l') v) ∧ Lf l v = c * y (σ l) v := by
      intro c v h1
      refine ⟨fun l' hl' => ?_, ?_⟩
      · have hne : l' ≠ l := fun h => hl (h ▸ hl')
        have := h1 l' (Finset.mem_insert_of_mem hl')
        rwa [Function.update_of_ne hne] at this
      · have := h1 l (Finset.mem_insert_self l S)
        rwa [Function.update_self] at this
    have sq : ∀ c : ℚ, c * c = 1 → ∀ l', Function.update ε l c l' * Function.update ε l c l' = 1 := by
      intro c hc l'
      by_cases h : l' = l
      · subst h; simpa using hc
      · rw [Function.update_of_ne h]; exact hε l'
    by_cases hplus : ∀ v : V, (∀ l' ∈ S, Lf l' v = ε l' * y (σ l') v) →
        (∀ i, i ∉ (insert l S).image σ → y i v = 0) → Lf l v = y (σ l) v → v = 0
    · refine ⟨Function.update ε l 1, sq 1 (by norm_num), ?_⟩
      intro v h1 h2
      obtain ⟨h1', hl1⟩ := restr 1 v h1
      rw [one_mul] at hl1
      exact hplus v h1' h2 hl1
    · push Not at hplus
      obtain ⟨u, hu1, hu2, hu3, hu0⟩ := hplus
      refine ⟨Function.update ε l (-1), sq (-1) (by norm_num), ?_⟩
      intro v h1 h2
      obtain ⟨h1', hl1⟩ := restr (-1) v h1
      have ha : y (σ l) u ≠ 0 := fun h => hu0 (key u hu1 hu2 h)
      have hz : (y (σ l) v) • u - (y (σ l) u) • v = 0 := by
        apply key
        · intro l' hl'
          simp only [map_sub, map_smul, smul_eq_mul, hu1 l' hl', h1' l' hl']
          ring
        · intro i hi
          simp only [map_sub, map_smul, smul_eq_mul, hu2 i hi, h2 i hi]
          ring
        · simp only [map_sub, map_smul, smul_eq_mul]
          ring
      have hL : y (σ l) v * Lf l u - y (σ l) u * Lf l v = 0 := by
        have := congrArg (Lf l) hz
        simpa only [map_sub, map_smul, smul_eq_mul, map_zero] using this
      rw [hu3, hl1] at hL
      have h2' : 2 * (y (σ l) u * y (σ l) v) = 0 := by linarith
      have ha' : y (σ l) v = 0 := by
        rcases mul_eq_zero.mp h2' with h | h
        · norm_num at h
        · rcases mul_eq_zero.mp h with h | h
          · exact absurd h ha
          · exact h
      exact key v h1' h2 ha'

/-- A natural number that is a sum of two rational squares up to a nonzero square factor is a
sum of two integer squares. -/
lemma two_sq (n : ℕ) (t u w : ℚ) (ht : t ≠ 0) (h : (n : ℚ) * t ^ 2 = u ^ 2 + w ^ 2) :
    ∃ a b : ℕ, n = a ^ 2 + b ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, 0, by norm_num⟩
  -- clear denominators
  obtain ⟨T, U, W, hT, hI⟩ : ∃ T U W : ℤ, T ≠ 0 ∧ (n : ℤ) * T ^ 2 = U ^ 2 + W ^ 2 := by
    refine ⟨t.num * u.den * w.den, u.num * t.den * w.den, w.num * t.den * u.den, ?_, ?_⟩
    · have := Rat.num_ne_zero.mpr ht
      have h1 : (u.den : ℤ) ≠ 0 := by exact_mod_cast u.den_ne_zero
      have h2 : (w.den : ℤ) ≠ 0 := by exact_mod_cast w.den_ne_zero
      exact mul_ne_zero (mul_ne_zero this h1) h2
    · have e1 : t = t.num / t.den := (Rat.num_div_den t).symm
      have e2 : u = u.num / u.den := (Rat.num_div_den u).symm
      have e3 : w = w.num / w.den := (Rat.num_div_den w).symm
      have d1 : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_ne_zero
      have d2 : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_ne_zero
      have d3 : (w.den : ℚ) ≠ 0 := by exact_mod_cast w.den_ne_zero
      rw [e1, e2, e3] at h
      field_simp at h
      have : ((n : ℤ) * (t.num * u.den * w.den) ^ 2 : ℚ)
          = ((u.num * t.den * w.den) ^ 2 + (w.num * t.den * u.den) ^ 2 : ℚ) := by
        linear_combination h
      exact_mod_cast this
  have hN : n * T.natAbs ^ 2 = U.natAbs ^ 2 + W.natAbs ^ 2 := by
    zify
    simpa [sq_abs] using hI
  have hT' : T.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hT
  have hm := (Nat.eq_sq_add_sq_iff (n := n * T.natAbs ^ 2)).mp ⟨_, _, hN⟩
  apply Nat.eq_sq_add_sq_iff.mpr
  intro q hq hq3
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨hqp⟩
  have hmem : q ∈ (n * T.natAbs ^ 2).primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hqp, Dvd.dvd.mul_right (Nat.dvd_of_mem_primeFactors hq) _,
      mul_ne_zero hn.ne' (pow_ne_zero 2 hT')⟩
  have hev := hm q hmem hq3
  rw [padicValNat.mul hn.ne' (pow_ne_zero 2 hT'), pow_two, padicValNat.mul hT' hT'] at hev
  obtain ⟨k, hk⟩ := hev
  exact ⟨k - padicValNat q T.natAbs, by omega⟩

end E723BruckRyser

namespace E723BruckRyser

open Configuration

/-- Two distinct points lie on exactly one line; a point lies on `order + 1` lines. -/
lemma card_lines_through {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    [DecidableEq P] [DecidablePred fun pl : P × L => pl.1 ∈ pl.2]
    (pp : ProjectivePlane P L) (p q : P) [DecidablePred fun l : L => p ∈ l ∧ q ∈ l] :
    (Finset.univ.filter (fun l : L => p ∈ l ∧ q ∈ l)).card
      = if p = q then pp.order + 1 else 1 := by
  classical
  split_ifs with h
  · subst h
    have h1 := ProjectivePlane.lineCount_eq (P := P) (L := L) p
    unfold lineCount at h1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    rw [← h1]
    congr 1
    ext l
    simp
  · rw [Finset.card_eq_one]
    refine ⟨HasLines.mkLine h, ?_⟩
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hl
      rcases Nondegenerate.eq_or_eq hl.1 hl.2 (HasLines.mkLine_ax h).1 (HasLines.mkLine_ax h).2
        with h' | h'
      · exact absurd h' h
      · exact h'
    · intro hl
      rw [hl]
      exact HasLines.mkLine_ax h

/-- The basic quadratic identity of a projective plane of order `n`:
`∑_l (∑_{p ∈ l} x_p)² = n ∑_p x_p² + (∑_p x_p)²`. -/
lemma plane_identity {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (x : P → ℚ) [∀ (p : P) (l : L), Decidable (p ∈ l)] :
    ∑ l : L, (∑ p : P, if p ∈ l then x p else 0) ^ 2
      = (pp.order : ℚ) * ∑ p, x p ^ 2 + (∑ p, x p) ^ 2 := by
  classical
  have h1 : ∀ l : L, (∑ p : P, if p ∈ l then x p else 0) ^ 2
      = ∑ p : P, ∑ q : P, if p ∈ l ∧ q ∈ l then x p * x q else 0 := by
    intro l
    rw [pow_two, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
    by_cases hp : p ∈ l <;> by_cases hq : q ∈ l <;> simp [hp, hq]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ p : P, ∑ l : L, ∑ q : P, (if p ∈ l ∧ q ∈ l then x p * x q else 0)
      = ∑ q : P, x p * x q * (if p = q then (pp.order : ℚ) + 1 else 1) := by
    intro p
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_lines_through pp p q]
    split_ifs <;> push_cast <;> ring
  simp_rw [h2]
  have h3 : ∀ p : P, ∑ q : P, x p * x q * (if p = q then (pp.order : ℚ) + 1 else 1)
      = x p * ∑ q, x q + (pp.order : ℚ) * x p ^ 2 := by
    intro p
    have h4 : ∀ q : P, x p * x q * (if p = q then (pp.order : ℚ) + 1 else 1)
        = x p * x q + (if p = q then (pp.order : ℚ) * x p ^ 2 else 0) := by
      intro q
      split_ifs with h
      · subst h; ring
      · ring
    simp_rw [h4]
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_ite_eq]
    simp
  simp_rw [h3]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, pow_two]
  ring

end E723BruckRyser

namespace E723BruckRyser

open Configuration

/-- The Euler four-square matrix of `(a, b, c, d)`. -/
private def euler (a b c d : ℚ) : Fin 4 → Fin 4 → ℚ :=
  ![![a, b, c, d], ![-b, a, -d, c], ![-c, d, a, -b], ![-d, -c, b, a]]

lemma euler_norm (a b c d : ℚ) (u : Fin 4 → ℚ) :
    ∑ r : Fin 4, (∑ s : Fin 4, euler a b c d r s * u s) ^ 2
      = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * ∑ s : Fin 4, u s ^ 2 := by
  simp [Fin.sum_univ_four, euler]
  ring

/-- Bruck-Ryser: the order of a finite projective plane that is `1` or `2` mod `4` is a sum of
two squares. -/
theorem bruck_ryser {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (hmod : pp.order % 4 = 1 ∨ pp.order % 4 = 2) :
    ∃ a b : ℕ, pp.order = a ^ 2 + b ^ 2 := by
  classical
  let _ : ProjectivePlane P L := pp
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares pp.order
  have hn1 : 1 < pp.order := ProjectivePlane.one_lt_order P L
  have hcardP : Fintype.card P = pp.order ^ 2 + pp.order + 1 := ProjectivePlane.card_points P L
  have hcardL : Fintype.card P = Fintype.card L := ProjectivePlane.card_points_eq_card_lines P L
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Fintype.card (Option P) = k * 4 := by
    rw [Fintype.card_option, hcardP]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, pp.order = 4 * m + 1 ∨ pp.order = 4 * m + 2 :=
      ⟨pp.order / 4, by omega⟩
    rcases hm with hm | hm
    · exact ⟨4 * m ^ 2 + 3 * m + 1, by rw [hm]; ring⟩
    · exact ⟨4 * m ^ 2 + 5 * m + 2, by rw [hm]; ring⟩
  let e : Option P ≃ Fin k × Fin 4 := Fintype.equivOfCardEq (by simp [hk])
  let τ : L ≃ P := Fintype.equivOfCardEq hcardL.symm
  let M := euler a b c d
  let y : Fin k × Fin 4 → (Option P → ℚ) →ₗ[ℚ] ℚ :=
    fun i => ∑ s : Fin 4, M i.2 s • LinearMap.proj (e.symm (i.1, s))
  let Lf : L → (Option P → ℚ) →ₗ[ℚ] ℚ :=
    fun l => ∑ p : P, if p ∈ l then LinearMap.proj (some p) else 0
  have hyv : ∀ i v, y i v = ∑ s : Fin 4, M i.2 s * v (e.symm (i.1, s)) := by
    intro i v
    simp [y, LinearMap.sum_apply]
  have hLv : ∀ l v, Lf l v = ∑ p : P, if p ∈ l then v (some p) else 0 := by
    intro l v
    simp only [Lf, LinearMap.sum_apply]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    split_ifs <;> simp
  have hnq : ((pp.order : ℕ) : ℚ) = (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2 := by
    rw [← habcd]; push_cast; ring
  have hnorm : ∀ v : Option P → ℚ,
      ∑ i, (y i v) ^ 2 = (pp.order : ℚ) * ∑ o, v o ^ 2 := by
    intro v
    rw [Fintype.sum_prod_type]
    have h1 : ∀ j : Fin k, ∑ r : Fin 4, (y (j, r) v) ^ 2
        = (pp.order : ℚ) * ∑ s : Fin 4, v (e.symm (j, s)) ^ 2 := by
      intro j
      simp only [hyv]
      rw [hnq]
      exact euler_norm a b c d (fun s => v (e.symm (j, s)))
    simp_rw [h1]
    rw [← Finset.mul_sum, ← Fintype.sum_prod_type (f := fun i : Fin k × Fin 4 => v (e.symm i) ^ 2)]
    congr 1
    exact Equiv.sum_comp e.symm (fun o => v o ^ 2)
  have hn0 : (pp.order : ℚ) ≠ 0 := by
    have : pp.order ≠ 0 := by omega
    exact_mod_cast this
  have hy0 : ∀ v : Option P → ℚ, (∀ i, y i v = 0) → v = 0 := by
    intro v hv
    have h1 := hnorm v
    simp only [hv] at h1
    have h2 : ∑ o, v o ^ 2 = 0 := by
      have : (pp.order : ℚ) * ∑ o, v o ^ 2 = 0 := by rw [← h1]; simp
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hn0
      · exact h
    funext o
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun o _ => sq_nonneg (v o))).mp h2 o (Finset.mem_univ o)
    simpa using this
  let σ : L → Fin k × Fin 4 := fun l => e (some (τ l))
  obtain ⟨ε, hε, hε2⟩ := elim y Lf σ hy0 Finset.univ
  let f : (Option P → ℚ) →ₗ[ℚ] (L → ℚ) := LinearMap.pi (fun l => Lf l - ε l • y (σ l))
  have hfin : Module.finrank ℚ (L → ℚ) < Module.finrank ℚ (Option P → ℚ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_option]
    omega
  obtain ⟨v, hvker, hv0⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hfin)
  have hvl : ∀ l, Lf l v = ε l * y (σ l) v := by
    intro l
    have h1 : f v l = 0 := by rw [LinearMap.mem_ker.mp hvker]; rfl
    have h2 : f v l = Lf l v - ε l * y (σ l) v := by simp [f]
    linarith
  have hi0 : y (e none) v ≠ 0 := by
    intro h
    apply hv0
    apply hε2 v (fun l _ => hvl l)
    intro i hi
    have hi' : i = e none := by
      by_contra hne
      apply hi
      rw [Finset.mem_image]
      rcases ho : e.symm i with _ | p
      · exact absurd (by rw [← ho]; simp) hne
      · exact ⟨τ.symm p, Finset.mem_univ _, by simp [σ, ← ho]⟩
    rw [hi']; exact h
  -- the two evaluations of the sum over the lines
  have hA : ∑ l : L, (Lf l v) ^ 2
      = (pp.order : ℚ) * ∑ p : P, v (some p) ^ 2 + (∑ p : P, v (some p)) ^ 2 := by
    simp_rw [hLv]
    exact plane_identity pp (fun p => v (some p))
  have hB : ∑ l : L, (Lf l v) ^ 2 = ∑ l : L, (y (σ l) v) ^ 2 := by
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hvl l, mul_pow, pow_two (ε l), hε l, one_mul]
  have hC : ∑ i, (y i v) ^ 2 = (y (e none) v) ^ 2 + ∑ l : L, (y (σ l) v) ^ 2 := by
    rw [← Equiv.sum_comp e (fun i => (y i v) ^ 2), Fintype.sum_option]
    congr 1
    exact (Equiv.sum_comp τ (fun p => (y (e (some p)) v) ^ 2)).symm
  have hD := hnorm v
  rw [Fintype.sum_option] at hD
  have hfinal : (pp.order : ℚ) * (v none) ^ 2
      = (y (e none) v) ^ 2 + (∑ p : P, v (some p)) ^ 2 := by
    linarith
  have ht : v none ≠ 0 := by
    intro h
    rw [h] at hfinal
    have h1 : 0 < (y (e none) v) ^ 2 := by positivity
    have h2 : 0 ≤ (∑ p : P, v (some p)) ^ 2 := sq_nonneg _
    nlinarith
  exact two_sq pp.order (v none) (y (e none) v) (∑ p : P, v (some p)) ht hfinal

end E723BruckRyser



/-! A hypothetical plane of order ten forces a low-weight or primitive codeword. -/

open Matrix Finset

namespace OrderSix

variable {n : ℕ}

private def incidenceMatrix (incidence : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if incidence i j = true then 1 else 0

lemma incidence_gram (incidence : Fin n → Fin n → Bool) (size : ℕ)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = size)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true) :
    incidenceMatrix incidence * (incidenceMatrix incidence)ᵀ =
      Matrix.of (fun i j => if i = j then (size : ℤ) else 1) := by
  ext i j
  rw [Matrix.mul_apply]
  change ∑ k, (if incidence i k = true then (1 : ℤ) else 0) *
    (if incidence j k = true then 1 else 0) = (if i = j then (size : ℤ) else 1)
  calc
    _ = ∑ k, if incidence i k = true ∧ incidence j k = true then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hi : incidence i k = true <;> by_cases hj : incidence j k = true <;> simp [hi, hj]
    _ = ((Finset.univ.filter fun k => incidence i k = true ∧ incidence j k = true).card : ℤ) := by
      rw [← Finset.sum_filter]
      simp
    _ = _ := by
      by_cases hij : i = j
      · subst j
        simp [rowSize]
      · obtain ⟨point, onBoth, unique⟩ := rowPairs i j hij
        have filter_eq : (Finset.univ.filter fun k => incidence i k = true ∧ incidence j k = true) =
            {point} := by
          ext candidate
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨unique candidate, fun equal => equal ▸ onBoth⟩
        simp [filter_eq, hij]

lemma incidence_row_sum (incidence : Fin n → Fin n → Bool) (size : ℕ)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = size) (i : Fin n) :
    ∑ j, incidenceMatrix incidence i j = (size : ℤ) := by
  change ∑ j, (if incidence i j = true then (1 : ℤ) else 0) = _
  rw [← Finset.sum_filter]
  simp [rowSize]

private def onesMatrix {R : Type} [One R] : Matrix (Fin n) (Fin n) R := Matrix.of fun _ _ => 1

lemma onesMatrix_mulVec {R : Type} [CommRing R] (x : Fin n → R) :
    onesMatrix *ᵥ x = fun _ => ∑ j, x j := by
  ext i
  simp [onesMatrix, Matrix.mulVec, dotProduct]

end OrderSix

open Matrix Finset

namespace OrderTen

private def integerExtendedIncidence (incidence : Fin 111 → Fin 111 → Bool) :
    Matrix (Fin 111) (Fin 112) ℤ :=
  Matrix.of fun i => Fin.cons 1 (fun j => OrderSix.incidenceMatrix incidence i j)

private def extendedIncidence (incidence : Fin 111 → Fin 111 → Bool) :
    Matrix (Fin 111) (Fin 112) (ZMod 2) :=
  (integerExtendedIncidence incidence).map (Int.castRingHom (ZMod 2))

lemma extendedIncidence_gram_zero (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true) :
    extendedIncidence incidence * (extendedIncidence incidence)ᵀ = 0 := by
  let A := OrderSix.incidenceMatrix incidence
  have gram : A * Aᵀ = Matrix.of (fun i j => if i = j then (11 : ℤ) else 1) :=
    OrderSix.incidence_gram incidence 11 rowSize rowPairs
  ext i j
  have entry : ∑ k, A i k * A j k = (if i = j then (11 : ℤ) else 1) := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply] using
      congrFun (congrFun gram i) j
  have reduced := congrArg (Int.castRingHom (ZMod 2)) entry
  rw [map_sum] at reduced
  simp only [map_mul] at reduced
  change (∑ k, (A i k : ZMod 2) * (A j k : ZMod 2)) =
    ((if i = j then (11 : ℤ) else 1 : ℤ) : ZMod 2) at reduced
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [Matrix.transpose_apply, extendedIncidence, Matrix.map_apply, integerExtendedIncidence,
    Matrix.of_apply, Fin.cons_zero,
    Fin.cons_succ, Matrix.zero_apply]
  change ((1 : ℤ) : ZMod 2) * ((1 : ℤ) : ZMod 2) +
    (∑ k, (A i k : ZMod 2) * (A j k : ZMod 2)) = 0
  rw [reduced]
  by_cases eq : i = j
  · simp only [eq, if_true]
    decide
  · simp only [if_neg eq]
    decide

-- The columns of the transpose generate the binary code of the extended incidence matrix.
lemma extended_row_code_isotropic (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true)
    (x y : Fin 111 → ZMod 2) :
    ((extendedIncidence incidence)ᵀ *ᵥ x) ⬝ᵥ ((extendedIncidence incidence)ᵀ *ᵥ y) = 0 := by
  let B := extendedIncidence incidence
  have gram : B * Bᵀ = 0 := extendedIncidence_gram_zero incidence rowSize rowPairs
  change (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ y) = 0
  have pairing : (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ y) = x ⬝ᵥ ((B * Bᵀ) *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec x, mulVec_transpose]
  rw [pairing, gram, Matrix.zero_mulVec, dotProduct_zero]

lemma binary_values : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

lemma hammingNorm_sum_indicator {I : Type} [Fintype I] (u : I → ZMod 2) :
    hammingNorm u = ∑ i, if u i ≠ 0 then (1 : ℕ) else 0 := by
  rw [← Finset.sum_filter]
  simp [hammingNorm]

lemma extended_row_weight (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = 11) (i : Fin 111) :
    hammingNorm (extendedIncidence incidence i) = 12 := by
  rw [hammingNorm_sum_indicator, Fin.sum_univ_succ]
  simp only [extendedIncidence, Matrix.map_apply, integerExtendedIncidence, Matrix.of_apply,
    Fin.cons_zero, Fin.cons_succ]
  change (if ((1 : ℤ) : ZMod 2) ≠ 0 then (1 : ℕ) else 0) +
    (∑ j, if (OrderSix.incidenceMatrix incidence i j : ZMod 2) ≠ 0 then (1 : ℕ) else 0) = 12
  have tail : (∑ j, if (OrderSix.incidenceMatrix incidence i j : ZMod 2) ≠ 0 then (1 : ℕ) else 0) =
      (Finset.univ.filter fun j => incidence i j = true).card := by
    have indicator (j : Fin 111) :
        (if (OrderSix.incidenceMatrix incidence i j : ZMod 2) ≠ 0 then (1 : ℕ) else 0) =
          (if incidence i j = true then 1 else 0) := by
      by_cases bit : incidence i j = true <;> simp [OrderSix.incidenceMatrix, bit]
    simp_rw [indicator]
    rw [← Finset.sum_filter]
    simp
  rw [tail, rowSize]
  decide

lemma overlap_even {I : Type} [Fintype I] (x y : I → ZMod 2) (orthogonal : x ⬝ᵥ y = 0) :
    2 ∣ (Finset.univ.filter fun j => x j ≠ 0 ∧ y j ≠ 0).card := by
  have dot_eq : x ⬝ᵥ y = ((Finset.univ.filter fun j => x j ≠ 0 ∧ y j ≠ 0).card : ZMod 2) := by
    calc
      _ = ∑ i, if x i ≠ 0 ∧ y i ≠ 0 then (1 : ZMod 2) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rcases binary_values (x i) with hx | hx <;> rcases binary_values (y i) with hy | hy <;>
          simp [hx, hy]
      _ = _ := by rw [← Finset.sum_filter]; simp
  rw [dot_eq] at orthogonal
  exact (ZMod.natCast_eq_zero_iff _ 2).mp orthogonal

lemma weight_add_of_orthogonal {I : Type} [Fintype I] (x y : I → ZMod 2)
    (orthogonal : x ⬝ᵥ y = 0) (hx : 4 ∣ hammingNorm x) (hy : 4 ∣ hammingNorm y) :
    4 ∣ hammingNorm (x + y) := by
  have indicator (i : I) :
      (if (x + y) i ≠ 0 then (1 : ℕ) else 0) + 2 * (if x i ≠ 0 ∧ y i ≠ 0 then 1 else 0) =
        (if x i ≠ 0 then 1 else 0) + (if y i ≠ 0 then 1 else 0) := by
    rcases binary_values (x i) with h | h <;> rcases binary_values (y i) with k | k <;>
      simp [Pi.add_apply, h, k, show (1 : ZMod 2) + 1 = 0 by decide]
  have count := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => indicator i)
  have overlapSum : (∑ j, if x j ≠ 0 ∧ y j ≠ 0 then (1 : ℕ) else 0) =
      (Finset.univ.filter fun j => x j ≠ 0 ∧ y j ≠ 0).card := by
    rw [← Finset.sum_filter]
    simp
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at count
  rw [← hammingNorm_sum_indicator (x + y), ← hammingNorm_sum_indicator x,
    ← hammingNorm_sum_indicator y, overlapSum] at count
  have overlap := overlap_even x y orthogonal
  omega

-- Every word of the extended binary incidence code has weight divisible by four.
lemma extended_code_doubly_even (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true)
    (a : Fin 111 → ZMod 2) : 4 ∣ hammingNorm ((extendedIncidence incidence)ᵀ *ᵥ a) := by
  let B := extendedIncidence incidence
  have membership : Bᵀ *ᵥ a ∈ Submodule.span (ZMod 2) (Set.range Bᵀ.col) := by
    rw [← Matrix.range_mulVecLin]
    exact ⟨a, rfl⟩
  refine Submodule.span_induction (p := fun x _ => 4 ∣ hammingNorm x) ?_ ?_ ?_ ?_ membership
  · rintro _ ⟨i, rfl⟩
    change 4 ∣ hammingNorm (extendedIncidence incidence i)
    rw [extended_row_weight incidence rowSize]
    decide
  · simp
  · intro x y hx hy hweightX hweightY
    rw [← Matrix.range_mulVecLin] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact weight_add_of_orthogonal _ _
      (extended_row_code_isotropic incidence rowSize rowPairs a b) hweightX hweightY
  · intro c x _ h
    rcases binary_values c with rfl | rfl <;> simp [h]

lemma integerExtended_gram (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true) :
    integerExtendedIncidence incidence * (integerExtendedIncidence incidence)ᵀ =
      (10 : ℤ) • 1 + (2 : ℤ) • OrderSix.onesMatrix := by
  let A := OrderSix.incidenceMatrix incidence
  have gram : A * Aᵀ = Matrix.of (fun i j => if i = j then (11 : ℤ) else 1) :=
    OrderSix.incidence_gram incidence 11 rowSize rowPairs
  ext i j
  have entry : ∑ k, A i k * A j k = (if i = j then (11 : ℤ) else 1) := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply] using
      congrFun (congrFun gram i) j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  change 1 * 1 + (∑ k, A i k * A j k) = 10 * (1 : Matrix (Fin 111) (Fin 111) ℤ) i j + 2 * 1
  rw [entry]
  by_cases eq : i = j <;> simp [Matrix.one_apply, eq]

lemma integerExtended_pairing (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true)
    (x y : Fin 111 → ℤ) :
    ((integerExtendedIncidence incidence)ᵀ *ᵥ x) ⬝ᵥ ((integerExtendedIncidence incidence)ᵀ *ᵥ y) =
      10 * (x ⬝ᵥ y) + 2 * ((∑ j, x j) * ∑ j, y j) := by
  let B := integerExtendedIncidence incidence
  change _ = _
  have pairing : (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ y) = x ⬝ᵥ ((B * Bᵀ) *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec x, mulVec_transpose]
  rw [pairing, integerExtended_gram incidence rowSize rowPairs, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, OrderSix.onesMatrix_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul, dotProduct, ← Finset.sum_mul]

lemma integerExtended_head (incidence : Fin 111 → Fin 111 → Bool) (x : Fin 111 → ℤ) :
    ((integerExtendedIncidence incidence)ᵀ *ᵥ x) 0 = ∑ i, x i := by
  simp [Matrix.mulVec, integerExtendedIncidence, dotProduct]

-- A lifted kernel vector has even image coordinates, including its coordinate sum.
lemma extended_kernel_lift (incidence : Fin 111 → Fin 111 → Bool)
    (x : Fin 111 → ZMod 2) (hx : (extendedIncidence incidence)ᵀ *ᵥ x = 0) :
    ∃ u : Fin 112 → ℤ,
      (integerExtendedIncidence incidence)ᵀ *ᵥ (fun i => (x i).val) = (2 : ℤ) • u := by
  let X : Fin 111 → ℤ := fun i => (x i).val
  let B := integerExtendedIncidence incidence
  have reduce_X : (fun i => (X i : ZMod 2)) = x := by
    funext i
    simp [X]
  have each (j : Fin 112) : (2 : ℤ) ∣ (Bᵀ *ᵥ X) j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    have cast := RingHom.map_mulVec (Int.castRingHom (ZMod 2)) Bᵀ X j
    change ((Bᵀ *ᵥ X) j : ZMod 2) =
      (((extendedIncidence incidence)ᵀ) *ᵥ (fun i => (X i : ZMod 2))) j at cast
    rw [reduce_X, hx] at cast
    exact cast
  choose u hu using each
  exact ⟨u, funext hu⟩

-- The two lifted images have pairing divisible by four. The Gram identity then
-- forces the original pairing of the kernel vectors to vanish modulo two.
lemma extended_kernel_isotropic (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true)
    (x y : Fin 111 → ZMod 2)
    (hx : (extendedIncidence incidence)ᵀ *ᵥ x = 0)
    (hy : (extendedIncidence incidence)ᵀ *ᵥ y = 0) : x ⬝ᵥ y = 0 := by
  let X : Fin 111 → ℤ := fun i => (x i).val
  let Y : Fin 111 → ℤ := fun i => (y i).val
  obtain ⟨u, hu⟩ := extended_kernel_lift incidence x hx
  obtain ⟨v, hv⟩ := extended_kernel_lift incidence y hy
  have headX : (∑ i, X i) = 2 * u 0 :=
    (integerExtended_head incidence X).symm.trans (congrFun hu 0)
  have headY : (∑ i, Y i) = 2 * v 0 :=
    (integerExtended_head incidence Y).symm.trans (congrFun hv 0)
  have pairing := integerExtended_pairing incidence rowSize rowPairs X Y
  change (integerExtendedIncidence incidence)ᵀ *ᵥ X = (2 : ℤ) • u at hu
  change (integerExtendedIncidence incidence)ᵀ *ᵥ Y = (2 : ℤ) • v at hv
  rw [hu, hv, smul_dotProduct, dotProduct_smul, headX, headY] at pairing
  change 2 * (2 * (u ⬝ᵥ v)) = 10 * (X ⬝ᵥ Y) + 2 * ((2 * u 0) * (2 * v 0)) at pairing
  have simplified : 4 * (u ⬝ᵥ v) = 10 * (X ⬝ᵥ Y) + 8 * (u 0 * v 0) := by
    calc
      4 * (u ⬝ᵥ v) = 2 * (2 * (u ⬝ᵥ v)) := by ring
      _ = 10 * (X ⬝ᵥ Y) + 2 * ((2 * u 0) * (2 * v 0)) := pairing
      _ = _ := by ring
  have even_pairing : (2 : ℤ) ∣ X ⬝ᵥ Y := by omega
  have reduced := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr even_pairing
  change (Int.castRingHom (ZMod 2)) (X ⬝ᵥ Y) = 0 at reduced
  rw [RingHom.map_dotProduct] at reduced
  simpa [X, Y, Function.comp_def] using reduced

private def dotForm (n : ℕ) : LinearMap.BilinForm (ZMod 2) (Fin n → ZMod 2) :=
  (1 : Matrix (Fin n) (Fin n) (ZMod 2)).toBilin'

lemma dotForm_nondegenerate (n : ℕ) : (dotForm n).Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (by simp)

lemma le_dotComplement {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2))
    (isotropic : ∀ x ∈ U, ∀ y ∈ U, x ⬝ᵥ y = 0) : U ≤ (dotForm n).orthogonal U := by
  intro y hy
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  intro x hx
  simpa [dotForm, Matrix.toBilin'_apply', Matrix.one_mulVec] using isotropic x hx y hy

lemma isotropic_finrank_bound {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2))
    (isotropic : ∀ x ∈ U, ∀ y ∈ U, x ⬝ᵥ y = 0) :
    Module.finrank (ZMod 2) U ≤ n / 2 := by
  have le_rank := Submodule.finrank_mono (le_dotComplement U isotropic)
  rw [LinearMap.BilinForm.finrank_orthogonal (dotForm_nondegenerate n)] at le_rank
  have ambient : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
  rw [ambient] at le_rank
  omega

lemma extended_code_self_dual (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true) :
    let C := LinearMap.range ((extendedIncidence incidence)ᵀ).mulVecLin
    Module.finrank (ZMod 2) C = 56 ∧ C = (dotForm 112).orthogonal C := by
  let T := ((extendedIncidence incidence)ᵀ).mulVecLin
  let C := LinearMap.range T
  have apply_T (x : Fin 111 → ZMod 2) : T x = (extendedIncidence incidence)ᵀ *ᵥ x := rfl
  have kernelBound : Module.finrank (ZMod 2) (LinearMap.ker T) ≤ 111 / 2 := by
    apply isotropic_finrank_bound
    intro x hx y hy
    rw [LinearMap.mem_ker, apply_T] at hx hy
    exact extended_kernel_isotropic incidence rowSize rowPairs x y hx hy
  have imageIsotropic : ∀ x ∈ C, ∀ y ∈ C, x ⬝ᵥ y = 0 := by
    intro x hx y hy
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hx
    obtain ⟨b, hb⟩ := LinearMap.mem_range.mp hy
    rw [apply_T] at ha hb
    rw [← ha, ← hb]
    exact extended_row_code_isotropic incidence rowSize rowPairs a b
  have imageBound := isotropic_finrank_bound C imageIsotropic
  have dimensions := LinearMap.finrank_range_add_finrank_ker T
  change Module.finrank (ZMod 2) C + Module.finrank (ZMod 2) (LinearMap.ker T) = _ at dimensions
  have dimDomain : Module.finrank (ZMod 2) (Fin 111 → ZMod 2) = 111 := by simp
  rw [dimDomain] at dimensions
  have dimC : Module.finrank (ZMod 2) C = 56 := by omega
  refine ⟨dimC, Submodule.eq_of_le_of_finrank_le (le_dotComplement C imageIsotropic) ?_⟩
  rw [LinearMap.BilinForm.finrank_orthogonal (dotForm_nondegenerate 112), dimC]
  simp

private def pointSupport (w : Fin 112 → ZMod 2) : Finset (Fin 111) :=
  Finset.univ.filter fun p => w p.succ ≠ 0

private def pointsOnLine (incidence : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111)) (l : Fin 111) :
    Finset (Fin 111) :=
  S.filter fun p => incidence l p = true

lemma extended_weight_eq (w : Fin 112 → ZMod 2) :
    hammingNorm w = (if w 0 ≠ 0 then 1 else 0) + (pointSupport w).card := by
  rw [hammingNorm_sum_indicator, Fin.sum_univ_succ]
  exact congrArg (fun n : ℕ => (if w 0 ≠ 0 then 1 else 0) + n)
    (hammingNorm_sum_indicator (fun p : Fin 111 => w p.succ)).symm

lemma row_dot_word (incidence : Fin 111 → Fin 111 → Bool) (l : Fin 111) (w : Fin 112 → ZMod 2) :
    extendedIncidence incidence l ⬝ᵥ w = w 0 + ((pointsOnLine incidence (pointSupport w) l).card : ZMod 2) := by
  rw [dotProduct, Fin.sum_univ_succ]
  have head : extendedIncidence incidence l 0 = 1 := by
    simp [extendedIncidence, integerExtendedIncidence]
  rw [head, one_mul]
  have sum_eq : (∑ j : Fin 111, extendedIncidence incidence l j.succ * w j.succ) =
      ((pointsOnLine incidence (pointSupport w) l).card : ZMod 2) := by
    calc
      _ = ∑ j : Fin 111, if w j.succ ≠ 0 ∧ incidence l j = true then (1 : ZMod 2) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        change (OrderSix.incidenceMatrix incidence l j : ZMod 2) * w j.succ = _
        by_cases bit : incidence l j = true <;>
          rcases binary_values (w j.succ) with hz | hz <;>
          simp [OrderSix.incidenceMatrix, bit, hz]
      _ = _ := by
        rw [← Finset.sum_filter]
        simp [pointsOnLine, pointSupport, Finset.filter_filter, and_comm]
  exact congrArg (w 0 + ·) sum_eq

lemma sum_pointsOnLine (incidence : Fin 111 → Fin 111 → Bool)
    (columnSize : ∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11)
    (S : Finset (Fin 111)) :
    (∑ l, (pointsOnLine incidence S l).card) = S.card * 11 := by
  calc
    _ = ∑ l : Fin 111, ∑ p ∈ S, if incidence l p = true then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      rw [← Finset.sum_filter]
      simp [pointsOnLine]
    _ = ∑ p ∈ S, (Finset.univ.filter fun l => incidence l p = true).card := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter]
      simp
    _ = _ := by simp [columnSize]

-- Distinct lines through a point must meet a set that avoids that point in distinct points.
lemma pencil_bound (incidence : Fin 111 → Fin 111 → Bool)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
    (p : Fin 111) (L S : Finset (Fin 111)) (outside : p ∉ S)
    (through : ∀ l ∈ L, incidence l p = true)
    (meets : ∀ l ∈ L, ∃ q ∈ S, incidence l q = true) : L.card ≤ S.card := by
  classical
  have choiceSet (l : ↥L) := meets l l.property
  choose q in_S on_l using choiceSet
  let f : ↥L → ↥S := fun l => ⟨q l, in_S l⟩
  have injective : Function.Injective f := by
    intro l m same
    have same_point : q l = q m := congrArg Subtype.val same
    have distinct : p ≠ q l := fun h => outside (h.symm ▸ in_S l)
    obtain ⟨line, _, unique⟩ := columnPairs p (q l) distinct
    apply Subtype.ext
    exact (unique l ⟨through l l.property, on_l l⟩).trans
      (unique m ⟨through m m.property, by rw [same_point]; exact on_l m⟩).symm
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f injective

lemma even_intersections_large_support (incidence : Fin 111 → Fin 111 → Bool)
    (columnSize : ∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
    (S : Finset (Fin 111)) (hS : S.Nonempty)
    (evenLines : ∀ l, 2 ∣ (pointsOnLine incidence S l).card) : 12 ≤ S.card := by
  classical
  obtain ⟨p, hp⟩ := hS
  let L := Finset.univ.filter fun l => incidence l p = true
  have contains_p (l : Fin 111) (hl : l ∈ L) : incidence l p = true := (Finset.mem_filter.mp hl).2
  have second_point (l : Fin 111) (hl : l ∈ L) : ∃ q ∈ S.erase p, incidence l q = true := by
    let T := pointsOnLine incidence S l
    have p_mem : p ∈ T := Finset.mem_filter.mpr ⟨hp, contains_p l hl⟩
    have positive : 0 < T.card := Finset.card_pos.mpr ⟨p, p_mem⟩
    have even_card : 2 ∣ T.card := evenLines l
    have another : 0 < (T.erase p).card := by
      rw [Finset.card_erase_of_mem p_mem]
      omega
    obtain ⟨q, hq⟩ := Finset.card_pos.mp another
    obtain ⟨ne, in_T⟩ := Finset.mem_erase.mp hq
    obtain ⟨in_S, on_l⟩ := Finset.mem_filter.mp in_T
    exact ⟨q, Finset.mem_erase.mpr ⟨ne, in_S⟩, on_l⟩
  have bound := pencil_bound incidence columnPairs p L (S.erase p) (by simp) contains_p second_point
  rw [Finset.card_erase_of_mem hp] at bound
  change (Finset.univ.filter fun l => incidence l p = true).card ≤ S.card - 1 at bound
  rw [columnSize] at bound
  omega

lemma odd_intersections_eleven_is_line (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11)
    (columnSize : ∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
    (S : Finset (Fin 111)) (size : S.card = 11)
    (oddLines : ∀ l, (pointsOnLine incidence S l).card % 2 = 1) :
    ∃ l, S = Finset.univ.filter fun p => incidence l p = true := by
  classical
  have two_points : 1 < S.card := by rw [size]; decide
  obtain ⟨p, hp, q, hq, distinct⟩ := Finset.one_lt_card.mp two_points
  obtain ⟨l, ⟨on_p, on_q⟩, _⟩ := columnPairs p q distinct
  let L := Finset.univ.filter fun p => incidence l p = true
  let T := pointsOnLine incidence S l
  have at_least_two : 2 ≤ T.card := by
    have subset : ({p, q} : Finset (Fin 111)) ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_filter.mpr ⟨hp, on_p⟩
      · have same := Finset.mem_singleton.mp hx
        subst x
        exact Finset.mem_filter.mpr ⟨hq, on_q⟩
    simpa [distinct] using Finset.card_le_card subset
  have odd_T : T.card % 2 = 1 := oddLines l
  have at_least_three : 3 ≤ T.card := by omega
  by_cases sameLine : S = L
  · exact ⟨l, sameLine⟩
  have not_subset : ¬ L ⊆ S := by
    intro sub
    have cardL : L.card = 11 := rowSize l
    exact sameLine (Finset.eq_of_subset_of_card_le sub (by rw [size, cardL])).symm
  obtain ⟨x, in_L, not_in_S⟩ := Finset.not_subset.mp not_subset
  have l_through : incidence l x = true := (Finset.mem_filter.mp in_L).2
  let K := (Finset.univ.filter fun k => incidence k x = true).erase l
  have contains_x (k : Fin 111) (hk : k ∈ K) : incidence k x = true :=
    (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
  have meets (k : Fin 111) (hk : k ∈ K) : ∃ p ∈ S \ L, incidence k p = true := by
    have positive : 0 < (pointsOnLine incidence S k).card := by
      have := oddLines k
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp positive
    obtain ⟨in_S, on_k⟩ := Finset.mem_filter.mp hy
    have not_on_l : y ∉ L := by
      intro in_L_y
      have ne : x ≠ y := fun eq => not_in_S (eq.symm ▸ in_S)
      have on_l_y : incidence l y = true := (Finset.mem_filter.mp in_L_y).2
      obtain ⟨line, _, unique⟩ := columnPairs x y ne
      exact (Finset.mem_erase.mp hk).1 ((unique k ⟨contains_x k hk, on_k⟩).trans
        (unique l ⟨l_through, on_l_y⟩).symm)
    exact ⟨y, Finset.mem_sdiff.mpr ⟨in_S, not_on_l⟩, on_k⟩
  have outside_ten := pencil_bound incidence columnPairs x K (S \ L)
    (fun mem => not_in_S (Finset.mem_sdiff.mp mem).1) contains_x meets
  have card_K : K.card = 10 := by
    change ((Finset.univ.filter fun k => incidence k x = true).erase l).card = _
    have member : l ∈ (Finset.univ.filter fun k => incidence k x = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, l_through⟩
    rw [Finset.card_erase_of_mem member, columnSize]
  have inter : S ∩ L = T := by
    ext y
    simp [L, T, pointsOnLine]
  have partition := Finset.card_sdiff_add_card_inter S L
  rw [inter, size] at partition
  rw [card_K] at outside_ten
  omega

-- A nonzero word in the extended incidence code has weight at least twelve.
lemma extended_code_minimum_weight (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true)
    (columnSize : ∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
    (a : Fin 111 → ZMod 2) (nonzero : (extendedIncidence incidence)ᵀ *ᵥ a ≠ 0) :
    12 ≤ hammingNorm ((extendedIncidence incidence)ᵀ *ᵥ a) := by
  let w := (extendedIncidence incidence)ᵀ *ᵥ a
  let S := pointSupport w
  have lineParity (l : Fin 111) : w 0 + ((pointsOnLine incidence S l).card : ZMod 2) = 0 := by
    have ortho := extended_row_code_isotropic incidence rowSize rowPairs (Pi.single l 1) a
    rw [Matrix.mulVec_single_one] at ortho
    change extendedIncidence incidence l ⬝ᵥ w = 0 at ortho
    rwa [row_dot_word] at ortho
  change 12 ≤ hammingNorm w
  have weight : hammingNorm w = (if w 0 ≠ 0 then 1 else 0) + S.card := extended_weight_eq w
  rcases binary_values (w 0) with hzero | hone
  · have supportNonempty : S.Nonempty := by
      by_contra empty
      have emptyS := Finset.not_nonempty_iff_eq_empty.mp empty
      simp [hzero, emptyS] at weight
      exact nonzero weight
    have evenLines (l : Fin 111) : 2 ∣ (pointsOnLine incidence S l).card := by
      apply (ZMod.natCast_eq_zero_iff _ 2).mp
      simpa only [hzero, zero_add] using lineParity l
    have large := even_intersections_large_support incidence columnSize columnPairs S supportNonempty evenLines
    simpa [weight, hzero] using large
  · have each (l : Fin 111) : 1 ≤ (pointsOnLine incidence S l).card := by
      by_contra small
      have emptyCount : (pointsOnLine incidence S l).card = 0 := by omega
      have parity := lineParity l
      simp [hone, emptyCount] at parity
    have bound : (∑ _l : Fin 111, (1 : ℕ)) ≤ ∑ l, (pointsOnLine incidence S l).card :=
      Finset.sum_le_sum fun l _ => each l
    rw [sum_pointsOnLine incidence columnSize] at bound
    simp at bound
    rw [weight, hone, if_pos one_ne_zero]
    omega

end OrderTen
open Matrix Finset

namespace OrderTenWeights

-- A single prime modulus is enough to certify that a weight count is nonzero.
private abbrev Count := ZMod 113

private def binaryCharacter (x : ZMod 2) : Count := if x = 0 then 1 else -1

lemma binaryCharacter_add : ∀ x y : ZMod 2,
    binaryCharacter (x + y) = binaryCharacter x * binaryCharacter y := by decide

lemma binaryCharacter_zero : binaryCharacter 0 = 1 := rfl

lemma binaryCharacter_dot {n : ℕ} (x y : Fin n → ZMod 2) :
    binaryCharacter (x ⬝ᵥ y) = ∏ i, binaryCharacter (x i * y i) := by
  classical
  have transform (S : Finset (Fin n)) :
      binaryCharacter (∑ i ∈ S, x i * y i) = ∏ i ∈ S, binaryCharacter (x i * y i) := by
    induction S using Finset.induction_on with
    | empty => simp [binaryCharacter_zero]
    | insert i S hi ih => simp [hi, binaryCharacter_add, ih]
  exact transform Finset.univ

private def coordinateMonomial {n : ℕ} (t : Fin n → Count) (word : Fin n → ZMod 2) : Count :=
  ∏ i, if word i = 0 then 1 else t i

lemma binaryCoordinateSum (x : ZMod 2) (t : Count) :
    (∑ b : ZMod 2, binaryCharacter (x * b) * (if b = 0 then 1 else t)) =
      1 + binaryCharacter x * t := by
  let f : ZMod 2 → Count := fun b => binaryCharacter (x * b) * (if b = 0 then 1 else t)
  have sum_eq := Fin.sum_univ_two (fun b : Fin 2 => f (show ZMod 2 from b))
  change (∑ b : ZMod 2, f b) = f 0 + f 1 at sum_eq
  change (∑ b : ZMod 2, f b) = _
  rw [sum_eq]
  simp [f, binaryCharacter_zero, show (1 : ZMod 2) ≠ 0 by decide]

lemma coordinate_character_transform {n : ℕ} (x : Fin n → ZMod 2) (t : Fin n → Count) :
    (∑ y : Fin n → ZMod 2, binaryCharacter (x ⬝ᵥ y) * coordinateMonomial t y) =
      ∏ i, (1 + binaryCharacter (x i) * t i) := by
  simp only [binaryCharacter_dot, coordinateMonomial, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (y : ZMod 2) => binaryCharacter (x i * y) * (if y = 0 then 1 else t i))]
  exact Finset.prod_congr rfl fun i _ => binaryCoordinateSum (x i) (t i)

-- Addition of any codeword with nontrivial character pairs off the two signs.
lemma character_sum_of_self_dual {n : ℕ}
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype C]
    [DecidablePred (· ∈ C)]
    (selfDual : C = (OrderTen.dotForm n).orthogonal C) (y : Fin n → ZMod 2) :
    (∑ c : C, binaryCharacter (c.val ⬝ᵥ y)) =
      if y ∈ C then (Fintype.card C : Count) else 0 := by
  classical
  have pairing (x : Fin n → ZMod 2) : OrderTen.dotForm n x y = x ⬝ᵥ y := by
    simp only [OrderTen.dotForm, Matrix.toBilin'_apply', Matrix.one_mulVec]
  have mem_iff : y ∈ C ↔ ∀ c : C, c.val ⬝ᵥ y = 0 := by
    conv_lhs => rw [selfDual]
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro h c
      rw [← pairing]
      exact h c.val c.property
    · intro h x hx
      rw [pairing]
      exact h ⟨x, hx⟩
  by_cases mem : y ∈ C
  · simp [mem, mem_iff.mp mem, binaryCharacter_zero]
  · rw [if_neg mem]
    have nontrivial := mt mem_iff.mpr mem
    obtain ⟨a, ha⟩ := not_forall.mp nontrivial
    have aSign : binaryCharacter (a.val ⬝ᵥ y) = -1 := if_neg ha
    have negate_sum : -(∑ c : C, binaryCharacter (c.val ⬝ᵥ y)) =
        ∑ c : C, binaryCharacter (c.val ⬝ᵥ y) := by
      have translated := Equiv.sum_comp (Equiv.addRight a) (fun c : C => binaryCharacter (c.val ⬝ᵥ y))
      change (∑ c : C, binaryCharacter (((c + a : C) : Fin n → ZMod 2) ⬝ᵥ y)) = _ at translated
      simpa only [Submodule.coe_add, add_dotProduct, binaryCharacter_add,
        aSign, mul_neg_one, Finset.sum_neg_distrib] using translated
    let s := ∑ c : C, binaryCharacter (c.val ⬝ᵥ y)
    change -s = s at negate_sum
    have twice : (2 : Count) * s = 0 := by
      rw [two_mul]
      calc
        s + s = -s + s := congrArg (· + s) negate_sum.symm
        _ = 0 := neg_add_cancel s
    calc
      s = 57 * (2 * s) := by
        rw [← mul_assoc, show (57 : Count) * 2 = 1 by decide, one_mul]
      _ = 0 := by rw [twice, mul_zero]

-- MacWilliams transformation with a separate weight parameter for each coordinate.
lemma macWilliams_self_dual {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype C]
    (selfDual : C = (OrderTen.dotForm n).orthogonal C) (t : Fin n → Count) :
    (∑ c : C, ∏ i, (1 + binaryCharacter (c.val i) * t i)) =
      (Fintype.card C : Count) * ∑ c : C, coordinateMonomial t c.val := by
  classical
  calc
    _ = ∑ c : C, ∑ y : Fin n → ZMod 2, binaryCharacter (c.val ⬝ᵥ y) * coordinateMonomial t y := by
      apply Finset.sum_congr rfl
      intro c _
      exact (coordinate_character_transform c.val t).symm
    _ = ∑ y : Fin n → ZMod 2, (∑ c : C, binaryCharacter (c.val ⬝ᵥ y)) * coordinateMonomial t y := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = (Fintype.card C : Count) * ∑ c : C, coordinateMonomial t c.val := by
      simp_rw [character_sum_of_self_dual C selfDual, ite_mul, zero_mul]
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      exact congrArg ((Fintype.card C : Count) * ·)
        (Finset.sum_subtype _ (fun y => by simp) (coordinateMonomial t))

private def tailWeight (w : Fin 112 → ZMod 2) : ℕ := (OrderTen.pointSupport w).card

private def tailParameters (x : Count) : Fin 112 → Count := Fin.cons 0 (fun _ : Fin 111 => x)

lemma tail_monomial (x : Count) (w : Fin 112 → ZMod 2) :
    coordinateMonomial (tailParameters x) w = if w 0 = 0 then x ^ tailWeight w else 0 := by
  rw [coordinateMonomial, Fin.prod_univ_succ]
  simp only [tailParameters, Fin.cons_zero, Fin.cons_succ]
  have tail : (∏ i : Fin 111, if w i.succ = 0 then (1 : Count) else x) = x ^ tailWeight w := by
    rw [Finset.prod_ite]
    simp [tailWeight, OrderTen.pointSupport]
  rw [tail]
  split_ifs <;> simp

lemma tail_transform (x : Count) (w : Fin 112 → ZMod 2) :
    (∏ i, (1 + binaryCharacter (w i) * tailParameters x i)) =
      (1+x)^(111 - tailWeight w) * (1-x)^tailWeight w := by
  rw [Fin.prod_univ_succ]
  simp only [tailParameters, Fin.cons_zero, Fin.cons_succ, mul_zero, add_zero, one_mul]
  have factor (i : Fin 111) : 1 + binaryCharacter (w i.succ) * x =
      if w i.succ = 0 then 1 + x else 1 - x := by
    by_cases bit : w i.succ = 0 <;> simp [binaryCharacter, bit, sub_eq_add_neg]
  simp_rw [factor]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  change (1+x)^(Finset.univ.filter fun i : Fin 111 => w i.succ = 0).card * (1-x)^tailWeight w = _
  have counts := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 111)))
    (fun i => w i.succ = 0)
  rw [Finset.card_univ, Fintype.card_fin] at counts
  have countZeros : (Finset.univ.filter fun i : Fin 111 => w i.succ = 0).card = 111 - tailWeight w := by
    change _ + tailWeight w = _ at counts
    omega
  rw [countZeros]

private def singleWeightRow (x : Count) (w : ℕ) : Count :=
  (1 + x)^(111-w) * (1-x)^w - 2^56 * (if w % 2 = 0 then x^w else 0)

lemma tail_parity_of_doublyEven (w : Fin 112 → ZMod 2) (even : 4 ∣ hammingNorm w) :
    (w 0 = 0 ↔ tailWeight w % 2 = 0) ∧ (tailWeight w % 4 = 0 ∨ tailWeight w % 4 = 3) := by
  have weight := OrderTen.extended_weight_eq w
  change _ = _ + tailWeight w at weight
  rcases OrderTen.binary_values (w 0) with h | h
  · simp only [h, ne_eq, not_true_eq_false, if_false, zero_add] at weight
    rw [weight] at even
    simp only [h, true_iff]
    omega
  · have oneNeZero : (1 : ZMod 2) ≠ 0 := by decide
    rw [h, if_pos oneNeZero] at weight
    rw [weight] at even
    simp only [h, oneNeZero, false_iff]
    omega

lemma tail_weight_identity (C : Submodule (ZMod 2) (Fin 112 → ZMod 2)) [Fintype C]
    (selfDual : C = (OrderTen.dotForm 112).orthogonal C)
    (size : Fintype.card C = 2^56)
    (doublyEven : ∀ c : C, 4 ∣ hammingNorm c.val) (x : Count) :
    (∑ c : C, singleWeightRow x (tailWeight c.val)) = 0 := by
  have transformed := macWilliams_self_dual C selfDual (tailParameters x)
  simp_rw [tail_monomial, tail_transform, size, Nat.cast_pow, Nat.cast_ofNat] at transformed
  have headEven (c : C) := (tail_parity_of_doublyEven c.val (doublyEven c)).1
  simp_rw [headEven] at transformed
  simp only [singleWeightRow, Finset.sum_sub_distrib, ← Finset.mul_sum]
  exact sub_eq_zero.mpr transformed

private def admissibleWeight (i : Fin 56) : Prop :=
  (i.val = 0 ∨ 11 ≤ i.val) ∧ (i.val % 4 = 0 ∨ i.val % 4 = 3)

private instance (i : Fin 56) : Decidable (admissibleWeight i) := by
  unfold admissibleWeight
  infer_instance

-- The two complementary weights add to 111. Only their even member survives
-- on the right of MacWilliams when the extra coordinate has parameter zero.
private def pairedWeightRow (x : Count) (i : Fin 56) : Count :=
  let j := 111 - i.val
  let evenWeight := if i.val % 2 = 0 then i.val else j
  (1 + x)^j * (1 - x)^i.val + (1 + x)^i.val * (1 - x)^j - 2^56 * x^evenWeight

private def evaluationPoints : Fin 18 → Count :=
  ![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 18, 19, 21, 22, 23]

private def evaluationCoefficients : Fin 18 → Count :=
  ![51, 32, 85, 83, 99, 14, 71, 22, 106, 93, 60, 61, 93, 21, 56, 91, 52, 14]

private def delta (w i : Fin 56) : Count := if i = w then 1 else 0

-- Evaluate the paired weight identity at 18 points and take a linear combination.
-- The resulting certificate is checked modulo 113 in the kernel.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
lemma weight_certificate (i : Fin 56) (h : admissibleWeight i) :
    (∑ k : Fin 18, evaluationCoefficients k * pairedWeightRow (evaluationPoints k) i) =
      delta 19 i - 19 * delta 0 i - 102 * delta 11 i -
        28 * delta 12 i - 86 * delta 15 i - 7 * delta 16 i := by
  have checked : ∀ j : Fin 56, admissibleWeight j →
      (∑ k : Fin 18, evaluationCoefficients k * pairedWeightRow (evaluationPoints k) j) =
        delta 19 j - 19 * delta 0 j - 102 * delta 11 j -
          28 * delta 12 j - 86 * delta 15 j - 7 * delta 16 j := by decide
  exact checked i h

lemma weight_case_required (counts : Fin 56 → Count)
    (support : ∀ i, ¬admissibleWeight i → counts i = 0)
    (zeroWord : counts 0 = 1) (lineWords : counts 11 = 111)
    (identities : ∀ x : Count, ∑ i : Fin 56, pairedWeightRow x i * counts i = 0) :
    counts 12 ≠ 0 ∨ counts 15 ≠ 0 ∨ counts 16 ≠ 0 ∨ counts 19 ≠ 0 := by
  by_contra! noCase
  obtain ⟨w12, w15, w16, w19⟩ := noCase
  have relation : (∑ i : Fin 56,
      (∑ k : Fin 18, evaluationCoefficients k * pairedWeightRow (evaluationPoints k) i) * counts i) = 0 := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, identities, mul_zero, Finset.sum_const_zero]
  have rewriteRows : (∑ i : Fin 56,
      (∑ k : Fin 18, evaluationCoefficients k * pairedWeightRow (evaluationPoints k) i) * counts i) =
      ∑ i : Fin 56, (delta 19 i - 19 * delta 0 i - 102 * delta 11 i -
        28 * delta 12 i - 86 * delta 15 i - 7 * delta 16 i) * counts i := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases admissible : admissibleWeight i
    · rw [weight_certificate i admissible]
    · rw [support i admissible, mul_zero, mul_zero]
  rw [rewriteRows] at relation
  have select (i : Fin 56) : (∑ j : Fin 56, delta i j * counts j) = counts i := by
    simp [delta, ite_mul]
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, select,
    zeroWord, lineWords, w12, w15, w16, w19] at relation
  exact (by decide : (0 : Count) - 19 * 1 - 102 * 111 - 28 * 0 - 86 * 0 - 7 * 0 ≠ 0) relation

lemma pairedWeightRow_eq (x : Count) (i : Fin 56) :
    pairedWeightRow x i = singleWeightRow x i.val + singleWeightRow x (111-i.val) := by
  have bound := i.isLt
  have subtract : 111 - (111 - i.val) = i.val := by omega
  have parity : (111 - i.val) % 2 = 0 ↔ ¬ i.val % 2 = 0 := by omega
  by_cases ev : i.val % 2 = 0 <;>
    simp [pairedWeightRow, singleWeightRow, subtract, parity, ev] <;> ring

lemma tailWeight_le (w : Fin 112 → ZMod 2) : tailWeight w ≤ 111 := by
  simpa [tailWeight] using Finset.card_le_univ (OrderTen.pointSupport w)

lemma tailWeight_add_ones (w : Fin 112 → ZMod 2) : tailWeight (w + 1) = 111 - tailWeight w := by
  have support : OrderTen.pointSupport (w + 1) = (Finset.univ.filter fun i : Fin 111 => w i.succ = 0) := by
    ext i
    rcases OrderTen.binary_values (w i.succ) with bit | bit <;>
      simp [OrderTen.pointSupport, Pi.add_apply, bit, show (1 : ZMod 2) + 1 = 0 by decide]
  have total := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 111)))
    (fun i => w i.succ = 0)
  rw [Finset.card_univ, Fintype.card_fin] at total
  change _ + tailWeight w = _ at total
  change (OrderTen.pointSupport (w + 1)).card = _
  rw [support]
  omega

lemma dot_ones_eq_weight {n : ℕ} (x : Fin n → ZMod 2) :
    x ⬝ᵥ (1 : Fin n → ZMod 2) = (hammingNorm x : ZMod 2) := by
  calc
    _ = ∑ i, if x i ≠ 0 then (1 : ZMod 2) else 0 := by
      simp only [dotProduct, Pi.one_apply, mul_one]
      apply Finset.sum_congr rfl
      intro i _
      rcases OrderTen.binary_values (x i) with bit | bit <;> simp [bit]
    _ = _ := by rw [← Finset.sum_filter]; simp [hammingNorm]

lemma ones_in_code (C : Submodule (ZMod 2) (Fin 112 → ZMod 2))
    (selfDual : C = (OrderTen.dotForm 112).orthogonal C)
    (doublyEven : ∀ c : C, 4 ∣ hammingNorm c.val) : (1 : Fin 112 → ZMod 2) ∈ C := by
  rw [selfDual]
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  intro x hx
  rw [OrderTen.dotForm, Matrix.toBilin'_apply', Matrix.one_mulVec, dot_ones_eq_weight]
  apply (ZMod.natCast_eq_zero_iff _ 2).mpr
  have even := doublyEven ⟨x, hx⟩
  change 4 ∣ hammingNorm x at even
  omega

private def weightCount (C : Submodule (ZMod 2) (Fin 112 → ZMod 2)) [Fintype C] (i : ℕ) : ℕ :=
  (Finset.univ.filter fun c : C => tailWeight c.val = i).card

-- Addition of the all-ones word pairs each weight below 56 with one above it.
lemma sum_by_paired_weights (C : Submodule (ZMod 2) (Fin 112 → ZMod 2)) [Fintype C]
    (ones_mem : (1 : Fin 112 → ZMod 2) ∈ C) (f : ℕ → Count) :
    (∑ c : C, f (tailWeight c.val)) =
      ∑ i : Fin 56, (f i.val + f (111 - i.val)) * (weightCount C i.val : Count) := by
  classical
  let ones : C := ⟨1, ones_mem⟩
  let L := Finset.univ.filter fun c : C => tailWeight c.val < 56
  have flipWeight (c : C) : tailWeight (c + ones).val = 111 - tailWeight c.val := tailWeight_add_ones c.val
  have high_after_flip (c : C) : ¬tailWeight (c + ones).val < 56 ↔ tailWeight c.val < 56 := by
    have bound := tailWeight_le c.val
    rw [flipWeight]
    omega
  have reindex := Equiv.sum_comp (Equiv.addRight ones) (fun c : C =>
    if ¬tailWeight c.val < 56 then f (tailWeight c.val) else 0)
  change (∑ c : C, if ¬tailWeight (c + ones).val < 56 then f (tailWeight (c + ones).val) else 0) = _ at reindex
  simp_rw [high_after_flip, flipWeight] at reindex
  rw [← Finset.sum_filter, ← Finset.sum_filter] at reindex
  have split := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset C)
    (fun c => tailWeight c.val < 56) (fun c => f (tailWeight c.val))
  calc
    _ = ∑ c ∈ L, (f (tailWeight c.val) + f (111 - tailWeight c.val)) := by
      rw [Finset.sum_add_distrib]
      change _ = (∑ c ∈ Finset.univ.filter (fun c : C => tailWeight c.val < 56),
        f (tailWeight c.val)) + _
      rw [reindex]
      exact split.symm
    _ = ∑ i ∈ Finset.range 56, (f i + f (111 - i)) * (weightCount C i : Count) := by
      have maps : ∀ c ∈ L, tailWeight c.val ∈ Finset.range 56 := by
        intro c hc
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hc).2
      rw [← Finset.sum_fiberwise_of_maps_to maps]
      apply Finset.sum_congr rfl
      intro i hi
      have fiber : L.filter (fun c => tailWeight c.val = i) =
          (Finset.univ.filter fun c : C => tailWeight c.val = i) := by
        ext c
        have small := Finset.mem_range.mp hi
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨And.right, fun h => ⟨h.symm ▸ small, h⟩⟩
      rw [fiber]
      calc
        _ = ∑ c ∈ (Finset.univ.filter fun c : C => tailWeight c.val = i), (f i + f (111-i)) := by
          apply Finset.sum_congr rfl
          intro c hc
          rw [(Finset.mem_filter.mp hc).2]
        _ = _ := by simp [weightCount, nsmul_eq_mul, mul_comm, add_mul]
    _ = _ := (Fin.sum_univ_eq_sum_range (fun i => (f i + f (111-i)) * (weightCount C i : Count)) 56).symm

lemma tailWeight_zero (C : Submodule (ZMod 2) (Fin 112 → ZMod 2)) [Fintype C]
    (doublyEven : ∀ c : C, 4 ∣ hammingNorm c.val) : weightCount C 0 = 1 := by
  classical
  have filter : (Finset.univ.filter fun c : C => tailWeight c.val = 0) = {0} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have extended := OrderTen.extended_weight_eq c.val
      change hammingNorm c.val = _ + tailWeight c.val at extended
      rw [h, add_zero] at extended
      have weight := doublyEven c
      have zero : hammingNorm c.val = 0 := by
        split_ifs at extended <;> omega
      exact Subtype.ext (hammingNorm_eq_zero.mp zero)
    · rintro rfl
      simp [tailWeight, OrderTen.pointSupport]
  rw [weightCount, filter, Finset.card_singleton]

lemma support_admissible (C : Submodule (ZMod 2) (Fin 112 → ZMod 2)) [Fintype C]
    (doublyEven : ∀ c : C, 4 ∣ hammingNorm c.val)
    (minWeight : ∀ c : C, c ≠ 0 → 12 ≤ hammingNorm c.val) (i : Fin 56)
    (outside : ¬admissibleWeight i) : weightCount C i.val = 0 := by
  classical
  have none (c : C) : tailWeight c.val ≠ i.val := by
    intro weight
    apply outside
    have residue := (tail_parity_of_doublyEven c.val (doublyEven c)).2
    rw [weight] at residue
    refine ⟨?_, residue⟩
    by_cases zero : c = 0
    · subst c
      left
      simpa [tailWeight, OrderTen.pointSupport] using weight.symm
    · right
      have extended := OrderTen.extended_weight_eq c.val
      change hammingNorm c.val = _ + tailWeight c.val at extended
      have large := minWeight c zero
      rw [weight] at extended
      split_ifs at extended <;> omega
  simp [weightCount, none]

-- This stage isolates the four weight-exclusion cases of the order-ten proof.
lemma code_has_required_weight (C : Submodule (ZMod 2) (Fin 112 → ZMod 2)) [Fintype C]
    (selfDual : C = (OrderTen.dotForm 112).orthogonal C)
    (size : Fintype.card C = 2^56)
    (doublyEven : ∀ c : C, 4 ∣ hammingNorm c.val)
    (minWeight : ∀ c : C, c ≠ 0 → 12 ≤ hammingNorm c.val)
    (lineCount : weightCount C 11 = 111) :
    ∃ c : C, tailWeight c.val = 12 ∨ tailWeight c.val = 15 ∨ tailWeight c.val = 16 ∨ tailWeight c.val = 19 := by
  let counts (i : Fin 56) : Count := weightCount C i.val
  have equations (x : Count) : (∑ i : Fin 56, pairedWeightRow x i * counts i) = 0 := by
    have identity := tail_weight_identity C selfDual size doublyEven x
    rw [sum_by_paired_weights C (ones_in_code C selfDual doublyEven), ← Finset.sum_congr rfl
      (fun i _ => congrArg (· * (weightCount C i.val : Count)) (pairedWeightRow_eq x i))] at identity
    exact identity
  have necessary := weight_case_required counts
    (fun i h => by simp [counts, support_admissible C doublyEven minWeight i h])
    (by simp [counts, tailWeight_zero C doublyEven]) (by simp [counts, lineCount]) equations
  by_contra missing
  have none (i : Fin 56) (h : i.val = 12 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 19) : counts i = 0 := by
    have neq (c : C) : tailWeight c.val ≠ i.val := by
      intro eq
      exact missing ⟨c, by simpa only [eq] using h⟩
    simp [counts, weightCount, neq]
  rcases necessary with h | h | h | h
  · exact h (none 12 (Or.inl rfl))
  · exact h (none 15 (Or.inr (Or.inl rfl)))
  · exact h (none 16 (Or.inr (Or.inr (Or.inl rfl))))
  · exact h (none 19 (Or.inr (Or.inr (Or.inr rfl))))

lemma extendedIncidence_entry (incidence : Fin 111 → Fin 111 → Bool) (l p : Fin 111) :
    OrderTen.extendedIncidence incidence l p.succ = if incidence l p = true then 1 else 0 := by
  change (OrderSix.incidenceMatrix incidence l p : ZMod 2) = _
  by_cases bit : incidence l p = true <;> simp [OrderSix.incidenceMatrix, bit]

lemma extendedIncidence_head (incidence : Fin 111 → Fin 111 → Bool) (l : Fin 111) :
    OrderTen.extendedIncidence incidence l 0 = 1 := by
  simp [OrderTen.extendedIncidence, OrderTen.integerExtendedIncidence]

lemma row_support (incidence : Fin 111 → Fin 111 → Bool) (l : Fin 111) :
    OrderTen.pointSupport (OrderTen.extendedIncidence incidence l) =
      Finset.univ.filter fun p => incidence l p = true := by
  ext p
  simp only [OrderTen.pointSupport, Finset.mem_filter, Finset.mem_univ, true_and, extendedIncidence_entry]
  split_ifs <;> simp_all

lemma word_of_weight_eleven_is_row (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true)
    (columnSize : ∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
    (a : Fin 111 → ZMod 2) (weight : tailWeight ((OrderTen.extendedIncidence incidence)ᵀ *ᵥ a) = 11) :
    ∃ l, (OrderTen.extendedIncidence incidence)ᵀ *ᵥ a = OrderTen.extendedIncidence incidence l := by
  let w := (OrderTen.extendedIncidence incidence)ᵀ *ᵥ a
  have head : w 0 = 1 := by
    apply (OrderTen.binary_values (w 0)).resolve_left
    intro zero
    have odd := (tail_parity_of_doublyEven w (OrderTen.extended_code_doubly_even incidence rowSize rowPairs a)).1.mp zero
    change tailWeight w = 11 at weight
    rw [weight] at odd
    exact (by decide : 11 % 2 ≠ 0) odd
  have oddLines (l : Fin 111) : (OrderTen.pointsOnLine incidence (OrderTen.pointSupport w) l).card % 2 = 1 := by
    have ortho := OrderTen.extended_row_code_isotropic incidence rowSize rowPairs (Pi.single l 1) a
    rw [Matrix.mulVec_single_one] at ortho
    change OrderTen.extendedIncidence incidence l ⬝ᵥ w = 0 at ortho
    rw [OrderTen.row_dot_word, head] at ortho
    let count := (OrderTen.pointsOnLine incidence (OrderTen.pointSupport w) l).card
    have cast_one : (count : ZMod 2) = 1 := by
      rcases OrderTen.binary_values (count : ZMod 2) with zero | one
      · change 1 + (count : ZMod 2) = 0 at ortho
        rw [zero, add_zero] at ortho
        exact ((by decide : (1 : ZMod 2) ≠ 0) ortho).elim
      · exact one
    have modulo := congrArg ZMod.val cast_one
    rwa [ZMod.val_natCast] at modulo
  obtain ⟨l, support⟩ := OrderTen.odd_intersections_eleven_is_line incidence rowSize columnSize columnPairs
    (OrderTen.pointSupport w) weight oddLines
  refine ⟨l, ?_⟩
  change w = _
  funext i
  refine Fin.cases ?_ (fun p => ?_) i
  · rw [head, extendedIncidence_head]
  · rw [extendedIncidence_entry]
    have iff_on : w p.succ ≠ 0 ↔ incidence l p = true := by
      have eq := congrArg (fun s : Finset (Fin 111) => p ∈ s) support
      simpa [OrderTen.pointSupport] using Iff.of_eq eq
    by_cases bit : incidence l p = true
    · rw [if_pos bit]
      exact (OrderTen.binary_values (w p.succ)).resolve_left (iff_on.mpr bit)
    · rw [if_neg bit]
      exact not_not.mp (mt iff_on.mp bit)

lemma weight_eleven_count (incidence : Fin 111 → Fin 111 → Bool)
    [Fintype (LinearMap.range ((OrderTen.extendedIncidence incidence)ᵀ).mulVecLin)]
    (rowSize : ∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true)
    (columnSize : ∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) :
    weightCount (LinearMap.range ((OrderTen.extendedIncidence incidence)ᵀ).mulVecLin) 11 = 111 := by
  classical
  let B := OrderTen.extendedIncidence incidence
  let T := Bᵀ.mulVecLin
  let C := LinearMap.range T
  have apply_T (a : Fin 111 → ZMod 2) : T a = Bᵀ *ᵥ a := rfl
  let row (l : Fin 111) : C := ⟨B l, ⟨Pi.single l 1, by rw [apply_T, Matrix.mulVec_single_one]; rfl⟩⟩
  have rowInWeight (l : Fin 111) : tailWeight (row l).val = 11 := by
    change (OrderTen.pointSupport (B l)).card = 11
    rw [row_support, rowSize]
  have rowsInjective : Function.Injective row := by
    intro l m equal
    by_contra distinct
    have rowsEqual : B l = B m := congrArg Subtype.val equal
    have supportEqual : (Finset.univ.filter fun p => incidence l p = true) =
        (Finset.univ.filter fun p => incidence m p = true) := by
      rw [← row_support incidence l, ← row_support incidence m]
      exact congrArg OrderTen.pointSupport rowsEqual
    have big : 1 < (Finset.univ.filter fun p => incidence l p = true).card := by
      rw [rowSize]
      decide
    obtain ⟨p, hp, q, hq, ne⟩ := Finset.one_lt_card.mp big
    have hp_m := supportEqual ▸ hp
    have hq_m := supportEqual ▸ hq
    obtain ⟨point, _, unique⟩ := rowPairs l m distinct
    exact ne ((unique p ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hp_m).2⟩).trans
      (unique q ⟨(Finset.mem_filter.mp hq).2, (Finset.mem_filter.mp hq_m).2⟩).symm)
  have listing : (Finset.univ.filter fun c : C => tailWeight c.val = 11) = Finset.univ.image row := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro weight
      obtain ⟨a, ha⟩ := LinearMap.mem_range.mp c.property
      rw [apply_T] at ha
      rw [← ha] at weight
      obtain ⟨l, hl⟩ := word_of_weight_eleven_is_row incidence rowSize rowPairs columnSize columnPairs a weight
      exact ⟨l, Subtype.ext (hl.symm.trans ha)⟩
    · rintro ⟨l, rfl⟩
      exact rowInWeight l
  change (Finset.univ.filter fun c : C => tailWeight c.val = 11).card = _
  rw [listing, Finset.card_image_of_injective _ rowsInjective]
  simp

theorem order_ten_requires_weight_case (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11)
    (columnSize : ∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) :
    ∃ a : Fin 111 → ZMod 2,
      let w := tailWeight ((OrderTen.extendedIncidence incidence)ᵀ *ᵥ a)
      w = 12 ∨ w = 15 ∨ w = 16 ∨ w = 19 := by
  classical
  let T := ((OrderTen.extendedIncidence incidence)ᵀ).mulVecLin
  let C := LinearMap.range T
  let : Fintype C := Fintype.ofFinite C
  have apply_T (a : Fin 111 → ZMod 2) : T a = (OrderTen.extendedIncidence incidence)ᵀ *ᵥ a := rfl
  have structural := OrderTen.extended_code_self_dual incidence rowSize rowPairs
  change Module.finrank (ZMod 2) C = 56 ∧ C = (OrderTen.dotForm 112).orthogonal C at structural
  have size : Fintype.card C = 2^56 := by
    calc
      _ = Fintype.card (Fin (Module.finrank (ZMod 2) C) → ZMod 2) :=
        Fintype.card_congr (Module.finBasis (ZMod 2) C).equivFun.toEquiv
      _ = _ := by rw [structural.1]; simp [Fintype.card_pi, ZMod.card]
  have double (c : C) : 4 ∣ hammingNorm c.val := by
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp c.property
    rw [apply_T] at ha
    rw [← ha]
    exact OrderTen.extended_code_doubly_even incidence rowSize rowPairs a
  have minimum (c : C) (nonzero : c ≠ 0) : 12 ≤ hammingNorm c.val := by
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp c.property
    rw [apply_T] at ha
    rw [← ha]
    exact OrderTen.extended_code_minimum_weight incidence rowSize rowPairs columnSize columnPairs a
      (fun h => nonzero (Subtype.ext (ha.symm.trans h)))
  have line_count : weightCount C 11 = 111 := weight_eleven_count incidence rowSize rowPairs columnSize columnPairs
  obtain ⟨c, hc⟩ := code_has_required_weight C structural.2 size double minimum line_count
  obtain ⟨a, ha⟩ := LinearMap.mem_range.mp c.property
  rw [apply_T] at ha
  exact ⟨a, ha.symm ▸ hc⟩

theorem order_ten_requires_primitive_or_low_weight (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11)
    (columnSize : ∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) :
    let V := fun a : Fin 111 → ZMod 2 => (OrderTen.extendedIncidence incidence)ᵀ *ᵥ a
    let weight := fun a => tailWeight (V a)
    ∃ a, weight a = 12 ∨ weight a = 15 ∨ weight a = 16 ∨
      (weight a = 19 ∧ ∀ b c, weight b < 19 → weight c < 19 → V a ≠ V b + V c) := by
  dsimp only
  let V := fun a : Fin 111 → ZMod 2 => (OrderTen.extendedIncidence incidence)ᵀ *ᵥ a
  let weight := fun a => tailWeight (V a)
  change ∃ a, weight a = 12 ∨ weight a = 15 ∨ weight a = 16 ∨
    (weight a = 19 ∧ ∀ b c, weight b < 19 → weight c < 19 → V a ≠ V b + V c)
  by_cases small : ∃ a, weight a = 12 ∨ weight a = 15 ∨ weight a = 16
  · obtain ⟨a, h | h | h⟩ := small
    · exact ⟨a, Or.inl h⟩
    · exact ⟨a, Or.inr (Or.inl h)⟩
    · exact ⟨a, Or.inr (Or.inr (Or.inl h))⟩
  obtain ⟨a, caseOf⟩ := order_ten_requires_weight_case incidence rowSize columnSize rowPairs columnPairs
  change weight a = 12 ∨ weight a = 15 ∨ weight a = 16 ∨ weight a = 19 at caseOf
  have weight19 : weight a = 19 := by
    rcases caseOf with h | h | h | h
    · exact (small ⟨a, Or.inl h⟩).elim
    · exact (small ⟨a, Or.inr (Or.inl h)⟩).elim
    · exact (small ⟨a, Or.inr (Or.inr h)⟩).elim
    · exact h
  have parity (a) := tail_parity_of_doublyEven (V a)
    (OrderTen.extended_code_doubly_even incidence rowSize rowPairs a)
  have head19 : V a 0 = 1 := by
    apply (OrderTen.binary_values (V a 0)).resolve_left
    intro zero
    have even : weight a % 2 = 0 := (parity a).1.mp zero
    rw [weight19] at even
    omega
  have no_small_even (b) (below : weight b < 19) (head : V b 0 = 0) : V b = 0 := by
    by_contra nonzero
    have min := OrderTen.extended_code_minimum_weight incidence rowSize rowPairs columnSize columnPairs b nonzero
    have extWeight := OrderTen.extended_weight_eq (V b)
    change hammingNorm (V b) = _ + weight b at extWeight
    simp only [head, ne_eq, not_true_eq_false, if_false, zero_add] at extWeight
    change 12 ≤ hammingNorm (V b) at min
    rw [extWeight] at min
    have even : weight b % 2 = 0 := (parity b).1.mp head
    have residue : weight b % 4 = 0 ∨ weight b % 4 = 3 := (parity b).2
    have cases : weight b = 12 ∨ weight b = 16 := by omega
    exact small ⟨b, cases.imp_right Or.inr⟩
  refine ⟨a, Or.inr (Or.inr (Or.inr ⟨weight19, ?_⟩))⟩
  intro b c hb hc equal
  rcases OrderTen.binary_values (V b 0) with hb0 | hb1
  · rw [no_small_even b hb hb0, zero_add] at equal
    have all : weight a = weight c := congrArg tailWeight equal
    omega
  · have hc0 : V c 0 = 0 := by
      apply (OrderTen.binary_values (V c 0)).resolve_right
      intro hc1
      have head := congrFun equal 0
      rw [Pi.add_apply, head19, hb1, hc1, show (1 : ZMod 2) + 1 = 0 by decide] at head
      exact (by decide : (1 : ZMod 2) ≠ 0) head
    rw [no_small_even c hc hc0, add_zero] at equal
    have all : weight a = weight b := congrArg tailWeight equal
    omega

lemma extended_word_explicit (incidence : Fin 111 → Fin 111 → Bool) (a : Fin 111 → ZMod 2) :
    (OrderTen.extendedIncidence incidence)ᵀ *ᵥ a =
      Fin.cons (∑ l, a l) (fun p => ∑ l, a l * (if incidence l p = true then 1 else 0)) := by
  funext i
  refine Fin.cases ?_ (fun p => ?_) i
  · simp [Matrix.mulVec, dotProduct, extendedIncidence_head]
  · simp [Matrix.mulVec, dotProduct, extendedIncidence_entry, mul_comm]

end OrderTenWeights


section
namespace E723SmallBridge
open Configuration Finset

lemma incidence_of_order {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    [ProjectivePlane P L] {n v : ℕ} (order_eq : ProjectivePlane.order P L = n)
    (size_eq : n ^ 2 + n + 1 = v) :
    ∃ incidence : Fin v → Fin v → Bool,
      (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = n + 1) ∧
      (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = n + 1) ∧
      (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) ∧
      (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) := by
  classical
  have point_count : Fintype.card P = v := by
    rw [ProjectivePlane.card_points (P := P) L, order_eq, size_eq]
  have line_count : Fintype.card L = v := by
    rw [ProjectivePlane.card_lines P (L := L), order_eq, size_eq]
  let pointIndex : P ≃ Fin v := Fintype.equivFinOfCardEq point_count
  let lineIndex : L ≃ Fin v := Fintype.equivFinOfCardEq line_count
  let incidence (l p : Fin v) : Bool := decide (pointIndex.symm p ∈ lineIndex.symm l)
  have incidence_iff (l p : Fin v) : incidence l p = true ↔ pointIndex.symm p ∈ lineIndex.symm l := by
    simp [incidence]
  refine ⟨incidence, ?_, ?_, ?_, ?_⟩
  · intro l
    let onLine := Finset.univ.filter fun p => incidence l p = true
    have equiv : (↑onLine : Type) ≃ {p : P // p ∈ lineIndex.symm l} :=
      pointIndex.symm.subtypeEquiv (fun p => by simp [onLine, incidence_iff])
    calc
      onLine.card = Fintype.card onLine := (Fintype.card_coe onLine).symm
      _ = Nat.card {p : P // p ∈ lineIndex.symm l} :=
        (Fintype.card_congr equiv).trans Nat.card_eq_fintype_card.symm
      _ = n + 1 := (ProjectivePlane.pointCount_eq P (lineIndex.symm l)).trans (by rw [order_eq])
  · intro p
    let throughPoint := Finset.univ.filter fun l => incidence l p = true
    have equiv : (↑throughPoint : Type) ≃ {l : L // pointIndex.symm p ∈ l} :=
      lineIndex.symm.subtypeEquiv (fun l => by simp [throughPoint, incidence_iff])
    calc
      throughPoint.card = Fintype.card throughPoint := (Fintype.card_coe throughPoint).symm
      _ = Nat.card {l : L // pointIndex.symm p ∈ l} :=
        (Fintype.card_congr equiv).trans Nat.card_eq_fintype_card.symm
      _ = n + 1 := (ProjectivePlane.lineCount_eq L (pointIndex.symm p)).trans (by rw [order_eq])
  · intro l m distinct
    obtain ⟨p, onBoth, unique⟩ := HasPoints.existsUnique_point P L (lineIndex.symm l)
      (lineIndex.symm m) (fun equal => distinct (lineIndex.symm.injective equal))
    refine ⟨pointIndex p, ?_, ?_⟩
    · simpa only [incidence_iff, Equiv.symm_apply_apply] using onBoth
    · intro q onBoth'
      apply pointIndex.symm.injective
      rw [Equiv.symm_apply_apply]
      exact unique _ ⟨(incidence_iff _ _).mp onBoth'.1, (incidence_iff _ _).mp onBoth'.2⟩
  · intro p q distinct
    obtain ⟨l, onBoth, unique⟩ := HasLines.existsUnique_line P L (pointIndex.symm p)
      (pointIndex.symm q) (fun equal => distinct (pointIndex.symm.injective equal))
    refine ⟨lineIndex l, ?_, ?_⟩
    · simpa only [incidence_iff, Equiv.symm_apply_apply] using onBoth
    · intro m onBoth'
      apply lineIndex.symm.injective
      rw [Equiv.symm_apply_apply]
      exact unique _ ⟨(incidence_iff _ _).mp onBoth'.1, (incidence_iff _ _).mp onBoth'.2⟩

lemma prime_power_or_exception (n : ℕ) (lower : 1 < n) (upper : n ≤ 11) :
    IsPrimePow n ∨ n = 6 ∨ n = 10 := by
  interval_cases n
  · exact Or.inl Nat.prime_two.isPrimePow
  · exact Or.inl Nat.prime_three.isPrimePow
  · exact Or.inl ((isPrimePow_nat_iff 4).mpr ⟨2, 2, Nat.prime_two, by decide, by decide⟩)
  · exact Or.inl Nat.prime_five.isPrimePow
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl Nat.prime_seven.isPrimePow
  · exact Or.inl ((isPrimePow_nat_iff 8).mpr ⟨2, 3, Nat.prime_two, by decide, by decide⟩)
  · exact Or.inl ((isPrimePow_nat_iff 9).mpr ⟨3, 2, Nat.prime_three, by decide, by decide⟩)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl Nat.prime_eleven.isPrimePow

lemma six_not_two_squares : ¬ ∃ a b : ℕ, 6 = a ^ 2 + b ^ 2 := by
  rintro ⟨a, b, hab⟩
  have ha : a < 3 := by nlinarith
  have hb : b < 3 := by nlinarith
  interval_cases a <;> interval_cases b <;> omega

end E723SmallBridge
end

open scoped BigOperators

namespace OMA.R_Erdos723_erdos_723_R1_H1_R1

/-- Exclusion of tail-weight 12 codewords (hyperovals) in an order-10 projective plane. -/
def H1 : Prop :=
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let word : (Fin 111 → ZMod 2) → Fin 112 → ZMod 2 := fun a =>
      Fin.cons (∑ l, a l) (fun p : Fin 111 => ∑ l, a l * (if incidence l p = true then 1 else 0))
    let weight := fun a => hammingNorm (fun p : Fin 111 => word a p.succ)
    ¬ ∃ a, weight a = 12

/-- Exclusion of tail-weight 15 codewords in an order-10 projective plane. -/
def H2 : Prop :=
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let word : (Fin 111 → ZMod 2) → Fin 112 → ZMod 2 := fun a =>
      Fin.cons (∑ l, a l) (fun p : Fin 111 => ∑ l, a l * (if incidence l p = true then 1 else 0))
    let weight := fun a => hammingNorm (fun p : Fin 111 => word a p.succ)
    ¬ ∃ a, weight a = 15

/-- Exclusion of tail-weight 16 codewords in an order-10 projective plane. -/
def H3 : Prop :=
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let word : (Fin 111 → ZMod 2) → Fin 112 → ZMod 2 := fun a =>
      Fin.cons (∑ l, a l) (fun p : Fin 111 => ∑ l, a l * (if incidence l p = true then 1 else 0))
    let weight := fun a => hammingNorm (fun p : Fin 111 => word a p.succ)
    ¬ ∃ a, weight a = 16

/-- Exclusion of primitive tail-weight 19 codewords in an order-10 projective plane. -/
def H4 : Prop :=
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let word : (Fin 111 → ZMod 2) → Fin 112 → ZMod 2 := fun a =>
      Fin.cons (∑ l, a l) (fun p : Fin 111 => ∑ l, a l * (if incidence l p = true then 1 else 0))
    let weight := fun a => hammingNorm (fun p : Fin 111 => word a p.succ)
    ¬ ∃ a, weight a = 19 ∧ ∀ b c, weight b < 19 → weight c < 19 → word a ≠ word b + word c

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_R1.H1 := by
  intro no12 no15 no16 no19 P L membership points lines pp upper
  let : Configuration.ProjectivePlane P L := pp
  rcases E723SmallBridge.prime_power_or_exception pp.order
    (Configuration.ProjectivePlane.one_lt_order P L) upper with hp | h6 | h10
  · exact hp
  · exfalso
    have hbr := E723BruckRyser.bruck_ryser pp (Or.inr (by rw [h6]))
    rw [h6] at hbr
    exact E723SmallBridge.six_not_two_squares hbr
  · exfalso
    obtain ⟨incidence, rowSizes, colSizes, rowPairs, colPairs⟩ :=
      E723SmallBridge.incidence_of_order h10 (v := 111) (by decide)
    have req := OrderTenWeights.order_ten_requires_primitive_or_low_weight
      incidence rowSizes colSizes rowPairs colPairs
    dsimp only at req
    let word : (Fin 111 → ZMod 2) → Fin 112 → ZMod 2 := fun a =>
      Fin.cons (∑ l, a l) (fun p : Fin 111 => ∑ l, a l * (if incidence l p = true then 1 else 0))
    let weight := fun a => hammingNorm (fun p : Fin 111 => word a p.succ)
    have req' : ∃ a, weight a = 12 ∨ weight a = 15 ∨ weight a = 16 ∨
        (weight a = 19 ∧ ∀ b c, weight b < 19 → weight c < 19 → word a ≠ word b + word c) := by
      simpa only [OrderTenWeights.extended_word_explicit, OrderTenWeights.tailWeight,
        OrderTen.pointSupport, hammingNorm, Fin.cons_succ, word, weight] using req
    obtain ⟨a, h12 | h15 | h16 | h19⟩ := req'
    · exact no12 incidence rowSizes colSizes rowPairs colPairs ⟨a, h12⟩
    · exact no15 incidence rowSizes colSizes rowPairs colPairs ⟨a, h15⟩
    · exact no16 incidence rowSizes colSizes rowPairs colPairs ⟨a, h16⟩
    · exact no19 incidence rowSizes colSizes rowPairs colPairs ⟨a, h19⟩

end OMA.R_Erdos723_erdos_723_R1_H1_R1
