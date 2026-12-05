import OMAStatements.S_mo_478397

/-!
Disproof of the IFT of MathOverflow 478397 (IFP over every `ℤ/nℤ` does not give IFP over `𝔽_q`).

Counterexample: `k = 1` (one input `x`) and `𝒫 = {(x² + x + 1)·y, (x² + x + 3)·y}`.

* Over `ℤ/nℤ` (any `n`): for every `a`, `a² + a = 2t` for some `t`, because `m (m + 1)` is an
  even integer for every integer lift `m` of `a`. Then the two equations give
  `b = (1 + t)(a² + a + 1) b - t (a² + a + 3) b - (a² + a - 2t) b = 0`. So `b = 0` is the only
  output for every input, and IFP holds.
* Over `𝔽_4 = GaloisField 2 2`: an element `ω ∉ {0, 1}` satisfies `ω³ = 1` (the unit group has
  order 3), hence `ω² + ω + 1 = 0`, and also `ω² + ω + 3 = 0` because `2 = 0`. At `x = ω` both
  `b = 0` and `b = 1` are outputs, so IFP fails.
-/

open OMA.S_mo_478397 MvPolynomial

namespace MO478397Disproof

/-- `(x² + x + 1)·y`, with `x = X (some 0)` and `y = X none`. -/
noncomputable def q1 : MvPolynomial (Option (Fin 1)) ℤ :=
  (X (some 0) ^ 2 + X (some 0) + 1) * X none

/-- `(x² + x + 3)·y`, with `x = X (some 0)` and `y = X none`. -/
noncomputable def q2 : MvPolynomial (Option (Fin 1)) ℤ :=
  (X (some 0) ^ 2 + X (some 0) + 3) * X none

/-- The counterexample family `{(x² + x + 1)·y, (x² + x + 3)·y}`. -/
noncomputable def P0 : Finset (MvPolynomial (Option (Fin 1)) ℤ) := {q1, q2}

lemma polyFun_q1 {R : Type*} [CommRing R] (a : Fin 1 → R) (b : R) :
    polyFun q1 a b = (a 0 ^ 2 + a 0 + 1) * b := by
  simp [polyFun, q1]

lemma polyFun_q2 {R : Type*} [CommRing R] (a : Fin 1 → R) (b : R) :
    polyFun q2 a b = (a 0 ^ 2 + a 0 + 3) * b := by
  simp [polyFun, q2]

/-- The common zeros of the family at the input `a` are the `b` with
`(a² + a + 1) b = 0` and `(a² + a + 3) b = 0`. -/
lemma mem_fiber_iff {R : Type*} [CommRing R] (a : Fin 1 → R) (b : R) :
    (∀ p ∈ P0, polyFun p a b = 0) ↔
      (a 0 ^ 2 + a 0 + 1) * b = 0 ∧ (a 0 ^ 2 + a 0 + 3) * b = 0 := by
  simp [P0, polyFun_q1, polyFun_q2]

/-- In `ℤ/nℤ`, `x² + x` is always twice an element (as `m (m + 1)` is even). -/
lemma exists_sq_add_eq_two_mul (n : ℕ) (x : ZMod n) : ∃ t : ZMod n, x ^ 2 + x = 2 * t := by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self m
  refine ⟨r, ?_⟩
  have hcast : ((m * (m + 1) : ℤ) : ZMod n) = ((r + r : ℤ) : ZMod n) := by rw [hr]
  push_cast at hcast
  linear_combination hcast

/-- Over `ℤ/nℤ` the only common zero is `b = 0`. -/
lemma fiber_zmod (n : ℕ) (a : Fin 1 → ZMod n) (b : ZMod n)
    (hb : ∀ p ∈ P0, polyFun p a b = 0) : b = 0 := by
  obtain ⟨h1, h2⟩ := (mem_fiber_iff a b).mp hb
  obtain ⟨t, ht⟩ := exists_sq_add_eq_two_mul n (a 0)
  linear_combination (1 + t) * h1 - t * h2 - b * ht

/-- The family has IFP over every `ℤ/nℤ`. -/
lemma hasIFP_zmod (n : ℕ) : HasIFP P0 (ZMod n) := by
  intro a b₁ hb₁ b₂ hb₂
  rw [fiber_zmod n a b₁ hb₁, fiber_zmod n a b₂ hb₂]

/-- `𝔽_4` contains a root `ω` of `x² + x + 1`. -/
lemma exists_omega : ∃ ω : GaloisField 2 2, ω ^ 2 + ω + 1 = 0 := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by norm_num)]
    norm_num
  obtain ⟨ω, -, hω⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({0, 1} : Finset (GaloisField 2 2))) (t := Finset.univ)
    (by rw [Finset.card_univ, hcard]; exact lt_of_le_of_lt Finset.card_le_two (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hω
  obtain ⟨hω0, hω1⟩ := hω
  have h3 : ω ^ 3 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one ω hω0
    rw [hcard] at this
    exact this
  refine ⟨ω, ?_⟩
  have hprod : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination h3
  rcases mul_eq_zero.mp hprod with h | h
  · exact absurd (sub_eq_zero.mp h) hω1
  · exact h

/-- `𝔽_4` has characteristic `2`. -/
lemma two_eq_zero_gf : (2 : GaloisField 2 2) = 0 := by
  exact_mod_cast CharP.cast_eq_zero (GaloisField 2 2) 2

/-- The family does not have IFP over `𝔽_4`: at `x = ω` both `0` and `1` are outputs. -/
lemma not_hasIFP_gf : ¬ HasIFP P0 (GaloisField 2 2) := by
  intro hF
  obtain ⟨ω, hω⟩ := exists_omega
  have h2 := two_eq_zero_gf
  have h0mem : (0 : GaloisField 2 2) ∈ {b | ∀ p ∈ P0, polyFun p (fun _ => ω) b = 0} := by
    show ∀ p ∈ P0, polyFun p (fun _ => ω) 0 = 0
    rw [mem_fiber_iff]
    simp
  have h1mem : (1 : GaloisField 2 2) ∈ {b | ∀ p ∈ P0, polyFun p (fun _ => ω) b = 0} := by
    show ∀ p ∈ P0, polyFun p (fun _ => ω) 1 = 0
    rw [mem_fiber_iff]
    exact ⟨by linear_combination hω, by linear_combination hω + h2⟩
  exact zero_ne_one (hF (fun _ => ω) h0mem h1mem)

end MO478397Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478397.main) := by
  intro h
  exact MO478397Disproof.not_hasIFP_gf
    (h 1 MO478397Disproof.P0 (fun n _ => MO478397Disproof.hasIFP_zmod n) 2 2 (by norm_num))
