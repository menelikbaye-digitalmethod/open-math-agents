import OMAStatements.S_mo_97210
import Mathlib

/-!
Counterexample: `B` any field `F` (here `ULift ℚ`) and `R = F`, so `loopSet R = (X² - X) F[X]`.
Write `t = X² - X` and `s = X t`; they satisfy `s² - s t - t³ = 0`. A grading `(G i)` gives
polynomials `T, U ∈ F[X][λ]` (the unique `h` of the statement) with `T(1) = t`, `U(1) = s`, all
coefficients in `loopSet`, constant coefficients `0`, and `U² - U T - T³ = 0` (by uniqueness, since
products of graded pieces are graded). Then `y = U / T` is a root of the monic `Z² - Z - T`, so
`y = Y ∈ F[X][λ]` (a UFD is integrally closed). Now `Y² - Y = T` and `Y(λ = 1) = X`.
Setting `X = 0` gives `Y(0, λ)² = Y(0, λ)`, so `Y(0, λ)` is the constant `Y(0, 1) = 0`; likewise
`Y(1, λ) = 1`. But `Y(X, 0)` is a constant `c` with `c² = c`, and `c = Y(0, 0) = 0`,
`c = Y(1, 0) = 1`, a contradiction.
-/

open Polynomial OMA.S_mo_97210

namespace MO97210Proof

variable {F : Type*} [Field F]

theorem coeff_mul_mem (G : ℕ → AddSubgroup (Polynomial F))
    (hMul : ∀ (i j : ℕ) (p q : Polynomial F), p ∈ G i → q ∈ G j → p * q ∈ G (i + j))
    {A B : Polynomial (Polynomial F)} (hA : ∀ i, A.coeff i ∈ G i) (hB : ∀ i, B.coeff i ∈ G i) :
    ∀ n, (A * B).coeff n ∈ G n := by
  intro n
  rw [Polynomial.coeff_mul]
  refine AddSubgroup.sum_mem _ fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [← this]
  exact hMul _ _ _ _ (hA _) (hB _)

theorem eq_zero_or_one {S : Type*} [CommRing S] [IsDomain S] {P : S} (h : P * P - P = 0) :
    P = 0 ∨ P = 1 := by
  have : P * (P - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.1 h)

theorem no_grading (G : ℕ → AddSubgroup (Polynomial F))
    (hG0 : G 0 = ⊥)
    (hsub : ∀ (i : ℕ) (p : Polynomial F), p ∈ G i → p ∈ loopSet (⊤ : NonUnitalSubring F))
    (huniq : ∀ p ∈ loopSet (⊤ : NonUnitalSubring F), ∃! h : Polynomial (Polynomial F),
          h.eval 1 = p ∧ ∀ i : ℕ, h.coeff i ∈ G i)
    (hMul : ∀ (i j : ℕ) (p q : Polynomial F), p ∈ G i → q ∈ G j → p * q ∈ G (i + j)) :
    False := by
  have mem : ∀ q : Polynomial F,
      (X ^ 2 - X : Polynomial F) * q ∈ loopSet (⊤ : NonUnitalSubring F) :=
    fun q => ⟨q, fun _ => trivial, rfl⟩
  have ht0 : (X ^ 2 - X : Polynomial F) ≠ 0 := by
    intro h
    have := congrArg (fun p : Polynomial F => p.coeff 1) h
    simp [coeff_X] at this
  obtain ⟨T, ⟨hT1, hTc⟩, -⟩ := huniq _ (mem 1)
  obtain ⟨U, ⟨hU1, hUc⟩, -⟩ := huniq _ (mem X)
  have cm := fun {A B : Polynomial (Polynomial F)} => coeff_mul_mem (A := A) (B := B) G hMul
  -- the relation `U² - U T - T³ = 0`
  have hrel : U * U - U * T - T * T * T = 0 := by
    obtain ⟨h0, -, hu⟩ := huniq 0 (by simpa using mem 0)
    have c1 : ∀ i, (U * U - U * T - T * T * T).coeff i ∈ G i := by
      intro i
      rw [coeff_sub, coeff_sub]
      exact sub_mem (sub_mem (cm hUc hUc i) (cm hUc hTc i)) (cm (cm hTc hTc) hTc i)
    have e1 := hu (U * U - U * T - T * T * T) ⟨by
      simp only [eval_sub, eval_mul, hT1, hU1]; ring, c1⟩
    have e2 := hu 0 ⟨eval_zero, fun i => by rw [coeff_zero]; exact zero_mem _⟩
    rw [e1, e2]
  have hTne : T ≠ 0 := by
    rintro rfl
    rw [eval_zero, mul_one] at hT1
    exact ht0 hT1.symm
  -- integrality: `U / T` is a root of the monic `Z² - Z - T`
  let K := FractionRing (Polynomial (Polynomial F))
  have hinj := IsFractionRing.injective (Polynomial (Polynomial F)) K
  have hTK : algebraMap _ K T ≠ 0 := by
    intro h
    exact hTne (hinj (by rw [h, map_zero]))
  set y : K := algebraMap _ K U / algebraMap _ K T with hy
  have hU : algebraMap _ K U = y * algebraMap _ K T := by
    rw [hy, div_mul_cancel₀ _ hTK]
  have hroot : aeval y (X ^ 2 - X - C T : Polynomial (Polynomial (Polynomial F))) = 0 := by
    have := congrArg (algebraMap _ K) hrel
    rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, map_zero, hU] at this
    simp
    have h2 : (algebraMap _ K T) ^ 2 * (y ^ 2 - y - algebraMap _ K T) = 0 := by
      linear_combination this
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) hTK
    · exact h
  have hmonic : (X ^ 2 - X - C T : Polynomial (Polynomial (Polynomial F))).Monic := by
    monicity!
  obtain ⟨Y, hY, -⟩ := exists_integer_of_is_root_of_monic hmonic hroot
  have hUY : U = Y * T := hinj (by rw [map_mul, ← hY, hU])
  have hYY : Y * Y - Y = T := by
    have h3 : (T * T) * (Y * Y - Y - T) = 0 := by
      rw [hUY] at hrel; linear_combination hrel
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd (mul_self_eq_zero.1 h) hTne
    · exact sub_eq_zero.1 h
  -- `Y(λ = 1) = X`
  have hY1 : Y.eval 1 = X := by
    have := congrArg (eval 1) hUY
    rw [eval_mul, hU1, hT1, mul_one] at this
    have h4 : (Y.eval 1 - X) * (X ^ 2 - X : Polynomial F) = 0 := by linear_combination -this
    rcases mul_eq_zero.1 h4 with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h ht0
  -- the constant coefficient `c = Y(X, 0)` is `0` or `1`
  have hc : Y.coeff 0 = 0 ∨ Y.coeff 0 = 1 := by
    apply eq_zero_or_one
    have h5 := congrArg (fun p => p.coeff 0) hYY
    simp only [coeff_sub, mul_coeff_zero] at h5
    rw [h5]
    have := hTc 0
    rw [hG0] at this
    exact (AddSubgroup.mem_bot.1 this)
  -- setting `X = a` for `a = 0, 1`
  have hev : ∀ a : F, a * a - a = 0 →
      (Y.map (evalRingHom a) = 0 ∨ Y.map (evalRingHom a) = 1) ∧
      (Y.map (evalRingHom a)).eval 1 = a := by
    intro a ha
    refine ⟨eq_zero_or_one ?_, ?_⟩
    · have h6 := congrArg (Polynomial.map (evalRingHom a)) hYY
      rw [Polynomial.map_sub, Polynomial.map_mul] at h6
      rw [h6]
      ext n
      rw [coeff_map, coeff_zero]
      obtain ⟨q, -, hq⟩ := hsub n _ (hTc n)
      rw [hq, coe_evalRingHom, eval_mul]
      simp only [eval_sub, eval_pow, eval_X]
      rw [show a ^ 2 - a = a * a - a by ring, ha, zero_mul]
    · rw [eval_map, eval₂_at_one, hY1, coe_evalRingHom, eval_X]
  obtain ⟨h0a, h0b⟩ := hev 0 (by ring)
  obtain ⟨h1a, h1b⟩ := hev 1 (by ring)
  have c0 : (Y.coeff 0).eval 0 = 0 := by
    rcases h0a with h | h
    · have := congrArg (fun p => p.coeff 0) h
      simpa [coeff_map] using this
    · rw [h, eval_one] at h0b; exact absurd h0b one_ne_zero
  have c1 : (Y.coeff 0).eval 1 = 1 := by
    rcases h1a with h | h
    · rw [h, eval_zero] at h1b; exact absurd h1b.symm one_ne_zero
    · have := congrArg (fun p => p.coeff 0) h
      simpa [coeff_map] using this
  rcases hc with h | h
  · rw [h, eval_zero] at c1; exact zero_ne_one c1
  · rw [h, eval_one] at c0; exact one_ne_zero c0

end MO97210Proof

theorem OMA.solution : type_of% @OMA.S_mo_97210.main := by
  intro h
  obtain ⟨G, hG0, hsub, huniq, hMul⟩ := h (ULift ℚ) ⊤
  exact MO97210Proof.no_grading G hG0 hsub huniq hMul
