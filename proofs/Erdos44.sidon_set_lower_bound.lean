import FormalConjectures.ErdosProblems.«44»

/-!
A Sidon set of size at least `√N / 2` in `{1, …, N}`.

Reused from the incumbent proof: the Erdős–Turán style set `a ↦ 2 p a + (a² mod p) + 1` for `a ≤ k`
(indexing, shift and image of `range (k + 1)`); Bertrand's postulate for a prime `k < p ≤ 2 k`, and
`p ≠ 2 k` by parity; the bound `p (2 k + 1) ≤ N`; reading off `a + b = c + d` from equal sums since
the residues add to less than `2 p`; the passage to `ZMod p`, where `2 (a - c) (a - d) = 0` (the
incumbent's factorization), `2 ≠ 0`, and the lift of equalities back to `ℕ`; the special treatment
of small `N`; the size comparison `√N / 2 ≤ k + 1`.

New here: `k = ⌊√(N / 4)⌋` gives `4 k² ≤ N < 4 (k + 1)²` at once; the small cases `k < 2` use the
same construction with `p = 1`, where `a + b = c + d` alone suffices; one fact `H` (`a = c ∨ a = d`)
yields both the Sidon property and injectivity of the parametrization; the residues are abstracted
to a function `f` known only by `f a < p` and `f a = a²` in `ZMod p`.
-/

open Finset

theorem OMA.solution : type_of% @Erdos44.sidon_set_lower_bound := by
  intro N _
  have u := (N / 4).sqrt_le
  have v := (N / 4).lt_succ_sqrt
  generalize (N / 4).sqrt = k at *
  obtain ⟨p, q, r, h⟩ : ∃ p > 0, p * (2 * k + 1) ≤ N ∧ (k < 2 ∨ p.Prime ∧ k < p ∧ 2 < p) := by
    by_cases l : k < 2
    · use 1
      interval_cases k <;> omega
    obtain ⟨p, h, _⟩ := Nat.bertrand k (by omega)
    exact ⟨p, h.pos, by nlinarith [(by omega : 4 * (k * k) ≤ N), (by grind [h.eq_two_or_odd] : p + 1 ≤ 2 * k)], by grind⟩
  obtain ⟨f, M, G⟩ : ∃ f : ℕ → ℕ, (∀ a, f a < p) ∧ ∀ a, (f a : ZMod p) = a * a :=
    ⟨fun a ↦ a * a % p, fun _ ↦ Nat.mod_lt _ q, by simp⟩
  have H a c b d (_ : a ≤ k) (_ : c ≤ k) (_ : b ≤ k) (_ : d ≤ k)
      (e : 2 * p * a + f a + 1 + (2 * p * b + f b + 1) = 2 * p * c + f c + 1 + (2 * p * d + f d + 1)) :
      a = c ∨ a = d := by
    have s : a + b = c + d := by
      apply le_antisymm <;> by_contra! <;> nlinarith [M a, M b, M c, M d]
    obtain _ | ⟨h, _⟩ := h
    · omega
    have := Fact.mk h
    have I := CharP.natCast_injOn_Iio (ZMod p) p
    apply_fun ((↑) : ℕ → ZMod p) at e s
    simp [G] at e s
    have t : (2 : ZMod p) * ((a - c) * (a - d)) = 0 := by grind
    obtain t | t | t := by simpa [sub_eq_zero] using t
    · cases I (by grind : 2 < p) q (by simpa)
    · exact .inl (I (by grind) (by grind) t)
    · exact .inr (I (by grind) (by grind) t)
  refine ⟨(range (k + 1)).image fun a ↦ 2 * p * a + f a + 1, ?_, ?_, ?_⟩
  · rintro _ h
    obtain ⟨a, _, rfl⟩ := mem_image.1 h
    grind [Nat.mul_le_mul_left p (by grind : a ≤ k)]
  · simp only [IsSidon, coe_image, Set.forall_mem_image, mem_coe, mem_range]
    grind
  · rw [card_image_of_injOn fun a _ b _ _ ↦ by grind [H a b a b], card_range, div_le_iff₀ two_pos]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    norm_cast
    nlinarith [(by omega : N < 4 * (k.succ * k.succ))]
