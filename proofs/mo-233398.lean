import OMAStatements.S_mo_233398
import Mathlib

/-!
# The canonical map `R → lim R/P` is not surjective for the Boolean ring `ℕ → ZMod 2`

The ring `R = ℕ → ZMod 2` is reduced, and every element satisfies `x * x = x`. Hence comparable
prime ideals of `R` are equal, so the compatibility condition in the limit is empty: every family
`(g P)` with `g P ∈ R/P` is compatible.

Let `M` be a maximal ideal containing all finitely supported functions, and let `g M = 1` and
`g P = 0` for every other prime `P`. If `g` came from `r ∈ R`, then `r` would lie in the kernel
of every evaluation `f ↦ f i` (a prime different from `M`, since the indicator of `i` lies in `M`
but not in that kernel), so `r = 0`; but then `g M = 0`, that is `1 ∈ M`.
-/

theorem OMA.bool233398 (x : ℕ → ZMod 2) : x * x = x := by
  funext i
  have h : ∀ a : ZMod 2, a * a = a := by decide
  exact h (x i)

/-- Comparable prime ideals of `ℕ → ZMod 2` are equal. -/
theorem OMA.prime233398 (P Q : Ideal (ℕ → ZMod 2)) (hP : P.IsPrime) (hQ : Q.IsPrime)
    (h : P ≤ Q) : P = Q := by
  apply le_antisymm h
  intro x hx
  have h0 : x * (1 - x) ∈ P := by
    have e : x * (1 - x) = 0 := by rw [mul_sub, mul_one, OMA.bool233398, sub_self]
    rw [e]
    exact P.zero_mem
  rcases hP.mem_or_mem h0 with h1 | h1
  · exact h1
  · exfalso
    have h2 : (1 : ℕ → ZMod 2) ∈ Q := by
      have h3 := Q.add_mem (h h1) hx
      simpa using h3
    exact hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr h2)

/-- The ideal of finitely supported functions. -/
def OMA.fin233398 : Ideal (ℕ → ZMod 2) where
  carrier := {f | (Function.support f).Finite}
  add_mem' := by
    intro a b ha hb
    exact (Set.Finite.union ha hb).subset (Function.support_add a b)
  zero_mem' := by
    show (Function.support (0 : ℕ → ZMod 2)).Finite
    simp
  smul_mem' := by
    intro c x hx
    show (Function.support (c * x)).Finite
    exact Set.Finite.subset hx (Function.support_mul_subset_right c x)

theorem OMA.fin233398_ne_top : OMA.fin233398 ≠ ⊤ := by
  intro h
  have h1 : (1 : ℕ → ZMod 2) ∈ OMA.fin233398 := by
    rw [h]
    trivial
  have h2 : Function.support (1 : ℕ → ZMod 2) = Set.univ := by
    ext i
    simp
  have h3 : (Function.support (1 : ℕ → ZMod 2)).Finite := h1
  rw [h2] at h3
  exact Set.infinite_univ h3

open OMA.S_mo_233398 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233398.main) := by
  intro h
  have hred : IsReduced (ℕ → ZMod 2) := by
    refine ⟨fun x hx => ?_⟩
    obtain ⟨n, hn⟩ := hx
    funext i
    have hi := congrFun hn i
    simp only [Pi.pow_apply, Pi.zero_apply] at hi
    exact IsReduced.eq_zero (x i) ⟨n, hi⟩
  have hsurj := (h (ℕ → ZMod 2) hred).2
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal OMA.fin233398 OMA.fin233398_ne_top
  classical
  have key : ∃ g : ∀ P : PrimeSpectrum (ℕ → ZMod 2), (ℕ → ZMod 2) ⧸ P.asIdeal,
      (∀ P, P.asIdeal = M → g P = 1) ∧ (∀ P, P.asIdeal ≠ M → g P = 0) :=
    ⟨fun P => if P.asIdeal = M then 1 else 0, fun P hP => if_pos hP, fun P hP => if_neg hP⟩
  obtain ⟨g, hg1, hg0⟩ := key
  have hg : ∀ (P Q : PrimeSpectrum (ℕ → ZMod 2)) (hPQ : P.asIdeal ≤ Q.asIdeal),
      Ideal.Quotient.factor hPQ (g P) = g Q := by
    intro P Q hPQ
    have hEq : P = Q := PrimeSpectrum.ext (OMA.prime233398 _ _ P.isPrime Q.isPrime hPQ)
    subst hEq
    by_cases hP : P.asIdeal = M
    · rw [hg1 P hP, map_one]
    · rw [hg0 P hP, map_zero]
  obtain ⟨r, hr⟩ := hsurj ⟨g, hg⟩
  have hv : (fun P : PrimeSpectrum (ℕ → ZMod 2) => Ideal.Quotient.mk P.asIdeal r) = g :=
    congrArg Subtype.val hr
  have hr0 : r = 0 := by
    funext i
    have hker : (RingHom.ker (Pi.evalRingHom (fun _ : ℕ => ZMod 2) i)).IsPrime :=
      RingHom.ker_isPrime _
    have hne : RingHom.ker (Pi.evalRingHom (fun _ : ℕ => ZMod 2) i) ≠ M := by
      intro hEq
      have hmem : (Pi.single i (1 : ZMod 2) : ℕ → ZMod 2) ∈ M := by
        apply hIM
        show (Function.support (Pi.single i (1 : ZMod 2) : ℕ → ZMod 2)).Finite
        exact Set.Finite.subset (Set.finite_singleton i) Pi.support_single_subset
      rw [← hEq, RingHom.mem_ker] at hmem
      simp at hmem
    have h1 := congrFun hv ⟨_, hker⟩
    rw [hg0 ⟨_, hker⟩ hne] at h1
    have h2 : r ∈ RingHom.ker (Pi.evalRingHom (fun _ : ℕ => ZMod 2) i) :=
      Ideal.Quotient.eq_zero_iff_mem.mp h1
    rw [RingHom.mem_ker] at h2
    simpa using h2
  have h3 := congrFun hv ⟨M, hM.isPrime⟩
  rw [hg1 ⟨M, hM.isPrime⟩ rfl, hr0, map_zero] at h3
  have h4 : (1 : ℕ → ZMod 2) ∈ M := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_one]
    exact h3.symm
  exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h4)
