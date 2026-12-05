import FormalConjectures.Arxiv.«2607.27197».MaxwellConjecture

/-!
Reduce the global count to a geometric covering statement and a uniform
count inside site-free balls centered at equilibria.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R5
open Arxiv.«2607.27197»

/-- A linear number of site-free balls centered at sample points suffices
in the sense that one ball captures a corresponding fraction. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ), 0 < n → ∀ (a : Fin n → EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 3))), S.Finite → S.Nonempty → S ⊆ (Set.range a)ᶜ →
    ∃ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ), c ∈ S ∧ 0 < r ∧
      (∀ j, r < dist c (a j)) ∧
      S.encard ≤ (((K * n : ℕ) : ℕ∞) * (S ∩ Metric.ball c r).encard)

/-- Uniformly bound equilibria in a site-free ball centered at an equilibrium. -/
def H2 : Prop :=
  ∃ C d : ℕ, ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    ∀ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ), c ∈ equilibria q a → 0 < r →
    (∀ j, r < dist c (a j)) →
    (equilibria q a ∩ Metric.ball c r).encard ≤ (C * n ^ d : ℕ)

theorem main : H1 → H2 → type_of% @Arxiv.«2607.27197».maxwell_conjecture.variants.polynomial_bound := by
  intro hgeom hlocal
  obtain ⟨K, hgeom⟩ := hgeom
  obtain ⟨C, d, hlocal⟩ := hlocal
  refine ⟨K * C, d + 1, ?_⟩
  intro n hn q a ha hq hnd
  by_contra! hlarge
  have hs : ((K * C * n ^ (d + 1) + 1 : ℕ) : ℕ∞) ≤ (equilibria q a).encard := by
    exact_mod_cast ENat.natCast_add_one_le_iff.mpr hlarge
  obtain ⟨S, hS, hcard⟩ := Set.exists_subset_encard_eq hs
  have hfin := Set.finite_of_encard_le_coe hcard.le
  have hne : S.Nonempty := by
    by_contra he
    have hempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp he
    have hp : ((K * C * n ^ (d + 1) + 1 : ℕ) : ℕ∞) ≠ 0 := by simp
    apply hp
    simpa [hempty] using hcard.symm
  have hnonsite : S ⊆ (Set.range a)ᶜ := by
    intro x hx
    exact (hS hx).1
  obtain ⟨c, r, hc, hr, hclear, hcover⟩ := hgeom n hn a S hfin hne hnonsite
  have hsubset : S ∩ Metric.ball c r ⊆ equilibria q a ∩ Metric.ball c r := by
    intro x hx
    exact ⟨hS hx.1, hx.2⟩
  have hlocal' := (Set.encard_le_encard hsubset).trans
    (hlocal n hn q a ha hq hnd c r (hS hc) hr hclear)
  have hbound : ((K * n) * (C * n^d) : ℕ) = K * C * n^(d+1) := by
    rw [pow_add]
    ring
  have htotal : S.encard ≤ ((K * C * n^(d+1) : ℕ) : ℕ∞) := by
    calc
      _ ≤ (((K * n : ℕ) : ℕ∞) * (S ∩ Metric.ball c r).encard) := hcover
      _ ≤ (((K * n : ℕ) : ℕ∞) * ((C * n^d : ℕ) : ℕ∞)) := by gcongr
      _ = _ := by exact_mod_cast hbound
  rw [hcard] at htotal
  exact (Nat.not_succ_le_self _) (by exact_mod_cast htotal)

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R5
