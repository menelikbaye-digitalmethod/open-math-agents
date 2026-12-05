import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1

/-!
# Symmetric pairs in four-term-progression-free sets

Pairs with the same sum have a common midpoint. We use the difference of
the two endpoints as the coordinate, so half-integral midpoints need no
special case. Four equally spaced gaps give four equally spaced upper
endpoints. Gaps in a positive ratio of three give a progression using
both lower endpoints and both upper endpoints. The quadratic loss in the
number of gaps halves the constant in the exponential decay.

Credit: @dalenz50010.
-/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R1

open Erdos142 Finset Real

/-- A popular pair sum gives many distinct (nonnegative) gaps. The pairs
are ordered by their endpoints, and a diagonal pair contributes gap zero. -/
def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    ∃ s : ℕ, ∃ D : Finset ℕ, A.card ^ 2 ≤ 4 * N * D.card ∧
      ∀ d ∈ D, ∃ x ∈ A, ∃ y ∈ A, x + y = s ∧ y + d = x

/-- An interval estimate only for sets of gaps: they contain neither
a four-term progression nor a positive number together with its triple. -/
def H2 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ N : ℕ, 2 ≤ N →
    ∀ D : Finset ℕ, D ⊆ Icc 0 N →
      (∀ a h : ℕ, 0 < h → a ∈ D → a+h ∈ D → a+2*h ∈ D → a+3*h ∉ D) →
      (∀ d ∈ D, 0 < d → 3*d ∉ D) →
      (D.card : ℝ) ≤ C * N * exp (-c * log (N : ℝ) ^ ε)

lemma forbid_four {A : Finset ℕ} (hA : (A : Set ℕ).IsAPOfLengthFree 4)
    {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a < b) (habc : a + c = 2*b) (hbcd : b + d = 2*c) : False := by
  apply (OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1.apFree_iff (by decide)).mp hA
  refine ⟨a, b-a, by omega, ?_⟩
  intro i hi
  change a + i*(b-a) ∈ A
  interval_cases i
  · simpa using ha
  · rwa [show a + 1*(b-a) = b by omega]
  · rwa [show a + 2*(b-a) = c by omega]
  · rwa [show a + 3*(b-a) = d by omega]

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1.H1 := by
  intro popular restricted
  obtain ⟨C,c,ε,hC,hc,hε,bound⟩ := restricted
  refine ⟨2 * sqrt C, c/2, ε, by positivity, by positivity, hε, ?_⟩
  intro N hN
  let E := exp (-(c/2) * log (N : ℝ) ^ ε)
  have hE : 0 < E := exp_pos _
  have hsq : E ^ 2 = exp (-c * log (N : ℝ) ^ ε) := by
    dsimp [E]
    rw [sq, ← exp_add]
    congr 1
    ring
  have card_bound (A : Finset ℕ) (sub : A ⊆ Icc 1 N)
      (free : (A : Set ℕ).IsAPOfLengthFree 4) :
      (A.card : ℝ) ≤ 2 * sqrt C * N * E := by
    obtain ⟨s,D,mass,pairs⟩ := popular N A (by omega) sub
    have rangeD : D ⊆ Icc 0 N := by
      intro u hu
      obtain ⟨x,hx,y,_,_,hxy⟩ := pairs u hu
      have := (mem_Icc.mp (sub hx)).2
      exact mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    have restrict_tripling (u : ℕ) (hu : u ∈ D) (pos : 0 < u) (hv : 3*u ∈ D) : False := by
      obtain ⟨x,hx,y,hy,hs,hg⟩ := pairs u hu
      obtain ⟨v,hv',w,hw,hs',hg'⟩ := pairs _ hv
      exact forbid_four free hw hy hx hv' (by omega) (by omega) (by omega)
    have restrict_four (a h : ℕ) (pos : 0 < h) (h0 : a ∈ D) (h1 : a+h ∈ D)
        (h2 : a+2*h ∈ D) (h3 : a+3*h ∈ D) : False := by
      obtain ⟨x0,hx0,y0,_,hs0,hg0⟩ := pairs _ h0
      obtain ⟨x1,hx1,y1,_,hs1,hg1⟩ := pairs _ h1
      obtain ⟨x2,hx2,y2,_,hs2,hg2⟩ := pairs _ h2
      obtain ⟨x3,hx3,y3,_,hs3,hg3⟩ := pairs _ h3
      exact forbid_four free hx0 hx1 hx2 hx3 (by omega) (by omega) (by omega)
    have hD := bound N hN D rangeD restrict_four restrict_tripling
    rw [← hsq] at hD
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      (A.card : ℝ)^2 ≤ 4 * (N : ℝ) * D.card := by exact_mod_cast mass
      _ ≤ 4 * (N : ℝ) * (C * N * E^2) := by gcongr
      _ = (2 * sqrt C * N * E)^2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC.le]
        ring
  have hmax : r 4 N ≤ ⌊2 * sqrt C * N * E⌋₊ := by
    apply csSup_le'
    rintro _ ⟨A, sub, free, rfl⟩
    exact Nat.le_floor (card_bound A sub free)
  exact (by exact_mod_cast hmax : (r 4 N : ℝ) ≤ (⌊2 * sqrt C * N * E⌋₊ : ℕ)).trans
    (Nat.floor_le (by positivity))

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R1
